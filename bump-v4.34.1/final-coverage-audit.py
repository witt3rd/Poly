#!/usr/bin/env python3
"""Recompute the final Poly source-coverage snapshot without changing production files."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / '.bump-v4.34.1'
BASELINE = 'aee7df5576a9d996407731c1dffa3b9ccd5be67f'
SUPPLEMENTAL = {'Poly.Widget.CommDiag', 'Poly.UvPoly.UPFan'}

def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True)

spec = importlib.util.spec_from_file_location('source_audit', EVIDENCE / 'source-audit.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

# The primary comparison is the original project's source set, even if vendor files
# are staged later. Vendored sources are reported separately below.
files = git('ls-tree', '-r', '--name-only', BASELINE).splitlines()
modules = {f[:-5].replace('/', '.'): f for f in files
           if f.endswith('.lean') and f != 'lakefile.lean'}
current = {m: (ROOT / f).read_text() for m, f in modules.items()}
baseline = {m: git('show', BASELINE + ':' + f) for m, f in modules.items()}

def scan(source):
    clean = audit.strip_comments_strings(source)
    exits = [{'line': clean.count('\n', 0, x.start()) + 1, 'offset': x.start()}
             for x in re.finditer(r'^[ \t]*#exit\b', clean, re.M)]
    stop = exits[0]['offset'] if exits else len(clean)
    holes = [{'token': x.group(), 'line': clean.count('\n', 0, x.start()) + 1,
              'after_exit': x.start() > stop}
             for x in re.finditer(r'\b(?:sorry|admit|axiom)\b', clean)]
    imports = []
    for line in clean[:stop].splitlines():
        match = re.match(r'\s*(?:public\s+)?import\s+(.*)$', line)
        if match:
            imports.extend(match.group(1).split())
    return {'exits': exits, 'holes': holes, 'imports': imports}

now = {m: scan(s) for m, s in current.items()}
old = {m: scan(s) for m, s in baseline.items()}

def closure(data):
    seen = set()
    def visit(module):
        if module in seen:
            return
        seen.add(module)
        for dep in data[module]['imports']:
            if dep in modules:
                visit(dep)
    visit('Poly')
    return seen

default = closure(now)
assert not default & SUPPLEMENTAL
sets = {'default': sorted(default), 'supplemental': sorted(SUPPLEMENTAL),
        'excluded': sorted(set(modules) - default - SUPPLEMENTAL)}
counts = dict.fromkeys(['default_before_exit', 'default_skipped_tail', 'supplemental',
                       'excluded', 'total', 'admit', 'axiom'], 0)
records = []
exits = []
for module in sorted(modules):
    scope = next(k for k, v in sets.items() if module in v)
    records.append({'module': module, 'path': modules[module], 'scope': scope,
                    'sha256': hashlib.sha256(current[module].encode()).hexdigest(),
                    'holes': now[module]['holes'],
                    'baseline_hole_count': len(old[module]['holes']),
                    'exit_lines': [x['line'] for x in now[module]['exits']]})
    for hole in now[module]['holes']:
        if hole['token'] == 'sorry':
            counts['total'] += 1
            bucket = ('default_skipped_tail' if hole['after_exit'] else
                      'default_before_exit') if scope == 'default' else scope
            counts[bucket] += 1
        else:
            counts[hole['token']] += 1
    if now[module]['exits']:
        n = now[module]['exits'][0]
        o = old[module]['exits'][0] if old[module]['exits'] else None
        suffix = current[module][n['offset']:]
        exits.append({'module': module, 'path': modules[module], 'current_line': n['line'],
                      'baseline_line': o['line'] if o else None,
                      'baseline_exit_count': len(old[module]['exits']),
                      'current_exit_count': len(now[module]['exits']),
                      'exit_and_suffix_byte_identical':
                          bool(o and suffix == baseline[module][o['offset']:]),
                      'exit_suffix_sha256': hashlib.sha256(suffix.encode()).hexdigest(),
                      'skipped_holes': [h for h in now[module]['holes'] if h['after_exit']]})

vendor_files = sorted((ROOT / 'vendor/checkdecls').glob('*.lean'))
vendor = [{'path': str(p.relative_to(ROOT)),
           'kind': 'package config' if p.name == 'lakefile.lean' else 'source module',
           'sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
           'holes': scan(p.read_text())['holes']} for p in vendor_files]
unchanged = all(len(now[m]['holes']) == len(old[m]['holes']) for m in modules)
result = {
    'baseline_commit': BASELINE,
    'method': 'original tracked Lean modules excluding lakefile; nested comments/strings masked; imports truncated at first #exit; explicit source tokens, not transitive axioms',
    'module_counts': {k: len(v) for k, v in sets.items()}, 'module_sets': sets,
    'default_closure_unchanged_from_baseline': default == closure(old),
    'every_file_hole_count_unchanged': unchanged, 'hole_counts': counts,
    'exits': exits, 'records': records, 'vendor_separate': vendor,
    'source_audit_script_sha256': hashlib.sha256((EVIDENCE / 'source-audit.py').read_bytes()).hexdigest(),
    'limitations': ['Source coverage only; build logs separately establish compilation.',
                    'Explicit source tokens differ from declaration counts and transitive sorryAx dependencies.']}
(EVIDENCE / 'final-coverage.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')

lines = ['Final source coverage audit', '', 'Baseline: ' + BASELINE,
         f'Original source modules: {len(modules)} (lakefile excluded).',
         'Module partition: ' + ', '.join(f'{k}={len(v)}' for k, v in sets.items()),
         f'Default import closure unchanged from baseline: {default == closure(old)}', '',
         'Explicit source sorry tokens (comments/strings masked):']
for key in ['default_before_exit', 'default_skipped_tail', 'supplemental', 'excluded', 'total']:
    lines.append(f'- {key}: {counts[key]}')
lines += [f'Admit: {counts["admit"]}; axiom: {counts["axiom"]}.',
          f'Every original source file hole count unchanged: {unchanged}', '', '#exit coverage:']
for item in exits:
    lines.append(f'- {item["path"]}:{item["current_line"]}; baseline line {item["baseline_line"]}; '
                 f'exit and suffix byte-identical: {item["exit_and_suffix_byte_identical"]}; '
                 f'skipped holes: {len(item["skipped_holes"])}')
lines += ['', 'Review of source-audit.py:',
          '- Nested-comment/string masking and import traversal fit these current sources.',
          '- Its import-closure token total includes post-#exit source. Its heading now says',
          '  IMPORT-CLOSURE SOURCE HOLE CONTEXT (INCLUDING ANY POST-#exit SOURCE).',
          '  This supplement separates the 35 elaborated default tokens from one skipped token.',
          '- Its outside-closure set has 16 modules; two supplemental modules leave 14 excluded.',
          '- This is source coverage, not a declaration/axiom dependency or compiler-success audit.',
          '- It scans git-tracked files. Vendor is currently untracked; this supplement anchors',
          '  primary inventory to the original commit and records vendor source/config separately.',
          '- No Lean source, Lake configuration, or dependency source was changed by this audit.', '',
          'Separate vendor inventory:']
for item in vendor:
    lines.append(f'- {item["path"]}: {item["kind"]}, {len(item["holes"])} source hole tokens')
for scope, names in sets.items():
    lines += ['', f'{scope.upper()} MODULES ({len(names)})', *names]
lines += ['', 'Machine-readable locations, source hashes, and counts: final-coverage.json',
          'Rerun: python3 .bump-v4.34.1/final-coverage-audit.py']
(EVIDENCE / 'final-coverage.txt').write_text('\n'.join(lines) + '\n')
print(json.dumps({'module_counts': result['module_counts'], 'hole_counts': counts,
                  'every_file_hole_count_unchanged': unchanged, 'exit_count': len(exits)}))
