#!/usr/bin/env python3
"""Package the final remote migration without staging or committing changes."""
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

root = Path.cwd()
out = root / '.bump-v4.34.1'
base = (out / 'baseline-commit.txt').read_text().strip()

def git(*args):
    return subprocess.check_output(['git', *args], cwd=root)

patch = bytearray(git('diff', '--binary', base))
new_files = git('ls-files', '--others', '--exclude-standard').decode().splitlines()
for name in new_files:
    if not name.startswith('vendor/checkdecls/'):
        raise RuntimeError(f'Unexpected untracked deliverable: {name}')
    result = subprocess.run(['git', 'diff', '--no-index', '--binary', '--', '/dev/null', name],
                            cwd=root, stdout=subprocess.PIPE, check=False)
    if result.returncode not in (0, 1):
        raise RuntimeError(f'Could not package {name}')
    patch.extend(result.stdout)
(out / 'Poly-v4.34.1.patch').write_bytes(patch)

with tempfile.TemporaryDirectory(prefix='poly-v4.34.1-patch-check-', dir='/tmp') as tmp:
    tmp = Path(tmp)
    archive = out / 'baseline-source.tar'
    archive.write_bytes(git('archive', base))
    with tarfile.open(archive) as stream:
        stream.extractall(tmp, filter='data')
    archive.unlink()
    # Give the nested scratch snapshot its own repository boundary so git apply
    # can never discover and modify the real parent working tree.
    subprocess.run(['git', 'init', '--quiet', str(tmp)], check=True)
    subprocess.run(['git', 'apply', '--check', str(out / 'Poly-v4.34.1.patch')],
                   cwd=tmp, check=True)
    subprocess.run(['git', 'apply', str(out / 'Poly-v4.34.1.patch')], cwd=tmp, check=True)
    names = git('ls-files').decode().splitlines() + new_files
    checked = []
    for name in names:
        if (root / name).is_file():
            digest = hashlib.sha256((root / name).read_bytes()).hexdigest()
            if not (tmp / name).is_file() or hashlib.sha256((tmp / name).read_bytes()).hexdigest() != digest:
                raise RuntimeError(f'Reproduced source mismatch: {name}')
            checked.append({'path': name, 'sha256': digest})
    (out / 'snapshot-files.json').write_text(json.dumps(checked, indent=2) + '\n')
    (out / 'patch-check.txt').write_text(
        f'Baseline {base}\nPatch apply --check: PASS\nPatch apply: PASS\n'
        f'Byte-for-byte reproduced files: {len(checked)}\n')

manifest = json.loads((root / 'lake-manifest.json').read_text())
deps = []
for item in manifest['packages']:
    path = root / (item['dir'] if item['type'] == 'path'
                   else ".lake/packages/" + item['name'].strip("«»"))
    entry = dict(item)
    tc = path / 'lean-toolchain'
    entry['declaredToolchain'] = tc.read_text().strip() if tc.exists() else None
    if item['type'] == 'git':
        entry['actualHead'] = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD']).decode().strip()
        entry['workingTreeStatus'] = subprocess.check_output(['git', '-C', str(path), 'status', '--porcelain']).decode()
        if entry['actualHead'] != item['rev']:
            raise RuntimeError(f"Dependency revision mismatch: {item['name']}")
    deps.append(entry)
(out / 'dependency-versions.json').write_text(json.dumps(deps, indent=2) + '\n')
(out / 'final-git-status.txt').write_bytes(git('status', '--short'))
(out / 'final-diff-stat.txt').write_bytes(git('diff', '--stat', base))
print((out / 'patch-check.txt').read_text(), end='')
print(f'Packaged {len(patch)} patch bytes and {len(deps)} dependency records.')
