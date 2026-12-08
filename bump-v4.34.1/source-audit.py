#!/usr/bin/env python3
"""Audit tracked Lean sources at a Git revision, or the current working tree.

The lexer masks nested comments and strings while preserving line positions.
Hole counts are source token counts, not counts of declarations using sorryAx.
Declaration labels are nearest preceding declaration headers, not Lean elaboration.
"""
import argparse
import collections
from pathlib import Path
import re
import subprocess


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def strip_comments_strings(text):
    out = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text[i:i + 2] == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif text[i:i + 2] == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif in_string:
            if text[i] == "\\":
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text[i:i + 2] == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif text[i:i + 2] == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif text[i] == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD", help="Git revision; ignored with --working-tree")
    parser.add_argument("--working-tree", action="store_true", help="Read tracked files from disk")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--lake-source", type=Path,
                        default=Path(".bump-v4.34.1/elan/toolchains/leanprover--lean4---v4.34.1/src/lean/lake/Lake"))
    args = parser.parse_args()
    revision = git("rev-parse", args.rev).strip()
    tracked = git("ls-files").splitlines() if args.working_tree else git("ls-tree", "-r", "--name-only", revision).splitlines()
    files = sorted(f for f in tracked if f.endswith(".lean"))
    source = {f: Path(f).read_text() if args.working_tree else git("show", revision + ":" + f) for f in files}
    clean = {f: strip_comments_strings(s) for f, s in source.items()}
    modules = {f[:-5].replace("/", "."): f for f in files if f != "lakefile.lean"}
    edges = {}
    for module, f in modules.items():
        imports = []
        for line in clean[f].splitlines():
            match = re.match(r"\s*(?:public\s+)?import\s+(.*)$", line)
            if match:
                imports.extend(match.group(1).split())
        edges[module] = imports
    closure = set()

    def visit(module):
        if module in closure:
            return
        closure.add(module)
        for dep in edges[module]:
            if dep in modules:
                visit(dep)

    visit("Poly")
    output = []

    def emit(value=""):
        output.append(str(value))

    emit("Poly tracked-source audit")
    emit("Repository: " + git("rev-parse", "--show-toplevel").strip())
    emit("Source snapshot: " + ("working tree; tracked by index" if args.working_tree else revision))
    emit("Method: nested comments and string literals masked before import/hole scans.")
    emit("Counts are explicit source tokens, not transitive axioms or hole-bearing declarations.")
    emit("Nearest declaration labels below are textual context, not resolved full Lean names.")
    emit()
    emit(f"Tracked Lean files including lakefile: {len(files)}")
    emit(f"Tracked source modules excluding lakefile: {len(modules)}")
    emit(f"Poly root import closure: {len(closure)}")
    emit(f"Outside Poly root import closure: {len(modules) - len(closure)}")
    emit()
    emit("ALL TRACKED LEAN FILES")
    for f in files:
        emit(f)
    emit()
    emit("POLY ROOT IMPORT CLOSURE")
    for module in sorted(closure):
        emit(module)
    emit()
    emit("OUTSIDE POLY ROOT IMPORT CLOSURE")
    for module in sorted(set(modules) - closure):
        emit(module)
    emit()
    emit("LOCAL IMPORT EDGES")
    for module in sorted(modules):
        emit(module + " -> " + ", ".join(dep for dep in edges[module] if dep.startswith(("Poly", "Notes"))))
    emit()
    emit("HOLE TOKEN LOCATIONS AND COUNTS")
    totals = collections.Counter()
    included = collections.Counter()
    excluded = collections.Counter()
    hits_by_file = {}
    for f, s in clean.items():
        hits = [(s.count("\n", 0, m.start()) + 1, m.group())
                for m in re.finditer(r"\b(?:sorry|admit|axiom)\b", s)]
        hits_by_file[f] = hits
        counts = collections.Counter(token for _, token in hits)
        totals.update(counts)
        active = f[:-5].replace("/", ".") in closure
        (included if active else excluded).update(counts)
        if hits:
            emit(f"{f} [in Poly closure: {active}] " + ", ".join(f"{token}@{line}" for line, token in hits))
    for label, counts in [("ALL", totals), ("POLY CLOSURE", included), ("OUTSIDE CLOSURE", excluded)]:
        emit(label + ": " + ", ".join(f"{token}={counts[token]}" for token in ["sorry", "admit", "axiom"]))
    emit()
    emit("IMPORT-CLOSURE SOURCE HOLE CONTEXT (INCLUDING ANY POST-#exit SOURCE)")
    declaration = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial|public)\s+)*(?:def|theorem|lemma|instance|abbrev|opaque|axiom|example)\b")
    for module in sorted(closure):
        f = modules[module]
        original_lines = source[f].splitlines()
        stripped_lines = clean[f].splitlines()
        for line, token in hits_by_file[f]:
            start = max((i for i, text in enumerate(stripped_lines[:line]) if declaration.match(text)), default=0)
            emit(f"{f}:{line} {token}; nearest declaration at line {start + 1}:")
            for i in range(start, min(start + 3, len(original_lines))):
                emit(f"  {i + 1}: {original_lines[i]}")
            if line - 1 > start + 2:
                emit("  ...")
                for i in range(max(start + 3, line - 2), min(len(original_lines), line + 1)):
                    emit(f"  {i + 1}: {original_lines[i]}")
    emit()
    emit("LEAN V4.34.1 LAKE DEFAULT-COVERAGE EVIDENCE")
    for rel, spans in [("Config/LeanLibConfig.lean", [(28, 46), (84, 88)]),
                       ("Build/Library.lean", [(32, 46), (67, 76)])]:
        path = args.lake_source / rel
        emit(str(path.resolve()))
        if not path.exists():
            emit("UNAVAILABLE")
            continue
        lines = path.read_text().splitlines()
        for first, last in spans:
            for i in range(first - 1, min(last, len(lines))):
                emit(f"{i + 1}: {lines[i]}")
    result = "\n".join(output) + "\n"
    if args.out:
        args.out.write_text(result)
        print(f"Saved {args.out}: {len(modules)} modules, {len(closure)} in Poly closure, {dict(totals)} total hole tokens")
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
