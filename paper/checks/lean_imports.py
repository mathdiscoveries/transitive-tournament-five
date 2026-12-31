"""List the XYXAvoid modules with their audited declarations and imports.

Usage: python3 lean_imports.py LEAN_DIR > lean_imports.out

One row per file in XYXAvoid/*.lean: the module, the number of its
declarations that XYXAvoid/Verify.lean queries with `#print axioms`, and its
direct public imports of the form XYXAvoid.Name. The top-level module
XYXAvoid.lean has no row, and a bare `public import XYXAvoid` is not listed.
The program reads the Lean sources and runs no Lean.
"""

# Standard Library
from collections import Counter
from pathlib import Path
import re
import sys


def strip_comments(text: str) -> str:
    """Drop nested block comments, then line comments."""
    out, depth = [], 0
    for tok in re.split(r'(/-|-/)', text):
        if tok == '/-':
            depth += 1
        elif tok == '-/' and depth:
            depth -= 1
        elif not depth:
            out.append(tok)
    return re.sub(r'--[^\n]*', '', ''.join(out))


def theorems(text: str) -> list[str]:
    """Full names of the theorems and lemmas of one module."""
    names, spaces = [], []
    for line in text.splitlines():
        if m := re.match(r'\s*namespace\s+(\S+)', line):
            spaces.append(m[1])
        elif m := re.match(r'\s*end\s+(\S+)', line):
            if spaces and spaces[-1] == m[1]:
                spaces.pop()
        elif m := re.match(r'\s*(?:@\[[^\]]*\]\s*)*((?:\w+ )*)'
                           r'(?:theorem|lemma)\s+([^\s:({\[]+)', line):
            if 'private' not in m[1]:
                names.append('.'.join(spaces + [m[2]]))
    return names


def main() -> None:
    root = Path(sys.argv[1]) / 'XYXAvoid'
    queried = re.findall(r'^#print axioms (\S+)',
                         (root / 'Verify.lean').read_text('utf-8'), re.M)
    home: dict[str, str] = {}
    imports: dict[str, list[str]] = {}
    for path in sorted(root.glob('*.lean')):
        text = strip_comments(path.read_text('utf-8'))
        imports[path.stem] = re.findall(
            r'^public import XYXAvoid\.(\w+)', text, re.M)
        for name in theorems(text):
            if home.setdefault(name, path.stem) != path.stem:
                raise ValueError(f'{name} is declared twice')
    count = Counter(home[name] for name in queried)
    print('module | declarations queried in Verify.lean | public imports')
    for name, used in imports.items():
        print(f'{name} | {count[name]} | {" ".join(used) or "-"}')
    print(f'total | {len(queried)} | -')


if __name__ == '__main__':
    main()
