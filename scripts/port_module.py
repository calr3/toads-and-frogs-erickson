#!/usr/bin/env python3
"""Put Lean sources into the module system (idempotent).

Each file gets the `module` header, its imports become `public import`, and the rest of the file is
wrapped in `@[expose] public section`, so that every declaration stays visible to importing modules
with its definition body unfolded, as before the module system. Generators call `modularize` on the
text they write.

Usage: python3 scripts/port_module.py FILE.lean ...
"""
import re
import sys

IMPORT = re.compile(r'(?:public |meta |private )*import\s+\S+\s*$')


def modularize(text: str) -> str:
    if re.match(r'\s*module\b', text):
        return text
    lines = text.split('\n')
    out = ['module', '']
    i = 0
    # leading imports (and blank lines between them)
    imports = []
    while i < len(lines) and (IMPORT.match(lines[i]) or lines[i].strip() == ''):
        if lines[i].strip():
            line = lines[i]
            if not line.startswith(('public ', 'meta ', 'private ')):
                line = 'public ' + line
            imports.append(line)
        i += 1
    out += imports
    if imports:
        out.append('')
    out += ['@[expose] public section', '']
    out += lines[i:]
    return '\n'.join(out)


def write_lean(path: str, text: str) -> None:
    """Write a generated Lean file, in the module system."""
    with open(path, 'w', encoding='utf-8') as f:
        f.write(modularize(text))


class lean_file:
    """`with lean_file(path) as f: f.write(...)` writes a generated Lean file, in the module system."""

    def __init__(self, path: str):
        self.path, self.parts = path, []

    def __enter__(self):
        return self

    def write(self, text: str) -> None:
        self.parts.append(text)

    def __exit__(self, *exc) -> None:
        if exc[0] is None:
            write_lean(self.path, ''.join(self.parts))


def main() -> None:
    for path in sys.argv[1:]:
        with open(path, encoding='utf-8') as f:
            text = f.read()
        new = modularize(text)
        if new != text:
            with open(path, 'w', encoding='utf-8') as f:
                f.write(new)


if __name__ == '__main__':
    main()
