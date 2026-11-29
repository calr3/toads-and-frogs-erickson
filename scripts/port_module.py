#!/usr/bin/env python3
"""Put Lean sources into the module system (idempotent).

Each file gets the `module` header, its imports become `public import`, and the rest of the file is
wrapped in `@[expose] public section`, so that every declaration stays visible to importing modules
with its definition body unfolded, as before the module system. A file that calls `native_decide`
also gets `meta import` of each import, so that the compiled code it evaluates is available.
Generators call `modularize` on the text they write.

Usage: python3 scripts/port_module.py FILE.lean ...
"""
import re
import sys

IMPORT = re.compile(r'(?:public |meta |private )*import\s+\S+\s*$')
NATIVE = re.compile(r'\bnative_decide\b')


def uses_native_decide(text: str) -> bool:
    """Whether `native_decide` occurs outside comments (block comments do not nest here)."""
    code = re.sub(r'/-.*?-/', '', text, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    code = re.sub(r'"(?:[^"\\]|\\.)*"', '', code)
    return bool(NATIVE.search(code))


def add_meta_imports(text: str) -> str:
    """After each `public import X`, add `meta import X` if the file calls `native_decide`."""
    if not uses_native_decide(text):
        return text
    lines = text.split('\n')
    have = {l.split()[-1] for l in lines if l.startswith('meta import ')}
    out = []
    for line in lines:
        out.append(line)
        m = re.match(r'public import (\S+)\s*$', line)
        if m and m.group(1) not in have:
            out.append(f'meta import {m.group(1)}')
    return '\n'.join(out)


def modularize(text: str) -> str:
    if re.match(r'\s*module\b', text):
        return add_meta_imports(text)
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
    return add_meta_imports('\n'.join(out))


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
