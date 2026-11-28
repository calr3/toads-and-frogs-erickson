#!/usr/bin/env python3
"""Split a certificate made by `gen_cert.py` into modules of at most LIMIT lines.

Palomar accepts Lean files of at most 10,000 lines. The lemmas of a certificate only refer to
earlier lemmas, so the certificate is cut between lemmas into parts
`Cgt/Cert/Case_a_b/Part<i>.lean`, each importing the one before; `Cgt/Cert/Case_a_b.lean` imports
the last part and proves `infinitesimal`. A certificate that fits is written as one file.

Usage: python3 scripts/gen_cert.py a b | python3 scripts/split_cert.py a b
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from port_module import modularize  # noqa: E402

LIMIT = 8000


def main() -> None:
    a, b = sys.argv[1], sys.argv[2]
    text = sys.stdin.read()
    base = f'Cgt/Cert/Case_{a}_{b}'
    if text.count('\n') + 20 <= LIMIT:
        with open(base + '.lean', 'w', encoding='utf-8') as f:
            f.write(modularize(text))
        return
    ns = f'Cgt.Cert_{a}_{b}'
    head, rest = text.split(f'namespace {ns}\nopen Cell Game\n\n', 1)
    body, tail = rest.split('theorem infinitesimal ', 1)
    blocks = [blk for blk in body.split('\n\n') if blk.strip()]
    doc = f'/-! Machine-generated certificate: `T^{a} □^{b} F^{a}` is infinitesimal'
    parts, cur, n = [], [], 0
    for blk in blocks:
        k = blk.count('\n') + 2
        if cur and n + k > LIMIT - 20:
            parts.append(cur)
            cur, n = [], 0
        cur.append(blk)
        n += k
    parts.append(cur)
    os.makedirs(base, exist_ok=True)
    for i, part in enumerate(parts):
        imp = 'Cgt.Certificate' if i == 0 else f'Cgt.Cert.Case_{a}_{b}.Part{i - 1}'
        src = (f'import {imp}\n\n{doc} (part {i} of {len(parts)}). -/\n\n'
               f'namespace {ns}\nopen Cell Game\n\n' + '\n\n'.join(part) + f'\n\nend {ns}\n')
        with open(f'{base}/Part{i}.lean', 'w', encoding='utf-8') as f:
            f.write(modularize(src))
    src = (f'import Cgt.Cert.Case_{a}_{b}.Part{len(parts) - 1}\n\n{doc}; the lemmas are in '
           f'`{base}/`. -/\n\nnamespace {ns}\nopen Cell Game\n\ntheorem infinitesimal ' + tail)
    with open(base + '.lean', 'w', encoding='utf-8') as f:
        f.write(modularize(src))


if __name__ == '__main__':
    main()
