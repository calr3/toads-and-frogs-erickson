#!/usr/bin/env python3
"""Generate Challenge.lean (the trusted statement for Comparator) from Cgt/Statement.lean.

Challenge.lean is the body of Cgt/Statement.lean, copied verbatim, followed by the main theorems
with `sorry`. Comparator checks that every declaration the theorem statements use is identical in
Challenge and in Solution, so the copy must not be edited by hand: change Cgt/Statement.lean and
rerun this script.

Usage: python3 scripts/gen_challenge.py   (from the repository root)
"""
import re

PRELUDE = 'module\n\n@[expose] public section\n\n'

HEADER = PRELUDE + '''/-!
# Challenge for Comparator

The statements of the main theorems, proved in `Cgt/Conjecture5.lean`, `Cgt/RowA2Odd.lean`,
`Cgt/OneFrog/Main.lean` (T1 and `oneFrogValues`) and `Cgt/Sum/Three.lean` (imported by `Solution.lean`). Everything before the theorems is a verbatim copy of `Cgt/Statement.lean`, made
by `scripts/gen_challenge.py`; it uses Lean core only. See `comparator/README.md`.
-/

'''

THEOREMS = '''

/-! ## Main theorems -/

namespace Cgt
open Game

/-- The exception really is an exception: `TTT□□FFF` is not infinitesimal. -/
theorem not_infinitesimal_3_2 : ¬ Infinitesimal (tf (start 3 2)) := by
  sorry

/-- **Main theorem.** Erickson's Conjecture 5 holds if it holds in the cases left open
(`OpenCases`: `a ≥ 3`, `b ≥ 4`, `2a + b ≥ 13`). -/
theorem conjecture5_of_openCases (h : OpenCases) : Conjecture5 := by
  sorry

/-- **Thanatipanonda's Conjecture T2.** `TT□ᵇFF = ∗` if `2 ≤ b ≤ 4` or `b ≡ 1 (mod 6)`, and
`TT□ᵇFF = 0` otherwise. -/
theorem exactValuesA2 : ExactValuesA2 := by
  sorry

/-- **Thanatipanonda's Conjecture T1.** The value of `□ˡ Tᵃ □ᵇ F □ʳ` for every `a ≥ 1` and
`l ≤ r` is `valueT1 l a b r`. -/
theorem conjectureT1 : ConjectureT1 := by
  sorry

/-- **The values of one-frog positions**, with the toads anywhere: `phi`, `phi + 1/2`, `phi + 1` or
`(phi + 1)∗` according to `room` and the parity of `gap` (see `OneFrogValues`). Conjecture T1 is a
case. -/
theorem oneFrogValues : OneFrogValues := by
  sorry

/-- **Three empty squares.** `Tᵃ □³ Fᵇ = {a - b | a - b}` for all `a, b ≥ 4` (Thanatipanonda). -/
theorem threeEmptyValues : ThreeEmptyValues := by
  sorry

end Cgt
'''

src = open('Cgt/Statement.lean').read()
assert src.startswith(PRELUDE), 'Statement.lean must start with the module header'
body = re.sub(r'\A/-!.*?-/\n\n', '', src[len(PRELUDE):], count=1, flags=re.S)   # drop the docstring
assert 'import' not in body.split('namespace Cgt')[0], 'Statement.lean must import nothing'
open('Challenge.lean', 'w').write(HEADER + body.rstrip('\n') + THEOREMS)
print('wrote Challenge.lean')
