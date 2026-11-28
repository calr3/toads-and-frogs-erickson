module

public import Cgt.Cert.Case_4_6.Part3

@[expose] public section

/-! Machine-generated certificate: `T^4 □^6 F^4` is infinitesimal (part 4 of 5). -/

namespace Cgt.Cert_4_6
open Cell Game

theorem n_151 : UpperZero (tf [E, T, F, E, E, T, T, F, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, T, F, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, T, F, E, F, T, E, F, E] [E, T, F, E, E, T, T, F, F, E, T, E, F, E] (by decide +kernel) n_150) [[E, E, F, T, E, T, T, F, E, F, T, E, F, E], [E, T, F, E, E, T, E, F, T, F, T, E, F, E], [E, T, F, E, E, T, T, F, E, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3390 (And.intro z_3158 (And.intro z_1264 trivial)))
    trivial

theorem n_152 : UpperZero (tf [E, T, F, E, E, T, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, E, T, F, T, E, F, E] [E, T, F, E, E, T, F, E, T, F, T, F, E, E] (by decide +kernel) n_125) [[E, E, F, T, E, T, F, E, T, F, T, E, F, E], [E, T, F, E, E, E, F, T, T, F, T, E, F, E], [E, T, F, E, E, T, F, E, T, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2779 (And.intro z_2818 (And.intro z_1262 trivial)))
    trivial

theorem n_153 : UpperZero (tf [E, T, F, E, E, T, E, F, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, E, F, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, E, F, T, F, T, E, F, E] [E, T, F, E, E, T, F, E, T, F, T, E, F, E] (by decide +kernel) n_152) [[E, E, F, T, E, T, E, F, T, F, T, E, F, E], [E, T, F, E, E, E, T, F, T, F, T, E, F, E], [E, T, F, E, E, T, E, F, T, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3358 (And.intro z_3391 (And.intro z_3404 trivial)))
    trivial

theorem n_154 : UpperZero (tf [E, T, F, E, E, T, T, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, T, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, E, T, T, F, E, E, T, F, F, E] [E, T, F, E, E, T, T, F, E, F, T, E, F, E] (by decide +kernel) n_151) [[E, E, F, T, E, T, T, F, E, E, T, F, F, E]] [([E, T, F, E, E, T, E, F, T, E, T, F, F, E], [E, T, F, E, E, T, E, F, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 trivial)
    (And.intro n_153 trivial)

theorem n_155 : UpperZero (tf [E, T, F, E, T, F, E, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, E, T, F, F, E] [E, T, F, E, T, F, E, T, E, F, T, E, F, E] (by decide +kernel) n_85) [[E, E, F, T, T, F, E, T, E, E, T, F, F, E], [E, T, F, E, E, F, T, T, E, E, T, F, F, E]] [([E, T, F, E, T, F, E, E, T, E, T, F, F, E], [E, T, F, E, T, F, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3162 (And.intro z_3405 trivial))
    (And.intro n_121 trivial)

theorem n_156 : UpperZero (tf [E, T, F, E, E, T, F, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2088)) [[E, E, F, T, E, T, F, T, F, E, T, F, E, E], [E, T, F, E, E, T, F, E, F, T, T, F, E, E], [E, T, F, E, E, T, F, T, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3440 (And.intro z_3470 (And.intro z_3473 trivial)))
    trivial

theorem n_157 : UpperZero (tf [E, T, F, E, E, T, F, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, F, E, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, F, E, T, E, F, E] [E, T, F, E, E, T, F, T, F, E, T, F, E, E] (by decide +kernel) n_156) [[E, E, F, T, E, T, F, T, F, E, T, E, F, E], [E, T, F, E, E, T, F, E, F, T, T, E, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3493 (And.intro z_3496 (And.intro z_3170 trivial)))
    trivial

theorem n_158 : UpperZero (tf [E, T, F, E, E, T, F, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, F, E, E, T, F, E] (lfZero_of_mirror_dec [E, T, F, E, E, T, F, T, F, E, E, T, F, E] (by decide +kernel)) [[E, E, F, T, E, T, F, T, F, E, E, T, F, E], [E, T, F, E, E, T, F, E, F, T, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3376 (And.intro z_3502 (And.intro z_3503 trivial)))
    trivial

theorem n_159 : UpperZero (tf [E, T, F, E, E, T, F, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, E, F, T, E, F, E] [E, T, F, E, E, T, F, T, F, E, T, E, F, E] (by decide +kernel) n_157) [[E, E, F, T, E, T, F, T, E, F, T, E, F, E]] [([E, T, F, E, E, T, F, E, T, F, T, E, F, E], [E, T, F, E, E, T, F, E, T, F, T, F, E, E]), ([E, T, F, E, E, T, F, T, E, F, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3377 trivial)
    (And.intro n_125 (And.intro n_158 trivial))

theorem n_160 : UpperZero (tf [E, T, F, E, T, E, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, E, F, T, E, E, T, F, F, E] [E, T, F, E, T, F, E, T, E, E, T, F, F, E] (by decide +kernel) n_155) [[E, E, F, T, T, E, F, T, E, E, T, F, F, E]] [([E, T, F, E, E, T, F, T, E, E, T, F, F, E], [E, T, F, E, E, T, F, T, E, F, T, E, F, E]), ([E, T, F, E, T, E, F, E, T, E, T, F, F, E], [E, T, F, E, T, E, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3378 trivial)
    (And.intro n_159 (And.intro n_126 trivial))

theorem n_161 : UpperZero (tf [E, T, F, E, T, E, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, E, T, E, F, E, T, F, F, E] [E, T, F, E, T, E, T, F, E, E, T, F, F, E] (by decide +kernel) n_148) [[E, E, F, T, T, E, T, E, F, E, T, F, F, E]] [([E, T, F, E, E, T, T, E, F, E, T, F, F, E], [E, T, F, E, E, T, T, F, E, E, T, F, F, E]), ([E, T, F, E, T, E, E, T, F, E, T, F, F, E], [E, T, F, E, T, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3379 trivial)
    (And.intro n_154 (And.intro n_160 trivial))

theorem n_162 : UpperZero (tf [E, T, F, E, T, T, E, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, E, E, F, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, E, E, F, T, F, F, E] [E, T, F, E, T, T, E, E, F, E, T, F, F, E] (by decide +kernel) n_146) [[E, E, F, T, T, T, E, E, E, F, T, F, F, E]] [([E, T, F, E, T, E, T, E, E, F, T, F, F, E], [E, T, F, E, T, E, T, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3380 trivial)
    (And.intro n_161 trivial)

theorem n_163 : UpperZero (tf [E, T, T, F, E, F, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, E, T, F, T, E, F, E] [E, T, T, F, F, E, E, E, T, F, T, E, F, E] (by decide +kernel) n_103) [[E, T, T, F, E, F, E, E, T, F, E, T, F, E]] [([E, T, E, F, T, F, E, E, T, F, T, E, F, E], [E, T, F, E, T, F, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3505 trivial)
    (And.intro n_121 trivial)

theorem n_164 : UpperZero (tf [E, T, T, F, F, E, E, F, T, E, F, T, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, F, T, E, F, T, E, E] (lfZero_of_reply [E, T, T, F, F, E, E, F, T, E, F, T, E, E] [E, T, T, F, F, E, E, F, T, F, E, T, E, E] (by decide +kernel) n_108) [[E, T, T, F, F, E, E, F, E, T, F, T, E, E], [E, T, T, F, F, E, E, F, T, E, F, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2939 (And.intro z_3507 trivial))
    trivial

theorem n_165 : UpperZero (tf [E, T, T, F, F, E, E, F, T, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, F, T, E, E, T, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, F, T, E, E, T, F, E] [E, T, T, F, F, E, E, F, T, E, F, T, E, E] (by decide +kernel) n_164) [[E, T, T, F, F, E, E, F, E, T, E, T, F, E], [E, T, T, F, F, E, E, F, T, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3059 (And.intro z_2954 trivial))
    trivial

theorem n_166 : UpperZero (tf [E, T, T, F, F, E, E, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, T, F, E, T, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, E, T, F, E, T, F, E] [E, T, T, F, F, E, E, F, T, E, E, T, F, E] (by decide +kernel) n_165) [[E, T, T, F, F, E, E, E, E, F, T, T, F, E], [E, T, T, F, F, E, E, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3504 (And.intro z_3073 trivial))
    trivial

theorem n_167 : UpperZero (tf [E, T, T, F, E, F, E, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, T, F, E, T, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, E, T, F, E, T, F, E] [E, T, T, F, F, E, E, E, T, F, E, T, F, E] (by decide +kernel) n_166) [[E, T, T, F, E, F, E, E, E, F, T, T, F, E], [E, T, T, F, E, F, E, E, T, F, E, E, F, T]] [([E, T, E, F, T, F, E, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3510 (And.intro z_3511 trivial))
    (And.intro n_44 trivial)

theorem n_168 : UpperZero (tf [E, T, T, F, E, E, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, E, E, F, E, T, F, T, E, F, E] [E, T, T, F, E, F, E, E, T, F, T, E, F, E] (by decide +kernel) n_163) [] [([E, T, E, F, T, E, F, E, T, F, T, E, F, E], [E, T, F, E, T, E, F, E, T, F, T, E, F, E]), ([E, T, T, F, E, E, F, E, T, F, E, T, F, E], [E, T, T, F, E, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_126 (And.intro n_167 trivial))

theorem n_169 : UpperZero (tf [E, T, T, F, E, E, E, F, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, E, F, T, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, E, E, E, F, T, F, T, E, F, E] [E, T, T, F, E, E, F, E, T, F, T, E, F, E] (by decide +kernel) n_168) [[E, T, T, F, E, E, E, F, T, F, E, T, F, E]] [([E, T, E, F, T, E, E, F, T, F, T, E, F, E], [E, T, F, E, T, E, E, F, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2750 trivial)
    (And.intro n_147 trivial)

theorem n_170 : UpperZero (tf [E, T, T, F, E, E, T, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, T, F, E, E, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, E, E, T, F, E, E, T, F, F, E] (by decide +kernel)) [] [([E, T, E, F, T, E, T, F, E, E, T, F, F, E], [E, T, F, E, T, E, T, F, E, E, T, F, F, E]), ([E, T, T, F, E, E, E, F, T, E, T, F, F, E], [E, T, T, F, E, E, E, F, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_148 (And.intro n_169 trivial))

theorem n_171 : UpperZero (tf [E, T, T, F, E, E, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, F, T, E, E, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, E, E, F, T, E, E, T, F, F, E] (by decide +kernel)) [] [([E, T, E, F, T, E, F, T, E, E, T, F, F, E], [E, T, F, E, T, E, F, T, E, E, T, F, F, E]), ([E, T, T, F, E, E, F, E, T, E, T, F, F, E], [E, T, T, F, E, F, E, E, T, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_160 (And.intro n_135 trivial))

theorem n_172 : UpperZero (tf [E, T, T, F, E, E, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, T, E, F, E, T, F, F, E] [E, T, T, F, E, E, T, F, E, E, T, F, F, E] (by decide +kernel) n_170) [] [([E, T, E, F, T, E, T, E, F, E, T, F, F, E], [E, T, F, E, T, E, T, E, F, E, T, F, F, E]), ([E, T, T, F, E, E, E, T, F, E, T, F, F, E], [E, T, T, F, E, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_161 (And.intro n_171 trivial))

theorem n_173 : UpperZero (tf [E, T, T, F, E, T, E, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, E, E, F, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, E, E, F, T, F, F, E] [E, T, T, F, E, T, E, E, F, E, T, F, F, E] (by decide +kernel) n_143) [] [([E, T, E, F, T, T, E, E, E, F, T, F, F, E], [E, T, F, E, T, T, E, E, E, F, T, F, F, E]), ([E, T, T, F, E, E, T, E, E, F, T, F, F, E], [E, T, T, F, E, E, T, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_162 (And.intro n_172 trivial))

theorem n_174 : UpperZero (tf [E, T, T, E, F, T, E, E, T, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, F, T, E, E, T, F, E, F, F, E] (lfZero_of_reply [E, T, T, E, F, T, E, E, T, F, E, F, F, E] [E, T, T, F, E, T, E, E, T, F, E, F, F, E] (by decide +kernel) n_118) [] [([E, T, E, T, F, T, E, E, T, F, E, F, F, E], [E, T, E, T, F, T, E, E, T, F, F, E, F, E]), ([E, T, T, E, F, E, T, E, T, F, E, F, F, E], [E, T, T, E, F, E, T, F, T, E, E, F, F, E]), ([E, T, T, E, F, T, E, E, E, F, T, F, F, E], [E, T, T, F, E, T, E, E, E, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_49 (And.intro n_142 (And.intro n_173 trivial)))

theorem n_175 : UpperZero (tf [E, T, T, F, T, E, E, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, E, E, E, F, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, T, E, E, E, E, F, T, F, F, E] (by decide +kernel)) [] [([E, T, T, F, E, T, E, E, E, F, T, F, F, E], [E, T, T, F, E, T, E, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_143 trivial)

theorem n_176 : UpperZero (tf [E, T, E, T, T, F, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, F, E, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3517)) [[E, E, T, T, T, F, F, E, F, E, T, F, E, E], [E, T, E, T, T, F, F, E, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3520 (And.intro z_3522 trivial))
    trivial

theorem n_177 : UpperZero (tf [E, T, E, T, T, F, F, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, F, E, F, E, T, E, F, E] (lfZero_of_reply [E, T, E, T, T, F, F, E, F, E, T, E, F, E] [E, T, E, T, T, F, F, E, F, E, T, F, E, E] (by decide +kernel) n_176) [[E, E, T, T, T, F, F, E, F, E, T, E, F, E], [E, T, E, T, T, F, F, E, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3525 (And.intro z_3527 trivial))
    trivial

theorem n_178 : UpperZero (tf [E, T, E, T, T, F, F, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, F, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, E, T, T, F, F, E, E, F, T, E, F, E] [E, T, E, T, T, F, F, E, F, E, T, E, F, E] (by decide +kernel) n_177) [[E, E, T, T, T, F, F, E, E, F, T, E, F, E], [E, T, E, T, T, F, F, E, E, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3530 (And.intro z_3532 trivial))
    trivial

theorem n_179 : UpperZero (tf [E, T, E, T, T, F, F, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, F, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, E, T, T, F, F, E, E, E, T, F, F, E] [E, T, E, T, T, F, F, E, E, F, T, E, F, E] (by decide +kernel) n_178) [[E, E, T, T, T, F, F, E, E, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3533 trivial)
    trivial

theorem n_180 : UpperZero (tf [E, T, E, T, T, F, E, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, E, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, E, T, T, F, E, F, E, E, T, F, F, E] [E, T, E, T, T, F, F, E, E, E, T, F, F, E] (by decide +kernel) n_179) [[E, E, T, T, T, F, E, F, E, E, T, F, F, E], [E, T, E, T, E, F, T, F, E, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_3577 trivial))
    trivial

theorem n_181 : UpperZero (tf [E, T, F, T, E, E, T, F, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, T, F, E, F, T, E, F, E] [E, T, F, T, E, E, T, F, E, F, T, F, E, E] (by decide +kernel) n_28) [[E, T, F, T, E, E, E, F, T, F, T, E, F, E], [E, T, F, T, E, E, T, F, E, F, E, T, F, E]] [([E, T, F, E, T, E, T, F, E, F, T, E, F, E], [E, T, F, E, T, F, T, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2724 (And.intro z_2523 trivial))
    (And.intro n_128 trivial)

theorem n_182 : UpperZero (tf [E, T, F, T, E, E, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, F, E, T, F, T, E, F, E] [E, T, F, T, E, E, F, E, T, F, T, F, E, E] (by decide +kernel) n_27) [[E, T, F, T, E, E, F, E, T, F, E, T, F, E]] [([E, T, F, E, T, E, F, E, T, F, T, E, F, E], [E, T, F, E, T, F, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2520 trivial)
    (And.intro n_121 trivial)

theorem n_183 : UpperZero (tf [E, T, F, T, E, E, E, F, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, E, F, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, E, F, T, F, T, E, F, E] [E, T, F, T, E, E, F, E, T, F, T, E, F, E] (by decide +kernel) n_182) [] [([E, T, F, E, T, E, E, F, T, F, T, E, F, E], [E, T, F, E, T, E, F, E, T, F, T, E, F, E]), ([E, T, F, T, E, E, E, F, T, F, E, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_126 (And.intro n_45 trivial))

theorem n_184 : UpperZero (tf [E, T, F, T, E, E, T, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, T, E, E, T, F, E, E, T, F, F, E] [E, T, F, T, E, E, T, F, E, F, T, E, F, E] (by decide +kernel) n_181) [] [([E, T, F, E, T, E, T, F, E, E, T, F, F, E], [E, T, F, E, T, F, T, E, E, E, T, F, F, E]), ([E, T, F, T, E, E, E, F, T, E, T, F, F, E], [E, T, F, T, E, E, E, F, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_129 (And.intro n_183 trivial))

theorem n_185 : UpperZero (tf [E, T, F, T, E, E, F, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, F, E, T, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, F, T, F, E, T, E, F, E] [E, T, F, T, E, E, F, T, F, E, T, F, E, E] (by decide +kernel) n_11) [[E, T, F, T, E, E, F, E, F, T, T, E, F, E], [E, T, F, T, E, E, F, T, F, E, E, T, F, E]] [([E, T, F, E, T, E, F, T, F, E, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3724 (And.intro z_2027 trivial))
    (And.intro n_84 trivial)

theorem n_186 : UpperZero (tf [E, T, F, T, E, E, F, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, F, T, E, F, T, E, F, E] [E, T, F, T, E, E, F, T, F, E, T, E, F, E] (by decide +kernel) n_185) [] [([E, T, F, E, T, E, F, T, E, F, T, E, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E]), ([E, T, F, T, E, E, F, E, T, F, T, E, F, E], [E, T, F, T, E, E, F, E, T, F, T, F, E, E]), ([E, T, F, T, E, E, F, T, E, F, E, T, F, E], [E, T, F, T, E, E, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_85 (And.intro n_27 (And.intro n_36 trivial)))

theorem n_187 : UpperZero (tf [E, T, F, T, E, E, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, T, E, E, F, T, E, E, T, F, F, E] [E, T, F, T, E, E, F, T, E, F, T, E, F, E] (by decide +kernel) n_186) [] [([E, T, F, E, T, E, F, T, E, E, T, F, F, E], [E, T, F, E, T, F, E, T, E, E, T, F, F, E]), ([E, T, F, T, E, E, F, E, T, E, T, F, F, E], [E, T, F, T, E, E, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_155 (And.intro n_182 trivial))

theorem n_188 : UpperZero (tf [E, T, F, T, E, E, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, F, T, E, E, T, E, F, E, T, F, F, E] [E, T, F, T, E, E, T, F, E, E, T, F, F, E] (by decide +kernel) n_184) [] [([E, T, F, E, T, E, T, E, F, E, T, F, F, E], [E, T, F, E, T, E, T, F, E, E, T, F, F, E]), ([E, T, F, T, E, E, E, T, F, E, T, F, F, E], [E, T, F, T, E, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_148 (And.intro n_187 trivial))

theorem n_189 : UpperZero (tf [E, T, F, E, E, T, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, E, E, T, F, F, E] [E, T, F, E, E, T, F, T, E, F, T, E, F, E] (by decide +kernel) n_159) [[E, E, F, T, E, T, F, T, E, E, T, F, F, E]] [([E, T, F, E, E, T, F, E, T, E, T, F, F, E], [E, T, F, E, E, T, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3725 trivial)
    (And.intro n_152 trivial)

theorem n_190 : UpperZero (tf [E, T, F, E, E, T, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, E, T, T, E, F, E, T, F, F, E] [E, T, F, E, E, T, T, F, E, E, T, F, F, E] (by decide +kernel) n_154) [[E, E, F, T, E, T, T, E, F, E, T, F, F, E]] [([E, T, F, E, E, T, E, T, F, E, T, F, F, E], [E, T, F, E, E, T, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3726 trivial)
    (And.intro n_189 trivial)

theorem n_191 : UpperZero (tf [E, E, T, F, E, T, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, T, F, F, E, T, F, E, E] (lfZero_of_mirror_dec [E, E, T, F, E, T, T, F, F, E, T, F, E, E] (by decide +kernel)) [[E, E, E, F, T, T, T, F, F, E, T, F, E, E], [E, E, T, F, E, T, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3729 (And.intro z_3731 trivial))
    trivial

theorem n_192 : UpperZero (tf [E, E, T, F, E, T, T, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, T, F, F, E, T, E, F, E] (lfZero_of_reply [E, E, T, F, E, T, T, F, F, E, T, E, F, E] [E, E, T, F, E, T, T, F, F, E, T, F, E, E] (by decide +kernel) n_191) [[E, E, E, F, T, T, T, F, F, E, T, E, F, E], [E, E, T, F, E, T, T, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3734 (And.intro z_3736 trivial))
    trivial

theorem n_193 : UpperZero (tf [E, E, T, F, E, T, T, F, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, T, F, E, F, T, E, F, E] (lfZero_of_reply [E, E, T, F, E, T, T, F, E, F, T, E, F, E] [E, E, T, F, E, T, T, F, F, E, T, E, F, E] (by decide +kernel) n_192) [[E, E, E, F, T, T, T, F, E, F, T, E, F, E], [E, E, T, F, E, T, E, F, T, F, T, E, F, E], [E, E, T, F, E, T, T, F, E, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3737 (And.intro z_2776 (And.intro z_1160 trivial)))
    trivial

theorem n_194 : UpperZero (tf [E, E, T, F, E, T, T, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, T, F, E, E, T, F, F, E] (lfZero_of_reply [E, E, T, F, E, T, T, F, E, E, T, F, F, E] [E, E, T, F, E, T, T, F, E, F, T, E, F, E] (by decide +kernel) n_193) [[E, E, E, F, T, T, T, F, E, E, T, F, F, E], [E, E, T, F, E, T, E, F, T, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3738 (And.intro z_3631 trivial))
    trivial

theorem n_195 : UpperZero (tf [E, E, T, F, E, T, F, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, F, T, F, E, T, F, E, E] (lfZero_of_mirror_dec [E, E, T, F, E, T, F, T, F, E, T, F, E, E] (by decide +kernel)) [[E, E, E, F, T, T, F, T, F, E, T, F, E, E], [E, E, T, F, E, T, F, E, F, T, T, F, E, E], [E, E, T, F, E, T, F, T, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3750 (And.intro z_3803 (And.intro z_3805 trivial)))
    trivial

theorem n_196 : UpperZero (tf [E, E, T, F, E, T, F, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, F, T, F, E, T, E, F, E] (lfZero_of_reply [E, E, T, F, E, T, F, T, F, E, T, E, F, E] [E, E, T, F, E, T, F, T, F, E, T, F, E, E] (by decide +kernel) n_195) [[E, E, E, F, T, T, F, T, F, E, T, E, F, E], [E, E, T, F, E, T, F, E, F, T, T, E, F, E], [E, E, T, F, E, T, F, T, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3809 (And.intro z_3811 (And.intro z_2816 trivial)))
    trivial

theorem n_197 : UpperZero (tf [E, E, T, F, E, T, F, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, F, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_746)) [[E, E, E, F, T, T, F, E, T, F, T, F, E, E], [E, E, T, F, E, E, F, T, T, F, T, F, E, E], [E, E, T, F, E, T, F, E, T, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3817 (And.intro z_3664 (And.intro z_3682 trivial)))
    trivial

theorem n_198 : UpperZero (tf [E, E, T, F, E, T, F, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, F, T, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2816)) [[E, E, E, F, T, T, F, T, F, E, E, T, F, E], [E, E, T, F, E, T, F, E, F, T, E, T, F, E], [E, E, T, F, E, T, F, T, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3818 (And.intro z_3710 (And.intro z_3712 trivial)))
    trivial

theorem n_199 : UpperZero (tf [E, E, T, F, E, T, F, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, E, T, F, E, T, F, T, E, F, T, E, F, E] (lfZero_of_reply [E, E, T, F, E, T, F, T, E, F, T, E, F, E] [E, E, T, F, E, T, F, T, F, E, T, E, F, E] (by decide +kernel) n_196) [[E, E, E, F, T, T, F, T, E, F, T, E, F, E]] [([E, E, T, F, E, T, F, E, T, F, T, E, F, E], [E, E, T, F, E, T, F, E, T, F, T, F, E, E]), ([E, E, T, F, E, T, F, T, E, F, E, T, F, E], [E, E, T, F, E, T, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3816 trivial)
    (And.intro n_197 (And.intro n_198 trivial))

theorem n_200 : UpperZero (tf [E, T, F, E, E, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1262)) [[E, E, F, T, E, T, F, E, T, F, E, T, F, E], [E, T, F, E, E, E, F, T, T, F, E, T, F, E], [E, T, F, E, E, T, F, E, E, F, T, T, F, E], [E, T, F, E, E, T, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3829 (And.intro z_3825 (And.intro z_3830 (And.intro z_3831 trivial))))
    trivial

theorem n_201 : UpperZero (tf [E, T, E, F, E, T, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, F, E, T, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, E, F, E, T, F, E, T, F, T, E, F, E] [E, T, F, E, E, T, F, E, T, F, T, E, F, E] (by decide +kernel) n_152) [[E, T, E, F, E, E, F, T, T, F, T, E, F, E]] [([E, E, T, F, E, T, F, E, T, F, T, E, F, E], [E, E, T, F, E, T, F, E, T, F, T, F, E, E]), ([E, T, E, F, E, T, F, E, T, F, E, T, F, E], [E, T, F, E, E, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3826 trivial)
    (And.intro n_197 (And.intro n_200 trivial))

theorem n_202 : UpperZero (tf [E, T, E, F, E, T, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, F, E, T, F, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, E, F, E, T, F, T, E, E, T, F, F, E] [E, T, F, E, E, T, F, T, E, E, T, F, F, E] (by decide +kernel) n_189) [] [([E, E, T, F, E, T, F, T, E, E, T, F, F, E], [E, E, T, F, E, T, F, T, E, F, T, E, F, E]), ([E, T, E, F, E, T, F, E, T, E, T, F, F, E], [E, T, E, F, E, T, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_199 (And.intro n_201 trivial))

theorem n_203 : UpperZero (tf [E, T, E, F, E, T, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, F, E, T, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, E, F, E, T, T, E, F, E, T, F, F, E] [E, T, F, E, E, T, T, E, F, E, T, F, F, E] (by decide +kernel) n_190) [] [([E, E, T, F, E, T, T, E, F, E, T, F, F, E], [E, E, T, F, E, T, T, F, E, E, T, F, F, E]), ([E, T, E, F, E, T, E, T, F, E, T, F, F, E], [E, T, E, F, E, T, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_194 (And.intro n_202 trivial))

theorem n_204 : UpperZero (tf [E, T, E, T, F, E, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, F, E, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, E, T, F, E, F, E, T, F, T, E, F, E] [E, T, F, T, E, E, F, E, T, F, T, E, F, E] (by decide +kernel) n_182) [[E, E, T, T, F, E, F, E, T, F, T, E, F, E]] [([E, T, E, E, F, T, F, E, T, F, T, E, F, E], [E, T, E, F, E, T, F, E, T, F, T, E, F, E]), ([E, T, E, T, F, E, F, E, T, F, E, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3720 trivial)
    (And.intro n_201 (And.intro n_45 trivial))

theorem n_205 : UpperZero (tf [E, T, E, T, F, E, F, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, T, F, E, F, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, E, T, F, E, F, T, E, E, T, F, F, E] [E, T, F, T, E, E, F, T, E, E, T, F, F, E] (by decide +kernel) n_187) [[E, E, T, T, F, E, F, T, E, E, T, F, F, E]] [([E, T, E, E, F, T, F, T, E, E, T, F, F, E], [E, T, E, F, E, T, F, T, E, E, T, F, F, E]), ([E, T, E, T, F, E, F, E, T, E, T, F, F, E], [E, T, E, T, F, E, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3721 trivial)
    (And.intro n_202 (And.intro n_204 trivial))

theorem n_206 : UpperZero (tf [E, T, E, T, F, E, T, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, T, F, E, T, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, E, T, F, E, T, E, F, E, T, F, F, E] [E, T, F, T, E, E, T, E, F, E, T, F, F, E] (by decide +kernel) n_188) [[E, E, T, T, F, E, T, E, F, E, T, F, F, E]] [([E, T, E, E, F, T, T, E, F, E, T, F, F, E], [E, T, E, F, E, T, T, E, F, E, T, F, F, E]), ([E, T, E, T, F, E, E, T, F, E, T, F, F, E], [E, T, E, T, F, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3722 trivial)
    (And.intro n_203 (And.intro n_205 trivial))

theorem n_207 : UpperZero (tf [E, T, E, T, T, F, E, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, E, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, E, T, T, F, E, E, F, E, T, F, F, E] [E, T, E, T, T, F, E, F, E, E, T, F, F, E] (by decide +kernel) n_180) [[E, E, T, T, T, F, E, E, F, E, T, F, F, E]] [([E, T, E, T, E, F, T, E, F, E, T, F, F, E], [E, T, E, T, F, E, T, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3723 trivial)
    (And.intro n_206 trivial)

theorem n_208 : UpperZero (tf [E, T, T, F, E, E, E, T, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, E, T, F, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, E, T, F, E, T, F, F, E] [E, T, T, F, E, E, F, T, E, E, T, F, F, E] (by decide +kernel) n_171) [[E, T, E, F, T, E, E, T, F, E, T, F, F, E], [E, T, T, F, E, E, E, E, F, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3834 (And.intro z_2851 trivial))
    trivial

theorem n_209 : UpperZero (tf [E, T, T, F, E, E, T, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, T, E, E, F, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, T, E, E, F, T, F, F, E] [E, T, T, F, E, E, T, E, F, E, T, F, F, E] (by decide +kernel) n_172) [[E, T, E, F, T, E, T, E, E, F, T, F, F, E]] [([E, T, T, F, E, E, E, T, E, F, T, F, F, E], [E, T, T, F, E, E, E, T, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3835 trivial)
    (And.intro n_208 trivial)

theorem n_210 : UpperZero (tf [E, T, T, E, F, E, E, T, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, F, E, E, T, F, E, T, F, F, E] (lfZero_of_reply [E, T, T, E, F, E, E, T, F, E, T, F, F, E] [E, T, T, F, E, E, E, T, F, E, T, F, F, E] (by decide +kernel) n_208) [[E, T, T, E, F, E, E, E, F, T, T, F, F, E]] [([E, T, E, T, F, E, E, T, F, E, T, F, F, E], [E, T, E, T, F, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3842 trivial)
    (And.intro n_205 trivial)

theorem n_211 : UpperZero (tf [E, T, T, E, F, E, T, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, F, E, T, E, E, F, T, F, F, E] (lfZero_of_reply [E, T, T, E, F, E, T, E, E, F, T, F, F, E] [E, T, T, F, E, E, T, E, E, F, T, F, F, E] (by decide +kernel) n_209) [] [([E, T, E, T, F, E, T, E, E, F, T, F, F, E], [E, T, E, T, F, E, T, E, F, E, T, F, F, E]), ([E, T, T, E, F, E, E, T, E, F, T, F, F, E], [E, T, T, E, F, E, E, T, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_206 (And.intro n_210 trivial))

theorem n_212 : UpperZero (tf [E, T, T, E, T, F, E, E, E, F, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, T, F, E, E, E, F, T, F, F, E] (lfZero_of_reply [E, T, T, E, T, F, E, E, E, F, T, F, F, E] [E, T, T, F, T, E, E, E, E, F, T, F, F, E] (by decide +kernel) n_175) [] [([E, T, E, T, T, F, E, E, E, F, T, F, F, E], [E, T, E, T, T, F, E, E, F, E, T, F, F, E]), ([E, T, T, E, E, F, T, E, E, F, T, F, F, E], [E, T, T, E, F, E, T, E, E, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_207 (And.intro n_211 trivial))

theorem n_213 : UpperZero (tf [E, T, T, E, T, E, F, E, T, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, T, E, F, E, T, F, E, F, F, E] (lfZero_of_reply [E, T, T, E, T, E, F, E, T, F, E, F, F, E] [E, T, T, E, T, F, E, E, T, F, E, F, F, E] (by decide +kernel) n_55) [] [([E, T, E, T, T, E, F, E, T, F, E, F, F, E], [E, T, E, T, T, E, F, E, T, F, F, E, F, E]), ([E, T, T, E, E, T, F, E, T, F, E, F, F, E], [E, T, T, E, F, T, E, E, T, F, E, F, F, E]), ([E, T, T, E, T, E, F, E, E, F, T, F, F, E], [E, T, T, E, T, F, E, E, E, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_50 (And.intro n_174 (And.intro n_212 trivial)))

theorem n_214 : UpperZero (tf [E, T, T, E, T, E, T, F, E, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, T, E, T, F, E, F, E, F, F, E] (lfZero_of_mirror_dec [E, T, T, E, T, E, T, F, E, F, E, F, F, E] (by decide +kernel)) [] [([E, T, E, T, T, E, T, F, E, F, E, F, F, E], [E, T, E, T, T, E, T, F, E, F, F, E, F, E]), ([E, T, T, E, E, T, T, F, E, F, E, F, F, E], [E, T, T, E, E, T, T, F, F, E, E, F, F, E]), ([E, T, T, E, T, E, E, F, T, F, E, F, F, E], [E, T, T, E, T, E, F, E, T, F, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_51 (And.intro n_53 (And.intro n_213 trivial)))

theorem n_215 : UpperZero (tf [E, T, T, E, T, T, E, E, F, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, T, T, E, E, F, F, E, F, F, E] (lfZero_of_mirror_dec [E, T, T, E, T, T, E, E, F, F, E, F, F, E] (by decide +kernel)) [] [([E, T, E, T, T, T, E, E, F, F, E, F, F, E], [E, T, E, T, T, T, E, E, F, F, F, E, F, E]), ([E, T, T, E, T, E, T, E, F, F, E, F, F, E], [E, T, T, E, T, E, T, F, E, F, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_52 (And.intro n_214 trivial))

theorem n_216 : UpperZero (tf [E, T, T, T, E, F, E, E, T, E, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, E, F, E, E, T, E, F, F, F, E] (lfZero_of_mirror_dec [E, T, T, T, E, F, E, E, T, E, F, F, F, E] (by decide +kernel)) [[E, T, T, T, E, F, E, E, E, T, F, F, F, E]] [([E, T, T, E, T, F, E, E, T, E, F, F, F, E], [E, T, T, E, T, F, E, E, T, F, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3852 trivial)
    (And.intro n_55 trivial)

theorem n_217 : UpperZero (tf [E, T, T, T, F, E, E, E, E, T, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, F, E, E, E, E, T, F, F, F, E] (lfZero_of_mirror_dec [E, T, T, T, F, E, E, E, E, T, F, F, F, E] (by decide +kernel)) [[E, T, T, E, F, T, E, E, E, T, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3871 trivial)
    trivial

theorem n_218 : UpperZero (tf [E, T, T, F, T, F, E, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, E, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3874)) [[E, T, T, F, T, F, E, E, E, E, F, T, F, E]] [([E, T, T, F, E, F, T, E, E, T, F, E, F, E], [E, T, T, F, F, E, T, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3876 trivial)
    (And.intro n_94 trivial)

theorem n_219 : UpperZero (tf [E, T, T, F, T, F, E, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, T, F, E, E, E, T, E, F, F, E] [E, T, T, F, T, F, E, E, E, T, F, E, F, E] (by decide +kernel) n_218) [[E, T, T, F, T, F, E, E, E, E, T, F, F, E]] [([E, T, T, F, E, F, T, E, E, T, E, F, F, E], [E, T, T, F, F, E, T, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3877 trivial)
    (And.intro n_95 trivial)

theorem n_220 : UpperZero (tf [E, T, T, F, T, E, F, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, F, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, T, E, F, E, E, T, E, F, F, E] [E, T, T, F, T, F, E, E, E, T, E, F, F, E] (by decide +kernel) n_219) [[E, T, T, F, T, E, F, E, E, E, T, F, F, E]] [([E, T, T, F, E, T, F, E, E, T, E, F, F, E], [E, T, T, F, E, T, F, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3878 trivial)
    (And.intro n_97 trivial)

theorem n_221 : UpperZero (tf [E, T, T, F, T, F, F, E, E, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, F, E, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3881)) [[E, T, T, F, T, F, F, E, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3883 trivial)
    trivial

theorem n_222 : UpperZero (tf [E, T, T, F, T, F, F, E, E, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, F, E, E, E, T, E, F, E] (lfZero_of_reply [E, T, T, F, T, F, F, E, E, E, T, E, F, E] [E, T, T, F, T, F, F, E, E, E, T, F, E, E] (by decide +kernel) n_221) [[E, T, T, F, T, F, F, E, E, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3885 trivial)
    trivial

theorem n_223 : UpperZero (tf [E, T, T, F, T, F, F, E, E, F, E, T, E, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, F, E, E, F, E, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3888)) [[E, T, T, F, T, F, F, E, E, F, E, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3890 trivial)
    trivial

theorem n_224 : UpperZero (tf [E, T, T, F, T, F, F, E, E, E, F, T, E, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, F, E, E, E, F, T, E, E] (lfZero_of_reply [E, T, T, F, T, F, F, E, E, E, F, T, E, E] [E, T, T, F, T, F, F, E, E, F, E, T, E, E] (by decide +kernel) n_223) [[E, T, T, F, T, F, F, E, E, E, F, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3880 trivial)
    trivial

theorem n_225 : UpperZero (tf [E, T, T, F, T, F, F, E, E, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, F, E, E, E, E, T, F, E] (lfZero_of_reply [E, T, T, F, T, F, F, E, E, E, E, T, F, E] [E, T, T, F, T, F, F, E, E, E, F, T, E, E] (by decide +kernel) n_224) [[E, T, T, F, T, F, F, E, E, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3891 trivial)
    trivial

theorem n_226 : UpperZero (tf [E, T, T, F, T, F, E, F, E, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, F, E, E, T, E, F, E] (lfZero_of_reply [E, T, T, F, T, F, E, F, E, E, T, E, F, E] [E, T, T, F, T, F, F, E, E, E, T, E, F, E] (by decide +kernel) n_222) [] [([E, T, T, F, E, F, T, F, E, E, T, E, F, E], [E, T, T, F, F, E, T, F, E, E, T, E, F, E]), ([E, T, T, F, T, F, E, F, E, E, E, T, F, E], [E, T, T, F, T, F, F, E, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_110 (And.intro n_225 trivial))

theorem n_227 : UpperZero (tf [E, T, T, F, T, F, E, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, E, F, E, T, E, F, E] (lfZero_of_reply [E, T, T, F, T, F, E, E, F, E, T, E, F, E] [E, T, T, F, T, F, E, F, E, E, T, E, F, E] (by decide +kernel) n_226) [[E, T, T, F, T, F, E, E, F, E, E, T, F, E]] [([E, T, T, F, E, F, T, E, F, E, T, E, F, E], [E, T, T, F, F, E, T, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3893 trivial)
    (And.intro n_137 trivial)

theorem n_228 : UpperZero (tf [E, T, T, F, T, F, E, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, T, F, E, E, E, F, T, E, F, E] [E, T, T, F, T, F, E, E, F, E, T, E, F, E] (by decide +kernel) n_227) [[E, T, T, F, T, F, E, E, E, F, E, T, F, E]] [([E, T, T, F, E, F, T, E, E, F, T, E, F, E], [E, T, T, F, F, E, T, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3873 trivial)
    (And.intro n_138 trivial)

theorem n_229 : UpperZero (tf [E, T, T, F, T, F, E, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, F, E, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, T, F, E, E, E, E, T, F, F, E] [E, T, T, F, T, F, E, E, E, F, T, E, F, E] (by decide +kernel) n_228) [] [([E, T, T, F, E, F, T, E, E, E, T, F, F, E], [E, T, T, F, F, E, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_139 trivial)

theorem n_230 : UpperZero (tf [E, T, T, F, T, E, F, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, F, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, T, E, F, E, E, E, T, F, F, E] [E, T, T, F, T, F, E, E, E, E, T, F, F, E] (by decide +kernel) n_229) [] [([E, T, T, F, E, T, F, E, E, E, T, F, F, E], [E, T, T, F, F, T, E, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_114 trivial)

theorem n_231 : UpperZero (tf [E, T, T, F, T, E, E, F, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, E, F, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, T, E, E, F, E, T, E, F, F, E] [E, T, T, F, T, E, F, E, E, T, E, F, F, E] (by decide +kernel) n_220) [] [([E, T, T, F, E, T, E, F, E, T, E, F, F, E], [E, T, T, F, E, T, F, E, E, T, E, F, F, E]), ([E, T, T, F, T, E, E, F, E, E, T, F, F, E], [E, T, T, F, T, E, F, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_115 (And.intro n_230 trivial))

theorem n_232 : UpperZero (tf [E, T, T, F, T, E, E, E, F, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, E, E, F, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, T, E, E, E, F, T, E, F, F, E] [E, T, T, F, T, E, E, F, E, T, E, F, F, E] (by decide +kernel) n_231) [[E, T, T, F, E, T, E, E, F, T, E, F, F, E], [E, T, T, F, T, E, E, E, F, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3850 (And.intro z_3894 trivial))
    trivial

theorem n_233 : UpperZero (tf [E, T, T, F, E, T, E, F, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, F, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, F, E, T, E, F, F, E] [E, T, T, F, E, T, F, E, E, T, E, F, F, E] (by decide +kernel) n_115) [[E, T, E, F, T, T, E, F, E, T, E, F, F, E], [E, T, T, F, E, T, E, F, E, E, T, F, F, E]] [([E, T, T, F, E, E, T, F, E, T, E, F, F, E], [E, T, T, F, E, F, T, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3895 (And.intro z_3849 trivial))
    (And.intro n_119 trivial)

theorem n_234 : UpperZero (tf [E, T, F, E, T, T, E, F, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, F, E, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, F, E, T, E, F, F, E] [E, T, F, E, T, T, F, E, E, T, E, F, F, E] (by decide +kernel) n_89) [[E, E, F, T, T, T, E, F, E, T, E, F, F, E]] [([E, T, F, E, T, E, T, F, E, T, E, F, F, E], [E, T, F, E, T, F, T, E, E, T, E, F, F, E]), ([E, T, F, E, T, T, E, F, E, E, T, F, F, E], [E, T, F, E, T, T, F, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3896 trivial)
    (And.intro n_120 (And.intro n_144 trivial))

theorem n_235 : UpperZero (tf [E, T, F, E, T, T, E, E, F, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, E, F, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, E, F, T, E, F, F, E] [E, T, F, E, T, T, E, F, E, T, E, F, F, E] (by decide +kernel) n_234) [[E, E, F, T, T, T, E, E, F, T, E, F, F, E]] [([E, T, F, E, T, E, T, E, F, T, E, F, F, E], [E, T, F, E, T, E, T, F, E, T, E, F, F, E]), ([E, T, F, E, T, T, E, E, F, E, T, F, F, E], [E, T, F, E, T, T, E, F, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3897 trivial)
    (And.intro n_130 (And.intro n_145 trivial))

theorem n_236 : UpperZero (tf [E, T, T, F, E, T, F, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, E, E, T, F, F, E] [E, T, T, F, F, T, E, E, E, E, T, F, F, E] (by decide +kernel) n_114) [[E, T, T, F, E, E, F, T, E, E, T, F, F, E]] [([E, T, E, F, T, T, F, E, E, E, T, F, F, E], [E, T, F, E, T, T, F, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3187 trivial)
    (And.intro n_144 trivial)

theorem n_237 : UpperZero (tf [E, T, T, F, E, T, E, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, F, E, E, T, F, F, E] [E, T, T, F, E, T, F, E, E, E, T, F, F, E] (by decide +kernel) n_236) [] [([E, T, E, F, T, T, E, F, E, E, T, F, F, E], [E, T, F, E, T, T, E, F, E, E, T, F, F, E]), ([E, T, T, F, E, E, T, F, E, E, T, F, F, E], [E, T, T, F, E, F, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_145 (And.intro n_140 trivial))

theorem n_238 : UpperZero (tf [E, T, T, F, E, T, E, E, F, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, E, F, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, E, F, T, E, F, F, E] [E, T, T, F, E, T, E, F, E, T, E, F, F, E] (by decide +kernel) n_233) [] [([E, T, E, F, T, T, E, E, F, T, E, F, F, E], [E, T, F, E, T, T, E, E, F, T, E, F, F, E]), ([E, T, T, F, E, E, T, E, F, T, E, F, F, E], [E, T, T, F, E, E, T, F, E, T, E, F, F, E]), ([E, T, T, F, E, T, E, E, F, E, T, F, F, E], [E, T, T, F, E, T, E, F, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_235 (And.intro n_141 (And.intro n_237 trivial)))

theorem n_239 : UpperZero (tf [E, T, T, F, T, E, E, E, E, T, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, T, E, E, E, E, T, F, F, F, E] (lfZero_of_reply [E, T, T, F, T, E, E, E, E, T, F, F, F, E] [E, T, T, F, T, E, E, E, F, T, E, F, F, E] (by decide +kernel) n_232) [] [([E, T, T, F, E, T, E, E, E, T, F, F, F, E], [E, T, T, F, E, T, E, E, F, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_238 trivial)

theorem n_240 : UpperZero (tf [E, T, T, T, E, F, E, E, E, T, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, E, F, E, E, E, T, F, F, F, E] (lfZero_of_reply [E, T, T, T, E, F, E, E, E, T, F, F, F, E] [E, T, T, T, F, E, E, E, E, T, F, F, F, E] (by decide +kernel) n_217) [] [([E, T, T, E, T, F, E, E, E, T, F, F, F, E], [E, T, T, F, T, E, E, E, E, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_239 trivial)

theorem n_241 : UpperZero (tf [E, T, T, T, E, E, F, E, T, E, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, E, E, F, E, T, E, F, F, F, E] (lfZero_of_reply [E, T, T, T, E, E, F, E, T, E, F, F, F, E] [E, T, T, T, E, F, E, E, T, E, F, F, F, E] (by decide +kernel) n_216) [] [([E, T, T, E, T, E, F, E, T, E, F, F, F, E], [E, T, T, E, T, E, F, E, T, F, E, F, F, E]), ([E, T, T, T, E, E, F, E, E, T, F, F, F, E], [E, T, T, T, E, F, E, E, E, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_213 (And.intro n_240 trivial))

theorem n_242 : UpperZero (tf [E, T, T, T, E, E, T, F, E, E, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, E, E, T, F, E, E, F, F, F, E] (lfZero_of_mirror_dec [E, T, T, T, E, E, T, F, E, E, F, F, F, E] (by decide +kernel)) [] [([E, T, T, E, T, E, T, F, E, E, F, F, F, E], [E, T, T, E, T, E, T, F, E, F, E, F, F, E]), ([E, T, T, T, E, E, E, F, T, E, F, F, F, E], [E, T, T, T, E, E, F, E, T, E, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_214 (And.intro n_241 trivial))

theorem n_243 : UpperZero (tf [E, T, T, T, E, T, E, E, F, E, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, E, T, E, E, F, E, F, F, F, E] (lfZero_of_mirror_dec [E, T, T, T, E, T, E, E, F, E, F, F, F, E] (by decide +kernel)) [] [([E, T, T, E, T, T, E, E, F, E, F, F, F, E], [E, T, T, E, T, T, E, E, F, F, E, F, F, E]), ([E, T, T, T, E, E, T, E, F, E, F, F, F, E], [E, T, T, T, E, E, T, F, E, E, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_215 (And.intro n_242 trivial))

theorem n_244 : UpperZero (tf [E, T, T, T, T, E, E, E, E, F, F, F, F, E]) :=
  upperZero_of_pairs [E, T, T, T, T, E, E, E, E, F, F, F, F, E] (lfZero_of_mirror_dec [E, T, T, T, T, E, E, E, E, F, F, F, F, E] (by decide +kernel)) [] [([E, T, T, T, E, T, E, E, E, F, F, F, F, E], [E, T, T, T, E, T, E, E, F, E, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_243 trivial)

theorem n_245 : UpperZero (tf [T, E, E, T, E, T, T, F, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, E, T, T, F, F, E, F, E, E, F] (lfZero_of_mirror_dec [T, E, E, T, E, T, T, F, F, E, F, E, E, F] (by decide +kernel)) [[T, E, E, E, T, T, T, F, F, E, F, E, E, F]] [([E, T, E, T, E, T, T, F, F, E, F, E, E, F], [E, T, E, T, E, T, T, F, F, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3898 trivial)
    (And.intro n_0 trivial)

theorem n_246 : UpperZero (tf [T, E, E, T, E, F, T, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, E, F, T, F, T, E, F, E, E, F] (lfZero_of_mirror_dec [T, E, E, T, E, F, T, F, T, E, F, E, E, F] (by decide +kernel)) [[T, E, E, E, T, F, T, F, T, E, F, E, E, F], [T, E, E, T, E, F, T, F, E, T, F, E, E, F]] [([E, T, E, T, E, F, T, F, T, E, F, E, E, F], [E, T, E, T, E, F, T, F, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4141 (And.intro z_4267 trivial))
    (And.intro n_1 trivial)

theorem n_247 : UpperZero (tf [T, E, E, T, T, F, E, E, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, E, E, T, F, F, E, E, F] (lfZero_of_mirror_dec [T, E, E, T, T, F, E, E, T, F, F, E, E, F] (by decide +kernel)) [] [([E, T, E, T, T, F, E, E, T, F, F, E, E, F], [E, T, E, T, T, F, E, E, T, F, F, E, F, E]), ([T, E, E, T, E, F, T, E, T, F, F, E, E, F], [T, E, E, T, E, F, T, F, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_2 (And.intro n_246 trivial))

theorem n_248 : UpperZero (tf [T, E, E, T, F, E, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4407)) [[T, E, E, E, F, T, F, T, T, F, F, E, E, E]] [([E, T, E, T, F, E, F, T, T, F, F, E, E, E], [E, T, F, T, E, E, F, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4410 trivial)
    (And.intro n_10 trivial)

theorem n_249 : UpperZero (tf [E, F, T, F, E, T, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, F, T, F, E, T, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4412)) [[E, F, E, F, T, T, E, T, T, F, F, E, E, E], [E, F, T, F, E, E, T, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4415 (And.intro z_4416 trivial))
    trivial

theorem n_250 : UpperZero (tf [T, F, E, E, F, T, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, F, E, E, F, T, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4414)) [[T, F, E, E, F, E, T, T, T, F, F, E, E, E]] [([E, F, T, E, F, T, E, T, T, F, F, E, E, E], [E, F, T, F, E, T, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4417 trivial)
    (And.intro n_249 trivial)

theorem n_251 : UpperZero (tf [T, F, E, E, E, T, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, F, E, E, E, T, F, T, T, F, F, E, E, E] (lfZero_of_reply [T, F, E, E, E, T, F, T, T, F, F, E, E, E] [T, F, E, E, F, T, E, T, T, F, F, E, E, E] (by decide +kernel) n_250) [[E, F, T, E, E, T, F, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4408 trivial)
    trivial

theorem n_252 : UpperZero (tf [T, E, F, E, E, T, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, E, F, E, E, T, F, T, T, F, F, E, E, E] (lfZero_of_reply [T, E, F, E, E, T, F, T, T, F, F, E, E, E] [T, F, E, E, E, T, F, T, T, F, F, E, E, E] (by decide +kernel) n_251) [[E, T, F, E, E, T, F, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4405 trivial)
    trivial

theorem n_253 : UpperZero (tf [T, E, E, F, E, T, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, T, F, F, E, E, E] (lfZero_of_reply [T, E, E, F, E, T, F, T, T, F, F, E, E, E] [T, E, F, E, E, T, F, T, T, F, F, E, E, E] (by decide +kernel) n_252) [[E, T, E, F, E, T, F, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4409 trivial)
    trivial

theorem n_254 : UpperZero (tf [E, T, F, E, F, T, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, F, E, F, T, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1578)) [[E, E, F, T, F, T, E, T, T, F, F, E, E, E], [E, T, F, E, F, E, T, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4418 (And.intro z_1566 trivial))
    trivial

theorem n_255 : UpperZero (tf [E, T, F, E, E, T, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, T, F, F, E, E, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, T, F, F, E, E, E] [E, T, F, E, F, T, E, T, T, F, F, E, E, E] (by decide +kernel) n_254) [[E, E, F, T, E, T, F, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4420 trivial)
    trivial

theorem n_256 : UpperZero (tf [E, T, F, E, E, T, F, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, T, F, E, F, E, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, T, F, E, F, E, E] [E, T, F, E, E, T, F, T, T, F, F, E, E, E] (by decide +kernel) n_255) [[E, E, F, T, E, T, F, T, T, F, E, F, E, E]] [([E, T, F, E, E, T, F, T, E, F, T, F, E, E], [E, T, F, E, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4422 trivial)
    (And.intro n_156 trivial)

theorem n_257 : UpperZero (tf [T, E, E, F, E, T, F, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4303)) [[T, E, E, F, E, T, F, E, F, T, T, F, E, E], [T, E, E, F, E, T, F, T, F, E, E, F, T, E]] [([E, T, E, F, E, T, F, T, F, E, T, F, E, E], [E, T, F, E, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4458 (And.intro z_4460 trivial))
    (And.intro n_156 trivial)

theorem n_258 : UpperZero (tf [T, E, E, F, E, T, F, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, T, F, E, F, E, E] (lfZero_of_reply [T, E, E, F, E, T, F, T, T, F, E, F, E, E] [T, E, E, F, E, T, F, T, T, F, F, E, E, E] (by decide +kernel) n_253) [] [([E, T, E, F, E, T, F, T, T, F, E, F, E, E], [E, T, F, E, E, T, F, T, T, F, E, F, E, E]), ([T, E, E, F, E, T, F, T, E, F, T, F, E, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_256 (And.intro n_257 trivial))

theorem n_259 : UpperZero (tf [T, E, E, T, F, E, F, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4396)) [[T, E, E, T, F, E, F, E, F, T, T, F, E, E], [T, E, E, T, F, E, F, T, F, E, E, F, T, E]] [([E, T, E, T, F, E, F, T, F, E, T, F, E, E], [E, T, F, T, E, E, F, T, F, E, T, F, E, E]), ([T, E, E, E, F, T, F, T, F, E, T, F, E, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4507 (And.intro z_4527 trivial))
    (And.intro n_11 (And.intro n_257 trivial))

theorem n_260 : UpperZero (tf [T, E, E, T, F, E, F, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, T, F, E, F, E, E] (lfZero_of_reply [T, E, E, T, F, E, F, T, T, F, E, F, E, E] [T, E, E, T, F, E, F, T, T, F, F, E, E, E] (by decide +kernel) n_248) [] [([E, T, E, T, F, E, F, T, T, F, E, F, E, E], [E, T, F, T, E, E, F, T, T, F, E, F, E, E]), ([T, E, E, E, F, T, F, T, T, F, E, F, E, E], [T, E, E, F, E, T, F, T, T, F, E, F, E, E]), ([T, E, E, T, F, E, F, T, E, F, T, F, E, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_12 (And.intro n_258 (And.intro n_259 trivial)))

theorem n_261 : UpperZero (tf [T, E, E, T, F, T, F, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, F, E, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4400)) [[T, E, E, T, F, T, F, F, E, E, E, E, F, T]] [([E, T, E, T, F, T, F, F, E, E, E, T, F, E], [E, T, F, T, E, T, F, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4528 trivial)
    (And.intro n_13 trivial)

theorem n_262 : UpperZero (tf [T, E, E, T, F, T, F, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, E, F, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4401)) [] [([E, T, E, T, F, T, F, E, F, E, T, E, F, E], [E, T, F, T, E, T, F, E, F, E, T, E, F, E]), ([T, E, E, T, F, E, F, T, F, E, T, E, F, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E]), ([T, E, E, T, F, T, F, E, F, E, E, T, F, E], [T, E, E, T, F, T, F, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_14 (And.intro n_259 (And.intro n_261 trivial)))

theorem n_263 : UpperZero (tf [T, E, E, T, F, T, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4402)) [] [([E, T, E, T, F, T, F, E, T, F, E, E, F, E], [E, T, F, T, E, T, F, E, T, F, E, E, F, E]), ([T, E, E, T, F, E, F, T, T, F, E, E, F, E], [T, E, E, T, F, E, F, T, T, F, E, F, E, E]), ([T, E, E, T, F, T, F, E, E, F, T, E, F, E], [T, E, E, T, F, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_15 (And.intro n_260 (And.intro n_262 trivial)))

theorem n_264 : UpperZero (tf [T, E, E, T, F, T, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, E, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, T, F, T, F, E, T, F, E, E, E, F] [T, E, E, T, F, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_263) [[E, T, E, T, F, T, F, E, T, F, E, E, E, F], [T, E, E, T, F, E, F, T, T, F, E, E, E, F], [T, E, E, T, F, T, F, E, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4536 (And.intro z_4584 (And.intro z_4613 trivial)))
    trivial

theorem n_265 : UpperZero (tf [E, T, F, T, E, E, F, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, T, F, E, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, F, T, T, F, E, E, F, E] [E, T, F, T, E, E, F, T, T, F, E, F, E, E] (by decide +kernel) n_12) [] [([E, T, F, E, T, E, F, T, T, F, E, E, F, E], [E, T, F, E, T, F, E, T, T, F, E, E, F, E]), ([E, T, F, T, E, E, F, T, E, F, T, E, F, E], [E, T, F, T, E, E, F, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_18 (And.intro n_185 trivial))

theorem n_266 : UpperZero (tf [E, T, F, E, T, F, E, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, F, E, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, F, E, E, E, F] [E, T, F, E, T, F, E, T, T, F, E, E, F, E] (by decide +kernel) n_18) [[E, E, F, T, T, F, E, T, T, F, E, E, E, F], [E, T, F, E, E, F, T, T, T, F, E, E, E, F]] [([E, T, F, E, T, F, E, T, E, F, T, E, E, F], [E, T, F, E, T, F, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4617 (And.intro z_4618 trivial))
    (And.intro n_85 trivial)

theorem n_267 : UpperZero (tf [E, T, F, T, E, E, F, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, T, F, E, E, E, F] (lfZero_of_reply [E, T, F, T, E, E, F, T, T, F, E, E, E, F] [E, T, F, T, E, E, F, T, T, F, E, E, F, E] (by decide +kernel) n_265) [] [([E, T, F, E, T, E, F, T, T, F, E, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([E, T, F, T, E, E, F, T, E, F, T, E, E, F], [E, T, F, T, E, E, F, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_266 (And.intro n_186 trivial))

theorem n_268 : UpperZero (tf [E, T, F, T, E, T, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, T, E, F, E, E, F] (lfZero_of_reply [E, T, F, T, E, T, F, E, T, E, F, E, E, F] [E, T, F, T, E, T, F, E, T, E, F, E, F, E] (by decide +kernel) n_16) [] [([E, T, F, E, T, T, F, E, T, E, F, E, E, F], [E, T, F, E, T, T, F, E, T, E, F, E, F, E]), ([E, T, F, T, E, E, F, T, T, E, F, E, E, F], [E, T, F, T, E, E, F, T, T, F, E, E, E, F]), ([E, T, F, T, E, T, F, E, E, T, F, E, E, F], [E, T, F, T, E, T, F, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_23 (And.intro n_267 (And.intro n_38 trivial)))

theorem n_269 : UpperZero (tf [T, E, E, T, F, E, F, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, T, F, E, E, F, E] (lfZero_of_reply [T, E, E, T, F, E, F, T, T, F, E, E, F, E] [T, E, E, T, F, E, F, T, T, F, E, F, E, E] (by decide +kernel) n_260) [[T, E, E, E, F, T, F, T, T, F, E, E, F, E], [T, E, E, T, F, E, F, T, E, F, T, E, F, E]] [([E, T, E, T, F, E, F, T, T, F, E, E, F, E], [E, T, F, T, E, E, F, T, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4654 (And.intro z_4705 trivial))
    (And.intro n_265 trivial)

theorem n_270 : UpperZero (tf [T, E, E, F, E, T, F, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, T, F, E, E, F, E] (lfZero_of_reply [T, E, E, F, E, T, F, T, T, F, E, E, F, E] [T, E, E, F, E, T, F, T, T, F, E, F, E, E] (by decide +kernel) n_258) [[E, T, E, F, E, T, F, T, T, F, E, E, F, E], [T, E, E, F, E, T, F, T, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4624 (And.intro z_4653 trivial))
    trivial

theorem n_271 : UpperZero (tf [E, T, F, E, E, T, F, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, T, F, E, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, T, T, F, E, E, F, E] [E, T, F, E, E, T, F, T, T, F, E, F, E, E] (by decide +kernel) n_256) [[E, E, F, T, E, T, F, T, T, F, E, E, F, E]] [([E, T, F, E, E, T, F, T, E, F, T, E, F, E], [E, T, F, E, E, T, F, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4706 trivial)
    (And.intro n_157 trivial)

theorem n_272 : UpperZero (tf [E, T, F, E, E, T, F, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, T, F, E, E, E, F] (lfZero_of_reply [E, T, F, E, E, T, F, T, T, F, E, E, E, F] [E, T, F, E, E, T, F, T, T, F, E, E, F, E] (by decide +kernel) n_271) [[E, E, F, T, E, T, F, T, T, F, E, E, E, F]] [([E, T, F, E, E, T, F, T, E, F, T, E, E, F], [E, T, F, E, E, T, F, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4708 trivial)
    (And.intro n_159 trivial)

theorem n_273 : UpperZero (tf [E, T, E, F, E, T, F, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, F, E, T, F, T, F, E, T, E, F, E] (lfZero_of_mirror_dec [E, T, E, F, E, T, F, T, F, E, T, E, F, E] (by decide +kernel)) [[E, T, E, F, E, T, F, E, F, T, T, E, F, E]] [([E, E, T, F, E, T, F, T, F, E, T, E, F, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E]), ([E, T, E, F, E, T, F, T, F, E, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4711 trivial)
    (And.intro n_195 (And.intro n_158 trivial))

theorem n_274 : UpperZero (tf [T, E, E, F, E, T, F, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, F, E, T, E, E, F] (lfZero_of_mirror_dec [T, E, E, F, E, T, F, T, F, E, T, E, E, F] (by decide +kernel)) [[T, E, E, F, E, T, F, E, F, T, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, E, T, E, F]] [([E, T, E, F, E, T, F, T, F, E, T, E, E, F], [E, T, E, F, E, T, F, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4738 (And.intro z_4740 trivial))
    (And.intro n_273 trivial)

theorem n_275 : UpperZero (tf [T, E, E, F, E, T, F, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, F, E, T, F, T, T, F, E, E, E, F] [T, E, E, F, E, T, F, T, T, F, E, E, F, E] (by decide +kernel) n_270) [] [([E, T, E, F, E, T, F, T, T, F, E, E, E, F], [E, T, F, E, E, T, F, T, T, F, E, E, E, F]), ([T, E, E, F, E, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_272 (And.intro n_274 trivial))

theorem n_276 : UpperZero (tf [T, E, E, T, F, E, F, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, F, E, T, E, F, E] (lfZero_of_reply [T, E, E, T, F, E, F, T, F, E, T, E, F, E] [T, E, E, T, F, E, F, T, F, E, T, F, E, E] (by decide +kernel) n_259) [[T, E, E, E, F, T, F, T, F, E, T, E, F, E], [T, E, E, T, F, E, F, E, F, T, T, E, F, E], [T, E, E, T, F, E, F, T, F, E, E, T, F, E]] [([E, T, E, T, F, E, F, T, F, E, T, E, F, E], [E, T, F, T, E, E, F, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4744 (And.intro z_4745 (And.intro z_4704 trivial)))
    (And.intro n_185 trivial)

theorem n_277 : UpperZero (tf [E, T, F, E, T, F, E, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, F, E, T, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, F, E, T, E, E, F] [E, T, F, E, T, F, E, T, F, E, T, E, F, E] (by decide +kernel) n_84) [[E, E, F, T, T, F, E, T, F, E, T, E, E, F], [E, T, F, E, E, F, T, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, E, F, T, T, E, E, F]] [([E, T, F, E, T, F, E, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4752 (And.intro z_4757 (And.intro z_4758 trivial)))
    (And.intro n_34 trivial)

theorem n_278 : UpperZero (tf [E, T, F, T, E, E, F, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, F, E, T, E, E, F] (lfZero_of_reply [E, T, F, T, E, E, F, T, F, E, T, E, E, F] [E, T, F, T, E, E, F, T, F, E, T, E, F, E] (by decide +kernel) n_185) [[E, T, F, T, E, E, F, E, F, T, T, E, E, F]] [([E, T, F, E, T, E, F, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, T, E, E, F, T, F, E, E, T, E, F], [E, T, F, T, E, E, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4759 trivial)
    (And.intro n_277 (And.intro n_36 trivial))

theorem n_279 : UpperZero (tf [T, E, E, T, F, E, F, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, F, E, T, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, F, T, F, E, T, E, E, F] [T, E, E, T, F, E, F, T, F, E, T, E, F, E] (by decide +kernel) n_276) [[T, E, E, T, F, E, F, E, F, T, T, E, E, F], [T, E, E, T, F, E, F, T, F, E, E, T, E, F]] [([E, T, E, T, F, E, F, T, F, E, T, E, E, F], [E, T, F, T, E, E, F, T, F, E, T, E, E, F]), ([T, E, E, E, F, T, F, T, F, E, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4778 (And.intro z_4781 trivial))
    (And.intro n_278 (And.intro n_274 trivial))

theorem n_280 : UpperZero (tf [T, E, E, T, F, E, F, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, F, T, T, F, E, E, E, F] [T, E, E, T, F, E, F, T, T, F, E, E, F, E] (by decide +kernel) n_269) [] [([E, T, E, T, F, E, F, T, T, F, E, E, E, F], [E, T, F, T, E, E, F, T, T, F, E, E, E, F]), ([T, E, E, E, F, T, F, T, T, F, E, E, E, F], [T, E, E, F, E, T, F, T, T, F, E, E, E, F]), ([T, E, E, T, F, E, F, T, E, F, T, E, E, F], [T, E, E, T, F, E, F, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_267 (And.intro n_275 (And.intro n_279 trivial)))

theorem n_281 : UpperZero (tf [E, T, F, T, E, T, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, F, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4782)) [] [([E, T, F, E, T, T, F, E, F, T, E, E, E, F], [E, T, F, E, T, T, F, E, F, T, E, E, F, E]), ([E, T, F, T, E, E, F, T, F, T, E, E, E, F], [E, T, F, T, E, E, F, T, F, T, E, E, F, E]), ([E, T, F, T, E, T, F, E, F, E, T, E, E, F], [E, T, F, T, E, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_22 (And.intro n_30 (And.intro n_14 trivial)))

theorem n_282 : UpperZero (tf [E, T, F, E, E, T, F, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2974)) [[E, E, F, T, E, T, F, T, F, T, E, E, F, E]] [([E, T, F, E, E, T, F, T, F, E, T, E, F, E], [E, T, F, E, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4787 trivial)
    (And.intro n_156 trivial)

theorem n_283 : UpperZero (tf [T, E, E, F, E, T, F, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4783)) [] [([E, T, E, F, E, T, F, T, F, T, E, E, F, E], [E, T, F, E, E, T, F, T, F, T, E, E, F, E]), ([T, E, E, F, E, T, F, T, F, E, T, E, F, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_282 (And.intro n_257 trivial))

theorem n_284 : UpperZero (tf [T, E, E, T, F, E, F, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4784)) [] [([E, T, E, T, F, E, F, T, F, T, E, E, F, E], [E, T, F, T, E, E, F, T, F, T, E, E, F, E]), ([T, E, E, E, F, T, F, T, F, T, E, E, F, E], [T, E, E, F, E, T, F, T, F, T, E, E, F, E]), ([T, E, E, T, F, E, F, T, F, E, T, E, F, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_30 (And.intro n_283 (And.intro n_259 trivial)))

theorem n_285 : UpperZero (tf [T, E, E, T, F, T, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, E, F, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4785)) [] [([E, T, E, T, F, T, F, E, F, T, E, E, E, F], [E, T, F, T, E, T, F, E, F, T, E, E, E, F]), ([T, E, E, T, F, E, F, T, F, T, E, E, E, F], [T, E, E, T, F, E, F, T, F, T, E, E, F, E]), ([T, E, E, T, F, T, F, E, F, E, T, E, E, F], [T, E, E, T, F, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_281 (And.intro n_284 (And.intro n_262 trivial)))

theorem n_286 : UpperZero (tf [T, E, E, T, F, T, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, T, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, T, F, T, F, E, T, E, F, E, E, F] [T, E, E, T, F, T, F, E, T, F, E, E, E, F] (by decide +kernel) n_264) [] [([E, T, E, T, F, T, F, E, T, E, F, E, E, F], [E, T, F, T, E, T, F, E, T, E, F, E, E, F]), ([T, E, E, T, F, E, F, T, T, E, F, E, E, F], [T, E, E, T, F, E, F, T, T, F, E, E, E, F]), ([T, E, E, T, F, T, F, E, E, T, F, E, E, F], [T, E, E, T, F, T, F, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_268 (And.intro n_280 (And.intro n_285 trivial)))

theorem n_287 : UpperZero (tf [T, E, E, T, F, T, E, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, T, E, F, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, T, F, T, E, F, T, E, F, E, E, F] [T, E, E, T, F, T, F, E, T, E, F, E, E, F] (by decide +kernel) n_286) [[E, T, E, T, F, T, E, F, T, E, F, E, E, F], [T, E, E, T, F, E, T, F, T, E, F, E, E, F], [T, E, E, T, F, T, E, F, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4815 (And.intro z_4885 (And.intro z_4922 trivial)))
    trivial

theorem n_288 : UpperZero (tf [T, E, E, F, E, T, F, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4630)) [[T, E, E, F, E, E, F, T, T, F, T, F, E, E], [T, E, E, F, E, T, F, E, T, F, E, F, T, E]] [([E, T, E, F, E, T, F, E, T, F, T, F, E, E], [E, T, F, E, E, T, F, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4975 (And.intro z_4978 trivial))
    (And.intro n_125 trivial)

theorem n_289 : UpperZero (tf [T, E, E, T, F, E, F, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4677)) [[T, E, E, T, F, E, F, E, T, F, E, F, T, E]] [([E, T, E, T, F, E, F, E, T, F, T, F, E, E], [E, T, F, T, E, E, F, E, T, F, T, F, E, E]), ([T, E, E, E, F, T, F, E, T, F, T, F, E, E], [T, E, E, F, E, T, F, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4998 trivial)
    (And.intro n_27 (And.intro n_288 trivial))

theorem n_290 : UpperZero (tf [T, E, E, T, F, E, T, F, E, F, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4935)) [[T, E, E, E, F, T, T, F, E, F, T, F, E, E], [T, E, E, T, F, E, T, F, E, F, E, F, T, E]] [([E, T, E, T, F, E, T, F, E, F, T, F, E, E], [E, T, F, T, E, E, T, F, E, F, T, F, E, E]), ([T, E, E, T, F, E, E, F, T, F, T, F, E, E], [T, E, E, T, F, E, F, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4970 (And.intro z_5003 trivial))
    (And.intro n_28 (And.intro n_289 trivial))

theorem n_291 : UpperZero (tf [T, E, E, T, F, E, T, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4936)) [[T, E, E, E, F, T, T, F, T, F, E, E, F, E]] [([E, T, E, T, F, E, T, F, T, F, E, E, F, E], [E, T, F, T, E, E, T, F, T, F, E, E, F, E]), ([T, E, E, T, F, E, T, F, E, F, T, E, F, E], [T, E, E, T, F, E, T, F, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4961 trivial)
    (And.intro n_29 (And.intro n_290 trivial))

theorem n_292 : UpperZero (tf [T, E, E, T, F, E, T, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, T, F, T, F, E, E, E, F] [T, E, E, T, F, E, T, F, T, F, E, E, F, E] (by decide +kernel) n_291) [[E, T, E, T, F, E, T, F, T, F, E, E, E, F], [T, E, E, E, F, T, T, F, T, F, E, E, E, F], [T, E, E, T, F, E, T, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5012 (And.intro z_5016 (And.intro z_5020 trivial)))
    trivial

theorem n_293 : UpperZero (tf [T, E, E, F, E, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4870)) [[T, E, E, F, E, E, F, T, T, F, E, T, F, E], [T, E, E, F, E, T, F, E, E, F, T, T, F, E], [T, E, E, F, E, T, F, E, T, F, E, E, F, T]] [([E, T, E, F, E, T, F, E, T, F, E, T, F, E], [E, T, F, E, E, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5204 (And.intro z_5206 (And.intro z_5207 trivial)))
    (And.intro n_200 trivial)

theorem n_294 : UpperZero (tf [T, E, E, T, F, E, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4879)) [[T, E, E, T, F, E, F, E, E, F, T, T, F, E], [T, E, E, T, F, E, F, E, T, F, E, E, F, T]] [([E, T, E, T, F, E, F, E, T, F, E, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, T, F, E]), ([T, E, E, E, F, T, F, E, T, F, E, T, F, E], [T, E, E, F, E, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5215 (And.intro z_5216 trivial))
    (And.intro n_45 (And.intro n_293 trivial))

theorem n_295 : UpperZero (tf [T, E, E, T, F, E, T, F, E, F, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4883)) [[T, E, E, E, F, T, T, F, E, F, E, T, F, E], [T, E, E, T, F, E, T, F, E, F, E, E, F, T]] [([E, T, E, T, F, E, T, F, E, F, E, T, F, E], [E, T, F, T, E, E, T, F, E, F, E, T, F, E]), ([T, E, E, T, F, E, E, F, T, F, E, T, F, E], [T, E, E, T, F, E, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5199 (And.intro z_5217 trivial))
    (And.intro n_46 (And.intro n_294 trivial))

theorem n_296 : UpperZero (tf [T, E, E, T, F, E, T, F, E, T, F, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4884)) [[T, E, E, E, F, T, T, F, E, T, F, E, F, E], [T, E, E, T, F, E, E, F, T, T, F, E, F, E]] [([E, T, E, T, F, E, T, F, E, T, F, E, F, E], [E, T, F, T, E, E, T, F, E, T, F, E, F, E]), ([T, E, E, T, F, E, T, F, E, E, F, T, F, E], [T, E, E, T, F, E, T, F, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5121 (And.intro z_5175 trivial))
    (And.intro n_47 (And.intro n_295 trivial))

theorem n_297 : UpperZero (tf [T, E, E, T, F, E, T, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, T, F, T, E, F, E, E, F] [T, E, E, T, F, E, T, F, T, F, E, E, E, F] (by decide +kernel) n_292) [[T, E, E, E, F, T, T, F, T, E, F, E, E, F]] [([E, T, E, T, F, E, T, F, T, E, F, E, E, F], [E, T, E, T, F, E, T, F, T, E, F, E, F, E]), ([T, E, E, T, F, E, T, F, E, T, F, E, E, F], [T, E, E, T, F, E, T, F, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5109 trivial)
    (And.intro n_48 (And.intro n_296 trivial))

theorem n_298 : UpperZero (tf [T, E, E, T, F, T, E, E, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, T, E, E, T, F, F, E, E, F] (lfZero_of_reply [T, E, E, T, F, T, E, E, T, F, F, E, E, F] [T, E, E, T, F, T, E, F, T, E, F, E, E, F] (by decide +kernel) n_287) [] [([E, T, E, T, F, T, E, E, T, F, F, E, E, F], [E, T, E, T, F, T, E, E, T, F, F, E, F, E]), ([T, E, E, T, F, E, T, E, T, F, F, E, E, F], [T, E, E, T, F, E, T, F, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_49 (And.intro n_297 trivial))

theorem n_299 : UpperZero (tf [T, E, E, T, T, E, F, E, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, E, F, E, T, F, F, E, E, F] (lfZero_of_reply [T, E, E, T, T, E, F, E, T, F, F, E, E, F] [T, E, E, T, T, F, E, E, T, F, F, E, E, F] (by decide +kernel) n_247) [] [([E, T, E, T, T, E, F, E, T, F, F, E, E, F], [E, T, E, T, T, E, F, E, T, F, F, E, F, E]), ([T, E, E, T, E, T, F, E, T, F, F, E, E, F], [T, E, E, T, F, T, E, E, T, F, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_50 (And.intro n_298 trivial))

theorem n_300 : UpperZero (tf [T, E, E, T, T, E, T, F, E, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, E, T, F, E, F, F, E, E, F] (lfZero_of_mirror_dec [T, E, E, T, T, E, T, F, E, F, F, E, E, F] (by decide +kernel)) [] [([E, T, E, T, T, E, T, F, E, F, F, E, E, F], [E, T, E, T, T, E, T, F, E, F, F, E, F, E]), ([T, E, E, T, E, T, T, F, E, F, F, E, E, F], [T, E, E, T, E, T, T, F, F, E, F, E, E, F]), ([T, E, E, T, T, E, E, F, T, F, F, E, E, F], [T, E, E, T, T, E, F, E, T, F, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_51 (And.intro n_245 (And.intro n_299 trivial)))

theorem n_301 : UpperZero (tf [T, E, E, T, T, T, E, E, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, T, E, E, F, F, F, E, E, F] (lfZero_of_mirror_dec [T, E, E, T, T, T, E, E, F, F, F, E, E, F] (by decide +kernel)) [] [([E, T, E, T, T, T, E, E, F, F, F, E, E, F], [E, T, E, T, T, T, E, E, F, F, F, E, F, E]), ([T, E, E, T, T, E, T, E, F, F, F, E, E, F], [T, E, E, T, T, E, T, F, E, F, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_52 (And.intro n_300 trivial))

theorem n_302 : UpperZero (tf [T, E, T, E, E, T, T, F, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, E, T, T, F, F, E, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, E, T, T, F, F, E, E, F, E, F] (by decide +kernel)) [] [([E, T, T, E, E, T, T, F, F, E, E, F, E, F], [E, T, T, E, E, T, T, F, F, E, E, F, F, E]), ([T, E, E, T, E, T, T, F, F, E, E, F, E, F], [T, E, E, T, E, T, T, F, F, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_53 (And.intro n_245 trivial))

theorem n_303 : UpperZero (tf [T, E, T, E, E, F, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, E, F, T, F, T, E, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, E, F, T, F, T, E, E, F, E, F] (by decide +kernel)) [[T, E, T, E, E, F, T, F, E, T, E, F, E, F]] [([E, T, T, E, E, F, T, F, T, E, E, F, E, F], [E, T, T, E, E, F, T, F, T, E, E, F, F, E]), ([T, E, E, T, E, F, T, F, T, E, E, F, E, F], [T, E, E, T, E, F, T, F, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5316 trivial)
    (And.intro n_54 (And.intro n_246 trivial))

theorem n_304 : UpperZero (tf [T, E, T, E, T, F, E, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, F, E, E, T, F, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, T, F, E, E, T, F, E, F, E, F] (by decide +kernel)) [[T, E, T, E, T, F, E, E, E, F, T, F, E, F]] [([E, T, T, E, T, F, E, E, T, F, E, F, E, F], [E, T, T, E, T, F, E, E, T, F, E, F, F, E]), ([T, E, E, T, T, F, E, E, T, F, E, F, E, F], [T, E, E, T, T, F, E, E, T, F, F, E, E, F]), ([T, E, T, E, E, F, T, E, T, F, E, F, E, F], [T, E, T, E, E, F, T, F, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5497 trivial)
    (And.intro n_55 (And.intro n_247 (And.intro n_303 trivial)))

theorem n_305 : UpperZero (tf [T, E, E, F, T, T, F, E, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5596)) [[T, E, E, F, T, E, F, T, T, F, F, E, E, E]] [([E, T, E, F, T, T, F, E, T, F, F, E, E, E], [E, T, F, E, T, T, F, E, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5598 trivial)
    (And.intro n_3 trivial)

theorem n_306 : UpperZero (tf [T, E, E, F, T, F, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5595)) [[T, E, E, F, E, F, T, T, T, F, F, E, E, E]] [([E, T, E, F, T, F, E, T, T, F, F, E, E, E], [E, T, F, E, T, F, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5599 trivial)
    (And.intro n_4 trivial)

theorem n_307 : UpperZero (tf [T, E, E, F, T, F, E, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5506)) [[T, E, E, F, E, F, T, T, F, E, T, F, E, E], [T, E, E, F, T, F, E, E, F, T, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, E, F, T, E]] [([E, T, E, F, T, F, E, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5604 (And.intro z_5606 (And.intro z_5608 trivial)))
    (And.intro n_5 trivial)

theorem n_308 : UpperZero (tf [T, E, E, F, T, F, E, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, F, E, F, E, E] (lfZero_of_reply [T, E, E, F, T, F, E, T, T, F, E, F, E, E] [T, E, E, F, T, F, E, T, T, F, F, E, E, E] (by decide +kernel) n_306) [[T, E, E, F, E, F, T, T, T, F, E, F, E, E]] [([E, T, E, F, T, F, E, T, T, F, E, F, E, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, T, F, E, T, E, F, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5605 trivial)
    (And.intro n_6 (And.intro n_307 trivial))

theorem n_309 : UpperZero (tf [T, E, E, F, T, T, F, F, E, E, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, F, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5612)) [[T, E, E, F, T, T, F, F, E, E, E, F, T, E]] [([E, T, E, F, T, T, F, F, E, E, T, F, E, E], [E, T, F, E, T, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5614 trivial)
    (And.intro n_7 trivial)

theorem n_310 : UpperZero (tf [T, E, E, F, T, T, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, F, E, T, F, E, E] (lfZero_of_reply [T, E, E, F, T, T, F, E, F, E, T, F, E, E] [T, E, E, F, T, T, F, F, E, E, T, F, E, E] (by decide +kernel) n_309) [[T, E, E, F, T, T, F, E, F, E, E, F, T, E]] [([E, T, E, F, T, T, F, E, F, E, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E]), ([T, E, E, F, T, E, F, T, F, E, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5616 trivial)
    (And.intro n_8 (And.intro n_307 trivial))

theorem n_311 : UpperZero (tf [T, E, E, F, T, T, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, T, F, E, F, E, E] (lfZero_of_reply [T, E, E, F, T, T, F, E, T, F, E, F, E, E] [T, E, E, F, T, T, F, E, T, F, F, E, E, E] (by decide +kernel) n_305) [] [([E, T, E, F, T, T, F, E, T, F, E, F, E, E], [E, T, F, E, T, T, F, E, T, F, E, F, E, E]), ([T, E, E, F, T, E, F, T, T, F, E, F, E, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, T, T, F, E, E, F, T, F, E, E], [T, E, E, F, T, T, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_9 (And.intro n_308 (And.intro n_310 trivial)))

theorem n_312 : UpperZero (tf [T, E, T, F, F, E, E, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5549)) [[T, E, T, F, F, E, E, E, T, F, E, F, T, E]] [([E, T, T, F, F, E, E, E, T, F, T, F, E, E], [E, T, T, F, F, E, E, F, T, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5673 trivial)
    (And.intro n_101 trivial)

theorem n_313 : UpperZero (tf [T, E, T, F, F, E, E, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5582)) [[E, T, T, F, F, E, E, T, F, E, E, T, F, E], [T, E, T, F, F, E, E, E, F, T, E, T, F, E], [T, E, T, F, F, E, E, T, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3060 (And.intro z_5693 (And.intro z_5694 trivial)))
    trivial

theorem n_314 : UpperZero (tf [T, E, T, F, F, E, E, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, E, F, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5583)) [] [([E, T, T, F, F, E, E, T, E, F, T, E, F, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E]), ([T, E, T, F, F, E, E, E, T, F, T, E, F, E], [T, E, T, F, F, E, E, E, T, F, T, F, E, E]), ([T, E, T, F, F, E, E, T, E, F, E, T, F, E], [T, E, T, F, F, E, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_60 (And.intro n_312 (And.intro n_313 trivial)))

theorem n_315 : UpperZero (tf [T, E, T, F, E, F, E, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, T, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5584)) [] [([E, T, T, F, E, F, E, T, T, F, E, E, F, E], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([T, E, E, F, T, F, E, T, T, F, E, E, F, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, T, F, E, F, E, T, E, F, T, E, F, E], [T, E, T, F, F, E, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_67 (And.intro n_308 (And.intro n_314 trivial)))

theorem n_316 : UpperZero (tf [T, E, T, F, E, F, E, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, T, F, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5586)) [[T, E, T, F, E, F, E, E, F, T, T, E, F, E]] [([E, T, T, F, E, F, E, T, F, E, T, E, F, E], [E, T, T, F, E, F, E, T, F, E, T, F, E, E]), ([T, E, E, F, T, F, E, T, F, E, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E]), ([T, E, T, F, E, F, E, T, F, E, E, T, F, E], [T, E, T, F, F, E, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5695 trivial)
    (And.intro n_63 (And.intro n_307 (And.intro n_313 trivial)))

theorem n_317 : UpperZero (tf [T, E, T, F, E, T, F, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, F, E, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5591)) [[T, E, E, F, T, T, F, F, E, E, E, T, F, E], [T, E, T, F, E, T, F, F, E, E, E, E, F, T]] [([E, T, T, F, E, T, F, F, E, E, E, T, F, E], [E, T, T, F, F, T, E, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5697 (And.intro z_5698 trivial))
    (And.intro n_111 trivial)

theorem n_318 : UpperZero (tf [T, E, T, F, E, T, F, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, F, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5592)) [] [([E, T, T, F, E, T, F, E, F, E, T, E, F, E], [E, T, T, F, F, T, E, E, F, E, T, E, F, E]), ([T, E, E, F, T, T, F, E, F, E, T, E, F, E], [T, E, E, F, T, T, F, E, F, E, T, F, E, E]), ([T, E, T, F, E, E, F, T, F, E, T, E, F, E], [T, E, T, F, E, F, E, T, F, E, T, E, F, E]), ([T, E, T, F, E, T, F, E, F, E, E, T, F, E], [T, E, T, F, E, T, F, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_112 (And.intro n_310 (And.intro n_316 (And.intro n_317 trivial))))

theorem n_319 : UpperZero (tf [T, E, T, F, E, T, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5593)) [] [([E, T, T, F, E, T, F, E, T, F, E, E, F, E], [E, T, T, F, E, T, F, E, T, F, E, F, E, E]), ([T, E, E, F, T, T, F, E, T, F, E, E, F, E], [T, E, E, F, T, T, F, E, T, F, E, F, E, E]), ([T, E, T, F, E, E, F, T, T, F, E, E, F, E], [T, E, T, F, E, F, E, T, T, F, E, E, F, E]), ([T, E, T, F, E, T, F, E, E, F, T, E, F, E], [T, E, T, F, E, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_65 (And.intro n_311 (And.intro n_315 (And.intro n_318 trivial))))

theorem n_320 : UpperZero (tf [T, E, T, F, E, T, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, F, E, E, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, T, F, E, E, E, F] [T, E, T, F, E, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_319) [[T, E, E, F, T, T, F, E, T, F, E, E, E, F], [T, E, T, F, E, E, F, T, T, F, E, E, E, F], [T, E, T, F, E, T, F, E, E, F, T, E, E, F]] [([E, T, T, F, E, T, F, E, T, F, E, E, E, F], [E, T, T, F, E, T, F, E, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5707 (And.intro z_5740 (And.intro z_5747 trivial)))
    (And.intro n_66 trivial)

theorem n_321 : UpperZero (tf [T, E, E, F, T, T, F, F, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, F, T, E, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5757)) [[E, T, E, F, T, T, F, F, T, E, E, E, E, F], [T, E, E, F, T, T, F, F, E, T, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5767 (And.intro z_5769 trivial))
    trivial

theorem n_322 : UpperZero (tf [E, T, F, E, T, T, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, F, E, E, E, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, F, E, E, E, F] [E, T, F, E, T, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_17) [[E, E, F, T, T, T, F, E, T, F, E, E, E, F]] [([E, T, F, E, T, E, F, T, T, F, E, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([E, T, F, E, T, T, F, E, E, F, T, E, E, F], [E, T, F, E, T, T, F, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5770 trivial)
    (And.intro n_266 (And.intro n_88 trivial))

theorem n_323 : UpperZero (tf [T, E, E, F, T, F, E, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, F, E, E, F, E] (lfZero_of_reply [T, E, E, F, T, F, E, T, T, F, E, E, F, E] [T, E, E, F, T, F, E, T, T, F, E, F, E, E] (by decide +kernel) n_308) [[T, E, E, F, E, F, T, T, T, F, E, E, F, E], [T, E, E, F, T, F, E, T, E, F, T, E, F, E]] [([E, T, E, F, T, F, E, T, T, F, E, E, F, E], [E, T, F, E, T, F, E, T, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5776 (And.intro z_5790 trivial))
    (And.intro n_18 trivial)

theorem n_324 : UpperZero (tf [T, E, E, F, T, F, E, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, E, T, E, F, E] (lfZero_of_reply [T, E, E, F, T, F, E, T, F, E, T, E, F, E] [T, E, E, F, T, F, E, T, F, E, T, F, E, E] (by decide +kernel) n_307) [[T, E, E, F, E, F, T, T, F, E, T, E, F, E], [T, E, E, F, T, F, E, E, F, T, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, E, T, F, E]] [([E, T, E, F, T, F, E, T, F, E, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5775 (And.intro z_5797 (And.intro z_5789 trivial)))
    (And.intro n_84 trivial)

theorem n_325 : UpperZero (tf [T, E, E, F, T, F, E, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, E, T, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, F, E, T, E, E, F] [T, E, E, F, T, F, E, T, F, E, T, E, F, E] (by decide +kernel) n_324) [[T, E, E, F, E, F, T, T, F, E, T, E, E, F], [T, E, E, F, T, F, E, E, F, T, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, E, T, E, F]] [([E, T, E, F, T, F, E, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5795 (And.intro z_5798 (And.intro z_5799 trivial)))
    (And.intro n_277 trivial)

theorem n_326 : UpperZero (tf [T, E, E, F, T, F, E, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, T, F, E, E, E, F] [T, E, E, F, T, F, E, T, T, F, E, E, F, E] (by decide +kernel) n_323) [[T, E, E, F, E, F, T, T, T, F, E, E, E, F]] [([E, T, E, F, T, F, E, T, T, F, E, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, T, F, E, T, E, F, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5796 trivial)
    (And.intro n_266 (And.intro n_325 trivial))

theorem n_327 : UpperZero (tf [T, F, E, E, T, T, F, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, E, T, T, F, F, E, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5755)) [[E, F, T, E, T, T, F, F, E, E, T, E, E, F], [T, F, E, E, T, T, F, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5802 (And.intro z_5804 trivial))
    trivial

theorem n_328 : UpperZero (tf [T, E, F, E, T, T, F, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, F, E, T, T, F, F, E, E, T, E, E, F] (lfZero_of_reply [T, E, F, E, T, T, F, F, E, E, T, E, E, F] [T, F, E, E, T, T, F, F, E, E, T, E, E, F] (by decide +kernel) n_327) [[E, T, F, E, T, T, F, F, E, E, T, E, E, F], [T, E, F, E, T, T, F, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5806 (And.intro z_5807 trivial))
    trivial

theorem n_329 : UpperZero (tf [T, E, E, F, T, T, F, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, F, E, E, T, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, F, E, E, T, E, E, F] [T, E, F, E, T, T, F, F, E, E, T, E, E, F] (by decide +kernel) n_328) [[E, T, E, F, T, T, F, F, E, E, T, E, E, F], [T, E, E, F, T, T, F, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5809 (And.intro z_5810 trivial))
    trivial

theorem n_330 : UpperZero (tf [E, T, F, E, T, T, F, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, F, E, T, E, E, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, F, E, T, E, E, F] [E, T, F, E, T, T, F, E, F, E, T, E, F, E] (by decide +kernel) n_87) [[E, E, F, T, T, T, F, E, F, E, T, E, E, F]] [([E, T, F, E, T, E, F, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, E, T, T, F, E, F, E, E, T, E, F], [E, T, F, E, T, T, F, E, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5811 trivial)
    (And.intro n_277 (And.intro n_35 trivial))

theorem n_331 : UpperZero (tf [T, E, E, F, T, T, F, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, F, E, T, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, F, E, T, E, E, F] [T, E, E, F, T, T, F, F, E, E, T, E, E, F] (by decide +kernel) n_329) [[T, E, E, F, T, T, F, E, F, E, E, T, E, F]] [([E, T, E, F, T, T, F, E, F, E, T, E, E, F], [E, T, F, E, T, T, F, E, F, E, T, E, E, F]), ([T, E, E, F, T, E, F, T, F, E, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5813 trivial)
    (And.intro n_330 (And.intro n_325 trivial))

theorem n_332 : UpperZero (tf [T, E, E, F, T, T, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, T, F, E, E, E, F] [T, E, E, F, T, T, F, F, T, E, E, E, E, F] (by decide +kernel) n_321) [] [([E, T, E, F, T, T, F, E, T, F, E, E, E, F], [E, T, F, E, T, T, F, E, T, F, E, E, E, F]), ([T, E, E, F, T, E, F, T, T, F, E, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, T, T, F, E, E, F, T, E, E, F], [T, E, E, F, T, T, F, E, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_322 (And.intro n_326 (And.intro n_331 trivial)))

theorem n_333 : UpperZero (tf [T, E, T, F, F, E, E, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, T, F, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5814)) [] [([E, T, T, F, F, E, E, T, T, F, E, E, E, F], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([T, E, T, F, F, E, E, T, E, F, T, E, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_67 (And.intro n_314 trivial))

theorem n_334 : UpperZero (tf [T, E, T, F, F, E, E, T, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, T, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, T, T, E, F, E, E, F] [T, E, T, F, F, E, E, T, T, F, E, E, E, F] (by decide +kernel) n_333) [[T, E, T, F, F, E, E, T, E, T, F, E, E, F]] [([E, T, T, F, F, E, E, T, T, E, F, E, E, F], [E, T, T, F, F, E, E, T, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5827 trivial)
    (And.intro n_68 trivial)

theorem n_335 : UpperZero (tf [T, E, T, F, F, E, E, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5827)) [[T, E, T, F, F, E, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, T, E, E, F, T, E, F]] [([E, T, T, F, F, E, E, T, E, T, F, E, E, F], [E, T, T, F, F, E, E, T, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5836 (And.intro z_5838 trivial))
    (And.intro n_70 trivial)

theorem n_336 : UpperZero (tf [T, E, T, F, E, F, E, T, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, T, T, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, E, F, E, T, T, E, F, E, E, F] [T, E, T, F, F, E, E, T, T, E, F, E, E, F] (by decide +kernel) n_334) [] [([E, T, T, F, E, F, E, T, T, E, F, E, E, F], [E, T, T, F, E, F, E, T, T, E, F, E, F, E]), ([T, E, E, F, T, F, E, T, T, E, F, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, T, F, E, F, E, T, E, T, F, E, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_71 (And.intro n_326 (And.intro n_335 trivial)))

theorem n_337 : UpperZero (tf [T, E, F, E, T, T, F, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, F, E, T, T, F, F, E, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5756)) [] [([E, T, F, E, T, T, F, F, E, T, E, E, E, F], [E, T, F, E, T, T, F, F, E, T, E, E, F, E]), ([T, E, F, E, T, T, F, F, E, E, T, E, E, F], [T, F, E, E, T, T, F, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_21 (And.intro n_327 trivial))

theorem n_338 : UpperZero (tf [T, E, E, F, T, T, F, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, F, E, T, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, F, E, T, E, E, E, F] [T, E, F, E, T, T, F, F, E, T, E, E, E, F] (by decide +kernel) n_337) [[E, T, E, F, T, T, F, F, E, T, E, E, E, F]] [([T, E, E, F, T, T, F, F, E, E, T, E, E, F], [T, E, F, E, T, T, F, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5849 trivial)
    (And.intro n_328 trivial)

theorem n_339 : UpperZero (tf [T, E, E, F, T, F, E, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5845)) [[T, E, E, F, E, F, T, T, F, T, E, E, F, E]] [([E, T, E, F, T, F, E, T, F, T, E, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([T, E, E, F, T, F, E, T, F, E, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5850 trivial)
    (And.intro n_19 (And.intro n_307 trivial))

theorem n_340 : UpperZero (tf [T, E, T, F, E, F, E, T, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, T, F, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5846)) [] [([E, T, T, F, E, F, E, T, F, T, E, E, E, F], [E, T, T, F, E, F, E, T, F, T, E, E, F, E]), ([T, E, E, F, T, F, E, T, F, T, E, E, E, F], [T, E, E, F, T, F, E, T, F, T, E, E, F, E]), ([T, E, T, F, E, F, E, T, F, E, T, E, E, F], [T, E, T, F, E, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_73 (And.intro n_339 (And.intro n_316 trivial)))

theorem n_341 : UpperZero (tf [T, E, T, F, E, T, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, F, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5847)) [] [([E, T, T, F, E, T, F, E, F, T, E, E, E, F], [E, T, T, F, E, T, F, E, F, T, E, E, F, E]), ([T, E, E, F, T, T, F, E, F, T, E, E, E, F], [T, E, E, F, T, T, F, F, E, T, E, E, E, F]), ([T, E, T, F, E, E, F, T, F, T, E, E, E, F], [T, E, T, F, E, F, E, T, F, T, E, E, E, F]), ([T, E, T, F, E, T, F, E, F, E, T, E, E, F], [T, E, T, F, E, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_74 (And.intro n_338 (And.intro n_340 (And.intro n_318 trivial))))

theorem n_342 : UpperZero (tf [T, E, T, F, E, T, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, T, E, F, E, E, F] [T, E, T, F, E, T, F, E, T, F, E, E, E, F] (by decide +kernel) n_320) [] [([E, T, T, F, E, T, F, E, T, E, F, E, E, F], [E, T, T, F, E, T, F, E, T, E, F, E, F, E]), ([T, E, E, F, T, T, F, E, T, E, F, E, E, F], [T, E, E, F, T, T, F, E, T, F, E, E, E, F]), ([T, E, T, F, E, E, F, T, T, E, F, E, E, F], [T, E, T, F, E, F, E, T, T, E, F, E, E, F]), ([T, E, T, F, E, T, F, E, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_75 (And.intro n_332 (And.intro n_336 (And.intro n_341 trivial))))

theorem n_343 : UpperZero (tf [T, E, T, F, E, T, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, T, E, E, F, E, F] [T, E, T, F, E, T, F, E, T, E, F, E, E, F] (by decide +kernel) n_342) [[T, E, E, F, T, T, F, E, T, E, E, F, E, F], [T, E, T, F, E, E, F, T, T, E, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, E, F, E, F]] [([E, T, T, F, E, T, F, E, T, E, E, F, E, F], [E, T, T, F, E, T, F, E, T, E, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5867 (And.intro z_5870 (And.intro z_5871 trivial)))
    (And.intro n_76 trivial)

theorem n_344 : UpperZero (tf [T, E, E, F, T, T, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, T, E, F, E, E, F] [T, E, E, F, T, T, F, E, T, F, E, E, E, F] (by decide +kernel) n_332) [[E, T, E, F, T, T, F, E, T, E, F, E, E, F], [T, E, E, F, T, E, F, T, T, E, F, E, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5876 (And.intro z_5877 (And.intro z_5866 trivial)))
    trivial

theorem n_345 : UpperZero (tf [E, T, F, E, T, F, E, T, T, E, F, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, E, F, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, E, F, E, E, F] [E, T, F, E, T, F, E, T, T, F, E, E, E, F] (by decide +kernel) n_266) [[E, E, F, T, T, F, E, T, T, E, F, E, E, F], [E, T, F, E, E, F, T, T, T, E, F, E, E, F]] [([E, T, F, E, T, F, E, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5874 (And.intro z_5883 trivial))
    (And.intro n_81 trivial)

theorem n_346 : UpperZero (tf [E, T, F, E, T, F, E, T, T, E, E, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, E, E, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, E, E, F, E, F] [E, T, F, E, T, F, E, T, T, E, F, E, E, F] (by decide +kernel) n_345) [[E, E, F, T, T, F, E, T, T, E, E, F, E, F], [E, T, F, E, E, F, T, T, T, E, E, F, E, F]] [([E, T, F, E, T, F, E, T, E, T, E, F, E, F], [E, T, F, E, T, F, E, T, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5881 (And.intro z_5884 trivial))
    (And.intro n_86 trivial)

theorem n_347 : UpperZero (tf [E, T, F, E, T, T, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, E, E, F, E, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, E, E, F, E, F] [E, T, F, E, T, T, F, E, T, E, E, F, F, E] (by decide +kernel) n_77) [[E, E, F, T, T, T, F, E, T, E, E, F, E, F]] [([E, T, F, E, T, E, F, T, T, E, E, F, E, F], [E, T, F, E, T, F, E, T, T, E, E, F, E, F]), ([E, T, F, E, T, T, F, E, E, T, E, F, E, F], [E, T, F, E, T, T, F, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5882 trivial)
    (And.intro n_346 (And.intro n_89 trivial))

theorem n_348 : UpperZero (tf [T, E, E, F, T, F, E, T, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, T, E, F, E, E, F] [T, E, E, F, T, F, E, T, T, F, E, E, E, F] (by decide +kernel) n_326) [[T, E, E, F, E, F, T, T, T, E, F, E, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]] [([E, T, E, F, T, F, E, T, T, E, F, E, E, F], [E, T, F, E, T, F, E, T, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5885 (And.intro z_5864 trivial))
    (And.intro n_345 trivial)

theorem n_349 : UpperZero (tf [T, E, E, F, T, F, E, T, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, T, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, F, T, E, E, E, F] [T, E, E, F, T, F, E, T, F, T, E, E, F, E] (by decide +kernel) n_339) [[E, T, E, F, T, F, E, T, F, T, E, E, E, F], [T, E, E, F, E, F, T, T, F, T, E, E, E, F]] [([T, E, E, F, T, F, E, T, F, E, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5908 (And.intro z_5909 trivial))
    (And.intro n_324 trivial)

theorem n_350 : UpperZero (tf [E, T, F, E, T, F, E, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, T, F, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, T, F, E, E, F] [E, T, F, E, T, F, E, T, E, T, F, E, F, E] (by decide +kernel) n_81) [[E, E, F, T, T, F, E, T, E, T, F, E, E, F], [E, T, F, E, E, F, T, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, E, F]] [([E, T, F, E, T, F, E, E, T, T, F, E, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5913 (And.intro z_5896 (And.intro z_5923 trivial)))
    (And.intro n_83 trivial)

theorem n_351 : UpperZero (tf [T, E, E, F, T, F, E, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, E, T, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, E, T, F, E, E, F] [T, E, E, F, T, F, E, T, F, T, E, E, E, F] (by decide +kernel) n_349) [[T, E, E, F, E, F, T, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, E, T, T, F, E, E, F], [T, E, E, F, T, F, E, T, E, E, F, T, E, F]] [([E, T, E, F, T, F, E, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5903 (And.intro z_5970 (And.intro z_5972 trivial)))
    (And.intro n_350 trivial)

theorem n_352 : UpperZero (tf [T, E, E, F, T, F, E, T, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, T, E, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, T, T, E, E, F, E, F] [T, E, E, F, T, F, E, T, T, E, F, E, E, F] (by decide +kernel) n_348) [[T, E, E, F, E, F, T, T, T, E, E, F, E, F]] [([E, T, E, F, T, F, E, T, T, E, E, F, E, F], [E, T, F, E, T, F, E, T, T, E, E, F, E, F]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5904 trivial)
    (And.intro n_346 (And.intro n_351 trivial))

theorem n_353 : UpperZero (tf [T, E, E, F, T, T, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, F, T, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, F, T, E, E, E, F] [T, E, E, F, T, T, F, F, E, T, E, E, E, F] (by decide +kernel) n_338) [[E, T, E, F, T, T, F, E, F, T, E, E, E, F]] [([T, E, E, F, T, E, F, T, F, T, E, E, E, F], [T, E, E, F, T, F, E, T, F, T, E, E, E, F]), ([T, E, E, F, T, T, F, E, F, E, T, E, E, F], [T, E, E, F, T, T, F, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5973 trivial)
    (And.intro n_349 (And.intro n_329 trivial))

theorem n_354 : UpperZero (tf [E, T, F, E, T, T, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, T, F, E, E, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, T, F, E, E, F] [E, T, F, E, T, T, F, E, E, T, F, E, F, E] (by decide +kernel) n_80) [[E, E, F, T, T, T, F, E, E, T, F, E, E, F], [E, T, F, E, T, T, F, E, E, E, F, T, E, F]] [([E, T, F, E, T, E, F, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5976 (And.intro z_5979 trivial))
    (And.intro n_350 trivial)

theorem n_355 : UpperZero (tf [T, E, E, F, T, T, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, E, T, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, E, T, F, E, E, F] [T, E, E, F, T, T, F, E, F, T, E, E, E, F] (by decide +kernel) n_353) [[T, E, E, F, T, T, F, E, E, E, F, T, E, F]] [([E, T, E, F, T, T, F, E, E, T, F, E, E, F], [E, T, F, E, T, T, F, E, E, T, F, E, E, F]), ([T, E, E, F, T, E, F, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5981 trivial)
    (And.intro n_354 (And.intro n_351 trivial))

theorem n_356 : UpperZero (tf [T, E, E, F, T, T, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, T, E, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, T, E, E, F, E, F] [T, E, E, F, T, T, F, E, T, E, F, E, E, F] (by decide +kernel) n_344) [] [([E, T, E, F, T, T, F, E, T, E, E, F, E, F], [E, T, F, E, T, T, F, E, T, E, E, F, E, F]), ([T, E, E, F, T, E, F, T, T, E, E, F, E, F], [T, E, E, F, T, F, E, T, T, E, E, F, E, F]), ([T, E, E, F, T, T, F, E, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_347 (And.intro n_352 (And.intro n_355 trivial)))

theorem n_357 : UpperZero (tf [E, T, T, F, F, E, T, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, T, F, E, E, E, F] (lfZero_of_reply [E, T, T, F, F, E, T, E, T, F, E, E, E, F] [E, T, T, F, F, E, T, E, T, F, E, E, F, E] (by decide +kernel) n_91) [] [([E, T, T, F, F, E, E, T, T, F, E, E, E, F], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([E, T, T, F, F, E, T, E, E, F, T, E, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_67 (And.intro n_138 trivial))

theorem n_358 : UpperZero (tf [T, E, E, F, T, F, T, E, E, F, T, F, E, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_5983)) [[T, E, E, F, T, F, T, E, E, F, E, F, T, E]] [([E, T, E, F, T, F, T, E, E, F, T, F, E, E], [E, T, F, E, T, F, T, E, E, F, T, F, E, E]), ([T, E, E, F, T, F, E, T, E, F, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5988 trivial)
    (And.intro n_24 (And.intro n_307 trivial))

theorem n_359 : UpperZero (tf [T, E, E, F, T, F, T, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5984)) [] [([E, T, E, F, T, F, T, E, T, F, E, E, F, E], [E, T, F, E, T, F, T, E, T, F, E, E, F, E]), ([T, E, E, F, T, F, E, T, T, F, E, E, F, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, T, F, T, E, E, F, T, E, F, E], [T, E, E, F, T, F, T, E, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_25 (And.intro n_308 (And.intro n_358 trivial)))

theorem n_360 : UpperZero (tf [T, E, T, F, F, E, T, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, T, E, E, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5985)) [[T, E, T, F, F, E, T, E, E, F, E, T, E, F]] [([E, T, T, F, F, E, T, E, E, F, T, E, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F, E]), ([T, E, T, F, F, E, E, T, E, F, T, E, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6026 trivial)
    (And.intro n_138 (And.intro n_314 trivial))

theorem n_361 : UpperZero (tf [T, E, T, F, E, F, T, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, T, E, T, F, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5986)) [] [([E, T, T, F, E, F, T, E, T, F, E, E, E, F], [E, T, T, F, F, E, T, E, T, F, E, E, E, F]), ([T, E, E, F, T, F, T, E, T, F, E, E, E, F], [T, E, E, F, T, F, T, E, T, F, E, E, F, E]), ([T, E, T, F, E, F, E, T, T, F, E, E, E, F], [T, E, T, F, F, E, E, T, T, F, E, E, E, F]), ([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_357 (And.intro n_359 (And.intro n_333 (And.intro n_360 trivial))))

theorem n_362 : UpperZero (tf [T, E, T, F, E, F, T, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, T, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, E, F, T, E, T, E, F, E, E, F] [T, E, T, F, E, F, T, E, T, F, E, E, E, F] (by decide +kernel) n_361) [[E, T, T, F, E, F, T, E, T, E, F, E, E, F], [T, E, E, F, T, F, T, E, T, E, F, E, E, F], [T, E, T, F, E, F, T, E, E, T, F, E, E, F]] [([T, E, T, F, E, F, E, T, T, E, F, E, E, F], [T, E, T, F, F, E, E, T, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6030 (And.intro z_6034 (And.intro z_6041 trivial)))
    (And.intro n_334 trivial)

theorem n_363 : UpperZero (tf [T, E, E, F, T, F, T, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, T, F, E, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, T, E, T, F, E, E, E, F] [T, E, E, F, T, F, T, E, T, F, E, E, F, E] (by decide +kernel) n_359) [[E, T, E, F, T, F, T, E, T, F, E, E, E, F], [T, E, E, F, T, F, T, E, E, F, T, E, E, F]] [([T, E, E, F, T, F, E, T, T, F, E, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6047 (And.intro z_6048 trivial))
    (And.intro n_323 trivial)

theorem n_364 : UpperZero (tf [E, T, F, E, T, F, T, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, T, E, F, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, T, E, T, E, F, E, E, F] [E, T, F, E, T, F, T, E, T, E, F, E, F, E] (by decide +kernel) n_78) [[E, E, F, T, T, F, T, E, T, E, F, E, E, F]] [([E, T, F, E, T, F, E, T, T, E, F, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([E, T, F, E, T, F, T, E, E, T, F, E, E, F], [E, T, F, E, T, F, T, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6049 trivial)
    (And.intro n_266 (And.intro n_43 trivial))

theorem n_365 : UpperZero (tf [T, E, E, F, T, F, E, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5789)) [[T, E, E, F, E, F, T, T, F, E, E, T, F, E], [T, E, E, F, T, F, E, E, F, T, E, T, F, E], [T, E, E, F, T, F, E, T, F, E, E, E, F, T]] [([E, T, E, F, T, F, E, T, F, E, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6059 (And.intro z_6070 (And.intro z_6071 trivial)))
    (And.intro n_34 trivial)

theorem n_366 : UpperZero (tf [T, E, E, F, T, F, T, E, E, F, E, T, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_6032)) [[T, E, E, F, T, F, T, E, E, F, E, E, F, T]] [([E, T, E, F, T, F, T, E, E, F, E, T, F, E], [E, T, F, E, T, F, T, E, E, F, E, T, F, E]), ([T, E, E, F, T, F, E, T, E, F, E, T, F, E], [T, E, E, F, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6072 trivial)
    (And.intro n_42 (And.intro n_365 trivial))

theorem n_367 : UpperZero (tf [T, E, E, F, T, F, T, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_6033)) [] [([E, T, E, F, T, F, T, E, E, T, F, E, F, E], [E, T, F, E, T, F, T, E, E, T, F, E, F, E]), ([T, E, E, F, T, F, E, T, E, T, F, E, F, E], [T, E, E, F, T, F, E, T, F, T, E, E, F, E]), ([T, E, E, F, T, F, T, E, E, E, F, T, F, E], [T, E, E, F, T, F, T, E, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_43 (And.intro n_339 (And.intro n_366 trivial)))

theorem n_368 : UpperZero (tf [T, E, E, F, T, F, T, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, T, E, T, E, F, E, E, F] [T, E, E, F, T, F, T, E, T, F, E, E, E, F] (by decide +kernel) n_363) [] [([E, T, E, F, T, F, T, E, T, E, F, E, E, F], [E, T, F, E, T, F, T, E, T, E, F, E, E, F]), ([T, E, E, F, T, F, E, T, T, E, F, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, T, F, T, E, E, T, F, E, E, F], [T, E, E, F, T, F, T, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_364 (And.intro n_326 (And.intro n_367 trivial)))

theorem n_369 : UpperZero (tf [T, E, T, F, F, E, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, T, E, E, T, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6073)) [] [([E, T, T, F, F, E, T, E, E, T, E, F, E, F], [E, T, T, F, F, E, T, E, E, T, E, F, F, E]), ([T, E, T, F, F, E, E, T, E, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F]), ([T, E, T, F, F, E, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_95 (And.intro n_335 (And.intro n_360 trivial)))

theorem n_370 : UpperZero (tf [T, E, T, F, E, F, T, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, T, E, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, T, E, T, E, E, F, E, F] [T, E, T, F, E, F, T, E, T, E, F, E, E, F] (by decide +kernel) n_362) [] [([E, T, T, F, E, F, T, E, T, E, E, F, E, F], [E, T, T, F, E, F, T, E, T, E, E, F, F, E]), ([T, E, E, F, T, F, T, E, T, E, E, F, E, F], [T, E, E, F, T, F, T, E, T, E, F, E, E, F]), ([T, E, T, F, E, F, E, T, T, E, E, F, E, F], [T, E, T, F, E, F, E, T, T, E, F, E, E, F]), ([T, E, T, F, E, F, T, E, E, T, E, F, E, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_96 (And.intro n_368 (And.intro n_336 (And.intro n_369 trivial))))

theorem n_371 : UpperZero (tf [T, E, T, F, E, T, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, E, T, F, E, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, E, T, F, E, E, F] [T, E, T, F, E, T, F, E, F, T, E, E, E, F] (by decide +kernel) n_341) [[T, E, T, F, E, E, F, T, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, E, E, F, T, E, F]] [([E, T, T, F, E, T, F, E, E, T, F, E, E, F], [E, T, T, F, E, T, F, E, E, T, F, E, F, E]), ([T, E, E, F, T, T, F, E, E, T, F, E, E, F], [T, E, E, F, T, T, F, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6082 (And.intro z_6084 trivial))
    (And.intro n_97 (And.intro n_353 trivial))

theorem n_372 : UpperZero (tf [T, E, T, F, F, E, E, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, T, E, T, E, F, E, F] [T, E, T, F, F, E, E, T, E, T, F, E, E, F] (by decide +kernel) n_335) [[T, E, T, F, F, E, E, E, T, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F]] [([E, T, T, F, F, E, E, T, E, T, E, F, E, F], [E, T, T, F, F, E, E, T, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5868 (And.intro z_6089 trivial))
    (And.intro n_98 trivial)

theorem n_373 : UpperZero (tf [T, E, T, F, F, E, E, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_5826)) [[T, E, T, F, F, E, E, E, T, E, F, T, F, E]] [([E, T, T, F, F, E, E, E, T, T, F, E, F, E], [E, T, T, F, F, E, E, E, T, T, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6096 trivial)
    (And.intro n_99 trivial)

theorem n_374 : UpperZero (tf [T, E, T, F, F, E, E, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, T, F, E, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, E, T, T, F, E, E, F] [T, E, T, F, F, E, E, E, T, T, F, E, F, E] (by decide +kernel) n_373) [[T, E, T, F, F, E, E, E, T, E, F, T, E, F]] [([E, T, T, F, F, E, E, E, T, T, F, E, E, F], [E, T, T, F, F, E, E, E, T, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6078 trivial)
    (And.intro n_100 trivial)

theorem n_375 : UpperZero (tf [T, E, T, F, F, E, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, F, T, E, F, E] (lfZero_of_reply [T, E, T, F, F, E, E, E, T, F, T, E, F, E] [T, E, T, F, F, E, E, E, T, F, T, F, E, E] (by decide +kernel) n_312) [[T, E, T, F, F, E, E, E, T, F, E, T, F, E]] [([E, T, T, F, F, E, E, E, T, F, T, E, F, E], [E, T, T, F, F, E, E, F, T, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5825 trivial)
    (And.intro n_102 trivial)

theorem n_376 : UpperZero (tf [T, E, T, F, F, E, E, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, F, T, E, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, E, T, F, T, E, E, F] [T, E, T, F, F, E, E, E, T, F, T, E, F, E] (by decide +kernel) n_375) [[T, E, T, F, F, E, E, E, T, F, E, T, E, F]] [([E, T, T, F, F, E, E, E, T, F, T, E, E, F], [E, T, T, F, F, E, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5835 trivial)
    (And.intro n_103 trivial)

theorem n_377 : UpperZero (tf [T, E, T, F, F, E, E, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, T, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, E, T, T, E, F, E, F] [T, E, T, F, F, E, E, E, T, T, F, E, E, F] (by decide +kernel) n_374) [] [([E, T, T, F, F, E, E, E, T, T, E, F, E, F], [E, T, T, F, F, E, E, E, T, T, E, F, F, E]), ([T, E, T, F, F, E, E, E, T, E, T, F, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_104 (And.intro n_376 trivial))

theorem n_378 : UpperZero (tf [T, E, T, F, F, E, E, T, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, E, F, T, E, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, T, E, F, T, E, E, F] [T, E, T, F, F, E, E, T, E, F, T, E, F, E] (by decide +kernel) n_314) [[T, E, T, F, F, E, E, T, E, F, E, T, E, F]] [([E, T, T, F, F, E, E, T, E, F, T, E, E, F], [E, T, T, F, F, E, E, T, E, F, T, E, F, E]), ([T, E, T, F, F, E, E, E, T, F, T, E, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5738 trivial)
    (And.intro n_105 (And.intro n_375 trivial))

theorem n_379 : UpperZero (tf [T, E, T, F, F, E, E, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, T, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, F, E, E, T, E, E, T, F, E, F] [T, E, T, F, F, E, E, T, E, F, T, E, E, F] (by decide +kernel) n_378) [[T, E, T, F, F, E, E, T, E, E, E, F, T, F]] [([E, T, T, F, F, E, E, T, E, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, E, T, F, F, E]), ([T, E, T, F, F, E, E, E, T, E, T, F, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6106 trivial)
    (And.intro n_106 (And.intro n_376 trivial))

theorem n_380 : UpperZero (tf [T, E, T, F, E, F, E, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, T, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, E, T, E, T, E, F, E, F] [T, E, T, F, F, E, E, T, E, T, E, F, E, F] (by decide +kernel) n_372) [] [([E, T, T, F, E, F, E, T, E, T, E, F, E, F], [E, T, T, F, E, F, E, T, E, T, E, F, F, E]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, T, F, E, F, E, E, T, T, E, F, E, F], [T, E, T, F, F, E, E, E, T, T, E, F, E, F]), ([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_107 (And.intro n_351 (And.intro n_377 (And.intro n_379 trivial))))

theorem n_381 : UpperZero (tf [T, E, T, F, F, T, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, T, E, E, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6110)) [[T, E, T, F, F, T, E, E, E, E, E, F, T, F]] [([E, T, T, F, F, T, E, E, E, E, T, F, E, F], [E, T, T, F, F, T, E, E, E, E, T, F, F, E]), ([T, E, T, F, F, E, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6114 trivial)
    (And.intro n_114 (And.intro n_360 trivial))

theorem n_382 : UpperZero (tf [T, E, T, F, E, T, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, E, T, E, F, E, F] [T, E, T, F, E, T, F, E, E, T, F, E, E, F] (by decide +kernel) n_371) [] [([E, T, T, F, E, T, F, E, E, T, E, F, E, F], [E, T, T, F, E, T, F, E, E, T, E, F, F, E]), ([T, E, E, F, T, T, F, E, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, E, F]), ([T, E, T, F, E, E, F, T, E, T, E, F, E, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F]), ([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, F, T, E, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_115 (And.intro n_355 (And.intro n_380 (And.intro n_381 trivial))))

theorem n_383 : UpperZero (tf [T, E, T, F, E, T, E, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, F, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, F, T, E, E, F, E, F] [T, E, T, F, E, T, F, E, T, E, E, F, E, F] (by decide +kernel) n_343) [] [([E, T, T, F, E, T, E, F, T, E, E, F, E, F], [E, T, T, F, E, T, E, F, T, E, E, F, F, E]), ([T, E, E, F, T, T, E, F, T, E, E, F, E, F], [T, E, E, F, T, T, F, E, T, E, E, F, E, F]), ([T, E, T, F, E, E, T, F, T, E, E, F, E, F], [T, E, T, F, E, F, T, E, T, E, E, F, E, F]), ([T, E, T, F, E, T, E, F, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_116 (And.intro n_356 (And.intro n_370 (And.intro n_382 trivial))))

theorem n_384 : UpperZero (tf [T, E, T, F, E, E, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, F, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, T, F, T, E, E, F, E, F] [T, E, T, F, E, F, T, E, T, E, E, F, E, F] (by decide +kernel) n_370) [[T, E, E, F, T, E, T, F, T, E, E, F, E, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F]] [([E, T, T, F, E, E, T, F, T, E, E, F, E, F], [E, T, T, F, E, E, T, F, T, E, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6115 (And.intro z_6143 trivial))
    (And.intro n_117 trivial)

theorem n_385 : UpperZero (tf [T, E, T, F, E, T, E, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, E, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, E, T, F, E, F, E, F] [T, E, T, F, E, T, E, F, T, E, E, F, E, F] (by decide +kernel) n_383) [[T, E, E, F, T, T, E, E, T, F, E, F, E, F], [T, E, T, F, E, T, E, E, E, F, T, F, E, F]] [([E, T, T, F, E, T, E, E, T, F, E, F, E, F], [E, T, T, F, E, T, E, E, T, F, E, F, F, E]), ([T, E, T, F, E, E, T, E, T, F, E, F, E, F], [T, E, T, F, E, E, T, F, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6119 (And.intro z_6152 trivial))
    (And.intro n_118 (And.intro n_384 trivial))

theorem n_386 : UpperZero (tf [T, E, T, F, E, F, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, T, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, T, E, E, T, E, F, E, F] [T, E, T, F, F, E, T, E, E, T, E, F, E, F] (by decide +kernel) n_369) [[T, E, E, F, T, F, T, E, E, T, E, F, E, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F]] [([E, T, T, F, E, F, T, E, E, T, E, F, E, F], [E, T, T, F, E, F, T, E, E, T, E, F, F, E]), ([T, E, T, F, E, F, E, T, E, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6153 (And.intro z_6142 trivial))
    (And.intro n_119 (And.intro n_372 trivial))

theorem n_387 : UpperZero (tf [T, E, E, F, T, F, T, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, T, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, T, E, E, T, F, E, E, F] [T, E, E, F, T, F, T, E, E, T, F, E, F, E] (by decide +kernel) n_367) [[E, T, E, F, T, F, T, E, E, T, F, E, E, F], [T, E, E, F, T, F, T, E, E, E, F, T, E, F]] [([T, E, E, F, T, F, E, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, T, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6156 (And.intro z_6158 trivial))
    (And.intro n_349 trivial)

theorem n_388 : UpperZero (tf [E, T, F, E, T, F, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, T, E, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, T, E, F, E, F] [E, T, F, E, T, F, T, E, E, T, E, F, F, E] (by decide +kernel) n_120) [[E, E, F, T, T, F, T, E, E, T, E, F, E, F]] [([E, T, F, E, T, F, E, T, E, T, E, F, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F]), ([E, T, F, E, T, F, T, E, E, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6159 trivial)
    (And.intro n_350 (And.intro n_129 trivial))

theorem n_389 : UpperZero (tf [T, E, E, F, T, F, T, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, E, F, E] (lfZero_of_reply [T, E, E, F, T, F, T, E, E, F, T, E, F, E] [T, E, E, F, T, F, T, E, E, F, T, F, E, E] (by decide +kernel) n_358) [[T, E, E, F, T, F, T, E, E, F, E, T, F, E]] [([E, T, E, F, T, F, T, E, E, F, T, E, F, E], [E, T, F, E, T, F, T, E, E, F, T, E, F, E]), ([T, E, E, F, T, F, E, T, E, F, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6032 trivial)
    (And.intro n_128 (And.intro n_324 trivial))

theorem n_390 : UpperZero (tf [E, T, F, E, T, F, T, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, F, T, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, F, T, E, E, F] [E, T, F, E, T, F, T, E, E, F, T, E, F, E] (by decide +kernel) n_128) [[E, E, F, T, T, F, T, E, E, F, T, E, E, F]] [([E, T, F, E, T, F, E, T, E, F, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, E, T, F, T, E, E, F, E, T, E, F], [E, T, F, E, T, F, T, E, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6160 trivial)
    (And.intro n_277 (And.intro n_42 trivial))

theorem n_391 : UpperZero (tf [T, E, E, F, T, F, T, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, T, E, E, F, T, E, E, F] [T, E, E, F, T, F, T, E, E, F, T, E, F, E] (by decide +kernel) n_389) [] [([E, T, E, F, T, F, T, E, E, F, T, E, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F]), ([T, E, E, F, T, F, E, T, E, F, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F]), ([T, E, E, F, T, F, T, E, E, F, E, T, E, F], [T, E, E, F, T, F, T, E, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_390 (And.intro n_325 (And.intro n_366 trivial)))

theorem n_392 : UpperZero (tf [T, E, E, F, T, F, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, T, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, F, T, E, E, T, E, F, E, F] [T, E, E, F, T, F, T, E, E, T, F, E, E, F] (by decide +kernel) n_387) [] [([E, T, E, F, T, F, T, E, E, T, E, F, E, F], [E, T, F, E, T, F, T, E, E, T, E, F, E, F]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, E, F, T, F, T, E, E, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_388 (And.intro n_351 (And.intro n_391 trivial)))

theorem n_393 : UpperZero (tf [T, E, T, F, E, F, E, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, E, T, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, E, E, T, T, E, F, E, F] [T, E, T, F, F, E, E, E, T, T, E, F, E, F] (by decide +kernel) n_377) [[T, E, E, F, T, F, E, E, T, T, E, F, E, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F]] [([E, T, T, F, E, F, E, E, T, T, E, F, E, F], [E, T, T, F, E, F, E, E, T, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6129 (And.intro z_6131 trivial))
    (And.intro n_131 trivial)

theorem n_394 : UpperZero (tf [T, E, F, E, T, F, E, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, F, E, T, F, E, E, T, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5863)) [[T, E, F, E, E, F, T, E, T, T, F, E, E, F], [T, E, F, E, T, F, E, E, T, E, F, T, E, F]] [([E, T, F, E, T, F, E, E, T, T, F, E, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5899 (And.intro z_5969 trivial))
    (And.intro n_83 trivial)

theorem n_395 : UpperZero (tf [T, E, E, F, T, F, E, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, E, T, T, F, E, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, E, T, T, F, E, E, F] [T, E, F, E, T, F, E, E, T, T, F, E, E, F] (by decide +kernel) n_394) [[E, T, E, F, T, F, E, E, T, T, F, E, E, F], [T, E, E, F, E, F, T, E, T, T, F, E, E, F], [T, E, E, F, T, F, E, E, T, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6169 (And.intro z_6172 (And.intro z_6175 trivial)))
    trivial

theorem n_396 : UpperZero (tf [E, T, F, E, T, F, E, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, F, T, E, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, F, T, E, E, F] [E, T, F, E, T, F, E, E, T, F, T, E, F, E] (by decide +kernel) n_121) [[E, E, F, T, T, F, E, E, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F]] [([E, T, F, E, T, F, E, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6188 (And.intro z_6198 trivial))
    (And.intro n_44 trivial)

theorem n_397 : UpperZero (tf [E, T, F, E, T, F, E, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, T, E, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, T, E, F, E, F] [E, T, F, E, T, F, E, E, T, T, E, F, F, E] (by decide +kernel) n_122) [[E, E, F, T, T, F, E, E, T, T, E, F, E, F], [E, T, F, E, E, F, T, E, T, T, E, F, E, F]] [([E, T, F, E, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6189 (And.intro z_6199 trivial))
    (And.intro n_396 trivial)

theorem n_398 : UpperZero (tf [T, E, E, F, T, F, E, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, E, T, F, T, E, E, F] (lfZero_of_mirror_dec [T, E, E, F, T, F, E, E, T, F, T, E, E, F] (by decide +kernel)) [[T, E, E, F, E, F, T, E, T, F, T, E, E, F], [T, E, E, F, T, F, E, E, T, F, E, T, E, F]] [([E, T, E, F, T, F, E, E, T, F, T, E, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6207 (And.intro z_6211 trivial))
    (And.intro n_396 trivial)

theorem n_399 : UpperZero (tf [T, E, E, F, T, F, E, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, E, T, T, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, E, T, T, E, F, E, F] [T, E, E, F, T, F, E, E, T, T, F, E, E, F] (by decide +kernel) n_395) [[T, E, E, F, E, F, T, E, T, T, E, F, E, F]] [([E, T, E, F, T, F, E, E, T, T, E, F, E, F], [E, T, F, E, T, F, E, E, T, T, E, F, E, F]), ([T, E, E, F, T, F, E, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6208 trivial)
    (And.intro n_397 (And.intro n_398 trivial))

theorem n_400 : UpperZero (tf [T, E, T, F, F, E, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, E, E, E, T, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, F, E, E, E, E, T, T, F, E, F] (by decide +kernel)) [[T, E, T, F, F, E, E, E, E, T, E, F, T, F]] [([E, T, T, F, F, E, E, E, E, T, T, F, E, F], [E, T, T, F, F, E, E, E, E, T, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6216 trivial)
    (And.intro n_134 trivial)

theorem n_401 : UpperZero (tf [T, E, T, F, E, F, E, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, E, T, E, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, E, F, E, E, T, E, T, F, E, F] (by decide +kernel)) [[T, E, T, F, E, F, E, E, T, E, E, F, T, F]] [([E, T, T, F, E, F, E, E, T, E, T, F, E, F], [E, T, T, F, E, F, E, E, T, E, T, F, F, E]), ([T, E, E, F, T, F, E, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F]), ([T, E, T, F, E, F, E, E, E, T, T, F, E, F], [T, E, T, F, F, E, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6269 trivial)
    (And.intro n_135 (And.intro n_398 (And.intro n_400 trivial)))

theorem n_402 : UpperZero (tf [T, E, T, F, E, E, F, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, F, E, T, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, F, E, T, T, E, F, E, F] [T, E, T, F, E, F, E, E, T, T, E, F, E, F] (by decide +kernel) n_393) [] [([E, T, T, F, E, E, F, E, T, T, E, F, E, F], [E, T, T, F, E, E, F, E, T, T, E, F, F, E]), ([T, E, E, F, T, E, F, E, T, T, E, F, E, F], [T, E, E, F, T, F, E, E, T, T, E, F, E, F]), ([T, E, T, F, E, E, F, E, T, E, T, F, E, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_136 (And.intro n_399 (And.intro n_401 trivial)))

theorem n_403 : UpperZero (tf [T, E, T, F, F, E, T, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, F, E, T, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, F, E, T, E, E, E, T, F, E, F] [T, E, T, F, F, E, T, E, E, F, T, E, E, F] (by decide +kernel) n_360) [[T, E, T, F, F, E, T, E, E, E, E, F, T, F]] [([E, T, T, F, F, E, T, E, E, E, T, F, E, F], [E, T, T, F, F, E, T, E, E, E, T, F, F, E]), ([T, E, T, F, F, E, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6273 trivial)
    (And.intro n_139 (And.intro n_378 trivial))

theorem n_404 : UpperZero (tf [T, E, T, F, E, F, T, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, T, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, T, E, E, E, T, F, E, F] [T, E, T, F, F, E, T, E, E, E, T, F, E, F] (by decide +kernel) n_403) [[T, E, T, F, E, F, T, E, E, E, E, F, T, F]] [([E, T, T, F, E, F, T, E, E, E, T, F, E, F], [E, T, T, F, E, F, T, E, E, E, T, F, F, E]), ([T, E, E, F, T, F, T, E, E, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, F, T, E, E, F]), ([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6278 trivial)
    (And.intro n_140 (And.intro n_391 (And.intro n_379 trivial)))

theorem n_405 : UpperZero (tf [T, E, T, F, E, E, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, T, F, E, T, E, F, E, F] [T, E, T, F, E, F, T, E, E, T, E, F, E, F] (by decide +kernel) n_386) [] [([E, T, T, F, E, E, T, F, E, T, E, F, E, F], [E, T, T, F, E, E, T, F, E, T, E, F, F, E]), ([T, E, E, F, T, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, F, T, E, E, T, E, F, E, F]), ([T, E, T, F, E, E, E, F, T, T, E, F, E, F], [T, E, T, F, E, E, F, E, T, T, E, F, E, F]), ([T, E, T, F, E, E, T, F, E, E, T, F, E, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_141 (And.intro n_392 (And.intro n_402 (And.intro n_404 trivial))))

theorem n_406 : UpperZero (tf [T, E, T, E, F, E, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, F, E, T, F, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, E, F, E, T, F, T, E, E, F, E, F] [T, E, T, F, E, E, T, F, T, E, E, F, E, F] (by decide +kernel) n_384) [] [([E, T, T, E, F, E, T, F, T, E, E, F, E, F], [E, T, T, E, F, E, T, F, T, E, E, F, F, E]), ([T, E, E, T, F, E, T, F, T, E, E, F, E, F], [T, E, E, T, F, E, T, F, T, E, F, E, E, F]), ([T, E, T, E, F, E, T, F, E, T, E, F, E, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_142 (And.intro n_297 (And.intro n_405 trivial)))

theorem n_407 : UpperZero (tf [T, E, T, F, E, T, E, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, E, F, E, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, E, T, E, E, F, E, T, F, E, F] (by decide +kernel)) [[T, E, E, F, T, T, E, E, F, E, T, F, E, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F], [T, E, T, F, E, T, E, E, F, E, E, F, T, F]] [([E, T, T, F, E, T, E, E, F, E, T, F, E, F], [E, T, T, F, E, T, E, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6118 (And.intro z_6151 (And.intro z_6279 trivial)))
    (And.intro n_143 trivial)

theorem n_408 : UpperZero (tf [T, E, E, F, T, T, E, E, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, E, E, F, F, T, E, E, F] (lfZero_of_mirror_dec [T, E, E, F, T, T, E, E, F, F, T, E, E, F] (by decide +kernel)) [[E, T, E, F, T, T, E, E, F, F, T, E, E, F], [T, E, E, F, T, E, T, E, F, F, T, E, E, F], [T, E, E, F, T, T, E, E, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6307 (And.intro z_6317 (And.intro z_6319 trivial)))
    trivial

theorem n_409 : UpperZero (tf [E, T, F, E, T, T, E, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, E, F, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, T, E, E, F, E, T, F, E, F] [E, T, F, E, T, T, E, E, F, E, T, F, F, E] (by decide +kernel) n_146) [[E, E, F, T, T, T, E, E, F, E, T, F, E, F], [E, T, F, E, T, T, E, E, F, E, E, F, T, F]] [([E, T, F, E, T, E, T, E, F, E, T, F, E, F], [E, T, F, E, T, E, T, E, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6365 (And.intro z_6415 trivial))
    (And.intro n_161 trivial)

theorem n_410 : UpperZero (tf [T, E, E, F, T, E, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, T, F, E, F, T, E, E, F] (lfZero_of_mirror_dec [T, E, E, F, T, E, T, F, E, F, T, E, E, F] (by decide +kernel)) [[E, T, E, F, T, E, T, F, E, F, T, E, E, F], [T, E, E, F, E, T, T, F, E, F, T, E, E, F], [T, E, E, F, T, E, E, F, T, F, T, E, E, F], [T, E, E, F, T, E, T, F, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6416 (And.intro z_5015 (And.intro z_6422 (And.intro z_6424 trivial))))
    trivial

theorem n_411 : UpperZero (tf [E, T, F, E, T, F, E, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, E, T, F, E, F] [E, T, F, E, T, F, E, E, T, F, T, E, E, F] (by decide +kernel) n_396) [[E, E, F, T, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, E, F, T, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6442 (And.intro z_6444 (And.intro z_5239 (And.intro z_5252 trivial))))
    trivial

theorem n_412 : UpperZero (tf [E, T, F, E, E, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, F, T, E, E, F] (lfZero_of_reply [E, T, F, E, E, T, F, E, T, F, T, E, E, F] [E, T, F, E, E, T, F, E, T, F, T, E, F, E] (by decide +kernel) n_152) [[E, E, F, T, E, T, F, E, T, F, T, E, E, F], [E, T, F, E, E, E, F, T, T, F, T, E, E, F]] [([E, T, F, E, E, T, F, E, T, F, E, T, E, F], [E, T, F, E, E, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6427 (And.intro z_6445 trivial))
    (And.intro n_200 trivial)

theorem n_413 : UpperZero (tf [E, T, F, E, T, F, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, E, T, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5239)) [[E, E, F, T, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6433 (And.intro z_6448 (And.intro z_6412 trivial)))
    trivial

theorem n_414 : UpperZero (tf [E, T, F, E, T, E, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, E, T, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, E, F, E, T, E, T, F, E, F] [E, T, F, E, T, F, E, E, T, E, T, F, E, F] (by decide +kernel) n_411) [[E, E, F, T, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, E, F, T, F]] [([E, T, F, E, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F]), ([E, T, F, E, T, E, F, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6434 (And.intro z_6413 trivial))
    (And.intro n_412 (And.intro n_413 trivial))

theorem n_415 : UpperZero (tf [E, T, F, E, T, E, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, E, T, F, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, E, T, F, E, E, T, F, E, F] [E, T, F, E, T, E, T, F, E, E, T, F, F, E] (by decide +kernel) n_148) [[E, E, F, T, T, E, T, F, E, E, T, F, E, F], [E, T, F, E, T, E, T, F, E, E, E, F, T, F]] [([E, T, F, E, E, T, T, F, E, E, T, F, E, F], [E, T, F, E, E, T, T, F, E, E, T, F, F, E]), ([E, T, F, E, T, E, E, F, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6435 (And.intro z_6414 trivial))
    (And.intro n_154 (And.intro n_414 trivial))

theorem n_416 : UpperZero (tf [T, E, E, F, T, F, E, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, E, T, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, F, E, E, T, E, T, F, E, F] [T, E, E, F, T, F, E, E, T, F, T, E, E, F] (by decide +kernel) n_398) [[T, E, E, F, E, F, T, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, T, E, E, F, T, F]] [([E, T, E, F, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6470 (And.intro z_5280 (And.intro z_6471 trivial)))
    (And.intro n_411 trivial)

theorem n_417 : UpperZero (tf [T, E, E, F, E, T, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, E, F, E] (lfZero_of_reply [T, E, E, F, E, T, F, E, T, F, T, E, F, E] [T, E, E, F, E, T, F, E, T, F, T, F, E, E] (by decide +kernel) n_288) [[T, E, E, F, E, E, F, T, T, F, T, E, F, E], [T, E, E, F, E, T, F, E, T, F, E, T, F, E]] [([E, T, E, F, E, T, F, E, T, F, T, E, F, E], [E, T, F, E, E, T, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6472 (And.intro z_4870 trivial))
    (And.intro n_152 trivial)

theorem n_418 : UpperZero (tf [T, E, E, F, E, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, E, E, F] (lfZero_of_reply [T, E, E, F, E, T, F, E, T, F, T, E, E, F] [T, E, E, F, E, T, F, E, T, F, T, E, F, E] (by decide +kernel) n_417) [[T, E, E, F, E, E, F, T, T, F, T, E, E, F]] [([E, T, E, F, E, T, F, E, T, F, T, E, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, F, E, T, F, E, T, F, E, T, E, F], [T, E, E, F, E, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6473 trivial)
    (And.intro n_412 (And.intro n_293 trivial))

theorem n_419 : UpperZero (tf [T, E, E, F, T, F, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, F, E, E, E, T, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5280)) [[T, E, E, F, E, F, T, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, E, F, T, F]] [([E, T, E, F, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6490 (And.intro z_6492 trivial))
    (And.intro n_413 trivial)

theorem n_420 : UpperZero (tf [T, E, E, F, T, E, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, E, F, E, T, E, T, F, E, F] [T, E, E, F, T, F, E, E, T, E, T, F, E, F] (by decide +kernel) n_416) [[T, E, E, F, T, E, F, E, T, E, E, F, T, F]] [([E, T, E, F, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([T, E, E, F, E, T, F, E, T, E, T, F, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, F, T, E, F, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6501 trivial)
    (And.intro n_414 (And.intro n_418 (And.intro n_419 trivial)))

theorem n_421 : UpperZero (tf [T, E, E, F, T, E, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, E, T, F, E, E, T, F, E, F] [T, E, E, F, T, E, T, F, E, F, T, E, E, F] (by decide +kernel) n_410) [[T, E, E, F, E, T, T, F, E, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, E, F, T, F]] [([E, T, E, F, T, E, T, F, E, E, T, F, E, F], [E, T, F, E, T, E, T, F, E, E, T, F, E, F]), ([T, E, E, F, T, E, E, F, T, E, T, F, E, F], [T, E, E, F, T, E, F, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6466 (And.intro z_6502 trivial))
    (And.intro n_415 (And.intro n_420 trivial))

theorem n_422 : UpperZero (tf [T, E, E, F, T, T, E, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, E, E, F, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, T, E, E, F, E, T, F, E, F] [T, E, E, F, T, T, E, E, F, F, T, E, E, F] (by decide +kernel) n_408) [[T, E, E, F, T, T, E, E, F, E, E, F, T, F]] [([E, T, E, F, T, T, E, E, F, E, T, F, E, F], [E, T, F, E, T, T, E, E, F, E, T, F, E, F]), ([T, E, E, F, T, E, T, E, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6503 trivial)
    (And.intro n_409 (And.intro n_421 trivial))

theorem n_423 : UpperZero (tf [T, E, T, F, E, E, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, F, E, E, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, E, E, T, F, E, E, T, F, E, F] (by decide +kernel)) [[T, E, T, F, E, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, E, T, F, E, E, E, F, T, F]] [([E, T, T, F, E, E, T, F, E, E, T, F, E, F], [E, T, T, F, E, E, T, F, E, E, T, F, F, E]), ([T, E, E, F, T, E, T, F, E, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5291 (And.intro z_5314 trivial))
    (And.intro n_170 (And.intro n_410 trivial))

theorem n_424 : UpperZero (tf [E, E, T, F, T, E, F, T, E, F, T, F, E, E]) :=
  upperZero_of_pairs [E, E, T, F, T, E, F, T, E, F, T, F, E, E] (lfZero_of_mirror_dec [E, E, T, F, T, E, F, T, E, F, T, F, E, E] (by decide +kernel)) [[E, E, T, F, T, E, F, T, E, F, E, F, T, E]] [([E, E, T, F, E, T, F, T, E, F, T, F, E, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E]), ([E, E, T, F, T, E, F, E, T, F, T, F, E, E], [E, E, T, F, T, F, E, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6506 trivial)
    (And.intro n_195 (And.intro n_132 trivial))

theorem n_425 : UpperZero (tf [E, T, F, E, T, E, F, T, E, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, T, E, F, E, T, F, E] (lfZero_of_mirror_dec [E, T, F, E, T, E, F, T, E, F, E, T, F, E] (by decide +kernel)) [[E, E, F, T, T, E, F, T, E, F, E, T, F, E], [E, T, F, E, T, E, F, T, E, F, E, E, F, T]] [([E, T, F, E, E, T, F, T, E, F, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E]), ([E, T, F, E, T, E, F, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6508 (And.intro z_6509 trivial))
    (And.intro n_158 (And.intro n_44 trivial))

theorem n_426 : UpperZero (tf [E, T, E, F, T, E, F, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, F, T, E, F, T, E, F, T, E, F, E] (lfZero_of_mirror_dec [E, T, E, F, T, E, F, T, E, F, T, E, F, E] (by decide +kernel)) [] [([E, E, T, F, T, E, F, T, E, F, T, E, F, E], [E, E, T, F, T, E, F, T, E, F, T, F, E, E]), ([E, T, E, F, E, T, F, T, E, F, T, E, F, E], [E, T, F, E, E, T, F, T, E, F, T, E, F, E]), ([E, T, E, F, T, E, F, E, T, F, T, E, F, E], [E, T, F, E, T, E, F, E, T, F, T, E, F, E]), ([E, T, E, F, T, E, F, T, E, F, E, T, F, E], [E, T, F, E, T, E, F, T, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_424 (And.intro n_159 (And.intro n_126 (And.intro n_425 trivial))))

theorem n_427 : UpperZero (tf [T, E, E, F, T, E, F, T, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, F, T, E, F, T, E, E, F] (lfZero_of_mirror_dec [T, E, E, F, T, E, F, T, E, F, T, E, E, F] (by decide +kernel)) [[T, E, E, F, T, E, F, T, E, F, E, T, E, F]] [([E, T, E, F, T, E, F, T, E, F, T, E, E, F], [E, T, E, F, T, E, F, T, E, F, T, E, F, E]), ([T, E, E, F, E, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F]), ([T, E, E, F, T, E, F, E, T, F, T, E, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6513 trivial)
    (And.intro n_426 (And.intro n_274 (And.intro n_398 trivial)))

theorem n_428 : UpperZero (tf [T, E, T, F, E, E, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, F, T, E, E, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, E, E, F, T, E, E, T, F, E, F] (by decide +kernel)) [[T, E, T, F, E, E, F, T, E, E, E, F, T, F]] [([E, T, T, F, E, E, F, T, E, E, T, F, E, F], [E, T, T, F, E, E, F, T, E, E, T, F, F, E]), ([T, E, E, F, T, E, F, T, E, E, T, F, E, F], [T, E, E, F, T, E, F, T, E, F, T, E, E, F]), ([T, E, T, F, E, E, F, E, T, E, T, F, E, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6533 trivial)
    (And.intro n_171 (And.intro n_427 (And.intro n_401 trivial)))

theorem n_429 : UpperZero (tf [T, E, T, F, E, E, T, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, E, F, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, T, E, F, E, T, F, E, F] [T, E, T, F, E, E, T, F, E, E, T, F, E, F] (by decide +kernel) n_423) [[T, E, T, F, E, E, T, E, F, E, E, F, T, F]] [([E, T, T, F, E, E, T, E, F, E, T, F, E, F], [E, T, T, F, E, E, T, E, F, E, T, F, F, E]), ([T, E, E, F, T, E, T, E, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F]), ([T, E, T, F, E, E, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6538 trivial)
    (And.intro n_172 (And.intro n_421 (And.intro n_428 trivial)))

theorem n_430 : UpperZero (tf [T, E, T, F, E, T, E, E, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, E, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, E, E, F, T, F, E, F] [T, E, T, F, E, T, E, E, F, E, T, F, E, F] (by decide +kernel) n_407) [[T, E, T, F, E, T, E, E, E, F, E, F, T, F]] [([E, T, T, F, E, T, E, E, E, F, T, F, E, F], [E, T, T, F, E, T, E, E, E, F, T, F, F, E]), ([T, E, E, F, T, T, E, E, E, F, T, F, E, F], [T, E, E, F, T, T, E, E, F, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, E, F, T, F, E, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6540 trivial)
    (And.intro n_173 (And.intro n_422 (And.intro n_429 trivial)))

theorem n_431 : UpperZero (tf [T, E, T, E, F, T, E, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, F, T, E, E, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, E, F, T, E, E, T, F, E, F, E, F] [T, E, T, F, E, T, E, E, T, F, E, F, E, F] (by decide +kernel) n_385) [] [([E, T, T, E, F, T, E, E, T, F, E, F, E, F], [E, T, T, E, F, T, E, E, T, F, E, F, F, E]), ([T, E, E, T, F, T, E, E, T, F, E, F, E, F], [T, E, E, T, F, T, E, E, T, F, F, E, E, F]), ([T, E, T, E, F, E, T, E, T, F, E, F, E, F], [T, E, T, E, F, E, T, F, T, E, E, F, E, F]), ([T, E, T, E, F, T, E, E, E, F, T, F, E, F], [T, E, T, F, E, T, E, E, E, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_174 (And.intro n_298 (And.intro n_406 (And.intro n_430 trivial))))

theorem n_432 : UpperZero (tf [T, E, T, F, T, E, E, E, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, E, E, F, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, T, E, E, E, E, F, T, F, E, F] (by decide +kernel)) [[T, E, T, F, T, E, E, E, E, F, E, F, T, F]] [([E, T, T, F, T, E, E, E, E, F, T, F, E, F], [E, T, T, F, T, E, E, E, E, F, T, F, F, E]), ([T, E, T, F, E, T, E, E, E, F, T, F, E, F], [T, E, T, F, E, T, E, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5496 trivial)
    (And.intro n_175 (And.intro n_407 trivial))

theorem n_433 : UpperZero (tf [T, E, E, T, T, F, F, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, F, E, F, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6552)) [[T, E, E, T, T, F, F, E, F, E, E, T, E, F]] [([E, T, E, T, T, F, F, E, F, E, T, E, E, F], [E, T, E, T, T, F, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6554 trivial)
    (And.intro n_177 trivial)

theorem n_434 : UpperZero (tf [T, E, E, T, T, F, F, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, F, E, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, T, T, F, F, E, E, F, T, E, E, F] [T, E, E, T, T, F, F, E, F, E, T, E, E, F] (by decide +kernel) n_433) [[T, E, E, T, T, F, F, E, E, F, E, T, E, F]] [([E, T, E, T, T, F, F, E, E, F, T, E, E, F], [E, T, E, T, T, F, F, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6556 trivial)
    (And.intro n_178 trivial)

theorem n_435 : UpperZero (tf [T, E, E, T, T, F, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, T, F, F, E, E, E, T, F, E, F] [T, E, E, T, T, F, F, E, E, F, T, E, E, F] (by decide +kernel) n_434) [[T, E, E, T, T, F, F, E, E, E, E, F, T, F]] [([E, T, E, T, T, F, F, E, E, E, T, F, E, F], [E, T, E, T, T, F, F, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6559 trivial)
    (And.intro n_179 trivial)

theorem n_436 : UpperZero (tf [T, E, E, T, T, F, E, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, E, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, T, F, E, F, E, E, T, F, E, F] [T, E, E, T, T, F, F, E, E, E, T, F, E, F] (by decide +kernel) n_435) [[T, E, E, T, E, F, T, F, E, E, T, F, E, F], [T, E, E, T, T, F, E, F, E, E, E, F, T, F]] [([E, T, E, T, T, F, E, F, E, E, T, F, E, F], [E, T, E, T, T, F, E, F, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6582 (And.intro z_5437 trivial))
    (And.intro n_180 trivial)

theorem n_437 : UpperZero (tf [T, E, E, T, F, E, T, F, E, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, E, F, E] (lfZero_of_reply [T, E, E, T, F, E, T, F, E, F, T, E, F, E] [T, E, E, T, F, E, T, F, E, F, T, F, E, E] (by decide +kernel) n_290) [[T, E, E, E, F, T, T, F, E, F, T, E, F, E], [T, E, E, T, F, E, E, F, T, F, T, E, F, E], [T, E, E, T, F, E, T, F, E, F, E, T, F, E]] [([E, T, E, T, F, E, T, F, E, F, T, E, F, E], [E, T, F, T, E, E, T, F, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6586 (And.intro z_6587 (And.intro z_4883 trivial)))
    (And.intro n_181 trivial)

theorem n_438 : UpperZero (tf [E, T, F, T, E, E, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, F, T, E, E, F] (lfZero_of_reply [E, T, F, T, E, E, T, F, E, F, T, E, E, F] [E, T, F, T, E, E, T, F, E, F, T, E, F, E] (by decide +kernel) n_181) [] [([E, T, F, E, T, E, T, F, E, F, T, E, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F]), ([E, T, F, T, E, E, E, F, T, F, T, E, E, F], [E, T, F, T, E, E, E, F, T, F, T, E, F, E]), ([E, T, F, T, E, E, T, F, E, F, E, T, E, F], [E, T, F, T, E, E, T, F, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_390 (And.intro n_183 (And.intro n_46 trivial)))

theorem n_439 : UpperZero (tf [T, E, E, T, F, E, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, E, F, E] (lfZero_of_reply [T, E, E, T, F, E, F, E, T, F, T, E, F, E] [T, E, E, T, F, E, F, E, T, F, T, F, E, E] (by decide +kernel) n_289) [[T, E, E, T, F, E, F, E, T, F, E, T, F, E]] [([E, T, E, T, F, E, F, E, T, F, T, E, F, E], [E, T, F, T, E, E, F, E, T, F, T, E, F, E]), ([T, E, E, E, F, T, F, E, T, F, T, E, F, E], [T, E, E, F, E, T, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4879 trivial)
    (And.intro n_182 (And.intro n_417 trivial))

theorem n_440 : UpperZero (tf [T, E, E, T, F, E, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, F, E, T, F, T, E, E, F] [T, E, E, T, F, E, F, E, T, F, T, E, F, E] (by decide +kernel) n_439) [] [([E, T, E, T, F, E, F, E, T, F, T, E, E, F], [E, T, E, T, F, E, F, E, T, F, T, E, F, E]), ([T, E, E, E, F, T, F, E, T, F, T, E, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, T, F, E, F, E, T, F, E, T, E, F], [T, E, E, T, F, E, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_204 (And.intro n_418 (And.intro n_294 trivial)))

theorem n_441 : UpperZero (tf [T, E, E, T, F, E, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, T, F, E, F, T, E, E, F] [T, E, E, T, F, E, T, F, E, F, T, E, F, E] (by decide +kernel) n_437) [[T, E, E, E, F, T, T, F, E, F, T, E, E, F]] [([E, T, E, T, F, E, T, F, E, F, T, E, E, F], [E, T, F, T, E, E, T, F, E, F, T, E, E, F]), ([T, E, E, T, F, E, E, F, T, F, T, E, E, F], [T, E, E, T, F, E, F, E, T, F, T, E, E, F]), ([T, E, E, T, F, E, T, F, E, F, E, T, E, F], [T, E, E, T, F, E, T, F, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6590 trivial)
    (And.intro n_438 (And.intro n_440 (And.intro n_295 trivial)))

theorem n_442 : UpperZero (tf [T, E, E, T, F, E, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, F, E, T, F, E, E, T, F, E, F] [T, E, E, T, F, E, T, F, E, F, T, E, E, F] (by decide +kernel) n_441) [[E, T, E, T, F, E, T, F, E, E, T, F, E, F], [T, E, E, E, F, T, T, F, E, E, T, F, E, F], [T, E, E, T, F, E, E, F, T, E, T, F, E, F], [T, E, E, T, F, E, T, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6592 (And.intro z_6593 (And.intro z_6581 (And.intro z_5436 trivial))))
    trivial

theorem n_443 : UpperZero (tf [T, E, F, E, E, T, E, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, F, E, E, T, E, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_5014)) [[T, E, F, E, E, E, T, F, T, F, T, E, E, F], [T, E, F, E, E, T, E, F, T, F, E, T, E, F]] [([E, T, F, E, E, T, E, F, T, F, T, E, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6595 (And.intro z_6596 trivial))
    (And.intro n_412 trivial)

theorem n_444 : UpperZero (tf [T, E, F, E, E, T, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, F, E, E, T, T, F, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6594)) [[T, E, F, E, E, T, T, F, E, E, E, F, T, F]] [([E, T, F, E, E, T, T, F, E, E, T, F, E, F], [E, T, F, E, E, T, T, F, E, E, T, F, F, E]), ([T, E, F, E, E, T, E, F, T, E, T, F, E, F], [T, E, F, E, E, T, E, F, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6465 trivial)
    (And.intro n_154 (And.intro n_443 trivial))

theorem n_445 : UpperZero (tf [T, E, E, F, E, T, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, E, T, T, F, E, E, T, F, E, F] [T, E, F, E, E, T, T, F, E, E, T, F, E, F] (by decide +kernel) n_444) [[E, T, E, F, E, T, T, F, E, E, T, F, E, F], [T, E, E, F, E, T, E, F, T, E, T, F, E, F], [T, E, E, F, E, T, T, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6591 (And.intro z_6565 (And.intro z_5428 trivial)))
    trivial

theorem n_446 : UpperZero (tf [T, E, E, F, E, T, F, T, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, F, E, T, F, T, E, F, T, E, E, F] [T, E, E, F, E, T, F, T, F, E, T, E, E, F] (by decide +kernel) n_274) [[E, T, E, F, E, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, E, F, E, T, E, F]] [([T, E, E, F, E, T, F, E, T, F, T, E, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6599 (And.intro z_6601 trivial))
    (And.intro n_417 trivial)

theorem n_447 : UpperZero (tf [T, E, E, F, E, T, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, F, T, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, E, T, F, T, E, E, T, F, E, F] [T, E, E, F, E, T, F, T, E, F, T, E, E, F] (by decide +kernel) n_446) [[T, E, E, F, E, T, F, T, E, E, E, F, T, F]] [([E, T, E, F, E, T, F, T, E, E, T, F, E, F], [E, T, E, F, E, T, F, T, E, E, T, F, F, E]), ([T, E, E, F, E, T, F, E, T, E, T, F, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6605 trivial)
    (And.intro n_202 (And.intro n_418 trivial))

theorem n_448 : UpperZero (tf [T, E, E, F, E, T, T, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, E, T, T, E, F, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, E, T, T, E, F, E, T, F, E, F] [T, E, E, F, E, T, T, F, E, E, T, F, E, F] (by decide +kernel) n_445) [[T, E, E, F, E, T, T, E, F, E, E, F, T, F]] [([E, T, E, F, E, T, T, E, F, E, T, F, E, F], [E, T, E, F, E, T, T, E, F, E, T, F, F, E]), ([T, E, E, F, E, T, E, T, F, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6609 trivial)
    (And.intro n_203 (And.intro n_447 trivial))

theorem n_449 : UpperZero (tf [T, E, E, T, F, E, F, T, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, T, F, E, F, T, E, F, T, E, E, F] [T, E, E, T, F, E, F, T, F, E, T, E, E, F] (by decide +kernel) n_279) [[E, T, E, T, F, E, F, T, E, F, T, E, E, F], [T, E, E, T, F, E, F, T, E, F, E, T, E, F]] [([T, E, E, E, F, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, E, F, T, E, E, F]), ([T, E, E, T, F, E, F, E, T, F, T, E, E, F], [T, E, E, T, F, E, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6611 (And.intro z_6613 trivial))
    (And.intro n_446 (And.intro n_439 trivial))

theorem n_450 : UpperZero (tf [T, E, E, T, F, E, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, F, T, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, F, E, F, T, E, E, T, F, E, F] [T, E, E, T, F, E, F, T, E, F, T, E, E, F] (by decide +kernel) n_449) [[T, E, E, T, F, E, F, T, E, E, E, F, T, F]] [([E, T, E, T, F, E, F, T, E, E, T, F, E, F], [E, T, E, T, F, E, F, T, E, E, T, F, F, E]), ([T, E, E, E, F, T, F, T, E, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F]), ([T, E, E, T, F, E, F, E, T, E, T, F, E, F], [T, E, E, T, F, E, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6622 trivial)
    (And.intro n_205 (And.intro n_447 (And.intro n_440 trivial)))

theorem n_451 : UpperZero (tf [T, E, E, T, F, E, T, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, F, E, T, E, F, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, F, E, T, E, F, E, T, F, E, F] [T, E, E, T, F, E, T, F, E, E, T, F, E, F] (by decide +kernel) n_442) [[T, E, E, T, F, E, T, E, F, E, E, F, T, F]] [([E, T, E, T, F, E, T, E, F, E, T, F, E, F], [E, T, E, T, F, E, T, E, F, E, T, F, F, E]), ([T, E, E, E, F, T, T, E, F, E, T, F, E, F], [T, E, E, F, E, T, T, E, F, E, T, F, E, F]), ([T, E, E, T, F, E, E, T, F, E, T, F, E, F], [T, E, E, T, F, E, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6624 trivial)
    (And.intro n_206 (And.intro n_448 (And.intro n_450 trivial)))

theorem n_452 : UpperZero (tf [T, E, E, T, T, F, E, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, T, T, F, E, E, F, E, T, F, E, F] (lfZero_of_reply [T, E, E, T, T, F, E, E, F, E, T, F, E, F] [T, E, E, T, T, F, E, F, E, E, T, F, E, F] (by decide +kernel) n_436) [[T, E, E, T, T, F, E, E, F, E, E, F, T, F]] [([E, T, E, T, T, F, E, E, F, E, T, F, E, F], [E, T, E, T, T, F, E, E, F, E, T, F, F, E]), ([T, E, E, T, E, F, T, E, F, E, T, F, E, F], [T, E, E, T, F, E, T, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6685 trivial)
    (And.intro n_207 (And.intro n_451 trivial))

theorem n_453 : UpperZero (tf [T, E, T, F, E, E, T, E, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, E, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, T, E, E, F, T, F, E, F] [T, E, T, F, E, E, T, E, F, E, T, F, E, F] (by decide +kernel) n_429) [[T, E, E, F, T, E, T, E, E, F, T, F, E, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, E, E, F, E, F, T, F]] [([E, T, T, F, E, E, T, E, E, F, T, F, E, F], [E, T, T, F, E, E, T, E, E, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6686 (And.intro z_5465 (And.intro z_5470 trivial)))
    (And.intro n_209 trivial)

theorem n_454 : UpperZero (tf [T, E, T, F, E, E, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, E, T, F, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, E, T, F, E, T, F, E, F] [T, E, T, F, E, E, F, T, E, E, T, F, E, F] (by decide +kernel) n_428) [[T, E, E, F, T, E, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, E, E, F, T, T, F, E, F], [T, E, T, F, E, E, E, T, F, E, E, F, T, F]] [([E, T, T, F, E, E, E, T, F, E, T, F, E, F], [E, T, T, F, E, E, E, T, F, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5461 (And.intro z_6689 (And.intro z_6690 trivial)))
    (And.intro n_208 trivial)

theorem n_455 : UpperZero (tf [E, T, F, E, T, E, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, T, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, E, F, T, E, E, T, F, E, F] [E, T, F, E, T, E, F, T, E, E, T, F, F, E] (by decide +kernel) n_160) [[E, E, F, T, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F]] [([E, T, F, E, E, T, F, T, E, E, T, F, E, F], [E, T, F, E, E, T, F, T, E, E, T, F, F, E]), ([E, T, F, E, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6691 (And.intro z_5440 trivial))
    (And.intro n_189 (And.intro n_411 trivial))

theorem n_456 : UpperZero (tf [E, T, F, E, E, T, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, T, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, E, T, F, T, E, E, T, F, E, F] [E, T, F, E, E, T, F, T, E, E, T, F, F, E] (by decide +kernel) n_189) [[E, E, F, T, E, T, F, T, E, E, T, F, E, F], [E, T, F, E, E, T, F, T, E, E, E, F, T, F]] [([E, T, F, E, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6694 (And.intro z_6604 trivial))
    (And.intro n_412 trivial)

theorem n_457 : UpperZero (tf [E, T, F, E, T, E, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, E, E, T, F, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, E, E, T, F, E, T, F, E, F] [E, T, F, E, T, E, F, T, E, E, T, F, E, F] (by decide +kernel) n_455) [[E, E, F, T, T, E, E, T, F, E, T, F, E, F], [E, T, F, E, T, E, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, E, T, F, E, E, F, T, F]] [([E, T, F, E, E, T, E, T, F, E, T, F, E, F], [E, T, F, E, E, T, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6701 (And.intro z_6706 (And.intro z_6707 trivial)))
    (And.intro n_456 trivial)

theorem n_458 : UpperZero (tf [E, T, T, F, E, E, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, E, E, E, T, F, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, E, E, E, T, F, E, T, F, E, F] [E, T, T, F, E, E, E, T, F, E, T, F, F, E] (by decide +kernel) n_208) [[E, T, T, F, E, E, E, E, F, T, T, F, E, F], [E, T, T, F, E, E, E, T, F, E, E, F, T, F]] [([E, T, E, F, T, E, E, T, F, E, T, F, E, F], [E, T, F, E, T, E, E, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6710 (And.intro z_6711 trivial))
    (And.intro n_457 trivial)

theorem n_459 : UpperZero (tf [T, E, E, F, T, E, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, F, T, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, E, F, T, E, E, T, F, E, F] [T, E, E, F, T, E, F, T, E, F, T, E, E, F] (by decide +kernel) n_427) [[T, E, E, F, T, E, F, T, E, E, E, F, T, F]] [([E, T, E, F, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, E, F, T, E, E, T, F, E, F]), ([T, E, E, F, E, T, F, T, E, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, F, T, E, E, F]), ([T, E, E, F, T, E, F, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6712 trivial)
    (And.intro n_455 (And.intro n_446 (And.intro n_416 trivial)))

theorem n_460 : UpperZero (tf [T, E, E, F, T, E, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, E, E, T, F, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, E, E, T, F, E, T, F, E, F] [T, E, E, F, T, E, F, T, E, E, T, F, E, F] (by decide +kernel) n_459) [[T, E, E, F, T, E, E, E, F, T, T, F, E, F], [T, E, E, F, T, E, E, T, F, E, E, F, T, F]] [([E, T, E, F, T, E, E, T, F, E, T, F, E, F], [E, T, F, E, T, E, E, T, F, E, T, F, E, F]), ([T, E, E, F, E, T, E, T, F, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6735 (And.intro z_6736 trivial))
    (And.intro n_457 (And.intro n_447 trivial))

theorem n_461 : UpperZero (tf [T, E, T, F, E, E, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, F, E, T, E, T, F, E, F] [T, E, T, F, E, F, E, E, T, E, T, F, E, F] (by decide +kernel) n_401) [[E, T, T, F, E, E, F, E, T, E, T, F, E, F], [T, E, T, F, E, E, F, E, E, T, T, F, E, F], [T, E, T, F, E, E, F, E, T, E, E, F, T, F]] [([T, E, E, F, T, E, F, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5259 (And.intro z_5287 (And.intro z_6737 trivial)))
    (And.intro n_416 trivial)

theorem n_462 : UpperZero (tf [E, T, T, F, E, F, E, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, T, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, E, F, E, E, T, E, T, F, E, F] [E, T, T, F, E, F, E, E, T, E, T, F, F, E] (by decide +kernel) n_135) [[E, T, T, F, E, F, E, E, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, T, E, E, F, T, F]] [([E, T, E, F, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5257 (And.intro z_5258 trivial))
    (And.intro n_411 trivial)

theorem n_463 : UpperZero (tf [E, T, T, F, F, E, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, E, T, T, F, E, F] (lfZero_of_reply [E, T, T, F, F, E, E, E, E, T, T, F, E, F] [E, T, T, F, F, E, E, E, E, T, T, F, F, E] (by decide +kernel) n_134) [[E, T, T, F, F, E, E, E, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5256 trivial)
    trivial

theorem n_464 : UpperZero (tf [E, T, T, F, E, F, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, E, T, T, F, E, F] (lfZero_of_reply [E, T, T, F, E, F, E, E, E, T, T, F, E, F] [E, T, T, F, F, E, E, E, E, T, T, F, E, F] (by decide +kernel) n_463) [[E, T, T, F, E, F, E, E, E, T, E, F, T, F]] [([E, T, E, F, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6535 trivial)
    (And.intro n_413 trivial)

theorem n_465 : UpperZero (tf [E, T, T, F, E, E, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, E, E, F, E, T, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, E, E, F, E, T, E, T, F, E, F] [E, T, T, F, E, F, E, E, T, E, T, F, E, F] (by decide +kernel) n_462) [[E, T, T, F, E, E, F, E, T, E, E, F, T, F]] [([E, T, E, F, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([E, T, T, F, E, E, F, E, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6536 trivial)
    (And.intro n_414 (And.intro n_464 trivial))

theorem n_466 : UpperZero (tf [T, E, T, F, E, F, E, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, F, E, E, E, T, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, F, E, E, E, T, T, F, E, F] [T, E, T, F, F, E, E, E, E, T, T, F, E, F] (by decide +kernel) n_400) [[T, E, E, F, T, F, E, E, E, T, T, F, E, F], [T, E, T, F, E, F, E, E, E, T, E, F, T, F]] [([E, T, T, F, E, F, E, E, E, T, T, F, E, F], [E, T, T, F, F, E, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5280 (And.intro z_5286 trivial))
    (And.intro n_463 trivial)

theorem n_467 : UpperZero (tf [T, E, T, F, E, E, F, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, F, E, E, T, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, F, E, E, T, T, F, E, F] [T, E, T, F, E, F, E, E, E, T, T, F, E, F] (by decide +kernel) n_466) [[T, E, T, F, E, E, F, E, E, T, E, F, T, F]] [([E, T, T, F, E, E, F, E, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, E, T, T, F, E, F]), ([T, E, E, F, T, E, F, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6739 trivial)
    (And.intro n_464 (And.intro n_419 trivial))

theorem n_468 : UpperZero (tf [T, E, T, F, E, E, E, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, E, F, T, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, E, F, T, E, T, F, E, F] [T, E, T, F, E, E, F, E, T, E, T, F, E, F] (by decide +kernel) n_461) [[T, E, T, F, E, E, E, F, T, E, E, F, T, F]] [([E, T, T, F, E, E, E, F, T, E, T, F, E, F], [E, T, T, F, E, E, F, E, T, E, T, F, E, F]), ([T, E, E, F, T, E, E, F, T, E, T, F, E, F], [T, E, E, F, T, E, F, E, T, E, T, F, E, F]), ([T, E, T, F, E, E, E, F, E, T, T, F, E, F], [T, E, T, F, E, E, F, E, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6740 trivial)
    (And.intro n_465 (And.intro n_420 (And.intro n_467 trivial)))

theorem n_469 : UpperZero (tf [T, E, T, F, E, E, E, T, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, E, T, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, E, T, E, F, T, F, E, F] [T, E, T, F, E, E, E, T, F, E, T, F, E, F] (by decide +kernel) n_454) [[T, E, T, F, E, E, E, T, E, F, E, F, T, F]] [([E, T, T, F, E, E, E, T, E, F, T, F, E, F], [E, T, T, F, E, E, E, T, F, E, T, F, E, F]), ([T, E, E, F, T, E, E, T, E, F, T, F, E, F], [T, E, E, F, T, E, E, T, F, E, T, F, E, F]), ([T, E, T, F, E, E, E, E, T, F, T, F, E, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6741 trivial)
    (And.intro n_458 (And.intro n_460 (And.intro n_468 trivial)))

theorem n_470 : UpperZero (tf [T, E, T, E, F, E, T, E, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, F, E, T, E, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, E, F, E, T, E, E, F, T, F, E, F] [T, E, T, F, E, E, T, E, E, F, T, F, E, F] (by decide +kernel) n_453) [[T, E, T, E, F, E, T, E, E, F, E, F, T, F]] [([E, T, T, E, F, E, T, E, E, F, T, F, E, F], [E, T, T, E, F, E, T, E, E, F, T, F, F, E]), ([T, E, E, T, F, E, T, E, E, F, T, F, E, F], [T, E, E, T, F, E, T, E, F, E, T, F, E, F]), ([T, E, T, E, F, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6745 trivial)
    (And.intro n_211 (And.intro n_451 (And.intro n_469 trivial)))

theorem n_471 : UpperZero (tf [T, E, T, E, T, F, E, E, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, F, E, E, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, E, T, F, E, E, E, F, T, F, E, F] [T, E, T, F, T, E, E, E, E, F, T, F, E, F] (by decide +kernel) n_432) [[T, E, T, E, T, F, E, E, E, F, E, F, T, F]] [([E, T, T, E, T, F, E, E, E, F, T, F, E, F], [E, T, T, E, T, F, E, E, E, F, T, F, F, E]), ([T, E, E, T, T, F, E, E, E, F, T, F, E, F], [T, E, E, T, T, F, E, E, F, E, T, F, E, F]), ([T, E, T, E, E, F, T, E, E, F, T, F, E, F], [T, E, T, E, F, E, T, E, E, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6747 trivial)
    (And.intro n_212 (And.intro n_452 (And.intro n_470 trivial)))

theorem n_472 : UpperZero (tf [T, E, T, E, T, E, F, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, E, F, E, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, E, T, E, F, E, T, F, E, F, E, F] [T, E, T, E, T, F, E, E, T, F, E, F, E, F] (by decide +kernel) n_304) [] [([E, T, T, E, T, E, F, E, T, F, E, F, E, F], [E, T, T, E, T, E, F, E, T, F, E, F, F, E]), ([T, E, E, T, T, E, F, E, T, F, E, F, E, F], [T, E, E, T, T, E, F, E, T, F, F, E, E, F]), ([T, E, T, E, E, T, F, E, T, F, E, F, E, F], [T, E, T, E, F, T, E, E, T, F, E, F, E, F]), ([T, E, T, E, T, E, F, E, E, F, T, F, E, F], [T, E, T, E, T, F, E, E, E, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_213 (And.intro n_299 (And.intro n_431 (And.intro n_471 trivial))))

theorem n_473 : UpperZero (tf [T, E, T, E, T, E, T, F, E, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, E, T, F, E, F, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, T, E, T, F, E, F, E, F, E, F] (by decide +kernel)) [] [([E, T, T, E, T, E, T, F, E, F, E, F, E, F], [E, T, T, E, T, E, T, F, E, F, E, F, F, E]), ([T, E, E, T, T, E, T, F, E, F, E, F, E, F], [T, E, E, T, T, E, T, F, E, F, F, E, E, F]), ([T, E, T, E, E, T, T, F, E, F, E, F, E, F], [T, E, T, E, E, T, T, F, F, E, E, F, E, F]), ([T, E, T, E, T, E, E, F, T, F, E, F, E, F], [T, E, T, E, T, E, F, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_214 (And.intro n_300 (And.intro n_302 (And.intro n_472 trivial))))

theorem n_474 : UpperZero (tf [T, E, T, E, T, T, E, E, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, T, E, E, F, F, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, T, T, E, E, F, F, E, F, E, F] (by decide +kernel)) [] [([E, T, T, E, T, T, E, E, F, F, E, F, E, F], [E, T, T, E, T, T, E, E, F, F, E, F, F, E]), ([T, E, E, T, T, T, E, E, F, F, E, F, E, F], [T, E, E, T, T, T, E, E, F, F, F, E, E, F]), ([T, E, T, E, T, E, T, E, F, F, E, F, E, F], [T, E, T, E, T, E, T, F, E, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_215 (And.intro n_301 (And.intro n_473 trivial)))

theorem n_475 : UpperZero (tf [T, E, T, T, E, F, E, E, T, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, F, E, E, T, E, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, E, F, E, E, T, E, F, F, E, F] (by decide +kernel)) [[T, E, T, T, E, F, E, E, E, T, F, F, E, F]] [([E, T, T, T, E, F, E, E, T, E, F, F, E, F], [E, T, T, T, E, F, E, E, T, E, F, F, F, E]), ([T, E, T, E, T, F, E, E, T, E, F, F, E, F], [T, E, T, E, T, F, E, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6758 trivial)
    (And.intro n_216 (And.intro n_304 trivial))

theorem n_476 : UpperZero (tf [T, E, T, T, F, E, E, E, E, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, E, E, T, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, F, E, E, E, E, T, F, F, E, F] (by decide +kernel)) [[T, E, T, E, F, T, E, E, E, T, F, F, E, F]] [([E, T, T, T, F, E, E, E, E, T, F, F, E, F], [E, T, T, T, F, E, E, E, E, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6793 trivial)
    (And.intro n_217 trivial)

theorem n_477 : UpperZero (tf [T, E, T, F, T, F, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, F, E, E, E, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6800)) [[T, E, T, F, T, F, E, E, E, F, E, T, E, F]] [([E, T, T, F, T, F, E, E, E, F, T, E, E, F], [E, T, T, F, T, F, E, E, E, F, T, E, F, E]), ([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6805 trivial)
    (And.intro n_228 (And.intro n_360 trivial))

theorem n_478 : UpperZero (tf [T, E, T, F, T, F, E, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, F, E, E, E, T, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_6801)) [] [([E, T, T, F, T, F, E, E, E, T, E, F, E, F], [E, T, T, F, T, F, E, E, E, T, E, F, F, E]), ([T, E, T, F, E, F, T, E, E, T, E, F, E, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, E, T, F, T, F, E, E, E, E, T, F, E, F], [T, E, T, F, T, F, E, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_219 (And.intro n_369 (And.intro n_477 trivial)))

theorem n_479 : UpperZero (tf [T, E, T, F, T, E, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, F, E, E, T, E, F, E, F] [T, E, T, F, T, F, E, E, E, T, E, F, E, F] (by decide +kernel) n_478) [[T, E, T, F, T, E, F, E, E, E, T, F, E, F]] [([E, T, T, F, T, E, F, E, E, T, E, F, E, F], [E, T, T, F, T, E, F, E, E, T, E, F, F, E]), ([T, E, T, F, E, T, F, E, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6809 trivial)
    (And.intro n_220 (And.intro n_371 trivial))

theorem n_480 : UpperZero (tf [T, E, T, F, T, F, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, F, E, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, F, E, E, E, E, T, F, E, F] [T, E, T, F, T, F, E, E, E, F, T, E, E, F] (by decide +kernel) n_477) [[T, E, T, F, T, F, E, E, E, E, E, F, T, F]] [([E, T, T, F, T, F, E, E, E, E, T, F, E, F], [E, T, T, F, T, F, E, E, E, E, T, F, F, E]), ([T, E, T, F, E, F, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6811 trivial)
    (And.intro n_229 (And.intro n_403 trivial))

theorem n_481 : UpperZero (tf [T, E, T, F, T, E, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, F, E, E, E, T, F, E, F] [T, E, T, F, T, F, E, E, E, E, T, F, E, F] (by decide +kernel) n_480) [[T, E, T, F, T, E, F, E, E, E, E, F, T, F]] [([E, T, T, F, T, E, F, E, E, E, T, F, E, F], [E, T, T, F, T, E, F, E, E, E, T, F, F, E]), ([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, F, T, E, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6813 trivial)
    (And.intro n_230 (And.intro n_381 trivial))

theorem n_482 : UpperZero (tf [T, E, T, F, T, E, E, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, E, F, E, T, E, F, E, F] [T, E, T, F, T, E, F, E, E, T, E, F, E, F] (by decide +kernel) n_479) [] [([E, T, T, F, T, E, E, F, E, T, E, F, E, F], [E, T, T, F, T, E, E, F, E, T, E, F, F, E]), ([T, E, T, F, E, T, E, F, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, E, F, E, F]), ([T, E, T, F, T, E, E, F, E, E, T, F, E, F], [T, E, T, F, T, E, F, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_231 (And.intro n_382 (And.intro n_481 trivial)))

theorem n_483 : UpperZero (tf [T, E, T, F, T, E, E, E, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, E, F, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, E, E, F, T, E, F, E, F] [T, E, T, F, T, E, E, F, E, T, E, F, E, F] (by decide +kernel) n_482) [[T, E, T, F, E, T, E, E, F, T, E, F, E, F], [T, E, T, F, T, E, E, E, F, E, T, F, E, F]] [([E, T, T, F, T, E, E, E, F, T, E, F, E, F], [E, T, T, F, T, E, E, E, F, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6756 (And.intro z_6817 trivial))
    (And.intro n_232 trivial)

theorem n_484 : UpperZero (tf [T, E, T, F, E, T, E, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, F, E, T, E, F, E, F] [T, E, T, F, E, T, F, E, E, T, E, F, E, F] (by decide +kernel) n_382) [[T, E, E, F, T, T, E, F, E, T, E, F, E, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F]] [([E, T, T, F, E, T, E, F, E, T, E, F, E, F], [E, T, T, F, E, T, E, F, E, T, E, F, F, E]), ([T, E, T, F, E, E, T, F, E, T, E, F, E, F], [T, E, T, F, E, F, T, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6753 (And.intro z_6755 trivial))
    (And.intro n_233 (And.intro n_386 trivial))

theorem n_485 : UpperZero (tf [T, E, E, F, T, T, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, E, T, E, F, E, F] [T, E, E, F, T, T, F, E, E, T, F, E, E, F] (by decide +kernel) n_355) [[E, T, E, F, T, T, F, E, E, T, E, F, E, F], [T, E, E, F, T, E, F, T, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6818 (And.intro z_6789 (And.intro z_6752 trivial)))
    trivial

theorem n_486 : UpperZero (tf [E, T, F, E, T, T, E, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, F, E, T, E, F, E, F] (lfZero_of_reply [E, T, F, E, T, T, E, F, E, T, E, F, E, F] [E, T, F, E, T, T, E, F, E, T, E, F, F, E] (by decide +kernel) n_234) [[E, E, F, T, T, T, E, F, E, T, E, F, E, F]] [([E, T, F, E, T, E, T, F, E, T, E, F, E, F], [E, T, F, E, T, F, T, E, E, T, E, F, E, F]), ([E, T, F, E, T, T, E, F, E, E, T, F, E, F], [E, T, F, E, T, T, E, F, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6819 trivial)
    (And.intro n_388 (And.intro n_145 trivial))

theorem n_487 : UpperZero (tf [T, E, E, F, T, T, F, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, E, F, T, E, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, E, F, T, E, E, F] [T, E, E, F, T, T, F, E, F, E, T, E, E, F] (by decide +kernel) n_331) [[E, T, E, F, T, T, F, E, E, F, T, E, E, F], [T, E, E, F, T, E, F, T, E, F, T, E, E, F], [T, E, E, F, T, T, F, E, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6822 (And.intro z_6311 (And.intro z_6824 trivial)))
    trivial

theorem n_488 : UpperZero (tf [E, T, F, E, T, T, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, E, T, F, E, F] [E, T, F, E, T, T, F, E, E, E, T, F, F, E] (by decide +kernel) n_144) [[E, E, F, T, T, T, F, E, E, E, T, F, E, F], [E, T, F, E, T, T, F, E, E, E, E, F, T, F]] [([E, T, F, E, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, E, F, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6826 (And.intro z_6827 trivial))
    (And.intro n_160 trivial)

theorem n_489 : UpperZero (tf [T, E, E, F, T, T, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, E, F, T, T, F, E, E, E, T, F, E, F] [T, E, E, F, T, T, F, E, E, F, T, E, E, F] (by decide +kernel) n_487) [[T, E, E, F, T, T, F, E, E, E, E, F, T, F]] [([E, T, E, F, T, T, F, E, E, E, T, F, E, F], [E, T, F, E, T, T, F, E, E, E, T, F, E, F]), ([T, E, E, F, T, E, F, T, E, E, T, F, E, F], [T, E, E, F, T, E, F, T, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6828 trivial)
    (And.intro n_488 (And.intro n_427 trivial))

theorem n_490 : UpperZero (tf [T, E, E, F, T, T, E, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, E, F, T, T, E, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, E, F, T, T, E, F, E, T, E, F, E, F] [T, E, E, F, T, T, F, E, E, T, E, F, E, F] (by decide +kernel) n_485) [] [([E, T, E, F, T, T, E, F, E, T, E, F, E, F], [E, T, F, E, T, T, E, F, E, T, E, F, E, F]), ([T, E, E, F, T, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, F, T, E, E, T, E, F, E, F]), ([T, E, E, F, T, T, E, F, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_486 (And.intro n_392 (And.intro n_489 trivial)))

theorem n_491 : UpperZero (tf [T, E, T, F, E, T, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, E, E, T, F, E, F] [T, E, T, F, F, T, E, E, E, E, T, F, E, F] (by decide +kernel) n_381) [[T, E, T, F, E, E, F, T, E, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, E, E, F, T, F]] [([E, T, T, F, E, T, F, E, E, E, T, F, E, F], [E, T, T, F, E, T, F, E, E, E, T, F, F, E]), ([T, E, E, F, T, T, F, E, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6150 (And.intro z_6830 trivial))
    (And.intro n_236 (And.intro n_487 trivial))

theorem n_492 : UpperZero (tf [T, E, T, F, E, T, E, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, F, E, E, T, F, E, F] [T, E, T, F, E, T, F, E, E, E, T, F, E, F] (by decide +kernel) n_491) [[T, E, T, F, E, T, E, F, E, E, E, F, T, F]] [([E, T, T, F, E, T, E, F, E, E, T, F, E, F], [E, T, T, F, E, T, E, F, E, E, T, F, F, E]), ([T, E, E, F, T, T, E, F, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F]), ([T, E, T, F, E, E, T, F, E, E, T, F, E, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6832 trivial)
    (And.intro n_237 (And.intro n_489 (And.intro n_404 trivial)))

theorem n_493 : UpperZero (tf [T, E, T, F, E, T, E, E, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, E, F, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, E, F, T, E, F, E, F] [T, E, T, F, E, T, E, F, E, T, E, F, E, F] (by decide +kernel) n_484) [] [([E, T, T, F, E, T, E, E, F, T, E, F, E, F], [E, T, T, F, E, T, E, E, F, T, E, F, F, E]), ([T, E, E, F, T, T, E, E, F, T, E, F, E, F], [T, E, E, F, T, T, E, F, E, T, E, F, E, F]), ([T, E, T, F, E, E, T, E, F, T, E, F, E, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F]), ([T, E, T, F, E, T, E, E, F, E, T, F, E, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_238 (And.intro n_490 (And.intro n_405 (And.intro n_492 trivial))))

theorem n_494 : UpperZero (tf [T, E, T, F, T, E, E, E, E, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, E, E, T, F, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, E, E, E, T, F, F, E, F] [T, E, T, F, T, E, E, E, F, T, E, F, E, F] (by decide +kernel) n_483) [] [([E, T, T, F, T, E, E, E, E, T, F, F, E, F], [E, T, T, F, T, E, E, E, E, T, F, F, F, E]), ([T, E, T, F, E, T, E, E, E, T, F, F, E, F], [T, E, T, F, E, T, E, E, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_239 (And.intro n_493 trivial))

theorem n_495 : UpperZero (tf [T, E, T, T, E, F, E, E, E, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, F, E, E, E, T, F, F, E, F] (lfZero_of_reply [T, E, T, T, E, F, E, E, E, T, F, F, E, F] [T, E, T, T, F, E, E, E, E, T, F, F, E, F] (by decide +kernel) n_476) [] [([E, T, T, T, E, F, E, E, E, T, F, F, E, F], [E, T, T, T, E, F, E, E, E, T, F, F, F, E]), ([T, E, T, E, T, F, E, E, E, T, F, F, E, F], [T, E, T, F, T, E, E, E, E, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_240 (And.intro n_494 trivial))

theorem n_496 : UpperZero (tf [T, E, T, T, E, E, F, E, T, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, E, F, E, T, E, F, F, E, F] (lfZero_of_reply [T, E, T, T, E, E, F, E, T, E, F, F, E, F] [T, E, T, T, E, F, E, E, T, E, F, F, E, F] (by decide +kernel) n_475) [] [([E, T, T, T, E, E, F, E, T, E, F, F, E, F], [E, T, T, T, E, E, F, E, T, E, F, F, F, E]), ([T, E, T, E, T, E, F, E, T, E, F, F, E, F], [T, E, T, E, T, E, F, E, T, F, E, F, E, F]), ([T, E, T, T, E, E, F, E, E, T, F, F, E, F], [T, E, T, T, E, F, E, E, E, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_241 (And.intro n_472 (And.intro n_495 trivial)))

theorem n_497 : UpperZero (tf [T, E, T, T, E, E, T, F, E, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, E, T, F, E, E, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, E, E, T, F, E, E, F, F, E, F] (by decide +kernel)) [] [([E, T, T, T, E, E, T, F, E, E, F, F, E, F], [E, T, T, T, E, E, T, F, E, E, F, F, F, E]), ([T, E, T, E, T, E, T, F, E, E, F, F, E, F], [T, E, T, E, T, E, T, F, E, F, E, F, E, F]), ([T, E, T, T, E, E, E, F, T, E, F, F, E, F], [T, E, T, T, E, E, F, E, T, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_242 (And.intro n_473 (And.intro n_496 trivial)))

theorem n_498 : UpperZero (tf [T, E, T, T, E, T, E, E, F, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, T, E, E, F, E, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, E, T, E, E, F, E, F, F, E, F] (by decide +kernel)) [] [([E, T, T, T, E, T, E, E, F, E, F, F, E, F], [E, T, T, T, E, T, E, E, F, E, F, F, F, E]), ([T, E, T, E, T, T, E, E, F, E, F, F, E, F], [T, E, T, E, T, T, E, E, F, F, E, F, E, F]), ([T, E, T, T, E, E, T, E, F, E, F, F, E, F], [T, E, T, T, E, E, T, F, E, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_243 (And.intro n_474 (And.intro n_497 trivial)))

theorem n_499 : UpperZero (tf [T, E, T, T, T, E, E, E, E, F, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, T, E, E, E, E, F, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, T, E, E, E, E, F, F, F, E, F] (by decide +kernel)) [] [([E, T, T, T, T, E, E, E, E, F, F, F, E, F], [E, T, T, T, T, E, E, E, E, F, F, F, F, E]), ([T, E, T, T, E, T, E, E, E, F, F, F, E, F], [T, E, T, T, E, T, E, E, F, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_244 (And.intro n_498 trivial))

theorem n_500 : UpperZero (tf [T, T, E, E, E, T, T, F, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, E, T, T, F, F, E, E, E, F, F] (lfZero_of_mirror_dec [T, T, E, E, E, T, T, F, F, E, E, E, F, F] (by decide +kernel)) [] [([T, E, T, E, E, T, T, F, F, E, E, E, F, F], [T, E, T, E, E, T, T, F, F, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_302 trivial)

theorem n_501 : UpperZero (tf [T, T, E, E, T, F, E, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, E, E, T, F, E, E, F, F] (lfZero_of_mirror_dec [T, T, E, E, T, F, E, E, T, F, E, E, F, F] (by decide +kernel)) [[T, T, E, E, E, F, T, E, T, F, E, E, F, F], [T, T, E, E, T, F, E, E, E, F, T, E, F, F]] [([T, E, T, E, T, F, E, E, T, F, E, E, F, F], [T, E, T, E, T, F, E, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6983 (And.intro z_7015 trivial))
    (And.intro n_304 trivial)

theorem n_502 : UpperZero (tf [T, T, E, F, E, F, E, T, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, F, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7039)) [[T, T, E, F, E, F, E, E, F, T, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, E, T, E, F]] [([T, E, T, F, E, F, E, T, F, E, T, E, E, F], [T, E, T, F, E, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7074 (And.intro z_7076 trivial))
    (And.intro n_316 trivial)

theorem n_503 : UpperZero (tf [T, T, E, F, E, F, E, T, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, T, F, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7040)) [] [([T, E, T, F, E, F, E, T, T, F, E, E, E, F], [T, E, T, F, F, E, E, T, T, F, E, E, E, F]), ([T, T, E, F, E, F, E, T, E, F, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_333 (And.intro n_502 trivial))

theorem n_504 : UpperZero (tf [T, T, E, F, E, T, F, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, F, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7045)) [[T, T, E, F, E, T, F, E, F, E, E, T, E, F]] [([T, E, T, F, E, T, F, E, F, E, T, E, E, F], [T, E, T, F, E, T, F, E, F, E, T, E, F, E]), ([T, T, E, F, E, E, F, T, F, E, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7100 trivial)
    (And.intro n_318 (And.intro n_502 trivial))

theorem n_505 : UpperZero (tf [T, T, E, F, E, T, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, T, F, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7046)) [] [([T, E, T, F, E, T, F, E, T, F, E, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F, E]), ([T, T, E, F, E, E, F, T, T, F, E, E, E, F], [T, T, E, F, E, F, E, T, T, F, E, E, E, F]), ([T, T, E, F, E, T, F, E, E, F, T, E, E, F], [T, T, E, F, E, T, F, E, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_319 (And.intro n_503 (And.intro n_504 trivial)))

theorem n_506 : UpperZero (tf [T, T, E, F, E, T, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, T, E, F, E, E, F] [T, T, E, F, E, T, F, E, T, F, E, E, E, F] (by decide +kernel) n_505) [[T, T, E, F, E, E, F, T, T, E, F, E, E, F], [T, T, E, F, E, T, F, E, E, T, F, E, E, F]] [([T, E, T, F, E, T, F, E, T, E, F, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7112 (And.intro z_7117 trivial))
    (And.intro n_320 trivial)

theorem n_507 : UpperZero (tf [T, T, E, F, E, F, E, T, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, T, E, F, E, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, T, E, F, E, E, F] [T, T, E, F, E, F, E, T, T, F, E, E, E, F] (by decide +kernel) n_503) [[T, T, E, F, E, F, E, T, E, T, F, E, E, F]] [([T, E, T, F, E, F, E, T, T, E, F, E, E, F], [T, E, T, F, F, E, E, T, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7111 trivial)
    (And.intro n_334 trivial)

theorem n_508 : UpperZero (tf [T, T, E, F, E, F, E, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7111)) [[T, T, E, F, E, F, E, E, T, T, F, E, E, F], [T, T, E, F, E, F, E, T, E, E, F, T, E, F]] [([T, E, T, F, E, F, E, T, E, T, F, E, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7124 (And.intro z_7126 trivial))
    (And.intro n_335 trivial)

theorem n_509 : UpperZero (tf [T, T, E, F, E, F, E, T, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, T, E, E, F, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, T, E, E, F, E, F] [T, T, E, F, E, F, E, T, T, E, F, E, E, F] (by decide +kernel) n_507) [] [([T, E, T, F, E, F, E, T, T, E, E, F, E, F], [T, E, T, F, E, F, E, T, T, E, F, E, E, F]), ([T, T, E, F, E, F, E, T, E, T, E, F, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_336 (And.intro n_508 trivial))

theorem n_510 : UpperZero (tf [T, T, E, F, E, T, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7117)) [[T, T, E, F, E, T, F, E, E, E, F, T, E, F]] [([T, E, T, F, E, T, F, E, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, F, T, E, E, E, F]), ([T, T, E, F, E, E, F, T, E, T, F, E, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7133 trivial)
    (And.intro n_341 (And.intro n_508 trivial))

theorem n_511 : UpperZero (tf [T, T, E, F, E, T, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, T, E, E, F, E, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, T, E, E, F, E, F] [T, T, E, F, E, T, F, E, T, E, F, E, E, F] (by decide +kernel) n_506) [] [([T, E, T, F, E, T, F, E, T, E, E, F, E, F], [T, E, T, F, E, T, F, E, T, E, F, E, E, F]), ([T, T, E, F, E, E, F, T, T, E, E, F, E, F], [T, T, E, F, E, F, E, T, T, E, E, F, E, F]), ([T, T, E, F, E, T, F, E, E, T, E, F, E, F], [T, T, E, F, E, T, F, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_342 (And.intro n_509 (And.intro n_510 trivial)))

theorem n_512 : UpperZero (tf [T, T, E, F, E, T, F, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, T, E, E, E, F, F] [T, T, E, F, E, T, F, E, T, E, E, F, E, F] (by decide +kernel) n_511) [[T, T, E, F, E, E, F, T, T, E, E, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, E, F, F]] [([T, E, T, F, E, T, F, E, T, E, E, E, F, F], [T, E, T, F, E, T, F, E, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7141 (And.intro z_7145 trivial))
    (And.intro n_343 trivial)

theorem n_513 : UpperZero (tf [T, T, E, F, E, F, T, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, E, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7150)) [[T, T, E, F, E, F, T, E, E, F, E, T, E, F]] [([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, T, E, F, E, F, E, T, E, F, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7153 trivial)
    (And.intro n_360 (And.intro n_502 trivial))

theorem n_514 : UpperZero (tf [T, T, E, F, E, F, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, E, T, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7151)) [] [([T, E, T, F, E, F, T, E, E, T, E, F, E, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, T, E, F, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F]), ([T, T, E, F, E, F, T, E, E, E, T, F, E, F], [T, T, E, F, E, F, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_369 (And.intro n_508 (And.intro n_513 trivial)))

theorem n_515 : UpperZero (tf [T, T, E, F, E, F, T, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, T, E, E, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_7152)) [] [([T, E, T, F, E, F, T, E, T, E, E, E, F, F], [T, E, T, F, E, F, T, E, T, E, E, F, E, F]), ([T, T, E, F, E, F, E, T, T, E, E, E, F, F], [T, T, E, F, E, F, E, T, T, E, E, F, E, F]), ([T, T, E, F, E, F, T, E, E, T, E, E, F, F], [T, T, E, F, E, F, T, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_370 (And.intro n_509 (And.intro n_514 trivial)))

theorem n_516 : UpperZero (tf [T, T, E, F, E, T, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, E, T, E, F, E, F] [T, T, E, F, E, T, F, E, E, T, F, E, E, F] (by decide +kernel) n_510) [[T, T, E, F, E, E, F, T, E, T, E, F, E, F], [T, T, E, F, E, T, F, E, E, E, T, F, E, F]] [([T, E, T, F, E, T, F, E, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7154 (And.intro z_7144 trivial))
    (And.intro n_371 trivial)

theorem n_517 : UpperZero (tf [T, T, E, F, E, F, E, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, E, T, E, F, E, F] [T, T, E, F, E, F, E, T, E, T, F, E, E, F] (by decide +kernel) n_508) [[T, T, E, F, E, F, E, E, T, T, E, F, E, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F]] [([T, E, T, F, E, F, E, T, E, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7135 (And.intro z_7139 trivial))
    (And.intro n_372 trivial)

theorem n_518 : UpperZero (tf [T, T, E, F, F, E, E, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, F, E, E, E, T, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7107)) [[T, T, E, F, F, E, E, E, T, E, F, T, E, F]] [([T, E, T, F, F, E, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7123 trivial)
    (And.intro n_373 trivial)

theorem n_519 : UpperZero (tf [T, T, E, F, E, F, E, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, T, F, E, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, E, T, T, F, E, E, F] [T, T, E, F, F, E, E, E, T, T, F, E, E, F] (by decide +kernel) n_518) [[T, T, E, F, E, F, E, E, T, E, F, T, E, F]] [([T, E, T, F, E, F, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7160 trivial)
    (And.intro n_374 trivial)

theorem n_520 : UpperZero (tf [T, T, E, F, E, F, E, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_7167)) [[T, T, E, F, E, F, E, E, T, F, E, F, T, E]] [([T, E, T, F, E, F, E, E, T, F, T, F, E, E], [T, E, T, F, F, E, E, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7186 trivial)
    (And.intro n_312 trivial)

theorem n_521 : UpperZero (tf [T, T, E, F, E, F, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, F, T, E, F, E] (lfZero_of_reply [T, T, E, F, E, F, E, E, T, F, T, E, F, E] [T, T, E, F, E, F, E, E, T, F, T, F, E, E] (by decide +kernel) n_520) [[T, T, E, F, E, F, E, E, T, F, E, T, F, E]] [([T, E, T, F, E, F, E, E, T, F, T, E, F, E], [T, E, T, F, F, E, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7195 trivial)
    (And.intro n_375 trivial)

theorem n_522 : UpperZero (tf [T, T, E, F, E, F, E, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, F, T, E, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, E, T, F, T, E, E, F] [T, T, E, F, E, F, E, E, T, F, T, E, F, E] (by decide +kernel) n_521) [[T, T, E, F, E, F, E, E, T, F, E, T, E, F]] [([T, E, T, F, E, F, E, E, T, F, T, E, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7197 trivial)
    (And.intro n_376 trivial)

theorem n_523 : UpperZero (tf [T, T, E, F, E, F, E, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, T, E, F, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, E, T, T, E, F, E, F] [T, T, E, F, E, F, E, E, T, T, F, E, E, F] (by decide +kernel) n_519) [] [([T, E, T, F, E, F, E, E, T, T, E, F, E, F], [T, E, T, F, F, E, E, E, T, T, E, F, E, F]), ([T, T, E, F, E, F, E, E, T, E, T, F, E, F], [T, T, E, F, E, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_377 (And.intro n_522 trivial))

theorem n_524 : UpperZero (tf [T, T, E, F, E, F, E, T, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, E, F, T, E, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, E, F, T, E, E, F] [T, T, E, F, E, F, E, T, F, E, T, E, E, F] (by decide +kernel) n_502) [[T, T, E, F, E, F, E, T, E, F, E, T, E, F]] [([T, E, T, F, E, F, E, T, E, F, T, E, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, E, F]), ([T, T, E, F, E, F, E, E, T, F, T, E, E, F], [T, T, E, F, E, F, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7199 trivial)
    (And.intro n_378 (And.intro n_521 trivial))

theorem n_525 : UpperZero (tf [T, T, E, F, E, F, E, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, E, E, T, F, E, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, E, E, T, F, E, F] [T, T, E, F, E, F, E, T, E, F, T, E, E, F] (by decide +kernel) n_524) [[T, T, E, F, E, F, E, T, E, E, E, F, T, F]] [([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F]), ([T, T, E, F, E, F, E, E, T, E, T, F, E, F], [T, T, E, F, E, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7207 trivial)
    (And.intro n_379 (And.intro n_522 trivial))

theorem n_526 : UpperZero (tf [T, T, E, F, E, F, E, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, F, E, T, E, T, E, E, F, F] [T, T, E, F, E, F, E, T, E, T, E, F, E, F] (by decide +kernel) n_517) [] [([T, E, T, F, E, F, E, T, E, T, E, E, F, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F]), ([T, T, E, F, E, F, E, E, T, T, E, E, F, F], [T, T, E, F, E, F, E, E, T, T, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_380 (And.intro n_523 (And.intro n_525 trivial)))

theorem n_527 : UpperZero (tf [T, T, E, F, E, T, F, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, F, T, E, E, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, E, F, T, E, E, F] [T, T, E, F, E, T, F, E, F, E, T, E, E, F] (by decide +kernel) n_504) [[T, E, T, F, E, T, F, E, E, F, T, E, E, F], [T, T, E, F, E, T, F, E, E, F, E, T, E, F]] [([T, T, E, F, E, E, F, T, E, F, T, E, E, F], [T, T, E, F, E, F, E, T, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_5747 (And.intro z_7209 trivial))
    (And.intro n_524 trivial)

theorem n_528 : UpperZero (tf [T, T, E, F, E, T, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, E, E, T, F, E, F] [T, T, E, F, E, T, F, E, E, F, T, E, E, F] (by decide +kernel) n_527) [[T, T, E, F, E, T, F, E, E, E, E, F, T, F]] [([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, F, T, E, E, E, E, T, F, E, F]), ([T, T, E, F, E, E, F, T, E, E, T, F, E, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7210 trivial)
    (And.intro n_381 (And.intro n_525 trivial))

theorem n_529 : UpperZero (tf [T, T, E, F, E, T, F, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, E, T, E, E, F, F] [T, T, E, F, E, T, F, E, E, T, E, F, E, F] (by decide +kernel) n_516) [] [([T, E, T, F, E, T, F, E, E, T, E, E, F, F], [T, E, T, F, E, T, F, E, E, T, E, F, E, F]), ([T, T, E, F, E, E, F, T, E, T, E, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, E, F, F]), ([T, T, E, F, E, T, F, E, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_382 (And.intro n_526 (And.intro n_528 trivial)))

theorem n_530 : UpperZero (tf [T, T, E, F, E, T, E, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, F, T, E, E, E, F, F] [T, T, E, F, E, T, F, E, T, E, E, E, F, F] (by decide +kernel) n_512) [] [([T, E, T, F, E, T, E, F, T, E, E, E, F, F], [T, E, T, F, E, T, E, F, T, E, E, F, E, F]), ([T, T, E, F, E, E, T, F, T, E, E, E, F, F], [T, T, E, F, E, F, T, E, T, E, E, E, F, F]), ([T, T, E, F, E, T, E, F, E, T, E, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_383 (And.intro n_515 (And.intro n_529 trivial)))

theorem n_531 : UpperZero (tf [T, T, E, F, E, E, T, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, T, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, T, F, T, E, E, E, F, F] [T, T, E, F, E, F, T, E, T, E, E, E, F, F] (by decide +kernel) n_515) [[T, T, E, F, E, E, T, F, E, T, E, E, F, F]] [([T, E, T, F, E, E, T, F, T, E, E, E, F, F], [T, E, T, F, E, E, T, F, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7216 trivial)
    (And.intro n_384 trivial)

theorem n_532 : UpperZero (tf [T, T, E, F, E, T, E, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, E, T, F, E, E, F, F] [T, T, E, F, E, T, E, F, T, E, E, E, F, F] (by decide +kernel) n_530) [[T, T, E, F, E, T, E, E, E, F, T, E, F, F]] [([T, E, T, F, E, T, E, E, T, F, E, E, F, F], [T, E, T, F, E, T, E, E, T, F, E, F, E, F]), ([T, T, E, F, E, E, T, E, T, F, E, E, F, F], [T, T, E, F, E, E, T, F, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7219 trivial)
    (And.intro n_385 (And.intro n_531 trivial))

theorem n_533 : UpperZero (tf [T, T, E, F, E, F, T, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, F, T, E, E, T, E, E, F, F] [T, T, E, F, E, F, T, E, E, T, E, F, E, F] (by decide +kernel) n_514) [[T, T, E, F, E, F, T, E, E, E, T, E, F, F]] [([T, E, T, F, E, F, T, E, E, T, E, E, F, F], [T, E, T, F, E, F, T, E, E, T, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, T, E, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7215 trivial)
    (And.intro n_386 (And.intro n_517 trivial))

theorem n_534 : UpperZero (tf [T, T, E, F, E, F, E, E, T, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, F, E, E, T, T, E, E, F, F] [T, T, E, F, E, F, E, E, T, T, E, F, E, F] (by decide +kernel) n_523) [[T, T, E, F, E, F, E, E, T, E, T, E, F, F]] [([T, E, T, F, E, F, E, E, T, T, E, E, F, F], [T, E, T, F, E, F, E, E, T, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7212 trivial)
    (And.intro n_393 trivial)

theorem n_535 : UpperZero (tf [T, T, E, F, E, F, E, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, E, E, T, E, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, E, F, E, E, T, E, T, E, F, F] (by decide +kernel)) [[T, T, E, F, E, F, E, E, E, T, T, E, F, F], [T, T, E, F, E, F, E, E, T, E, E, T, F, F]] [([T, E, T, F, E, F, E, E, T, E, T, E, F, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7227 (And.intro z_7230 trivial))
    (And.intro n_401 trivial)

theorem n_536 : UpperZero (tf [T, T, E, F, E, E, F, E, T, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, F, E, T, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, F, E, T, T, E, E, F, F] [T, T, E, F, E, F, E, E, T, T, E, E, F, F] (by decide +kernel) n_534) [] [([T, E, T, F, E, E, F, E, T, T, E, E, F, F], [T, E, T, F, E, E, F, E, T, T, E, F, E, F]), ([T, T, E, F, E, E, F, E, T, E, T, E, F, F], [T, T, E, F, E, F, E, E, T, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_402 (And.intro n_535 trivial))

theorem n_537 : UpperZero (tf [T, T, E, F, E, F, T, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, E, E, T, F, E, F] (lfZero_of_reply [T, T, E, F, E, F, T, E, E, E, T, F, E, F] [T, T, E, F, E, F, T, E, E, F, T, E, E, F] (by decide +kernel) n_513) [[T, T, E, F, E, F, T, E, E, E, E, F, T, F]] [([T, E, T, F, E, F, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, E, T, F, E, F]), ([T, T, E, F, E, F, E, T, E, E, T, F, E, F], [T, T, E, F, E, F, E, T, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7231 trivial)
    (And.intro n_403 (And.intro n_524 trivial))

theorem n_538 : UpperZero (tf [T, T, E, F, E, F, T, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, F, T, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, F, T, E, E, E, T, E, F, F] [T, T, E, F, E, F, T, E, E, E, T, F, E, F] (by decide +kernel) n_537) [[T, T, E, F, E, F, T, E, E, E, E, T, F, F]] [([T, E, T, F, E, F, T, E, E, E, T, E, F, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F]), ([T, T, E, F, E, F, E, T, E, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7234 trivial)
    (And.intro n_404 (And.intro n_525 trivial))

theorem n_539 : UpperZero (tf [T, T, E, F, E, E, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, T, F, E, T, E, E, F, F] [T, T, E, F, E, F, T, E, E, T, E, E, F, F] (by decide +kernel) n_533) [] [([T, E, T, F, E, E, T, F, E, T, E, E, F, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F]), ([T, T, E, F, E, E, E, F, T, T, E, E, F, F], [T, T, E, F, E, E, F, E, T, T, E, E, F, F]), ([T, T, E, F, E, E, T, F, E, E, T, E, F, F], [T, T, E, F, E, F, T, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_405 (And.intro n_536 (And.intro n_538 trivial)))

theorem n_540 : UpperZero (tf [T, T, E, E, F, E, T, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, E, T, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, E, T, F, T, E, E, E, F, F] [T, T, E, F, E, E, T, F, T, E, E, E, F, F] (by decide +kernel) n_531) [] [([T, E, T, E, F, E, T, F, T, E, E, E, F, F], [T, E, T, E, F, E, T, F, T, E, E, F, E, F]), ([T, T, E, E, F, E, T, F, E, T, E, E, F, F], [T, T, E, F, E, E, T, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_406 (And.intro n_539 trivial))

theorem n_541 : UpperZero (tf [T, T, E, F, E, T, E, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, E, F, E, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, E, T, E, E, F, E, T, E, F, F] (by decide +kernel)) [[T, T, E, F, E, E, T, E, F, E, T, E, F, F], [T, T, E, F, E, T, E, E, F, E, E, T, F, F]] [([T, E, T, F, E, T, E, E, F, E, T, E, F, F], [T, E, T, F, E, T, E, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7218 (And.intro z_7235 trivial))
    (And.intro n_407 trivial)

theorem n_542 : UpperZero (tf [T, T, E, F, E, E, T, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, T, F, E, E, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, E, E, T, F, E, E, T, E, F, F] (by decide +kernel)) [[T, T, E, F, E, E, E, F, T, E, T, E, F, F], [T, T, E, F, E, E, T, F, E, E, E, T, F, F]] [([T, E, T, F, E, E, T, F, E, E, T, E, F, F], [T, E, T, F, E, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6927 (And.intro z_7236 trivial))
    (And.intro n_423 trivial)

theorem n_543 : UpperZero (tf [T, T, E, F, E, E, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, F, T, E, E, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, E, E, F, T, E, E, T, E, F, F] (by decide +kernel)) [[T, T, E, F, E, E, F, T, E, E, E, T, F, F]] [([T, E, T, F, E, E, F, T, E, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F]), ([T, T, E, F, E, E, F, E, T, E, T, E, F, F], [T, T, E, F, E, F, E, E, T, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7239 trivial)
    (And.intro n_428 (And.intro n_535 trivial))

theorem n_544 : UpperZero (tf [T, T, E, F, E, E, T, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, T, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, T, E, F, E, T, E, F, F] [T, T, E, F, E, E, T, F, E, E, T, E, F, F] (by decide +kernel) n_542) [[T, T, E, F, E, E, T, E, F, E, E, T, F, F]] [([T, E, T, F, E, E, T, E, F, E, T, E, F, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F]), ([T, T, E, F, E, E, E, T, F, E, T, E, F, F], [T, T, E, F, E, E, F, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7294 trivial)
    (And.intro n_429 (And.intro n_543 trivial))

theorem n_545 : UpperZero (tf [T, T, E, F, E, T, E, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, E, E, F, T, E, F, F] [T, T, E, F, E, T, E, E, F, E, T, E, F, F] (by decide +kernel) n_541) [[T, T, E, F, E, T, E, E, E, F, E, T, F, F]] [([T, E, T, F, E, T, E, E, E, F, T, E, F, F], [T, E, T, F, E, T, E, E, E, F, T, F, E, F]), ([T, T, E, F, E, E, T, E, E, F, T, E, F, F], [T, T, E, F, E, E, T, E, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7300 trivial)
    (And.intro n_430 (And.intro n_544 trivial))

theorem n_546 : UpperZero (tf [T, T, E, E, F, T, E, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, E, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, T, E, E, T, F, E, E, F, F] [T, T, E, F, E, T, E, E, T, F, E, E, F, F] (by decide +kernel) n_532) [] [([T, E, T, E, F, T, E, E, T, F, E, E, F, F], [T, E, T, E, F, T, E, E, T, F, E, F, E, F]), ([T, T, E, E, F, E, T, E, T, F, E, E, F, F], [T, T, E, E, F, E, T, F, T, E, E, E, F, F]), ([T, T, E, E, F, T, E, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_431 (And.intro n_540 (And.intro n_545 trivial)))

theorem n_547 : UpperZero (tf [T, T, E, F, T, E, E, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, E, E, E, F, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, T, E, E, E, E, F, T, E, F, F] (by decide +kernel)) [[T, T, E, F, T, E, E, E, E, F, E, T, F, F]] [([T, E, T, F, T, E, E, E, E, F, T, E, F, F], [T, E, T, F, T, E, E, E, E, F, T, F, E, F]), ([T, T, E, F, E, T, E, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7014 trivial)
    (And.intro n_432 (And.intro n_541 trivial))

theorem n_548 : UpperZero (tf [T, T, E, F, E, E, T, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, T, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, T, E, E, F, T, E, F, F] [T, T, E, F, E, E, T, E, F, E, T, E, F, F] (by decide +kernel) n_544) [[T, T, E, F, E, E, E, T, E, F, T, E, F, F], [T, T, E, F, E, E, T, E, E, F, E, T, F, F]] [([T, E, T, F, E, E, T, E, E, F, T, E, F, F], [T, E, T, F, E, E, T, E, E, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6963 (And.intro z_6981 trivial))
    (And.intro n_453 trivial)

theorem n_549 : UpperZero (tf [T, T, E, F, E, E, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, E, T, F, E, T, E, F, F] [T, T, E, F, E, E, F, T, E, E, T, E, F, F] (by decide +kernel) n_543) [[T, T, E, F, E, E, E, E, F, T, T, E, F, F], [T, T, E, F, E, E, E, T, F, E, E, T, F, F]] [([T, E, T, F, E, E, E, T, F, E, T, E, F, F], [T, E, T, F, E, E, E, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7306 (And.intro z_7307 trivial))
    (And.intro n_454 trivial)

theorem n_550 : UpperZero (tf [T, T, E, F, E, E, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, F, E, T, E, T, E, F, F] [T, T, E, F, E, F, E, E, T, E, T, E, F, F] (by decide +kernel) n_535) [[T, T, E, F, E, E, F, E, E, T, T, E, F, F], [T, T, E, F, E, E, F, E, T, E, E, T, F, F]] [([T, E, T, F, E, E, F, E, T, E, T, E, F, F], [T, E, T, F, E, E, F, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7312 (And.intro z_7314 trivial))
    (And.intro n_461 trivial)

theorem n_551 : UpperZero (tf [T, T, E, F, E, E, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, E, F, T, E, T, E, F, F] [T, T, E, F, E, E, F, E, T, E, T, E, F, F] (by decide +kernel) n_550) [[T, T, E, F, E, E, E, F, E, T, T, E, F, F], [T, T, E, F, E, E, E, F, T, E, E, T, F, F]] [([T, E, T, F, E, E, E, F, T, E, T, E, F, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7331 (And.intro z_7332 trivial))
    (And.intro n_468 trivial)

theorem n_552 : UpperZero (tf [T, T, E, F, E, E, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, E, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, E, E, T, E, F, T, E, F, F] [T, T, E, F, E, E, E, T, F, E, T, E, F, F] (by decide +kernel) n_549) [[T, T, E, F, E, E, E, T, E, F, E, T, F, F]] [([T, E, T, F, E, E, E, T, E, F, T, E, F, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F]), ([T, T, E, F, E, E, E, E, T, F, T, E, F, F], [T, T, E, F, E, E, E, F, T, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7395 trivial)
    (And.intro n_469 (And.intro n_551 trivial))

theorem n_553 : UpperZero (tf [T, T, E, E, F, E, T, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, E, T, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, E, F, E, T, E, E, F, T, E, F, F] [T, T, E, F, E, E, T, E, E, F, T, E, F, F] (by decide +kernel) n_548) [[T, T, E, E, F, E, T, E, E, F, E, T, F, F]] [([T, E, T, E, F, E, T, E, E, F, T, E, F, F], [T, E, T, E, F, E, T, E, E, F, T, F, E, F]), ([T, T, E, E, F, E, E, T, E, F, T, E, F, F], [T, T, E, F, E, E, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7415 trivial)
    (And.intro n_470 (And.intro n_552 trivial))

theorem n_554 : UpperZero (tf [T, T, E, E, T, F, E, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, E, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, E, T, F, E, E, E, F, T, E, F, F] [T, T, E, F, T, E, E, E, E, F, T, E, F, F] (by decide +kernel) n_547) [[T, T, E, E, T, F, E, E, E, F, E, T, F, F]] [([T, E, T, E, T, F, E, E, E, F, T, E, F, F], [T, E, T, E, T, F, E, E, E, F, T, F, E, F]), ([T, T, E, E, E, F, T, E, E, F, T, E, F, F], [T, T, E, E, F, E, T, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7418 trivial)
    (And.intro n_471 (And.intro n_553 trivial))

theorem n_555 : UpperZero (tf [T, T, E, E, T, E, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, E, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, E, E, T, E, F, E, T, F, E, E, F, F] [T, T, E, E, T, F, E, E, T, F, E, E, F, F] (by decide +kernel) n_501) [] [([T, E, T, E, T, E, F, E, T, F, E, E, F, F], [T, E, T, E, T, E, F, E, T, F, E, F, E, F]), ([T, T, E, E, E, T, F, E, T, F, E, E, F, F], [T, T, E, E, F, T, E, E, T, F, E, E, F, F]), ([T, T, E, E, T, E, F, E, E, F, T, E, F, F], [T, T, E, E, T, F, E, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_472 (And.intro n_546 (And.intro n_554 trivial)))

theorem n_556 : UpperZero (tf [T, T, E, E, T, E, T, F, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, E, T, F, E, F, E, E, F, F] (lfZero_of_mirror_dec [T, T, E, E, T, E, T, F, E, F, E, E, F, F] (by decide +kernel)) [] [([T, E, T, E, T, E, T, F, E, F, E, E, F, F], [T, E, T, E, T, E, T, F, E, F, E, F, E, F]), ([T, T, E, E, E, T, T, F, E, F, E, E, F, F], [T, T, E, E, E, T, T, F, F, E, E, E, F, F]), ([T, T, E, E, T, E, E, F, T, F, E, E, F, F], [T, T, E, E, T, E, F, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_473 (And.intro n_500 (And.intro n_555 trivial)))

theorem n_557 : UpperZero (tf [T, T, E, E, T, T, E, E, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, T, E, E, F, F, E, E, F, F] (lfZero_of_mirror_dec [T, T, E, E, T, T, E, E, F, F, E, E, F, F] (by decide +kernel)) [] [([T, E, T, E, T, T, E, E, F, F, E, E, F, F], [T, E, T, E, T, T, E, E, F, F, E, F, E, F]), ([T, T, E, E, T, E, T, E, F, F, E, E, F, F], [T, T, E, E, T, E, T, F, E, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_474 (And.intro n_556 trivial))

theorem n_558 : UpperZero (tf [T, T, E, T, E, F, E, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, F, E, E, T, E, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, E, F, E, E, T, E, F, E, F, F] (by decide +kernel)) [[T, T, E, T, E, F, E, E, E, T, F, E, F, F]] [([T, E, T, T, E, F, E, E, T, E, F, E, F, F], [T, E, T, T, E, F, E, E, T, E, F, F, E, F]), ([T, T, E, E, T, F, E, E, T, E, F, E, F, F], [T, T, E, E, T, F, E, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7448 trivial)
    (And.intro n_475 (And.intro n_501 trivial))

theorem n_559 : UpperZero (tf [T, T, E, T, F, E, E, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, E, E, T, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, F, E, E, E, E, T, F, E, F, F] (by decide +kernel)) [[T, T, E, E, F, T, E, E, E, T, F, E, F, F], [T, T, E, T, F, E, E, E, E, E, F, T, F, F]] [([T, E, T, T, F, E, E, E, E, T, F, E, F, F], [T, E, T, T, F, E, E, E, E, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7451 (And.intro z_7447 trivial))
    (And.intro n_476 trivial)

theorem n_560 : UpperZero (tf [T, T, E, F, T, F, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, E, E, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7453)) [[T, T, E, F, T, F, E, E, E, E, E, F, T, F]] [([T, E, T, F, T, F, E, E, E, E, T, F, E, F], [T, E, T, F, T, F, E, E, E, F, T, E, E, F]), ([T, T, E, F, E, F, T, E, E, E, T, F, E, F], [T, T, E, F, E, F, T, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7458 trivial)
    (And.intro n_477 (And.intro n_513 trivial))

theorem n_561 : UpperZero (tf [T, T, E, F, T, F, E, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, E, E, E, T, E, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_7454)) [] [([T, E, T, F, T, F, E, E, E, T, E, E, F, F], [T, E, T, F, T, F, E, E, E, T, E, F, E, F]), ([T, T, E, F, E, F, T, E, E, T, E, E, F, F], [T, T, E, F, E, F, T, E, E, T, E, F, E, F]), ([T, T, E, F, T, F, E, E, E, E, T, E, F, F], [T, T, E, F, T, F, E, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_478 (And.intro n_514 (And.intro n_560 trivial)))

theorem n_562 : UpperZero (tf [T, T, E, F, T, E, F, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, F, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, T, E, F, E, E, T, E, E, F, F] [T, T, E, F, T, F, E, E, E, T, E, E, F, F] (by decide +kernel) n_561) [[T, T, E, F, T, E, F, E, E, E, T, E, F, F]] [([T, E, T, F, T, E, F, E, E, T, E, E, F, F], [T, E, T, F, T, E, F, E, E, T, E, F, E, F]), ([T, T, E, F, E, T, F, E, E, T, E, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7464 trivial)
    (And.intro n_479 (And.intro n_516 trivial))

theorem n_563 : UpperZero (tf [T, T, E, F, T, F, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, T, F, E, E, E, E, T, E, F, F] [T, T, E, F, T, F, E, E, E, E, T, F, E, F] (by decide +kernel) n_560) [[T, T, E, F, T, F, E, E, E, E, E, T, F, F]] [([T, E, T, F, T, F, E, E, E, E, T, E, F, F], [T, E, T, F, T, F, E, E, E, E, T, F, E, F]), ([T, T, E, F, E, F, T, E, E, E, T, E, F, F], [T, T, E, F, E, F, T, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7463 trivial)
    (And.intro n_480 (And.intro n_537 trivial))

theorem n_564 : UpperZero (tf [T, T, E, F, T, E, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, F, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, T, E, F, E, E, E, T, E, F, F] [T, T, E, F, T, F, E, E, E, E, T, E, F, F] (by decide +kernel) n_563) [[T, T, E, F, T, E, F, E, E, E, E, T, F, F]] [([T, E, T, F, T, E, F, E, E, E, T, E, F, F], [T, E, T, F, T, E, F, E, E, E, T, F, E, F]), ([T, T, E, F, E, T, F, E, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7467 trivial)
    (And.intro n_481 (And.intro n_528 trivial))

theorem n_565 : UpperZero (tf [T, T, E, F, T, E, E, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, E, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, T, E, E, F, E, T, E, E, F, F] [T, T, E, F, T, E, F, E, E, T, E, E, F, F] (by decide +kernel) n_562) [] [([T, E, T, F, T, E, E, F, E, T, E, E, F, F], [T, E, T, F, T, E, E, F, E, T, E, F, E, F]), ([T, T, E, F, E, T, E, F, E, T, E, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, E, F, F]), ([T, T, E, F, T, E, E, F, E, E, T, E, F, F], [T, T, E, F, T, E, F, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_482 (And.intro n_529 (And.intro n_564 trivial)))

theorem n_566 : UpperZero (tf [T, T, E, F, T, E, E, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, E, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, T, E, E, E, F, T, E, E, F, F] [T, T, E, F, T, E, E, F, E, T, E, E, F, F] (by decide +kernel) n_565) [[T, T, E, F, E, T, E, E, F, T, E, E, F, F], [T, T, E, F, T, E, E, E, F, E, T, E, F, F]] [([T, E, T, F, T, E, E, E, F, T, E, E, F, F], [T, E, T, F, T, E, E, E, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7425 (And.intro z_7471 trivial))
    (And.intro n_483 trivial)

theorem n_567 : UpperZero (tf [T, T, E, F, E, T, E, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, F, E, T, E, E, F, F] [T, T, E, F, E, T, F, E, E, T, E, E, F, F] (by decide +kernel) n_529) [[T, T, E, F, E, T, E, F, E, E, T, E, F, F]] [([T, E, T, F, E, T, E, F, E, T, E, E, F, F], [T, E, T, F, E, T, E, F, E, T, E, F, E, F]), ([T, T, E, F, E, E, T, F, E, T, E, E, F, F], [T, T, E, F, E, F, T, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7424 trivial)
    (And.intro n_484 (And.intro n_533 trivial))

theorem n_568 : UpperZero (tf [T, T, E, F, E, T, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, F, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, F, E, E, E, T, E, F, F] [T, T, E, F, E, T, F, E, E, E, T, F, E, F] (by decide +kernel) n_528) [[T, T, E, F, E, E, F, T, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, E, T, F, F]] [([T, E, T, F, E, T, F, E, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7217 (And.intro z_7472 trivial))
    (And.intro n_491 trivial)

theorem n_569 : UpperZero (tf [T, T, E, F, E, T, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, F, E, E, T, E, F, F] [T, T, E, F, E, T, F, E, E, E, T, E, F, F] (by decide +kernel) n_568) [[T, T, E, F, E, T, E, F, E, E, E, T, F, F]] [([T, E, T, F, E, T, E, F, E, E, T, E, F, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F]), ([T, T, E, F, E, E, T, F, E, E, T, E, F, F], [T, T, E, F, E, F, T, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7475 trivial)
    (And.intro n_492 (And.intro n_538 trivial))

theorem n_570 : UpperZero (tf [T, T, E, F, E, T, E, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, E, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, E, F, E, T, E, E, F, T, E, E, F, F] [T, T, E, F, E, T, E, F, E, T, E, E, F, F] (by decide +kernel) n_567) [] [([T, E, T, F, E, T, E, E, F, T, E, E, F, F], [T, E, T, F, E, T, E, E, F, T, E, F, E, F]), ([T, T, E, F, E, E, T, E, F, T, E, E, F, F], [T, T, E, F, E, E, T, F, E, T, E, E, F, F]), ([T, T, E, F, E, T, E, E, F, E, T, E, F, F], [T, T, E, F, E, T, E, F, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_493 (And.intro n_539 (And.intro n_569 trivial)))

theorem n_571 : UpperZero (tf [T, T, E, F, T, E, E, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, E, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, E, F, T, E, E, E, E, T, F, E, F, F] [T, T, E, F, T, E, E, E, F, T, E, E, F, F] (by decide +kernel) n_566) [[T, T, E, F, T, E, E, E, E, E, F, T, F, F]] [([T, E, T, F, T, E, E, E, E, T, F, E, F, F], [T, E, T, F, T, E, E, E, E, T, F, F, E, F]), ([T, T, E, F, E, T, E, E, E, T, F, E, F, F], [T, T, E, F, E, T, E, E, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7476 trivial)
    (And.intro n_494 (And.intro n_570 trivial))

theorem n_572 : UpperZero (tf [T, T, E, T, E, F, E, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, F, E, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, E, T, E, F, E, E, E, T, F, E, F, F] [T, T, E, T, F, E, E, E, E, T, F, E, F, F] (by decide +kernel) n_559) [[T, T, E, T, E, F, E, E, E, E, F, T, F, F]] [([T, E, T, T, E, F, E, E, E, T, F, E, F, F], [T, E, T, T, E, F, E, E, E, T, F, F, E, F]), ([T, T, E, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, F, T, E, E, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7484 trivial)
    (And.intro n_495 (And.intro n_571 trivial))

theorem n_573 : UpperZero (tf [T, T, E, T, E, E, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, E, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, E, T, E, E, F, E, T, E, F, E, F, F] [T, T, E, T, E, F, E, E, T, E, F, E, F, F] (by decide +kernel) n_558) [] [([T, E, T, T, E, E, F, E, T, E, F, E, F, F], [T, E, T, T, E, E, F, E, T, E, F, F, E, F]), ([T, T, E, E, T, E, F, E, T, E, F, E, F, F], [T, T, E, E, T, E, F, E, T, F, E, E, F, F]), ([T, T, E, T, E, E, F, E, E, T, F, E, F, F], [T, T, E, T, E, F, E, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_496 (And.intro n_555 (And.intro n_572 trivial)))

theorem n_574 : UpperZero (tf [T, T, E, T, E, E, T, F, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, E, T, F, E, E, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, E, E, T, F, E, E, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, E, E, T, F, E, E, F, E, F, F], [T, E, T, T, E, E, T, F, E, E, F, F, E, F]), ([T, T, E, E, T, E, T, F, E, E, F, E, F, F], [T, T, E, E, T, E, T, F, E, F, E, E, F, F]), ([T, T, E, T, E, E, E, F, T, E, F, E, F, F], [T, T, E, T, E, E, F, E, T, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_497 (And.intro n_556 (And.intro n_573 trivial)))

theorem n_575 : UpperZero (tf [T, T, E, T, E, T, E, E, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, T, E, E, F, E, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, E, T, E, E, F, E, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, E, T, E, E, F, E, F, E, F, F], [T, E, T, T, E, T, E, E, F, E, F, F, E, F]), ([T, T, E, E, T, T, E, E, F, E, F, E, F, F], [T, T, E, E, T, T, E, E, F, F, E, E, F, F]), ([T, T, E, T, E, E, T, E, F, E, F, E, F, F], [T, T, E, T, E, E, T, F, E, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_498 (And.intro n_557 (And.intro n_574 trivial)))

theorem n_576 : UpperZero (tf [T, T, E, T, T, E, E, E, E, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, T, E, E, E, E, F, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, T, E, E, E, E, F, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, T, E, E, E, E, F, F, E, F, F], [T, E, T, T, T, E, E, E, E, F, F, F, E, F]), ([T, T, E, T, E, T, E, E, E, F, F, E, F, F], [T, T, E, T, E, T, E, E, F, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_499 (And.intro n_575 trivial))

theorem n_577 : UpperZero (tf [T, T, T, E, E, F, E, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, F, E, E, T, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, F, E, E, T, E, E, F, F, F] (by decide +kernel)) [[T, T, T, E, E, F, E, E, E, T, E, F, F, F]] [([T, T, E, T, E, F, E, E, T, E, E, F, F, F], [T, T, E, T, E, F, E, E, T, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7503 trivial)
    (And.intro n_558 trivial)

theorem n_578 : UpperZero (tf [T, T, T, E, F, E, E, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, E, E, T, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, F, E, E, E, E, T, E, F, F, F] (by decide +kernel)) [[T, T, T, E, F, E, E, E, E, E, T, F, F, F]] [([T, T, E, T, F, E, E, E, E, T, E, F, F, F], [T, T, E, T, F, E, E, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7502 trivial)
    (And.intro n_559 trivial)

theorem n_579 : UpperZero (tf [T, T, T, F, E, E, E, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, E, E, E, E, E, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, E, E, E, E, E, E, T, F, F, F] (by decide +kernel)) [] [([T, T, E, F, T, E, E, E, E, E, T, F, F, F], [T, T, E, F, T, E, E, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_547 trivial)

theorem n_580 : UpperZero (tf [T, T, F, T, F, F, E, E, E, F, T, E, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, F, T, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_7507)) [[T, T, F, T, F, F, E, E, E, F, E, T, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7510 trivial)
    trivial

theorem n_581 : UpperZero (tf [T, T, F, T, F, F, E, E, E, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, E, T, F, E, E] (lfZero_of_reply [T, T, F, T, F, F, E, E, E, E, T, F, E, E] [T, T, F, T, F, F, E, E, E, F, T, E, E, E] (by decide +kernel) n_580) [[T, T, F, T, F, F, E, E, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7512 trivial)
    trivial

theorem n_582 : UpperZero (tf [T, T, F, T, F, F, E, E, E, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, E, T, E, F, E] (lfZero_of_reply [T, T, F, T, F, F, E, E, E, E, T, E, F, E] [T, T, F, T, F, F, E, E, E, E, T, F, E, E] (by decide +kernel) n_581) [[T, T, F, T, F, F, E, E, E, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7514 trivial)
    trivial

theorem n_583 : UpperZero (tf [T, T, F, T, F, F, E, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, E, E, T, E, E, F] [T, T, F, T, F, F, E, E, E, E, T, E, F, E] (by decide +kernel) n_582) [[T, T, F, T, F, F, E, E, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7515 trivial)
    trivial

theorem n_584 : UpperZero (tf [T, T, F, F, E, T, F, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, E, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7540)) [[T, T, F, F, E, E, F, T, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7560 (And.intro z_7566 trivial))
    trivial

theorem n_585 : UpperZero (tf [T, T, F, T, F, E, F, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, E, E, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, F, E, E, E, T, E, E, F] [T, T, F, T, F, F, E, E, E, E, T, E, E, F] (by decide +kernel) n_583) [[T, T, F, T, F, E, F, E, E, E, E, T, E, F]] [([T, T, F, E, F, T, F, E, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7568 trivial)
    (And.intro n_584 trivial)

theorem n_586 : UpperZero (tf [T, T, F, F, E, T, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, F, E, E, T, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, F, E, E, T, E, E, F] [T, T, F, F, E, T, F, E, E, E, T, E, E, F] (by decide +kernel) n_584) [[T, T, F, F, E, E, T, F, E, E, T, E, E, F], [T, T, F, F, E, T, E, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7583 (And.intro z_7586 trivial))
    trivial

theorem n_587 : UpperZero (tf [T, T, F, T, F, E, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, F, E, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, F, E, E, T, E, E, F] [T, T, F, T, F, E, F, E, E, E, T, E, E, F] (by decide +kernel) n_585) [[T, T, F, T, F, E, E, F, E, E, E, T, E, F]] [([T, T, F, E, F, T, E, F, E, E, T, E, E, F], [T, T, F, F, E, T, E, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7588 trivial)
    (And.intro n_586 trivial)

theorem n_588 : UpperZero (tf [T, T, F, F, E, T, E, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, F, E, T, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, F, E, T, E, E, F] [T, T, F, F, E, T, E, F, E, E, T, E, E, F] (by decide +kernel) n_586) [[T, T, F, F, E, E, T, E, F, E, T, E, E, F], [T, T, F, F, E, T, E, E, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7597 (And.intro z_7599 trivial))
    trivial

theorem n_589 : UpperZero (tf [T, T, F, T, F, E, E, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, F, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, F, E, T, E, E, F] [T, T, F, T, F, E, E, F, E, E, T, E, E, F] (by decide +kernel) n_587) [[T, T, F, T, F, E, E, E, F, E, E, T, E, F]] [([T, T, F, E, F, T, E, E, F, E, T, E, E, F], [T, T, F, F, E, T, E, E, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7601 trivial)
    (And.intro n_588 trivial)

theorem n_590 : UpperZero (tf [T, T, F, F, E, T, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, E, F, T, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, E, F, T, E, E, F] [T, T, F, F, E, T, E, E, F, E, T, E, E, F] (by decide +kernel) n_588) [[T, T, F, F, E, E, T, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, E, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7612 (And.intro z_7614 trivial))
    trivial

theorem n_591 : UpperZero (tf [T, T, F, T, F, E, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, E, F, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, E, F, T, E, E, F] [T, T, F, T, F, E, E, E, F, E, T, E, E, F] (by decide +kernel) n_589) [[T, T, F, T, F, E, E, E, E, F, E, T, E, F]] [([T, T, F, E, F, T, E, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7616 trivial)
    (And.intro n_590 trivial)

theorem n_592 : UpperZero (tf [T, T, F, F, E, T, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, E, E, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, E, E, T, F, E, F] [T, T, F, F, E, T, E, E, E, F, T, E, E, F] (by decide +kernel) n_590) [[T, T, F, F, E, E, T, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7630 (And.intro z_7631 trivial))
    trivial

theorem n_593 : UpperZero (tf [T, T, F, T, F, E, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, E, E, T, F, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, E, E, T, F, E, F] [T, T, F, T, F, E, E, E, E, F, T, E, E, F] (by decide +kernel) n_591) [[T, T, F, T, F, E, E, E, E, E, E, F, T, F]] [([T, T, F, E, F, T, E, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7632 trivial)
    (And.intro n_592 trivial)

theorem n_594 : UpperZero (tf [T, T, F, F, E, T, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, E, E, T, E, F, F] [T, T, F, F, E, T, E, E, E, E, T, F, E, F] (by decide +kernel) n_592) [[T, T, F, F, E, E, T, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7645 (And.intro z_7646 trivial))
    trivial

theorem n_595 : UpperZero (tf [T, T, F, T, F, E, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, E, E, T, E, F, F] [T, T, F, T, F, E, E, E, E, E, T, F, E, F] (by decide +kernel) n_593) [[T, T, F, T, F, E, E, E, E, E, E, T, F, F]] [([T, T, F, E, F, T, E, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7647 trivial)
    (And.intro n_594 trivial)

theorem n_596 : UpperZero (tf [T, T, F, F, T, E, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, F, E, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_7651)) [[T, T, F, F, T, E, E, F, E, E, E, T, E, F]] [([T, T, F, F, E, T, E, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7653 trivial)
    (And.intro n_584 trivial)

theorem n_597 : UpperZero (tf [T, T, F, F, T, E, E, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, F, E, T, E, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, F, E, T, E, E, F] [T, T, F, F, T, E, E, F, E, E, T, E, E, F] (by decide +kernel) n_596) [[T, T, F, F, T, E, E, E, F, E, E, T, E, F]] [([T, T, F, F, E, T, E, E, F, E, T, E, E, F], [T, T, F, F, E, T, E, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7655 trivial)
    (And.intro n_586 trivial)

theorem n_598 : UpperZero (tf [T, T, F, F, T, E, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, E, F, T, E, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, E, F, T, E, E, F] [T, T, F, F, T, E, E, E, F, E, T, E, E, F] (by decide +kernel) n_597) [[T, T, F, F, T, E, E, E, E, F, E, T, E, F]] [([T, T, F, F, E, T, E, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, E, F, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7657 trivial)
    (And.intro n_588 trivial)

theorem n_599 : UpperZero (tf [T, T, F, F, T, E, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, E, E, T, F, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, E, E, T, F, E, F] [T, T, F, F, T, E, E, E, E, F, T, E, E, F] (by decide +kernel) n_598) [[T, T, F, F, T, E, E, E, E, E, E, F, T, F]] [([T, T, F, F, E, T, E, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7659 trivial)
    (And.intro n_590 trivial)

theorem n_600 : UpperZero (tf [T, T, F, F, T, E, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, E, E, T, E, F, F] [T, T, F, F, T, E, E, E, E, E, T, F, E, F] (by decide +kernel) n_599) [[T, T, F, F, T, E, E, E, E, E, E, T, F, F]] [([T, T, F, F, E, T, E, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7664 trivial)
    (And.intro n_592 trivial)

theorem n_601 : UpperZero (tf [T, T, F, T, E, F, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, E, E, E, E, T, E, F, F] [T, T, F, T, F, E, E, E, E, E, T, E, F, F] (by decide +kernel) n_595) [[T, T, F, T, E, F, E, E, E, E, E, T, F, F]] [([T, T, F, E, T, F, E, E, E, E, T, E, F, F], [T, T, F, F, T, E, E, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7665 trivial)
    (And.intro n_600 trivial)

theorem n_602 : UpperZero (tf [T, T, E, T, F, F, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, F, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, T, F, F, E, E, E, E, T, E, F, F] [T, T, F, T, E, F, E, E, E, E, T, E, F, F] (by decide +kernel) n_601) [[T, E, T, T, F, F, E, E, E, E, T, E, F, F], [T, T, E, T, F, F, E, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7672 (And.intro z_7673 trivial))
    trivial

theorem n_603 : UpperZero (tf [T, T, E, T, F, E, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, F, E, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, F, E, E, E, T, E, F, F] [T, T, E, T, F, F, E, E, E, E, T, E, F, F] (by decide +kernel) n_602) [[T, E, T, T, F, E, F, E, E, E, T, E, F, F], [T, T, E, T, F, E, F, E, E, E, E, T, F, F]] [([T, T, E, E, F, T, F, E, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7684 (And.intro z_7685 trivial))
    (And.intro n_568 trivial)

theorem n_604 : UpperZero (tf [T, E, T, T, F, F, F, E, E, E, T, E, F, E]) :=
  upperZero_of_pairs [T, E, T, T, F, F, F, E, E, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_7695)) [[E, T, T, T, F, F, F, E, E, E, T, E, F, E], [T, E, T, T, F, F, F, E, E, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7699 (And.intro z_7702 trivial))
    trivial

theorem n_605 : UpperZero (tf [T, E, T, T, F, F, F, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, F, E, E, E, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, F, E, E, E, T, E, E, F] [T, E, T, T, F, F, F, E, E, E, T, E, F, E] (by decide +kernel) n_604) [[E, T, T, T, F, F, F, E, E, E, T, E, E, F], [T, E, T, T, F, F, F, E, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7705 (And.intro z_7708 trivial))
    trivial

theorem n_606 : UpperZero (tf [T, E, T, T, F, F, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, F, E, E, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, F, E, E, T, E, E, F] [T, E, T, T, F, F, F, E, E, E, T, E, E, F] (by decide +kernel) n_605) [[E, T, T, T, F, F, E, F, E, E, T, E, E, F], [T, E, T, T, F, F, E, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7711 (And.intro z_7713 trivial))
    trivial

theorem n_607 : UpperZero (tf [T, E, T, T, F, F, E, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, F, E, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, F, E, T, E, E, F] [T, E, T, T, F, F, E, F, E, E, T, E, E, F] (by decide +kernel) n_606) [[E, T, T, T, F, F, E, E, F, E, T, E, E, F], [T, E, T, T, F, F, E, E, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7716 (And.intro z_7718 trivial))
    trivial

theorem n_608 : UpperZero (tf [T, E, T, T, F, F, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, E, F, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, E, F, T, E, E, F] [T, E, T, T, F, F, E, E, F, E, T, E, E, F] (by decide +kernel) n_607) [[E, T, T, T, F, F, E, E, E, F, T, E, E, F], [T, E, T, T, F, F, E, E, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7721 (And.intro z_7723 trivial))
    trivial

theorem n_609 : UpperZero (tf [T, E, T, T, F, F, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, E, E, T, F, E, F] [T, E, T, T, F, F, E, E, E, F, T, E, E, F] (by decide +kernel) n_608) [[E, T, T, T, F, F, E, E, E, E, T, F, E, F], [T, E, T, T, F, F, E, E, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7667 (And.intro z_7724 trivial))
    trivial

theorem n_610 : UpperZero (tf [T, E, T, T, F, F, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, E, E, T, E, F, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, E, E, T, E, F, F] [T, E, T, T, F, F, E, E, E, E, T, F, E, F] (by decide +kernel) n_609) [[E, T, T, T, F, F, E, E, E, E, T, E, F, F], [T, E, T, T, F, F, E, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7676 (And.intro z_7683 trivial))
    trivial

theorem n_611 : UpperZero (tf [E, T, T, T, F, F, F, E, E, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_7688)) [[E, T, T, T, F, F, F, E, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7709 trivial)
    trivial

theorem n_612 : UpperZero (tf [E, T, T, T, F, F, F, E, E, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, E, F, E] (lfZero_of_reply [E, T, T, T, F, F, F, E, E, E, T, E, F, E] [E, T, T, T, F, F, F, E, E, E, T, F, E, E] (by decide +kernel) n_611) [[E, T, T, T, F, F, F, E, E, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7704 trivial)
    trivial

theorem n_613 : UpperZero (tf [E, T, T, T, F, F, F, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, E, E, F] (lfZero_of_reply [E, T, T, T, F, F, F, E, E, E, T, E, E, F] [E, T, T, T, F, F, F, E, E, E, T, E, F, E] (by decide +kernel) n_612) [[E, T, T, T, F, F, F, E, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7710 trivial)
    trivial

theorem n_614 : UpperZero (tf [E, T, T, T, F, F, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, E, F, E, E, T, E, E, F] (lfZero_of_reply [E, T, T, T, F, F, E, F, E, E, T, E, E, F] [E, T, T, T, F, F, F, E, E, E, T, E, E, F] (by decide +kernel) n_613) [[E, T, T, T, F, F, E, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7715 trivial)
    trivial

theorem n_615 : UpperZero (tf [E, T, T, T, F, F, E, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, E, E, F, E, T, E, E, F] (lfZero_of_reply [E, T, T, T, F, F, E, E, F, E, T, E, E, F] [E, T, T, T, F, F, E, F, E, E, T, E, E, F] (by decide +kernel) n_614) [[E, T, T, T, F, F, E, E, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7720 trivial)
    trivial

theorem n_616 : UpperZero (tf [E, T, T, T, F, F, E, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, E, E, E, F, T, E, E, F] (lfZero_of_reply [E, T, T, T, F, F, E, E, E, F, T, E, E, F] [E, T, T, T, F, F, E, E, F, E, T, E, E, F] (by decide +kernel) n_615) [[E, T, T, T, F, F, E, E, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7669 trivial)
    trivial

theorem n_617 : UpperZero (tf [E, T, T, T, F, F, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, E, E, E, E, T, F, E, F] (lfZero_of_reply [E, T, T, T, F, F, E, E, E, E, T, F, E, F] [E, T, T, T, F, F, E, E, E, F, T, E, E, F] (by decide +kernel) n_616) [[E, T, T, T, F, F, E, E, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7725 trivial)
    trivial

theorem n_618 : UpperZero (tf [E, T, T, T, F, F, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, T, F, F, E, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, T, F, F, E, E, E, E, T, E, F, F] [E, T, T, T, F, F, E, E, E, E, T, F, E, F] (by decide +kernel) n_617) [[E, T, T, T, F, F, E, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7726 trivial)
    trivial

theorem n_619 : UpperZero (tf [E, T, T, F, F, T, E, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, E, E, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, F, T, E, E, E, E, T, F, E, F] [E, T, T, F, F, T, E, E, E, E, T, F, F, E] (by decide +kernel) n_114) [[E, T, T, F, F, T, E, E, E, E, E, F, T, F]] [([E, T, T, F, F, E, T, E, E, E, T, F, E, F], [E, T, T, F, F, E, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6829 trivial)
    (And.intro n_139 trivial)

theorem n_620 : UpperZero (tf [E, T, T, F, F, T, E, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, F, T, E, E, E, E, T, E, F, F] [E, T, T, F, F, T, E, E, E, E, T, F, E, F] (by decide +kernel) n_619) [[E, T, T, F, F, E, T, E, E, E, T, E, F, F], [E, T, T, F, F, T, E, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7729 (And.intro z_7473 trivial))
    trivial

theorem n_621 : UpperZero (tf [T, E, T, F, E, T, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, E, E, T, E, F, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, E, E, T, E, F, F] [T, E, T, F, E, T, F, E, E, E, T, F, E, F] (by decide +kernel) n_491) [[T, E, T, F, E, T, F, E, E, E, E, T, F, F]] [([E, T, T, F, E, T, F, E, E, E, T, E, F, F], [E, T, T, F, F, T, E, E, E, E, T, E, F, F]), ([T, E, E, F, T, T, F, E, E, E, T, E, F, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F]), ([T, E, T, F, E, E, F, T, E, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7474 trivial)
    (And.intro n_620 (And.intro n_489 (And.intro n_428 trivial)))

theorem n_622 : UpperZero (tf [T, E, T, T, F, E, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, F, E, E, E, T, E, F, F] (lfZero_of_reply [T, E, T, T, F, E, F, E, E, E, T, E, F, F] [T, E, T, T, F, F, E, E, E, E, T, E, F, F] (by decide +kernel) n_610) [[T, E, T, T, F, E, F, E, E, E, E, T, F, F]] [([E, T, T, T, F, E, F, E, E, E, T, E, F, F], [E, T, T, T, F, F, E, E, E, E, T, E, F, F]), ([T, E, T, E, F, T, F, E, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7730 trivial)
    (And.intro n_618 (And.intro n_621 trivial))

theorem n_623 : UpperZero (tf [T, T, E, T, F, E, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, F, E, E, T, E, F, F] [T, T, E, T, F, E, F, E, E, E, T, E, F, F] (by decide +kernel) n_603) [[T, T, E, T, F, E, E, F, E, E, E, T, F, F]] [([T, E, T, T, F, E, E, F, E, E, T, E, F, F], [T, E, T, T, F, E, F, E, E, E, T, E, F, F]), ([T, T, E, E, F, T, E, F, E, E, T, E, F, F], [T, T, E, F, E, T, E, F, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7731 trivial)
    (And.intro n_622 (And.intro n_569 trivial))

theorem n_624 : UpperZero (tf [T, T, E, T, F, E, E, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, E, F, E, T, E, F, F] [T, T, E, T, F, E, E, F, E, E, T, E, F, F] (by decide +kernel) n_623) [[T, E, T, T, F, E, E, E, F, E, T, E, F, F], [T, T, E, T, F, E, E, E, F, E, E, T, F, F]] [([T, T, E, E, F, T, E, E, F, E, T, E, F, F], [T, T, E, F, E, T, E, E, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7499 (And.intro z_7732 trivial))
    (And.intro n_541 trivial)

theorem n_625 : UpperZero (tf [T, E, T, T, F, E, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, F, E, E, T, E, F, F] (lfZero_of_reply [T, E, T, T, F, E, E, F, E, E, T, E, F, F] [T, E, T, T, F, E, F, E, E, E, T, E, F, F] (by decide +kernel) n_622) [[E, T, T, T, F, E, E, F, E, E, T, E, F, F], [T, E, T, E, F, T, E, F, E, E, T, E, F, F], [T, E, T, T, F, E, E, F, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7496 (And.intro z_7733 (And.intro z_7498 trivial)))
    trivial

theorem n_626 : UpperZero (tf [E, T, T, T, F, E, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, T, F, E, F, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, T, F, E, F, E, E, E, T, E, F, F] [E, T, T, T, F, F, E, E, E, E, T, E, F, F] (by decide +kernel) n_618) [[E, T, T, E, F, T, F, E, E, E, T, E, F, F], [E, T, T, T, F, E, F, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7738 (And.intro z_7495 trivial))
    trivial

theorem n_627 : UpperZero (tf [E, T, T, F, E, T, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, E, T, F, E, E, E, T, E, F, F] [E, T, T, F, F, T, E, E, E, E, T, E, F, F] (by decide +kernel) n_620) [[E, T, E, F, T, T, F, E, E, E, T, E, F, F], [E, T, T, F, E, E, F, T, E, E, T, E, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7740 (And.intro z_7737 (And.intro z_6993 trivial)))
    trivial

theorem n_628 : UpperZero (tf [E, T, F, E, T, T, F, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, E, T, E, F, F] [E, T, F, E, T, T, F, E, E, E, T, F, E, F] (by decide +kernel) n_488) [[E, E, F, T, T, T, F, E, E, E, T, E, F, F], [E, T, F, E, T, T, F, E, E, E, E, T, F, F]] [([E, T, F, E, T, E, F, T, E, E, T, E, F, F], [E, T, F, E, T, E, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7741 (And.intro z_6989 trivial))
    (And.intro n_455 trivial)

theorem n_629 : UpperZero (tf [E, T, F, E, T, T, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, F, E, E, T, E, F, F] (lfZero_of_reply [E, T, F, E, T, T, E, F, E, E, T, E, F, F] [E, T, F, E, T, T, F, E, E, E, T, E, F, F] (by decide +kernel) n_628) [[E, E, F, T, T, T, E, F, E, E, T, E, F, F], [E, T, F, E, T, T, E, F, E, E, E, T, F, F]] [([E, T, F, E, T, E, T, F, E, E, T, E, F, F], [E, T, F, E, T, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7742 (And.intro z_7296 trivial))
    (And.intro n_415 trivial)

theorem n_630 : UpperZero (tf [E, T, T, F, F, E, T, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, F, E, T, E, E, E, T, F, E, F] [E, T, T, F, F, E, T, E, E, E, T, F, F, E] (by decide +kernel) n_139) [[E, T, T, F, F, E, T, E, E, E, E, F, T, F]] [([E, T, T, F, F, E, E, T, E, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_6274 trivial)
    (And.intro n_106 trivial)

theorem n_631 : UpperZero (tf [E, T, T, F, F, E, T, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, F, E, T, E, E, E, T, E, F, F] [E, T, T, F, F, E, T, E, E, E, T, F, E, F] (by decide +kernel) n_630) [[E, T, T, F, F, E, E, T, E, E, T, E, F, F], [E, T, T, F, F, E, T, E, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7492 (And.intro z_6997 trivial))
    trivial

theorem n_632 : UpperZero (tf [E, T, F, E, T, F, T, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, E, T, F, E, F] [E, T, F, E, T, F, T, E, E, F, T, E, E, F] (by decide +kernel) n_390) [[E, E, F, T, T, F, T, E, E, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, E, E, F, T, F]] [([E, T, F, E, T, F, E, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7743 (And.intro z_5306 trivial))
    (And.intro n_155 trivial)

theorem n_633 : UpperZero (tf [E, T, F, E, T, F, E, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, E, T, F, E, F] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, E, T, F, E, F] [E, T, F, E, T, F, E, T, E, E, T, F, F, E] (by decide +kernel) n_155) [[E, E, F, T, T, F, E, T, E, E, T, F, E, F], [E, T, F, E, E, F, T, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, E, F, T, F]] [([E, T, F, E, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7746 (And.intro z_7748 (And.intro z_6522 trivial)))
    (And.intro n_396 trivial)

theorem n_634 : UpperZero (tf [E, T, F, E, T, F, T, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, E, T, E, F, F] [E, T, F, E, T, F, T, E, E, E, T, F, E, F] (by decide +kernel) n_632) [[E, E, F, T, T, F, T, E, E, E, T, E, F, F], [E, T, F, E, T, F, T, E, E, E, E, T, F, F]] [([E, T, F, E, T, F, E, T, E, E, T, E, F, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7747 (And.intro z_7241 trivial))
    (And.intro n_633 trivial)

theorem n_635 : UpperZero (tf [E, T, T, F, F, E, E, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, F, E, F] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, E, T, F, E, F] [E, T, T, F, F, E, E, T, E, E, T, F, F, E] (by decide +kernel) n_106) [[E, T, T, F, F, E, E, E, T, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7491 (And.intro z_5311 trivial))
    trivial

theorem n_636 : UpperZero (tf [E, T, T, F, F, E, E, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, E, T, E, F, F] [E, T, T, F, F, E, E, T, E, E, T, F, E, F] (by decide +kernel) n_635) [[E, T, T, F, F, E, E, E, T, E, T, E, F, F], [E, T, T, F, F, E, E, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7749 (And.intro z_7237 trivial))
    trivial

theorem n_637 : UpperZero (tf [E, T, T, F, E, F, T, E, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, E, F, T, E, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, E, F, T, E, E, E, T, E, F, F] [E, T, T, F, F, E, T, E, E, E, T, E, F, F] (by decide +kernel) n_631) [[E, T, T, F, E, F, T, E, E, E, E, T, F, F]] [([E, T, E, F, T, F, T, E, E, E, T, E, F, F], [E, T, F, E, T, F, T, E, E, E, T, E, F, F]), ([E, T, T, F, E, F, E, T, E, E, T, E, F, F], [E, T, T, F, F, E, E, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7242 trivial)
    (And.intro n_634 (And.intro n_636 trivial))

theorem n_638 : UpperZero (tf [E, T, T, F, E, T, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, F, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, F, E, T, E, F, E, E, T, E, F, F] [E, T, T, F, E, T, F, E, E, E, T, E, F, F] (by decide +kernel) n_627) [[E, T, T, F, E, T, E, F, E, E, E, T, F, F]] [([E, T, E, F, T, T, E, F, E, E, T, E, F, F], [E, T, F, E, T, T, E, F, E, E, T, E, F, F]), ([E, T, T, F, E, E, T, F, E, E, T, E, F, F], [E, T, T, F, E, F, T, E, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7297 trivial)
    (And.intro n_629 (And.intro n_637 trivial))

theorem n_639 : UpperZero (tf [E, T, T, T, F, E, E, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, T, T, F, E, E, F, E, E, T, E, F, F] (lfZero_of_reply [E, T, T, T, F, E, E, F, E, E, T, E, F, F] [E, T, T, T, F, E, F, E, E, E, T, E, F, F] (by decide +kernel) n_626) [[E, T, T, T, F, E, E, F, E, E, E, T, F, F]] [([E, T, T, E, F, T, E, F, E, E, T, E, F, F], [E, T, T, F, E, T, E, F, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7750 trivial)
    (And.intro n_638 trivial)

theorem n_640 : UpperZero (tf [T, E, T, F, E, T, E, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, E, F, E, T, E, F, F] (lfZero_of_reply [T, E, T, F, E, T, E, E, F, E, T, E, F, F] [T, E, T, F, E, T, E, E, F, E, T, F, E, F] (by decide +kernel) n_407) [[T, E, T, F, E, T, E, E, F, E, E, T, F, F]] [([E, T, T, F, E, T, E, E, F, E, T, E, F, F], [E, T, T, F, E, T, E, F, E, E, T, E, F, F]), ([T, E, E, F, T, T, E, E, F, E, T, E, F, F], [T, E, E, F, T, T, E, E, F, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, F, E, T, E, F, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7299 trivial)
    (And.intro n_638 (And.intro n_422 (And.intro n_429 trivial)))

theorem n_641 : UpperZero (tf [T, E, T, T, F, E, E, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, E, F, E, T, E, F, F] (lfZero_of_reply [T, E, T, T, F, E, E, E, F, E, T, E, F, F] [T, E, T, T, F, E, E, F, E, E, T, E, F, F] (by decide +kernel) n_625) [[T, E, T, T, F, E, E, E, F, E, E, T, F, F]] [([E, T, T, T, F, E, E, E, F, E, T, E, F, F], [E, T, T, T, F, E, E, F, E, E, T, E, F, F]), ([T, E, T, E, F, T, E, E, F, E, T, E, F, F], [T, E, T, F, E, T, E, E, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7751 trivial)
    (And.intro n_639 (And.intro n_640 trivial))

theorem n_642 : UpperZero (tf [T, T, E, T, F, E, E, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, E, E, F, T, E, F, F] [T, T, E, T, F, E, E, E, F, E, T, E, F, F] (by decide +kernel) n_624) [[T, T, E, T, F, E, E, E, E, F, E, T, F, F]] [([T, E, T, T, F, E, E, E, E, F, T, E, F, F], [T, E, T, T, F, E, E, E, F, E, T, E, F, F]), ([T, T, E, E, F, T, E, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_7752 trivial)
    (And.intro n_641 (And.intro n_545 trivial))

theorem n_643 : UpperZero (tf [T, T, T, E, F, E, E, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, E, E, E, T, F, F, F] [T, T, T, F, E, E, E, E, E, E, T, F, F, F] (by decide +kernel) n_579) [] [([T, T, E, T, F, E, E, E, E, E, T, F, F, F], [T, T, E, T, F, E, E, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_642 trivial)

theorem n_644 : UpperZero (tf [T, T, T, E, E, F, E, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, F, E, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, E, E, F, E, E, E, T, E, F, F, F] [T, T, T, E, F, E, E, E, E, T, E, F, F, F] (by decide +kernel) n_578) [] [([T, T, E, T, E, F, E, E, E, T, E, F, F, F], [T, T, E, T, E, F, E, E, E, T, F, E, F, F]), ([T, T, T, E, E, F, E, E, E, E, T, F, F, F], [T, T, T, E, F, E, E, E, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_572 (And.intro n_643 trivial))

theorem n_645 : UpperZero (tf [T, T, T, E, E, E, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, E, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, E, E, E, F, E, T, E, E, F, F, F] [T, T, T, E, E, F, E, E, T, E, E, F, F, F] (by decide +kernel) n_577) [] [([T, T, E, T, E, E, F, E, T, E, E, F, F, F], [T, T, E, T, E, E, F, E, T, E, F, E, F, F]), ([T, T, T, E, E, E, F, E, E, T, E, F, F, F], [T, T, T, E, E, F, E, E, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_573 (And.intro n_644 trivial))

theorem n_646 : UpperZero (tf [T, T, T, E, E, E, T, F, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, E, T, F, E, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, E, T, F, E, E, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, E, E, T, F, E, E, E, F, F, F], [T, T, E, T, E, E, T, F, E, E, F, E, F, F]), ([T, T, T, E, E, E, E, F, T, E, E, F, F, F], [T, T, T, E, E, E, F, E, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_574 (And.intro n_645 trivial))

theorem n_647 : UpperZero (tf [T, T, T, E, E, T, E, E, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, T, E, E, F, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, T, E, E, F, E, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, E, T, E, E, F, E, E, F, F, F], [T, T, E, T, E, T, E, E, F, E, F, E, F, F]), ([T, T, T, E, E, E, T, E, F, E, E, F, F, F], [T, T, T, E, E, E, T, F, E, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_575 (And.intro n_646 trivial))

theorem n_648 : UpperZero (tf [T, T, T, E, T, E, E, E, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, T, E, E, E, E, F, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, T, E, E, E, E, F, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, T, E, E, E, E, F, E, F, F, F], [T, T, E, T, T, E, E, E, E, F, F, E, F, F]), ([T, T, T, E, E, T, E, E, E, F, E, F, F, F], [T, T, T, E, E, T, E, E, F, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_576 (And.intro n_647 trivial))

theorem n_649 : UpperZero (tf [T, T, T, T, E, E, E, E, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, E, E, E, E, E, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, E, E, E, E, E, E, F, F, F, F] (by decide +kernel)) [] [([T, T, T, E, T, E, E, E, E, E, F, F, F, F], [T, T, T, E, T, E, E, E, E, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_648 trivial)

end Cgt.Cert_4_6
