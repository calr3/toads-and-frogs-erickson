module

public import Cgt.Cert.Case_5_3.Part0

@[expose] public section

/-! Machine-generated certificate: `T^5 □^3 F^5` is infinitesimal (part 1 of 2). -/

namespace Cgt.Cert_5_3
open Cell Game

theorem n_41 : UpperZero (tf [T, F, E, T, F, E, T, F, E, T, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, F, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_399)) [[E, F, T, T, F, E, T, F, E, T, T, F, F], [T, F, E, E, F, T, T, F, E, T, T, F, F], [T, F, E, T, F, E, E, F, T, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_290 (And.intro z_378 (And.intro z_400 trivial)))
    trivial

theorem n_42 : UpperZero (tf [T, F, E, T, F, E, T, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, E, T, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, F, E, T, F, F] [T, F, E, T, F, E, T, T, F, F, T, E, F] (by decide +kernel) n_40) [[E, F, T, T, F, E, T, T, F, E, T, F, F], [T, F, E, E, F, T, T, T, F, E, T, F, F]] [([T, F, E, T, F, E, T, E, F, T, T, F, F], [T, F, E, T, F, E, T, F, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_291 (And.intro z_379 trivial))
    (And.intro n_41 trivial)

theorem n_43 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, F, E, F, F] [T, F, E, T, F, E, T, T, T, F, F, E, F] (by decide +kernel) n_38) [[E, F, T, T, F, E, T, T, T, F, E, F, F], [T, F, E, E, F, T, T, T, T, F, E, F, F]] [([T, F, E, T, F, E, T, T, E, F, T, F, F], [T, F, E, T, F, E, T, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_292 (And.intro z_341 trivial))
    (And.intro n_42 trivial)

theorem n_44 : UpperZero (tf [T, F, E, T, T, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_410)) [[E, F, T, T, T, F, F, T, F, E, T, F, E], [T, F, E, T, T, F, F, E, F, T, T, F, E], [T, F, E, T, T, F, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_416 (And.intro z_420 (And.intro z_421 trivial)))
    trivial

theorem n_45 : UpperZero (tf [T, F, E, T, T, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, T, F, E, T, E, F] [T, F, E, T, T, F, F, T, F, E, T, F, E] (by decide +kernel) n_44) [[E, F, T, T, T, F, F, T, F, E, T, E, F], [T, F, E, T, T, F, F, E, F, T, T, E, F], [T, F, E, T, T, F, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_425 (And.intro z_427 (And.intro z_428 trivial)))
    trivial

theorem n_46 : UpperZero (tf [T, F, E, T, T, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_439)) [[E, F, T, T, T, F, F, E, T, F, T, F, E], [T, F, E, T, T, F, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_431 (And.intro z_441 trivial))
    trivial

theorem n_47 : UpperZero (tf [T, F, E, T, T, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_428)) [[E, F, T, T, T, F, F, T, F, E, E, T, F], [T, F, E, T, T, F, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_434 (And.intro z_443 trivial))
    trivial

theorem n_48 : UpperZero (tf [T, F, E, T, T, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, T, E, F, T, E, F] [T, F, E, T, T, F, F, T, F, E, T, E, F] (by decide +kernel) n_45) [[E, F, T, T, T, F, F, T, E, F, T, E, F]] [([T, F, E, T, T, F, F, E, T, F, T, E, F], [T, F, E, T, T, F, F, E, T, F, T, F, E]), ([T, F, E, T, T, F, F, T, E, F, E, T, F], [T, F, E, T, T, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_435 trivial)
    (And.intro n_46 (And.intro n_47 trivial))

theorem n_49 : UpperZero (tf [T, F, E, T, T, F, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, E, T, F, T, E, F] [T, F, E, T, T, F, F, E, T, F, T, F, E] (by decide +kernel) n_46) [[E, F, T, T, T, F, F, E, T, F, T, E, F], [T, F, E, T, T, F, F, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_446 (And.intro z_449 trivial))
    trivial

theorem n_50 : UpperZero (tf [T, F, E, T, T, F, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, E, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, F, F, T, E, E, T, F, F] [T, F, E, T, T, F, F, T, E, F, T, E, F] (by decide +kernel) n_48) [[E, F, T, T, T, F, F, T, E, E, T, F, F]] [([T, F, E, T, T, F, F, E, T, E, T, F, F], [T, F, E, T, T, F, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_447 trivial)
    (And.intro n_49 trivial)

theorem n_51 : UpperZero (tf [T, F, E, T, T, F, F, E, E, T, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_451)) [[E, F, T, T, T, F, F, E, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_452 trivial)
    trivial

theorem n_52 : UpperZero (tf [T, F, E, T, T, F, E, F, E, T, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, F, E, T, T, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, F, E, T, T, F, F] [T, F, E, T, T, F, F, E, E, T, T, F, F] (by decide +kernel) n_51) [[E, F, T, T, T, F, E, F, E, T, T, F, F]] [([T, F, E, T, E, F, T, F, E, T, T, F, F], [T, F, E, T, F, E, T, F, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_293 trivial)
    (And.intro n_41 trivial)

theorem n_53 : UpperZero (tf [T, F, E, T, T, F, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, F, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, F, E, T, F, F] [T, F, E, T, T, F, F, T, E, E, T, F, F] (by decide +kernel) n_50) [[E, F, T, T, T, F, E, T, F, E, T, F, F]] [([T, F, E, T, E, F, T, T, F, E, T, F, F], [T, F, E, T, F, E, T, T, F, E, T, F, F]), ([T, F, E, T, T, F, E, E, F, T, T, F, F], [T, F, E, T, T, F, E, F, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_294 trivial)
    (And.intro n_42 (And.intro n_52 trivial))

theorem n_54 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, E, F, F] [T, F, E, T, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_37) [[E, F, T, T, T, F, E, T, T, F, E, F, F]] [([T, F, E, T, E, F, T, T, T, F, E, F, F], [T, F, E, T, F, E, T, T, T, F, E, F, F]), ([T, F, E, T, T, F, E, T, E, F, T, F, F], [T, F, E, T, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_295 trivial)
    (And.intro n_43 (And.intro n_53 trivial))

theorem n_55 : UpperZero (tf [T, F, E, T, T, T, F, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_454)) [[E, F, T, T, T, T, F, F, F, E, T, F, E], [T, F, E, T, T, T, F, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_455 (And.intro z_225 trivial))
    trivial

theorem n_56 : UpperZero (tf [T, F, E, T, T, T, F, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, E, T, E, F] [T, F, E, T, T, T, F, F, F, E, T, F, E] (by decide +kernel) n_55) [[E, F, T, T, T, T, F, F, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_456 (And.intro z_238 trivial))
    trivial

theorem n_57 : UpperZero (tf [T, F, E, T, T, T, F, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, F, T, E, F] [T, F, E, T, T, T, F, F, F, E, T, E, F] (by decide +kernel) n_56) [[E, F, T, T, T, T, F, F, E, F, T, E, F], [T, F, E, T, T, T, F, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_457 (And.intro z_250 trivial))
    trivial

theorem n_58 : UpperZero (tf [T, F, E, T, T, T, F, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, E, T, F, F] [T, F, E, T, T, T, F, F, E, F, T, E, F] (by decide +kernel) n_57) [[E, F, T, T, T, T, F, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_458 trivial)
    trivial

theorem n_59 : UpperZero (tf [T, F, E, T, T, T, F, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, F, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, F, E, T, F, F] [T, F, E, T, T, T, F, F, E, E, T, F, F] (by decide +kernel) n_58) [[E, F, T, T, T, T, F, E, F, E, T, F, F]] [([T, F, E, T, T, E, F, T, F, E, T, F, F], [T, F, E, T, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_296 trivial)
    (And.intro n_53 trivial)

theorem n_60 : UpperZero (tf [T, F, E, T, T, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, F, E, F, F] [T, F, E, T, T, T, F, F, T, E, E, F, F] (by decide +kernel) n_34) [[E, F, T, T, T, T, F, E, T, F, E, F, F]] [([T, F, E, T, T, E, F, T, T, F, E, F, F], [T, F, E, T, T, F, E, T, T, F, E, F, F]), ([T, F, E, T, T, T, F, E, E, F, T, F, F], [T, F, E, T, T, T, F, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_297 trivial)
    (And.intro n_54 (And.intro n_59 trivial))

theorem n_61 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_461)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_62 : UpperZero (tf [T, T, F, E, F, E, T, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, F, F, F, E] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, F, F, F, E] [T, T, F, F, E, E, T, T, T, F, F, F, E] (by decide +kernel) n_61) [] [([T, E, F, T, F, E, T, T, T, F, F, F, E], [T, F, E, T, F, E, T, T, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_35 trivial)

theorem n_63 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_460)) [] [([T, E, F, T, T, F, E, T, T, F, F, F, E], [T, F, E, T, T, F, E, T, T, F, F, F, E]), ([T, T, F, E, E, F, T, T, T, F, F, F, E], [T, T, F, E, F, E, T, T, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_36 (And.intro n_62 trivial))

theorem n_64 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, F, E, F] [T, T, F, E, T, F, E, T, T, F, F, F, E] (by decide +kernel) n_63) [[T, T, F, E, E, F, T, T, T, F, F, E, F]] [([T, E, F, T, T, F, E, T, T, F, F, E, F], [T, F, E, T, T, F, E, T, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_462 trivial)
    (And.intro n_37 trivial)

theorem n_65 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, F, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, F, F, E, F] [T, T, F, F, E, E, T, T, T, F, F, F, E] (by decide +kernel) n_61) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_66 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_464)) [[T, T, F, F, E, E, T, T, F, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_465 trivial)
    trivial

theorem n_67 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, F, T, E, F] [T, T, F, F, E, E, T, T, F, F, T, F, E] (by decide +kernel) n_66) [[T, T, F, F, E, E, T, T, F, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_466 trivial)
    trivial

theorem n_68 : UpperZero (tf [T, T, F, F, E, E, T, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, E, T, F, F] [T, T, F, F, E, E, T, T, F, F, T, E, F] (by decide +kernel) n_67) [[T, T, F, F, E, E, T, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_469 trivial)
    trivial

theorem n_69 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, E, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, F, E, F, F] [T, T, F, F, E, E, T, T, T, F, F, E, F] (by decide +kernel) n_65) [] [([T, T, F, F, E, E, T, T, E, F, T, F, F], [T, T, F, F, E, E, T, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_68 trivial)

theorem n_70 : UpperZero (tf [T, T, F, F, E, F, T, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_481)) [[T, T, F, F, E, F, T, F, E, T, T, F, E], [T, T, F, F, E, F, T, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_493 (And.intro z_494 trivial))
    trivial

theorem n_71 : UpperZero (tf [T, T, F, F, E, F, T, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, F, T, E, T, E, F] (lfZero_of_reply [T, T, F, F, E, F, T, F, T, E, T, E, F] [T, T, F, F, E, F, T, F, T, E, T, F, E] (by decide +kernel) n_70) [[T, T, F, F, E, F, T, F, E, T, T, E, F], [T, T, F, F, E, F, T, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_498 (And.intro z_499 trivial))
    trivial

theorem n_72 : UpperZero (tf [T, T, F, F, E, F, T, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, F, T, E, T, F, T, E, F] [T, T, F, F, E, F, T, F, T, E, T, E, F] (by decide +kernel) n_71) [[T, T, F, F, E, F, E, T, T, F, T, E, F], [T, T, F, F, E, F, T, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_503 (And.intro z_505 trivial))
    trivial

theorem n_73 : UpperZero (tf [T, T, F, F, E, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, F, T, F, T, E, F] [T, T, F, F, E, F, T, E, T, F, T, E, F] (by decide +kernel) n_72) [[T, T, F, F, E, E, T, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_510 trivial)
    trivial

theorem n_74 : UpperZero (tf [T, T, F, F, E, E, T, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, F, T, E, T, F, F] [T, T, F, F, E, E, T, F, T, F, T, E, F] (by decide +kernel) n_73) [[T, T, F, F, E, E, T, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_512 trivial)
    trivial

theorem n_75 : UpperZero (tf [T, T, F, F, E, E, T, T, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, E, F, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, E, F, T, F, F] [T, T, F, F, E, E, T, T, F, E, T, F, F] (by decide +kernel) n_68) [] [([T, T, F, F, E, E, T, E, T, F, T, F, F], [T, T, F, F, E, E, T, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_74 trivial)

theorem n_76 : UpperZero (tf [T, T, F, E, F, E, T, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, F, E, F, F] [T, T, F, F, E, E, T, T, T, F, E, F, F] (by decide +kernel) n_69) [] [([T, E, F, T, F, E, T, T, T, F, E, F, F], [T, F, E, T, F, E, T, T, T, F, E, F, F]), ([T, T, F, E, F, E, T, T, E, F, T, F, F], [T, T, F, F, E, E, T, T, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_43 (And.intro n_75 trivial))

theorem n_77 : UpperZero (tf [T, T, F, F, E, E, T, F, E, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, F, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_512)) [[T, T, F, F, E, E, E, F, T, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_513 trivial)
    trivial

theorem n_78 : UpperZero (tf [T, T, F, F, E, E, T, E, F, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, E, F, T, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, E, F, T, T, F, F] [T, T, F, F, E, E, T, F, E, T, T, F, F] (by decide +kernel) n_77) [[T, T, F, F, E, E, E, T, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_514 trivial)
    trivial

theorem n_79 : UpperZero (tf [T, T, F, E, F, E, T, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, F, E, T, F, F] [T, T, F, F, E, E, T, T, F, E, T, F, F] (by decide +kernel) n_68) [] [([T, E, F, T, F, E, T, T, F, E, T, F, F], [T, F, E, T, F, E, T, T, F, E, T, F, F]), ([T, T, F, E, F, E, T, E, F, T, T, F, F], [T, T, F, F, E, E, T, E, F, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_42 (And.intro n_78 trivial))

theorem n_80 : UpperZero (tf [T, T, F, F, T, E, E, E, F, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, F, T, T, F, F] (lfZero_of_mirror_dec [T, T, F, F, T, E, E, E, F, T, T, F, F] (by decide +kernel)) [[T, T, F, F, E, T, E, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_515 trivial)
    trivial

theorem n_81 : UpperZero (tf [T, T, F, E, T, F, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, F, E, T, F, F] (lfZero_of_mirror_dec [T, T, F, E, T, F, E, T, F, E, T, F, F] (by decide +kernel)) [] [([T, E, F, T, T, F, E, T, F, E, T, F, F], [T, F, E, T, T, F, E, T, F, E, T, F, F]), ([T, T, F, E, E, F, T, T, F, E, T, F, F], [T, T, F, E, F, E, T, T, F, E, T, F, F]), ([T, T, F, E, T, F, E, E, F, T, T, F, F], [T, T, F, F, T, E, E, E, F, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_53 (And.intro n_79 (And.intro n_80 trivial)))

theorem n_82 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, E, F, F] [T, T, F, E, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_64) [] [([T, E, F, T, T, F, E, T, T, F, E, F, F], [T, F, E, T, T, F, E, T, T, F, E, F, F]), ([T, T, F, E, E, F, T, T, T, F, E, F, F], [T, T, F, E, F, E, T, T, T, F, E, F, F]), ([T, T, F, E, T, F, E, T, E, F, T, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_54 (And.intro n_76 (And.intro n_81 trivial)))

theorem n_83 : UpperZero (tf [T, T, F, E, T, T, F, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_517)) [[T, T, F, E, T, T, F, F, F, E, E, F, T]] [([T, E, F, T, T, T, F, F, F, E, T, F, E], [T, F, E, T, T, T, F, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_228 trivial)
    (And.intro n_55 trivial)

theorem n_84 : UpperZero (tf [T, T, F, E, T, T, F, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, E, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, E, T, E, F] [T, T, F, E, T, T, F, F, F, E, T, F, E] (by decide +kernel) n_83) [[T, T, F, E, T, T, F, F, F, E, E, T, F]] [([T, E, F, T, T, T, F, F, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_241 trivial)
    (And.intro n_56 trivial)

theorem n_85 : UpperZero (tf [T, T, F, E, T, T, F, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, F, T, E, F] [T, T, F, E, T, T, F, F, F, E, T, E, F] (by decide +kernel) n_84) [[T, T, F, E, T, T, F, F, E, F, E, T, F]] [([T, E, F, T, T, T, F, F, E, F, T, E, F], [T, F, E, T, T, T, F, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_253 trivial)
    (And.intro n_57 trivial)

theorem n_86 : UpperZero (tf [T, T, F, E, T, T, F, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, E, T, F, F] [T, T, F, E, T, T, F, F, E, F, T, E, F] (by decide +kernel) n_85) [] [([T, E, F, T, T, T, F, F, E, E, T, F, F], [T, F, E, T, T, T, F, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_58 trivial)

theorem n_87 : UpperZero (tf [T, T, F, E, T, T, F, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, F, E, T, F, F] [T, T, F, E, T, T, F, F, E, E, T, F, F] (by decide +kernel) n_86) [] [([T, E, F, T, T, T, F, E, F, E, T, F, F], [T, F, E, T, T, T, F, E, F, E, T, F, F]), ([T, T, F, E, T, E, F, T, F, E, T, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_59 (And.intro n_81 trivial))

theorem n_88 : UpperZero (tf [T, T, F, E, T, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, F, E, F, F] [T, T, F, E, T, T, F, F, T, E, E, F, F] (by decide +kernel) n_30) [] [([T, E, F, T, T, T, F, E, T, F, E, F, F], [T, F, E, T, T, T, F, E, T, F, E, F, F]), ([T, T, F, E, T, E, F, T, T, F, E, F, F], [T, T, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, F, E, T, T, F, E, E, F, T, F, F], [T, T, F, E, T, T, F, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_60 (And.intro n_82 (And.intro n_87 trivial)))

theorem n_89 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_518)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_90 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, F, E, F] [T, T, T, F, F, E, E, T, T, F, F, F, E] (by decide +kernel) n_89) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_91 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, E, F, F] [T, T, T, F, F, E, E, T, T, F, F, E, F] (by decide +kernel) n_90) [[T, T, T, F, F, E, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_521 trivial)
    trivial

theorem n_92 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_68)) [[T, T, T, F, F, F, E, E, F, T, T, F, E], [T, T, T, F, F, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_524 (And.intro z_525 trivial))
    trivial

theorem n_93 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, E, T, E, F] [T, T, T, F, F, F, E, T, F, E, T, F, E] (by decide +kernel) n_92) [[T, T, T, F, F, F, E, E, F, T, T, E, F], [T, T, T, F, F, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_526 (And.intro z_72 trivial))
    trivial

theorem n_94 : UpperZero (tf [T, T, T, F, F, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, F, T, E, F] [T, T, T, F, F, F, E, T, F, E, T, E, F] (by decide +kernel) n_93) [[T, T, T, F, F, F, E, E, T, F, T, E, F], [T, T, T, F, F, F, E, T, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_213 (And.intro z_81 trivial))
    trivial

theorem n_95 : UpperZero (tf [T, T, T, F, F, F, E, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_529)) [[T, T, T, F, F, F, E, F, E, T, T, F, E], [T, T, T, F, F, F, E, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_64 (And.intro z_91 trivial))
    trivial

theorem n_96 : UpperZero (tf [T, T, T, F, F, F, E, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, F, T, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, F, T, E, T, E, F] [T, T, T, F, F, F, E, F, T, E, T, F, E] (by decide +kernel) n_95) [[T, T, T, F, F, F, E, F, E, T, T, E, F], [T, T, T, F, F, F, E, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_48 (And.intro z_80 trivial))
    trivial

theorem n_97 : UpperZero (tf [T, T, T, F, F, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, E, T, F, T, E, F] [T, T, T, F, F, F, E, F, T, E, T, E, F] (by decide +kernel) n_96) [[T, T, T, F, F, F, E, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_88 trivial)
    trivial

theorem n_98 : UpperZero (tf [T, T, T, F, F, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, E, T, F, F] [T, T, T, F, F, F, E, T, E, F, T, E, F] (by decide +kernel) n_94) [] [([T, T, T, F, F, F, E, E, T, E, T, F, F], [T, T, T, F, F, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_97 trivial)

theorem n_99 : UpperZero (tf [T, T, T, F, F, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, E, F, T, E, E, T, F, F] [T, T, T, F, F, F, E, T, E, E, T, F, F] (by decide +kernel) n_98) [[T, T, T, F, F, E, F, E, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_531 trivial)
    trivial

theorem n_100 : UpperZero (tf [T, T, T, F, F, E, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, F, E, T, F, F] [T, T, T, F, F, E, F, T, E, E, T, F, F] (by decide +kernel) n_99) [[T, T, T, F, F, E, E, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_532 trivial)
    trivial

theorem n_101 : UpperZero (tf [T, T, T, F, F, E, E, T, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, E, F, T, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, E, F, T, F, F] [T, T, T, F, F, E, E, T, F, E, T, F, F] (by decide +kernel) n_100) [[T, T, T, F, F, E, E, E, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_533 trivial)
    trivial

theorem n_102 : UpperZero (tf [T, T, T, F, E, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, F, E, T, T, F, E, F, F] [T, T, T, F, F, E, E, T, T, F, E, F, F] (by decide +kernel) n_91) [] [([T, T, E, F, T, F, E, T, T, F, E, F, F], [T, T, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, T, F, E, F, E, T, E, F, T, F, F], [T, T, T, F, F, E, E, T, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_82 (And.intro n_101 trivial))

theorem n_103 : UpperZero (tf [T, T, T, F, F, T, F, F, E, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_201)) [[T, T, T, F, F, T, F, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_534 trivial)
    trivial

theorem n_104 : UpperZero (tf [T, T, T, F, F, T, F, F, E, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, E, T, E, F] [T, T, T, F, F, T, F, F, E, E, T, F, E] (by decide +kernel) n_103) [[T, T, T, F, F, T, F, F, E, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_535 trivial)
    trivial

theorem n_105 : UpperZero (tf [T, T, T, F, F, T, F, E, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, F, E, T, E, F] [T, T, T, F, F, T, F, F, E, E, T, E, F] (by decide +kernel) n_104) [[T, T, T, F, F, T, F, E, F, E, E, T, F]] [([T, T, T, F, F, E, F, T, F, E, T, E, F], [T, T, T, F, F, F, E, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_204 trivial)
    (And.intro n_93 trivial)

theorem n_106 : UpperZero (tf [T, T, T, F, F, T, F, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, F, T, E, F] [T, T, T, F, F, T, F, E, F, E, T, E, F] (by decide +kernel) n_105) [[T, T, T, F, F, T, F, E, E, F, E, T, F]] [([T, T, T, F, F, E, F, T, E, F, T, E, F], [T, T, T, F, F, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_207 trivial)
    (And.intro n_94 trivial)

theorem n_107 : UpperZero (tf [T, T, T, F, F, T, F, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, E, T, F, F] [T, T, T, F, F, T, F, E, E, F, T, E, F] (by decide +kernel) n_106) [] [([T, T, T, F, F, E, F, T, E, E, T, F, F], [T, T, T, F, F, F, E, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_98 trivial)

theorem n_108 : UpperZero (tf [T, T, T, F, F, T, E, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, E, E, T, F, F] [T, T, T, F, F, T, F, E, E, E, T, F, F] (by decide +kernel) n_107) [[T, T, T, F, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_536 trivial)
    trivial

theorem n_109 : UpperZero (tf [T, T, T, F, F, T, E, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, F, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, F, E, T, F, F] [T, T, T, F, F, T, E, F, E, E, T, F, F] (by decide +kernel) n_108) [[T, T, T, F, F, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_104 trivial)
    trivial

theorem n_110 : UpperZero (tf [T, T, T, F, F, T, E, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, E, F, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, E, F, T, F, F] [T, T, T, F, F, T, E, E, F, E, T, F, F] (by decide +kernel) n_109) [[T, T, T, F, F, E, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_539 trivial)
    trivial

theorem n_111 : UpperZero (tf [T, T, T, F, E, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, E, T, F, E, F, F] [T, T, T, F, F, T, E, E, T, F, E, F, F] (by decide +kernel) n_24) [] [([T, T, E, F, T, T, F, E, T, F, E, F, F], [T, T, F, E, T, T, F, E, T, F, E, F, F]), ([T, T, T, F, E, E, F, T, T, F, E, F, F], [T, T, T, F, E, F, E, T, T, F, E, F, F]), ([T, T, T, F, E, T, F, E, E, F, T, F, F], [T, T, T, F, F, T, E, E, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_88 (And.intro n_102 (And.intro n_110 trivial)))

theorem n_112 : UpperZero (tf [T, T, T, F, E, T, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, F, E, F, F] [T, T, T, F, E, T, T, F, F, E, E, F, F] (by decide +kernel) n_16) [[T, T, E, F, T, T, T, F, E, F, E, F, F]] [([T, T, T, F, E, T, E, F, T, F, E, F, F], [T, T, T, F, E, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_193 trivial)
    (And.intro n_111 trivial)

theorem n_113 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_542)) [[T, T, T, F, T, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_545 trivial)
    trivial

theorem n_114 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_543)) [] [([T, T, T, F, T, F, F, F, E, T, E, F, E], [T, T, T, F, T, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_113 trivial)

theorem n_115 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, T, E, E, E, F] [T, T, T, F, T, F, F, F, T, E, E, F, E] (by decide +kernel) n_114) [[T, T, T, F, T, F, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_548 trivial)
    trivial

theorem n_116 : UpperZero (tf [T, T, T, F, T, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, F, E, E, F] [T, T, T, F, T, F, F, F, T, E, E, E, F] (by decide +kernel) n_115) [[T, T, T, F, T, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_59 trivial)
    trivial

theorem n_117 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, F, E, F] [T, T, T, F, T, F, F, E, T, F, E, E, F] (by decide +kernel) n_116) [[T, T, T, F, T, F, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_77 trivial)
    trivial

theorem n_118 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, E, F, F] [T, T, T, F, T, F, F, E, T, E, F, E, F] (by decide +kernel) n_117) [[T, T, T, F, T, F, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_85 trivial)
    trivial

theorem n_119 : UpperZero (tf [T, T, T, F, T, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, F, T, E, E, F, F] [T, T, T, F, T, F, F, E, T, E, E, F, F] (by decide +kernel) n_118) [[T, T, T, F, E, F, T, F, T, E, E, F, F], [T, T, T, F, T, F, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_596 (And.intro z_98 trivial))
    trivial

theorem n_120 : UpperZero (tf [T, T, T, F, T, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, T, F, E, F, F] [T, T, T, F, T, F, E, F, T, E, E, F, F] (by decide +kernel) n_119) [[T, T, T, F, E, F, T, E, T, F, E, F, F], [T, T, T, F, T, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_598 (And.intro z_599 trivial))
    trivial

theorem n_121 : UpperZero (tf [T, T, T, F, T, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, T, E, F, F, F] [T, T, T, F, T, F, E, E, T, F, E, F, F] (by decide +kernel) n_120) [[T, T, T, F, E, F, T, E, T, E, F, F, F], [T, T, T, F, T, F, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_746 (And.intro z_747 trivial))
    trivial

theorem n_122 : UpperZero (tf [T, T, T, F, T, E, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, F, E, T, E, F, F, F] [T, T, T, F, T, F, E, E, T, E, F, F, F] (by decide +kernel) n_121) [[T, T, T, F, T, E, F, E, E, T, F, F, F]] [([T, T, T, F, E, T, F, E, T, E, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_752 trivial)
    (And.intro n_111 trivial)

theorem n_123 : UpperZero (tf [T, T, T, F, T, E, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, T, F, E, E, F, F, F] [T, T, T, F, T, F, T, E, E, E, F, F, F] (by decide +kernel) n_9) [] [([T, T, T, F, E, T, T, F, E, E, F, F, F], [T, T, T, F, E, T, T, F, E, F, E, F, F]), ([T, T, T, F, T, E, E, F, T, E, F, F, F], [T, T, T, F, T, E, F, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_112 (And.intro n_122 trivial))

theorem n_124 : UpperZero (tf [T, T, T, F, T, E, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, T, E, F, E, F, F, F] [T, T, T, F, T, E, T, F, E, E, F, F, F] (by decide +kernel) n_123) [[T, T, T, F, E, T, T, E, F, E, F, F, F], [T, T, T, F, T, E, E, T, F, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_769 (And.intro z_780 trivial))
    trivial

theorem n_125 : UpperZero (tf [T, T, T, F, T, F, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_781)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_126 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, F, E, E] [T, T, T, F, T, F, F, T, F, F, E, E, E] (by decide +kernel) n_125) [] [([T, T, T, F, T, F, F, E, F, T, F, E, E], [T, T, T, F, T, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_113 trivial)

theorem n_127 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, E, F, E] [T, T, T, F, T, F, F, T, F, E, F, E, E] (by decide +kernel) n_126) [[T, T, T, F, T, F, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_782 trivial)
    trivial

theorem n_128 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, E, E, F] [T, T, T, F, T, F, F, T, F, E, E, F, E] (by decide +kernel) n_127) [[T, T, T, F, T, F, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_784 trivial)
    trivial

theorem n_129 : UpperZero (tf [T, T, T, F, T, F, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, F, E, E, F] [T, T, T, F, T, F, F, T, F, E, E, E, F] (by decide +kernel) n_128) [] [([T, T, T, F, T, F, F, E, T, F, E, E, F], [T, T, T, F, T, F, F, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_115 trivial)

theorem n_130 : UpperZero (tf [T, T, T, F, T, F, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, E, F, E, F] [T, T, T, F, T, F, F, T, E, F, E, E, F] (by decide +kernel) n_129) [] [([T, T, T, F, T, F, F, E, T, E, F, E, F], [T, T, T, F, T, F, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_116 trivial)

theorem n_131 : UpperZero (tf [T, T, T, F, T, F, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, E, E, F, F] [T, T, T, F, T, F, F, T, E, E, F, E, F] (by decide +kernel) n_130) [] [([T, T, T, F, T, F, F, E, T, E, E, F, F], [T, T, T, F, T, F, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_117 trivial)

theorem n_132 : UpperZero (tf [T, T, T, F, T, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, F, E, E, F, F] [T, T, T, F, T, F, F, T, E, E, E, F, F] (by decide +kernel) n_131) [[T, T, T, F, E, F, T, T, F, E, E, F, F], [T, T, T, F, T, F, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_869 (And.intro z_871 trivial))
    trivial

theorem n_133 : UpperZero (tf [T, T, T, F, T, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, E, F, E, F, F] [T, T, T, F, T, F, E, T, F, E, E, F, F] (by decide +kernel) n_132) [[T, T, T, F, E, F, T, T, E, F, E, F, F]] [([T, T, T, F, T, F, E, E, T, F, E, F, F], [T, T, T, F, T, F, E, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_875 trivial)
    (And.intro n_119 trivial)

theorem n_134 : UpperZero (tf [T, T, T, F, T, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, E, E, F, F, F] [T, T, T, F, T, F, E, T, E, F, E, F, F] (by decide +kernel) n_133) [[T, T, T, F, E, F, T, T, E, E, F, F, F]] [([T, T, T, F, T, F, E, E, T, E, F, F, F], [T, T, T, F, T, F, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_881 trivial)
    (And.intro n_120 trivial)

theorem n_135 : UpperZero (tf [T, T, T, F, T, E, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, F, T, E, E, F, F, F] [T, T, T, F, T, F, E, T, E, E, F, F, F] (by decide +kernel) n_134) [[T, T, T, F, E, T, F, T, E, E, F, F, F]] [([T, T, T, F, T, E, F, E, T, E, F, F, F], [T, T, T, F, T, F, E, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_768 trivial)
    (And.intro n_121 trivial)

theorem n_136 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_882)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_137 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, F, E, E] [T, T, T, F, F, T, F, T, F, F, E, E, E] (by decide +kernel) n_136) [] [([T, T, T, F, F, T, F, E, F, T, F, E, E], [T, T, T, F, F, T, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_17 trivial)

theorem n_138 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, E, F, E] [T, T, T, F, F, T, F, T, F, E, F, E, E] (by decide +kernel) n_137) [[T, T, T, F, F, T, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_884 trivial)
    trivial

theorem n_139 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, E, E, F] [T, T, T, F, F, T, F, T, F, E, E, F, E] (by decide +kernel) n_138) [[T, T, T, F, F, T, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_886 trivial)
    trivial

theorem n_140 : UpperZero (tf [T, T, T, F, F, T, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, F, E, E, F] [T, T, T, F, F, T, F, T, F, E, E, E, F] (by decide +kernel) n_139) [] [([T, T, T, F, F, T, F, E, T, F, E, E, F], [T, T, T, F, F, T, F, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_19 trivial)

theorem n_141 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, F, E, F] [T, T, T, F, F, T, F, T, E, F, E, E, F] (by decide +kernel) n_140) [] [([T, T, T, F, F, T, F, E, T, E, F, E, F], [T, T, T, F, F, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_20 trivial)

theorem n_142 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, E, F, F] [T, T, T, F, F, T, F, T, E, E, F, E, F] (by decide +kernel) n_141) [] [([T, T, T, F, F, T, F, E, T, E, E, F, F], [T, T, T, F, F, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_21 trivial)

theorem n_143 : UpperZero (tf [T, T, T, F, F, T, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, F, E, E, F, F] [T, T, T, F, F, T, F, T, E, E, E, F, F] (by decide +kernel) n_142) [[T, T, T, F, F, E, T, T, F, E, E, F, F], [T, T, T, F, F, T, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_96 (And.intro z_766 trivial))
    trivial

theorem n_144 : UpperZero (tf [T, T, T, F, F, T, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, E, F, E, F, F] [T, T, T, F, F, T, E, T, F, E, E, F, F] (by decide +kernel) n_143) [[T, T, T, F, F, E, T, T, E, F, E, F, F]] [([T, T, T, F, F, T, E, E, T, F, E, F, F], [T, T, T, F, F, T, E, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_100 trivial)
    (And.intro n_23 trivial)

theorem n_145 : UpperZero (tf [T, T, T, F, F, T, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, E, E, F, F, F] [T, T, T, F, F, T, E, T, E, F, E, F, F] (by decide +kernel) n_144) [[T, T, T, F, F, E, T, T, E, E, F, F, F]] [([T, T, T, F, F, T, E, E, T, E, F, F, F], [T, T, T, F, F, T, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_106 trivial)
    (And.intro n_24 trivial)

theorem n_146 : UpperZero (tf [T, F, E, T, T, T, F, T, F, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_888)) [[E, F, T, T, T, T, F, T, F, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_890 trivial)
    trivial

theorem n_147 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_889)) [] [([T, E, F, T, T, T, F, T, F, F, F, E, E], [T, F, E, T, T, T, F, T, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_146 trivial)

theorem n_148 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, F, E] [T, T, F, E, T, T, F, T, F, F, F, E, E] (by decide +kernel) n_147) [[T, E, F, T, T, T, F, T, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_892 trivial)
    trivial

theorem n_149 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, E, F] [T, T, F, E, T, T, F, T, F, F, E, F, E] (by decide +kernel) n_148) [[T, E, F, T, T, T, F, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_895 trivial)
    trivial

theorem n_150 : UpperZero (tf [T, T, F, E, T, T, F, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, E, F, E, F] [T, T, F, E, T, T, F, T, F, F, E, E, F] (by decide +kernel) n_149) [[T, E, F, T, T, T, F, T, F, E, F, E, F], [T, T, F, E, T, T, F, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_911 (And.intro z_924 trivial))
    trivial

theorem n_151 : UpperZero (tf [T, T, F, E, T, T, F, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, E, E, F, F] [T, T, F, E, T, T, F, T, F, E, F, E, F] (by decide +kernel) n_150) [[T, E, F, T, T, T, F, T, F, E, E, F, F], [T, T, F, E, T, T, F, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_980 (And.intro z_993 trivial))
    trivial

theorem n_152 : UpperZero (tf [T, T, F, E, T, T, F, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, E, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, E, F, E, F, F] [T, T, F, E, T, T, F, T, F, E, E, F, F] (by decide +kernel) n_151) [[T, E, F, T, T, T, F, T, E, F, E, F, F]] [([T, T, F, E, T, T, F, E, T, F, E, F, F], [T, T, F, E, T, T, F, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_996 trivial)
    (And.intro n_30 trivial)

theorem n_153 : UpperZero (tf [T, F, E, T, T, T, F, T, F, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, F, T, F, F, E, F, E] [T, F, E, T, T, T, F, T, F, F, F, E, E] (by decide +kernel) n_146) [[E, F, T, T, T, T, F, T, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_997 trivial)
    trivial

theorem n_154 : UpperZero (tf [T, F, E, T, T, T, F, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, T, F, F, E, E, F] [T, F, E, T, T, T, F, T, F, F, E, F, E] (by decide +kernel) n_153) [[E, F, T, T, T, T, F, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_998 trivial)
    trivial

theorem n_155 : UpperZero (tf [T, F, E, T, T, T, F, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, T, F, E, F, E, F] [T, F, E, T, T, T, F, T, F, F, E, E, F] (by decide +kernel) n_154) [[E, F, T, T, T, T, F, T, F, E, F, E, F], [T, F, E, T, T, T, F, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_999 (And.intro z_910 trivial))
    trivial

theorem n_156 : UpperZero (tf [T, F, E, T, T, T, F, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, T, F, E, E, F, F] [T, F, E, T, T, T, F, T, F, E, F, E, F] (by decide +kernel) n_155) [[E, F, T, T, T, T, F, T, F, E, E, F, F], [T, F, E, T, T, T, F, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1000 (And.intro z_979 trivial))
    trivial

theorem n_157 : UpperZero (tf [T, F, E, T, T, T, F, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, E, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, T, E, F, E, F, F] [T, F, E, T, T, T, F, T, F, E, E, F, F] (by decide +kernel) n_156) [[E, F, T, T, T, T, F, T, E, F, E, F, F]] [([T, F, E, T, T, T, F, E, T, F, E, F, F], [T, F, E, T, T, T, F, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1001 trivial)
    (And.intro n_34 trivial)

theorem n_158 : UpperZero (tf [T, F, E, T, T, T, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, E, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, T, E, E, F, F, F] [T, F, E, T, T, T, F, T, E, F, E, F, F] (by decide +kernel) n_157) [[E, F, T, T, T, T, F, T, E, E, F, F, F]] [([T, F, E, T, T, T, F, E, T, E, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1002 trivial)
    (And.intro n_60 trivial)

theorem n_159 : UpperZero (tf [T, T, F, E, T, T, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, E, E, F, F, F] [T, T, F, E, T, T, F, T, E, F, E, F, F] (by decide +kernel) n_152) [] [([T, E, F, T, T, T, F, T, E, E, F, F, F], [T, F, E, T, T, T, F, T, E, E, F, F, F]), ([T, T, F, E, T, T, F, E, T, E, F, F, F], [T, T, F, E, T, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_158 (And.intro n_88 trivial))

theorem n_160 : UpperZero (tf [T, T, T, F, E, T, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, T, E, E, F, F, F] [T, T, T, F, F, T, E, T, E, E, F, F, F] (by decide +kernel) n_145) [] [([T, T, E, F, T, T, F, T, E, E, F, F, F], [T, T, F, E, T, T, F, T, E, E, F, F, F]), ([T, T, T, F, E, T, F, E, T, E, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_159 (And.intro n_111 trivial))

theorem n_161 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, T, F, T, F, F, F, E, T, E, F, E] [T, T, T, F, T, F, F, F, E, T, F, E, E] (by decide +kernel) n_113) [[T, T, T, F, T, F, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_547 trivial)
    trivial

theorem n_162 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, E, T, E, E, F] [T, T, T, F, T, F, F, F, E, T, E, F, E] (by decide +kernel) n_161) [[T, T, T, F, T, F, F, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_783 trivial)
    trivial

theorem n_163 : UpperZero (tf [T, T, T, F, T, F, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, F, T, E, E, F] [T, T, T, F, T, F, F, F, E, T, E, E, F] (by decide +kernel) n_162) [[T, T, T, F, T, F, F, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1004 trivial)
    trivial

theorem n_164 : UpperZero (tf [T, T, T, F, T, F, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, E, T, F, E, F] [T, T, T, F, T, F, F, E, F, T, E, E, F] (by decide +kernel) n_163) [[T, T, T, F, T, F, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1005 trivial)
    trivial

theorem n_165 : UpperZero (tf [T, T, T, F, T, F, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, E, T, E, F, F] [T, T, T, F, T, F, F, E, E, T, F, E, F] (by decide +kernel) n_164) [[T, T, T, F, T, F, F, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_97 trivial)
    trivial

theorem n_166 : UpperZero (tf [T, T, T, F, T, F, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, F, E, T, E, F, F] [T, T, T, F, T, F, F, E, E, T, E, F, F] (by decide +kernel) n_165) [[T, T, T, F, E, F, T, F, E, T, E, F, F], [T, T, T, F, T, F, E, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1007 (And.intro z_870 trivial))
    trivial

theorem n_167 : UpperZero (tf [T, T, T, F, T, F, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, F, T, E, F, F] [T, T, T, F, T, F, E, F, E, T, E, F, F] (by decide +kernel) n_166) [[T, T, T, F, E, F, T, E, F, T, E, F, F], [T, T, T, F, T, F, E, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_775 (And.intro z_107 trivial))
    trivial

theorem n_168 : UpperZero (tf [T, T, T, F, T, F, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, E, T, F, F, F] [T, T, T, F, T, F, E, E, F, T, E, F, F] (by decide +kernel) n_167) [[T, T, T, F, E, F, T, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1174 trivial)
    trivial

theorem n_169 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, F, E] [T, T, T, F, F, T, F, F, E, T, F, E, E] (by decide +kernel) n_17) [[T, T, T, F, F, T, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_201 trivial)
    trivial

theorem n_170 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, E, F] [T, T, T, F, F, T, F, F, E, T, E, F, E] (by decide +kernel) n_169) [] [([T, T, T, F, F, T, F, F, E, E, T, E, F], [T, T, T, F, F, T, F, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_103 trivial)

theorem n_171 : UpperZero (tf [T, T, T, F, F, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, F, T, E, E, F] [T, T, T, F, F, T, F, F, E, T, E, E, F] (by decide +kernel) n_170) [[T, T, T, F, F, E, F, T, F, T, E, E, F]] [([T, T, T, F, F, T, F, E, F, E, T, E, F], [T, T, T, F, F, T, F, F, E, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1175 trivial)
    (And.intro n_104 trivial)

theorem n_172 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, F, E, F] [T, T, T, F, F, T, F, E, F, T, E, E, F] (by decide +kernel) n_171) [[T, T, T, F, F, E, F, T, E, T, F, E, F], [T, T, T, F, F, T, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1177 (And.intro z_1178 trivial))
    trivial

theorem n_173 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, E, F, F] [T, T, T, F, F, T, F, E, E, T, F, E, F] (by decide +kernel) n_172) [[T, T, T, F, F, E, F, T, E, T, E, F, F]] [([T, T, T, F, F, T, F, E, E, E, T, F, F], [T, T, T, F, F, T, F, E, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_749 trivial)
    (And.intro n_106 trivial)

theorem n_174 : UpperZero (tf [T, T, T, F, F, T, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, E, T, E, F, F] [T, T, T, F, F, T, F, E, E, T, E, F, F] (by decide +kernel) n_173) [[T, T, T, F, F, E, T, F, E, T, E, F, F]] [([T, T, T, F, F, T, E, F, E, E, T, F, F], [T, T, T, F, F, T, F, E, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_95 trivial)
    (And.intro n_107 trivial)

theorem n_175 : UpperZero (tf [T, T, T, F, F, T, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, F, T, E, F, F] [T, T, T, F, F, T, E, F, E, T, E, F, F] (by decide +kernel) n_174) [[T, T, T, F, F, E, T, E, F, T, E, F, F]] [([T, T, T, F, F, T, E, E, F, E, T, F, F], [T, T, T, F, F, T, E, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_750 trivial)
    (And.intro n_108 trivial)

theorem n_176 : UpperZero (tf [T, T, T, F, F, T, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, E, T, F, F, F] [T, T, T, F, F, T, E, E, F, T, E, F, F] (by decide +kernel) n_175) [[T, T, T, F, F, E, T, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_745 trivial)
    trivial

theorem n_177 : UpperZero (tf [T, T, T, F, T, E, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, F, E, E, T, F, F, F] [T, T, T, F, T, F, E, E, E, T, F, F, F] (by decide +kernel) n_168) [] [([T, T, T, F, E, T, F, E, E, T, F, F, F], [T, T, T, F, F, T, E, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_176 trivial)

theorem n_178 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1179)) [[E, F, T, T, T, T, F, F, F, T, E, E, F]] [([T, F, E, T, T, T, F, F, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1181 trivial)
    (And.intro n_55 trivial)

theorem n_179 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1180)) [] [([T, E, F, T, T, T, F, F, F, T, E, E, F], [T, F, E, T, T, T, F, F, F, T, E, E, F]), ([T, T, F, E, T, T, F, F, F, E, T, E, F], [T, T, F, E, T, T, F, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_178 (And.intro n_83 trivial))

theorem n_180 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, T, F, E, F] [T, T, F, E, T, T, F, F, F, T, E, E, F] (by decide +kernel) n_179) [[T, E, F, T, T, T, F, F, E, T, F, E, F], [T, T, F, E, T, T, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1182 (And.intro z_923 trivial))
    trivial

theorem n_181 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, T, E, F, F] [T, T, F, E, T, T, F, F, E, T, F, E, F] (by decide +kernel) n_180) [[T, E, F, T, T, T, F, F, E, T, E, F, F]] [([T, T, F, E, T, T, F, F, E, E, T, F, F], [T, T, F, E, T, T, F, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1183 trivial)
    (And.intro n_85 trivial)

theorem n_182 : UpperZero (tf [T, T, F, F, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1237)) [[T, T, F, F, E, F, T, T, F, E, T, F, E], [T, T, F, F, T, F, E, E, F, T, T, F, E], [T, T, F, F, T, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1240 (And.intro z_1244 (And.intro z_1245 trivial)))
    trivial

theorem n_183 : UpperZero (tf [T, T, F, F, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1238)) [[T, T, F, F, E, F, T, T, F, T, E, E, F]] [([T, T, F, F, T, F, E, T, F, E, T, E, F], [T, T, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1241 trivial)
    (And.intro n_182 trivial)

theorem n_184 : UpperZero (tf [T, T, F, F, T, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, T, E, T, F, E, F] [T, T, F, F, T, F, E, T, F, T, E, E, F] (by decide +kernel) n_183) [[T, T, F, F, E, F, T, T, E, T, F, E, F], [T, T, F, F, T, F, E, E, T, T, F, E, F], [T, T, F, F, T, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1249 (And.intro z_1250 (And.intro z_1251 trivial)))
    trivial

theorem n_185 : UpperZero (tf [T, T, F, F, T, F, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1250)) [[T, T, F, F, E, F, T, E, T, T, F, E, F], [T, T, F, F, T, F, E, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1253 (And.intro z_1262 trivial))
    trivial

theorem n_186 : UpperZero (tf [T, T, F, F, T, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, T, F, E, T, E, F] [T, T, F, F, T, F, E, T, F, E, T, F, E] (by decide +kernel) n_182) [[T, T, F, F, E, F, T, T, F, E, T, E, F], [T, T, F, F, T, F, E, E, F, T, T, E, F], [T, T, F, F, T, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_583 (And.intro z_1263 (And.intro z_591 trivial)))
    trivial

theorem n_187 : UpperZero (tf [T, T, F, F, T, F, E, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_588)) [[T, T, F, F, T, F, E, E, T, F, E, F, T]] [([T, T, F, F, E, F, T, E, T, F, T, F, E], [T, T, F, F, E, F, T, F, T, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1265 trivial)
    (And.intro n_70 trivial)

theorem n_188 : UpperZero (tf [T, T, F, F, T, F, E, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_591)) [[T, T, F, F, E, F, T, T, F, E, E, T, F], [T, T, F, F, T, F, E, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1257 (And.intro z_1261 trivial))
    trivial

theorem n_189 : UpperZero (tf [T, T, F, F, T, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, T, E, F, T, E, F] [T, T, F, F, T, F, E, T, F, E, T, E, F] (by decide +kernel) n_186) [[T, T, F, F, E, F, T, T, E, F, T, E, F]] [([T, T, F, F, T, F, E, E, T, F, T, E, F], [T, T, F, F, T, F, E, E, T, F, T, F, E]), ([T, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1258 trivial)
    (And.intro n_187 (And.intro n_188 trivial))

theorem n_190 : UpperZero (tf [T, T, F, F, T, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, F, E, T, E, T, E, F, F] [T, T, F, F, T, F, E, T, E, T, F, E, F] (by decide +kernel) n_184) [[T, T, F, F, E, F, T, T, E, T, E, F, F]] [([T, T, F, F, T, F, E, E, T, T, E, F, F], [T, T, F, F, T, F, E, E, T, T, F, E, F]), ([T, T, F, F, T, F, E, T, E, E, T, F, F], [T, T, F, F, T, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1259 trivial)
    (And.intro n_185 (And.intro n_189 trivial))

theorem n_191 : UpperZero (tf [T, T, F, F, T, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, F, T, E, T, E, F, F] [T, T, F, F, T, F, E, T, E, T, E, F, F] (by decide +kernel) n_190) [[T, T, F, F, E, T, F, T, E, T, E, F, F], [T, T, F, F, T, E, F, E, T, T, E, F, F], [T, T, F, F, T, E, F, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_734 (And.intro z_580 (And.intro z_739 trivial)))
    trivial

theorem n_192 : UpperZero (tf [T, T, F, F, E, T, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1268)) [[T, T, F, F, E, T, F, E, F, T, T, F, E], [T, T, F, F, E, T, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1274 (And.intro z_1275 trivial))
    trivial

theorem n_193 : UpperZero (tf [T, T, F, F, E, T, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1269)) [] [([T, T, F, F, E, T, F, T, F, E, T, E, F], [T, T, F, F, E, T, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_192 trivial)

theorem n_194 : UpperZero (tf [T, T, F, F, E, T, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, E, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, T, E, T, F, E, F] [T, T, F, F, E, T, F, T, F, T, E, E, F] (by decide +kernel) n_193) [[T, T, F, F, E, T, F, E, T, T, F, E, F], [T, T, F, F, E, T, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_563 (And.intro z_916 trivial))
    trivial

theorem n_195 : UpperZero (tf [T, T, F, F, E, T, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1277)) [[T, T, F, F, E, E, F, T, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1278 trivial)
    trivial

theorem n_196 : UpperZero (tf [T, T, F, F, E, T, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, E, T, T, F, E, F] [T, T, F, F, E, T, F, E, T, T, F, F, E] (by decide +kernel) n_195) [[T, T, F, F, E, E, F, T, T, T, F, E, F], [T, T, F, F, E, T, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1279 (And.intro z_847 trivial))
    trivial

theorem n_197 : UpperZero (tf [T, T, F, F, E, T, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, T, F, E, T, E, F] [T, T, F, F, E, T, F, T, F, E, T, F, E] (by decide +kernel) n_192) [[T, T, F, F, E, T, F, E, F, T, T, E, F], [T, T, F, F, E, T, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1281 (And.intro z_732 trivial))
    trivial

theorem n_198 : UpperZero (tf [T, T, F, F, E, T, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_575)) [[T, T, F, F, E, E, F, T, T, F, T, F, E], [T, T, F, F, E, T, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1282 (And.intro z_861 trivial))
    trivial

theorem n_199 : UpperZero (tf [T, T, F, F, E, T, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_732)) [[T, T, F, F, E, T, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1284 trivial)
    trivial

theorem n_200 : UpperZero (tf [T, T, F, F, E, T, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, T, E, F, T, E, F] [T, T, F, F, E, T, F, T, F, E, T, E, F] (by decide +kernel) n_197) [] [([T, T, F, F, E, T, F, E, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, F, F, E, T, F, T, E, F, E, T, F], [T, T, F, F, E, T, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_198 (And.intro n_199 trivial))

theorem n_201 : UpperZero (tf [T, T, F, F, E, T, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, F, T, E, T, E, F, F] [T, T, F, F, E, T, F, T, E, T, F, E, F] (by decide +kernel) n_194) [] [([T, T, F, F, E, T, F, E, T, T, E, F, F], [T, T, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, F, F, E, T, F, T, E, E, T, F, F], [T, T, F, F, E, T, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_196 (And.intro n_200 trivial))

theorem n_202 : UpperZero (tf [T, T, F, F, T, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, E, T, F, T, E, F] [T, T, F, F, T, F, E, E, T, F, T, F, E] (by decide +kernel) n_187) [[T, T, F, F, T, F, E, E, T, F, E, T, F]] [([T, T, F, F, E, F, T, E, T, F, T, E, F], [T, T, F, F, E, F, T, F, T, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_578 trivial)
    (And.intro n_71 trivial)

theorem n_203 : UpperZero (tf [T, T, F, F, T, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, F, E, T, E, E, T, F, F] [T, T, F, F, T, F, E, T, E, F, T, E, F] (by decide +kernel) n_189) [[T, T, F, F, E, F, T, T, E, E, T, F, F]] [([T, T, F, F, T, F, E, E, T, E, T, F, F], [T, T, F, F, T, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1285 trivial)
    (And.intro n_202 trivial)

theorem n_204 : UpperZero (tf [T, T, F, F, T, F, E, E, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_578)) [[T, T, F, F, E, F, T, E, T, F, E, T, F], [T, T, F, F, T, F, E, E, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_505 (And.intro z_1286 trivial))
    trivial

theorem n_205 : UpperZero (tf [T, T, F, F, T, E, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, E, F, E, T, F, T, E, F] [T, T, F, F, T, F, E, E, T, F, T, E, F] (by decide +kernel) n_202) [] [([T, T, F, F, E, T, F, E, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, F, F, T, E, F, E, T, F, E, T, F], [T, T, F, F, T, F, E, E, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_198 (And.intro n_204 trivial))

theorem n_206 : UpperZero (tf [T, T, F, F, T, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, E, F, T, E, E, T, F, F] [T, T, F, F, T, F, E, T, E, E, T, F, F] (by decide +kernel) n_203) [] [([T, T, F, F, E, T, F, T, E, E, T, F, F], [T, T, F, F, E, T, F, T, E, F, T, E, F]), ([T, T, F, F, T, E, F, E, T, E, T, F, F], [T, T, F, F, T, E, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_200 (And.intro n_205 trivial))

theorem n_207 : UpperZero (tf [T, T, F, F, T, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, E, T, F, T, E, F, F] [T, T, F, F, T, E, F, T, E, T, E, F, F] (by decide +kernel) n_191) [] [([T, T, F, F, E, T, E, T, F, T, E, F, F], [T, T, F, F, E, T, F, T, E, T, E, F, F]), ([T, T, F, F, T, E, E, T, F, E, T, F, F], [T, T, F, F, T, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_201 (And.intro n_206 trivial))

theorem n_208 : UpperZero (tf [T, T, F, E, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, F, T, E, F, F] [T, T, F, F, T, E, E, T, F, T, E, F, F] (by decide +kernel) n_207) [[T, E, F, T, T, F, E, T, F, T, E, F, F], [T, T, F, E, E, F, T, T, F, T, E, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1229 (And.intro z_1287 (And.intro z_724 trivial)))
    trivial

theorem n_209 : UpperZero (tf [T, T, F, E, T, T, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, F, T, E, F, F] [T, T, F, E, T, T, F, F, E, T, E, F, F] (by decide +kernel) n_181) [[T, E, F, T, T, T, F, E, F, T, E, F, F]] [([T, T, F, E, T, E, F, T, F, T, E, F, F], [T, T, F, E, T, F, E, T, F, T, E, F, F]), ([T, T, F, E, T, T, F, E, F, E, T, F, F], [T, T, F, E, T, T, F, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1230 trivial)
    (And.intro n_208 (And.intro n_86 trivial))

theorem n_210 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, T, F, E, F] [T, F, E, T, T, T, F, F, F, T, E, E, F] (by decide +kernel) n_178) [[E, F, T, T, T, T, F, F, E, T, F, E, F], [T, F, E, T, T, T, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1288 (And.intro z_909 trivial))
    trivial

theorem n_211 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, T, E, F, F] [T, F, E, T, T, T, F, F, E, T, F, E, F] (by decide +kernel) n_210) [[E, F, T, T, T, T, F, F, E, T, E, F, F]] [([T, F, E, T, T, T, F, F, E, E, T, F, F], [T, F, E, T, T, T, F, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1289 trivial)
    (And.intro n_57 trivial)

theorem n_212 : UpperZero (tf [T, F, E, T, T, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1293)) [[E, F, T, T, T, F, F, T, F, T, E, E, F]] [([T, F, E, T, T, F, F, T, F, E, T, E, F], [T, F, E, T, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1294 trivial)
    (And.intro n_44 trivial)

theorem n_213 : UpperZero (tf [T, F, E, T, T, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, T, E, T, F, E, F] [T, F, E, T, T, F, F, T, F, T, E, E, F] (by decide +kernel) n_212) [[E, F, T, T, T, F, F, T, E, T, F, E, F], [T, F, E, T, T, F, F, E, T, T, F, E, F], [T, F, E, T, T, F, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1295 (And.intro z_553 (And.intro z_907 trivial)))
    trivial

theorem n_214 : UpperZero (tf [T, F, E, T, T, F, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1299)) [[E, F, T, T, T, F, F, E, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1300 trivial)
    trivial

theorem n_215 : UpperZero (tf [T, F, E, T, T, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, E, T, T, F, E, F] [T, F, E, T, T, F, F, E, T, T, F, F, E] (by decide +kernel) n_214) [[E, F, T, T, T, F, F, E, T, T, F, E, F], [T, F, E, T, T, F, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1296 (And.intro z_820 trivial))
    trivial

theorem n_216 : UpperZero (tf [T, F, E, T, T, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, F, T, E, T, E, F, F] [T, F, E, T, T, F, F, T, E, T, F, E, F] (by decide +kernel) n_213) [[E, F, T, T, T, F, F, T, E, T, E, F, F]] [([T, F, E, T, T, F, F, E, T, T, E, F, F], [T, F, E, T, T, F, F, E, T, T, F, E, F]), ([T, F, E, T, T, F, F, T, E, E, T, F, F], [T, F, E, T, T, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1297 trivial)
    (And.intro n_215 (And.intro n_48 trivial))

theorem n_217 : UpperZero (tf [T, F, E, T, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, F, T, E, F, F] [T, F, E, T, T, F, F, T, E, T, E, F, F] (by decide +kernel) n_216) [[E, F, T, T, T, F, E, T, F, T, E, F, F], [T, F, E, T, E, F, T, T, F, T, E, F, F]] [([T, F, E, T, T, F, E, T, F, E, T, F, F], [T, F, E, T, T, F, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1290 (And.intro z_1228 trivial))
    (And.intro n_50 trivial)

theorem n_218 : UpperZero (tf [T, F, E, T, T, T, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, F, T, E, F, F] [T, F, E, T, T, T, F, F, E, T, E, F, F] (by decide +kernel) n_211) [[E, F, T, T, T, T, F, E, F, T, E, F, F]] [([T, F, E, T, T, E, F, T, F, T, E, F, F], [T, F, E, T, T, F, E, T, F, T, E, F, F]), ([T, F, E, T, T, T, F, E, F, E, T, F, F], [T, F, E, T, T, T, F, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1291 trivial)
    (And.intro n_217 (And.intro n_58 trivial))

theorem n_219 : UpperZero (tf [E, T, F, T, T, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1324)) [[E, T, F, T, T, F, F, E, F, T, T, F, E], [E, T, F, T, T, F, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1328 (And.intro z_1329 trivial))
    trivial

theorem n_220 : UpperZero (tf [E, T, F, T, T, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1325)) [] [([E, T, F, T, T, F, F, T, F, E, T, E, F], [E, T, F, T, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_219 trivial)

theorem n_221 : UpperZero (tf [E, T, F, T, T, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, E, T, F, E, F] (lfZero_of_reply [E, T, F, T, T, F, F, T, E, T, F, E, F] [E, T, F, T, T, F, F, T, F, T, E, E, F] (by decide +kernel) n_220) [[E, T, F, T, T, F, F, E, T, T, F, E, F], [E, T, F, T, T, F, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1188 (And.intro z_1330 trivial))
    trivial

theorem n_222 : UpperZero (tf [E, T, F, T, T, F, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1331)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_223 : UpperZero (tf [E, T, F, T, T, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, E, T, T, F, E, F] (lfZero_of_reply [E, T, F, T, T, F, F, E, T, T, F, E, F] [E, T, F, T, T, F, F, E, T, T, F, F, E] (by decide +kernel) n_222) [[E, T, F, T, T, F, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1333 trivial)
    trivial

theorem n_224 : UpperZero (tf [E, T, F, T, T, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, F, E, T, E, F] (lfZero_of_reply [E, T, F, T, T, F, F, T, F, E, T, E, F] [E, T, F, T, T, F, F, T, F, E, T, F, E] (by decide +kernel) n_219) [[E, T, F, T, T, F, F, E, F, T, T, E, F], [E, T, F, T, T, F, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1334 (And.intro z_1196 trivial))
    trivial

theorem n_225 : UpperZero (tf [E, T, F, T, T, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1192)) [[E, T, F, T, T, F, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1336 trivial)
    trivial

theorem n_226 : UpperZero (tf [E, T, F, T, T, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1196)) [[E, T, F, T, T, F, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1338 trivial)
    trivial

theorem n_227 : UpperZero (tf [E, T, F, T, T, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, E, F, T, E, F] (lfZero_of_reply [E, T, F, T, T, F, F, T, E, F, T, E, F] [E, T, F, T, T, F, F, T, F, E, T, E, F] (by decide +kernel) n_224) [] [([E, T, F, T, T, F, F, E, T, F, T, E, F], [E, T, F, T, T, F, F, E, T, F, T, F, E]), ([E, T, F, T, T, F, F, T, E, F, E, T, F], [E, T, F, T, T, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_225 (And.intro n_226 trivial))

theorem n_228 : UpperZero (tf [E, T, F, T, T, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [E, T, F, T, T, F, F, T, E, T, E, F, F] (lfZero_of_reply [E, T, F, T, T, F, F, T, E, T, E, F, F] [E, T, F, T, T, F, F, T, E, T, F, E, F] (by decide +kernel) n_221) [] [([E, T, F, T, T, F, F, E, T, T, E, F, F], [E, T, F, T, T, F, F, E, T, T, F, E, F]), ([E, T, F, T, T, F, F, T, E, E, T, F, F], [E, T, F, T, T, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_223 (And.intro n_227 trivial))

theorem n_229 : UpperZero (tf [T, F, E, T, F, E, T, T, F, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_957)) [[E, F, T, T, F, E, T, T, F, T, F, F, E], [T, F, E, E, F, T, T, T, F, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1342 (And.intro z_1343 trivial))
    trivial

theorem n_230 : UpperZero (tf [T, F, E, T, F, E, T, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, T, F, E, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, F, T, F, E, F] [T, F, E, T, F, E, T, T, F, T, F, F, E] (by decide +kernel) n_229) [[E, F, T, T, F, E, T, T, F, T, F, E, F], [T, F, E, E, F, T, T, T, F, T, F, E, F], [T, F, E, T, F, E, T, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1084 (And.intro z_1344 (And.intro z_974 trivial)))
    trivial

theorem n_231 : UpperZero (tf [T, F, E, T, F, E, T, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, F, T, E, F, F] [T, F, E, T, F, E, T, T, F, T, F, E, F] (by decide +kernel) n_230) [[E, F, T, T, F, E, T, T, F, T, E, F, F], [T, F, E, E, F, T, T, T, F, T, E, F, F]] [([T, F, E, T, F, E, T, T, F, E, T, F, F], [T, F, E, T, F, E, T, T, F, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1209 (And.intro z_1345 trivial))
    (And.intro n_40 trivial)

theorem n_232 : UpperZero (tf [T, F, E, E, T, F, T, T, F, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, E, T, F, T, T, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1086)) [[E, F, T, E, T, F, T, T, F, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1354 trivial)
    trivial

theorem n_233 : UpperZero (tf [T, F, E, E, T, F, T, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, E, T, F, T, T, F, T, F, E, F] (lfZero_of_reply [T, F, E, E, T, F, T, T, F, T, F, E, F] [T, F, E, E, T, F, T, T, F, T, F, F, E] (by decide +kernel) n_232) [[E, F, T, E, T, F, T, T, F, T, F, E, F], [T, F, E, E, T, F, T, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1351 (And.intro z_1357 trivial))
    trivial

theorem n_234 : UpperZero (tf [T, F, E, T, E, F, T, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, E, F, T, T, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, E, F, T, T, F, T, E, F, F] [T, F, E, T, F, E, T, T, F, T, E, F, F] (by decide +kernel) n_231) [[E, F, T, T, E, F, T, T, F, T, E, F, F]] [([T, F, E, E, T, F, T, T, F, T, E, F, F], [T, F, E, E, T, F, T, T, F, T, F, E, F]), ([T, F, E, T, E, F, T, T, F, E, T, F, F], [T, F, E, T, F, E, T, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1352 trivial)
    (And.intro n_233 (And.intro n_42 trivial))

theorem n_235 : UpperZero (tf [T, E, F, T, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, E, F, T, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, E, F, T, T, F, E, T, F, T, E, F, F] [T, F, E, T, T, F, E, T, F, T, E, F, F] (by decide +kernel) n_217) [] [([E, T, F, T, T, F, E, T, F, T, E, F, F], [E, T, F, T, T, F, F, T, E, T, E, F, F]), ([T, E, F, T, E, F, T, T, F, T, E, F, F], [T, F, E, T, E, F, T, T, F, T, E, F, F]), ([T, E, F, T, T, F, E, T, F, E, T, F, F], [T, F, E, T, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_228 (And.intro n_234 (And.intro n_53 trivial)))

theorem n_236 : UpperZero (tf [T, E, F, T, T, T, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, E, F, T, T, T, F, E, F, T, E, F, F] (lfZero_of_reply [T, E, F, T, T, T, F, E, F, T, E, F, F] [T, F, E, T, T, T, F, E, F, T, E, F, F] (by decide +kernel) n_218) [[E, T, F, T, T, T, F, E, F, T, E, F, F]] [([T, E, F, T, T, E, F, T, F, T, E, F, F], [T, E, F, T, T, F, E, T, F, T, E, F, F]), ([T, E, F, T, T, T, F, E, F, E, T, F, F], [T, F, E, T, T, T, F, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1321 trivial)
    (And.intro n_235 (And.intro n_59 trivial))

theorem n_237 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1358)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_238 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, T, F, E, F] [T, T, F, F, E, E, T, T, F, T, F, F, E] (by decide +kernel) n_237) [[T, T, F, F, E, E, T, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_914 trivial)
    trivial

theorem n_239 : UpperZero (tf [T, T, F, F, E, T, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, E, T, F, T, E, F] [T, T, F, F, E, T, F, E, T, F, T, F, E] (by decide +kernel) n_198) [[T, T, F, F, E, E, F, T, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1359 (And.intro z_562 trivial))
    trivial

theorem n_240 : UpperZero (tf [T, T, F, F, E, T, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, F, T, E, E, T, F, F] [T, T, F, F, E, T, F, T, E, F, T, E, F] (by decide +kernel) n_200) [] [([T, T, F, F, E, T, F, E, T, E, T, F, F], [T, T, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_239 trivial)

theorem n_241 : UpperZero (tf [T, T, F, F, E, T, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, F, T, E, F, F] [T, T, F, F, E, T, F, T, E, T, E, F, F] (by decide +kernel) n_201) [] [([T, T, F, F, E, E, T, T, F, T, E, F, F], [T, T, F, F, E, E, T, T, F, T, F, E, F]), ([T, T, F, F, E, T, E, T, F, E, T, F, F], [T, T, F, F, E, T, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_238 (And.intro n_240 trivial))

theorem n_242 : UpperZero (tf [T, F, E, T, F, T, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, F, T, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1371)) [[E, F, T, T, F, T, F, T, F, E, T, F, E], [T, F, E, T, F, T, F, E, F, T, T, F, E], [T, F, E, T, F, T, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1383 (And.intro z_1424 (And.intro z_1425 trivial)))
    trivial

theorem n_243 : UpperZero (tf [T, F, E, T, F, T, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, F, T, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1372)) [[E, F, T, T, F, T, F, T, F, T, E, E, F]] [([T, F, E, T, F, T, F, T, F, E, T, E, F], [T, F, E, T, F, T, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1384 trivial)
    (And.intro n_242 trivial)

theorem n_244 : UpperZero (tf [T, F, E, T, F, T, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, F, T, F, T, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, F, T, F, T, E, T, F, E, F] [T, F, E, T, F, T, F, T, F, T, E, E, F] (by decide +kernel) n_243) [[E, F, T, T, F, T, F, T, E, T, F, E, F], [T, F, E, T, F, T, F, E, T, T, F, E, F], [T, F, E, T, F, T, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1428 (And.intro z_1430 (And.intro z_963 trivial)))
    trivial

theorem n_245 : UpperZero (tf [T, F, E, T, F, T, F, E, T, F, E, T, F]) :=
  upperZero_of_pairs [T, F, E, T, F, T, F, E, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_962)) [[E, F, T, T, F, T, F, E, T, F, E, T, F], [T, F, E, T, F, E, F, T, T, F, E, T, F], [T, F, E, T, F, T, F, E, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1457 (And.intro z_1473 (And.intro z_1474 trivial)))
    trivial

theorem n_246 : UpperZero (tf [T, F, E, T, F, T, F, T, E, E, F, T, F]) :=
  upperZero_of_pairs [T, F, E, T, F, T, F, T, E, E, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_963)) [[E, F, T, T, F, T, F, T, E, E, F, T, F]] [([T, F, E, T, F, T, F, E, T, E, F, T, F], [T, F, E, T, F, T, F, E, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1458 trivial)
    (And.intro n_245 trivial)

theorem n_247 : UpperZero (tf [T, F, E, T, F, T, E, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, F, T, E, T, F, T, F, E, F] (lfZero_of_reply [T, F, E, T, F, T, E, T, F, T, F, E, F] [T, F, E, T, F, T, F, T, E, T, F, E, F] (by decide +kernel) n_244) [[E, F, T, T, F, T, E, T, F, T, F, E, F]] [([T, F, E, T, F, E, T, T, F, T, F, E, F], [T, F, E, T, F, E, T, T, F, T, F, F, E]), ([T, F, E, T, F, T, E, T, F, E, F, T, F], [T, F, E, T, F, T, F, T, E, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1459 trivial)
    (And.intro n_229 (And.intro n_246 trivial))

theorem n_248 : UpperZero (tf [T, E, F, T, F, T, E, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, F, T, F, T, E, T, F, T, F, E, F] (lfZero_of_reply [T, E, F, T, F, T, E, T, F, T, F, E, F] [T, F, E, T, F, T, E, T, F, T, F, E, F] (by decide +kernel) n_247) [[E, T, F, T, F, T, E, T, F, T, F, E, F], [T, E, F, T, F, T, E, T, F, E, F, T, F]] [([T, E, F, T, F, E, T, T, F, T, F, E, F], [T, F, E, T, F, E, T, T, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1309 (And.intro z_1477 trivial))
    (And.intro n_230 trivial)

theorem n_249 : UpperZero (tf [T, T, F, F, E, T, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, F, E, T, F, F] [T, T, F, F, E, T, F, T, E, E, T, F, F] (by decide +kernel) n_240) [[T, T, F, F, E, T, E, E, F, T, T, F, F]] [([T, T, F, F, E, E, T, T, F, E, T, F, F], [T, T, F, F, E, E, T, T, F, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_515 trivial)
    (And.intro n_67 trivial)

theorem n_250 : UpperZero (tf [T, T, F, E, F, T, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, T, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, F, T, E, T, F, T, E, F, F] [T, T, F, F, E, T, E, T, F, T, E, F, F] (by decide +kernel) n_241) [[T, T, F, E, F, E, T, T, F, T, E, F, F]] [([T, E, F, T, F, T, E, T, F, T, E, F, F], [T, E, F, T, F, T, E, T, F, T, F, E, F]), ([T, T, F, E, F, T, E, T, F, E, T, F, F], [T, T, F, F, E, T, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1480 trivial)
    (And.intro n_248 (And.intro n_249 trivial))

theorem n_251 : UpperZero (tf [T, T, F, E, T, E, F, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, E, F, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, E, F, T, F, T, E, F, F] [T, T, F, E, T, F, E, T, F, T, E, F, F] (by decide +kernel) n_208) [] [([T, E, F, T, T, E, F, T, F, T, E, F, F], [T, E, F, T, T, F, E, T, F, T, E, F, F]), ([T, T, F, E, E, T, F, T, F, T, E, F, F], [T, T, F, E, F, T, E, T, F, T, E, F, F]), ([T, T, F, E, T, E, F, T, F, E, T, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_235 (And.intro n_250 (And.intro n_81 trivial)))

theorem n_252 : UpperZero (tf [T, T, F, E, T, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, E, T, F, F, F] [T, T, F, E, T, T, F, E, F, T, E, F, F] (by decide +kernel) n_209) [] [([T, E, F, T, T, T, F, E, E, T, F, F, F], [T, E, F, T, T, T, F, E, F, T, E, F, F]), ([T, T, F, E, T, E, F, T, E, T, F, F, F], [T, T, F, E, T, E, F, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_236 (And.intro n_251 trivial))

theorem n_253 : UpperZero (tf [T, E, T, F, T, F, E, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, F, E, T, F, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, T, F, E, T, F, T, F, E, F] (by decide +kernel)) [[E, T, T, F, T, F, E, T, F, T, F, E, F], [T, E, T, F, E, F, T, T, F, T, F, E, F], [T, E, T, F, T, F, E, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1486 (And.intro z_1493 (And.intro z_1495 trivial)))
    trivial

theorem n_254 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, T, E, F, F] [T, T, F, F, E, E, T, T, F, T, F, E, F] (by decide +kernel) n_238) [] [([T, T, F, F, E, E, T, T, F, E, T, F, F], [T, T, F, F, E, E, T, T, F, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_67 trivial)

theorem n_255 : UpperZero (tf [T, T, F, E, F, E, T, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, F, T, E, F, F] [T, T, F, F, E, E, T, T, F, T, E, F, F] (by decide +kernel) n_254) [] [([T, E, F, T, F, E, T, T, F, T, E, F, F], [T, F, E, T, F, E, T, T, F, T, E, F, F]), ([T, T, F, E, F, E, T, T, F, E, T, F, F], [T, T, F, F, E, E, T, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_231 (And.intro n_68 trivial))

theorem n_256 : UpperZero (tf [T, T, F, E, E, F, T, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, E, F, T, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, E, F, T, T, F, T, E, F, F] [T, T, F, E, F, E, T, T, F, T, E, F, F] (by decide +kernel) n_255) [] [([T, E, F, T, E, F, T, T, F, T, E, F, F], [T, F, E, T, E, F, T, T, F, T, E, F, F]), ([T, T, F, E, E, F, T, T, F, E, T, F, F], [T, T, F, E, F, E, T, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_234 (And.intro n_79 trivial))

theorem n_257 : UpperZero (tf [T, T, E, F, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, E, T, F, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, T, F, E, T, F, T, E, F, F] (by decide +kernel)) [] [([T, E, T, F, T, F, E, T, F, T, E, F, F], [T, E, T, F, T, F, E, T, F, T, F, E, F]), ([T, T, E, F, E, F, T, T, F, T, E, F, F], [T, T, F, E, E, F, T, T, F, T, E, F, F]), ([T, T, E, F, T, F, E, T, F, E, T, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_253 (And.intro n_256 (And.intro n_81 trivial)))

theorem n_258 : UpperZero (tf [T, T, T, F, F, E, E, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, E, T, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, F, E, E, E, T, T, F, F, F] (by decide +kernel)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_259 : UpperZero (tf [T, T, T, F, E, F, E, T, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, T, E, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, E, F, E, T, E, T, F, F, F] (by decide +kernel)) [] [([T, T, E, F, T, F, E, T, E, T, F, F, F], [T, T, E, F, T, F, E, T, F, T, E, F, F]), ([T, T, T, F, E, F, E, E, T, T, F, F, F], [T, T, T, F, F, E, E, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_257 (And.intro n_258 trivial))

theorem n_260 : UpperZero (tf [T, T, T, F, E, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, E, E, T, F, F, F] [T, T, T, F, F, T, E, E, E, T, F, F, F] (by decide +kernel) n_176) [] [([T, T, E, F, T, T, F, E, E, T, F, F, F], [T, T, F, E, T, T, F, E, E, T, F, F, F]), ([T, T, T, F, E, E, F, T, E, T, F, F, F], [T, T, T, F, E, F, E, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_252 (And.intro n_259 trivial))

theorem n_261 : UpperZero (tf [T, T, T, F, T, E, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, E, F, E, T, F, F, F] [T, T, T, F, T, E, F, E, E, T, F, F, F] (by decide +kernel) n_177) [] [([T, T, T, F, E, T, E, F, E, T, F, F, F], [T, T, T, F, E, T, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_260 trivial)

theorem n_262 : UpperZero (tf [T, T, T, F, T, E, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, E, T, F, E, F, F, F] [T, T, T, F, T, E, F, T, E, E, F, F, F] (by decide +kernel) n_135) [] [([T, T, T, F, E, T, E, T, F, E, F, F, F], [T, T, T, F, E, T, F, T, E, E, F, F, F]), ([T, T, T, F, T, E, E, E, F, T, F, F, F], [T, T, T, F, T, E, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_160 (And.intro n_261 trivial))

theorem n_263 : UpperZero (tf [T, T, T, E, T, F, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, T, F, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, E, T, F, T, E, F, E, F, F, F] [T, T, T, F, T, E, T, E, F, E, F, F, F] (by decide +kernel) n_124) [[T, T, E, T, T, F, T, E, F, E, F, F, F]] [([T, T, T, E, T, F, E, T, F, E, F, F, F], [T, T, T, F, T, E, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_42 trivial)
    (And.intro n_262 trivial)

theorem n_264 : UpperZero (tf [T, T, T, E, T, T, E, F, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, T, T, E, F, F, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, T, T, E, F, F, E, F, F, F] (by decide +kernel)) [[T, T, E, T, T, T, E, F, F, E, F, F, F]] [([T, T, T, E, T, E, T, F, F, E, F, F, F], [T, T, T, E, T, F, T, E, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_43 trivial)
    (And.intro n_263 trivial)

theorem n_265 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1496)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_266 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, F, E, E] [T, T, T, T, F, F, T, F, F, F, E, E, E] (by decide +kernel) n_265) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_267 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, E, F, E] [T, T, T, T, F, F, T, F, F, E, F, E, E] (by decide +kernel) n_266) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_268 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, E, E, F] [T, T, T, T, F, F, T, F, F, E, E, F, E] (by decide +kernel) n_267) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_269 : UpperZero (tf [T, T, T, T, F, F, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, F, E, E, F] [T, T, T, T, F, F, T, F, F, E, E, E, F] (by decide +kernel) n_268) [[T, T, T, T, F, F, E, F, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1499 trivial)
    trivial

theorem n_270 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, F, E, F] [T, T, T, T, F, F, T, F, E, F, E, E, F] (by decide +kernel) n_269) [[T, T, T, T, F, F, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1502 trivial)
    trivial

theorem n_271 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, E, F, F] [T, T, T, T, F, F, T, F, E, E, F, E, F] (by decide +kernel) n_270) [[T, T, T, T, F, F, E, F, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1504 trivial)
    trivial

theorem n_272 : UpperZero (tf [T, T, T, T, F, F, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, F, E, E, F, F] [T, T, T, T, F, F, T, F, E, E, E, F, F] (by decide +kernel) n_271) [[T, T, T, T, F, F, E, T, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1507 trivial)
    trivial

theorem n_273 : UpperZero (tf [T, T, T, T, F, F, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, F, E, F, F] [T, T, T, T, F, F, T, E, F, E, E, F, F] (by decide +kernel) n_272) [[T, T, T, T, F, F, E, T, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1508 trivial)
    trivial

theorem n_274 : UpperZero (tf [T, T, T, T, F, F, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, E, F, F, F] [T, T, T, T, F, F, T, E, E, F, E, F, F] (by decide +kernel) n_273) [[T, T, T, T, F, F, E, T, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1511 trivial)
    trivial

theorem n_275 : UpperZero (tf [T, T, T, T, F, E, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, F, E, E, F, F, F] [T, T, T, T, F, F, T, E, E, E, F, F, F] (by decide +kernel) n_274) [[T, T, T, E, F, T, T, F, E, E, F, F, F], [T, T, T, T, F, E, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1539 (And.intro z_1545 trivial))
    trivial

theorem n_276 : UpperZero (tf [T, T, T, F, E, T, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, E, F, F, F] [T, T, T, F, E, T, T, F, E, F, E, F, F] (by decide +kernel) n_112) [[T, T, E, F, T, T, T, F, E, E, F, F, F], [T, T, T, F, E, T, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1559 (And.intro z_1538 trivial))
    trivial

theorem n_277 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, E, F, E] [T, T, F, E, T, T, T, F, F, F, F, E, E] (by decide +kernel) n_11) [[T, E, F, T, T, T, T, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1561 trivial)
    trivial

theorem n_278 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, E, E, F] [T, T, F, E, T, T, T, F, F, F, E, F, E] (by decide +kernel) n_277) [[T, E, F, T, T, T, T, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1564 trivial)
    trivial

theorem n_279 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, F, E, F] [T, T, F, E, T, T, T, F, F, F, E, E, F] (by decide +kernel) n_278) [[T, E, F, T, T, T, T, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1566 trivial)
    trivial

theorem n_280 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, E, F, F] [T, T, F, E, T, T, T, F, F, E, F, E, F] (by decide +kernel) n_279) [[T, E, F, T, T, T, T, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1568 trivial)
    trivial

theorem n_281 : UpperZero (tf [T, T, F, E, T, T, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, F, E, F, F] [T, T, F, E, T, T, T, F, F, E, E, F, F] (by decide +kernel) n_280) [[T, E, F, T, T, T, T, F, E, F, E, F, F]] [([T, T, F, E, T, T, E, F, T, F, E, F, F], [T, T, F, E, T, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1580 trivial)
    (And.intro n_88 trivial)

theorem n_282 : UpperZero (tf [T, T, F, E, T, T, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, E, F, F, F] [T, T, F, E, T, T, T, F, E, F, E, F, F] (by decide +kernel) n_281) [[T, E, F, T, T, T, T, F, E, E, F, F, F], [T, T, F, E, T, T, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1596 (And.intro z_1537 trivial))
    trivial

theorem n_283 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, E, F, E] [T, F, E, T, T, T, T, F, F, F, F, E, E] (by decide +kernel) n_10) [[E, F, T, T, T, T, T, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1597 trivial)
    trivial

theorem n_284 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, E, E, F] [T, F, E, T, T, T, T, F, F, F, E, F, E] (by decide +kernel) n_283) [[E, F, T, T, T, T, T, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1598 trivial)
    trivial

theorem n_285 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, F, E, F] [T, F, E, T, T, T, T, F, F, F, E, E, F] (by decide +kernel) n_284) [[E, F, T, T, T, T, T, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1599 trivial)
    trivial

theorem n_286 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, E, F, F] [T, F, E, T, T, T, T, F, F, E, F, E, F] (by decide +kernel) n_285) [[E, F, T, T, T, T, T, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1600 trivial)
    trivial

theorem n_287 : UpperZero (tf [T, F, E, T, T, T, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, F, E, F, F] [T, F, E, T, T, T, T, F, F, E, E, F, F] (by decide +kernel) n_286) [[E, F, T, T, T, T, T, F, E, F, E, F, F]] [([T, F, E, T, T, T, E, F, T, F, E, F, F], [T, F, E, T, T, T, F, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1601 trivial)
    (And.intro n_60 trivial)

theorem n_288 : UpperZero (tf [T, F, E, T, T, T, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, E, F, F, F] [T, F, E, T, T, T, T, F, E, F, E, F, F] (by decide +kernel) n_287) [[E, F, T, T, T, T, T, F, E, E, F, F, F], [T, F, E, T, T, T, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1602 (And.intro z_1536 trivial))
    trivial

theorem n_289 : UpperZero (tf [T, F, E, T, T, T, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, E, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, E, F, E, F, F, F] [T, F, E, T, T, T, T, F, E, E, F, F, F] (by decide +kernel) n_288) [[E, F, T, T, T, T, T, E, F, E, F, F, F]] [([T, F, E, T, T, T, E, T, F, E, F, F, F], [T, F, E, T, T, T, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1603 trivial)
    (And.intro n_158 trivial)

theorem n_290 : UpperZero (tf [T, T, F, E, T, T, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, E, F, E, F, F, F] [T, T, F, E, T, T, T, F, E, E, F, F, F] (by decide +kernel) n_282) [] [([T, E, F, T, T, T, T, E, F, E, F, F, F], [T, F, E, T, T, T, T, E, F, E, F, F, F]), ([T, T, F, E, T, T, E, T, F, E, F, F, F], [T, T, F, E, T, T, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_289 (And.intro n_159 trivial))

theorem n_291 : UpperZero (tf [T, T, T, F, E, T, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, E, F, E, F, F, F] [T, T, T, F, E, T, T, F, E, E, F, F, F] (by decide +kernel) n_276) [] [([T, T, E, F, T, T, T, E, F, E, F, F, F], [T, T, F, E, T, T, T, E, F, E, F, F, F]), ([T, T, T, F, E, T, E, T, F, E, F, F, F], [T, T, T, F, E, T, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_290 (And.intro n_160 trivial))

theorem n_292 : UpperZero (tf [T, T, T, T, F, F, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1604)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_293 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, F, E, E] [T, T, T, T, F, F, F, T, F, F, E, E, E] (by decide +kernel) n_292) [[T, T, T, T, F, F, F, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1607 trivial)
    trivial

theorem n_294 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, E, F, E] [T, T, T, T, F, F, F, T, F, E, F, E, E] (by decide +kernel) n_293) [[T, T, T, T, F, F, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1610 trivial)
    trivial

theorem n_295 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, E, E, F] [T, T, T, T, F, F, F, T, F, E, E, F, E] (by decide +kernel) n_294) [[T, T, T, T, F, F, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1612 trivial)
    trivial

theorem n_296 : UpperZero (tf [T, T, T, T, F, F, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, F, E, E, F] [T, T, T, T, F, F, F, T, F, E, E, E, F] (by decide +kernel) n_295) [[T, T, T, T, F, F, F, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1615 trivial)
    trivial

theorem n_297 : UpperZero (tf [T, T, T, T, F, F, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, E, F, E, F] [T, T, T, T, F, F, F, T, E, F, E, E, F] (by decide +kernel) n_296) [[T, T, T, T, F, F, F, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1616 trivial)
    trivial

theorem n_298 : UpperZero (tf [T, T, T, T, F, F, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, E, E, F, F] [T, T, T, T, F, F, F, T, E, E, F, E, F] (by decide +kernel) n_297) [[T, T, T, T, F, F, F, E, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1617 trivial)
    trivial

theorem n_299 : UpperZero (tf [T, T, T, T, F, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, F, E, E, F, F] [T, T, T, T, F, F, F, T, E, E, E, F, F] (by decide +kernel) n_298) [[T, T, T, T, F, F, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1619 trivial)
    trivial

theorem n_300 : UpperZero (tf [T, T, T, T, F, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, E, F, E, F, F] [T, T, T, T, F, F, E, T, F, E, E, F, F] (by decide +kernel) n_299) [[T, T, T, T, F, F, E, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1510 trivial)
    trivial

theorem n_301 : UpperZero (tf [T, T, T, T, F, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, E, E, F, F, F] [T, T, T, T, F, F, E, T, E, F, E, F, F] (by decide +kernel) n_300) [[T, T, T, T, F, F, E, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1620 trivial)
    trivial

theorem n_302 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1623)) [[T, T, T, T, F, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1606 trivial)
    trivial

theorem n_303 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1624)) [] [([T, T, T, T, F, F, F, F, E, T, E, F, E], [T, T, T, T, F, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_302 trivial)

theorem n_304 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, T, E, E, E, F] [T, T, T, T, F, F, F, F, T, E, E, F, E] (by decide +kernel) n_303) [[T, T, T, T, F, F, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1625 trivial)
    trivial

theorem n_305 : UpperZero (tf [T, T, T, T, F, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, F, E, E, F] [T, T, T, T, F, F, F, F, T, E, E, E, F] (by decide +kernel) n_304) [[T, T, T, T, F, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1498 trivial)
    trivial

theorem n_306 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, F, E, F] [T, T, T, T, F, F, F, E, T, F, E, E, F] (by decide +kernel) n_305) [[T, T, T, T, F, F, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1501 trivial)
    trivial

theorem n_307 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, E, F, F] [T, T, T, T, F, F, F, E, T, E, F, E, F] (by decide +kernel) n_306) [[T, T, T, T, F, F, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1503 trivial)
    trivial

theorem n_308 : UpperZero (tf [T, T, T, T, F, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, F, T, E, E, F, F] [T, T, T, T, F, F, F, E, T, E, E, F, F] (by decide +kernel) n_307) [[T, T, T, T, F, F, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1506 trivial)
    trivial

theorem n_309 : UpperZero (tf [T, T, T, T, F, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, F, E, F, F] [T, T, T, T, F, F, E, F, T, E, E, F, F] (by decide +kernel) n_308) [[T, T, T, T, F, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1626 trivial)
    trivial

theorem n_310 : UpperZero (tf [T, T, T, T, F, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, E, F, F, F] [T, T, T, T, F, F, E, E, T, F, E, F, F] (by decide +kernel) n_309) [[T, T, T, T, F, F, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1627 trivial)
    trivial

theorem n_311 : UpperZero (tf [T, T, T, T, F, E, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, F, T, E, E, F, F, F] [T, T, T, T, F, F, E, T, E, E, F, F, F] (by decide +kernel) n_301) [] [([T, T, T, E, F, T, F, T, E, E, F, F, F], [T, T, T, F, E, T, F, T, E, E, F, F, F]), ([T, T, T, T, F, E, F, E, T, E, F, F, F], [T, T, T, T, F, F, E, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_160 (And.intro n_310 trivial))

theorem n_312 : UpperZero (tf [T, T, T, T, F, E, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, E, F, E, F, F, F] [T, T, T, T, F, E, T, F, E, E, F, F, F] (by decide +kernel) n_275) [] [([T, T, T, E, F, T, T, E, F, E, F, F, F], [T, T, T, F, E, T, T, E, F, E, F, F, F]), ([T, T, T, T, F, E, E, T, F, E, F, F, F], [T, T, T, T, F, E, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_291 (And.intro n_311 trivial))

theorem n_313 : UpperZero (tf [T, T, T, E, F, T, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, T, F, T, E, E, F, F, F] [T, T, T, F, E, T, F, T, E, E, F, F, F] (by decide +kernel) n_160) [[T, T, E, T, F, T, F, T, E, E, F, F, F], [T, T, T, E, F, T, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1647 (And.intro z_1650 trivial))
    trivial

theorem n_314 : UpperZero (tf [T, T, T, E, F, T, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, T, T, E, F, E, F, F, F] [T, T, T, F, E, T, T, E, F, E, F, F, F] (by decide +kernel) n_291) [[T, T, E, T, F, T, T, E, F, E, F, F, F]] [([T, T, T, E, F, T, E, T, F, E, F, F, F], [T, T, T, E, F, T, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1648 trivial)
    (And.intro n_313 trivial)

theorem n_315 : UpperZero (tf [T, T, T, T, F, E, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, E, T, F, E, F, F, F] [T, T, T, T, F, E, F, T, E, E, F, F, F] (by decide +kernel) n_311) [[T, T, T, T, F, E, E, E, F, T, F, F, F]] [([T, T, T, E, F, T, E, T, F, E, F, F, F], [T, T, T, E, F, T, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1655 trivial)
    (And.intro n_313 trivial)

theorem n_316 : UpperZero (tf [T, T, T, T, F, E, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, E, E, F, F, F, F] [T, T, T, T, F, E, T, E, F, E, F, F, F] (by decide +kernel) n_312) [] [([T, T, T, E, F, T, T, E, E, F, F, F, F], [T, T, T, E, F, T, T, E, F, E, F, F, F]), ([T, T, T, T, F, E, E, T, E, F, F, F, F], [T, T, T, T, F, E, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_314 (And.intro n_315 trivial))

theorem n_317 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, F, F, E, T, E, F, E] [T, T, T, T, F, F, F, F, E, T, F, E, E] (by decide +kernel) n_302) [[T, T, T, T, F, F, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1609 trivial)
    trivial

theorem n_318 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, E, T, E, E, F] [T, T, T, T, F, F, F, F, E, T, E, F, E] (by decide +kernel) n_317) [[T, T, T, T, F, F, F, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1611 trivial)
    trivial

theorem n_319 : UpperZero (tf [T, T, T, T, F, F, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, F, T, E, E, F] [T, T, T, T, F, F, F, F, E, T, E, E, F] (by decide +kernel) n_318) [[T, T, T, T, F, F, F, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1614 trivial)
    trivial

theorem n_320 : UpperZero (tf [T, T, T, T, F, F, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, E, T, F, E, F] [T, T, T, T, F, F, F, E, F, T, E, E, F] (by decide +kernel) n_319) [[T, T, T, T, F, F, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1656 trivial)
    trivial

theorem n_321 : UpperZero (tf [T, T, T, T, F, F, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, E, T, E, F, F] [T, T, T, T, F, F, F, E, E, T, F, E, F] (by decide +kernel) n_320) [[T, T, T, T, F, F, F, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1505 trivial)
    trivial

theorem n_322 : UpperZero (tf [T, T, T, T, F, F, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, F, E, T, E, F, F] [T, T, T, T, F, F, F, E, E, T, E, F, F] (by decide +kernel) n_321) [[T, T, T, T, F, F, E, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1618 trivial)
    trivial

theorem n_323 : UpperZero (tf [T, T, T, T, F, F, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, F, T, E, F, F] [T, T, T, T, F, F, E, F, E, T, E, F, F] (by decide +kernel) n_322) [[T, T, T, T, F, F, E, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1509 trivial)
    trivial

theorem n_324 : UpperZero (tf [T, T, T, T, F, F, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, E, T, F, F, F] [T, T, T, T, F, F, E, E, F, T, E, F, F] (by decide +kernel) n_323) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_325 : UpperZero (tf [T, T, T, T, F, E, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, F, E, E, T, F, F, F] [T, T, T, T, F, F, E, E, E, T, F, F, F] (by decide +kernel) n_324) [] [([T, T, T, E, F, T, F, E, E, T, F, F, F], [T, T, T, F, E, T, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_260 trivial)

theorem n_326 : UpperZero (tf [T, T, T, T, F, E, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, E, F, E, T, F, F, F] [T, T, T, T, F, E, F, E, E, T, F, F, F] (by decide +kernel) n_325) [[T, T, T, E, F, T, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1654 trivial)
    trivial

theorem n_327 : UpperZero (tf [T, F, T, E, T, F, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, T, E, T, F, T, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_185)) [[T, F, E, T, T, F, T, F, E, T, F, E, F], [T, F, T, E, T, F, E, F, T, T, F, E, F], [T, F, T, E, T, F, T, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_555 (And.intro z_1713 (And.intro z_1714 trivial)))
    trivial

theorem n_328 : UpperZero (tf [T, F, T, E, T, F, T, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, T, E, T, F, T, E, F, T, F, E, F] (lfZero_of_reply [T, F, T, E, T, F, T, E, F, T, F, E, F] [T, F, T, E, T, F, T, F, E, T, F, E, F] (by decide +kernel) n_327) [[T, F, E, T, T, F, T, E, F, T, F, E, F], [T, F, T, E, T, F, E, T, F, T, F, E, F], [T, F, T, E, T, F, T, E, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1718 (And.intro z_1066 (And.intro z_1719 trivial)))
    trivial

theorem n_329 : UpperZero (tf [T, F, T, F, E, T, F, T, E, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, E, T, F, T, E, E, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1012)) [[T, F, E, F, T, T, F, T, E, E, F, T, F], [T, F, T, F, E, T, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1726 (And.intro z_1710 trivial))
    trivial

theorem n_330 : UpperZero (tf [T, F, T, F, F, E, E, T, F, T, F, T, E]) :=
  upperZero_of_pairs [T, F, T, F, F, E, E, T, F, T, F, T, E] ((lfZero_tf_iff _).2 (Or.inl z_1704)) [[T, F, T, F, F, E, E, T, F, T, F, E, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1733 trivial)
    trivial

theorem n_331 : UpperZero (tf [T, F, T, F, F, E, T, F, E, E, T, T, F]) :=
  upperZero_of_pairs [T, F, T, F, F, E, T, F, E, E, T, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1707)) [[T, F, T, F, F, E, E, F, T, E, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_170 trivial)
    trivial

theorem n_332 : UpperZero (tf [T, F, T, F, F, E, T, E, F, T, E, T, F]) :=
  upperZero_of_pairs [T, F, T, F, F, E, T, E, F, T, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1708)) [] [([T, F, T, F, F, E, E, T, F, T, E, T, F], [T, F, T, F, F, E, E, T, F, T, F, T, E]), ([T, F, T, F, F, E, T, E, F, E, T, T, F], [T, F, T, F, F, E, T, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_330 (And.intro n_331 trivial))

theorem n_333 : UpperZero (tf [T, F, T, F, T, F, F, E, E, E, T, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, F, F, E, E, E, T, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1734)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_334 : UpperZero (tf [T, F, T, F, T, F, E, F, E, E, T, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, F, E, F, E, E, T, T, F] (lfZero_of_reply [T, F, T, F, T, F, E, F, E, E, T, T, F] [T, F, T, F, T, F, F, E, E, E, T, T, F] (by decide +kernel) n_333) [] [([T, F, T, F, E, F, T, F, E, E, T, T, F], [T, F, T, F, F, E, T, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_331 trivial)

theorem n_335 : UpperZero (tf [T, F, T, F, T, F, E, E, F, T, E, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, F, E, E, F, T, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1728)) [] [([T, F, T, F, E, F, T, E, F, T, E, T, F], [T, F, T, F, F, E, T, E, F, T, E, T, F]), ([T, F, T, F, T, F, E, E, F, E, T, T, F], [T, F, T, F, T, F, E, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_332 (And.intro n_334 trivial))

theorem n_336 : UpperZero (tf [T, F, T, F, F, E, E, T, F, T, E, T, F]) :=
  upperZero_of_pairs [T, F, T, F, F, E, E, T, F, T, E, T, F] (lfZero_of_reply [T, F, T, F, F, E, E, T, F, T, E, T, F] [T, F, T, F, F, E, E, T, F, T, F, T, E] (by decide +kernel) n_330) [[T, F, T, F, F, E, E, T, F, E, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1736 trivial)
    trivial

theorem n_337 : UpperZero (tf [T, F, T, F, F, E, T, E, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, F, E, T, E, E, T, F, T, F] (lfZero_of_reply [T, F, T, F, F, E, T, E, E, T, F, T, F] [T, F, T, F, F, E, T, E, F, T, E, T, F] (by decide +kernel) n_332) [] [([T, F, T, F, F, E, E, T, E, T, F, T, F], [T, F, T, F, F, E, E, T, F, T, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_336 trivial)

theorem n_338 : UpperZero (tf [T, F, T, F, T, F, E, E, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, F, E, E, E, T, F, T, F] (lfZero_of_reply [T, F, T, F, T, F, E, E, E, T, F, T, F] [T, F, T, F, T, F, E, E, F, T, E, T, F] (by decide +kernel) n_335) [] [([T, F, T, F, E, F, T, E, E, T, F, T, F], [T, F, T, F, F, E, T, E, E, T, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_337 trivial)

theorem n_339 : UpperZero (tf [T, F, T, F, T, E, F, E, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, F, E, E, T, F, T, F] (lfZero_of_reply [T, F, T, F, T, E, F, E, E, T, F, T, F] [T, F, T, F, T, F, E, E, E, T, F, T, F] (by decide +kernel) n_338) [[T, F, T, F, E, T, F, E, E, T, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1063 trivial)
    trivial

theorem n_340 : UpperZero (tf [T, F, T, F, F, T, E, E, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, F, T, E, E, E, T, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1709)) [] [([T, F, T, F, F, E, T, E, E, T, F, T, F], [T, F, T, F, F, E, T, E, F, T, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_332 trivial)

theorem n_341 : UpperZero (tf [T, F, T, F, E, T, F, E, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, E, T, F, E, E, T, F, T, F] (lfZero_of_reply [T, F, T, F, E, T, F, E, E, T, F, T, F] [T, F, T, F, F, T, E, E, E, T, F, T, F] (by decide +kernel) n_340) [[T, F, E, F, T, T, F, E, E, T, F, T, F], [T, F, T, F, E, E, F, T, E, T, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1744 (And.intro z_1721 trivial))
    trivial

theorem n_342 : UpperZero (tf [T, F, T, F, T, E, E, F, E, T, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, E, F, E, T, F, T, F] (lfZero_of_reply [T, F, T, F, T, E, E, F, E, T, F, T, F] [T, F, T, F, T, E, F, E, E, T, F, T, F] (by decide +kernel) n_339) [] [([T, F, T, F, E, T, E, F, E, T, F, T, F], [T, F, T, F, E, T, F, E, E, T, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_341 trivial)

theorem n_343 : UpperZero (tf [T, F, T, F, T, E, E, T, F, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, E, T, F, E, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1065)) [] [([T, F, T, F, E, T, E, T, F, E, F, T, F], [T, F, T, F, E, T, F, T, E, E, F, T, F]), ([T, F, T, F, T, E, E, E, F, T, F, T, F], [T, F, T, F, T, E, E, F, E, T, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_329 (And.intro n_342 trivial))

theorem n_344 : UpperZero (tf [T, F, T, E, T, F, E, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, T, E, T, F, E, T, F, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1066)) [[T, F, T, E, E, F, T, T, F, T, F, E, F]] [([T, F, E, T, T, F, E, T, F, T, F, E, F], [T, F, E, T, T, F, F, T, E, T, F, E, F]), ([T, F, T, E, T, F, E, T, F, E, F, T, F], [T, F, T, F, T, E, E, T, F, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1724 trivial)
    (And.intro n_213 (And.intro n_343 trivial))

theorem n_345 : UpperZero (tf [T, F, T, F, T, E, T, F, F, E, E, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, T, F, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1749)) [[T, F, T, F, E, T, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1751 trivial)
    trivial

theorem n_346 : UpperZero (tf [T, F, T, F, T, E, T, F, E, F, E, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, T, F, E, F, E, T, F] (lfZero_of_reply [T, F, T, F, T, E, T, F, E, F, E, T, F] [T, F, T, F, T, E, T, F, F, E, E, T, F] (by decide +kernel) n_345) [[T, F, T, F, E, T, T, F, E, F, E, T, F], [T, F, T, F, T, E, E, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_183 (And.intro z_180 trivial))
    trivial

theorem n_347 : UpperZero (tf [T, F, T, F, T, E, T, F, E, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, T, F, E, E, F, T, F] (lfZero_of_reply [T, F, T, F, T, E, T, F, E, E, F, T, F] [T, F, T, F, T, E, T, F, E, F, E, T, F] (by decide +kernel) n_346) [[T, F, T, F, E, T, T, F, E, E, F, T, F], [T, F, T, F, T, E, E, F, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1754 (And.intro z_1712 trivial))
    trivial

theorem n_348 : UpperZero (tf [T, F, T, F, T, E, T, E, F, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, F, T, E, T, E, F, E, F, T, F] (lfZero_of_reply [T, F, T, F, T, E, T, E, F, E, F, T, F] [T, F, T, F, T, E, T, F, E, E, F, T, F] (by decide +kernel) n_347) [[T, F, T, F, E, T, T, E, F, E, F, T, F], [T, F, T, F, T, E, E, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1756 (And.intro z_1065 trivial))
    trivial

theorem n_349 : UpperZero (tf [T, F, T, E, T, F, T, E, F, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, E, T, F, T, E, F, E, F, T, F] (lfZero_of_reply [T, F, T, E, T, F, T, E, F, E, F, T, F] [T, F, T, F, T, E, T, E, F, E, F, T, F] (by decide +kernel) n_348) [[T, F, E, T, T, F, T, E, F, E, F, T, F]] [([T, F, T, E, T, F, E, T, F, E, F, T, F], [T, F, T, F, T, E, E, T, F, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1758 trivial)
    (And.intro n_343 trivial)

theorem n_350 : UpperZero (tf [T, E, T, F, T, F, T, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, F, T, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, F, T, E, F, T, F, E, F] [T, F, T, E, T, F, T, E, F, T, F, E, F] (by decide +kernel) n_328) [[E, T, T, F, T, F, T, E, F, T, F, E, F]] [([T, E, T, F, T, F, E, T, F, T, F, E, F], [T, F, T, E, T, F, E, T, F, T, F, E, F]), ([T, E, T, F, T, F, T, E, F, E, F, T, F], [T, F, T, E, T, F, T, E, F, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1663 trivial)
    (And.intro n_344 (And.intro n_349 trivial))

theorem n_351 : UpperZero (tf [T, F, T, E, T, T, E, F, F, E, F, T, F]) :=
  upperZero_of_pairs [T, F, T, E, T, T, E, F, F, E, F, T, F] (lfZero_of_mirror_dec [T, F, T, E, T, T, E, F, F, E, F, T, F] (by decide +kernel)) [[T, F, E, T, T, T, E, F, F, E, F, T, F]] [([T, F, T, E, T, E, T, F, F, E, F, T, F], [T, F, T, E, T, F, T, E, F, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1760 trivial)
    (And.intro n_349 trivial)

theorem n_352 : UpperZero (tf [T, E, T, F, T, T, E, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, T, E, F, F, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, T, T, E, F, F, T, F, E, F] (by decide +kernel)) [[E, T, T, F, T, T, E, F, F, T, F, E, F]] [([T, E, T, F, T, E, T, F, F, T, F, E, F], [T, E, T, F, T, F, T, E, F, T, F, E, F]), ([T, E, T, F, T, T, E, F, F, E, F, T, F], [T, F, T, E, T, T, E, F, F, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1670 trivial)
    (And.intro n_350 (And.intro n_351 trivial))

theorem n_353 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1761)) [] [([T, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_188 trivial)

theorem n_354 : UpperZero (tf [T, T, F, F, T, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1762)) [] [([T, T, F, F, T, F, E, T, E, T, F, E, F], [T, T, F, F, T, F, E, T, F, T, E, E, F]), ([T, T, F, F, T, F, T, E, E, E, F, T, F], [T, T, F, F, T, F, T, E, E, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_183 (And.intro n_353 trivial))

theorem n_355 : UpperZero (tf [T, T, F, F, T, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, E, T, E, F, F] [T, T, F, F, T, F, T, E, E, T, F, E, F] (by decide +kernel) n_354) [[T, T, F, F, T, F, T, E, E, E, T, F, F]] [([T, T, F, F, T, F, E, T, E, T, E, F, F], [T, T, F, F, T, F, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_593 trivial)
    (And.intro n_184 trivial)

theorem n_356 : UpperZero (tf [T, T, F, F, T, F, E, E, T, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, F, E, E, T, T, E, F, F] [T, T, F, F, T, F, E, E, T, T, F, E, F] (by decide +kernel) n_185) [[T, T, F, F, E, F, T, E, T, T, E, F, F]] [([T, T, F, F, T, F, E, E, T, E, T, F, F], [T, T, F, F, T, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1768 trivial)
    (And.intro n_202 trivial)

theorem n_357 : UpperZero (tf [T, T, F, F, T, E, F, E, T, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, E, T, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, F, E, T, T, E, F, F] [T, T, F, F, T, F, E, E, T, T, E, F, F] (by decide +kernel) n_356) [] [([T, T, F, F, E, T, F, E, T, T, E, F, F], [T, T, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, F, F, T, E, F, E, T, E, T, F, F], [T, T, F, F, T, E, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_196 (And.intro n_205 trivial))

theorem n_358 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1770)) [[T, T, F, F, T, F, T, E, E, F, E, F, T]] [([T, T, F, F, T, F, E, T, E, F, T, F, E], [T, T, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1771 trivial)
    (And.intro n_182 trivial)

theorem n_359 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, E, F, T, E, F] [T, T, F, F, T, F, T, E, E, F, T, F, E] (by decide +kernel) n_358) [[T, T, F, F, T, F, T, E, E, F, E, T, F]] [([T, T, F, F, T, F, E, T, E, F, T, E, F], [T, T, F, F, T, F, E, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1761 trivial)
    (And.intro n_186 trivial)

theorem n_360 : UpperZero (tf [T, T, F, F, T, F, T, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, E, E, T, F, F] [T, T, F, F, T, F, T, E, E, F, T, E, F] (by decide +kernel) n_359) [] [([T, T, F, F, T, F, E, T, E, E, T, F, F], [T, T, F, F, T, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_189 trivial)

theorem n_361 : UpperZero (tf [T, T, F, F, T, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, E, T, E, F, F] [T, T, F, F, T, F, T, E, E, T, E, F, F] (by decide +kernel) n_355) [[T, T, F, F, E, T, T, F, E, T, E, F, F]] [([T, T, F, F, T, E, E, F, T, T, E, F, F], [T, T, F, F, T, E, F, E, T, T, E, F, F]), ([T, T, F, F, T, E, T, F, E, E, T, F, F], [T, T, F, F, T, F, T, E, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1767 trivial)
    (And.intro n_357 (And.intro n_360 trivial))

theorem n_362 : UpperZero (tf [T, T, F, F, T, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, E, F, T, E, F, F] [T, T, F, F, T, E, T, F, E, T, E, F, F] (by decide +kernel) n_361) [[T, T, F, F, E, T, T, E, F, T, E, F, F], [T, T, F, F, T, E, T, E, F, E, T, F, F]] [([T, T, F, F, T, E, E, T, F, T, E, F, F], [T, T, F, F, T, E, F, T, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_738 (And.intro z_772 trivial))
    (And.intro n_191 trivial)

theorem n_363 : UpperZero (tf [T, T, F, F, T, E, E, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, F, T, F, T, E, F] [T, T, F, F, T, E, F, E, T, F, T, E, F] (by decide +kernel) n_205) [[T, T, F, F, T, E, E, F, T, F, E, T, F]] [([T, T, F, F, E, T, E, F, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1802 trivial)
    (And.intro n_239 trivial)

theorem n_364 : UpperZero (tf [T, T, F, F, T, E, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, E, E, T, F, F] [T, T, F, F, T, F, T, E, E, E, T, F, F] (by decide +kernel) n_360) [[T, T, F, F, E, T, T, F, E, E, T, F, F]] [([T, T, F, F, T, E, E, F, T, E, T, F, F], [T, T, F, F, T, E, E, F, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_737 trivial)
    (And.intro n_363 trivial)

theorem n_365 : UpperZero (tf [T, T, F, F, E, T, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1804)) [[T, T, F, F, E, T, T, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1805 trivial)
    trivial

theorem n_366 : UpperZero (tf [T, T, F, F, E, T, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, E, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, F, E, T, E, F] [T, T, F, F, E, T, T, F, F, E, T, F, E] (by decide +kernel) n_365) [[T, T, F, F, E, T, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1765 trivial)
    trivial

theorem n_367 : UpperZero (tf [T, T, F, F, E, T, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, F, T, E, F] [T, T, F, F, E, T, T, F, F, E, T, E, F] (by decide +kernel) n_366) [[T, T, F, F, E, T, T, F, E, F, E, T, F]] [([T, T, F, F, E, T, E, F, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_564 trivial)
    (And.intro n_239 trivial)

theorem n_368 : UpperZero (tf [T, T, F, F, E, T, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, E, T, F, F] [T, T, F, F, E, T, T, F, E, F, T, E, F] (by decide +kernel) n_367) [[T, T, F, F, E, T, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1807 trivial)
    trivial

theorem n_369 : UpperZero (tf [T, T, F, F, T, E, T, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, E, F, E, T, F, F] [T, T, F, F, T, E, T, F, E, E, T, F, F] (by decide +kernel) n_364) [] [([T, T, F, F, E, T, T, E, F, E, T, F, F], [T, T, F, F, E, T, T, F, E, E, T, F, F]), ([T, T, F, F, T, E, E, T, F, E, T, F, F], [T, T, F, F, T, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_368 (And.intro n_206 trivial))

theorem n_370 : UpperZero (tf [T, T, F, E, T, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, E, F, T, E, F, F] [T, T, F, F, T, E, T, E, F, T, E, F, F] (by decide +kernel) n_362) [[T, E, F, T, T, F, T, E, F, T, E, F, F]] [([T, T, F, E, T, F, E, T, F, T, E, F, F], [T, T, F, F, T, E, E, T, F, T, E, F, F]), ([T, T, F, E, T, F, T, E, F, E, T, F, F], [T, T, F, F, T, E, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1800 trivial)
    (And.intro n_207 (And.intro n_369 trivial))

theorem n_371 : UpperZero (tf [T, T, F, E, T, F, T, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, E, F, E, T, F, F] [T, T, F, F, T, E, T, E, F, E, T, F, F] (by decide +kernel) n_369) [[T, E, F, T, T, F, T, E, F, E, T, F, F], [T, T, F, E, T, F, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1810 (And.intro z_724 trivial))
    trivial

theorem n_372 : UpperZero (tf [T, T, E, F, T, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, E, F, T, F, T, E, F, T, E, F, F] [T, T, F, E, T, F, T, E, F, T, E, F, F] (by decide +kernel) n_370) [] [([T, E, T, F, T, F, T, E, F, T, E, F, F], [T, E, T, F, T, F, T, E, F, T, F, E, F]), ([T, T, E, F, T, F, E, T, F, T, E, F, F], [T, T, F, E, T, F, E, T, F, T, E, F, F]), ([T, T, E, F, T, F, T, E, F, E, T, F, F], [T, T, F, E, T, F, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_350 (And.intro n_208 (And.intro n_371 trivial)))

theorem n_373 : UpperZero (tf [T, T, F, E, T, T, E, F, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, E, F, F, E, T, F, F] (lfZero_of_mirror_dec [T, T, F, E, T, T, E, F, F, E, T, F, F] (by decide +kernel)) [[T, E, F, T, T, T, E, F, F, E, T, F, F]] [([T, T, F, E, T, E, T, F, F, E, T, F, F], [T, T, F, E, T, F, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1811 trivial)
    (And.intro n_371 trivial)

theorem n_374 : UpperZero (tf [T, T, E, F, T, T, E, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, T, E, F, F, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, T, T, E, F, F, T, E, F, F] (by decide +kernel)) [] [([T, E, T, F, T, T, E, F, F, T, E, F, F], [T, E, T, F, T, T, E, F, F, T, F, E, F]), ([T, T, E, F, T, E, T, F, F, T, E, F, F], [T, T, E, F, T, F, T, E, F, T, E, F, F]), ([T, T, E, F, T, T, E, F, F, E, T, F, F], [T, T, F, E, T, T, E, F, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_352 (And.intro n_372 (And.intro n_373 trivial)))

theorem n_375 : UpperZero (tf [T, T, T, F, F, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_74)) [[T, T, T, F, F, F, E, T, E, T, F, E, F], [T, T, T, F, F, F, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_82 (And.intro z_1812 trivial))
    trivial

theorem n_376 : UpperZero (tf [T, T, T, F, F, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, E, T, E, F, F] [T, T, T, F, F, F, T, E, E, T, F, E, F] (by decide +kernel) n_375) [[T, T, T, F, F, F, E, T, E, T, E, F, F], [T, T, T, F, F, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_210 (And.intro z_94 trivial))
    trivial

theorem n_377 : UpperZero (tf [T, T, T, F, F, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, E, T, E, F, F] [T, T, T, F, F, F, T, E, E, T, E, F, F] (by decide +kernel) n_376) [[T, T, T, F, F, E, E, F, T, T, E, F, F], [T, T, T, F, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1006 (And.intro z_536 trivial))
    trivial

theorem n_378 : UpperZero (tf [T, T, T, F, F, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, F, T, E, F, F] [T, T, T, F, F, E, T, F, E, T, E, F, F] (by decide +kernel) n_377) [[T, T, T, F, F, E, E, T, F, T, E, F, F], [T, T, T, F, F, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_743 (And.intro z_104 trivial))
    trivial

theorem n_379 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_69)) [] [([T, T, T, F, F, F, E, T, F, E, T, E, F], [T, T, T, F, F, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_92 trivial)

theorem n_380 : UpperZero (tf [T, T, T, F, F, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, T, F, E, F] [T, T, T, F, F, F, E, T, F, T, E, E, F] (by decide +kernel) n_379) [[T, T, T, F, F, F, E, E, T, T, F, E, F], [T, T, T, F, F, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_209 (And.intro z_1176 trivial))
    trivial

theorem n_381 : UpperZero (tf [T, T, T, F, F, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, T, E, F, F] [T, T, T, F, F, F, E, T, E, T, F, E, F] (by decide +kernel) n_380) [[T, T, T, F, F, F, E, E, T, T, E, F, F]] [([T, T, T, F, F, F, E, T, E, E, T, F, F], [T, T, T, F, F, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_748 trivial)
    (And.intro n_94 trivial)

theorem n_382 : UpperZero (tf [T, T, T, F, F, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, F, T, E, T, E, F, F] [T, T, T, F, F, F, E, T, E, T, E, F, F] (by decide +kernel) n_381) [[T, T, T, F, F, E, F, E, T, T, E, F, F]] [([T, T, T, F, F, E, F, T, E, E, T, F, F], [T, T, T, F, F, F, E, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_90 trivial)
    (And.intro n_98 trivial)

theorem n_383 : UpperZero (tf [T, T, T, F, F, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, F, T, E, F, F] [T, T, T, F, F, E, F, T, E, T, E, F, F] (by decide +kernel) n_382) [] [([T, T, T, F, F, E, E, T, F, E, T, F, F], [T, T, T, F, F, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_99 trivial)

theorem n_384 : UpperZero (tf [T, T, T, F, F, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, E, T, F, F, F] [T, T, T, F, F, E, T, E, F, T, E, F, F] (by decide +kernel) n_378) [] [([T, T, T, F, F, E, E, T, E, T, F, F, F], [T, T, T, F, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_383 trivial)

theorem n_385 : UpperZero (tf [T, T, T, F, F, E, E, T, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, E, T, F, F, F] [T, T, T, F, F, E, E, T, F, T, E, F, F] (by decide +kernel) n_383) [[T, T, T, F, F, E, E, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1813 trivial)
    trivial

theorem n_386 : UpperZero (tf [T, T, T, F, E, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, F, T, E, E, T, F, F, F] [T, T, T, F, F, E, T, E, E, T, F, F, F] (by decide +kernel) n_384) [] [([T, T, E, F, T, F, T, E, E, T, F, F, F], [T, T, E, F, T, F, T, E, F, T, E, F, F]), ([T, T, T, F, E, F, E, T, E, T, F, F, F], [T, T, T, F, F, E, E, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_372 (And.intro n_385 trivial))

theorem n_387 : UpperZero (tf [T, T, T, F, E, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, E, F, E, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, E, T, E, F, E, T, F, F, F] (by decide +kernel)) [] [([T, T, E, F, T, T, E, F, E, T, F, F, F], [T, T, E, F, T, T, E, F, F, T, E, F, F]), ([T, T, T, F, E, E, T, F, E, T, F, F, F], [T, T, T, F, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_374 (And.intro n_386 trivial))

theorem n_388 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1816)) [[T, T, F, T, F, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1818 trivial)
    trivial

theorem n_389 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, T, E, F, E] [T, T, F, T, F, T, F, F, E, T, F, E, E] (by decide +kernel) n_388) [[T, T, F, T, F, T, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1820 trivial)
    trivial

theorem n_390 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, T, E, E, F] [T, T, F, T, F, T, F, F, E, T, E, F, E] (by decide +kernel) n_389) [[T, T, F, T, F, T, F, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1821 trivial)
    trivial

theorem n_391 : UpperZero (tf [T, T, F, T, F, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, F, T, E, E, F] [T, T, F, T, F, T, F, F, E, T, E, E, F] (by decide +kernel) n_390) [[T, T, F, T, F, E, F, T, F, T, E, E, F], [T, T, F, T, F, T, F, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1829 (And.intro z_1831 trivial))
    trivial

theorem n_392 : UpperZero (tf [T, T, F, T, F, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, T, F, E, F] [T, T, F, T, F, T, F, E, F, T, E, E, F] (by decide +kernel) n_391) [[T, T, F, T, F, E, F, T, E, T, F, E, F], [T, T, F, T, F, T, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1838 (And.intro z_1839 trivial))
    trivial

theorem n_393 : UpperZero (tf [T, T, F, T, F, T, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, T, E, F, F] [T, T, F, T, F, T, F, E, E, T, F, E, F] (by decide +kernel) n_392) [[T, T, F, T, F, E, F, T, E, T, E, F, F], [T, T, F, T, F, T, F, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1528 (And.intro z_1840 trivial))
    trivial

theorem n_394 : UpperZero (tf [T, T, F, T, F, T, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, F, E, T, E, F, F] [T, T, F, T, F, T, F, E, E, T, E, F, F] (by decide +kernel) n_393) [[T, T, F, T, F, E, T, F, E, T, E, F, F], [T, T, F, T, F, T, E, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1883 (And.intro z_1884 trivial))
    trivial

theorem n_395 : UpperZero (tf [T, T, F, T, F, T, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, E, F, T, E, F, F] [T, T, F, T, F, T, E, F, E, T, E, F, F] (by decide +kernel) n_394) [[T, T, F, T, F, E, T, E, F, T, E, F, F], [T, T, F, T, F, T, E, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1531 (And.intro z_1540 trivial))
    trivial

theorem n_396 : UpperZero (tf [T, T, F, T, F, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1892)) [[T, T, F, T, F, F, E, T, E, T, F, E, F], [T, T, F, T, F, F, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1895 (And.intro z_1896 trivial))
    trivial

theorem n_397 : UpperZero (tf [T, T, F, T, F, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, T, E, F, F] [T, T, F, T, F, F, T, E, E, T, F, E, F] (by decide +kernel) n_396) [[T, T, F, T, F, F, E, T, E, T, E, F, F], [T, T, F, T, F, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1897 (And.intro z_1882 trivial))
    trivial

theorem n_398 : UpperZero (tf [T, T, F, F, E, T, T, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1898)) [] [([T, T, F, F, E, T, T, F, F, E, T, E, F], [T, T, F, F, E, T, T, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_365 trivial)

theorem n_399 : UpperZero (tf [T, T, F, F, E, T, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, T, F, E, F] [T, T, F, F, E, T, T, F, F, T, E, E, F] (by decide +kernel) n_398) [[T, T, F, F, E, T, T, F, E, E, F, T, F]] [([T, T, F, F, E, T, E, F, T, T, F, E, F], [T, T, F, F, E, T, F, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1899 trivial)
    (And.intro n_196 trivial)

theorem n_400 : UpperZero (tf [T, T, F, F, E, T, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, T, E, F, F] [T, T, F, F, E, T, T, F, E, T, F, E, F] (by decide +kernel) n_399) [[T, T, F, F, E, T, E, F, T, T, E, F, F]] [([T, T, F, F, E, T, T, F, E, E, T, F, F], [T, T, F, F, E, T, T, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1900 trivial)
    (And.intro n_367 trivial)

theorem n_401 : UpperZero (tf [T, T, F, T, F, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, E, T, E, F, F] [T, T, F, T, F, F, T, E, E, T, E, F, F] (by decide +kernel) n_397) [[T, T, F, T, F, E, E, F, T, T, E, F, F], [T, T, F, T, F, E, T, F, E, E, T, F, F]] [([T, T, F, E, F, T, T, F, E, T, E, F, F], [T, T, F, F, E, T, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1901 (And.intro z_1530 trivial))
    (And.intro n_400 trivial)

theorem n_402 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1890)) [[T, T, F, T, F, F, E, T, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1828 trivial)
    trivial

theorem n_403 : UpperZero (tf [T, T, F, T, F, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, T, F, E, F] [T, T, F, T, F, F, E, T, F, T, E, E, F] (by decide +kernel) n_402) [[T, T, F, T, F, F, E, E, T, T, F, E, F], [T, T, F, T, F, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1836 (And.intro z_1837 trivial))
    trivial

theorem n_404 : UpperZero (tf [T, T, F, T, F, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, T, E, F, F] [T, T, F, T, F, F, E, T, E, T, F, E, F] (by decide +kernel) n_403) [[T, T, F, T, F, F, E, E, T, T, E, F, F], [T, T, F, T, F, F, E, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1526 (And.intro z_1527 trivial))
    trivial

theorem n_405 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1889)) [[T, T, F, T, F, F, E, E, F, T, T, F, E], [T, T, F, T, F, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1912 (And.intro z_1913 trivial))
    trivial

theorem n_406 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, E, T, E, F] [T, T, F, T, F, F, E, T, F, E, T, F, E] (by decide +kernel) n_405) [[T, T, F, T, F, F, E, E, F, T, T, E, F], [T, T, F, T, F, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1914 (And.intro z_1880 trivial))
    trivial

theorem n_407 : UpperZero (tf [T, T, F, T, F, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, F, T, E, F] [T, T, F, T, F, F, E, T, F, E, T, E, F] (by decide +kernel) n_406) [[T, T, F, T, F, F, E, E, T, F, T, E, F], [T, T, F, T, F, F, E, T, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1525 (And.intro z_1894 trivial))
    trivial

theorem n_408 : UpperZero (tf [T, T, F, T, F, F, E, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1917)) [[T, T, F, T, F, F, E, F, E, T, T, F, E], [T, T, F, T, F, F, E, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1885 (And.intro z_1876 trivial))
    trivial

theorem n_409 : UpperZero (tf [T, T, F, T, F, F, E, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, F, T, E, T, E, F] [T, T, F, T, F, F, E, F, T, E, T, F, E] (by decide +kernel) n_408) [[T, T, F, T, F, F, E, F, E, T, T, E, F], [T, T, F, T, F, F, E, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1822 (And.intro z_1524 trivial))
    trivial

theorem n_410 : UpperZero (tf [T, T, F, T, F, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, F, T, E, F] [T, T, F, T, F, F, E, F, T, E, T, E, F] (by decide +kernel) n_409) [[T, T, F, T, F, F, E, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1835 trivial)
    trivial

theorem n_411 : UpperZero (tf [T, T, F, T, F, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, E, T, F, F] [T, T, F, T, F, F, E, T, E, F, T, E, F] (by decide +kernel) n_407) [] [([T, T, F, T, F, F, E, E, T, E, T, F, F], [T, T, F, T, F, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_410 trivial)

theorem n_412 : UpperZero (tf [T, T, F, T, F, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, F, T, E, T, E, F, F] [T, T, F, T, F, F, E, T, E, T, E, F, F] (by decide +kernel) n_404) [[T, T, F, T, F, E, F, E, T, T, E, F, F]] [([T, T, F, E, F, T, F, T, E, T, E, F, F], [T, T, F, F, E, T, F, T, E, T, E, F, F]), ([T, T, F, T, F, E, F, T, E, E, T, F, F], [T, T, F, T, F, F, E, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1872 trivial)
    (And.intro n_201 (And.intro n_411 trivial))

theorem n_413 : UpperZero (tf [T, T, F, T, F, F, E, F, T, F, E, T, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, F, E, T, E] ((lfZero_tf_iff _).2 (Or.inl z_1919)) [[T, T, F, T, F, F, E, F, E, F, T, T, E], [T, T, F, T, F, F, E, F, T, F, E, E, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1923 (And.intro z_1924 trivial))
    trivial

theorem n_414 : UpperZero (tf [T, T, F, T, F, F, T, F, E, E, F, T, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, E, F, T, E] ((lfZero_tf_iff _).2 (Or.inl z_1921)) [[T, T, F, T, F, F, T, F, E, E, F, E, T]] [([T, T, F, T, F, F, E, F, T, E, F, T, E], [T, T, F, T, F, F, E, F, T, F, E, T, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1925 trivial)
    (And.intro n_413 trivial)

theorem n_415 : UpperZero (tf [T, T, F, T, F, F, T, F, E, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1922)) [] [([T, T, F, T, F, F, E, F, T, E, T, E, F], [T, T, F, T, F, F, E, F, T, E, T, F, E]), ([T, T, F, T, F, F, T, F, E, E, E, T, F], [T, T, F, T, F, F, T, F, E, E, F, T, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_408 (And.intro n_414 trivial))

theorem n_416 : UpperZero (tf [T, T, F, T, F, F, T, E, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, F, E, T, E, F] [T, T, F, T, F, F, T, F, E, E, T, E, F] (by decide +kernel) n_415) [[T, T, F, T, F, F, T, E, F, E, E, T, F]] [([T, T, F, T, F, F, E, T, F, E, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1926 trivial)
    (And.intro n_405 trivial)

theorem n_417 : UpperZero (tf [T, T, F, T, F, F, T, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, F, T, E, F] [T, T, F, T, F, F, T, E, F, E, T, E, F] (by decide +kernel) n_416) [[T, T, F, T, F, F, T, E, E, F, E, T, F]] [([T, T, F, T, F, F, E, T, E, F, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1891 trivial)
    (And.intro n_406 trivial)

theorem n_418 : UpperZero (tf [T, T, F, T, F, F, T, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, E, T, F, F] [T, T, F, T, F, F, T, E, E, F, T, E, F] (by decide +kernel) n_417) [] [([T, T, F, T, F, F, E, T, E, E, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_407 trivial)

theorem n_419 : UpperZero (tf [T, T, F, T, F, E, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, E, E, T, F, F] [T, T, F, T, F, F, T, E, E, E, T, F, F] (by decide +kernel) n_418) [[T, T, F, T, F, E, E, F, T, E, T, F, F]] [([T, T, F, E, F, T, T, F, E, E, T, F, F], [T, T, F, F, E, T, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1928 trivial)
    (And.intro n_368 trivial)

theorem n_420 : UpperZero (tf [T, T, F, T, F, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, F, T, E, F, F] [T, T, F, T, F, E, T, F, E, T, E, F, F] (by decide +kernel) n_401) [[T, T, F, E, F, T, T, E, F, T, E, F, F]] [([T, T, F, T, F, E, E, T, F, T, E, F, F], [T, T, F, T, F, E, F, T, E, T, E, F, F]), ([T, T, F, T, F, E, T, E, F, E, T, F, F], [T, T, F, T, F, E, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1909 trivial)
    (And.intro n_412 (And.intro n_419 trivial))

theorem n_421 : UpperZero (tf [T, T, F, T, F, T, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, E, E, T, F, F, F] [T, T, F, T, F, T, E, E, F, T, E, F, F] (by decide +kernel) n_395) [] [([T, T, F, T, F, E, T, E, E, T, F, F, F], [T, T, F, T, F, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_420 trivial)

theorem n_422 : UpperZero (tf [T, T, F, T, F, F, E, E, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, E, T, F, F] [T, T, F, T, F, F, E, E, T, F, T, E, F] (by decide +kernel) n_410) [[T, T, F, T, F, F, E, E, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1929 trivial)
    trivial

theorem n_423 : UpperZero (tf [T, T, F, T, F, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, F, T, E, E, T, F, F] [T, T, F, T, F, F, E, T, E, E, T, F, F] (by decide +kernel) n_411) [] [([T, T, F, E, F, T, F, T, E, E, T, F, F], [T, T, F, F, E, T, F, T, E, E, T, F, F]), ([T, T, F, T, F, E, F, E, T, E, T, F, F], [T, T, F, T, F, F, E, E, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_240 (And.intro n_422 trivial))

theorem n_424 : UpperZero (tf [T, T, F, T, F, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, F, T, E, F, F] [T, T, F, T, F, E, F, T, E, T, E, F, F] (by decide +kernel) n_412) [] [([T, T, F, E, F, T, E, T, F, T, E, F, F], [T, T, F, F, E, T, E, T, F, T, E, F, F]), ([T, T, F, T, F, E, E, T, F, E, T, F, F], [T, T, F, T, F, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_241 (And.intro n_423 trivial))

theorem n_425 : UpperZero (tf [T, T, F, T, F, E, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, F, E, T, F, F] [T, T, F, T, F, E, F, T, E, E, T, F, F] (by decide +kernel) n_423) [[T, T, F, T, F, E, E, E, F, T, T, F, F]] [([T, T, F, E, F, T, E, T, F, E, T, F, F], [T, T, F, F, E, T, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1930 trivial)
    (And.intro n_249 trivial)

theorem n_426 : UpperZero (tf [T, T, F, T, E, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, E, T, F, T, E, F, F] [T, T, F, T, F, E, E, T, F, T, E, F, F] (by decide +kernel) n_424) [] [([T, T, F, E, T, F, E, T, F, T, E, F, F], [T, T, F, F, T, E, E, T, F, T, E, F, F]), ([T, T, F, T, E, F, E, T, F, E, T, F, F], [T, T, F, T, F, E, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_207 (And.intro n_425 trivial))

theorem n_427 : UpperZero (tf [T, T, F, T, E, E, F, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, E, F, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, T, E, E, F, T, F, T, E, F, F] [T, T, F, T, E, F, E, T, F, T, E, F, F] (by decide +kernel) n_426) [[T, T, F, T, E, E, F, T, F, E, T, F, F]] [([T, T, F, E, T, E, F, T, F, T, E, F, F], [T, T, F, E, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1932 trivial)
    (And.intro n_208 trivial)

theorem n_428 : UpperZero (tf [T, T, F, T, E, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, T, E, T, F, E, E, T, F, F, F] [T, T, F, T, F, T, E, E, E, T, F, F, F] (by decide +kernel) n_421) [] [([T, T, F, E, T, T, F, E, E, T, F, F, F], [T, T, F, E, T, T, F, E, F, T, E, F, F]), ([T, T, F, T, E, E, F, T, E, T, F, F, F], [T, T, F, T, E, E, F, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_209 (And.intro n_427 trivial))

theorem n_429 : UpperZero (tf [T, T, F, F, E, T, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, F, T, E, F, F] [T, T, F, F, E, T, T, F, E, T, E, F, F] (by decide +kernel) n_400) [] [([T, T, F, F, E, T, E, T, F, T, E, F, F], [T, T, F, F, E, T, F, T, E, T, E, F, F]), ([T, T, F, F, E, T, T, E, F, E, T, F, F], [T, T, F, F, E, T, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_201 (And.intro n_368 trivial))

theorem n_430 : UpperZero (tf [T, T, F, F, E, T, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, E, T, F, F, F] [T, T, F, F, E, T, T, E, F, T, E, F, F] (by decide +kernel) n_429) [] [([T, T, F, F, E, T, E, T, E, T, F, F, F], [T, T, F, F, E, T, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_241 trivial)

theorem n_431 : UpperZero (tf [T, T, F, T, F, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, E, T, F, F, F] [T, T, F, T, F, E, T, E, F, T, E, F, F] (by decide +kernel) n_420) [] [([T, T, F, E, F, T, T, E, E, T, F, F, F], [T, T, F, F, E, T, T, E, E, T, F, F, F]), ([T, T, F, T, F, E, E, T, E, T, F, F, F], [T, T, F, T, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_430 (And.intro n_424 trivial))

theorem n_432 : UpperZero (tf [T, T, F, T, E, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, T, E, F, T, E, E, T, F, F, F] [T, T, F, T, F, E, T, E, E, T, F, F, F] (by decide +kernel) n_431) [] [([T, T, F, E, T, F, T, E, E, T, F, F, F], [T, T, F, E, T, F, T, E, F, T, E, F, F]), ([T, T, F, T, E, F, E, T, E, T, F, F, F], [T, T, F, T, E, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_370 (And.intro n_426 trivial))

theorem n_433 : UpperZero (tf [T, T, F, T, E, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, T, E, T, E, F, E, T, F, F, F] [T, T, F, T, E, T, F, E, E, T, F, F, F] (by decide +kernel) n_428) [] [([T, T, F, E, T, T, E, F, E, T, F, F, F], [T, T, F, E, T, T, F, E, E, T, F, F, F]), ([T, T, F, T, E, E, T, F, E, T, F, F, F], [T, T, F, T, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_252 (And.intro n_432 trivial))

theorem n_434 : UpperZero (tf [T, T, T, E, F, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, E, F, F, T, E, E, T, F, F, F] [T, T, T, F, E, F, T, E, E, T, F, F, F] (by decide +kernel) n_386) [] [([T, T, E, T, F, F, T, E, E, T, F, F, F], [T, T, F, T, E, F, T, E, E, T, F, F, F]), ([T, T, T, E, F, F, E, T, E, T, F, F, F], [T, T, T, F, E, F, E, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_432 (And.intro n_259 trivial))

theorem n_435 : UpperZero (tf [T, T, T, E, F, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, E, F, T, E, F, E, T, F, F, F] [T, T, T, F, E, T, E, F, E, T, F, F, F] (by decide +kernel) n_387) [] [([T, T, E, T, F, T, E, F, E, T, F, F, F], [T, T, F, T, E, T, E, F, E, T, F, F, F]), ([T, T, T, E, F, E, T, F, E, T, F, F, F], [T, T, T, E, F, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_433 (And.intro n_434 trivial))

theorem n_436 : UpperZero (tf [T, T, T, T, F, E, E, E, F, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, E, E, F, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, E, E, F, T, F, F, F] [T, T, T, T, F, E, E, F, E, T, F, F, F] (by decide +kernel) n_326) [] [([T, T, T, E, F, T, E, E, F, T, F, F, F], [T, T, T, E, F, T, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_435 trivial)

theorem n_437 : UpperZero (tf [T, T, T, T, E, F, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, E, T, F, E, F, F, F] [T, T, T, T, F, E, E, T, F, E, F, F, F] (by decide +kernel) n_315) [] [([T, T, T, E, T, F, E, T, F, E, F, F, F], [T, T, T, F, T, E, E, T, F, E, F, F, F]), ([T, T, T, T, E, F, E, E, F, T, F, F, F], [T, T, T, T, F, E, E, E, F, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_262 (And.intro n_436 trivial))

theorem n_438 : UpperZero (tf [T, T, T, T, E, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, T, E, E, F, F, F, F] [T, T, T, T, F, E, T, E, E, F, F, F, F] (by decide +kernel) n_316) [] [([T, T, T, E, T, F, T, E, E, F, F, F, F], [T, T, T, E, T, F, T, E, F, E, F, F, F]), ([T, T, T, T, E, F, E, T, E, F, F, F, F], [T, T, T, T, E, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_263 (And.intro n_437 trivial))

theorem n_439 : UpperZero (tf [T, T, T, T, E, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, T, E, F, E, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, E, T, E, F, E, F, F, F, F] (by decide +kernel)) [] [([T, T, T, E, T, T, E, F, E, F, F, F, F], [T, T, T, E, T, T, E, F, F, E, F, F, F]), ([T, T, T, T, E, E, T, F, E, F, F, F, F], [T, T, T, T, E, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_264 (And.intro n_438 trivial))

theorem n_440 : UpperZero (tf [T, T, T, T, T, E, E, E, F, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, E, E, E, F, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, T, E, E, E, F, F, F, F, F] (by decide +kernel)) [] [([T, T, T, T, E, T, E, E, F, F, F, F, F], [T, T, T, T, E, T, E, F, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_439 trivial)

end Cgt.Cert_5_3
