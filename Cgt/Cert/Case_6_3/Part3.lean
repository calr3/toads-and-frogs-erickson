module

public import Cgt.Cert.Case_6_3.Part2

@[expose] public section

/-! Machine-generated certificate: `T^6 □^3 F^6` is infinitesimal (part 3 of 4). -/

namespace Cgt.Cert_6_3
open Cell Game

theorem n_743 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, T, E, T, E, E, F, F] [T, T, F, T, F, T, F, F, T, E, T, E, F, E, F] (by decide +kernel) n_742) [[T, T, F, T, F, T, F, F, E, T, T, E, E, F, F], [T, T, F, T, F, T, F, F, T, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4005 (And.intro z_3985 trivial))
    trivial

theorem n_744 : UpperZero (tf [T, T, F, T, F, T, F, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, T, F, T, E, E, F, F] [T, T, F, T, F, T, F, F, T, E, T, E, E, F, F] (by decide +kernel) n_743) [[T, T, F, T, F, E, F, T, T, F, T, E, E, F, F], [T, T, F, T, F, T, F, E, T, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4050 (And.intro z_4065 trivial))
    trivial

theorem n_745 : UpperZero (tf [T, T, F, T, F, T, F, T, F, F, E, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3906)) [[T, T, F, T, F, T, F, T, F, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4066 trivial)
    trivial

theorem n_746 : UpperZero (tf [T, T, F, T, F, T, F, T, F, F, E, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, F, E, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, F, E, E, T, E, F] [T, T, F, T, F, T, F, T, F, F, E, E, T, F, E] (by decide +kernel) n_745) [[T, T, F, T, F, T, F, T, F, F, E, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4067 trivial)
    trivial

theorem n_747 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, F, E, T, E, F] [T, T, F, T, F, T, F, T, F, F, E, E, T, E, F] (by decide +kernel) n_746) [[T, T, F, T, F, T, F, E, F, T, F, E, T, E, F], [T, T, F, T, F, T, F, T, F, E, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4069 (And.intro z_3943 trivial))
    trivial

theorem n_748 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, E, F, T, E, F] [T, T, F, T, F, T, F, T, F, E, F, E, T, E, F] (by decide +kernel) n_747) [[T, T, F, T, F, T, F, E, F, T, E, F, T, E, F], [T, T, F, T, F, T, F, T, F, E, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4070 (And.intro z_3961 trivial))
    trivial

theorem n_749 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3995)) [[T, T, F, T, F, T, F, F, E, E, F, T, T, F, E], [T, T, F, T, F, T, F, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4073 (And.intro z_4074 trivial))
    trivial

theorem n_750 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F] [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E] (by decide +kernel) n_749) [[T, T, F, T, F, T, F, F, E, E, F, T, T, E, F], [T, T, F, T, F, T, F, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4068 (And.intro z_3940 trivial))
    trivial

theorem n_751 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F] [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F] (by decide +kernel) n_750) [[T, T, F, T, F, T, F, F, E, E, T, F, T, E, F], [T, T, F, T, F, T, F, F, E, T, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3987 (And.intro z_3958 trivial))
    trivial

theorem n_752 : UpperZero (tf [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4077)) [[T, T, F, T, F, T, F, F, E, F, E, T, T, F, E], [T, T, F, T, F, T, F, F, E, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3991 (And.intro z_3936 trivial))
    trivial

theorem n_753 : UpperZero (tf [T, T, F, T, F, T, F, F, E, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, F, T, E, T, E, F] [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E] (by decide +kernel) n_752) [[T, T, F, T, F, T, F, F, E, F, E, T, T, E, F], [T, T, F, T, F, T, F, F, E, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3976 (And.intro z_3957 trivial))
    trivial

theorem n_754 : UpperZero (tf [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F] [T, T, F, T, F, T, F, F, E, F, T, E, T, E, F] (by decide +kernel) n_753) [[T, T, F, T, F, T, F, F, E, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3968 trivial)
    trivial

theorem n_755 : UpperZero (tf [T, T, F, T, F, T, F, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, T, E, E, T, F, F] [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F] (by decide +kernel) n_751) [] [([T, T, F, T, F, T, F, F, E, E, T, E, T, F, F], [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_754 trivial)

theorem n_756 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, E, E, T, F, F] [T, T, F, T, F, T, F, T, F, E, E, F, T, E, F] (by decide +kernel) n_748) [] [([T, T, F, T, F, T, F, E, F, T, E, E, T, F, F], [T, T, F, T, F, T, F, F, E, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_755 trivial)

theorem n_757 : UpperZero (tf [T, T, F, T, F, T, F, T, E, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, E, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, E, F, E, E, T, F, F] [T, T, F, T, F, T, F, T, F, E, E, E, T, F, F] (by decide +kernel) n_756) [[T, T, F, T, F, T, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4078 trivial)
    trivial

theorem n_758 : UpperZero (tf [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E] ((lfZero_tf_iff _).2 (Or.inl z_4080)) [[T, T, F, T, F, T, F, F, E, F, E, F, T, T, E], [T, T, F, T, F, T, F, F, E, F, T, F, E, E, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4084 (And.intro z_4085 trivial))
    trivial

theorem n_759 : UpperZero (tf [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E] ((lfZero_tf_iff _).2 (Or.inl z_4082)) [[T, T, F, T, F, T, F, F, T, F, E, E, F, E, T]] [([T, T, F, T, F, T, F, F, E, F, T, E, F, T, E], [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4086 trivial)
    (And.intro n_758 trivial)

theorem n_760 : UpperZero (tf [T, T, F, T, F, T, F, F, T, F, E, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, E, T, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4083)) [] [([T, T, F, T, F, T, F, F, E, F, T, E, T, E, F], [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E]), ([T, T, F, T, F, T, F, F, T, F, E, E, E, T, F], [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_752 (And.intro n_759 trivial))

theorem n_761 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, T, E, F, E, T, E, F] [T, T, F, T, F, T, F, F, T, F, E, E, T, E, F] (by decide +kernel) n_760) [[T, T, F, T, F, T, F, F, T, E, F, E, E, T, F]] [([T, T, F, T, F, T, F, F, E, T, F, E, T, E, F], [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3983 trivial)
    (And.intro n_749 trivial)

theorem n_762 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, T, E, E, F, T, E, F] [T, T, F, T, F, T, F, F, T, E, F, E, T, E, F] (by decide +kernel) n_761) [[T, T, F, T, F, T, F, F, T, E, E, F, E, T, F]] [([T, T, F, T, F, T, F, F, E, T, E, F, T, E, F], [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4003 trivial)
    (And.intro n_750 trivial)

theorem n_763 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F] [T, T, F, T, F, T, F, F, T, E, E, F, T, E, F] (by decide +kernel) n_762) [] [([T, T, F, T, F, T, F, F, E, T, E, E, T, F, F], [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_751 trivial)

theorem n_764 : UpperZero (tf [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F] [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F] (by decide +kernel) n_763) [[T, T, F, T, F, E, F, T, T, F, E, E, T, F, F], [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4096 (And.intro z_4098 trivial))
    trivial

theorem n_765 : UpperZero (tf [T, T, F, T, F, T, F, T, E, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, E, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, E, E, F, E, T, F, F] [T, T, F, T, F, T, F, T, E, F, E, E, T, F, F] (by decide +kernel) n_757) [] [([T, T, F, T, F, T, F, E, T, E, F, E, T, F, F], [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_764 trivial)

theorem n_766 : UpperZero (tf [T, T, F, T, F, T, F, T, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, E, E, T, F, E, F, F] [T, T, F, T, F, T, F, T, E, F, T, E, E, F, F] (by decide +kernel) n_740) [] [([T, T, F, T, F, T, F, E, T, E, T, F, E, F, F], [T, T, F, T, F, T, F, E, T, F, T, E, E, F, F]), ([T, T, F, T, F, T, F, T, E, E, E, F, T, F, F], [T, T, F, T, F, T, F, T, E, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_744 (And.intro n_765 trivial))

theorem n_767 : UpperZero (tf [T, T, F, T, F, T, E, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, T, F, E, T, F, E, F, F] [T, T, F, T, F, T, F, T, E, E, T, F, E, F, F] (by decide +kernel) n_766) [[T, T, F, T, F, E, T, T, F, E, T, F, E, F, F], [T, T, F, T, F, T, E, E, F, T, T, F, E, F, F], [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4101 (And.intro z_4102 (And.intro z_4103 trivial)))
    trivial

theorem n_768 : UpperZero (tf [T, T, F, T, F, E, T, T, F, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4105)) [[T, T, F, E, F, T, T, T, F, F, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4108 trivial)
    trivial

theorem n_769 : UpperZero (tf [T, T, F, T, F, E, T, T, F, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, F, E, F, E] (lfZero_of_reply [T, T, F, T, F, E, T, T, F, F, T, F, E, F, E] [T, T, F, T, F, E, T, T, F, F, T, F, F, E, E] (by decide +kernel) n_768) [[T, T, F, E, F, T, T, T, F, F, T, F, E, F, E], [T, T, F, T, F, E, T, T, F, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4119 (And.intro z_4121 trivial))
    trivial

theorem n_770 : UpperZero (tf [T, T, F, T, F, E, T, T, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, T, F, F, T, F, E, E, F] [T, T, F, T, F, E, T, T, F, F, T, F, E, F, E] (by decide +kernel) n_769) [[T, T, F, E, F, T, T, T, F, F, T, F, E, E, F], [T, T, F, T, F, E, T, T, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4134 (And.intro z_4136 trivial))
    trivial

theorem n_771 : UpperZero (tf [T, T, F, T, F, E, T, T, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, T, F, F, T, E, F, E, F] [T, T, F, T, F, E, T, T, F, F, T, F, E, E, F] (by decide +kernel) n_770) [[T, T, F, E, F, T, T, T, F, F, T, E, F, E, F], [T, T, F, T, F, E, T, T, F, F, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4146 (And.intro z_4148 trivial))
    trivial

theorem n_772 : UpperZero (tf [T, T, F, T, F, E, T, T, F, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, T, F, F, T, E, E, F, F] [T, T, F, T, F, E, T, T, F, F, T, E, F, E, F] (by decide +kernel) n_771) [[T, T, F, E, F, T, T, T, F, F, T, E, E, F, F], [T, T, F, T, F, E, T, T, F, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4157 (And.intro z_4158 trivial))
    trivial

theorem n_773 : UpperZero (tf [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F] [T, T, F, T, F, E, T, T, F, F, T, E, E, F, F] (by decide +kernel) n_772) [[T, T, F, E, F, T, T, T, F, E, T, F, E, F, F], [T, T, F, T, F, E, T, E, F, T, T, F, E, F, F], [T, T, F, T, F, E, T, T, F, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4203 (And.intro z_4225 (And.intro z_4226 trivial)))
    trivial

theorem n_774 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4227)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_775 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, F, E, F, E] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, T, F, E, F, E] [T, T, F, T, F, F, E, T, T, F, T, F, F, E, E] (by decide +kernel) n_774) [[T, T, F, T, F, F, E, T, T, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4229 trivial)
    trivial

theorem n_776 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, T, F, E, E, F] [T, T, F, T, F, F, E, T, T, F, T, F, E, F, E] (by decide +kernel) n_775) [[T, T, F, T, F, F, E, T, T, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4048 trivial)
    trivial

theorem n_777 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, T, E, F, E, F] [T, T, F, T, F, F, E, T, T, F, T, F, E, E, F] (by decide +kernel) n_776) [[T, T, F, T, F, F, E, T, T, F, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3974 trivial)
    trivial

theorem n_778 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, T, E, E, F, F] [T, T, F, T, F, F, E, T, T, F, T, E, F, E, F] (by decide +kernel) n_777) [[T, T, F, T, F, F, E, T, T, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4049 trivial)
    trivial

theorem n_779 : UpperZero (tf [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4231)) [[T, T, F, T, F, F, E, E, T, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4232 trivial)
    trivial

theorem n_780 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4234)) [[T, T, F, T, F, F, E, T, T, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4228 trivial)
    trivial

theorem n_781 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, F, E, T, E, F] [T, T, F, T, F, F, E, T, T, F, F, E, T, F, E] (by decide +kernel) n_780) [[T, T, F, T, F, F, E, T, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4047 trivial)
    trivial

theorem n_782 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F] [T, T, F, T, F, F, E, T, T, F, F, E, T, E, F] (by decide +kernel) n_781) [[T, T, F, T, F, F, E, T, E, F, T, F, T, E, F], [T, T, F, T, F, F, E, T, T, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1734 (And.intro z_3973 trivial))
    trivial

theorem n_783 : UpperZero (tf [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F] [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F] (by decide +kernel) n_782) [[T, T, F, T, F, F, E, T, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4095 trivial)
    trivial

theorem n_784 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3950)) [[T, T, F, T, F, F, E, T, F, E, F, T, T, F, E], [T, T, F, T, F, F, E, T, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3929 (And.intro z_3930 trivial))
    trivial

theorem n_785 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, T, F, E, T, E, F] [T, T, F, T, F, F, E, T, F, T, F, E, T, F, E] (by decide +kernel) n_784) [[T, T, F, T, F, F, E, T, F, E, F, T, T, E, F], [T, T, F, T, F, F, E, T, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4236 (And.intro z_1727 trivial))
    trivial

theorem n_786 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1720)) [[T, T, F, T, F, F, E, E, F, T, T, F, T, F, E], [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4060 (And.intro z_4045 trivial))
    trivial

theorem n_787 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1727)) [[T, T, F, T, F, F, E, T, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4238 trivial)
    trivial

theorem n_788 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F] [T, T, F, T, F, F, E, T, F, T, F, E, T, E, F] (by decide +kernel) n_785) [] [([T, T, F, T, F, F, E, T, F, E, T, F, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, F, T, F, F, E, T, F, T, E, F, E, T, F], [T, T, F, T, F, F, E, T, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_786 (And.intro n_787 trivial))

theorem n_789 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F] [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E] (by decide +kernel) n_786) [[T, T, F, T, F, F, E, E, F, T, T, F, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1810 (And.intro z_1700 trivial))
    trivial

theorem n_790 : UpperZero (tf [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F] [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F] (by decide +kernel) n_788) [] [([T, T, F, T, F, F, E, T, F, E, T, E, T, F, F], [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_789 trivial)

theorem n_791 : UpperZero (tf [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F] [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F] (by decide +kernel) n_783) [] [([T, T, F, T, F, F, E, T, E, T, F, E, T, F, F], [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_790 trivial)

theorem n_792 : UpperZero (tf [T, T, F, T, F, F, E, T, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, E, T, F, E, F, F] [T, T, F, T, F, F, E, T, T, F, T, E, E, F, F] (by decide +kernel) n_778) [] [([T, T, F, T, F, F, E, T, E, T, T, F, E, F, F], [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F]), ([T, T, F, T, F, F, E, T, T, E, E, F, T, F, F], [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_779 (And.intro n_791 trivial))

theorem n_793 : UpperZero (tf [T, T, F, T, F, T, F, E, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, T, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4239)) [] [([T, T, F, T, F, E, F, T, E, T, T, F, F, E, F], [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_779 trivial)

theorem n_794 : UpperZero (tf [T, T, F, T, F, T, F, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, F, T, E, E, T, F, F] [T, T, F, T, F, T, F, F, E, T, E, E, T, F, F] (by decide +kernel) n_755) [[T, T, F, T, F, T, F, E, F, E, T, E, T, F, F]] [([T, T, F, T, F, E, F, T, F, T, E, E, T, F, F], [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1813 trivial)
    (And.intro n_790 trivial)

theorem n_795 : UpperZero (tf [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F] [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F] (by decide +kernel) n_764) [] [([T, T, F, T, F, E, F, T, T, E, F, E, T, F, F], [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F]), ([T, T, F, T, F, T, F, E, E, T, F, E, T, F, F], [T, T, F, T, F, T, F, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_791 (And.intro n_794 trivial))

theorem n_796 : UpperZero (tf [T, T, F, T, F, T, F, E, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, T, E, T, F, E, F, F] [T, T, F, T, F, T, F, E, T, F, T, E, E, F, F] (by decide +kernel) n_744) [] [([T, T, F, T, F, E, F, T, T, E, T, F, E, F, F], [T, T, F, T, F, F, E, T, T, E, T, F, E, F, F]), ([T, T, F, T, F, T, F, E, E, T, T, F, E, F, F], [T, T, F, T, F, T, F, E, E, T, T, F, F, E, F]), ([T, T, F, T, F, T, F, E, T, E, E, F, T, F, F], [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_792 (And.intro n_793 (And.intro n_795 trivial)))

theorem n_797 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4255)) [[T, T, F, T, F, F, E, F, T, T, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4256 trivial)
    trivial

theorem n_798 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4249)) [[T, T, F, T, F, F, E, F, T, T, F, E, T, F, E], [T, T, F, T, F, F, T, F, E, E, F, T, T, F, E], [T, T, F, T, F, F, T, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4261 (And.intro z_4265 (And.intro z_4266 trivial)))
    trivial

theorem n_799 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E] [T, T, F, T, F, F, T, F, E, T, T, F, F, E, E] (by decide +kernel) n_797) [[T, T, F, T, F, F, E, F, T, T, T, F, E, F, E]] [([T, T, F, T, F, F, T, F, E, T, E, F, T, F, E], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4262 trivial)
    (And.intro n_798 trivial)

theorem n_800 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4252)) [[T, T, F, T, F, F, T, F, T, E, E, F, E, F, T]] [([T, T, F, T, F, F, T, F, E, T, E, F, T, F, E], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4267 trivial)
    (And.intro n_798 trivial)

theorem n_801 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4253)) [] [([T, T, F, T, F, F, T, F, E, T, T, F, E, E, F], [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E]), ([T, T, F, T, F, F, T, F, T, E, E, F, T, E, F], [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_799 (And.intro n_800 trivial))

theorem n_802 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, T, E, T, E, F, E, F] [T, T, F, T, F, F, T, F, T, E, T, F, E, E, F] (by decide +kernel) n_801) [[T, T, F, T, F, F, T, F, E, T, T, E, F, E, F], [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4271 (And.intro z_4277 trivial))
    trivial

theorem n_803 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, T, F, E, E, F] [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E] (by decide +kernel) n_799) [[T, T, F, T, F, F, E, F, T, T, T, F, E, E, F], [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4281 (And.intro z_4285 trivial))
    trivial

theorem n_804 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4270)) [[T, T, F, T, F, F, E, F, T, T, F, T, E, E, F]] [([T, T, F, T, F, F, T, F, E, T, F, E, T, E, F], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4286 trivial)
    (And.intro n_798 trivial)

theorem n_805 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F] [T, T, F, T, F, F, T, F, E, T, T, F, E, E, F] (by decide +kernel) n_803) [[T, T, F, T, F, F, E, F, T, T, T, E, F, E, F]] [([T, T, F, T, F, F, T, F, E, T, E, T, F, E, F], [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4287 trivial)
    (And.intro n_804 trivial)

theorem n_806 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_4275)) [[T, T, F, T, F, F, E, F, T, T, F, E, E, T, F], [T, T, F, T, F, F, T, F, E, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4288 (And.intro z_4290 trivial))
    trivial

theorem n_807 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_4276)) [] [([T, T, F, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_806 trivial)

theorem n_808 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4277)) [] [([T, T, F, T, F, F, T, F, E, T, E, T, F, E, F], [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F]), ([T, T, F, T, F, F, T, F, T, E, E, E, F, T, F], [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_804 (And.intro n_807 trivial))

theorem n_809 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, T, E, T, E, E, F, F] [T, T, F, T, F, F, T, F, T, E, T, E, F, E, F] (by decide +kernel) n_802) [] [([T, T, F, T, F, F, T, F, E, T, T, E, E, F, F], [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F]), ([T, T, F, T, F, F, T, F, T, E, E, T, E, F, F], [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_805 (And.intro n_808 trivial))

theorem n_810 : UpperZero (tf [T, T, F, T, F, F, T, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, T, F, T, E, E, F, F] [T, T, F, T, F, F, T, F, T, E, T, E, E, F, F] (by decide +kernel) n_809) [[T, T, F, T, F, F, T, E, T, F, E, T, E, F, F]] [([T, T, F, T, F, F, E, T, T, F, T, E, E, F, F], [T, T, F, T, F, F, E, T, T, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4293 trivial)
    (And.intro n_777 trivial)

theorem n_811 : UpperZero (tf [T, T, F, T, F, E, T, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, T, F, T, E, E, F, F] [T, T, F, T, F, F, T, E, T, F, T, E, E, F, F] (by decide +kernel) n_810) [[T, T, F, E, F, T, T, F, T, F, T, E, E, F, F], [T, T, F, T, F, E, T, F, T, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4307 (And.intro z_4322 trivial))
    trivial

theorem n_812 : UpperZero (tf [T, T, F, T, F, F, E, T, T, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, T, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, T, E, E, F, T, F, F] [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F] (by decide +kernel) n_791) [[T, T, F, T, F, F, E, T, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4218 trivial)
    trivial

theorem n_813 : UpperZero (tf [T, T, F, T, F, T, F, E, T, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, T, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, T, E, E, F, T, F, F] [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F] (by decide +kernel) n_795) [[T, T, F, T, F, T, F, E, E, T, E, F, T, F, F]] [([T, T, F, T, F, E, F, T, T, E, E, F, T, F, F], [T, T, F, T, F, F, E, T, T, E, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4325 trivial)
    (And.intro n_812 trivial)

theorem n_814 : UpperZero (tf [T, T, F, T, F, T, E, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, F, T, E, T, F, E, F, F] [T, T, F, T, F, T, F, E, T, E, T, F, E, F, F] (by decide +kernel) n_796) [[T, T, F, T, F, T, E, F, E, T, T, F, E, F, F]] [([T, T, F, T, F, E, T, F, T, E, T, F, E, F, F], [T, T, F, T, F, E, T, F, T, F, T, E, E, F, F]), ([T, T, F, T, F, T, E, F, T, E, E, F, T, F, F], [T, T, F, T, F, T, F, E, T, E, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4326 trivial)
    (And.intro n_811 (And.intro n_813 trivial))

theorem n_815 : UpperZero (tf [T, T, F, T, F, T, F, T, E, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, E, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, E, E, E, F, T, F, F] [T, T, F, T, F, T, F, T, E, E, F, E, T, F, F] (by decide +kernel) n_765) [] [([T, T, F, T, F, T, F, E, T, E, E, F, T, F, F], [T, T, F, T, F, T, F, E, T, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_795 trivial)

theorem n_816 : UpperZero (tf [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F] [T, T, F, T, F, T, F, T, E, E, E, F, T, F, F] (by decide +kernel) n_815) [[T, T, F, T, F, E, T, T, F, E, E, F, T, F, F], [T, T, F, T, F, T, E, E, F, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4226 (And.intro z_4328 trivial))
    trivial

theorem n_817 : UpperZero (tf [T, T, F, T, F, T, E, T, E, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, T, E, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, T, E, F, T, F, E, F, F] [T, T, F, T, F, T, E, T, F, E, T, F, E, F, F] (by decide +kernel) n_767) [] [([T, T, F, T, F, E, T, T, E, F, T, F, E, F, F], [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F]), ([T, T, F, T, F, T, E, E, T, F, T, F, E, F, F], [T, T, F, T, F, T, E, F, T, E, T, F, E, F, F]), ([T, T, F, T, F, T, E, T, E, F, E, F, T, F, F], [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_773 (And.intro n_814 (And.intro n_816 trivial)))

theorem n_818 : UpperZero (tf [T, T, F, T, E, T, F, T, E, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, F, T, E, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, E, T, F, T, E, F, T, F, E, F, F] [T, T, F, T, F, T, E, T, E, F, T, F, E, F, F] (by decide +kernel) n_817) [[T, T, F, E, T, T, F, T, E, F, T, F, E, F, F], [T, T, F, T, E, T, F, E, T, F, T, F, E, F, F], [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4334 (And.intro z_2068 (And.intro z_4335 trivial)))
    trivial

theorem n_819 : UpperZero (tf [T, T, F, T, F, T, E, E, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, E, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, E, T, F, T, F, E, F, F] [T, T, F, T, F, T, E, F, T, E, T, F, E, F, F] (by decide +kernel) n_814) [[T, T, F, T, F, E, T, E, T, F, T, F, E, F, F], [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4337 (And.intro z_2067 trivial))
    trivial

theorem n_820 : UpperZero (tf [T, T, F, T, F, F, E, T, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, T, F, E, T, F, F] [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F] (by decide +kernel) n_790) [[T, T, F, T, F, F, E, E, T, T, F, E, T, F, F], [T, T, F, T, F, F, E, T, E, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4216 (And.intro z_4338 trivial))
    trivial

theorem n_821 : UpperZero (tf [T, T, F, T, F, T, F, E, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, T, F, E, T, F, F] [T, T, F, T, F, T, F, E, F, T, E, E, T, F, F] (by decide +kernel) n_794) [[T, T, F, T, F, T, F, E, E, E, F, T, T, F, F]] [([T, T, F, T, F, E, F, T, E, T, F, E, T, F, F], [T, T, F, T, F, F, E, T, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4339 trivial)
    (And.intro n_820 trivial)

theorem n_822 : UpperZero (tf [T, T, F, T, F, F, E, E, T, T, F, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4341)) [[T, T, F, T, F, F, E, E, T, T, F, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4342 trivial)
    trivial

theorem n_823 : UpperZero (tf [T, T, F, T, F, F, E, E, T, T, F, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, T, F, F, T, E, F] [T, T, F, T, F, F, E, E, T, T, F, F, T, F, E] (by decide +kernel) n_822) [[T, T, F, T, F, F, E, E, T, T, F, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4343 trivial)
    trivial

theorem n_824 : UpperZero (tf [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F] [T, T, F, T, F, F, E, E, T, T, F, F, T, E, F] (by decide +kernel) n_823) [[T, T, F, T, F, F, E, E, T, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1684 trivial)
    trivial

theorem n_825 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F] [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F] (by decide +kernel) n_789) [[T, T, F, T, F, F, E, E, F, T, T, E, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4344 (And.intro z_4094 trivial))
    trivial

theorem n_826 : UpperZero (tf [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4282)) [[T, T, F, T, F, F, E, F, T, F, E, T, T, F, E], [T, T, F, T, F, F, E, F, T, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4346 (And.intro z_4347 trivial))
    trivial

theorem n_827 : UpperZero (tf [T, T, F, T, F, F, E, F, T, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, F, T, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, F, T, F, T, E, T, E, F] [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E] (by decide +kernel) n_826) [[T, T, F, T, F, F, E, F, T, F, E, T, T, E, F], [T, T, F, T, F, F, E, F, T, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4279 (And.intro z_1732 trivial))
    trivial

theorem n_828 : UpperZero (tf [T, T, F, T, F, F, E, F, T, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, F, T, E, T, F, T, E, F] [T, T, F, T, F, F, E, F, T, F, T, E, T, E, F] (by decide +kernel) n_827) [[T, T, F, T, F, F, E, F, E, T, T, F, T, E, F], [T, T, F, T, F, F, E, F, T, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4348 (And.intro z_4090 trivial))
    trivial

theorem n_829 : UpperZero (tf [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F] [T, T, F, T, F, F, E, F, T, E, T, F, T, E, F] (by decide +kernel) n_828) [[T, T, F, T, F, F, E, E, T, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4350 trivial)
    trivial

theorem n_830 : UpperZero (tf [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_4094)) [[T, T, F, T, F, F, E, E, F, T, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1683 trivial)
    trivial

theorem n_831 : UpperZero (tf [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F] [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F] (by decide +kernel) n_825) [] [([T, T, F, T, F, F, E, E, T, F, T, E, T, F, F], [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F]), ([T, T, F, T, F, F, E, T, E, F, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_829 (And.intro n_830 trivial))

theorem n_832 : UpperZero (tf [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F] [T, T, F, T, F, F, E, T, E, T, F, E, T, F, F] (by decide +kernel) n_820) [] [([T, T, F, T, F, F, E, E, T, T, E, F, T, F, F], [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F]), ([T, T, F, T, F, F, E, T, E, E, T, F, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_824 (And.intro n_831 trivial))

theorem n_833 : UpperZero (tf [T, T, F, T, F, T, F, F, E, E, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, E, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, E, E, T, E, T, F, F] [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F] (by decide +kernel) n_754) [[T, T, F, T, F, T, F, F, E, E, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1812 trivial)
    trivial

theorem n_834 : UpperZero (tf [T, T, F, T, F, T, F, E, F, E, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, F, E, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, F, E, T, E, T, F, F] [T, T, F, T, F, T, F, F, E, E, T, E, T, F, F] (by decide +kernel) n_833) [[T, T, F, T, F, T, F, E, F, E, E, T, T, F, F]] [([T, T, F, T, F, E, F, T, F, E, T, E, T, F, F], [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4097 trivial)
    (And.intro n_825 trivial)

theorem n_835 : UpperZero (tf [T, T, F, T, F, T, F, F, E, E, E, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, E, E, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_1812)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_836 : UpperZero (tf [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F] [T, T, F, T, F, T, F, F, E, E, E, T, T, F, F] (by decide +kernel) n_835) [] [([T, T, F, T, F, E, F, T, F, E, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_830 trivial)

theorem n_837 : UpperZero (tf [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F] [T, T, F, T, F, T, F, E, F, E, T, E, T, F, F] (by decide +kernel) n_834) [] [([T, T, F, T, F, E, F, T, E, F, T, E, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F]), ([T, T, F, T, F, T, F, E, E, F, E, T, T, F, F], [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_831 (And.intro n_836 trivial))

theorem n_838 : UpperZero (tf [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F] [T, T, F, T, F, T, F, E, E, T, F, E, T, F, F] (by decide +kernel) n_821) [] [([T, T, F, T, F, E, F, T, E, T, E, F, T, F, F], [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F]), ([T, T, F, T, F, T, F, E, E, E, T, F, T, F, F], [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_832 (And.intro n_837 trivial))

theorem n_839 : UpperZero (tf [T, T, F, T, F, T, E, F, T, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, F, T, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, F, T, E, E, F, T, F, F] [T, T, F, T, F, T, F, E, T, E, E, F, T, F, F] (by decide +kernel) n_813) [[T, T, F, T, F, E, T, F, T, E, E, F, T, F, F]] [([T, T, F, T, F, T, E, F, E, T, E, F, T, F, F], [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1970 trivial)
    (And.intro n_838 trivial)

theorem n_840 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, T, E, E, F, T, E, F] [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E] (by decide +kernel) n_800) [[T, T, F, T, F, F, T, F, E, T, E, F, T, E, F], [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4285 (And.intro z_4276 trivial))
    trivial

theorem n_841 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, F, E, T, E, F] [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E] (by decide +kernel) n_798) [[T, T, F, T, F, F, E, F, T, T, F, E, T, E, F], [T, T, F, T, F, F, T, F, E, E, F, T, T, E, F], [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4280 (And.intro z_4351 (And.intro z_4275 trivial)))
    trivial

theorem n_842 : UpperZero (tf [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4284)) [[T, T, F, T, F, F, T, F, E, E, T, F, E, F, T]] [([T, T, F, T, F, F, E, F, T, E, T, F, T, F, E], [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4354 trivial)
    (And.intro n_826 trivial)

theorem n_843 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F] [T, T, F, T, F, F, T, F, E, T, F, E, T, E, F] (by decide +kernel) n_841) [[T, T, F, T, F, F, E, F, T, T, E, F, T, E, F]] [([T, T, F, T, F, F, T, F, E, E, T, F, T, E, F], [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E]), ([T, T, F, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4352 trivial)
    (And.intro n_842 (And.intro n_806 trivial))

theorem n_844 : UpperZero (tf [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F] [T, T, F, T, F, F, T, F, T, E, E, F, T, E, F] (by decide +kernel) n_840) [] [([T, T, F, T, F, F, T, F, E, T, E, E, T, F, F], [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_843 trivial)

theorem n_845 : UpperZero (tf [T, T, F, T, F, F, T, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, E, T, F, T, E, F] [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E] (by decide +kernel) n_842) [[T, T, F, T, F, F, T, F, E, E, T, F, E, T, F]] [([T, T, F, T, F, F, E, F, T, E, T, F, T, E, F], [T, T, F, T, F, F, E, F, T, F, T, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1739 trivial)
    (And.intro n_827 trivial)

theorem n_846 : UpperZero (tf [T, T, F, T, F, F, T, F, E, E, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1739)) [[T, T, F, T, F, F, E, F, T, E, T, F, E, T, F], [T, T, F, T, F, F, T, F, E, E, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4090 (And.intro z_4355 trivial))
    trivial

theorem n_847 : UpperZero (tf [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F] [T, T, F, T, F, F, T, F, E, E, T, F, T, E, F] (by decide +kernel) n_845) [] [([T, T, F, T, F, F, E, T, F, E, T, F, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, F, T, F, F, T, E, F, E, T, F, E, T, F], [T, T, F, T, F, F, T, F, E, E, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_786 (And.intro n_846 trivial))

theorem n_848 : UpperZero (tf [T, T, F, T, F, F, T, E, E, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, F, T, F, T, E, F] [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F] (by decide +kernel) n_847) [[T, T, F, T, F, F, T, E, E, F, T, F, E, T, F]] [([T, T, F, T, F, F, E, T, E, F, T, F, T, E, F], [T, T, F, T, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4357 trivial)
    (And.intro n_789 trivial)

theorem n_849 : UpperZero (tf [T, T, F, T, F, F, T, E, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, T, F, E, E, T, F, F] [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F] (by decide +kernel) n_844) [] [([T, T, F, T, F, F, E, T, T, F, E, E, T, F, F], [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F]), ([T, T, F, T, F, F, T, E, E, F, T, E, T, F, F], [T, T, F, T, F, F, T, E, E, F, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_782 (And.intro n_848 trivial))

theorem n_850 : UpperZero (tf [T, T, F, T, F, F, T, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, F, E, T, E, E, T, F, F] [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F] (by decide +kernel) n_843) [[T, T, F, T, F, F, E, F, T, T, E, E, T, F, F]] [([T, T, F, T, F, F, T, F, E, E, T, E, T, F, F], [T, T, F, T, F, F, T, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4358 trivial)
    (And.intro n_845 trivial)

theorem n_851 : UpperZero (tf [T, T, F, T, F, F, T, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, F, T, E, E, T, F, F] [T, T, F, T, F, F, T, F, E, T, E, E, T, F, F] (by decide +kernel) n_850) [] [([T, T, F, T, F, F, E, T, F, T, E, E, T, F, F], [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F]), ([T, T, F, T, F, F, T, E, F, E, T, E, T, F, F], [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_788 (And.intro n_847 trivial))

theorem n_852 : UpperZero (tf [T, T, F, T, F, F, T, E, T, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, T, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, T, E, F, E, T, F, F] [T, T, F, T, F, F, T, E, T, F, E, E, T, F, F] (by decide +kernel) n_849) [] [([T, T, F, T, F, F, E, T, T, E, F, E, T, F, F], [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F]), ([T, T, F, T, F, F, T, E, E, T, F, E, T, F, F], [T, T, F, T, F, F, T, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_783 (And.intro n_851 trivial))

theorem n_853 : UpperZero (tf [T, T, F, T, F, F, T, E, E, F, E, T, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, F, E, T, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_4359)) [] [([T, T, F, T, F, F, E, T, E, F, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_830 trivial)

theorem n_854 : UpperZero (tf [T, T, F, T, F, F, T, E, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, T, F, E, T, F, F] [T, T, F, T, F, F, T, E, F, T, E, E, T, F, F] (by decide +kernel) n_851) [] [([T, T, F, T, F, F, E, T, E, T, F, E, T, F, F], [T, T, F, T, F, F, E, T, F, T, E, E, T, F, F]), ([T, T, F, T, F, F, T, E, E, E, F, T, T, F, F], [T, T, F, T, F, F, T, E, E, F, E, T, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_790 (And.intro n_853 trivial))

theorem n_855 : UpperZero (tf [T, T, F, T, F, F, T, E, T, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, T, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, T, E, E, F, T, F, F] [T, T, F, T, F, F, T, E, T, E, F, E, T, F, F] (by decide +kernel) n_852) [] [([T, T, F, T, F, F, E, T, T, E, E, F, T, F, F], [T, T, F, T, F, F, E, T, T, E, F, E, T, F, F]), ([T, T, F, T, F, F, T, E, E, T, E, F, T, F, F], [T, T, F, T, F, F, T, E, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_791 (And.intro n_854 trivial))

theorem n_856 : UpperZero (tf [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F] [T, T, F, T, F, F, T, E, T, E, E, F, T, F, F] (by decide +kernel) n_855) [[T, T, F, E, F, T, T, F, T, E, E, F, T, F, F], [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4362 (And.intro z_4224 trivial))
    trivial

theorem n_857 : UpperZero (tf [T, T, F, T, F, F, E, E, T, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, F, T, E, T, F, F] [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F] (by decide +kernel) n_829) [[T, T, F, T, F, F, E, E, T, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4215 trivial)
    trivial

theorem n_858 : UpperZero (tf [T, T, F, T, F, F, E, T, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, E, T, E, E, T, F, T, F, F] [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F] (by decide +kernel) n_831) [] [([T, T, F, T, F, F, E, E, T, E, T, F, T, F, F], [T, T, F, T, F, F, E, E, T, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_857 trivial)

theorem n_859 : UpperZero (tf [T, T, F, T, F, T, F, E, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, E, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, E, E, E, T, F, T, F, F] [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F] (by decide +kernel) n_837) [] [([T, T, F, T, F, E, F, T, E, E, T, F, T, F, F], [T, T, F, T, F, F, E, T, E, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_858 trivial)

theorem n_860 : UpperZero (tf [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F] [T, T, F, T, F, T, F, E, E, E, T, F, T, F, F] (by decide +kernel) n_859) [[T, T, F, T, F, E, T, F, E, E, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2065 trivial)
    trivial

theorem n_861 : UpperZero (tf [T, T, F, T, F, F, T, E, E, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, F, T, E, T, F, F] [T, T, F, T, F, F, T, E, E, F, T, F, T, E, F] (by decide +kernel) n_848) [[T, T, F, T, F, F, T, E, E, F, E, T, T, F, F]] [([T, T, F, T, F, F, E, T, E, F, T, E, T, F, F], [T, T, F, T, F, F, E, T, F, E, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4359 trivial)
    (And.intro n_825 trivial)

theorem n_862 : UpperZero (tf [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F] [T, T, F, T, F, F, T, E, E, F, T, E, T, F, F] (by decide +kernel) n_861) [] [([T, T, F, T, F, F, E, T, E, E, T, F, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_831 trivial)

theorem n_863 : UpperZero (tf [T, T, F, F, E, T, T, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1649)) [[T, T, F, F, E, T, T, F, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3244 trivial)
    trivial

theorem n_864 : UpperZero (tf [T, T, F, F, E, T, T, F, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, F, E, T, F, T, E, F] [T, T, F, F, E, T, T, F, F, E, T, F, T, F, E] (by decide +kernel) n_863) [[T, T, F, F, E, T, T, F, F, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1644 trivial)
    trivial

theorem n_865 : UpperZero (tf [T, T, F, F, E, T, T, F, F, E, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, F, E, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, F, E, T, E, T, F, F] [T, T, F, F, E, T, T, F, F, E, T, F, T, E, F] (by decide +kernel) n_864) [[T, T, F, F, E, T, T, F, F, E, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4198 trivial)
    trivial

theorem n_866 : UpperZero (tf [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F] [T, T, F, F, E, T, T, F, F, E, T, E, T, F, F] (by decide +kernel) n_865) [[T, T, F, F, E, T, T, F, E, F, E, T, T, F, F]] [([T, T, F, F, E, T, E, F, T, F, T, E, T, F, F], [T, T, F, F, E, T, F, E, T, F, T, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1565 trivial)
    (And.intro n_613 trivial)

theorem n_867 : UpperZero (tf [T, T, F, F, E, T, T, F, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, F, E, E, T, F, T, F, F] [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F] (by decide +kernel) n_866) [] [([T, T, F, F, E, T, E, F, T, E, T, F, T, F, F], [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_614 trivial)

theorem n_868 : UpperZero (tf [T, T, F, T, F, E, T, F, E, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, E, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, E, E, T, F, T, F, F] [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F] (by decide +kernel) n_862) [] [([T, T, F, E, F, T, T, F, E, E, T, F, T, F, F], [T, T, F, F, E, T, T, F, E, E, T, F, T, F, F]), ([T, T, F, T, F, E, E, F, T, E, T, F, T, F, F], [T, T, F, T, F, E, F, E, T, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_867 (And.intro n_624 trivial))

theorem n_869 : UpperZero (tf [T, T, F, T, F, T, E, E, F, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, E, F, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, E, F, E, T, F, T, F, F] [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F] (by decide +kernel) n_860) [] [([T, T, F, T, F, E, T, E, F, E, T, F, T, F, F], [T, T, F, T, F, E, T, F, E, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_868 trivial)

theorem n_870 : UpperZero (tf [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F] [T, T, F, T, F, T, E, F, T, E, E, F, T, F, F] (by decide +kernel) n_839) [] [([T, T, F, T, F, E, T, E, T, F, E, F, T, F, F], [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F]), ([T, T, F, T, F, T, E, E, E, F, T, F, T, F, F], [T, T, F, T, F, T, E, E, F, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_856 (And.intro n_869 trivial))

theorem n_871 : UpperZero (tf [T, T, F, T, E, T, F, E, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, F, E, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, E, T, F, E, T, F, T, F, E, F, F] [T, T, F, T, F, T, E, E, T, F, T, F, E, F, F] (by decide +kernel) n_819) [] [([T, T, F, E, T, T, F, E, T, F, T, F, E, F, F], [T, T, F, E, T, T, F, F, T, E, T, F, E, F, F]), ([T, T, F, T, E, E, F, T, T, F, T, F, E, F, F], [T, T, F, T, E, F, E, T, T, F, T, F, E, F, F]), ([T, T, F, T, E, T, F, E, T, F, E, F, T, F, F], [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_432 (And.intro n_606 (And.intro n_870 trivial)))

theorem n_872 : UpperZero (tf [T, T, F, T, F, T, E, T, E, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, E, T, E, F, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, T, E, T, E, F, E, F, T, F, F] [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F] (by decide +kernel) n_816) [[T, T, F, T, F, E, T, T, E, F, E, F, T, F, F]] [([T, T, F, T, F, T, E, E, T, F, E, F, T, F, F], [T, T, F, T, F, T, E, F, T, E, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4364 trivial)
    (And.intro n_839 trivial)

theorem n_873 : UpperZero (tf [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F] (lfZero_of_reply [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F] [T, T, F, T, F, T, E, T, E, F, E, F, T, F, F] (by decide +kernel) n_872) [[T, T, F, E, T, T, F, T, E, F, E, F, T, F, F]] [([T, T, F, T, E, T, F, E, T, F, E, F, T, F, F], [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4367 trivial)
    (And.intro n_870 trivial)

theorem n_874 : UpperZero (tf [T, T, E, T, F, T, F, T, E, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, T, F, T, E, F, T, F, E, F, F] (lfZero_of_reply [T, T, E, T, F, T, F, T, E, F, T, F, E, F, F] [T, T, F, T, E, T, F, T, E, F, T, F, E, F, F] (by decide +kernel) n_818) [] [([T, E, T, T, F, T, F, T, E, F, T, F, E, F, F], [T, E, T, T, F, T, F, T, E, F, T, F, F, E, F]), ([T, T, E, T, F, T, F, E, T, F, T, F, E, F, F], [T, T, F, T, E, T, F, E, T, F, T, F, E, F, F]), ([T, T, E, T, F, T, F, T, E, F, E, F, T, F, F], [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_732 (And.intro n_871 (And.intro n_873 trivial)))

theorem n_875 : UpperZero (tf [T, T, F, T, E, T, T, E, F, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, T, E, F, F, E, F, T, F, F] (lfZero_of_mirror_dec [T, T, F, T, E, T, T, E, F, F, E, F, T, F, F] (by decide +kernel)) [[T, T, F, E, T, T, T, E, F, F, E, F, T, F, F]] [([T, T, F, T, E, T, E, T, F, F, E, F, T, F, F], [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4370 trivial)
    (And.intro n_873 trivial)

theorem n_876 : UpperZero (tf [T, T, E, T, F, T, T, E, F, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, T, T, E, F, F, T, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, F, T, T, E, F, F, T, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, F, T, T, E, F, F, T, F, E, F, F], [T, E, T, T, F, T, T, E, F, F, T, F, F, E, F]), ([T, T, E, T, F, T, E, T, F, F, T, F, E, F, F], [T, T, E, T, F, T, F, T, E, F, T, F, E, F, F]), ([T, T, E, T, F, T, T, E, F, F, E, F, T, F, F], [T, T, F, T, E, T, T, E, F, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_733 (And.intro n_874 (And.intro n_875 trivial)))

theorem n_877 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4373)) [[T, T, T, F, F, T, F, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4376 trivial)
    trivial

theorem n_878 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4374)) [] [([T, T, T, F, F, T, F, T, F, F, E, T, E, F, E], [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_877 trivial)

theorem n_879 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, F, T, E, E, E, F] [T, T, T, F, F, T, F, T, F, F, T, E, E, F, E] (by decide +kernel) n_878) [[T, T, T, F, F, T, F, T, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4379 trivial)
    trivial

theorem n_880 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, T, F, E, E, F] [T, T, T, F, F, T, F, T, F, F, T, E, E, E, F] (by decide +kernel) n_879) [[T, T, T, F, F, T, F, E, F, T, T, F, E, E, F], [T, T, T, F, F, T, F, T, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4382 (And.intro z_4384 trivial))
    trivial

theorem n_881 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, T, E, F, E, F] [T, T, T, F, F, T, F, T, F, E, T, F, E, E, F] (by decide +kernel) n_880) [[T, T, T, F, F, T, F, E, F, T, T, E, F, E, F], [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4386 (And.intro z_4388 trivial))
    trivial

theorem n_882 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, T, E, E, F, F] [T, T, T, F, F, T, F, T, F, E, T, E, F, E, F] (by decide +kernel) n_881) [[T, T, T, F, F, T, F, E, F, T, T, E, E, F, F], [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4391 (And.intro z_4392 trivial))
    trivial

theorem n_883 : UpperZero (tf [T, T, T, F, F, T, F, T, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, F, T, E, E, F, F] [T, T, T, F, F, T, F, T, F, E, T, E, E, F, F] (by decide +kernel) n_882) [[T, T, T, F, F, T, F, T, E, F, E, T, E, F, F]] [([T, T, T, F, F, T, F, E, T, F, T, E, E, F, F], [T, T, T, F, F, T, F, F, T, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4395 trivial)
    (And.intro n_458 trivial)

theorem n_884 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, T, F, E, F, F] [T, T, T, F, F, T, F, T, E, F, T, E, E, F, F] (by decide +kernel) n_883) [[T, T, T, F, F, T, F, T, E, E, E, F, T, F, F]] [([T, T, T, F, F, T, F, E, T, E, T, F, E, F, F], [T, T, T, F, F, T, F, E, T, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4396 trivial)
    (And.intro n_459 trivial)

theorem n_885 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, T, E, F, F, F] [T, T, T, F, F, T, F, T, E, E, T, F, E, F, F] (by decide +kernel) n_884) [[T, T, T, F, F, T, F, T, E, E, E, T, F, F, F]] [([T, T, T, F, F, T, F, E, T, E, T, E, F, F, F], [T, T, T, F, F, T, F, E, T, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1180 trivial)
    (And.intro n_460 trivial)

theorem n_886 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4408)) [[T, T, T, F, F, E, F, T, E, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2433 trivial)
    trivial

theorem n_887 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, T, F, E, F, F] [T, T, T, F, F, T, F, E, E, T, T, F, F, E, F] (by decide +kernel) n_886) [[T, T, T, F, F, E, F, T, E, T, T, F, E, F, F]] [([T, T, T, F, F, T, F, E, E, T, E, F, T, F, F], [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 trivial)
    (And.intro n_244 trivial)

theorem n_888 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, T, E, F, F, F] [T, T, T, F, F, T, F, E, E, T, T, F, E, F, F] (by decide +kernel) n_887) [[T, T, T, F, F, E, F, T, E, T, T, E, F, F, F]] [([T, T, T, F, F, T, F, E, E, T, E, T, F, F, F], [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4409 trivial)
    (And.intro n_189 trivial)

theorem n_889 : UpperZero (tf [T, T, T, F, F, T, E, F, E, T, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, E, T, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, E, T, T, E, F, F, F] [T, T, T, F, F, T, F, E, E, T, T, E, F, F, F] (by decide +kernel) n_888) [] [([T, T, T, F, F, E, T, F, E, T, T, E, F, F, F], [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, T, F, F, T, E, F, E, T, E, T, F, F, F], [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_475 (And.intro n_245 trivial))

theorem n_890 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, F, E, T, E, F, E] [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E] (by decide +kernel) n_877) [[T, T, T, F, F, T, F, T, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4378 trivial)
    trivial

theorem n_891 : UpperZero (tf [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F] [T, T, T, F, F, T, F, T, F, F, E, T, E, F, E] (by decide +kernel) n_890) [[T, T, T, F, F, T, F, T, F, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4410 trivial)
    trivial

theorem n_892 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, F, T, E, E, F] [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F] (by decide +kernel) n_891) [[T, T, T, F, F, T, F, T, F, E, F, E, T, E, F]] [([T, T, T, F, F, T, F, E, F, T, F, T, E, E, F], [T, T, T, F, F, T, F, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4412 trivial)
    (And.intro n_185 trivial)

theorem n_893 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F] [T, T, T, F, F, T, F, T, F, E, F, T, E, E, F] (by decide +kernel) n_892) [[T, T, T, F, F, T, F, T, F, E, E, E, F, T, F]] [([T, T, T, F, F, T, F, E, F, T, E, T, F, E, F], [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4413 trivial)
    (And.intro n_186 trivial)

theorem n_894 : UpperZero (tf [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F] [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F] (by decide +kernel) n_893) [[T, T, T, F, F, T, F, T, F, E, E, E, T, F, F]] [([T, T, T, F, F, T, F, E, F, T, E, T, E, F, F], [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4394 trivial)
    (And.intro n_187 trivial)

theorem n_895 : UpperZero (tf [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F] [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F] (by decide +kernel) n_894) [[T, T, T, F, F, T, F, T, E, F, E, E, T, F, F]] [([T, T, T, F, F, T, F, E, T, F, E, T, E, F, F], [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4414 trivial)
    (And.intro n_182 trivial)

theorem n_896 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, F, T, E, F, F] [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F] (by decide +kernel) n_895) [[T, T, T, F, F, T, F, T, E, E, F, E, T, F, F]] [([T, T, T, F, F, T, F, E, T, E, F, T, E, F, F], [T, T, T, F, F, T, F, E, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4415 trivial)
    (And.intro n_183 trivial)

theorem n_897 : UpperZero (tf [T, T, T, F, F, T, F, T, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, T, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, T, E, E, E, T, F, F, F] [T, T, T, F, F, T, F, T, E, E, F, T, E, F, F] (by decide +kernel) n_896) [] [([T, T, T, F, F, T, F, E, T, E, E, T, F, F, F], [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_184 trivial)

theorem n_898 : UpperZero (tf [T, T, T, F, F, T, E, T, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, F, E, T, E, F, F, F] [T, T, T, F, F, T, F, T, E, E, T, E, F, F, F] (by decide +kernel) n_885) [[T, T, T, F, F, E, T, T, F, E, T, E, F, F, F]] [([T, T, T, F, F, T, E, E, F, T, T, E, F, F, F], [T, T, T, F, F, T, E, F, E, T, T, E, F, F, F]), ([T, T, T, F, F, T, E, T, F, E, E, T, F, F, F], [T, T, T, F, F, T, F, T, E, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4405 trivial)
    (And.intro n_889 (And.intro n_897 trivial))

theorem n_899 : UpperZero (tf [T, T, T, F, F, T, E, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, E, F, T, E, F, F, F] [T, T, T, F, F, T, E, T, F, E, T, E, F, F, F] (by decide +kernel) n_898) [[T, T, T, F, F, E, T, T, E, F, T, E, F, F, F], [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F]] [([T, T, T, F, F, T, E, E, T, F, T, E, F, F, F], [T, T, T, F, F, T, E, F, T, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1233 (And.intro z_1272 trivial))
    (And.intro n_462 trivial)

theorem n_900 : UpperZero (tf [T, T, T, F, F, T, E, E, F, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, F, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, F, T, F, T, E, F, F] [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F] (by decide +kernel) n_245) [[T, T, T, F, F, T, E, E, F, T, F, E, T, F, F]] [([T, T, T, F, F, E, T, E, F, T, F, T, E, F, F], [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4455 trivial)
    (And.intro n_247 trivial)

theorem n_901 : UpperZero (tf [T, T, T, F, F, T, E, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, F, E, E, T, F, F, F] [T, T, T, F, F, T, F, T, E, E, E, T, F, F, F] (by decide +kernel) n_897) [[T, T, T, F, F, E, T, T, F, E, E, T, F, F, F]] [([T, T, T, F, F, T, E, E, F, T, E, T, F, F, F], [T, T, T, F, F, T, E, E, F, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1232 trivial)
    (And.intro n_900 trivial)

theorem n_902 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4458)) [[T, T, T, F, F, E, T, T, F, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4461 trivial)
    trivial

theorem n_903 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, E, T, F, E, F] [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F] (by decide +kernel) n_902) [[T, T, T, F, F, E, T, T, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4462 trivial)
    trivial

theorem n_904 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, E, T, E, F, F] [T, T, T, F, F, E, T, T, F, F, E, T, F, E, F] (by decide +kernel) n_903) [[T, T, T, F, F, E, T, T, F, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4403 trivial)
    trivial

theorem n_905 : UpperZero (tf [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F] [T, T, T, F, F, E, T, T, F, F, E, T, E, F, F] (by decide +kernel) n_904) [[T, T, T, F, F, E, T, T, F, E, F, E, T, F, F]] [([T, T, T, F, F, E, T, E, F, T, F, T, E, F, F], [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1174 trivial)
    (And.intro n_247 trivial)

theorem n_906 : UpperZero (tf [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F] [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F] (by decide +kernel) n_905) [[T, T, T, F, F, E, T, E, F, T, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4464 trivial)
    trivial

theorem n_907 : UpperZero (tf [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F] [T, T, T, F, F, T, E, T, F, E, E, T, F, F, F] (by decide +kernel) n_901) [] [([T, T, T, F, F, E, T, T, E, F, E, T, F, F, F], [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F]), ([T, T, T, F, F, T, E, E, T, F, E, T, F, F, F], [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_906 (And.intro n_246 trivial))

theorem n_908 : UpperZero (tf [T, T, T, F, E, T, F, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, T, E, F, T, E, F, F, F] [T, T, T, F, F, T, E, T, E, F, T, E, F, F, F] (by decide +kernel) n_899) [[T, T, E, F, T, T, F, T, E, F, T, E, F, F, F]] [([T, T, T, F, E, T, F, E, T, F, T, E, F, F, F], [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F]), ([T, T, T, F, E, T, F, T, E, F, E, T, F, F, F], [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4453 trivial)
    (And.intro n_477 (And.intro n_907 trivial))

theorem n_909 : UpperZero (tf [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4470)) [[E, F, T, T, T, T, F, T, F, F, F, T, E, E, F], [T, F, E, T, T, T, F, T, F, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4477 (And.intro z_4480 trivial))
    trivial

theorem n_910 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4473)) [[T, T, F, E, T, T, F, T, F, F, F, E, T, E, F]] [([T, E, F, T, T, T, F, T, F, F, F, T, E, E, F], [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4483 trivial)
    (And.intro n_909 trivial)

theorem n_911 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, T, F, E, F] [T, T, F, E, T, T, F, T, F, F, F, T, E, E, F] (by decide +kernel) n_910) [[T, E, F, T, T, T, F, T, F, F, E, T, F, E, F], [T, T, F, E, T, T, F, T, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4489 (And.intro z_4490 trivial))
    trivial

theorem n_912 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, T, E, F, F] [T, T, F, E, T, T, F, T, F, F, E, T, F, E, F] (by decide +kernel) n_911) [[T, E, F, T, T, T, F, T, F, F, E, T, E, F, F], [T, T, F, E, T, T, F, T, F, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4494 (And.intro z_1379 trivial))
    trivial

theorem n_913 : UpperZero (tf [T, T, F, E, T, T, F, T, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, E, F, T, E, F, F] [T, T, F, E, T, T, F, T, F, F, E, T, E, F, F] (by decide +kernel) n_912) [[T, E, F, T, T, T, F, T, F, E, F, T, E, F, F], [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F]] [([T, T, F, E, T, T, F, E, F, T, F, T, E, F, F], [T, T, F, E, T, T, F, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4499 (And.intro z_1169 trivial))
    (And.intro n_165 trivial)

theorem n_914 : UpperZero (tf [T, T, F, E, T, T, F, T, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, E, E, T, F, F, F] [T, T, F, E, T, T, F, T, F, E, F, T, E, F, F] (by decide +kernel) n_913) [[T, E, F, T, T, T, F, T, F, E, E, T, F, F, F], [T, T, F, E, T, T, F, E, F, T, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4502 (And.intro z_2177 trivial))
    trivial

theorem n_915 : UpperZero (tf [T, T, F, E, T, T, F, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, E, F, E, T, F, F, F] [T, T, F, E, T, T, F, T, F, E, E, T, F, F, F] (by decide +kernel) n_914) [[T, E, F, T, T, T, F, T, E, F, E, T, F, F, F]] [([T, T, F, E, T, T, F, E, T, F, E, T, F, F, F], [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4505 trivial)
    (And.intro n_166 trivial)

theorem n_916 : UpperZero (tf [T, T, T, F, E, T, F, T, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, T, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, T, E, F, E, T, F, F, F] [T, T, T, F, F, T, E, T, E, F, E, T, F, F, F] (by decide +kernel) n_907) [] [([T, T, E, F, T, T, F, T, E, F, E, T, F, F, F], [T, T, F, E, T, T, F, T, E, F, E, T, F, F, F]), ([T, T, T, F, E, T, F, E, T, F, E, T, F, F, F], [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_915 (And.intro n_251 trivial))

theorem n_917 : UpperZero (tf [T, T, T, E, F, T, F, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, F, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, T, F, T, E, F, T, E, F, F, F] [T, T, T, F, E, T, F, T, E, F, T, E, F, F, F] (by decide +kernel) n_908) [] [([T, T, E, T, F, T, F, T, E, F, T, E, F, F, F], [T, T, E, T, F, T, F, T, E, F, T, F, E, F, F]), ([T, T, T, E, F, T, F, E, T, F, T, E, F, F, F], [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F]), ([T, T, T, E, F, T, F, T, E, F, E, T, F, F, F], [T, T, T, F, E, T, F, T, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_874 (And.intro n_483 (And.intro n_916 trivial)))

theorem n_918 : UpperZero (tf [T, F, T, E, T, T, F, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, T, E, T, T, F, T, F, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4523)) [[T, F, T, E, T, T, F, T, F, F, E, E, F, T, F]] [([T, F, E, T, T, T, F, T, F, F, E, T, F, E, F], [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4524 trivial)
    (And.intro n_909 trivial)

theorem n_919 : UpperZero (tf [T, E, T, F, T, T, F, T, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, T, F, T, F, F, E, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, T, F, T, F, F, E, T, F, E, F] [T, F, T, E, T, T, F, T, F, F, E, T, F, E, F] (by decide +kernel) n_918) [[E, T, T, F, T, T, F, T, F, F, E, T, F, E, F], [T, E, T, F, T, T, F, T, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3730 (And.intro z_4525 trivial))
    trivial

theorem n_920 : UpperZero (tf [T, E, T, F, T, T, F, T, F, E, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, T, F, T, F, E, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, T, F, T, F, E, F, T, F, E, F] [T, E, T, F, T, T, F, T, F, F, E, T, F, E, F] (by decide +kernel) n_919) [[E, T, T, F, T, T, F, T, F, E, F, T, F, E, F], [T, E, T, F, T, T, F, E, F, T, F, T, F, E, F], [T, E, T, F, T, T, F, T, F, E, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4527 (And.intro z_4444 (And.intro z_4528 trivial)))
    trivial

theorem n_921 : UpperZero (tf [T, E, T, F, T, T, F, T, E, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, T, F, T, E, F, F, T, F, E, F] (lfZero_of_reply [T, E, T, F, T, T, F, T, E, F, F, T, F, E, F] [T, E, T, F, T, T, F, T, F, E, F, T, F, E, F] (by decide +kernel) n_920) [[E, T, T, F, T, T, F, T, E, F, F, T, F, E, F], [T, E, T, F, T, T, F, E, T, F, F, T, F, E, F], [T, E, T, F, T, T, F, T, E, F, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4515 (And.intro z_4544 (And.intro z_4545 trivial)))
    trivial

theorem n_922 : UpperZero (tf [T, E, T, F, T, T, T, E, F, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, T, T, E, F, F, F, T, F, E, F] (lfZero_of_mirror_dec [T, E, T, F, T, T, T, E, F, F, F, T, F, E, F] (by decide +kernel)) [[E, T, T, F, T, T, T, E, F, F, F, T, F, E, F], [T, E, T, F, T, T, T, E, F, F, F, E, F, T, F]] [([T, E, T, F, T, T, E, T, F, F, F, T, F, E, F], [T, E, T, F, T, T, F, T, E, F, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4520 (And.intro z_4546 trivial))
    (And.intro n_921 trivial)

theorem n_923 : UpperZero (tf [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4469)) [[E, F, T, T, T, T, F, T, F, F, F, E, T, F, E], [T, F, E, T, T, T, F, T, F, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4563 (And.intro z_4564 trivial))
    trivial

theorem n_924 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4472)) [[T, T, F, E, T, T, F, T, F, F, F, E, E, F, T]] [([T, E, F, T, T, T, F, T, F, F, F, E, T, F, E], [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4565 trivial)
    (And.intro n_923 trivial)

theorem n_925 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F] [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E] (by decide +kernel) n_924) [[T, E, F, T, T, T, F, T, F, F, F, E, T, E, F], [T, T, F, E, T, T, F, T, F, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4568 (And.intro z_4569 trivial))
    trivial

theorem n_926 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, F, T, E, F] [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F] (by decide +kernel) n_925) [[T, E, F, T, T, T, F, T, F, F, E, F, T, E, F], [T, T, F, E, T, T, F, T, F, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4570 (And.intro z_218 trivial))
    trivial

theorem n_927 : UpperZero (tf [T, T, F, E, T, T, F, T, F, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, F, E, E, T, F, F] [T, T, F, E, T, T, F, T, F, F, E, F, T, E, F] (by decide +kernel) n_926) [[T, E, F, T, T, T, F, T, F, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4571 trivial)
    trivial

theorem n_928 : UpperZero (tf [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F] [T, T, F, E, T, T, F, T, F, F, E, E, T, F, F] (by decide +kernel) n_927) [[T, E, F, T, T, T, F, T, F, E, F, E, T, F, F], [T, T, F, E, T, T, F, E, F, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4560 (And.intro z_4573 trivial))
    trivial

theorem n_929 : UpperZero (tf [T, T, F, E, T, T, F, T, E, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, E, F, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, E, F, F, T, E, F, F] [T, T, F, E, T, T, F, T, F, E, F, T, E, F, F] (by decide +kernel) n_913) [[T, E, F, T, T, T, F, T, E, F, F, T, E, F, F]] [([T, T, F, E, T, T, F, E, T, F, F, T, E, F, F], [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F]), ([T, T, F, E, T, T, F, T, E, F, F, E, T, F, F], [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4561 trivial)
    (And.intro n_164 (And.intro n_928 trivial))

theorem n_930 : UpperZero (tf [T, T, F, E, T, T, F, T, E, F, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, T, E, F, F, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, T, E, F, F, E, T, F, F] [T, T, F, E, T, T, F, T, F, E, F, E, T, F, F] (by decide +kernel) n_928) [[T, E, F, T, T, T, F, T, E, F, F, E, T, F, F], [T, T, F, E, T, T, F, E, T, F, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4579 (And.intro z_4577 trivial))
    trivial

theorem n_931 : UpperZero (tf [T, T, E, F, T, T, F, T, E, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, T, F, T, E, F, F, T, E, F, F] (lfZero_of_reply [T, T, E, F, T, T, F, T, E, F, F, T, E, F, F] [T, T, F, E, T, T, F, T, E, F, F, T, E, F, F] (by decide +kernel) n_929) [[T, T, E, F, T, T, F, E, T, F, F, T, E, F, F]] [([T, E, T, F, T, T, F, T, E, F, F, T, E, F, F], [T, E, T, F, T, T, F, T, E, F, F, T, F, E, F]), ([T, T, E, F, T, T, F, T, E, F, F, E, T, F, F], [T, T, F, E, T, T, F, T, E, F, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4578 trivial)
    (And.intro n_921 (And.intro n_930 trivial))

theorem n_932 : UpperZero (tf [T, T, F, E, T, T, T, E, F, F, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, E, F, F, F, E, T, F, F] (lfZero_of_mirror_dec [T, T, F, E, T, T, T, E, F, F, F, E, T, F, F] (by decide +kernel)) [[T, E, F, T, T, T, T, E, F, F, F, E, T, F, F]] [([T, T, F, E, T, T, E, T, F, F, F, E, T, F, F], [T, T, F, E, T, T, F, T, E, F, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4582 trivial)
    (And.intro n_930 trivial)

theorem n_933 : UpperZero (tf [T, T, E, F, T, T, T, E, F, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, E, F, T, T, T, E, F, F, F, T, E, F, F] (lfZero_of_mirror_dec [T, T, E, F, T, T, T, E, F, F, F, T, E, F, F] (by decide +kernel)) [] [([T, E, T, F, T, T, T, E, F, F, F, T, E, F, F], [T, E, T, F, T, T, T, E, F, F, F, T, F, E, F]), ([T, T, E, F, T, T, E, T, F, F, F, T, E, F, F], [T, T, E, F, T, T, F, T, E, F, F, T, E, F, F]), ([T, T, E, F, T, T, T, E, F, F, F, E, T, F, F], [T, T, F, E, T, T, T, E, F, F, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_922 (And.intro n_931 (And.intro n_932 trivial)))

theorem n_934 : UpperZero (tf [T, T, T, F, E, T, T, E, F, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, E, F, F, E, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, E, T, T, E, F, F, E, T, F, F, F] (by decide +kernel)) [] [([T, T, E, F, T, T, T, E, F, F, E, T, F, F, F], [T, T, E, F, T, T, T, E, F, F, F, T, E, F, F]), ([T, T, T, F, E, T, E, T, F, F, E, T, F, F, F], [T, T, T, F, E, T, F, T, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_933 (And.intro n_916 trivial))

theorem n_935 : UpperZero (tf [T, T, T, E, F, T, T, E, F, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, T, E, F, F, T, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, F, T, T, E, F, F, T, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, F, T, T, E, F, F, T, E, F, F, F], [T, T, E, T, F, T, T, E, F, F, T, F, E, F, F]), ([T, T, T, E, F, T, E, T, F, F, T, E, F, F, F], [T, T, T, E, F, T, F, T, E, F, T, E, F, F, F]), ([T, T, T, E, F, T, T, E, F, F, E, T, F, F, F], [T, T, T, F, E, T, T, E, F, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_876 (And.intro n_917 (And.intro n_934 trivial)))

theorem n_936 : UpperZero (tf [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4585)) [[T, T, T, T, F, F, F, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4588 trivial)
    trivial

theorem n_937 : UpperZero (tf [T, T, T, T, F, F, F, T, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4586)) [] [([T, T, T, T, F, F, F, T, F, F, E, T, E, F, E], [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_936 trivial)

theorem n_938 : UpperZero (tf [T, T, T, T, F, F, F, T, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, F, T, E, E, E, F] [T, T, T, T, F, F, F, T, F, F, T, E, E, F, E] (by decide +kernel) n_937) [[T, T, T, T, F, F, F, T, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4591 trivial)
    trivial

theorem n_939 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, T, F, E, E, F] [T, T, T, T, F, F, F, T, F, F, T, E, E, E, F] (by decide +kernel) n_938) [[T, T, T, T, F, F, F, E, F, T, T, F, E, E, F], [T, T, T, T, F, F, F, T, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4592 (And.intro z_4594 trivial))
    trivial

theorem n_940 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, T, E, F, E, F] [T, T, T, T, F, F, F, T, F, E, T, F, E, E, F] (by decide +kernel) n_939) [[T, T, T, T, F, F, F, E, F, T, T, E, F, E, F], [T, T, T, T, F, F, F, T, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4595 (And.intro z_4597 trivial))
    trivial

theorem n_941 : UpperZero (tf [T, T, T, T, F, F, F, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, F, E, T, E, E, F, F] [T, T, T, T, F, F, F, T, F, E, T, E, F, E, F] (by decide +kernel) n_940) [[T, T, T, T, F, F, F, E, F, T, T, E, E, F, F], [T, T, T, T, F, F, F, T, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4598 (And.intro z_4599 trivial))
    trivial

theorem n_942 : UpperZero (tf [T, T, T, T, F, F, F, T, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, F, T, E, E, F, F] [T, T, T, T, F, F, F, T, F, E, T, E, E, F, F] (by decide +kernel) n_941) [[T, T, T, T, F, F, F, E, T, F, T, E, E, F, F], [T, T, T, T, F, F, F, T, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_117 (And.intro z_4601 trivial))
    trivial

theorem n_943 : UpperZero (tf [T, T, T, T, F, F, F, T, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, E, T, F, E, F, F] [T, T, T, T, F, F, F, T, E, F, T, E, E, F, F] (by decide +kernel) n_942) [[T, T, T, T, F, F, F, E, T, E, T, F, E, F, F], [T, T, T, T, F, F, F, T, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_130 (And.intro z_4602 trivial))
    trivial

theorem n_944 : UpperZero (tf [T, T, T, T, F, F, F, T, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, T, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, T, E, E, T, E, F, F, F] [T, T, T, T, F, F, F, T, E, E, T, F, E, F, F] (by decide +kernel) n_943) [[T, T, T, T, F, F, F, E, T, E, T, E, F, F, F], [T, T, T, T, F, F, F, T, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_267 (And.intro z_144 trivial))
    trivial

theorem n_945 : UpperZero (tf [T, T, T, T, F, F, E, T, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, F, E, T, E, F, F, F] [T, T, T, T, F, F, F, T, E, E, T, E, F, F, F] (by decide +kernel) n_944) [[T, T, T, T, F, F, E, E, F, T, T, E, F, F, F], [T, T, T, T, F, F, E, T, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1637 (And.intro z_1140 trivial))
    trivial

theorem n_946 : UpperZero (tf [T, T, T, T, F, F, E, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, E, F, T, E, F, F, F] [T, T, T, T, F, F, E, T, F, E, T, E, F, F, F] (by decide +kernel) n_945) [[T, T, T, T, F, F, E, E, T, F, T, E, F, F, F], [T, T, T, T, F, F, E, T, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1238 (And.intro z_154 trivial))
    trivial

theorem n_947 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4606)) [[T, T, T, T, F, F, F, F, E, T, T, F, E, E, F], [T, T, T, T, F, F, F, F, T, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4607 (And.intro z_115 trivial))
    trivial

theorem n_948 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, T, E, T, E, F, E, F] [T, T, T, T, F, F, F, F, T, E, T, F, E, E, F] (by decide +kernel) n_947) [[T, T, T, T, F, F, F, F, E, T, T, E, F, E, F], [T, T, T, T, F, F, F, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4608 (And.intro z_1125 trivial))
    trivial

theorem n_949 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, T, E, T, E, E, F, F] [T, T, T, T, F, F, F, F, T, E, T, E, F, E, F] (by decide +kernel) n_948) [[T, T, T, T, F, F, F, F, E, T, T, E, E, F, F]] [([T, T, T, T, F, F, F, F, T, E, E, T, E, F, F], [T, T, T, T, F, F, F, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4609 trivial)
    (And.intro n_288 trivial)

theorem n_950 : UpperZero (tf [T, T, T, T, F, F, F, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, F, T, E, E, F, F] [T, T, T, T, F, F, F, F, T, E, T, E, E, F, F] (by decide +kernel) n_949) [] [([T, T, T, T, F, F, F, E, T, F, E, T, E, F, F], [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_289 trivial)

theorem n_951 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, T, F, E, F, F] [T, T, T, T, F, F, F, E, T, F, T, E, E, F, F] (by decide +kernel) n_950) [[T, T, T, T, F, F, F, E, E, T, T, F, E, F, F], [T, T, T, T, F, F, F, E, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_266 (And.intro z_2253 trivial))
    trivial

theorem n_952 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, T, E, F, F, F] [T, T, T, T, F, F, F, E, T, E, T, F, E, F, F] (by decide +kernel) n_951) [[T, T, T, T, F, F, F, E, E, T, T, E, F, F, F]] [([T, T, T, T, F, F, F, E, T, E, E, T, F, F, F], [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1243 trivial)
    (And.intro n_291 trivial)

theorem n_953 : UpperZero (tf [T, T, T, T, F, F, E, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, F, T, E, T, E, F, F, F] [T, T, T, T, F, F, F, E, T, E, T, E, F, F, F] (by decide +kernel) n_952) [[T, T, T, T, F, F, E, F, E, T, T, E, F, F, F]] [([T, T, T, T, F, F, E, F, T, E, E, T, F, F, F], [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_138 trivial)
    (And.intro n_297 trivial)

theorem n_954 : UpperZero (tf [T, T, T, T, F, F, E, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, F, T, E, F, F, F] [T, T, T, T, F, F, E, F, T, E, T, E, F, F, F] (by decide +kernel) n_953) [] [([T, T, T, T, F, F, E, E, T, F, E, T, F, F, F], [T, T, T, T, F, F, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_298 trivial)

theorem n_955 : UpperZero (tf [T, T, T, T, F, F, E, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, T, E, E, T, F, F, F, F] [T, T, T, T, F, F, E, T, E, F, T, E, F, F, F] (by decide +kernel) n_946) [] [([T, T, T, T, F, F, E, E, T, E, T, F, F, F, F], [T, T, T, T, F, F, E, E, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_954 trivial)

theorem n_956 : UpperZero (tf [T, T, T, T, F, F, E, E, T, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, E, T, F, F, F, F] [T, T, T, T, F, F, E, E, T, F, T, E, F, F, F] (by decide +kernel) n_954) [[T, T, T, T, F, F, E, E, E, T, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4610 trivial)
    trivial

theorem n_957 : UpperZero (tf [T, T, T, T, F, E, F, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, F, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, F, T, E, E, T, F, F, F, F] [T, T, T, T, F, F, E, T, E, E, T, F, F, F, F] (by decide +kernel) n_955) [] [([T, T, T, E, F, T, F, T, E, E, T, F, F, F, F], [T, T, T, E, F, T, F, T, E, F, T, E, F, F, F]), ([T, T, T, T, F, E, F, E, T, E, T, F, F, F, F], [T, T, T, T, F, F, E, E, T, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_917 (And.intro n_956 trivial))

theorem n_958 : UpperZero (tf [T, T, T, T, F, E, T, E, F, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, E, F, E, T, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, F, E, T, E, F, E, T, F, F, F, F] (by decide +kernel)) [] [([T, T, T, E, F, T, T, E, F, E, T, F, F, F, F], [T, T, T, E, F, T, T, E, F, F, T, E, F, F, F]), ([T, T, T, T, F, E, E, T, F, E, T, F, F, F, F], [T, T, T, T, F, E, F, T, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_935 (And.intro n_957 trivial))

theorem n_959 : UpperZero (tf [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4613)) [[T, T, T, F, T, F, T, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4616 trivial)
    trivial

theorem n_960 : UpperZero (tf [T, T, T, F, T, F, T, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4614)) [] [([T, T, T, F, T, F, T, F, F, F, E, T, E, F, E], [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_959 trivial)

theorem n_961 : UpperZero (tf [T, T, T, F, T, F, T, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, F, F, T, E, E, E, F] [T, T, T, F, T, F, T, F, F, F, T, E, E, F, E] (by decide +kernel) n_960) [[T, T, T, F, T, F, T, F, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4619 trivial)
    trivial

theorem n_962 : UpperZero (tf [T, T, T, F, T, F, T, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, F, E, T, F, E, E, F] [T, T, T, F, T, F, T, F, F, F, T, E, E, E, F] (by decide +kernel) n_961) [[T, T, T, F, T, F, T, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4621 trivial)
    trivial

theorem n_963 : UpperZero (tf [T, T, T, F, T, F, T, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, F, E, T, E, F, E, F] [T, T, T, F, T, F, T, F, F, E, T, F, E, E, F] (by decide +kernel) n_962) [[T, T, T, F, T, F, T, F, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4623 trivial)
    trivial

theorem n_964 : UpperZero (tf [T, T, T, F, T, F, T, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, F, E, T, E, E, F, F] [T, T, T, F, T, F, T, F, F, E, T, E, F, E, F] (by decide +kernel) n_963) [[T, T, T, F, T, F, T, F, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4624 trivial)
    trivial

theorem n_965 : UpperZero (tf [T, T, T, F, T, F, T, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, E, F, T, E, E, F, F] [T, T, T, F, T, F, T, F, F, E, T, E, E, F, F] (by decide +kernel) n_964) [[T, T, T, F, T, F, E, F, T, F, T, E, E, F, F], [T, T, T, F, T, F, T, F, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4640 (And.intro z_4642 trivial))
    trivial

theorem n_966 : UpperZero (tf [T, T, T, F, T, F, T, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, E, E, T, F, E, F, F] [T, T, T, F, T, F, T, F, E, F, T, E, E, F, F] (by decide +kernel) n_965) [[T, T, T, F, T, F, E, F, T, E, T, F, E, F, F], [T, T, T, F, T, F, T, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4666 (And.intro z_4667 trivial))
    trivial

theorem n_967 : UpperZero (tf [T, T, T, F, T, F, T, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, F, E, E, T, E, F, F, F] [T, T, T, F, T, F, T, F, E, E, T, F, E, F, F] (by decide +kernel) n_966) [[T, T, T, F, T, F, E, F, T, E, T, E, F, F, F], [T, T, T, F, T, F, T, F, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3649 (And.intro z_4668 trivial))
    trivial

theorem n_968 : UpperZero (tf [T, T, T, F, T, F, T, E, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, E, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, E, F, E, T, E, F, F, F] [T, T, T, F, T, F, T, F, E, E, T, E, F, F, F] (by decide +kernel) n_967) [[T, T, T, F, T, F, E, T, F, E, T, E, F, F, F], [T, T, T, F, T, F, T, E, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4698 (And.intro z_4699 trivial))
    trivial

theorem n_969 : UpperZero (tf [T, T, T, F, T, F, T, E, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, E, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, E, E, F, T, E, F, F, F] [T, T, T, F, T, F, T, E, F, E, T, E, F, F, F] (by decide +kernel) n_968) [[T, T, T, F, T, F, E, T, E, F, T, E, F, F, F], [T, T, T, F, T, F, T, E, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3652 (And.intro z_3662 trivial))
    trivial

theorem n_970 : UpperZero (tf [T, T, T, F, T, F, T, E, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, T, E, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, T, E, E, E, T, F, F, F, F] [T, T, T, F, T, F, T, E, E, F, T, E, F, F, F] (by decide +kernel) n_969) [[T, T, T, F, T, F, E, T, E, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4731 trivial)
    trivial

theorem n_971 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4740)) [[T, T, T, F, T, F, F, F, E, T, T, F, E, E, F], [T, T, T, F, T, F, F, F, T, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4748 (And.intro z_4750 trivial))
    trivial

theorem n_972 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, T, E, T, E, F, E, F] [T, T, T, F, T, F, F, F, T, E, T, F, E, E, F] (by decide +kernel) n_971) [[T, T, T, F, T, F, F, F, E, T, T, E, F, E, F], [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4752 (And.intro z_4754 trivial))
    trivial

theorem n_973 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, T, E, T, E, E, F, F] [T, T, T, F, T, F, F, F, T, E, T, E, F, E, F] (by decide +kernel) n_972) [[T, T, T, F, T, F, F, F, E, T, T, E, E, F, F], [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4758 (And.intro z_4759 trivial))
    trivial

theorem n_974 : UpperZero (tf [T, T, T, F, T, F, F, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, F, T, E, E, F, F] [T, T, T, F, T, F, F, F, T, E, T, E, E, F, F] (by decide +kernel) n_973) [[T, T, T, F, T, F, F, E, T, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4639 trivial)
    trivial

theorem n_975 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, T, F, E, F, F] [T, T, T, F, T, F, F, E, T, F, T, E, E, F, F] (by decide +kernel) n_974) [[T, T, T, F, T, F, F, E, E, T, T, F, E, F, F], [T, T, T, F, T, F, F, E, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4664 (And.intro z_4665 trivial))
    trivial

theorem n_976 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, T, E, F, F, F] [T, T, T, F, T, F, F, E, T, E, T, F, E, F, F] (by decide +kernel) n_975) [[T, T, T, F, T, F, F, E, E, T, T, E, F, F, F], [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3647 (And.intro z_3648 trivial))
    trivial

theorem n_977 : UpperZero (tf [T, T, T, F, T, F, E, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, F, T, E, T, E, F, F, F] [T, T, T, F, T, F, F, E, T, E, T, E, F, F, F] (by decide +kernel) n_976) [[T, T, T, F, T, F, E, F, E, T, T, E, F, F, F], [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F]] [([T, T, T, F, E, F, T, F, T, E, T, E, F, F, F], [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4684 (And.intro z_4729 trivial))
    (And.intro n_476 trivial)

theorem n_978 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4754)) [[T, T, T, F, T, F, F, F, E, T, E, T, F, E, F], [T, T, T, F, T, F, F, F, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 (And.intro z_4760 trivial))
    trivial

theorem n_979 : UpperZero (tf [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F] [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F] (by decide +kernel) n_978) [[T, T, T, F, T, F, F, F, E, T, E, T, E, F, F], [T, T, T, F, T, F, F, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4762 (And.intro z_4638 trivial))
    trivial

theorem n_980 : UpperZero (tf [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F] [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F] (by decide +kernel) n_979) [[T, T, T, F, T, F, F, E, E, F, T, T, E, F, F], [T, T, T, F, T, F, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4763 (And.intro z_4695 trivial))
    trivial

theorem n_981 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F] [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F] (by decide +kernel) n_980) [[T, T, T, F, T, F, F, E, E, T, F, T, E, F, F], [T, T, T, F, T, F, F, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3646 (And.intro z_4764 trivial))
    trivial

theorem n_982 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_4751)) [[T, T, T, F, T, F, F, F, E, T, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4747 trivial)
    trivial

theorem n_983 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F] [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F] (by decide +kernel) n_982) [[T, T, T, F, T, F, F, F, E, E, T, T, F, E, F], [T, T, T, F, T, F, F, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4761 (And.intro z_4765 trivial))
    trivial

theorem n_984 : UpperZero (tf [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F] [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F] (by decide +kernel) n_983) [[T, T, T, F, T, F, F, F, E, E, T, T, E, F, F], [T, T, T, F, T, F, F, F, E, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4690 (And.intro z_4691 trivial))
    trivial

theorem n_985 : UpperZero (tf [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F] [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F] (by decide +kernel) n_984) [[T, T, T, F, T, F, F, E, F, E, T, T, E, F, F], [T, T, T, F, T, F, F, E, F, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4628 (And.intro z_3645 trivial))
    trivial

theorem n_986 : UpperZero (tf [T, T, T, F, T, F, F, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, E, T, F, T, E, F, F] [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F] (by decide +kernel) n_985) [[T, T, T, F, T, F, F, E, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4663 trivial)
    trivial

theorem n_987 : UpperZero (tf [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F] [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F] (by decide +kernel) n_981) [] [([T, T, T, F, T, F, F, E, E, T, E, T, F, F, F], [T, T, T, F, T, F, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_986 trivial)

theorem n_988 : UpperZero (tf [T, T, T, F, T, F, F, E, E, T, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, E, E, T, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, E, E, T, E, T, F, F, F] [T, T, T, F, T, F, F, E, E, T, F, T, E, F, F] (by decide +kernel) n_986) [[T, T, T, F, T, F, F, E, E, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4766 trivial)
    trivial

theorem n_989 : UpperZero (tf [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F] [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F] (by decide +kernel) n_987) [] [([T, T, T, F, E, F, T, F, T, E, E, T, F, F, F], [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F]), ([T, T, T, F, T, F, E, F, E, T, E, T, F, F, F], [T, T, T, F, T, F, F, E, E, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_248 (And.intro n_988 trivial))

theorem n_990 : UpperZero (tf [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F] [T, T, T, F, T, F, E, F, T, E, T, E, F, F, F] (by decide +kernel) n_977) [] [([T, T, T, F, E, F, T, E, T, F, T, E, F, F, F], [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F]), ([T, T, T, F, T, F, E, E, T, F, E, T, F, F, F], [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_597 (And.intro n_989 trivial))

theorem n_991 : UpperZero (tf [T, T, T, F, T, F, E, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, E, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, E, T, F, E, T, F, F, F] [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F] (by decide +kernel) n_989) [[T, T, T, F, E, F, T, E, T, F, E, T, F, F, F], [T, T, T, F, T, F, E, E, E, F, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3564 (And.intro z_4767 trivial))
    trivial

theorem n_992 : UpperZero (tf [T, T, T, F, T, E, F, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, F, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, F, E, T, F, T, E, F, F, F] [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F] (by decide +kernel) n_990) [] [([T, T, T, F, E, T, F, E, T, F, T, E, F, F, F], [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F]), ([T, T, T, F, T, E, F, E, T, F, E, T, F, F, F], [T, T, T, F, T, F, E, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_477 (And.intro n_991 trivial))

theorem n_993 : UpperZero (tf [T, T, T, F, T, E, E, F, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, E, F, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, E, F, T, F, T, E, F, F, F] [T, T, T, F, T, E, F, E, T, F, T, E, F, F, F] (by decide +kernel) n_992) [[T, T, T, F, T, E, E, F, T, F, E, T, F, F, F]] [([T, T, T, F, E, T, E, F, T, F, T, E, F, F, F], [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4769 trivial)
    (And.intro n_483 trivial)

theorem n_994 : UpperZero (tf [T, T, T, F, T, E, T, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, T, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, T, F, E, E, T, F, F, F, F] [T, T, T, F, T, F, T, E, E, E, T, F, F, F, F] (by decide +kernel) n_970) [] [([T, T, T, F, E, T, T, F, E, E, T, F, F, F, F], [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F]), ([T, T, T, F, T, E, E, F, T, E, T, F, F, F, F], [T, T, T, F, T, E, E, F, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_484 (And.intro n_993 trivial))

theorem n_995 : UpperZero (tf [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4772)) [[T, T, T, F, T, F, F, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4775 trivial)
    trivial

theorem n_996 : UpperZero (tf [T, T, T, F, T, F, F, T, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_4773)) [] [([T, T, T, F, T, F, F, T, F, F, E, T, E, F, E], [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_995 trivial)

theorem n_997 : UpperZero (tf [T, T, T, F, T, F, F, T, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, F, T, E, E, E, F] [T, T, T, F, T, F, F, T, F, F, T, E, E, F, E] (by decide +kernel) n_996) [[T, T, T, F, T, F, F, T, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4778 trivial)
    trivial

theorem n_998 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, T, F, E, E, F] [T, T, T, F, T, F, F, T, F, F, T, E, E, E, F] (by decide +kernel) n_997) [[T, T, T, F, T, F, F, E, F, T, T, F, E, E, F], [T, T, T, F, T, F, F, T, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4779 (And.intro z_4781 trivial))
    trivial

theorem n_999 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, T, E, F, E, F] [T, T, T, F, T, F, F, T, F, E, T, F, E, E, F] (by decide +kernel) n_998) [[T, T, T, F, T, F, F, E, F, T, T, E, F, E, F], [T, T, T, F, T, F, F, T, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4782 (And.intro z_4784 trivial))
    trivial

theorem n_1000 : UpperZero (tf [T, T, T, F, T, F, F, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, F, E, T, E, E, F, F] [T, T, T, F, T, F, F, T, F, E, T, E, F, E, F] (by decide +kernel) n_999) [[T, T, T, F, T, F, F, E, F, T, T, E, E, F, F], [T, T, T, F, T, F, F, T, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4785 (And.intro z_4786 trivial))
    trivial

theorem n_1001 : UpperZero (tf [T, T, T, F, T, F, F, T, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, F, T, E, E, F, F] [T, T, T, F, T, F, F, T, F, E, T, E, E, F, F] (by decide +kernel) n_1000) [[T, T, T, F, T, F, F, T, E, F, E, T, E, F, F]] [([T, T, T, F, T, F, F, E, T, F, T, E, E, F, F], [T, T, T, F, T, F, F, F, T, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4788 trivial)
    (And.intro n_973 trivial)

theorem n_1002 : UpperZero (tf [T, T, T, F, T, F, F, T, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, E, T, F, E, F, F] [T, T, T, F, T, F, F, T, E, F, T, E, E, F, F] (by decide +kernel) n_1001) [[T, T, T, F, T, F, F, T, E, E, E, F, T, F, F]] [([T, T, T, F, T, F, F, E, T, E, T, F, E, F, F], [T, T, T, F, T, F, F, E, T, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4789 trivial)
    (And.intro n_974 trivial)

theorem n_1003 : UpperZero (tf [T, T, T, F, T, F, F, T, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, F, T, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, F, T, E, E, T, E, F, F, F] [T, T, T, F, T, F, F, T, E, E, T, F, E, F, F] (by decide +kernel) n_1002) [[T, T, T, F, T, F, F, T, E, E, E, T, F, F, F]] [([T, T, T, F, T, F, F, E, T, E, T, E, F, F, F], [T, T, T, F, T, F, F, E, T, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4697 trivial)
    (And.intro n_975 trivial)

theorem n_1004 : UpperZero (tf [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F] [T, T, T, F, T, F, F, T, E, E, T, E, F, F, F] (by decide +kernel) n_1003) [[T, T, T, F, E, F, T, T, F, E, T, E, F, F, F], [T, T, T, F, T, F, E, E, F, T, T, E, F, F, F], [T, T, T, F, T, F, E, T, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4861 (And.intro z_4862 (And.intro z_3651 trivial)))
    trivial

theorem n_1005 : UpperZero (tf [T, T, T, F, T, F, E, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, E, F, T, E, F, F, F] [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F] (by decide +kernel) n_1004) [[T, T, T, F, E, F, T, T, E, F, T, E, F, F, F], [T, T, T, F, T, F, E, T, E, F, E, T, F, F, F]] [([T, T, T, F, T, F, E, E, T, F, T, E, F, F, F], [T, T, T, F, T, F, E, F, T, E, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4710 (And.intro z_4863 trivial))
    (And.intro n_977 trivial)

theorem n_1006 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_4864)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_1007 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, F, E, F, E] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, T, F, E, F, E] [T, T, T, F, F, E, T, T, F, F, T, F, F, E, E] (by decide +kernel) n_1006) [[T, T, T, F, F, E, T, T, F, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4866 trivial)
    trivial

theorem n_1008 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, T, F, E, E, F] [T, T, T, F, F, E, T, T, F, F, T, F, E, F, E] (by decide +kernel) n_1007) [[T, T, T, F, F, E, T, T, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4868 trivial)
    trivial

theorem n_1009 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, T, E, F, E, F] [T, T, T, F, F, E, T, T, F, F, T, F, E, E, F] (by decide +kernel) n_1008) [] [([T, T, T, F, F, E, T, T, F, F, E, T, F, E, F], [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_902 trivial)

theorem n_1010 : UpperZero (tf [T, T, T, F, F, E, T, T, F, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, F, T, E, E, F, F] [T, T, T, F, F, E, T, T, F, F, T, E, F, E, F] (by decide +kernel) n_1009) [] [([T, T, T, F, F, E, T, T, F, F, E, T, E, F, F], [T, T, T, F, F, E, T, T, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_903 trivial)

theorem n_1011 : UpperZero (tf [T, T, T, F, F, E, T, T, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, E, T, F, E, F, F] [T, T, T, F, F, E, T, T, F, F, T, E, E, F, F] (by decide +kernel) n_1010) [[T, T, T, F, F, E, T, T, F, E, E, F, T, F, F]] [([T, T, T, F, F, E, T, E, F, T, T, F, E, F, F], [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4869 trivial)
    (And.intro n_475 trivial)

theorem n_1012 : UpperZero (tf [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F] [T, T, T, F, F, E, T, T, F, E, T, F, E, F, F] (by decide +kernel) n_1011) [[T, T, T, F, F, E, T, E, F, T, T, E, F, F, F]] [([T, T, T, F, F, E, T, T, F, E, E, T, F, F, F], [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4860 trivial)
    (And.intro n_905 trivial)

theorem n_1013 : UpperZero (tf [T, T, T, F, F, E, T, T, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, E, F, T, E, F, F, F] [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F] (by decide +kernel) n_1012) [] [([T, T, T, F, F, E, T, E, T, F, T, E, F, F, F], [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F]), ([T, T, T, F, F, E, T, T, E, F, E, T, F, F, F], [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_476 (And.intro n_906 trivial))

theorem n_1014 : UpperZero (tf [T, T, T, F, F, E, T, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, T, E, E, T, F, F, F, F] [T, T, T, F, F, E, T, T, E, F, T, E, F, F, F] (by decide +kernel) n_1013) [] [([T, T, T, F, F, E, T, E, T, E, T, F, F, F, F], [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_597 trivial)

theorem n_1015 : UpperZero (tf [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F] [T, T, T, F, T, F, E, T, E, F, T, E, F, F, F] (by decide +kernel) n_1005) [] [([T, T, T, F, E, F, T, T, E, E, T, F, F, F, F], [T, T, T, F, F, E, T, T, E, E, T, F, F, F, F]), ([T, T, T, F, T, F, E, E, T, E, T, F, F, F, F], [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1014 (And.intro n_990 trivial))

theorem n_1016 : UpperZero (tf [T, T, T, F, T, E, F, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, F, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, F, T, E, E, T, F, F, F, F] [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F] (by decide +kernel) n_1015) [] [([T, T, T, F, E, T, F, T, E, E, T, F, F, F, F], [T, T, T, F, E, T, F, T, E, F, T, E, F, F, F]), ([T, T, T, F, T, E, F, E, T, E, T, F, F, F, F], [T, T, T, F, T, E, F, E, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_908 (And.intro n_992 trivial))

theorem n_1017 : UpperZero (tf [T, T, T, F, T, E, T, E, F, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, T, E, T, E, F, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, T, E, T, E, F, E, T, F, F, F, F] [T, T, T, F, T, E, T, F, E, E, T, F, F, F, F] (by decide +kernel) n_994) [] [([T, T, T, F, E, T, T, E, F, E, T, F, F, F, F], [T, T, T, F, E, T, T, F, E, E, T, F, F, F, F]), ([T, T, T, F, T, E, E, T, F, E, T, F, F, F, F], [T, T, T, F, T, E, F, T, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_600 (And.intro n_1016 trivial))

theorem n_1018 : UpperZero (tf [T, T, T, T, E, F, F, T, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, F, T, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, F, T, E, E, T, F, F, F, F] [T, T, T, T, F, E, F, T, E, E, T, F, F, F, F] (by decide +kernel) n_957) [] [([T, T, T, E, T, F, F, T, E, E, T, F, F, F, F], [T, T, T, F, T, E, F, T, E, E, T, F, F, F, F]), ([T, T, T, T, E, F, F, E, T, E, T, F, F, F, F], [T, T, T, T, F, E, F, E, T, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1016 (And.intro n_634 trivial))

theorem n_1019 : UpperZero (tf [T, T, T, T, E, F, T, E, F, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, T, E, F, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, T, E, F, E, T, F, F, F, F] [T, T, T, T, F, E, T, E, F, E, T, F, F, F, F] (by decide +kernel) n_958) [] [([T, T, T, E, T, F, T, E, F, E, T, F, F, F, F], [T, T, T, F, T, E, T, E, F, E, T, F, F, F, F]), ([T, T, T, T, E, F, E, T, F, E, T, F, F, F, F], [T, T, T, T, E, F, F, T, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1017 (And.intro n_1018 trivial))

theorem n_1020 : UpperZero (tf [T, T, T, T, T, F, E, E, E, F, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, E, E, F, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, E, E, F, T, F, F, F, F] [T, T, T, T, T, F, E, E, F, E, T, F, F, F, F] (by decide +kernel) n_728) [] [([T, T, T, T, E, F, T, E, E, F, T, F, F, F, F], [T, T, T, T, E, F, T, E, F, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1019 trivial)

theorem n_1021 : UpperZero (tf [T, T, T, T, T, E, F, E, T, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, E, F, E, T, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, E, F, E, T, F, E, F, F, F, F] [T, T, T, T, T, F, E, E, T, F, E, F, F, F, F] (by decide +kernel) n_713) [] [([T, T, T, T, E, T, F, E, T, F, E, F, F, F, F], [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F]), ([T, T, T, T, T, E, F, E, E, F, T, F, F, F, F], [T, T, T, T, T, F, E, E, E, F, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_637 (And.intro n_1020 trivial))

theorem n_1022 : UpperZero (tf [T, T, T, T, T, E, F, T, E, E, F, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, E, F, T, E, E, F, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, E, F, T, E, E, F, F, F, F, F] [T, T, T, T, T, F, E, T, E, E, F, F, F, F, F] (by decide +kernel) n_714) [] [([T, T, T, T, E, T, F, T, E, E, F, F, F, F, F], [T, T, T, T, E, T, F, T, E, F, E, F, F, F, F]), ([T, T, T, T, T, E, F, E, T, E, F, F, F, F, F], [T, T, T, T, T, E, F, E, T, F, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_638 (And.intro n_1021 trivial))

theorem n_1023 : UpperZero (tf [T, T, T, T, T, E, T, E, F, E, F, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, E, T, E, F, E, F, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, T, E, T, E, F, E, F, F, F, F, F] (by decide +kernel)) [] [([T, T, T, T, E, T, T, E, F, E, F, F, F, F, F], [T, T, T, T, E, T, T, E, F, F, E, F, F, F, F]), ([T, T, T, T, T, E, E, T, F, E, F, F, F, F, F], [T, T, T, T, T, E, F, T, E, E, F, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_639 (And.intro n_1022 trivial))

theorem n_1024 : UpperZero (tf [T, T, T, T, T, T, E, E, E, F, F, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, T, E, E, E, F, F, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, T, T, E, E, E, F, F, F, F, F, F] (by decide +kernel)) [] [([T, T, T, T, T, E, T, E, E, F, F, F, F, F, F], [T, T, T, T, T, E, T, E, F, E, F, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1023 trivial)

end Cgt.Cert_6_3
