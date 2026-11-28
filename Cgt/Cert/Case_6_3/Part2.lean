module

public import Cgt.Cert.Case_6_3.Part1

@[expose] public section

/-! Machine-generated certificate: `T^6 □^3 F^6` is infinitesimal (part 2 of 4). -/

namespace Cgt.Cert_6_3
open Cell Game

theorem z_3990 : le (tf [T, T, F, T, F, T, F, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, T, E, F, E, T, E, F, F] [([T, T, F, T, F, T, F, E, T, F, E, T, E, F, F], [T, T, F, T, F, T, F, F, T, E, E, T, E, F, F]), ([T, T, F, T, F, T, F, T, E, F, E, E, T, F, F], [T, T, F, T, F, T, F, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3985 (And.intro z_3989 trivial))

theorem z_3991 : le (tf [T, T, F, T, F, T, F, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, E, T, T, F, E] [([T, T, F, T, F, T, F, F, E, F, E, T, E, F, T], [T, T, F, T, F, T, F, F, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3935 trivial)

theorem z_3992 : le (tf [T, T, F, T, F, T, F, F, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, F, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3993 : le (tf [T, T, F, T, F, T, F, F, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, E, T, F, E, T] [([T, T, F, T, F, T, F, F, E, F, E, E, F, T, T], [T, T, F, T, F, T, F, F, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3992 trivial)

theorem z_3994 : le (tf [T, T, F, T, F, T, F, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, F, E, T] [([T, T, F, T, F, T, F, F, E, E, F, T, F, E, T], [T, T, F, T, F, T, F, F, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3993 trivial)

theorem z_3995 : le (tf [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E] [([T, T, F, T, F, T, F, F, E, E, F, T, T, F, E], [T, T, F, T, F, T, F, F, E, F, E, T, T, F, E]), ([T, T, F, T, F, T, F, F, E, T, F, E, E, F, T], [T, T, F, T, F, T, F, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3991 (And.intro z_3994 trivial))

theorem z_3996 : le (tf [T, T, F, T, F, T, F, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, T, F, E, F, E] [([T, T, F, T, F, T, F, F, E, T, E, F, T, F, E], [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3995 trivial)

theorem z_3997 : le (tf [T, T, F, T, F, T, F, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, F, E, E, F, T] [([T, T, F, T, F, T, F, F, E, T, F, E, E, F, T], [T, T, F, T, F, T, F, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3994 trivial)

theorem z_3998 : le (tf [T, T, F, T, F, T, F, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, F, T, F, E] [([T, T, F, T, F, T, F, F, E, T, E, F, T, F, E], [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E]), ([T, T, F, T, F, T, F, F, T, E, E, F, E, F, T], [T, T, F, T, F, T, F, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3995 (And.intro z_3997 trivial))

theorem z_3999 : le (tf [T, T, F, T, F, T, F, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, T, F, E, E, F] [([T, T, F, T, F, T, F, F, E, T, T, F, E, E, F], [T, T, F, T, F, T, F, F, E, T, T, F, E, F, E]), ([T, T, F, T, F, T, F, F, T, E, E, F, T, E, F], [T, T, F, T, F, T, F, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3996 (And.intro z_3998 trivial))

theorem z_4000 : le (tf [T, T, F, T, F, T, F, F, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, T, F, E, E, F] [([T, T, F, T, F, T, F, F, E, T, E, F, T, E, F], [T, T, F, T, F, T, F, F, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3982 trivial)

theorem z_4001 : le (tf [T, T, F, T, F, T, F, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, T, E, E, F] [([T, T, F, T, F, T, F, F, E, T, F, E, T, E, F], [T, T, F, T, F, T, F, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3995 trivial)

theorem z_4002 : le (tf [T, T, F, T, F, T, F, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, T, E, F, E, F] [([T, T, F, T, F, T, F, F, E, T, E, T, F, E, F], [T, T, F, T, F, T, F, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4001 trivial)

theorem z_4003 : le (tf [T, T, F, T, F, T, F, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, F, E, T, F] [([T, T, F, T, F, T, F, F, E, T, E, F, E, T, F], [T, T, F, T, F, T, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3940 trivial)

theorem z_4004 : le (tf [T, T, F, T, F, T, F, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, T, F, E, F] [([T, T, F, T, F, T, F, F, E, T, E, T, F, E, F], [T, T, F, T, F, T, F, F, E, T, F, T, E, E, F]), ([T, T, F, T, F, T, F, F, T, E, E, E, F, T, F], [T, T, F, T, F, T, F, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4001 (And.intro z_4003 trivial))

theorem z_4005 : le (tf [T, T, F, T, F, T, F, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, T, E, E, F, F] [([T, T, F, T, F, T, F, F, E, T, E, T, E, F, F], [T, T, F, T, F, T, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3959 trivial)

theorem z_4006 : le (tf [T, T, F, F, F, T, E, F, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, F, E, E, F, T, T, T, F] [([T, T, F, F, F, E, T, F, E, E, F, T, T, T, F], [T, T, F, F, F, E, T, F, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3138 trivial)

theorem z_4007 : le (tf [T, T, F, F, F, T, E, E, F, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, F, T, F, E, T, T, F] [([T, T, F, F, F, E, T, E, F, T, F, E, T, T, F], [T, T, F, F, F, E, T, F, E, T, F, E, T, T, F]), ([T, T, F, F, F, T, E, E, F, E, F, T, T, T, F], [T, T, F, F, F, T, E, F, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3139 (And.intro z_4006 trivial))

theorem z_4008 : le (tf [T, T, F, F, F, T, E, E, F, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, F, T, T, F, E, T, F] [([T, T, F, F, F, E, T, E, F, T, T, F, E, T, F], [T, T, F, F, F, E, T, F, E, T, T, F, E, T, F]), ([T, T, F, F, F, T, E, E, F, T, E, F, T, T, F], [T, T, F, F, F, T, E, E, F, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3140 (And.intro z_4007 trivial))

theorem z_4009 : le (tf [T, T, F, F, F, T, E, E, F, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, F, T, T, T, F, E, F] [([T, T, F, F, F, E, T, E, F, T, T, T, F, E, F], [T, T, F, F, F, E, T, F, E, T, T, T, F, E, F]), ([T, T, F, F, F, T, E, E, F, T, T, E, F, T, F], [T, T, F, F, F, T, E, E, F, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3141 (And.intro z_4008 trivial))

theorem z_4010 : le (tf [T, T, F, F, F, T, E, T, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, T, F, E, E, F, T, T, F] [([T, T, F, F, F, E, T, T, F, E, E, F, T, T, F], [T, T, F, F, F, E, T, T, F, E, F, E, T, T, F]), ([T, T, F, F, F, T, E, E, F, T, E, F, T, T, F], [T, T, F, F, F, T, E, E, F, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3142 (And.intro z_4007 trivial))

theorem z_4011 : le (tf [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F] [([T, T, F, F, E, T, F, E, F, T, T, F, E, T, F], [T, T, F, F, F, T, E, E, F, T, T, F, E, T, F]), ([T, T, F, F, E, T, F, T, F, E, E, F, T, T, F], [T, T, F, F, F, T, E, T, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4008 (And.intro z_4010 trivial))

theorem z_4012 : le (tf [T, T, F, F, E, T, F, T, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, F, E, T, T, F, E, F] [([T, T, F, F, E, T, F, E, F, T, T, T, F, E, F], [T, T, F, F, F, T, E, E, F, T, T, T, F, E, F]), ([T, T, F, F, E, T, F, T, F, E, T, E, F, T, F], [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4009 (And.intro z_4011 trivial))

theorem z_4013 : le (tf [T, T, F, F, E, T, F, T, T, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, T, F, E, F, E, T, F] [([T, T, F, F, E, T, F, T, E, F, T, F, E, T, F], [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4011 trivial)

theorem z_4014 : le (tf [T, T, F, F, E, T, F, T, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, T, F, E, T, F, E, F] [([T, T, F, F, E, T, F, T, E, F, T, T, F, E, F], [T, T, F, F, E, T, F, T, F, E, T, T, F, E, F]), ([T, T, F, F, E, T, F, T, T, F, E, E, F, T, F], [T, T, F, F, E, T, F, T, T, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4012 (And.intro z_4013 trivial))

theorem z_4015 : le (tf [T, T, F, F, E, T, F, T, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, T, F, T, E, E, F, F] [([T, T, F, F, E, T, F, T, T, F, E, T, E, F, F], [T, T, F, F, E, T, F, T, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4014 trivial)

theorem z_4016 : le (tf [T, T, F, T, F, F, F, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, F, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4017 : le (tf [T, T, F, T, F, F, F, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, F, E, T, T, F] [([T, T, F, T, F, F, F, E, E, E, F, T, T, T, F], [T, T, F, T, F, F, F, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4016 trivial)

theorem z_4018 : le (tf [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F] [([T, T, F, T, F, F, F, E, E, T, E, F, T, T, F], [T, T, F, T, F, F, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4017 trivial)

theorem z_4019 : le (tf [T, T, F, T, F, F, F, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, T, T, F, E, F] [([T, T, F, T, F, F, F, E, E, T, T, E, F, T, F], [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4018 trivial)

theorem z_4020 : le (tf [T, T, F, T, F, F, F, F, E, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, F, E, E, T, T, F, E, T] [([T, T, F, T, F, F, F, F, E, E, T, E, F, T, T], [T, T, F, T, F, F, F, F, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3915 trivial)

theorem z_4021 : le (tf [T, T, F, T, F, F, F, F, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, F, E, T, E, E, F, T, T] [([T, T, F, T, F, F, F, F, E, E, T, E, F, T, T], [T, T, F, T, F, F, F, F, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3915 trivial)

theorem z_4022 : le (tf [T, T, F, T, F, F, F, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, F, T, E, T, F, E, T] [([T, T, F, T, F, F, F, E, F, E, T, T, F, E, T], [T, T, F, T, F, F, F, F, E, E, T, T, F, E, T]), ([T, T, F, T, F, F, F, E, F, T, E, E, F, T, T], [T, T, F, T, F, F, F, F, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4020 (And.intro z_4021 trivial))

theorem z_4023 : le (tf [T, T, F, T, F, F, F, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, F, T, F, T, E] [([T, T, F, T, F, F, F, E, E, T, F, T, F, E, T], [T, T, F, T, F, F, F, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4022 trivial)

theorem z_4024 : le (tf [T, T, F, T, F, F, F, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, F, E, E, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4025 : le (tf [T, T, F, T, F, F, F, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, F, E, T, E, T, T, F] [([T, T, F, T, F, F, F, E, F, E, E, T, T, T, F], [T, T, F, T, F, F, F, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4024 trivial)

theorem z_4026 : le (tf [T, T, F, T, F, F, F, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, F, E, E, T, T, F] [([T, T, F, T, F, F, F, E, E, F, T, E, T, T, F], [T, T, F, T, F, F, F, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4025 trivial)

theorem z_4027 : le (tf [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F] [([T, T, F, T, F, F, F, E, E, T, F, T, E, T, F], [T, T, F, T, F, F, F, E, E, T, F, T, F, T, E]), ([T, T, F, T, F, F, F, E, T, E, F, E, T, T, F], [T, T, F, T, F, F, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4023 (And.intro z_4026 trivial))

theorem z_4028 : le (tf [T, T, F, T, F, F, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, T, E, F, T, F] [([T, T, F, T, F, F, F, E, E, T, T, E, F, T, F], [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F]), ([T, T, F, T, F, F, F, E, T, E, E, T, F, T, F], [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4018 (And.intro z_4027 trivial))

theorem z_4029 : le (tf [T, T, F, T, F, F, E, F, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, T, F, E, F] [([T, T, F, T, F, F, E, F, E, T, T, T, F, E, F], [T, T, F, T, F, F, F, E, E, T, T, T, F, E, F]), ([T, T, F, T, F, F, E, F, T, E, T, E, F, T, F], [T, T, F, T, F, F, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4019 (And.intro z_4028 trivial))

theorem z_4030 : le (tf [T, T, F, T, F, F, E, F, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, F, T, E, T, F] [([T, T, F, T, F, F, E, F, E, T, F, E, T, T, F], [T, T, F, T, F, F, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4017 trivial)

theorem z_4031 : le (tf [T, T, F, T, F, F, E, F, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, T, E, F, T, F] [([T, T, F, T, F, F, E, F, E, T, E, T, F, T, F], [T, T, F, T, F, F, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4030 trivial)

theorem z_4032 : le (tf [T, T, F, T, F, F, F, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, T, E, E, E, T, F, T, F] [([T, T, F, T, F, F, F, E, T, E, E, T, F, T, F], [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4027 trivial)

theorem z_4033 : le (tf [T, T, F, T, F, F, E, T, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, E, F, T, F] [([T, T, F, T, F, F, E, E, F, T, T, E, F, T, F], [T, T, F, T, F, F, E, F, E, T, T, E, F, T, F]), ([T, T, F, T, F, F, E, T, F, E, E, T, F, T, F], [T, T, F, T, F, F, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4031 (And.intro z_4032 trivial))

theorem z_4034 : le (tf [T, T, F, T, F, F, E, T, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, F, T, T, F, E, F] [([T, T, F, T, F, F, E, E, T, F, T, T, F, E, F], [T, T, F, T, F, F, E, F, T, E, T, T, F, E, F]), ([T, T, F, T, F, F, E, T, E, F, T, E, F, T, F], [T, T, F, T, F, F, E, T, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4029 (And.intro z_4033 trivial))

theorem z_4035 : le (tf [T, T, F, T, F, F, F, E, E, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, T, F, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4036 : le (tf [T, T, F, T, F, F, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, T, F, T, F, E] [([T, T, F, T, F, F, F, E, E, T, T, F, E, F, T], [T, T, F, T, F, F, F, E, E, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4035 trivial)

theorem z_4037 : le (tf [T, T, F, T, F, F, F, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, F, E, T, F, T] [([T, T, F, T, F, F, F, E, E, T, F, E, T, F, T], [T, T, F, T, F, F, F, E, F, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3917 trivial)

theorem z_4038 : le (tf [T, T, F, T, F, F, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, T, F, E, F, T] [([T, T, F, T, F, F, F, E, E, T, T, F, E, F, T], [T, T, F, T, F, F, F, E, E, T, T, F, F, E, T]), ([T, T, F, T, F, F, F, E, T, E, E, F, T, F, T], [T, T, F, T, F, F, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4035 (And.intro z_4037 trivial))

theorem z_4039 : le (tf [T, T, F, T, F, F, E, F, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, F, T, F, E] [([T, T, F, T, F, F, E, F, E, T, T, F, T, F, E], [T, T, F, T, F, F, F, E, E, T, T, F, T, F, E]), ([T, T, F, T, F, F, E, F, T, E, T, F, E, F, T], [T, T, F, T, F, F, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4036 (And.intro z_4038 trivial))

theorem z_4040 : le (tf [T, T, F, T, F, F, F, E, F, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, F, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4041 : le (tf [T, T, F, T, F, F, F, E, E, F, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, F, T, E, T, F, T] [([T, T, F, T, F, F, F, E, E, F, E, T, T, F, T], [T, T, F, T, F, F, F, E, F, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4040 trivial)

theorem z_4042 : le (tf [T, T, F, T, F, F, F, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, T, E, F, T, F, T] [([T, T, F, T, F, F, F, E, E, E, T, F, T, F, T], [T, T, F, T, F, F, F, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4041 trivial)

theorem z_4043 : le (tf [T, T, F, T, F, F, E, F, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, T, F, E, F, T] [([T, T, F, T, F, F, E, F, E, T, E, F, T, F, T], [T, T, F, T, F, F, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4042 trivial)

theorem z_4044 : le (tf [T, T, F, T, F, F, F, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, T, E, E, E, F, T, F, T] [([T, T, F, T, F, F, F, E, T, E, E, F, T, F, T], [T, T, F, T, F, F, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4037 trivial)

theorem z_4045 : le (tf [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T] [([T, T, F, T, F, F, E, E, F, T, T, F, E, F, T], [T, T, F, T, F, F, E, F, E, T, T, F, E, F, T]), ([T, T, F, T, F, F, E, T, F, E, E, F, T, F, T], [T, T, F, T, F, F, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4043 (And.intro z_4044 trivial))

theorem z_4046 : le (tf [T, T, F, T, F, F, E, T, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, F, T, F, T, F, E] [([T, T, F, T, F, F, E, E, T, F, T, F, T, F, E], [T, T, F, T, F, F, E, F, T, E, T, F, T, F, E]), ([T, T, F, T, F, F, E, T, E, F, T, F, E, F, T], [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4039 (And.intro z_4045 trivial))

theorem z_4047 : le (tf [T, T, F, T, F, F, E, T, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4048 : le (tf [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F] [([T, T, F, T, F, F, E, T, E, F, T, F, T, E, F], [T, T, F, T, F, F, E, T, E, F, T, F, T, F, E]), ([T, T, F, T, F, F, E, T, T, F, E, F, E, T, F], [T, T, F, T, F, F, E, T, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4046 (And.intro z_4047 trivial))

theorem z_4049 : le (tf [T, T, F, T, F, F, E, T, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, E, T, E, F, F] [([T, T, F, T, F, F, E, T, E, F, T, T, E, F, F], [T, T, F, T, F, F, E, T, E, F, T, T, F, E, F]), ([T, T, F, T, F, F, E, T, T, F, E, E, T, F, F], [T, T, F, T, F, F, E, T, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4034 (And.intro z_4048 trivial))

theorem z_4050 : le (tf [T, T, F, T, F, E, F, T, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, T, T, F, T, E, E, F, F] [([T, T, F, E, F, T, F, T, T, F, T, E, E, F, F], [T, T, F, F, E, T, F, T, T, F, T, E, E, F, F]), ([T, T, F, T, F, E, F, T, T, F, E, T, E, F, F], [T, T, F, T, F, F, E, T, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4015 (And.intro z_4049 trivial))

theorem z_4051 : le (tf [T, T, F, T, F, F, E, E, F, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, T, T, T, F, E, F] [([T, T, F, T, F, F, E, E, F, T, T, E, F, T, F], [T, T, F, T, F, F, E, F, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4031 trivial)

theorem z_4052 : le (tf [T, T, F, T, F, E, F, T, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, T, F, E, T, T, F, E, F] [([T, T, F, E, F, T, F, T, F, E, T, T, F, E, F], [T, T, F, F, E, T, F, T, F, E, T, T, F, E, F]), ([T, T, F, T, F, E, F, E, F, T, T, T, F, E, F], [T, T, F, T, F, F, E, E, F, T, T, T, F, E, F]), ([T, T, F, T, F, E, F, T, F, E, T, E, F, T, F], [T, T, F, T, F, F, E, T, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4012 (And.intro z_4051 (And.intro z_4033 trivial)))

theorem z_4053 : le (tf [T, T, F, F, F, T, F, E, F, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, F, E, F, E, E, T, T, F, T] [([T, T, F, F, F, E, F, T, F, E, E, T, T, F, T], [T, T, F, F, F, F, E, T, F, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 trivial)

theorem z_4054 : le (tf [T, T, F, F, F, T, F, E, E, F, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, F, E, E, F, T, E, T, F, T] [([T, T, F, F, F, E, F, T, E, F, T, E, T, F, T], [T, T, F, F, F, F, E, T, E, F, T, E, T, F, T]), ([T, T, F, F, F, T, F, E, E, F, E, T, T, F, T], [T, T, F, F, F, T, F, E, F, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3360 (And.intro z_4053 trivial))

theorem z_4055 : le (tf [T, T, F, F, F, T, F, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, F, E, E, T, E, F, T, F, T] [([T, T, F, F, F, E, F, T, E, T, E, F, T, F, T], [T, T, F, F, F, F, E, T, E, T, E, F, T, F, T]), ([T, T, F, F, F, T, F, E, E, E, T, F, T, F, T], [T, T, F, F, F, T, F, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3361 (And.intro z_4054 trivial))

theorem z_4056 : le (tf [T, T, F, F, F, T, E, F, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, F, E, T, T, F, E, F, T] [([T, T, F, F, F, E, T, F, E, T, T, F, E, F, T], [T, T, F, F, F, E, T, F, E, T, T, F, F, E, T]), ([T, T, F, F, F, T, E, F, E, T, E, F, T, F, T], [T, T, F, F, F, T, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 (And.intro z_4055 trivial))

theorem z_4057 : le (tf [T, T, F, F, F, T, E, E, F, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, F, T, T, F, T, F, E] [([T, T, F, F, F, E, T, E, F, T, T, F, T, F, E], [T, T, F, F, F, E, T, F, E, T, T, F, T, F, E]), ([T, T, F, F, F, T, E, E, F, T, T, F, E, F, T], [T, T, F, F, F, T, E, F, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3067 (And.intro z_4056 trivial))

theorem z_4058 : le (tf [T, T, F, F, E, T, F, T, F, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, F, F, T, E, E, F, T] [([T, T, F, F, E, T, F, T, F, F, E, T, E, F, T], [T, T, F, F, E, T, F, T, F, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3909 trivial)

theorem z_4059 : le (tf [T, T, F, F, E, T, F, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, F, E, T, F, T, F, E] [([T, T, F, F, E, T, F, E, F, T, T, F, T, F, E], [T, T, F, F, F, T, E, E, F, T, T, F, T, F, E]), ([T, T, F, F, E, T, F, T, F, E, T, F, E, F, T], [T, T, F, F, E, T, F, T, F, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4057 (And.intro z_4058 trivial))

theorem z_4060 : le (tf [T, T, F, T, F, F, E, E, F, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, T, T, F, T, F, E] [([T, T, F, T, F, F, E, E, F, T, T, F, E, F, T], [T, T, F, T, F, F, E, F, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4043 trivial)

theorem z_4061 : le (tf [T, T, F, T, F, E, F, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, T, F, E, T, F, T, F, E] [([T, T, F, E, F, T, F, T, F, E, T, F, T, F, E], [T, T, F, F, E, T, F, T, F, E, T, F, T, F, E]), ([T, T, F, T, F, E, F, E, F, T, T, F, T, F, E], [T, T, F, T, F, F, E, E, F, T, T, F, T, F, E]), ([T, T, F, T, F, E, F, T, F, E, T, F, E, F, T], [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4059 (And.intro z_4060 (And.intro z_4045 trivial)))

theorem z_4062 : le (tf [T, T, F, T, F, T, F, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, F, E, T, F, T, E, F] [([T, T, F, T, F, E, F, T, F, E, T, F, T, E, F], [T, T, F, T, F, E, F, T, F, E, T, F, T, F, E]), ([T, T, F, T, F, T, F, E, F, E, T, F, E, T, F], [T, T, F, T, F, T, F, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4061 (And.intro z_3968 trivial))

theorem z_4063 : le (tf [T, T, F, T, F, T, F, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, F, E, T, T, E, F, F] [([T, T, F, T, F, E, F, T, F, E, T, T, E, F, F], [T, T, F, T, F, E, F, T, F, E, T, T, F, E, F]), ([T, T, F, T, F, T, F, E, F, E, T, E, T, F, F], [T, T, F, T, F, T, F, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4052 (And.intro z_4062 trivial))

theorem z_4064 : le (tf [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F] [([T, T, F, T, F, T, F, F, E, T, E, E, T, F, F], [T, T, F, T, F, T, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3941 trivial)

theorem z_4065 : le (tf [T, T, F, T, F, T, F, E, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, T, F, E, T, E, F, F] [([T, T, F, T, F, E, F, T, T, F, E, T, E, F, F], [T, T, F, T, F, F, E, T, T, F, E, T, E, F, F]), ([T, T, F, T, F, T, F, E, E, F, T, T, E, F, F], [T, T, F, T, F, T, F, E, F, E, T, T, E, F, F]), ([T, T, F, T, F, T, F, E, T, F, E, E, T, F, F], [T, T, F, T, F, T, F, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4049 (And.intro z_4063 (And.intro z_4064 trivial)))

theorem z_4066 : le (tf [T, T, F, T, F, T, F, T, F, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, T, F, F, E, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4067 : le (tf [T, T, F, T, F, T, F, T, F, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, T, F, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4068 : le (tf [T, T, F, T, F, T, F, F, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, E, F, T, T, E, F] [([T, T, F, T, F, T, F, F, E, E, F, T, E, T, F], [T, T, F, T, F, T, F, F, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3939 trivial)

theorem z_4069 : le (tf [T, T, F, T, F, T, F, E, F, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, F, T, F, E, T, E, F] [([T, T, F, T, F, E, F, T, F, T, F, E, T, E, F], [T, T, F, T, F, E, F, T, F, T, F, E, T, F, E]), ([T, T, F, T, F, T, F, E, F, E, F, T, T, E, F], [T, T, F, T, F, T, F, F, E, E, F, T, T, E, F]), ([T, T, F, T, F, T, F, E, F, T, F, E, E, T, F], [T, T, F, T, F, T, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3931 (And.intro z_4068 (And.intro z_3940 trivial)))

theorem z_4070 : le (tf [T, T, F, T, F, T, F, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, F, T, E, F, T, E, F] [([T, T, F, T, F, E, F, T, F, T, E, F, T, E, F], [T, T, F, T, F, F, E, T, F, T, E, F, T, E, F]), ([T, T, F, T, F, T, F, E, F, E, T, F, T, E, F], [T, T, F, T, F, T, F, F, E, E, T, F, T, E, F]), ([T, T, F, T, F, T, F, E, F, T, E, F, E, T, F], [T, T, F, T, F, T, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1728 (And.intro z_3987 (And.intro z_3958 trivial)))

theorem z_4071 : le (tf [T, T, F, T, F, T, F, F, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, F, E, E, E, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4072 : le (tf [T, T, F, T, F, T, F, F, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, E, T, E, F, T] [([T, T, F, T, F, T, F, F, E, F, E, E, T, F, T], [T, T, F, T, F, T, F, F, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4071 trivial)

theorem z_4073 : le (tf [T, T, F, T, F, T, F, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, E, F, T, T, F, E] [([T, T, F, T, F, T, F, F, E, E, F, T, E, F, T], [T, T, F, T, F, T, F, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4072 trivial)

theorem z_4074 : le (tf [T, T, F, T, F, T, F, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, T, F, E, E, F, T] [([T, T, F, T, F, T, F, F, E, E, F, T, E, F, T], [T, T, F, T, F, T, F, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4072 trivial)

theorem z_4075 : le (tf [T, T, F, T, F, T, F, F, F, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, F, E, E, T, T, F, E] [([T, T, F, T, F, T, F, F, F, E, E, T, E, F, T], [T, T, F, T, F, T, F, F, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3955 trivial)

theorem z_4076 : le (tf [T, T, F, T, F, T, F, F, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, F, E, T, E, E, F, T] [([T, T, F, T, F, T, F, F, F, E, E, T, E, F, T], [T, T, F, T, F, T, F, F, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3955 trivial)

theorem z_4077 : le (tf [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E] [([T, T, F, T, F, T, F, F, E, F, E, T, T, F, E], [T, T, F, T, F, T, F, F, F, E, E, T, T, F, E]), ([T, T, F, T, F, T, F, F, E, F, T, E, E, F, T], [T, T, F, T, F, T, F, F, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4075 (And.intro z_4076 trivial))

theorem z_4078 : le (tf [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, T, F, E, E, T, F, F] [([T, T, F, T, F, E, F, T, T, F, E, E, T, F, F], [T, T, F, T, F, F, E, T, T, F, E, E, T, F, F]), ([T, T, F, T, F, T, F, E, E, F, T, E, T, F, F], [T, T, F, T, F, T, F, E, F, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1735 (And.intro z_1813 trivial))

theorem z_4079 : le (tf [T, T, F, T, F, T, F, F, F, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, F, E, E, F, T, T, E] [([T, T, F, T, F, T, F, F, F, E, E, F, T, E, T], [T, T, F, T, F, T, F, F, F, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3978 trivial)

theorem z_4080 : le (tf [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E] [([T, T, F, T, F, T, F, F, E, F, E, F, T, T, E], [T, T, F, T, F, T, F, F, F, E, E, F, T, T, E]), ([T, T, F, T, F, T, F, F, E, F, T, F, E, E, T], [T, T, F, T, F, T, F, F, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4079 (And.intro z_3979 trivial))

theorem z_4081 : le (tf [T, T, F, T, F, T, F, F, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, F, E, E, T] [([T, T, F, T, F, T, F, F, E, F, T, F, E, E, T], [T, T, F, T, F, T, F, F, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3979 trivial)

theorem z_4082 : le (tf [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E] [([T, T, F, T, F, T, F, F, E, F, T, E, F, T, E], [T, T, F, T, F, T, F, F, E, F, T, F, E, T, E]), ([T, T, F, T, F, T, F, F, T, F, E, E, F, E, T], [T, T, F, T, F, T, F, F, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4080 (And.intro z_4081 trivial))

theorem z_4083 : le (tf [T, T, F, T, F, T, F, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, E, T, E, F] [([T, T, F, T, F, T, F, F, E, F, T, E, T, E, F], [T, T, F, T, F, T, F, F, E, F, T, E, T, F, E]), ([T, T, F, T, F, T, F, F, T, F, E, E, E, T, F], [T, T, F, T, F, T, F, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4077 (And.intro z_4082 trivial))

theorem z_4084 : le (tf [T, T, F, T, F, T, F, F, E, F, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, E, F, T, T, E] [([T, T, F, T, F, T, F, F, E, F, E, F, T, E, T], [T, T, F, T, F, T, F, F, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3934 trivial)

theorem z_4085 : le (tf [T, T, F, T, F, T, F, F, E, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, E, F, T, F, E, E, T] [([T, T, F, T, F, T, F, F, E, F, E, F, T, E, T], [T, T, F, T, F, T, F, F, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3934 trivial)

theorem z_4086 : le (tf [T, T, F, T, F, T, F, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, F, T, F, E, E, F, E, T] [([T, T, F, T, F, T, F, F, E, F, T, E, F, E, T], [T, T, F, T, F, T, F, F, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4085 trivial)

theorem z_4087 : le (tf [T, T, F, F, E, T, F, T, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, E, F, T, F, T, E, F] [([T, T, F, F, E, T, F, E, T, F, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E]), ([T, T, F, F, E, T, F, T, E, F, T, F, E, T, F], [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3237 (And.intro z_4011 trivial))

theorem z_4088 : le (tf [T, T, F, F, E, T, F, T, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, T, F, E, E, T, F, F] [([T, T, F, F, E, T, F, T, E, F, T, E, T, F, F], [T, T, F, F, E, T, F, T, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4087 trivial)

theorem z_4089 : le (tf [T, T, F, T, F, F, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, E, F, T, T, F] [([T, T, F, T, F, F, F, E, E, T, E, F, T, T, F], [T, T, F, T, F, F, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4017 trivial)

theorem z_4090 : le (tf [T, T, F, T, F, F, E, F, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, T, F, E, T, F] [([T, T, F, T, F, F, E, F, E, T, T, F, E, T, F], [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F]), ([T, T, F, T, F, F, E, F, T, E, E, F, T, T, F], [T, T, F, T, F, F, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4018 (And.intro z_4089 trivial))

theorem z_4091 : le (tf [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F] [([T, T, F, T, F, F, E, E, T, F, T, F, E, T, F], [T, T, F, T, F, F, E, F, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4090 trivial)

theorem z_4092 : le (tf [T, T, F, T, F, F, F, E, E, E, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, E, T, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4093 : le (tf [T, T, F, T, F, F, E, F, E, T, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, E, T, T, F, F] [([T, T, F, T, F, F, E, F, E, E, T, T, T, F, F], [T, T, F, T, F, F, F, E, E, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4092 trivial)

theorem z_4094 : le (tf [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F] [([T, T, F, T, F, F, E, E, F, T, E, T, T, F, F], [T, T, F, T, F, F, E, F, E, T, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4093 trivial)

theorem z_4095 : le (tf [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F] [([T, T, F, T, F, F, E, E, T, F, T, E, T, F, F], [T, T, F, T, F, F, E, E, T, F, T, F, T, E, F]), ([T, T, F, T, F, F, E, T, E, F, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4091 (And.intro z_4094 trivial))

theorem z_4096 : le (tf [T, T, F, T, F, E, F, T, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, T, T, F, E, E, T, F, F] [([T, T, F, E, F, T, F, T, T, F, E, E, T, F, F], [T, T, F, F, E, T, F, T, T, F, E, E, T, F, F]), ([T, T, F, T, F, E, F, T, E, F, T, E, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4088 (And.intro z_4095 trivial))

theorem z_4097 : le (tf [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F] [([T, T, F, T, F, E, F, T, F, E, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4094 trivial)

theorem z_4098 : le (tf [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F] [([T, T, F, T, F, E, F, T, E, F, T, E, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F]), ([T, T, F, T, F, T, F, E, E, F, E, T, T, F, F], [T, T, F, T, F, T, F, E, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4095 (And.intro z_4097 trivial))

theorem z_4099 : le (tf [T, T, F, F, E, T, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, E, T, F, E, F, F] [([T, T, F, F, E, T, T, E, F, T, T, F, E, F, F], [T, T, F, F, E, T, T, F, E, T, T, F, E, F, F]), ([T, T, F, F, E, T, T, T, F, E, E, F, T, F, F], [T, T, F, F, E, T, T, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1642 (And.intro z_1906 trivial))

theorem z_4100 : le (tf [T, T, F, T, F, E, T, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, E, F, E, T, F, F] [([T, T, F, E, F, T, T, T, F, E, F, E, T, F, F], [T, T, F, F, E, T, T, T, F, E, F, E, T, F, F]), ([T, T, F, T, F, E, T, E, F, T, F, E, T, F, F], [T, T, F, T, F, E, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1906 (And.intro z_1690 trivial))

theorem z_4101 : le (tf [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, E, T, F, E, F, F] [([T, T, F, E, F, T, T, T, F, E, T, F, E, F, F], [T, T, F, F, E, T, T, T, F, E, T, F, E, F, F]), ([T, T, F, T, F, E, T, E, F, T, T, F, E, F, F], [T, T, F, T, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, F, T, F, E, T, T, F, E, E, F, T, F, F], [T, T, F, T, F, E, T, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4099 (And.intro z_1691 (And.intro z_4100 trivial)))

theorem z_4102 : le (tf [T, T, F, T, F, T, E, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, E, E, F, T, T, F, E, F, F] [([T, T, F, T, F, E, T, E, F, T, T, F, E, F, F], [T, T, F, T, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, F, T, F, T, E, E, F, T, E, F, T, F, F], [T, T, F, T, F, T, E, E, F, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1691 (And.intro z_2091 trivial))

theorem z_4103 : le (tf [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, E, T, F, E, E, F, T, F, F] [([T, T, F, T, F, E, T, T, F, E, E, F, T, F, F], [T, T, F, T, F, E, T, T, F, E, F, E, T, F, F]), ([T, T, F, T, F, T, E, E, F, T, E, F, T, F, F], [T, T, F, T, F, T, E, E, F, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4100 (And.intro z_2091 trivial))

theorem z_4104 : le (tf [T, T, F, F, E, T, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4105 : le (tf [T, T, F, T, F, E, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, T, F, F, E, E] [([T, T, F, E, F, T, T, T, F, F, T, F, F, E, E], [T, T, F, F, E, T, T, T, F, F, T, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 trivial)

theorem z_4106 : le (tf [F, E, T, T, F, T, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4107 : le (tf [T, F, E, T, F, T, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, F, T, F, F, E, E] [([E, F, T, T, F, T, T, T, F, F, T, F, F, E, E], [F, E, T, T, F, T, T, T, F, F, T, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4106 trivial)

theorem z_4108 : le (tf [T, T, F, E, F, T, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, F, T, F, F, E, E] [([T, E, F, T, F, T, T, T, F, F, T, F, F, E, E], [T, F, E, T, F, T, T, T, F, F, T, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4107 trivial)

theorem z_4109 : le (tf [F, E, T, T, F, T, T, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4110 : le (tf [F, E, T, T, F, T, T, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, E, T, F, E] [([F, E, T, T, F, T, T, T, F, F, F, E, E, F, T], [F, E, T, T, F, T, T, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4109 trivial)

theorem z_4111 : le (tf [F, E, T, T, F, T, T, T, F, F, T, F, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, T, F, E, F, E] [([F, E, T, T, F, T, T, T, F, F, E, F, T, F, E], [F, E, T, T, F, T, T, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4110 trivial)

theorem z_4112 : le (tf [T, F, F, E, T, T, T, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4113 : le (tf [T, F, F, E, T, T, T, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, E, T, F, E] [([T, F, F, E, T, T, T, T, F, F, F, E, E, F, T], [T, F, F, E, T, T, T, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4112 trivial)

theorem z_4114 : le (tf [T, F, F, T, E, T, T, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, F, E, E, F, T] [([T, F, F, E, T, T, T, T, F, F, F, E, E, F, T], [T, F, F, E, T, T, T, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4112 trivial)

theorem z_4115 : le (tf [T, F, F, T, E, T, T, T, F, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, E, F, T, F, E] [([T, F, F, E, T, T, T, T, F, F, E, F, T, F, E], [T, F, F, E, T, T, T, T, F, F, F, E, T, F, E]), ([T, F, F, T, E, T, T, T, F, F, E, F, E, F, T], [T, F, F, T, E, T, T, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4113 (And.intro z_4114 trivial))

theorem z_4116 : le (tf [T, F, E, T, F, T, T, T, F, F, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, F, T, F, E, F, E] [([E, F, T, T, F, T, T, T, F, F, T, F, E, F, E], [F, E, T, T, F, T, T, T, F, F, T, F, E, F, E]), ([T, F, E, T, F, T, T, T, F, F, E, F, T, F, E], [T, F, F, T, E, T, T, T, F, F, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4111 (And.intro z_4115 trivial))

theorem z_4117 : le (tf [T, T, F, F, E, T, T, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, F, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4118 : le (tf [T, T, F, F, E, T, T, T, F, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, E, F, T, F, E] [([T, T, F, F, E, T, T, T, F, F, E, F, E, F, T], [T, T, F, F, E, T, T, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4117 trivial)

theorem z_4119 : le (tf [T, T, F, E, F, T, T, T, F, F, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, F, T, F, E, F, E] [([T, E, F, T, F, T, T, T, F, F, T, F, E, F, E], [T, F, E, T, F, T, T, T, F, F, T, F, E, F, E]), ([T, T, F, E, F, T, T, T, F, F, E, F, T, F, E], [T, T, F, F, E, T, T, T, F, F, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4116 (And.intro z_4118 trivial))

theorem z_4120 : le (tf [T, T, F, T, F, E, T, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, F, E, E, F, T] [([T, T, F, E, F, T, T, T, F, F, F, E, E, F, T], [T, T, F, F, E, T, T, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4117 trivial)

theorem z_4121 : le (tf [T, T, F, T, F, E, T, T, F, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, E, F, T, F, E] [([T, T, F, E, F, T, T, T, F, F, E, F, T, F, E], [T, T, F, F, E, T, T, T, F, F, E, F, T, F, E]), ([T, T, F, T, F, E, T, T, F, F, E, F, E, F, T], [T, T, F, T, F, E, T, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4118 (And.intro z_4120 trivial))

theorem z_4122 : le (tf [F, E, T, T, F, T, T, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4123 : le (tf [F, E, T, T, F, T, T, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, E, F, T, E] [([F, E, T, T, F, T, T, T, F, F, F, E, F, E, T], [F, E, T, T, F, T, T, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4122 trivial)

theorem z_4124 : le (tf [F, E, T, T, F, T, T, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, E, T, E, F] [([F, E, T, T, F, T, T, T, F, F, F, E, E, T, F], [F, E, T, T, F, T, T, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4123 trivial)

theorem z_4125 : le (tf [F, E, T, T, F, T, T, T, F, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, T, F, E, E, F] [([F, E, T, T, F, T, T, T, F, F, E, F, T, E, F], [F, E, T, T, F, T, T, T, F, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4124 trivial)

theorem z_4126 : le (tf [T, F, F, E, T, T, T, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4127 : le (tf [T, F, F, E, T, T, T, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, E, F, T, E] [([T, F, F, E, T, T, T, T, F, F, F, E, F, E, T], [T, F, F, E, T, T, T, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4126 trivial)

theorem z_4128 : le (tf [T, F, F, E, T, T, T, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, E, T, E, F] [([T, F, F, E, T, T, T, T, F, F, F, E, E, T, F], [T, F, F, E, T, T, T, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4127 trivial)

theorem z_4129 : le (tf [T, F, F, T, E, T, T, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, F, E, E, T, F] [([T, F, F, E, T, T, T, T, F, F, F, E, E, T, F], [T, F, F, E, T, T, T, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4127 trivial)

theorem z_4130 : le (tf [T, F, F, T, E, T, T, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, E, F, T, E, F] [([T, F, F, E, T, T, T, T, F, F, E, F, T, E, F], [T, F, F, E, T, T, T, T, F, F, F, E, T, E, F]), ([T, F, F, T, E, T, T, T, F, F, E, F, E, T, F], [T, F, F, T, E, T, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4128 (And.intro z_4129 trivial))

theorem z_4131 : le (tf [T, F, E, T, F, T, T, T, F, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, F, T, F, E, E, F] [([E, F, T, T, F, T, T, T, F, F, T, F, E, E, F], [F, E, T, T, F, T, T, T, F, F, T, F, E, E, F]), ([T, F, E, T, F, T, T, T, F, F, E, F, T, E, F], [T, F, F, T, E, T, T, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4125 (And.intro z_4130 trivial))

theorem z_4132 : le (tf [T, T, F, F, E, T, T, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4133 : le (tf [T, T, F, F, E, T, T, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, E, F, T, E, F] [([T, T, F, F, E, T, T, T, F, F, E, F, E, T, F], [T, T, F, F, E, T, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4132 trivial)

theorem z_4134 : le (tf [T, T, F, E, F, T, T, T, F, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, F, T, F, E, E, F] [([T, E, F, T, F, T, T, T, F, F, T, F, E, E, F], [T, F, E, T, F, T, T, T, F, F, T, F, E, E, F]), ([T, T, F, E, F, T, T, T, F, F, E, F, T, E, F], [T, T, F, F, E, T, T, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4131 (And.intro z_4133 trivial))

theorem z_4135 : le (tf [T, T, F, T, F, E, T, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, F, E, E, T, F] [([T, T, F, E, F, T, T, T, F, F, F, E, E, T, F], [T, T, F, F, E, T, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4132 trivial)

theorem z_4136 : le (tf [T, T, F, T, F, E, T, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, E, F, T, E, F] [([T, T, F, E, F, T, T, T, F, F, E, F, T, E, F], [T, T, F, F, E, T, T, T, F, F, E, F, T, E, F]), ([T, T, F, T, F, E, T, T, F, F, E, F, E, T, F], [T, T, F, T, F, E, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 (And.intro z_4135 trivial))

theorem z_4137 : le (tf [F, E, T, T, F, T, T, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, F, T, E, E, F] [([F, E, T, T, F, T, T, T, F, F, F, E, T, E, F], [F, E, T, T, F, T, T, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4110 trivial)

theorem z_4138 : le (tf [F, E, T, T, F, T, T, T, F, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, T, E, F, E, F] [([F, E, T, T, F, T, T, T, F, F, E, T, F, E, F], [F, E, T, T, F, T, T, T, F, F, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4137 trivial)

theorem z_4139 : le (tf [T, F, F, E, T, T, T, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, T, E, E, F] [([T, F, F, E, T, T, T, T, F, F, F, E, T, E, F], [T, F, F, E, T, T, T, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4113 trivial)

theorem z_4140 : le (tf [T, F, F, E, T, T, T, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4141 : le (tf [T, F, F, T, E, T, T, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, E, F, E, T, F] [([T, F, F, E, T, T, T, T, F, F, E, F, E, T, F], [T, F, F, E, T, T, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4140 trivial)

theorem z_4142 : le (tf [T, F, F, T, E, T, T, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, E, T, F, E, F] [([T, F, F, E, T, T, T, T, F, F, E, T, F, E, F], [T, F, F, E, T, T, T, T, F, F, F, T, E, E, F]), ([T, F, F, T, E, T, T, T, F, F, E, E, F, T, F], [T, F, F, T, E, T, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4139 (And.intro z_4141 trivial))

theorem z_4143 : le (tf [T, F, E, T, F, T, T, T, F, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, F, T, E, F, E, F] [([E, F, T, T, F, T, T, T, F, F, T, E, F, E, F], [F, E, T, T, F, T, T, T, F, F, T, E, F, E, F]), ([T, F, E, T, F, T, T, T, F, F, E, T, F, E, F], [T, F, F, T, E, T, T, T, F, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4138 (And.intro z_4142 trivial))

theorem z_4144 : le (tf [T, T, F, F, E, T, T, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4145 : le (tf [T, T, F, F, E, T, T, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, E, T, F, E, F] [([T, T, F, F, E, T, T, T, F, F, E, E, F, T, F], [T, T, F, F, E, T, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4144 trivial)

theorem z_4146 : le (tf [T, T, F, E, F, T, T, T, F, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, F, T, E, F, E, F] [([T, E, F, T, F, T, T, T, F, F, T, E, F, E, F], [T, F, E, T, F, T, T, T, F, F, T, E, F, E, F]), ([T, T, F, E, F, T, T, T, F, F, E, T, F, E, F], [T, T, F, F, E, T, T, T, F, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4143 (And.intro z_4145 trivial))

theorem z_4147 : le (tf [T, T, F, T, F, E, T, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, E, F, E, T, F] [([T, T, F, E, F, T, T, T, F, F, E, F, E, T, F], [T, T, F, F, E, T, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4144 trivial)

theorem z_4148 : le (tf [T, T, F, T, F, E, T, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, E, T, F, E, F] [([T, T, F, E, F, T, T, T, F, F, E, T, F, E, F], [T, T, F, F, E, T, T, T, F, F, E, T, F, E, F]), ([T, T, F, T, F, E, T, T, F, F, E, E, F, T, F], [T, T, F, T, F, E, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4145 (And.intro z_4147 trivial))

theorem z_4149 : le (tf [F, E, T, T, F, T, T, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4150 : le (tf [F, E, T, T, F, T, T, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, E, T, F, E, F] [([F, E, T, T, F, T, T, T, F, F, E, E, F, T, F], [F, E, T, T, F, T, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4149 trivial)

theorem z_4151 : le (tf [F, E, T, T, F, T, T, T, F, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, F, T, E, E, F, F] [([F, E, T, T, F, T, T, T, F, F, E, T, E, F, F], [F, E, T, T, F, T, T, T, F, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4150 trivial)

theorem z_4152 : le (tf [T, F, F, E, T, T, T, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4153 : le (tf [T, F, F, E, T, T, T, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, T, F, F, E, T, F, E, F] [([T, F, F, E, T, T, T, T, F, F, E, E, F, T, F], [T, F, F, E, T, T, T, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4152 trivial)

theorem z_4154 : le (tf [T, F, F, T, E, T, T, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, T, F, F, E, T, E, F, F] [([T, F, F, E, T, T, T, T, F, F, E, T, E, F, F], [T, F, F, E, T, T, T, T, F, F, E, T, F, E, F]), ([T, F, F, T, E, T, T, T, F, F, E, E, T, F, F], [T, F, F, T, E, T, T, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4153 (And.intro z_4130 trivial))

theorem z_4155 : le (tf [T, F, E, T, F, T, T, T, F, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, F, T, E, E, F, F] [([E, F, T, T, F, T, T, T, F, F, T, E, E, F, F], [F, E, T, T, F, T, T, T, F, F, T, E, E, F, F]), ([T, F, E, T, F, T, T, T, F, F, E, T, E, F, F], [T, F, F, T, E, T, T, T, F, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4151 (And.intro z_4154 trivial))

theorem z_4156 : le (tf [T, T, F, F, E, T, T, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, F, E, T, E, F, F] [([T, T, F, F, E, T, T, T, F, F, E, E, T, F, F], [T, T, F, F, E, T, T, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 trivial)

theorem z_4157 : le (tf [T, T, F, E, F, T, T, T, F, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, F, T, E, E, F, F] [([T, E, F, T, F, T, T, T, F, F, T, E, E, F, F], [T, F, E, T, F, T, T, T, F, F, T, E, E, F, F]), ([T, T, F, E, F, T, T, T, F, F, E, T, E, F, F], [T, T, F, F, E, T, T, T, F, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4155 (And.intro z_4156 trivial))

theorem z_4158 : le (tf [T, T, F, T, F, E, T, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, F, E, T, E, F, F] [([T, T, F, E, F, T, T, T, F, F, E, T, E, F, F], [T, T, F, F, E, T, T, T, F, F, E, T, E, F, F]), ([T, T, F, T, F, E, T, T, F, F, E, E, T, F, F], [T, T, F, T, F, E, T, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4156 (And.intro z_4136 trivial))

theorem z_4159 : le (tf [F, E, T, T, F, F, E, T, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, T, F, E, T, T, F, F] [([F, E, T, T, F, F, E, T, E, F, T, T, T, F, F], [F, E, T, T, F, F, E, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2559 trivial)

theorem z_4160 : le (tf [F, E, T, T, F, F, E, T, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, T, T, F, E, T, F, F] [([F, E, T, T, F, F, E, T, T, E, F, T, T, F, F], [F, E, T, T, F, F, E, T, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4159 trivial)

theorem z_4161 : le (tf [F, E, T, T, F, F, E, T, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, T, T, T, F, E, F, F] [([F, E, T, T, F, F, E, T, T, T, E, F, T, F, F], [F, E, T, T, F, F, E, T, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4160 trivial)

theorem z_4162 : le (tf [F, E, T, T, F, T, F, E, F, E, T, T, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, E, F, E, T, T, T, F, F] [([F, E, T, T, F, E, F, T, F, E, T, T, T, F, F], [F, E, T, T, F, F, E, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2559 trivial)

theorem z_4163 : le (tf [F, E, T, T, F, T, F, E, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, E, T, F, E, T, T, F, F] [([F, E, T, T, F, E, F, T, T, F, E, T, T, F, F], [F, E, T, T, F, F, E, T, T, F, E, T, T, F, F]), ([F, E, T, T, F, T, F, E, E, F, T, T, T, F, F], [F, E, T, T, F, T, F, E, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4159 (And.intro z_4162 trivial))

theorem z_4164 : le (tf [F, E, T, T, F, T, F, E, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, E, T, T, F, E, T, F, F] [([F, E, T, T, F, E, F, T, T, T, F, E, T, F, F], [F, E, T, T, F, F, E, T, T, T, F, E, T, F, F]), ([F, E, T, T, F, T, F, E, T, E, F, T, T, F, F], [F, E, T, T, F, T, F, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4160 (And.intro z_4163 trivial))

theorem z_4165 : le (tf [F, E, T, T, F, T, F, E, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, E, T, T, T, F, E, F, F] [([F, E, T, T, F, E, F, T, T, T, T, F, E, F, F], [F, E, T, T, F, F, E, T, T, T, T, F, E, F, F]), ([F, E, T, T, F, T, F, E, T, T, E, F, T, F, F], [F, E, T, T, F, T, F, E, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4161 (And.intro z_4164 trivial))

theorem z_4166 : le (tf [F, E, T, T, F, T, T, F, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, E, F, E, T, T, F, F] [([F, E, T, T, F, T, E, F, T, F, E, T, T, F, F], [F, E, T, T, F, T, F, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4163 trivial)

theorem z_4167 : le (tf [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F] [([F, E, T, T, F, T, E, F, T, T, F, E, T, F, F], [F, E, T, T, F, T, F, E, T, T, F, E, T, F, F]), ([F, E, T, T, F, T, T, F, E, E, F, T, T, F, F], [F, E, T, T, F, T, T, F, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4164 (And.intro z_4166 trivial))

theorem z_4168 : le (tf [F, E, T, T, F, T, T, F, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, E, T, T, F, E, F, F] [([F, E, T, T, F, T, E, F, T, T, T, F, E, F, F], [F, E, T, T, F, T, F, E, T, T, T, F, E, F, F]), ([F, E, T, T, F, T, T, F, E, T, E, F, T, F, F], [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4165 (And.intro z_4167 trivial))

theorem z_4169 : le (tf [F, E, T, T, F, T, T, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, E, F, E, T, F, F] [([F, E, T, T, F, T, T, E, F, T, F, E, T, F, F], [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4167 trivial)

theorem z_4170 : le (tf [F, E, T, T, F, T, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, T, F, E, T, F, E, F, F] [([F, E, T, T, F, T, T, E, F, T, T, F, E, F, F], [F, E, T, T, F, T, T, F, E, T, T, F, E, F, F]), ([F, E, T, T, F, T, T, T, F, E, E, F, T, F, F], [F, E, T, T, F, T, T, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4168 (And.intro z_4169 trivial))

theorem z_4171 : le (tf [T, F, F, E, F, E, T, T, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, T, T, F, E, T, T, F, F] [([T, F, F, E, F, E, T, T, E, F, T, T, T, F, F], [T, F, F, E, F, E, T, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2611 trivial)

theorem z_4172 : le (tf [T, F, F, E, F, E, T, T, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, T, T, T, F, E, T, F, F] [([T, F, F, E, F, E, T, T, T, E, F, T, T, F, F], [T, F, F, E, F, E, T, T, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4171 trivial)

theorem z_4173 : le (tf [T, F, F, E, F, E, T, T, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, T, T, T, T, F, E, F, F] [([T, F, F, E, F, E, T, T, T, T, E, F, T, F, F], [T, F, F, E, F, E, T, T, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4172 trivial)

theorem z_4174 : le (tf [T, F, F, E, T, F, E, T, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, T, T, F, E, T, T, F, F] [([T, F, F, E, E, F, T, T, T, F, E, T, T, F, F], [T, F, F, E, F, E, T, T, T, F, E, T, T, F, F]), ([T, F, F, E, T, F, E, T, E, F, T, T, T, F, F], [T, F, F, E, T, F, E, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4171 (And.intro z_2615 trivial))

theorem z_4175 : le (tf [T, F, F, E, T, F, E, T, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, T, T, T, F, E, T, F, F] [([T, F, F, E, E, F, T, T, T, T, F, E, T, F, F], [T, F, F, E, F, E, T, T, T, T, F, E, T, F, F]), ([T, F, F, E, T, F, E, T, T, E, F, T, T, F, F], [T, F, F, E, T, F, E, T, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4172 (And.intro z_4174 trivial))

theorem z_4176 : le (tf [T, F, F, E, T, F, E, T, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, T, T, T, T, F, E, F, F] [([T, F, F, E, E, F, T, T, T, T, T, F, E, F, F], [T, F, F, E, F, E, T, T, T, T, T, F, E, F, F]), ([T, F, F, E, T, F, E, T, T, T, E, F, T, F, F], [T, F, F, E, T, F, E, T, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4173 (And.intro z_4175 trivial))

theorem z_4177 : le (tf [T, F, F, T, E, F, E, E, F, T, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, E, F, T, T, T, T, F, F] [([T, F, F, E, T, F, E, E, F, T, T, T, T, F, F], [T, F, F, E, T, F, E, F, E, T, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2614 trivial)

theorem z_4178 : le (tf [T, F, F, T, E, E, F, T, F, E, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, T, F, E, T, T, T, F, F] [([T, F, F, E, T, E, F, T, F, E, T, T, T, F, F], [T, F, F, E, T, F, E, T, F, E, T, T, T, F, F]), ([T, F, F, T, E, E, F, E, F, T, T, T, T, F, F], [T, F, F, T, E, F, E, E, F, T, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2615 (And.intro z_4177 trivial))

theorem z_4179 : le (tf [T, F, F, T, E, E, F, T, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, T, T, F, E, T, T, F, F] [([T, F, F, E, T, E, F, T, T, F, E, T, T, F, F], [T, F, F, E, T, F, E, T, T, F, E, T, T, F, F]), ([T, F, F, T, E, E, F, T, E, F, T, T, T, F, F], [T, F, F, T, E, E, F, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4174 (And.intro z_4178 trivial))

theorem z_4180 : le (tf [T, F, F, T, E, E, F, T, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, T, T, T, F, E, T, F, F] [([T, F, F, E, T, E, F, T, T, T, F, E, T, F, F], [T, F, F, E, T, F, E, T, T, T, F, E, T, F, F]), ([T, F, F, T, E, E, F, T, T, E, F, T, T, F, F], [T, F, F, T, E, E, F, T, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4175 (And.intro z_4179 trivial))

theorem z_4181 : le (tf [T, F, F, T, E, E, F, T, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, T, T, T, T, F, E, F, F] [([T, F, F, E, T, E, F, T, T, T, T, F, E, F, F], [T, F, F, E, T, F, E, T, T, T, T, F, E, F, F]), ([T, F, F, T, E, E, F, T, T, T, E, F, T, F, F], [T, F, F, T, E, E, F, T, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4176 (And.intro z_4180 trivial))

theorem z_4182 : le (tf [T, F, F, E, T, T, F, E, F, E, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, F, E, F, E, T, T, T, F, F] [([T, F, F, E, T, E, F, T, F, E, T, T, T, F, F], [T, F, F, E, T, F, E, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2615 trivial)

theorem z_4183 : le (tf [T, F, F, T, E, T, F, E, E, F, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, F, E, E, F, T, T, T, F, F] [([T, F, F, E, T, T, F, E, E, F, T, T, T, F, F], [T, F, F, E, T, T, F, E, F, E, T, T, T, F, F]), ([T, F, F, T, E, E, F, T, E, F, T, T, T, F, F], [T, F, F, T, E, E, F, T, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4182 (And.intro z_4178 trivial))

theorem z_4184 : le (tf [T, F, E, T, F, T, F, E, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, F, E, T, F, E, T, T, F, F] [([E, F, T, T, F, T, F, E, T, F, E, T, T, F, F], [F, E, T, T, F, T, F, E, T, F, E, T, T, F, F]), ([T, F, E, T, F, E, F, T, T, F, E, T, T, F, F], [T, F, F, T, E, E, F, T, T, F, E, T, T, F, F]), ([T, F, E, T, F, T, F, E, E, F, T, T, T, F, F], [T, F, F, T, E, T, F, E, E, F, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4163 (And.intro z_4179 (And.intro z_4183 trivial)))

theorem z_4185 : le (tf [T, F, E, T, F, T, F, E, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, F, E, T, T, F, E, T, F, F] [([E, F, T, T, F, T, F, E, T, T, F, E, T, F, F], [F, E, T, T, F, T, F, E, T, T, F, E, T, F, F]), ([T, F, E, T, F, E, F, T, T, T, F, E, T, F, F], [T, F, F, T, E, E, F, T, T, T, F, E, T, F, F]), ([T, F, E, T, F, T, F, E, T, E, F, T, T, F, F], [T, F, E, T, F, T, F, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4164 (And.intro z_4180 (And.intro z_4184 trivial)))

theorem z_4186 : le (tf [T, F, E, T, F, T, F, E, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, F, E, T, T, T, F, E, F, F] [([E, F, T, T, F, T, F, E, T, T, T, F, E, F, F], [F, E, T, T, F, T, F, E, T, T, T, F, E, F, F]), ([T, F, E, T, F, E, F, T, T, T, T, F, E, F, F], [T, F, F, T, E, E, F, T, T, T, T, F, E, F, F]), ([T, F, E, T, F, T, F, E, T, T, E, F, T, F, F], [T, F, E, T, F, T, F, E, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4165 (And.intro z_4181 (And.intro z_4185 trivial)))

theorem z_4187 : le (tf [T, F, E, T, F, T, T, F, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, E, F, E, T, T, F, F] [([E, F, T, T, F, T, T, F, E, F, E, T, T, F, F], [F, E, T, T, F, T, T, F, E, F, E, T, T, F, F]), ([T, F, E, T, F, T, E, F, T, F, E, T, T, F, F], [T, F, E, T, F, T, F, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4166 (And.intro z_4184 trivial))

theorem z_4188 : le (tf [T, F, E, T, F, T, T, F, E, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, E, T, F, E, T, F, F] [([E, F, T, T, F, T, T, F, E, T, F, E, T, F, F], [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F]), ([T, F, E, T, F, T, E, F, T, T, F, E, T, F, F], [T, F, E, T, F, T, F, E, T, T, F, E, T, F, F]), ([T, F, E, T, F, T, T, F, E, E, F, T, T, F, F], [T, F, E, T, F, T, T, F, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4167 (And.intro z_4185 (And.intro z_4187 trivial)))

theorem z_4189 : le (tf [T, F, E, T, F, T, T, F, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, E, T, T, F, E, F, F] [([E, F, T, T, F, T, T, F, E, T, T, F, E, F, F], [F, E, T, T, F, T, T, F, E, T, T, F, E, F, F]), ([T, F, E, T, F, T, E, F, T, T, T, F, E, F, F], [T, F, E, T, F, T, F, E, T, T, T, F, E, F, F]), ([T, F, E, T, F, T, T, F, E, T, E, F, T, F, F], [T, F, E, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4168 (And.intro z_4186 (And.intro z_4188 trivial)))

theorem z_4190 : le (tf [T, F, E, T, F, T, T, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, E, F, E, T, F, F] [([E, F, T, T, F, T, T, T, F, E, F, E, T, F, F], [F, E, T, T, F, T, T, T, F, E, F, E, T, F, F]), ([T, F, E, T, F, T, T, E, F, T, F, E, T, F, F], [T, F, E, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4169 (And.intro z_4188 trivial))

theorem z_4191 : le (tf [T, F, E, T, F, T, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, T, F, E, T, F, E, F, F] [([E, F, T, T, F, T, T, T, F, E, T, F, E, F, F], [F, E, T, T, F, T, T, T, F, E, T, F, E, F, F]), ([T, F, E, T, F, T, T, E, F, T, T, F, E, F, F], [T, F, E, T, F, T, T, F, E, T, T, F, E, F, F]), ([T, F, E, T, F, T, T, T, F, E, E, F, T, F, F], [T, F, E, T, F, T, T, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4170 (And.intro z_4189 (And.intro z_4190 trivial)))

theorem z_4192 : le (tf [T, T, F, F, E, E, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, F, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4193 : le (tf [T, T, F, F, E, T, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, F, T, T, F, F, E, F] [([T, T, F, F, E, E, T, T, F, T, T, F, F, E, F], [T, T, F, F, E, E, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4192 trivial)

theorem z_4194 : le (tf [T, T, F, F, F, E, E, T, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, T, T, F, E, T, F, F] [([T, T, F, F, F, E, E, T, T, E, F, T, T, F, F], [T, T, F, F, F, E, E, T, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3267 trivial)

theorem z_4195 : le (tf [T, T, F, F, E, F, T, E, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, T, T, F, E, T, F, F] [([T, T, F, F, E, F, E, T, T, T, F, E, T, F, F], [T, T, F, F, F, E, E, T, T, T, F, E, T, F, F]), ([T, T, F, F, E, F, T, E, T, E, F, T, T, F, F], [T, T, F, F, E, F, T, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4194 (And.intro z_3269 trivial))

theorem z_4196 : le (tf [T, T, F, F, E, T, E, F, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, T, T, F, E, T, F, F] [([T, T, F, F, E, E, T, F, T, T, F, E, T, F, F], [T, T, F, F, E, F, T, E, T, T, F, E, T, F, F]), ([T, T, F, F, E, T, E, F, T, E, F, T, T, F, F], [T, T, F, F, E, T, F, E, T, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4195 (And.intro z_3283 trivial))

theorem z_4197 : le (tf [T, T, F, F, E, T, E, F, T, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, T, F, T, F, T, E, F] [([T, T, F, F, E, E, T, F, T, F, T, F, T, E, F], [T, T, F, F, E, F, T, E, T, F, T, F, T, E, F]), ([T, T, F, F, E, T, E, F, T, F, T, F, E, T, F], [T, T, F, F, E, T, F, E, T, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3398 (And.intro z_3226 trivial))

theorem z_4198 : le (tf [T, T, F, F, E, T, T, F, F, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, F, E, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4199 : le (tf [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F] [([T, T, F, F, E, T, E, F, T, F, T, E, T, F, F], [T, T, F, F, E, T, E, F, T, F, T, F, T, E, F]), ([T, T, F, F, E, T, T, F, E, F, E, T, T, F, F], [T, T, F, F, E, T, T, F, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4197 (And.intro z_4198 trivial))

theorem z_4200 : le (tf [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F] [([T, T, F, F, E, T, E, F, T, T, E, F, T, F, F], [T, T, F, F, E, T, E, F, T, T, F, E, T, F, F]), ([T, T, F, F, E, T, T, F, E, E, T, F, T, F, F], [T, T, F, F, E, T, T, F, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4196 (And.intro z_4199 trivial))

theorem z_4201 : le (tf [T, T, F, F, E, T, T, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, E, F, T, T, F, E, F, F] [([T, T, F, F, E, T, E, T, F, T, T, F, E, F, F], [T, T, F, F, E, T, E, T, F, T, T, F, F, E, F]), ([T, T, F, F, E, T, T, E, F, T, E, F, T, F, F], [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4193 (And.intro z_4200 trivial))

theorem z_4202 : le (tf [T, T, F, F, E, T, T, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, F, E, E, F, T, F, F] [([T, T, F, F, E, T, T, E, F, T, E, F, T, F, F], [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4200 trivial)

theorem z_4203 : le (tf [T, T, F, E, F, T, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, T, F, E, T, F, E, F, F] [([T, E, F, T, F, T, T, T, F, E, T, F, E, F, F], [T, F, E, T, F, T, T, T, F, E, T, F, E, F, F]), ([T, T, F, E, F, T, T, E, F, T, T, F, E, F, F], [T, T, F, F, E, T, T, E, F, T, T, F, E, F, F]), ([T, T, F, E, F, T, T, T, F, E, E, F, T, F, F], [T, T, F, F, E, T, T, T, F, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4191 (And.intro z_4201 (And.intro z_4202 trivial)))

theorem z_4204 : le (tf [F, E, T, T, F, F, E, T, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, T, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4205 : le (tf [F, E, T, T, F, T, F, E, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, E, T, T, T, F, F, F, E] [([F, E, T, T, F, E, F, T, T, T, T, F, F, F, E], [F, E, T, T, F, F, E, T, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4204 trivial)

theorem z_4206 : le (tf [F, E, T, T, F, T, F, T, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, F, T, E, T, T, F, F, E, F] [([F, E, T, T, F, T, F, E, T, T, T, F, F, E, F], [F, E, T, T, F, T, F, E, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4205 trivial)

theorem z_4207 : le (tf [T, F, F, E, F, E, T, T, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, T, T, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4208 : le (tf [T, F, F, E, T, F, E, T, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, T, T, T, T, F, F, F, E] [([T, F, F, E, E, F, T, T, T, T, T, F, F, F, E], [T, F, F, E, F, E, T, T, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4207 trivial)

theorem z_4209 : le (tf [T, F, F, E, T, T, F, E, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, F, E, T, T, T, F, F, F, E] [([T, F, F, E, T, E, F, T, T, T, T, F, F, F, E], [T, F, F, E, T, F, E, T, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4208 trivial)

theorem z_4210 : le (tf [T, F, F, T, E, F, E, T, T, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, T, T, T, T, F, F, E, F] [([T, F, F, E, T, F, E, T, T, T, T, F, F, E, F], [T, F, F, E, T, F, E, T, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4208 trivial)

theorem z_4211 : le (tf [T, F, F, T, E, T, F, E, T, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, F, E, T, T, T, F, F, E, F] [([T, F, F, E, T, T, F, E, T, T, T, F, F, E, F], [T, F, F, E, T, T, F, E, T, T, T, F, F, F, E]), ([T, F, F, T, E, E, F, T, T, T, T, F, F, E, F], [T, F, F, T, E, F, E, T, T, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4209 (And.intro z_4210 trivial))

theorem z_4212 : le (tf [T, F, E, T, F, T, F, T, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, F, T, E, T, T, F, F, E, F] [([E, F, T, T, F, T, F, T, E, T, T, F, F, E, F], [F, E, T, T, F, T, F, T, E, T, T, F, F, E, F]), ([T, F, E, T, F, T, F, E, T, T, T, F, F, E, F], [T, F, F, T, E, T, F, E, T, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4206 (And.intro z_4211 trivial))

theorem z_4213 : le (tf [T, T, F, E, F, T, F, T, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, F, T, E, T, T, F, F, E, F] [([T, E, F, T, F, T, F, T, E, T, T, F, F, E, F], [T, F, E, T, F, T, F, T, E, T, T, F, F, E, F]), ([T, T, F, E, F, T, F, E, T, T, T, F, F, E, F], [T, T, F, F, E, T, F, E, T, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4212 (And.intro z_3260 trivial))

theorem z_4214 : le (tf [T, T, F, T, F, F, E, E, F, E, T, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, T, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4215 : le (tf [T, T, F, T, F, F, E, E, T, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, E, T, T, F, F] [([T, T, F, T, F, F, E, E, E, F, T, T, T, F, F], [T, T, F, T, F, F, E, E, F, E, T, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4214 trivial)

theorem z_4216 : le (tf [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F] [([T, T, F, T, F, F, E, E, T, E, F, T, T, F, F], [T, T, F, T, F, F, E, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4215 trivial)

theorem z_4217 : le (tf [T, T, F, T, F, F, E, E, T, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, T, F, E, F, F] [([T, T, F, T, F, F, E, E, T, T, E, F, T, F, F], [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4216 trivial)

theorem z_4218 : le (tf [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F] [([T, T, F, T, F, F, E, E, T, T, E, F, T, F, F], [T, T, F, T, F, F, E, E, T, T, F, E, T, F, F]), ([T, T, F, T, F, F, E, T, E, E, T, F, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4216 (And.intro z_4095 trivial))

theorem z_4219 : le (tf [T, T, F, T, F, E, F, T, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, T, E, T, T, F, E, F, F] [([T, T, F, E, F, T, F, T, E, T, T, F, E, F, F], [T, T, F, E, F, T, F, T, E, T, T, F, F, E, F]), ([T, T, F, T, F, E, F, E, T, T, T, F, E, F, F], [T, T, F, T, F, F, E, E, T, T, T, F, E, F, F]), ([T, T, F, T, F, E, F, T, E, T, E, F, T, F, F], [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4213 (And.intro z_4217 (And.intro z_4218 trivial)))

theorem z_4220 : le (tf [T, T, F, T, F, F, E, E, E, T, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, T, F, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4221 : le (tf [T, T, F, T, F, E, F, E, T, E, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, T, E, F, T, T, F, F] [([T, T, F, E, F, T, F, E, T, E, F, T, T, F, F], [T, T, F, F, E, T, F, E, T, E, F, T, T, F, F]), ([T, T, F, T, F, E, F, E, E, T, F, T, T, F, F], [T, T, F, T, F, F, E, E, E, T, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3283 (And.intro z_4220 trivial))

theorem z_4222 : le (tf [T, T, F, T, F, E, E, F, T, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, T, T, F, E, T, F, F] [([T, T, F, E, F, T, E, F, T, T, F, E, T, F, F], [T, T, F, F, E, T, E, F, T, T, F, E, T, F, F]), ([T, T, F, T, F, E, E, F, T, E, F, T, T, F, F], [T, T, F, T, F, E, F, E, T, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4196 (And.intro z_4221 trivial))

theorem z_4223 : le (tf [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F] [([T, T, F, T, F, F, E, T, E, E, T, F, T, F, F], [T, T, F, T, F, F, E, T, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4095 trivial)

theorem z_4224 : le (tf [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F] [([T, T, F, E, F, T, T, F, E, T, E, F, T, F, F], [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F]), ([T, T, F, T, F, E, E, F, T, T, E, F, T, F, F], [T, T, F, T, F, E, E, F, T, T, F, E, T, F, F]), ([T, T, F, T, F, E, T, F, E, E, T, F, T, F, F], [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4200 (And.intro z_4222 (And.intro z_4223 trivial)))

theorem z_4225 : le (tf [T, T, F, T, F, E, T, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, E, F, T, T, F, E, F, F] [([T, T, F, E, F, T, T, E, F, T, T, F, E, F, F], [T, T, F, F, E, T, T, E, F, T, T, F, E, F, F]), ([T, T, F, T, F, E, E, T, F, T, T, F, E, F, F], [T, T, F, T, F, E, F, T, E, T, T, F, E, F, F]), ([T, T, F, T, F, E, T, E, F, T, E, F, T, F, F], [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4201 (And.intro z_4219 (And.intro z_4224 trivial)))

theorem z_4226 : le (tf [T, T, F, T, F, E, T, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, F, E, E, F, T, F, F] [([T, T, F, E, F, T, T, T, F, E, E, F, T, F, F], [T, T, F, F, E, T, T, T, F, E, E, F, T, F, F]), ([T, T, F, T, F, E, T, E, F, T, E, F, T, F, F], [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4202 (And.intro z_4224 trivial))

theorem z_4227 : le (tf [T, T, F, T, F, F, E, T, T, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4228 : le (tf [T, T, F, T, F, F, E, T, T, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4229 : le (tf [T, T, F, T, F, F, E, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, E, F, T, F, E] [([T, T, F, T, F, F, E, T, E, F, T, F, T, F, E], [T, T, F, T, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, F, T, F, F, E, T, T, F, E, F, E, F, T], [T, T, F, T, F, F, E, T, T, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1720 (And.intro z_4228 trivial))

theorem z_4230 : le (tf [T, T, F, T, F, F, E, E, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4231 : le (tf [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F] [([T, T, F, T, F, F, E, E, T, T, T, F, F, E, F], [T, T, F, T, F, F, E, E, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4230 trivial)

theorem z_4232 : le (tf [T, T, F, T, F, F, E, E, T, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, T, F, F, E, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4233 : le (tf [T, T, F, T, F, F, E, T, T, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4234 : le (tf [T, T, F, T, F, F, E, T, T, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, T, F, F, E, T, F, E] [([T, T, F, T, F, F, E, T, T, F, F, E, E, F, T], [T, T, F, T, F, F, E, T, T, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4233 trivial)

theorem z_4235 : le (tf [T, T, F, T, F, F, E, F, E, T, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, F, T, T, E, F] [([T, T, F, T, F, F, E, F, E, T, F, T, E, T, F], [T, T, F, T, F, F, E, F, E, T, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1723 trivial)

theorem z_4236 : le (tf [T, T, F, T, F, F, E, T, F, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, F, E, F, T, T, E, F] [([T, T, F, T, F, F, E, E, F, T, F, T, T, E, F], [T, T, F, T, F, F, E, F, E, T, F, T, T, E, F]), ([T, T, F, T, F, F, E, T, F, E, F, T, E, T, F], [T, T, F, T, F, F, E, T, F, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4235 (And.intro z_1726 trivial))

theorem z_4237 : le (tf [T, T, F, T, F, F, F, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, T, E, E, F, E, T, T, F] [([T, T, F, T, F, F, F, E, T, E, F, E, T, T, F], [T, T, F, T, F, F, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4026 trivial)

theorem z_4238 : le (tf [T, T, F, T, F, F, E, T, F, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, F, E, F, T, E, T, F] [([T, T, F, T, F, F, E, E, F, T, F, T, E, T, F], [T, T, F, T, F, F, E, F, E, T, F, T, E, T, F]), ([T, T, F, T, F, F, E, T, F, E, F, E, T, T, F], [T, T, F, T, F, F, F, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4030 (And.intro z_4237 trivial))

theorem z_4239 : le (tf [T, T, F, T, F, T, F, E, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, E, T, T, F, F, E, F] [([T, T, F, T, F, E, F, T, E, T, T, F, F, E, F], [T, T, F, T, F, F, E, T, E, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4231 trivial)

theorem z_4240 : le (tf [T, T, F, T, F, F, F, E, T, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, F, E, T, F, E] [([T, T, F, T, F, F, F, E, T, E, F, T, T, F, E], [T, T, F, T, F, F, F, E, T, F, E, T, T, F, E]), ([T, T, F, T, F, F, F, E, T, T, F, E, E, F, T], [T, T, F, T, F, F, F, E, T, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3946 (And.intro z_3948 trivial))

theorem z_4241 : le (tf [T, T, F, T, F, F, F, E, T, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, T, F, E, F, E] [([T, T, F, T, F, F, F, E, T, T, E, F, T, F, E], [T, T, F, T, F, F, F, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4240 trivial)

theorem z_4242 : le (tf [T, T, F, T, F, F, T, F, F, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, F, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4243 : le (tf [T, T, F, T, F, F, T, F, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, E, F, T, E, T] [([T, T, F, T, F, F, T, F, F, E, E, F, E, T, T], [T, T, F, T, F, F, T, F, F, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4242 trivial)

theorem z_4244 : le (tf [T, T, F, T, F, F, T, F, F, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, E, T, E, F, T] [([T, T, F, T, F, F, T, F, F, E, E, E, T, F, T], [T, T, F, T, F, F, T, F, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4243 trivial)

theorem z_4245 : le (tf [T, T, F, T, F, F, T, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, E, T, T, F, E] [([T, T, F, T, F, F, E, F, T, F, E, T, T, F, E], [T, T, F, T, F, F, F, E, T, F, E, T, T, F, E]), ([T, T, F, T, F, F, T, F, E, F, E, T, E, F, T], [T, T, F, T, F, F, T, F, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3946 (And.intro z_4244 trivial))

theorem z_4246 : le (tf [T, T, F, T, F, F, T, F, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4247 : le (tf [T, T, F, T, F, F, T, F, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, E, T, F, E, T] [([T, T, F, T, F, F, E, F, T, F, E, T, F, E, T], [T, T, F, T, F, F, F, E, T, F, E, T, F, E, T]), ([T, T, F, T, F, F, T, F, E, F, E, E, F, T, T], [T, T, F, T, F, F, T, F, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1713 (And.intro z_4246 trivial))

theorem z_4248 : le (tf [T, T, F, T, F, F, T, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, F, E, T] [([T, T, F, T, F, F, E, F, T, T, F, E, F, E, T], [T, T, F, T, F, F, F, E, T, T, F, E, F, E, T]), ([T, T, F, T, F, F, T, F, E, E, F, T, F, E, T], [T, T, F, T, F, F, T, F, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3948 (And.intro z_4247 trivial))

theorem z_4249 : le (tf [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E] [([T, T, F, T, F, F, E, F, T, T, F, E, T, F, E], [T, T, F, T, F, F, F, E, T, T, F, E, T, F, E]), ([T, T, F, T, F, F, T, F, E, E, F, T, T, F, E], [T, T, F, T, F, F, T, F, E, F, E, T, T, F, E]), ([T, T, F, T, F, F, T, F, E, T, F, E, E, F, T], [T, T, F, T, F, F, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4240 (And.intro z_4245 (And.intro z_4248 trivial)))

theorem z_4250 : le (tf [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E] [([T, T, F, T, F, F, E, F, T, T, T, F, E, F, E], [T, T, F, T, F, F, F, E, T, T, T, F, E, F, E]), ([T, T, F, T, F, F, T, F, E, T, E, F, T, F, E], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4241 (And.intro z_4249 trivial))

theorem z_4251 : le (tf [T, T, F, T, F, F, T, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, F, E, E, F, T] [([T, T, F, T, F, F, T, F, E, T, F, E, E, F, T], [T, T, F, T, F, F, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4248 trivial)

theorem z_4252 : le (tf [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E] [([T, T, F, T, F, F, T, F, E, T, E, F, T, F, E], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E]), ([T, T, F, T, F, F, T, F, T, E, E, F, E, F, T], [T, T, F, T, F, F, T, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4249 (And.intro z_4251 trivial))

theorem z_4253 : le (tf [T, T, F, T, F, F, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, T, F, E, E, F] [([T, T, F, T, F, F, T, F, E, T, T, F, E, E, F], [T, T, F, T, F, F, T, F, E, T, T, F, E, F, E]), ([T, T, F, T, F, F, T, F, T, E, E, F, T, E, F], [T, T, F, T, F, F, T, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4250 (And.intro z_4252 trivial))

theorem z_4254 : le (tf [T, T, F, T, F, F, F, E, T, T, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4255 : le (tf [T, T, F, T, F, F, T, F, E, T, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, F, F, E, E] [([T, T, F, T, F, F, E, F, T, T, T, F, F, E, E], [T, T, F, T, F, F, F, E, T, T, T, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4254 trivial)

theorem z_4256 : le (tf [T, T, F, T, F, F, E, F, T, T, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4257 : le (tf [T, T, F, T, F, F, F, F, E, E, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, F, E, E, T, T, T, F, E] [([T, T, F, T, F, F, F, F, E, E, T, T, E, F, T], [T, T, F, T, F, F, F, F, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4020 trivial)

theorem z_4258 : le (tf [T, T, F, T, F, F, F, E, F, T, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, F, T, E, T, T, F, E] [([T, T, F, T, F, F, F, E, F, E, T, T, T, F, E], [T, T, F, T, F, F, F, F, E, E, T, T, T, F, E]), ([T, T, F, T, F, F, F, E, F, T, E, T, E, F, T], [T, T, F, T, F, F, F, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4257 (And.intro z_4022 trivial))

theorem z_4259 : le (tf [T, T, F, T, F, F, F, E, T, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, E, F, T, T, F, E] [([T, T, F, T, F, F, F, E, E, T, F, T, T, F, E], [T, T, F, T, F, F, F, E, F, T, E, T, T, F, E]), ([T, T, F, T, F, F, F, E, T, E, F, T, E, F, T], [T, T, F, T, F, F, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4258 (And.intro z_3926 trivial))

theorem z_4260 : le (tf [T, T, F, T, F, F, F, E, T, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, F, E, E, F, T] [([T, T, F, T, F, F, F, E, T, E, F, T, E, F, T], [T, T, F, T, F, F, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3926 trivial)

theorem z_4261 : le (tf [T, T, F, T, F, F, E, F, T, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, F, E, T, F, E] [([T, T, F, T, F, F, E, F, T, E, F, T, T, F, E], [T, T, F, T, F, F, F, E, T, E, F, T, T, F, E]), ([T, T, F, T, F, F, E, F, T, T, F, E, E, F, T], [T, T, F, T, F, F, F, E, T, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4259 (And.intro z_4260 trivial))

theorem z_4262 : le (tf [T, T, F, T, F, F, E, F, T, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, T, F, E, F, E] [([T, T, F, T, F, F, E, F, T, T, E, F, T, F, E], [T, T, F, T, F, F, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4261 trivial)

theorem z_4263 : le (tf [T, T, F, T, F, F, T, F, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, E, E, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4264 : le (tf [T, T, F, T, F, F, T, F, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, E, T, E, F, T] [([T, T, F, T, F, F, E, F, T, F, E, T, E, F, T], [T, T, F, T, F, F, F, E, T, F, E, T, E, F, T]), ([T, T, F, T, F, F, T, F, E, F, E, E, T, F, T], [T, T, F, T, F, F, T, F, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3926 (And.intro z_4263 trivial))

theorem z_4265 : le (tf [T, T, F, T, F, F, T, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, F, T, T, F, E] [([T, T, F, T, F, F, E, F, T, E, F, T, T, F, E], [T, T, F, T, F, F, F, E, T, E, F, T, T, F, E]), ([T, T, F, T, F, F, T, F, E, E, F, T, E, F, T], [T, T, F, T, F, F, T, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4259 (And.intro z_4264 trivial))

theorem z_4266 : le (tf [T, T, F, T, F, F, T, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, E, F, T] [([T, T, F, T, F, F, E, F, T, T, F, E, E, F, T], [T, T, F, T, F, F, F, E, T, T, F, E, E, F, T]), ([T, T, F, T, F, F, T, F, E, E, F, T, E, F, T], [T, T, F, T, F, F, T, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4260 (And.intro z_4264 trivial))

theorem z_4267 : le (tf [T, T, F, T, F, F, T, F, T, E, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, E, F, T] [([T, T, F, T, F, F, T, F, E, T, E, F, E, F, T], [T, T, F, T, F, F, T, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4266 trivial)

theorem z_4268 : le (tf [T, T, F, T, F, F, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, F, T, E, E, F] [([T, T, F, T, F, F, F, E, T, T, F, E, T, E, F], [T, T, F, T, F, F, F, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4240 trivial)

theorem z_4269 : le (tf [T, T, F, T, F, F, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, T, T, T, E, F, E, F] [([T, T, F, T, F, F, F, E, T, T, E, T, F, E, F], [T, T, F, T, F, F, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4268 trivial)

theorem z_4270 : le (tf [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F] [([T, T, F, T, F, F, E, F, T, T, F, T, E, E, F], [T, T, F, T, F, F, F, E, T, T, F, T, E, E, F]), ([T, T, F, T, F, F, T, F, E, T, F, E, T, E, F], [T, T, F, T, F, F, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4268 (And.intro z_4249 trivial))

theorem z_4271 : le (tf [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, T, E, F, E, F] [([T, T, F, T, F, F, E, F, T, T, T, E, F, E, F], [T, T, F, T, F, F, F, E, T, T, T, E, F, E, F]), ([T, T, F, T, F, F, T, F, E, T, E, T, F, E, F], [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4269 (And.intro z_4270 trivial))

theorem z_4272 : le (tf [T, T, F, T, F, F, E, F, T, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, F, E, F, T, E] [([T, T, F, T, F, F, E, F, T, E, F, T, F, T, E], [T, T, F, T, F, F, E, F, T, F, E, T, F, T, E]), ([T, T, F, T, F, F, E, F, T, T, F, E, F, E, T], [T, T, F, T, F, F, F, E, T, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1731 (And.intro z_3948 trivial))

theorem z_4273 : le (tf [T, T, F, T, F, F, T, F, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4274 : le (tf [T, T, F, T, F, F, T, F, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, E, T, E, T, F] [([T, T, F, T, F, F, E, F, T, F, E, T, E, T, F], [T, T, F, T, F, F, E, F, T, F, E, T, F, T, E]), ([T, T, F, T, F, F, T, F, E, F, E, E, T, T, F], [T, T, F, T, F, F, T, F, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1731 (And.intro z_4273 trivial))

theorem z_4275 : le (tf [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F] [([T, T, F, T, F, F, E, F, T, T, F, E, E, T, F], [T, T, F, T, F, F, E, F, T, T, F, E, F, T, E]), ([T, T, F, T, F, F, T, F, E, E, F, T, E, T, F], [T, T, F, T, F, F, T, F, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4272 (And.intro z_4274 trivial))

theorem z_4276 : le (tf [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F] [([T, T, F, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4275 trivial)

theorem z_4277 : le (tf [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, T, F, E, F] [([T, T, F, T, F, F, T, F, E, T, E, T, F, E, F], [T, T, F, T, F, F, T, F, E, T, F, T, E, E, F]), ([T, T, F, T, F, F, T, F, T, E, E, E, F, T, F], [T, T, F, T, F, F, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4270 (And.intro z_4276 trivial))

theorem z_4278 : le (tf [T, T, F, T, F, F, F, E, E, F, T, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, F, T, T, T, E, F] [([T, T, F, T, F, F, F, E, E, F, T, T, E, T, F], [T, T, F, T, F, F, F, E, E, F, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1730 trivial)

theorem z_4279 : le (tf [T, T, F, T, F, F, E, F, T, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, F, E, T, T, E, F] [([T, T, F, T, F, F, E, F, E, F, T, T, T, E, F], [T, T, F, T, F, F, F, E, E, F, T, T, T, E, F]), ([T, T, F, T, F, F, E, F, T, F, E, T, E, T, F], [T, T, F, T, F, F, E, F, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4278 (And.intro z_1731 trivial))

theorem z_4280 : le (tf [T, T, F, T, F, F, E, F, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, F, E, T, E, F] [([T, T, F, T, F, F, E, F, T, E, F, T, T, E, F], [T, T, F, T, F, F, E, F, T, F, E, T, T, E, F]), ([T, T, F, T, F, F, E, F, T, T, F, E, E, T, F], [T, T, F, T, F, F, E, F, T, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4279 (And.intro z_4272 trivial))

theorem z_4281 : le (tf [T, T, F, T, F, F, E, F, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, T, F, E, E, F] [([T, T, F, T, F, F, E, F, T, T, E, F, T, E, F], [T, T, F, T, F, F, E, F, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4280 trivial)

theorem z_4282 : le (tf [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E] [([T, T, F, T, F, F, E, F, T, F, E, T, T, F, E], [T, T, F, T, F, F, F, E, T, F, E, T, T, F, E]), ([T, T, F, T, F, F, E, F, T, F, T, E, E, F, T], [T, T, F, T, F, F, F, E, T, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3946 (And.intro z_1714 trivial))

theorem z_4283 : le (tf [T, T, F, T, F, F, T, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, T, E, E, F, T] [([T, T, F, T, F, F, E, F, T, F, T, E, E, F, T], [T, T, F, T, F, F, F, E, T, F, T, E, E, F, T]), ([T, T, F, T, F, F, T, F, E, F, E, T, E, F, T], [T, T, F, T, F, F, T, F, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1714 (And.intro z_4244 trivial))

theorem z_4284 : le (tf [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E] [([T, T, F, T, F, F, E, F, T, E, T, F, T, F, E], [T, T, F, T, F, F, E, F, T, F, T, E, T, F, E]), ([T, T, F, T, F, F, T, F, E, E, T, F, E, F, T], [T, T, F, T, F, F, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4282 (And.intro z_4283 trivial))

theorem z_4285 : le (tf [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F] [([T, T, F, T, F, F, E, F, T, T, E, F, T, E, F], [T, T, F, T, F, F, E, F, T, T, F, E, T, E, F]), ([T, T, F, T, F, F, T, F, E, E, T, F, T, E, F], [T, T, F, T, F, F, T, F, E, E, T, F, T, F, E]), ([T, T, F, T, F, F, T, F, E, T, E, F, E, T, F], [T, T, F, T, F, F, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4280 (And.intro z_4284 (And.intro z_4275 trivial)))

theorem z_4286 : le (tf [T, T, F, T, F, F, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, F, T, E, E, F] [([T, T, F, T, F, F, E, F, T, T, F, E, T, E, F], [T, T, F, T, F, F, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4261 trivial)

theorem z_4287 : le (tf [T, T, F, T, F, F, E, F, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, T, E, F, E, F] [([T, T, F, T, F, F, E, F, T, T, E, T, F, E, F], [T, T, F, T, F, F, E, F, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4286 trivial)

theorem z_4288 : le (tf [T, T, F, T, F, F, E, F, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, F, E, E, T, F] [([T, T, F, T, F, F, E, F, T, E, F, T, E, T, F], [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4027 trivial)

theorem z_4289 : le (tf [T, T, F, T, F, F, T, F, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, F, E, E, T, T, F] [([T, T, F, T, F, F, E, F, T, F, E, E, T, T, F], [T, T, F, T, F, F, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4026 trivial)

theorem z_4290 : le (tf [T, T, F, T, F, F, T, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, F, T, E, T, F] [([T, T, F, T, F, F, E, F, T, E, F, T, E, T, F], [T, T, F, T, F, F, F, E, T, E, F, T, E, T, F]), ([T, T, F, T, F, F, T, F, E, E, F, E, T, T, F], [T, T, F, T, F, F, T, F, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4027 (And.intro z_4289 trivial))

theorem z_4291 : le (tf [T, T, F, T, F, F, T, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, F, E, T, T, E, F, F] [([T, T, F, T, F, F, E, T, F, E, T, T, E, F, F], [T, T, F, T, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, F, T, F, F, T, E, F, E, T, E, T, F, F], [T, T, F, T, F, F, T, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1701 (And.intro z_1740 trivial))

theorem z_4292 : le (tf [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F] [([T, T, F, T, F, F, T, F, E, T, E, E, T, F, F], [T, T, F, T, F, F, T, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4285 trivial)

theorem z_4293 : le (tf [T, T, F, T, F, F, T, E, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, T, F, E, T, E, F, F] [([T, T, F, T, F, F, E, T, T, F, E, T, E, F, F], [T, T, F, T, F, F, E, T, T, F, E, T, F, E, F]), ([T, T, F, T, F, F, T, E, E, F, T, T, E, F, F], [T, T, F, T, F, F, T, E, F, E, T, T, E, F, F]), ([T, T, F, T, F, F, T, E, T, F, E, E, T, F, F], [T, T, F, T, F, F, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3974 (And.intro z_4291 (And.intro z_4292 trivial)))

theorem z_4294 : le (tf [F, E, T, T, F, T, T, F, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, F, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4295 : le (tf [F, E, T, T, F, T, T, F, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, F, E, T, F, E, T, F] [([F, E, T, T, F, T, T, F, F, E, E, F, T, T, F], [F, E, T, T, F, T, T, F, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4294 trivial)

theorem z_4296 : le (tf [F, E, T, T, F, T, T, F, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, F, E, T, T, F, E, F] [([F, E, T, T, F, T, T, F, F, E, T, E, F, T, F], [F, E, T, T, F, T, T, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4295 trivial)

theorem z_4297 : le (tf [F, E, T, T, F, T, T, F, T, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, T, F, E, F, E, T, F] [([F, E, T, T, F, T, T, F, E, F, T, F, E, T, F], [F, E, T, T, F, T, T, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4295 trivial)

theorem z_4298 : le (tf [F, E, T, T, F, T, T, F, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, T, F, E, T, F, E, F] [([F, E, T, T, F, T, T, F, E, F, T, T, F, E, F], [F, E, T, T, F, T, T, F, F, E, T, T, F, E, F]), ([F, E, T, T, F, T, T, F, T, F, E, E, F, T, F], [F, E, T, T, F, T, T, F, T, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4296 (And.intro z_4297 trivial))

theorem z_4299 : le (tf [F, E, T, T, F, T, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, T, F, T, E, E, F, F] [([F, E, T, T, F, T, T, F, T, F, E, T, E, F, F], [F, E, T, T, F, T, T, F, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4298 trivial)

theorem z_4300 : le (tf [T, F, F, E, T, T, T, F, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, T, T, F, F, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4301 : le (tf [T, F, F, T, E, T, T, F, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, T, T, F, F, E, E, F, T, T, F] [([T, F, F, E, T, T, T, F, F, E, E, F, T, T, F], [T, F, F, E, T, T, T, F, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4300 trivial)

theorem z_4302 : le (tf [T, F, E, T, F, T, T, F, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, F, E, T, F, E, T, F] [([E, F, T, T, F, T, T, F, F, E, T, F, E, T, F], [F, E, T, T, F, T, T, F, F, E, T, F, E, T, F]), ([T, F, E, T, F, T, T, F, F, E, E, F, T, T, F], [T, F, F, T, E, T, T, F, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4295 (And.intro z_4301 trivial))

theorem z_4303 : le (tf [T, F, E, T, F, T, T, F, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, F, E, T, T, F, E, F] [([E, F, T, T, F, T, T, F, F, E, T, T, F, E, F], [F, E, T, T, F, T, T, F, F, E, T, T, F, E, F]), ([T, F, E, T, F, T, T, F, F, E, T, E, F, T, F], [T, F, E, T, F, T, T, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4296 (And.intro z_4302 trivial))

theorem z_4304 : le (tf [T, F, E, T, F, T, T, F, T, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, T, F, E, F, E, T, F] [([E, F, T, T, F, T, T, F, T, F, E, F, E, T, F], [F, E, T, T, F, T, T, F, T, F, E, F, E, T, F]), ([T, F, E, T, F, T, T, F, E, F, T, F, E, T, F], [T, F, E, T, F, T, T, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4297 (And.intro z_4302 trivial))

theorem z_4305 : le (tf [T, F, E, T, F, T, T, F, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, T, F, E, T, F, E, F] [([E, F, T, T, F, T, T, F, T, F, E, T, F, E, F], [F, E, T, T, F, T, T, F, T, F, E, T, F, E, F]), ([T, F, E, T, F, T, T, F, E, F, T, T, F, E, F], [T, F, E, T, F, T, T, F, F, E, T, T, F, E, F]), ([T, F, E, T, F, T, T, F, T, F, E, E, F, T, F], [T, F, E, T, F, T, T, F, T, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4298 (And.intro z_4303 (And.intro z_4304 trivial)))

theorem z_4306 : le (tf [T, F, E, T, F, T, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, T, F, T, E, E, F, F] [([E, F, T, T, F, T, T, F, T, F, T, E, E, F, F], [F, E, T, T, F, T, T, F, T, F, T, E, E, F, F]), ([T, F, E, T, F, T, T, F, T, F, E, T, E, F, F], [T, F, E, T, F, T, T, F, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4299 (And.intro z_4305 trivial))

theorem z_4307 : le (tf [T, T, F, E, F, T, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, F, T, F, T, E, E, F, F] [([T, E, F, T, F, T, T, F, T, F, T, E, E, F, F], [T, F, E, T, F, T, T, F, T, F, T, E, E, F, F]), ([T, T, F, E, F, T, T, F, T, F, E, T, E, F, F], [T, T, F, F, E, T, T, F, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4306 (And.intro z_3303 trivial))

theorem z_4308 : le (tf [T, T, F, T, F, F, E, F, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, E, T, F, T, F] [([T, T, F, T, F, F, E, F, E, T, E, T, F, T, F], [T, T, F, T, F, F, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4030 trivial)

theorem z_4309 : le (tf [T, T, F, T, F, F, E, E, T, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, E, F, T, F] [([T, T, F, T, F, F, E, E, T, F, E, T, F, T, F], [T, T, F, T, F, F, E, F, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4308 trivial)

theorem z_4310 : le (tf [T, T, F, T, F, E, F, E, T, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, T, F, T, T, F, E, F] [([T, T, F, E, F, T, F, E, T, F, T, T, F, E, F], [T, T, F, F, E, T, F, E, T, F, T, T, F, E, F]), ([T, T, F, T, F, E, F, E, T, F, T, E, F, T, F], [T, T, F, T, F, F, E, E, T, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3227 (And.intro z_4309 trivial))

theorem z_4311 : le (tf [T, T, F, T, F, F, T, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, F, E, E, T, F, T, F] [([T, T, F, T, F, F, E, T, F, E, E, T, F, T, F], [T, T, F, T, F, F, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4032 trivial)

theorem z_4312 : le (tf [T, T, F, T, F, F, T, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, E, F, T, F] [([T, T, F, T, F, F, E, T, E, F, T, E, F, T, F], [T, T, F, T, F, F, E, T, F, E, T, E, F, T, F]), ([T, T, F, T, F, F, T, E, E, F, E, T, F, T, F], [T, T, F, T, F, F, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4033 (And.intro z_4311 trivial))

theorem z_4313 : le (tf [T, T, F, T, F, E, T, F, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, E, F, T, T, F, E, F] [([T, T, F, E, F, T, T, F, E, F, T, T, F, E, F], [T, T, F, F, E, T, T, F, E, F, T, T, F, E, F]), ([T, T, F, T, F, E, E, F, T, F, T, T, F, E, F], [T, T, F, T, F, E, F, E, T, F, T, T, F, E, F]), ([T, T, F, T, F, E, T, F, E, F, T, E, F, T, F], [T, T, F, T, F, F, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3231 (And.intro z_4310 (And.intro z_4312 trivial)))

theorem z_4314 : le (tf [T, T, F, T, F, F, E, F, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, E, F, T, F, T] [([T, T, F, T, F, F, E, F, E, T, E, F, T, F, T], [T, T, F, T, F, F, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4042 trivial)

theorem z_4315 : le (tf [T, T, F, T, F, F, E, E, T, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, F, E, F, T] [([T, T, F, T, F, F, E, E, T, F, E, F, T, F, T], [T, T, F, T, F, F, E, F, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4314 trivial)

theorem z_4316 : le (tf [T, T, F, T, F, E, F, E, T, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, T, F, T, F, T, F, E] [([T, T, F, E, F, T, F, E, T, F, T, F, T, F, E], [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E]), ([T, T, F, T, F, E, F, E, T, F, T, F, E, F, T], [T, T, F, T, F, F, E, E, T, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3237 (And.intro z_4315 trivial))

theorem z_4317 : le (tf [T, T, F, T, F, F, T, E, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, F, E, E, F, T, F, T] [([T, T, F, T, F, F, E, T, F, E, E, F, T, F, T], [T, T, F, T, F, F, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4044 trivial)

theorem z_4318 : le (tf [T, T, F, T, F, F, T, E, E, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, F, E, F, T] [([T, T, F, T, F, F, E, T, E, F, T, F, E, F, T], [T, T, F, T, F, F, E, T, F, E, T, F, E, F, T]), ([T, T, F, T, F, F, T, E, E, F, E, F, T, F, T], [T, T, F, T, F, F, T, E, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4045 (And.intro z_4317 trivial))

theorem z_4319 : le (tf [T, T, F, T, F, E, T, F, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, E, F, T, F, T, F, E] [([T, T, F, E, F, T, T, F, E, F, T, F, T, F, E], [T, T, F, F, E, T, T, F, E, F, T, F, T, F, E]), ([T, T, F, T, F, E, E, F, T, F, T, F, T, F, E], [T, T, F, T, F, E, F, E, T, F, T, F, T, F, E]), ([T, T, F, T, F, E, T, F, E, F, T, F, E, F, T], [T, T, F, T, F, F, T, E, E, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3245 (And.intro z_4316 (And.intro z_4318 trivial)))

theorem z_4320 : le (tf [T, T, F, T, F, E, T, F, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, T, F, F, E, E, T, F] [([T, T, F, E, F, T, T, F, T, F, F, E, E, T, F], [T, T, F, F, E, T, T, F, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3248 trivial)

theorem z_4321 : le (tf [T, T, F, T, F, E, T, F, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, T, F, E, F, T, E, F] [([T, T, F, E, F, T, T, F, T, F, E, F, T, E, F], [T, T, F, F, E, T, T, F, T, F, E, F, T, E, F]), ([T, T, F, T, F, E, T, F, E, F, T, F, T, E, F], [T, T, F, T, F, E, T, F, E, F, T, F, T, F, E]), ([T, T, F, T, F, E, T, F, T, F, E, F, E, T, F], [T, T, F, T, F, E, T, F, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3249 (And.intro z_4319 (And.intro z_4320 trivial)))

theorem z_4322 : le (tf [T, T, F, T, F, E, T, F, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, T, F, E, T, E, F, F] [([T, T, F, E, F, T, T, F, T, F, E, T, E, F, F], [T, T, F, F, E, T, T, F, T, F, E, T, E, F, F]), ([T, T, F, T, F, E, T, F, E, F, T, T, E, F, F], [T, T, F, T, F, E, T, F, E, F, T, T, F, E, F]), ([T, T, F, T, F, E, T, F, T, F, E, E, T, F, F], [T, T, F, T, F, E, T, F, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3303 (And.intro z_4313 (And.intro z_4321 trivial)))

theorem z_4323 : le (tf [T, T, F, T, F, E, F, E, T, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, T, T, T, F, F, E, F] [([T, T, F, E, F, T, F, E, T, T, T, F, F, E, F], [T, T, F, F, E, T, F, E, T, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3260 trivial)

theorem z_4324 : le (tf [T, T, F, T, F, E, T, F, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, F, E, T, T, F, F, E, F] [([T, T, F, E, F, T, T, F, E, T, T, F, F, E, F], [T, T, F, F, E, T, T, F, E, T, T, F, F, E, F]), ([T, T, F, T, F, E, E, F, T, T, T, F, F, E, F], [T, T, F, T, F, E, F, E, T, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3261 (And.intro z_4323 trivial))

theorem z_4325 : le (tf [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F] [([T, T, F, T, F, E, F, T, E, T, E, F, T, F, F], [T, T, F, T, F, F, E, T, E, T, E, F, T, F, F]), ([T, T, F, T, F, T, F, E, E, E, T, F, T, F, F], [T, T, F, T, F, T, F, E, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4218 (And.intro z_4098 trivial))

theorem z_4326 : le (tf [T, T, F, T, F, T, E, F, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, E, F, E, T, T, F, E, F, F] [([T, T, F, T, F, E, T, F, E, T, T, F, E, F, F], [T, T, F, T, F, E, T, F, E, T, T, F, F, E, F]), ([T, T, F, T, F, T, E, F, E, T, E, F, T, F, F], [T, T, F, T, F, T, F, E, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4324 (And.intro z_4325 trivial))

theorem z_4327 : le (tf [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F] [([T, T, F, T, F, E, T, F, E, E, T, F, T, F, F], [T, T, F, T, F, F, T, E, E, E, T, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4223 trivial)

theorem z_4328 : le (tf [T, T, F, T, F, T, E, E, F, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, E, E, F, T, E, F, T, F, F] [([T, T, F, T, F, E, T, E, F, T, E, F, T, F, F], [T, T, F, T, F, E, T, F, E, T, E, F, T, F, F]), ([T, T, F, T, F, T, E, E, F, E, T, F, T, F, F], [T, T, F, T, F, T, E, F, E, E, T, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4224 (And.intro z_4327 trivial))

theorem z_4329 : le (tf [F, E, T, T, T, T, F, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, E, E, F, T, F, F] [([F, E, T, T, T, T, F, E, F, T, E, F, T, F, F], [F, E, T, T, T, T, F, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1298 trivial)

theorem z_4330 : le (tf [F, E, T, T, T, T, F, T, E, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, E, F, T, F, E, F, F] [([F, E, T, T, T, T, F, E, T, F, T, F, E, F, F], [F, E, T, T, T, T, F, E, T, F, T, F, F, E, F]), ([F, E, T, T, T, T, F, T, E, F, E, F, T, F, F], [F, E, T, T, T, T, F, T, F, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1965 (And.intro z_4329 trivial))

theorem z_4331 : le (tf [T, F, E, T, T, T, F, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, E, E, F, T, F, F] [([E, F, T, T, T, T, F, T, F, E, E, F, T, F, F], [F, E, T, T, T, T, F, T, F, E, E, F, T, F, F]), ([T, F, E, T, T, T, F, E, F, T, E, F, T, F, F], [T, F, E, T, T, T, F, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4329 (And.intro z_1332 trivial))

theorem z_4332 : le (tf [T, F, E, T, T, T, F, T, E, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, E, F, T, F, E, F, F] [([E, F, T, T, T, T, F, T, E, F, T, F, E, F, F], [F, E, T, T, T, T, F, T, E, F, T, F, E, F, F]), ([T, F, E, T, T, T, F, E, T, F, T, F, E, F, F], [T, F, E, T, T, T, F, E, T, F, T, F, F, E, F]), ([T, F, E, T, T, T, F, T, E, F, E, F, T, F, F], [T, F, E, T, T, T, F, T, F, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4330 (And.intro z_1966 (And.intro z_4331 trivial)))

theorem z_4333 : le (tf [T, T, F, E, T, T, F, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, E, E, F, T, F, F] [([T, E, F, T, T, T, F, T, F, E, E, F, T, F, F], [T, F, E, T, T, T, F, T, F, E, E, F, T, F, F]), ([T, T, F, E, T, T, F, E, F, T, E, F, T, F, F], [T, T, F, E, T, T, F, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4331 (And.intro z_1370 trivial))

theorem z_4334 : le (tf [T, T, F, E, T, T, F, T, E, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, E, F, T, F, E, F, F] [([T, E, F, T, T, T, F, T, E, F, T, F, E, F, F], [T, F, E, T, T, T, F, T, E, F, T, F, E, F, F]), ([T, T, F, E, T, T, F, E, T, F, T, F, E, F, F], [T, T, F, E, T, T, F, E, T, F, T, F, F, E, F]), ([T, T, F, E, T, T, F, T, E, F, E, F, T, F, F], [T, T, F, E, T, T, F, T, F, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4332 (And.intro z_1967 (And.intro z_4333 trivial)))

theorem z_4335 : le (tf [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, T, F, T, E, F, E, F, T, F, F] [([T, T, F, E, T, T, F, T, E, F, E, F, T, F, F], [T, T, F, E, T, T, F, T, F, E, E, F, T, F, F]), ([T, T, F, T, E, T, F, E, T, F, E, F, T, F, F], [T, T, F, T, F, T, E, E, T, F, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4333 (And.intro z_2067 trivial))

theorem z_4336 : le (tf [T, T, F, F, E, T, T, E, T, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, E, T, F, T, F, E, F, F] [([T, T, F, F, E, T, E, T, T, F, T, F, E, F, F], [T, T, F, F, E, T, E, T, T, F, T, F, F, E, F]), ([T, T, F, F, E, T, T, E, T, F, E, F, T, F, F], [T, T, F, F, E, T, T, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3579 (And.intro z_1969 trivial))

theorem z_4337 : le (tf [T, T, F, T, F, E, T, E, T, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, E, T, F, T, F, E, F, F] [([T, T, F, E, F, T, T, E, T, F, T, F, E, F, F], [T, T, F, F, E, T, T, E, T, F, T, F, E, F, F]), ([T, T, F, T, F, E, E, T, T, F, T, F, E, F, F], [T, T, F, T, F, E, E, T, T, F, T, F, F, E, F]), ([T, T, F, T, F, E, T, E, T, F, E, F, T, F, F], [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4336 (And.intro z_3580 (And.intro z_1970 trivial)))

theorem z_4338 : le (tf [T, T, F, T, F, F, E, T, E, E, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, E, F, T, T, F, F] [([T, T, F, T, F, F, E, E, T, E, F, T, T, F, F], [T, T, F, T, F, F, E, E, T, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4215 trivial)

theorem z_4339 : le (tf [T, T, F, T, F, T, F, E, E, E, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, T, F, E, E, E, F, T, T, F, F] [([T, T, F, T, F, E, F, T, E, E, F, T, T, F, F], [T, T, F, T, F, F, E, T, E, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4338 trivial)

theorem z_4340 : le (tf [T, T, F, T, F, F, E, E, T, T, F, F, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4341 : le (tf [T, T, F, T, F, F, E, E, T, T, F, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, T, F, E] [([T, T, F, T, F, F, E, E, T, T, F, F, E, F, T], [T, T, F, T, F, F, E, E, T, T, F, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4340 trivial)

theorem z_4342 : le (tf [T, T, F, T, F, F, E, E, T, T, F, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4343 : le (tf [T, T, F, T, F, F, E, E, T, T, F, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, T, F, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4344 : le (tf [T, T, F, T, F, F, E, E, F, T, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, T, T, E, T, F, F] [([T, T, F, T, F, F, E, E, F, T, E, T, T, F, F], [T, T, F, T, F, F, E, F, E, T, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4093 trivial)

theorem z_4345 : le (tf [T, T, F, T, F, F, F, E, E, F, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, F, T, T, T, F, E] [([T, T, F, T, F, F, F, E, E, F, T, T, E, F, T], [T, T, F, T, F, F, F, E, F, E, T, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3920 trivial)

theorem z_4346 : le (tf [T, T, F, T, F, F, E, F, T, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, F, E, T, T, F, E] [([T, T, F, T, F, F, E, F, E, F, T, T, T, F, E], [T, T, F, T, F, F, F, E, E, F, T, T, T, F, E]), ([T, T, F, T, F, F, E, F, T, F, E, T, E, F, T], [T, T, F, T, F, F, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4345 (And.intro z_3926 trivial))

theorem z_4347 : le (tf [T, T, F, T, F, F, E, F, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, F, T, E, E, F, T] [([T, T, F, T, F, F, E, F, T, F, E, T, E, F, T], [T, T, F, T, F, F, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3926 trivial)

theorem z_4348 : le (tf [T, T, F, T, F, F, E, F, E, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, T, T, F, T, E, F] [([T, T, F, T, F, F, E, F, E, T, T, F, E, T, F], [T, T, F, T, F, F, F, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4018 trivial)

theorem z_4349 : le (tf [T, T, F, T, F, F, E, F, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, E, E, F, T, T, F] [([T, T, F, T, F, F, E, F, E, T, E, F, T, T, F], [T, T, F, T, F, F, F, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1694 trivial)

theorem z_4350 : le (tf [T, T, F, T, F, F, E, E, T, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, T, F, E, T, F] [([T, T, F, T, F, F, E, E, T, F, E, F, T, T, F], [T, T, F, T, F, F, E, F, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4349 trivial)

theorem z_4351 : le (tf [T, T, F, T, F, F, T, F, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, F, T, T, E, F] [([T, T, F, T, F, F, E, F, T, E, F, T, T, E, F], [T, T, F, T, F, F, E, F, T, F, E, T, T, E, F]), ([T, T, F, T, F, F, T, F, E, E, F, T, E, T, F], [T, T, F, T, F, F, T, F, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4279 (And.intro z_4274 trivial))

theorem z_4352 : le (tf [T, T, F, T, F, F, E, F, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, E, F, T, E, F] [([T, T, F, T, F, F, E, F, T, E, T, F, T, E, F], [T, T, F, T, F, F, E, F, T, E, T, F, T, F, E]), ([T, T, F, T, F, F, E, F, T, T, E, F, E, T, F], [T, T, F, T, F, F, E, F, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4039 (And.intro z_4288 trivial))

theorem z_4353 : le (tf [T, T, F, T, F, F, T, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, F, E, T, F, T] [([T, T, F, T, F, F, E, F, T, E, F, E, T, F, T], [T, T, F, T, F, F, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4037 trivial)

theorem z_4354 : le (tf [T, T, F, T, F, F, T, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, T, F, E, F, T] [([T, T, F, T, F, F, E, F, T, E, T, F, E, F, T], [T, T, F, T, F, F, F, E, T, E, T, F, E, F, T]), ([T, T, F, T, F, F, T, F, E, E, E, F, T, F, T], [T, T, F, T, F, F, T, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4038 (And.intro z_4353 trivial))

theorem z_4355 : le (tf [T, T, F, T, F, F, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, F, E, E, E, F, T, T, F] [([T, T, F, T, F, F, E, F, T, E, E, F, T, T, F], [T, T, F, T, F, F, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4089 trivial)

theorem z_4356 : le (tf [T, T, F, T, F, F, T, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, F, E, E, F, T, T, F] [([T, T, F, T, F, F, E, T, F, E, E, F, T, T, F], [T, T, F, T, F, F, E, T, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1699 trivial)

theorem z_4357 : le (tf [T, T, F, T, F, F, T, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, F, T, F, E, T, F] [([T, T, F, T, F, F, E, T, E, F, T, F, E, T, F], [T, T, F, T, F, F, E, T, F, E, T, F, E, T, F]), ([T, T, F, T, F, F, T, E, E, F, E, F, T, T, F], [T, T, F, T, F, F, T, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1700 (And.intro z_4356 trivial))

theorem z_4358 : le (tf [T, T, F, T, F, F, E, F, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, T, T, E, E, T, F, F] [([T, T, F, T, F, F, E, F, T, E, T, E, T, F, F], [T, T, F, T, F, F, E, F, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1733 trivial)

theorem z_4359 : le (tf [T, T, F, T, F, F, T, E, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, F, E, T, T, F, F] [([T, T, F, T, F, F, E, T, E, F, E, T, T, F, F], [T, T, F, T, F, F, E, T, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4094 trivial)

theorem z_4360 : le (tf [F, E, T, T, F, T, T, F, T, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, T, F, T, E, E, F, T, F, F] [([F, E, T, T, F, T, T, F, E, T, E, F, T, F, F], [F, E, T, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4167 trivial)

theorem z_4361 : le (tf [T, F, E, T, F, T, T, F, T, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, T, F, T, E, E, F, T, F, F] [([E, F, T, T, F, T, T, F, T, E, E, F, T, F, F], [F, E, T, T, F, T, T, F, T, E, E, F, T, F, F]), ([T, F, E, T, F, T, T, F, E, T, E, F, T, F, F], [T, F, E, T, F, T, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4360 (And.intro z_4188 trivial))

theorem z_4362 : le (tf [T, T, F, E, F, T, T, F, T, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, T, F, T, E, E, F, T, F, F] [([T, E, F, T, F, T, T, F, T, E, E, F, T, F, F], [T, F, E, T, F, T, T, F, T, E, E, F, T, F, F]), ([T, T, F, E, F, T, T, F, E, T, E, F, T, F, F], [T, T, F, F, E, T, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4361 (And.intro z_4200 trivial))

theorem z_4363 : le (tf [T, T, F, F, E, T, T, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, T, E, F, E, F, T, F, F] [([T, T, F, F, E, T, T, E, T, F, E, F, T, F, F], [T, T, F, F, E, T, T, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1969 trivial)

theorem z_4364 : le (tf [T, T, F, T, F, E, T, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, T, T, E, F, E, F, T, F, F] [([T, T, F, E, F, T, T, T, E, F, E, F, T, F, F], [T, T, F, F, E, T, T, T, E, F, E, F, T, F, F]), ([T, T, F, T, F, E, T, E, T, F, E, F, T, F, F], [T, T, F, T, F, E, T, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4363 (And.intro z_1970 trivial))

theorem z_4365 : le (tf [F, E, T, T, T, T, F, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, E, F, E, F, T, F, F] [([F, E, T, T, T, T, F, E, T, F, E, F, T, F, F], [F, E, T, T, T, T, F, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1456 trivial)

theorem z_4366 : le (tf [T, F, E, T, T, T, F, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, E, F, E, F, T, F, F] [([E, F, T, T, T, T, F, T, E, F, E, F, T, F, F], [F, E, T, T, T, T, F, T, E, F, E, F, T, F, F]), ([T, F, E, T, T, T, F, E, T, F, E, F, T, F, F], [T, F, E, T, T, T, F, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4365 (And.intro z_1463 trivial))

theorem z_4367 : le (tf [T, T, F, E, T, T, F, T, E, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, E, F, E, F, T, F, F] [([T, E, F, T, T, T, F, T, E, F, E, F, T, F, F], [T, F, E, T, T, T, F, T, E, F, E, F, T, F, F]), ([T, T, F, E, T, T, F, E, T, F, E, F, T, F, F], [T, T, F, E, T, T, F, F, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4366 (And.intro z_1469 trivial))

theorem z_4368 : le (tf [F, E, T, T, T, T, T, E, F, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, T, E, F, F, E, F, T, F, F] [([F, E, T, T, T, T, E, T, F, F, E, F, T, F, F], [F, E, T, T, T, T, F, T, E, F, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4365 trivial)

theorem z_4369 : le (tf [T, F, E, T, T, T, T, E, F, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, T, E, F, F, E, F, T, F, F] [([E, F, T, T, T, T, T, E, F, F, E, F, T, F, F], [F, E, T, T, T, T, T, E, F, F, E, F, T, F, F]), ([T, F, E, T, T, T, E, T, F, F, E, F, T, F, F], [T, F, E, T, T, T, F, T, E, F, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4368 (And.intro z_4366 trivial))

theorem z_4370 : le (tf [T, T, F, E, T, T, T, E, F, F, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, T, E, F, F, E, F, T, F, F] [([T, E, F, T, T, T, T, E, F, F, E, F, T, F, F], [T, F, E, T, T, T, T, E, F, F, E, F, T, F, F]), ([T, T, F, E, T, T, E, T, F, F, E, F, T, F, F], [T, T, F, E, T, T, F, T, E, F, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4369 (And.intro z_4367 trivial))

theorem z_4371 : le (tf [T, T, T, F, F, T, F, T, F, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4372 : le (tf [T, T, T, F, F, T, F, T, F, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, F, E, T, E] [([T, T, T, F, F, T, F, T, F, F, E, F, E, E, T], [T, T, T, F, F, T, F, T, F, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4371 trivial)

theorem z_4373 : le (tf [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E] [([T, T, T, F, F, T, F, T, F, F, E, E, F, T, E], [T, T, T, F, F, T, F, T, F, F, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4372 trivial)

theorem z_4374 : le (tf [T, T, T, F, F, T, F, T, F, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, T, E, E, F, E] [([T, T, T, F, F, T, F, T, F, F, E, T, E, F, E], [T, T, T, F, F, T, F, T, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4373 trivial)

theorem z_4375 : le (tf [T, T, T, F, F, T, F, T, F, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4376 : le (tf [T, T, T, F, F, T, F, T, F, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, F, T, E] [([T, T, T, F, F, T, F, T, F, F, E, E, F, E, T], [T, T, T, F, F, T, F, T, F, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4375 trivial)

theorem z_4377 : le (tf [T, T, T, F, F, T, F, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4378 : le (tf [T, T, T, F, F, T, F, T, F, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, T, F, E] [([T, T, T, F, F, T, F, T, F, F, E, E, E, F, T], [T, T, T, F, F, T, F, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4377 trivial)

theorem z_4379 : le (tf [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, T, E, E, F] [([T, T, T, F, F, T, F, T, F, F, E, E, T, E, F], [T, T, T, F, F, T, F, T, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4378 trivial)

theorem z_4380 : le (tf [T, T, T, F, F, E, F, T, F, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, F, T, F, E, T, F, E] [([T, T, T, F, F, E, F, T, F, E, F, T, T, F, E], [T, T, T, F, F, F, E, T, F, E, F, T, T, F, E]), ([T, T, T, F, F, E, F, T, F, T, F, E, E, F, T], [T, T, T, F, F, F, E, T, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1058 (And.intro z_1059 trivial))

theorem z_4381 : le (tf [T, T, T, F, F, E, F, T, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, F, T, T, F, E, F, E] [([T, T, T, F, F, E, F, T, F, T, E, F, T, F, E], [T, T, T, F, F, E, F, T, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4380 trivial)

theorem z_4382 : le (tf [T, T, T, F, F, T, F, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, E, F, T, T, F, E, E, F] [([T, T, T, F, F, E, F, T, F, T, T, F, E, E, F], [T, T, T, F, F, E, F, T, F, T, T, F, E, F, E]), ([T, T, T, F, F, T, F, E, F, T, E, F, T, E, F], [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4381 (And.intro z_830 trivial))

theorem z_4383 : le (tf [T, T, T, F, F, T, F, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, F, E, E, T, F] [([T, T, T, F, F, T, F, E, F, T, F, E, E, T, F], [T, T, T, F, F, T, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_814 trivial)

theorem z_4384 : le (tf [T, T, T, F, F, T, F, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, F, T, E, F] [([T, T, T, F, F, T, F, E, F, T, E, F, T, E, F], [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F]), ([T, T, T, F, F, T, F, T, F, E, E, F, E, T, F], [T, T, T, F, F, T, F, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_830 (And.intro z_4383 trivial))

theorem z_4385 : le (tf [T, T, T, F, F, F, E, T, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, T, F, T, T, E, F, E, F] [([T, T, T, F, F, F, E, T, F, T, E, T, F, E, F], [T, T, T, F, F, F, E, T, F, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1053 trivial)

theorem z_4386 : le (tf [T, T, T, F, F, T, F, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, E, F, T, T, E, F, E, F] [([T, T, T, F, F, E, F, T, F, T, T, E, F, E, F], [T, T, T, F, F, F, E, T, F, T, T, E, F, E, F]), ([T, T, T, F, F, T, F, E, F, T, E, T, F, E, F], [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4385 (And.intro z_823 trivial))

theorem z_4387 : le (tf [T, T, T, F, F, T, F, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, F, E, T, F] [([T, T, T, F, F, T, F, E, F, T, E, F, E, T, F], [T, T, T, F, F, T, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_822 trivial)

theorem z_4388 : le (tf [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, T, F, E, F] [([T, T, T, F, F, T, F, E, F, T, E, T, F, E, F], [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F]), ([T, T, T, F, F, T, F, T, F, E, E, E, F, T, F], [T, T, T, F, F, T, F, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_823 (And.intro z_4387 trivial))

theorem z_4389 : le (tf [T, T, T, F, F, E, F, T, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, F, T, F, T, E, E, F] [([T, T, T, F, F, E, F, T, F, T, F, E, T, E, F], [T, T, T, F, F, E, F, T, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4380 trivial)

theorem z_4390 : le (tf [T, T, T, F, F, E, F, T, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, F, T, T, E, F, E, F] [([T, T, T, F, F, E, F, T, F, T, E, T, F, E, F], [T, T, T, F, F, E, F, T, F, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4389 trivial)

theorem z_4391 : le (tf [T, T, T, F, F, T, F, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, E, F, T, T, E, E, F, F] [([T, T, T, F, F, E, F, T, F, T, T, E, E, F, F], [T, T, T, F, F, E, F, T, F, T, T, E, F, E, F]), ([T, T, T, F, F, T, F, E, F, T, E, T, E, F, F], [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4390 (And.intro z_831 trivial))

theorem z_4392 : le (tf [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, T, E, F, F] [([T, T, T, F, F, T, F, E, F, T, E, T, E, F, F], [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F]), ([T, T, T, F, F, T, F, T, F, E, E, E, T, F, F], [T, T, T, F, F, T, F, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_831 (And.intro z_4384 trivial))

theorem z_4393 : le (tf [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F] [([T, T, T, F, F, T, F, F, E, T, E, T, E, F, F], [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F]), ([T, T, T, F, F, T, F, F, T, E, E, E, T, F, F], [T, T, T, F, F, T, F, F, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_823 (And.intro z_2428 trivial))

theorem z_4394 : le (tf [T, T, T, F, F, T, F, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, E, T, F, F] [([T, T, T, F, F, T, F, E, F, T, E, E, T, F, F], [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_934 trivial)

theorem z_4395 : le (tf [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, E, F, E, T, E, F, F] [([T, T, T, F, F, T, F, E, T, F, E, T, E, F, F], [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F]), ([T, T, T, F, F, T, F, T, E, F, E, E, T, F, F], [T, T, T, F, F, T, F, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4393 (And.intro z_4394 trivial))

theorem z_4396 : le (tf [T, T, T, F, F, T, F, T, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, E, E, E, F, T, F, F] [([T, T, T, F, F, T, F, E, T, E, E, F, T, F, F], [T, T, T, F, F, T, F, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_916 trivial)

theorem z_4397 : le (tf [T, T, T, F, F, E, T, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, E, F, T, T, F, E, F, F] [([T, T, T, F, F, E, E, T, F, T, T, F, E, F, F], [T, T, T, F, F, E, F, T, E, T, T, F, E, F, F]), ([T, T, T, F, F, E, T, E, F, T, E, F, T, F, F], [T, T, T, F, F, E, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 (And.intro z_1389 trivial))

theorem z_4398 : le (tf [T, T, T, F, F, F, E, E, T, T, F, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, T, F, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4399 : le (tf [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F] [([T, T, T, F, F, F, E, E, T, T, F, E, F, T, F], [T, T, T, F, F, F, E, E, T, T, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4398 trivial)

theorem z_4400 : le (tf [T, T, T, F, F, F, E, T, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, T, E, T, F, E, F, T, F] [([T, T, T, F, F, F, E, E, T, T, F, E, F, T, F], [T, T, T, F, F, F, E, E, T, T, F, F, E, T, F]), ([T, T, T, F, F, F, E, T, E, E, F, T, F, T, F], [T, T, T, F, F, F, E, T, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4398 (And.intro z_1401 trivial))

theorem z_4401 : le (tf [T, T, T, F, F, E, F, T, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, E, T, F, T, F, E, F] [([T, T, T, F, F, E, F, E, T, T, F, T, F, E, F], [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F]), ([T, T, T, F, F, E, F, T, E, T, F, E, F, T, F], [T, T, T, F, F, F, E, T, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4399 (And.intro z_4400 trivial))

theorem z_4402 : le (tf [T, T, T, F, F, E, T, E, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, E, F, T, F, T, F, E, F] [([T, T, T, F, F, E, E, T, F, T, F, T, F, E, F], [T, T, T, F, F, E, F, T, E, T, F, T, F, E, F]), ([T, T, T, F, F, E, T, E, F, T, F, E, F, T, F], [T, T, T, F, F, E, T, F, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4401 (And.intro z_1403 trivial))

theorem z_4403 : le (tf [T, T, T, F, F, E, T, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4404 : le (tf [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F] [([T, T, T, F, F, E, T, E, F, T, F, T, E, F, F], [T, T, T, F, F, E, T, E, F, T, F, T, F, E, F]), ([T, T, T, F, F, E, T, T, F, E, F, E, T, F, F], [T, T, T, F, F, E, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4402 (And.intro z_4403 trivial))

theorem z_4405 : le (tf [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F] [([T, T, T, F, F, E, T, E, F, T, T, E, F, F, F], [T, T, T, F, F, E, T, E, F, T, T, F, E, F, F]), ([T, T, T, F, F, E, T, T, F, E, E, T, F, F, F], [T, T, T, F, F, E, T, T, F, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4397 (And.intro z_4404 trivial))

theorem z_4406 : le (tf [T, T, T, F, F, F, E, E, T, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4407 : le (tf [T, T, T, F, F, F, E, T, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, T, E, T, T, F, F, E, F] [([T, T, T, F, F, F, E, E, T, T, T, F, F, E, F], [T, T, T, F, F, F, E, E, T, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4406 trivial)

theorem z_4408 : le (tf [T, T, T, F, F, T, F, E, E, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, E, E, T, T, F, F, E, F] [([T, T, T, F, F, E, F, T, E, T, T, F, F, E, F], [T, T, T, F, F, F, E, T, E, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4407 trivial)

theorem z_4409 : le (tf [T, T, T, F, F, E, F, T, E, T, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, T, E, T, T, E, F, F, F] [([T, T, T, F, F, E, F, E, T, T, T, E, F, F, F], [T, T, T, F, F, E, F, E, T, T, T, F, E, F, F]), ([T, T, T, F, F, E, F, T, E, T, E, T, F, F, F], [T, T, T, F, F, E, F, T, E, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1172 (And.intro z_922 trivial))

theorem z_4410 : le (tf [T, T, T, F, F, T, F, T, F, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, T, E, F] [([T, T, T, F, F, T, F, T, F, F, E, E, E, T, F], [T, T, T, F, F, T, F, T, F, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4376 trivial)

theorem z_4411 : le (tf [T, T, T, F, F, T, F, T, F, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4412 : le (tf [T, T, T, F, F, T, F, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, F, E, T, E, F] [([T, T, T, F, F, T, F, E, F, T, F, E, T, E, F], [T, T, T, F, F, T, F, F, E, T, F, E, T, E, F]), ([T, T, T, F, F, T, F, T, F, E, F, E, E, T, F], [T, T, T, F, F, T, F, T, F, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_930 (And.intro z_4411 trivial))

theorem z_4413 : le (tf [T, T, T, F, F, T, F, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, F, E, E, E, F, T, F] [([T, T, T, F, F, T, F, E, F, T, E, E, F, T, F], [T, T, T, F, F, T, F, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_931 trivial)

theorem z_4414 : le (tf [T, T, T, F, F, T, F, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, E, F, E, E, T, F, F] [([T, T, T, F, F, T, F, E, T, F, E, E, T, F, F], [T, T, T, F, F, T, F, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_832 trivial)

theorem z_4415 : le (tf [T, T, T, F, F, T, F, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, F, T, E, E, F, E, T, F, F] [([T, T, T, F, F, T, F, E, T, E, F, E, T, F, F], [T, T, T, F, F, T, F, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_868 trivial)

theorem z_4416 : le (tf [E, T, T, F, T, T, F, F, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, F, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4417 : le (tf [E, T, T, F, T, T, F, F, E, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, F, E, T, F, F] [([E, T, T, F, T, T, F, F, E, E, F, T, T, F, F], [E, T, T, F, T, T, F, F, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4416 trivial)

theorem z_4418 : le (tf [E, T, T, F, T, T, F, F, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, T, F, E, F, F] [([E, T, T, F, T, T, F, F, E, T, E, F, T, F, F], [E, T, T, F, T, T, F, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4417 trivial)

theorem z_4419 : le (tf [E, T, T, F, T, T, F, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, E, F, E, T, F, F] [([E, T, T, F, T, T, F, E, F, T, F, E, T, F, F], [E, T, T, F, T, T, F, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4417 trivial)

theorem z_4420 : le (tf [E, T, T, F, T, T, F, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, E, T, F, E, F, F] [([E, T, T, F, T, T, F, E, F, T, T, F, E, F, F], [E, T, T, F, T, T, F, F, E, T, T, F, E, F, F]), ([E, T, T, F, T, T, F, T, F, E, E, F, T, F, F], [E, T, T, F, T, T, F, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4418 (And.intro z_4419 trivial))

theorem z_4421 : le (tf [E, T, T, F, F, E, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, T, F, T, T, F, F, E, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4422 : le (tf [E, T, T, F, T, F, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, T, F, T, T, F, F, E, F] [([E, T, T, F, E, F, T, T, F, T, T, F, F, E, F], [E, T, T, F, F, E, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4421 trivial)

theorem z_4423 : le (tf [F, E, F, E, T, T, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, T, T, F, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4424 : le (tf [F, E, T, F, E, T, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, T, T, F, T, T, F, F, F, E] [([F, E, E, F, T, T, T, T, F, T, T, F, F, F, E], [F, E, F, E, T, T, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4423 trivial)

theorem z_4425 : le (tf [F, E, T, T, F, E, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, T, F, T, T, F, F, F, E] [([F, E, T, E, F, T, T, T, F, T, T, F, F, F, E], [F, E, T, F, E, T, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4424 trivial)

theorem z_4426 : le (tf [F, E, T, T, F, T, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, E, T, F, T, T, F, F, E, F] [([F, E, T, T, F, E, T, T, F, T, T, F, F, E, F], [F, E, T, T, F, E, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4425 trivial)

theorem z_4427 : le (tf [T, F, E, F, E, T, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, T, F, T, T, F, F, F, E] [([E, F, T, F, E, T, T, T, F, T, T, F, F, F, E], [F, E, T, F, E, T, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4424 trivial)

theorem z_4428 : le (tf [T, F, E, T, F, E, T, T, F, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, T, F, T, T, F, F, F, E] [([E, F, T, T, F, E, T, T, F, T, T, F, F, F, E], [F, E, T, T, F, E, T, T, F, T, T, F, F, F, E]), ([T, F, E, E, F, T, T, T, F, T, T, F, F, F, E], [T, F, E, F, E, T, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4425 (And.intro z_4427 trivial))

theorem z_4429 : le (tf [T, F, E, T, F, T, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, E, T, F, T, T, F, F, E, F] [([E, F, T, T, F, T, E, T, F, T, T, F, F, E, F], [F, E, T, T, F, T, E, T, F, T, T, F, F, E, F]), ([T, F, E, T, F, E, T, T, F, T, T, F, F, E, F], [T, F, E, T, F, E, T, T, F, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4426 (And.intro z_4428 trivial))

theorem z_4430 : le (tf [T, F, T, E, E, T, F, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, F, T, F, T, T, F, F, E, F] [([T, F, E, T, E, T, F, T, F, T, T, F, F, E, F], [T, F, E, T, F, T, E, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4429 trivial)

theorem z_4431 : le (tf [T, E, T, F, T, E, F, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, F, T, F, T, T, F, F, E, F] [([E, T, T, F, T, E, F, T, F, T, T, F, F, E, F], [E, T, T, F, T, F, E, T, F, T, T, F, F, E, F]), ([T, E, T, F, E, T, F, T, F, T, T, F, F, E, F], [T, F, T, E, E, T, F, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4422 (And.intro z_4430 trivial))

theorem z_4432 : le (tf [T, F, T, E, T, T, F, F, E, E, T, F, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, F, E, E, T, F, T, F, F] [([T, F, E, T, T, T, F, F, E, E, T, F, T, F, F], [T, F, E, T, T, T, F, F, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_673 trivial)

theorem z_4433 : le (tf [T, E, T, F, T, T, F, F, E, T, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, F, E, T, E, F, T, F, F] [([E, T, T, F, T, T, F, F, E, T, E, F, T, F, F], [E, T, T, F, T, T, F, F, E, T, F, E, T, F, F]), ([T, E, T, F, T, T, F, F, E, E, T, F, T, F, F], [T, F, T, E, T, T, F, F, E, E, T, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4417 (And.intro z_4432 trivial))

theorem z_4434 : le (tf [T, E, T, F, T, T, F, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, E, F, T, T, F, E, F, F] [([E, T, T, F, T, T, F, E, F, T, T, F, E, F, F], [E, T, T, F, T, T, F, F, E, T, T, F, E, F, F]), ([T, E, T, F, T, E, F, T, F, T, T, F, E, F, F], [T, E, T, F, T, E, F, T, F, T, T, F, F, E, F]), ([T, E, T, F, T, T, F, E, F, T, E, F, T, F, F], [T, E, T, F, T, T, F, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4418 (And.intro z_4431 (And.intro z_4433 trivial)))

theorem z_4435 : le (tf [E, T, T, F, T, T, F, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4436 : le (tf [E, T, T, F, T, T, F, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, F, E, F, T, E, F] [([E, T, T, F, T, T, F, T, F, F, E, F, E, T, F], [E, T, T, F, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4435 trivial)

theorem z_4437 : le (tf [E, T, T, F, T, T, F, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, F, E, T, E, F, F] [([E, T, T, F, T, T, F, T, F, F, E, E, T, F, F], [E, T, T, F, T, T, F, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4436 trivial)

theorem z_4438 : le (tf [E, T, T, F, T, T, F, F, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4439 : le (tf [E, T, T, F, T, T, F, F, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, E, T, F, E, T, F] [([E, T, T, F, T, T, F, F, F, E, E, F, T, T, F], [E, T, T, F, T, T, F, F, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4438 trivial)

theorem z_4440 : le (tf [E, T, T, F, T, T, F, F, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, T, E, E, F, T, F] [([E, T, T, F, T, T, F, F, F, E, T, E, F, T, F], [E, T, T, F, T, T, F, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4439 trivial)

theorem z_4441 : le (tf [E, T, T, F, T, T, F, F, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, F, T, F, E, F] [([E, T, T, F, T, T, F, F, E, T, F, E, F, T, F], [E, T, T, F, T, T, F, F, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4440 trivial)

theorem z_4442 : le (tf [T, F, T, E, T, T, F, F, E, E, F, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, F, E, E, F, T, F, T, F] [([T, F, E, T, T, T, F, F, E, E, F, T, F, T, F], [T, F, E, T, T, T, F, F, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1342 trivial)

theorem z_4443 : le (tf [T, F, T, E, T, T, F, E, F, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, E, F, T, F, E, F, T, F] [([T, F, E, T, T, T, F, E, F, T, F, E, F, T, F], [T, F, E, T, T, T, F, F, E, T, F, E, F, T, F]), ([T, F, T, E, T, E, F, T, F, T, F, E, F, T, F], [T, F, T, E, T, F, E, T, F, T, F, E, F, T, F]), ([T, F, T, E, T, T, F, E, F, E, F, T, F, T, F], [T, F, T, E, T, T, F, F, E, E, F, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1343 (And.intro z_2241 (And.intro z_4442 trivial)))

theorem z_4444 : le (tf [T, E, T, F, T, T, F, E, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, E, F, T, F, T, F, E, F] [([E, T, T, F, T, T, F, E, F, T, F, T, F, E, F], [E, T, T, F, T, T, F, F, E, T, F, T, F, E, F]), ([T, E, T, F, T, E, F, T, F, T, F, T, F, E, F], [T, E, T, F, T, F, E, T, F, T, F, T, F, E, F]), ([T, E, T, F, T, T, F, E, F, T, F, E, F, T, F], [T, F, T, E, T, T, F, E, F, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4441 (And.intro z_2242 (And.intro z_4443 trivial)))

theorem z_4445 : le (tf [T, E, T, F, T, T, F, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, F, F, E, E, T, F, F] [([E, T, T, F, T, T, F, T, F, F, E, E, T, F, F], [E, T, T, F, T, T, F, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4436 trivial)

theorem z_4446 : le (tf [T, E, T, F, T, T, F, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, F, E, F, T, E, F, F] [([E, T, T, F, T, T, F, T, F, E, F, T, E, F, F], [E, T, T, F, T, T, F, T, F, F, E, T, E, F, F]), ([T, E, T, F, T, T, F, E, F, T, F, T, E, F, F], [T, E, T, F, T, T, F, E, F, T, F, T, F, E, F]), ([T, E, T, F, T, T, F, T, F, E, F, E, T, F, F], [T, E, T, F, T, T, F, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4437 (And.intro z_4444 (And.intro z_4445 trivial)))

theorem z_4447 : le (tf [T, E, T, F, T, T, F, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, F, E, T, E, F, F, F] [([E, T, T, F, T, T, F, T, F, E, T, E, F, F, F], [E, T, T, F, T, T, F, T, F, E, T, F, E, F, F]), ([T, E, T, F, T, T, F, E, F, T, T, E, F, F, F], [T, E, T, F, T, T, F, E, F, T, T, F, E, F, F]), ([T, E, T, F, T, T, F, T, F, E, E, T, F, F, F], [T, E, T, F, T, T, F, T, F, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4420 (And.intro z_4434 (And.intro z_4446 trivial)))

theorem z_4448 : le (tf [E, T, T, F, T, T, F, F, E, T, T, F, F, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, T, F, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4449 : le (tf [E, T, T, F, T, T, F, F, T, E, T, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, T, E, T, F, F, E, F] [([E, T, T, F, T, T, F, F, E, T, T, F, F, E, F], [E, T, T, F, T, T, F, F, E, T, T, F, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4448 trivial)

theorem z_4450 : le (tf [T, E, T, F, T, T, F, E, T, F, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, E, T, F, T, F, F, E, F] [([E, T, T, F, T, T, F, E, T, F, T, F, F, E, F], [E, T, T, F, T, T, F, F, T, E, T, F, F, E, F]), ([T, E, T, F, T, E, F, T, T, F, T, F, F, E, F], [T, E, T, F, T, F, E, T, T, F, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4449 (And.intro z_2072 trivial))

theorem z_4451 : le (tf [T, T, E, F, T, T, F, E, T, F, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, T, F, E, T, F, T, F, E, F, F] [([T, E, T, F, T, T, F, E, T, F, T, F, E, F, F], [T, E, T, F, T, T, F, E, T, F, T, F, F, E, F]), ([T, T, E, F, T, E, F, T, T, F, T, F, E, F, F], [T, T, E, F, T, F, E, T, T, F, T, F, E, F, F]), ([T, T, E, F, T, T, F, E, T, F, E, F, T, F, F], [T, T, F, E, T, T, F, E, T, F, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4450 (And.intro z_2079 (And.intro z_1581 trivial)))

theorem z_4452 : le (tf [T, T, E, F, T, T, F, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, T, F, T, F, E, E, T, F, F, F] [([T, E, T, F, T, T, F, T, F, E, E, T, F, F, F], [T, E, T, F, T, T, F, T, F, E, F, T, E, F, F]), ([T, T, E, F, T, T, F, E, F, T, E, T, F, F, F], [T, T, F, E, T, T, F, E, F, T, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4446 (And.intro z_2177 trivial))

theorem z_4453 : le (tf [T, T, E, F, T, T, F, T, E, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, T, F, T, E, F, T, E, F, F, F] [([T, E, T, F, T, T, F, T, E, F, T, E, F, F, F], [T, E, T, F, T, T, F, T, F, E, T, E, F, F, F]), ([T, T, E, F, T, T, F, E, T, F, T, E, F, F, F], [T, T, E, F, T, T, F, E, T, F, T, F, E, F, F]), ([T, T, E, F, T, T, F, T, E, F, E, T, F, F, F], [T, T, E, F, T, T, F, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4447 (And.intro z_4451 (And.intro z_4452 trivial)))

theorem z_4454 : le (tf [T, T, T, F, F, T, E, F, E, E, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, E, F, E, E, F, T, T, F, F] [([T, T, T, F, F, E, T, F, E, E, F, T, T, F, F], [T, T, T, F, F, E, T, F, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1087 trivial)

theorem z_4455 : le (tf [T, T, T, F, F, T, E, E, F, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, T, E, E, F, T, F, E, T, F, F] [([T, T, T, F, F, E, T, E, F, T, F, E, T, F, F], [T, T, T, F, F, E, T, F, E, T, F, E, T, F, F]), ([T, T, T, F, F, T, E, E, F, E, F, T, T, F, F], [T, T, T, F, F, T, E, F, E, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1088 (And.intro z_4454 trivial))

theorem z_4456 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4457 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, T, F, E] [([T, T, T, F, F, E, T, T, F, F, F, E, E, F, T], [T, T, T, F, F, E, T, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4456 trivial)

theorem z_4458 : le (tf [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, T, E, E, F] [([T, T, T, F, F, E, T, T, F, F, F, E, T, E, F], [T, T, T, F, F, E, T, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4457 trivial)

theorem z_4459 : le (tf [T, T, T, F, F, E, T, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4460 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, F, T, E] [([T, T, T, F, F, E, T, T, F, F, F, E, F, E, T], [T, T, T, F, F, E, T, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4459 trivial)

theorem z_4461 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, T, E, F] [([T, T, T, F, F, E, T, T, F, F, F, E, E, T, F], [T, T, T, F, F, E, T, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4460 trivial)

theorem z_4462 : le (tf [T, T, T, F, F, E, T, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4463 : le (tf [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F] [([T, T, T, F, F, E, E, T, F, T, F, E, T, F, F], [T, T, T, F, F, E, F, T, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1080 trivial)

theorem z_4464 : le (tf [T, T, T, F, F, E, T, E, F, T, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, E, F, T, E, T, F, F, F] [([T, T, T, F, F, E, E, T, F, T, E, T, F, F, F], [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F]), ([T, T, T, F, F, E, T, E, F, E, T, T, F, F, F], [T, T, T, F, F, E, T, F, E, E, T, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4463 (And.intro z_1091 trivial))

theorem z_4465 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4466 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, T, F, E] [([F, E, T, T, T, T, F, T, F, F, F, E, E, F, T], [F, E, T, T, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4465 trivial)

theorem z_4467 : le (tf [F, E, T, T, T, T, F, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, T, E, E, F] [([F, E, T, T, T, T, F, T, F, F, F, E, T, E, F], [F, E, T, T, T, T, F, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4466 trivial)

theorem z_4468 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, F, E, T] [([E, F, T, T, T, T, F, T, F, F, F, E, F, E, T], [F, E, T, T, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4465 trivial)

theorem z_4469 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E] [([E, F, T, T, T, T, F, T, F, F, F, E, T, F, E], [F, E, T, T, T, T, F, T, F, F, F, E, T, F, E]), ([T, F, E, T, T, T, F, T, F, F, F, E, E, F, T], [T, F, E, T, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4466 (And.intro z_4468 trivial))

theorem z_4470 : le (tf [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F] [([E, F, T, T, T, T, F, T, F, F, F, T, E, E, F], [F, E, T, T, T, T, F, T, F, F, F, T, E, E, F]), ([T, F, E, T, T, T, F, T, F, F, F, E, T, E, F], [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4467 (And.intro z_4469 trivial))

theorem z_4471 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, F, E, T] [([T, E, F, T, T, T, F, T, F, F, F, E, F, E, T], [T, F, E, T, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4468 trivial)

theorem z_4472 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E] [([T, E, F, T, T, T, F, T, F, F, F, E, T, F, E], [T, F, E, T, T, T, F, T, F, F, F, E, T, F, E]), ([T, T, F, E, T, T, F, T, F, F, F, E, E, F, T], [T, T, F, E, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4469 (And.intro z_4471 trivial))

theorem z_4473 : le (tf [T, T, F, E, T, T, F, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, T, E, E, F] [([T, E, F, T, T, T, F, T, F, F, F, T, E, E, F], [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F]), ([T, T, F, E, T, T, F, T, F, F, F, E, T, E, F], [T, T, F, E, T, T, F, T, F, F, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4470 (And.intro z_4472 trivial))

theorem z_4474 : le (tf [F, E, T, T, T, T, F, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4475 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, F, T, E] [([F, E, T, T, T, T, F, T, F, F, F, E, F, E, T], [F, E, T, T, T, T, F, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4474 trivial)

theorem z_4476 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, T, E, F] [([F, E, T, T, T, T, F, T, F, F, F, E, E, T, F], [F, E, T, T, T, T, F, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4475 trivial)

theorem z_4477 : le (tf [E, F, T, T, T, T, F, T, F, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, T, F, T, F, F, F, T, E, E, F] [([E, F, T, T, T, T, F, T, F, F, F, E, T, E, F], [F, E, T, T, T, T, F, T, F, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4476 trivial)

theorem z_4478 : le (tf [T, F, E, T, T, T, F, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, F, E, E, T] [([E, F, T, T, T, T, F, T, F, F, F, F, E, E, T], [F, E, T, T, T, T, F, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4474 trivial)

theorem z_4479 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, F, T, E] [([E, F, T, T, T, T, F, T, F, F, F, E, F, T, E], [F, E, T, T, T, T, F, T, F, F, F, E, F, T, E]), ([T, F, E, T, T, T, F, T, F, F, F, E, F, E, T], [T, F, E, T, T, T, F, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4475 (And.intro z_4478 trivial))

theorem z_4480 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, T, E, F] [([E, F, T, T, T, T, F, T, F, F, F, E, T, E, F], [F, E, T, T, T, T, F, T, F, F, F, E, T, E, F]), ([T, F, E, T, T, T, F, T, F, F, F, E, E, T, F], [T, F, E, T, T, T, F, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4476 (And.intro z_4479 trivial))

theorem z_4481 : le (tf [T, T, F, E, T, T, F, T, F, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, F, E, E, T] [([T, E, F, T, T, T, F, T, F, F, F, F, E, E, T], [T, F, E, T, T, T, F, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4478 trivial)

theorem z_4482 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, F, T, E] [([T, E, F, T, T, T, F, T, F, F, F, E, F, T, E], [T, F, E, T, T, T, F, T, F, F, F, E, F, T, E]), ([T, T, F, E, T, T, F, T, F, F, F, E, F, E, T], [T, T, F, E, T, T, F, T, F, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4479 (And.intro z_4481 trivial))

theorem z_4483 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, T, E, F] [([T, E, F, T, T, T, F, T, F, F, F, E, T, E, F], [T, F, E, T, T, T, F, T, F, F, F, E, T, E, F]), ([T, T, F, E, T, T, F, T, F, F, F, E, E, T, F], [T, T, F, E, T, T, F, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4480 (And.intro z_4482 trivial))

theorem z_4484 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4485 : le (tf [F, T, E, T, T, T, F, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, E, F, E, T, F] [([F, E, T, T, T, T, F, T, F, F, E, F, E, T, F], [F, E, T, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4484 trivial)

theorem z_4486 : le (tf [F, T, E, T, T, T, F, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, E, T, F, E, F] [([F, E, T, T, T, T, F, T, F, F, E, T, F, E, F], [F, E, T, T, T, T, F, T, F, F, F, T, E, E, F]), ([F, T, E, T, T, T, F, T, F, F, E, E, F, T, F], [F, T, E, T, T, T, F, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4467 (And.intro z_4485 trivial))

theorem z_4487 : le (tf [F, E, T, T, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, E, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4488 : le (tf [T, F, E, T, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, E, E, F, T, F] [([E, F, T, T, T, T, F, T, F, F, E, E, F, T, F], [F, E, T, T, T, T, F, T, F, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4487 trivial)

theorem z_4489 : le (tf [T, E, F, T, T, T, F, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, F, E, T, F, E, F] [([E, T, F, T, T, T, F, T, F, F, E, T, F, E, F], [F, T, E, T, T, T, F, T, F, F, E, T, F, E, F]), ([T, E, F, T, T, T, F, T, F, F, E, E, F, T, F], [T, F, E, T, T, T, F, T, F, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4486 (And.intro z_4488 trivial))

theorem z_4490 : le (tf [T, T, F, E, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, E, E, F, T, F] [([T, E, F, T, T, T, F, T, F, F, E, E, F, T, F], [T, F, E, T, T, T, F, T, F, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4488 trivial)

theorem z_4491 : le (tf [F, T, E, T, T, T, F, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, F, E, E, T, F] [([F, E, T, T, T, T, F, T, F, F, F, E, E, T, F], [F, E, T, T, T, T, F, T, F, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4475 trivial)

theorem z_4492 : le (tf [F, T, E, T, T, T, F, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, E, F, T, E, F] [([F, E, T, T, T, T, F, T, F, F, E, F, T, E, F], [F, E, T, T, T, T, F, T, F, F, F, E, T, E, F]), ([F, T, E, T, T, T, F, T, F, F, E, F, E, T, F], [F, T, E, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4476 (And.intro z_4491 trivial))

theorem z_4493 : le (tf [F, T, E, T, T, T, F, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, E, T, E, F, F] [([F, E, T, T, T, T, F, T, F, F, E, T, E, F, F], [F, E, T, T, T, T, F, T, F, F, E, T, F, E, F]), ([F, T, E, T, T, T, F, T, F, F, E, E, T, F, F], [F, T, E, T, T, T, F, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_211 (And.intro z_4492 trivial))

theorem z_4494 : le (tf [T, E, F, T, T, T, F, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, F, E, T, E, F, F] [([E, T, F, T, T, T, F, T, F, F, E, T, E, F, F], [F, T, E, T, T, T, F, T, F, F, E, T, E, F, F]), ([T, E, F, T, T, T, F, T, F, F, E, E, T, F, F], [T, F, E, T, T, T, F, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4493 (And.intro z_1345 trivial))

theorem z_4495 : le (tf [F, E, T, T, T, T, F, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, E, F, T, E, F] [([F, E, T, T, T, T, F, T, F, F, E, F, E, T, F], [F, E, T, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4484 trivial)

theorem z_4496 : le (tf [F, T, E, T, T, T, F, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, E, E, T, F, F] [([F, E, T, T, T, T, F, T, F, F, E, E, T, F, F], [F, E, T, T, T, T, F, T, F, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4495 trivial)

theorem z_4497 : le (tf [E, T, F, T, T, T, F, T, F, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, F, F, E, T, E, F, F] [([E, T, F, T, T, T, F, T, F, F, E, E, T, F, F], [F, T, E, T, T, T, F, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4496 trivial)

theorem z_4498 : le (tf [T, E, F, T, T, T, F, F, E, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, F, E, T, F, T, E, F, F] [([E, T, F, T, T, T, F, F, E, T, F, T, E, F, F], [E, T, F, T, T, T, F, F, F, T, E, T, E, F, F]), ([T, E, F, T, T, T, F, F, E, T, F, E, T, F, F], [T, F, E, T, T, T, F, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2319 (And.intro z_679 trivial))

theorem z_4499 : le (tf [T, E, F, T, T, T, F, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, E, F, T, E, F, F] [([E, T, F, T, T, T, F, T, F, E, F, T, E, F, F], [E, T, F, T, T, T, F, T, F, F, E, T, E, F, F]), ([T, E, F, T, T, T, F, E, F, T, F, T, E, F, F], [T, E, F, T, T, T, F, F, E, T, F, T, E, F, F]), ([T, E, F, T, T, T, F, T, F, E, F, E, T, F, F], [T, F, E, T, T, T, F, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4497 (And.intro z_4498 (And.intro z_1165 trivial)))

theorem z_4500 : le (tf [E, T, F, T, T, T, F, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, F, F, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4501 : le (tf [E, T, F, T, T, T, F, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, F, E, F, T, E, F, F] [([E, T, F, T, T, T, F, E, F, T, F, T, E, F, F], [E, T, F, T, T, T, F, E, F, T, F, T, F, E, F]), ([E, T, F, T, T, T, F, T, F, E, F, E, T, F, F], [E, T, F, T, T, T, F, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2102 (And.intro z_4500 trivial))

theorem z_4502 : le (tf [T, E, F, T, T, T, F, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, E, E, T, F, F, F] [([E, T, F, T, T, T, F, T, F, E, E, T, F, F, F], [E, T, F, T, T, T, F, T, F, E, F, T, E, F, F]), ([T, E, F, T, T, T, F, E, F, T, E, T, F, F, F], [T, E, F, T, T, T, F, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4501 (And.intro z_2114 trivial))

theorem z_4503 : le (tf [E, T, F, T, T, T, F, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, F, E, F, E, T, F, F] [([E, T, F, T, T, T, F, E, F, T, F, E, T, F, F], [E, T, F, T, T, T, F, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2305 trivial)

theorem z_4504 : le (tf [E, T, F, T, T, T, F, T, E, F, F, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, E, F, F, T, E, F, F] [([E, T, F, T, T, T, F, E, T, F, F, T, E, F, F], [E, T, F, T, T, T, F, F, T, E, F, T, E, F, F]), ([E, T, F, T, T, T, F, T, E, F, F, E, T, F, F], [E, T, F, T, T, T, F, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2322 (And.intro z_4503 trivial))

theorem z_4505 : le (tf [T, E, F, T, T, T, F, T, E, F, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, E, F, E, T, F, F, F] [([E, T, F, T, T, T, F, T, E, F, E, T, F, F, F], [E, T, F, T, T, T, F, T, E, F, F, T, E, F, F]), ([T, E, F, T, T, T, F, E, T, F, E, T, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4504 (And.intro z_1201 trivial))

theorem z_4506 : le (tf [E, T, T, F, T, T, F, F, E, T, F, T, F, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, F, T, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4507 : le (tf [E, T, T, F, T, T, F, F, F, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, F, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4508 : le (tf [E, T, T, F, T, T, F, F, F, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, E, F, T, E, T, F] [([E, T, T, F, T, T, F, F, F, E, F, E, T, T, F], [E, T, T, F, T, T, F, F, F, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4507 trivial)

theorem z_4509 : le (tf [E, T, T, F, T, T, F, F, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, F, E, T, E, F, T, F] [([E, T, T, F, T, T, F, F, F, E, E, T, F, T, F], [E, T, T, F, T, T, F, F, F, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4508 trivial)

theorem z_4510 : le (tf [E, T, T, F, T, T, F, F, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, T, F, E, E, F, T, F] [([E, T, T, F, T, T, F, F, E, F, T, E, F, T, F], [E, T, T, F, T, T, F, F, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4509 trivial)

theorem z_4511 : le (tf [E, T, T, F, T, T, F, F, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, T, E, F, T, F, E, F] [([E, T, T, F, T, T, F, F, E, T, F, T, F, E, F], [E, T, T, F, T, T, F, F, E, T, F, T, F, F, E]), ([E, T, T, F, T, T, F, F, T, E, F, E, F, T, F], [E, T, T, F, T, T, F, F, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4506 (And.intro z_4510 trivial))

theorem z_4512 : le (tf [E, T, T, F, T, T, F, F, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, F, E, T, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4513 : le (tf [E, T, T, F, T, T, F, F, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, F, E, T, F, E, F, T, F] [([E, T, T, F, T, T, F, F, E, E, F, T, F, T, F], [E, T, T, F, T, T, F, F, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4512 trivial)

theorem z_4514 : le (tf [E, T, T, F, T, T, F, T, F, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, E, F, E, F, T, F] [([E, T, T, F, T, T, F, E, F, T, F, E, F, T, F], [E, T, T, F, T, T, F, F, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4513 trivial)

theorem z_4515 : le (tf [E, T, T, F, T, T, F, T, E, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, E, F, F, T, F, E, F] [([E, T, T, F, T, T, F, E, T, F, F, T, F, E, F], [E, T, T, F, T, T, F, F, T, E, F, T, F, E, F]), ([E, T, T, F, T, T, F, T, E, F, F, E, F, T, F], [E, T, T, F, T, T, F, T, F, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4511 (And.intro z_4514 trivial))

theorem z_4516 : le (tf [E, T, T, F, F, E, T, T, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, T, T, F, F, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4517 : le (tf [E, T, T, F, T, F, E, T, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, T, T, F, F, E, F, T, F] [([E, T, T, F, E, F, T, T, T, F, F, E, F, T, F], [E, T, T, F, F, E, T, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4516 trivial)

theorem z_4518 : le (tf [E, T, T, F, T, T, F, E, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, E, T, F, F, E, F, T, F] [([E, T, T, F, T, E, F, T, T, F, F, E, F, T, F], [E, T, T, F, T, F, E, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4517 trivial)

theorem z_4519 : le (tf [E, T, T, F, T, T, T, F, E, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, T, F, E, F, F, E, F, T, F] [([E, T, T, F, T, T, E, F, T, F, F, E, F, T, F], [E, T, T, F, T, T, F, E, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4518 trivial)

theorem z_4520 : le (tf [E, T, T, F, T, T, T, E, F, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, T, E, F, F, F, T, F, E, F] [([E, T, T, F, T, T, E, T, F, F, F, T, F, E, F], [E, T, T, F, T, T, F, T, E, F, F, T, F, E, F]), ([E, T, T, F, T, T, T, E, F, F, F, E, F, T, F], [E, T, T, F, T, T, T, F, E, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4515 (And.intro z_4519 trivial))

theorem z_4521 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, E, T, F] [([E, F, T, T, T, T, F, T, F, F, F, E, E, T, F], [F, E, T, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4484 trivial)

theorem z_4522 : le (tf [T, F, T, E, T, T, F, T, F, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, T, F, F, E, F, E, T, F] [([T, F, E, T, T, T, F, T, F, F, E, F, E, T, F], [T, F, E, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4521 trivial)

theorem z_4523 : le (tf [T, F, T, E, T, T, F, T, F, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, T, F, F, E, T, F, E, F] [([T, F, E, T, T, T, F, T, F, F, E, T, F, E, F], [T, F, E, T, T, T, F, T, F, F, F, T, E, E, F]), ([T, F, T, E, T, T, F, T, F, F, E, E, F, T, F], [T, F, T, E, T, T, F, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4470 (And.intro z_4522 trivial))

theorem z_4524 : le (tf [T, F, T, E, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, T, F, F, E, E, F, T, F] [([T, F, E, T, T, T, F, T, F, F, E, E, F, T, F], [T, F, E, T, T, T, F, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_214 trivial)

theorem z_4525 : le (tf [T, E, T, F, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, F, F, E, E, F, T, F] [([E, T, T, F, T, T, F, T, F, F, E, E, F, T, F], [E, T, T, F, T, T, F, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3729 trivial)

theorem z_4526 : le (tf [E, T, T, F, T, T, F, T, F, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, F, E, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4527 : le (tf [E, T, T, F, T, T, F, T, F, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, T, F, T, F, E, F, T, F, E, F] [([E, T, T, F, T, T, F, E, F, T, F, T, F, E, F], [E, T, T, F, T, T, F, F, E, T, F, T, F, E, F]), ([E, T, T, F, T, T, F, T, F, E, F, E, F, T, F], [E, T, T, F, T, T, F, T, F, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4441 (And.intro z_4526 trivial))

theorem z_4528 : le (tf [T, E, T, F, T, T, F, T, F, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, F, E, F, E, F, T, F] [([E, T, T, F, T, T, F, T, F, E, F, E, F, T, F], [E, T, T, F, T, T, F, T, F, F, E, E, F, T, F]), ([T, E, T, F, T, T, F, E, F, T, F, E, F, T, F], [T, F, T, E, T, T, F, E, F, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4526 (And.intro z_4443 trivial))

theorem z_4529 : le (tf [E, T, T, F, F, E, T, T, T, F, F, T, F, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, T, T, F, F, T, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4530 : le (tf [E, T, T, F, T, F, E, T, T, F, F, T, F, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, T, T, F, F, T, F, F, E] [([E, T, T, F, E, F, T, T, T, F, F, T, F, F, E], [E, T, T, F, F, E, T, T, T, F, F, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4529 trivial)

theorem z_4531 : le (tf [F, E, T, T, F, E, T, T, T, F, F, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, T, T, F, F, F, E, T, F] [([F, E, T, E, F, T, T, T, T, F, F, F, E, T, F], [F, E, T, F, E, T, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_725 trivial)

theorem z_4532 : le (tf [T, F, E, F, E, T, T, T, T, F, F, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, T, T, F, F, F, E, T, F] [([E, F, T, F, E, T, T, T, T, F, F, F, E, T, F], [F, E, T, F, E, T, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_725 trivial)

theorem z_4533 : le (tf [T, F, E, T, F, E, T, T, T, F, F, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, T, T, F, F, F, E, T, F] [([E, F, T, T, F, E, T, T, T, F, F, F, E, T, F], [F, E, T, T, F, E, T, T, T, F, F, F, E, T, F]), ([T, F, E, E, F, T, T, T, T, F, F, F, E, T, F], [T, F, E, F, E, T, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4531 (And.intro z_4532 trivial))

theorem z_4534 : le (tf [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F] [([E, F, T, T, F, E, T, T, T, F, F, T, F, E, F], [E, F, T, T, F, E, T, T, T, F, F, T, F, F, E]), ([T, F, E, E, F, T, T, T, T, F, F, T, F, E, F], [T, F, E, E, F, T, T, T, T, F, F, T, F, F, E]), ([T, F, E, T, F, E, T, T, T, F, F, E, F, T, F], [T, F, E, T, F, E, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_501 (And.intro z_502 (And.intro z_4533 trivial)))

theorem z_4535 : le (tf [T, F, T, E, F, E, T, T, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, T, T, T, F, F, E, F, T, F] [([T, F, E, T, F, E, T, T, T, F, F, E, F, T, F], [T, F, E, T, F, E, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4533 trivial)

theorem z_4536 : le (tf [T, F, T, E, E, F, T, T, T, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, T, T, T, F, F, T, F, E, F] [([T, F, E, T, E, F, T, T, T, F, F, T, F, E, F], [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F]), ([T, F, T, E, E, F, T, T, T, F, F, E, F, T, F], [T, F, T, E, F, E, T, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4534 (And.intro z_4535 trivial))

theorem z_4537 : le (tf [F, E, T, T, T, F, E, T, T, F, F, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, E, T, T, F, F, F, E, T, F] [([F, E, T, T, E, F, T, T, T, F, F, F, E, T, F], [F, E, T, T, F, E, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4531 trivial)

theorem z_4538 : le (tf [T, F, E, T, T, F, E, T, T, F, F, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, T, T, F, F, F, E, T, F] [([E, F, T, T, T, F, E, T, T, F, F, F, E, T, F], [F, E, T, T, T, F, E, T, T, F, F, F, E, T, F]), ([T, F, E, T, E, F, T, T, T, F, F, F, E, T, F], [T, F, E, T, F, E, T, T, T, F, F, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4537 (And.intro z_4533 trivial))

theorem z_4539 : le (tf [T, F, T, E, T, F, E, T, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, E, T, T, F, F, E, F, T, F] [([T, F, E, T, T, F, E, T, T, F, F, E, F, T, F], [T, F, E, T, T, F, E, T, T, F, F, F, E, T, F]), ([T, F, T, E, E, F, T, T, T, F, F, E, F, T, F], [T, F, T, E, F, E, T, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4538 (And.intro z_4535 trivial))

theorem z_4540 : le (tf [T, E, T, F, T, F, E, T, T, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, T, T, F, F, T, F, E, F] [([E, T, T, F, T, F, E, T, T, F, F, T, F, E, F], [E, T, T, F, T, F, E, T, T, F, F, T, F, F, E]), ([T, E, T, F, E, F, T, T, T, F, F, T, F, E, F], [T, F, T, E, E, F, T, T, T, F, F, T, F, E, F]), ([T, E, T, F, T, F, E, T, T, F, F, E, F, T, F], [T, F, T, E, T, F, E, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4530 (And.intro z_4536 (And.intro z_4539 trivial)))

theorem z_4541 : le (tf [F, E, T, T, T, T, F, F, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, F, T, E, F, E, F, T, F] [([F, E, T, T, T, T, F, F, E, T, F, E, F, T, F], [F, E, T, T, T, T, F, F, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_643 trivial)

theorem z_4542 : le (tf [T, F, E, T, T, T, F, F, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, F, T, E, F, E, F, T, F] [([E, F, T, T, T, T, F, F, T, E, F, E, F, T, F], [F, E, T, T, T, T, F, F, T, E, F, E, F, T, F]), ([T, F, E, T, T, T, F, F, E, T, F, E, F, T, F], [T, F, E, T, T, T, F, F, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4541 (And.intro z_646 trivial))

theorem z_4543 : le (tf [T, F, T, E, T, T, F, E, T, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, T, F, E, T, F, F, E, F, T, F] [([T, F, E, T, T, T, F, E, T, F, F, E, F, T, F], [T, F, E, T, T, T, F, F, T, E, F, E, F, T, F]), ([T, F, T, E, T, E, F, T, T, F, F, E, F, T, F], [T, F, T, E, T, F, E, T, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4542 (And.intro z_4539 trivial))

theorem z_4544 : le (tf [T, E, T, F, T, T, F, E, T, F, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, E, T, F, F, T, F, E, F] [([E, T, T, F, T, T, F, E, T, F, F, T, F, E, F], [E, T, T, F, T, T, F, F, T, E, F, T, F, E, F]), ([T, E, T, F, T, E, F, T, T, F, F, T, F, E, F], [T, E, T, F, T, F, E, T, T, F, F, T, F, E, F]), ([T, E, T, F, T, T, F, E, T, F, F, E, F, T, F], [T, F, T, E, T, T, F, E, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4511 (And.intro z_4540 (And.intro z_4543 trivial)))

theorem z_4545 : le (tf [T, E, T, F, T, T, F, T, E, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, F, T, E, F, F, E, F, T, F] [([E, T, T, F, T, T, F, T, E, F, F, E, F, T, F], [E, T, T, F, T, T, F, T, F, E, F, E, F, T, F]), ([T, E, T, F, T, T, F, E, T, F, F, E, F, T, F], [T, F, T, E, T, T, F, E, T, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4514 (And.intro z_4543 trivial))

theorem z_4546 : le (tf [T, E, T, F, T, T, T, E, F, F, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, T, T, E, F, F, F, E, F, T, F] [([E, T, T, F, T, T, T, E, F, F, F, E, F, T, F], [E, T, T, F, T, T, T, F, E, F, F, E, F, T, F]), ([T, E, T, F, T, T, E, T, F, F, F, E, F, T, F], [T, E, T, F, T, T, F, T, E, F, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4519 (And.intro z_4545 trivial))

theorem z_4547 : le (tf [F, T, E, T, T, T, F, F, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, F, F, E, E, T, F, T, F] [([F, E, T, T, T, T, F, F, F, E, E, T, F, T, F], [F, E, T, T, T, T, F, F, F, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_586 trivial)

theorem z_4548 : le (tf [F, T, E, T, T, T, F, F, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, F, E, F, T, E, F, T, F] [([F, E, T, T, T, T, F, F, E, F, T, E, F, T, F], [F, E, T, T, T, T, F, F, F, E, T, E, F, T, F]), ([F, T, E, T, T, T, F, F, E, F, E, T, F, T, F], [F, T, E, T, T, T, F, F, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_587 (And.intro z_4547 trivial))

theorem z_4549 : le (tf [E, T, F, T, T, T, F, F, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, E, F, T, T, F, E, F] [([E, T, F, T, T, T, F, F, E, F, T, E, F, T, F], [F, T, E, T, T, T, F, F, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4548 trivial)

theorem z_4550 : le (tf [F, T, E, T, T, T, F, F, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, F, F, E, E, F, T, F, T] [([F, E, T, T, T, T, F, F, F, E, E, F, T, F, T], [F, E, T, T, T, T, F, F, F, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_608 trivial)

theorem z_4551 : le (tf [F, T, E, T, T, T, F, F, E, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, F, E, F, T, F, E, F, T] [([F, E, T, T, T, T, F, F, E, F, T, F, E, F, T], [F, E, T, T, T, T, F, F, F, E, T, F, E, F, T]), ([F, T, E, T, T, T, F, F, E, F, E, F, T, F, T], [F, T, E, T, T, T, F, F, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_609 (And.intro z_4550 trivial))

theorem z_4552 : le (tf [E, T, F, T, T, T, F, F, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, E, F, T, F, T, F, E] [([E, T, F, T, T, T, F, F, E, F, T, F, E, F, T], [F, T, E, T, T, T, F, F, E, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4551 trivial)

theorem z_4553 : le (tf [E, T, F, T, T, T, F, F, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, T, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4554 : le (tf [E, T, F, T, T, T, F, F, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, T, F, E, F, T, E, F] [([E, T, F, T, T, T, F, F, E, F, T, F, T, E, F], [E, T, F, T, T, T, F, F, E, F, T, F, T, F, E]), ([E, T, F, T, T, T, F, F, T, F, E, F, E, T, F], [E, T, F, T, T, T, F, F, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4552 (And.intro z_4553 trivial))

theorem z_4555 : le (tf [E, T, F, T, T, T, F, F, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, T, F, E, T, E, F, F] [([E, T, F, T, T, T, F, F, E, F, T, T, E, F, F], [E, T, F, T, T, T, F, F, E, F, T, T, F, E, F]), ([E, T, F, T, T, T, F, F, T, F, E, E, T, F, F], [E, T, F, T, T, T, F, F, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4549 (And.intro z_4554 trivial))

theorem z_4556 : le (tf [E, T, F, T, T, T, F, F, E, T, F, T, F, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, F, E, T, F, T, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4557 : le (tf [T, E, F, T, T, T, F, F, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, F, E, T, F, T, F, E, F] [([E, T, F, T, T, T, F, F, E, T, F, T, F, E, F], [E, T, F, T, T, T, F, F, E, T, F, T, F, F, E]), ([T, E, F, T, T, T, F, F, E, T, F, E, F, T, F], [T, F, E, T, T, T, F, F, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4556 (And.intro z_1343 trivial))

theorem z_4558 : le (tf [T, E, F, T, T, T, F, F, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, F, T, F, E, E, T, F, F] [([E, T, F, T, T, T, F, F, T, F, E, E, T, F, F], [E, T, F, T, T, T, F, F, T, F, E, F, T, E, F]), ([T, E, F, T, T, T, F, F, E, F, T, E, T, F, F], [T, F, E, T, T, T, F, F, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4554 (And.intro z_673 trivial))

theorem z_4559 : le (tf [T, E, F, T, T, T, F, F, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, F, T, E, F, T, E, F, F] [([E, T, F, T, T, T, F, F, T, E, F, T, E, F, F], [E, T, F, T, T, T, F, F, T, F, E, T, E, F, F]), ([T, E, F, T, T, T, F, F, E, T, F, T, E, F, F], [T, E, F, T, T, T, F, F, E, T, F, T, F, E, F]), ([T, E, F, T, T, T, F, F, T, E, F, E, T, F, F], [T, E, F, T, T, T, F, F, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4555 (And.intro z_4557 (And.intro z_4558 trivial)))

theorem z_4560 : le (tf [T, E, F, T, T, T, F, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, E, F, E, T, F, F] [([E, T, F, T, T, T, F, T, F, E, F, E, T, F, F], [E, T, F, T, T, T, F, T, F, F, E, E, T, F, F]), ([T, E, F, T, T, T, F, E, F, T, F, E, T, F, F], [T, F, E, T, T, T, F, E, F, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4500 (And.intro z_2113 trivial))

theorem z_4561 : le (tf [T, E, F, T, T, T, F, T, E, F, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, E, F, F, T, E, F, F] [([E, T, F, T, T, T, F, T, E, F, F, T, E, F, F], [E, T, F, T, T, T, F, T, F, E, F, T, E, F, F]), ([T, E, F, T, T, T, F, E, T, F, F, T, E, F, F], [T, E, F, T, T, T, F, F, T, E, F, T, E, F, F]), ([T, E, F, T, T, T, F, T, E, F, F, E, T, F, F], [T, E, F, T, T, T, F, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4501 (And.intro z_4559 (And.intro z_4560 trivial)))

theorem z_4562 : le (tf [F, E, T, T, T, T, F, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, T, F, F, F, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4563 : le (tf [E, F, T, T, T, T, F, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, T, F, T, F, F, F, E, T, F, E] [([E, F, T, T, T, T, F, T, F, F, F, E, E, F, T], [F, E, T, T, T, T, F, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4562 trivial)

theorem z_4564 : le (tf [T, F, E, T, T, T, F, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, T, F, F, F, E, E, F, T] [([E, F, T, T, T, T, F, T, F, F, F, E, E, F, T], [F, E, T, T, T, T, F, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4562 trivial)

theorem z_4565 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, E, F, T] [([T, E, F, T, T, T, F, T, F, F, F, E, E, F, T], [T, F, E, T, T, T, F, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4564 trivial)

theorem z_4566 : le (tf [F, T, E, T, T, T, F, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, T, T, T, F, T, F, F, F, E, E, F, T] [([F, E, T, T, T, T, F, T, F, F, F, E, E, F, T], [F, E, T, T, T, T, F, T, F, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4465 trivial)

theorem z_4567 : le (tf [E, T, F, T, T, T, F, T, F, F, F, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, T, F, F, F, E, T, F, E] [([E, T, F, T, T, T, F, T, F, F, F, E, E, F, T], [F, T, E, T, T, T, F, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4566 trivial)

theorem z_4568 : le (tf [T, E, F, T, T, T, F, T, F, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, F, F, E, T, E, F] [([E, T, F, T, T, T, F, T, F, F, F, E, T, E, F], [E, T, F, T, T, T, F, T, F, F, F, E, T, F, E]), ([T, E, F, T, T, T, F, T, F, F, F, E, E, T, F], [T, F, E, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4567 (And.intro z_4521 trivial))

theorem z_4569 : le (tf [T, T, F, E, T, T, F, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, T, F, F, F, E, E, T, F] [([T, E, F, T, T, T, F, T, F, F, F, E, E, T, F], [T, F, E, T, T, T, F, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4521 trivial)

theorem z_4570 : le (tf [T, E, F, T, T, T, F, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, F, E, F, T, E, F] [([E, T, F, T, T, T, F, T, F, F, E, F, T, E, F], [F, T, E, T, T, T, F, T, F, F, E, F, T, E, F]), ([T, E, F, T, T, T, F, T, F, F, E, F, E, T, F], [T, F, E, T, T, T, F, T, F, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4492 (And.intro z_214 trivial))

theorem z_4571 : le (tf [T, E, F, T, T, T, F, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, F, F, E, E, T, F, F] [([E, T, F, T, T, T, F, T, F, F, E, E, T, F, F], [F, T, E, T, T, T, F, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4496 trivial)

theorem z_4572 : le (tf [T, T, F, E, T, T, F, F, E, E, F, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, F, E, E, F, T, T, F, F] [([T, E, F, T, T, T, F, F, E, E, F, T, T, F, F], [T, F, E, T, T, T, F, F, E, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2112 trivial)

theorem z_4573 : le (tf [T, T, F, E, T, T, F, E, F, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, E, F, T, F, E, T, F, F] [([T, E, F, T, T, T, F, E, F, T, F, E, T, F, F], [T, F, E, T, T, T, F, E, F, T, F, E, T, F, F]), ([T, T, F, E, T, E, F, T, F, T, F, E, T, F, F], [T, T, F, E, T, F, E, T, F, T, F, E, T, F, F]), ([T, T, F, E, T, T, F, E, F, E, F, T, T, F, F], [T, T, F, E, T, T, F, F, E, E, F, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2113 (And.intro z_1368 (And.intro z_4572 trivial)))

theorem z_4574 : le (tf [T, T, E, F, T, F, E, T, T, F, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, T, T, F, F, T, E, F, F] [([T, E, T, F, T, F, E, T, T, F, F, T, E, F, F], [T, E, T, F, T, F, E, T, T, F, F, T, F, E, F]), ([T, T, E, F, E, F, T, T, T, F, F, T, E, F, F], [T, T, F, E, E, F, T, T, T, F, F, T, E, F, F]), ([T, T, E, F, T, F, E, T, T, F, F, E, T, F, F], [T, T, F, E, T, F, E, T, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4540 (And.intro z_733 (And.intro z_734 trivial)))

theorem z_4575 : le (tf [F, E, T, T, T, T, F, E, T, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, T, F, E, T, F, F, E, T, F, F] [([F, E, T, T, T, E, F, T, T, F, F, E, T, F, F], [F, E, T, T, T, F, E, T, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_562 trivial)

theorem z_4576 : le (tf [T, F, E, T, T, T, F, E, T, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, T, F, E, T, F, F, E, T, F, F] [([E, F, T, T, T, T, F, E, T, F, F, E, T, F, F], [F, E, T, T, T, T, F, E, T, F, F, E, T, F, F]), ([T, F, E, T, T, E, F, T, T, F, F, E, T, F, F], [T, F, E, T, T, F, E, T, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4575 (And.intro z_564 trivial))

theorem z_4577 : le (tf [T, T, F, E, T, T, F, E, T, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, T, F, E, T, F, F, E, T, F, F] [([T, E, F, T, T, T, F, E, T, F, F, E, T, F, F], [T, F, E, T, T, T, F, E, T, F, F, E, T, F, F]), ([T, T, F, E, T, E, F, T, T, F, F, E, T, F, F], [T, T, F, E, T, F, E, T, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4576 (And.intro z_734 trivial))

theorem z_4578 : le (tf [T, T, E, F, T, T, F, E, T, F, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, T, F, E, T, F, F, T, E, F, F] [([T, E, T, F, T, T, F, E, T, F, F, T, E, F, F], [T, E, T, F, T, T, F, E, T, F, F, T, F, E, F]), ([T, T, E, F, T, E, F, T, T, F, F, T, E, F, F], [T, T, E, F, T, F, E, T, T, F, F, T, E, F, F]), ([T, T, E, F, T, T, F, E, T, F, F, E, T, F, F], [T, T, F, E, T, T, F, E, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4544 (And.intro z_4574 (And.intro z_4577 trivial)))

theorem z_4579 : le (tf [T, E, F, T, T, T, F, T, E, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, F, T, E, F, F, E, T, F, F] [([E, T, F, T, T, T, F, T, E, F, F, E, T, F, F], [E, T, F, T, T, T, F, T, F, E, F, E, T, F, F]), ([T, E, F, T, T, T, F, E, T, F, F, E, T, F, F], [T, F, E, T, T, T, F, E, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4503 (And.intro z_4576 trivial))

theorem z_4580 : le (tf [E, T, F, T, T, T, F, E, T, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, F, E, T, F, F, E, T, F, F] [([E, T, F, T, T, E, F, T, T, F, F, E, T, F, F], [E, T, F, T, T, F, E, T, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2328 trivial)

theorem z_4581 : le (tf [E, T, F, T, T, T, T, F, E, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, T, T, F, E, F, F, E, T, F, F] [([E, T, F, T, T, T, E, F, T, F, F, E, T, F, F], [E, T, F, T, T, T, F, E, T, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4580 trivial)

theorem z_4582 : le (tf [T, E, F, T, T, T, T, E, F, F, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, T, T, E, F, F, F, E, T, F, F] [([E, T, F, T, T, T, T, E, F, F, F, E, T, F, F], [E, T, F, T, T, T, T, F, E, F, F, E, T, F, F]), ([T, E, F, T, T, T, E, T, F, F, F, E, T, F, F], [T, E, F, T, T, T, F, T, E, F, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4581 (And.intro z_4579 trivial))

theorem z_4583 : le (tf [T, T, T, T, F, F, F, T, F, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4584 : le (tf [T, T, T, T, F, F, F, T, F, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, F, E, T, E] [([T, T, T, T, F, F, F, T, F, F, E, F, E, E, T], [T, T, T, T, F, F, F, T, F, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4583 trivial)

theorem z_4585 : le (tf [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E] [([T, T, T, T, F, F, F, T, F, F, E, E, F, T, E], [T, T, T, T, F, F, F, T, F, F, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4584 trivial)

theorem z_4586 : le (tf [T, T, T, T, F, F, F, T, F, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, T, E, E, F, E] [([T, T, T, T, F, F, F, T, F, F, E, T, E, F, E], [T, T, T, T, F, F, F, T, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4585 trivial)

theorem z_4587 : le (tf [T, T, T, T, F, F, F, T, F, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4588 : le (tf [T, T, T, T, F, F, F, T, F, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, E, F, T, E] [([T, T, T, T, F, F, F, T, F, F, E, E, F, E, T], [T, T, T, T, F, F, F, T, F, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4587 trivial)

theorem z_4589 : le (tf [T, T, T, T, F, F, F, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4590 : le (tf [T, T, T, T, F, F, F, T, F, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, E, T, F, E] [([T, T, T, T, F, F, F, T, F, F, E, E, E, F, T], [T, T, T, T, F, F, F, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4589 trivial)

theorem z_4591 : le (tf [T, T, T, T, F, F, F, T, F, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, F, E, T, E, E, F] [([T, T, T, T, F, F, F, T, F, F, E, E, T, E, F], [T, T, T, T, F, F, F, T, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4590 trivial)

theorem z_4592 : le (tf [T, T, T, T, F, F, F, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, E, F, T, T, F, E, E, F] [([T, T, T, T, F, F, F, E, F, T, E, F, T, E, F], [T, T, T, T, F, F, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_91 trivial)

theorem z_4593 : le (tf [T, T, T, T, F, F, F, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, F, E, E, T, F] [([T, T, T, T, F, F, F, E, F, T, F, E, E, T, F], [T, T, T, T, F, F, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_90 trivial)

theorem z_4594 : le (tf [T, T, T, T, F, F, F, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, F, T, E, F] [([T, T, T, T, F, F, F, E, F, T, E, F, T, E, F], [T, T, T, T, F, F, F, F, E, T, E, F, T, E, F]), ([T, T, T, T, F, F, F, T, F, E, E, F, E, T, F], [T, T, T, T, F, F, F, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_91 (And.intro z_4593 trivial))

theorem z_4595 : le (tf [T, T, T, T, F, F, F, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, E, F, T, T, E, F, E, F] [([T, T, T, T, F, F, F, E, F, T, E, T, F, E, F], [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_106 trivial)

theorem z_4596 : le (tf [T, T, T, T, F, F, F, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, F, E, T, F] [([T, T, T, T, F, F, F, E, F, T, E, F, E, T, F], [T, T, T, T, F, F, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_105 trivial)

theorem z_4597 : le (tf [T, T, T, T, F, F, F, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, T, F, E, F] [([T, T, T, T, F, F, F, E, F, T, E, T, F, E, F], [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F]), ([T, T, T, T, F, F, F, T, F, E, E, E, F, T, F], [T, T, T, T, F, F, F, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_106 (And.intro z_4596 trivial))

theorem z_4598 : le (tf [T, T, T, T, F, F, F, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, E, F, T, T, E, E, F, F] [([T, T, T, T, F, F, F, E, F, T, E, T, E, F, F], [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1128 trivial)

theorem z_4599 : le (tf [T, T, T, T, F, F, F, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, T, E, F, F] [([T, T, T, T, F, F, F, E, F, T, E, T, E, F, F], [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F]), ([T, T, T, T, F, F, F, T, F, E, E, E, T, F, F], [T, T, T, T, F, F, F, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1128 (And.intro z_4594 trivial))

theorem z_4600 : le (tf [T, T, T, T, F, F, F, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, F, E, E, E, T, F, F] [([T, T, T, T, F, F, F, E, F, T, E, E, T, F, F], [T, T, T, T, F, F, F, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_141 trivial)

theorem z_4601 : le (tf [T, T, T, T, F, F, F, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, E, F, E, T, E, F, F] [([T, T, T, T, F, F, F, E, T, F, E, T, E, F, F], [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F]), ([T, T, T, T, F, F, F, T, E, F, E, E, T, F, F], [T, T, T, T, F, F, F, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_116 (And.intro z_4600 trivial))

theorem z_4602 : le (tf [T, T, T, T, F, F, F, T, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, T, E, E, E, F, T, F, F] [([T, T, T, T, F, F, F, E, T, E, E, F, T, F, F], [T, T, T, T, F, F, F, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_129 trivial)

theorem z_4603 : le (tf [T, T, T, T, F, F, F, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, E, T, T, F, E, F, E] [([T, T, T, T, F, F, F, F, E, T, E, F, T, F, E], [T, T, T, T, F, F, F, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1122 trivial)

theorem z_4604 : le (tf [T, T, T, T, F, F, F, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, T, E, F, E, E, F, T] [([T, T, T, T, F, F, F, F, E, T, F, E, E, F, T], [T, T, T, T, F, F, F, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1121 trivial)

theorem z_4605 : le (tf [T, T, T, T, F, F, F, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, T, E, E, F, T, F, E] [([T, T, T, T, F, F, F, F, E, T, E, F, T, F, E], [T, T, T, T, F, F, F, F, E, T, F, E, T, F, E]), ([T, T, T, T, F, F, F, F, T, E, E, F, E, F, T], [T, T, T, T, F, F, F, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1122 (And.intro z_4604 trivial))

theorem z_4606 : le (tf [T, T, T, T, F, F, F, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, T, E, T, F, E, E, F] [([T, T, T, T, F, F, F, F, E, T, T, F, E, E, F], [T, T, T, T, F, F, F, F, E, T, T, F, E, F, E]), ([T, T, T, T, F, F, F, F, T, E, E, F, T, E, F], [T, T, T, T, F, F, F, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4603 (And.intro z_4605 trivial))

theorem z_4607 : le (tf [T, T, T, T, F, F, F, F, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, E, T, T, F, E, E, F] [([T, T, T, T, F, F, F, F, E, T, E, F, T, E, F], [T, T, T, T, F, F, F, F, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_113 trivial)

theorem z_4608 : le (tf [T, T, T, T, F, F, F, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, E, T, T, E, F, E, F] [([T, T, T, T, F, F, F, F, E, T, E, T, F, E, F], [T, T, T, T, F, F, F, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1123 trivial)

theorem z_4609 : le (tf [T, T, T, T, F, F, F, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, F, F, E, T, T, E, E, F, F] [([T, T, T, T, F, F, F, F, E, T, E, T, E, F, F], [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_106 trivial)

theorem z_4610 : le (tf [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4611 : le (tf [T, T, T, F, T, F, T, F, F, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4612 : le (tf [T, T, T, F, T, F, T, F, F, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, F, E, T, E] [([T, T, T, F, T, F, T, F, F, F, E, F, E, E, T], [T, T, T, F, T, F, T, F, F, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4611 trivial)

theorem z_4613 : le (tf [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E] [([T, T, T, F, T, F, T, F, F, F, E, E, F, T, E], [T, T, T, F, T, F, T, F, F, F, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4612 trivial)

theorem z_4614 : le (tf [T, T, T, F, T, F, T, F, F, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, T, E, E, F, E] [([T, T, T, F, T, F, T, F, F, F, E, T, E, F, E], [T, T, T, F, T, F, T, F, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4613 trivial)

theorem z_4615 : le (tf [T, T, T, F, T, F, T, F, F, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4616 : le (tf [T, T, T, F, T, F, T, F, F, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, E, F, T, E] [([T, T, T, F, T, F, T, F, F, F, E, E, F, E, T], [T, T, T, F, T, F, T, F, F, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4615 trivial)

theorem z_4617 : le (tf [T, T, T, F, T, F, T, F, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4618 : le (tf [T, T, T, F, T, F, T, F, F, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, E, T, F, E] [([T, T, T, F, T, F, T, F, F, F, E, E, E, F, T], [T, T, T, F, T, F, T, F, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4617 trivial)

theorem z_4619 : le (tf [T, T, T, F, T, F, T, F, F, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, F, E, T, E, E, F] [([T, T, T, F, T, F, T, F, F, F, E, E, T, E, F], [T, T, T, F, T, F, T, F, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4618 trivial)

theorem z_4620 : le (tf [T, T, T, F, T, F, T, F, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4621 : le (tf [T, T, T, F, T, F, T, F, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, E, F, T, E, F] [([T, T, T, F, T, F, T, F, F, E, E, F, E, T, F], [T, T, T, F, T, F, T, F, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4620 trivial)

theorem z_4622 : le (tf [T, T, T, F, T, F, T, F, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4623 : le (tf [T, T, T, F, T, F, T, F, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, E, T, F, E, F] [([T, T, T, F, T, F, T, F, F, E, E, E, F, T, F], [T, T, T, F, T, F, T, F, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4622 trivial)

theorem z_4624 : le (tf [T, T, T, F, T, F, T, F, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, E, T, E, F, F] [([T, T, T, F, T, F, T, F, F, E, E, E, T, F, F], [T, T, T, F, T, F, T, F, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4621 trivial)

theorem z_4625 : le (tf [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F] [([T, T, T, F, F, F, E, T, F, E, T, T, E, F, F], [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, T, F, F, F, T, E, F, E, T, E, T, F, F], [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1028 (And.intro z_1039 trivial))

theorem z_4626 : le (tf [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F] [([T, T, T, F, F, F, E, T, T, F, E, T, E, F, F], [T, T, T, F, F, F, E, T, T, F, E, T, F, E, F]), ([T, T, T, F, F, F, T, E, E, F, T, T, E, F, F], [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F]), ([T, T, T, F, F, F, T, E, T, F, E, E, T, F, F], [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2453 (And.intro z_4625 (And.intro z_998 trivial)))

theorem z_4627 : le (tf [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F] [([T, T, T, F, F, E, T, F, T, F, E, T, E, F, F], [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4626 trivial)

theorem z_4628 : le (tf [T, T, T, F, T, F, F, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, E, T, T, E, F, F] [([T, T, T, F, T, F, F, E, F, E, T, E, T, F, F], [T, T, T, F, T, F, F, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3644 trivial)

theorem z_4629 : le (tf [T, T, T, F, T, F, F, F, F, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, F, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4630 : le (tf [T, T, T, F, T, F, F, F, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, F, T, E, T] [([T, T, T, F, T, F, F, F, F, E, E, F, E, T, T], [T, T, T, F, T, F, F, F, F, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4629 trivial)

theorem z_4631 : le (tf [T, T, T, F, T, F, F, F, F, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, T, E, F, T] [([T, T, T, F, T, F, F, F, F, E, E, E, T, F, T], [T, T, T, F, T, F, F, F, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4630 trivial)

theorem z_4632 : le (tf [T, T, T, F, T, F, F, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, T, E, E, F, T] [([T, T, T, F, T, F, F, F, E, F, E, T, E, F, T], [T, T, T, F, T, F, F, F, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4631 trivial)

theorem z_4633 : le (tf [T, T, T, F, T, F, F, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, T, F, T, F, E] [([T, T, T, F, T, F, F, F, E, E, T, F, E, F, T], [T, T, T, F, T, F, F, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4632 trivial)

theorem z_4634 : le (tf [T, T, T, F, T, F, F, F, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4635 : le (tf [T, T, T, F, T, F, F, F, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, E, T, E, T, F] [([T, T, T, F, T, F, F, F, E, F, E, E, T, T, F], [T, T, T, F, T, F, F, F, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4634 trivial)

theorem z_4636 : le (tf [T, T, T, F, T, F, F, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, E, T, F] [([T, T, T, F, T, F, F, F, E, E, F, T, E, T, F], [T, T, T, F, T, F, F, F, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4635 trivial)

theorem z_4637 : le (tf [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F] [([T, T, T, F, T, F, F, F, E, E, T, F, T, E, F], [T, T, T, F, T, F, F, F, E, E, T, F, T, F, E]), ([T, T, T, F, T, F, F, F, E, T, E, F, E, T, F], [T, T, T, F, T, F, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4633 (And.intro z_4636 trivial))

theorem z_4638 : le (tf [T, T, T, F, T, F, F, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, E, T, F, F] [([T, T, T, F, T, F, F, F, E, T, E, E, T, F, F], [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4637 trivial)

theorem z_4639 : le (tf [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F] [([T, T, T, F, T, F, F, E, E, F, T, T, E, F, F], [T, T, T, F, T, F, F, E, F, E, T, T, E, F, F]), ([T, T, T, F, T, F, F, E, T, F, E, E, T, F, F], [T, T, T, F, T, F, F, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4628 (And.intro z_4638 trivial))

theorem z_4640 : le (tf [T, T, T, F, T, F, E, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, F, T, F, T, E, E, F, F] [([T, T, T, F, E, F, T, F, T, F, T, E, E, F, F], [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F]), ([T, T, T, F, T, F, E, F, T, F, E, T, E, F, F], [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4627 (And.intro z_4639 trivial))

theorem z_4641 : le (tf [T, T, T, F, T, F, T, F, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, F, E, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4642 : le (tf [T, T, T, F, T, F, T, F, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, E, F, E, T, E, F, F] [([T, T, T, F, T, F, E, F, T, F, E, T, E, F, F], [T, T, T, F, T, F, F, E, T, F, E, T, E, F, F]), ([T, T, T, F, T, F, T, F, E, F, E, E, T, F, F], [T, T, T, F, T, F, T, F, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4639 (And.intro z_4641 trivial))

theorem z_4643 : le (tf [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F] [([E, F, T, T, T, F, T, F, T, F, T, E, E, F, F], [E, F, T, T, T, F, T, F, T, F, T, E, F, E, F]), ([T, F, E, T, T, F, T, F, T, F, E, T, E, F, F], [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2514 (And.intro z_2519 trivial))

theorem z_4644 : le (tf [T, T, F, F, T, E, T, F, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, T, F, T, F, E, E, F, T, F] [([T, T, F, F, E, T, T, F, T, F, E, E, F, T, F], [T, T, F, F, E, T, T, F, T, F, E, F, E, T, F]), ([T, T, F, F, T, E, T, F, E, F, T, E, F, T, F], [T, T, F, F, T, F, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3162 (And.intro z_3214 trivial))

theorem z_4645 : le (tf [T, T, F, E, T, F, T, F, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, T, F, E, T, F, E, F] [([T, E, F, T, T, F, T, F, T, F, E, T, F, E, F], [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F]), ([T, T, F, E, T, F, T, F, E, F, T, T, F, E, F], [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F]), ([T, T, F, E, T, F, T, F, T, F, E, E, F, T, F], [T, T, F, F, T, E, T, F, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2519 (And.intro z_3444 (And.intro z_4644 trivial)))

theorem z_4646 : le (tf [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F] [([T, E, F, T, T, F, T, F, T, F, T, E, E, F, F], [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F]), ([T, T, F, E, T, F, T, F, T, F, E, T, E, F, F], [T, T, F, E, T, F, T, F, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4643 (And.intro z_4645 trivial))

theorem z_4647 : le (tf [T, T, T, F, F, F, E, E, T, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, F, T, E, F, T, F] [([T, T, T, F, F, F, E, E, T, F, E, T, F, T, F], [T, T, T, F, F, F, E, F, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1400 trivial)

theorem z_4648 : le (tf [T, T, T, F, F, E, F, E, T, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, T, F, T, T, F, E, F] [([T, T, T, F, F, E, F, E, T, F, T, E, F, T, F], [T, T, T, F, F, F, E, E, T, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4647 trivial)

theorem z_4649 : le (tf [T, T, T, F, F, F, T, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, F, E, E, T, F, T, F] [([T, T, T, F, F, F, E, T, F, E, E, T, F, T, F], [T, T, T, F, F, F, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_884 trivial)

theorem z_4650 : le (tf [T, T, T, F, F, F, T, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, E, F, T, E, F, T, F] [([T, T, T, F, F, F, E, T, E, F, T, E, F, T, F], [T, T, T, F, F, F, E, T, F, E, T, E, F, T, F]), ([T, T, T, F, F, F, T, E, E, F, E, T, F, T, F], [T, T, T, F, F, F, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_885 (And.intro z_4649 trivial))

theorem z_4651 : le (tf [T, T, T, F, F, E, T, F, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, E, F, T, T, F, E, F] [([T, T, T, F, F, E, E, F, T, F, T, T, F, E, F], [T, T, T, F, F, E, F, E, T, F, T, T, F, E, F]), ([T, T, T, F, F, E, T, F, E, F, T, E, F, T, F], [T, T, T, F, F, F, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4648 (And.intro z_4650 trivial))

theorem z_4652 : le (tf [T, T, T, F, F, F, E, F, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, F, T, E, E, F, T, F, T] [([T, T, T, F, F, F, E, F, E, T, E, F, T, F, T], [T, T, T, F, F, F, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_889 trivial)

theorem z_4653 : le (tf [T, T, T, F, F, F, E, E, T, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, F, T, F, E, F, T] [([T, T, T, F, F, F, E, E, T, F, E, F, T, F, T], [T, T, T, F, F, F, E, F, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4652 trivial)

theorem z_4654 : le (tf [T, T, T, F, F, E, F, E, T, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, T, F, T, F, T, F, E] [([T, T, T, F, F, E, F, E, T, F, T, F, E, F, T], [T, T, T, F, F, F, E, E, T, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4653 trivial)

theorem z_4655 : le (tf [T, T, T, F, F, F, T, E, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, F, E, E, F, T, F, T] [([T, T, T, F, F, F, E, T, F, E, E, F, T, F, T], [T, T, T, F, F, F, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_895 trivial)

theorem z_4656 : le (tf [T, T, T, F, F, F, T, E, E, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, E, F, T, F, E, F, T] [([T, T, T, F, F, F, E, T, E, F, T, F, E, F, T], [T, T, T, F, F, F, E, T, F, E, T, F, E, F, T]), ([T, T, T, F, F, F, T, E, E, F, E, F, T, F, T], [T, T, T, F, F, F, T, E, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_896 (And.intro z_4655 trivial))

theorem z_4657 : le (tf [T, T, T, F, F, E, T, F, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, E, F, T, F, T, F, E] [([T, T, T, F, F, E, E, F, T, F, T, F, T, F, E], [T, T, T, F, F, E, F, E, T, F, T, F, T, F, E]), ([T, T, T, F, F, E, T, F, E, F, T, F, E, F, T], [T, T, T, F, F, F, T, E, E, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4654 (And.intro z_4656 trivial))

theorem z_4658 : le (tf [T, T, T, F, F, E, T, F, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, T, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4659 : le (tf [T, T, T, F, F, E, T, F, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, T, F, E, F, T, E, F] [([T, T, T, F, F, E, T, F, E, F, T, F, T, E, F], [T, T, T, F, F, E, T, F, E, F, T, F, T, F, E]), ([T, T, T, F, F, E, T, F, T, F, E, F, E, T, F], [T, T, T, F, F, E, T, F, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4657 (And.intro z_4658 trivial))

theorem z_4660 : le (tf [T, T, T, F, F, E, T, F, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, T, F, E, T, E, F, F] [([T, T, T, F, F, E, T, F, E, F, T, T, E, F, F], [T, T, T, F, F, E, T, F, E, F, T, T, F, E, F]), ([T, T, T, F, F, E, T, F, T, F, E, E, T, F, F], [T, T, T, F, F, E, T, F, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4651 (And.intro z_4659 trivial))

theorem z_4661 : le (tf [T, T, T, F, E, F, T, F, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, T, F, T, E, E, F, F] [([T, T, E, F, T, F, T, F, T, F, T, E, E, F, F], [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F]), ([T, T, T, F, E, F, T, F, T, F, E, T, E, F, F], [T, T, T, F, F, E, T, F, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4646 (And.intro z_4660 trivial))

theorem z_4662 : le (tf [T, T, T, F, T, F, F, E, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, E, F, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4663 : le (tf [T, T, T, F, T, F, F, E, E, T, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, E, T, F, E, T, F, F] [([T, T, T, F, T, F, F, E, E, E, F, T, T, F, F], [T, T, T, F, T, F, F, E, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4662 trivial)

theorem z_4664 : le (tf [T, T, T, F, T, F, F, E, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, E, T, T, F, E, F, F] [([T, T, T, F, T, F, F, E, E, T, E, F, T, F, F], [T, T, T, F, T, F, F, E, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4663 trivial)

theorem z_4665 : le (tf [T, T, T, F, T, F, F, E, T, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, T, E, E, F, T, F, F] [([T, T, T, F, T, F, F, E, E, T, E, F, T, F, F], [T, T, T, F, T, F, F, E, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4663 trivial)

theorem z_4666 : le (tf [T, T, T, F, T, F, E, F, T, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, F, T, E, T, F, E, F, F] [([T, T, T, F, E, F, T, F, T, E, T, F, E, F, F], [T, T, T, F, E, F, T, F, T, F, T, E, E, F, F]), ([T, T, T, F, T, F, E, F, E, T, T, F, E, F, F], [T, T, T, F, T, F, F, E, E, T, T, F, E, F, F]), ([T, T, T, F, T, F, E, F, T, E, E, F, T, F, F], [T, T, T, F, T, F, F, E, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4661 (And.intro z_4664 (And.intro z_4665 trivial)))

theorem z_4667 : le (tf [T, T, T, F, T, F, T, F, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, E, E, E, F, T, F, F] [([T, T, T, F, T, F, E, F, T, E, E, F, T, F, F], [T, T, T, F, T, F, F, E, T, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4665 trivial)

theorem z_4668 : le (tf [T, T, T, F, T, F, T, F, E, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, F, E, E, E, T, F, F, F] [([T, T, T, F, T, F, E, F, T, E, E, T, F, F, F], [T, T, T, F, T, F, F, E, T, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3648 trivial)

theorem z_4669 : le (tf [T, T, T, F, E, F, T, F, E, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, E, T, T, F, E, F, F] [([T, T, E, F, T, F, T, F, E, T, T, F, E, F, F], [T, T, F, E, T, F, T, F, E, T, T, F, E, F, F]), ([T, T, T, F, E, F, E, F, T, T, T, F, E, F, F], [T, T, T, F, F, E, E, F, T, T, T, F, E, F, F]), ([T, T, T, F, E, F, T, F, E, T, E, F, T, F, F], [T, T, T, F, F, E, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3253 (And.intro z_2459 (And.intro z_1389 trivial)))

theorem z_4670 : le (tf [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F] [([E, F, T, T, T, F, T, F, F, T, E, F, T, E, F], [E, F, T, T, T, F, T, F, F, T, F, E, T, E, F]), ([T, F, E, T, T, F, T, F, F, E, T, F, T, E, F], [T, F, E, T, T, F, T, F, F, E, T, F, T, F, E]), ([T, F, E, T, T, F, T, F, F, T, E, F, E, T, F], [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2865 (And.intro z_2491 (And.intro z_2868 trivial)))

theorem z_4671 : le (tf [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F] [([E, F, T, T, T, F, T, F, F, T, E, T, E, F, F], [E, F, T, T, T, F, T, F, F, T, E, T, F, E, F]), ([T, F, E, T, T, F, T, F, F, E, T, T, E, F, F], [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F]), ([T, F, E, T, T, F, T, F, F, T, E, E, T, F, F], [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 (And.intro z_2517 (And.intro z_4670 trivial)))

theorem z_4672 : le (tf [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F] [([T, E, F, T, T, F, T, F, F, T, E, F, T, E, F], [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F]), ([T, T, F, E, T, F, T, F, F, E, T, F, T, E, F], [T, T, F, E, T, F, T, F, F, E, T, F, T, F, E]), ([T, T, F, E, T, F, T, F, F, T, E, F, E, T, F], [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4670 (And.intro z_3454 (And.intro z_3452 trivial)))

theorem z_4673 : le (tf [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F] [([T, E, F, T, T, F, T, F, F, T, E, T, E, F, F], [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, F, T, F, F, E, T, T, E, F, F], [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F]), ([T, T, F, E, T, F, T, F, F, T, E, E, T, F, F], [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4671 (And.intro z_3444 (And.intro z_4672 trivial)))

theorem z_4674 : le (tf [T, T, T, F, F, E, T, F, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, F, E, T, E, F, T, F] [([T, T, T, F, F, E, T, F, F, E, E, T, F, T, F], [T, T, T, F, F, F, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4649 trivial)

theorem z_4675 : le (tf [T, T, T, F, E, F, T, F, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, F, E, T, T, F, E, F] [([T, T, E, F, T, F, T, F, F, E, T, T, F, E, F], [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F]), ([T, T, T, F, E, F, T, F, F, E, T, E, F, T, F], [T, T, T, F, F, E, T, F, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3444 (And.intro z_4674 trivial))

theorem z_4676 : le (tf [T, T, T, F, F, E, T, F, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, F, E, T, F, E, F, T] [([T, T, T, F, F, E, T, F, F, E, E, F, T, F, T], [T, T, T, F, F, F, T, E, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4655 trivial)

theorem z_4677 : le (tf [T, T, T, F, E, F, T, F, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, F, E, T, F, T, F, E] [([T, T, E, F, T, F, T, F, F, E, T, F, T, F, E], [T, T, F, E, T, F, T, F, F, E, T, F, T, F, E]), ([T, T, T, F, E, F, T, F, F, E, T, F, E, F, T], [T, T, T, F, F, E, T, F, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3454 (And.intro z_4676 trivial))

theorem z_4678 : le (tf [T, T, T, F, F, F, T, E, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, F, E, F, E, T, T, F] [([T, T, T, F, F, F, E, T, F, E, F, E, T, T, F], [T, T, T, F, F, F, F, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_898 trivial)

theorem z_4679 : le (tf [T, T, T, F, F, E, T, F, F, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, F, E, F, T, E, T, F] [([T, T, T, F, F, E, T, F, F, E, F, E, T, T, F], [T, T, T, F, F, F, T, E, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4678 trivial)

theorem z_4680 : le (tf [T, T, T, F, E, F, T, F, F, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, F, T, F, E, E, T, F] [([T, T, E, F, T, F, T, F, F, T, F, E, E, T, F], [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F]), ([T, T, T, F, E, F, T, F, F, E, F, T, E, T, F], [T, T, T, F, F, E, T, F, F, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3452 (And.intro z_4679 trivial))

theorem z_4681 : le (tf [T, T, T, F, E, F, T, F, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, F, T, E, F, T, E, F] [([T, T, E, F, T, F, T, F, F, T, E, F, T, E, F], [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F]), ([T, T, T, F, E, F, T, F, F, E, T, F, T, E, F], [T, T, T, F, E, F, T, F, F, E, T, F, T, F, E]), ([T, T, T, F, E, F, T, F, F, T, E, F, E, T, F], [T, T, T, F, E, F, T, F, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4672 (And.intro z_4677 (And.intro z_4680 trivial)))

theorem z_4682 : le (tf [T, T, T, F, E, F, T, F, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, F, T, E, T, E, F, F] [([T, T, E, F, T, F, T, F, F, T, E, T, E, F, F], [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F]), ([T, T, T, F, E, F, T, F, F, E, T, T, E, F, F], [T, T, T, F, E, F, T, F, F, E, T, T, F, E, F]), ([T, T, T, F, E, F, T, F, F, T, E, E, T, F, F], [T, T, T, F, E, F, T, F, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4673 (And.intro z_4675 (And.intro z_4681 trivial)))

theorem z_4683 : le (tf [T, T, T, F, T, F, E, F, E, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, F, E, T, F, T, E, F, F] [([T, T, T, F, E, F, T, F, E, T, F, T, E, F, F], [T, T, T, F, E, F, T, F, F, T, E, T, E, F, F]), ([T, T, T, F, T, F, E, F, E, T, F, E, T, F, F], [T, T, T, F, T, F, F, E, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4682 (And.intro z_4663 trivial))

theorem z_4684 : le (tf [T, T, T, F, T, F, E, F, E, T, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, F, E, T, T, E, F, F, F] [([T, T, T, F, E, F, T, F, E, T, T, E, F, F, F], [T, T, T, F, E, F, T, F, E, T, T, F, E, F, F]), ([T, T, T, F, T, F, E, F, E, T, E, T, F, F, F], [T, T, T, F, T, F, E, F, E, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4669 (And.intro z_4683 trivial))

theorem z_4685 : le (tf [T, T, T, F, T, F, F, F, F, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, F, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4686 : le (tf [T, T, T, F, T, F, F, F, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, T, F, E, T] [([T, T, T, F, T, F, F, F, F, E, E, E, F, T, T], [T, T, T, F, T, F, F, F, F, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4685 trivial)

theorem z_4687 : le (tf [T, T, T, F, T, F, F, F, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, E, T, F, T, E] [([T, T, T, F, T, F, F, F, E, F, E, T, F, E, T], [T, T, T, F, T, F, F, F, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4686 trivial)

theorem z_4688 : le (tf [T, T, T, F, T, F, F, F, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, T, E, E, T, F] [([T, T, T, F, T, F, F, F, E, F, E, T, E, T, F], [T, T, T, F, T, F, F, F, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4687 trivial)

theorem z_4689 : le (tf [T, T, T, F, T, F, F, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, T, F, T, E, F] [([T, T, T, F, T, F, F, F, E, E, T, F, E, T, F], [T, T, T, F, T, F, F, F, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4688 trivial)

theorem z_4690 : le (tf [T, T, T, F, T, F, F, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, T, T, E, F, F] [([T, T, T, F, T, F, F, F, E, E, T, E, T, F, F], [T, T, T, F, T, F, F, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4689 trivial)

theorem z_4691 : le (tf [T, T, T, F, T, F, F, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, E, T, F, F] [([T, T, T, F, T, F, F, F, E, E, T, E, T, F, F], [T, T, T, F, T, F, F, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4689 trivial)

theorem z_4692 : le (tf [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F] [([T, T, T, F, T, F, F, E, F, E, T, T, E, F, F], [T, T, T, F, T, F, F, F, E, E, T, T, E, F, F]), ([T, T, T, F, T, F, F, E, F, T, E, E, T, F, F], [T, T, T, F, T, F, F, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4690 (And.intro z_4691 trivial))

theorem z_4693 : le (tf [T, T, T, F, T, F, F, F, E, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4694 : le (tf [T, T, T, F, T, F, F, E, F, E, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, E, T, E, T, F, F] [([T, T, T, F, T, F, F, E, F, E, E, T, T, F, F], [T, T, T, F, T, F, F, F, E, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4693 trivial)

theorem z_4695 : le (tf [T, T, T, F, T, F, F, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, T, F, E, E, T, F, F] [([T, T, T, F, T, F, F, E, E, F, T, E, T, F, F], [T, T, T, F, T, F, F, E, F, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4694 trivial)

theorem z_4696 : le (tf [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F] [([T, T, T, F, T, F, F, E, E, T, F, T, E, F, F], [T, T, T, F, T, F, F, E, F, T, E, T, E, F, F]), ([T, T, T, F, T, F, F, E, T, E, F, E, T, F, F], [T, T, T, F, T, F, F, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4692 (And.intro z_4695 trivial))

theorem z_4697 : le (tf [T, T, T, F, T, F, F, T, E, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, E, E, E, T, F, F, F] [([T, T, T, F, T, F, F, E, T, E, E, T, F, F, F], [T, T, T, F, T, F, F, E, T, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4696 trivial)

theorem z_4698 : le (tf [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, T, F, E, T, E, F, F, F] [([T, T, T, F, E, F, T, T, F, E, T, E, F, F, F], [T, T, T, F, F, E, T, T, F, E, T, E, F, F, F]), ([T, T, T, F, T, F, E, E, F, T, T, E, F, F, F], [T, T, T, F, T, F, E, F, E, T, T, E, F, F, F]), ([T, T, T, F, T, F, E, T, F, E, E, T, F, F, F], [T, T, T, F, T, F, F, T, E, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4405 (And.intro z_4684 (And.intro z_4697 trivial)))

theorem z_4699 : le (tf [T, T, T, F, T, F, T, E, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, T, E, F, E, E, T, F, F, F] [([T, T, T, F, T, F, E, T, F, E, E, T, F, F, F], [T, T, T, F, T, F, F, T, E, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4697 trivial)

theorem z_4700 : le (tf [F, E, T, T, T, F, T, E, F, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, E, F, T, F, T, E, F, F] [([F, E, T, T, T, F, E, T, F, T, F, T, E, F, F], [F, E, T, T, T, F, E, T, F, T, F, T, F, E, F]), ([F, E, T, T, T, F, T, E, F, T, F, E, T, F, F], [F, E, T, T, T, F, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1309 (And.intro z_1501 trivial))

theorem z_4701 : le (tf [F, E, T, T, T, F, T, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, T, F, E, E, T, F, F, F] [([F, E, T, T, T, F, T, E, F, T, E, T, F, F, F], [F, E, T, T, T, F, T, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4700 trivial)

theorem z_4702 : le (tf [F, E, T, T, T, F, T, T, E, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, T, E, F, T, E, F, F, F] [([F, E, T, T, T, F, T, E, T, F, T, E, F, F, F], [F, E, T, T, T, F, T, E, T, F, T, F, E, F, F]), ([F, E, T, T, T, F, T, T, E, F, E, T, F, F, F], [F, E, T, T, T, F, T, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1503 (And.intro z_4701 trivial))

theorem z_4703 : le (tf [T, F, E, T, T, F, T, E, F, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, E, F, T, F, T, E, F, F] [([E, F, T, T, T, F, T, E, F, T, F, T, E, F, F], [F, E, T, T, T, F, T, E, F, T, F, T, E, F, F]), ([T, F, E, T, T, F, E, T, F, T, F, T, E, F, F], [T, F, E, T, T, F, E, T, F, T, F, T, F, E, F]), ([T, F, E, T, T, F, T, E, F, T, F, E, T, F, F], [T, F, E, T, T, F, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4700 (And.intro z_1341 (And.intro z_1535 trivial)))

theorem z_4704 : le (tf [T, F, E, T, T, F, T, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, T, F, E, E, T, F, F, F] [([E, F, T, T, T, F, T, T, F, E, E, T, F, F, F], [F, E, T, T, T, F, T, T, F, E, E, T, F, F, F]), ([T, F, E, T, T, F, T, E, F, T, E, T, F, F, F], [T, F, E, T, T, F, T, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4701 (And.intro z_4703 trivial))

theorem z_4705 : le (tf [T, F, E, T, T, F, T, T, E, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, T, E, F, T, E, F, F, F] [([E, F, T, T, T, F, T, T, E, F, T, E, F, F, F], [F, E, T, T, T, F, T, T, E, F, T, E, F, F, F]), ([T, F, E, T, T, F, T, E, T, F, T, E, F, F, F], [T, F, E, T, T, F, T, E, T, F, T, F, E, F, F]), ([T, F, E, T, T, F, T, T, E, F, E, T, F, F, F], [T, F, E, T, T, F, T, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4702 (And.intro z_1537 (And.intro z_4704 trivial)))

theorem z_4706 : le (tf [T, T, F, E, T, F, T, E, F, T, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, E, F, T, F, T, E, F, F] [([T, E, F, T, T, F, T, E, F, T, F, T, E, F, F], [T, F, E, T, T, F, T, E, F, T, F, T, E, F, F]), ([T, T, F, E, T, F, E, T, F, T, F, T, E, F, F], [T, T, F, E, T, F, E, T, F, T, F, T, F, E, F]), ([T, T, F, E, T, F, T, E, F, T, F, E, T, F, F], [T, T, F, E, T, F, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4703 (And.intro z_1375 (And.intro z_1567 trivial)))

theorem z_4707 : le (tf [T, T, F, E, T, F, T, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, T, F, E, E, T, F, F, F] [([T, E, F, T, T, F, T, T, F, E, E, T, F, F, F], [T, F, E, T, T, F, T, T, F, E, E, T, F, F, F]), ([T, T, F, E, T, F, T, E, F, T, E, T, F, F, F], [T, T, F, E, T, F, T, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4704 (And.intro z_4706 trivial))

theorem z_4708 : le (tf [T, T, F, E, T, F, T, T, E, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, T, E, F, T, E, F, F, F] [([T, E, F, T, T, F, T, T, E, F, T, E, F, F, F], [T, F, E, T, T, F, T, T, E, F, T, E, F, F, F]), ([T, T, F, E, T, F, T, E, T, F, T, E, F, F, F], [T, T, F, E, T, F, T, E, T, F, T, F, E, F, F]), ([T, T, F, E, T, F, T, T, E, F, E, T, F, F, F], [T, T, F, E, T, F, T, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4705 (And.intro z_1569 (And.intro z_4707 trivial)))

theorem z_4709 : le (tf [T, T, T, F, E, F, T, T, F, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, T, F, E, E, T, F, F, F] [([T, T, E, F, T, F, T, T, F, E, E, T, F, F, F], [T, T, F, E, T, F, T, T, F, E, E, T, F, F, F]), ([T, T, T, F, E, F, T, E, F, T, E, T, F, F, F], [T, T, T, F, F, E, T, E, F, T, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4707 (And.intro z_4464 trivial))

theorem z_4710 : le (tf [T, T, T, F, E, F, T, T, E, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, T, E, F, T, E, F, F, F] [([T, T, E, F, T, F, T, T, E, F, T, E, F, F, F], [T, T, F, E, T, F, T, T, E, F, T, E, F, F, F]), ([T, T, T, F, E, F, T, E, T, F, T, E, F, F, F], [T, T, T, F, E, F, T, E, T, F, T, F, E, F, F]), ([T, T, T, F, E, F, T, T, E, F, E, T, F, F, F], [T, T, T, F, E, F, T, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4708 (And.intro z_1589 (And.intro z_4709 trivial)))

theorem z_4711 : le (tf [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F] [([E, F, T, T, T, F, T, F, T, E, F, T, E, F, F], [E, F, T, T, T, F, T, F, T, F, E, T, E, F, F]), ([T, F, E, T, T, F, T, F, E, T, F, T, E, F, F], [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]), ([T, F, E, T, T, F, T, F, T, E, F, E, T, F, F], [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_4671 (And.intro z_2835 trivial)))

theorem z_4712 : le (tf [T, T, F, F, F, E, T, E, E, F, T, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, T, E, E, F, T, F, T, F, T] [([T, T, F, F, F, E, E, T, E, F, T, F, T, F, T], [T, T, F, F, F, E, E, T, F, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1668 trivial)

theorem z_4713 : le (tf [T, T, F, F, E, F, T, E, T, F, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, T, F, E, F, T, F, T] [([T, T, F, F, E, F, E, T, T, F, E, F, T, F, T], [T, T, F, F, F, E, E, T, T, F, E, F, T, F, T]), ([T, T, F, F, E, F, T, E, E, F, T, F, T, F, T], [T, T, F, F, F, E, T, E, E, F, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1669 (And.intro z_4712 trivial))

theorem z_4714 : le (tf [T, T, F, F, E, E, T, F, T, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, T, F, T, F, E, F, T] [([T, T, F, F, E, E, T, F, T, F, E, F, T, F, T], [T, T, F, F, E, F, T, E, T, F, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4713 trivial)

theorem z_4715 : le (tf [T, T, F, E, F, E, T, F, T, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, F, T, F, T, F, T, F, E] [([T, E, F, T, F, E, T, F, T, F, T, F, T, F, E], [T, F, E, T, F, E, T, F, T, F, T, F, T, F, E]), ([T, T, F, E, F, E, T, F, T, F, T, F, E, F, T], [T, T, F, F, E, E, T, F, T, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2827 (And.intro z_4714 trivial))

theorem z_4716 : le (tf [T, T, F, F, T, F, E, E, E, F, T, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, E, E, F, T, F, T, F, T] [([T, T, F, F, E, F, T, E, E, F, T, F, T, F, T], [T, T, F, F, F, E, T, E, E, F, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4712 trivial)

theorem z_4717 : le (tf [T, T, F, F, T, E, F, E, T, F, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, T, F, E, F, T, F, T] [([T, T, F, F, E, T, F, E, T, F, E, F, T, F, T], [T, T, F, F, F, T, E, E, T, F, E, F, T, F, T]), ([T, T, F, F, T, E, F, E, E, F, T, F, T, F, T], [T, T, F, F, T, F, E, E, E, F, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1675 (And.intro z_4716 trivial))

theorem z_4718 : le (tf [T, T, F, F, T, E, E, F, T, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, T, F, T, F, E, F, T] [([T, T, F, F, E, T, E, F, T, F, T, F, E, F, T], [T, T, F, F, E, T, F, E, T, F, T, F, E, F, T]), ([T, T, F, F, T, E, E, F, T, F, E, F, T, F, T], [T, T, F, F, T, E, F, E, T, F, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1676 (And.intro z_4717 trivial))

theorem z_4719 : le (tf [T, T, F, E, T, F, E, F, T, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, F, T, F, T, F, T, F, E] [([T, E, F, T, T, F, E, F, T, F, T, F, T, F, E], [T, F, E, T, T, F, E, F, T, F, T, F, T, F, E]), ([T, T, F, E, E, F, T, F, T, F, T, F, T, F, E], [T, T, F, E, F, E, T, F, T, F, T, F, T, F, E]), ([T, T, F, E, T, F, E, F, T, F, T, F, E, F, T], [T, T, F, F, T, E, E, F, T, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2832 (And.intro z_4715 (And.intro z_4718 trivial)))

theorem z_4720 : le (tf [T, T, F, F, T, E, T, F, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, T, F, F, E, E, F, T, T, F] [([T, T, F, F, E, T, T, F, F, E, E, F, T, T, F], [T, T, F, F, E, T, T, F, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1643 trivial)

theorem z_4721 : le (tf [T, T, F, E, T, F, T, F, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, F, E, T, F, E, T, F] [([T, E, F, T, T, F, T, F, F, E, T, F, E, T, F], [T, F, E, T, T, F, T, F, F, E, T, F, E, T, F]), ([T, T, F, E, T, F, T, F, F, E, E, F, T, T, F], [T, T, F, F, T, E, T, F, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2516 (And.intro z_4720 trivial))

theorem z_4722 : le (tf [T, T, F, E, T, F, T, F, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, E, F, T, F, T, E, F] [([T, E, F, T, T, F, T, F, E, F, T, F, T, E, F], [T, F, E, T, T, F, T, F, E, F, T, F, T, E, F]), ([T, T, F, E, T, F, E, F, T, F, T, F, T, E, F], [T, T, F, E, T, F, E, F, T, F, T, F, T, F, E]), ([T, T, F, E, T, F, T, F, E, F, T, F, E, T, F], [T, T, F, E, T, F, T, F, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2833 (And.intro z_4719 (And.intro z_4721 trivial)))

theorem z_4723 : le (tf [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F] [([T, E, F, T, T, F, T, F, T, F, E, E, T, F, F], [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F]), ([T, T, F, E, T, F, T, F, E, F, T, E, T, F, F], [T, T, F, E, T, F, T, F, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2835 (And.intro z_4722 trivial))

theorem z_4724 : le (tf [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F] [([T, E, F, T, T, F, T, F, T, E, F, T, E, F, F], [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F]), ([T, T, F, E, T, F, T, F, E, T, F, T, E, F, F], [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, F, T, F, T, E, F, E, T, F, F], [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4711 (And.intro z_4673 (And.intro z_4723 trivial)))

theorem z_4725 : le (tf [T, T, T, F, F, F, T, E, E, F, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, E, F, E, T, T, F, F] [([T, T, T, F, F, F, E, T, E, F, E, T, T, F, F], [T, T, T, F, F, F, E, T, F, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_909 trivial)

theorem z_4726 : le (tf [T, T, T, F, F, E, T, F, E, F, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, F, E, F, T, E, T, F, F] [([T, T, T, F, F, E, E, F, T, F, T, E, T, F, F], [T, T, T, F, F, E, F, E, T, F, T, E, T, F, F]), ([T, T, T, F, F, E, T, F, E, F, E, T, T, F, F], [T, T, T, F, F, F, T, E, E, F, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1383 (And.intro z_4725 trivial))

theorem z_4727 : le (tf [T, T, T, F, E, F, T, F, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, T, F, E, E, T, F, F] [([T, T, E, F, T, F, T, F, T, F, E, E, T, F, F], [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F]), ([T, T, T, F, E, F, T, F, E, F, T, E, T, F, F], [T, T, T, F, F, E, T, F, E, F, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4723 (And.intro z_4726 trivial))

theorem z_4728 : le (tf [T, T, T, F, E, F, T, F, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, F, T, E, F, T, E, F, F] [([T, T, E, F, T, F, T, F, T, E, F, T, E, F, F], [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F]), ([T, T, T, F, E, F, T, F, E, T, F, T, E, F, F], [T, T, T, F, E, F, T, F, F, T, E, T, E, F, F]), ([T, T, T, F, E, F, T, F, T, E, F, E, T, F, F], [T, T, T, F, E, F, T, F, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4724 (And.intro z_4682 (And.intro z_4727 trivial)))

theorem z_4729 : le (tf [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F] [([T, T, T, F, E, F, T, F, T, E, E, T, F, F, F], [T, T, T, F, E, F, T, F, T, E, F, T, E, F, F]), ([T, T, T, F, T, F, E, F, E, T, E, T, F, F, F], [T, T, T, F, T, F, E, F, E, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4728 (And.intro z_4683 trivial))

theorem z_4730 : le (tf [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F] [([T, T, T, F, E, F, T, E, T, F, T, E, F, F, F], [T, T, T, F, E, F, T, E, T, F, T, F, E, F, F]), ([T, T, T, F, T, F, E, E, T, F, E, T, F, F, F], [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1589 (And.intro z_4729 trivial))

theorem z_4731 : le (tf [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, T, E, E, T, F, F, F, F] [([T, T, T, F, E, F, T, T, E, E, T, F, F, F, F], [T, T, T, F, E, F, T, T, E, F, T, E, F, F, F]), ([T, T, T, F, T, F, E, E, T, E, T, F, F, F, F], [T, T, T, F, T, F, E, E, T, F, T, E, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4710 (And.intro z_4730 trivial))

theorem z_4732 : le (tf [T, T, T, F, T, F, F, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, E, T, T, F, E] [([T, T, T, F, T, F, F, F, E, F, E, T, E, F, T], [T, T, T, F, T, F, F, F, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4631 trivial)

theorem z_4733 : le (tf [T, T, T, F, T, F, F, F, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4734 : le (tf [T, T, T, F, T, F, F, F, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, E, T, F, E, T] [([T, T, T, F, T, F, F, F, E, F, E, E, F, T, T], [T, T, T, F, T, F, F, F, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4733 trivial)

theorem z_4735 : le (tf [T, T, T, F, T, F, F, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, F, E, T] [([T, T, T, F, T, F, F, F, E, E, F, T, F, E, T], [T, T, T, F, T, F, F, F, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4734 trivial)

theorem z_4736 : le (tf [T, T, T, F, T, F, F, F, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, T, F, E] [([T, T, T, F, T, F, F, F, E, E, F, T, T, F, E], [T, T, T, F, T, F, F, F, E, F, E, T, T, F, E]), ([T, T, T, F, T, F, F, F, E, T, F, E, E, F, T], [T, T, T, F, T, F, F, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4732 (And.intro z_4735 trivial))

theorem z_4737 : le (tf [T, T, T, F, T, F, F, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, T, F, E, F, E] [([T, T, T, F, T, F, F, F, E, T, E, F, T, F, E], [T, T, T, F, T, F, F, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4736 trivial)

theorem z_4738 : le (tf [T, T, T, F, T, F, F, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, F, E, E, F, T] [([T, T, T, F, T, F, F, F, E, T, F, E, E, F, T], [T, T, T, F, T, F, F, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4735 trivial)

theorem z_4739 : le (tf [T, T, T, F, T, F, F, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, F, T, F, E] [([T, T, T, F, T, F, F, F, E, T, E, F, T, F, E], [T, T, T, F, T, F, F, F, E, T, F, E, T, F, E]), ([T, T, T, F, T, F, F, F, T, E, E, F, E, F, T], [T, T, T, F, T, F, F, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4736 (And.intro z_4738 trivial))

theorem z_4740 : le (tf [T, T, T, F, T, F, F, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, T, F, E, E, F] [([T, T, T, F, T, F, F, F, E, T, T, F, E, E, F], [T, T, T, F, T, F, F, F, E, T, T, F, E, F, E]), ([T, T, T, F, T, F, F, F, T, E, E, F, T, E, F], [T, T, T, F, T, F, F, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4737 (And.intro z_4739 trivial))

theorem z_4741 : le (tf [T, T, T, F, T, F, F, F, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, F, E, T, T, E, F] [([T, T, T, F, T, F, F, F, E, F, E, T, E, T, F], [T, T, T, F, T, F, F, F, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4687 trivial)

theorem z_4742 : le (tf [T, T, T, F, T, F, F, F, F, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, F, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4743 : le (tf [T, T, T, F, T, F, F, F, F, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, F, E, T, E, T] [([T, T, T, F, T, F, F, F, F, E, F, E, E, T, T], [T, T, T, F, T, F, F, F, F, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4742 trivial)

theorem z_4744 : le (tf [T, T, T, F, T, F, F, F, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, E, T, F, E, E, T] [([T, T, T, F, T, F, F, F, F, E, E, F, T, E, T], [T, T, T, F, T, F, F, F, F, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4743 trivial)

theorem z_4745 : le (tf [T, T, T, F, T, F, F, F, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, F, T, E, E, F, E, T] [([T, T, T, F, T, F, F, F, F, E, T, E, F, E, T], [T, T, T, F, T, F, F, F, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4744 trivial)

theorem z_4746 : le (tf [T, T, T, F, T, F, F, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, F, T, E] [([T, T, T, F, T, F, F, F, E, E, F, T, F, T, E], [T, T, T, F, T, F, F, F, E, F, E, T, F, T, E]), ([T, T, T, F, T, F, F, F, E, T, F, E, F, E, T], [T, T, T, F, T, F, F, F, F, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4687 (And.intro z_4745 trivial))

theorem z_4747 : le (tf [T, T, T, F, T, F, F, F, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, E, T, E, F] [([T, T, T, F, T, F, F, F, E, E, F, T, T, E, F], [T, T, T, F, T, F, F, F, E, F, E, T, T, E, F]), ([T, T, T, F, T, F, F, F, E, T, F, E, E, T, F], [T, T, T, F, T, F, F, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4741 (And.intro z_4746 trivial))

theorem z_4748 : le (tf [T, T, T, F, T, F, F, F, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, T, F, E, E, F] [([T, T, T, F, T, F, F, F, E, T, E, F, T, E, F], [T, T, T, F, T, F, F, F, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4747 trivial)

theorem z_4749 : le (tf [T, T, T, F, T, F, F, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, F, E, E, T, F] [([T, T, T, F, T, F, F, F, E, T, F, E, E, T, F], [T, T, T, F, T, F, F, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4746 trivial)

theorem z_4750 : le (tf [T, T, T, F, T, F, F, F, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, F, T, E, F] [([T, T, T, F, T, F, F, F, E, T, E, F, T, E, F], [T, T, T, F, T, F, F, F, E, T, F, E, T, E, F]), ([T, T, T, F, T, F, F, F, T, E, E, F, E, T, F], [T, T, T, F, T, F, F, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4747 (And.intro z_4749 trivial))

theorem z_4751 : le (tf [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F] [([T, T, T, F, T, F, F, F, E, T, F, E, T, E, F], [T, T, T, F, T, F, F, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4736 trivial)

theorem z_4752 : le (tf [T, T, T, F, T, F, F, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, T, E, F, E, F] [([T, T, T, F, T, F, F, F, E, T, E, T, F, E, F], [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4751 trivial)

theorem z_4753 : le (tf [T, T, T, F, T, F, F, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, F, E, T, F] [([T, T, T, F, T, F, F, F, E, T, E, F, E, T, F], [T, T, T, F, T, F, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4636 trivial)

theorem z_4754 : le (tf [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, T, F, E, F] [([T, T, T, F, T, F, F, F, E, T, E, T, F, E, F], [T, T, T, F, T, F, F, F, E, T, F, T, E, E, F]), ([T, T, T, F, T, F, F, F, T, E, E, E, F, T, F], [T, T, T, F, T, F, F, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4751 (And.intro z_4753 trivial))

theorem z_4755 : le (tf [T, T, T, F, T, F, F, F, E, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, T, T, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4756 : le (tf [T, T, T, F, T, F, F, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, F, E, T, F] [([T, T, T, F, T, F, F, F, E, E, T, F, E, T, F], [T, T, T, F, T, F, F, F, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4688 trivial)

theorem z_4757 : le (tf [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F] [([T, T, T, F, T, F, F, F, E, E, T, T, F, E, F], [T, T, T, F, T, F, F, F, E, E, T, T, F, F, E]), ([T, T, T, F, T, F, F, F, E, T, E, E, F, T, F], [T, T, T, F, T, F, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4755 (And.intro z_4756 trivial))

theorem z_4758 : le (tf [T, T, T, F, T, F, F, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, T, E, E, F, F] [([T, T, T, F, T, F, F, F, E, T, E, T, E, F, F], [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 trivial)

theorem z_4759 : le (tf [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F] [([T, T, T, F, T, F, F, F, E, T, E, T, E, F, F], [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F]), ([T, T, T, F, T, F, F, F, T, E, E, E, T, F, F], [T, T, T, F, T, F, F, F, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 (And.intro z_4750 trivial))

theorem z_4760 : le (tf [T, T, T, F, T, F, F, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, T, E, E, E, F, T, F] [([T, T, T, F, T, F, F, F, E, T, E, E, F, T, F], [T, T, T, F, T, F, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4756 trivial)

theorem z_4761 : le (tf [T, T, T, F, T, F, F, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, E, T, T, F, E, F] [([T, T, T, F, T, F, F, F, E, E, T, E, F, T, F], [T, T, T, F, T, F, F, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3643 trivial)

theorem z_4762 : le (tf [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F] [([T, T, T, F, T, F, F, F, E, E, T, T, E, F, F], [T, T, T, F, T, F, F, F, E, E, T, T, F, E, F]), ([T, T, T, F, T, F, F, F, E, T, E, E, T, F, F], [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4761 (And.intro z_4637 trivial))

theorem z_4763 : le (tf [T, T, T, F, T, F, F, E, E, F, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, E, F, T, T, E, F, F] [([T, T, T, F, T, F, F, E, E, F, T, E, T, F, F], [T, T, T, F, T, F, F, E, F, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4694 trivial)

theorem z_4764 : le (tf [T, T, T, F, T, F, F, E, T, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, T, E, F, E, T, F, F] [([T, T, T, F, T, F, F, E, E, T, F, E, T, F, F], [T, T, T, F, T, F, F, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3645 trivial)

theorem z_4765 : le (tf [T, T, T, F, T, F, F, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, F, E, T, E, E, F, T, F] [([T, T, T, F, T, F, F, F, E, E, T, E, F, T, F], [T, T, T, F, T, F, F, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3643 trivial)

theorem z_4766 : le (tf [T, T, T, F, T, F, F, E, E, E, T, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, E, E, T, T, F, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4767 : le (tf [T, T, T, F, T, F, E, E, E, F, T, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, E, E, F, T, T, F, F, F] [([T, T, T, F, E, F, T, E, E, F, T, T, F, F, F], [T, T, T, F, F, E, T, E, E, F, T, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1107 trivial)

theorem z_4768 : le (tf [T, T, T, F, T, E, F, E, E, F, T, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, E, F, E, E, F, T, T, F, F, F] [([T, T, T, F, E, T, F, E, E, F, T, T, F, F, F], [T, T, T, F, E, T, F, E, F, E, T, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1226 trivial)

theorem z_4769 : le (tf [T, T, T, F, T, E, E, F, T, F, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, E, E, F, T, F, E, T, F, F, F] [([T, T, T, F, E, T, E, F, T, F, E, T, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F]), ([T, T, T, F, T, E, E, F, E, F, T, T, F, F, F], [T, T, T, F, T, E, F, E, E, F, T, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1227 (And.intro z_4768 trivial))

theorem z_4770 : le (tf [T, T, T, F, T, F, F, T, F, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4771 : le (tf [T, T, T, F, T, F, F, T, F, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, F, E, T, E] [([T, T, T, F, T, F, F, T, F, F, E, F, E, E, T], [T, T, T, F, T, F, F, T, F, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4770 trivial)

theorem z_4772 : le (tf [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E] [([T, T, T, F, T, F, F, T, F, F, E, E, F, T, E], [T, T, T, F, T, F, F, T, F, F, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4771 trivial)

theorem z_4773 : le (tf [T, T, T, F, T, F, F, T, F, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, T, E, E, F, E] [([T, T, T, F, T, F, F, T, F, F, E, T, E, F, E], [T, T, T, F, T, F, F, T, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4772 trivial)

theorem z_4774 : le (tf [T, T, T, F, T, F, F, T, F, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4775 : le (tf [T, T, T, F, T, F, F, T, F, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, E, F, T, E] [([T, T, T, F, T, F, F, T, F, F, E, E, F, E, T], [T, T, T, F, T, F, F, T, F, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4774 trivial)

theorem z_4776 : le (tf [T, T, T, F, T, F, F, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4777 : le (tf [T, T, T, F, T, F, F, T, F, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, E, T, F, E] [([T, T, T, F, T, F, F, T, F, F, E, E, E, F, T], [T, T, T, F, T, F, F, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4776 trivial)

theorem z_4778 : le (tf [T, T, T, F, T, F, F, T, F, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, F, E, T, E, E, F] [([T, T, T, F, T, F, F, T, F, F, E, E, T, E, F], [T, T, T, F, T, F, F, T, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4777 trivial)

theorem z_4779 : le (tf [T, T, T, F, T, F, F, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, T, T, F, E, E, F] [([T, T, T, F, T, F, F, E, F, T, E, F, T, E, F], [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4637 trivial)

theorem z_4780 : le (tf [T, T, T, F, T, F, F, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, F, E, E, T, F] [([T, T, T, F, T, F, F, E, F, T, F, E, E, T, F], [T, T, T, F, T, F, F, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4636 trivial)

theorem z_4781 : le (tf [T, T, T, F, T, F, F, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, F, T, E, F] [([T, T, T, F, T, F, F, E, F, T, E, F, T, E, F], [T, T, T, F, T, F, F, F, E, T, E, F, T, E, F]), ([T, T, T, F, T, F, F, T, F, E, E, F, E, T, F], [T, T, T, F, T, F, F, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4637 (And.intro z_4780 trivial))

theorem z_4782 : le (tf [T, T, T, F, T, F, F, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, T, T, E, F, E, F] [([T, T, T, F, T, F, F, E, F, T, E, T, F, E, F], [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 trivial)

theorem z_4783 : le (tf [T, T, T, F, T, F, F, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, F, E, T, F] [([T, T, T, F, T, F, F, E, F, T, E, F, E, T, F], [T, T, T, F, T, F, F, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4756 trivial)

theorem z_4784 : le (tf [T, T, T, F, T, F, F, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, T, F, E, F] [([T, T, T, F, T, F, F, E, F, T, E, T, F, E, F], [T, T, T, F, T, F, F, F, E, T, E, T, F, E, F]), ([T, T, T, F, T, F, F, T, F, E, E, E, F, T, F], [T, T, T, F, T, F, F, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 (And.intro z_4783 trivial))

theorem z_4785 : le (tf [T, T, T, F, T, F, F, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, E, F, T, T, E, E, F, F] [([T, T, T, F, T, F, F, E, F, T, E, T, E, F, F], [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4762 trivial)

theorem z_4786 : le (tf [T, T, T, F, T, F, F, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, T, E, F, F] [([T, T, T, F, T, F, F, E, F, T, E, T, E, F, F], [T, T, T, F, T, F, F, F, E, T, E, T, E, F, F]), ([T, T, T, F, T, F, F, T, F, E, E, E, T, F, F], [T, T, T, F, T, F, F, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4762 (And.intro z_4781 trivial))

theorem z_4787 : le (tf [T, T, T, F, T, F, F, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, F, E, E, E, T, F, F] [([T, T, T, F, T, F, F, E, F, T, E, E, T, F, F], [T, T, T, F, T, F, F, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4691 trivial)

theorem z_4788 : le (tf [T, T, T, F, T, F, F, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, E, F, E, T, E, F, F] [([T, T, T, F, T, F, F, E, T, F, E, T, E, F, F], [T, T, T, F, T, F, F, F, T, E, E, T, E, F, F]), ([T, T, T, F, T, F, F, T, E, F, E, E, T, F, F], [T, T, T, F, T, F, F, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4759 (And.intro z_4787 trivial))

theorem z_4789 : le (tf [T, T, T, F, T, F, F, T, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, F, T, E, E, E, F, T, F, F] [([T, T, T, F, T, F, F, E, T, E, E, F, T, F, F], [T, T, T, F, T, F, F, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4764 trivial)

theorem z_4790 : le (tf [E, F, T, T, T, F, T, T, F, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, T, T, F, E, F, E, T, F, F] [([E, F, T, T, T, F, T, E, F, T, F, E, T, F, F], [E, F, T, T, T, F, T, F, E, T, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2570 trivial)

theorem z_4791 : le (tf [E, F, T, T, T, F, T, T, F, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, T, T, F, E, T, F, E, F, F] [([E, F, T, T, T, F, T, E, F, T, T, F, E, F, F], [E, F, T, T, T, F, T, F, E, T, T, F, E, F, F]), ([E, F, T, T, T, F, T, T, F, E, E, F, T, F, F], [E, F, T, T, T, F, T, T, F, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2571 (And.intro z_4790 trivial))

theorem z_4792 : le (tf [F, E, F, E, T, T, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, T, T, F, T, T, F, F, E, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4793 : le (tf [F, E, T, F, E, T, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, T, T, F, T, T, F, F, E, F] [([F, E, E, F, T, T, T, T, F, T, T, F, F, E, F], [F, E, F, E, T, T, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4792 trivial)

theorem z_4794 : le (tf [F, E, T, T, F, E, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, T, F, T, T, F, F, E, F] [([F, E, T, E, F, T, T, T, F, T, T, F, F, E, F], [F, E, T, F, E, T, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4793 trivial)

theorem z_4795 : le (tf [F, E, T, T, T, F, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, E, T, F, T, T, F, F, E, F] [([F, E, T, T, E, F, T, T, F, T, T, F, F, E, F], [F, E, T, T, F, E, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4794 trivial)

theorem z_4796 : le (tf [T, F, E, F, E, T, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, T, F, T, T, F, F, E, F] [([E, F, T, F, E, T, T, T, F, T, T, F, F, E, F], [F, E, T, F, E, T, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4793 trivial)

theorem z_4797 : le (tf [T, F, E, T, F, E, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, T, F, T, T, F, F, E, F] [([E, F, T, T, F, E, T, T, F, T, T, F, F, E, F], [F, E, T, T, F, E, T, T, F, T, T, F, F, E, F]), ([T, F, E, E, F, T, T, T, F, T, T, F, F, E, F], [T, F, E, F, E, T, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4794 (And.intro z_4796 trivial))

theorem z_4798 : le (tf [T, F, E, T, T, F, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, T, F, T, T, F, F, E, F] [([E, F, T, T, T, F, E, T, F, T, T, F, F, E, F], [F, E, T, T, T, F, E, T, F, T, T, F, F, E, F]), ([T, F, E, T, E, F, T, T, F, T, T, F, F, E, F], [T, F, E, T, F, E, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4795 (And.intro z_4797 trivial))

theorem z_4799 : le (tf [T, F, E, T, T, F, T, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, E, F, T, T, F, E, F, F] [([E, F, T, T, T, F, T, E, F, T, T, F, E, F, F], [E, F, T, T, T, F, T, F, E, T, T, F, E, F, F]), ([T, F, E, T, T, F, E, T, F, T, T, F, E, F, F], [T, F, E, T, T, F, E, T, F, T, T, F, F, E, F]), ([T, F, E, T, T, F, T, E, F, T, E, F, T, F, F], [T, F, E, T, T, F, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2571 (And.intro z_4798 (And.intro z_2733 trivial)))

theorem z_4800 : le (tf [F, E, T, T, T, F, F, E, T, T, F, T, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, T, T, F, T, F, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4801 : le (tf [F, E, T, T, T, F, F, F, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, F, E, T, T, F, E, T, F] [([F, E, T, T, T, F, F, F, E, T, E, F, T, T, F], [F, E, T, T, T, F, F, F, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2521 trivial)

theorem z_4802 : le (tf [F, E, T, T, T, F, F, T, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, T, F, E, F, E, T, T, F] [([F, E, T, T, T, F, F, E, F, T, F, E, T, T, F], [F, E, T, T, T, F, F, F, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2521 trivial)

theorem z_4803 : le (tf [F, E, T, T, T, F, F, T, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, T, F, E, T, F, E, T, F] [([F, E, T, T, T, F, F, E, F, T, T, F, E, T, F], [F, E, T, T, T, F, F, F, E, T, T, F, E, T, F]), ([F, E, T, T, T, F, F, T, F, E, E, F, T, T, F], [F, E, T, T, T, F, F, T, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4801 (And.intro z_4802 trivial))

theorem z_4804 : le (tf [F, E, T, T, T, F, F, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, T, F, T, E, E, F, T, F] [([F, E, T, T, T, F, F, T, F, E, T, E, F, T, F], [F, E, T, T, T, F, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4803 trivial)

theorem z_4805 : le (tf [F, E, T, T, T, F, F, T, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, T, E, T, F, T, F, E, F] [([F, E, T, T, T, F, F, E, T, T, F, T, F, E, F], [F, E, T, T, T, F, F, E, T, T, F, T, F, F, E]), ([F, E, T, T, T, F, F, T, E, T, F, E, F, T, F], [F, E, T, T, T, F, F, T, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4800 (And.intro z_4804 trivial))

theorem z_4806 : le (tf [F, E, T, T, T, F, F, E, F, E, T, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, F, E, T, T, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4807 : le (tf [F, E, T, T, T, F, F, E, T, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, T, F, E, T, F, T, F] [([F, E, T, T, T, F, F, E, E, F, T, T, F, T, F], [F, E, T, T, T, F, F, E, F, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4806 trivial)

theorem z_4808 : le (tf [F, E, T, T, T, F, F, E, T, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, T, T, F, E, F, T, F] [([F, E, T, T, T, F, F, E, T, E, F, T, F, T, F], [F, E, T, T, T, F, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4807 trivial)

theorem z_4809 : le (tf [F, E, T, T, T, F, T, F, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, F, E, F, E, T, F, T, F] [([F, E, T, T, T, F, E, F, T, F, E, T, F, T, F], [F, E, T, T, T, F, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4807 trivial)

theorem z_4810 : le (tf [F, E, T, T, T, F, T, F, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, F, E, T, F, E, F, T, F] [([F, E, T, T, T, F, E, F, T, T, F, E, F, T, F], [F, E, T, T, T, F, F, E, T, T, F, E, F, T, F]), ([F, E, T, T, T, F, T, F, E, E, F, T, F, T, F], [F, E, T, T, T, F, T, F, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4808 (And.intro z_4809 trivial))

theorem z_4811 : le (tf [F, E, T, T, T, F, T, E, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, E, F, T, F, T, F, E, F] [([F, E, T, T, T, F, E, T, F, T, F, T, F, E, F], [F, E, T, T, T, F, F, T, E, T, F, T, F, E, F]), ([F, E, T, T, T, F, T, E, F, T, F, E, F, T, F], [F, E, T, T, T, F, T, F, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4805 (And.intro z_4810 trivial))

theorem z_4812 : le (tf [F, E, T, T, T, F, T, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, T, F, F, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4813 : le (tf [F, E, T, T, T, F, T, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, T, F, E, F, T, E, F, F] [([F, E, T, T, T, F, T, E, F, T, F, T, E, F, F], [F, E, T, T, T, F, T, E, F, T, F, T, F, E, F]), ([F, E, T, T, T, F, T, T, F, E, F, E, T, F, F], [F, E, T, T, T, F, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4811 (And.intro z_4812 trivial))

theorem z_4814 : le (tf [T, F, E, T, T, F, F, E, T, T, F, T, F, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, T, T, F, T, F, F, E] [([E, F, T, T, T, F, F, E, T, T, F, T, F, F, E], [F, E, T, T, T, F, F, E, T, T, F, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4800 trivial)

theorem z_4815 : le (tf [T, F, E, T, T, F, F, F, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, F, E, T, T, F, E, T, F] [([E, F, T, T, T, F, F, F, E, T, T, F, E, T, F], [F, E, T, T, T, F, F, F, E, T, T, F, E, T, F]), ([T, F, E, T, T, F, F, F, E, T, E, F, T, T, F], [T, F, E, T, T, F, F, F, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4801 (And.intro z_2532 trivial))

theorem z_4816 : le (tf [T, F, E, T, T, F, F, T, F, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, T, F, E, F, E, T, T, F] [([E, F, T, T, T, F, F, T, F, E, F, E, T, T, F], [F, E, T, T, T, F, F, T, F, E, F, E, T, T, F]), ([T, F, E, T, T, F, F, E, F, T, F, E, T, T, F], [T, F, E, T, T, F, F, F, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4802 (And.intro z_2532 trivial))

theorem z_4817 : le (tf [T, F, E, T, T, F, F, T, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, T, F, E, T, F, E, T, F] [([E, F, T, T, T, F, F, T, F, E, T, F, E, T, F], [F, E, T, T, T, F, F, T, F, E, T, F, E, T, F]), ([T, F, E, T, T, F, F, E, F, T, T, F, E, T, F], [T, F, E, T, T, F, F, F, E, T, T, F, E, T, F]), ([T, F, E, T, T, F, F, T, F, E, E, F, T, T, F], [T, F, E, T, T, F, F, T, F, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4803 (And.intro z_4815 (And.intro z_4816 trivial)))

theorem z_4818 : le (tf [T, F, E, T, T, F, F, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, T, F, T, E, E, F, T, F] [([E, F, T, T, T, F, F, T, F, T, E, E, F, T, F], [F, E, T, T, T, F, F, T, F, T, E, E, F, T, F]), ([T, F, E, T, T, F, F, T, F, E, T, E, F, T, F], [T, F, E, T, T, F, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4804 (And.intro z_4817 trivial))

theorem z_4819 : le (tf [T, F, E, T, T, F, F, T, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, T, E, T, F, T, F, E, F] [([E, F, T, T, T, F, F, T, E, T, F, T, F, E, F], [F, E, T, T, T, F, F, T, E, T, F, T, F, E, F]), ([T, F, E, T, T, F, F, E, T, T, F, T, F, E, F], [T, F, E, T, T, F, F, E, T, T, F, T, F, F, E]), ([T, F, E, T, T, F, F, T, E, T, F, E, F, T, F], [T, F, E, T, T, F, F, T, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4805 (And.intro z_4814 (And.intro z_4818 trivial)))

theorem z_4820 : le (tf [T, F, E, T, T, F, F, E, F, E, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, F, E, T, T, F, T, F] [([E, F, T, T, T, F, F, E, F, E, T, T, F, T, F], [F, E, T, T, T, F, F, E, F, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4806 trivial)

theorem z_4821 : le (tf [T, F, E, T, T, F, F, E, T, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, T, F, E, T, F, T, F] [([E, F, T, T, T, F, F, E, T, F, E, T, F, T, F], [F, E, T, T, T, F, F, E, T, F, E, T, F, T, F]), ([T, F, E, T, T, F, F, E, E, F, T, T, F, T, F], [T, F, E, T, T, F, F, E, F, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4807 (And.intro z_4820 trivial))

theorem z_4822 : le (tf [T, F, E, T, T, F, F, E, T, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, T, T, F, E, F, T, F] [([E, F, T, T, T, F, F, E, T, T, F, E, F, T, F], [F, E, T, T, T, F, F, E, T, T, F, E, F, T, F]), ([T, F, E, T, T, F, F, E, T, E, F, T, F, T, F], [T, F, E, T, T, F, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4808 (And.intro z_4821 trivial))

theorem z_4823 : le (tf [T, F, E, T, T, F, T, F, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, E, F, E, T, F, T, F] [([E, F, T, T, T, F, T, F, E, F, E, T, F, T, F], [F, E, T, T, T, F, T, F, E, F, E, T, F, T, F]), ([T, F, E, T, T, F, E, F, T, F, E, T, F, T, F], [T, F, E, T, T, F, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4809 (And.intro z_4821 trivial))

theorem z_4824 : le (tf [T, F, E, T, T, F, T, F, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, E, T, F, E, F, T, F] [([E, F, T, T, T, F, T, F, E, T, F, E, F, T, F], [F, E, T, T, T, F, T, F, E, T, F, E, F, T, F]), ([T, F, E, T, T, F, E, F, T, T, F, E, F, T, F], [T, F, E, T, T, F, F, E, T, T, F, E, F, T, F]), ([T, F, E, T, T, F, T, F, E, E, F, T, F, T, F], [T, F, E, T, T, F, T, F, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4810 (And.intro z_4822 (And.intro z_4823 trivial)))

theorem z_4825 : le (tf [T, F, E, T, T, F, T, E, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, E, F, T, F, T, F, E, F] [([E, F, T, T, T, F, T, E, F, T, F, T, F, E, F], [F, E, T, T, T, F, T, E, F, T, F, T, F, E, F]), ([T, F, E, T, T, F, E, T, F, T, F, T, F, E, F], [T, F, E, T, T, F, F, T, E, T, F, T, F, E, F]), ([T, F, E, T, T, F, T, E, F, T, F, E, F, T, F], [T, F, E, T, T, F, T, F, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4811 (And.intro z_4819 (And.intro z_4824 trivial)))

theorem z_4826 : le (tf [T, F, E, T, T, F, T, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, T, F, F, E, E, T, F, F] [([E, F, T, T, T, F, T, T, F, F, E, E, T, F, F], [F, E, T, T, T, F, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4812 trivial)

theorem z_4827 : le (tf [T, F, E, T, T, F, T, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, T, F, E, F, T, E, F, F] [([E, F, T, T, T, F, T, T, F, E, F, T, E, F, F], [F, E, T, T, T, F, T, T, F, E, F, T, E, F, F]), ([T, F, E, T, T, F, T, E, F, T, F, T, E, F, F], [T, F, E, T, T, F, T, E, F, T, F, T, F, E, F]), ([T, F, E, T, T, F, T, T, F, E, F, E, T, F, F], [T, F, E, T, T, F, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4813 (And.intro z_4825 (And.intro z_4826 trivial)))

theorem z_4828 : le (tf [T, F, E, T, T, F, T, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, T, F, E, T, E, F, F, F] [([E, F, T, T, T, F, T, T, F, E, T, E, F, F, F], [E, F, T, T, T, F, T, T, F, E, T, F, E, F, F]), ([T, F, E, T, T, F, T, E, F, T, T, E, F, F, F], [T, F, E, T, T, F, T, E, F, T, T, F, E, F, F]), ([T, F, E, T, T, F, T, T, F, E, E, T, F, F, F], [T, F, E, T, T, F, T, T, F, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4791 (And.intro z_4799 (And.intro z_4827 trivial)))

theorem z_4829 : le (tf [T, T, F, E, F, E, T, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, T, F, T, T, F, F, E, F] [([T, E, F, T, F, E, T, T, F, T, T, F, F, E, F], [T, F, E, T, F, E, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4797 trivial)

theorem z_4830 : le (tf [T, T, F, E, T, F, E, T, F, T, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, T, F, T, T, F, F, E, F] [([T, E, F, T, T, F, E, T, F, T, T, F, F, E, F], [T, F, E, T, T, F, E, T, F, T, T, F, F, E, F]), ([T, T, F, E, E, F, T, T, F, T, T, F, F, E, F], [T, T, F, E, F, E, T, T, F, T, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4798 (And.intro z_4829 trivial))

theorem z_4831 : le (tf [T, T, F, E, T, F, T, E, F, T, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, E, F, T, T, F, E, F, F] [([T, E, F, T, T, F, T, E, F, T, T, F, E, F, F], [T, F, E, T, T, F, T, E, F, T, T, F, E, F, F]), ([T, T, F, E, T, F, E, T, F, T, T, F, E, F, F], [T, T, F, E, T, F, E, T, F, T, T, F, F, E, F]), ([T, T, F, E, T, F, T, E, F, T, E, F, T, F, F], [T, T, F, E, T, F, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4799 (And.intro z_4830 (And.intro z_3302 trivial)))

theorem z_4832 : le (tf [T, T, F, F, E, T, F, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, F, T, E, E, F, T, F] [([T, T, F, F, E, T, F, T, F, E, T, E, F, T, F], [T, T, F, F, E, T, F, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4011 trivial)

theorem z_4833 : le (tf [T, T, F, F, E, T, F, T, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, T, E, T, F, T, F, E, F] [([T, T, F, F, E, T, F, E, T, T, F, T, F, E, F], [T, T, F, F, E, T, F, E, T, T, F, T, F, F, E]), ([T, T, F, F, E, T, F, T, E, T, F, E, F, T, F], [T, T, F, F, E, T, F, T, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3305 (And.intro z_4832 trivial))

theorem z_4834 : le (tf [T, T, F, F, E, F, T, T, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, T, E, F, E, T, F, T, F] [([T, T, F, F, E, F, T, E, T, F, E, T, F, T, F], [T, T, F, F, E, F, T, F, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3311 trivial)

theorem z_4835 : le (tf [T, T, F, F, T, F, E, T, E, E, F, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, T, E, E, F, T, F, T, F] [([T, T, F, F, E, F, T, T, E, E, F, T, F, T, F], [T, T, F, F, E, F, T, T, E, F, E, T, F, T, F]), ([T, T, F, F, T, F, E, E, T, E, F, T, F, T, F], [T, T, F, F, T, F, E, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4834 (And.intro z_3316 trivial))

theorem z_4836 : le (tf [T, T, F, F, T, E, F, T, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, T, E, T, F, E, F, T, F] [([T, T, F, F, E, T, F, T, E, T, F, E, F, T, F], [T, T, F, F, E, T, F, T, F, T, E, E, F, T, F]), ([T, T, F, F, T, E, F, E, T, T, F, E, F, T, F], [T, T, F, F, T, F, E, E, T, T, F, E, F, T, F]), ([T, T, F, F, T, E, F, T, E, E, F, T, F, T, F], [T, T, F, F, T, F, E, T, E, E, F, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4832 (And.intro z_3317 (And.intro z_4835 trivial)))

theorem z_4837 : le (tf [T, T, F, F, T, E, E, T, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, T, F, T, F, T, F, E, F] [([T, T, F, F, E, T, E, T, F, T, F, T, F, E, F], [T, T, F, F, E, T, F, T, E, T, F, T, F, E, F]), ([T, T, F, F, T, E, E, T, F, T, F, E, F, T, F], [T, T, F, F, T, E, F, T, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4833 (And.intro z_4836 trivial))

theorem z_4838 : le (tf [T, T, F, F, F, E, E, T, E, F, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, F, T, T, F, T, F] [([T, T, F, F, F, E, E, E, T, F, T, T, F, T, F], [T, T, F, F, F, E, E, F, T, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3313 trivial)

theorem z_4839 : le (tf [T, T, F, F, E, F, E, T, T, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, T, F, E, T, F, T, F] [([T, T, F, F, E, F, E, T, E, F, T, T, F, T, F], [T, T, F, F, F, E, E, T, E, F, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4838 trivial)

theorem z_4840 : le (tf [T, T, F, F, E, F, E, T, T, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, T, T, F, E, F, T, F] [([T, T, F, F, E, F, E, T, T, E, F, T, F, T, F], [T, T, F, F, E, F, E, T, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4839 trivial)

theorem z_4841 : le (tf [T, T, F, F, F, E, E, E, F, T, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, T, T, T, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4842 : le (tf [T, T, F, F, E, F, E, T, F, E, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, F, E, T, T, F, T, F] [([T, T, F, F, E, F, E, E, F, T, T, T, F, T, F], [T, T, F, F, F, E, E, E, F, T, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4841 trivial)

theorem z_4843 : le (tf [T, T, F, F, E, T, F, E, F, E, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, F, E, T, T, F, T, F] [([T, T, F, F, E, E, F, T, F, E, T, T, F, T, F], [T, T, F, F, E, F, E, T, F, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4842 trivial)

theorem z_4844 : le (tf [T, T, F, F, E, T, F, E, T, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, T, F, E, T, F, T, F] [([T, T, F, F, E, E, F, T, T, F, E, T, F, T, F], [T, T, F, F, E, F, E, T, T, F, E, T, F, T, F]), ([T, T, F, F, E, T, F, E, E, F, T, T, F, T, F], [T, T, F, F, E, T, F, E, F, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4839 (And.intro z_4843 trivial))

theorem z_4845 : le (tf [T, T, F, F, E, T, F, E, T, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, T, T, F, E, F, T, F] [([T, T, F, F, E, E, F, T, T, T, F, E, F, T, F], [T, T, F, F, E, F, E, T, T, T, F, E, F, T, F]), ([T, T, F, F, E, T, F, E, T, E, F, T, F, T, F], [T, T, F, F, E, T, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4840 (And.intro z_4844 trivial))

theorem z_4846 : le (tf [T, T, F, F, E, T, T, F, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, E, F, E, T, F, T, F] [([T, T, F, F, E, T, E, F, T, F, E, T, F, T, F], [T, T, F, F, E, T, F, E, T, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4844 trivial)

theorem z_4847 : le (tf [T, T, F, F, E, T, T, F, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, E, T, F, E, F, T, F] [([T, T, F, F, E, T, E, F, T, T, F, E, F, T, F], [T, T, F, F, E, T, F, E, T, T, F, E, F, T, F]), ([T, T, F, F, E, T, T, F, E, E, F, T, F, T, F], [T, T, F, F, E, T, T, F, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4845 (And.intro z_4846 trivial))

theorem z_4848 : le (tf [T, T, F, F, F, E, F, T, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, F, T, E, E, F, T, T, T, F] [([T, T, F, F, F, E, F, E, T, E, F, T, T, T, F], [T, T, F, F, F, F, E, E, T, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3132 trivial)

theorem z_4849 : le (tf [T, T, F, F, F, E, E, T, F, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, F, T, F, E, T, T, F] [([T, T, F, F, F, E, E, T, F, E, F, T, T, T, F], [T, T, F, F, F, E, F, T, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4848 trivial)

theorem z_4850 : le (tf [T, T, F, F, E, F, E, T, F, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, F, T, F, T, E, T, F] [([T, T, F, F, E, F, E, T, F, T, F, E, T, T, F], [T, T, F, F, F, E, E, T, F, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4849 trivial)

theorem z_4851 : le (tf [T, T, F, F, E, F, T, E, F, T, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, F, T, E, T, F, T, F] [([T, T, F, F, E, F, E, T, F, T, E, T, F, T, F], [T, T, F, F, E, F, E, T, F, T, F, T, E, T, F]), ([T, T, F, F, E, F, T, E, F, E, T, T, F, T, F], [T, T, F, F, E, F, T, F, E, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4850 (And.intro z_3314 trivial))

theorem z_4852 : le (tf [T, T, F, F, T, F, E, E, E, T, F, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, E, E, T, F, T, F, T, F] [([T, T, F, F, E, F, T, E, E, T, F, T, F, T, F], [T, T, F, F, E, F, T, E, F, T, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4851 trivial)

theorem z_4853 : le (tf [T, T, F, F, T, E, F, E, T, E, F, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, T, E, F, T, F, T, F] [([T, T, F, F, E, T, F, E, T, E, F, T, F, T, F], [T, T, F, F, E, T, F, E, T, F, E, T, F, T, F]), ([T, T, F, F, T, E, F, E, E, T, F, T, F, T, F], [T, T, F, F, T, F, E, E, E, T, F, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4844 (And.intro z_4852 trivial))

theorem z_4854 : le (tf [T, T, F, F, T, E, T, F, E, E, F, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, T, F, E, E, F, T, F, T, F] [([T, T, F, F, E, T, T, F, E, E, F, T, F, T, F], [T, T, F, F, E, T, T, F, E, F, E, T, F, T, F]), ([T, T, F, F, T, E, E, F, T, E, F, T, F, T, F], [T, T, F, F, T, E, F, E, T, E, F, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4846 (And.intro z_4853 trivial))

theorem z_4855 : le (tf [T, T, F, F, T, E, T, E, F, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, T, E, F, T, F, E, F, T, F] [([T, T, F, F, E, T, T, E, F, T, F, E, F, T, F], [T, T, F, F, E, T, T, F, E, T, F, E, F, T, F]), ([T, T, F, F, T, E, E, T, F, T, F, E, F, T, F], [T, T, F, F, T, E, F, T, E, T, F, E, F, T, F]), ([T, T, F, F, T, E, T, E, F, E, F, T, F, T, F], [T, T, F, F, T, E, T, F, E, E, F, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4847 (And.intro z_4836 (And.intro z_4854 trivial)))

theorem z_4856 : le (tf [T, T, F, E, T, F, T, E, F, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, E, F, T, F, T, F, E, F] [([T, E, F, T, T, F, T, E, F, T, F, T, F, E, F], [T, F, E, T, T, F, T, E, F, T, F, T, F, E, F]), ([T, T, F, E, T, F, E, T, F, T, F, T, F, E, F], [T, T, F, F, T, E, E, T, F, T, F, T, F, E, F]), ([T, T, F, E, T, F, T, E, F, T, F, E, F, T, F], [T, T, F, F, T, E, T, E, F, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4825 (And.intro z_4837 (And.intro z_4855 trivial)))

theorem z_4857 : le (tf [T, T, F, E, T, F, T, T, F, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, T, F, F, E, E, T, F, F] [([T, E, F, T, T, F, T, T, F, F, E, E, T, F, F], [T, F, E, T, T, F, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4826 trivial)

theorem z_4858 : le (tf [T, T, F, E, T, F, T, T, F, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, T, F, E, F, T, E, F, F] [([T, E, F, T, T, F, T, T, F, E, F, T, E, F, F], [T, F, E, T, T, F, T, T, F, E, F, T, E, F, F]), ([T, T, F, E, T, F, T, E, F, T, F, T, E, F, F], [T, T, F, E, T, F, T, E, F, T, F, T, F, E, F]), ([T, T, F, E, T, F, T, T, F, E, F, E, T, F, F], [T, T, F, E, T, F, T, T, F, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4827 (And.intro z_4856 (And.intro z_4857 trivial)))

theorem z_4859 : le (tf [T, T, F, E, T, F, T, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, T, F, E, T, E, F, F, F] [([T, E, F, T, T, F, T, T, F, E, T, E, F, F, F], [T, F, E, T, T, F, T, T, F, E, T, E, F, F, F]), ([T, T, F, E, T, F, T, E, F, T, T, E, F, F, F], [T, T, F, E, T, F, T, E, F, T, T, F, E, F, F]), ([T, T, F, E, T, F, T, T, F, E, E, T, F, F, F], [T, T, F, E, T, F, T, T, F, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4828 (And.intro z_4831 (And.intro z_4858 trivial)))

theorem z_4860 : le (tf [T, T, T, F, F, E, T, E, F, T, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, E, F, T, T, E, F, F, F] [([T, T, T, F, F, E, E, T, F, T, T, E, F, F, F], [T, T, T, F, F, E, F, T, E, T, T, E, F, F, F]), ([T, T, T, F, F, E, T, E, F, T, E, T, F, F, F], [T, T, T, F, F, E, T, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4409 (And.intro z_1231 trivial))

theorem z_4861 : le (tf [T, T, T, F, E, F, T, T, F, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, T, T, F, E, T, E, F, F, F] [([T, T, E, F, T, F, T, T, F, E, T, E, F, F, F], [T, T, F, E, T, F, T, T, F, E, T, E, F, F, F]), ([T, T, T, F, E, F, T, E, F, T, T, E, F, F, F], [T, T, T, F, F, E, T, E, F, T, T, E, F, F, F]), ([T, T, T, F, E, F, T, T, F, E, E, T, F, F, F], [T, T, T, F, F, E, T, T, F, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4859 (And.intro z_4860 (And.intro z_1232 trivial)))

theorem z_4862 : le (tf [T, T, T, F, T, F, E, E, F, T, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, E, F, T, T, E, F, F, F] [([T, T, T, F, E, F, T, E, F, T, T, E, F, F, F], [T, T, T, F, F, E, T, E, F, T, T, E, F, F, F]), ([T, T, T, F, T, F, E, E, F, T, E, T, F, F, F], [T, T, T, F, T, F, E, E, F, T, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4860 (And.intro z_3650 trivial))

theorem z_4863 : le (tf [T, T, T, F, T, F, E, T, E, F, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, T, F, E, T, E, F, E, T, F, F, F] [([T, T, T, F, E, F, T, T, E, F, E, T, F, F, F], [T, T, T, F, E, F, T, T, F, E, E, T, F, F, F]), ([T, T, T, F, T, F, E, E, T, F, E, T, F, F, F], [T, T, T, F, T, F, E, F, T, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4709 (And.intro z_4729 trivial))

theorem z_4864 : le (tf [T, T, T, F, F, E, T, T, F, F, T, F, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, T, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4865 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4866 : le (tf [T, T, T, F, F, E, T, T, F, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, F, T, F, E] [([T, T, T, F, F, E, T, T, F, F, E, F, E, F, T], [T, T, T, F, F, E, T, T, F, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4865 trivial)

theorem z_4867 : le (tf [T, T, T, F, F, E, T, T, F, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4868 : le (tf [T, T, T, F, F, E, T, T, F, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, F, E, F, T, E, F] [([T, T, T, F, F, E, T, T, F, F, E, F, E, T, F], [T, T, T, F, F, E, T, T, F, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4867 trivial)

theorem z_4869 : le (tf [T, T, T, F, F, E, T, T, F, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, T, T, F, E, E, F, T, F, F] [([T, T, T, F, F, E, T, E, F, T, E, F, T, F, F], [T, T, T, F, F, E, T, F, E, T, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1389 trivial)

theorem n_0 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_78)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_1 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, F, E, F, E, E] [T, T, T, T, F, T, F, T, F, F, F, F, E, E, E] (by decide +kernel) n_0) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_2 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, F, E, E, F, E] [T, T, T, T, F, T, F, T, F, F, F, E, F, E, E] (by decide +kernel) n_1) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_3 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, F, E, E, E, F] [T, T, T, T, F, T, F, T, F, F, F, E, E, F, E] (by decide +kernel) n_2) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_4 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, E, F, E, E, F] [T, T, T, T, F, T, F, T, F, F, F, E, E, E, F] (by decide +kernel) n_3) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_5 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, E, E, F, E, F] [T, T, T, T, F, T, F, T, F, F, E, F, E, E, F] (by decide +kernel) n_4) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_6 : UpperZero (tf [T, T, T, T, F, T, F, T, F, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, F, E, E, E, F, F] [T, T, T, T, F, T, F, T, F, F, E, E, F, E, F] (by decide +kernel) n_5) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_7 : UpperZero (tf [T, T, T, T, F, T, F, T, F, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, E, F, E, E, F, F] [T, T, T, T, F, T, F, T, F, F, E, E, E, F, F] (by decide +kernel) n_6) [[T, T, T, T, F, T, F, E, F, T, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_99 trivial)
    trivial

theorem n_8 : UpperZero (tf [T, T, T, T, F, T, F, T, F, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, E, E, F, E, F, F] [T, T, T, T, F, T, F, T, F, E, F, E, E, F, F] (by decide +kernel) n_7) [[T, T, T, T, F, T, F, E, F, T, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_126 trivial)
    trivial

theorem n_9 : UpperZero (tf [T, T, T, T, F, T, F, T, F, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, F, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, F, E, E, E, F, F, F] [T, T, T, T, F, T, F, T, F, E, E, F, E, F, F] (by decide +kernel) n_8) [[T, T, T, T, F, T, F, E, F, T, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_134 trivial)
    trivial

theorem n_10 : UpperZero (tf [T, T, T, T, F, T, F, T, E, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, E, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, E, F, E, E, F, F, F] [T, T, T, T, F, T, F, T, F, E, E, E, F, F, F] (by decide +kernel) n_9) [[T, T, T, T, F, T, F, E, T, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_149 trivial)
    trivial

theorem n_11 : UpperZero (tf [T, T, T, T, F, T, F, T, E, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, E, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, E, E, F, E, F, F, F] [T, T, T, T, F, T, F, T, E, F, E, E, F, F, F] (by decide +kernel) n_10) [[T, T, T, T, F, T, F, E, T, E, F, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_151 trivial)
    trivial

theorem n_12 : UpperZero (tf [T, T, T, T, F, T, F, T, E, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, T, E, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, T, E, E, E, F, F, F, F] [T, T, T, T, F, T, F, T, E, E, F, E, F, F, F] (by decide +kernel) n_11) [[T, T, T, T, F, T, F, E, T, E, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_159 trivial)
    trivial

theorem n_13 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_161)) [[E, F, T, T, T, T, T, T, F, F, F, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_165 trivial)
    trivial

theorem n_14 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_162)) [] [([T, E, F, T, T, T, T, T, F, F, F, F, F, E, E], [T, F, E, T, T, T, T, T, F, F, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_13 trivial)

theorem n_15 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_163)) [] [([T, T, E, F, T, T, T, T, F, F, F, F, F, E, E], [T, T, F, E, T, T, T, T, F, F, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_14 trivial)

theorem n_16 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_164)) [] [([T, T, T, E, F, T, T, T, F, F, F, F, F, E, E], [T, T, T, F, E, T, T, T, F, F, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_15 trivial)

theorem n_17 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, F, F, E, F, E] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, F, F, E, F, E] [T, T, T, T, F, E, T, T, F, F, F, F, F, E, E] (by decide +kernel) n_16) [[T, T, T, E, F, T, T, T, F, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_167 trivial)
    trivial

theorem n_18 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, F, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, F, F, E, E, F] [T, T, T, T, F, E, T, T, F, F, F, F, E, F, E] (by decide +kernel) n_17) [[T, T, T, E, F, T, T, T, F, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_171 trivial)
    trivial

theorem n_19 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, F, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, F, E, F, E, F] [T, T, T, T, F, E, T, T, F, F, F, F, E, E, F] (by decide +kernel) n_18) [[T, T, T, E, F, T, T, T, F, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_176 trivial)
    trivial

theorem n_20 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, F, E, E, F, F] [T, T, T, T, F, E, T, T, F, F, F, E, F, E, F] (by decide +kernel) n_19) [[T, T, T, E, F, T, T, T, F, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_181 trivial)
    trivial

theorem n_21 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, E, F, E, F, F] [T, T, T, T, F, E, T, T, F, F, F, E, E, F, F] (by decide +kernel) n_20) [[T, T, T, E, F, T, T, T, F, F, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_186 trivial)
    trivial

theorem n_22 : UpperZero (tf [T, T, T, T, F, E, T, T, F, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, F, E, E, F, F, F] [T, T, T, T, F, E, T, T, F, F, E, F, E, F, F] (by decide +kernel) n_21) [[T, T, T, E, F, T, T, T, F, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_191 trivial)
    trivial

theorem n_23 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_244)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_24 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, F, E, F, E, E] [T, T, T, T, F, F, T, F, F, T, F, F, E, E, E] (by decide +kernel) n_23) [[T, T, T, T, F, F, T, F, F, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_247 trivial)
    trivial

theorem n_25 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, F, E, E, F, E] [T, T, T, T, F, F, T, F, F, T, F, E, F, E, E] (by decide +kernel) n_24) [[T, T, T, T, F, F, T, F, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_250 trivial)
    trivial

theorem n_26 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, F, E, E, E, F] [T, T, T, T, F, F, T, F, F, T, F, E, E, F, E] (by decide +kernel) n_25) [[T, T, T, T, F, F, T, F, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_252 trivial)
    trivial

theorem n_27 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, E, F, E, E, F] [T, T, T, T, F, F, T, F, F, T, F, E, E, E, F] (by decide +kernel) n_26) [[T, T, T, T, F, F, T, F, F, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_255 trivial)
    trivial

theorem n_28 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, E, E, F, E, F] [T, T, T, T, F, F, T, F, F, T, E, F, E, E, F] (by decide +kernel) n_27) [[T, T, T, T, F, F, T, F, F, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_256 trivial)
    trivial

theorem n_29 : UpperZero (tf [T, T, T, T, F, F, T, F, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, T, E, E, E, F, F] [T, T, T, T, F, F, T, F, F, T, E, E, F, E, F] (by decide +kernel) n_28) [[T, T, T, T, F, F, T, F, F, E, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_259 trivial)
    trivial

theorem n_30 : UpperZero (tf [T, T, T, T, F, F, T, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, T, F, E, E, F, F] [T, T, T, T, F, F, T, F, F, T, E, E, E, F, F] (by decide +kernel) n_29) [[T, T, T, T, F, F, E, F, T, T, F, E, E, F, F], [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_260 (And.intro z_262 trivial))
    trivial

theorem n_31 : UpperZero (tf [T, T, T, T, F, F, T, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, T, E, F, E, F, F] [T, T, T, T, F, F, T, F, E, T, F, E, E, F, F] (by decide +kernel) n_30) [[T, T, T, T, F, F, E, F, T, T, E, F, E, F, F], [T, T, T, T, F, F, T, F, E, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_263 (And.intro z_265 trivial))
    trivial

theorem n_32 : UpperZero (tf [T, T, T, T, F, F, T, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, T, E, E, F, F, F] [T, T, T, T, F, F, T, F, E, T, E, F, E, F, F] (by decide +kernel) n_31) [[T, T, T, T, F, F, E, F, T, T, E, E, F, F, F], [T, T, T, T, F, F, T, F, E, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_268 (And.intro z_269 trivial))
    trivial

theorem n_33 : UpperZero (tf [T, T, T, T, F, F, T, E, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, F, T, E, E, F, F, F] [T, T, T, T, F, F, T, F, E, T, E, E, F, F, F] (by decide +kernel) n_32) [[T, T, T, T, F, F, E, T, F, T, E, E, F, F, F], [T, T, T, T, F, F, T, E, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_132 (And.intro z_273 trivial))
    trivial

theorem n_34 : UpperZero (tf [T, T, T, T, F, F, T, E, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, T, F, E, F, F, F] [T, T, T, T, F, F, T, E, F, T, E, E, F, F, F] (by decide +kernel) n_33) [[T, T, T, T, F, F, E, T, E, T, F, E, F, F, F], [T, T, T, T, F, F, T, E, E, E, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_155 (And.intro z_274 trivial))
    trivial

theorem n_35 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, F, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_276)) [[E, F, T, T, T, T, T, F, F, T, F, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_279 trivial)
    trivial

theorem n_36 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_277)) [] [([T, E, F, T, T, T, T, F, F, T, F, F, F, E, E], [T, F, E, T, T, T, T, F, F, T, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_35 trivial)

theorem n_37 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_278)) [] [([T, T, E, F, T, T, T, F, F, T, F, F, F, E, E], [T, T, F, E, T, T, T, F, F, T, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_36 trivial)

theorem n_38 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, F, F, E, F, E] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, F, F, E, F, E] [T, T, T, F, E, T, T, F, F, T, F, F, F, E, E] (by decide +kernel) n_37) [[T, T, E, F, T, T, T, F, F, T, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_281 trivial)
    trivial

theorem n_39 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, F, F, E, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, F, F, E, E, F] [T, T, T, F, E, T, T, F, F, T, F, F, E, F, E] (by decide +kernel) n_38) [[T, T, E, F, T, T, T, F, F, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_284 trivial)
    trivial

theorem n_40 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, F, E, F, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, F, E, F, E, F] [T, T, T, F, E, T, T, F, F, T, F, F, E, E, F] (by decide +kernel) n_39) [[T, T, E, F, T, T, T, F, F, T, F, E, F, E, F], [T, T, T, F, E, T, T, F, F, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_304 (And.intro z_306 trivial))
    trivial

theorem n_41 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, F, E, E, F, F] [T, T, T, F, E, T, T, F, F, T, F, E, F, E, F] (by decide +kernel) n_40) [[T, T, E, F, T, T, T, F, F, T, F, E, E, F, F], [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_329 (And.intro z_331 trivial))
    trivial

theorem n_42 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, E, F, E, F, F] [T, T, T, F, E, T, T, F, F, T, F, E, E, F, F] (by decide +kernel) n_41) [[T, T, E, F, T, T, T, F, F, T, E, F, E, F, F], [T, T, T, F, E, T, T, F, F, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_344 (And.intro z_346 trivial))
    trivial

theorem n_43 : UpperZero (tf [T, T, T, F, E, T, T, F, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, T, E, E, F, F, F] [T, T, T, F, E, T, T, F, F, T, E, F, E, F, F] (by decide +kernel) n_42) [[T, T, E, F, T, T, T, F, F, T, E, E, F, F, F], [T, T, T, F, E, T, T, F, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_357 (And.intro z_358 trivial))
    trivial

theorem n_44 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, F, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, F, F, E, F, E] [T, T, F, E, T, T, T, F, F, T, F, F, F, E, E] (by decide +kernel) n_36) [[T, E, F, T, T, T, T, F, F, T, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_360 trivial)
    trivial

theorem n_45 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, F, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, F, F, E, E, F] [T, T, F, E, T, T, T, F, F, T, F, F, E, F, E] (by decide +kernel) n_44) [[T, E, F, T, T, T, T, F, F, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_363 trivial)
    trivial

theorem n_46 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, F, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, F, E, F, E, F] [T, T, F, E, T, T, T, F, F, T, F, F, E, E, F] (by decide +kernel) n_45) [[T, E, F, T, T, T, T, F, F, T, F, E, F, E, F], [T, T, F, E, T, T, T, F, F, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_367 (And.intro z_303 trivial))
    trivial

theorem n_47 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, F, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, F, E, E, F, F] [T, T, F, E, T, T, T, F, F, T, F, E, F, E, F] (by decide +kernel) n_46) [[T, E, F, T, T, T, T, F, F, T, F, E, E, F, F], [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_372 (And.intro z_328 trivial))
    trivial

theorem n_48 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, E, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, E, F, E, F, F] [T, T, F, E, T, T, T, F, F, T, F, E, E, F, F] (by decide +kernel) n_47) [[T, E, F, T, T, T, T, F, F, T, E, F, E, F, F], [T, T, F, E, T, T, T, F, F, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_375 (And.intro z_343 trivial))
    trivial

theorem n_49 : UpperZero (tf [T, T, F, E, T, T, T, F, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, T, E, E, F, F, F] [T, T, F, E, T, T, T, F, F, T, E, F, E, F, F] (by decide +kernel) n_48) [[T, E, F, T, T, T, T, F, F, T, E, E, F, F, F], [T, T, F, E, T, T, T, F, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_379 (And.intro z_356 trivial))
    trivial

theorem n_50 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, F, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, F, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, F, F, E, F, E] [T, F, E, T, T, T, T, F, F, T, F, F, F, E, E] (by decide +kernel) n_35) [[E, F, T, T, T, T, T, F, F, T, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_380 trivial)
    trivial

theorem n_51 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, F, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, F, F, E, E, F] [T, F, E, T, T, T, T, F, F, T, F, F, E, F, E] (by decide +kernel) n_50) [[E, F, T, T, T, T, T, F, F, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_381 trivial)
    trivial

theorem n_52 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, F, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, F, E, F, E, F] [T, F, E, T, T, T, T, F, F, T, F, F, E, E, F] (by decide +kernel) n_51) [[E, F, T, T, T, T, T, F, F, T, F, E, F, E, F], [T, F, E, T, T, T, T, F, F, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_382 (And.intro z_301 trivial))
    trivial

theorem n_53 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, F, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, F, E, E, F, F] [T, F, E, T, T, T, T, F, F, T, F, E, F, E, F] (by decide +kernel) n_52) [[E, F, T, T, T, T, T, F, F, T, F, E, E, F, F], [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_383 (And.intro z_326 trivial))
    trivial

theorem n_54 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, E, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, E, F, E, F, F] [T, F, E, T, T, T, T, F, F, T, F, E, E, F, F] (by decide +kernel) n_53) [[E, F, T, T, T, T, T, F, F, T, E, F, E, F, F], [T, F, E, T, T, T, T, F, F, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_384 (And.intro z_341 trivial))
    trivial

theorem n_55 : UpperZero (tf [T, F, E, T, T, T, T, F, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, T, E, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, T, E, E, F, F, F] [T, F, E, T, T, T, T, F, F, T, E, F, E, F, F] (by decide +kernel) n_54) [[E, F, T, T, T, T, T, F, F, T, E, E, F, F, F], [T, F, E, T, T, T, T, F, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_385 (And.intro z_355 trivial))
    trivial

theorem n_56 : UpperZero (tf [T, F, E, T, F, E, T, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_228)) [[E, F, T, T, F, E, T, T, T, T, F, F, F, F, E], [T, F, E, E, F, T, T, T, T, T, F, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_427 (And.intro z_430 trivial))
    trivial

theorem n_57 : UpperZero (tf [T, F, E, T, T, F, E, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_229)) [[E, F, T, T, T, F, E, T, T, T, F, F, F, F, E]] [([T, F, E, T, E, F, T, T, T, T, F, F, F, F, E], [T, F, E, T, F, E, T, T, T, T, F, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_428 trivial)
    (And.intro n_56 trivial)

theorem n_58 : UpperZero (tf [T, F, E, T, T, T, F, E, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_230)) [[E, F, T, T, T, T, F, E, T, T, F, F, F, F, E]] [([T, F, E, T, T, E, F, T, T, T, F, F, F, F, E], [T, F, E, T, T, F, E, T, T, T, F, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_429 trivial)
    (And.intro n_57 trivial)

theorem n_59 : UpperZero (tf [T, F, E, T, T, T, F, E, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, T, F, F, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, T, F, F, F, E, F] [T, F, E, T, T, T, F, E, T, T, F, F, F, F, E] (by decide +kernel) n_58) [[E, F, T, T, T, T, F, E, T, T, F, F, F, E, F], [T, F, E, T, T, E, F, T, T, T, F, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_433 (And.intro z_435 trivial))
    trivial

theorem n_60 : UpperZero (tf [T, F, E, T, T, T, F, E, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, T, F, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, T, F, F, E, F, F] [T, F, E, T, T, T, F, E, T, T, F, F, F, E, F] (by decide +kernel) n_59) [[E, F, T, T, T, T, F, E, T, T, F, F, E, F, F], [T, F, E, T, T, E, F, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_439 (And.intro z_444 trivial))
    trivial

theorem n_61 : UpperZero (tf [T, F, E, T, T, F, E, T, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, T, F, F, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, T, F, F, F, E, F] [T, F, E, T, T, F, E, T, T, T, F, F, F, F, E] (by decide +kernel) n_57) [[E, F, T, T, T, F, E, T, T, T, F, F, F, E, F], [T, F, E, T, E, F, T, T, T, T, F, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_447 (And.intro z_449 trivial))
    trivial

theorem n_62 : UpperZero (tf [T, F, E, T, T, F, E, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, T, F, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, T, F, F, E, F, F] [T, F, E, T, T, F, E, T, T, T, F, F, F, E, F] (by decide +kernel) n_61) [[E, F, T, T, T, F, E, T, T, T, F, F, E, F, F], [T, F, E, T, E, F, T, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_454 (And.intro z_457 trivial))
    trivial

theorem n_63 : UpperZero (tf [T, F, F, T, E, E, T, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, F, F, T, E, E, T, T, T, T, F, F, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_442)) [[T, F, F, E, T, E, T, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_459 trivial)
    trivial

theorem n_64 : UpperZero (tf [T, F, E, T, F, E, T, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, T, F, F, E, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, T, F, F, E, F, F] [T, F, F, T, E, E, T, T, T, T, F, F, E, F, F] (by decide +kernel) n_63) [[E, F, T, T, F, E, T, T, T, T, F, F, E, F, F], [T, F, E, E, F, T, T, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_463 (And.intro z_464 trivial))
    trivial

theorem n_65 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_497)) [[E, F, T, T, F, E, T, T, T, F, F, T, F, F, E], [T, F, E, E, F, T, T, T, T, F, F, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_501 (And.intro z_502 trivial))
    trivial

theorem n_66 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F] [T, F, E, T, F, E, T, T, T, F, F, T, F, F, E] (by decide +kernel) n_65) [[E, F, T, T, F, E, T, T, T, F, F, T, F, E, F], [T, F, E, E, F, T, T, T, T, F, F, T, F, E, F], [T, F, E, T, F, E, T, T, T, F, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_510 (And.intro z_512 (And.intro z_513 trivial)))
    trivial

theorem n_67 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, F, F, T, E, F, F] [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F] (by decide +kernel) n_66) [[E, F, T, T, F, E, T, T, T, F, F, T, E, F, F], [T, F, E, E, F, T, T, T, T, F, F, T, E, F, F], [T, F, E, T, F, E, T, T, T, F, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_521 (And.intro z_523 (And.intro z_524 trivial)))
    trivial

theorem n_68 : UpperZero (tf [T, F, E, T, F, E, T, F, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, F, E, T, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_553)) [[E, F, T, T, F, E, T, F, E, T, T, T, F, F, F], [T, F, E, E, F, T, T, F, E, T, T, T, F, F, F], [T, F, E, T, F, E, E, F, T, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_411 (And.intro z_527 (And.intro z_555 trivial)))
    trivial

theorem n_69 : UpperZero (tf [T, F, E, T, F, E, T, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_554)) [[E, F, T, T, F, E, T, T, F, E, T, T, F, F, F], [T, F, E, E, F, T, T, T, F, E, T, T, F, F, F]] [([T, F, E, T, F, E, T, E, F, T, T, T, F, F, F], [T, F, E, T, F, E, T, F, E, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_412 (And.intro z_528 trivial))
    (And.intro n_68 trivial)

theorem n_70 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F] [T, F, E, T, F, E, T, T, T, F, F, T, E, F, F] (by decide +kernel) n_67) [[E, F, T, T, F, E, T, T, T, F, E, T, F, F, F], [T, F, E, E, F, T, T, T, T, F, E, T, F, F, F]] [([T, F, E, T, F, E, T, T, E, F, T, T, F, F, F], [T, F, E, T, F, E, T, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_413 (And.intro z_529 trivial))
    (And.intro n_69 trivial)

theorem n_71 : UpperZero (tf [T, F, E, T, F, E, T, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, F, E, T, T, T, T, F, E, F, F, F] [T, F, E, T, F, E, T, T, T, T, F, F, E, F, F] (by decide +kernel) n_64) [[E, F, T, T, F, E, T, T, T, T, F, E, F, F, F], [T, F, E, E, F, T, T, T, T, T, F, E, F, F, F]] [([T, F, E, T, F, E, T, T, T, E, F, T, F, F, F], [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_414 (And.intro z_492 trivial))
    (And.intro n_70 trivial)

theorem n_72 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_557)) [[E, F, T, T, T, F, E, T, T, F, F, T, F, F, E]] [([T, F, E, T, E, F, T, T, T, F, F, T, F, F, E], [T, F, E, T, F, E, T, T, T, F, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_558 trivial)
    (And.intro n_65 trivial)

theorem n_73 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, F, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, F, T, F, E, F] [T, F, E, T, T, F, E, T, T, F, F, T, F, F, E] (by decide +kernel) n_72) [[E, F, T, T, T, F, E, T, T, F, F, T, F, E, F], [T, F, E, T, T, F, E, T, T, F, F, E, F, T, F]] [([T, F, E, T, E, F, T, T, T, F, F, T, F, E, F], [T, F, E, T, F, E, T, T, T, F, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_560 (And.intro z_561 trivial))
    (And.intro n_66 trivial)

theorem n_74 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F] [T, F, E, T, T, F, E, T, T, F, F, T, F, E, F] (by decide +kernel) n_73) [[E, F, T, T, T, F, E, T, T, F, F, T, E, F, F], [T, F, E, T, T, F, E, T, T, F, F, E, T, F, F]] [([T, F, E, T, E, F, T, T, T, F, F, T, E, F, F], [T, F, E, T, F, E, T, T, T, F, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_563 (And.intro z_564 trivial))
    (And.intro n_67 trivial)

theorem n_75 : UpperZero (tf [T, F, E, T, T, F, F, E, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, E, T, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_570)) [[E, F, T, T, T, F, F, E, E, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_571 trivial)
    trivial

theorem n_76 : UpperZero (tf [T, F, E, T, T, F, E, F, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, F, E, T, T, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, F, E, T, T, T, F, F, F] [T, F, E, T, T, F, F, E, E, T, T, T, F, F, F] (by decide +kernel) n_75) [[E, F, T, T, T, F, E, F, E, T, T, T, F, F, F]] [([T, F, E, T, E, F, T, F, E, T, T, T, F, F, F], [T, F, E, T, F, E, T, F, E, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_415 trivial)
    (And.intro n_68 trivial)

theorem n_77 : UpperZero (tf [T, F, E, T, T, F, E, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_568)) [[E, F, T, T, T, F, E, T, F, E, T, T, F, F, F]] [([T, F, E, T, E, F, T, T, F, E, T, T, F, F, F], [T, F, E, T, F, E, T, T, F, E, T, T, F, F, F]), ([T, F, E, T, T, F, E, E, F, T, T, T, F, F, F], [T, F, E, T, T, F, E, F, E, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_416 trivial)
    (And.intro n_69 (And.intro n_76 trivial))

theorem n_78 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F] [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F] (by decide +kernel) n_74) [[E, F, T, T, T, F, E, T, T, F, E, T, F, F, F]] [([T, F, E, T, E, F, T, T, T, F, E, T, F, F, F], [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F]), ([T, F, E, T, T, F, E, T, E, F, T, T, F, F, F], [T, F, E, T, T, F, E, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_417 trivial)
    (And.intro n_70 (And.intro n_77 trivial))

theorem n_79 : UpperZero (tf [T, F, E, T, T, F, E, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, T, F, E, F, F, F] [T, F, E, T, T, F, E, T, T, T, F, F, E, F, F] (by decide +kernel) n_62) [[E, F, T, T, T, F, E, T, T, T, F, E, F, F, F]] [([T, F, E, T, E, F, T, T, T, T, F, E, F, F, F], [T, F, E, T, F, E, T, T, T, T, F, E, F, F, F]), ([T, F, E, T, T, F, E, T, T, E, F, T, F, F, F], [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_418 trivial)
    (And.intro n_71 (And.intro n_78 trivial))

theorem n_80 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_577)) [[E, F, T, T, T, T, F, F, T, F, F, T, E, E, F], [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_581 (And.intro z_584 trivial))
    trivial

theorem n_81 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F] [T, F, E, T, T, T, F, F, T, F, F, T, E, E, F] (by decide +kernel) n_80) [[E, F, T, T, T, T, F, F, T, F, E, T, F, E, F], [T, F, E, T, T, T, F, F, E, F, T, T, F, E, F], [T, F, E, T, T, T, F, F, T, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_590 (And.intro z_594 (And.intro z_595 trivial)))
    trivial

theorem n_82 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, E, T, E, F, F] [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F] (by decide +kernel) n_81) [[E, F, T, T, T, T, F, F, T, F, E, T, E, F, F], [T, F, E, T, T, T, F, F, E, F, T, T, E, F, F], [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_601 (And.intro z_605 (And.intro z_606 trivial)))
    trivial

theorem n_83 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_628)) [[E, F, T, T, T, T, F, F, F, T, F, E, T, F, E], [T, F, E, T, T, T, F, F, F, E, F, T, T, F, E], [T, F, E, T, T, T, F, F, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_635 (And.intro z_640 (And.intro z_641 trivial)))
    trivial

theorem n_84 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_629)) [[E, F, T, T, T, T, F, F, F, T, F, T, E, E, F]] [([T, F, E, T, T, T, F, F, F, T, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_636 trivial)
    (And.intro n_83 trivial)

theorem n_85 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, T, E, T, F, E, F] [T, F, E, T, T, T, F, F, F, T, F, T, E, E, F] (by decide +kernel) n_84) [[E, F, T, T, T, T, F, F, F, T, E, T, F, E, F], [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F], [T, F, E, T, T, T, F, F, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_644 (And.intro z_645 (And.intro z_646 trivial)))
    trivial

theorem n_86 : UpperZero (tf [T, F, E, T, T, T, F, F, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_648)) [[E, F, T, T, T, T, F, F, F, E, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_649 trivial)
    trivial

theorem n_87 : UpperZero (tf [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F] [T, F, E, T, T, T, F, F, F, E, T, T, F, F, E] (by decide +kernel) n_86) [[E, F, T, T, T, T, F, F, F, E, T, T, F, E, F], [T, F, E, T, T, T, F, F, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_607 (And.intro z_593 trivial))
    trivial

theorem n_88 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, T, F, E, T, E, F] [T, F, E, T, T, T, F, F, F, T, F, E, T, F, E] (by decide +kernel) n_83) [[E, F, T, T, T, T, F, F, F, T, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, E, F, T, T, E, F], [T, F, E, T, T, T, F, F, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_653 (And.intro z_655 (And.intro z_656 trivial)))
    trivial

theorem n_89 : UpperZero (tf [T, F, E, T, T, T, F, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_660)) [[E, F, T, T, T, T, F, F, F, E, T, F, T, F, E], [T, F, E, T, T, T, F, F, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_610 (And.intro z_662 trivial))
    trivial

theorem n_90 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_656)) [[E, F, T, T, T, T, F, F, F, T, F, E, E, T, F], [T, F, E, T, T, T, F, F, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_611 (And.intro z_592 trivial))
    trivial

theorem n_91 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, T, E, F, T, E, F] [T, F, E, T, T, T, F, F, F, T, F, E, T, E, F] (by decide +kernel) n_88) [[E, F, T, T, T, T, F, F, F, T, E, F, T, E, F]] [([T, F, E, T, T, T, F, F, F, E, T, F, T, E, F], [T, F, E, T, T, T, F, F, F, E, T, F, T, F, E]), ([T, F, E, T, T, T, F, F, F, T, E, F, E, T, F], [T, F, E, T, T, T, F, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_612 trivial)
    (And.intro n_89 (And.intro n_90 trivial))

theorem n_92 : UpperZero (tf [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F] [T, F, E, T, T, T, F, F, F, T, E, T, F, E, F] (by decide +kernel) n_85) [[E, F, T, T, T, T, F, F, F, T, E, T, E, F, F]] [([T, F, E, T, T, T, F, F, F, E, T, T, E, F, F], [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F]), ([T, F, E, T, T, T, F, F, F, T, E, E, T, F, F], [T, F, E, T, T, T, F, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_613 trivial)
    (And.intro n_87 (And.intro n_91 trivial))

theorem n_93 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_576)) [[E, F, T, T, T, T, F, F, T, F, F, E, T, F, E], [T, F, E, T, T, T, F, F, T, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_664 (And.intro z_665 trivial))
    trivial

theorem n_94 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F] [T, F, E, T, T, T, F, F, T, F, F, E, T, F, E] (by decide +kernel) n_93) [[E, F, T, T, T, T, F, F, T, F, F, E, T, E, F], [T, F, E, T, T, T, F, F, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_667 (And.intro z_668 trivial))
    trivial

theorem n_95 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, E, F, T, E, F] [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F] (by decide +kernel) n_94) [[E, F, T, T, T, T, F, F, T, F, E, F, T, E, F], [T, F, E, T, T, T, F, F, E, F, T, F, T, E, F], [T, F, E, T, T, T, F, F, T, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_670 (And.intro z_604 (And.intro z_671 trivial)))
    trivial

theorem n_96 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F] [T, F, E, T, T, T, F, F, T, F, E, F, T, E, F] (by decide +kernel) n_95) [[E, F, T, T, T, T, F, F, T, F, E, E, T, F, F], [T, F, E, T, T, T, F, F, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_616 (And.intro z_673 trivial))
    trivial

theorem n_97 : UpperZero (tf [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F] [T, F, E, T, T, T, F, F, T, F, E, T, E, F, F] (by decide +kernel) n_82) [[E, F, T, T, T, T, F, F, T, E, F, T, E, F, F]] [([T, F, E, T, T, T, F, F, E, T, F, T, E, F, F], [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F]), ([T, F, E, T, T, T, F, F, T, E, F, E, T, F, F], [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_617 trivial)
    (And.intro n_92 (And.intro n_96 trivial))

theorem n_98 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, T, F, T, E, F, F] [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F] (by decide +kernel) n_92) [[E, F, T, T, T, T, F, F, E, T, F, T, E, F, F], [T, F, E, T, T, T, F, F, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_676 (And.intro z_679 trivial))
    trivial

theorem n_99 : UpperZero (tf [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F] [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F] (by decide +kernel) n_97) [[E, F, T, T, T, T, F, F, T, E, E, T, F, F, F]] [([T, F, E, T, T, T, F, F, E, T, E, T, F, F, F], [T, F, E, T, T, T, F, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_677 trivial)
    (And.intro n_98 trivial)

theorem n_100 : UpperZero (tf [T, F, E, T, T, T, F, F, E, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_681)) [[E, F, T, T, T, T, F, F, E, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_682 trivial)
    trivial

theorem n_101 : UpperZero (tf [T, F, E, T, T, T, F, E, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, F, E, T, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, F, E, T, T, F, F, F] [T, F, E, T, T, T, F, F, E, E, T, T, F, F, F] (by decide +kernel) n_100) [[E, F, T, T, T, T, F, E, F, E, T, T, F, F, F]] [([T, F, E, T, T, E, F, T, F, E, T, T, F, F, F], [T, F, E, T, T, F, E, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_419 trivial)
    (And.intro n_77 trivial)

theorem n_102 : UpperZero (tf [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F] [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F] (by decide +kernel) n_99) [[E, F, T, T, T, T, F, E, T, F, E, T, F, F, F]] [([T, F, E, T, T, E, F, T, T, F, E, T, F, F, F], [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F]), ([T, F, E, T, T, T, F, E, E, F, T, T, F, F, F], [T, F, E, T, T, T, F, E, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_420 trivial)
    (And.intro n_78 (And.intro n_101 trivial))

theorem n_103 : UpperZero (tf [T, F, E, T, T, T, F, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, T, F, E, F, F, F] [T, F, E, T, T, T, F, E, T, T, F, F, E, F, F] (by decide +kernel) n_60) [[E, F, T, T, T, T, F, E, T, T, F, E, F, F, F]] [([T, F, E, T, T, E, F, T, T, T, F, E, F, F, F], [T, F, E, T, T, F, E, T, T, T, F, E, F, F, F]), ([T, F, E, T, T, T, F, E, T, E, F, T, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_421 trivial)
    (And.intro n_79 (And.intro n_102 trivial))

theorem n_104 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_292)) [[E, F, T, T, T, T, T, F, F, F, F, T, E, E, F], [T, F, E, T, T, T, T, F, F, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_683 (And.intro z_318 trivial))
    trivial

theorem n_105 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F] [T, F, E, T, T, T, T, F, F, F, F, T, E, E, F] (by decide +kernel) n_104) [[E, F, T, T, T, T, T, F, F, F, E, T, F, E, F], [T, F, E, T, T, T, T, F, F, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_684 (And.intro z_300 trivial))
    trivial

theorem n_106 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, E, T, E, F, F] [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F] (by decide +kernel) n_105) [[E, F, T, T, T, T, T, F, F, F, E, T, E, F, F], [T, F, E, T, T, T, T, F, F, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_685 (And.intro z_325 trivial))
    trivial

theorem n_107 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F] [T, F, E, T, T, T, T, F, F, F, E, T, E, F, F] (by decide +kernel) n_106) [[E, F, T, T, T, T, T, F, F, E, F, T, E, F, F], [T, F, E, T, T, T, T, F, F, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_686 (And.intro z_340 trivial))
    trivial

theorem n_108 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F] [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F] (by decide +kernel) n_107) [[E, F, T, T, T, T, T, F, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_687 trivial)
    trivial

theorem n_109 : UpperZero (tf [T, F, E, T, T, T, T, F, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, F, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, F, E, T, F, F, F] [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F] (by decide +kernel) n_108) [[E, F, T, T, T, T, T, F, E, F, E, T, F, F, F]] [([T, F, E, T, T, T, E, F, T, F, E, T, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_422 trivial)
    (And.intro n_102 trivial)

theorem n_110 : UpperZero (tf [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F] [T, F, E, T, T, T, T, F, F, T, E, E, F, F, F] (by decide +kernel) n_55) [[E, F, T, T, T, T, T, F, E, T, F, E, F, F, F]] [([T, F, E, T, T, T, E, F, T, T, F, E, F, F, F], [T, F, E, T, T, T, F, E, T, T, F, E, F, F, F]), ([T, F, E, T, T, T, T, F, E, E, F, T, F, F, F], [T, F, E, T, T, T, T, F, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_423 trivial)
    (And.intro n_103 (And.intro n_109 trivial))

theorem n_111 : UpperZero (tf [T, T, F, F, E, E, T, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_688)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_112 : UpperZero (tf [T, T, F, E, F, E, T, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, T, F, F, F, F, E] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, T, F, F, F, F, E] [T, T, F, F, E, E, T, T, T, T, F, F, F, F, E] (by decide +kernel) n_111) [] [([T, E, F, T, F, E, T, T, T, T, F, F, F, F, E], [T, F, E, T, F, E, T, T, T, T, F, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_56 trivial)

theorem n_113 : UpperZero (tf [T, T, F, E, T, F, E, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_232)) [] [([T, E, F, T, T, F, E, T, T, T, F, F, F, F, E], [T, F, E, T, T, F, E, T, T, T, F, F, F, F, E]), ([T, T, F, E, E, F, T, T, T, T, F, F, F, F, E], [T, T, F, E, F, E, T, T, T, T, F, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_57 (And.intro n_112 trivial))

theorem n_114 : UpperZero (tf [T, T, F, E, T, T, F, E, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_233)) [] [([T, E, F, T, T, T, F, E, T, T, F, F, F, F, E], [T, F, E, T, T, T, F, E, T, T, F, F, F, F, E]), ([T, T, F, E, T, E, F, T, T, T, F, F, F, F, E], [T, T, F, E, T, F, E, T, T, T, F, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_58 (And.intro n_113 trivial))

theorem n_115 : UpperZero (tf [T, T, F, E, T, T, F, E, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, T, F, F, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, T, F, F, F, E, F] [T, T, F, E, T, T, F, E, T, T, F, F, F, F, E] (by decide +kernel) n_114) [[T, T, F, E, T, E, F, T, T, T, F, F, F, E, F]] [([T, E, F, T, T, T, F, E, T, T, F, F, F, E, F], [T, F, E, T, T, T, F, E, T, T, F, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_690 trivial)
    (And.intro n_59 trivial)

theorem n_116 : UpperZero (tf [T, T, F, E, T, T, F, E, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, T, F, F, E, F, F] [T, T, F, E, T, T, F, E, T, T, F, F, F, E, F] (by decide +kernel) n_115) [[T, T, F, E, T, E, F, T, T, T, F, F, E, F, F]] [([T, E, F, T, T, T, F, E, T, T, F, F, E, F, F], [T, F, E, T, T, T, F, E, T, T, F, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_693 trivial)
    (And.intro n_60 trivial)

theorem n_117 : UpperZero (tf [T, T, F, F, T, E, E, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, T, T, T, F, F, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_695)) [[T, T, F, F, E, T, E, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_697 trivial)
    trivial

theorem n_118 : UpperZero (tf [T, T, F, E, T, F, E, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, T, F, F, E, F, F] [T, T, F, F, T, E, E, T, T, T, F, F, E, F, F] (by decide +kernel) n_117) [[T, T, F, E, E, F, T, T, T, T, F, F, E, F, F]] [([T, E, F, T, T, F, E, T, T, T, F, F, E, F, F], [T, F, E, T, T, F, E, T, T, T, F, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_698 trivial)
    (And.intro n_62 trivial)

theorem n_119 : UpperZero (tf [T, T, F, F, E, E, T, T, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, T, F, F, F, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, T, F, F, F, E, F] [T, T, F, F, E, E, T, T, T, T, F, F, F, F, E] (by decide +kernel) n_111) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_120 : UpperZero (tf [T, T, F, F, E, E, T, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, T, F, F, E, F, F] [T, T, F, F, E, E, T, T, T, T, F, F, F, E, F] (by decide +kernel) n_119) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_121 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_699)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_122 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, F, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, F, F, T, F, E, F] [T, T, F, F, E, E, T, T, T, F, F, T, F, F, E] (by decide +kernel) n_121) [[T, T, F, F, E, E, T, T, T, F, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_700 trivial)
    trivial

theorem n_123 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, F, F, T, E, F, F] [T, T, F, F, E, E, T, T, T, F, F, T, F, E, F] (by decide +kernel) n_122) [[T, T, F, F, E, E, T, T, T, F, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_701 trivial)
    trivial

theorem n_124 : UpperZero (tf [T, T, F, F, E, E, T, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_704)) [[T, T, F, F, E, E, T, E, F, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_707 trivial)
    trivial

theorem n_125 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F] [T, T, F, F, E, E, T, T, T, F, F, T, E, F, F] (by decide +kernel) n_123) [] [([T, T, F, F, E, E, T, T, E, F, T, T, F, F, F], [T, T, F, F, E, E, T, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_124 trivial)

theorem n_126 : UpperZero (tf [T, T, F, F, E, E, T, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, T, F, E, F, F, F] [T, T, F, F, E, E, T, T, T, T, F, F, E, F, F] (by decide +kernel) n_120) [] [([T, T, F, F, E, E, T, T, T, E, F, T, F, F, F], [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_125 trivial)

theorem n_127 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_708)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_128 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, F, T, F, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, T, F, T, F, E, F] [T, T, F, F, E, E, T, T, F, T, F, T, F, F, E] (by decide +kernel) n_127) [[T, T, F, F, E, E, T, T, F, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_710 trivial)
    trivial

theorem n_129 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, T, F, T, E, F, F] [T, T, F, F, E, E, T, T, F, T, F, T, F, E, F] (by decide +kernel) n_128) [[T, T, F, F, E, E, T, T, F, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_712 trivial)
    trivial

theorem n_130 : UpperZero (tf [T, T, F, F, E, E, T, T, F, T, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, T, E, T, F, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, T, E, T, F, F, F] [T, T, F, F, E, E, T, T, F, T, F, T, E, F, F] (by decide +kernel) n_129) [[T, T, F, F, E, E, T, T, F, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_704 trivial)
    trivial

theorem n_131 : UpperZero (tf [T, T, F, F, E, E, T, T, T, E, F, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, E, F, T, F, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, T, E, F, T, F, F, F] [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F] (by decide +kernel) n_125) [] [([T, T, F, F, E, E, T, T, E, T, F, T, F, F, F], [T, T, F, F, E, E, T, T, F, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_130 trivial)

theorem n_132 : UpperZero (tf [T, T, F, E, F, E, T, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, T, F, E, F, F, F] [T, T, F, F, E, E, T, T, T, T, F, E, F, F, F] (by decide +kernel) n_126) [] [([T, E, F, T, F, E, T, T, T, T, F, E, F, F, F], [T, F, E, T, F, E, T, T, T, T, F, E, F, F, F]), ([T, T, F, E, F, E, T, T, T, E, F, T, F, F, F], [T, T, F, F, E, E, T, T, T, E, F, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_71 (And.intro n_131 trivial))

theorem n_133 : UpperZero (tf [T, T, F, E, F, E, T, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, F, F, T, F, F, E] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, F, F, T, F, F, E] [T, T, F, F, E, E, T, T, T, F, F, T, F, F, E] (by decide +kernel) n_121) [] [([T, E, F, T, F, E, T, T, T, F, F, T, F, F, E], [T, F, E, T, F, E, T, T, T, F, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_65 trivial)

theorem n_134 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_714)) [] [([T, E, F, T, T, F, E, T, T, F, F, T, F, F, E], [T, F, E, T, T, F, E, T, T, F, F, T, F, F, E]), ([T, T, F, E, E, F, T, T, T, F, F, T, F, F, E], [T, T, F, E, F, E, T, T, T, F, F, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_72 (And.intro n_133 trivial))

theorem n_135 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, F, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, F, T, F, E, F] [T, T, F, E, T, F, E, T, T, F, F, T, F, F, E] (by decide +kernel) n_134) [[T, T, F, E, E, F, T, T, T, F, F, T, F, E, F], [T, T, F, E, T, F, E, T, T, F, F, E, F, T, F]] [([T, E, F, T, T, F, E, T, T, F, F, T, F, E, F], [T, F, E, T, T, F, E, T, T, F, F, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_721 (And.intro z_722 trivial))
    (And.intro n_73 trivial)

theorem n_136 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, F, T, E, F, F] [T, T, F, E, T, F, E, T, T, F, F, T, F, E, F] (by decide +kernel) n_135) [[T, T, F, E, E, F, T, T, T, F, F, T, E, F, F], [T, T, F, E, T, F, E, T, T, F, F, E, T, F, F]] [([T, E, F, T, T, F, E, T, T, F, F, T, E, F, F], [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_733 (And.intro z_734 trivial))
    (And.intro n_74 trivial)

theorem n_137 : UpperZero (tf [T, T, F, F, E, E, T, F, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, F, E, T, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_703)) [[T, T, F, F, E, E, E, F, T, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_735 trivial)
    trivial

theorem n_138 : UpperZero (tf [T, T, F, F, E, E, T, E, F, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, E, F, T, T, T, F, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, E, F, T, T, T, F, F, F] [T, T, F, F, E, E, T, F, E, T, T, T, F, F, F] (by decide +kernel) n_137) [[T, T, F, F, E, E, E, T, F, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_736 trivial)
    trivial

theorem n_139 : UpperZero (tf [T, T, F, E, F, E, T, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, F, E, T, T, F, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, F, E, T, T, F, F, F] [T, T, F, F, E, E, T, T, F, E, T, T, F, F, F] (by decide +kernel) n_124) [] [([T, E, F, T, F, E, T, T, F, E, T, T, F, F, F], [T, F, E, T, F, E, T, T, F, E, T, T, F, F, F]), ([T, T, F, E, F, E, T, E, F, T, T, T, F, F, F], [T, T, F, F, E, E, T, E, F, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_69 (And.intro n_138 trivial))

theorem n_140 : UpperZero (tf [T, T, F, E, F, E, T, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, F, E, T, F, F, F] [T, T, F, F, E, E, T, T, T, F, E, T, F, F, F] (by decide +kernel) n_125) [] [([T, E, F, T, F, E, T, T, T, F, E, T, F, F, F], [T, F, E, T, F, E, T, T, T, F, E, T, F, F, F]), ([T, T, F, E, F, E, T, T, E, F, T, T, F, F, F], [T, T, F, E, F, E, T, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_70 (And.intro n_139 trivial))

theorem n_141 : UpperZero (tf [T, T, F, F, E, T, F, E, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, E, T, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_743)) [[T, T, F, F, E, E, F, T, E, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_706 trivial)
    trivial

theorem n_142 : UpperZero (tf [T, T, F, F, T, E, E, F, E, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, F, E, T, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_744)) [] [([T, T, F, F, E, T, E, F, E, T, T, T, F, F, F], [T, T, F, F, E, T, F, E, E, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_141 trivial)

theorem n_143 : UpperZero (tf [T, T, F, F, T, E, E, E, F, T, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, F, T, T, T, F, F, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, F, T, T, T, F, F, F] [T, T, F, F, T, E, E, F, E, T, T, T, F, F, F] (by decide +kernel) n_142) [[T, T, F, F, E, T, E, E, F, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_745 trivial)
    trivial

theorem n_144 : UpperZero (tf [T, T, F, E, T, F, E, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_740)) [] [([T, E, F, T, T, F, E, T, F, E, T, T, F, F, F], [T, F, E, T, T, F, E, T, F, E, T, T, F, F, F]), ([T, T, F, E, E, F, T, T, F, E, T, T, F, F, F], [T, T, F, E, F, E, T, T, F, E, T, T, F, F, F]), ([T, T, F, E, T, F, E, E, F, T, T, T, F, F, F], [T, T, F, F, T, E, E, E, F, T, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_77 (And.intro n_139 (And.intro n_143 trivial)))

theorem n_145 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F] [T, T, F, E, T, F, E, T, T, F, F, T, E, F, F] (by decide +kernel) n_136) [] [([T, E, F, T, T, F, E, T, T, F, E, T, F, F, F], [T, F, E, T, T, F, E, T, T, F, E, T, F, F, F]), ([T, T, F, E, E, F, T, T, T, F, E, T, F, F, F], [T, T, F, E, F, E, T, T, T, F, E, T, F, F, F]), ([T, T, F, E, T, F, E, T, E, F, T, T, F, F, F], [T, T, F, E, T, F, E, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_78 (And.intro n_140 (And.intro n_144 trivial)))

theorem n_146 : UpperZero (tf [T, T, F, E, T, F, E, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, T, F, E, F, F, F] [T, T, F, E, T, F, E, T, T, T, F, F, E, F, F] (by decide +kernel) n_118) [] [([T, E, F, T, T, F, E, T, T, T, F, E, F, F, F], [T, F, E, T, T, F, E, T, T, T, F, E, F, F, F]), ([T, T, F, E, E, F, T, T, T, T, F, E, F, F, F], [T, T, F, E, F, E, T, T, T, T, F, E, F, F, F]), ([T, T, F, E, T, F, E, T, T, E, F, T, F, F, F], [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_79 (And.intro n_132 (And.intro n_145 trivial)))

theorem n_147 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_748)) [[T, T, F, E, T, T, F, F, T, F, F, E, T, E, F]] [([T, E, F, T, T, T, F, F, T, F, F, T, E, E, F], [T, F, E, T, T, T, F, F, T, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_751 trivial)
    (And.intro n_80 trivial)

theorem n_148 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, E, T, F, E, F] [T, T, F, E, T, T, F, F, T, F, F, T, E, E, F] (by decide +kernel) n_147) [[T, T, F, E, T, T, F, F, E, F, T, T, F, E, F], [T, T, F, E, T, T, F, F, T, F, E, E, F, T, F]] [([T, E, F, T, T, T, F, F, T, F, E, T, F, E, F], [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_755 (And.intro z_756 trivial))
    (And.intro n_81 trivial)

theorem n_149 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, E, T, E, F, F] [T, T, F, E, T, T, F, F, T, F, E, T, F, E, F] (by decide +kernel) n_148) [[T, T, F, E, T, T, F, F, E, F, T, T, E, F, F], [T, T, F, E, T, T, F, F, T, F, E, E, T, F, F]] [([T, E, F, T, T, T, F, F, T, F, E, T, E, F, F], [T, F, E, T, T, T, F, F, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_760 (And.intro z_761 trivial))
    (And.intro n_82 trivial)

theorem n_150 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_766)) [[T, T, F, E, T, T, F, F, F, E, F, T, T, F, E], [T, T, F, E, T, T, F, F, F, T, F, E, E, F, T]] [([T, E, F, T, T, T, F, F, F, T, F, E, T, F, E], [T, F, E, T, T, T, F, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_771 (And.intro z_772 trivial))
    (And.intro n_83 trivial)

theorem n_151 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_767)) [] [([T, E, F, T, T, T, F, F, F, T, F, T, E, E, F], [T, F, E, T, T, T, F, F, F, T, F, T, E, E, F]), ([T, T, F, E, T, T, F, F, F, T, F, E, T, E, F], [T, T, F, E, T, T, F, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_84 (And.intro n_150 trivial))

theorem n_152 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, T, E, T, F, E, F] [T, T, F, E, T, T, F, F, F, T, F, T, E, E, F] (by decide +kernel) n_151) [[T, T, F, E, T, T, F, F, F, E, T, T, F, E, F], [T, T, F, E, T, T, F, F, F, T, E, E, F, T, F]] [([T, E, F, T, T, T, F, F, F, T, E, T, F, E, F], [T, F, E, T, T, T, F, F, F, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_773 (And.intro z_774 trivial))
    (And.intro n_85 trivial)

theorem n_153 : UpperZero (tf [T, T, F, E, T, T, F, F, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_775)) [] [([T, E, F, T, T, T, F, F, F, E, T, T, F, F, E], [T, F, E, T, T, T, F, F, F, E, T, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_86 trivial)

theorem n_154 : UpperZero (tf [T, T, F, E, T, T, F, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, E, T, T, F, E, F] [T, T, F, E, T, T, F, F, F, E, T, T, F, F, E] (by decide +kernel) n_153) [[T, T, F, E, T, T, F, F, F, E, T, E, F, T, F]] [([T, E, F, T, T, T, F, F, F, E, T, T, F, E, F], [T, F, E, T, T, T, F, F, F, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_754 trivial)
    (And.intro n_87 trivial)

theorem n_155 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, T, F, E, T, E, F] [T, T, F, E, T, T, F, F, F, T, F, E, T, F, E] (by decide +kernel) n_150) [[T, T, F, E, T, T, F, F, F, E, F, T, T, E, F], [T, T, F, E, T, T, F, F, F, T, F, E, E, T, F]] [([T, E, F, T, T, T, F, F, F, T, F, E, T, E, F], [T, F, E, T, T, T, F, F, F, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_777 (And.intro z_778 trivial))
    (And.intro n_88 trivial)

theorem n_156 : UpperZero (tf [T, T, F, E, T, T, F, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_780)) [[T, T, F, E, T, T, F, F, F, E, T, F, E, F, T]] [([T, E, F, T, T, T, F, F, F, E, T, F, T, F, E], [T, F, E, T, T, T, F, F, F, E, T, F, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_782 trivial)
    (And.intro n_89 trivial)

theorem n_157 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_778)) [[T, T, F, E, T, T, F, F, F, E, F, T, E, T, F]] [([T, E, F, T, T, T, F, F, F, T, F, E, E, T, F], [T, F, E, T, T, T, F, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_753 trivial)
    (And.intro n_90 trivial)

theorem n_158 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, T, E, F, T, E, F] [T, T, F, E, T, T, F, F, F, T, F, E, T, E, F] (by decide +kernel) n_155) [] [([T, E, F, T, T, T, F, F, F, T, E, F, T, E, F], [T, F, E, T, T, T, F, F, F, T, E, F, T, E, F]), ([T, T, F, E, T, T, F, F, F, E, T, F, T, E, F], [T, T, F, E, T, T, F, F, F, E, T, F, T, F, E]), ([T, T, F, E, T, T, F, F, F, T, E, F, E, T, F], [T, T, F, E, T, T, F, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_91 (And.intro n_156 (And.intro n_157 trivial)))

theorem n_159 : UpperZero (tf [T, T, F, E, T, T, F, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, F, T, E, T, E, F, F] [T, T, F, E, T, T, F, F, F, T, E, T, F, E, F] (by decide +kernel) n_152) [] [([T, E, F, T, T, T, F, F, F, T, E, T, E, F, F], [T, F, E, T, T, T, F, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, T, F, F, F, E, T, T, E, F, F], [T, T, F, E, T, T, F, F, F, E, T, T, F, E, F]), ([T, T, F, E, T, T, F, F, F, T, E, E, T, F, F], [T, T, F, E, T, T, F, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_92 (And.intro n_154 (And.intro n_158 trivial)))

theorem n_160 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_747)) [[T, T, F, E, T, T, F, F, T, F, F, E, E, F, T]] [([T, E, F, T, T, T, F, F, T, F, F, E, T, F, E], [T, F, E, T, T, T, F, F, T, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_783 trivial)
    (And.intro n_93 trivial)

theorem n_161 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, F, E, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, F, E, T, E, F] [T, T, F, E, T, T, F, F, T, F, F, E, T, F, E] (by decide +kernel) n_160) [[T, T, F, E, T, T, F, F, T, F, F, E, E, T, F]] [([T, E, F, T, T, T, F, F, T, F, F, E, T, E, F], [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_784 trivial)
    (And.intro n_94 trivial)

theorem n_162 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, E, F, T, E, F] [T, T, F, E, T, T, F, F, T, F, F, E, T, E, F] (by decide +kernel) n_161) [[T, T, F, E, T, T, F, F, E, F, T, F, T, E, F], [T, T, F, E, T, T, F, F, T, F, E, F, E, T, F]] [([T, E, F, T, T, T, F, F, T, F, E, F, T, E, F], [T, F, E, T, T, T, F, F, T, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_759 (And.intro z_785 trivial))
    (And.intro n_95 trivial)

theorem n_163 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, E, E, T, F, F] [T, T, F, E, T, T, F, F, T, F, E, F, T, E, F] (by decide +kernel) n_162) [[T, T, F, E, T, T, F, F, E, F, T, E, T, F, F]] [([T, E, F, T, T, T, F, F, T, F, E, E, T, F, F], [T, F, E, T, T, T, F, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_787 trivial)
    (And.intro n_96 trivial)

theorem n_164 : UpperZero (tf [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F] [T, T, F, E, T, T, F, F, T, F, E, T, E, F, F] (by decide +kernel) n_149) [] [([T, E, F, T, T, T, F, F, T, E, F, T, E, F, F], [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F]), ([T, T, F, E, T, T, F, F, E, T, F, T, E, F, F], [T, T, F, E, T, T, F, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, T, F, F, T, E, F, E, T, F, F], [T, T, F, E, T, T, F, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_97 (And.intro n_159 (And.intro n_163 trivial)))

theorem n_165 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, T, F, T, E, F, F] [T, T, F, E, T, T, F, F, F, T, E, T, E, F, F] (by decide +kernel) n_159) [[T, T, F, E, T, T, F, F, E, T, F, E, T, F, F]] [([T, E, F, T, T, T, F, F, E, T, F, T, E, F, F], [T, F, E, T, T, T, F, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_789 trivial)
    (And.intro n_98 trivial)

theorem n_166 : UpperZero (tf [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F] [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F] (by decide +kernel) n_164) [] [([T, E, F, T, T, T, F, F, T, E, E, T, F, F, F], [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F]), ([T, T, F, E, T, T, F, F, E, T, E, T, F, F, F], [T, T, F, E, T, T, F, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_99 (And.intro n_165 trivial))

theorem n_167 : UpperZero (tf [T, T, F, E, T, T, F, F, E, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_790)) [] [([T, E, F, T, T, T, F, F, E, E, T, T, F, F, F], [T, F, E, T, T, T, F, F, E, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_100 trivial)

theorem n_168 : UpperZero (tf [T, T, F, E, T, T, F, E, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, F, E, T, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, F, E, T, T, F, F, F] [T, T, F, E, T, T, F, F, E, E, T, T, F, F, F] (by decide +kernel) n_167) [] [([T, E, F, T, T, T, F, E, F, E, T, T, F, F, F], [T, F, E, T, T, T, F, E, F, E, T, T, F, F, F]), ([T, T, F, E, T, E, F, T, F, E, T, T, F, F, F], [T, T, F, E, T, F, E, T, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_101 (And.intro n_144 trivial))

theorem n_169 : UpperZero (tf [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F] [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F] (by decide +kernel) n_166) [] [([T, E, F, T, T, T, F, E, T, F, E, T, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F]), ([T, T, F, E, T, E, F, T, T, F, E, T, F, F, F], [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F]), ([T, T, F, E, T, T, F, E, E, F, T, T, F, F, F], [T, T, F, E, T, T, F, E, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_102 (And.intro n_145 (And.intro n_168 trivial)))

theorem n_170 : UpperZero (tf [T, T, F, E, T, T, F, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, T, F, E, F, F, F] [T, T, F, E, T, T, F, E, T, T, F, F, E, F, F] (by decide +kernel) n_116) [] [([T, E, F, T, T, T, F, E, T, T, F, E, F, F, F], [T, F, E, T, T, T, F, E, T, T, F, E, F, F, F]), ([T, T, F, E, T, E, F, T, T, T, F, E, F, F, F], [T, T, F, E, T, F, E, T, T, T, F, E, F, F, F]), ([T, T, F, E, T, T, F, E, T, E, F, T, F, F, F], [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_103 (And.intro n_146 (And.intro n_169 trivial)))

theorem n_171 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_793)) [[T, T, F, E, T, T, T, F, F, F, F, E, T, E, F]] [([T, E, F, T, T, T, T, F, F, F, F, T, E, E, F], [T, F, E, T, T, T, T, F, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_796 trivial)
    (And.intro n_104 trivial)

theorem n_172 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F] [T, T, F, E, T, T, T, F, F, F, F, T, E, E, F] (by decide +kernel) n_171) [[T, T, F, E, T, T, T, F, F, F, E, E, F, T, F]] [([T, E, F, T, T, T, T, F, F, F, E, T, F, E, F], [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_302 trivial)
    (And.intro n_105 trivial)

theorem n_173 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, E, T, E, F, F] [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F] (by decide +kernel) n_172) [[T, T, F, E, T, T, T, F, F, F, E, E, T, F, F]] [([T, E, F, T, T, T, T, F, F, F, E, T, E, F, F], [T, F, E, T, T, T, T, F, F, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_327 trivial)
    (And.intro n_106 trivial)

theorem n_174 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F] [T, T, F, E, T, T, T, F, F, F, E, T, E, F, F] (by decide +kernel) n_173) [[T, T, F, E, T, T, T, F, F, E, F, E, T, F, F]] [([T, E, F, T, T, T, T, F, F, E, F, T, E, F, F], [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_342 trivial)
    (And.intro n_107 trivial)

theorem n_175 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F] [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F] (by decide +kernel) n_174) [] [([T, E, F, T, T, T, T, F, F, E, E, T, F, F, F], [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_108 trivial)

theorem n_176 : UpperZero (tf [T, T, F, E, T, T, T, F, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, F, E, T, F, F, F] [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F] (by decide +kernel) n_175) [] [([T, E, F, T, T, T, T, F, E, F, E, T, F, F, F], [T, F, E, T, T, T, T, F, E, F, E, T, F, F, F]), ([T, T, F, E, T, T, E, F, T, F, E, T, F, F, F], [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_109 (And.intro n_169 trivial))

theorem n_177 : UpperZero (tf [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F] [T, T, F, E, T, T, T, F, F, T, E, E, F, F, F] (by decide +kernel) n_49) [] [([T, E, F, T, T, T, T, F, E, T, F, E, F, F, F], [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F]), ([T, T, F, E, T, T, E, F, T, T, F, E, F, F, F], [T, T, F, E, T, T, F, E, T, T, F, E, F, F, F]), ([T, T, F, E, T, T, T, F, E, E, F, T, F, F, F], [T, T, F, E, T, T, T, F, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_110 (And.intro n_170 (And.intro n_176 trivial)))

theorem n_178 : UpperZero (tf [T, T, T, F, F, T, E, E, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, T, T, F, F, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_799)) [[T, T, T, F, F, E, T, E, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_801 trivial)
    trivial

theorem n_179 : UpperZero (tf [T, T, T, F, F, E, T, E, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, T, T, F, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_798)) [[T, T, T, F, F, E, E, T, T, T, F, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_800 trivial)
    trivial

theorem n_180 : UpperZero (tf [T, T, T, F, F, E, T, E, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, T, T, F, F, E, F, F] [T, T, T, F, F, E, T, E, T, T, F, F, F, E, F] (by decide +kernel) n_179) [[T, T, T, F, F, E, E, T, T, T, F, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_802 trivial)
    trivial

theorem n_181 : UpperZero (tf [T, T, T, F, F, T, F, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_816)) [[T, T, T, F, F, T, F, F, E, T, E, T, F, E, F], [T, T, T, F, F, T, F, F, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_823 (And.intro z_824 trivial))
    trivial

theorem n_182 : UpperZero (tf [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F] [T, T, T, F, F, T, F, F, T, E, E, T, F, E, F] (by decide +kernel) n_181) [[T, T, T, F, F, T, F, F, E, T, E, T, E, F, F], [T, T, T, F, F, T, F, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_831 (And.intro z_832 trivial))
    trivial

theorem n_183 : UpperZero (tf [T, T, T, F, F, T, F, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, F, E, T, E, F, F] [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F] (by decide +kernel) n_182) [[T, T, T, F, F, E, F, T, T, F, E, T, E, F, F], [T, T, T, F, F, T, F, E, E, F, T, T, E, F, F], [T, T, T, F, F, T, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_862 (And.intro z_867 (And.intro z_868 trivial)))
    trivial

theorem n_184 : UpperZero (tf [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F] [T, T, T, F, F, T, F, E, T, F, E, T, E, F, F] (by decide +kernel) n_183) [[T, T, T, F, F, E, F, T, T, E, F, T, E, F, F], [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F], [T, T, T, F, F, T, F, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_912 (And.intro z_915 (And.intro z_916 trivial)))
    trivial

theorem n_185 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_811)) [[T, T, T, F, F, T, F, F, E, T, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_930 trivial)
    trivial

theorem n_186 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F] [T, T, T, F, F, T, F, F, E, T, F, T, E, E, F] (by decide +kernel) n_185) [[T, T, T, F, F, T, F, F, E, E, T, T, F, E, F], [T, T, T, F, F, T, F, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_827 (And.intro z_931 trivial))
    trivial

theorem n_187 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F] [T, T, T, F, F, T, F, F, E, T, E, T, F, E, F] (by decide +kernel) n_186) [[T, T, T, F, F, T, F, F, E, E, T, T, E, F, F], [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_933 (And.intro z_934 trivial))
    trivial

theorem n_188 : UpperZero (tf [T, T, T, F, F, T, F, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, F, T, E, T, E, F, F] [T, T, T, F, F, T, F, F, E, T, E, T, E, F, F] (by decide +kernel) n_187) [[T, T, T, F, F, E, F, T, F, T, E, T, E, F, F], [T, T, T, F, F, T, F, E, F, E, T, T, E, F, F], [T, T, T, F, F, T, F, E, F, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_902 (And.intro z_935 (And.intro z_914 trivial)))
    trivial

theorem n_189 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F] [T, T, T, F, F, T, F, E, F, T, E, T, E, F, F] (by decide +kernel) n_188) [[T, T, T, F, F, E, F, T, E, T, F, T, E, F, F], [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_922 (And.intro z_940 trivial))
    trivial

theorem n_190 : UpperZero (tf [T, T, T, F, F, T, F, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, E, E, T, F, F, F] [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F] (by decide +kernel) n_184) [[T, T, T, F, F, E, F, T, T, E, E, T, F, F, F]] [([T, T, T, F, F, T, F, E, E, T, E, T, F, F, F], [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_923 trivial)
    (And.intro n_189 trivial)

theorem n_191 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_953)) [[T, T, T, F, F, F, E, F, T, T, F, E, T, F, E], [T, T, T, F, F, F, T, F, E, E, F, T, T, F, E], [T, T, T, F, F, F, T, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_972 (And.intro z_976 (And.intro z_977 trivial)))
    trivial

theorem n_192 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_954)) [[T, T, T, F, F, F, E, F, T, T, F, T, E, E, F]] [([T, T, T, F, F, F, T, F, E, T, F, E, T, E, F], [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_973 trivial)
    (And.intro n_191 trivial)

theorem n_193 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_958)) [[T, T, T, F, F, F, E, F, T, T, F, E, E, T, F], [T, T, T, F, F, F, T, F, E, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_978 (And.intro z_980 trivial))
    trivial

theorem n_194 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, F, E, T, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_959)) [] [([T, T, T, F, F, F, T, F, E, T, E, F, E, T, F], [T, T, T, F, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_193 trivial)

theorem n_195 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_960)) [] [([T, T, T, F, F, F, T, F, E, T, E, T, F, E, F], [T, T, T, F, F, F, T, F, E, T, F, T, E, E, F]), ([T, T, T, F, F, F, T, F, T, E, E, E, F, T, F], [T, T, T, F, F, F, T, F, T, E, E, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_192 (And.intro n_194 trivial))

theorem n_196 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, T, E, E, T, E, F, F] [T, T, T, F, F, F, T, F, T, E, E, T, F, E, F] (by decide +kernel) n_195) [[T, T, T, F, F, F, T, F, E, T, E, T, E, F, F], [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_997 (And.intro z_998 trivial))
    trivial

theorem n_197 : UpperZero (tf [T, T, T, F, F, F, T, F, E, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, E, T, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_988)) [[T, T, T, F, F, F, E, F, T, E, T, T, F, E, F], [T, T, T, F, F, F, T, F, E, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1000 (And.intro z_1010 trivial))
    trivial

theorem n_198 : UpperZero (tf [T, T, T, F, F, F, T, F, E, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_995)) [[T, T, T, F, F, F, E, F, T, E, T, F, T, F, E], [T, T, T, F, F, F, T, F, E, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1005 (And.intro z_1012 trivial))
    trivial

theorem n_199 : UpperZero (tf [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F] [T, T, T, F, F, F, T, F, E, E, T, F, T, F, E] (by decide +kernel) n_198) [[T, T, T, F, F, F, E, F, T, E, T, F, T, E, F], [T, T, T, F, F, F, T, F, E, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_853 (And.intro z_987 trivial))
    trivial

theorem n_200 : UpperZero (tf [T, T, T, F, F, F, T, F, E, E, T, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, E, T, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, E, T, T, E, F, F] [T, T, T, F, F, F, T, F, E, E, T, T, F, E, F] (by decide +kernel) n_197) [[T, T, T, F, F, F, E, F, T, E, T, T, E, F, F]] [([T, T, T, F, F, F, T, F, E, E, T, E, T, F, F], [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_854 trivial)
    (And.intro n_199 trivial)

theorem n_201 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1014)) [[T, T, T, F, F, F, E, E, F, T, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1015 trivial)
    trivial

theorem n_202 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F] [T, T, T, F, F, F, E, T, F, E, T, T, F, F, E] (by decide +kernel) n_201) [[T, T, T, F, F, F, E, E, F, T, T, T, F, E, F], [T, T, T, F, F, F, E, T, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_873 (And.intro z_885 trivial))
    trivial

theorem n_203 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1021)) [[T, T, T, F, F, F, E, E, F, T, T, F, T, F, E], [T, T, T, F, F, F, E, T, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_891 (And.intro z_896 trivial))
    trivial

theorem n_204 : UpperZero (tf [T, T, T, F, F, F, T, F, E, E, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, E, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_987)) [[T, T, T, F, F, F, E, F, T, E, T, F, E, T, F], [T, T, T, F, F, F, T, F, E, E, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_905 (And.intro z_1022 trivial))
    trivial

theorem n_205 : UpperZero (tf [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F] [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F] (by decide +kernel) n_199) [] [([T, T, T, F, F, F, E, T, F, E, T, F, T, E, F], [T, T, T, F, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, T, F, F, F, T, E, F, E, T, F, E, T, F], [T, T, T, F, F, F, T, F, E, E, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_203 (And.intro n_204 trivial))

theorem n_206 : UpperZero (tf [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F] [T, T, T, F, F, F, T, F, E, E, T, T, E, F, F] (by decide +kernel) n_200) [] [([T, T, T, F, F, F, E, T, F, E, T, T, E, F, F], [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, T, F, F, F, T, E, F, E, T, E, T, F, F], [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_202 (And.intro n_205 trivial))

theorem n_207 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, F, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1024)) [[T, T, T, F, F, F, T, F, T, E, E, F, E, F, T]] [([T, T, T, F, F, F, T, F, E, T, E, F, T, F, E], [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1025 trivial)
    (And.intro n_191 trivial)

theorem n_208 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, T, E, E, F, T, E, F] [T, T, T, F, F, F, T, F, T, E, E, F, T, F, E] (by decide +kernel) n_207) [[T, T, T, F, F, F, T, F, E, T, E, F, T, E, F], [T, T, T, F, F, F, T, F, T, E, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_996 (And.intro z_959 trivial))
    trivial

theorem n_209 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, F, E, T, E, F] [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E] (by decide +kernel) n_191) [[T, T, T, F, F, F, E, F, T, T, F, E, T, E, F], [T, T, T, F, F, F, T, F, E, E, F, T, T, E, F], [T, T, T, F, F, F, T, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_991 (And.intro z_1026 (And.intro z_958 trivial)))
    trivial

theorem n_210 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F] [T, T, T, F, F, F, T, F, E, T, F, E, T, E, F] (by decide +kernel) n_209) [[T, T, T, F, F, F, E, F, T, T, E, F, T, E, F]] [([T, T, T, F, F, F, T, F, E, E, T, F, T, E, F], [T, T, T, F, F, F, T, F, E, E, T, F, T, F, E]), ([T, T, T, F, F, F, T, F, E, T, E, F, E, T, F], [T, T, T, F, F, F, T, F, E, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1027 trivial)
    (And.intro n_198 (And.intro n_193 trivial))

theorem n_211 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F] [T, T, T, F, F, F, T, F, T, E, E, F, T, E, F] (by decide +kernel) n_208) [] [([T, T, T, F, F, F, T, F, E, T, E, E, T, F, F], [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_210 trivial)

theorem n_212 : UpperZero (tf [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F] [T, T, T, F, F, F, T, F, T, E, E, T, E, F, F] (by decide +kernel) n_196) [[T, T, T, F, F, F, E, T, T, F, E, T, E, F, F]] [([T, T, T, F, F, F, T, E, E, F, T, T, E, F, F], [T, T, T, F, F, F, T, E, F, E, T, T, E, F, F]), ([T, T, T, F, F, F, T, E, T, F, E, E, T, F, F], [T, T, T, F, F, F, T, F, T, E, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1009 trivial)
    (And.intro n_206 (And.intro n_211 trivial))

theorem n_213 : UpperZero (tf [T, T, T, F, F, F, T, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, T, E, F, T, E, F, F] [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F] (by decide +kernel) n_212) [[T, T, T, F, F, F, E, T, T, E, F, T, E, F, F], [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F], [T, T, T, F, F, F, T, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1038 (And.intro z_1041 (And.intro z_1042 trivial)))
    trivial

theorem n_214 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1045)) [[T, T, T, F, F, F, E, T, T, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1048 trivial)
    trivial

theorem n_215 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, F, E, T, F, E, F] [T, T, T, F, F, F, E, T, T, F, F, T, E, E, F] (by decide +kernel) n_214) [[T, T, T, F, F, F, E, T, T, F, E, E, F, T, F]] [([T, T, T, F, F, F, E, T, E, F, T, T, F, E, F], [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1049 trivial)
    (And.intro n_202 trivial)

theorem n_216 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, F, E, T, E, F, F] [T, T, T, F, F, F, E, T, T, F, E, T, F, E, F] (by decide +kernel) n_215) [[T, T, T, F, F, F, E, T, E, F, T, T, E, F, F], [T, T, T, F, F, F, E, T, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_860 (And.intro z_861 trivial))
    trivial

theorem n_217 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1052)) [[T, T, T, F, F, F, E, T, F, E, F, T, T, F, E], [T, T, T, F, F, F, E, T, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1058 (And.intro z_1059 trivial))
    trivial

theorem n_218 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1053)) [] [([T, T, T, F, F, F, E, T, F, T, F, E, T, E, F], [T, T, T, F, F, F, E, T, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_217 trivial)

theorem n_219 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, T, E, T, F, E, F] [T, T, T, F, F, F, E, T, F, T, F, T, E, E, F] (by decide +kernel) n_218) [[T, T, T, F, F, F, E, T, F, T, E, E, F, T, F]] [([T, T, T, F, F, F, E, T, F, E, T, T, F, E, F], [T, T, T, F, F, F, E, T, F, E, T, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1060 trivial)
    (And.intro n_201 trivial)

theorem n_220 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, T, F, E, T, E, F] [T, T, T, F, F, F, E, T, F, T, F, E, T, F, E] (by decide +kernel) n_217) [[T, T, T, F, F, F, E, T, F, E, F, T, T, E, F], [T, T, T, F, F, F, E, T, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1062 (And.intro z_1035 trivial))
    trivial

theorem n_221 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_1035)) [[T, T, T, F, F, F, E, T, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_899 trivial)
    trivial

theorem n_222 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F] [T, T, T, F, F, F, E, T, F, T, F, E, T, E, F] (by decide +kernel) n_220) [] [([T, T, T, F, F, F, E, T, F, E, T, F, T, E, F], [T, T, T, F, F, F, E, T, F, E, T, F, T, F, E]), ([T, T, T, F, F, F, E, T, F, T, E, F, E, T, F], [T, T, T, F, F, F, E, T, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_203 (And.intro n_221 trivial))

theorem n_223 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F] [T, T, T, F, F, F, E, T, F, T, E, T, F, E, F] (by decide +kernel) n_219) [] [([T, T, T, F, F, F, E, T, F, E, T, T, E, F, F], [T, T, T, F, F, F, E, T, F, E, T, T, F, E, F]), ([T, T, T, F, F, F, E, T, F, T, E, E, T, F, F], [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_202 (And.intro n_222 trivial))

theorem n_224 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1044)) [[T, T, T, F, F, F, E, T, T, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1063 trivial)
    trivial

theorem n_225 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, F, F, E, T, E, F] [T, T, T, F, F, F, E, T, T, F, F, E, T, F, E] (by decide +kernel) n_224) [[T, T, T, F, F, F, E, T, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1007 trivial)
    trivial

theorem n_226 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, F, E, F, T, E, F] [T, T, T, F, F, F, E, T, T, F, F, E, T, E, F] (by decide +kernel) n_225) [[T, T, T, F, F, F, E, T, E, F, T, F, T, E, F], [T, T, T, F, F, F, E, T, T, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_859 (And.intro z_1064 trivial))
    trivial

theorem n_227 : UpperZero (tf [T, T, T, F, F, F, E, T, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, F, E, E, T, F, F] [T, T, T, F, F, F, E, T, T, F, E, F, T, E, F] (by decide +kernel) n_226) [[T, T, T, F, F, F, E, T, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_910 trivial)
    trivial

theorem n_228 : UpperZero (tf [T, T, T, F, F, F, E, T, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, T, E, F, T, E, F, F] [T, T, T, F, F, F, E, T, T, F, E, T, E, F, F] (by decide +kernel) n_216) [] [([T, T, T, F, F, F, E, T, E, T, F, T, E, F, F], [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F]), ([T, T, T, F, F, F, E, T, T, E, F, E, T, F, F], [T, T, T, F, F, F, E, T, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_223 (And.intro n_227 trivial))

theorem n_229 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, E, T, F, E, F] [T, T, T, F, F, F, T, F, E, T, F, T, E, E, F] (by decide +kernel) n_192) [[T, T, T, F, F, F, E, F, T, T, E, T, F, E, F], [T, T, T, F, F, F, T, F, E, E, T, T, F, E, F], [T, T, T, F, F, F, T, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_984 (And.intro z_988 (And.intro z_1065 trivial)))
    trivial

theorem n_230 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, E, T, E, F, F] [T, T, T, F, F, F, T, F, E, T, E, T, F, E, F] (by decide +kernel) n_229) [[T, T, T, F, F, F, E, F, T, T, E, T, E, F, F]] [([T, T, T, F, F, F, T, F, E, E, T, T, E, F, F], [T, T, T, F, F, F, T, F, E, E, T, T, F, E, F]), ([T, T, T, F, F, F, T, F, E, T, E, E, T, F, F], [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1066 trivial)
    (And.intro n_197 (And.intro n_210 trivial))

theorem n_231 : UpperZero (tf [T, T, T, F, F, F, T, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, F, T, E, T, E, F, F] [T, T, T, F, F, F, T, F, E, T, E, T, E, F, F] (by decide +kernel) n_230) [[T, T, T, F, F, F, T, E, F, T, E, E, T, F, F]] [([T, T, T, F, F, F, E, T, F, T, E, T, E, F, F], [T, T, T, F, F, F, E, T, F, T, E, T, F, E, F]), ([T, T, T, F, F, F, T, E, F, E, T, T, E, F, F], [T, T, T, F, F, F, T, F, E, E, T, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1040 trivial)
    (And.intro n_219 (And.intro n_200 trivial))

theorem n_232 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, E, E, T, F, F] [T, T, T, F, F, F, T, F, E, T, E, F, T, E, F] (by decide +kernel) n_210) [[T, T, T, F, F, F, E, F, T, T, E, E, T, F, F]] [([T, T, T, F, F, F, T, F, E, E, T, E, T, F, F], [T, T, T, F, F, F, T, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1067 trivial)
    (And.intro n_199 trivial)

theorem n_233 : UpperZero (tf [T, T, T, F, F, F, T, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, F, T, E, E, T, F, F] [T, T, T, F, F, F, T, F, E, T, E, E, T, F, F] (by decide +kernel) n_232) [] [([T, T, T, F, F, F, E, T, F, T, E, E, T, F, F], [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F]), ([T, T, T, F, F, F, T, E, F, E, T, E, T, F, F], [T, T, T, F, F, F, T, E, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_222 (And.intro n_205 trivial))

theorem n_234 : UpperZero (tf [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F] [T, T, T, F, F, F, T, E, F, T, E, T, E, F, F] (by decide +kernel) n_231) [] [([T, T, T, F, F, F, E, T, E, T, F, T, E, F, F], [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F]), ([T, T, T, F, F, F, T, E, E, T, F, E, T, F, F], [T, T, T, F, F, F, T, E, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_223 (And.intro n_233 trivial))

theorem n_235 : UpperZero (tf [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F] [T, T, T, F, F, F, T, E, T, E, F, T, E, F, F] (by decide +kernel) n_213) [] [([T, T, T, F, F, F, E, T, T, E, E, T, F, F, F], [T, T, T, F, F, F, E, T, T, E, F, T, E, F, F]), ([T, T, T, F, F, F, T, E, E, T, E, T, F, F, F], [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_228 (And.intro n_234 trivial))

theorem n_236 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_810)) [[T, T, T, F, F, T, F, F, E, E, F, T, T, F, E], [T, T, T, F, F, T, F, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1070 (And.intro z_1071 trivial))
    trivial

theorem n_237 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, F, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, F, E, T, E, F] [T, T, T, F, F, T, F, F, E, T, F, E, T, F, E] (by decide +kernel) n_236) [[T, T, T, F, F, T, F, F, E, E, F, T, T, E, F], [T, T, T, F, F, T, F, F, E, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1072 (And.intro z_814 trivial))
    trivial

theorem n_238 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F] [T, T, T, F, F, T, F, F, E, T, F, E, T, E, F] (by decide +kernel) n_237) [[T, T, T, F, F, T, F, F, E, E, T, F, T, E, F], [T, T, T, F, F, T, F, F, E, T, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_932 (And.intro z_822 trivial))
    trivial

theorem n_239 : UpperZero (tf [T, T, T, F, F, T, F, F, E, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1075)) [[T, T, T, F, F, T, F, F, E, F, E, T, T, F, E], [T, T, T, F, F, T, F, F, E, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_806 (And.intro z_828 trivial))
    trivial

theorem n_240 : UpperZero (tf [T, T, T, F, F, T, F, F, E, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, F, T, E, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, F, T, E, T, E, F] [T, T, T, F, F, T, F, F, E, F, T, E, T, F, E] (by decide +kernel) n_239) [[T, T, T, F, F, T, F, F, E, F, E, T, T, E, F], [T, T, T, F, F, T, F, F, E, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_924 (And.intro z_821 trivial))
    trivial

theorem n_241 : UpperZero (tf [T, T, T, F, F, T, F, F, E, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, E, T, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, E, T, F, T, E, F] [T, T, T, F, F, T, F, F, E, F, T, E, T, E, F] (by decide +kernel) n_240) [[T, T, T, F, F, T, F, F, E, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_826 trivial)
    trivial

theorem n_242 : UpperZero (tf [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F] [T, T, T, F, F, T, F, F, E, T, E, F, T, E, F] (by decide +kernel) n_238) [] [([T, T, T, F, F, T, F, F, E, E, T, E, T, F, F], [T, T, T, F, F, T, F, F, E, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_241 trivial)

theorem n_243 : UpperZero (tf [T, T, T, F, F, T, F, E, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, F, T, E, E, T, F, F] [T, T, T, F, F, T, F, F, E, T, E, E, T, F, F] (by decide +kernel) n_242) [[T, T, T, F, F, E, F, T, F, T, E, E, T, F, F], [T, T, T, F, F, T, F, E, F, E, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_921 (And.intro z_866 trivial))
    trivial

theorem n_244 : UpperZero (tf [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F] [T, T, T, F, F, T, F, E, F, T, E, E, T, F, F] (by decide +kernel) n_243) [[T, T, T, F, F, E, F, T, E, T, F, E, T, F, F], [T, T, T, F, F, T, F, E, E, E, F, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1080 (And.intro z_1081 trivial))
    trivial

theorem n_245 : UpperZero (tf [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F] [T, T, T, F, F, T, F, E, E, T, F, T, E, F, F] (by decide +kernel) n_189) [] [([T, T, T, F, F, E, T, F, E, T, F, T, E, F, F], [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F]), ([T, T, T, F, F, T, E, F, E, T, F, E, T, F, F], [T, T, T, F, F, T, F, E, E, T, F, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_234 (And.intro n_244 trivial))

theorem n_246 : UpperZero (tf [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F] [T, T, T, F, F, T, F, E, T, E, E, T, F, F, F] (by decide +kernel) n_190) [] [([T, T, T, F, F, E, T, F, T, E, E, T, F, F, F], [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F]), ([T, T, T, F, F, T, E, F, E, T, E, T, F, F, F], [T, T, T, F, F, T, E, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_235 (And.intro n_245 trivial))

theorem n_247 : UpperZero (tf [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F] [T, T, T, F, F, F, T, E, E, T, F, T, E, F, F] (by decide +kernel) n_234) [[T, T, T, F, F, E, E, F, T, T, F, T, E, F, F], [T, T, T, F, F, E, T, F, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1084 (And.intro z_1088 trivial))
    trivial

theorem n_248 : UpperZero (tf [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F] [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F] (by decide +kernel) n_235) [] [([T, T, T, F, F, E, T, F, E, T, E, T, F, F, F], [T, T, T, F, F, E, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_247 trivial)

theorem n_249 : UpperZero (tf [T, T, T, F, F, E, T, F, E, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_1091)) [[T, T, T, F, F, E, E, F, T, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1094 trivial)
    trivial

theorem n_250 : UpperZero (tf [T, T, T, F, F, T, E, E, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_1092)) [] [([T, T, T, F, F, E, T, E, F, E, T, T, F, F, F], [T, T, T, F, F, E, T, F, E, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_249 trivial)

theorem n_251 : UpperZero (tf [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F] [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F] (by decide +kernel) n_246) [] [([T, T, T, F, F, E, T, E, T, F, E, T, F, F, F], [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F]), ([T, T, T, F, F, T, E, E, E, F, T, T, F, F, F], [T, T, T, F, F, T, E, E, F, E, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_248 (And.intro n_250 trivial))

theorem n_252 : UpperZero (tf [T, T, T, F, F, T, E, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, T, T, F, E, F, F, F] [T, T, T, F, F, T, E, E, T, T, F, F, E, F, F] (by decide +kernel) n_178) [] [([T, T, T, F, F, E, T, E, T, T, F, E, F, F, F], [T, T, T, F, F, E, T, E, T, T, F, F, E, F, F]), ([T, T, T, F, F, T, E, E, T, E, F, T, F, F, F], [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_180 (And.intro n_251 trivial))

theorem n_253 : UpperZero (tf [T, T, T, F, F, E, E, T, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_797)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_254 : UpperZero (tf [T, T, T, F, F, E, E, T, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, T, F, F, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, T, F, F, F, E, F] [T, T, T, F, F, E, E, T, T, T, F, F, F, F, E] (by decide +kernel) n_253) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_255 : UpperZero (tf [T, T, T, F, F, E, E, T, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, T, F, F, E, F, F] [T, T, T, F, F, E, E, T, T, T, F, F, F, E, F] (by decide +kernel) n_254) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_256 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1095)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_257 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, F, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, F, T, F, E, F] [T, T, T, F, F, E, E, T, T, F, F, T, F, F, E] (by decide +kernel) n_256) [[T, T, T, F, F, E, E, T, T, F, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1096 trivial)
    trivial

theorem n_258 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, F, T, E, F, F] [T, T, T, F, F, E, E, T, T, F, F, T, F, E, F] (by decide +kernel) n_257) [[T, T, T, F, F, E, E, T, T, F, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1097 trivial)
    trivial

theorem n_259 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F] [T, T, T, F, F, E, E, T, T, F, F, T, E, F, F] (by decide +kernel) n_258) [[T, T, T, F, F, E, E, T, E, F, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1098 trivial)
    trivial

theorem n_260 : UpperZero (tf [T, T, T, F, F, E, E, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, T, F, E, F, F, F] [T, T, T, F, F, E, E, T, T, T, F, F, E, F, F] (by decide +kernel) n_255) [] [([T, T, T, F, F, E, E, T, T, E, F, T, F, F, F], [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_259 trivial)

theorem n_261 : UpperZero (tf [T, T, T, F, F, F, E, E, T, T, F, T, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, T, F, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1099)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_262 : UpperZero (tf [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F] [T, T, T, F, F, F, E, E, T, T, F, T, F, F, E] (by decide +kernel) n_261) [[T, T, T, F, F, F, E, E, T, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_919 trivial)
    trivial

theorem n_263 : UpperZero (tf [T, T, T, F, F, F, E, T, F, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, E, T, F, T, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, E, T, F, T, E, F] [T, T, T, F, F, F, E, T, F, E, T, F, T, F, E] (by decide +kernel) n_203) [[T, T, T, F, F, F, E, E, F, T, T, F, T, E, F], [T, T, T, F, F, F, E, T, F, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_863 (And.intro z_858 trivial))
    trivial

theorem n_264 : UpperZero (tf [T, T, T, F, F, F, E, T, F, T, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, F, T, E, E, T, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, F, T, E, E, T, F, F] [T, T, T, F, F, F, E, T, F, T, E, F, T, E, F] (by decide +kernel) n_222) [] [([T, T, T, F, F, F, E, T, F, E, T, E, T, F, F], [T, T, T, F, F, F, E, T, F, E, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_263 trivial)

theorem n_265 : UpperZero (tf [T, T, T, F, F, F, E, T, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, T, F, T, E, F, F] [T, T, T, F, F, F, E, T, F, T, E, T, E, F, F] (by decide +kernel) n_223) [] [([T, T, T, F, F, F, E, E, T, T, F, T, E, F, F], [T, T, T, F, F, F, E, E, T, T, F, T, F, E, F]), ([T, T, T, F, F, F, E, T, E, T, F, E, T, F, F], [T, T, T, F, F, F, E, T, F, T, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_262 (And.intro n_264 trivial))

theorem n_266 : UpperZero (tf [T, T, T, F, F, E, F, T, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, F, T, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, F, T, E, T, F, T, E, F, F] [T, T, T, F, F, F, E, T, E, T, F, T, E, F, F] (by decide +kernel) n_265) [[T, T, T, F, F, E, F, E, T, T, F, T, E, F, F], [T, T, T, F, F, E, F, T, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1100 (And.intro z_1080 trivial))
    trivial

theorem n_267 : UpperZero (tf [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F] [T, T, T, F, F, E, F, T, E, T, F, T, E, F, F] (by decide +kernel) n_266) [[T, T, T, F, F, E, E, T, F, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1102 trivial)
    trivial

theorem n_268 : UpperZero (tf [T, T, T, F, F, E, E, T, F, T, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, T, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, F, T, E, T, F, F, F] [T, T, T, F, F, E, E, T, F, T, F, T, E, F, F] (by decide +kernel) n_267) [[T, T, T, F, F, E, E, T, F, E, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1104 trivial)
    trivial

theorem n_269 : UpperZero (tf [T, T, T, F, F, E, E, T, T, E, F, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, E, F, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, E, F, T, F, F, F] [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F] (by decide +kernel) n_259) [] [([T, T, T, F, F, E, E, T, E, T, F, T, F, F, F], [T, T, T, F, F, E, E, T, F, T, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_268 trivial)

theorem n_270 : UpperZero (tf [T, T, T, F, E, F, E, T, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, T, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, F, E, T, T, T, F, E, F, F, F] [T, T, T, F, F, E, E, T, T, T, F, E, F, F, F] (by decide +kernel) n_260) [] [([T, T, E, F, T, F, E, T, T, T, F, E, F, F, F], [T, T, F, E, T, F, E, T, T, T, F, E, F, F, F]), ([T, T, T, F, E, F, E, T, T, E, F, T, F, F, F], [T, T, T, F, F, E, E, T, T, E, F, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_146 (And.intro n_269 trivial))

theorem n_271 : UpperZero (tf [T, T, T, F, F, E, E, T, F, E, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, E, T, T, F, F, F] ((lfZero_tf_iff _).2 (Or.inl z_1104)) [[T, T, T, F, F, E, E, E, F, T, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1105 trivial)
    trivial

theorem n_272 : UpperZero (tf [T, T, T, F, F, E, E, T, E, F, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, E, F, T, T, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, E, F, T, T, F, F, F] [T, T, T, F, F, E, E, T, F, E, T, T, F, F, F] (by decide +kernel) n_271) [[T, T, T, F, F, E, E, E, T, F, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1106 trivial)
    trivial

theorem n_273 : UpperZero (tf [T, T, T, F, E, F, E, T, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, T, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, F, E, T, T, F, E, T, F, F, F] [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F] (by decide +kernel) n_259) [] [([T, T, E, F, T, F, E, T, T, F, E, T, F, F, F], [T, T, F, E, T, F, E, T, T, F, E, T, F, F, F]), ([T, T, T, F, E, F, E, T, E, F, T, T, F, F, F], [T, T, T, F, F, E, E, T, E, F, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_145 (And.intro n_272 trivial))

theorem n_274 : UpperZero (tf [T, T, T, F, F, T, E, E, E, F, T, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, E, F, T, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, F, T, E, E, E, F, T, T, F, F, F] (by decide +kernel)) [[T, T, T, F, F, E, T, E, E, F, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1107 trivial)
    trivial

theorem n_275 : UpperZero (tf [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F] (lfZero_of_mirror_dec [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F] (by decide +kernel)) [] [([T, T, E, F, T, T, F, E, T, F, E, T, F, F, F], [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F]), ([T, T, T, F, E, E, F, T, T, F, E, T, F, F, F], [T, T, T, F, E, F, E, T, T, F, E, T, F, F, F]), ([T, T, T, F, E, T, F, E, E, F, T, T, F, F, F], [T, T, T, F, F, T, E, E, E, F, T, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_169 (And.intro n_273 (And.intro n_274 trivial)))

theorem n_276 : UpperZero (tf [T, T, T, F, E, T, F, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, E, T, T, F, E, F, F, F] [T, T, T, F, F, T, E, E, T, T, F, E, F, F, F] (by decide +kernel) n_252) [] [([T, T, E, F, T, T, F, E, T, T, F, E, F, F, F], [T, T, F, E, T, T, F, E, T, T, F, E, F, F, F]), ([T, T, T, F, E, E, F, T, T, T, F, E, F, F, F], [T, T, T, F, E, F, E, T, T, T, F, E, F, F, F]), ([T, T, T, F, E, T, F, E, T, E, F, T, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_170 (And.intro n_270 (And.intro n_275 trivial)))

theorem n_277 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1110)) [[T, T, T, F, E, T, T, F, F, F, F, E, T, E, F]] [([T, T, E, F, T, T, T, F, F, F, F, T, E, E, F], [T, T, F, E, T, T, T, F, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1113 trivial)
    (And.intro n_171 trivial)

theorem n_278 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, E, T, F, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, E, T, F, E, F] [T, T, T, F, E, T, T, F, F, F, F, T, E, E, F] (by decide +kernel) n_277) [[T, T, T, F, E, T, T, F, F, F, E, E, F, T, F]] [([T, T, E, F, T, T, T, F, F, F, E, T, F, E, F], [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_305 trivial)
    (And.intro n_172 trivial)

theorem n_279 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, E, T, E, F, F] [T, T, T, F, E, T, T, F, F, F, E, T, F, E, F] (by decide +kernel) n_278) [[T, T, T, F, E, T, T, F, F, F, E, E, T, F, F]] [([T, T, E, F, T, T, T, F, F, F, E, T, E, F, F], [T, T, F, E, T, T, T, F, F, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_330 trivial)
    (And.intro n_173 trivial)

theorem n_280 : UpperZero (tf [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F] [T, T, T, F, E, T, T, F, F, F, E, T, E, F, F] (by decide +kernel) n_279) [[T, T, T, F, E, T, T, F, F, E, F, E, T, F, F]] [([T, T, E, F, T, T, T, F, F, E, F, T, E, F, F], [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_345 trivial)
    (And.intro n_174 trivial)

theorem n_281 : UpperZero (tf [T, T, T, F, E, T, T, F, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, E, E, T, F, F, F] [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F] (by decide +kernel) n_280) [] [([T, T, E, F, T, T, T, F, F, E, E, T, F, F, F], [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_175 trivial)

theorem n_282 : UpperZero (tf [T, T, T, F, E, T, T, F, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, F, E, T, F, F, F] [T, T, T, F, E, T, T, F, F, E, E, T, F, F, F] (by decide +kernel) n_281) [] [([T, T, E, F, T, T, T, F, E, F, E, T, F, F, F], [T, T, F, E, T, T, T, F, E, F, E, T, F, F, F]), ([T, T, T, F, E, T, E, F, T, F, E, T, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_176 (And.intro n_275 trivial))

theorem n_283 : UpperZero (tf [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F] [T, T, T, F, E, T, T, F, F, T, E, E, F, F, F] (by decide +kernel) n_43) [] [([T, T, E, F, T, T, T, F, E, T, F, E, F, F, F], [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F]), ([T, T, T, F, E, T, E, F, T, T, F, E, F, F, F], [T, T, T, F, E, T, F, E, T, T, F, E, F, F, F]), ([T, T, T, F, E, T, T, F, E, E, F, T, F, F, F], [T, T, T, F, E, T, T, F, E, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_177 (And.intro n_276 (And.intro n_282 trivial)))

theorem n_284 : UpperZero (tf [T, T, T, T, F, F, E, E, T, T, F, F, F, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, T, F, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1114)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_285 : UpperZero (tf [T, T, T, T, F, F, E, E, T, T, F, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, T, F, F, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, T, F, F, F, E, F] [T, T, T, T, F, F, E, E, T, T, F, F, F, F, E] (by decide +kernel) n_284) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_286 : UpperZero (tf [T, T, T, T, F, F, E, E, T, T, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, T, F, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, T, F, F, E, F, F] [T, T, T, T, F, F, E, E, T, T, F, F, F, E, F] (by decide +kernel) n_285) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_287 : UpperZero (tf [T, T, T, T, F, F, E, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, T, F, E, F, F, F] [T, T, T, T, F, F, E, E, T, T, F, F, E, F, F] (by decide +kernel) n_286) [[T, T, T, T, F, F, E, E, T, E, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1117 trivial)
    trivial

theorem n_288 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1125)) [[T, T, T, T, F, F, F, F, E, T, E, T, F, E, F], [T, T, T, T, F, F, F, F, T, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_106 (And.intro z_1126 trivial))
    trivial

theorem n_289 : UpperZero (tf [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F] [T, T, T, T, F, F, F, F, T, E, E, T, F, E, F] (by decide +kernel) n_288) [[T, T, T, T, F, F, F, F, E, T, E, T, E, F, F], [T, T, T, T, F, F, F, F, T, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1128 (And.intro z_92 trivial))
    trivial

theorem n_290 : UpperZero (tf [T, T, T, T, F, F, F, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, F, E, T, E, F, F] [T, T, T, T, F, F, F, F, T, E, E, T, E, F, F] (by decide +kernel) n_289) [[T, T, T, T, F, F, F, E, E, F, T, T, E, F, F], [T, T, T, T, F, F, F, E, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1129 (And.intro z_120 trivial))
    trivial

theorem n_291 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F] [T, T, T, T, F, F, F, E, T, F, E, T, E, F, F] (by decide +kernel) n_290) [[T, T, T, T, F, F, F, E, E, T, F, T, E, F, F], [T, T, T, T, F, F, F, E, T, E, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_270 (And.intro z_129 trivial))
    trivial

theorem n_292 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1123)) [[T, T, T, T, F, F, F, F, E, T, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_113 trivial)
    trivial

theorem n_293 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F] [T, T, T, T, F, F, F, F, E, T, F, T, E, E, F] (by decide +kernel) n_292) [[T, T, T, T, F, F, F, F, E, E, T, T, F, E, F], [T, T, T, T, F, F, F, F, E, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1127 (And.intro z_1130 trivial))
    trivial

theorem n_294 : UpperZero (tf [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F] [T, T, T, T, F, F, F, F, E, T, E, T, F, E, F] (by decide +kernel) n_293) [[T, T, T, T, F, F, F, F, E, E, T, T, E, F, F], [T, T, T, T, F, F, F, F, E, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_140 (And.intro z_141 trivial))
    trivial

theorem n_295 : UpperZero (tf [T, T, T, T, F, F, F, E, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, F, T, E, T, E, F, F] [T, T, T, T, F, F, F, F, E, T, E, T, E, F, F] (by decide +kernel) n_294) [[T, T, T, T, F, F, F, E, F, E, T, T, E, F, F], [T, T, T, T, F, F, F, E, F, T, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_82 (And.intro z_128 trivial))
    trivial

theorem n_296 : UpperZero (tf [T, T, T, T, F, F, F, E, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, E, T, F, T, E, F, F] [T, T, T, T, F, F, F, E, F, T, E, T, E, F, F] (by decide +kernel) n_295) [[T, T, T, T, F, F, F, E, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_136 trivial)
    trivial

theorem n_297 : UpperZero (tf [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F] [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F] (by decide +kernel) n_291) [] [([T, T, T, T, F, F, F, E, E, T, E, T, F, F, F], [T, T, T, T, F, F, F, E, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_296 trivial)

theorem n_298 : UpperZero (tf [T, T, T, T, F, F, E, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, F, T, E, E, T, F, F, F] [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F] (by decide +kernel) n_297) [[T, T, T, T, F, F, E, F, E, T, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1132 trivial)
    trivial

theorem n_299 : UpperZero (tf [T, T, T, T, F, F, E, E, T, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, F, E, T, F, F, F] [T, T, T, T, F, F, E, F, T, E, E, T, F, F, F] (by decide +kernel) n_298) [[T, T, T, T, F, F, E, E, E, F, T, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1133 trivial)
    trivial

theorem n_300 : UpperZero (tf [T, T, T, T, F, F, E, E, T, E, F, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, T, E, F, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, E, E, T, E, F, T, F, F, F] [T, T, T, T, F, F, E, E, T, F, E, T, F, F, F] (by decide +kernel) n_299) [[T, T, T, T, F, F, E, E, E, T, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1134 trivial)
    trivial

theorem n_301 : UpperZero (tf [T, T, T, T, F, E, F, E, T, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, F, E, T, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, F, E, T, T, F, E, F, F, F] [T, T, T, T, F, F, E, E, T, T, F, E, F, F, F] (by decide +kernel) n_287) [] [([T, T, T, E, F, T, F, E, T, T, F, E, F, F, F], [T, T, T, F, E, T, F, E, T, T, F, E, F, F, F]), ([T, T, T, T, F, E, F, E, T, E, F, T, F, F, F], [T, T, T, T, F, F, E, E, T, E, F, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_276 (And.intro n_300 trivial))

theorem n_302 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1137)) [[T, T, T, T, F, F, T, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_246 trivial)
    trivial

theorem n_303 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, E, T, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, F, E, T, E, F, E] [T, T, T, T, F, F, T, F, F, F, E, T, F, E, E] (by decide +kernel) n_302) [[T, T, T, T, F, F, T, F, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_249 trivial)
    trivial

theorem n_304 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, E, T, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, F, E, T, E, E, F] [T, T, T, T, F, F, T, F, F, F, E, T, E, F, E] (by decide +kernel) n_303) [[T, T, T, T, F, F, T, F, F, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_251 trivial)
    trivial

theorem n_305 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, F, T, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, F, T, E, E, F] [T, T, T, T, F, F, T, F, F, F, E, T, E, E, F] (by decide +kernel) n_304) [[T, T, T, T, F, F, T, F, F, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_254 trivial)
    trivial

theorem n_306 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, E, T, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, E, T, F, E, F] [T, T, T, T, F, F, T, F, F, E, F, T, E, E, F] (by decide +kernel) n_305) [[T, T, T, T, F, F, T, F, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1138 trivial)
    trivial

theorem n_307 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, E, T, E, F, F] [T, T, T, T, F, F, T, F, F, E, E, T, F, E, F] (by decide +kernel) n_306) [[T, T, T, T, F, F, T, F, F, E, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1139 trivial)
    trivial

theorem n_308 : UpperZero (tf [T, T, T, T, F, F, T, F, E, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, F, E, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, F, E, T, E, F, F] [T, T, T, T, F, F, T, F, F, E, E, T, E, F, F] (by decide +kernel) n_307) [[T, T, T, T, F, F, T, F, E, F, E, E, T, F, F]] [([T, T, T, T, F, F, E, F, T, F, E, T, E, F, F], [T, T, T, T, F, F, F, E, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_261 trivial)
    (And.intro n_290 trivial)

theorem n_309 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F] [T, T, T, T, F, F, T, F, E, F, E, T, E, F, F] (by decide +kernel) n_308) [[T, T, T, T, F, F, T, F, E, E, F, E, T, F, F]] [([T, T, T, T, F, F, E, F, T, E, F, T, E, F, F], [T, T, T, T, F, F, F, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_264 trivial)
    (And.intro n_291 trivial)

theorem n_310 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, E, T, F, F, F] [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F] (by decide +kernel) n_309) [] [([T, T, T, T, F, F, E, F, T, E, E, T, F, F, F], [T, T, T, T, F, F, F, E, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_297 trivial)

theorem n_311 : UpperZero (tf [T, T, T, T, F, F, T, E, F, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, F, E, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, F, E, E, T, F, F, F] [T, T, T, T, F, F, T, F, E, E, E, T, F, F, F] (by decide +kernel) n_310) [[T, T, T, T, F, F, E, T, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1140 trivial)
    trivial

theorem n_312 : UpperZero (tf [T, T, T, T, F, F, T, E, E, F, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, F, E, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, F, E, T, F, F, F] [T, T, T, T, F, F, T, E, F, E, E, T, F, F, F] (by decide +kernel) n_311) [[T, T, T, T, F, F, E, T, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_154 trivial)
    trivial

theorem n_313 : UpperZero (tf [T, T, T, T, F, F, T, E, E, E, F, T, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, E, F, T, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, E, F, T, F, F, F] [T, T, T, T, F, F, T, E, E, F, E, T, F, F, F] (by decide +kernel) n_312) [[T, T, T, T, F, F, E, T, E, E, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1143 trivial)
    trivial

theorem n_314 : UpperZero (tf [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F] [T, T, T, T, F, F, T, E, E, T, F, E, F, F, F] (by decide +kernel) n_34) [] [([T, T, T, E, F, T, T, F, E, T, F, E, F, F, F], [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F]), ([T, T, T, T, F, E, E, F, T, T, F, E, F, F, F], [T, T, T, T, F, E, F, E, T, T, F, E, F, F, F]), ([T, T, T, T, F, E, T, F, E, E, F, T, F, F, F], [T, T, T, T, F, F, T, E, E, E, F, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_283 (And.intro n_301 (And.intro n_313 trivial)))

theorem n_315 : UpperZero (tf [T, T, T, T, F, E, T, T, F, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, E, F, E, F, F, F] [T, T, T, T, F, E, T, T, F, F, E, E, F, F, F] (by decide +kernel) n_22) [[T, T, T, E, F, T, T, T, F, E, F, E, F, F, F]] [([T, T, T, T, F, E, T, E, F, T, F, E, F, F, F], [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_243 trivial)
    (And.intro n_314 trivial)

theorem n_316 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1144)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_317 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, F, E, F, E, E] [T, T, T, T, F, T, F, F, F, T, F, F, E, E, E] (by decide +kernel) n_316) [[T, T, T, T, F, T, F, F, F, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1147 trivial)
    trivial

theorem n_318 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, F, E, E, F, E] [T, T, T, T, F, T, F, F, F, T, F, E, F, E, E] (by decide +kernel) n_317) [[T, T, T, T, F, T, F, F, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1150 trivial)
    trivial

theorem n_319 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, F, E, E, E, F] [T, T, T, T, F, T, F, F, F, T, F, E, E, F, E] (by decide +kernel) n_318) [[T, T, T, T, F, T, F, F, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1152 trivial)
    trivial

theorem n_320 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, E, F, E, E, F] [T, T, T, T, F, T, F, F, F, T, F, E, E, E, F] (by decide +kernel) n_319) [[T, T, T, T, F, T, F, F, F, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1155 trivial)
    trivial

theorem n_321 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, E, E, F, E, F] [T, T, T, T, F, T, F, F, F, T, E, F, E, E, F] (by decide +kernel) n_320) [[T, T, T, T, F, T, F, F, F, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1156 trivial)
    trivial

theorem n_322 : UpperZero (tf [T, T, T, T, F, T, F, F, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, T, E, E, E, F, F] [T, T, T, T, F, T, F, F, F, T, E, E, F, E, F] (by decide +kernel) n_321) [[T, T, T, T, F, T, F, F, F, E, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1159 trivial)
    trivial

theorem n_323 : UpperZero (tf [T, T, T, T, F, T, F, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, T, F, E, E, F, F] [T, T, T, T, F, T, F, F, F, T, E, E, E, F, F] (by decide +kernel) n_322) [[T, T, T, T, F, T, F, F, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_98 trivial)
    trivial

theorem n_324 : UpperZero (tf [T, T, T, T, F, T, F, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, T, E, F, E, F, F] [T, T, T, T, F, T, F, F, E, T, F, E, E, F, F] (by decide +kernel) n_323) [[T, T, T, T, F, T, F, F, E, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_125 trivial)
    trivial

theorem n_325 : UpperZero (tf [T, T, T, T, F, T, F, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, T, E, E, F, F, F] [T, T, T, T, F, T, F, F, E, T, E, F, E, F, F] (by decide +kernel) n_324) [[T, T, T, T, F, T, F, F, E, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_133 trivial)
    trivial

theorem n_326 : UpperZero (tf [T, T, T, T, F, T, F, E, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, F, T, E, E, F, F, F] [T, T, T, T, F, T, F, F, E, T, E, E, F, F, F] (by decide +kernel) n_325) [[T, T, T, T, F, E, F, T, F, T, E, E, F, F, F], [T, T, T, T, F, T, F, E, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1183 (And.intro z_148 trivial))
    trivial

theorem n_327 : UpperZero (tf [T, T, T, T, F, T, F, E, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, E, T, F, E, F, F, F] [T, T, T, T, F, T, F, E, F, T, E, E, F, F, F] (by decide +kernel) n_326) [[T, T, T, T, F, E, F, T, E, T, F, E, F, F, F], [T, T, T, T, F, T, F, E, E, E, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1185 (And.intro z_1186 trivial))
    trivial

theorem n_328 : UpperZero (tf [T, T, T, T, F, T, F, E, E, T, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, E, T, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, E, T, E, F, F, F, F] [T, T, T, T, F, T, F, E, E, T, F, E, F, F, F] (by decide +kernel) n_327) [[T, T, T, T, F, E, F, T, E, T, E, F, F, F, F], [T, T, T, T, F, T, F, E, E, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1241 (And.intro z_1242 trivial))
    trivial

theorem n_329 : UpperZero (tf [T, T, T, T, F, T, E, F, E, T, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, F, E, T, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, F, E, T, E, F, F, F, F] [T, T, T, T, F, T, F, E, E, T, E, F, F, F, F] (by decide +kernel) n_328) [[T, T, T, T, F, T, E, F, E, E, T, F, F, F, F]] [([T, T, T, T, F, E, T, F, E, T, E, F, F, F, F], [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1247 trivial)
    (And.intro n_314 trivial)

theorem n_330 : UpperZero (tf [T, T, T, T, F, T, E, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, T, F, E, E, F, F, F, F] [T, T, T, T, F, T, F, T, E, E, E, F, F, F, F] (by decide +kernel) n_12) [] [([T, T, T, T, F, E, T, T, F, E, E, F, F, F, F], [T, T, T, T, F, E, T, T, F, E, F, E, F, F, F]), ([T, T, T, T, F, T, E, E, F, T, E, F, F, F, F], [T, T, T, T, F, T, E, F, E, T, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_315 (And.intro n_329 trivial))

theorem n_331 : UpperZero (tf [T, T, T, T, F, T, E, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, T, E, F, E, F, F, F, F] [T, T, T, T, F, T, E, T, F, E, E, F, F, F, F] (by decide +kernel) n_330) [[T, T, T, T, F, E, T, T, E, F, E, F, F, F, F], [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1268 (And.intro z_1280 trivial))
    trivial

theorem n_332 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1281)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_333 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, F, E, F, E, E] [T, T, T, T, F, T, F, F, T, F, F, F, E, E, E] (by decide +kernel) n_332) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_334 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, F, E, E, F, E] [T, T, T, T, F, T, F, F, T, F, F, E, F, E, E] (by decide +kernel) n_333) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_335 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, F, E, E, E, F] [T, T, T, T, F, T, F, F, T, F, F, E, E, F, E] (by decide +kernel) n_334) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_336 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, E, F, E, E, F] [T, T, T, T, F, T, F, F, T, F, F, E, E, E, F] (by decide +kernel) n_335) [[T, T, T, T, F, T, F, F, E, F, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1284 trivial)
    trivial

theorem n_337 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, E, E, F, E, F] [T, T, T, T, F, T, F, F, T, F, E, F, E, E, F] (by decide +kernel) n_336) [[T, T, T, T, F, T, F, F, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1285 trivial)
    trivial

theorem n_338 : UpperZero (tf [T, T, T, T, F, T, F, F, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, F, E, E, E, F, F] [T, T, T, T, F, T, F, F, T, F, E, E, F, E, F] (by decide +kernel) n_337) [[T, T, T, T, F, T, F, F, E, F, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1287 trivial)
    trivial

theorem n_339 : UpperZero (tf [T, T, T, T, F, T, F, F, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, E, F, E, E, F, F] [T, T, T, T, F, T, F, F, T, F, E, E, E, F, F] (by decide +kernel) n_338) [] [([T, T, T, T, F, T, F, F, E, T, F, E, E, F, F], [T, T, T, T, F, T, F, F, F, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_322 trivial)

theorem n_340 : UpperZero (tf [T, T, T, T, F, T, F, F, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, E, E, F, E, F, F] [T, T, T, T, F, T, F, F, T, E, F, E, E, F, F] (by decide +kernel) n_339) [] [([T, T, T, T, F, T, F, F, E, T, E, F, E, F, F], [T, T, T, T, F, T, F, F, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_323 trivial)

theorem n_341 : UpperZero (tf [T, T, T, T, F, T, F, F, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, T, E, E, E, F, F, F] [T, T, T, T, F, T, F, F, T, E, E, F, E, F, F] (by decide +kernel) n_340) [] [([T, T, T, T, F, T, F, F, E, T, E, E, F, F, F], [T, T, T, T, F, T, F, F, E, T, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_324 trivial)

theorem n_342 : UpperZero (tf [T, T, T, T, F, T, F, E, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, T, F, E, E, F, F, F] [T, T, T, T, F, T, F, F, T, E, E, E, F, F, F] (by decide +kernel) n_341) [[T, T, T, T, F, E, F, T, T, F, E, E, F, F, F], [T, T, T, T, F, T, F, E, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1411 (And.intro z_1413 trivial))
    trivial

theorem n_343 : UpperZero (tf [T, T, T, T, F, T, F, E, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, T, E, F, E, F, F, F] [T, T, T, T, F, T, F, E, T, F, E, E, F, F, F] (by decide +kernel) n_342) [[T, T, T, T, F, E, F, T, T, E, F, E, F, F, F]] [([T, T, T, T, F, T, F, E, E, T, F, E, F, F, F], [T, T, T, T, F, T, F, E, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1418 trivial)
    (And.intro n_326 trivial)

theorem n_344 : UpperZero (tf [T, T, T, T, F, T, F, E, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, T, E, E, F, F, F, F] [T, T, T, T, F, T, F, E, T, E, F, E, F, F, F] (by decide +kernel) n_343) [[T, T, T, T, F, E, F, T, T, E, E, F, F, F, F]] [([T, T, T, T, F, T, F, E, E, T, E, F, F, F, F], [T, T, T, T, F, T, F, E, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1421 trivial)
    (And.intro n_327 trivial)

theorem n_345 : UpperZero (tf [T, T, T, T, F, T, E, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, F, T, E, E, F, F, F, F] [T, T, T, T, F, T, F, E, T, E, E, F, F, F, F] (by decide +kernel) n_344) [[T, T, T, T, F, E, T, F, T, E, E, F, F, F, F]] [([T, T, T, T, F, T, E, F, E, T, E, F, F, F, F], [T, T, T, T, F, T, F, E, E, T, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1267 trivial)
    (And.intro n_328 trivial)

theorem n_346 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1422)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_347 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, F, E, F, E, E] [T, T, T, T, F, F, T, F, T, F, F, F, E, E, E] (by decide +kernel) n_346) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_348 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, F, E, E, F, E] [T, T, T, T, F, F, T, F, T, F, F, E, F, E, E] (by decide +kernel) n_347) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_349 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, F, E, E, E, F] [T, T, T, T, F, F, T, F, T, F, F, E, E, F, E] (by decide +kernel) n_348) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_350 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, E, F, E, E, F] [T, T, T, T, F, F, T, F, T, F, F, E, E, E, F] (by decide +kernel) n_349) [[T, T, T, T, F, F, T, F, E, F, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1426 trivial)
    trivial

theorem n_351 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, E, E, F, E, F] [T, T, T, T, F, F, T, F, T, F, E, F, E, E, F] (by decide +kernel) n_350) [[T, T, T, T, F, F, T, F, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1428 trivial)
    trivial

theorem n_352 : UpperZero (tf [T, T, T, T, F, F, T, F, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, F, E, E, E, F, F] [T, T, T, T, F, F, T, F, T, F, E, E, F, E, F] (by decide +kernel) n_351) [[T, T, T, T, F, F, T, F, E, F, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1430 trivial)
    trivial

theorem n_353 : UpperZero (tf [T, T, T, T, F, F, T, F, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, E, F, E, E, F, F] [T, T, T, T, F, F, T, F, T, F, E, E, E, F, F] (by decide +kernel) n_352) [] [([T, T, T, T, F, F, T, F, E, T, F, E, E, F, F], [T, T, T, T, F, F, T, F, F, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_29 trivial)

theorem n_354 : UpperZero (tf [T, T, T, T, F, F, T, F, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, E, E, F, E, F, F] [T, T, T, T, F, F, T, F, T, E, F, E, E, F, F] (by decide +kernel) n_353) [] [([T, T, T, T, F, F, T, F, E, T, E, F, E, F, F], [T, T, T, T, F, F, T, F, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_30 trivial)

theorem n_355 : UpperZero (tf [T, T, T, T, F, F, T, F, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, T, E, E, E, F, F, F] [T, T, T, T, F, F, T, F, T, E, E, F, E, F, F] (by decide +kernel) n_354) [] [([T, T, T, T, F, F, T, F, E, T, E, E, F, F, F], [T, T, T, T, F, F, T, F, E, T, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_31 trivial)

theorem n_356 : UpperZero (tf [T, T, T, T, F, F, T, E, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, T, F, E, E, F, F, F] [T, T, T, T, F, F, T, F, T, E, E, E, F, F, F] (by decide +kernel) n_355) [[T, T, T, T, F, F, E, T, T, F, E, E, F, F, F], [T, T, T, T, F, F, T, E, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_146 (And.intro z_1265 trivial))
    trivial

theorem n_357 : UpperZero (tf [T, T, T, T, F, F, T, E, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, T, E, F, E, F, F, F] [T, T, T, T, F, F, T, E, T, F, E, E, F, F, F] (by decide +kernel) n_356) [[T, T, T, T, F, F, E, T, T, E, F, E, F, F, F]] [([T, T, T, T, F, F, T, E, E, T, F, E, F, F, F], [T, T, T, T, F, F, T, E, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_150 trivial)
    (And.intro n_33 trivial)

theorem n_358 : UpperZero (tf [T, T, T, T, F, F, T, E, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, T, E, E, F, F, F, F] [T, T, T, T, F, F, T, E, T, E, F, E, F, F, F] (by decide +kernel) n_357) [[T, T, T, T, F, F, E, T, T, E, E, F, F, F, F]] [([T, T, T, T, F, F, T, E, E, T, E, F, F, F, F], [T, T, T, T, F, F, T, E, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_156 trivial)
    (And.intro n_34 trivial)

theorem n_359 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1432)) [[E, F, T, T, T, T, T, F, T, F, F, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1435 trivial)
    trivial

theorem n_360 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1433)) [] [([T, E, F, T, T, T, T, F, T, F, F, F, F, E, E], [T, F, E, T, T, T, T, F, T, F, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_359 trivial)

theorem n_361 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, F, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, F, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1434)) [] [([T, T, E, F, T, T, T, F, T, F, F, F, F, E, E], [T, T, F, E, T, T, T, F, T, F, F, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_360 trivial)

theorem n_362 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, F, F, E, F, E] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, F, F, E, F, E] [T, T, T, F, E, T, T, F, T, F, F, F, F, E, E] (by decide +kernel) n_361) [[T, T, E, F, T, T, T, F, T, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1437 trivial)
    trivial

theorem n_363 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, F, F, E, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, F, F, E, E, F] [T, T, T, F, E, T, T, F, T, F, F, F, E, F, E] (by decide +kernel) n_362) [[T, T, E, F, T, T, T, F, T, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1440 trivial)
    trivial

theorem n_364 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, F, E, F, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, F, E, F, E, F] [T, T, T, F, E, T, T, F, T, F, F, F, E, E, F] (by decide +kernel) n_363) [[T, T, E, F, T, T, T, F, T, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1444 trivial)
    trivial

theorem n_365 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, F, E, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, F, E, E, F, F] [T, T, T, F, E, T, T, F, T, F, F, E, F, E, F] (by decide +kernel) n_364) [[T, T, E, F, T, T, T, F, T, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1448 trivial)
    trivial

theorem n_366 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, E, F, E, F, F] [T, T, T, F, E, T, T, F, T, F, F, E, E, F, F] (by decide +kernel) n_365) [[T, T, E, F, T, T, T, F, T, F, E, F, E, F, F], [T, T, T, F, E, T, T, F, E, F, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1473 (And.intro z_1486 trivial))
    trivial

theorem n_367 : UpperZero (tf [T, T, T, F, E, T, T, F, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, F, E, E, F, F, F] [T, T, T, F, E, T, T, F, T, F, E, F, E, F, F] (by decide +kernel) n_366) [[T, T, E, F, T, T, T, F, T, F, E, E, F, F, F], [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1585 (And.intro z_1598 trivial))
    trivial

theorem n_368 : UpperZero (tf [T, T, T, F, E, T, T, F, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, E, F, E, F, F, F] [T, T, T, F, E, T, T, F, T, F, E, E, F, F, F] (by decide +kernel) n_367) [[T, T, E, F, T, T, T, F, T, E, F, E, F, F, F]] [([T, T, T, F, E, T, T, F, E, T, F, E, F, F, F], [T, T, T, F, E, T, T, F, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1602 trivial)
    (And.intro n_43 trivial)

theorem n_369 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, F, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, F, F, E, F, E] [T, T, F, E, T, T, T, F, T, F, F, F, F, E, E] (by decide +kernel) n_360) [[T, E, F, T, T, T, T, F, T, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1604 trivial)
    trivial

theorem n_370 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, F, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, F, F, E, E, F] [T, T, F, E, T, T, T, F, T, F, F, F, E, F, E] (by decide +kernel) n_369) [[T, E, F, T, T, T, T, F, T, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1607 trivial)
    trivial

theorem n_371 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, F, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, F, E, F, E, F] [T, T, F, E, T, T, T, F, T, F, F, F, E, E, F] (by decide +kernel) n_370) [[T, E, F, T, T, T, T, F, T, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1609 trivial)
    trivial

theorem n_372 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, F, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, F, E, E, F, F] [T, T, F, E, T, T, T, F, T, F, F, E, F, E, F] (by decide +kernel) n_371) [[T, E, F, T, T, T, T, F, T, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1611 trivial)
    trivial

theorem n_373 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, E, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, E, F, E, F, F] [T, T, F, E, T, T, T, F, T, F, F, E, E, F, F] (by decide +kernel) n_372) [[T, E, F, T, T, T, T, F, T, F, E, F, E, F, F], [T, T, F, E, T, T, T, F, E, F, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1613 (And.intro z_1472 trivial))
    trivial

theorem n_374 : UpperZero (tf [T, T, F, E, T, T, T, F, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, F, E, E, F, F, F] [T, T, F, E, T, T, T, F, T, F, E, F, E, F, F] (by decide +kernel) n_373) [[T, E, F, T, T, T, T, F, T, F, E, E, F, F, F], [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1618 (And.intro z_1584 trivial))
    trivial

theorem n_375 : UpperZero (tf [T, T, F, E, T, T, T, F, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, E, F, E, F, F, F] [T, T, F, E, T, T, T, F, T, F, E, E, F, F, F] (by decide +kernel) n_374) [[T, E, F, T, T, T, T, F, T, E, F, E, F, F, F]] [([T, T, F, E, T, T, T, F, E, T, F, E, F, F, F], [T, T, F, E, T, T, T, F, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1620 trivial)
    (And.intro n_49 trivial)

theorem n_376 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, F, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, F, F, E, F, E] [T, F, E, T, T, T, T, F, T, F, F, F, F, E, E] (by decide +kernel) n_359) [[E, F, T, T, T, T, T, F, T, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1621 trivial)
    trivial

theorem n_377 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, F, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, F, F, E, E, F] [T, F, E, T, T, T, T, F, T, F, F, F, E, F, E] (by decide +kernel) n_376) [[E, F, T, T, T, T, T, F, T, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1622 trivial)
    trivial

theorem n_378 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, F, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, F, E, F, E, F] [T, F, E, T, T, T, T, F, T, F, F, F, E, E, F] (by decide +kernel) n_377) [[E, F, T, T, T, T, T, F, T, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1623 trivial)
    trivial

theorem n_379 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, F, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, F, E, E, F, F] [T, F, E, T, T, T, T, F, T, F, F, E, F, E, F] (by decide +kernel) n_378) [[E, F, T, T, T, T, T, F, T, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1624 trivial)
    trivial

theorem n_380 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, E, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, E, F, E, F, F] [T, F, E, T, T, T, T, F, T, F, F, E, E, F, F] (by decide +kernel) n_379) [[E, F, T, T, T, T, T, F, T, F, E, F, E, F, F], [T, F, E, T, T, T, T, F, E, F, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1625 (And.intro z_1466 trivial))
    trivial

theorem n_381 : UpperZero (tf [T, F, E, T, T, T, T, F, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, F, E, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, F, E, E, F, F, F] [T, F, E, T, T, T, T, F, T, F, E, F, E, F, F] (by decide +kernel) n_380) [[E, F, T, T, T, T, T, F, T, F, E, E, F, F, F], [T, F, E, T, T, T, T, F, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1626 (And.intro z_1557 trivial))
    trivial

theorem n_382 : UpperZero (tf [T, F, E, T, T, T, T, F, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, E, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, E, F, E, F, F, F] [T, F, E, T, T, T, T, F, T, F, E, E, F, F, F] (by decide +kernel) n_381) [[E, F, T, T, T, T, T, F, T, E, F, E, F, F, F]] [([T, F, E, T, T, T, T, F, E, T, F, E, F, F, F], [T, F, E, T, T, T, T, F, F, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1627 trivial)
    (And.intro n_55 trivial)

theorem n_383 : UpperZero (tf [T, F, E, T, T, T, T, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, T, E, E, F, F, F, F] [T, F, E, T, T, T, T, F, T, E, F, E, F, F, F] (by decide +kernel) n_382) [[E, F, T, T, T, T, T, F, T, E, E, F, F, F, F]] [([T, F, E, T, T, T, T, F, E, T, E, F, F, F, F], [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1628 trivial)
    (And.intro n_110 trivial)

theorem n_384 : UpperZero (tf [T, T, F, E, T, T, T, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, T, E, E, F, F, F, F] [T, T, F, E, T, T, T, F, T, E, F, E, F, F, F] (by decide +kernel) n_375) [] [([T, E, F, T, T, T, T, F, T, E, E, F, F, F, F], [T, F, E, T, T, T, T, F, T, E, E, F, F, F, F]), ([T, T, F, E, T, T, T, F, E, T, E, F, F, F, F], [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_383 (And.intro n_177 trivial))

theorem n_385 : UpperZero (tf [T, T, T, F, E, T, T, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, T, E, E, F, F, F, F] [T, T, T, F, E, T, T, F, T, E, F, E, F, F, F] (by decide +kernel) n_368) [] [([T, T, E, F, T, T, T, F, T, E, E, F, F, F, F], [T, T, F, E, T, T, T, F, T, E, E, F, F, F, F]), ([T, T, T, F, E, T, T, F, E, T, E, F, F, F, F], [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_384 (And.intro n_283 trivial))

theorem n_386 : UpperZero (tf [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F] [T, T, T, T, F, F, T, E, T, E, E, F, F, F, F] (by decide +kernel) n_358) [] [([T, T, T, E, F, T, T, F, T, E, E, F, F, F, F], [T, T, T, F, E, T, T, F, T, E, E, F, F, F, F]), ([T, T, T, T, F, E, T, F, E, T, E, F, F, F, F], [T, T, T, T, F, E, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_385 (And.intro n_314 trivial))

theorem n_387 : UpperZero (tf [T, T, T, T, F, T, F, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1631)) [[T, T, T, T, F, T, F, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1146 trivial)
    trivial

theorem n_388 : UpperZero (tf [T, T, T, T, F, T, F, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1632)) [] [([T, T, T, T, F, T, F, F, F, F, E, T, E, F, E], [T, T, T, T, F, T, F, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_387 trivial)

theorem n_389 : UpperZero (tf [T, T, T, T, F, T, F, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, F, T, E, E, E, F] [T, T, T, T, F, T, F, F, F, F, T, E, E, F, E] (by decide +kernel) n_388) [[T, T, T, T, F, T, F, F, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1633 trivial)
    trivial

theorem n_390 : UpperZero (tf [T, T, T, T, F, T, F, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, E, T, F, E, E, F] [T, T, T, T, F, T, F, F, F, F, T, E, E, E, F] (by decide +kernel) n_389) [[T, T, T, T, F, T, F, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1283 trivial)
    trivial

theorem n_391 : UpperZero (tf [T, T, T, T, F, T, F, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, E, T, E, F, E, F] [T, T, T, T, F, T, F, F, F, E, T, F, E, E, F] (by decide +kernel) n_390) [[T, T, T, T, F, T, F, F, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1158 trivial)
    trivial

theorem n_392 : UpperZero (tf [T, T, T, T, F, T, F, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, F, E, T, E, E, F, F] [T, T, T, T, F, T, F, F, F, E, T, E, F, E, F] (by decide +kernel) n_391) [[T, T, T, T, F, T, F, F, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1286 trivial)
    trivial

theorem n_393 : UpperZero (tf [T, T, T, T, F, T, F, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, F, T, E, E, F, F] [T, T, T, T, F, T, F, F, F, E, T, E, E, F, F] (by decide +kernel) n_392) [[T, T, T, T, F, T, F, F, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1635 trivial)
    trivial

theorem n_394 : UpperZero (tf [T, T, T, T, F, T, F, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, E, T, F, E, F, F] [T, T, T, T, F, T, F, F, E, F, T, E, E, F, F] (by decide +kernel) n_393) [[T, T, T, T, F, T, F, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1636 trivial)
    trivial

theorem n_395 : UpperZero (tf [T, T, T, T, F, T, F, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, F, E, E, T, E, F, F, F] [T, T, T, T, F, T, F, F, E, E, T, F, E, F, F] (by decide +kernel) n_394) [[T, T, T, T, F, T, F, F, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_147 trivial)
    trivial

theorem n_396 : UpperZero (tf [T, T, T, T, F, T, F, E, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, F, E, T, E, F, F, F] [T, T, T, T, F, T, F, F, E, E, T, E, F, F, F] (by decide +kernel) n_395) [[T, T, T, T, F, E, F, T, F, E, T, E, F, F, F], [T, T, T, T, F, T, F, E, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1638 (And.intro z_1412 trivial))
    trivial

theorem n_397 : UpperZero (tf [T, T, T, T, F, T, F, E, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, E, F, T, E, F, F, F] [T, T, T, T, F, T, F, E, F, E, T, E, F, F, F] (by decide +kernel) n_396) [[T, T, T, T, F, E, F, T, E, F, T, E, F, F, F], [T, T, T, T, F, T, F, E, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1275 (And.intro z_157 trivial))
    trivial

theorem n_398 : UpperZero (tf [T, T, T, T, F, T, F, E, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, F, E, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, F, E, E, E, T, F, F, F, F] [T, T, T, T, F, T, F, E, E, F, T, E, F, F, F] (by decide +kernel) n_397) [[T, T, T, T, F, E, F, T, E, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2250 trivial)
    trivial

theorem n_399 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2251)) [] [([T, T, T, T, F, F, T, F, F, F, E, T, E, F, E], [T, T, T, T, F, F, T, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_302 trivial)

theorem n_400 : UpperZero (tf [T, T, T, T, F, F, T, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, F, T, E, E, E, F] [T, T, T, T, F, F, T, F, F, F, T, E, E, F, E] (by decide +kernel) n_399) [] [([T, T, T, T, F, F, T, F, F, F, E, T, E, E, F], [T, T, T, T, F, F, T, F, F, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_303 trivial)

theorem n_401 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, T, F, E, E, F] [T, T, T, T, F, F, T, F, F, F, T, E, E, E, F] (by decide +kernel) n_400) [[T, T, T, T, F, F, T, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1425 trivial)
    trivial

theorem n_402 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, T, E, F, E, F] [T, T, T, T, F, F, T, F, F, E, T, F, E, E, F] (by decide +kernel) n_401) [] [([T, T, T, T, F, F, T, F, F, E, E, T, F, E, F], [T, T, T, T, F, F, T, F, F, E, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_305 trivial)

theorem n_403 : UpperZero (tf [T, T, T, T, F, F, T, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, F, E, T, E, E, F, F] [T, T, T, T, F, F, T, F, F, E, T, E, F, E, F] (by decide +kernel) n_402) [] [([T, T, T, T, F, F, T, F, F, E, E, T, E, F, F], [T, T, T, T, F, F, T, F, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_306 trivial)

theorem n_404 : UpperZero (tf [T, T, T, T, F, F, T, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, F, T, E, E, F, F] [T, T, T, T, F, F, T, F, F, E, T, E, E, F, F] (by decide +kernel) n_403) [[T, T, T, T, F, F, E, F, T, F, T, E, E, F, F]] [([T, T, T, T, F, F, T, F, E, F, E, T, E, F, F], [T, T, T, T, F, F, T, F, F, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2252 trivial)
    (And.intro n_307 trivial)

theorem n_405 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, T, F, E, F, F] [T, T, T, T, F, F, T, F, E, F, T, E, E, F, F] (by decide +kernel) n_404) [[T, T, T, T, F, F, E, F, T, E, T, F, E, F, F], [T, T, T, T, F, F, T, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2254 (And.intro z_2255 trivial))
    trivial

theorem n_406 : UpperZero (tf [T, T, T, T, F, F, T, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, F, E, E, T, E, F, F, F] [T, T, T, T, F, F, T, F, E, E, T, F, E, F, F] (by decide +kernel) n_405) [[T, T, T, T, F, F, E, F, T, E, T, E, F, F, F]] [([T, T, T, T, F, F, T, F, E, E, E, T, F, F, F], [T, T, T, T, F, F, T, F, E, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1244 trivial)
    (And.intro n_309 trivial)

theorem n_407 : UpperZero (tf [T, T, T, T, F, F, T, E, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, F, E, T, E, F, F, F] [T, T, T, T, F, F, T, F, E, E, T, E, F, F, F] (by decide +kernel) n_406) [[T, T, T, T, F, F, E, T, F, E, T, E, F, F, F]] [([T, T, T, T, F, F, T, E, F, E, E, T, F, F, F], [T, T, T, T, F, F, T, F, E, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_145 trivial)
    (And.intro n_310 trivial)

theorem n_408 : UpperZero (tf [T, T, T, T, F, F, T, E, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, F, T, E, F, F, F] [T, T, T, T, F, F, T, E, F, E, T, E, F, F, F] (by decide +kernel) n_407) [[T, T, T, T, F, F, E, T, E, F, T, E, F, F, F]] [([T, T, T, T, F, F, T, E, E, F, E, T, F, F, F], [T, T, T, T, F, F, T, E, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1245 trivial)
    (And.intro n_311 trivial)

theorem n_409 : UpperZero (tf [T, T, T, T, F, F, T, E, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, T, E, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, F, T, E, E, E, T, F, F, F, F] [T, T, T, T, F, F, T, E, E, F, T, E, F, F, F] (by decide +kernel) n_408) [[T, T, T, T, F, F, E, T, E, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1240 trivial)
    trivial

theorem n_410 : UpperZero (tf [T, T, T, T, F, T, E, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, F, E, E, T, F, F, F, F] [T, T, T, T, F, T, F, E, E, E, T, F, F, F, F] (by decide +kernel) n_398) [] [([T, T, T, T, F, E, T, F, E, E, T, F, F, F, F], [T, T, T, T, F, F, T, E, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_409 trivial)

theorem n_411 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2257)) [[E, F, T, T, T, T, T, F, F, F, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2260 trivial)
    trivial

theorem n_412 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2258)) [] [([T, E, F, T, T, T, T, F, F, F, T, F, F, E, E], [T, F, E, T, T, T, T, F, F, F, T, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_411 trivial)

theorem n_413 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2259)) [] [([T, T, E, F, T, T, T, F, F, F, T, F, F, E, E], [T, T, F, E, T, T, T, F, F, F, T, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_412 trivial)

theorem n_414 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, T, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, T, F, E, F, E] [T, T, F, E, T, T, T, F, F, F, T, F, F, E, E] (by decide +kernel) n_412) [[T, E, F, T, T, T, T, F, F, F, T, F, E, F, E], [T, T, F, E, T, T, T, F, F, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2266 (And.intro z_2268 trivial))
    trivial

theorem n_415 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, T, F, E, F, E] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, T, F, E, F, E] [T, T, T, F, E, T, T, F, F, F, T, F, F, E, E] (by decide +kernel) n_413) [[T, T, T, F, E, T, T, F, F, F, E, F, T, F, E]] [([T, T, E, F, T, T, T, F, F, F, T, F, E, F, E], [T, T, F, E, T, T, T, F, F, F, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2270 trivial)
    (And.intro n_414 trivial)

theorem n_416 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, T, F, E, E, F] [T, T, T, F, E, T, T, F, F, F, T, F, E, F, E] (by decide +kernel) n_415) [[T, T, E, F, T, T, T, F, F, F, T, F, E, E, F], [T, T, T, F, E, T, T, F, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2277 (And.intro z_2279 trivial))
    trivial

theorem n_417 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, T, E, F, E, F] [T, T, T, F, E, T, T, F, F, F, T, F, E, E, F] (by decide +kernel) n_416) [[T, T, E, F, T, T, T, F, F, F, T, E, F, E, F]] [([T, T, T, F, E, T, T, F, F, F, E, T, F, E, F], [T, T, T, F, E, T, T, F, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2286 trivial)
    (And.intro n_277 trivial)

theorem n_418 : UpperZero (tf [T, T, T, F, E, T, T, F, F, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, F, T, E, E, F, F] [T, T, T, F, E, T, T, F, F, F, T, E, F, E, F] (by decide +kernel) n_417) [[T, T, E, F, T, T, T, F, F, F, T, E, E, F, F]] [([T, T, T, F, E, T, T, F, F, F, E, T, E, F, F], [T, T, T, F, E, T, T, F, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2289 trivial)
    (And.intro n_278 trivial)

theorem n_419 : UpperZero (tf [T, T, T, F, E, T, T, F, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, E, T, F, E, F, F] [T, T, T, F, E, T, T, F, F, F, T, E, E, F, F] (by decide +kernel) n_418) [[T, T, E, F, T, T, T, F, F, E, T, F, E, F, F], [T, T, T, F, E, T, T, F, F, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2290 (And.intro z_1485 trivial))
    trivial

theorem n_420 : UpperZero (tf [T, T, T, F, E, T, T, F, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, F, E, T, E, F, F, F] [T, T, T, F, E, T, T, F, F, E, T, F, E, F, F] (by decide +kernel) n_419) [[T, T, E, F, T, T, T, F, F, E, T, E, F, F, F]] [([T, T, T, F, E, T, T, F, F, E, E, T, F, F, F], [T, T, T, F, E, T, T, F, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2291 trivial)
    (And.intro n_280 trivial)

theorem n_421 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, T, F, E, E, F] [T, T, F, E, T, T, T, F, F, F, T, F, E, F, E] (by decide +kernel) n_414) [[T, E, F, T, T, T, T, F, F, F, T, F, E, E, F], [T, T, F, E, T, T, T, F, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2296 (And.intro z_2276 trivial))
    trivial

theorem n_422 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, T, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, T, E, F, E, F] [T, T, F, E, T, T, T, F, F, F, T, F, E, E, F] (by decide +kernel) n_421) [[T, E, F, T, T, T, T, F, F, F, T, E, F, E, F]] [([T, T, F, E, T, T, T, F, F, F, E, T, F, E, F], [T, T, F, E, T, T, T, F, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2298 trivial)
    (And.intro n_171 trivial)

theorem n_423 : UpperZero (tf [T, T, F, E, T, T, T, F, F, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, F, T, E, E, F, F] [T, T, F, E, T, T, T, F, F, F, T, E, F, E, F] (by decide +kernel) n_422) [[T, E, F, T, T, T, T, F, F, F, T, E, E, F, F]] [([T, T, F, E, T, T, T, F, F, F, E, T, E, F, F], [T, T, F, E, T, T, T, F, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2299 trivial)
    (And.intro n_172 trivial)

theorem n_424 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, T, F, E, F, F] [T, T, F, E, T, T, T, F, F, F, T, E, E, F, F] (by decide +kernel) n_423) [[T, E, F, T, T, T, T, F, F, E, T, F, E, F, F], [T, T, F, E, T, T, T, F, F, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2300 (And.intro z_1471 trivial))
    trivial

theorem n_425 : UpperZero (tf [T, T, F, E, T, T, T, F, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, F, E, T, E, F, F, F] [T, T, F, E, T, T, T, F, F, E, T, F, E, F, F] (by decide +kernel) n_424) [[T, E, F, T, T, T, T, F, F, E, T, E, F, F, F]] [([T, T, F, E, T, T, T, F, F, E, E, T, F, F, F], [T, T, F, E, T, T, T, F, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2301 trivial)
    (And.intro n_174 trivial)

theorem n_426 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2352)) [[E, F, T, T, T, T, F, F, T, F, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2354 trivial)
    trivial

theorem n_427 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2353)) [] [([T, E, F, T, T, T, F, F, T, F, T, F, F, E, E], [T, F, E, T, T, T, F, F, T, F, T, F, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_426 trivial)

theorem n_428 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, T, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, T, F, E, F, E] [T, T, F, E, T, T, F, F, T, F, T, F, F, E, E] (by decide +kernel) n_427) [[T, E, F, T, T, T, F, F, T, F, T, F, E, F, E]] [([T, T, F, E, T, T, F, F, T, F, E, F, T, F, E], [T, T, F, E, T, T, F, F, T, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2357 trivial)
    (And.intro n_160 trivial)

theorem n_429 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, T, F, E, E, F] [T, T, F, E, T, T, F, F, T, F, T, F, E, F, E] (by decide +kernel) n_428) [[T, E, F, T, T, T, F, F, T, F, T, F, E, E, F]] [([T, T, F, E, T, T, F, F, T, F, E, F, T, E, F], [T, T, F, E, T, T, F, F, T, F, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2363 trivial)
    (And.intro n_161 trivial)

theorem n_430 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, T, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, T, E, F, E, F] [T, T, F, E, T, T, F, F, T, F, T, F, E, E, F] (by decide +kernel) n_429) [[T, E, F, T, T, T, F, F, T, F, T, E, F, E, F]] [([T, T, F, E, T, T, F, F, T, F, E, T, F, E, F], [T, T, F, E, T, T, F, F, T, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2369 trivial)
    (And.intro n_147 trivial)

theorem n_431 : UpperZero (tf [T, T, F, E, T, T, F, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, F, T, E, E, F, F] [T, T, F, E, T, T, F, F, T, F, T, E, F, E, F] (by decide +kernel) n_430) [[T, E, F, T, T, T, F, F, T, F, T, E, E, F, F]] [([T, T, F, E, T, T, F, F, T, F, E, T, E, F, F], [T, T, F, E, T, T, F, F, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 trivial)
    (And.intro n_148 trivial)

theorem n_432 : UpperZero (tf [T, T, F, E, T, T, F, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, E, T, F, E, F, F] [T, T, F, E, T, T, F, F, T, F, T, E, E, F, F] (by decide +kernel) n_431) [[T, E, F, T, T, T, F, F, T, E, T, F, E, F, F], [T, T, F, E, T, T, F, F, E, T, T, F, E, F, F], [T, T, F, E, T, T, F, F, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2379 (And.intro z_1168 (And.intro z_1469 trivial)))
    trivial

theorem n_433 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, T, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, T, F, E, F, E] [T, F, E, T, T, T, F, F, T, F, T, F, F, E, E] (by decide +kernel) n_426) [[E, F, T, T, T, T, F, F, T, F, T, F, E, F, E]] [([T, F, E, T, T, T, F, F, T, F, E, F, T, F, E], [T, F, E, T, T, T, F, F, T, F, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2380 trivial)
    (And.intro n_93 trivial)

theorem n_434 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, T, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, T, F, E, E, F] [T, F, E, T, T, T, F, F, T, F, T, F, E, F, E] (by decide +kernel) n_433) [[E, F, T, T, T, T, F, F, T, F, T, F, E, E, F]] [([T, F, E, T, T, T, F, F, T, F, E, F, T, E, F], [T, F, E, T, T, T, F, F, T, F, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2381 trivial)
    (And.intro n_94 trivial)

theorem n_435 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, T, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, T, E, F, E, F] [T, F, E, T, T, T, F, F, T, F, T, F, E, E, F] (by decide +kernel) n_434) [[E, F, T, T, T, T, F, F, T, F, T, E, F, E, F]] [([T, F, E, T, T, T, F, F, T, F, E, T, F, E, F], [T, F, E, T, T, T, F, F, T, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 trivial)
    (And.intro n_80 trivial)

theorem n_436 : UpperZero (tf [T, F, E, T, T, T, F, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, F, T, E, E, F, F] [T, F, E, T, T, T, F, F, T, F, T, E, F, E, F] (by decide +kernel) n_435) [[E, F, T, T, T, T, F, F, T, F, T, E, E, F, F]] [([T, F, E, T, T, T, F, F, T, F, E, T, E, F, F], [T, F, E, T, T, T, F, F, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2383 trivial)
    (And.intro n_81 trivial)

theorem n_437 : UpperZero (tf [T, F, E, T, T, T, F, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, E, T, F, E, F, F] [T, F, E, T, T, T, F, F, T, F, T, E, E, F, F] (by decide +kernel) n_436) [[E, F, T, T, T, T, F, F, T, E, T, F, E, F, F], [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F], [T, F, E, T, T, T, F, F, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2384 (And.intro z_1164 (And.intro z_1463 trivial)))
    trivial

theorem n_438 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2388)) [[E, F, T, T, T, T, F, F, E, T, T, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2389 trivial)
    trivial

theorem n_439 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, T, T, F, F, E, F] [T, F, E, T, T, T, F, F, E, T, T, F, F, F, E] (by decide +kernel) n_438) [[E, F, T, T, T, T, F, F, E, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2390 trivial)
    trivial

theorem n_440 : UpperZero (tf [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F] [T, F, E, T, T, T, F, F, E, T, T, F, F, E, F] (by decide +kernel) n_439) [[E, F, T, T, T, T, F, F, E, T, T, F, E, F, F], [T, F, E, T, T, T, F, F, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2385 (And.intro z_1332 trivial))
    trivial

theorem n_441 : UpperZero (tf [T, F, E, T, T, T, F, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, F, T, E, T, E, F, F, F] [T, F, E, T, T, T, F, F, T, E, T, F, E, F, F] (by decide +kernel) n_437) [[E, F, T, T, T, T, F, F, T, E, T, E, F, F, F]] [([T, F, E, T, T, T, F, F, E, T, T, E, F, F, F], [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F]), ([T, F, E, T, T, T, F, F, T, E, E, T, F, F, F], [T, F, E, T, T, T, F, F, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2386 trivial)
    (And.intro n_440 (And.intro n_97 trivial))

theorem n_442 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2391)) [] [([T, E, F, T, T, T, F, F, E, T, T, F, F, F, E], [T, F, E, T, T, T, F, F, E, T, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_438 trivial)

theorem n_443 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, T, T, F, F, E, F] [T, T, F, E, T, T, F, F, E, T, T, F, F, F, E] (by decide +kernel) n_442) [] [([T, E, F, T, T, T, F, F, E, T, T, F, F, E, F], [T, F, E, T, T, T, F, F, E, T, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_439 trivial)

theorem n_444 : UpperZero (tf [T, T, F, E, T, T, F, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, E, T, T, F, E, F, F] [T, T, F, E, T, T, F, F, E, T, T, F, F, E, F] (by decide +kernel) n_443) [[T, T, F, E, T, T, F, F, E, T, E, F, T, F, F]] [([T, E, F, T, T, T, F, F, E, T, T, F, E, F, F], [T, F, E, T, T, T, F, F, E, T, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1370 trivial)
    (And.intro n_440 trivial)

theorem n_445 : UpperZero (tf [T, T, F, E, T, T, F, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, F, T, E, T, E, F, F, F] [T, T, F, E, T, T, F, F, T, E, T, F, E, F, F] (by decide +kernel) n_432) [] [([T, E, F, T, T, T, F, F, T, E, T, E, F, F, F], [T, F, E, T, T, T, F, F, T, E, T, E, F, F, F]), ([T, T, F, E, T, T, F, F, E, T, T, E, F, F, F], [T, T, F, E, T, T, F, F, E, T, T, F, E, F, F]), ([T, T, F, E, T, T, F, F, T, E, E, T, F, F, F], [T, T, F, E, T, T, F, F, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_441 (And.intro n_444 (And.intro n_164 trivial)))

theorem n_446 : UpperZero (tf [T, F, E, T, F, E, T, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, T, F, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2397)) [[E, F, T, T, F, E, T, T, T, F, T, F, F, F, E], [T, F, E, E, F, T, T, T, T, F, T, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_2406 trivial))
    trivial

theorem n_447 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2398)) [[E, F, T, T, T, F, E, T, T, F, T, F, F, F, E]] [([T, F, E, T, E, F, T, T, T, F, T, F, F, F, E], [T, F, E, T, F, E, T, T, T, F, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2405 trivial)
    (And.intro n_446 trivial)

theorem n_448 : UpperZero (tf [T, T, F, F, E, E, T, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, T, F, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2407)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_449 : UpperZero (tf [T, T, F, E, F, E, T, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, T, F, T, F, F, F, E] (lfZero_of_reply [T, T, F, E, F, E, T, T, T, F, T, F, F, F, E] [T, T, F, F, E, E, T, T, T, F, T, F, F, F, E] (by decide +kernel) n_448) [] [([T, E, F, T, F, E, T, T, T, F, T, F, F, F, E], [T, F, E, T, F, E, T, T, T, F, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_446 trivial)

theorem n_450 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2400)) [] [([T, E, F, T, T, F, E, T, T, F, T, F, F, F, E], [T, F, E, T, T, F, E, T, T, F, T, F, F, F, E]), ([T, T, F, E, E, F, T, T, T, F, T, F, F, F, E], [T, T, F, E, F, E, T, T, T, F, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_447 (And.intro n_449 trivial))

theorem n_451 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, T, F, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, T, F, F, E, F] [T, T, F, E, T, F, E, T, T, F, T, F, F, F, E] (by decide +kernel) n_450) [[T, E, F, T, T, F, E, T, T, F, T, F, F, E, F], [T, T, F, E, E, F, T, T, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2415 (And.intro z_2416 trivial))
    trivial

theorem n_452 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, T, F, E, F, F] [T, T, F, E, T, F, E, T, T, F, T, F, F, E, F] (by decide +kernel) n_451) [[T, E, F, T, T, F, E, T, T, F, T, F, E, F, F], [T, T, F, E, E, F, T, T, T, F, T, F, E, F, F], [T, T, F, E, T, F, E, T, T, F, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2420 (And.intro z_2078 (And.intro z_1579 trivial)))
    trivial

theorem n_453 : UpperZero (tf [T, T, F, E, T, F, E, T, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, E, T, T, F, T, E, F, F, F] [T, T, F, E, T, F, E, T, T, F, T, F, E, F, F] (by decide +kernel) n_452) [[T, E, F, T, T, F, E, T, T, F, T, E, F, F, F], [T, T, F, E, E, F, T, T, T, F, T, E, F, F, F]] [([T, T, F, E, T, F, E, T, T, F, E, T, F, F, F], [T, T, F, E, T, F, E, T, T, F, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 (And.intro z_2421 trivial))
    (And.intro n_136 trivial)

theorem n_454 : UpperZero (tf [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F] [T, T, F, E, T, T, F, F, T, E, T, E, F, F, F] (by decide +kernel) n_445) [[T, E, F, T, T, T, F, E, T, F, T, E, F, F, F]] [([T, T, F, E, T, E, F, T, T, F, T, E, F, F, F], [T, T, F, E, T, F, E, T, T, F, T, E, F, F, F]), ([T, T, F, E, T, T, F, E, T, F, E, T, F, F, F], [T, T, F, E, T, T, F, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 trivial)
    (And.intro n_453 (And.intro n_166 trivial))

theorem n_455 : UpperZero (tf [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F] [T, T, F, E, T, T, T, F, F, E, T, E, F, F, F] (by decide +kernel) n_425) [[T, E, F, T, T, T, T, F, E, F, T, E, F, F, F]] [([T, T, F, E, T, T, E, F, T, F, T, E, F, F, F], [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F]), ([T, T, F, E, T, T, T, F, E, F, E, T, F, F, F], [T, T, F, E, T, T, T, F, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2350 trivial)
    (And.intro n_454 (And.intro n_175 trivial))

theorem n_456 : UpperZero (tf [T, T, T, F, F, T, F, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2425)) [[T, T, T, F, F, T, F, F, E, T, T, F, E, E, F], [T, T, T, F, F, T, F, F, T, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2426 (And.intro z_2428 trivial))
    trivial

theorem n_457 : UpperZero (tf [T, T, T, F, F, T, F, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, T, E, T, E, F, E, F] [T, T, T, F, F, T, F, F, T, E, T, F, E, E, F] (by decide +kernel) n_456) [[T, T, T, F, F, T, F, F, E, T, T, E, F, E, F], [T, T, T, F, F, T, F, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2429 (And.intro z_816 trivial))
    trivial

theorem n_458 : UpperZero (tf [T, T, T, F, F, T, F, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, F, T, E, T, E, E, F, F] [T, T, T, F, F, T, F, F, T, E, T, E, F, E, F] (by decide +kernel) n_457) [[T, T, T, F, F, T, F, F, E, T, T, E, E, F, F]] [([T, T, T, F, F, T, F, F, T, E, E, T, E, F, F], [T, T, T, F, F, T, F, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2430 trivial)
    (And.intro n_181 trivial)

theorem n_459 : UpperZero (tf [T, T, T, F, F, T, F, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, F, T, E, E, F, F] [T, T, T, F, F, T, F, F, T, E, T, E, E, F, F] (by decide +kernel) n_458) [[T, T, T, F, F, E, F, T, T, F, T, E, E, F, F]] [([T, T, T, F, F, T, F, E, T, F, E, T, E, F, F], [T, T, T, F, F, T, F, F, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2431 trivial)
    (And.intro n_182 trivial)

theorem n_460 : UpperZero (tf [T, T, T, F, F, T, F, E, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, E, T, F, E, F, F] [T, T, T, F, F, T, F, E, T, F, T, E, E, F, F] (by decide +kernel) n_459) [[T, T, T, F, F, E, F, T, T, E, T, F, E, F, F], [T, T, T, F, F, T, F, E, E, T, T, F, E, F, F], [T, T, T, F, F, T, F, E, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 (And.intro z_2436 (And.intro z_2437 trivial)))
    trivial

theorem n_461 : UpperZero (tf [T, T, T, F, F, T, F, E, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, F, E, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, F, E, T, E, T, E, F, F, F] [T, T, T, F, F, T, F, E, T, E, T, F, E, F, F] (by decide +kernel) n_460) [[T, T, T, F, F, E, F, T, T, E, T, E, F, F, F], [T, T, T, F, F, T, F, E, E, T, T, E, F, F, F]] [([T, T, T, F, F, T, F, E, T, E, E, T, F, F, F], [T, T, T, F, F, T, F, E, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2440 (And.intro z_2441 trivial))
    (And.intro n_184 trivial)

theorem n_462 : UpperZero (tf [T, T, T, F, F, T, E, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, F, T, E, T, E, F, F, F] [T, T, T, F, F, T, F, E, T, E, T, E, F, F, F] (by decide +kernel) n_461) [[T, T, T, F, F, E, T, F, T, E, T, E, F, F, F], [T, T, T, F, F, T, E, F, E, T, T, E, F, F, F]] [([T, T, T, F, F, T, E, F, T, E, E, T, F, F, F], [T, T, T, F, F, T, F, E, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1230 (And.intro z_1177 trivial))
    (And.intro n_190 trivial)

theorem n_463 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2446)) [[T, T, T, F, F, F, E, F, T, T, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2447 trivial)
    trivial

theorem n_464 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, T, F, E, F, E] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, T, F, E, F, E] [T, T, T, F, F, F, T, F, E, T, T, F, F, E, E] (by decide +kernel) n_463) [[T, T, T, F, F, F, E, F, T, T, T, F, E, F, E]] [([T, T, T, F, F, F, T, F, E, T, E, F, T, F, E], [T, T, T, F, F, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2448 trivial)
    (And.intro n_191 trivial)

theorem n_465 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2444)) [] [([T, T, T, F, F, F, T, F, E, T, T, F, E, E, F], [T, T, T, F, F, F, T, F, E, T, T, F, E, F, E]), ([T, T, T, F, F, F, T, F, T, E, E, F, T, E, F], [T, T, T, F, F, F, T, F, T, E, E, F, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_464 (And.intro n_207 trivial))

theorem n_466 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, T, E, T, E, F, E, F] [T, T, T, F, F, F, T, F, T, E, T, F, E, E, F] (by decide +kernel) n_465) [[T, T, T, F, F, F, T, F, E, T, T, E, F, E, F], [T, T, T, F, F, F, T, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2450 (And.intro z_960 trivial))
    trivial

theorem n_467 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, T, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, T, F, E, E, F] [T, T, T, F, F, F, T, F, E, T, T, F, E, F, E] (by decide +kernel) n_464) [[T, T, T, F, F, F, E, F, T, T, T, F, E, E, F]] [([T, T, T, F, F, F, T, F, E, T, E, F, T, E, F], [T, T, T, F, F, F, T, F, E, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2451 trivial)
    (And.intro n_209 trivial)

theorem n_468 : UpperZero (tf [T, T, T, F, F, F, T, F, E, T, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, E, T, T, E, F, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, E, T, T, E, F, E, F] [T, T, T, F, F, F, T, F, E, T, T, F, E, E, F] (by decide +kernel) n_467) [[T, T, T, F, F, F, E, F, T, T, T, E, F, E, F]] [([T, T, T, F, F, F, T, F, E, T, E, T, F, E, F], [T, T, T, F, F, F, T, F, E, T, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2452 trivial)
    (And.intro n_192 trivial)

theorem n_469 : UpperZero (tf [T, T, T, F, F, F, T, F, T, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, F, T, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, F, T, E, T, E, E, F, F] [T, T, T, F, F, F, T, F, T, E, T, E, F, E, F] (by decide +kernel) n_466) [] [([T, T, T, F, F, F, T, F, E, T, T, E, E, F, F], [T, T, T, F, F, F, T, F, E, T, T, E, F, E, F]), ([T, T, T, F, F, F, T, F, T, E, E, T, E, F, F], [T, T, T, F, F, F, T, F, T, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_468 (And.intro n_195 trivial))

theorem n_470 : UpperZero (tf [T, T, T, F, F, F, T, E, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, T, F, T, E, E, F, F] [T, T, T, F, F, F, T, F, T, E, T, E, E, F, F] (by decide +kernel) n_469) [[T, T, T, F, F, F, E, T, T, F, T, E, E, F, F]] [([T, T, T, F, F, F, T, E, T, F, E, T, E, F, F], [T, T, T, F, F, F, T, F, T, E, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2454 trivial)
    (And.intro n_196 trivial)

theorem n_471 : UpperZero (tf [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F] [T, T, T, F, F, F, T, E, T, F, T, E, E, F, F] (by decide +kernel) n_470) [] [([T, T, T, F, F, E, T, F, T, F, E, T, E, F, F], [T, T, T, F, F, F, T, E, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_212 trivial)

theorem n_472 : UpperZero (tf [T, T, T, F, F, E, T, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, T, E, T, F, E, F, F] [T, T, T, F, F, E, T, F, T, F, T, E, E, F, F] (by decide +kernel) n_471) [[T, T, T, F, F, E, T, F, E, T, T, F, E, F, F], [T, T, T, F, F, E, T, F, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1173 (And.intro z_1478 trivial))
    trivial

theorem n_473 : UpperZero (tf [T, T, T, F, F, E, T, F, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2456)) [[T, T, T, F, F, E, E, F, T, T, T, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2457 trivial)
    trivial

theorem n_474 : UpperZero (tf [T, T, T, F, F, E, T, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, E, T, T, F, F, E, F] [T, T, T, F, F, E, T, F, E, T, T, F, F, F, E] (by decide +kernel) n_473) [[T, T, T, F, F, E, E, F, T, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2458 trivial)
    trivial

theorem n_475 : UpperZero (tf [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F] [T, T, T, F, F, E, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_474) [[T, T, T, F, F, E, E, F, T, T, T, F, E, F, F], [T, T, T, F, F, E, T, F, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2459 (And.intro z_1389 trivial))
    trivial

theorem n_476 : UpperZero (tf [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F] [T, T, T, F, F, E, T, F, T, E, T, F, E, F, F] (by decide +kernel) n_472) [] [([T, T, T, F, F, E, T, F, E, T, T, E, F, F, F], [T, T, T, F, F, E, T, F, E, T, T, F, E, F, F]), ([T, T, T, F, F, E, T, F, T, E, E, T, F, F, F], [T, T, T, F, F, F, T, E, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_475 (And.intro n_235 trivial))

theorem n_477 : UpperZero (tf [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F] [T, T, T, F, F, T, E, F, T, E, T, E, F, F, F] (by decide +kernel) n_462) [] [([T, T, T, F, F, E, T, E, T, F, T, E, F, F, F], [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F]), ([T, T, T, F, F, T, E, E, T, F, E, T, F, F, F], [T, T, T, F, F, T, E, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_476 (And.intro n_246 trivial))

theorem n_478 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, T, F, F, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2460)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_479 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, T, F, F, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, T, F, F, E, F] [T, T, T, F, F, E, E, T, T, F, T, F, F, F, E] (by decide +kernel) n_478) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_480 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, T, F, E, F, F] [T, T, T, F, F, E, E, T, T, F, T, F, F, E, F] (by decide +kernel) n_479) [[T, T, T, F, F, E, E, T, T, F, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1476 trivial)
    trivial

theorem n_481 : UpperZero (tf [T, T, T, F, F, E, E, T, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, T, F, T, E, F, F, F] [T, T, T, F, F, E, E, T, T, F, T, F, E, F, F] (by decide +kernel) n_480) [] [([T, T, T, F, F, E, E, T, T, F, E, T, F, F, F], [T, T, T, F, F, E, E, T, T, F, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_258 trivial)

theorem n_482 : UpperZero (tf [T, T, T, F, E, F, E, T, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, T, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, F, E, T, T, F, T, E, F, F, F] [T, T, T, F, F, E, E, T, T, F, T, E, F, F, F] (by decide +kernel) n_481) [] [([T, T, E, F, T, F, E, T, T, F, T, E, F, F, F], [T, T, F, E, T, F, E, T, T, F, T, E, F, F, F]), ([T, T, T, F, E, F, E, T, T, F, E, T, F, F, F], [T, T, T, F, F, E, E, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_453 (And.intro n_259 trivial))

theorem n_483 : UpperZero (tf [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F] [T, T, T, F, F, T, E, E, T, F, T, E, F, F, F] (by decide +kernel) n_477) [] [([T, T, E, F, T, T, F, E, T, F, T, E, F, F, F], [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F]), ([T, T, T, F, E, E, F, T, T, F, T, E, F, F, F], [T, T, T, F, E, F, E, T, T, F, T, E, F, F, F]), ([T, T, T, F, E, T, F, E, T, F, E, T, F, F, F], [T, T, T, F, F, T, E, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_454 (And.intro n_482 (And.intro n_251 trivial)))

theorem n_484 : UpperZero (tf [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F] [T, T, T, F, E, T, T, F, F, E, T, E, F, F, F] (by decide +kernel) n_420) [] [([T, T, E, F, T, T, T, F, E, F, T, E, F, F, F], [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F]), ([T, T, T, F, E, T, E, F, T, F, T, E, F, F, F], [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F]), ([T, T, T, F, E, T, T, F, E, F, E, T, F, F, F], [T, T, T, F, E, T, T, F, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_455 (And.intro n_483 (And.intro n_281 trivial)))

theorem n_485 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, T, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, T, F, E, F, E] [T, F, E, T, T, T, T, F, F, F, T, F, F, E, E] (by decide +kernel) n_411) [[E, F, T, T, T, T, T, F, F, F, T, F, E, F, E], [T, F, E, T, T, T, T, F, F, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2461 (And.intro z_2265 trivial))
    trivial

theorem n_486 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, T, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, T, F, E, E, F] [T, F, E, T, T, T, T, F, F, F, T, F, E, F, E] (by decide +kernel) n_485) [[E, F, T, T, T, T, T, F, F, F, T, F, E, E, F], [T, F, E, T, T, T, T, F, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2462 (And.intro z_1490 trivial))
    trivial

theorem n_487 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, T, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, T, E, F, E, F] [T, F, E, T, T, T, T, F, F, F, T, F, E, E, F] (by decide +kernel) n_486) [[E, F, T, T, T, T, T, F, F, F, T, E, F, E, F]] [([T, F, E, T, T, T, T, F, F, F, E, T, F, E, F], [T, F, E, T, T, T, T, F, F, F, F, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2463 trivial)
    (And.intro n_104 trivial)

theorem n_488 : UpperZero (tf [T, F, E, T, T, T, T, F, F, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, F, T, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, F, T, E, E, F, F] [T, F, E, T, T, T, T, F, F, F, T, E, F, E, F] (by decide +kernel) n_487) [[E, F, T, T, T, T, T, F, F, F, T, E, E, F, F]] [([T, F, E, T, T, T, T, F, F, F, E, T, E, F, F], [T, F, E, T, T, T, T, F, F, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2464 trivial)
    (And.intro n_105 trivial)

theorem n_489 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, T, F, E, F, F] [T, F, E, T, T, T, T, F, F, F, T, E, E, F, F] (by decide +kernel) n_488) [[E, F, T, T, T, T, T, F, F, E, T, F, E, F, F], [T, F, E, T, T, T, T, F, F, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2465 (And.intro z_1465 trivial))
    trivial

theorem n_490 : UpperZero (tf [T, F, E, T, T, T, T, F, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, F, E, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, F, E, T, E, F, F, F] [T, F, E, T, T, T, T, F, F, E, T, F, E, F, F] (by decide +kernel) n_489) [[E, F, T, T, T, T, T, F, F, E, T, E, F, F, F]] [([T, F, E, T, T, T, T, F, F, E, E, T, F, F, F], [T, F, E, T, T, T, T, F, F, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2466 trivial)
    (And.intro n_107 trivial)

theorem n_491 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, T, F, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, T, F, F, E, F] [T, F, E, T, T, F, E, T, T, F, T, F, F, F, E] (by decide +kernel) n_447) [[E, F, T, T, T, F, E, T, T, F, T, F, F, E, F], [T, F, E, T, E, F, T, T, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2470 (And.intro z_2414 trivial))
    trivial

theorem n_492 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, T, F, E, F, F] [T, F, E, T, T, F, E, T, T, F, T, F, F, E, F] (by decide +kernel) n_491) [[E, F, T, T, T, F, E, T, T, F, T, F, E, F, F], [T, F, E, T, E, F, T, T, T, F, T, F, E, F, F], [T, F, E, T, T, F, E, T, T, F, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2471 (And.intro z_2077 (And.intro z_1552 trivial)))
    trivial

theorem n_493 : UpperZero (tf [T, F, E, T, T, F, E, T, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, T, F, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, E, T, T, F, T, E, F, F, F] [T, F, E, T, T, F, E, T, T, F, T, F, E, F, F] (by decide +kernel) n_492) [[E, F, T, T, T, F, E, T, T, F, T, E, F, F, F], [T, F, E, T, E, F, T, T, T, F, T, E, F, F, F]] [([T, F, E, T, T, F, E, T, T, F, E, T, F, F, F], [T, F, E, T, T, F, E, T, T, F, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2467 (And.intro z_2347 trivial))
    (And.intro n_74 trivial)

theorem n_494 : UpperZero (tf [T, F, E, T, T, T, F, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, F, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, F, E, T, F, T, E, F, F, F] [T, F, E, T, T, T, F, F, T, E, T, E, F, F, F] (by decide +kernel) n_441) [[E, F, T, T, T, T, F, E, T, F, T, E, F, F, F]] [([T, F, E, T, T, E, F, T, T, F, T, E, F, F, F], [T, F, E, T, T, F, E, T, T, F, T, E, F, F, F]), ([T, F, E, T, T, T, F, E, T, F, E, T, F, F, F], [T, F, E, T, T, T, F, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2468 trivial)
    (And.intro n_493 (And.intro n_99 trivial))

theorem n_495 : UpperZero (tf [T, F, E, T, T, T, T, F, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, F, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, F, T, E, F, F, F] [T, F, E, T, T, T, T, F, F, E, T, E, F, F, F] (by decide +kernel) n_490) [[E, F, T, T, T, T, T, F, E, F, T, E, F, F, F]] [([T, F, E, T, T, T, E, F, T, F, T, E, F, F, F], [T, F, E, T, T, T, F, E, T, F, T, E, F, F, F]), ([T, F, E, T, T, T, T, F, E, F, E, T, F, F, F], [T, F, E, T, T, T, T, F, F, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 trivial)
    (And.intro n_494 (And.intro n_108 trivial))

theorem n_496 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, T, F, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2479)) [[E, F, T, T, T, F, T, F, T, F, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2480 trivial)
    trivial

theorem n_497 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, T, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, T, F, E, F, E] [T, F, E, T, T, F, T, F, T, F, T, F, F, E, E] (by decide +kernel) n_496) [[E, F, T, T, T, F, T, F, T, F, T, F, E, F, E], [T, F, E, T, T, F, T, F, T, F, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2487 (And.intro z_2493 trivial))
    trivial

theorem n_498 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, T, F, E, E, F] [T, F, E, T, T, F, T, F, T, F, T, F, E, F, E] (by decide +kernel) n_497) [[E, F, T, T, T, F, T, F, T, F, T, F, E, E, F], [T, F, E, T, T, F, T, F, T, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2501 (And.intro z_2508 trivial))
    trivial

theorem n_499 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, T, E, F, E, F] [T, F, E, T, T, F, T, F, T, F, T, F, E, E, F] (by decide +kernel) n_498) [[E, F, T, T, T, F, T, F, T, F, T, E, F, E, F], [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2514 (And.intro z_2519 trivial))
    trivial

theorem n_500 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F] [T, F, E, T, T, F, T, F, T, F, T, E, F, E, F] (by decide +kernel) n_499) [[E, F, T, T, T, F, T, F, T, F, T, E, E, F, F], [T, F, E, T, T, F, T, F, T, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2530 (And.intro z_2540 trivial))
    trivial

theorem n_501 : UpperZero (tf [T, F, E, T, T, F, T, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, E, T, F, E, F, F] [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F] (by decide +kernel) n_500) [[E, F, T, T, T, F, T, F, T, E, T, F, E, F, F], [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F], [T, F, E, T, T, F, T, F, T, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2543 (And.intro z_2545 (And.intro z_1536 trivial)))
    trivial

theorem n_502 : UpperZero (tf [T, F, E, T, T, F, T, F, E, T, T, F, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, T, T, F, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2585)) [[E, F, T, T, T, F, T, F, E, T, T, F, F, F, E], [T, F, E, T, T, F, E, F, T, T, T, F, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2590 (And.intro z_2593 trivial))
    trivial

theorem n_503 : UpperZero (tf [T, F, E, T, T, F, T, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, E, T, T, F, F, E, F] [T, F, E, T, T, F, T, F, E, T, T, F, F, F, E] (by decide +kernel) n_502) [[E, F, T, T, T, F, T, F, E, T, T, F, F, E, F], [T, F, E, T, T, F, E, F, T, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2598 (And.intro z_2601 trivial))
    trivial

theorem n_504 : UpperZero (tf [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F] [T, F, E, T, T, F, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_503) [[E, F, T, T, T, F, T, F, E, T, T, F, E, F, F], [T, F, E, T, T, F, E, F, T, T, T, F, E, F, F], [T, F, E, T, T, F, T, F, E, T, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2571 (And.intro z_2629 (And.intro z_2733 trivial)))
    trivial

theorem n_505 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2739)) [[E, F, T, T, T, F, T, F, T, F, F, T, E, E, F], [T, F, E, T, T, F, T, F, T, F, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2743 (And.intro z_2746 trivial))
    trivial

theorem n_506 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F] [T, F, E, T, T, F, T, F, T, F, F, T, E, E, F] (by decide +kernel) n_505) [[E, F, T, T, T, F, T, F, T, F, E, T, F, E, F], [T, F, E, T, T, F, T, F, E, F, T, T, F, E, F], [T, F, E, T, T, F, T, F, T, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2748 (And.intro z_2539 (And.intro z_2749 trivial)))
    trivial

theorem n_507 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, E, T, E, F, F] [T, F, E, T, T, F, T, F, T, F, E, T, F, E, F] (by decide +kernel) n_506) [[E, F, T, T, T, F, T, F, T, F, E, T, E, F, F], [T, F, E, T, T, F, T, F, E, F, T, T, E, F, F], [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_2834 (And.intro z_2835 trivial)))
    trivial

theorem n_508 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2842)) [[E, F, T, T, T, F, T, F, F, T, F, E, T, F, E], [T, F, E, T, T, F, T, F, F, E, F, T, T, F, E], [T, F, E, T, T, F, T, F, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 (And.intro z_2854 (And.intro z_2855 trivial)))
    trivial

theorem n_509 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2843)) [[E, F, T, T, T, F, T, F, F, T, F, T, E, E, F]] [([T, F, E, T, T, F, T, F, F, T, F, E, T, E, F], [T, F, E, T, T, F, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2850 trivial)
    (And.intro n_508 trivial)

theorem n_510 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, E, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, F, T, E, T, F, E, F] [T, F, E, T, T, F, T, F, F, T, F, T, E, E, F] (by decide +kernel) n_509) [[E, F, T, T, T, F, T, F, F, T, E, T, F, E, F], [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F], [T, F, E, T, T, F, T, F, F, T, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 (And.intro z_2517 (And.intro z_2858 trivial)))
    trivial

theorem n_511 : UpperZero (tf [T, F, E, T, T, F, T, F, F, E, T, T, F, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, E, T, T, F, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2860)) [[E, F, T, T, T, F, T, F, F, E, T, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2861 trivial)
    trivial

theorem n_512 : UpperZero (tf [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F] [T, F, E, T, T, F, T, F, F, E, T, T, F, F, E] (by decide +kernel) n_511) [[E, F, T, T, T, F, T, F, F, E, T, T, F, E, F], [T, F, E, T, T, F, T, F, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2572 (And.intro z_2538 trivial))
    trivial

theorem n_513 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, F, T, F, E, T, E, F] [T, F, E, T, T, F, T, F, F, T, F, E, T, F, E] (by decide +kernel) n_508) [[E, F, T, T, T, F, T, F, F, T, F, E, T, E, F], [T, F, E, T, T, F, T, F, F, E, F, T, T, E, F], [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2865 (And.intro z_2867 (And.intro z_2868 trivial)))
    trivial

theorem n_514 : UpperZero (tf [T, F, E, T, T, F, T, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2491)) [[E, F, T, T, T, F, T, F, F, E, T, F, T, F, E], [T, F, E, T, T, F, T, F, F, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2573 (And.intro z_2505 trivial))
    trivial

theorem n_515 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_2868)) [[E, F, T, T, T, F, T, F, F, T, F, E, E, T, F], [T, F, E, T, T, F, T, F, F, E, F, T, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2574 (And.intro z_2537 trivial))
    trivial

theorem n_516 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F] [T, F, E, T, T, F, T, F, F, T, F, E, T, E, F] (by decide +kernel) n_513) [[E, F, T, T, T, F, T, F, F, T, E, F, T, E, F]] [([T, F, E, T, T, F, T, F, F, E, T, F, T, E, F], [T, F, E, T, T, F, T, F, F, E, T, F, T, F, E]), ([T, F, E, T, T, F, T, F, F, T, E, F, E, T, F], [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 trivial)
    (And.intro n_514 (And.intro n_515 trivial))

theorem n_517 : UpperZero (tf [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F] [T, F, E, T, T, F, T, F, F, T, E, T, F, E, F] (by decide +kernel) n_510) [[E, F, T, T, T, F, T, F, F, T, E, T, E, F, F]] [([T, F, E, T, T, F, T, F, F, E, T, T, E, F, F], [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F]), ([T, F, E, T, T, F, T, F, F, T, E, E, T, F, F], [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2576 trivial)
    (And.intro n_512 (And.intro n_516 trivial))

theorem n_518 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, F, E, T, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2738)) [[E, F, T, T, T, F, T, F, T, F, F, E, T, F, E], [T, F, E, T, T, F, T, F, T, F, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2869 (And.intro z_2492 trivial))
    trivial

theorem n_519 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, F, E, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, F, E, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, F, E, T, E, F] [T, F, E, T, T, F, T, F, T, F, F, E, T, F, E] (by decide +kernel) n_518) [[E, F, T, T, T, F, T, F, T, F, F, E, T, E, F], [T, F, E, T, T, F, T, F, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2870 (And.intro z_2507 trivial))
    trivial

theorem n_520 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, E, F, T, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, E, F, T, E, F] [T, F, E, T, T, F, T, F, T, F, F, E, T, E, F] (by decide +kernel) n_519) [[E, F, T, T, T, F, T, F, T, F, E, F, T, E, F], [T, F, E, T, T, F, T, F, E, F, T, F, T, E, F], [T, F, E, T, T, F, T, F, T, F, E, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2871 (And.intro z_2833 (And.intro z_2518 trivial)))
    trivial

theorem n_521 : UpperZero (tf [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F] [T, F, E, T, T, F, T, F, T, F, E, F, T, E, F] (by decide +kernel) n_520) [[E, F, T, T, T, F, T, F, T, F, E, E, T, F, F], [T, F, E, T, T, F, T, F, E, F, T, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2579 (And.intro z_2732 trivial))
    trivial

theorem n_522 : UpperZero (tf [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F] [T, F, E, T, T, F, T, F, T, F, E, T, E, F, F] (by decide +kernel) n_507) [[E, F, T, T, T, F, T, F, T, E, F, T, E, F, F]] [([T, F, E, T, T, F, T, F, E, T, F, T, E, F, F], [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]), ([T, F, E, T, T, F, T, F, T, E, F, E, T, F, F], [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2580 trivial)
    (And.intro n_517 (And.intro n_521 trivial))

theorem n_523 : UpperZero (tf [T, F, E, T, T, F, T, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, E, T, E, F, F, F] [T, F, E, T, T, F, T, F, T, E, T, F, E, F, F] (by decide +kernel) n_501) [[E, F, T, T, T, F, T, F, T, E, T, E, F, F, F]] [([T, F, E, T, T, F, T, F, E, T, T, E, F, F, F], [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F]), ([T, F, E, T, T, F, T, F, T, E, E, T, F, F, F], [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2581 trivial)
    (And.intro n_504 (And.intro n_522 trivial))

theorem n_524 : UpperZero (tf [T, F, E, T, T, F, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, E, T, F, T, E, F, F] [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F] (by decide +kernel) n_517) [[E, F, T, T, T, F, T, F, E, T, F, T, E, F, F], [T, F, E, T, T, F, E, F, T, T, F, T, E, F, F], [T, F, E, T, T, F, T, F, E, T, F, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2473 (And.intro z_2983 (And.intro z_1535 trivial)))
    trivial

theorem n_525 : UpperZero (tf [T, F, E, T, T, F, T, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, T, E, E, T, F, F, F] [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F] (by decide +kernel) n_522) [[E, F, T, T, T, F, T, F, T, E, E, T, F, F, F]] [([T, F, E, T, T, F, T, F, E, T, E, T, F, F, F], [T, F, E, T, T, F, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2474 trivial)
    (And.intro n_524 trivial)

theorem n_526 : UpperZero (tf [T, F, E, T, T, F, T, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, F, T, E, T, F, T, E, F, F, F] [T, F, E, T, T, F, T, F, T, E, T, E, F, F, F] (by decide +kernel) n_523) [[E, F, T, T, T, F, T, E, T, F, T, E, F, F, F]] [([T, F, E, T, T, F, E, T, T, F, T, E, F, F, F], [T, F, E, T, T, F, E, T, T, F, T, F, E, F, F]), ([T, F, E, T, T, F, T, E, T, F, E, T, F, F, F], [T, F, E, T, T, F, T, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2475 trivial)
    (And.intro n_492 (And.intro n_525 trivial))

theorem n_527 : UpperZero (tf [T, F, E, T, T, T, E, F, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, E, F, T, F, T, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, E, F, T, F, T, E, F, F, F] [T, F, E, T, T, T, F, E, T, F, T, E, F, F, F] (by decide +kernel) n_494) [[E, F, T, T, T, T, E, F, T, F, T, E, F, F, F]] [([T, F, E, T, T, E, T, F, T, F, T, E, F, F, F], [T, F, E, T, T, F, T, E, T, F, T, E, F, F, F]), ([T, F, E, T, T, T, E, F, T, F, E, T, F, F, F], [T, F, E, T, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2476 trivial)
    (And.intro n_526 (And.intro n_102 trivial))

theorem n_528 : UpperZero (tf [T, F, E, T, T, T, T, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, F, E, E, T, F, F, F, F] [T, F, E, T, T, T, T, F, E, F, T, E, F, F, F] (by decide +kernel) n_495) [[E, F, T, T, T, T, T, F, E, E, T, F, F, F, F]] [([T, F, E, T, T, T, E, F, T, E, T, F, F, F, F], [T, F, E, T, T, T, E, F, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2477 trivial)
    (And.intro n_527 trivial)

theorem n_529 : UpperZero (tf [T, T, F, F, T, F, T, F, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3010)) [[T, T, F, F, T, F, E, F, T, T, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3012 trivial)
    trivial

theorem n_530 : UpperZero (tf [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3004)) [[T, T, F, F, T, F, E, F, T, T, F, E, T, F, E], [T, T, F, F, T, F, T, F, E, E, F, T, T, F, E], [T, T, F, F, T, F, T, F, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3045 (And.intro z_3049 (And.intro z_3050 trivial)))
    trivial

theorem n_531 : UpperZero (tf [T, T, F, F, T, F, T, F, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, T, T, F, E, F, E] (lfZero_of_reply [T, T, F, F, T, F, T, F, E, T, T, F, E, F, E] [T, T, F, F, T, F, T, F, E, T, T, F, F, E, E] (by decide +kernel) n_529) [[T, T, F, F, T, F, E, F, T, T, T, F, E, F, E]] [([T, T, F, F, T, F, T, F, E, T, E, F, T, F, E], [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3046 trivial)
    (And.intro n_530 trivial)

theorem n_532 : UpperZero (tf [T, T, F, F, T, F, T, F, T, E, E, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, T, E, E, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3007)) [[T, T, F, F, T, F, T, F, T, E, E, F, E, F, T]] [([T, T, F, F, T, F, T, F, E, T, E, F, T, F, E], [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 trivial)
    (And.intro n_530 trivial)

theorem n_533 : UpperZero (tf [T, T, F, F, T, F, T, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3008)) [] [([T, T, F, F, T, F, T, F, E, T, T, F, E, E, F], [T, T, F, F, T, F, T, F, E, T, T, F, E, F, E]), ([T, T, F, F, T, F, T, F, T, E, E, F, T, E, F], [T, T, F, F, T, F, T, F, T, E, E, F, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_531 (And.intro n_532 trivial))

theorem n_534 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, T, F, T, F, E, E, F] [T, T, F, F, T, F, T, F, T, E, T, F, E, E, F] (by decide +kernel) n_533) [[T, T, F, F, T, F, E, T, T, F, T, F, E, E, F], [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3059 (And.intro z_3088 trivial))
    trivial

theorem n_535 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, E, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, E, F, T, F, E] (lfZero_of_reply [T, T, F, F, T, F, T, E, T, F, E, F, T, F, E] [T, T, F, F, T, F, T, F, T, E, E, F, T, F, E] (by decide +kernel) n_532) [[T, T, F, F, T, F, E, T, T, F, E, F, T, F, E], [T, T, F, F, T, F, T, E, E, F, T, F, T, F, E], [T, T, F, F, T, F, T, E, T, F, E, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3096 (And.intro z_3086 (And.intro z_3097 trivial)))
    trivial

theorem n_536 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3086)) [[T, T, F, F, T, F, E, T, E, F, T, F, T, F, E], [T, T, F, F, T, F, T, E, E, F, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3121 (And.intro z_3125 trivial))
    trivial

theorem n_537 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3087)) [[T, T, F, F, T, F, E, T, T, F, F, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3122 trivial)
    trivial

theorem n_538 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F] [T, T, F, F, T, F, T, E, T, F, E, F, T, F, E] (by decide +kernel) n_535) [[T, T, F, F, T, F, E, T, T, F, E, F, T, E, F]] [([T, T, F, F, T, F, T, E, E, F, T, F, T, E, F], [T, T, F, F, T, F, T, E, E, F, T, F, T, F, E]), ([T, T, F, F, T, F, T, E, T, F, E, F, E, T, F], [T, T, F, F, T, F, T, E, T, F, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3123 trivial)
    (And.intro n_536 (And.intro n_537 trivial))

theorem n_539 : UpperZero (tf [T, T, F, F, T, E, T, F, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, F, T, F, E, E, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, F, T, F, E, E, F] [T, T, F, F, T, F, T, E, T, F, T, F, E, E, F] (by decide +kernel) n_534) [[T, T, F, F, E, T, T, F, T, F, T, F, E, E, F]] [([T, T, F, F, T, E, T, F, T, F, E, F, T, E, F], [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3092 trivial)
    (And.intro n_538 trivial)

theorem n_540 : UpperZero (tf [T, T, F, F, T, E, T, F, T, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, F, T, E, F, E, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, F, T, E, F, E, F] [T, T, F, F, T, E, T, F, T, F, T, F, E, E, F] (by decide +kernel) n_539) [[T, T, F, F, E, T, T, F, T, F, T, E, F, E, F], [T, T, F, F, T, E, T, F, T, F, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3129 (And.intro z_3161 trivial))
    trivial

theorem n_541 : UpperZero (tf [T, T, F, F, T, F, F, E, E, T, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, F, E, E, T, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3184)) [[T, T, F, F, T, F, F, E, E, T, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3147 trivial)
    trivial

theorem n_542 : UpperZero (tf [T, T, F, F, T, F, F, E, E, T, F, T, F, T, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, F, E, E, T, F, T, F, T, E] ((lfZero_tf_iff _).2 (Or.inl z_3186)) [[T, T, F, F, T, F, F, E, E, T, F, T, F, E, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3211 trivial)
    trivial

theorem n_543 : UpperZero (tf [T, T, F, F, T, F, F, E, T, F, E, E, T, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, F, E, T, F, E, E, T, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3189)) [[T, T, F, F, T, F, F, E, E, F, T, E, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3146 trivial)
    trivial

theorem n_544 : UpperZero (tf [T, T, F, F, T, F, F, E, T, E, F, T, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, F, E, T, E, F, T, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3190)) [] [([T, T, F, F, T, F, F, E, E, T, F, T, E, T, F], [T, T, F, F, T, F, F, E, E, T, F, T, F, T, E]), ([T, T, F, F, T, F, F, E, T, E, F, E, T, T, F], [T, T, F, F, T, F, F, E, T, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_542 (And.intro n_543 trivial))

theorem n_545 : UpperZero (tf [T, T, F, F, T, F, F, E, T, E, T, E, F, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, F, E, T, E, T, E, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3191)) [] [([T, T, F, F, T, F, F, E, E, T, T, E, F, T, F], [T, T, F, F, T, F, F, E, E, T, T, F, E, T, F]), ([T, T, F, F, T, F, F, E, T, E, E, T, F, T, F], [T, T, F, F, T, F, F, E, T, E, F, T, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_541 (And.intro n_544 trivial))

theorem n_546 : UpperZero (tf [T, T, F, F, T, F, T, F, F, E, E, E, T, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, F, E, E, E, T, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3212)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_547 : UpperZero (tf [T, T, F, F, T, F, T, F, E, F, E, E, T, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, F, E, E, T, T, F] (lfZero_of_reply [T, T, F, F, T, F, T, F, E, F, E, E, T, T, F] [T, T, F, F, T, F, T, F, F, E, E, E, T, T, F] (by decide +kernel) n_546) [] [([T, T, F, F, T, F, E, F, T, F, E, E, T, T, F], [T, T, F, F, T, F, F, E, T, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_543 trivial)

theorem n_548 : UpperZero (tf [T, T, F, F, T, F, T, F, E, E, F, T, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, E, F, T, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3207)) [] [([T, T, F, F, T, F, E, F, T, E, F, T, E, T, F], [T, T, F, F, T, F, F, E, T, E, F, T, E, T, F]), ([T, T, F, F, T, F, T, F, E, E, F, E, T, T, F], [T, T, F, F, T, F, T, F, E, F, E, E, T, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_544 (And.intro n_547 trivial))

theorem n_549 : UpperZero (tf [T, T, F, F, T, F, T, F, E, E, T, E, F, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, E, T, E, F, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3208)) [] [([T, T, F, F, T, F, E, F, T, E, T, E, F, T, F], [T, T, F, F, T, F, F, E, T, E, T, E, F, T, F]), ([T, T, F, F, T, F, T, F, E, E, E, T, F, T, F], [T, T, F, F, T, F, T, F, E, E, F, T, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_545 (And.intro n_548 trivial))

theorem n_550 : UpperZero (tf [T, T, F, F, T, F, T, E, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, F, E, T, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3209)) [[T, T, F, F, T, F, E, T, F, E, T, T, F, E, F]] [([T, T, F, F, T, F, T, E, F, E, T, E, F, T, F], [T, T, F, F, T, F, T, F, E, E, T, E, F, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3154 trivial)
    (And.intro n_549 trivial)

theorem n_551 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, T, F, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, E, F, T, T, F, E, F] [T, T, F, F, T, F, T, E, F, E, T, T, F, E, F] (by decide +kernel) n_550) [[T, T, F, F, T, F, E, T, E, F, T, T, F, E, F], [T, T, F, F, T, F, T, E, E, F, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3201 (And.intro z_3214 trivial))
    trivial

theorem n_552 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, E, T, E, F, F] ((lfZero_tf_iff _).2 (Or.inl z_3167)) [[T, T, F, F, T, F, E, T, T, F, E, T, E, F, F]] [([T, T, F, F, T, F, T, E, E, F, T, T, E, F, F], [T, T, F, F, T, F, T, E, E, F, T, T, F, E, F]), ([T, T, F, F, T, F, T, E, T, F, E, E, T, F, F], [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3202 trivial)
    (And.intro n_551 (And.intro n_538 trivial))

theorem n_553 : UpperZero (tf [T, T, F, F, T, E, T, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, F, T, E, E, F, F] [T, T, F, F, T, E, T, F, T, F, T, E, F, E, F] (by decide +kernel) n_540) [[T, T, F, F, E, T, T, F, T, F, T, E, E, F, F]] [([T, T, F, F, T, E, T, F, T, F, E, T, E, F, F], [T, T, F, F, T, F, T, E, T, F, E, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3164 trivial)
    (And.intro n_552 trivial)

theorem n_554 : UpperZero (tf [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F] [T, T, F, F, T, E, T, F, T, F, T, E, E, F, F] (by decide +kernel) n_553) [[T, T, F, E, T, F, T, F, T, F, E, T, E, F, F]] [([T, E, F, T, T, F, T, F, T, F, T, E, E, F, F], [T, F, E, T, T, F, T, F, T, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3251 trivial)
    (And.intro n_500 trivial)

theorem n_555 : UpperZero (tf [T, T, F, E, T, F, T, F, T, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, E, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, E, T, F, E, F, F] [T, T, F, E, T, F, T, F, T, F, T, E, E, F, F] (by decide +kernel) n_554) [[T, T, F, E, T, F, T, F, E, T, T, F, E, F, F], [T, T, F, E, T, F, T, F, T, E, E, F, T, F, F]] [([T, E, F, T, T, F, T, F, T, E, T, F, E, F, F], [T, F, E, T, T, F, T, F, T, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3253 (And.intro z_1568 trivial))
    (And.intro n_501 trivial)

theorem n_556 : UpperZero (tf [T, T, F, F, T, E, T, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, E, T, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3258)) [[T, T, F, F, E, T, T, F, E, T, T, F, F, E, F], [T, T, F, F, T, E, E, F, T, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3261 (And.intro z_3262 trivial))
    trivial

theorem n_557 : UpperZero (tf [T, T, F, E, T, F, T, F, E, T, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, E, T, T, F, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, E, T, T, F, F, E, F] [T, T, F, F, T, E, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_556) [[T, T, F, E, T, F, E, F, T, T, T, F, F, E, F]] [([T, E, F, T, T, F, T, F, E, T, T, F, F, E, F], [T, F, E, T, T, F, T, F, E, T, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3264 trivial)
    (And.intro n_503 trivial)

theorem n_558 : UpperZero (tf [T, T, F, E, T, F, T, F, E, T, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, E, T, T, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, E, T, T, F, E, F, F] [T, T, F, E, T, F, T, F, E, T, T, F, F, E, F] (by decide +kernel) n_557) [[T, T, F, E, T, F, E, F, T, T, T, F, E, F, F], [T, T, F, E, T, F, T, F, E, T, E, F, T, F, F]] [([T, E, F, T, T, F, T, F, E, T, T, F, E, F, F], [T, F, E, T, T, F, T, F, E, T, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3287 (And.intro z_3302 trivial))
    (And.intro n_504 trivial)

theorem n_559 : UpperZero (tf [T, T, F, F, T, E, T, F, T, F, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, F, E, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, F, E, T, E, F, F] [T, T, F, F, T, F, T, E, T, F, E, T, E, F, F] (by decide +kernel) n_552) [[T, T, F, F, E, T, T, F, T, F, E, T, E, F, F], [T, T, F, F, T, E, T, F, E, F, T, T, E, F, F], [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3303 (And.intro z_3247 (And.intro z_3250 trivial)))
    trivial

theorem n_560 : UpperZero (tf [T, T, F, F, T, E, T, F, E, T, F, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, E, T, F, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3338)) [[T, T, F, F, E, T, T, F, E, T, F, T, F, E, F], [T, T, F, F, T, E, E, F, T, T, F, T, F, E, F], [T, T, F, F, T, E, T, F, E, T, F, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3340 (And.intro z_3345 (And.intro z_3352 trivial)))
    trivial

theorem n_561 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, E, F, T, F, T, E, F] [T, T, F, F, T, F, T, E, E, F, T, F, T, F, E] (by decide +kernel) n_536) [[T, T, F, F, T, F, E, T, E, F, T, F, T, E, F], [T, T, F, F, T, F, T, E, E, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3385 (And.intro z_3156 trivial))
    trivial

theorem n_562 : UpperZero (tf [T, T, F, F, T, F, T, E, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, T, F, E, E, T, F, F] [T, T, F, F, T, F, T, E, T, F, E, F, T, E, F] (by decide +kernel) n_538) [[T, T, F, F, T, F, E, T, T, F, E, E, T, F, F]] [([T, T, F, F, T, F, T, E, E, F, T, E, T, F, F], [T, T, F, F, T, F, T, E, E, F, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3386 trivial)
    (And.intro n_561 trivial)

theorem n_563 : UpperZero (tf [T, T, F, F, T, F, E, F, T, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, F, T, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3114)) [[T, T, F, F, E, F, T, F, T, E, T, F, T, F, E], [T, T, F, F, T, F, E, F, E, T, T, F, T, F, E], [T, T, F, F, T, F, E, F, T, E, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3382 (And.intro z_3075 (And.intro z_3383 trivial)))
    trivial

theorem n_564 : UpperZero (tf [T, T, F, F, T, F, E, F, T, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, F, T, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, F, T, E, T, F, T, E, F] [T, T, F, F, T, F, E, F, T, E, T, F, T, F, E] (by decide +kernel) n_563) [[T, T, F, F, E, F, T, F, T, E, T, F, T, E, F], [T, T, F, F, T, F, E, F, E, T, T, F, T, E, F], [T, T, F, F, T, F, E, F, T, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3394 (And.intro z_3395 (And.intro z_3397 trivial)))
    trivial

theorem n_565 : UpperZero (tf [T, T, F, F, T, F, E, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, F, E, E, T, F, T, F, T, E, F] [T, T, F, F, T, F, E, F, T, E, T, F, T, E, F] (by decide +kernel) n_564) [[T, T, F, F, E, F, T, E, T, F, T, F, T, E, F], [T, T, F, F, T, F, E, E, T, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3398 (And.intro z_3240 trivial))
    trivial

theorem n_566 : UpperZero (tf [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3237)) [[T, T, F, F, E, E, F, T, T, F, T, F, T, F, E], [T, T, F, F, E, T, F, E, T, F, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3399 (And.intro z_1676 trivial))
    trivial

theorem n_567 : UpperZero (tf [T, T, F, F, T, F, E, F, T, E, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, F, T, E, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3397)) [[T, T, F, F, E, F, T, F, T, E, T, F, E, T, F], [T, T, F, F, T, F, E, F, T, E, E, F, T, T, F]] [([T, T, F, F, T, F, E, F, E, T, T, F, E, T, F], [T, T, F, F, T, F, F, E, E, T, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3238 (And.intro z_3239 trivial))
    (And.intro n_541 trivial)

theorem n_568 : UpperZero (tf [T, T, F, F, T, F, E, E, T, F, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, E, E, T, F, T, F, E, T, F] (lfZero_of_reply [T, T, F, F, T, F, E, E, T, F, T, F, E, T, F] [T, T, F, F, T, F, E, F, T, E, T, F, E, T, F] (by decide +kernel) n_567) [[T, T, F, F, E, F, T, E, T, F, T, F, E, T, F], [T, T, F, F, T, F, E, E, T, F, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1975 (And.intro z_3401 trivial))
    trivial

theorem n_569 : UpperZero (tf [T, T, F, F, T, E, F, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, E, F, E, T, F, T, F, T, E, F] [T, T, F, F, T, F, E, E, T, F, T, F, T, E, F] (by decide +kernel) n_565) [] [([T, T, F, F, E, T, F, E, T, F, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E]), ([T, T, F, F, T, E, F, E, T, F, T, F, E, T, F], [T, T, F, F, T, F, E, E, T, F, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_566 (And.intro n_568 trivial))

theorem n_570 : UpperZero (tf [T, T, F, F, T, F, T, E, E, F, T, F, E, T, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, E, F, T, F, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3156)) [[T, T, F, F, T, F, E, T, E, F, T, F, E, T, F], [T, T, F, F, T, F, T, E, E, F, E, F, T, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3405 (And.intro z_3406 trivial))
    trivial

theorem n_571 : UpperZero (tf [T, T, F, F, T, E, T, F, E, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, E, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, E, F, T, F, T, E, F] [T, T, F, F, T, F, T, E, E, F, T, F, T, E, F] (by decide +kernel) n_561) [[T, T, F, F, E, T, T, F, E, F, T, F, T, E, F]] [([T, T, F, F, T, E, E, F, T, F, T, F, T, E, F], [T, T, F, F, T, E, F, E, T, F, T, F, T, E, F]), ([T, T, F, F, T, E, T, F, E, F, T, F, E, T, F], [T, T, F, F, T, F, T, E, E, F, T, F, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1678 trivial)
    (And.intro n_569 (And.intro n_570 trivial))

theorem n_572 : UpperZero (tf [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F] [T, T, F, F, T, F, T, E, T, F, E, E, T, F, F] (by decide +kernel) n_562) [[T, T, F, F, E, T, T, F, T, F, E, E, T, F, F]] [([T, T, F, F, T, E, T, F, E, F, T, E, T, F, F], [T, T, F, F, T, E, T, F, E, F, T, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1679 trivial)
    (And.intro n_571 trivial)

theorem n_573 : UpperZero (tf [T, T, F, F, T, E, T, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, T, E, F, T, E, F, F] [T, T, F, F, T, E, T, F, T, F, E, T, E, F, F] (by decide +kernel) n_559) [[T, T, F, F, E, T, T, F, T, E, F, T, E, F, F]] [([T, T, F, F, T, E, T, F, E, T, F, T, E, F, F], [T, T, F, F, T, E, T, F, E, T, F, T, F, E, F]), ([T, T, F, F, T, E, T, F, T, E, F, E, T, F, F], [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1680 trivial)
    (And.intro n_560 (And.intro n_572 trivial))

theorem n_574 : UpperZero (tf [T, T, F, F, T, F, T, F, E, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, F, E, T, F, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3408)) [[T, T, F, F, T, F, E, F, T, T, F, T, E, E, F]] [([T, T, F, F, T, F, T, F, E, T, F, E, T, E, F], [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3410 trivial)
    (And.intro n_530 trivial)

theorem n_575 : UpperZero (tf [T, T, F, F, T, F, T, E, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, F, T, F, E, T, F, E] (lfZero_of_reply [T, T, F, F, T, F, T, E, F, T, F, E, T, F, E] [T, T, F, F, T, F, T, F, E, T, F, E, T, F, E] (by decide +kernel) n_530) [[T, T, F, F, T, F, E, T, F, T, F, E, T, F, E], [T, T, F, F, T, F, T, E, F, E, F, T, T, F, E], [T, T, F, F, T, F, T, E, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3419 (And.intro z_3424 (And.intro z_3425 trivial)))
    trivial

theorem n_576 : UpperZero (tf [T, T, F, F, T, F, T, E, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, F, T, E, F, T, F, T, E, E, F] (lfZero_of_reply [T, T, F, F, T, F, T, E, F, T, F, T, E, E, F] [T, T, F, F, T, F, T, F, E, T, F, T, E, E, F] (by decide +kernel) n_574) [[T, T, F, F, T, F, E, T, F, T, F, T, E, E, F]] [([T, T, F, F, T, F, T, E, F, T, F, E, T, E, F], [T, T, F, F, T, F, T, E, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3420 trivial)
    (And.intro n_575 trivial)

theorem n_577 : UpperZero (tf [T, T, F, F, T, E, T, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, F, T, F, E, T, F, E] (lfZero_of_reply [T, T, F, F, T, E, T, F, F, T, F, E, T, F, E] [T, T, F, F, T, F, T, E, F, T, F, E, T, F, E] (by decide +kernel) n_575) [[T, T, F, F, E, T, T, F, F, T, F, E, T, F, E], [T, T, F, F, T, E, T, F, F, E, F, T, T, F, E], [T, T, F, F, T, E, T, F, F, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3428 (And.intro z_3434 (And.intro z_3435 trivial)))
    trivial

theorem n_578 : UpperZero (tf [T, T, F, F, T, E, T, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, F, T, F, T, E, E, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, F, T, F, T, E, E, F] [T, T, F, F, T, F, T, E, F, T, F, T, E, E, F] (by decide +kernel) n_576) [[T, T, F, F, E, T, T, F, F, T, F, T, E, E, F]] [([T, T, F, F, T, E, T, F, F, T, F, E, T, E, F], [T, T, F, F, T, E, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3429 trivial)
    (And.intro n_577 trivial)

theorem n_579 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, F, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, F, E, T, F, E] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, F, E, T, F, E] [T, T, F, F, T, E, T, F, F, T, F, E, T, F, E] (by decide +kernel) n_577) [[T, T, F, E, T, F, T, F, F, E, F, T, T, F, E], [T, T, F, E, T, F, T, F, F, T, F, E, E, F, T]] [([T, E, F, T, T, F, T, F, F, T, F, E, T, F, E], [T, F, E, T, T, F, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3441 (And.intro z_3442 trivial))
    (And.intro n_508 trivial)

theorem n_580 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, F, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, F, T, E, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, F, T, E, E, F] [T, T, F, F, T, E, T, F, F, T, F, T, E, E, F] (by decide +kernel) n_578) [] [([T, E, F, T, T, F, T, F, F, T, F, T, E, E, F], [T, F, E, T, T, F, T, F, F, T, F, T, E, E, F]), ([T, T, F, E, T, F, T, F, F, T, F, E, T, E, F], [T, T, F, E, T, F, T, F, F, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_509 (And.intro n_579 trivial))

theorem n_581 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, E, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, E, T, F, E, F] [T, T, F, E, T, F, T, F, F, T, F, T, E, E, F] (by decide +kernel) n_580) [[T, T, F, E, T, F, T, F, F, E, T, T, F, E, F], [T, T, F, E, T, F, T, F, F, T, E, E, F, T, F]] [([T, E, F, T, T, F, T, F, F, T, E, T, F, E, F], [T, F, E, T, T, F, T, F, F, T, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3444 (And.intro z_3445 trivial))
    (And.intro n_510 trivial)

theorem n_582 : UpperZero (tf [T, T, F, F, T, E, T, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, T, F, F, T, E, T, F, F, E, T, T, F, E, F] [T, T, F, F, T, F, T, E, F, E, T, T, F, E, F] (by decide +kernel) n_550) [[T, T, F, F, E, T, T, F, F, E, T, T, F, E, F], [T, T, F, F, T, E, T, F, F, E, T, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1645 (And.intro z_3443 trivial))
    trivial

theorem n_583 : UpperZero (tf [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F] [T, T, F, F, T, E, T, F, F, E, T, T, F, E, F] (by decide +kernel) n_582) [[T, T, F, E, T, F, T, F, F, E, T, E, F, T, F]] [([T, E, F, T, T, F, T, F, F, E, T, T, F, E, F], [T, F, E, T, T, F, T, F, F, E, T, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3447 trivial)
    (And.intro n_512 trivial)

theorem n_584 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, F, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, F, E, T, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, F, E, T, E, F] [T, T, F, E, T, F, T, F, F, T, F, E, T, F, E] (by decide +kernel) n_579) [[T, T, F, E, T, F, T, F, F, E, F, T, T, E, F], [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F]] [([T, E, F, T, T, F, T, F, F, T, F, E, T, E, F], [T, F, E, T, T, F, T, F, F, T, F, E, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3451 (And.intro z_3452 trivial))
    (And.intro n_513 trivial)

theorem n_585 : UpperZero (tf [T, T, F, E, T, F, T, F, F, E, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, E, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3454)) [[T, T, F, E, T, F, T, F, F, E, T, F, E, F, T]] [([T, E, F, T, T, F, T, F, F, E, T, F, T, F, E], [T, F, E, T, T, F, T, F, F, E, T, F, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3456 trivial)
    (And.intro n_514 trivial)

theorem n_586 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F] ((lfZero_tf_iff _).2 (Or.inl z_3452)) [[T, T, F, E, T, F, T, F, F, E, F, T, E, T, F]] [([T, E, F, T, T, F, T, F, F, T, F, E, E, T, F], [T, F, E, T, T, F, T, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3458 trivial)
    (And.intro n_515 trivial)

theorem n_587 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F] [T, T, F, E, T, F, T, F, F, T, F, E, T, E, F] (by decide +kernel) n_584) [] [([T, E, F, T, T, F, T, F, F, T, E, F, T, E, F], [T, F, E, T, T, F, T, F, F, T, E, F, T, E, F]), ([T, T, F, E, T, F, T, F, F, E, T, F, T, E, F], [T, T, F, E, T, F, T, F, F, E, T, F, T, F, E]), ([T, T, F, E, T, F, T, F, F, T, E, F, E, T, F], [T, T, F, E, T, F, T, F, F, T, F, E, E, T, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_516 (And.intro n_585 (And.intro n_586 trivial)))

theorem n_588 : UpperZero (tf [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F] [T, T, F, E, T, F, T, F, F, T, E, T, F, E, F] (by decide +kernel) n_581) [] [([T, E, F, T, T, F, T, F, F, T, E, T, E, F, F], [T, F, E, T, T, F, T, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, F, T, F, F, E, T, T, E, F, F], [T, T, F, E, T, F, T, F, F, E, T, T, F, E, F]), ([T, T, F, E, T, F, T, F, F, T, E, E, T, F, F], [T, T, F, E, T, F, T, F, F, T, E, F, T, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_517 (And.intro n_583 (And.intro n_587 trivial)))

theorem n_589 : UpperZero (tf [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F] [T, T, F, F, T, E, T, F, T, F, E, E, T, F, F] (by decide +kernel) n_572) [[T, T, F, E, T, F, T, F, E, F, T, E, T, F, F]] [([T, E, F, T, T, F, T, F, T, F, E, E, T, F, F], [T, F, E, T, T, F, T, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3301 trivial)
    (And.intro n_521 trivial)

theorem n_590 : UpperZero (tf [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F] [T, T, F, F, T, E, T, F, T, E, F, T, E, F, F] (by decide +kernel) n_573) [] [([T, E, F, T, T, F, T, F, T, E, F, T, E, F, F], [T, F, E, T, T, F, T, F, T, E, F, T, E, F, F]), ([T, T, F, E, T, F, T, F, E, T, F, T, E, F, F], [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F]), ([T, T, F, E, T, F, T, F, T, E, F, E, T, F, F], [T, T, F, E, T, F, T, F, T, F, E, E, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_522 (And.intro n_588 (And.intro n_589 trivial)))

theorem n_591 : UpperZero (tf [T, T, F, E, T, F, T, F, T, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, E, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, E, T, E, F, F, F] [T, T, F, E, T, F, T, F, T, E, T, F, E, F, F] (by decide +kernel) n_555) [] [([T, E, F, T, T, F, T, F, T, E, T, E, F, F, F], [T, F, E, T, T, F, T, F, T, E, T, E, F, F, F]), ([T, T, F, E, T, F, T, F, E, T, T, E, F, F, F], [T, T, F, E, T, F, T, F, E, T, T, F, E, F, F]), ([T, T, F, E, T, F, T, F, T, E, E, T, F, F, F], [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_523 (And.intro n_558 (And.intro n_590 trivial)))

theorem n_592 : UpperZero (tf [T, T, F, E, T, F, T, F, E, T, F, T, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, E, T, F, T, E, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, E, T, F, T, E, F, F] [T, T, F, E, T, F, T, F, F, T, E, T, E, F, F] (by decide +kernel) n_588) [[T, T, F, E, T, F, E, F, T, T, F, T, E, F, F], [T, T, F, E, T, F, T, F, E, T, F, E, T, F, F]] [([T, E, F, T, T, F, T, F, E, T, F, T, E, F, F], [T, F, E, T, T, F, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3467 (And.intro z_1567 trivial))
    (And.intro n_524 trivial)

theorem n_593 : UpperZero (tf [T, T, F, E, T, F, T, F, T, E, E, T, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, T, E, E, T, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, T, E, E, T, F, F, F] [T, T, F, E, T, F, T, F, T, E, F, T, E, F, F] (by decide +kernel) n_590) [] [([T, E, F, T, T, F, T, F, T, E, E, T, F, F, F], [T, F, E, T, T, F, T, F, T, E, E, T, F, F, F]), ([T, T, F, E, T, F, T, F, E, T, E, T, F, F, F], [T, T, F, E, T, F, T, F, E, T, F, T, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_525 (And.intro n_592 trivial))

theorem n_594 : UpperZero (tf [T, T, F, E, T, F, T, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, F, T, E, T, F, T, E, F, F, F] [T, T, F, E, T, F, T, F, T, E, T, E, F, F, F] (by decide +kernel) n_591) [] [([T, E, F, T, T, F, T, E, T, F, T, E, F, F, F], [T, F, E, T, T, F, T, E, T, F, T, E, F, F, F]), ([T, T, F, E, T, F, E, T, T, F, T, E, F, F, F], [T, T, F, E, T, F, E, T, T, F, T, F, E, F, F]), ([T, T, F, E, T, F, T, E, T, F, E, T, F, F, F], [T, T, F, E, T, F, T, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_526 (And.intro n_452 (And.intro n_593 trivial)))

theorem n_595 : UpperZero (tf [T, T, F, E, T, T, E, F, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, E, F, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, E, F, T, F, T, E, F, F, F] [T, T, F, E, T, T, F, E, T, F, T, E, F, F, F] (by decide +kernel) n_454) [] [([T, E, F, T, T, T, E, F, T, F, T, E, F, F, F], [T, F, E, T, T, T, E, F, T, F, T, E, F, F, F]), ([T, T, F, E, T, E, T, F, T, F, T, E, F, F, F], [T, T, F, E, T, F, T, E, T, F, T, E, F, F, F]), ([T, T, F, E, T, T, E, F, T, F, E, T, F, F, F], [T, T, F, E, T, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_527 (And.intro n_594 (And.intro n_169 trivial)))

theorem n_596 : UpperZero (tf [T, T, F, E, T, T, T, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, F, E, E, T, F, F, F, F] [T, T, F, E, T, T, T, F, E, F, T, E, F, F, F] (by decide +kernel) n_455) [] [([T, E, F, T, T, T, T, F, E, E, T, F, F, F, F], [T, F, E, T, T, T, T, F, E, E, T, F, F, F, F]), ([T, T, F, E, T, T, E, F, T, E, T, F, F, F, F], [T, T, F, E, T, T, E, F, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_528 (And.intro n_595 trivial))

theorem n_597 : UpperZero (tf [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F] [T, T, T, F, F, E, T, F, T, E, T, E, F, F, F] (by decide +kernel) n_476) [] [([T, T, T, F, F, E, E, T, T, F, T, E, F, F, F], [T, T, T, F, F, E, E, T, T, F, T, F, E, F, F]), ([T, T, T, F, F, E, T, E, T, F, E, T, F, F, F], [T, T, T, F, F, E, T, F, T, E, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_480 (And.intro n_248 trivial))

theorem n_598 : UpperZero (tf [T, T, T, F, E, F, T, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, T, E, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, F, T, E, T, F, T, E, F, F, F] [T, T, T, F, F, E, T, E, T, F, T, E, F, F, F] (by decide +kernel) n_597) [[T, T, T, F, E, F, T, E, T, F, E, T, F, F, F]] [([T, T, E, F, T, F, T, E, T, F, T, E, F, F, F], [T, T, F, E, T, F, T, E, T, F, T, E, F, F, F]), ([T, T, T, F, E, F, E, T, T, F, T, E, F, F, F], [T, T, T, F, F, E, E, T, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3564 trivial)
    (And.intro n_594 (And.intro n_481 trivial))

theorem n_599 : UpperZero (tf [T, T, T, F, E, T, E, F, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, E, F, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, E, F, T, F, T, E, F, F, F] [T, T, T, F, E, T, F, E, T, F, T, E, F, F, F] (by decide +kernel) n_483) [] [([T, T, E, F, T, T, E, F, T, F, T, E, F, F, F], [T, T, F, E, T, T, E, F, T, F, T, E, F, F, F]), ([T, T, T, F, E, E, T, F, T, F, T, E, F, F, F], [T, T, T, F, E, F, T, E, T, F, T, E, F, F, F]), ([T, T, T, F, E, T, E, F, T, F, E, T, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_595 (And.intro n_598 (And.intro n_275 trivial)))

theorem n_600 : UpperZero (tf [T, T, T, F, E, T, T, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, F, E, E, T, F, F, F, F] [T, T, T, F, E, T, T, F, E, F, T, E, F, F, F] (by decide +kernel) n_484) [] [([T, T, E, F, T, T, T, F, E, E, T, F, F, F, F], [T, T, F, E, T, T, T, F, E, E, T, F, F, F, F]), ([T, T, T, F, E, T, E, F, T, E, T, F, F, F, F], [T, T, T, F, E, T, E, F, T, F, T, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_596 (And.intro n_599 trivial))

theorem n_601 : UpperZero (tf [T, E, T, T, F, T, F, E, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, F, E, T, F, T, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, F, T, F, E, T, F, T, F, F, E, F] (by decide +kernel)) [[E, T, T, T, F, T, F, E, T, F, T, F, F, E, F], [T, E, T, T, F, E, F, T, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3566 (And.intro z_3572 trivial))
    trivial

theorem n_602 : UpperZero (tf [T, T, F, T, E, T, F, E, T, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, T, F, E, T, F, E, F, T, F, F] (lfZero_of_mirror_dec [T, T, F, T, E, T, F, E, T, F, E, F, T, F, F] (by decide +kernel)) [[T, T, F, E, T, T, F, E, T, F, E, F, T, F, F], [T, T, F, T, E, E, F, T, T, F, E, F, T, F, F], [T, T, F, T, E, T, F, E, E, F, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1581 (And.intro z_3576 (And.intro z_3578 trivial)))
    trivial

theorem n_603 : UpperZero (tf [T, T, E, T, F, T, F, E, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, T, F, E, T, F, T, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, F, T, F, E, T, F, T, F, E, F, F] (by decide +kernel)) [[T, T, E, T, F, E, F, T, T, F, T, F, E, F, F]] [([T, E, T, T, F, T, F, E, T, F, T, F, E, F, F], [T, E, T, T, F, T, F, E, T, F, T, F, F, E, F]), ([T, T, E, T, F, T, F, E, T, F, E, F, T, F, F], [T, T, F, T, E, T, F, E, T, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3577 trivial)
    (And.intro n_601 (And.intro n_602 trivial))

theorem n_604 : UpperZero (tf [T, T, F, T, F, E, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, T, F, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3580)) [[T, T, F, E, F, T, E, T, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3583 trivial)
    trivial

theorem n_605 : UpperZero (tf [T, T, F, T, E, F, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, T, F, T, F, F, E, F] (lfZero_of_reply [T, T, F, T, E, F, E, T, T, F, T, F, F, E, F] [T, T, F, T, F, E, E, T, T, F, T, F, F, E, F] (by decide +kernel) n_604) [] [([T, T, F, E, T, F, E, T, T, F, T, F, F, E, F], [T, T, F, E, T, F, E, T, T, F, T, F, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_450 trivial)

theorem n_606 : UpperZero (tf [T, T, F, T, E, F, E, T, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, E, T, T, F, T, F, E, F, F] [T, T, F, T, E, F, E, T, T, F, T, F, F, E, F] (by decide +kernel) n_605) [[T, T, F, T, E, F, E, T, T, F, E, F, T, F, F]] [([T, T, F, E, T, F, E, T, T, F, T, F, E, F, F], [T, T, F, E, T, F, E, T, T, F, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3595 trivial)
    (And.intro n_451 trivial)

theorem n_607 : UpperZero (tf [T, E, T, T, F, F, E, T, T, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, T, F, T, F, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3597)) [[E, T, T, T, F, F, E, T, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3565 trivial)
    trivial

theorem n_608 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, T, F, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, T, F, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3599)) [[T, T, F, F, E, E, T, T, F, F, T, F, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3601 trivial)
    trivial

theorem n_609 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, F, T, F, T, E, F] [T, T, F, F, E, E, T, T, F, F, T, F, T, F, E] (by decide +kernel) n_608) [[T, T, F, F, E, E, T, T, F, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3603 trivial)
    trivial

theorem n_610 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, F, T, E, T, F, F] [T, T, F, F, E, E, T, T, F, F, T, F, T, E, F] (by decide +kernel) n_609) [[T, T, F, F, E, E, T, T, F, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_711 trivial)
    trivial

theorem n_611 : UpperZero (tf [T, T, F, F, E, E, T, T, F, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, T, F, E, T, F, T, F, F] [T, T, F, F, E, E, T, T, F, F, T, E, T, F, F] (by decide +kernel) n_610) [[T, T, F, F, E, E, T, E, F, T, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1572 trivial)
    trivial

theorem n_612 : UpperZero (tf [T, T, F, F, E, T, F, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, T, F, E, T, F, T, F, T, E, F] [T, T, F, F, E, T, F, E, T, F, T, F, T, F, E] (by decide +kernel) n_566) [[T, T, F, F, E, E, F, T, T, F, T, F, T, E, F], [T, T, F, F, E, T, F, E, T, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3604 (And.intro z_3226 trivial))
    trivial

theorem n_613 : UpperZero (tf [T, T, F, F, E, T, F, E, T, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, F, E, T, F, T, E, T, F, F] [T, T, F, F, E, T, F, E, T, F, T, F, T, E, F] (by decide +kernel) n_612) [[T, T, F, F, E, E, F, T, T, F, T, E, T, F, F], [T, T, F, F, E, T, F, E, T, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2061 (And.intro z_1361 trivial))
    trivial

theorem n_614 : UpperZero (tf [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F] [T, T, F, F, E, T, F, E, T, F, T, E, T, F, F] (by decide +kernel) n_613) [[T, T, F, F, E, E, F, T, T, E, T, F, T, F, F], [T, T, F, F, E, T, F, E, E, T, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3605 (And.intro z_3589 trivial))
    trivial

theorem n_615 : UpperZero (tf [T, T, F, F, E, F, T, F, T, F, T, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, F, T, F, T, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3108)) [[T, T, F, F, E, F, T, F, T, F, E, T, T, F, E], [T, T, F, F, E, F, T, F, T, F, T, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3608 (And.intro z_3381 trivial))
    trivial

theorem n_616 : UpperZero (tf [T, T, F, F, E, F, T, F, T, F, T, E, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, F, T, F, T, E, T, E, F] (lfZero_of_reply [T, T, F, F, E, F, T, F, T, F, T, E, T, E, F] [T, T, F, F, E, F, T, F, T, F, T, E, T, F, E] (by decide +kernel) n_615) [[T, T, F, F, E, F, T, F, T, F, E, T, T, E, F], [T, T, F, F, E, F, T, F, T, F, T, E, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3611 (And.intro z_3393 trivial))
    trivial

theorem n_617 : UpperZero (tf [T, T, F, F, E, F, T, F, T, E, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, F, T, E, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, F, T, F, T, E, T, F, T, E, F] [T, T, F, F, E, F, T, F, T, F, T, E, T, E, F] (by decide +kernel) n_616) [[T, T, F, F, E, F, T, F, E, T, T, F, T, E, F], [T, T, F, F, E, F, T, F, T, E, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3613 (And.intro z_3238 trivial))
    trivial

theorem n_618 : UpperZero (tf [T, T, F, F, E, F, T, E, T, F, T, F, T, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, E, T, F, T, F, T, E, F] (lfZero_of_reply [T, T, F, F, E, F, T, E, T, F, T, F, T, E, F] [T, T, F, F, E, F, T, F, T, E, T, F, T, E, F] (by decide +kernel) n_617) [[T, T, F, F, E, F, E, T, T, F, T, F, T, E, F], [T, T, F, F, E, F, T, E, T, F, T, F, E, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3614 (And.intro z_1975 trivial))
    trivial

theorem n_619 : UpperZero (tf [T, T, F, F, E, F, T, E, T, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, F, T, E, T, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, F, T, E, T, F, T, E, T, F, F] [T, T, F, F, E, F, T, E, T, F, T, F, T, E, F] (by decide +kernel) n_618) [[T, T, F, F, E, F, E, T, T, F, T, E, T, F, F], [T, T, F, F, E, F, T, E, T, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3615 (And.intro z_3269 trivial))
    trivial

theorem n_620 : UpperZero (tf [T, T, F, F, E, E, T, F, T, F, T, E, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, F, T, F, T, E, T, F, F] (lfZero_of_reply [T, T, F, F, E, E, T, F, T, F, T, E, T, F, F] [T, T, F, F, E, F, T, E, T, F, T, E, T, F, F] (by decide +kernel) n_619) [[T, T, F, F, E, E, T, F, T, F, E, T, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3464 trivial)
    trivial

theorem n_621 : UpperZero (tf [T, T, F, F, E, T, F, E, E, T, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, E, T, T, F, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_3589)) [[T, T, F, F, E, E, F, T, E, T, T, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1571 trivial)
    trivial

theorem n_622 : UpperZero (tf [T, T, F, F, E, T, E, F, T, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, F, T, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, F, T, E, T, F, T, F, F] [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F] (by decide +kernel) n_614) [] [([T, T, F, F, E, E, T, F, T, E, T, F, T, F, F], [T, T, F, F, E, E, T, F, T, F, T, E, T, F, F]), ([T, T, F, F, E, T, E, F, E, T, T, F, T, F, F], [T, T, F, F, E, T, F, E, E, T, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_620 (And.intro n_621 trivial))

theorem n_623 : UpperZero (tf [T, T, F, F, E, T, E, T, E, F, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, E, F, T, F, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_3591)) [] [([T, T, F, F, E, E, T, T, E, F, T, F, T, F, F], [T, T, F, F, E, E, T, T, F, E, T, F, T, F, F]), ([T, T, F, F, E, T, E, E, T, F, T, F, T, F, F], [T, T, F, F, E, T, E, F, T, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_611 (And.intro n_622 trivial))

theorem n_624 : UpperZero (tf [T, T, F, T, F, E, F, E, T, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, E, T, E, T, F, T, F, F] (lfZero_of_mirror_dec [T, T, F, T, F, E, F, E, T, E, T, F, T, F, F] (by decide +kernel)) [[T, T, F, T, F, E, F, E, E, T, T, F, T, F, F]] [([T, T, F, E, F, T, F, E, T, E, T, F, T, F, F], [T, T, F, F, E, T, F, E, T, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3592 trivial)
    (And.intro n_614 trivial)

theorem n_625 : UpperZero (tf [T, T, F, T, F, F, E, E, E, T, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, T, T, F, T, F, F] (lfZero_of_mirror_dec [T, T, F, T, F, F, E, E, E, T, T, F, T, F, F] (by decide +kernel)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_626 : UpperZero (tf [T, T, F, T, F, E, F, E, E, T, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, E, E, T, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, F, E, E, T, T, F, T, F, F] [T, T, F, T, F, F, E, E, E, T, T, F, T, F, F] (by decide +kernel) n_625) [] [([T, T, F, E, F, T, F, E, E, T, T, F, T, F, F], [T, T, F, F, E, T, F, E, E, T, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_621 trivial)

theorem n_627 : UpperZero (tf [T, T, F, T, F, E, E, F, T, E, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, F, T, E, T, F, T, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, F, T, E, T, F, T, F, F] [T, T, F, T, F, E, F, E, T, E, T, F, T, F, F] (by decide +kernel) n_624) [] [([T, T, F, E, F, T, E, F, T, E, T, F, T, F, F], [T, T, F, F, E, T, E, F, T, E, T, F, T, F, F]), ([T, T, F, T, F, E, E, F, E, T, T, F, T, F, F], [T, T, F, T, F, E, F, E, E, T, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_622 (And.intro n_626 trivial))

theorem n_628 : UpperZero (tf [T, T, F, T, F, E, E, T, E, F, T, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, E, F, T, F, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_3594)) [] [([T, T, F, E, F, T, E, T, E, F, T, F, T, F, F], [T, T, F, F, E, T, E, T, E, F, T, F, T, F, F]), ([T, T, F, T, F, E, E, E, T, F, T, F, T, F, F], [T, T, F, T, F, E, E, F, T, E, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_623 (And.intro n_627 trivial))

theorem n_629 : UpperZero (tf [T, T, F, T, E, F, E, T, T, F, E, F, T, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, T, F, E, F, T, F, F] ((lfZero_tf_iff _).2 (Or.inl z_3595)) [[T, T, F, E, T, F, E, T, T, F, E, F, T, F, F]] [([T, T, F, T, E, F, E, T, E, F, T, F, T, F, F], [T, T, F, T, F, E, E, T, E, F, T, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1579 trivial)
    (And.intro n_628 trivial)

theorem n_630 : UpperZero (tf [T, T, E, T, F, F, E, T, T, F, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, F, E, T, T, F, T, F, E, F, F] (lfZero_of_reply [T, T, E, T, F, F, E, T, T, F, T, F, E, F, F] [T, T, F, T, E, F, E, T, T, F, T, F, E, F, F] (by decide +kernel) n_606) [] [([T, E, T, T, F, F, E, T, T, F, T, F, E, F, F], [T, E, T, T, F, F, E, T, T, F, T, F, F, E, F]), ([T, T, E, T, F, F, E, T, T, F, E, F, T, F, F], [T, T, F, T, E, F, E, T, T, F, E, F, T, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_607 (And.intro n_629 trivial))

theorem n_631 : UpperZero (tf [T, T, T, E, F, F, E, T, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, T, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, F, E, T, T, F, T, E, F, F, F] [T, T, T, F, E, F, E, T, T, F, T, E, F, F, F] (by decide +kernel) n_482) [] [([T, T, E, T, F, F, E, T, T, F, T, E, F, F, F], [T, T, E, T, F, F, E, T, T, F, T, F, E, F, F]), ([T, T, T, E, F, F, E, T, T, F, E, T, F, F, F], [T, T, T, F, E, F, E, T, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_630 (And.intro n_273 trivial))

theorem n_632 : UpperZero (tf [T, T, T, E, F, T, F, E, T, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, T, F, E, T, F, T, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, F, T, F, E, T, F, T, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, F, T, F, E, T, F, T, E, F, F, F], [T, T, E, T, F, T, F, E, T, F, T, F, E, F, F]), ([T, T, T, E, F, E, F, T, T, F, T, E, F, F, F], [T, T, T, E, F, F, E, T, T, F, T, E, F, F, F]), ([T, T, T, E, F, T, F, E, T, F, E, T, F, F, F], [T, T, T, F, E, T, F, E, T, F, E, T, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_603 (And.intro n_631 (And.intro n_275 trivial)))

theorem n_633 : UpperZero (tf [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F] (by decide +kernel)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_634 : UpperZero (tf [T, T, T, T, F, E, F, E, T, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, F, E, T, E, T, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, F, E, F, E, T, E, T, F, F, F, F] (by decide +kernel)) [] [([T, T, T, E, F, T, F, E, T, E, T, F, F, F, F], [T, T, T, E, F, T, F, E, T, F, T, E, F, F, F]), ([T, T, T, T, F, E, F, E, E, T, T, F, F, F, F], [T, T, T, T, F, F, E, E, E, T, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_632 (And.intro n_633 trivial))

theorem n_635 : UpperZero (tf [T, T, T, T, F, E, T, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, F, E, E, T, F, F, F, F] [T, T, T, T, F, F, T, E, E, E, T, F, F, F, F] (by decide +kernel) n_409) [] [([T, T, T, E, F, T, T, F, E, E, T, F, F, F, F], [T, T, T, F, E, T, T, F, E, E, T, F, F, F, F]), ([T, T, T, T, F, E, E, F, T, E, T, F, F, F, F], [T, T, T, T, F, E, F, E, T, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_600 (And.intro n_634 trivial))

theorem n_636 : UpperZero (tf [T, T, T, T, F, T, E, E, F, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, E, F, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, E, F, E, T, F, F, F, F] [T, T, T, T, F, T, E, F, E, E, T, F, F, F, F] (by decide +kernel) n_410) [] [([T, T, T, T, F, E, T, E, F, E, T, F, F, F, F], [T, T, T, T, F, E, T, F, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_635 trivial)

theorem n_637 : UpperZero (tf [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F] [T, T, T, T, F, T, E, F, T, E, E, F, F, F, F] (by decide +kernel) n_345) [] [([T, T, T, T, F, E, T, E, T, F, E, F, F, F, F], [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F]), ([T, T, T, T, F, T, E, E, E, F, T, F, F, F, F], [T, T, T, T, F, T, E, E, F, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_386 (And.intro n_636 trivial))

theorem n_638 : UpperZero (tf [T, T, T, T, E, T, F, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, T, F, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, T, F, T, E, F, E, F, F, F, F] [T, T, T, T, F, T, E, T, E, F, E, F, F, F, F] (by decide +kernel) n_331) [[T, T, T, E, T, T, F, T, E, F, E, F, F, F, F]] [([T, T, T, T, E, T, F, E, T, F, E, F, F, F, F], [T, T, T, T, F, T, E, E, T, F, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_76 trivial)
    (And.intro n_637 trivial)

theorem n_639 : UpperZero (tf [T, T, T, T, E, T, T, E, F, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, T, T, E, F, F, E, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, E, T, T, E, F, F, E, F, F, F, F] (by decide +kernel)) [[T, T, T, E, T, T, T, E, F, F, E, F, F, F, F]] [([T, T, T, T, E, T, E, T, F, F, E, F, F, F, F], [T, T, T, T, E, T, F, T, E, F, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_77 trivial)
    (And.intro n_638 trivial)

theorem n_640 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3616)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_641 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, F, E, F, E, E] [T, T, T, T, T, F, F, T, F, F, F, F, E, E, E] (by decide +kernel) n_640) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_642 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, F, E, E, F, E] [T, T, T, T, T, F, F, T, F, F, F, E, F, E, E] (by decide +kernel) n_641) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_643 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, F, E, E, E, F] [T, T, T, T, T, F, F, T, F, F, F, E, E, F, E] (by decide +kernel) n_642) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_644 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, E, F, E, E, F] [T, T, T, T, T, F, F, T, F, F, F, E, E, E, F] (by decide +kernel) n_643) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_645 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, E, E, F, E, F] [T, T, T, T, T, F, F, T, F, F, E, F, E, E, F] (by decide +kernel) n_644) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_646 : UpperZero (tf [T, T, T, T, T, F, F, T, F, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, F, E, E, E, F, F] [T, T, T, T, T, F, F, T, F, F, E, E, F, E, F] (by decide +kernel) n_645) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_647 : UpperZero (tf [T, T, T, T, T, F, F, T, F, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, E, F, E, E, F, F] [T, T, T, T, T, F, F, T, F, F, E, E, E, F, F] (by decide +kernel) n_646) [[T, T, T, T, T, F, F, E, F, T, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3619 trivial)
    trivial

theorem n_648 : UpperZero (tf [T, T, T, T, T, F, F, T, F, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, E, E, F, E, F, F] [T, T, T, T, T, F, F, T, F, E, F, E, E, F, F] (by decide +kernel) n_647) [[T, T, T, T, T, F, F, E, F, T, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3622 trivial)
    trivial

theorem n_649 : UpperZero (tf [T, T, T, T, T, F, F, T, F, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, F, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, F, E, E, E, F, F, F] [T, T, T, T, T, F, F, T, F, E, E, F, E, F, F] (by decide +kernel) n_648) [[T, T, T, T, T, F, F, E, F, T, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3624 trivial)
    trivial

theorem n_650 : UpperZero (tf [T, T, T, T, T, F, F, T, E, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, E, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, E, F, E, E, F, F, F] [T, T, T, T, T, F, F, T, F, E, E, E, F, F, F] (by decide +kernel) n_649) [[T, T, T, T, T, F, F, E, T, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3627 trivial)
    trivial

theorem n_651 : UpperZero (tf [T, T, T, T, T, F, F, T, E, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, E, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, E, E, F, E, F, F, F] [T, T, T, T, T, F, F, T, E, F, E, E, F, F, F] (by decide +kernel) n_650) [[T, T, T, T, T, F, F, E, T, E, F, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3628 trivial)
    trivial

theorem n_652 : UpperZero (tf [T, T, T, T, T, F, F, T, E, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, T, E, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, T, E, E, E, F, F, F, F] [T, T, T, T, T, F, F, T, E, E, F, E, F, F, F] (by decide +kernel) n_651) [[T, T, T, T, T, F, F, E, T, E, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3631 trivial)
    trivial

theorem n_653 : UpperZero (tf [T, T, T, T, T, F, E, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, T, F, E, E, F, F, F, F] [T, T, T, T, T, F, F, T, E, E, E, F, F, F, F] (by decide +kernel) n_652) [[T, T, T, T, E, F, T, T, F, E, E, F, F, F, F], [T, T, T, T, T, F, E, E, F, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3661 (And.intro z_3667 trivial))
    trivial

theorem n_654 : UpperZero (tf [T, T, T, T, F, E, T, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, F, E, E, F, F, F, F] [T, T, T, T, F, E, T, T, F, E, F, E, F, F, F] (by decide +kernel) n_315) [[T, T, T, E, F, T, T, T, F, E, E, F, F, F, F], [T, T, T, T, F, E, T, E, F, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3702 (And.intro z_3660 trivial))
    trivial

theorem n_655 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, F, F, E, F, E] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, F, F, E, F, E] [T, T, T, F, E, T, T, T, F, F, F, F, F, E, E] (by decide +kernel) n_15) [[T, T, E, F, T, T, T, T, F, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3704 trivial)
    trivial

theorem n_656 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, F, F, E, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, F, F, E, E, F] [T, T, T, F, E, T, T, T, F, F, F, F, E, F, E] (by decide +kernel) n_655) [[T, T, E, F, T, T, T, T, F, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3706 trivial)
    trivial

theorem n_657 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, F, E, F, E, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, F, E, F, E, F] [T, T, T, F, E, T, T, T, F, F, F, F, E, E, F] (by decide +kernel) n_656) [[T, T, E, F, T, T, T, T, F, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3708 trivial)
    trivial

theorem n_658 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, F, E, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, F, E, E, F, F] [T, T, T, F, E, T, T, T, F, F, F, E, F, E, F] (by decide +kernel) n_657) [[T, T, E, F, T, T, T, T, F, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3710 trivial)
    trivial

theorem n_659 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, E, F, E, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, E, F, E, F, F] [T, T, T, F, E, T, T, T, F, F, F, E, E, F, F] (by decide +kernel) n_658) [[T, T, E, F, T, T, T, T, F, F, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3712 trivial)
    trivial

theorem n_660 : UpperZero (tf [T, T, T, F, E, T, T, T, F, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, F, E, E, F, F, F] [T, T, T, F, E, T, T, T, F, F, E, F, E, F, F] (by decide +kernel) n_659) [[T, T, E, F, T, T, T, T, F, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3714 trivial)
    trivial

theorem n_661 : UpperZero (tf [T, T, T, F, E, T, T, T, F, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, E, F, E, F, F, F] [T, T, T, F, E, T, T, T, F, F, E, E, F, F, F] (by decide +kernel) n_660) [[T, T, E, F, T, T, T, T, F, E, F, E, F, F, F]] [([T, T, T, F, E, T, T, E, F, T, F, E, F, F, F], [T, T, T, F, E, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3723 trivial)
    (And.intro n_283 trivial)

theorem n_662 : UpperZero (tf [T, T, T, F, E, T, T, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, F, E, E, F, F, F, F] [T, T, T, F, E, T, T, T, F, E, F, E, F, F, F] (by decide +kernel) n_661) [[T, T, E, F, T, T, T, T, F, E, E, F, F, F, F], [T, T, T, F, E, T, T, E, F, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3739 (And.intro z_3659 trivial))
    trivial

theorem n_663 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, F, F, E, F, E] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, F, F, E, F, E] [T, T, F, E, T, T, T, T, F, F, F, F, F, E, E] (by decide +kernel) n_14) [[T, E, F, T, T, T, T, T, F, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3741 trivial)
    trivial

theorem n_664 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, F, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, F, F, E, E, F] [T, T, F, E, T, T, T, T, F, F, F, F, E, F, E] (by decide +kernel) n_663) [[T, E, F, T, T, T, T, T, F, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3744 trivial)
    trivial

theorem n_665 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, F, E, F, E, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, F, E, F, E, F] [T, T, F, E, T, T, T, T, F, F, F, F, E, E, F] (by decide +kernel) n_664) [[T, E, F, T, T, T, T, T, F, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3746 trivial)
    trivial

theorem n_666 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, F, E, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, F, E, E, F, F] [T, T, F, E, T, T, T, T, F, F, F, E, F, E, F] (by decide +kernel) n_665) [[T, E, F, T, T, T, T, T, F, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3748 trivial)
    trivial

theorem n_667 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, E, F, E, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, E, F, E, F, F] [T, T, F, E, T, T, T, T, F, F, F, E, E, F, F] (by decide +kernel) n_666) [[T, E, F, T, T, T, T, T, F, F, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3750 trivial)
    trivial

theorem n_668 : UpperZero (tf [T, T, F, E, T, T, T, T, F, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, F, E, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, F, E, E, F, F, F] [T, T, F, E, T, T, T, T, F, F, E, F, E, F, F] (by decide +kernel) n_667) [[T, E, F, T, T, T, T, T, F, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3752 trivial)
    trivial

theorem n_669 : UpperZero (tf [T, T, F, E, T, T, T, T, F, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, E, F, E, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, E, F, E, F, F, F] [T, T, F, E, T, T, T, T, F, F, E, E, F, F, F] (by decide +kernel) n_668) [[T, E, F, T, T, T, T, T, F, E, F, E, F, F, F]] [([T, T, F, E, T, T, T, E, F, T, F, E, F, F, F], [T, T, F, E, T, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3762 trivial)
    (And.intro n_177 trivial)

theorem n_670 : UpperZero (tf [T, T, F, E, T, T, T, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, F, E, E, F, F, F, F] [T, T, F, E, T, T, T, T, F, E, F, E, F, F, F] (by decide +kernel) n_669) [[T, E, F, T, T, T, T, T, F, E, E, F, F, F, F], [T, T, F, E, T, T, T, E, F, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3784 (And.intro z_3658 trivial))
    trivial

theorem n_671 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, F, F, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, F, F, E, F, E] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, F, F, E, F, E] [T, F, E, T, T, T, T, T, F, F, F, F, F, E, E] (by decide +kernel) n_13) [[E, F, T, T, T, T, T, T, F, F, F, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3785 trivial)
    trivial

theorem n_672 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, F, F, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, F, F, E, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, F, F, E, E, F] [T, F, E, T, T, T, T, T, F, F, F, F, E, F, E] (by decide +kernel) n_671) [[E, F, T, T, T, T, T, T, F, F, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3786 trivial)
    trivial

theorem n_673 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, F, E, F, E, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, F, E, F, E, F] [T, F, E, T, T, T, T, T, F, F, F, F, E, E, F] (by decide +kernel) n_672) [[E, F, T, T, T, T, T, T, F, F, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3787 trivial)
    trivial

theorem n_674 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, F, E, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, F, E, E, F, F] [T, F, E, T, T, T, T, T, F, F, F, E, F, E, F] (by decide +kernel) n_673) [[E, F, T, T, T, T, T, T, F, F, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3788 trivial)
    trivial

theorem n_675 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, E, F, E, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, E, F, E, F, F] [T, F, E, T, T, T, T, T, F, F, F, E, E, F, F] (by decide +kernel) n_674) [[E, F, T, T, T, T, T, T, F, F, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3789 trivial)
    trivial

theorem n_676 : UpperZero (tf [T, F, E, T, T, T, T, T, F, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, F, E, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, F, E, E, F, F, F] [T, F, E, T, T, T, T, T, F, F, E, F, E, F, F] (by decide +kernel) n_675) [[E, F, T, T, T, T, T, T, F, F, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3790 trivial)
    trivial

theorem n_677 : UpperZero (tf [T, F, E, T, T, T, T, T, F, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, E, F, E, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, E, F, E, F, F, F] [T, F, E, T, T, T, T, T, F, F, E, E, F, F, F] (by decide +kernel) n_676) [[E, F, T, T, T, T, T, T, F, E, F, E, F, F, F]] [([T, F, E, T, T, T, T, E, F, T, F, E, F, F, F], [T, F, E, T, T, T, T, F, E, T, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3791 trivial)
    (And.intro n_110 trivial)

theorem n_678 : UpperZero (tf [T, F, E, T, T, T, T, T, F, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, F, E, E, F, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, F, E, E, F, F, F, F] [T, F, E, T, T, T, T, T, F, E, F, E, F, F, F] (by decide +kernel) n_677) [[E, F, T, T, T, T, T, T, F, E, E, F, F, F, F], [T, F, E, T, T, T, T, E, F, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3792 (And.intro z_3657 trivial))
    trivial

theorem n_679 : UpperZero (tf [T, F, E, T, T, T, T, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, F, E, T, T, T, T, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, F, E, T, T, T, T, T, E, F, E, F, F, F, F] [T, F, E, T, T, T, T, T, F, E, E, F, F, F, F] (by decide +kernel) n_678) [[E, F, T, T, T, T, T, T, E, F, E, F, F, F, F]] [([T, F, E, T, T, T, T, E, T, F, E, F, F, F, F], [T, F, E, T, T, T, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3793 trivial)
    (And.intro n_383 trivial)

theorem n_680 : UpperZero (tf [T, T, F, E, T, T, T, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, F, E, T, T, T, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, F, E, T, T, T, T, E, F, E, F, F, F, F] [T, T, F, E, T, T, T, T, F, E, E, F, F, F, F] (by decide +kernel) n_670) [] [([T, E, F, T, T, T, T, T, E, F, E, F, F, F, F], [T, F, E, T, T, T, T, T, E, F, E, F, F, F, F]), ([T, T, F, E, T, T, T, E, T, F, E, F, F, F, F], [T, T, F, E, T, T, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_679 (And.intro n_384 trivial))

theorem n_681 : UpperZero (tf [T, T, T, F, E, T, T, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, F, E, T, T, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, F, E, T, T, T, E, F, E, F, F, F, F] [T, T, T, F, E, T, T, T, F, E, E, F, F, F, F] (by decide +kernel) n_662) [] [([T, T, E, F, T, T, T, T, E, F, E, F, F, F, F], [T, T, F, E, T, T, T, T, E, F, E, F, F, F, F]), ([T, T, T, F, E, T, T, E, T, F, E, F, F, F, F], [T, T, T, F, E, T, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_680 (And.intro n_385 trivial))

theorem n_682 : UpperZero (tf [T, T, T, T, F, E, T, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, F, E, T, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, F, E, T, T, E, F, E, F, F, F, F] [T, T, T, T, F, E, T, T, F, E, E, F, F, F, F] (by decide +kernel) n_654) [] [([T, T, T, E, F, T, T, T, E, F, E, F, F, F, F], [T, T, T, F, E, T, T, T, E, F, E, F, F, F, F]), ([T, T, T, T, F, E, T, E, T, F, E, F, F, F, F], [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_681 (And.intro n_386 trivial))

theorem n_683 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3794)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_684 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, F, E, F, E, E] [T, T, T, T, T, F, F, F, T, F, F, F, E, E, E] (by decide +kernel) n_683) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_685 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, F, E, E, F, E] [T, T, T, T, T, F, F, F, T, F, F, E, F, E, E] (by decide +kernel) n_684) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_686 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, F, E, E, E, F] [T, T, T, T, T, F, F, F, T, F, F, E, E, F, E] (by decide +kernel) n_685) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_687 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, E, F, E, E, F] [T, T, T, T, T, F, F, F, T, F, F, E, E, E, F] (by decide +kernel) n_686) [[T, T, T, T, T, F, F, F, E, F, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3797 trivial)
    trivial

theorem n_688 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, E, E, F, E, F] [T, T, T, T, T, F, F, F, T, F, E, F, E, E, F] (by decide +kernel) n_687) [[T, T, T, T, T, F, F, F, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3800 trivial)
    trivial

theorem n_689 : UpperZero (tf [T, T, T, T, T, F, F, F, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, F, E, E, E, F, F] [T, T, T, T, T, F, F, F, T, F, E, E, F, E, F] (by decide +kernel) n_688) [[T, T, T, T, T, F, F, F, E, F, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3802 trivial)
    trivial

theorem n_690 : UpperZero (tf [T, T, T, T, T, F, F, F, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, E, F, E, E, F, F] [T, T, T, T, T, F, F, F, T, F, E, E, E, F, F] (by decide +kernel) n_689) [[T, T, T, T, T, F, F, F, E, T, F, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3805 trivial)
    trivial

theorem n_691 : UpperZero (tf [T, T, T, T, T, F, F, F, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, E, E, F, E, F, F] [T, T, T, T, T, F, F, F, T, E, F, E, E, F, F] (by decide +kernel) n_690) [[T, T, T, T, T, F, F, F, E, T, E, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3806 trivial)
    trivial

theorem n_692 : UpperZero (tf [T, T, T, T, T, F, F, F, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, T, E, E, E, F, F, F] [T, T, T, T, T, F, F, F, T, E, E, F, E, F, F] (by decide +kernel) n_691) [[T, T, T, T, T, F, F, F, E, T, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3807 trivial)
    trivial

theorem n_693 : UpperZero (tf [T, T, T, T, T, F, F, E, T, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, T, F, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, T, F, E, E, F, F, F] [T, T, T, T, T, F, F, F, T, E, E, E, F, F, F] (by decide +kernel) n_692) [[T, T, T, T, T, F, F, E, E, F, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3809 trivial)
    trivial

theorem n_694 : UpperZero (tf [T, T, T, T, T, F, F, E, T, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, T, E, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, T, E, F, E, F, F, F] [T, T, T, T, T, F, F, E, T, F, E, E, F, F, F] (by decide +kernel) n_693) [[T, T, T, T, T, F, F, E, E, T, F, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3630 trivial)
    trivial

theorem n_695 : UpperZero (tf [T, T, T, T, T, F, F, E, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, T, E, E, F, F, F, F] [T, T, T, T, T, F, F, E, T, E, F, E, F, F, F] (by decide +kernel) n_694) [[T, T, T, T, T, F, F, E, E, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3810 trivial)
    trivial

theorem n_696 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3811)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_697 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, F, E, F, E, E] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, F, E, F, E, E] [T, T, T, T, T, F, F, F, F, T, F, F, E, E, E] (by decide +kernel) n_696) [[T, T, T, T, T, F, F, F, F, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3814 trivial)
    trivial

theorem n_698 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, F, E, E, F, E] [T, T, T, T, T, F, F, F, F, T, F, E, F, E, E] (by decide +kernel) n_697) [[T, T, T, T, T, F, F, F, F, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3817 trivial)
    trivial

theorem n_699 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, F, E, E, E, F] [T, T, T, T, T, F, F, F, F, T, F, E, E, F, E] (by decide +kernel) n_698) [[T, T, T, T, T, F, F, F, F, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3819 trivial)
    trivial

theorem n_700 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, E, F, E, E, F] [T, T, T, T, T, F, F, F, F, T, F, E, E, E, F] (by decide +kernel) n_699) [[T, T, T, T, T, F, F, F, F, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3822 trivial)
    trivial

theorem n_701 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, E, E, F, E, F] [T, T, T, T, T, F, F, F, F, T, E, F, E, E, F] (by decide +kernel) n_700) [[T, T, T, T, T, F, F, F, F, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3823 trivial)
    trivial

theorem n_702 : UpperZero (tf [T, T, T, T, T, F, F, F, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, T, E, E, E, F, F] [T, T, T, T, T, F, F, F, F, T, E, E, F, E, F] (by decide +kernel) n_701) [[T, T, T, T, T, F, F, F, F, E, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3824 trivial)
    trivial

theorem n_703 : UpperZero (tf [T, T, T, T, T, F, F, F, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, T, F, E, E, F, F] [T, T, T, T, T, F, F, F, F, T, E, E, E, F, F] (by decide +kernel) n_702) [[T, T, T, T, T, F, F, F, E, E, F, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3618 trivial)
    trivial

theorem n_704 : UpperZero (tf [T, T, T, T, T, F, F, F, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, T, E, F, E, F, F] [T, T, T, T, T, F, F, F, E, T, F, E, E, F, F] (by decide +kernel) n_703) [[T, T, T, T, T, F, F, F, E, E, T, F, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3621 trivial)
    trivial

theorem n_705 : UpperZero (tf [T, T, T, T, T, F, F, F, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, T, E, E, F, F, F] [T, T, T, T, T, F, F, F, E, T, E, F, E, F, F] (by decide +kernel) n_704) [[T, T, T, T, T, F, F, F, E, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3623 trivial)
    trivial

theorem n_706 : UpperZero (tf [T, T, T, T, T, F, F, E, F, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, F, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, F, T, E, E, F, F, F] [T, T, T, T, T, F, F, F, E, T, E, E, F, F, F] (by decide +kernel) n_705) [[T, T, T, T, T, F, F, E, F, E, T, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3626 trivial)
    trivial

theorem n_707 : UpperZero (tf [T, T, T, T, T, F, F, E, E, T, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, E, T, F, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, E, T, F, E, F, F, F] [T, T, T, T, T, F, F, E, F, T, E, E, F, F, F] (by decide +kernel) n_706) [[T, T, T, T, T, F, F, E, E, E, F, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3825 trivial)
    trivial

theorem n_708 : UpperZero (tf [T, T, T, T, T, F, F, E, E, T, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, E, T, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, E, T, E, F, F, F, F] [T, T, T, T, T, F, F, E, E, T, F, E, F, F, F] (by decide +kernel) n_707) [[T, T, T, T, T, F, F, E, E, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3826 trivial)
    trivial

theorem n_709 : UpperZero (tf [T, T, T, T, T, F, E, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, F, T, E, E, F, F, F, F] [T, T, T, T, T, F, F, E, T, E, E, F, F, F, F] (by decide +kernel) n_695) [] [([T, T, T, T, E, F, T, F, T, E, E, F, F, F, F], [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F]), ([T, T, T, T, T, F, E, F, E, T, E, F, F, F, F], [T, T, T, T, T, F, F, E, E, T, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_386 (And.intro n_708 trivial))

theorem n_710 : UpperZero (tf [T, T, T, T, T, F, E, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, T, E, F, E, F, F, F, F] [T, T, T, T, T, F, E, T, F, E, E, F, F, F, F] (by decide +kernel) n_653) [] [([T, T, T, T, E, F, T, T, E, F, E, F, F, F, F], [T, T, T, T, F, E, T, T, E, F, E, F, F, F, F]), ([T, T, T, T, T, F, E, E, T, F, E, F, F, F, F], [T, T, T, T, T, F, E, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_682 (And.intro n_709 trivial))

theorem n_711 : UpperZero (tf [T, T, T, T, E, F, T, F, T, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, T, F, T, E, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, T, F, T, E, E, F, F, F, F] [T, T, T, T, F, E, T, F, T, E, E, F, F, F, F] (by decide +kernel) n_386) [[T, T, T, E, T, F, T, F, T, E, E, F, F, F, F], [T, T, T, T, E, F, T, F, E, T, E, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3863 (And.intro z_3866 trivial))
    trivial

theorem n_712 : UpperZero (tf [T, T, T, T, E, F, T, T, E, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, F, T, T, E, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, E, F, T, T, E, F, E, F, F, F, F] [T, T, T, T, F, E, T, T, E, F, E, F, F, F, F] (by decide +kernel) n_682) [[T, T, T, E, T, F, T, T, E, F, E, F, F, F, F]] [([T, T, T, T, E, F, T, E, T, F, E, F, F, F, F], [T, T, T, T, E, F, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3864 trivial)
    (And.intro n_711 trivial)

theorem n_713 : UpperZero (tf [T, T, T, T, T, F, E, E, T, F, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, E, T, F, E, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, E, T, F, E, F, F, F, F] [T, T, T, T, T, F, E, F, T, E, E, F, F, F, F] (by decide +kernel) n_709) [[T, T, T, T, T, F, E, E, E, F, T, F, F, F, F]] [([T, T, T, T, E, F, T, E, T, F, E, F, F, F, F], [T, T, T, T, E, F, T, F, T, E, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3871 trivial)
    (And.intro n_711 trivial)

theorem n_714 : UpperZero (tf [T, T, T, T, T, F, E, T, E, E, F, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, T, E, E, F, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, T, E, E, F, F, F, F, F] [T, T, T, T, T, F, E, T, E, F, E, F, F, F, F] (by decide +kernel) n_710) [] [([T, T, T, T, E, F, T, T, E, E, F, F, F, F, F], [T, T, T, T, E, F, T, T, E, F, E, F, F, F, F]), ([T, T, T, T, T, F, E, E, T, E, F, F, F, F, F], [T, T, T, T, T, F, E, E, T, F, E, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_712 (And.intro n_713 trivial))

theorem n_715 : UpperZero (tf [T, T, T, T, T, F, F, F, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3874)) [[T, T, T, T, T, F, F, F, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3813 trivial)
    trivial

theorem n_716 : UpperZero (tf [T, T, T, T, T, F, F, F, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3875)) [] [([T, T, T, T, T, F, F, F, F, F, E, T, E, F, E], [T, T, T, T, T, F, F, F, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_715 trivial)

theorem n_717 : UpperZero (tf [T, T, T, T, T, F, F, F, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, F, T, E, E, E, F] [T, T, T, T, T, F, F, F, F, F, T, E, E, F, E] (by decide +kernel) n_716) [[T, T, T, T, T, F, F, F, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3876 trivial)
    trivial

theorem n_718 : UpperZero (tf [T, T, T, T, T, F, F, F, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, E, T, F, E, E, F] [T, T, T, T, T, F, F, F, F, F, T, E, E, E, F] (by decide +kernel) n_717) [[T, T, T, T, T, F, F, F, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3796 trivial)
    trivial

theorem n_719 : UpperZero (tf [T, T, T, T, T, F, F, F, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, E, T, E, F, E, F] [T, T, T, T, T, F, F, F, F, E, T, F, E, E, F] (by decide +kernel) n_718) [[T, T, T, T, T, F, F, F, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3799 trivial)
    trivial

theorem n_720 : UpperZero (tf [T, T, T, T, T, F, F, F, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, F, E, T, E, E, F, F] [T, T, T, T, T, F, F, F, F, E, T, E, F, E, F] (by decide +kernel) n_719) [[T, T, T, T, T, F, F, F, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3801 trivial)
    trivial

theorem n_721 : UpperZero (tf [T, T, T, T, T, F, F, F, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, F, T, E, E, F, F] [T, T, T, T, T, F, F, F, F, E, T, E, E, F, F] (by decide +kernel) n_720) [[T, T, T, T, T, F, F, F, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3804 trivial)
    trivial

theorem n_722 : UpperZero (tf [T, T, T, T, T, F, F, F, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, E, T, F, E, F, F] [T, T, T, T, T, F, F, F, E, F, T, E, E, F, F] (by decide +kernel) n_721) [[T, T, T, T, T, F, F, F, E, E, E, F, T, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3877 trivial)
    trivial

theorem n_723 : UpperZero (tf [T, T, T, T, T, F, F, F, E, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, F, E, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, F, E, E, T, E, F, F, F] [T, T, T, T, T, F, F, F, E, E, T, F, E, F, F] (by decide +kernel) n_722) [[T, T, T, T, T, F, F, F, E, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3625 trivial)
    trivial

theorem n_724 : UpperZero (tf [T, T, T, T, T, F, F, E, F, E, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, F, E, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, F, E, T, E, F, F, F] [T, T, T, T, T, F, F, F, E, E, T, E, F, F, F] (by decide +kernel) n_723) [[T, T, T, T, T, F, F, E, F, E, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3808 trivial)
    trivial

theorem n_725 : UpperZero (tf [T, T, T, T, T, F, F, E, E, F, T, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, E, F, T, E, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, E, F, T, E, F, F, F] [T, T, T, T, T, F, F, E, F, E, T, E, F, F, F] (by decide +kernel) n_724) [[T, T, T, T, T, F, F, E, E, F, E, T, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3629 trivial)
    trivial

theorem n_726 : UpperZero (tf [T, T, T, T, T, F, F, E, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, F, E, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, F, E, E, E, T, F, F, F, F] [T, T, T, T, T, F, F, E, E, F, T, E, F, F, F] (by decide +kernel) n_725) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_727 : UpperZero (tf [T, T, T, T, T, F, E, F, E, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, F, E, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, F, E, E, T, F, F, F, F] [T, T, T, T, T, F, F, E, E, E, T, F, F, F, F] (by decide +kernel) n_726) [] [([T, T, T, T, E, F, T, F, E, E, T, F, F, F, F], [T, T, T, T, F, E, T, F, E, E, T, F, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_635 trivial)

theorem n_728 : UpperZero (tf [T, T, T, T, T, F, E, E, F, E, T, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, T, F, E, E, F, E, T, F, F, F, F] (lfZero_of_reply [T, T, T, T, T, F, E, E, F, E, T, F, F, F, F] [T, T, T, T, T, F, E, F, E, E, T, F, F, F, F] (by decide +kernel) n_727) [[T, T, T, T, E, F, T, E, F, E, T, F, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3870 trivial)
    trivial

theorem n_729 : UpperZero (tf [T, E, T, T, F, T, F, T, F, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, F, T, F, F, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3885)) [[E, T, T, T, F, T, F, T, F, F, T, F, E, E, F], [T, E, T, T, F, T, F, T, F, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3889 (And.intro z_3891 trivial))
    trivial

theorem n_730 : UpperZero (tf [T, E, T, T, F, T, F, T, F, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, F, T, F, F, T, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, T, F, T, F, F, T, E, F, E, F] [T, E, T, T, F, T, F, T, F, F, T, F, E, E, F] (by decide +kernel) n_729) [[E, T, T, T, F, T, F, T, F, F, T, E, F, E, F], [T, E, T, T, F, T, F, T, F, F, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3686 (And.intro z_3688 trivial))
    trivial

theorem n_731 : UpperZero (tf [T, E, T, T, F, T, F, T, F, E, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, F, T, F, E, T, F, F, E, F] (lfZero_of_reply [T, E, T, T, F, T, F, T, F, E, T, F, F, E, F] [T, E, T, T, F, T, F, T, F, F, T, E, F, E, F] (by decide +kernel) n_730) [[E, T, T, T, F, T, F, T, F, E, T, F, F, E, F], [T, E, T, T, F, T, F, E, F, T, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3893 (And.intro z_3897 trivial))
    trivial

theorem n_732 : UpperZero (tf [T, E, T, T, F, T, F, T, E, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, F, T, E, F, T, F, F, E, F] (lfZero_of_reply [T, E, T, T, F, T, F, T, E, F, T, F, F, E, F] [T, E, T, T, F, T, F, T, F, E, T, F, F, E, F] (by decide +kernel) n_731) [[E, T, T, T, F, T, F, T, E, F, T, F, F, E, F], [T, E, T, T, F, T, F, E, T, F, T, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3880 (And.intro z_3898 trivial))
    trivial

theorem n_733 : UpperZero (tf [T, E, T, T, F, T, T, E, F, F, T, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, T, T, E, F, F, T, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, F, T, T, E, F, F, T, F, F, E, F] (by decide +kernel)) [[E, T, T, T, F, T, T, E, F, F, T, F, F, E, F]] [([T, E, T, T, F, T, E, T, F, F, T, F, F, E, F], [T, E, T, T, F, T, F, T, E, F, T, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3881 trivial)
    (And.intro n_732 trivial)

theorem n_734 : UpperZero (tf [T, T, F, T, F, T, F, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3901)) [[T, T, F, T, F, T, F, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3904 trivial)
    trivial

theorem n_735 : UpperZero (tf [T, T, F, T, F, T, F, T, F, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3902)) [] [([T, T, F, T, F, T, F, T, F, F, E, T, E, F, E], [T, T, F, T, F, T, F, T, F, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_734 trivial)

theorem n_736 : UpperZero (tf [T, T, F, T, F, T, F, T, F, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, F, T, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, F, T, E, E, E, F] [T, T, F, T, F, T, F, T, F, F, T, E, E, F, E] (by decide +kernel) n_735) [[T, T, F, T, F, T, F, T, F, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3907 trivial)
    trivial

theorem n_737 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, T, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, T, F, E, E, F] [T, T, F, T, F, T, F, T, F, F, T, E, E, E, F] (by decide +kernel) n_736) [[T, T, F, T, F, T, F, E, F, T, T, F, E, E, F], [T, T, F, T, F, T, F, T, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3942 (And.intro z_3944 trivial))
    trivial

theorem n_738 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, T, E, F, E, F] [T, T, F, T, F, T, F, T, F, E, T, F, E, E, F] (by decide +kernel) n_737) [[T, T, F, T, F, T, F, E, F, T, T, E, F, E, F], [T, T, F, T, F, T, F, T, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3960 (And.intro z_3962 trivial))
    trivial

theorem n_739 : UpperZero (tf [T, T, F, T, F, T, F, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, F, E, T, E, E, F, F] [T, T, F, T, F, T, F, T, F, E, T, E, F, E, F] (by decide +kernel) n_738) [[T, T, F, T, F, T, F, E, F, T, T, E, E, F, F], [T, T, F, T, F, T, F, T, F, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3971 (And.intro z_3972 trivial))
    trivial

theorem n_740 : UpperZero (tf [T, T, F, T, F, T, F, T, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, T, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, T, F, T, E, F, T, E, E, F, F] [T, T, F, T, F, T, F, T, F, E, T, E, E, F, F] (by decide +kernel) n_739) [[T, T, F, T, F, T, F, E, T, F, T, E, E, F, F], [T, T, F, T, F, T, F, T, E, F, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3986 (And.intro z_3990 trivial))
    trivial

theorem n_741 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_3999)) [[T, T, F, T, F, T, F, F, E, T, T, F, E, E, F], [T, T, F, T, F, T, F, F, T, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4000 (And.intro z_3984 trivial))
    trivial

theorem n_742 : UpperZero (tf [T, T, F, T, F, T, F, F, T, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, T, F, F, T, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, T, F, F, T, E, T, E, F, E, F] [T, T, F, T, F, T, F, F, T, E, T, F, E, E, F] (by decide +kernel) n_741) [[T, T, F, T, F, T, F, F, E, T, T, E, F, E, F], [T, T, F, T, F, T, F, F, T, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4002 (And.intro z_4004 trivial))
    trivial

end Cgt.Cert_6_3
