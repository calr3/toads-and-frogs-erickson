module

public import Cgt.Cert.Case_4_6.Part1

@[expose] public section

/-! Machine-generated certificate: `T^4 □^6 F^4` is infinitesimal (part 2 of 5). -/

namespace Cgt.Cert_4_6
open Cell Game

theorem z_3990 : le (tf [F, E, F, E, E, T, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, T, F, E, E, T, T, F] [([F, E, F, E, E, E, T, T, F, E, E, T, T, F], [F, F, E, E, E, E, T, T, F, E, E, T, T, F]), ([F, E, F, E, E, T, E, E, F, T, E, T, T, F], [F, F, E, E, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3987 (And.intro z_3989 trivial))

theorem z_3991 : le (tf [F, F, E, E, T, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, E, F, E, T, T, T, F] [([F, F, E, E, E, T, E, E, F, E, T, T, T, F], [F, F, E, E, E, T, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3988 trivial)

theorem z_3992 : le (tf [F, E, F, E, T, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, E, F, T, E, T, T, F] [([F, E, F, E, E, T, E, E, F, T, E, T, T, F], [F, F, E, E, E, T, E, E, F, T, E, T, T, F]), ([F, E, F, E, T, E, E, E, F, E, T, T, T, F], [F, F, E, E, T, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3989 (And.intro z_3991 trivial))

theorem z_3993 : le (tf [F, E, E, F, T, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, F, E, E, T, T, F] [([F, E, E, F, E, T, E, T, F, E, E, T, T, F], [F, E, F, E, E, T, E, T, F, E, E, T, T, F]), ([F, E, E, F, T, E, E, E, F, T, E, T, T, F], [F, E, F, E, T, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3990 (And.intro z_3992 trivial))

theorem z_3994 : le (tf [F, E, E, F, T, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, E, F, T, E, T, F] [([F, E, E, F, E, T, E, T, E, F, T, E, T, F], [F, E, E, F, E, T, E, T, E, F, T, F, T, E]), ([F, E, E, F, T, E, E, E, T, F, T, E, T, F], [F, E, E, F, T, E, E, E, T, F, T, F, T, E]), ([F, E, E, F, T, E, E, T, E, F, E, T, T, F], [F, E, E, F, T, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_623 (And.intro z_615 (And.intro z_3993 trivial)))

theorem z_3995 : le (tf [F, F, E, E, E, E, F, T, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, T, T, E, E, F, T, T] [([F, F, E, E, E, E, F, T, E, T, E, F, T, T], [F, F, E, E, E, F, E, T, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_361 trivial)

theorem z_3996 : le (tf [F, E, F, E, E, E, F, T, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, T, E, T, F, E, T] [([F, E, F, E, E, E, F, T, E, T, T, F, E, T], [F, F, E, E, E, E, F, T, E, T, T, F, E, T]), ([F, E, F, E, E, E, F, T, T, E, E, F, T, T], [F, F, E, E, E, E, F, T, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_583 (And.intro z_3995 trivial))

theorem z_3997 : le (tf [F, E, E, F, E, E, F, T, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, F, T, T, E, T, F, T, E] [([F, E, E, F, E, E, F, T, E, T, T, F, T, E], [F, E, F, E, E, E, F, T, E, T, T, F, T, E]), ([F, E, E, F, E, E, F, T, T, E, T, F, E, T], [F, E, F, E, E, E, F, T, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_634 (And.intro z_3996 trivial))

theorem z_3998 : le (tf [F, E, F, E, E, T, F, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, E, T, E, E, F, T, T] [([F, E, F, E, E, E, F, T, T, E, E, F, T, T], [F, F, E, E, E, E, F, T, T, E, E, F, T, T]), ([F, E, F, E, E, T, F, E, E, T, E, F, T, T], [F, F, E, E, E, T, F, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3995 (And.intro z_363 trivial))

theorem z_3999 : le (tf [F, E, E, F, E, T, F, E, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, T, E, T, F, E, T] [([F, E, E, F, E, E, F, T, T, E, T, F, E, T], [F, E, F, E, E, E, F, T, T, E, T, F, E, T]), ([F, E, E, F, E, T, F, E, E, T, T, F, E, T], [F, E, F, E, E, T, F, E, E, T, T, F, E, T]), ([F, E, E, F, E, T, F, E, T, E, E, F, T, T], [F, E, F, E, E, T, F, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3996 (And.intro z_635 (And.intro z_3998 trivial)))

theorem z_4000 : le (tf [E, F, E, F, E, T, F, E, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, E, T, F, E, T, E, T, F, T, E] [([E, F, E, F, E, E, F, T, T, E, T, F, T, E], [F, E, E, F, E, E, F, T, T, E, T, F, T, E]), ([E, F, E, F, E, T, F, E, E, T, T, F, T, E], [F, E, E, F, E, T, F, E, E, T, T, F, T, E]), ([E, F, E, F, E, T, F, E, T, E, T, F, E, T], [F, E, E, F, E, T, F, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3997 (And.intro z_636 (And.intro z_3999 trivial)))

theorem z_4001 : le (tf [F, E, F, E, E, F, E, T, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, E, T, T, E, E, T, T, F] [([F, E, F, E, E, F, E, T, E, T, E, T, T, F], [F, F, E, E, E, F, E, T, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3944 trivial)

theorem z_4002 : le (tf [F, E, E, F, E, F, T, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, E, T, E, E, T, T, F] [([F, E, E, F, E, F, E, T, T, E, E, T, T, F], [F, E, F, E, E, F, E, T, T, E, E, T, T, F]), ([F, E, E, F, E, F, T, E, E, T, E, T, T, F], [F, E, F, E, E, F, T, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4001 (And.intro z_3946 trivial))

theorem z_4003 : le (tf [E, F, E, F, T, F, E, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, E, T, E, E, T, T, F] [([E, F, E, F, E, F, T, E, T, E, E, T, T, F], [F, E, E, F, E, F, T, E, T, E, E, T, T, F]), ([E, F, E, F, T, F, E, E, E, T, E, T, T, F], [F, E, E, F, T, F, E, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4002 (And.intro z_3948 trivial))

theorem z_4004 : le (tf [E, F, E, F, T, E, F, E, T, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, F, E, T, E, T, E, T, F] [([E, F, E, F, E, T, F, E, T, E, T, E, T, F], [E, F, E, F, E, T, F, E, T, E, T, F, T, E]), ([E, F, E, F, T, E, F, E, E, T, T, E, T, F], [F, E, E, F, T, E, F, E, E, T, T, E, T, F]), ([E, F, E, F, T, E, F, E, T, E, E, T, T, F], [E, F, E, F, T, F, E, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4000 (And.intro z_3949 (And.intro z_4003 trivial)))

theorem z_4005 : le (tf [E, F, T, F, E, E, F, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, E, T, E, E, T, T, F] [([E, F, E, F, T, E, F, E, T, E, E, T, T, F], [E, F, E, F, T, F, E, E, T, E, E, T, T, F]), ([E, F, T, F, E, E, F, E, E, T, E, T, T, F], [F, E, T, F, E, E, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4003 (And.intro z_3951 trivial))

theorem z_4006 : le (tf [E, F, T, F, E, E, E, F, T, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, F, T, E, T, E, T, F] [([E, F, E, F, T, E, E, F, T, E, T, E, T, F], [E, F, E, F, T, E, F, E, T, E, T, E, T, F]), ([E, F, T, F, E, E, E, F, E, T, T, E, T, F], [F, E, T, F, E, E, E, F, E, T, T, E, T, F]), ([E, F, T, F, E, E, E, F, T, E, E, T, T, F], [E, F, T, F, E, E, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4004 (And.intro z_3952 (And.intro z_4005 trivial)))

theorem z_4007 : le (tf [F, E, F, E, T, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, F, E, E, T, T, T, F] [([F, E, F, E, E, T, E, F, E, E, T, T, T, F], [F, F, E, E, E, T, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3988 trivial)

theorem z_4008 : le (tf [F, E, T, F, E, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, E, E, T, T, T, F] [([F, E, E, F, T, E, E, F, E, E, T, T, T, F], [F, E, F, E, T, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4007 trivial)

theorem z_4009 : le (tf [F, E, T, F, E, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, F, T, E, T, T, F] [([F, E, E, F, T, E, E, E, F, T, E, T, T, F], [F, E, F, E, T, E, E, E, F, T, E, T, T, F]), ([F, E, T, F, E, E, E, E, F, E, T, T, T, F], [F, E, T, F, E, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3992 (And.intro z_4008 trivial))

theorem z_4010 : le (tf [E, F, T, F, E, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, F, E, E, T, T, F] [([E, F, E, F, T, E, E, T, F, E, E, T, T, F], [F, E, E, F, T, E, E, T, F, E, E, T, T, F]), ([E, F, T, F, E, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3993 (And.intro z_4009 trivial))

theorem z_4011 : le (tf [E, F, T, F, E, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, E, F, T, E, T, F] [([E, F, E, F, T, E, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, E, T, E, F, T, E, T, F]), ([E, F, T, F, E, E, E, E, T, F, T, E, T, F], [E, F, T, F, E, E, E, F, T, E, T, E, T, F]), ([E, F, T, F, E, E, E, T, E, F, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3994 (And.intro z_4006 (And.intro z_4010 trivial)))

theorem z_4012 : le (tf [T, F, F, E, E, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4013 : le (tf [T, F, F, E, E, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, F, E, T, T, F] [([T, F, F, E, E, E, E, E, E, F, T, T, T, F], [T, F, F, E, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4012 trivial)

theorem z_4014 : le (tf [T, F, E, F, E, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, F, T, E, T, F] [([E, F, T, F, E, E, E, E, T, F, T, E, T, F], [E, F, T, F, E, E, E, F, T, E, T, E, T, F]), ([T, F, E, F, E, E, E, E, T, F, E, T, T, F], [T, F, F, E, E, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4006 (And.intro z_4013 trivial))

theorem z_4015 : le (tf [T, F, E, F, E, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, F, E, T, T, F] [([E, F, T, F, E, E, E, T, E, F, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F]), ([T, F, E, F, E, E, E, E, T, F, E, T, T, F], [T, F, F, E, E, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4010 (And.intro z_4013 trivial))

theorem z_4016 : le (tf [T, F, E, E, F, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, F, T, E, T, F] [([E, F, T, E, F, E, E, T, E, F, T, E, T, F], [E, F, T, F, E, E, E, T, E, F, T, E, T, F]), ([T, F, E, E, F, E, E, E, T, F, T, E, T, F], [T, F, E, F, E, E, E, E, T, F, T, E, T, F]), ([T, F, E, E, F, E, E, T, E, F, E, T, T, F], [T, F, E, F, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4011 (And.intro z_4014 (And.intro z_4015 trivial)))

theorem z_4017 : le (tf [T, F, E, E, E, F, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, E, E, T, F] [([E, F, T, E, E, F, E, T, T, F, E, E, T, F], [F, E, T, E, E, F, E, T, T, F, E, E, T, F]), ([T, F, E, E, E, F, E, T, E, F, T, E, T, F], [T, F, E, E, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3982 (And.intro z_4016 trivial))

theorem z_4018 : le (tf [T, F, F, E, E, E, E, E, F, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4019 : le (tf [T, F, F, E, E, E, E, E, T, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, F, E, F, T, T] [([T, F, F, E, E, E, E, E, E, F, T, F, T, T], [T, F, F, E, E, E, E, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4018 trivial)

theorem z_4020 : le (tf [T, F, E, F, E, E, E, E, T, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, F, T, F, E, T] [([E, F, T, F, E, E, E, E, T, F, T, F, E, T], [F, E, T, F, E, E, E, E, T, F, T, F, E, T]), ([T, F, E, F, E, E, E, E, T, F, E, F, T, T], [T, F, F, E, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_653 (And.intro z_4019 trivial))

theorem z_4021 : le (tf [T, F, E, E, F, E, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, T, F, T, E] [([E, F, T, E, F, E, E, E, T, F, T, F, T, E], [F, E, T, E, F, E, E, E, T, F, T, F, T, E]), ([T, F, E, E, F, E, E, E, T, F, T, F, E, T], [T, F, E, F, E, E, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_654 (And.intro z_4020 trivial))

theorem z_4022 : le (tf [T, F, E, F, E, E, E, T, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, F, E, F, T, T] [([E, F, T, F, E, E, E, T, E, F, E, F, T, T], [F, E, T, F, E, E, E, T, E, F, E, F, T, T]), ([T, F, E, F, E, E, E, E, T, F, E, F, T, T], [T, F, F, E, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_655 (And.intro z_4019 trivial))

theorem z_4023 : le (tf [T, F, E, E, F, E, E, T, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, F, T, F, E, T] [([E, F, T, E, F, E, E, T, E, F, T, F, E, T], [F, E, T, E, F, E, E, T, E, F, T, F, E, T]), ([T, F, E, E, F, E, E, E, T, F, T, F, E, T], [T, F, E, F, E, E, E, E, T, F, T, F, E, T]), ([T, F, E, E, F, E, E, T, E, F, E, F, T, T], [T, F, E, F, E, E, E, T, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_656 (And.intro z_4020 (And.intro z_4022 trivial)))

theorem z_4024 : le (tf [T, F, E, E, E, F, E, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, F, T, F, T, E] [([E, F, T, E, E, F, E, T, E, F, T, F, T, E], [F, E, T, E, E, F, E, T, E, F, T, F, T, E]), ([T, F, E, E, E, F, E, E, T, F, T, F, T, E], [T, F, E, E, F, E, E, E, T, F, T, F, T, E]), ([T, F, E, E, E, F, E, T, E, F, T, F, E, T], [T, F, E, E, F, E, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_657 (And.intro z_4021 (And.intro z_4023 trivial)))

theorem z_4025 : le (tf [T, F, F, E, E, E, F, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, E, F, T, T] [([T, F, F, E, E, E, F, E, E, T, E, F, T, T], [T, F, F, E, E, F, E, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3905 trivial)

theorem z_4026 : le (tf [T, F, F, E, E, E, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, T, E, T, F, E, T] [([T, F, F, E, E, E, E, F, E, T, T, F, E, T], [T, F, F, E, E, E, F, E, E, T, T, F, E, T]), ([T, F, F, E, E, E, E, F, T, E, E, F, T, T], [T, F, F, E, E, E, F, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3906 (And.intro z_4025 trivial))

theorem z_4027 : le (tf [T, F, F, E, E, E, F, E, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4028 : le (tf [T, F, F, E, E, E, E, F, E, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, T, E, F, T, T] [([T, F, F, E, E, E, E, F, E, E, T, F, T, T], [T, F, F, E, E, E, F, E, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4027 trivial)

theorem z_4029 : le (tf [T, F, F, E, E, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, E, E, F, T, T] [([T, F, F, E, E, E, E, E, F, T, E, F, T, T], [T, F, F, E, E, E, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4028 trivial)

theorem z_4030 : le (tf [T, F, F, E, E, E, E, T, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, F, T, F, E, T] [([T, F, F, E, E, E, E, E, T, F, T, F, E, T], [T, F, F, E, E, E, E, F, T, E, T, F, E, T]), ([T, F, F, E, E, E, E, T, E, F, E, F, T, T], [T, F, F, E, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4026 (And.intro z_4029 trivial))

theorem z_4031 : le (tf [T, F, F, E, E, E, T, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, E, F, E, F, T, T] [([T, F, F, E, E, E, E, T, E, F, E, F, T, T], [T, F, F, E, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4029 trivial)

theorem z_4032 : le (tf [T, F, E, F, E, E, T, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, F, T, F, E, T] [([E, F, T, F, E, E, T, E, E, F, T, F, E, T], [F, E, T, F, E, E, T, E, E, F, T, F, E, T]), ([T, F, E, F, E, E, E, T, E, F, T, F, E, T], [T, F, F, E, E, E, E, T, E, F, T, F, E, T]), ([T, F, E, F, E, E, T, E, E, F, E, F, T, T], [T, F, F, E, E, E, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_738 (And.intro z_4030 (And.intro z_4031 trivial)))

theorem z_4033 : le (tf [T, F, E, F, E, T, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, E, F, E, F, T, T] [([E, F, T, F, E, T, E, E, E, F, E, F, T, T], [F, E, T, F, E, T, E, E, E, F, E, F, T, T]), ([T, F, E, F, E, E, T, E, E, F, E, F, T, T], [T, F, F, E, E, E, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_741 (And.intro z_4031 trivial))

theorem z_4034 : le (tf [T, F, E, E, F, T, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, F, T, F, E, T] [([E, F, T, E, F, T, E, E, E, F, T, F, E, T], [F, E, T, E, F, T, E, E, E, F, T, F, E, T]), ([T, F, E, E, F, E, T, E, E, F, T, F, E, T], [T, F, E, F, E, E, T, E, E, F, T, F, E, T]), ([T, F, E, E, F, T, E, E, E, F, E, F, T, T], [T, F, E, F, E, T, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_742 (And.intro z_4032 (And.intro z_4033 trivial)))

theorem z_4035 : le (tf [T, F, E, E, E, T, F, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, F, T, F, T, E] [([E, F, T, E, E, T, F, E, E, F, T, F, T, E], [E, F, T, E, F, T, E, E, E, F, T, F, T, E]), ([T, F, E, E, E, E, F, T, E, F, T, F, T, E], [T, F, E, E, E, F, E, T, E, F, T, F, T, E]), ([T, F, E, E, E, T, F, E, E, F, T, F, E, T], [T, F, E, E, F, T, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_743 (And.intro z_4024 (And.intro z_4034 trivial)))

theorem z_4036 : le (tf [T, F, E, E, E, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, F, E, E, T, F] [([E, F, T, E, E, T, F, E, T, F, E, E, T, F], [E, F, T, E, E, T, F, E, T, F, E, F, T, E]), ([T, F, E, E, E, E, F, T, T, F, E, E, T, F], [T, F, E, E, E, F, E, T, T, F, E, E, T, F]), ([T, F, E, E, E, T, F, E, E, F, T, E, T, F], [T, F, E, E, E, T, F, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_745 (And.intro z_4017 (And.intro z_4035 trivial)))

theorem z_4037 : le (tf [T, F, E, E, E, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, F, E, E, T, F] [([E, F, T, E, E, T, T, F, E, F, E, E, T, F], [E, F, T, E, E, T, T, F, E, F, E, F, T, E]), ([T, F, E, E, E, T, E, F, T, F, E, E, T, F], [T, F, E, E, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_752 (And.intro z_4036 trivial))

theorem z_4038 : le (tf [T, F, E, E, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, E, F, T, E, F] [([E, F, T, E, E, T, T, F, E, E, F, T, E, F], [E, F, T, E, E, T, T, F, E, E, F, T, F, E]), ([T, F, E, E, E, T, E, F, T, E, F, T, E, F], [T, F, E, E, E, T, F, E, T, E, F, T, E, F]), ([T, F, E, E, E, T, T, F, E, E, F, E, T, F], [T, F, E, E, E, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1093 (And.intro z_3980 (And.intro z_4037 trivial)))

theorem z_4039 : le (tf [T, E, F, E, E, T, T, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, T, F, E, E, F] [([E, T, F, E, E, T, T, F, E, T, F, E, E, F], [E, T, F, E, E, T, T, F, E, T, F, E, F, E]), ([T, E, F, E, E, T, E, F, T, T, F, E, E, F], [T, F, E, E, E, T, E, F, T, T, F, E, E, F]), ([T, E, F, E, E, T, T, F, E, E, F, T, E, F], [T, F, E, E, E, T, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1265 (And.intro z_3981 (And.intro z_4038 trivial)))

theorem z_4040 : le (tf [F, E, E, F, E, T, T, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, T, E, E, T, F] [([F, E, E, F, E, T, E, T, F, T, E, E, T, F], [F, E, E, F, E, T, E, T, F, T, E, F, T, E]), ([F, E, E, F, E, T, T, E, F, E, T, E, T, F], [F, E, E, F, E, T, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2096 (And.intro z_603 trivial))

theorem z_4041 : le (tf [F, E, F, E, E, T, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, E, E, F, E, T, T, F] [([F, E, F, E, E, T, E, T, E, F, E, T, T, F], [F, E, F, E, E, T, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3990 trivial)

theorem z_4042 : le (tf [F, E, E, F, T, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, E, F, E, T, T, F] [([F, E, E, F, E, T, T, E, E, F, E, T, T, F], [F, E, F, E, E, T, T, E, E, F, E, T, T, F]), ([F, E, E, F, T, E, E, T, E, F, E, T, T, F], [F, E, E, F, T, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4041 (And.intro z_3993 trivial))

theorem z_4043 : le (tf [F, E, E, F, T, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, E, T, F, E, T, F] [([F, E, E, F, E, T, T, E, E, T, F, E, T, F], [F, E, E, F, E, T, T, E, F, T, E, E, T, F]), ([F, E, E, F, T, E, E, T, E, T, F, E, T, F], [F, E, E, F, T, E, E, T, F, T, E, E, T, F]), ([F, E, E, F, T, E, T, E, E, E, F, T, T, F], [F, E, E, F, T, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4040 (And.intro z_3957 (And.intro z_4042 trivial)))

theorem z_4044 : le (tf [E, F, T, F, E, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, E, F, E, T, T, F] [([E, F, E, F, T, E, T, E, E, F, E, T, T, F], [F, E, E, F, T, E, T, E, E, F, E, T, T, F]), ([E, F, T, F, E, E, E, T, E, F, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4042 (And.intro z_4010 trivial))

theorem z_4045 : le (tf [E, F, T, F, E, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, E, T, F, E, T, F] [([E, F, E, F, T, E, T, E, E, T, F, E, T, F], [F, E, E, F, T, E, T, E, E, T, F, E, T, F]), ([E, F, T, F, E, E, E, T, E, T, F, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, E, T, F]), ([E, F, T, F, E, E, T, E, E, E, F, T, T, F], [E, F, T, F, E, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4043 (And.intro z_3958 (And.intro z_4044 trivial)))

theorem z_4046 : le (tf [E, F, T, E, F, E, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, E, T, F, T, E, F] [([E, F, E, T, F, E, T, E, E, T, F, T, E, F], [E, F, E, T, F, E, T, E, E, T, F, T, F, E]), ([E, F, T, E, F, E, E, T, E, T, F, T, E, F], [E, F, T, E, F, E, E, T, F, T, E, T, E, F]), ([E, F, T, E, F, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1281 (And.intro z_3959 (And.intro z_4045 trivial)))

theorem z_4047 : le (tf [F, E, E, F, E, T, E, F, T, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, F, T, T, E, E, T, F] [([F, E, E, F, E, E, T, F, T, T, E, E, T, F], [F, E, E, F, E, E, T, F, T, T, E, F, T, E]), ([F, E, E, F, E, T, E, F, T, E, T, E, T, F], [F, E, E, F, E, T, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3117 (And.intro z_633 trivial))

theorem z_4048 : le (tf [F, E, E, T, F, E, E, F, T, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, F, T, T, E, E, T, F] [([F, E, E, E, F, T, E, F, T, T, E, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, E, T, F]), ([F, E, E, T, F, E, E, F, T, E, T, E, T, F], [F, E, E, T, F, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4047 (And.intro z_643 trivial))

theorem z_4049 : le (tf [F, E, E, T, E, F, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, F, E, T, E, E, T, F] [([F, E, E, E, T, F, T, F, E, T, E, E, T, F], [F, E, E, F, T, E, T, F, E, T, E, E, T, F]), ([F, E, E, T, E, F, E, F, T, T, E, E, T, F], [F, E, E, T, F, E, E, F, T, T, E, E, T, F]), ([F, E, E, T, E, F, T, F, E, E, T, E, T, F], [F, E, E, T, E, F, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3924 (And.intro z_4048 (And.intro z_2064 trivial)))

theorem z_4050 : le (tf [F, E, E, T, T, F, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, F, T, E, E, T, F] [([F, E, E, T, E, F, T, E, F, T, E, E, T, F], [F, E, E, T, E, F, T, F, E, T, E, E, T, F]), ([F, E, E, T, T, F, E, E, F, E, T, E, T, F], [F, E, E, T, T, F, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4049 (And.intro z_2067 trivial))

theorem z_4051 : le (tf [F, E, E, E, F, T, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, F, E, T, E, E, T, F] [([F, E, E, E, F, T, E, F, T, T, E, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, E, T, F]), ([F, E, E, E, F, T, T, F, E, E, T, E, T, F], [F, E, E, E, F, T, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4047 (And.intro z_701 trivial))

theorem z_4052 : le (tf [E, F, E, T, F, E, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, F, E, T, E, E, T, F] [([E, F, E, E, F, T, T, F, E, T, E, E, T, F], [F, E, E, E, F, T, T, F, E, T, E, E, T, F]), ([E, F, E, T, F, E, E, F, T, T, E, E, T, F], [F, E, E, T, F, E, E, F, T, T, E, E, T, F]), ([E, F, E, T, F, E, T, F, E, E, T, E, T, F], [E, F, E, T, F, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4051 (And.intro z_4048 (And.intro z_704 trivial)))

theorem z_4053 : le (tf [F, E, F, E, T, E, T, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, T, E, F, E, E, F, T, T] [([F, E, F, E, E, T, T, E, F, E, E, F, T, T], [F, F, E, E, E, T, T, E, F, E, E, F, T, T]), ([F, E, F, E, T, E, E, T, F, E, E, F, T, T], [F, F, E, E, T, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_601 (And.intro z_370 trivial))

theorem z_4054 : le (tf [F, E, T, F, E, E, T, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, T, E, F, E, E, F, T, T] [([F, E, E, F, T, E, T, E, F, E, E, F, T, T], [F, E, F, E, T, E, T, E, F, E, E, F, T, T]), ([F, E, T, F, E, E, E, T, F, E, E, F, T, T], [F, F, T, E, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4053 (And.intro z_733 trivial))

theorem z_4055 : le (tf [F, E, T, E, F, E, T, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, F, E, T, F, E, T] [([F, E, E, T, F, E, T, E, F, E, T, F, E, T], [F, E, E, T, F, E, T, F, E, E, T, F, E, T]), ([F, E, T, E, F, E, E, T, F, E, T, F, E, T], [F, E, T, F, E, E, E, T, F, E, T, F, E, T]), ([F, E, T, E, F, E, T, E, F, E, E, F, T, T], [F, E, T, F, E, E, T, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_703 (And.intro z_734 (And.intro z_4054 trivial)))

theorem z_4056 : le (tf [E, F, T, E, F, E, T, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, F, E, T, F, T, E] [([E, F, E, T, F, E, T, E, F, E, T, F, T, E], [E, F, E, T, F, E, T, F, E, E, T, F, T, E]), ([E, F, T, E, F, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, E, T, F, E, T, F, T, E]), ([E, F, T, E, F, E, T, E, F, E, T, F, E, T], [F, E, T, E, F, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_704 (And.intro z_3955 (And.intro z_4055 trivial)))

theorem z_4057 : le (tf [E, F, T, E, F, E, T, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, F, T, E, E, T, F] [([E, F, E, T, F, E, T, E, F, T, E, E, T, F], [E, F, E, T, F, E, T, F, E, T, E, E, T, F]), ([E, F, T, E, F, E, E, T, F, T, E, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, E, T, F]), ([E, F, T, E, F, E, T, E, F, E, T, E, T, F], [E, F, T, E, F, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4052 (And.intro z_3958 (And.intro z_4056 trivial)))

theorem z_4058 : le (tf [F, E, E, T, T, F, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, F, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4059 : le (tf [F, E, E, T, T, F, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, F, E, E, T, E, T, F] [([F, E, E, T, E, F, T, F, E, E, T, E, T, F], [F, E, E, T, E, F, T, F, E, E, T, F, T, E]), ([F, E, E, T, T, F, E, F, E, E, E, T, T, F], [F, E, E, T, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2064 (And.intro z_4058 trivial))

theorem z_4060 : le (tf [F, E, T, E, F, E, E, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, F, E, T, T, F, T, E] [([F, E, E, T, F, E, E, F, E, T, T, F, T, E], [F, E, E, T, F, E, F, E, E, T, T, F, T, E]), ([F, E, T, E, F, E, E, F, E, T, T, F, E, T], [F, E, T, F, E, E, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_640 (And.intro z_729 trivial))

theorem z_4061 : le (tf [F, E, F, E, T, E, E, F, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, F, T, E, E, F, T, T] [([F, E, F, E, E, T, E, F, T, E, E, F, T, T], [F, F, E, E, E, T, E, F, T, E, E, F, T, T]), ([F, E, F, E, T, E, E, F, E, T, E, F, T, T], [F, F, E, E, T, E, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_566 (And.intro z_367 trivial))

theorem z_4062 : le (tf [F, E, T, F, E, E, E, F, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, T, E, E, F, T, T] [([F, E, E, F, T, E, E, F, T, E, E, F, T, T], [F, E, F, E, T, E, E, F, T, E, E, F, T, T]), ([F, E, T, F, E, E, E, F, E, T, E, F, T, T], [F, F, T, E, E, E, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4061 (And.intro z_728 trivial))

theorem z_4063 : le (tf [F, E, T, E, F, E, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, F, T, E, T, F, E, T] [([F, E, E, T, F, E, E, F, T, E, T, F, E, T], [F, E, F, T, E, E, E, F, T, E, T, F, E, T]), ([F, E, T, E, F, E, E, F, E, T, T, F, E, T], [F, E, T, F, E, E, E, F, E, T, T, F, E, T]), ([F, E, T, E, F, E, E, F, T, E, E, F, T, T], [F, E, T, F, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_642 (And.intro z_729 (And.intro z_4062 trivial)))

theorem z_4064 : le (tf [F, E, T, E, E, F, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, F, T, E, T, F, T, E] [([F, E, E, T, E, F, E, F, T, E, T, F, T, E], [F, E, E, T, F, E, E, F, T, E, T, F, T, E]), ([F, E, T, E, E, F, E, F, E, T, T, F, T, E], [F, E, T, E, F, E, E, F, E, T, T, F, T, E]), ([F, E, T, E, E, F, E, F, T, E, T, F, E, T], [F, E, T, E, F, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_643 (And.intro z_4060 (And.intro z_4063 trivial)))

theorem z_4065 : le (tf [F, E, T, E, F, E, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, F, E, E, E, F, T, T] [([F, E, E, T, F, E, T, F, E, E, E, F, T, T], [F, E, F, T, E, E, T, F, E, E, E, F, T, T]), ([F, E, T, E, F, E, E, F, T, E, E, F, T, T], [F, E, T, F, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_702 (And.intro z_4062 trivial))

theorem z_4066 : le (tf [F, E, T, E, E, F, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, F, E, E, T, F, E, T] [([F, E, E, T, E, F, T, F, E, E, T, F, E, T], [F, E, E, T, F, E, T, F, E, E, T, F, E, T]), ([F, E, T, E, E, F, E, F, T, E, T, F, E, T], [F, E, T, E, F, E, E, F, T, E, T, F, E, T]), ([F, E, T, E, E, F, T, F, E, E, E, F, T, T], [F, E, T, E, F, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_703 (And.intro z_4063 (And.intro z_4065 trivial)))

theorem z_4067 : le (tf [E, F, T, E, E, F, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, F, E, E, T, F, T, E] [([E, F, E, T, E, F, T, F, E, E, T, F, T, E], [F, E, E, T, E, F, T, F, E, E, T, F, T, E]), ([E, F, T, E, E, F, E, F, T, E, T, F, T, E], [F, E, T, E, E, F, E, F, T, E, T, F, T, E]), ([E, F, T, E, E, F, T, F, E, E, T, F, E, T], [F, E, T, E, E, F, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2064 (And.intro z_4064 (And.intro z_4066 trivial)))

theorem z_4068 : le (tf [E, F, T, E, T, F, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, F, E, E, E, E, T, T, F] [([E, F, E, T, T, F, F, E, E, E, E, T, T, F], [F, E, E, T, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4058 trivial)

theorem z_4069 : le (tf [E, F, T, E, T, F, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, F, E, E, T, E, T, F] [([E, F, E, T, T, F, E, F, E, E, T, E, T, F], [F, E, E, T, T, F, E, F, E, E, T, E, T, F]), ([E, F, T, E, E, F, T, F, E, E, T, E, T, F], [E, F, T, E, E, F, T, F, E, E, T, F, T, E]), ([E, F, T, E, T, F, E, F, E, E, E, T, T, F], [E, F, T, E, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4059 (And.intro z_4067 (And.intro z_4068 trivial)))

theorem z_4070 : le (tf [E, F, T, E, T, F, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, F, T, E, E, T, F] [([E, F, E, T, T, F, E, E, F, T, E, E, T, F], [F, E, E, T, T, F, E, E, F, T, E, E, T, F]), ([E, F, T, E, E, F, T, E, F, T, E, E, T, F], [E, F, T, E, F, E, T, E, F, T, E, E, T, F]), ([E, F, T, E, T, F, E, E, F, E, T, E, T, F], [E, F, T, E, T, F, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4050 (And.intro z_4057 (And.intro z_4069 trivial)))

theorem z_4071 : le (tf [E, F, T, E, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, E, T, F, T, E, F] [([E, F, E, T, T, F, E, E, E, T, F, T, E, F], [E, F, E, T, T, F, E, E, E, T, F, T, F, E]), ([E, F, T, E, E, F, T, E, E, T, F, T, E, F], [E, F, T, E, F, E, T, E, E, T, F, T, E, F]), ([E, F, T, E, T, F, E, E, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1275 (And.intro z_4046 (And.intro z_4070 trivial)))

theorem z_4072 : le (tf [F, E, F, E, E, T, T, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, E, E, F, E, F, T, T] [([F, E, F, E, E, T, E, T, E, F, E, F, T, T], [F, F, E, E, E, T, E, T, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_568 trivial)

theorem z_4073 : le (tf [F, E, E, F, E, T, T, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, F, T, F, E, T] [([F, E, E, F, E, T, E, T, E, F, T, F, E, T], [F, E, F, E, E, T, E, T, E, F, T, F, E, T]), ([F, E, E, F, E, T, T, E, E, F, E, F, T, T], [F, E, F, E, E, T, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_569 (And.intro z_4072 trivial))

theorem z_4074 : le (tf [F, E, F, T, E, E, T, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, T, E, E, F, E, F, T, T] [([F, E, F, E, T, E, T, E, E, F, E, F, T, T], [F, F, E, E, T, E, T, E, E, F, E, F, T, T]), ([F, E, F, T, E, E, E, T, E, F, E, F, T, T], [F, F, E, T, E, E, E, T, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_604 (And.intro z_644 trivial))

theorem z_4075 : le (tf [F, E, E, T, F, E, T, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, F, T, F, E, T] [([F, E, E, E, F, T, T, E, E, F, T, F, E, T], [F, E, E, F, E, T, T, E, E, F, T, F, E, T]), ([F, E, E, T, F, E, E, T, E, F, T, F, E, T], [F, E, F, T, E, E, E, T, E, F, T, F, E, T]), ([F, E, E, T, F, E, T, E, E, F, E, F, T, T], [F, E, F, T, E, E, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4073 (And.intro z_645 (And.intro z_4074 trivial)))

theorem z_4076 : le (tf [F, E, E, T, E, F, T, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, F, T, F, T, E] [([F, E, E, E, T, F, T, E, E, F, T, F, T, E], [F, E, E, F, T, E, T, E, E, F, T, F, T, E]), ([F, E, E, T, E, F, E, T, E, F, T, F, T, E], [F, E, E, T, F, E, E, T, E, F, T, F, T, E]), ([F, E, E, T, E, F, T, E, E, F, T, F, E, T], [F, E, E, T, F, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_606 (And.intro z_646 (And.intro z_4075 trivial)))

theorem z_4077 : le (tf [F, E, E, T, E, F, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, F, E, E, T, F] [([F, E, E, E, T, F, T, E, T, F, E, E, T, F], [F, E, E, F, T, E, T, E, T, F, E, E, T, F]), ([F, E, E, T, E, F, E, T, T, F, E, E, T, F], [F, E, E, T, E, F, E, T, T, F, E, F, T, E]), ([F, E, E, T, E, F, T, E, E, F, T, E, T, F], [F, E, E, T, E, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3934 (And.intro z_648 (And.intro z_4076 trivial)))

theorem z_4078 : le (tf [F, E, E, T, T, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, T, E, F, E, T, F] [([F, E, E, T, E, F, T, E, T, E, F, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, E, T, F]), ([F, E, E, T, T, F, E, E, E, T, F, E, T, F], [F, E, E, T, T, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4077 (And.intro z_4050 trivial))

theorem z_4079 : le (tf [F, E, E, F, E, T, T, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, F, T, E, T, F] [([F, E, E, F, E, T, E, T, E, F, T, E, T, F], [F, E, E, F, E, T, E, T, E, F, T, F, T, E]), ([F, E, E, F, E, T, T, E, E, F, E, T, T, F], [F, E, F, E, E, T, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_623 (And.intro z_4041 trivial))

theorem z_4080 : le (tf [F, E, E, E, F, T, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, F, E, E, T, F] [([F, E, E, E, F, T, E, T, T, F, E, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, E, T, F]), ([F, E, E, E, F, T, T, E, E, F, T, E, T, F], [F, E, E, F, E, T, T, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3960 (And.intro z_4079 trivial))

theorem z_4081 : le (tf [F, E, F, E, E, T, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, F, T, T, E, T, F] [([F, E, F, E, E, E, T, E, F, T, T, E, T, F], [F, E, F, E, E, E, T, E, F, T, T, F, T, E]), ([F, E, F, E, E, T, E, E, F, T, E, T, T, F], [F, F, E, E, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3474 (And.intro z_3989 trivial))

theorem z_4082 : le (tf [F, E, E, F, E, T, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, E, T, E, T, F] [([F, E, E, F, E, E, T, T, F, E, T, E, T, F], [F, E, E, F, E, E, T, T, F, E, T, F, T, E]), ([F, E, E, F, E, T, E, E, F, T, T, E, T, F], [F, E, F, E, E, T, E, E, F, T, T, E, T, F]), ([F, E, E, F, E, T, E, T, F, E, E, T, T, F], [F, E, F, E, E, T, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3476 (And.intro z_4081 (And.intro z_3990 trivial)))

theorem z_4083 : le (tf [F, E, E, F, E, T, T, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, E, E, T, T, F] [([F, E, E, F, E, T, E, T, F, E, E, T, T, F], [F, E, F, E, E, T, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3990 trivial)

theorem z_4084 : le (tf [F, E, E, E, F, T, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, F, E, T, E, T, F] [([F, E, E, E, F, T, E, T, F, E, T, E, T, F], [F, E, E, F, E, T, E, T, F, E, T, E, T, F]), ([F, E, E, E, F, T, T, E, F, E, E, T, T, F], [F, E, E, F, E, T, T, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4082 (And.intro z_4083 trivial))

theorem z_4085 : le (tf [F, E, E, F, E, T, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, F, T, T, F, T, E] [([F, E, E, F, E, E, T, E, F, T, T, F, T, E], [F, E, F, E, E, E, T, E, F, T, T, F, T, E]), ([F, E, E, F, E, T, E, E, F, T, T, F, E, T], [F, E, F, E, E, T, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3474 (And.intro z_586 trivial))

theorem z_4086 : le (tf [F, E, E, F, E, T, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, E, T, F, E, T] [([F, E, E, F, E, E, T, T, F, E, T, F, E, T], [F, E, F, E, E, E, T, T, F, E, T, F, E, T]), ([F, E, E, F, E, T, E, E, F, T, T, F, E, T], [F, E, F, E, E, T, E, E, F, T, T, F, E, T]), ([F, E, E, F, E, T, E, T, F, E, E, F, T, T], [F, E, F, E, E, T, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3475 (And.intro z_586 (And.intro z_589 trivial)))

theorem z_4087 : le (tf [F, E, E, E, F, T, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, F, E, T, F, T, E] [([F, E, E, E, F, E, T, T, F, E, T, F, T, E], [F, E, E, F, E, E, T, T, F, E, T, F, T, E]), ([F, E, E, E, F, T, E, E, F, T, T, F, T, E], [F, E, E, F, E, T, E, E, F, T, T, F, T, E]), ([F, E, E, E, F, T, E, T, F, E, T, F, E, T], [F, E, E, F, E, T, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3476 (And.intro z_4085 (And.intro z_4086 trivial)))

theorem z_4088 : le (tf [F, F, E, T, E, E, E, E, F, T, E, F, T, T]) zero :=
  le_zero_of_pairs [F, F, E, T, E, E, E, E, F, T, E, F, T, T] [([F, F, E, E, T, E, E, E, F, T, E, F, T, T], [F, F, E, E, T, E, E, F, E, T, E, F, T, T]), ([F, F, E, T, E, E, E, E, F, E, T, F, T, T], [F, F, E, T, E, E, E, F, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_367 (And.intro z_650 trivial))

theorem z_4089 : le (tf [F, E, F, T, E, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, F, T, T, F, E, T] [([F, E, F, E, T, E, E, E, F, T, T, F, E, T], [F, F, E, E, T, E, E, E, F, T, T, F, E, T]), ([F, E, F, T, E, E, E, E, F, T, E, F, T, T], [F, F, E, T, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_368 (And.intro z_4088 trivial))

theorem z_4090 : le (tf [F, E, E, T, F, E, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, F, T, T, F, T, E] [([F, E, E, E, F, T, E, E, F, T, T, F, T, E], [F, E, E, F, E, T, E, E, F, T, T, F, T, E]), ([F, E, E, T, F, E, E, E, F, T, T, F, E, T], [F, E, F, T, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4085 (And.intro z_4089 trivial))

theorem z_4091 : le (tf [F, E, F, T, E, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, T, F, E, E, F, T, T] [([F, E, F, E, T, E, E, T, F, E, E, F, T, T], [F, F, E, E, T, E, E, T, F, E, E, F, T, T]), ([F, E, F, T, E, E, E, E, F, T, E, F, T, T], [F, F, E, T, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_370 (And.intro z_4088 trivial))

theorem z_4092 : le (tf [F, E, E, T, F, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, E, T, F, E, T] [([F, E, E, E, F, T, E, T, F, E, T, F, E, T], [F, E, E, F, E, T, E, T, F, E, T, F, E, T]), ([F, E, E, T, F, E, E, E, F, T, T, F, E, T], [F, E, F, T, E, E, E, E, F, T, T, F, E, T]), ([F, E, E, T, F, E, E, T, F, E, E, F, T, T], [F, E, F, T, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4086 (And.intro z_4089 (And.intro z_4091 trivial)))

theorem z_4093 : le (tf [E, F, E, T, F, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, F, E, T, F, T, E] [([E, F, E, E, F, T, E, T, F, E, T, F, T, E], [F, E, E, E, F, T, E, T, F, E, T, F, T, E]), ([E, F, E, T, F, E, E, E, F, T, T, F, T, E], [F, E, E, T, F, E, E, E, F, T, T, F, T, E]), ([E, F, E, T, F, E, E, T, F, E, T, F, E, T], [F, E, E, T, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4087 (And.intro z_4090 (And.intro z_4092 trivial)))

theorem z_4094 : le (tf [F, E, F, E, E, T, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, F, E, T, E, T, T, F] [([F, E, F, E, E, E, T, F, E, T, E, T, T, F], [F, F, E, E, E, E, T, F, E, T, E, T, T, F]), ([F, E, F, E, E, T, E, F, E, E, T, T, T, F], [F, F, E, E, E, T, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3986 (And.intro z_3988 trivial))

theorem z_4095 : le (tf [F, E, E, F, E, T, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, F, T, E, E, T, T, F] [([F, E, E, F, E, E, T, F, T, E, E, T, T, F], [F, E, E, F, E, F, T, E, T, E, E, T, T, F]), ([F, E, E, F, E, T, E, F, E, T, E, T, T, F], [F, E, F, E, E, T, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4002 (And.intro z_4094 trivial))

theorem z_4096 : le (tf [F, E, E, E, F, T, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, F, E, E, E, T, T, F] [([F, E, E, E, F, T, E, F, T, E, E, T, T, F], [F, E, E, F, E, T, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4095 trivial)

theorem z_4097 : le (tf [F, F, E, E, E, E, F, T, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, T, E, E, T, T, T, F] [([F, F, E, E, E, E, F, E, T, E, T, T, T, F], [F, F, E, E, E, F, E, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3984 trivial)

theorem z_4098 : le (tf [F, E, F, E, E, E, F, T, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, E, T, E, T, T, F] [([F, E, F, E, E, E, F, E, T, T, E, T, T, F], [F, F, E, E, E, E, F, E, T, T, E, T, T, F]), ([F, E, F, E, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3985 (And.intro z_4097 trivial))

theorem z_4099 : le (tf [F, E, F, E, E, T, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, E, E, E, T, T, T, F] [([F, E, F, E, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4097 trivial)

theorem z_4100 : le (tf [F, E, E, F, E, T, F, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, E, T, E, T, T, F] [([F, E, E, F, E, E, F, T, E, T, E, T, T, F], [F, E, F, E, E, E, F, T, E, T, E, T, T, F]), ([F, E, E, F, E, T, F, E, E, E, T, T, T, F], [F, E, F, E, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4098 (And.intro z_4099 trivial))

theorem z_4101 : le (tf [F, E, F, T, E, E, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, F, E, E, E, T, T, T, F] [([F, E, F, E, T, E, F, E, E, E, T, T, T, F], [F, E, F, E, T, F, E, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3947 trivial)

theorem z_4102 : le (tf [F, E, E, T, F, E, F, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, F, E, E, T, E, T, T, F] [([F, E, E, E, F, T, F, E, E, T, E, T, T, F], [F, E, E, F, E, T, F, E, E, T, E, T, T, F]), ([F, E, E, T, F, E, F, E, E, E, T, T, T, F], [F, E, F, T, E, E, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4100 (And.intro z_4101 trivial))

theorem z_4103 : le (tf [F, E, E, T, F, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, F, T, E, E, T, T, F] [([F, E, E, E, F, T, E, F, T, E, E, T, T, F], [F, E, E, F, E, T, E, F, T, E, E, T, T, F]), ([F, E, E, T, F, E, E, F, E, T, E, T, T, F], [F, E, E, T, F, E, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4095 (And.intro z_4102 trivial))

theorem z_4104 : le (tf [E, F, E, T, F, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, F, E, E, E, T, T, F] [([E, F, E, E, F, T, T, F, E, E, E, T, T, F], [F, E, E, E, F, T, T, F, E, E, E, T, T, F]), ([E, F, E, T, F, E, E, F, T, E, E, T, T, F], [F, E, E, T, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4096 (And.intro z_4103 trivial))

theorem z_4105 : le (tf [E, F, E, T, F, E, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, F, E, T, E, T, F] [([E, F, E, E, F, T, T, E, F, E, T, E, T, F], [F, E, E, E, F, T, T, E, F, E, T, E, T, F]), ([E, F, E, T, F, E, E, T, F, E, T, E, T, F], [E, F, E, T, F, E, E, T, F, E, T, F, T, E]), ([E, F, E, T, F, E, T, E, F, E, E, T, T, F], [E, F, E, T, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4084 (And.intro z_4093 (And.intro z_4104 trivial)))

theorem z_4106 : le (tf [E, F, E, T, F, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, F, E, E, T, F] [([E, F, E, E, F, T, T, E, T, F, E, E, T, F], [F, E, E, E, F, T, T, E, T, F, E, E, T, F]), ([E, F, E, T, F, E, E, T, T, F, E, E, T, F], [E, F, E, T, F, E, E, T, T, F, E, F, T, E]), ([E, F, E, T, F, E, T, E, E, F, T, E, T, F], [E, F, E, T, F, E, T, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4080 (And.intro z_2475 (And.intro z_4105 trivial)))

theorem z_4107 : le (tf [E, F, T, E, F, E, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, T, E, F, E, T, F] [([E, F, E, T, F, E, T, E, T, E, F, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, E, T, F]), ([E, F, T, E, F, E, E, T, T, E, F, E, T, F], [E, F, T, F, E, E, E, T, T, E, F, E, T, F]), ([E, F, T, E, F, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4106 (And.intro z_3962 (And.intro z_4045 trivial)))

theorem z_4108 : le (tf [E, F, T, E, T, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, T, E, F, E, T, F] [([E, F, E, T, T, F, E, E, T, E, F, E, T, F], [F, E, E, T, T, F, E, E, T, E, F, E, T, F]), ([E, F, T, E, E, F, T, E, T, E, F, E, T, F], [E, F, T, E, F, E, T, E, T, E, F, E, T, F]), ([E, F, T, E, T, F, E, E, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4078 (And.intro z_4107 (And.intro z_4070 trivial)))

theorem z_4109 : le (tf [E, F, T, E, T, E, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, T, E, F, T, E, F] [([E, F, E, T, T, E, F, E, T, E, F, T, E, F], [E, F, E, T, T, E, F, E, T, E, F, T, F, E]), ([E, F, T, E, E, T, F, E, T, E, F, T, E, F], [E, F, T, E, E, T, F, E, T, E, F, T, F, E]), ([E, F, T, E, T, E, F, E, E, T, F, T, E, F], [E, F, T, E, T, F, E, E, E, T, F, T, E, F]), ([E, F, T, E, T, E, F, E, T, E, F, E, T, F], [E, F, T, E, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1277 (And.intro z_1088 (And.intro z_4071 (And.intro z_4108 trivial))))

theorem z_4110 : le (tf [T, F, E, F, E, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, E, F, T, T, F] [([E, F, T, F, E, E, T, E, E, E, F, T, T, F], [E, F, T, F, E, E, T, E, E, F, E, T, T, F]), ([T, F, E, F, E, E, E, T, E, E, F, T, T, F], [T, F, E, F, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4044 (And.intro z_4015 trivial))

theorem z_4111 : le (tf [T, F, E, E, F, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, T, F, E, T, F] [([E, F, T, E, F, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, E, T, F, E, T, F]), ([T, F, E, E, F, E, E, T, E, T, F, E, T, F], [T, F, E, E, F, E, E, T, F, T, E, E, T, F]), ([T, F, E, E, F, E, T, E, E, E, F, T, T, F], [T, F, E, F, E, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4045 (And.intro z_3968 (And.intro z_4110 trivial)))

theorem z_4112 : le (tf [E, F, E, T, T, F, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, E, E, E, T, T, F] [([E, F, E, T, E, F, T, F, E, E, E, T, T, F], [E, F, E, T, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 trivial)

theorem z_4113 : le (tf [E, F, T, E, F, E, T, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, F, E, E, T, T, F] [([E, F, E, T, F, E, T, E, F, E, E, T, T, F], [E, F, E, T, F, E, T, F, E, E, E, T, T, F]), ([E, F, T, E, F, E, E, T, F, E, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 (And.intro z_4010 trivial))

theorem z_4114 : le (tf [E, F, T, E, T, F, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, F, E, E, T, T, F] [([E, F, E, T, T, F, E, E, F, E, E, T, T, F], [E, F, E, T, T, F, E, F, E, E, E, T, T, F]), ([E, F, T, E, E, F, T, E, F, E, E, T, T, F], [E, F, T, E, F, E, T, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4112 (And.intro z_4113 trivial))

theorem z_4115 : le (tf [T, F, E, E, F, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, E, T, T, F] [([E, F, T, E, F, E, T, E, E, F, E, T, T, F], [E, F, T, F, E, E, T, E, E, F, E, T, T, F]), ([T, F, E, E, F, E, E, T, E, F, E, T, T, F], [T, F, E, F, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4044 (And.intro z_4015 trivial))

theorem z_4116 : le (tf [T, F, E, E, T, F, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, E, T, T, F] [([E, F, T, E, T, F, E, E, E, F, E, T, T, F], [E, F, T, E, T, F, E, E, F, E, E, T, T, F]), ([T, F, E, E, E, F, T, E, E, F, E, T, T, F], [T, F, E, E, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4114 (And.intro z_4115 trivial))

theorem z_4117 : le (tf [T, F, E, E, T, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, T, F, E, T, F] [([E, F, T, E, T, F, E, E, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, F, T, E, E, T, F]), ([T, F, E, E, E, F, T, E, E, T, F, E, T, F], [T, F, E, E, F, E, T, E, E, T, F, E, T, F]), ([T, F, E, E, T, F, E, E, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4070 (And.intro z_4111 (And.intro z_4116 trivial)))

theorem z_4118 : le (tf [T, F, E, E, T, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, T, F, T, E, F] [([E, F, T, E, T, E, F, E, E, T, F, T, E, F], [E, F, T, E, T, F, E, E, E, T, F, T, E, F]), ([T, F, E, E, E, T, F, E, E, T, F, T, E, F], [T, F, E, E, F, T, E, E, E, T, F, T, E, F]), ([T, F, E, E, T, E, F, E, E, T, F, E, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4071 (And.intro z_3976 (And.intro z_4117 trivial)))

theorem z_4119 : le (tf [T, F, E, E, T, E, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, E, F, E, T, F] [([E, F, T, E, T, E, F, E, T, E, F, E, T, F], [E, F, T, E, T, F, E, E, T, E, F, E, T, F]), ([T, F, E, E, E, T, F, E, T, E, F, E, T, F], [T, F, E, E, F, T, E, E, T, E, F, E, T, F]), ([T, F, E, E, T, E, F, E, E, T, F, E, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4108 (And.intro z_3979 (And.intro z_4117 trivial)))

theorem z_4120 : le (tf [T, F, E, E, T, E, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, T, E, F, T, E, F] [([E, F, T, E, T, E, E, F, T, E, F, T, E, F], [E, F, T, E, T, E, F, E, T, E, F, T, E, F]), ([T, F, E, E, E, T, E, F, T, E, F, T, E, F], [T, F, E, E, E, T, F, E, T, E, F, T, E, F]), ([T, F, E, E, T, E, E, F, E, T, F, T, E, F], [T, F, E, E, T, E, F, E, E, T, F, T, E, F]), ([T, F, E, E, T, E, E, F, T, E, F, E, T, F], [T, F, E, E, T, E, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4109 (And.intro z_3980 (And.intro z_4118 (And.intro z_4119 trivial))))

theorem z_4121 : le (tf [T, E, F, E, T, E, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, F, T, T, F, E, E, F] [([E, T, F, E, T, E, E, F, T, T, F, E, E, F], [E, T, F, E, T, E, E, F, T, T, F, E, F, E]), ([T, E, F, E, E, T, E, F, T, T, F, E, E, F], [T, F, E, E, E, T, E, F, T, T, F, E, E, F]), ([T, E, F, E, T, E, E, F, T, E, F, T, E, F], [T, F, E, E, T, E, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1306 (And.intro z_3981 (And.intro z_4120 trivial)))

theorem z_4122 : le (tf [F, E, F, E, E, T, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, F, E, T, E, E, T, F] [([F, E, F, E, E, T, E, F, T, T, E, E, T, F], [F, E, F, E, E, T, E, F, T, T, E, F, T, E]), ([F, E, F, E, E, T, T, F, E, E, T, E, T, F], [F, E, F, E, E, T, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_664 (And.intro z_665 trivial))

theorem z_4123 : le (tf [F, E, F, E, E, T, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, T, F, E, E, E, T, F] [([F, E, F, E, E, T, T, E, F, T, E, E, T, F], [F, E, F, E, E, T, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4122 trivial)

theorem z_4124 : le (tf [F, E, E, F, T, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, T, F, E, E, E, T, F] [([F, E, E, F, E, T, T, T, F, E, E, E, T, F], [F, E, F, E, E, T, T, T, F, E, E, E, T, F]), ([F, E, E, F, T, E, T, E, F, T, E, E, T, F], [F, E, E, F, T, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4123 (And.intro z_3924 trivial))

theorem z_4125 : le (tf [F, E, E, T, E, F, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, F, E, E, E, T, F] [([F, E, E, E, T, F, T, T, F, E, E, E, T, F], [F, E, E, F, T, E, T, T, F, E, E, E, T, F]), ([F, E, E, T, E, F, T, E, F, T, E, E, T, F], [F, E, E, T, E, F, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4124 (And.intro z_4049 trivial))

theorem z_4126 : le (tf [F, E, E, T, T, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, T, E, F, E, E, T, F] [([F, E, E, T, E, F, T, T, E, F, E, E, T, F], [F, E, E, T, E, F, T, T, F, E, E, E, T, F]), ([F, E, E, T, T, F, E, E, T, F, E, E, T, F], [F, E, E, T, T, F, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4125 (And.intro z_2069 trivial))

theorem z_4127 : le (tf [F, E, E, T, T, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, T, E, E, E, F, E, T, F] [([F, E, E, T, T, F, E, T, E, E, F, E, T, F], [F, E, E, T, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4126 trivial)

theorem z_4128 : le (tf [F, E, E, F, T, T, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, T, F, E, F, T, E] [([F, E, E, F, T, E, T, E, T, F, E, F, T, E], [F, E, E, F, T, E, T, F, T, E, E, F, T, E]), ([F, E, E, F, T, T, E, E, E, F, T, F, T, E], [F, E, E, F, T, T, E, E, F, E, T, F, T, E]), ([F, E, E, F, T, T, E, E, T, F, E, F, E, T], [F, E, F, E, T, T, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2060 (And.intro z_3132 (And.intro z_1314 trivial)))

theorem z_4129 : le (tf [F, E, E, F, T, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, E, F, E, E, T, F] [([F, E, E, F, T, E, T, T, E, F, E, E, T, F], [F, E, E, F, T, E, T, T, F, E, E, E, T, F]), ([F, E, E, F, T, T, E, E, T, F, E, E, T, F], [F, E, E, F, T, T, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4124 (And.intro z_4128 trivial))

theorem z_4130 : le (tf [E, F, T, F, E, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, F, E, E, E, T, F] [([E, F, E, F, T, E, T, T, F, E, E, E, T, F], [F, E, E, F, T, E, T, T, F, E, E, E, T, F]), ([E, F, T, F, E, E, T, E, F, T, E, E, T, F], [E, F, T, F, E, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4124 (And.intro z_833 trivial))

theorem z_4131 : le (tf [E, F, T, F, E, E, T, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, E, T, F, E, T, E] [([E, F, E, F, T, E, T, F, E, T, F, E, T, E], [F, E, E, F, T, E, T, F, E, T, F, E, T, E]), ([E, F, T, F, E, E, E, F, T, T, F, E, T, E], [F, E, T, F, E, E, E, F, T, T, F, E, T, E]), ([E, F, T, F, E, E, T, F, E, E, F, T, T, E], [F, E, T, F, E, E, T, F, E, E, F, T, T, E]), ([E, F, T, F, E, E, T, F, E, T, F, E, E, T], [F, E, T, F, E, E, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_433 (And.intro z_1444 (And.intro z_1453 (And.intro z_1339 trivial))))

theorem z_4132 : le (tf [E, F, T, F, E, E, T, F, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, T, E, E, F, T, E] [([E, F, E, F, T, E, T, F, T, E, E, F, T, E], [F, E, E, F, T, E, T, F, T, E, E, F, T, E]), ([E, F, T, F, E, E, T, F, E, T, E, F, T, E], [E, F, T, F, E, E, T, F, E, T, F, E, T, E]), ([E, F, T, F, E, E, T, F, T, E, E, F, E, T], [F, E, T, F, E, E, T, F, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2060 (And.intro z_4131 (And.intro z_1340 trivial)))

theorem z_4133 : le (tf [E, F, T, F, E, T, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, T, F, E, F, T, E] [([E, F, E, F, T, T, E, E, T, F, E, F, T, E], [F, E, E, F, T, T, E, E, T, F, E, F, T, E]), ([E, F, T, F, E, E, T, E, T, F, E, F, T, E], [E, F, T, F, E, E, T, F, T, E, E, F, T, E]), ([E, F, T, F, E, T, E, E, E, F, T, F, T, E], [E, F, T, F, E, T, E, E, F, E, T, F, T, E]), ([E, F, T, F, E, T, E, E, T, F, E, F, E, T], [F, E, T, F, E, T, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4128 (And.intro z_4132 (And.intro z_3133 (And.intro z_1345 trivial))))

theorem z_4134 : le (tf [E, F, T, F, E, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, E, F, E, E, T, F] [([E, F, E, F, T, T, E, T, E, F, E, E, T, F], [F, E, E, F, T, T, E, T, E, F, E, E, T, F]), ([E, F, T, F, E, E, T, T, E, F, E, E, T, F], [E, F, T, F, E, E, T, T, F, E, E, E, T, F]), ([E, F, T, F, E, T, E, E, T, F, E, E, T, F], [E, F, T, F, E, T, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4129 (And.intro z_4130 (And.intro z_4133 trivial)))

theorem z_4135 : le (tf [E, F, T, F, T, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, E, T, F, E, E, T, F] [([E, F, T, F, E, T, E, E, T, F, E, E, T, F], [E, F, T, F, E, T, E, E, T, F, E, F, T, E]), ([E, F, T, F, T, E, E, E, E, F, T, E, T, F], [E, F, T, F, T, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 (And.intro z_3136 trivial))

theorem z_4136 : le (tf [E, F, T, F, T, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, T, E, E, F, E, T, F] [([E, F, T, F, E, T, E, T, E, E, F, E, T, F], [E, F, T, F, E, T, E, T, E, F, E, E, T, F]), ([E, F, T, F, T, E, E, E, T, E, F, E, T, F], [E, F, T, F, T, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4134 (And.intro z_4135 trivial))

theorem z_4137 : le (tf [E, F, T, E, T, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, E, E, F, E, T, F] [([E, F, E, T, T, F, T, E, E, E, F, E, T, F], [F, E, E, T, T, F, T, E, E, E, F, E, T, F]), ([E, F, T, E, T, F, E, T, E, E, F, E, T, F], [E, F, T, F, T, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4127 (And.intro z_4136 trivial))

theorem z_4138 : le (tf [T, F, E, E, T, E, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, F, E, E, F, E, T, F] [([E, F, T, E, T, E, T, F, E, E, F, E, T, F], [E, F, T, E, T, F, T, E, E, E, F, E, T, F]), ([T, F, E, E, E, T, T, F, E, E, F, E, T, F], [T, F, E, E, E, T, T, F, E, F, E, E, T, F]), ([T, F, E, E, T, E, E, F, T, E, F, E, T, F], [T, F, E, E, T, E, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4137 (And.intro z_4037 (And.intro z_4119 trivial)))

theorem z_4139 : le (tf [T, E, F, E, T, E, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, E, F, T, E, F] [([E, T, F, E, T, E, T, F, E, E, F, T, E, F], [E, T, F, E, T, E, T, F, E, E, F, T, F, E]), ([T, E, F, E, E, T, T, F, E, E, F, T, E, F], [T, F, E, E, E, T, T, F, E, E, F, T, E, F]), ([T, E, F, E, T, E, E, F, T, E, F, T, E, F], [T, F, E, E, T, E, E, F, T, E, F, T, E, F]), ([T, E, F, E, T, E, T, F, E, E, F, E, T, F], [T, F, E, E, T, E, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1351 (And.intro z_4038 (And.intro z_4120 (And.intro z_4138 trivial))))

theorem z_4140 : le (tf [T, E, E, F, T, E, T, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, E, T, F, E, E, F] [([E, T, E, F, T, E, T, F, E, T, F, E, E, F], [E, T, E, F, T, E, T, F, E, T, F, E, F, E]), ([T, E, E, F, E, T, T, F, E, T, F, E, E, F], [T, E, F, E, E, T, T, F, E, T, F, E, E, F]), ([T, E, E, F, T, E, E, F, T, T, F, E, E, F], [T, E, F, E, T, E, E, F, T, T, F, E, E, F]), ([T, E, E, F, T, E, T, F, E, E, F, T, E, F], [T, E, F, E, T, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1352 (And.intro z_4039 (And.intro z_4121 (And.intro z_4139 trivial))))

theorem z_4141 : le (tf [T, E, E, E, T, F, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, T, F, T, E, F, E, E, F] [([E, T, E, E, T, F, T, F, T, E, F, E, E, F], [E, T, E, E, T, F, T, F, T, E, F, E, F, E]), ([T, E, E, E, T, F, T, F, E, T, F, E, E, F], [T, E, E, F, T, E, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1353 (And.intro z_4140 trivial))

theorem z_4142 : le (tf [E, F, T, E, E, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, E, T, E, F, T, E, F] [([E, F, E, T, E, F, T, E, T, E, F, T, E, F], [E, F, E, T, E, F, T, E, T, E, F, T, F, E]), ([E, F, T, E, E, F, E, T, T, E, F, T, E, F], [E, F, T, E, F, E, E, T, T, E, F, T, E, F]), ([E, F, T, E, E, F, T, E, E, T, F, T, E, F], [E, F, T, E, F, E, T, E, E, T, F, T, E, F]), ([E, F, T, E, E, F, T, E, T, E, F, E, T, F], [E, F, T, E, F, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1357 (And.intro z_3963 (And.intro z_4046 (And.intro z_4107 trivial))))

theorem z_4143 : le (tf [T, F, E, E, E, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, T, F, T, E, F] [([E, F, T, E, E, F, T, E, E, T, F, T, E, F], [E, F, T, E, F, E, T, E, E, T, F, T, E, F]), ([T, F, E, E, E, F, E, T, E, T, F, T, E, F], [T, F, E, E, E, F, E, T, F, T, E, T, E, F]), ([T, F, E, E, E, F, T, E, E, T, F, E, T, F], [T, F, E, E, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4046 (And.intro z_3969 (And.intro z_4111 trivial)))

theorem z_4144 : le (tf [T, F, E, E, E, F, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, F, E, T, F] [([E, F, T, E, E, F, T, E, T, E, F, E, T, F], [E, F, T, E, F, E, T, E, T, E, F, E, T, F]), ([T, F, E, E, E, F, E, T, T, E, F, E, T, F], [T, F, E, E, F, E, E, T, T, E, F, E, T, F]), ([T, F, E, E, E, F, T, E, E, T, F, E, T, F], [T, F, E, E, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4107 (And.intro z_3970 (And.intro z_4111 trivial)))

theorem z_4145 : le (tf [T, F, E, E, E, E, T, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, E, F, T, E, F] [([E, F, T, E, E, E, T, F, T, E, F, T, E, F], [E, F, T, E, E, F, T, E, T, E, F, T, E, F]), ([T, F, E, E, E, E, T, F, E, T, F, T, E, F], [T, F, E, E, E, F, T, E, E, T, F, T, E, F]), ([T, F, E, E, E, E, T, F, T, E, F, E, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4142 (And.intro z_4143 (And.intro z_4144 trivial)))

theorem z_4146 : le (tf [T, E, F, E, E, E, T, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, T, F, E, E, F] [([E, T, F, E, E, E, T, F, T, T, F, E, E, F], [E, T, F, E, E, E, T, F, T, T, F, E, F, E]), ([T, E, F, E, E, E, T, F, T, E, F, T, E, F], [T, F, E, E, E, E, T, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1365 (And.intro z_4145 trivial))

theorem z_4147 : le (tf [F, E, T, F, E, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, T, F, T, F, T] [([F, E, E, F, T, E, E, E, E, T, F, T, F, T], [F, E, E, F, T, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1140 trivial)

theorem z_4148 : le (tf [F, E, T, E, F, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, E, F, T, F, T] [([F, E, E, T, F, E, E, E, T, E, F, T, F, T], [F, E, F, T, E, E, E, E, T, E, F, T, F, T]), ([F, E, T, E, F, E, E, E, E, T, F, T, F, T], [F, E, T, F, E, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1371 (And.intro z_4147 trivial))

theorem z_4149 : le (tf [F, E, T, E, E, F, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, T, F, E, F, T] [([F, E, E, T, E, F, E, E, T, T, F, E, F, T], [F, E, E, T, F, E, E, E, T, T, F, E, F, T]), ([F, E, T, E, E, F, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1372 (And.intro z_4148 trivial))

theorem z_4150 : le (tf [E, F, T, E, E, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, E, T, T, F, T, F, E] [([E, F, E, T, E, F, E, E, T, T, F, T, F, E], [E, F, E, T, F, E, E, E, T, T, F, T, F, E]), ([E, F, T, E, E, F, E, E, T, T, F, E, F, T], [F, E, T, E, E, F, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1386 (And.intro z_4149 trivial))

theorem z_4151 : le (tf [F, E, E, T, E, F, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, F, E, T, F, T, E] [([F, E, E, E, T, F, E, T, F, E, T, F, T, E], [F, E, E, F, T, E, E, T, F, E, T, F, T, E]), ([F, E, E, T, E, F, E, E, F, T, T, F, T, E], [F, E, E, T, F, E, E, E, F, T, T, F, T, E]), ([F, E, E, T, E, F, E, T, F, E, T, F, E, T], [F, E, E, T, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_372 (And.intro z_4090 (And.intro z_4092 trivial)))

theorem z_4152 : le (tf [F, E, E, T, E, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, F, T, E, E, T, F] [([F, E, E, E, T, F, E, T, F, T, E, E, T, F], [F, E, E, F, T, E, E, T, F, T, E, E, T, F]), ([F, E, E, T, E, F, E, T, F, E, T, E, T, F], [F, E, E, T, E, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3957 (And.intro z_4151 trivial))

theorem z_4153 : le (tf [F, E, T, E, F, E, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, F, T, T, E, T, F] [([F, E, E, T, F, E, E, E, F, T, T, E, T, F], [F, E, E, T, F, E, E, E, F, T, T, F, T, E]), ([F, E, T, E, F, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4090 (And.intro z_4009 trivial))

theorem z_4154 : le (tf [E, F, T, E, F, E, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, T, F, E, T, E, T, F] [([E, F, E, T, F, E, E, T, F, E, T, E, T, F], [E, F, E, T, F, E, E, T, F, E, T, F, T, E]), ([E, F, T, E, F, E, E, E, F, T, T, E, T, F], [F, E, T, E, F, E, E, E, F, T, T, E, T, F]), ([E, F, T, E, F, E, E, T, F, E, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4093 (And.intro z_4153 (And.intro z_4010 trivial)))

theorem z_4155 : le (tf [E, F, T, E, E, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, F, T, E, E, T, F] [([E, F, E, T, E, F, E, T, F, T, E, E, T, F], [F, E, E, T, E, F, E, T, F, T, E, E, T, F]), ([E, F, T, E, E, F, E, T, F, E, T, E, T, F], [E, F, T, E, F, E, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4152 (And.intro z_4154 trivial))

theorem z_4156 : le (tf [E, F, T, E, E, F, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, E, T, F, T, E, F] [([E, F, E, T, E, F, E, T, E, T, F, T, E, F], [E, F, E, T, E, F, E, T, E, T, F, T, F, E]), ([E, F, T, E, E, F, E, E, T, T, F, T, E, F], [E, F, T, E, E, F, E, E, T, T, F, T, F, E]), ([E, F, T, E, E, F, E, T, E, T, F, E, T, F], [E, F, T, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1387 (And.intro z_4150 (And.intro z_4155 trivial)))

theorem z_4157 : le (tf [E, F, E, T, F, T, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, F, T, E, E, T, F] [([E, F, E, T, F, E, T, E, F, T, E, E, T, F], [E, F, E, T, F, E, T, F, E, T, E, E, T, F]), ([E, F, E, T, F, T, E, E, F, E, T, E, T, F], [E, F, E, T, F, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4052 (And.intro z_708 trivial))

theorem z_4158 : le (tf [F, E, E, F, T, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, E, E, F, T, T, F] [([F, E, E, F, T, E, T, E, E, E, F, T, T, F], [F, E, E, F, T, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4042 trivial)

theorem z_4159 : le (tf [E, F, T, F, E, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, E, E, F, T, T, F] [([E, F, E, F, T, T, E, E, E, E, F, T, T, F], [F, E, E, F, T, T, E, E, E, E, F, T, T, F]), ([E, F, T, F, E, E, T, E, E, E, F, T, T, F], [E, F, T, F, E, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4158 (And.intro z_4044 trivial))

theorem z_4160 : le (tf [E, F, T, E, F, T, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, T, E, E, E, T, F, E, T, F] [([E, F, E, T, F, T, E, E, E, T, F, E, T, F], [E, F, E, T, F, T, E, E, F, T, E, E, T, F]), ([E, F, T, E, F, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, E, T, F, E, T, F]), ([E, F, T, E, F, T, E, E, E, E, F, T, T, F], [E, F, T, F, E, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4157 (And.intro z_4045 (And.intro z_4159 trivial)))

theorem z_4161 : le (tf [E, F, T, E, E, T, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, E, E, T, F, T, E, F] [([E, F, E, T, E, T, F, E, E, T, F, T, E, F], [E, F, E, T, E, T, F, E, E, T, F, T, F, E]), ([E, F, T, E, E, E, F, T, E, T, F, T, E, F], [E, F, T, E, E, F, E, T, E, T, F, T, E, F]), ([E, F, T, E, E, T, F, E, E, T, F, E, T, F], [E, F, T, E, F, T, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1388 (And.intro z_4156 (And.intro z_4160 trivial)))

theorem z_4162 : le (tf [T, F, E, F, E, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, E, T, T, F] [([E, F, T, F, E, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, E, E, F, T, E, T, T, F]), ([T, F, E, F, E, E, E, E, F, E, T, T, T, F], [T, F, F, E, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4009 (And.intro z_4012 trivial))

theorem z_4163 : le (tf [T, F, E, E, F, E, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, F, T, T, E, T, F] [([E, F, T, E, F, E, E, E, F, T, T, E, T, F], [F, E, T, E, F, E, E, E, F, T, T, E, T, F]), ([T, F, E, E, F, E, E, E, F, T, E, T, T, F], [T, F, E, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4153 (And.intro z_4162 trivial))

theorem z_4164 : le (tf [T, F, E, E, F, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, E, T, T, F] [([E, F, T, E, F, E, E, T, F, E, E, T, T, F], [E, F, T, F, E, E, E, T, F, E, E, T, T, F]), ([T, F, E, E, F, E, E, E, F, T, E, T, T, F], [T, F, E, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4010 (And.intro z_4162 trivial))

theorem z_4165 : le (tf [T, F, E, E, E, F, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, E, T, E, T, F] [([E, F, T, E, E, F, E, T, F, E, T, E, T, F], [E, F, T, E, F, E, E, T, F, E, T, E, T, F]), ([T, F, E, E, E, F, E, E, F, T, T, E, T, F], [T, F, E, E, F, E, E, E, F, T, T, E, T, F]), ([T, F, E, E, E, F, E, T, F, E, E, T, T, F], [T, F, E, E, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4154 (And.intro z_4163 (And.intro z_4164 trivial)))

theorem z_4166 : le (tf [T, F, E, E, E, E, F, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, E, E, T, F] [([E, F, T, E, E, E, F, T, F, T, E, E, T, F], [E, F, T, E, E, F, E, T, F, T, E, E, T, F]), ([T, F, E, E, E, E, F, T, F, E, T, E, T, F], [T, F, E, E, E, F, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4155 (And.intro z_4165 trivial))

theorem z_4167 : le (tf [T, F, E, E, F, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, E, F, T, T, F] [([E, F, T, E, F, T, E, E, E, E, F, T, T, F], [E, F, T, F, E, T, E, E, E, E, F, T, T, F]), ([T, F, E, E, F, E, T, E, E, E, F, T, T, F], [T, F, E, F, E, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4159 (And.intro z_4110 trivial))

theorem z_4168 : le (tf [T, F, E, E, E, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, T, F, E, T, F] [([E, F, T, E, E, T, F, E, E, T, F, E, T, F], [E, F, T, E, F, T, E, E, E, T, F, E, T, F]), ([T, F, E, E, E, E, F, T, E, T, F, E, T, F], [T, F, E, E, E, E, F, T, F, T, E, E, T, F]), ([T, F, E, E, E, T, F, E, E, E, F, T, T, F], [T, F, E, E, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4160 (And.intro z_4166 (And.intro z_4167 trivial)))

theorem z_4169 : le (tf [T, F, E, E, E, T, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, T, F, T, E, F] [([E, F, T, E, E, T, E, F, E, T, F, T, E, F], [E, F, T, E, E, T, F, E, E, T, F, T, E, F]), ([T, F, E, E, E, E, T, F, E, T, F, T, E, F], [T, F, E, E, E, F, T, E, E, T, F, T, E, F]), ([T, F, E, E, E, T, E, F, E, T, F, E, T, F], [T, F, E, E, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4161 (And.intro z_4143 (And.intro z_4168 trivial)))

theorem z_4170 : le (tf [E, F, E, T, F, T, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, T, E, F, E, T, F] [([E, F, E, T, F, E, T, E, T, E, F, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, E, T, F]), ([E, F, E, T, F, T, E, E, E, T, F, E, T, F], [E, F, E, T, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4106 (And.intro z_4157 trivial))

theorem z_4171 : le (tf [F, E, E, T, E, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, E, F, E, T, F] [([F, E, E, E, T, F, E, T, T, E, F, E, T, F], [F, E, E, F, T, E, E, T, T, E, F, E, T, F]), ([F, E, E, T, E, F, E, T, E, T, F, E, T, F], [F, E, E, T, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3961 (And.intro z_4152 trivial))

theorem z_4172 : le (tf [F, E, T, F, E, E, E, E, F, T, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, F, T, E, F, T, T] [([F, E, E, F, T, E, E, E, F, T, E, F, T, T], [F, E, F, E, T, E, E, E, F, T, E, F, T, T]), ([F, E, T, F, E, E, E, E, F, E, T, F, T, T], [F, F, T, E, E, E, E, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_587 (And.intro z_651 trivial))

theorem z_4173 : le (tf [F, E, T, E, F, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, F, T, T, F, E, T] [([F, E, E, T, F, E, E, E, F, T, T, F, E, T], [F, E, F, T, E, E, E, E, F, T, T, F, E, T]), ([F, E, T, E, F, E, E, E, F, T, E, F, T, T], [F, E, T, F, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4089 (And.intro z_4172 trivial))

theorem z_4174 : le (tf [F, E, T, E, E, F, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, F, T, T, F, T, E] [([F, E, E, T, E, F, E, E, F, T, T, F, T, E], [F, E, E, T, F, E, E, E, F, T, T, F, T, E]), ([F, E, T, E, E, F, E, E, F, T, T, F, E, T], [F, E, T, E, F, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4090 (And.intro z_4173 trivial))

theorem z_4175 : le (tf [F, E, T, E, F, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, F, E, E, F, T, T] [([F, E, E, T, F, E, E, T, F, E, E, F, T, T], [F, E, F, T, E, E, E, T, F, E, E, F, T, T]), ([F, E, T, E, F, E, E, E, F, T, E, F, T, T], [F, E, T, F, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4091 (And.intro z_4172 trivial))

theorem z_4176 : le (tf [F, E, T, E, E, F, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, E, T, F, E, T] [([F, E, E, T, E, F, E, T, F, E, T, F, E, T], [F, E, E, T, F, E, E, T, F, E, T, F, E, T]), ([F, E, T, E, E, F, E, E, F, T, T, F, E, T], [F, E, T, E, F, E, E, E, F, T, T, F, E, T]), ([F, E, T, E, E, F, E, T, F, E, E, F, T, T], [F, E, T, E, F, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4092 (And.intro z_4173 (And.intro z_4175 trivial)))

theorem z_4177 : le (tf [F, E, T, E, E, E, F, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, F, E, T, F, T, E] [([F, E, E, T, E, E, F, T, F, E, T, F, T, E], [F, E, E, T, E, F, E, T, F, E, T, F, T, E]), ([F, E, T, E, E, E, F, E, F, T, T, F, T, E], [F, E, T, E, E, F, E, E, F, T, T, F, T, E]), ([F, E, T, E, E, E, F, T, F, E, T, F, E, T], [F, E, T, E, E, F, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4151 (And.intro z_4174 (And.intro z_4176 trivial)))

theorem z_4178 : le (tf [F, E, T, E, E, E, F, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, F, T, E, E, T, F] [([F, E, E, T, E, E, F, T, F, T, E, E, T, F], [F, E, E, T, E, F, E, T, F, T, E, E, T, F]), ([F, E, T, E, E, E, F, T, F, E, T, E, T, F], [F, E, T, E, E, E, F, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4152 (And.intro z_4177 trivial))

theorem z_4179 : le (tf [F, E, T, E, E, E, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, T, E, F, E, T, F] [([F, E, E, T, E, E, F, T, T, E, F, E, T, F], [F, E, E, T, E, F, E, T, T, E, F, E, T, F]), ([F, E, T, E, E, E, F, T, E, T, F, E, T, F], [F, E, T, E, E, E, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4171 (And.intro z_4178 trivial))

theorem z_4180 : le (tf [E, F, T, E, E, T, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, E, T, E, F, E, T, F] [([E, F, E, T, E, T, F, E, T, E, F, E, T, F], [E, F, E, T, F, T, E, E, T, E, F, E, T, F]), ([E, F, T, E, E, E, F, T, T, E, F, E, T, F], [F, E, T, E, E, E, F, T, T, E, F, E, T, F]), ([E, F, T, E, E, T, F, E, E, T, F, E, T, F], [E, F, T, E, F, T, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4170 (And.intro z_4179 (And.intro z_4160 trivial)))

theorem z_4181 : le (tf [T, F, E, E, E, T, E, F, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, E, F, E, T, F] [([E, F, T, E, E, T, E, F, T, E, F, E, T, F], [E, F, T, E, E, T, F, E, T, E, F, E, T, F]), ([T, F, E, E, E, E, T, F, T, E, F, E, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F]), ([T, F, E, E, E, T, E, F, E, T, F, E, T, F], [T, F, E, E, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4180 (And.intro z_4144 (And.intro z_4168 trivial)))

theorem z_4182 : le (tf [T, E, F, E, E, T, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, E, F, T, E, F] [([E, T, F, E, E, T, E, F, T, E, F, T, E, F], [E, T, F, E, E, T, E, F, T, E, F, T, F, E]), ([T, E, F, E, E, E, T, F, T, E, F, T, E, F], [T, F, E, E, E, E, T, F, T, E, F, T, E, F]), ([T, E, F, E, E, T, E, F, E, T, F, T, E, F], [T, F, E, E, E, T, E, F, E, T, F, T, E, F]), ([T, E, F, E, E, T, E, F, T, E, F, E, T, F], [T, F, E, E, E, T, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1407 (And.intro z_4145 (And.intro z_4169 (And.intro z_4181 trivial))))

theorem z_4183 : le (tf [T, E, E, F, E, T, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, T, F, E, E, F] [([E, T, E, F, E, T, E, F, T, T, F, E, E, F], [E, T, E, F, E, T, E, F, T, T, F, E, F, E]), ([T, E, E, F, E, E, T, F, T, T, F, E, E, F], [T, E, F, E, E, E, T, F, T, T, F, E, E, F]), ([T, E, E, F, E, T, E, F, T, E, F, T, E, F], [T, E, F, E, E, T, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1408 (And.intro z_4146 (And.intro z_4182 trivial)))

theorem z_4184 : le (tf [E, F, T, T, F, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, E, E, F, T, T, F] [([E, F, T, E, F, T, E, E, E, E, F, T, T, F], [E, F, T, F, E, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4159 trivial)

theorem z_4185 : le (tf [E, F, T, T, E, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, E, T, F, E, T, F] [([E, F, T, E, T, F, E, E, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, F, T, E, E, T, F]), ([E, F, T, T, E, F, E, E, E, E, F, T, T, F], [E, F, T, T, F, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4070 (And.intro z_4184 trivial))

theorem z_4186 : le (tf [E, F, T, T, E, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, E, T, F, T, E, F] [([E, F, T, E, T, E, F, E, E, T, F, T, E, F], [E, F, T, E, T, F, E, E, E, T, F, T, E, F]), ([E, F, T, T, E, E, F, E, E, T, F, E, T, F], [E, F, T, T, E, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4071 (And.intro z_4185 trivial))

theorem z_4187 : le (tf [T, F, E, T, E, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, E, F, T, T, F] [([E, F, T, T, E, F, E, E, E, E, F, T, T, F], [E, F, T, T, F, E, E, E, E, E, F, T, T, F]), ([T, F, E, E, T, F, E, E, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4184 (And.intro z_4116 trivial))

theorem z_4188 : le (tf [T, F, E, T, E, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, T, F, E, T, F] [([E, F, T, T, E, E, F, E, E, T, F, E, T, F], [E, F, T, T, E, F, E, E, E, T, F, E, T, F]), ([T, F, E, E, T, E, F, E, E, T, F, E, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F]), ([T, F, E, T, E, E, F, E, E, E, F, T, T, F], [T, F, E, T, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4185 (And.intro z_4117 (And.intro z_4187 trivial)))

theorem z_4189 : le (tf [T, F, E, T, E, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, E, T, F, T, E, F] [([E, F, T, T, E, E, E, F, E, T, F, T, E, F], [E, F, T, T, E, E, F, E, E, T, F, T, E, F]), ([T, F, E, E, T, E, E, F, E, T, F, T, E, F], [T, F, E, E, T, E, F, E, E, T, F, T, E, F]), ([T, F, E, T, E, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4186 (And.intro z_4118 (And.intro z_4188 trivial)))

theorem z_4190 : le (tf [E, F, T, T, E, E, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, T, E, F, E, T, F] [([E, F, T, E, T, E, F, E, T, E, F, E, T, F], [E, F, T, E, T, F, E, E, T, E, F, E, T, F]), ([E, F, T, T, E, E, F, E, E, T, F, E, T, F], [E, F, T, T, E, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4108 (And.intro z_4185 trivial))

theorem z_4191 : le (tf [T, F, E, T, E, E, E, F, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, T, E, F, E, T, F] [([E, F, T, T, E, E, E, F, T, E, F, E, T, F], [E, F, T, T, E, E, F, E, T, E, F, E, T, F]), ([T, F, E, E, T, E, E, F, T, E, F, E, T, F], [T, F, E, E, T, E, F, E, T, E, F, E, T, F]), ([T, F, E, T, E, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4190 (And.intro z_4119 (And.intro z_4188 trivial)))

theorem z_4192 : le (tf [T, E, F, T, E, E, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, F, T, E, F, T, E, F] [([E, T, F, T, E, E, E, F, T, E, F, T, E, F], [E, T, F, T, E, E, E, F, T, E, F, T, F, E]), ([T, E, F, E, T, E, E, F, T, E, F, T, E, F], [T, F, E, E, T, E, E, F, T, E, F, T, E, F]), ([T, E, F, T, E, E, E, F, E, T, F, T, E, F], [T, F, E, T, E, E, E, F, E, T, F, T, E, F]), ([T, E, F, T, E, E, E, F, T, E, F, E, T, F], [T, F, E, T, E, E, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1416 (And.intro z_4120 (And.intro z_4189 (And.intro z_4191 trivial))))

theorem z_4193 : le (tf [T, E, E, T, F, E, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, F, T, T, F, E, E, F] [([E, T, E, T, F, E, E, F, T, T, F, E, E, F], [E, T, E, T, F, E, E, F, T, T, F, E, F, E]), ([T, E, E, E, F, T, E, F, T, T, F, E, E, F], [T, E, E, F, E, T, E, F, T, T, F, E, E, F]), ([T, E, E, T, F, E, E, F, T, E, F, T, E, F], [T, E, F, T, E, E, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1417 (And.intro z_4183 (And.intro z_4192 trivial)))

theorem z_4194 : le (tf [F, E, E, F, E, T, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, T, F, T, E, T, F] [([F, E, E, F, E, E, T, E, T, F, T, E, T, F], [F, E, E, F, E, E, T, E, T, F, T, F, T, E]), ([F, E, E, F, E, T, E, E, T, F, E, T, T, F], [F, E, E, F, E, T, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_612 (And.intro z_4095 trivial))

theorem z_4195 : le (tf [F, E, E, T, F, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, T, F, T, E, T, F] [([F, E, E, E, F, T, E, E, T, F, T, E, T, F], [F, E, E, F, E, T, E, E, T, F, T, E, T, F]), ([F, E, E, T, F, E, E, E, T, F, E, T, T, F], [F, E, E, T, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4194 (And.intro z_4103 trivial))

theorem z_4196 : le (tf [F, E, F, E, E, E, T, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, F, T, E, E, T, T, F] [([F, E, F, E, E, E, T, F, E, T, E, T, T, F], [F, F, E, E, E, E, T, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3986 trivial)

theorem z_4197 : le (tf [F, E, F, E, E, E, T, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, E, F, E, T, T, F] [([F, E, F, E, E, E, T, E, T, F, E, T, T, F], [F, E, F, E, E, E, T, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4196 trivial)

theorem z_4198 : le (tf [F, E, E, F, E, T, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, F, E, T, T, F] [([F, E, E, F, E, E, T, T, E, F, E, T, T, F], [F, E, F, E, E, E, T, T, E, F, E, T, T, F]), ([F, E, E, F, E, T, E, E, T, F, E, T, T, F], [F, E, E, F, E, T, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4197 (And.intro z_4095 trivial))

theorem z_4199 : le (tf [F, E, E, T, F, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, F, E, T, T, F] [([F, E, E, E, F, T, E, T, E, F, E, T, T, F], [F, E, E, F, E, T, E, T, E, F, E, T, T, F]), ([F, E, E, T, F, E, E, E, T, F, E, T, T, F], [F, E, E, T, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4198 (And.intro z_4103 trivial))

theorem z_4200 : le (tf [F, E, E, T, E, F, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, E, F, T, E, T, F] [([F, E, E, E, T, F, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, E, T, E, F, T, E, T, F]), ([F, E, E, T, E, F, E, E, T, F, T, E, T, F], [F, E, E, T, F, E, E, E, T, F, T, E, T, F]), ([F, E, E, T, E, F, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3994 (And.intro z_4195 (And.intro z_4199 trivial)))

theorem z_4201 : le (tf [F, E, E, E, T, T, F, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4202 : le (tf [F, F, E, E, E, E, T, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, E, F, E, T, T, T, F] [([F, F, E, E, E, E, E, T, F, E, T, T, T, F], [F, F, E, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4097 trivial)

theorem z_4203 : le (tf [F, E, F, E, E, E, T, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, F, T, E, T, T, F] [([F, E, F, E, E, E, E, T, F, T, E, T, T, F], [F, E, F, E, E, E, F, T, E, T, E, T, T, F]), ([F, E, F, E, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4098 (And.intro z_4202 trivial))

theorem z_4204 : le (tf [F, E, F, E, E, T, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, F, E, T, T, T, F] [([F, E, F, E, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4202 trivial)

theorem z_4205 : le (tf [F, E, E, F, E, T, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, F, T, E, T, T, F] [([F, E, E, F, E, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, E, T, E, F, T, E, T, T, F]), ([F, E, E, F, E, T, E, E, F, E, T, T, T, F], [F, E, F, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4203 (And.intro z_4204 trivial))

theorem z_4206 : le (tf [F, E, F, T, E, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, F, E, T, T, T, F] [([F, E, F, E, T, E, E, E, F, E, T, T, T, F], [F, F, E, E, T, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3991 trivial)

theorem z_4207 : le (tf [F, E, E, T, F, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, F, T, E, T, T, F] [([F, E, E, E, F, T, E, E, F, T, E, T, T, F], [F, E, E, F, E, T, E, E, F, T, E, T, T, F]), ([F, E, E, T, F, E, E, E, F, E, T, T, T, F], [F, E, F, T, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4205 (And.intro z_4206 trivial))

theorem z_4208 : le (tf [F, E, E, T, E, F, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, F, E, E, T, T, F] [([F, E, E, E, T, F, E, T, F, E, E, T, T, F], [F, E, E, F, T, E, E, T, F, E, E, T, T, F]), ([F, E, E, T, E, F, E, E, F, T, E, T, T, F], [F, E, E, T, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3993 (And.intro z_4207 trivial))

theorem z_4209 : le (tf [F, E, E, T, E, T, F, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, F, E, E, T, T, F] [([F, E, E, E, T, T, F, E, F, E, E, T, T, F], [F, E, E, E, T, T, F, F, E, E, E, T, T, F]), ([F, E, E, T, E, E, F, T, F, E, E, T, T, F], [F, E, E, T, E, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4201 (And.intro z_4208 trivial))

theorem z_4210 : le (tf [F, E, E, T, E, T, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, E, F, T, E, T, F] [([F, E, E, E, T, T, F, E, E, F, T, E, T, F], [F, E, E, E, T, T, F, E, E, F, T, F, T, E]), ([F, E, E, T, E, E, F, T, E, F, T, E, T, F], [F, E, E, T, E, F, E, T, E, F, T, E, T, F]), ([F, E, E, T, E, T, F, E, E, F, E, T, T, F], [F, E, E, T, E, T, F, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_617 (And.intro z_4200 (And.intro z_4209 trivial)))

theorem z_4211 : le (tf [F, E, E, T, E, T, E, F, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, F, E, E, T, F] [([F, E, E, E, T, T, E, F, T, F, E, E, T, F], [F, E, E, E, T, T, E, F, T, F, E, F, T, E]), ([F, E, E, T, E, E, T, F, T, F, E, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, E, T, F]), ([F, E, E, T, E, T, E, F, E, F, T, E, T, F], [F, E, E, T, E, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_618 (And.intro z_4077 (And.intro z_4210 trivial)))

theorem z_4212 : le (tf [E, F, E, T, E, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, F, E, E, T, F] [([E, F, E, E, T, T, T, F, E, F, E, E, T, F], [E, F, E, E, T, T, T, F, E, F, E, F, T, E]), ([E, F, E, T, E, T, E, F, T, F, E, E, T, F], [F, E, E, T, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_621 (And.intro z_4211 trivial))

theorem z_4213 : le (tf [F, E, E, T, E, E, F, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, F, E, E, T, F] [([F, E, E, E, T, E, F, T, T, F, E, E, T, F], [F, E, E, E, T, E, F, T, T, F, E, F, T, E]), ([F, E, E, T, E, E, F, T, E, F, T, E, T, F], [F, E, E, T, E, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_627 (And.intro z_4200 trivial))

theorem z_4214 : le (tf [E, F, E, T, E, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, F, E, E, T, F] [([E, F, E, E, T, T, F, E, T, F, E, E, T, F], [E, F, E, E, T, T, F, E, T, F, E, F, T, E]), ([E, F, E, T, E, E, F, T, T, F, E, E, T, F], [F, E, E, T, E, E, F, T, T, F, E, E, T, F]), ([E, F, E, T, E, T, F, E, E, F, T, E, T, F], [F, E, E, T, E, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_629 (And.intro z_4213 (And.intro z_4210 trivial)))

theorem z_4215 : le (tf [F, F, E, T, E, E, E, E, E, F, T, F, T, T]) zero :=
  le_zero_of_pairs [F, F, E, T, E, E, E, E, E, F, T, F, T, T] [([F, F, E, E, T, E, E, E, E, F, T, F, T, T], [F, F, E, E, T, E, E, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_571 trivial)

theorem z_4216 : le (tf [F, T, F, E, E, E, E, E, E, F, T, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, E, E, F, T, F, T, T] [([F, E, F, T, E, E, E, E, E, F, T, F, T, T], [F, F, E, T, E, E, E, E, E, F, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4215 trivial)

theorem z_4217 : le (tf [F, T, E, F, E, E, E, E, T, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, T, F, E, F, T, T] [([F, E, T, F, E, E, E, E, T, F, E, F, T, T], [F, F, T, E, E, E, E, E, T, F, E, F, T, T]), ([F, T, E, F, E, E, E, E, E, F, T, F, T, T], [F, T, F, E, E, E, E, E, E, F, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_652 (And.intro z_4216 trivial))

theorem z_4218 : le (tf [F, T, E, E, F, E, E, E, T, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, T, F, T, F, E, T] [([F, E, T, E, F, E, E, E, T, F, T, F, E, T], [F, E, T, F, E, E, E, E, T, F, T, F, E, T]), ([F, T, E, E, F, E, E, E, T, F, E, F, T, T], [F, T, E, F, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_653 (And.intro z_4217 trivial))

theorem z_4219 : le (tf [F, T, E, E, E, F, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, T, F, T, F, T, E] [([F, E, T, E, E, F, E, E, T, F, T, F, T, E], [F, E, T, E, F, E, E, E, T, F, T, F, T, E]), ([F, T, E, E, E, F, E, E, T, F, T, F, E, T], [F, T, E, E, F, E, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_654 (And.intro z_4218 trivial))

theorem z_4220 : le (tf [F, T, E, E, F, E, E, T, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, E, F, E, F, T, T] [([F, E, T, E, F, E, E, T, E, F, E, F, T, T], [F, E, T, F, E, E, E, T, E, F, E, F, T, T]), ([F, T, E, E, F, E, E, E, T, F, E, F, T, T], [F, T, E, F, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_655 (And.intro z_4217 trivial))

theorem z_4221 : le (tf [F, T, E, E, E, F, E, T, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, E, F, T, F, E, T] [([F, E, T, E, E, F, E, T, E, F, T, F, E, T], [F, E, T, E, F, E, E, T, E, F, T, F, E, T]), ([F, T, E, E, E, F, E, E, T, F, T, F, E, T], [F, T, E, E, F, E, E, E, T, F, T, F, E, T]), ([F, T, E, E, E, F, E, T, E, F, E, F, T, T], [F, T, E, E, F, E, E, T, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_656 (And.intro z_4218 (And.intro z_4220 trivial)))

theorem z_4222 : le (tf [F, T, E, E, E, E, F, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, E, F, T, F, T, E] [([F, E, T, E, E, E, F, T, E, F, T, F, T, E], [F, E, T, E, E, F, E, T, E, F, T, F, T, E]), ([F, T, E, E, E, E, F, E, T, F, T, F, T, E], [F, T, E, E, E, F, E, E, T, F, T, F, T, E]), ([F, T, E, E, E, E, F, T, E, F, T, F, E, T], [F, T, E, E, E, F, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_657 (And.intro z_4219 (And.intro z_4221 trivial)))

theorem z_4223 : le (tf [F, T, E, E, E, E, F, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, F, E, E, T, F] [([F, E, T, E, E, E, F, T, T, F, E, E, T, F], [F, E, T, E, E, F, E, T, T, F, E, E, T, F]), ([F, T, E, E, E, E, F, T, E, F, T, E, T, F], [F, T, E, E, E, E, F, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3982 (And.intro z_4222 trivial))

theorem z_4224 : le (tf [E, F, E, T, F, T, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, F, E, E, T, T, F] [([E, F, E, T, F, E, T, E, F, E, E, T, T, F], [E, F, E, T, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 trivial)

theorem z_4225 : le (tf [E, F, E, T, F, T, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, E, F, T, E, T, F] [([E, F, E, T, F, E, T, E, E, F, T, E, T, F], [E, F, E, T, F, E, T, E, F, E, T, E, T, F]), ([E, F, E, T, F, T, E, E, E, F, E, T, T, F], [E, F, E, T, F, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4105 (And.intro z_4224 trivial))

theorem z_4226 : le (tf [F, T, F, E, E, E, E, F, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, F, E, E, T, F, T, T] [([F, E, F, T, E, E, E, F, E, E, T, F, T, T], [F, F, E, T, E, E, E, F, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_650 trivial)

theorem z_4227 : le (tf [F, T, F, E, E, E, E, E, F, T, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, E, F, T, E, F, T, T] [([F, E, F, T, E, E, E, E, F, T, E, F, T, T], [F, F, E, T, E, E, E, E, F, T, E, F, T, T]), ([F, T, F, E, E, E, E, E, F, E, T, F, T, T], [F, T, F, E, E, E, E, F, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4088 (And.intro z_4226 trivial))

theorem z_4228 : le (tf [F, T, E, F, E, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, F, T, T, F, E, T] [([F, E, T, F, E, E, E, E, F, T, T, F, E, T], [F, E, T, F, E, E, E, F, E, T, T, F, E, T]), ([F, T, E, F, E, E, E, E, F, T, E, F, T, T], [F, T, F, E, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_729 (And.intro z_4227 trivial))

theorem z_4229 : le (tf [F, T, E, E, F, E, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, F, T, T, F, T, E] [([F, E, T, E, F, E, E, E, F, T, T, F, T, E], [F, E, T, F, E, E, E, E, F, T, T, F, T, E]), ([F, T, E, E, F, E, E, E, F, T, T, F, E, T], [F, T, E, F, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3954 (And.intro z_4228 trivial))

theorem z_4230 : le (tf [F, T, E, F, E, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, T, F, E, E, F, T, T] [([F, E, T, F, E, E, E, T, F, E, E, F, T, T], [F, F, T, E, E, E, E, T, F, E, E, F, T, T]), ([F, T, E, F, E, E, E, E, F, T, E, F, T, T], [F, T, F, E, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_733 (And.intro z_4227 trivial))

theorem z_4231 : le (tf [F, T, E, E, F, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, F, E, T, F, E, T] [([F, E, T, E, F, E, E, T, F, E, T, F, E, T], [F, E, T, F, E, E, E, T, F, E, T, F, E, T]), ([F, T, E, E, F, E, E, E, F, T, T, F, E, T], [F, T, E, F, E, E, E, E, F, T, T, F, E, T]), ([F, T, E, E, F, E, E, T, F, E, E, F, T, T], [F, T, E, F, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_734 (And.intro z_4228 (And.intro z_4230 trivial)))

theorem z_4232 : le (tf [E, T, F, E, F, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, F, E, T, F, T, E] [([E, E, F, T, F, E, E, T, F, E, T, F, T, E], [E, F, E, T, F, E, E, T, F, E, T, F, T, E]), ([E, T, F, E, F, E, E, E, F, T, T, F, T, E], [F, T, E, E, F, E, E, E, F, T, T, F, T, E]), ([E, T, F, E, F, E, E, T, F, E, T, F, E, T], [F, T, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4093 (And.intro z_4229 (And.intro z_4231 trivial)))

theorem z_4233 : le (tf [F, T, F, E, E, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, F, E, E, T, T, T, F] [([F, E, F, T, E, E, E, F, E, E, T, T, T, F], [F, E, F, T, E, E, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4101 trivial)

theorem z_4234 : le (tf [F, T, E, F, E, E, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, F, E, T, E, T, T, F] [([F, E, T, F, E, E, E, F, E, T, E, T, T, F], [F, E, T, F, E, E, F, E, E, T, E, T, T, F]), ([F, T, E, F, E, E, E, F, E, E, T, T, T, F], [F, T, F, E, E, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3951 (And.intro z_4233 trivial))

theorem z_4235 : le (tf [E, T, F, F, E, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, F, T, E, E, T, T, F] [([E, T, F, F, E, E, E, F, E, T, E, T, T, F], [F, T, E, F, E, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4234 trivial)

theorem z_4236 : le (tf [E, T, F, E, F, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, F, E, E, E, T, T, F] [([E, E, F, T, F, E, T, F, E, E, E, T, T, F], [E, F, E, T, F, E, T, F, E, E, E, T, T, F]), ([E, T, F, E, F, E, E, F, T, E, E, T, T, F], [E, T, F, F, E, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 (And.intro z_4235 trivial))

theorem z_4237 : le (tf [E, T, F, E, F, E, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, F, E, T, E, T, F] [([E, E, F, T, F, E, T, E, F, E, T, E, T, F], [E, F, E, T, F, E, T, E, F, E, T, E, T, F]), ([E, T, F, E, F, E, E, T, F, E, T, E, T, F], [E, T, F, E, F, E, E, T, F, E, T, F, T, E]), ([E, T, F, E, F, E, T, E, F, E, E, T, T, F], [E, T, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4105 (And.intro z_4232 (And.intro z_4236 trivial)))

theorem z_4238 : le (tf [E, T, F, E, F, T, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, F, E, E, T, T, F] [([E, E, F, T, F, T, E, E, F, E, E, T, T, F], [E, F, E, T, F, T, E, E, F, E, E, T, T, F]), ([E, T, F, E, F, E, T, E, F, E, E, T, T, F], [E, T, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4224 (And.intro z_4236 trivial))

theorem z_4239 : le (tf [E, T, F, E, F, T, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, E, F, T, E, T, F] [([E, E, F, T, F, T, E, E, E, F, T, E, T, F], [E, F, E, T, F, T, E, E, E, F, T, E, T, F]), ([E, T, F, E, F, E, T, E, E, F, T, E, T, F], [E, T, F, E, F, E, T, E, F, E, T, E, T, F]), ([E, T, F, E, F, T, E, E, E, F, E, T, T, F], [E, T, F, E, F, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4225 (And.intro z_4237 (And.intro z_4238 trivial)))

theorem z_4240 : le (tf [E, T, F, E, E, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, F, E, E, T, F] [([E, E, F, T, E, T, F, E, T, F, E, E, T, F], [E, F, E, T, E, T, F, E, T, F, E, E, T, F]), ([E, T, F, E, E, E, F, T, T, F, E, E, T, F], [F, T, E, E, E, E, F, T, T, F, E, E, T, F]), ([E, T, F, E, E, T, F, E, E, F, T, E, T, F], [E, T, F, E, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4214 (And.intro z_4223 (And.intro z_4239 trivial)))

theorem z_4241 : le (tf [E, T, F, E, E, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, F, E, E, T, F] [([E, E, F, T, E, T, T, F, E, F, E, E, T, F], [E, F, E, T, E, T, T, F, E, F, E, E, T, F]), ([E, T, F, E, E, T, E, F, T, F, E, E, T, F], [E, T, F, E, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4212 (And.intro z_4240 trivial))

theorem z_4242 : le (tf [T, E, F, E, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, F, E, T, F] [([E, T, F, E, E, T, T, F, E, E, F, E, T, F], [E, T, F, E, E, T, T, F, E, F, E, E, T, F]), ([T, E, F, E, E, T, E, F, T, E, F, E, T, F], [T, F, E, E, E, T, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4241 (And.intro z_4181 trivial))

theorem z_4243 : le (tf [T, E, E, F, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, E, F, T, E, F] [([E, T, E, F, E, T, T, F, E, E, F, T, E, F], [E, T, E, F, E, T, T, F, E, E, F, T, F, E]), ([T, E, E, F, E, T, E, F, T, E, F, T, E, F], [T, E, F, E, E, T, E, F, T, E, F, T, E, F]), ([T, E, E, F, E, T, T, F, E, E, F, E, T, F], [T, E, F, E, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1420 (And.intro z_4182 (And.intro z_4242 trivial)))

theorem z_4244 : le (tf [E, F, E, T, T, F, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, F, E, E, T, F] [([E, F, E, T, T, F, E, T, E, F, E, E, T, F], [F, E, E, T, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4126 trivial)

theorem z_4245 : le (tf [E, F, E, T, T, F, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, F, E, E, E, T, F] [([E, F, E, T, E, F, T, T, F, E, E, E, T, F], [F, E, E, T, E, F, T, T, F, E, E, E, T, F]), ([E, F, E, T, T, F, E, E, F, T, E, E, T, F], [F, E, E, T, T, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4125 (And.intro z_4050 trivial))

theorem z_4246 : le (tf [F, E, E, E, F, T, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, F, E, E, E, T, F] [([F, E, E, E, F, T, T, E, F, T, E, E, T, F], [F, E, E, F, E, T, T, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4040 trivial)

theorem z_4247 : le (tf [E, F, E, T, F, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, F, E, E, E, T, F] [([E, F, E, E, F, T, T, T, F, E, E, E, T, F], [F, E, E, E, F, T, T, T, F, E, E, E, T, F]), ([E, F, E, T, F, E, T, E, F, T, E, E, T, F], [E, F, E, T, F, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4246 (And.intro z_4052 trivial))

theorem z_4248 : le (tf [F, T, E, E, F, E, E, F, T, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, F, T, T, E, E, T, F] [([F, E, T, E, F, E, E, F, T, T, E, E, T, F], [F, E, T, E, F, E, E, F, T, T, E, F, T, E]), ([F, T, E, E, F, E, E, F, T, E, T, E, T, F], [F, T, E, E, F, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_850 (And.intro z_2150 trivial))

theorem z_4249 : le (tf [E, T, F, E, F, E, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, F, E, T, E, E, T, F] [([E, E, F, T, F, E, T, F, E, T, E, E, T, F], [E, F, E, T, F, E, T, F, E, T, E, E, T, F]), ([E, T, F, E, F, E, E, F, T, T, E, E, T, F], [F, T, E, E, F, E, E, F, T, T, E, E, T, F]), ([E, T, F, E, F, E, T, F, E, E, T, E, T, F], [E, T, F, E, F, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4052 (And.intro z_4248 (And.intro z_2153 trivial)))

theorem z_4250 : le (tf [E, T, F, E, F, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, F, E, E, E, T, F] [([E, E, F, T, F, E, T, T, F, E, E, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, E, T, F]), ([E, T, F, E, F, E, T, E, F, T, E, E, T, F], [E, T, F, E, F, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4247 (And.intro z_4249 trivial))

theorem z_4251 : le (tf [E, F, E, T, T, F, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, E, T, E, E, T, F] [([E, F, E, T, E, F, T, F, E, T, E, E, T, F], [F, E, E, T, E, F, T, F, E, T, E, E, T, F]), ([E, F, E, T, T, F, E, F, E, E, T, E, T, F], [F, E, E, T, T, F, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4049 (And.intro z_4059 trivial))

theorem z_4252 : le (tf [E, F, E, T, T, F, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, E, E, T, F, T, E] [([E, F, E, T, E, F, T, F, E, E, T, F, T, E], [F, E, E, T, E, F, T, F, E, E, T, F, T, E]), ([E, F, E, T, T, F, E, F, E, E, T, F, E, T], [F, E, E, T, T, F, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2064 (And.intro z_2066 trivial))

theorem z_4253 : le (tf [F, T, F, E, E, T, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, T, E, F, E, E, E, F, T, T] [([F, E, F, T, E, T, E, F, E, E, E, F, T, T], [F, F, E, T, E, T, E, F, E, E, E, F, T, T]), ([F, T, F, E, E, E, T, F, E, E, E, F, T, T], [F, T, F, E, E, E, T, F, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1342 (And.intro z_1454 trivial))

theorem z_4254 : le (tf [F, T, E, F, T, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, F, T, E, E, F, E, E, E, F, T, T] [([F, E, T, F, T, E, E, F, E, E, E, F, T, T], [F, E, T, F, T, E, F, E, E, E, E, F, T, T]), ([F, T, E, F, E, T, E, F, E, E, E, F, T, T], [F, T, F, E, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_855 (And.intro z_4253 trivial))

theorem z_4255 : le (tf [F, T, E, E, T, F, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, T, F, E, F, E, E, T, F, E, T] [([F, E, T, E, T, F, E, F, E, E, T, F, E, T], [F, E, T, E, T, F, F, E, E, E, T, F, E, T]), ([F, T, E, E, E, F, T, F, E, E, T, F, E, T], [F, T, E, E, F, E, T, F, E, E, T, F, E, T]), ([F, T, E, E, T, F, E, F, E, E, E, F, T, T], [F, T, E, F, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_856 (And.intro z_2152 (And.intro z_4254 trivial)))

theorem z_4256 : le (tf [E, T, F, E, T, F, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, E, E, T, F, T, E] [([E, E, F, T, T, F, E, F, E, E, T, F, T, E], [E, F, E, T, T, F, E, F, E, E, T, F, T, E]), ([E, T, F, E, E, F, T, F, E, E, T, F, T, E], [E, T, F, E, F, E, T, F, E, E, T, F, T, E]), ([E, T, F, E, T, F, E, F, E, E, T, F, E, T], [F, T, E, E, T, F, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4252 (And.intro z_2153 (And.intro z_4255 trivial)))

theorem z_4257 : le (tf [E, T, F, E, T, F, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, E, T, E, E, T, F] [([E, E, F, T, T, F, E, F, E, T, E, E, T, F], [E, F, E, T, T, F, E, F, E, T, E, E, T, F]), ([E, T, F, E, E, F, T, F, E, T, E, E, T, F], [E, T, F, E, F, E, T, F, E, T, E, E, T, F]), ([E, T, F, E, T, F, E, F, E, E, T, E, T, F], [E, T, F, E, T, F, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4251 (And.intro z_4249 (And.intro z_4256 trivial)))

theorem z_4258 : le (tf [E, T, F, E, T, F, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, F, E, E, E, T, F] [([E, E, F, T, T, F, E, T, F, E, E, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, E, T, F]), ([E, T, F, E, E, F, T, T, F, E, E, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, E, T, F]), ([E, T, F, E, T, F, E, E, F, T, E, E, T, F], [E, T, F, E, T, F, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4245 (And.intro z_4250 (And.intro z_4257 trivial)))

theorem z_4259 : le (tf [E, T, F, E, T, F, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, F, E, E, T, F] [([E, E, F, T, T, F, T, E, E, F, E, E, T, F], [E, F, E, T, T, F, T, E, E, F, E, E, T, F]), ([E, T, F, E, T, F, E, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4244 (And.intro z_4258 trivial))

theorem z_4260 : le (tf [E, F, E, T, F, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, T, E, F, E, E, T, F] [([E, F, E, T, F, E, T, T, E, F, E, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, E, T, F]), ([E, F, E, T, F, T, E, E, T, F, E, E, T, F], [E, F, E, T, F, T, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4247 (And.intro z_710 trivial))

theorem z_4261 : le (tf [E, T, F, E, F, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, T, E, F, E, E, T, F] [([E, E, F, T, F, T, E, T, E, F, E, E, T, F], [E, F, E, T, F, T, E, T, E, F, E, E, T, F]), ([E, T, F, E, F, E, T, T, E, F, E, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, E, T, F]), ([E, T, F, E, F, T, E, E, T, F, E, E, T, F], [E, T, F, E, F, T, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4260 (And.intro z_4250 (And.intro z_2482 trivial)))

theorem z_4262 : le (tf [E, T, F, T, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, T, F, E, E, T, F] [([E, T, F, E, F, T, E, E, T, F, E, E, T, F], [E, T, F, E, F, T, E, E, T, F, E, F, T, E]), ([E, T, F, T, F, E, E, E, E, F, T, E, T, F], [E, T, F, T, F, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2482 (And.intro z_2165 trivial))

theorem z_4263 : le (tf [E, T, F, T, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, T, E, E, F, E, T, F] [([E, T, F, E, F, T, E, T, E, E, F, E, T, F], [E, T, F, E, F, T, E, T, E, F, E, E, T, F]), ([E, T, F, T, F, E, E, E, T, E, F, E, T, F], [E, T, F, T, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4261 (And.intro z_4262 trivial))

theorem z_4264 : le (tf [E, T, F, T, E, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, T, E, E, E, F, E, T, F] [([E, T, F, E, T, F, T, E, E, E, F, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F]), ([E, T, F, T, E, F, E, T, E, E, F, E, T, F], [E, T, F, T, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4259 (And.intro z_4263 trivial))

theorem z_4265 : le (tf [T, E, F, T, E, E, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, E, F, E, T, F] [([E, T, F, T, E, E, T, F, E, E, F, E, T, F], [E, T, F, T, E, F, T, E, E, E, F, E, T, F]), ([T, E, F, E, T, E, T, F, E, E, F, E, T, F], [T, F, E, E, T, E, T, F, E, E, F, E, T, F]), ([T, E, F, T, E, E, E, F, T, E, F, E, T, F], [T, F, E, T, E, E, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4264 (And.intro z_4138 (And.intro z_4191 trivial)))

theorem z_4266 : le (tf [T, E, E, T, F, E, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, E, F, T, E, F] [([E, T, E, T, F, E, T, F, E, E, F, T, E, F], [E, T, E, T, F, E, T, F, E, E, F, T, F, E]), ([T, E, E, E, F, T, T, F, E, E, F, T, E, F], [T, E, E, F, E, T, T, F, E, E, F, T, E, F]), ([T, E, E, T, F, E, E, F, T, E, F, T, E, F], [T, E, F, T, E, E, E, F, T, E, F, T, E, F]), ([T, E, E, T, F, E, T, F, E, E, F, E, T, F], [T, E, F, T, E, E, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1422 (And.intro z_4243 (And.intro z_4192 (And.intro z_4265 trivial))))

theorem z_4267 : le (tf [T, E, E, T, E, F, T, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, T, F, E, T, F, E, E, F] [([E, T, E, T, E, F, T, F, E, T, F, E, E, F], [E, T, E, T, E, F, T, F, E, T, F, E, F, E]), ([T, E, E, E, T, F, T, F, E, T, F, E, E, F], [T, E, E, F, T, E, T, F, E, T, F, E, E, F]), ([T, E, E, T, E, F, E, F, T, T, F, E, E, F], [T, E, E, T, F, E, E, F, T, T, F, E, E, F]), ([T, E, E, T, E, F, T, F, E, E, F, T, E, F], [T, E, E, T, F, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1423 (And.intro z_4140 (And.intro z_4193 (And.intro z_4266 trivial))))

theorem z_4268 : le (tf [F, F, T, E, E, E, E, F, E, E, F, T, T, T]) zero :=
  le_zero_of_pairs [F, F, T, E, E, E, E, F, E, E, F, T, T, T] [([F, F, E, T, E, E, E, F, E, E, F, T, T, T], [F, F, E, T, E, E, F, E, E, E, F, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1008 trivial)

theorem z_4269 : le (tf [F, F, T, E, E, E, E, E, F, T, F, E, T, T]) zero :=
  le_zero_of_pairs [F, F, T, E, E, E, E, E, F, T, F, E, T, T] [([F, F, E, T, E, E, E, E, F, T, F, E, T, T], [F, F, E, T, E, E, E, F, E, T, F, E, T, T]), ([F, F, T, E, E, E, E, E, F, E, F, T, T, T], [F, F, T, E, E, E, E, F, E, E, F, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1009 (And.intro z_4268 trivial))

theorem z_4270 : le (tf [F, E, T, F, E, E, E, E, F, T, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, F, T, F, T, E, T] [([F, E, E, F, T, E, E, E, F, T, F, T, E, T], [F, E, F, E, T, E, E, E, F, T, F, T, E, T]), ([F, E, T, F, E, E, E, E, F, T, F, E, T, T], [F, F, T, E, E, E, E, E, F, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2808 (And.intro z_4269 trivial))

theorem z_4271 : le (tf [F, E, T, E, F, E, E, E, F, T, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, F, T, F, T, T, E] [([F, E, E, T, F, E, E, E, F, T, F, T, T, E], [F, E, F, T, E, E, E, E, F, T, F, T, T, E]), ([F, E, T, E, F, E, E, E, F, T, F, T, E, T], [F, E, T, F, E, E, E, E, F, T, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2049 (And.intro z_4270 trivial))

theorem z_4272 : le (tf [F, E, T, F, E, E, E, T, F, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, T, F, E, F, E, T, T] [([F, E, E, F, T, E, E, T, F, E, F, E, T, T], [F, E, F, E, T, E, E, T, F, E, F, E, T, T]), ([F, E, T, F, E, E, E, E, F, T, F, E, T, T], [F, F, T, E, E, E, E, E, F, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2809 (And.intro z_4269 trivial))

theorem z_4273 : le (tf [F, E, T, E, F, E, E, T, F, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, F, E, F, T, E, T] [([F, E, E, T, F, E, E, T, F, E, F, T, E, T], [F, E, F, T, E, E, E, T, F, E, F, T, E, T]), ([F, E, T, E, F, E, E, E, F, T, F, T, E, T], [F, E, T, F, E, E, E, E, F, T, F, T, E, T]), ([F, E, T, E, F, E, E, T, F, E, F, E, T, T], [F, E, T, F, E, E, E, T, F, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2051 (And.intro z_4270 (And.intro z_4272 trivial)))

theorem z_4274 : le (tf [F, E, T, E, E, F, E, T, F, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, E, F, T, T, E] [([F, E, E, T, E, F, E, T, F, E, F, T, T, E], [F, E, E, T, F, E, E, T, F, E, F, T, T, E]), ([F, E, T, E, E, F, E, E, F, T, F, T, T, E], [F, E, T, E, F, E, E, E, F, T, F, T, T, E]), ([F, E, T, E, E, F, E, T, F, E, F, T, E, T], [F, E, T, E, F, E, E, T, F, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2052 (And.intro z_4271 (And.intro z_4273 trivial)))

theorem z_4275 : le (tf [F, E, T, E, E, F, E, T, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, T, F, E, E, T] [([F, E, E, T, E, F, E, T, F, T, F, E, E, T], [F, E, E, T, F, E, E, T, F, T, F, E, E, T]), ([F, E, T, E, E, F, E, T, F, E, F, T, E, T], [F, E, T, E, F, E, E, T, F, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2054 (And.intro z_4273 trivial))

theorem z_4276 : le (tf [F, E, T, E, E, E, F, T, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, F, T, F, E, T, E] [([F, E, E, T, E, E, F, T, F, T, F, E, T, E], [F, E, E, T, E, F, E, T, F, T, F, E, T, E]), ([F, E, T, E, E, E, F, T, F, E, F, T, T, E], [F, E, T, E, E, F, E, T, F, E, F, T, T, E]), ([F, E, T, E, E, E, F, T, F, T, F, E, E, T], [F, E, T, E, E, F, E, T, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2055 (And.intro z_4274 (And.intro z_4275 trivial)))

theorem z_4277 : le (tf [F, E, T, E, E, E, F, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, F, T, T, F, E, E] [([F, E, E, T, E, E, F, T, F, T, T, F, E, E], [F, E, E, T, E, F, E, T, F, T, T, F, E, E]), ([F, E, T, E, E, E, F, T, F, T, E, F, T, E], [F, E, T, E, E, E, F, T, F, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2056 (And.intro z_4276 trivial))

theorem z_4278 : le (tf [F, E, T, E, F, E, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, F, T, E, F, E, T] [([F, E, E, T, F, E, E, T, F, T, E, F, E, T], [F, E, E, T, F, E, E, T, F, T, F, E, E, T]), ([F, E, T, E, F, E, E, T, F, E, T, F, E, T], [F, E, T, F, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2054 (And.intro z_734 trivial))

theorem z_4279 : le (tf [E, F, T, E, F, E, E, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, T, F, T, E, F, T, E] [([E, F, E, T, F, E, E, T, F, T, E, F, T, E], [E, F, E, T, F, E, E, T, F, T, F, E, T, E]), ([E, F, T, E, F, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, E, T, F, E, T, F, T, E]), ([E, F, T, E, F, E, E, T, F, T, E, F, E, T], [F, E, T, E, F, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2099 (And.intro z_3955 (And.intro z_4278 trivial)))

theorem z_4280 : le (tf [T, F, F, E, E, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, T, F, E, T] [([T, F, F, E, E, E, E, E, F, T, E, F, T, T], [T, F, F, E, E, E, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4028 trivial)

theorem z_4281 : le (tf [T, F, E, F, E, E, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, T, F, T, E] [([E, F, T, F, E, E, E, E, F, T, T, F, T, E], [F, E, T, F, E, E, E, E, F, T, T, F, T, E]), ([T, F, E, F, E, E, E, E, F, T, T, F, E, T], [T, F, F, E, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3954 (And.intro z_4280 trivial))

theorem z_4282 : le (tf [T, F, E, F, E, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, T, F, E, T] [([E, F, T, F, E, E, E, T, F, E, T, F, E, T], [F, E, T, F, E, E, E, T, F, E, T, F, E, T]), ([T, F, E, F, E, E, E, E, F, T, T, F, E, T], [T, F, F, E, E, E, E, E, F, T, T, F, E, T]), ([T, F, E, F, E, E, E, T, F, E, E, F, T, T], [T, F, F, E, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_734 (And.intro z_4280 (And.intro z_4029 trivial)))

theorem z_4283 : le (tf [T, F, E, E, F, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, T, F, T, E] [([E, F, T, E, F, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, E, T, F, E, T, F, T, E]), ([T, F, E, E, F, E, E, E, F, T, T, F, T, E], [T, F, E, F, E, E, E, E, F, T, T, F, T, E]), ([T, F, E, E, F, E, E, T, F, E, T, F, E, T], [T, F, E, F, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3955 (And.intro z_4281 (And.intro z_4282 trivial)))

theorem z_4284 : le (tf [T, F, E, E, F, E, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, E, F, E, T] [([E, F, T, E, F, E, E, T, F, T, E, F, E, T], [F, E, T, E, F, E, E, T, F, T, E, F, E, T]), ([T, F, E, E, F, E, E, T, F, E, T, F, E, T], [T, F, E, F, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4278 (And.intro z_4282 trivial))

theorem z_4285 : le (tf [T, F, E, E, E, F, E, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, F, T, E] [([E, F, T, E, E, F, E, T, F, T, E, F, T, E], [E, F, T, E, F, E, E, T, F, T, E, F, T, E]), ([T, F, E, E, E, F, E, T, F, E, T, F, T, E], [T, F, E, E, F, E, E, T, F, E, T, F, T, E]), ([T, F, E, E, E, F, E, T, F, T, E, F, E, T], [T, F, E, E, F, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4279 (And.intro z_4283 (And.intro z_4284 trivial)))

theorem z_4286 : le (tf [T, F, E, E, E, E, F, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, T, F, E, E] [([E, F, T, E, E, E, F, T, F, T, T, F, E, E], [F, E, T, E, E, E, F, T, F, T, T, F, E, E]), ([T, F, E, E, E, E, F, T, F, T, E, F, T, E], [T, F, E, E, E, F, E, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4277 (And.intro z_4285 trivial))

theorem z_4287 : le (tf [F, E, T, E, F, T, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, T, E, E, F, T, E, F, E, T] [([F, E, E, T, F, T, E, E, F, T, E, F, E, T], [F, E, E, T, F, T, E, E, F, T, F, E, E, T]), ([F, E, T, E, F, E, T, E, F, T, E, F, E, T], [F, E, T, F, E, E, T, E, F, T, E, F, E, T]), ([F, E, T, E, F, T, E, E, F, E, T, F, E, T], [F, E, T, F, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2077 (And.intro z_832 (And.intro z_1344 trivial)))

theorem z_4288 : le (tf [E, F, T, E, F, T, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, T, E, E, F, T, E, F, T, E] [([E, F, E, T, F, T, E, E, F, T, E, F, T, E], [E, F, E, T, F, T, E, E, F, T, F, E, T, E]), ([E, F, T, E, F, E, T, E, F, T, E, F, T, E], [E, F, T, F, E, E, T, E, F, T, E, F, T, E]), ([E, F, T, E, F, T, E, E, F, E, T, F, T, E], [E, F, T, F, E, T, E, E, F, E, T, F, T, E]), ([E, F, T, E, F, T, E, E, F, T, E, F, E, T], [F, E, T, E, F, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2078 (And.intro z_833 (And.intro z_3133 (And.intro z_4287 trivial))))

theorem z_4289 : le (tf [T, F, F, E, E, E, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, E, F, T, T] [([T, F, F, E, E, E, E, F, T, E, E, F, T, T], [T, F, F, E, E, E, F, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4025 trivial)

theorem z_4290 : le (tf [T, F, F, E, E, E, T, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, E, T, F, E, T] [([T, F, F, E, E, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, F, T, E, E, T, F, E, T]), ([T, F, F, E, E, E, T, E, F, E, E, F, T, T], [T, F, F, E, E, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3915 (And.intro z_4289 trivial))

theorem z_4291 : le (tf [T, F, E, F, E, E, T, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, T, F, T, E] [([E, F, T, F, E, E, T, E, F, E, T, F, T, E], [E, F, T, F, E, E, T, F, E, E, T, F, T, E]), ([T, F, E, F, E, E, E, T, F, E, T, F, T, E], [T, F, F, E, E, E, E, T, F, E, T, F, T, E]), ([T, F, E, F, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_831 (And.intro z_3916 (And.intro z_4290 trivial)))

theorem z_4292 : le (tf [T, F, F, E, E, T, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, E, E, F, T, T] [([T, F, F, E, E, E, T, E, F, E, E, F, T, T], [T, F, F, E, E, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4289 trivial)

theorem z_4293 : le (tf [T, F, E, F, E, T, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, F, E, T, F, E, T] [([E, F, T, F, E, T, E, E, F, E, T, F, E, T], [F, E, T, F, E, T, E, E, F, E, T, F, E, T]), ([T, F, E, F, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, E, T, E, F, E, T, F, E, T]), ([T, F, E, F, E, T, E, E, F, E, E, F, T, T], [T, F, F, E, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1344 (And.intro z_4290 (And.intro z_4292 trivial)))

theorem z_4294 : le (tf [T, F, E, E, F, T, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, E, T, F, T, E] [([E, F, T, E, F, T, E, E, F, E, T, F, T, E], [E, F, T, F, E, T, E, E, F, E, T, F, T, E]), ([T, F, E, E, F, E, T, E, F, E, T, F, T, E], [T, F, E, F, E, E, T, E, F, E, T, F, T, E]), ([T, F, E, E, F, T, E, E, F, E, T, F, E, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3133 (And.intro z_4291 (And.intro z_4293 trivial)))

theorem z_4295 : le (tf [T, F, F, E, E, E, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, T, E, F, E, T] [([T, F, F, E, E, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, F, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3915 trivial)

theorem z_4296 : le (tf [T, F, E, F, E, E, T, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, T, E, F, E, T] [([E, F, T, F, E, E, T, E, F, T, E, F, E, T], [F, E, T, F, E, E, T, E, F, T, E, F, E, T]), ([T, F, E, F, E, E, E, T, F, T, E, F, E, T], [T, F, F, E, E, E, E, T, F, T, E, F, E, T]), ([T, F, E, F, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_832 (And.intro z_4295 (And.intro z_4290 trivial)))

theorem z_4297 : le (tf [T, F, E, E, F, T, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, T, E, F, E, T] [([E, F, T, E, F, T, E, E, F, T, E, F, E, T], [F, E, T, E, F, T, E, E, F, T, E, F, E, T]), ([T, F, E, E, F, E, T, E, F, T, E, F, E, T], [T, F, E, F, E, E, T, E, F, T, E, F, E, T]), ([T, F, E, E, F, T, E, E, F, E, T, F, E, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4287 (And.intro z_4296 (And.intro z_4293 trivial)))

theorem z_4298 : le (tf [T, F, E, E, E, T, F, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, F, T, E, F, T, E] [([E, F, T, E, E, T, F, E, F, T, E, F, T, E], [E, F, T, E, F, T, E, E, F, T, E, F, T, E]), ([T, F, E, E, E, E, F, T, F, T, E, F, T, E], [T, F, E, E, E, F, E, T, F, T, E, F, T, E]), ([T, F, E, E, E, T, F, E, F, E, T, F, T, E], [T, F, E, E, F, T, E, E, F, E, T, F, T, E]), ([T, F, E, E, E, T, F, E, F, T, E, F, E, T], [T, F, E, E, F, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4288 (And.intro z_4285 (And.intro z_4294 (And.intro z_4297 trivial))))

theorem z_4299 : le (tf [T, E, F, E, E, T, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, F, T, T, F, E, E] [([E, T, F, E, E, T, F, E, F, T, T, F, E, E], [E, T, F, E, F, T, E, E, F, T, T, F, E, E]), ([T, E, F, E, E, E, F, T, F, T, T, F, E, E], [T, F, E, E, E, E, F, T, F, T, T, F, E, E]), ([T, E, F, E, E, T, F, E, F, T, E, F, T, E], [T, F, E, E, E, T, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2086 (And.intro z_4286 (And.intro z_4298 trivial)))

theorem z_4300 : le (tf [F, E, T, E, E, T, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, T, F, E, E, F, E, T] [([F, E, E, T, E, T, F, T, F, E, E, F, E, T], [F, E, E, T, F, T, E, T, F, E, E, F, E, T]), ([F, E, T, E, E, T, F, E, F, T, E, F, E, T], [F, E, T, E, F, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2080 (And.intro z_4287 trivial))

theorem z_4301 : le (tf [T, F, E, E, E, T, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, T, F, E, E, F, E, T] [([E, F, T, E, E, T, F, T, F, E, E, F, E, T], [F, E, T, E, E, T, F, T, F, E, E, F, E, T]), ([T, F, E, E, E, T, F, E, F, T, E, F, E, T], [T, F, E, E, F, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4300 (And.intro z_4297 trivial))

theorem z_4302 : le (tf [T, E, F, E, E, T, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, F, E, E, F, T, E] [([E, T, F, E, E, T, F, T, F, E, E, F, T, E], [E, T, F, E, F, T, E, T, F, E, E, F, T, E]), ([T, E, F, E, E, T, F, E, F, T, E, F, T, E], [T, F, E, E, E, T, F, E, F, T, E, F, T, E]), ([T, E, F, E, E, T, F, T, F, E, E, F, E, T], [T, F, E, E, E, T, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2087 (And.intro z_4298 (And.intro z_4301 trivial)))

theorem z_4303 : le (tf [T, E, E, F, E, T, F, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, E, T, F, E, E] [([E, T, E, F, E, T, F, T, F, E, T, F, E, E], [E, T, F, E, E, T, F, T, F, E, T, F, E, E]), ([T, E, E, F, E, T, F, E, F, T, T, F, E, E], [T, E, F, E, E, T, F, E, F, T, T, F, E, E]), ([T, E, E, F, E, T, F, T, F, E, E, F, T, E], [T, E, F, E, E, T, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2088 (And.intro z_4299 (And.intro z_4302 trivial)))

theorem z_4304 : le (tf [T, E, E, F, E, T, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, T, F, E, F, E, E] [([E, T, E, F, E, T, F, T, T, F, E, F, E, E], [E, T, F, E, E, T, F, T, T, F, E, F, E, E]), ([T, E, E, F, E, T, F, T, E, F, T, F, E, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2089 (And.intro z_4303 trivial))

theorem z_4305 : le (tf [F, E, E, F, T, T, E, E, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, F, T, F, E, T, E] [([F, E, E, F, T, E, T, E, F, T, F, E, T, E], [F, E, E, F, T, E, T, F, E, T, F, E, T, E]), ([F, E, E, F, T, T, E, E, F, E, F, T, T, E], [F, E, F, E, T, T, E, E, F, E, F, T, T, E]), ([F, E, E, F, T, T, E, E, F, T, F, E, E, T], [F, E, F, E, T, T, E, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_433 (And.intro z_1519 (And.intro z_1534 trivial)))

theorem z_4306 : le (tf [F, E, E, F, T, T, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, F, T, T, F, E, E] [([F, E, E, F, T, E, T, E, F, T, T, F, E, E], [F, E, E, F, T, E, T, F, E, T, T, F, E, E]), ([F, E, E, F, T, T, E, E, F, T, E, F, T, E], [F, E, E, F, T, T, E, E, F, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_764 (And.intro z_4305 trivial))

theorem z_4307 : le (tf [E, F, T, F, E, E, T, F, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, E, T, T, F, E, E] [([E, F, E, F, T, E, T, F, E, T, T, F, E, E], [F, E, E, F, T, E, T, F, E, T, T, F, E, E]), ([E, F, T, F, E, E, E, F, T, T, T, F, E, E], [F, E, T, F, E, E, E, F, T, T, T, F, E, E]), ([E, F, T, F, E, E, T, F, E, T, E, F, T, E], [E, F, T, F, E, E, T, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_764 (And.intro z_1445 (And.intro z_4131 trivial)))

theorem z_4308 : le (tf [E, F, T, F, E, T, E, E, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, F, T, F, E, T, E] [([E, F, E, F, T, T, E, E, F, T, F, E, T, E], [F, E, E, F, T, T, E, E, F, T, F, E, T, E]), ([E, F, T, F, E, E, T, E, F, T, F, E, T, E], [E, F, T, F, E, E, T, F, E, T, F, E, T, E]), ([E, F, T, F, E, T, E, E, F, E, F, T, T, E], [F, E, T, F, E, T, E, E, F, E, F, T, T, E]), ([E, F, T, F, E, T, E, E, F, T, F, E, E, T], [F, E, T, F, E, T, E, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4305 (And.intro z_4131 (And.intro z_1522 (And.intro z_1535 trivial))))

theorem z_4309 : le (tf [E, F, T, F, E, T, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, F, T, T, F, E, E] [([E, F, E, F, T, T, E, E, F, T, T, F, E, E], [F, E, E, F, T, T, E, E, F, T, T, F, E, E]), ([E, F, T, F, E, E, T, E, F, T, T, F, E, E], [E, F, T, F, E, E, T, F, E, T, T, F, E, E]), ([E, F, T, F, E, T, E, E, F, T, E, F, T, E], [E, F, T, F, E, T, E, E, F, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4306 (And.intro z_4307 (And.intro z_4308 trivial)))

theorem z_4310 : le (tf [T, F, F, F, E, E, F, E, E, E, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, F, E, E, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4311 : le (tf [T, F, F, F, E, E, E, F, E, E, T, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, E, T, E, T, T] [([T, F, F, F, E, E, E, F, E, E, E, T, T, T], [T, F, F, F, E, E, F, E, E, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4310 trivial)

theorem z_4312 : le (tf [T, F, F, F, E, E, E, E, F, E, T, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, E, T, T, E, T] [([T, F, F, F, E, E, E, E, F, E, T, E, T, T], [T, F, F, F, E, E, E, F, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4311 trivial)

theorem z_4313 : le (tf [T, F, F, F, E, E, E, E, E, F, T, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, F, T, T, T, E] [([T, F, F, F, E, E, E, E, E, F, T, T, E, T], [T, F, F, F, E, E, E, E, F, E, T, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4312 trivial)

theorem z_4314 : le (tf [T, F, F, F, F, E, E, E, E, E, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, F, E, E, E, E, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4315 : le (tf [T, F, F, F, E, F, E, E, E, E, T, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, F, E, E, E, E, T, E, T, T] [([T, F, F, F, E, F, E, E, E, E, E, T, T, T], [T, F, F, F, F, E, E, E, E, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4314 trivial)

theorem z_4316 : le (tf [T, F, F, F, E, E, F, E, E, T, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, F, E, E, T, E, E, T, T] [([T, F, F, F, E, E, F, E, E, E, T, E, T, T], [T, F, F, F, E, F, E, E, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4315 trivial)

theorem z_4317 : le (tf [T, F, F, F, E, E, E, F, T, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, T, E, E, E, T, T] [([T, F, F, F, E, E, E, F, E, T, E, E, T, T], [T, F, F, F, E, E, F, E, E, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4316 trivial)

theorem z_4318 : le (tf [T, F, F, F, E, E, E, E, T, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, F, E, T, E, T] [([T, F, F, F, E, E, E, E, E, F, T, T, E, T], [T, F, F, F, E, E, E, E, F, E, T, T, E, T]), ([T, F, F, F, E, E, E, E, T, F, E, E, T, T], [T, F, F, F, E, E, E, F, T, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4312 (And.intro z_4317 trivial))

theorem z_4319 : le (tf [T, F, F, E, F, E, E, E, T, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, F, E, T, T, E] [([T, F, F, E, F, E, E, E, E, F, T, T, T, E], [T, F, F, F, E, E, E, E, E, F, T, T, T, E]), ([T, F, F, E, F, E, E, E, T, F, E, T, E, T], [T, F, F, F, E, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4313 (And.intro z_4318 trivial))

theorem z_4320 : le (tf [T, F, F, E, F, E, E, E, T, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, F, T, E, E, T] [([T, F, F, E, F, E, E, E, T, F, E, T, E, T], [T, F, F, F, E, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4318 trivial)

theorem z_4321 : le (tf [T, F, F, E, E, F, E, E, T, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, F, T, E, T, E] [([T, F, F, E, E, F, E, E, T, F, E, T, T, E], [T, F, F, E, F, E, E, E, T, F, E, T, T, E]), ([T, F, F, E, E, F, E, E, T, F, T, E, E, T], [T, F, F, E, F, E, E, E, T, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4319 (And.intro z_4320 trivial))

theorem z_4322 : le (tf [T, F, F, E, F, E, E, E, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, T, E, F, E, T] [([T, F, F, E, F, E, E, E, T, E, T, F, E, T], [T, F, F, E, F, E, E, E, T, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4320 trivial)

theorem z_4323 : le (tf [T, F, F, E, E, F, E, E, T, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, T, E, F, T, E] [([T, F, F, E, E, F, E, E, T, E, T, F, T, E], [T, F, F, E, E, F, E, E, T, F, T, E, T, E]), ([T, F, F, E, E, F, E, E, T, T, E, F, E, T], [T, F, F, E, F, E, E, E, T, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4321 (And.intro z_4322 trivial))

theorem z_4324 : le (tf [T, F, F, F, E, E, E, E, F, T, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, T, E, E, T, T] [([T, F, F, F, E, E, E, E, F, E, T, E, T, T], [T, F, F, F, E, E, E, F, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4311 trivial)

theorem z_4325 : le (tf [T, F, F, F, E, E, E, E, T, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, E, F, E, T, T] [([T, F, F, F, E, E, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, F, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4324 trivial)

theorem z_4326 : le (tf [T, F, F, F, E, E, E, T, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, T, E, E, E, F, T, T] [([T, F, F, F, E, E, E, E, T, E, E, F, T, T], [T, F, F, F, E, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4325 trivial)

theorem z_4327 : le (tf [T, F, F, E, F, E, E, T, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, T, F, E, T] [([T, F, F, E, F, E, E, E, T, E, T, F, E, T], [T, F, F, E, F, E, E, E, T, F, T, E, E, T]), ([T, F, F, E, F, E, E, T, E, E, E, F, T, T], [T, F, F, F, E, E, E, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4320 (And.intro z_4326 trivial))

theorem z_4328 : le (tf [T, F, F, E, E, F, E, T, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, T, F, T, E] [([T, F, F, E, E, F, E, E, T, E, T, F, T, E], [T, F, F, E, E, F, E, E, T, F, T, E, T, E]), ([T, F, F, E, E, F, E, T, E, E, T, F, E, T], [T, F, F, E, F, E, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4321 (And.intro z_4327 trivial))

theorem z_4329 : le (tf [T, F, F, E, E, F, E, T, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, T, E, F, E, T] [([T, F, F, E, E, F, E, E, T, T, E, F, E, T], [T, F, F, E, F, E, E, E, T, T, E, F, E, T]), ([T, F, F, E, E, F, E, T, E, E, T, F, E, T], [T, F, F, E, F, E, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4322 (And.intro z_4327 trivial))

theorem z_4330 : le (tf [T, F, F, E, E, E, F, T, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, E, T, E, F, T, E] [([T, F, F, E, E, E, F, E, T, T, E, F, T, E], [T, F, F, E, E, F, E, E, T, T, E, F, T, E]), ([T, F, F, E, E, E, F, T, E, E, T, F, T, E], [T, F, F, E, E, F, E, T, E, E, T, F, T, E]), ([T, F, F, E, E, E, F, T, E, T, E, F, E, T], [T, F, F, E, E, F, E, T, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4323 (And.intro z_4328 (And.intro z_4329 trivial)))

theorem z_4331 : le (tf [T, F, F, E, E, E, E, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, T, T, F, E, E] [([T, F, F, E, E, E, E, T, F, T, E, F, T, E], [T, F, F, E, E, E, F, T, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4330 trivial)

theorem z_4332 : le (tf [T, F, F, E, E, F, E, E, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, T, T, F, T, E] [([T, F, F, E, E, F, E, E, E, T, T, F, E, T], [T, F, F, E, F, E, E, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3911 trivial)

theorem z_4333 : le (tf [T, F, F, E, E, E, F, E, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, T, F, T, E] [([T, F, F, E, E, E, F, E, E, T, T, F, T, E], [T, F, F, E, E, F, E, E, E, T, T, F, T, E]), ([T, F, F, E, E, E, F, E, T, E, T, F, E, T], [T, F, F, E, E, F, E, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4332 (And.intro z_3913 trivial))

theorem z_4334 : le (tf [T, F, F, E, F, E, T, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, E, E, F, T, T] [([T, F, F, E, F, E, E, T, E, E, E, F, T, T], [T, F, F, F, E, E, E, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4326 trivial)

theorem z_4335 : le (tf [T, F, F, E, E, F, T, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, T, F, E, T] [([T, F, F, E, E, F, E, T, E, E, T, F, E, T], [T, F, F, E, F, E, E, T, E, E, T, F, E, T]), ([T, F, F, E, E, F, T, E, E, E, E, F, T, T], [T, F, F, E, F, E, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4327 (And.intro z_4334 trivial))

theorem z_4336 : le (tf [T, F, F, E, E, E, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, T, F, T, E] [([T, F, F, E, E, E, E, F, T, E, T, F, T, E], [T, F, F, E, E, E, F, E, T, E, T, F, T, E]), ([T, F, F, E, E, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, F, T, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4333 (And.intro z_4335 trivial))

theorem z_4337 : le (tf [T, F, F, E, E, E, F, E, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, T, E, F, E, T] [([T, F, F, E, E, E, F, E, T, E, T, F, E, T], [T, F, F, E, E, F, E, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3913 trivial)

theorem z_4338 : le (tf [T, F, F, E, E, E, T, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, T, E, F, E, T] [([T, F, F, E, E, E, E, F, T, T, E, F, E, T], [T, F, F, E, E, E, F, E, T, T, E, F, E, T]), ([T, F, F, E, E, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, F, T, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4337 (And.intro z_4335 trivial))

theorem z_4339 : le (tf [T, F, F, E, E, E, T, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, T, E, F, T, E] [([T, F, F, E, E, E, E, T, F, T, E, F, T, E], [T, F, F, E, E, E, F, T, E, T, E, F, T, E]), ([T, F, F, E, E, E, T, E, F, E, T, F, T, E], [T, F, F, E, E, E, T, F, E, E, T, F, T, E]), ([T, F, F, E, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4330 (And.intro z_4336 (And.intro z_4338 trivial)))

theorem z_4340 : le (tf [T, F, E, F, E, E, T, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, T, T, F, E, E] [([E, F, T, F, E, E, T, E, F, T, T, F, E, E], [E, F, T, F, E, E, T, F, E, T, T, F, E, E]), ([T, F, E, F, E, E, E, T, F, T, T, F, E, E], [T, F, F, E, E, E, E, T, F, T, T, F, E, E]), ([T, F, E, F, E, E, T, E, F, T, E, F, T, E], [T, F, F, E, E, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4307 (And.intro z_4331 (And.intro z_4339 trivial)))

theorem z_4341 : le (tf [T, F, F, E, E, T, F, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, E, F, T, T] [([T, F, F, E, E, E, F, T, E, E, E, F, T, T], [T, F, F, E, E, F, E, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3914 trivial)

theorem z_4342 : le (tf [T, F, F, E, E, T, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, T, F, E, T] [([T, F, F, E, E, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, F, T, E, E, E, T, F, E, T]), ([T, F, F, E, E, T, E, F, E, E, E, F, T, T], [T, F, F, E, E, T, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4335 (And.intro z_4341 trivial))

theorem z_4343 : le (tf [T, F, F, E, E, T, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, E, T, F, T, E] [([T, F, F, E, E, E, T, E, F, E, T, F, T, E], [T, F, F, E, E, E, T, F, E, E, T, F, T, E]), ([T, F, F, E, E, T, E, E, F, E, T, F, E, T], [T, F, F, E, E, T, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4336 (And.intro z_4342 trivial))

theorem z_4344 : le (tf [T, F, F, E, E, T, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, T, E, F, E, T] [([T, F, F, E, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, E, T, F, E, T, E, F, E, T]), ([T, F, F, E, E, T, E, E, F, E, T, F, E, T], [T, F, F, E, E, T, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4338 (And.intro z_4342 trivial))

theorem z_4345 : le (tf [T, F, E, F, E, T, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, F, T, E, F, T, E] [([E, F, T, F, E, T, E, E, F, T, E, F, T, E], [E, F, T, F, E, T, E, E, F, T, F, E, T, E]), ([T, F, E, F, E, E, T, E, F, T, E, F, T, E], [T, F, F, E, E, E, T, E, F, T, E, F, T, E]), ([T, F, E, F, E, T, E, E, F, E, T, F, T, E], [T, F, F, E, E, T, E, E, F, E, T, F, T, E]), ([T, F, E, F, E, T, E, E, F, T, E, F, E, T], [T, F, F, E, E, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4308 (And.intro z_4339 (And.intro z_4343 (And.intro z_4344 trivial))))

theorem z_4346 : le (tf [T, F, E, E, F, T, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, T, T, F, E, E] [([E, F, T, E, F, T, E, E, F, T, T, F, E, E], [E, F, T, F, E, T, E, E, F, T, T, F, E, E]), ([T, F, E, E, F, E, T, E, F, T, T, F, E, E], [T, F, E, F, E, E, T, E, F, T, T, F, E, E]), ([T, F, E, E, F, T, E, E, F, T, E, F, T, E], [T, F, E, F, E, T, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4309 (And.intro z_4340 (And.intro z_4345 trivial)))

theorem z_4347 : le (tf [T, F, E, F, E, E, E, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, T, E, F, T, E] [([E, F, T, F, E, E, E, T, F, T, E, F, T, E], [E, F, T, F, E, E, E, T, F, T, F, E, T, E]), ([T, F, E, F, E, E, E, T, F, E, T, F, T, E], [T, F, F, E, E, E, E, T, F, E, T, F, T, E]), ([T, F, E, F, E, E, E, T, F, T, E, F, E, T], [T, F, F, E, E, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_824 (And.intro z_3916 (And.intro z_4295 trivial)))

theorem z_4348 : le (tf [T, F, E, E, F, E, T, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, T, E, F, T, E] [([E, F, T, E, F, E, T, E, F, T, E, F, T, E], [E, F, T, F, E, E, T, E, F, T, E, F, T, E]), ([T, F, E, E, F, E, E, T, F, T, E, F, T, E], [T, F, E, F, E, E, E, T, F, T, E, F, T, E]), ([T, F, E, E, F, E, T, E, F, E, T, F, T, E], [T, F, E, F, E, E, T, E, F, E, T, F, T, E]), ([T, F, E, E, F, E, T, E, F, T, E, F, E, T], [T, F, E, F, E, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_833 (And.intro z_4347 (And.intro z_4291 (And.intro z_4296 trivial))))

theorem z_4349 : le (tf [T, F, E, F, E, E, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, T, E, T, F, T, E] [([E, F, T, F, E, E, E, F, T, E, T, F, T, E], [F, E, T, F, E, E, E, F, T, E, T, F, T, E]), ([T, F, E, F, E, E, E, F, E, T, T, F, T, E], [T, F, F, E, E, E, E, F, E, T, T, F, T, E]), ([T, F, E, F, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_725 (And.intro z_3907 (And.intro z_4026 trivial)))

theorem z_4350 : le (tf [T, F, E, F, E, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, F, E, E, T, F, E, T] [([E, F, T, F, E, E, T, F, E, E, T, F, E, T], [F, E, T, F, E, E, T, F, E, E, T, F, E, T]), ([T, F, E, F, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, E, E, F, T, E, T, F, E, T]), ([T, F, E, F, E, E, T, F, E, E, E, F, T, T], [T, F, F, E, E, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_830 (And.intro z_4026 (And.intro z_4289 trivial)))

theorem z_4351 : le (tf [T, F, E, E, F, E, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, F, E, E, T, F, T, E] [([E, F, T, E, F, E, T, F, E, E, T, F, T, E], [E, F, T, F, E, E, T, F, E, E, T, F, T, E]), ([T, F, E, E, F, E, E, F, T, E, T, F, T, E], [T, F, E, F, E, E, E, F, T, E, T, F, T, E]), ([T, F, E, E, F, E, T, F, E, E, T, F, E, T], [T, F, E, F, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_831 (And.intro z_4349 (And.intro z_4350 trivial)))

theorem z_4352 : le (tf [F, F, E, E, E, F, E, T, F, T, T, E, E, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, F, T, T, E, E, T] [([F, F, E, E, E, F, E, T, F, T, E, T, E, T], [F, F, E, E, F, E, E, T, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_397 trivial)

theorem z_4353 : le (tf [F, E, F, E, E, F, T, E, F, T, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, T, E, F, T, T, E, E, T] [([F, E, F, E, E, F, E, T, F, T, T, E, E, T], [F, F, E, E, E, F, E, T, F, T, T, E, E, T]), ([F, E, F, E, E, F, T, E, F, T, E, T, E, T], [F, F, E, E, E, F, T, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4352 (And.intro z_1469 trivial))

theorem z_4354 : le (tf [F, E, E, F, E, F, T, T, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, T, F, E, T, E, E, T] [([F, E, E, F, E, F, T, E, F, T, T, E, E, T], [F, E, F, E, E, F, T, E, F, T, T, E, E, T]), ([F, E, E, F, E, F, T, T, F, E, E, T, E, T], [F, E, F, E, E, F, T, T, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4353 (And.intro z_1470 trivial))

theorem z_4355 : le (tf [F, E, E, F, T, F, E, E, F, T, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, F, E, E, F, T, T, E, E, T] [([F, E, E, F, E, F, T, E, F, T, T, E, E, T], [F, E, F, E, E, F, T, E, F, T, T, E, E, T]), ([F, E, E, F, T, F, E, E, F, T, E, T, E, T], [F, E, F, E, T, F, E, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4353 (And.intro z_1471 trivial))

theorem z_4356 : le (tf [E, F, E, F, T, F, E, T, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, T, F, E, T, E, E, T] [([E, F, E, F, E, F, T, T, F, E, T, E, E, T], [F, E, E, F, E, F, T, T, F, E, T, E, E, T]), ([E, F, E, F, T, F, E, E, F, T, T, E, E, T], [F, E, E, F, T, F, E, E, F, T, T, E, E, T]), ([E, F, E, F, T, F, E, T, F, E, E, T, E, T], [F, E, E, F, T, F, E, T, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4354 (And.intro z_4355 (And.intro z_1472 trivial)))

theorem z_4357 : le (tf [E, F, E, F, T, T, F, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, F, E, F, E, T, E, E, T] [([E, F, E, F, T, E, F, T, F, E, T, E, E, T], [E, F, E, F, T, F, E, T, F, E, T, E, E, T]), ([E, F, E, F, T, T, F, E, F, E, E, T, E, T], [F, E, E, F, T, T, F, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4356 (And.intro z_1474 trivial))

theorem z_4358 : le (tf [F, E, T, F, E, E, F, E, F, T, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, E, F, T, T, E, E, T] [([F, E, E, F, T, E, F, E, F, T, T, E, E, T], [F, E, E, F, T, F, E, E, F, T, T, E, E, T]), ([F, E, T, F, E, E, F, E, F, T, E, T, E, T], [F, E, T, F, E, F, E, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4355 (And.intro z_1476 trivial))

theorem z_4359 : le (tf [E, F, T, F, E, E, F, T, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, F, E, T, E, E, T] [([E, F, E, F, T, E, F, T, F, E, T, E, E, T], [E, F, E, F, T, F, E, T, F, E, T, E, E, T]), ([E, F, T, F, E, E, F, E, F, T, T, E, E, T], [F, E, T, F, E, E, F, E, F, T, T, E, E, T]), ([E, F, T, F, E, E, F, T, F, E, E, T, E, T], [F, E, T, F, E, E, F, T, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4356 (And.intro z_4358 (And.intro z_1477 trivial)))

theorem z_4360 : le (tf [E, F, T, F, E, T, F, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, E, F, T, E, E, T] [([E, F, E, F, T, T, F, E, E, F, T, E, E, T], [E, F, E, F, T, T, F, E, F, E, T, E, E, T]), ([E, F, T, F, E, E, F, T, E, F, T, E, E, T], [E, F, T, F, E, E, F, T, F, E, T, E, E, T]), ([E, F, T, F, E, T, F, E, E, F, E, T, E, T], [F, E, T, F, E, T, F, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4357 (And.intro z_4359 (And.intro z_1479 trivial)))

theorem z_4361 : le (tf [E, F, T, F, T, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, F, E, E, E, T, F, E, T] [([E, F, T, F, E, T, F, E, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, F, T, E, E, T]), ([E, F, T, F, T, E, F, E, E, E, E, F, T, T], [F, E, T, F, T, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4360 (And.intro z_855 trivial))

theorem z_4362 : le (tf [T, F, F, E, T, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, E, E, F, T, T] [([T, F, F, E, E, T, E, F, E, E, E, F, T, T], [T, F, F, E, E, T, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4341 trivial)

theorem z_4363 : le (tf [T, F, E, F, T, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, F, E, E, T, F, E, T] [([E, F, T, F, T, E, E, F, E, E, T, F, E, T], [E, F, T, F, T, E, F, E, E, E, T, F, E, T]), ([T, F, E, F, E, T, E, F, E, E, T, F, E, T], [T, F, F, E, E, T, E, F, E, E, T, F, E, T]), ([T, F, E, F, T, E, E, F, E, E, E, F, T, T], [T, F, F, E, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4361 (And.intro z_4342 (And.intro z_4362 trivial)))

theorem z_4364 : le (tf [T, F, E, E, T, F, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, F, E, E, T, F, T, E] [([E, F, T, E, T, F, E, F, E, E, T, F, T, E], [E, F, T, E, T, F, F, E, E, E, T, F, T, E]), ([T, F, E, E, E, F, T, F, E, E, T, F, T, E], [T, F, E, E, F, E, T, F, E, E, T, F, T, E]), ([T, F, E, E, T, F, E, F, E, E, T, F, E, T], [T, F, E, F, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_857 (And.intro z_4351 (And.intro z_4363 trivial)))

theorem z_4365 : le (tf [F, E, E, F, T, E, F, T, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, F, T, E, T, F, E, E, T] [([F, E, E, F, E, T, F, T, E, T, F, E, E, T], [F, E, F, E, E, T, F, T, E, T, F, E, E, T]), ([F, E, E, F, T, E, F, E, T, T, F, E, E, T], [F, E, F, E, T, E, F, E, T, T, F, E, E, T]), ([F, E, E, F, T, E, F, T, E, E, F, T, E, T], [F, E, F, E, T, E, F, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_791 (And.intro z_1317 (And.intro z_806 trivial)))

theorem z_4366 : le (tf [F, E, E, F, T, T, F, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, E, E, F, T, E, T] [([F, E, E, F, T, E, F, T, E, E, F, T, E, T], [F, E, F, E, T, E, F, T, E, E, F, T, E, T]), ([F, E, E, F, T, T, F, E, E, E, F, E, T, T], [F, E, F, E, T, T, F, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_806 (And.intro z_853 trivial))

theorem z_4367 : le (tf [E, F, E, F, T, T, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, F, E, E, T, F, E, E, T] [([E, F, E, F, T, E, F, T, E, T, F, E, E, T], [F, E, E, F, T, E, F, T, E, T, F, E, E, T]), ([E, F, E, F, T, T, F, E, E, E, F, T, E, T], [F, E, E, F, T, T, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4365 (And.intro z_4366 trivial))

theorem z_4368 : le (tf [E, F, T, F, E, E, F, T, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, E, T, F, E, E, T] [([E, F, E, F, T, E, F, T, E, T, F, E, E, T], [F, E, E, F, T, E, F, T, E, T, F, E, E, T]), ([E, F, T, F, E, E, F, E, T, T, F, E, E, T], [F, E, T, F, E, E, F, E, T, T, F, E, E, T]), ([E, F, T, F, E, E, F, T, E, E, F, T, E, T], [F, E, T, F, E, E, F, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4365 (And.intro z_1318 (And.intro z_821 trivial)))

theorem z_4369 : le (tf [E, F, T, F, E, T, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, E, T, E, F, E, T] [([E, F, E, F, T, T, F, E, E, T, E, F, E, T], [E, F, E, F, T, T, F, E, E, T, F, E, E, T]), ([E, F, T, F, E, E, F, T, E, T, E, F, E, T], [E, F, T, F, E, E, F, T, E, T, F, E, E, T]), ([E, F, T, F, E, T, F, E, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4367 (And.intro z_4368 (And.intro z_4360 trivial)))

theorem z_4370 : le (tf [E, F, T, F, T, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, F, E, T, E, F, E, T] [([E, F, T, F, E, T, E, F, E, T, E, F, E, T], [E, F, T, F, E, T, F, E, E, T, E, F, E, T]), ([E, F, T, F, T, E, E, F, E, E, T, F, E, T], [E, F, T, F, T, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4369 (And.intro z_4361 trivial))

theorem z_4371 : le (tf [T, F, E, F, T, E, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, F, T, E, F, E, T] [([E, F, T, F, T, E, E, E, F, T, E, F, E, T], [E, F, T, F, T, E, E, F, E, T, E, F, E, T]), ([T, F, E, F, E, T, E, E, F, T, E, F, E, T], [T, F, F, E, E, T, E, E, F, T, E, F, E, T]), ([T, F, E, F, T, E, E, E, F, E, T, F, E, T], [T, F, E, F, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4370 (And.intro z_4344 (And.intro z_4363 trivial)))

theorem z_4372 : le (tf [T, F, E, E, T, F, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, T, E, F, T, E] [([E, F, T, E, T, F, E, E, F, T, E, F, T, E], [E, F, T, E, T, F, E, F, E, T, E, F, T, E]), ([T, F, E, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, F, E, T, E, F, T, E, F, T, E]), ([T, F, E, E, T, F, E, E, F, E, T, F, T, E], [T, F, E, E, T, F, E, F, E, E, T, F, T, E]), ([T, F, E, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, F, T, E, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_859 (And.intro z_4348 (And.intro z_4364 (And.intro z_4371 trivial))))

theorem z_4373 : le (tf [T, F, E, E, T, E, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, F, T, T, F, E, E] [([E, F, T, E, T, E, F, E, F, T, T, F, E, E], [E, F, T, E, T, F, E, E, F, T, T, F, E, E]), ([T, F, E, E, E, T, F, E, F, T, T, F, E, E], [T, F, E, E, F, T, E, E, F, T, T, F, E, E]), ([T, F, E, E, T, E, F, E, F, T, E, F, T, E], [T, F, E, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_860 (And.intro z_4346 (And.intro z_4372 trivial)))

theorem z_4374 : le (tf [E, F, T, T, F, E, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, F, E, T, F, T, E] [([E, F, T, E, F, T, E, E, F, E, T, F, T, E], [E, F, T, F, E, T, E, E, F, E, T, F, T, E]), ([E, F, T, T, F, E, E, E, F, E, T, F, E, T], [F, E, T, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3133 (And.intro z_2160 trivial))

theorem z_4375 : le (tf [F, E, T, T, E, F, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, F, T, E, F, E, T] [([F, E, T, E, T, F, E, E, F, T, E, F, E, T], [F, E, T, E, T, F, E, F, E, T, E, F, E, T]), ([F, E, T, T, E, F, E, E, F, E, T, F, E, T], [F, E, T, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_858 (And.intro z_2160 trivial))

theorem z_4376 : le (tf [E, F, T, T, E, F, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, F, T, E, F, T, E] [([E, F, T, E, T, F, E, E, F, T, E, F, T, E], [E, F, T, E, T, F, E, F, E, T, E, F, T, E]), ([E, F, T, T, E, F, E, E, F, E, T, F, T, E], [E, F, T, T, F, E, E, E, F, E, T, F, T, E]), ([E, F, T, T, E, F, E, E, F, T, E, F, E, T], [F, E, T, T, E, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_859 (And.intro z_4374 (And.intro z_4375 trivial)))

theorem z_4377 : le (tf [T, F, F, T, E, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, E, F, T, T] [([T, F, F, E, T, E, E, E, F, E, E, F, T, T], [T, F, F, E, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4362 trivial)

theorem z_4378 : le (tf [T, F, E, T, F, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, F, E, T, F, E, T] [([E, F, T, T, F, E, E, E, F, E, T, F, E, T], [F, E, T, T, F, E, E, E, F, E, T, F, E, T]), ([T, F, E, E, F, T, E, E, F, E, T, F, E, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T]), ([T, F, E, T, F, E, E, E, F, E, E, F, T, T], [T, F, F, T, E, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2160 (And.intro z_4293 (And.intro z_4377 trivial)))

theorem z_4379 : le (tf [T, F, E, T, E, F, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, F, E, T, F, T, E] [([E, F, T, T, E, F, E, E, F, E, T, F, T, E], [E, F, T, T, F, E, E, E, F, E, T, F, T, E]), ([T, F, E, E, T, F, E, E, F, E, T, F, T, E], [T, F, E, E, T, F, E, F, E, E, T, F, T, E]), ([T, F, E, T, E, F, E, E, F, E, T, F, E, T], [T, F, E, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4374 (And.intro z_4364 (And.intro z_4378 trivial)))

theorem z_4380 : le (tf [T, F, E, T, E, F, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, F, T, E, F, E, T] [([E, F, T, T, E, F, E, E, F, T, E, F, E, T], [F, E, T, T, E, F, E, E, F, T, E, F, E, T]), ([T, F, E, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, F, T, E, E, E, F, T, E, F, E, T]), ([T, F, E, T, E, F, E, E, F, E, T, F, E, T], [T, F, E, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4375 (And.intro z_4371 (And.intro z_4378 trivial)))

theorem z_4381 : le (tf [T, F, E, T, E, E, F, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, F, T, E, F, T, E] [([E, F, T, T, E, E, F, E, F, T, E, F, T, E], [E, F, T, T, E, F, E, E, F, T, E, F, T, E]), ([T, F, E, E, T, E, F, E, F, T, E, F, T, E], [T, F, E, E, T, F, E, E, F, T, E, F, T, E]), ([T, F, E, T, E, E, F, E, F, E, T, F, T, E], [T, F, E, T, E, F, E, E, F, E, T, F, T, E]), ([T, F, E, T, E, E, F, E, F, T, E, F, E, T], [T, F, E, T, E, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4376 (And.intro z_4372 (And.intro z_4379 (And.intro z_4380 trivial))))

theorem z_4382 : le (tf [T, E, F, T, E, E, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, F, T, T, F, E, E] [([E, T, F, T, E, E, F, E, F, T, T, F, E, E], [E, T, F, T, E, F, E, E, F, T, T, F, E, E]), ([T, E, F, E, T, E, F, E, F, T, T, F, E, E], [T, F, E, E, T, E, F, E, F, T, T, F, E, E]), ([T, E, F, T, E, E, F, E, F, T, E, F, T, E], [T, F, E, T, E, E, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1539 (And.intro z_4373 (And.intro z_4381 trivial)))

theorem z_4383 : le (tf [F, E, E, F, T, T, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, F, E, E, F, T, E] [([F, E, E, F, T, E, T, T, F, E, E, F, T, E], [F, E, E, F, T, E, T, T, F, E, F, E, T, E]), ([F, E, E, F, T, T, E, E, F, T, E, F, T, E], [F, E, E, F, T, T, E, E, F, T, F, E, T, E]), ([F, E, E, F, T, T, E, T, F, E, E, F, E, T], [F, E, F, E, T, T, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_766 (And.intro z_4305 (And.intro z_1540 trivial)))

theorem z_4384 : le (tf [E, F, T, F, E, E, T, T, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, F, E, F, E, T, E] [([E, F, E, F, T, E, T, T, F, E, F, E, T, E], [F, E, E, F, T, E, T, T, F, E, F, E, T, E]), ([E, F, T, F, E, E, T, E, F, T, F, E, T, E], [E, F, T, F, E, E, T, F, E, T, F, E, T, E]), ([E, F, T, F, E, E, T, T, F, E, F, E, E, T], [F, E, T, F, E, E, T, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_766 (And.intro z_4131 (And.intro z_1460 trivial)))

theorem z_4385 : le (tf [E, F, T, F, E, T, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, F, E, E, F, T, E] [([E, F, E, F, T, T, E, T, F, E, E, F, T, E], [F, E, E, F, T, T, E, T, F, E, E, F, T, E]), ([E, F, T, F, E, E, T, T, F, E, E, F, T, E], [E, F, T, F, E, E, T, T, F, E, F, E, T, E]), ([E, F, T, F, E, T, E, E, F, T, E, F, T, E], [E, F, T, F, E, T, E, E, F, T, F, E, T, E]), ([E, F, T, F, E, T, E, T, F, E, E, F, E, T], [F, E, T, F, E, T, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4383 (And.intro z_4384 (And.intro z_4308 (And.intro z_1541 trivial))))

theorem z_4386 : le (tf [T, F, F, E, E, E, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, T, F, E, E, F, E, T] [([T, F, F, E, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4338 trivial)

theorem z_4387 : le (tf [T, F, E, F, E, E, T, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, T, F, E, E, F, T, E] [([E, F, T, F, E, E, T, T, F, E, E, F, T, E], [E, F, T, F, E, E, T, T, F, E, F, E, T, E]), ([T, F, E, F, E, E, T, E, F, T, E, F, T, E], [T, F, F, E, E, E, T, E, F, T, E, F, T, E]), ([T, F, E, F, E, E, T, T, F, E, E, F, E, T], [T, F, F, E, E, E, T, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4384 (And.intro z_4339 (And.intro z_4386 trivial)))

theorem z_4388 : le (tf [T, F, E, F, E, T, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, T, F, E, E, F, E, T] [([E, F, T, F, E, T, E, T, F, E, E, F, E, T], [F, E, T, F, E, T, E, T, F, E, E, F, E, T]), ([T, F, E, F, E, E, T, T, F, E, E, F, E, T], [T, F, F, E, E, E, T, T, F, E, E, F, E, T]), ([T, F, E, F, E, T, E, E, F, T, E, F, E, T], [T, F, F, E, E, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1541 (And.intro z_4386 (And.intro z_4344 trivial)))

theorem z_4389 : le (tf [T, F, E, E, F, T, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, T, F, E, E, F, T, E] [([E, F, T, E, F, T, E, T, F, E, E, F, T, E], [E, F, T, F, E, T, E, T, F, E, E, F, T, E]), ([T, F, E, E, F, E, T, T, F, E, E, F, T, E], [T, F, E, F, E, E, T, T, F, E, E, F, T, E]), ([T, F, E, E, F, T, E, E, F, T, E, F, T, E], [T, F, E, F, E, T, E, E, F, T, E, F, T, E]), ([T, F, E, E, F, T, E, T, F, E, E, F, E, T], [T, F, E, F, E, T, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4385 (And.intro z_4387 (And.intro z_4345 (And.intro z_4388 trivial))))

theorem z_4390 : le (tf [T, F, E, E, F, E, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, T, F, E, E, F, E, T] [([E, F, T, E, F, E, T, T, F, E, E, F, E, T], [F, E, T, E, F, E, T, T, F, E, E, F, E, T]), ([T, F, E, E, F, E, T, E, F, T, E, F, E, T], [T, F, E, F, E, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_837 (And.intro z_4296 trivial))

theorem z_4391 : le (tf [T, F, E, E, T, F, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, T, F, E, E, F, E, T] [([E, F, T, E, T, F, E, T, F, E, E, F, E, T], [F, E, T, E, T, F, E, T, F, E, E, F, E, T]), ([T, F, E, E, E, F, T, T, F, E, E, F, E, T], [T, F, E, E, F, E, T, T, F, E, E, F, E, T]), ([T, F, E, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, F, T, E, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_866 (And.intro z_4390 (And.intro z_4371 trivial)))

theorem z_4392 : le (tf [T, F, E, E, T, E, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, T, F, E, E, F, T, E] [([E, F, T, E, T, E, F, T, F, E, E, F, T, E], [E, F, T, E, T, F, E, T, F, E, E, F, T, E]), ([T, F, E, E, E, T, F, T, F, E, E, F, T, E], [T, F, E, E, F, T, E, T, F, E, E, F, T, E]), ([T, F, E, E, T, E, F, E, F, T, E, F, T, E], [T, F, E, E, T, F, E, E, F, T, E, F, T, E]), ([T, F, E, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_867 (And.intro z_4389 (And.intro z_4372 (And.intro z_4391 trivial))))

theorem z_4393 : le (tf [F, E, T, T, E, E, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, T, F, E, E, F, E, T] [([F, E, T, E, T, E, F, T, F, E, E, F, E, T], [F, E, T, E, T, F, E, T, F, E, E, F, E, T]), ([F, E, T, T, E, E, F, E, F, T, E, F, E, T], [F, E, T, T, E, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_866 (And.intro z_4375 trivial))

theorem z_4394 : le (tf [T, F, E, T, E, E, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, T, F, E, E, F, E, T] [([E, F, T, T, E, E, F, T, F, E, E, F, E, T], [F, E, T, T, E, E, F, T, F, E, E, F, E, T]), ([T, F, E, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, E, T, F, E, T, F, E, E, F, E, T]), ([T, F, E, T, E, E, F, E, F, T, E, F, E, T], [T, F, E, T, E, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4393 (And.intro z_4391 (And.intro z_4380 trivial)))

theorem z_4395 : le (tf [T, E, F, T, E, E, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, F, E, E, F, T, E] [([E, T, F, T, E, E, F, T, F, E, E, F, T, E], [E, T, F, T, E, F, E, T, F, E, E, F, T, E]), ([T, E, F, E, T, E, F, T, F, E, E, F, T, E], [T, F, E, E, T, E, F, T, F, E, E, F, T, E]), ([T, E, F, T, E, E, F, E, F, T, E, F, T, E], [T, F, E, T, E, E, F, E, F, T, E, F, T, E]), ([T, E, F, T, E, E, F, T, F, E, E, F, E, T], [T, F, E, T, E, E, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1544 (And.intro z_4392 (And.intro z_4381 (And.intro z_4394 trivial))))

theorem z_4396 : le (tf [T, E, E, T, F, E, F, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, E, T, F, E, E] [([E, T, E, T, F, E, F, T, F, E, T, F, E, E], [E, T, F, T, E, E, F, T, F, E, T, F, E, E]), ([T, E, E, E, F, T, F, T, F, E, T, F, E, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E]), ([T, E, E, T, F, E, F, E, F, T, T, F, E, E], [T, E, F, T, E, E, F, E, F, T, T, F, E, E]), ([T, E, E, T, F, E, F, T, F, E, E, F, T, E], [T, E, F, T, E, E, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1545 (And.intro z_4303 (And.intro z_4382 (And.intro z_4395 trivial))))

theorem z_4397 : le (tf [T, E, E, T, F, E, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, T, F, E, F, E, E] [([E, T, E, T, F, E, F, T, T, F, E, F, E, E], [E, T, F, T, E, E, F, T, T, F, E, F, E, E]), ([T, E, E, E, F, T, F, T, T, F, E, F, E, E], [T, E, E, F, E, T, F, T, T, F, E, F, E, E]), ([T, E, E, T, F, E, F, T, E, F, T, F, E, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1546 (And.intro z_4304 (And.intro z_4396 trivial)))

theorem z_4398 : le (tf [T, F, E, E, T, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, E, E, F, T] [([E, F, T, E, T, T, F, F, E, E, E, E, F, T], [F, E, T, E, T, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2016 trivial)

theorem z_4399 : le (tf [T, E, F, T, E, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, F, F, E, E, E, E, F, T] [([E, T, F, T, E, T, F, F, E, E, E, E, F, T], [F, T, E, T, E, T, F, F, E, E, E, E, F, T]), ([T, E, F, E, T, T, F, F, E, E, E, E, F, T], [T, F, E, E, T, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1555 (And.intro z_4398 trivial))

theorem z_4400 : le (tf [T, E, E, T, F, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, F, E, E, E, T, F, E] [([E, T, E, T, F, T, F, F, E, E, E, T, F, E], [E, T, F, T, E, T, F, F, E, E, E, T, F, E]), ([T, E, E, T, F, T, F, F, E, E, E, E, F, T], [T, E, F, T, E, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1556 (And.intro z_4399 trivial))

theorem z_4401 : le (tf [T, E, E, T, F, T, F, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, E, F, E, T, E, F, E] [([E, T, E, T, F, T, F, E, F, E, T, E, F, E], [E, T, F, T, E, T, F, E, F, E, T, E, F, E]), ([T, E, E, T, F, E, F, T, F, E, T, E, F, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E]), ([T, E, E, T, F, T, F, E, F, E, E, T, F, E], [T, E, E, T, F, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1557 (And.intro z_4396 (And.intro z_4400 trivial)))

theorem z_4402 : le (tf [T, E, E, T, F, T, F, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, E, T, F, E, E, F, E] [([E, T, E, T, F, T, F, E, T, F, E, E, F, E], [E, T, F, T, E, T, F, E, T, F, E, E, F, E]), ([T, E, E, T, F, E, F, T, T, F, E, E, F, E], [T, E, E, T, F, E, F, T, T, F, E, F, E, E]), ([T, E, E, T, F, T, F, E, E, F, T, E, F, E], [T, E, E, T, F, T, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1558 (And.intro z_4397 (And.intro z_4401 trivial)))

theorem z_4403 : le (tf [F, E, E, E, T, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4404 : le (tf [E, F, E, T, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, T, T, F, F, E, E, E] [([E, F, E, E, T, T, F, T, T, F, F, E, E, E], [F, E, E, E, T, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4403 trivial)

theorem z_4405 : le (tf [E, T, F, E, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, T, F, F, E, E, E] [([E, E, F, T, E, T, F, T, T, F, F, E, E, E], [E, F, E, T, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4404 trivial)

theorem z_4406 : le (tf [T, E, E, F, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, T, F, F, E, E, E] [([E, T, E, F, E, T, F, T, T, F, F, E, E, E], [E, T, F, E, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4405 trivial)

theorem z_4407 : le (tf [T, E, E, T, F, E, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, T, F, F, E, E, E] [([E, T, E, T, F, E, F, T, T, F, F, E, E, E], [E, T, F, T, E, E, F, T, T, F, F, E, E, E]), ([T, E, E, E, F, T, F, T, T, F, F, E, E, E], [T, E, E, F, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1956 (And.intro z_4406 trivial))

theorem z_4408 : le (tf [E, F, T, E, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, T, T, F, F, E, E, E] [([E, F, E, T, E, T, F, T, T, F, F, E, E, E], [E, F, E, T, F, T, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1571 trivial)

theorem z_4409 : le (tf [E, T, E, F, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, F, T, T, F, F, E, E, E] [([E, E, T, F, E, T, F, T, T, F, F, E, E, E], [E, F, T, E, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4408 trivial)

theorem z_4410 : le (tf [T, E, E, E, F, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, F, T, T, F, F, E, E, E] [([E, T, E, E, F, T, F, T, T, F, F, E, E, E], [E, T, E, F, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4409 trivial)

theorem z_4411 : le (tf [F, E, E, F, T, T, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, T, F, F, E, E, E] [([F, E, E, F, T, E, T, T, T, F, F, E, E, E], [F, E, F, E, T, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1575 trivial)

theorem z_4412 : le (tf [E, F, T, F, E, T, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, T, F, F, E, E, E] [([E, F, E, F, T, T, E, T, T, F, F, E, E, E], [F, E, E, F, T, T, E, T, T, F, F, E, E, E]), ([E, F, T, F, E, E, T, T, T, F, F, E, E, E], [F, E, T, F, E, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4411 (And.intro z_1576 trivial))

theorem z_4413 : le (tf [T, F, E, F, E, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, T, T, F, F, E, E, E] [([E, F, T, F, E, E, T, T, T, F, F, E, E, E], [F, E, T, F, E, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1576 trivial)

theorem z_4414 : le (tf [T, F, E, E, F, T, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, T, T, F, F, E, E, E] [([E, F, T, E, F, T, E, T, T, F, F, E, E, E], [E, F, T, F, E, T, E, T, T, F, F, E, E, E]), ([T, F, E, E, F, E, T, T, T, F, F, E, E, E], [T, F, E, F, E, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4412 (And.intro z_4413 trivial))

theorem z_4415 : le (tf [E, F, E, F, T, T, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, E, T, T, F, F, E, E, E] [([E, F, E, F, T, E, T, T, T, F, F, E, E, E], [F, E, E, F, T, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1560 trivial)

theorem z_4416 : le (tf [E, F, T, F, E, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, T, F, F, E, E, E] [([E, F, E, F, T, E, T, T, T, F, F, E, E, E], [F, E, E, F, T, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1560 trivial)

theorem z_4417 : le (tf [T, F, E, E, F, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, T, T, F, F, E, E, E] [([E, F, T, E, F, E, T, T, T, F, F, E, E, E], [E, F, T, F, E, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4416 trivial)

theorem z_4418 : le (tf [E, E, F, T, F, T, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, T, E, T, T, F, F, E, E, E] [([E, E, F, T, F, E, T, T, T, F, F, E, E, E], [E, F, E, T, F, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1565 trivial)

theorem z_4419 : le (tf [E, F, E, E, T, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, T, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4420 : le (tf [E, E, F, T, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, T, F, F, E, E, E] [([E, E, F, E, T, T, F, T, T, F, F, E, E, E], [E, F, E, E, T, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4419 trivial)

theorem z_4421 : le (tf [E, F, E, E, T, T, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, T, T, F, E, F, E, E] [([E, F, E, E, T, T, F, T, E, F, T, F, E, E], [E, F, E, E, T, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3411 trivial)

theorem z_4422 : le (tf [E, E, F, T, E, T, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, T, F, E, F, E, E] [([E, E, F, E, T, T, F, T, T, F, E, F, E, E], [E, F, E, E, T, T, F, T, T, F, E, F, E, E]), ([E, E, F, T, E, T, F, T, E, F, T, F, E, E], [E, E, F, T, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4421 (And.intro z_3440 trivial))

theorem z_4423 : le (tf [T, F, F, E, E, E, E, F, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4424 : le (tf [T, F, F, E, E, E, E, E, F, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, E, F, T, T] [([T, F, F, E, E, E, E, E, F, E, T, F, T, T], [T, F, F, E, E, E, E, F, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4423 trivial)

theorem z_4425 : le (tf [T, F, E, F, E, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, T, F, E, T] [([E, F, T, F, E, E, E, E, F, T, T, F, E, T], [F, E, T, F, E, E, E, E, F, T, T, F, E, T]), ([T, F, E, F, E, E, E, E, F, T, E, F, T, T], [T, F, F, E, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3753 (And.intro z_4424 trivial))

theorem z_4426 : le (tf [T, F, E, E, F, E, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, F, T, T, F, T, E] [([E, F, T, E, F, E, E, E, F, T, T, F, T, E], [F, E, T, E, F, E, E, E, F, T, T, F, T, E]), ([T, F, E, E, F, E, E, E, F, T, T, F, E, T], [T, F, E, F, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3754 (And.intro z_4425 trivial))

theorem z_4427 : le (tf [T, F, E, F, E, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, E, F, T, T] [([E, F, T, F, E, E, E, T, F, E, E, F, T, T], [F, E, T, F, E, E, E, T, F, E, E, F, T, T]), ([T, F, E, F, E, E, E, E, F, T, E, F, T, T], [T, F, F, E, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3755 (And.intro z_4424 trivial))

theorem z_4428 : le (tf [T, F, E, E, F, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, T, F, E, T] [([E, F, T, E, F, E, E, T, F, E, T, F, E, T], [F, E, T, E, F, E, E, T, F, E, T, F, E, T]), ([T, F, E, E, F, E, E, E, F, T, T, F, E, T], [T, F, E, F, E, E, E, E, F, T, T, F, E, T]), ([T, F, E, E, F, E, E, T, F, E, E, F, T, T], [T, F, E, F, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3756 (And.intro z_4425 (And.intro z_4427 trivial)))

theorem z_4429 : le (tf [T, F, E, E, E, F, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, E, T, F, T, E] [([E, F, T, E, E, F, E, T, F, E, T, F, T, E], [F, E, T, E, E, F, E, T, F, E, T, F, T, E]), ([T, F, E, E, E, F, E, E, F, T, T, F, T, E], [T, F, E, E, F, E, E, E, F, T, T, F, T, E]), ([T, F, E, E, E, F, E, T, F, E, T, F, E, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3757 (And.intro z_4426 (And.intro z_4428 trivial)))

theorem z_4430 : le (tf [T, F, E, E, E, F, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, F, E, T] [([E, F, T, E, E, F, E, T, F, T, E, F, E, T], [F, E, T, E, E, F, E, T, F, T, E, F, E, T]), ([T, F, E, E, E, F, E, T, F, E, T, F, E, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3758 (And.intro z_4428 trivial))

theorem z_4431 : le (tf [T, F, E, E, E, E, F, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, E, F, T, E] [([E, F, T, E, E, E, F, T, F, T, E, F, T, E], [F, E, T, E, E, E, F, T, F, T, E, F, T, E]), ([T, F, E, E, E, E, F, T, F, E, T, F, T, E], [T, F, E, E, E, F, E, T, F, E, T, F, T, E]), ([T, F, E, E, E, E, F, T, F, T, E, F, E, T], [T, F, E, E, E, F, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3759 (And.intro z_4429 (And.intro z_4430 trivial)))

theorem z_4432 : le (tf [T, E, F, E, E, E, F, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, F, T, T, F, E, E] [([E, T, F, E, E, E, F, T, F, T, T, F, E, E], [F, T, E, E, E, E, F, T, F, T, T, F, E, E]), ([T, E, F, E, E, E, F, T, F, T, E, F, T, E], [T, F, E, E, E, E, F, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3457 (And.intro z_4431 trivial))

theorem z_4433 : le (tf [F, E, E, F, T, E, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, E, T, F, T, E] [([F, E, E, F, E, T, E, F, T, E, T, F, T, E], [F, E, F, E, E, T, E, F, T, E, T, F, T, E]), ([F, E, E, F, T, E, E, F, E, T, T, F, T, E], [F, E, F, E, T, E, E, F, E, T, T, F, T, E]), ([F, E, E, F, T, E, E, F, T, E, T, F, E, T], [F, E, F, E, T, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1754 (And.intro z_2263 (And.intro z_2285 trivial)))

theorem z_4434 : le (tf [E, F, E, F, T, E, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, E, T, F, T, E] [([E, F, E, F, E, T, T, F, E, E, T, F, T, E], [F, E, E, F, E, T, T, F, E, E, T, F, T, E]), ([E, F, E, F, T, E, E, F, T, E, T, F, T, E], [F, E, E, F, T, E, E, F, T, E, T, F, T, E]), ([E, F, E, F, T, E, T, F, E, E, T, F, E, T], [F, E, E, F, T, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1757 (And.intro z_4433 (And.intro z_2287 trivial)))

theorem z_4435 : le (tf [F, E, E, F, E, F, T, T, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, T, E, E, T, F, T, E] [([F, E, E, F, E, F, T, E, T, E, T, F, T, E], [F, E, F, E, E, F, T, E, T, E, T, F, T, E]), ([F, E, E, F, E, F, T, T, E, E, T, F, E, T], [F, E, F, E, E, F, T, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1608 (And.intro z_2273 trivial))

theorem z_4436 : le (tf [E, F, E, F, T, F, E, T, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, T, E, E, T, F, T, E] [([E, F, E, F, E, F, T, T, E, E, T, F, T, E], [F, E, E, F, E, F, T, T, E, E, T, F, T, E]), ([E, F, E, F, T, F, E, E, T, E, T, F, T, E], [F, E, E, F, T, F, E, E, T, E, T, F, T, E]), ([E, F, E, F, T, F, E, T, E, E, T, F, E, T], [F, E, E, F, T, F, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4435 (And.intro z_1613 (And.intro z_2275 trivial)))

theorem z_4437 : le (tf [E, F, T, F, E, E, F, T, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, E, E, T, F, T, E] [([E, F, E, F, T, E, F, T, E, E, T, F, T, E], [E, F, E, F, T, F, E, T, E, E, T, F, T, E]), ([E, F, T, F, E, E, F, E, T, E, T, F, T, E], [F, E, T, F, E, E, F, E, T, E, T, F, T, E]), ([E, F, T, F, E, E, F, T, E, E, T, F, E, T], [F, E, T, F, E, E, F, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4436 (And.intro z_1812 (And.intro z_2276 trivial)))

theorem z_4438 : le (tf [E, F, T, F, E, E, T, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, F, E, T, F, T, E] [([E, F, E, F, T, E, T, E, F, E, T, F, T, E], [E, F, E, F, T, E, T, F, E, E, T, F, T, E]), ([E, F, T, F, E, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, F, T, E, E, T, F, T, E]), ([E, F, T, F, E, E, T, E, F, E, T, F, E, T], [F, E, T, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4434 (And.intro z_4437 (And.intro z_2289 trivial)))

theorem z_4439 : le (tf [T, F, F, E, E, F, E, E, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4440 : le (tf [T, F, F, E, E, E, F, E, E, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, T, E, F, T, T] [([T, F, F, E, E, E, F, E, E, E, T, F, T, T], [T, F, F, E, E, F, E, E, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4439 trivial)

theorem z_4441 : le (tf [T, F, F, E, E, E, E, F, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, T, T, F, E, T] [([T, F, F, E, E, E, E, F, E, T, E, F, T, T], [T, F, F, E, E, E, F, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4440 trivial)

theorem z_4442 : le (tf [T, F, F, E, E, E, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, T, F, T, E] [([T, F, F, E, E, E, E, E, F, T, T, F, E, T], [T, F, F, E, E, E, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4441 trivial)

theorem z_4443 : le (tf [T, F, F, F, E, E, E, E, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4444 : le (tf [T, F, F, E, F, E, E, E, E, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, T, E, F, T, T] [([T, F, F, E, F, E, E, E, E, E, T, F, T, T], [T, F, F, F, E, E, E, E, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4443 trivial)

theorem z_4445 : le (tf [T, F, F, E, E, F, E, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, E, E, F, T, T] [([T, F, F, E, E, F, E, E, E, T, E, F, T, T], [T, F, F, E, F, E, E, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4444 trivial)

theorem z_4446 : le (tf [T, F, F, E, E, E, F, T, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, E, E, E, F, T, T] [([T, F, F, E, E, E, F, E, T, E, E, F, T, T], [T, F, F, E, E, F, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4445 trivial)

theorem z_4447 : le (tf [T, F, F, E, E, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, E, T, F, E, T] [([T, F, F, E, E, E, E, E, F, T, T, F, E, T], [T, F, F, E, E, E, E, F, E, T, T, F, E, T]), ([T, F, F, E, E, E, E, T, F, E, E, F, T, T], [T, F, F, E, E, E, F, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4441 (And.intro z_4446 trivial))

theorem z_4448 : le (tf [T, F, E, F, E, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, T, F, T, E] [([E, F, T, F, E, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, F, T, E, E, T, F, T, E]), ([T, F, E, F, E, E, E, E, F, T, T, F, T, E], [T, F, F, E, E, E, E, E, F, T, T, F, T, E]), ([T, F, E, F, E, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4437 (And.intro z_4442 (And.intro z_4447 trivial)))

theorem z_4449 : le (tf [T, F, F, E, E, E, T, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, E, E, F, T, T] [([T, F, F, E, E, E, E, T, F, E, E, F, T, T], [T, F, F, E, E, E, F, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4446 trivial)

theorem z_4450 : le (tf [T, F, E, F, E, E, T, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, T, F, E, T] [([E, F, T, F, E, E, T, E, F, E, T, F, E, T], [F, E, T, F, E, E, T, E, F, E, T, F, E, T]), ([T, F, E, F, E, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T]), ([T, F, E, F, E, E, T, E, F, E, E, F, T, T], [T, F, F, E, E, E, T, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2289 (And.intro z_4447 (And.intro z_4449 trivial)))

theorem z_4451 : le (tf [T, F, E, E, F, E, T, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, E, T, F, T, E] [([E, F, T, E, F, E, T, E, F, E, T, F, T, E], [E, F, T, F, E, E, T, E, F, E, T, F, T, E]), ([T, F, E, E, F, E, E, T, F, E, T, F, T, E], [T, F, E, F, E, E, E, T, F, E, T, F, T, E]), ([T, F, E, E, F, E, T, E, F, E, T, F, E, T], [T, F, E, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4438 (And.intro z_4448 (And.intro z_4450 trivial)))

theorem z_4452 : le (tf [E, F, T, F, E, T, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, F, E, T, F, E, T] [([E, F, E, F, T, T, E, E, F, E, T, F, E, T], [F, E, E, F, T, T, E, E, F, E, T, F, E, T]), ([E, F, T, F, E, E, T, E, F, E, T, F, E, T], [F, E, T, F, E, E, T, E, F, E, T, F, E, T]), ([E, F, T, F, E, T, E, E, F, E, E, F, T, T], [F, E, T, F, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2308 (And.intro z_2289 (And.intro z_2315 trivial)))

theorem z_4453 : le (tf [T, F, E, F, E, T, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, F, E, E, F, T, T] [([E, F, T, F, E, T, E, E, F, E, E, F, T, T], [F, E, T, F, E, T, E, E, F, E, E, F, T, T]), ([T, F, E, F, E, E, T, E, F, E, E, F, T, T], [T, F, F, E, E, E, T, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2315 (And.intro z_4449 trivial))

theorem z_4454 : le (tf [T, F, E, E, F, T, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, E, T, F, E, T] [([E, F, T, E, F, T, E, E, F, E, T, F, E, T], [E, F, T, F, E, T, E, E, F, E, T, F, E, T]), ([T, F, E, E, F, E, T, E, F, E, T, F, E, T], [T, F, E, F, E, E, T, E, F, E, T, F, E, T]), ([T, F, E, E, F, T, E, E, F, E, E, F, T, T], [T, F, E, F, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4452 (And.intro z_4450 (And.intro z_4453 trivial)))

theorem z_4455 : le (tf [T, E, F, E, F, T, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, F, E, T, F, T, E] [([E, T, F, E, F, T, E, E, F, E, T, F, T, E], [E, T, F, F, E, T, E, E, F, E, T, F, T, E]), ([T, E, F, E, F, E, T, E, F, E, T, F, T, E], [T, F, E, E, F, E, T, E, F, E, T, F, T, E]), ([T, E, F, E, F, T, E, E, F, E, T, F, E, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1963 (And.intro z_4451 (And.intro z_4454 trivial)))

theorem z_4456 : le (tf [T, F, E, E, E, T, F, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, F, T, E, F, E, T] [([E, F, T, E, E, T, F, E, F, T, E, F, E, T], [E, F, T, E, E, T, F, E, F, T, F, E, E, T]), ([T, F, E, E, E, E, F, T, F, T, E, F, E, T], [T, F, E, E, E, F, E, T, F, T, E, F, E, T]), ([T, F, E, E, E, T, F, E, F, E, T, F, E, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3801 (And.intro z_4430 (And.intro z_4454 trivial)))

theorem z_4457 : le (tf [T, E, F, E, E, T, F, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, F, T, E, F, T, E] [([E, T, F, E, E, T, F, E, F, T, E, F, T, E], [E, T, F, E, F, T, E, E, F, T, E, F, T, E]), ([T, E, F, E, E, E, F, T, F, T, E, F, T, E], [T, F, E, E, E, E, F, T, F, T, E, F, T, E]), ([T, E, F, E, E, T, F, E, F, E, T, F, T, E], [T, E, F, E, F, T, E, E, F, E, T, F, T, E]), ([T, E, F, E, E, T, F, E, F, T, E, F, E, T], [T, F, E, E, E, T, F, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3469 (And.intro z_4431 (And.intro z_4455 (And.intro z_4456 trivial))))

theorem z_4458 : le (tf [T, E, E, F, E, T, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, F, T, T, F, E, E] [([E, T, E, F, E, T, F, E, F, T, T, F, E, E], [E, T, F, E, E, T, F, E, F, T, T, F, E, E]), ([T, E, E, F, E, E, F, T, F, T, T, F, E, E], [T, E, F, E, E, E, F, T, F, T, T, F, E, E]), ([T, E, E, F, E, T, F, E, F, T, E, F, T, E], [T, E, F, E, E, T, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3470 (And.intro z_4432 (And.intro z_4457 trivial)))

theorem z_4459 : le (tf [T, E, F, E, E, T, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, F, E, E, F, E, T] [([E, T, F, E, E, T, F, T, F, E, E, F, E, T], [E, T, F, E, F, T, E, T, F, E, E, F, E, T]), ([T, E, F, E, E, T, F, E, F, T, E, F, E, T], [T, F, E, E, E, T, F, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3472 (And.intro z_4456 trivial))

theorem z_4460 : le (tf [T, E, E, F, E, T, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, E, E, F, T, E] [([E, T, E, F, E, T, F, T, F, E, E, F, T, E], [E, T, F, E, E, T, F, T, F, E, E, F, T, E]), ([T, E, E, F, E, T, F, E, F, T, E, F, T, E], [T, E, F, E, E, T, F, E, F, T, E, F, T, E]), ([T, E, E, F, E, T, F, T, F, E, E, F, E, T], [T, E, F, E, E, T, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3473 (And.intro z_4457 (And.intro z_4459 trivial)))

theorem z_4461 : le (tf [E, F, E, F, E, T, F, T, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, E, T, F, T, E, T, F, E, T, E] [([E, F, E, F, E, T, F, E, T, T, F, E, T, E], [F, E, E, F, E, T, F, E, T, T, F, E, T, E]), ([E, F, E, F, E, T, F, T, E, E, F, T, T, E], [F, E, E, F, E, T, F, T, E, E, F, T, T, E]), ([E, F, E, F, E, T, F, T, E, T, F, E, E, T], [F, E, E, F, E, T, F, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1603 (And.intro z_1648 (And.intro z_1649 trivial)))

theorem z_4462 : le (tf [F, E, E, F, T, E, F, T, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, F, T, E, T, E, F, E, T] [([F, E, E, F, E, T, F, T, E, T, E, F, E, T], [F, E, E, F, E, T, F, T, E, T, F, E, E, T]), ([F, E, E, F, T, E, F, E, T, T, E, F, E, T], [F, E, F, E, T, E, F, E, T, T, E, F, E, T]), ([F, E, E, F, T, E, F, T, E, E, T, F, E, T], [F, E, E, F, T, F, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1649 (And.intro z_1614 (And.intro z_2275 trivial)))

theorem z_4463 : le (tf [E, F, E, F, T, E, F, T, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, F, T, E, T, E, F, T, E] [([E, F, E, F, E, T, F, T, E, T, E, F, T, E], [E, F, E, F, E, T, F, T, E, T, F, E, T, E]), ([E, F, E, F, T, E, F, E, T, T, E, F, T, E], [F, E, E, F, T, E, F, E, T, T, E, F, T, E]), ([E, F, E, F, T, E, F, T, E, E, T, F, T, E], [E, F, E, F, T, F, E, T, E, E, T, F, T, E]), ([E, F, E, F, T, E, F, T, E, T, E, F, E, T], [F, E, E, F, T, E, F, T, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4461 (And.intro z_1615 (And.intro z_4436 (And.intro z_4462 trivial))))

theorem z_4464 : le (tf [F, E, T, F, E, E, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, T, F, T, E, F, E, T] [([F, E, E, F, T, E, E, T, F, T, E, F, E, T], [F, E, E, F, T, E, F, T, E, T, E, F, E, T]), ([F, E, T, F, E, E, E, T, F, E, T, F, E, T], [F, E, T, F, E, E, F, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4462 (And.intro z_2276 trivial))

theorem z_4465 : le (tf [E, F, T, F, E, E, E, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, F, T, E, F, T, E] [([E, F, E, F, T, E, E, T, F, T, E, F, T, E], [E, F, E, F, T, E, F, T, E, T, E, F, T, E]), ([E, F, T, F, E, E, E, T, F, E, T, F, T, E], [E, F, T, F, E, E, F, T, E, E, T, F, T, E]), ([E, F, T, F, E, E, E, T, F, T, E, F, E, T], [F, E, T, F, E, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4463 (And.intro z_4437 (And.intro z_4464 trivial)))

theorem z_4466 : le (tf [F, E, T, E, F, E, T, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, F, T, E, F, E, T] [([F, E, E, T, F, E, T, E, F, T, E, F, E, T], [F, E, E, T, F, E, T, E, F, T, F, E, E, T]), ([F, E, T, E, F, E, E, T, F, T, E, F, E, T], [F, E, T, F, E, E, E, T, F, T, E, F, E, T]), ([F, E, T, E, F, E, T, E, F, E, T, F, E, T], [F, E, T, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1697 (And.intro z_4464 (And.intro z_2289 trivial)))

theorem z_4467 : le (tf [E, F, T, E, F, E, T, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, F, T, E, F, T, E] [([E, F, E, T, F, E, T, E, F, T, E, F, T, E], [E, F, E, T, F, E, T, E, F, T, F, E, T, E]), ([E, F, T, E, F, E, E, T, F, T, E, F, T, E], [E, F, T, F, E, E, E, T, F, T, E, F, T, E]), ([E, F, T, E, F, E, T, E, F, E, T, F, T, E], [E, F, T, F, E, E, T, E, F, E, T, F, T, E]), ([E, F, T, E, F, E, T, E, F, T, E, F, E, T], [F, E, T, E, F, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1762 (And.intro z_4465 (And.intro z_4438 (And.intro z_4466 trivial))))

theorem z_4468 : le (tf [T, F, E, F, E, E, E, T, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, T, E, F, E, T] [([E, F, T, F, E, E, E, T, F, T, E, F, E, T], [F, E, T, F, E, E, E, T, F, T, E, F, E, T]), ([T, F, E, F, E, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4464 (And.intro z_4447 trivial))

theorem z_4469 : le (tf [T, F, E, E, F, E, E, T, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, E, F, T, E] [([E, F, T, E, F, E, E, T, F, T, E, F, T, E], [E, F, T, F, E, E, E, T, F, T, E, F, T, E]), ([T, F, E, E, F, E, E, T, F, E, T, F, T, E], [T, F, E, F, E, E, E, T, F, E, T, F, T, E]), ([T, F, E, E, F, E, E, T, F, T, E, F, E, T], [T, F, E, F, E, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4465 (And.intro z_4448 (And.intro z_4468 trivial)))

theorem z_4470 : le (tf [T, F, E, E, F, E, T, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, T, E, F, E, T] [([E, F, T, E, F, E, T, E, F, T, E, F, E, T], [F, E, T, E, F, E, T, E, F, T, E, F, E, T]), ([T, F, E, E, F, E, E, T, F, T, E, F, E, T], [T, F, E, F, E, E, E, T, F, T, E, F, E, T]), ([T, F, E, E, F, E, T, E, F, E, T, F, E, T], [T, F, E, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4466 (And.intro z_4468 (And.intro z_4450 trivial)))

theorem z_4471 : le (tf [T, F, E, E, E, F, T, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, E, F, T, E] [([E, F, T, E, E, F, T, E, F, T, E, F, T, E], [E, F, T, E, F, E, T, E, F, T, E, F, T, E]), ([T, F, E, E, E, F, E, T, F, T, E, F, T, E], [T, F, E, E, F, E, E, T, F, T, E, F, T, E]), ([T, F, E, E, E, F, T, E, F, E, T, F, T, E], [T, F, E, E, F, E, T, E, F, E, T, F, T, E]), ([T, F, E, E, E, F, T, E, F, T, E, F, E, T], [T, F, E, E, F, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4467 (And.intro z_4469 (And.intro z_4451 (And.intro z_4470 trivial))))

theorem z_4472 : le (tf [F, E, T, E, F, E, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, F, T, E, T, F, T, E] [([F, E, E, T, F, E, E, F, T, E, T, F, T, E], [F, E, E, T, F, E, F, E, T, E, T, F, T, E]), ([F, E, T, E, F, E, E, F, E, T, T, F, T, E], [F, E, T, F, E, E, E, F, E, T, T, F, T, E]), ([F, E, T, E, F, E, E, F, T, E, T, F, E, T], [F, E, T, F, E, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3462 (And.intro z_2267 (And.intro z_3266 trivial)))

theorem z_4473 : le (tf [T, F, E, F, E, E, E, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, E, T, T, F, T, E] [([E, F, T, F, E, E, E, F, E, T, T, F, T, E], [F, E, T, F, E, E, E, F, E, T, T, F, T, E]), ([T, F, E, F, E, E, E, F, E, T, T, F, E, T], [T, F, F, E, E, E, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2267 (And.intro z_4441 trivial))

theorem z_4474 : le (tf [T, F, F, E, E, E, E, F, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, T, E, E, F, T, T] [([T, F, F, E, E, E, E, F, E, T, E, F, T, T], [T, F, F, E, E, E, F, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4440 trivial)

theorem z_4475 : le (tf [T, F, E, F, E, E, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, T, E, T, F, E, T] [([E, F, T, F, E, E, E, F, T, E, T, F, E, T], [F, E, T, F, E, E, E, F, T, E, T, F, E, T]), ([T, F, E, F, E, E, E, F, E, T, T, F, E, T], [T, F, F, E, E, E, E, F, E, T, T, F, E, T]), ([T, F, E, F, E, E, E, F, T, E, E, F, T, T], [T, F, F, E, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3266 (And.intro z_4441 (And.intro z_4474 trivial)))

theorem z_4476 : le (tf [T, F, E, E, F, E, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, F, T, E, T, F, T, E] [([E, F, T, E, F, E, E, F, T, E, T, F, T, E], [F, E, T, E, F, E, E, F, T, E, T, F, T, E]), ([T, F, E, E, F, E, E, F, E, T, T, F, T, E], [T, F, E, F, E, E, E, F, E, T, T, F, T, E]), ([T, F, E, E, F, E, E, F, T, E, T, F, E, T], [T, F, E, F, E, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4472 (And.intro z_4473 (And.intro z_4475 trivial)))

theorem z_4477 : le (tf [F, E, T, F, E, E, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, T, F, E, E, E, F, T, T] [([F, E, E, F, T, E, T, F, E, E, E, F, T, T], [F, E, F, E, T, E, T, F, E, E, E, F, T, T]), ([F, E, T, F, E, E, E, F, T, E, E, F, T, T], [F, F, T, E, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2286 (And.intro z_3265 trivial))

theorem z_4478 : le (tf [E, F, T, F, E, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, E, E, T, F, E, T] [([E, F, E, F, T, E, T, F, E, E, T, F, E, T], [F, E, E, F, T, E, T, F, E, E, T, F, E, T]), ([E, F, T, F, E, E, E, F, T, E, T, F, E, T], [F, E, T, F, E, E, E, F, T, E, T, F, E, T]), ([E, F, T, F, E, E, T, F, E, E, E, F, T, T], [F, E, T, F, E, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2287 (And.intro z_3266 (And.intro z_4477 trivial)))

theorem z_4479 : le (tf [T, F, E, F, E, E, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, F, E, E, E, F, T, T] [([E, F, T, F, E, E, T, F, E, E, E, F, T, T], [F, E, T, F, E, E, T, F, E, E, E, F, T, T]), ([T, F, E, F, E, E, E, F, T, E, E, F, T, T], [T, F, F, E, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4477 (And.intro z_4474 trivial))

theorem z_4480 : le (tf [T, F, E, E, F, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, F, E, E, T, F, E, T] [([E, F, T, E, F, E, T, F, E, E, T, F, E, T], [E, F, T, F, E, E, T, F, E, E, T, F, E, T]), ([T, F, E, E, F, E, E, F, T, E, T, F, E, T], [T, F, E, F, E, E, E, F, T, E, T, F, E, T]), ([T, F, E, E, F, E, T, F, E, E, E, F, T, T], [T, F, E, F, E, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4478 (And.intro z_4475 (And.intro z_4479 trivial)))

theorem z_4481 : le (tf [T, E, F, E, F, E, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, T, F, E, E, T, F, T, E] [([E, T, F, E, F, E, T, F, E, E, T, F, T, E], [E, T, F, F, E, E, T, F, E, E, T, F, T, E]), ([T, E, F, E, F, E, E, F, T, E, T, F, T, E], [T, F, E, E, F, E, E, F, T, E, T, F, T, E]), ([T, E, F, E, F, E, T, F, E, E, T, F, E, T], [T, F, E, E, F, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1849 (And.intro z_4476 (And.intro z_4480 trivial)))

theorem z_4482 : le (tf [F, E, E, F, T, T, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, E, E, T, F, E, T] [([F, E, E, F, T, E, F, T, E, E, T, F, E, T], [F, E, E, F, T, F, E, T, E, E, T, F, E, T]), ([F, E, E, F, T, T, F, E, E, E, E, F, T, T], [F, E, F, E, T, T, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2275 (And.intro z_1958 trivial))

theorem z_4483 : le (tf [E, F, T, F, E, T, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, E, E, T, F, E, T] [([E, F, E, F, T, T, F, E, E, E, T, F, E, T], [F, E, E, F, T, T, F, E, E, E, T, F, E, T]), ([E, F, T, F, E, E, F, T, E, E, T, F, E, T], [F, E, T, F, E, E, F, T, E, E, T, F, E, T]), ([E, F, T, F, E, T, F, E, E, E, E, F, T, T], [F, E, T, F, E, T, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4482 (And.intro z_2276 (And.intro z_1960 trivial)))

theorem z_4484 : le (tf [E, F, T, F, T, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, F, E, E, T, F, E, T] [([E, F, T, F, E, T, E, F, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, E, T, F, E, T]), ([E, F, T, F, T, E, E, F, E, E, E, F, T, T], [F, E, T, F, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4483 (And.intro z_2296 trivial))

theorem z_4485 : le (tf [T, F, F, F, E, E, E, E, E, F, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, F, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4486 : le (tf [T, F, F, F, E, E, E, E, E, T, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, T, F, E, T, T] [([T, F, F, F, E, E, E, E, E, E, F, T, T, T], [T, F, F, F, E, E, E, E, E, F, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4485 trivial)

theorem z_4487 : le (tf [T, F, F, F, E, E, E, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, E, E, F, T, T] [([T, F, F, F, E, E, E, E, E, T, E, F, T, T], [T, F, F, F, E, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4486 trivial)

theorem z_4488 : le (tf [T, F, F, E, F, E, E, T, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, E, F, T, T] [([T, F, F, E, F, E, E, E, T, E, E, F, T, T], [T, F, F, F, E, E, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4487 trivial)

theorem z_4489 : le (tf [T, F, F, E, E, F, T, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, E, F, T, T] [([T, F, F, E, E, F, E, T, E, E, E, F, T, T], [T, F, F, E, F, E, E, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4488 trivial)

theorem z_4490 : le (tf [T, F, F, E, E, T, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, E, F, T, T] [([T, F, F, E, E, E, T, F, E, E, E, F, T, T], [T, F, F, E, E, F, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4489 trivial)

theorem z_4491 : le (tf [T, F, E, F, T, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, F, E, E, E, F, T, T] [([E, F, T, F, T, E, E, F, E, E, E, F, T, T], [F, E, T, F, T, E, E, F, E, E, E, F, T, T]), ([T, F, E, F, E, T, E, F, E, E, E, F, T, T], [T, F, F, E, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2296 (And.intro z_4490 trivial))

theorem z_4492 : le (tf [T, F, E, E, T, F, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, F, E, E, T, F, E, T] [([E, F, T, E, T, F, E, F, E, E, T, F, E, T], [E, F, T, F, T, E, E, F, E, E, T, F, E, T]), ([T, F, E, E, E, F, T, F, E, E, T, F, E, T], [T, F, E, E, F, E, T, F, E, E, T, F, E, T]), ([T, F, E, E, T, F, E, F, E, E, E, F, T, T], [T, F, E, F, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4484 (And.intro z_4480 (And.intro z_4491 trivial)))

theorem z_4493 : le (tf [T, E, F, E, T, F, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, F, E, E, T, F, T, E] [([E, T, F, E, T, F, E, F, E, E, T, F, T, E], [E, T, F, E, T, F, F, E, E, E, T, F, T, E]), ([T, E, F, E, E, F, T, F, E, E, T, F, T, E], [T, E, F, E, F, E, T, F, E, E, T, F, T, E]), ([T, E, F, E, T, F, E, F, E, E, T, F, E, T], [T, F, E, E, T, F, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1901 (And.intro z_4481 (And.intro z_4492 trivial)))

theorem z_4494 : le (tf [F, E, E, F, T, T, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, F, E, T, E, F, E, T] [([F, E, E, F, T, E, T, F, E, T, E, F, E, T], [F, E, E, F, T, E, T, F, E, T, F, E, E, T]), ([F, E, E, F, T, T, E, F, E, E, T, F, E, T], [F, E, E, F, T, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1636 (And.intro z_4482 trivial))

theorem z_4495 : le (tf [E, F, T, F, E, E, T, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, E, T, F, E, E, T] [([E, F, E, F, T, E, T, F, E, T, F, E, E, T], [F, E, E, F, T, E, T, F, E, T, F, E, E, T]), ([E, F, T, F, E, E, E, F, T, T, F, E, E, T], [F, E, T, F, E, E, E, F, T, T, F, E, E, T]), ([E, F, T, F, E, E, T, F, E, E, F, T, E, T], [F, E, T, F, E, E, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1636 (And.intro z_1924 (And.intro z_1866 trivial)))

theorem z_4496 : le (tf [E, F, T, F, E, T, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, F, E, T, E, F, E, T] [([E, F, E, F, T, T, E, F, E, T, E, F, E, T], [F, E, E, F, T, T, E, F, E, T, E, F, E, T]), ([E, F, T, F, E, E, T, F, E, T, E, F, E, T], [E, F, T, F, E, E, T, F, E, T, F, E, E, T]), ([E, F, T, F, E, T, E, F, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4494 (And.intro z_4495 (And.intro z_4483 trivial)))

theorem z_4497 : le (tf [E, F, T, F, T, E, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, E, F, T, E, F, E, T] [([E, F, T, F, E, T, E, E, F, T, E, F, E, T], [E, F, T, F, E, T, E, F, E, T, E, F, E, T]), ([E, F, T, F, T, E, E, E, F, E, T, F, E, T], [E, F, T, F, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4496 (And.intro z_4484 trivial))

theorem z_4498 : le (tf [T, F, E, E, T, F, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, T, E, F, E, T] [([E, F, T, E, T, F, E, E, F, T, E, F, E, T], [E, F, T, F, T, E, E, E, F, T, E, F, E, T]), ([T, F, E, E, E, F, T, E, F, T, E, F, E, T], [T, F, E, E, F, E, T, E, F, T, E, F, E, T]), ([T, F, E, E, T, F, E, E, F, E, T, F, E, T], [T, F, E, E, T, F, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4497 (And.intro z_4470 (And.intro z_4492 trivial)))

theorem z_4499 : le (tf [T, E, F, E, T, F, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, E, F, T, E] [([E, T, F, E, T, F, E, E, F, T, E, F, T, E], [E, T, F, E, T, F, E, F, E, T, E, F, T, E]), ([T, E, F, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, E, F, T, E, F, T, E, F, T, E]), ([T, E, F, E, T, F, E, E, F, E, T, F, T, E], [T, E, F, E, T, F, E, F, E, E, T, F, T, E]), ([T, E, F, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, E, T, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1913 (And.intro z_4471 (And.intro z_4493 (And.intro z_4498 trivial))))

theorem z_4500 : le (tf [E, F, T, T, F, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, F, E, T, F, E, T] [([E, F, T, E, F, T, E, E, F, E, T, F, E, T], [E, F, T, F, E, T, E, E, F, E, T, F, E, T]), ([E, F, T, T, F, E, E, E, F, E, E, F, T, T], [F, E, T, T, F, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4452 (And.intro z_2316 trivial))

theorem z_4501 : le (tf [T, F, E, T, F, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, F, E, E, F, T, T] [([E, F, T, T, F, E, E, E, F, E, E, F, T, T], [F, E, T, T, F, E, E, E, F, E, E, F, T, T]), ([T, F, E, E, F, T, E, E, F, E, E, F, T, T], [T, F, E, F, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2316 (And.intro z_4453 trivial))

theorem z_4502 : le (tf [T, F, E, T, E, F, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, F, E, T, F, E, T] [([E, F, T, T, E, F, E, E, F, E, T, F, E, T], [E, F, T, T, F, E, E, E, F, E, T, F, E, T]), ([T, F, E, E, T, F, E, E, F, E, T, F, E, T], [T, F, E, E, T, F, E, F, E, E, T, F, E, T]), ([T, F, E, T, E, F, E, E, F, E, E, F, T, T], [T, F, E, T, F, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4500 (And.intro z_4492 (And.intro z_4501 trivial)))

theorem z_4503 : le (tf [T, E, F, T, E, F, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, F, E, E, F, E, T, F, T, E] [([E, T, F, T, E, F, E, E, F, E, T, F, T, E], [E, T, F, T, F, E, E, E, F, E, T, F, T, E]), ([T, E, F, E, T, F, E, E, F, E, T, F, T, E], [T, E, F, E, T, F, E, F, E, E, T, F, T, E]), ([T, E, F, T, E, F, E, E, F, E, T, F, E, T], [T, F, E, T, E, F, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1967 (And.intro z_4493 (And.intro z_4502 trivial)))

theorem z_4504 : le (tf [E, F, T, T, E, F, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, F, T, E, F, E, T] [([E, F, T, E, T, F, E, E, F, T, E, F, E, T], [E, F, T, F, T, E, E, E, F, T, E, F, E, T]), ([E, F, T, T, E, F, E, E, F, E, T, F, E, T], [E, F, T, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4497 (And.intro z_4500 trivial))

theorem z_4505 : le (tf [T, F, E, T, E, E, F, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, F, T, E, F, E, T] [([E, F, T, T, E, E, F, E, F, T, E, F, E, T], [E, F, T, T, E, F, E, E, F, T, E, F, E, T]), ([T, F, E, E, T, E, F, E, F, T, E, F, E, T], [T, F, E, E, T, F, E, E, F, T, E, F, E, T]), ([T, F, E, T, E, E, F, E, F, E, T, F, E, T], [T, F, E, T, E, F, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4504 (And.intro z_4498 (And.intro z_4502 trivial)))

theorem z_4506 : le (tf [T, E, F, T, E, E, F, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, F, T, E, F, T, E] [([E, T, F, T, E, E, F, E, F, T, E, F, T, E], [E, T, F, T, E, F, E, E, F, T, E, F, T, E]), ([T, E, F, E, T, E, F, E, F, T, E, F, T, E], [T, E, F, E, T, F, E, E, F, T, E, F, T, E]), ([T, E, F, T, E, E, F, E, F, E, T, F, T, E], [T, E, F, T, E, F, E, E, F, E, T, F, T, E]), ([T, E, F, T, E, E, F, E, F, T, E, F, E, T], [T, F, E, T, E, E, F, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1970 (And.intro z_4499 (And.intro z_4503 (And.intro z_4505 trivial))))

theorem z_4507 : le (tf [T, E, E, T, F, E, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, F, T, T, F, E, E] [([E, T, E, T, F, E, F, E, F, T, T, F, E, E], [E, T, F, T, E, E, F, E, F, T, T, F, E, E]), ([T, E, E, E, F, T, F, E, F, T, T, F, E, E], [T, E, E, F, E, T, F, E, F, T, T, F, E, E]), ([T, E, E, T, F, E, F, E, F, T, E, F, T, E], [T, E, F, T, E, E, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1971 (And.intro z_4458 (And.intro z_4506 trivial)))

theorem z_4508 : le (tf [F, E, T, E, E, F, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, T, F, E, E, F, E, T] [([F, E, E, T, E, F, T, T, F, E, E, F, E, T], [F, E, E, T, F, E, T, T, F, E, E, F, E, T]), ([F, E, T, E, E, F, T, E, F, T, E, F, E, T], [F, E, T, E, F, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1701 (And.intro z_4466 trivial))

theorem z_4509 : le (tf [E, F, T, E, T, F, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, T, F, E, E, F, E, T] [([E, F, E, T, T, F, E, T, F, E, E, F, E, T], [F, E, E, T, T, F, E, T, F, E, E, F, E, T]), ([E, F, T, E, E, F, T, T, F, E, E, F, E, T], [F, E, T, E, E, F, T, T, F, E, E, F, E, T]), ([E, F, T, E, T, F, E, E, F, T, E, F, E, T], [E, F, T, F, T, E, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1739 (And.intro z_4508 (And.intro z_4497 trivial)))

theorem z_4510 : le (tf [F, E, E, F, T, T, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, F, E, E, F, E, T] [([F, E, E, F, T, E, T, T, F, E, E, F, E, T], [F, E, E, F, T, E, T, T, F, E, F, E, E, T]), ([F, E, E, F, T, T, E, E, F, T, E, F, E, T], [F, E, E, F, T, T, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1640 (And.intro z_4494 trivial))

theorem z_4511 : le (tf [E, F, T, F, E, T, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, F, E, E, F, E, T] [([E, F, E, F, T, T, E, T, F, E, E, F, E, T], [F, E, E, F, T, T, E, T, F, E, E, F, E, T]), ([E, F, T, F, E, E, T, T, F, E, E, F, E, T], [F, E, T, F, E, E, T, T, F, E, E, F, E, T]), ([E, F, T, F, E, T, E, E, F, T, E, F, E, T], [E, F, T, F, E, T, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4510 (And.intro z_1868 (And.intro z_4496 trivial)))

theorem z_4512 : le (tf [T, F, F, F, E, E, E, E, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, T, T, F, E, T] [([T, F, F, F, E, E, E, E, E, T, E, F, T, T], [T, F, F, F, E, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4486 trivial)

theorem z_4513 : le (tf [T, F, F, E, F, E, E, E, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, E, T, F, E, T] [([T, F, F, E, F, E, E, E, E, T, T, F, E, T], [T, F, F, F, E, E, E, E, E, T, T, F, E, T]), ([T, F, F, E, F, E, E, E, T, E, E, F, T, T], [T, F, F, F, E, E, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4512 (And.intro z_4487 trivial))

theorem z_4514 : le (tf [T, F, F, E, E, F, E, E, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, T, E, F, E, T] [([T, F, F, E, E, F, E, E, T, E, T, F, E, T], [T, F, F, E, F, E, E, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4513 trivial)

theorem z_4515 : le (tf [T, F, F, E, E, F, E, T, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, T, F, E, T] [([T, F, F, E, E, F, E, E, T, E, T, F, E, T], [T, F, F, E, F, E, E, E, T, E, T, F, E, T]), ([T, F, F, E, E, F, E, T, E, E, E, F, T, T], [T, F, F, E, F, E, E, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4513 (And.intro z_4488 trivial))

theorem z_4516 : le (tf [T, F, F, E, E, E, F, T, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, E, T, E, F, E, T] [([T, F, F, E, E, E, F, E, T, T, E, F, E, T], [T, F, F, E, E, F, E, E, T, T, E, F, E, T]), ([T, F, F, E, E, E, F, T, E, E, T, F, E, T], [T, F, F, E, E, F, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4514 (And.intro z_4515 trivial))

theorem z_4517 : le (tf [T, F, F, E, E, F, E, E, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, T, T, F, E, T] [([T, F, F, E, E, F, E, E, E, T, E, F, T, T], [T, F, F, E, F, E, E, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4444 trivial)

theorem z_4518 : le (tf [T, F, F, E, E, E, F, E, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, T, F, E, T] [([T, F, F, E, E, E, F, E, E, T, T, F, E, T], [T, F, F, E, E, F, E, E, E, T, T, F, E, T]), ([T, F, F, E, E, E, F, E, T, E, E, F, T, T], [T, F, F, E, E, F, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4517 (And.intro z_4445 trivial))

theorem z_4519 : le (tf [T, F, F, E, E, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, T, F, E, T] [([T, F, F, E, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, E, F, E, T, E, T, F, E, T]), ([T, F, F, E, E, E, T, F, E, E, E, F, T, T], [T, F, F, E, E, F, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4518 (And.intro z_4489 trivial))

theorem z_4520 : le (tf [T, F, F, E, E, E, T, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, T, E, F, E, T] [([T, F, F, E, E, E, E, T, F, T, E, F, E, T], [T, F, F, E, E, E, F, T, E, T, E, F, E, T]), ([T, F, F, E, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4516 (And.intro z_4519 trivial))

theorem z_4521 : le (tf [T, F, E, F, E, E, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, T, F, E, E, F, E, T] [([E, F, T, F, E, E, T, T, F, E, E, F, E, T], [F, E, T, F, E, E, T, T, F, E, E, F, E, T]), ([T, F, E, F, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1868 (And.intro z_4520 trivial))

theorem z_4522 : le (tf [T, F, F, E, E, T, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, E, T, F, E, T] [([T, F, F, E, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, E, T, F, E, E, T, F, E, T]), ([T, F, F, E, E, T, E, E, F, E, E, F, T, T], [T, F, F, E, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4519 (And.intro z_4490 trivial))

theorem z_4523 : le (tf [T, F, E, F, E, T, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, F, T, E, F, E, T] [([E, F, T, F, E, T, E, E, F, T, E, F, E, T], [E, F, T, F, E, T, E, F, E, T, E, F, E, T]), ([T, F, E, F, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, E, T, E, F, T, E, F, E, T]), ([T, F, E, F, E, T, E, E, F, E, T, F, E, T], [T, F, F, E, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4496 (And.intro z_4520 (And.intro z_4522 trivial)))

theorem z_4524 : le (tf [T, F, E, E, F, T, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, T, F, E, E, F, E, T] [([E, F, T, E, F, T, E, T, F, E, E, F, E, T], [E, F, T, F, E, T, E, T, F, E, E, F, E, T]), ([T, F, E, E, F, E, T, T, F, E, E, F, E, T], [T, F, E, F, E, E, T, T, F, E, E, F, E, T]), ([T, F, E, E, F, T, E, E, F, T, E, F, E, T], [T, F, E, F, E, T, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4511 (And.intro z_4521 (And.intro z_4523 trivial)))

theorem z_4525 : le (tf [T, F, E, E, T, E, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, T, F, E, E, F, E, T] [([E, F, T, E, T, E, F, T, F, E, E, F, E, T], [E, F, T, E, T, F, E, T, F, E, E, F, E, T]), ([T, F, E, E, E, T, F, T, F, E, E, F, E, T], [T, F, E, E, F, T, E, T, F, E, E, F, E, T]), ([T, F, E, E, T, E, F, E, F, T, E, F, E, T], [T, F, E, E, T, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4509 (And.intro z_4524 (And.intro z_4498 trivial)))

theorem z_4526 : le (tf [T, E, F, T, E, E, F, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, F, E, E, F, E, T] [([E, T, F, T, E, E, F, T, F, E, E, F, E, T], [E, T, F, T, E, F, E, T, F, E, E, F, E, T]), ([T, E, F, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, E, T, E, F, T, F, E, E, F, E, T]), ([T, E, F, T, E, E, F, E, F, T, E, F, E, T], [T, F, E, T, E, E, F, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1972 (And.intro z_4525 (And.intro z_4505 trivial)))

theorem z_4527 : le (tf [T, E, E, T, F, E, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, E, E, F, T, E] [([E, T, E, T, F, E, F, T, F, E, E, F, T, E], [E, T, F, T, E, E, F, T, F, E, E, F, T, E]), ([T, E, E, E, F, T, F, T, F, E, E, F, T, E], [T, E, E, F, E, T, F, T, F, E, E, F, T, E]), ([T, E, E, T, F, E, F, E, F, T, E, F, T, E], [T, E, F, T, E, E, F, E, F, T, E, F, T, E]), ([T, E, E, T, F, E, F, T, F, E, E, F, E, T], [T, E, F, T, E, E, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1973 (And.intro z_4460 (And.intro z_4506 (And.intro z_4526 trivial))))

theorem z_4528 : le (tf [T, E, E, T, F, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, F, E, E, E, E, F, T] [([E, T, E, T, F, T, F, F, E, E, E, E, F, T], [E, T, F, T, E, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1976 trivial)

theorem z_4529 : le (tf [E, E, T, T, F, T, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4530 : le (tf [E, E, T, T, F, T, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, E, F, E, T, E] [([E, E, T, T, F, T, F, F, E, E, F, E, E, T], [E, E, T, T, F, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4529 trivial)

theorem z_4531 : le (tf [E, E, T, T, F, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, E, T, F, E, E] [([E, E, T, T, F, T, F, F, E, E, E, F, T, E], [E, E, T, T, F, T, F, F, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4530 trivial)

theorem z_4532 : le (tf [E, E, T, T, F, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, T, E, E, F, E] [([E, E, T, T, F, T, F, F, E, E, T, E, F, E], [E, E, T, T, F, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4531 trivial)

theorem z_4533 : le (tf [E, E, T, T, F, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, T, E, E, E, E, F] [([E, E, T, T, F, T, F, F, E, T, E, E, E, F], [E, E, T, T, F, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4532 trivial)

theorem z_4534 : le (tf [E, T, F, T, E, E, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, T, F, E, E, E, F] [([E, T, F, E, T, E, F, T, T, F, E, E, E, F], [E, T, F, E, T, E, F, T, T, F, E, E, F, E]), ([E, T, F, T, E, E, F, T, E, F, T, E, E, F], [E, T, F, T, E, E, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2120 (And.intro z_3853 trivial))

theorem z_4535 : le (tf [E, T, F, T, E, T, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, E, F, T, E, E, F] [([E, T, F, E, T, T, F, E, E, F, T, E, E, F], [E, T, F, E, T, T, F, E, E, F, T, E, F, E]), ([E, T, F, T, E, E, F, T, E, F, T, E, E, F], [E, T, F, T, E, E, F, T, E, F, T, E, F, E]), ([E, T, F, T, E, T, F, E, E, F, E, T, E, F], [E, T, F, T, E, T, F, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2121 (And.intro z_3853 (And.intro z_2035 trivial)))

theorem z_4536 : le (tf [E, T, E, T, F, T, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, T, F, E, T, F, E, E, E, F] [([E, E, T, T, F, T, F, E, T, F, E, E, E, F], [E, E, T, T, F, T, F, F, T, E, E, E, E, F]), ([E, T, E, T, F, E, F, T, T, F, E, E, E, F], [E, T, F, T, E, E, F, T, T, F, E, E, E, F]), ([E, T, E, T, F, T, F, E, E, F, T, E, E, F], [E, T, F, T, E, T, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4533 (And.intro z_4534 (And.intro z_4535 trivial)))

theorem z_4537 : le (tf [F, E, E, F, E, T, T, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, T, T, E, F, E] [([F, E, E, F, E, T, E, F, T, T, T, E, F, E], [F, E, E, F, E, T, F, E, T, T, T, E, F, E]), ([F, E, E, F, E, T, T, F, E, T, E, T, F, E], [F, E, E, F, E, T, T, F, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2091 (And.intro z_1985 trivial))

theorem z_4538 : le (tf [F, E, E, F, E, T, T, F, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, T, E, T, E, E, F] [([F, E, E, F, E, T, T, F, E, T, T, E, E, F], [F, E, E, F, E, T, T, F, E, T, T, E, F, E]), ([F, E, E, F, E, T, T, F, T, E, E, T, E, F], [F, E, E, F, E, T, T, F, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4537 (And.intro z_1986 trivial))

theorem z_4539 : le (tf [F, E, E, F, E, T, T, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, T, E, F, T, E, E, F] [([F, E, E, F, E, T, T, E, T, F, T, E, E, F], [F, E, E, F, E, T, T, F, T, E, T, E, E, F]), ([F, E, E, F, E, T, T, T, E, F, E, T, E, F], [F, E, E, F, E, T, T, T, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4538 (And.intro z_1987 trivial))

theorem z_4540 : le (tf [F, E, E, E, F, T, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, T, F, E, E, E, F] [([F, E, E, E, F, T, T, T, E, F, T, E, E, F], [F, E, E, F, E, T, T, T, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4539 trivial)

theorem z_4541 : le (tf [E, F, E, T, F, E, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, F, E, T, E, E, F] [([E, F, E, E, F, T, T, T, F, E, T, E, E, F], [E, F, E, E, F, T, T, T, F, E, T, E, F, E]), ([E, F, E, T, F, E, T, E, F, T, T, E, E, F], [E, F, E, T, F, E, T, E, F, T, T, E, F, E]), ([E, F, E, T, F, E, T, T, F, E, E, T, E, F], [E, F, E, T, F, E, T, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3163 (And.intro z_2101 (And.intro z_2005 trivial)))

theorem z_4542 : le (tf [E, F, E, T, F, E, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, T, F, E, E, E, F] [([E, F, E, E, F, T, T, T, T, F, E, E, E, F], [F, E, E, E, F, T, T, T, T, F, E, E, E, F]), ([E, F, E, T, F, E, T, T, E, F, T, E, E, F], [E, F, E, T, F, E, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4540 (And.intro z_4541 trivial))

theorem z_4543 : le (tf [E, E, F, T, F, T, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, F, T, E, T, T, F, E, E, E, F] [([E, E, F, T, F, E, T, T, T, F, E, E, E, F], [E, F, E, T, F, E, T, T, T, F, E, E, E, F]), ([E, E, F, T, F, T, E, T, E, F, T, E, E, F], [E, E, F, T, F, T, E, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4542 (And.intro z_3167 trivial))

theorem z_4544 : le (tf [E, T, F, E, E, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, T, F, E, E, E, F] [([E, E, F, T, E, T, F, T, T, F, E, E, E, F], [E, E, F, T, F, T, E, T, T, F, E, E, E, F]), ([E, T, F, E, E, T, F, T, E, F, T, E, E, F], [E, T, F, E, E, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4543 (And.intro z_3171 trivial))

theorem z_4545 : le (tf [E, T, F, E, E, T, F, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, F, E, T, E, E, F] [([E, E, F, T, E, T, F, T, F, E, T, E, E, F], [E, E, F, T, E, T, F, T, F, E, T, E, F, E]), ([E, T, F, E, E, T, F, E, F, T, T, E, E, F], [E, T, F, E, E, T, F, E, F, T, T, E, F, E]), ([E, T, F, E, E, T, F, T, F, E, E, T, E, F], [E, T, F, E, E, T, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3493 (And.intro z_3496 (And.intro z_3170 trivial)))

theorem z_4546 : le (tf [T, F, E, E, E, E, F, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, T, E, E, F] [([E, F, T, E, E, E, F, T, F, T, T, E, E, F], [E, F, T, E, E, E, F, T, F, T, T, E, F, E]), ([T, F, E, E, E, E, F, T, F, T, E, T, E, F], [T, F, E, E, E, F, E, T, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3810 (And.intro z_3969 trivial))

theorem z_4547 : le (tf [F, E, E, F, T, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, F, E, E, T, T, E, F] [([F, E, E, F, E, T, T, F, E, E, T, T, E, F], [F, E, E, F, E, T, T, F, E, E, T, T, F, E]), ([F, E, E, F, T, E, E, F, T, E, T, T, E, F], [F, E, E, F, T, E, E, F, T, E, T, T, F, E]), ([F, E, E, F, T, E, T, F, E, E, T, E, T, F], [F, E, E, F, T, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_889 (And.intro z_923 (And.intro z_826 trivial)))

theorem z_4548 : le (tf [F, E, E, F, T, T, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, F, E, T, T, E, F] [([F, E, E, F, T, E, T, E, F, E, T, T, E, F], [F, E, E, F, T, E, T, F, E, E, T, T, E, F]), ([F, E, E, F, T, T, E, E, F, E, T, E, T, F], [F, E, E, F, T, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4547 (And.intro z_3132 trivial))

theorem z_4549 : le (tf [E, F, T, F, E, T, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, F, E, T, T, E, F] [([E, F, E, F, T, T, E, E, F, E, T, T, E, F], [F, E, E, F, T, T, E, E, F, E, T, T, E, F]), ([E, F, T, F, E, E, T, E, F, E, T, T, E, F], [E, F, T, F, E, E, T, E, F, E, T, T, F, E]), ([E, F, T, F, E, T, E, E, F, E, T, E, T, F], [E, F, T, F, E, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4548 (And.intro z_930 (And.intro z_3133 trivial)))

theorem z_4550 : le (tf [T, F, F, E, E, E, E, F, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, T, T, T, E, F] [([T, F, F, E, E, E, E, F, E, T, T, E, T, F], [T, F, F, E, E, E, E, F, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3907 trivial)

theorem z_4551 : le (tf [T, F, F, E, E, E, E, T, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, E, T, T, E, F] [([T, F, F, E, E, E, E, E, F, T, T, T, E, F], [T, F, F, E, E, E, E, F, E, T, T, T, E, F]), ([T, F, F, E, E, E, E, T, F, E, T, E, T, F], [T, F, F, E, E, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4550 (And.intro z_3916 trivial))

theorem z_4552 : le (tf [T, F, E, F, E, E, T, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, T, T, E, F] [([E, F, T, F, E, E, T, E, F, E, T, T, E, F], [E, F, T, F, E, E, T, E, F, E, T, T, F, E]), ([T, F, E, F, E, E, E, T, F, E, T, T, E, F], [T, F, F, E, E, E, E, T, F, E, T, T, E, F]), ([T, F, E, F, E, E, T, E, F, E, T, E, T, F], [T, F, E, F, E, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_930 (And.intro z_4551 (And.intro z_4291 trivial)))

theorem z_4553 : le (tf [T, F, E, E, F, T, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, E, T, T, E, F] [([E, F, T, E, F, T, E, E, F, E, T, T, E, F], [E, F, T, F, E, T, E, E, F, E, T, T, E, F]), ([T, F, E, E, F, E, T, E, F, E, T, T, E, F], [T, F, E, F, E, E, T, E, F, E, T, T, E, F]), ([T, F, E, E, F, T, E, E, F, E, T, E, T, F], [T, F, E, E, F, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4549 (And.intro z_4552 (And.intro z_4294 trivial)))

theorem z_4554 : le (tf [T, F, E, E, E, T, F, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, F, T, E, T, E, F] [([E, F, T, E, E, T, F, E, F, T, E, T, E, F], [E, F, T, E, E, T, F, E, F, T, E, T, F, E]), ([T, F, E, E, E, E, F, T, F, T, E, T, E, F], [T, F, E, E, E, F, E, T, F, T, E, T, E, F]), ([T, F, E, E, E, T, F, E, F, E, T, T, E, F], [T, F, E, E, F, T, E, E, F, E, T, T, E, F]), ([T, F, E, E, E, T, F, E, F, T, E, E, T, F], [T, F, E, E, E, T, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2795 (And.intro z_3969 (And.intro z_4553 (And.intro z_4298 trivial))))

theorem z_4555 : le (tf [T, E, F, E, E, T, F, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, F, T, T, E, E, F] [([E, T, F, E, E, T, F, E, F, T, T, E, E, F], [E, T, F, E, E, T, F, E, F, T, T, E, F, E]), ([T, E, F, E, E, E, F, T, F, T, T, E, E, F], [T, F, E, E, E, E, F, T, F, T, T, E, E, F]), ([T, E, F, E, E, T, F, E, F, T, E, T, E, F], [T, F, E, E, E, T, F, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3496 (And.intro z_4546 (And.intro z_4554 trivial)))

theorem z_4556 : le (tf [T, E, F, E, E, T, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, F, E, E, T, E, F] [([E, T, F, E, E, T, F, T, F, E, E, T, E, F], [E, T, F, E, E, T, F, T, F, E, E, T, F, E]), ([T, E, F, E, E, T, F, E, F, T, E, T, E, F], [T, F, E, E, E, T, F, E, F, T, E, T, E, F]), ([T, E, F, E, E, T, F, T, F, E, E, E, T, F], [T, E, F, E, E, T, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3170 (And.intro z_4554 (And.intro z_4302 trivial)))

theorem z_4557 : le (tf [T, E, E, F, E, T, F, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, E, T, E, E, F] [([E, T, E, F, E, T, F, T, F, E, T, E, E, F], [E, T, F, E, E, T, F, T, F, E, T, E, E, F]), ([T, E, E, F, E, T, F, E, F, T, T, E, E, F], [T, E, F, E, E, T, F, E, F, T, T, E, E, F]), ([T, E, E, F, E, T, F, T, F, E, E, T, E, F], [T, E, F, E, E, T, F, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4545 (And.intro z_4555 (And.intro z_4556 trivial)))

theorem z_4558 : le (tf [T, E, E, F, E, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, T, F, E, E, E, F] [([E, T, E, F, E, T, F, T, T, F, E, E, E, F], [E, T, F, E, E, T, F, T, T, F, E, E, E, F]), ([T, E, E, F, E, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4544 (And.intro z_4557 trivial))

theorem z_4559 : le (tf [E, T, F, E, T, F, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, F, E, T, E, E, F] [([E, E, F, T, T, F, E, T, F, E, T, E, E, F], [E, E, F, T, T, F, E, T, F, E, T, E, F, E]), ([E, T, F, E, E, F, T, T, F, E, T, E, E, F], [E, T, F, E, E, F, T, T, F, E, T, E, F, E]), ([E, T, F, E, T, F, E, E, F, T, T, E, E, F], [E, T, F, E, T, F, E, E, F, T, T, E, F, E]), ([E, T, F, E, T, F, E, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3050 (And.intro z_2110 (And.intro z_3051 (And.intro z_2015 trivial))))

theorem z_4560 : le (tf [E, T, F, T, E, E, F, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, F, E, T, E, E, F] [([E, T, F, E, T, E, F, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, T, E, E, F, E, F, T, T, E, E, F], [E, T, F, T, E, E, F, E, F, T, T, E, F, E]), ([E, T, F, T, E, E, F, T, F, E, E, T, E, F], [E, T, F, T, E, E, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4559 (And.intro z_3724 (And.intro z_2027 trivial)))

theorem z_4561 : le (tf [T, F, E, F, E, E, E, T, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, T, E, T, E, F] [([E, F, T, F, E, E, E, T, F, T, E, T, E, F], [E, F, T, F, E, E, E, T, F, T, E, T, F, E]), ([T, F, E, F, E, E, E, T, F, E, T, T, E, F], [T, F, F, E, E, E, E, T, F, E, T, T, E, F]), ([T, F, E, F, E, E, E, T, F, T, E, E, T, F], [T, F, F, E, E, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_920 (And.intro z_4551 (And.intro z_3917 trivial)))

theorem z_4562 : le (tf [T, F, E, E, F, E, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, T, E, E, F] [([E, F, T, E, F, E, E, T, F, T, T, E, E, F], [E, F, T, E, F, E, E, T, F, T, T, E, F, E]), ([T, F, E, E, F, E, E, T, F, T, E, T, E, F], [T, F, E, F, E, E, E, T, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3113 (And.intro z_4561 trivial))

theorem z_4563 : le (tf [T, F, E, E, F, E, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, T, E, T, E, F] [([E, F, T, E, F, E, T, E, F, T, E, T, E, F], [E, F, T, F, E, E, T, E, F, T, E, T, E, F]), ([T, F, E, E, F, E, E, T, F, T, E, T, E, F], [T, F, E, F, E, E, E, T, F, T, E, T, E, F]), ([T, F, E, E, F, E, T, E, F, E, T, T, E, F], [T, F, E, F, E, E, T, E, F, E, T, T, E, F]), ([T, F, E, E, F, E, T, E, F, T, E, E, T, F], [T, F, E, E, F, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3926 (And.intro z_4561 (And.intro z_4552 (And.intro z_4348 trivial))))

theorem z_4564 : le (tf [T, F, E, E, E, F, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, T, E, E, F] [([E, F, T, E, E, F, T, E, F, T, T, E, E, F], [E, F, T, E, E, F, T, E, F, T, T, E, F, E]), ([T, F, E, E, E, F, E, T, F, T, T, E, E, F], [T, F, E, E, F, E, E, T, F, T, T, E, E, F]), ([T, F, E, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, F, E, T, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3114 (And.intro z_4562 (And.intro z_4563 trivial)))

theorem z_4565 : le (tf [E, F, T, E, T, F, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, F, E, E, E, T, T, E, F] [([E, F, E, T, T, F, F, E, E, E, T, T, E, F], [E, F, E, T, T, F, F, E, E, E, T, T, F, E]), ([E, F, T, E, T, F, F, E, E, E, T, E, T, F], [E, F, T, E, T, F, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2009 (And.intro z_857 trivial))

theorem z_4566 : le (tf [F, E, T, F, E, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, T, E, T, T, E, F] [([F, E, E, F, T, E, E, F, T, E, T, T, E, F], [F, E, E, F, T, E, E, F, T, E, T, T, F, E]), ([F, E, T, F, E, E, E, F, E, T, T, T, E, F], [F, E, T, F, E, E, E, F, E, T, T, T, F, E]), ([F, E, T, F, E, E, E, F, T, E, T, E, T, F], [F, E, T, F, E, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_923 (And.intro z_939 (And.intro z_725 trivial)))

theorem z_4567 : le (tf [E, F, T, F, E, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, E, E, T, T, E, F] [([E, F, E, F, T, E, T, F, E, E, T, T, E, F], [F, E, E, F, T, E, T, F, E, E, T, T, E, F]), ([E, F, T, F, E, E, E, F, T, E, T, T, E, F], [F, E, T, F, E, E, E, F, T, E, T, T, E, F]), ([E, F, T, F, E, E, T, F, E, E, T, E, T, F], [E, F, T, F, E, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4547 (And.intro z_4566 (And.intro z_831 trivial)))

theorem z_4568 : le (tf [T, F, E, F, E, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, T, E, T, T, E, F] [([E, F, T, F, E, E, E, F, T, E, T, T, E, F], [F, E, T, F, E, E, E, F, T, E, T, T, E, F]), ([T, F, E, F, E, E, E, F, E, T, T, T, E, F], [T, F, F, E, E, E, E, F, E, T, T, T, E, F]), ([T, F, E, F, E, E, E, F, T, E, T, E, T, F], [T, F, E, F, E, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4566 (And.intro z_4550 (And.intro z_4349 trivial)))

theorem z_4569 : le (tf [T, F, E, E, F, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, F, E, E, T, T, E, F] [([E, F, T, E, F, E, T, F, E, E, T, T, E, F], [E, F, T, F, E, E, T, F, E, E, T, T, E, F]), ([T, F, E, E, F, E, E, F, T, E, T, T, E, F], [T, F, E, F, E, E, E, F, T, E, T, T, E, F]), ([T, F, E, E, F, E, T, F, E, E, T, E, T, F], [T, F, E, E, F, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4567 (And.intro z_4568 (And.intro z_4351 trivial)))

theorem z_4570 : le (tf [T, F, E, E, T, F, E, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, F, E, E, T, T, E, F] [([E, F, T, E, T, F, E, F, E, E, T, T, E, F], [E, F, T, E, T, F, F, E, E, E, T, T, E, F]), ([T, F, E, E, E, F, T, F, E, E, T, T, E, F], [T, F, E, E, F, E, T, F, E, E, T, T, E, F]), ([T, F, E, E, T, F, E, F, E, E, T, E, T, F], [T, F, E, E, T, F, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4565 (And.intro z_4569 (And.intro z_4364 trivial)))

theorem z_4571 : le (tf [T, F, E, E, T, F, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, T, E, T, E, F] [([E, F, T, E, T, F, E, E, F, T, E, T, E, F], [E, F, T, E, T, F, E, E, F, T, E, T, F, E]), ([T, F, E, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, F, E, T, E, F, T, E, T, E, F]), ([T, F, E, E, T, F, E, E, F, E, T, T, E, F], [T, F, E, E, T, F, E, F, E, E, T, T, E, F]), ([T, F, E, E, T, F, E, E, F, T, E, E, T, F], [T, F, E, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_953 (And.intro z_4563 (And.intro z_4570 (And.intro z_4372 trivial))))

theorem z_4572 : le (tf [T, E, F, E, T, F, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, T, E, E, F] [([E, T, F, E, T, F, E, E, F, T, T, E, E, F], [E, T, F, E, T, F, E, E, F, T, T, E, F, E]), ([T, E, F, E, E, F, T, E, F, T, T, E, E, F], [T, F, E, E, E, F, T, E, F, T, T, E, E, F]), ([T, E, F, E, T, F, E, E, F, T, E, T, E, F], [T, F, E, E, T, F, E, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 (And.intro z_4564 (And.intro z_4571 trivial)))

theorem z_4573 : le (tf [E, F, T, T, F, E, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, F, E, T, T, E, F] [([E, F, T, E, F, T, E, E, F, E, T, T, E, F], [E, F, T, F, E, T, E, E, F, E, T, T, E, F]), ([E, F, T, T, F, E, E, E, F, E, T, E, T, F], [E, F, T, T, F, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4549 (And.intro z_4374 trivial))

theorem z_4574 : le (tf [E, F, T, T, E, F, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, F, T, E, T, E, F] [([E, F, T, E, T, F, E, E, F, T, E, T, E, F], [E, F, T, E, T, F, E, E, F, T, E, T, F, E]), ([E, F, T, T, E, F, E, E, F, E, T, T, E, F], [E, F, T, T, F, E, E, E, F, E, T, T, E, F]), ([E, F, T, T, E, F, E, E, F, T, E, E, T, F], [E, F, T, T, E, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_953 (And.intro z_4573 (And.intro z_4376 trivial)))

theorem z_4575 : le (tf [T, F, E, T, E, F, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, F, E, T, T, E, F] [([E, F, T, T, E, F, E, E, F, E, T, T, E, F], [E, F, T, T, F, E, E, E, F, E, T, T, E, F]), ([T, F, E, E, T, F, E, E, F, E, T, T, E, F], [T, F, E, E, T, F, E, F, E, E, T, T, E, F]), ([T, F, E, T, E, F, E, E, F, E, T, E, T, F], [T, F, E, T, E, F, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4573 (And.intro z_4570 (And.intro z_4379 trivial)))

theorem z_4576 : le (tf [T, F, E, T, E, E, F, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, F, T, E, T, E, F] [([E, F, T, T, E, E, F, E, F, T, E, T, E, F], [E, F, T, T, E, F, E, E, F, T, E, T, E, F]), ([T, F, E, E, T, E, F, E, F, T, E, T, E, F], [T, F, E, E, T, F, E, E, F, T, E, T, E, F]), ([T, F, E, T, E, E, F, E, F, E, T, T, E, F], [T, F, E, T, E, F, E, E, F, E, T, T, E, F]), ([T, F, E, T, E, E, F, E, F, T, E, E, T, F], [T, F, E, T, E, E, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4574 (And.intro z_4571 (And.intro z_4575 (And.intro z_4381 trivial))))

theorem z_4577 : le (tf [T, E, F, T, E, E, F, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, F, T, T, E, E, F] [([E, T, F, T, E, E, F, E, F, T, T, E, E, F], [E, T, F, T, E, E, F, E, F, T, T, E, F, E]), ([T, E, F, E, T, E, F, E, F, T, T, E, E, F], [T, E, F, E, T, F, E, E, F, T, T, E, E, F]), ([T, E, F, T, E, E, F, E, F, T, E, T, E, F], [T, F, E, T, E, E, F, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3724 (And.intro z_4572 (And.intro z_4576 trivial)))

theorem z_4578 : le (tf [T, F, E, E, F, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, T, F, E, E, E, T, F] [([E, F, T, E, F, E, T, T, F, E, E, E, T, F], [E, F, T, F, E, E, T, T, F, E, E, E, T, F]), ([T, F, E, E, F, E, T, E, F, T, E, E, T, F], [T, F, E, E, F, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4130 (And.intro z_4348 trivial))

theorem z_4579 : le (tf [T, F, E, E, E, F, T, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, F, E, E, T, E, F] [([E, F, T, E, E, F, T, T, F, E, E, T, E, F], [E, F, T, E, E, F, T, T, F, E, E, T, F, E]), ([T, F, E, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, F, E, T, E, F, T, E, T, E, F]), ([T, F, E, E, E, F, T, T, F, E, E, E, T, F], [T, F, E, E, F, E, T, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_934 (And.intro z_4563 (And.intro z_4578 trivial)))

theorem z_4580 : le (tf [T, F, E, E, T, F, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, T, F, E, E, E, T, F] [([E, F, T, E, T, F, E, T, F, E, E, E, T, F], [E, F, T, E, T, F, E, T, F, E, E, F, T, E]), ([T, F, E, E, E, F, T, T, F, E, E, E, T, F], [T, F, E, E, F, E, T, T, F, E, E, E, T, F]), ([T, F, E, E, T, F, E, E, F, T, E, E, T, F], [T, F, E, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_867 (And.intro z_4578 (And.intro z_4372 trivial)))

theorem z_4581 : le (tf [T, E, F, E, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, F, E, E, T, E, F] [([E, T, F, E, T, F, E, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, F, E]), ([T, E, F, E, E, F, T, T, F, E, E, T, E, F], [T, F, E, E, E, F, T, T, F, E, E, T, E, F]), ([T, E, F, E, T, F, E, E, F, T, E, T, E, F], [T, F, E, E, T, F, E, E, F, T, E, T, E, F]), ([T, E, F, E, T, F, E, T, F, E, E, E, T, F], [T, F, E, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2015 (And.intro z_4579 (And.intro z_4571 (And.intro z_4580 trivial))))

theorem z_4582 : le (tf [T, E, F, T, E, E, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, F, E, E, T, E, F] [([E, T, F, T, E, E, F, T, F, E, E, T, E, F], [E, T, F, T, E, E, F, T, F, E, E, T, F, E]), ([T, E, F, E, T, E, F, T, F, E, E, T, E, F], [T, E, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, E, F, T, E, E, F, E, F, T, E, T, E, F], [T, F, E, T, E, E, F, E, F, T, E, T, E, F]), ([T, E, F, T, E, E, F, T, F, E, E, E, T, F], [T, E, F, T, E, E, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_4581 (And.intro z_4576 (And.intro z_4395 trivial))))

theorem z_4583 : le (tf [T, E, E, T, F, E, F, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, E, T, E, E, F] [([E, T, E, T, F, E, F, T, F, E, T, E, E, F], [E, T, F, T, E, E, F, T, F, E, T, E, E, F]), ([T, E, E, E, F, T, F, T, F, E, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F]), ([T, E, E, T, F, E, F, E, F, T, T, E, E, F], [T, E, F, T, E, E, F, E, F, T, T, E, E, F]), ([T, E, E, T, F, E, F, T, F, E, E, T, E, F], [T, E, F, T, E, E, F, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4560 (And.intro z_4557 (And.intro z_4577 (And.intro z_4582 trivial))))

theorem z_4584 : le (tf [T, E, E, T, F, E, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, T, F, E, E, E, F] [([E, T, E, T, F, E, F, T, T, F, E, E, E, F], [E, T, F, T, E, E, F, T, T, F, E, E, E, F]), ([T, E, E, E, F, T, F, T, T, F, E, E, E, F], [T, E, E, F, E, T, F, T, T, F, E, E, E, F]), ([T, E, E, T, F, E, F, T, E, F, T, E, E, F], [T, E, E, T, F, E, F, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4534 (And.intro z_4558 (And.intro z_4583 trivial)))

theorem z_4585 : le (tf [E, F, T, E, T, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, E, E, E, E, T, F] [([E, F, E, T, T, T, F, F, E, E, E, E, T, F], [E, F, E, T, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1510 trivial)

theorem z_4586 : le (tf [T, F, E, E, T, T, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, E, F, E, E, E, T, F] [([E, F, T, E, T, T, F, E, F, E, E, E, T, F], [E, F, T, E, T, T, F, F, E, E, E, E, T, F]), ([T, F, E, E, T, E, F, T, F, E, E, E, T, F], [T, F, E, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4585 (And.intro z_4580 trivial))

theorem z_4587 : le (tf [T, E, F, E, T, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, F, E, E, T, E, F] [([E, T, F, E, T, T, F, E, F, E, E, T, E, F], [E, T, F, E, T, T, F, E, F, E, E, T, F, E]), ([T, E, F, E, T, E, F, T, F, E, E, T, E, F], [T, E, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, E, F, E, T, T, F, E, F, E, E, E, T, F], [T, F, E, E, T, T, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2018 (And.intro z_4581 (And.intro z_4586 trivial)))

theorem z_4588 : le (tf [F, E, E, F, T, T, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, E, F, E, E, E, T, F] [([F, E, E, F, T, T, E, T, F, E, E, E, T, F], [F, E, E, F, T, T, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4383 trivial)

theorem z_4589 : le (tf [E, F, T, F, E, T, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, E, F, E, E, E, T, F] [([E, F, E, F, T, T, T, E, F, E, E, E, T, F], [F, E, E, F, T, T, T, E, F, E, E, E, T, F]), ([E, F, T, F, E, T, E, T, F, E, E, E, T, F], [E, F, T, F, E, T, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4588 (And.intro z_4385 trivial))

theorem z_4590 : le (tf [E, F, T, T, F, E, E, E, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, F, T, F, E, T, E] [([E, F, T, E, F, T, E, E, F, T, F, E, T, E], [E, F, T, F, E, T, E, E, F, T, F, E, T, E]), ([E, F, T, T, F, E, E, E, F, E, F, T, T, E], [F, E, T, T, F, E, E, E, F, E, F, T, T, E]), ([E, F, T, T, F, E, E, E, F, T, F, E, E, T], [F, E, T, T, F, E, E, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4308 (And.intro z_1525 (And.intro z_2030 trivial)))

theorem z_4591 : le (tf [E, F, T, T, F, E, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, T, F, E, E, F, T, E] [([E, F, T, E, F, T, E, T, F, E, E, F, T, E], [E, F, T, F, E, T, E, T, F, E, E, F, T, E]), ([E, F, T, T, F, E, E, E, F, T, E, F, T, E], [E, F, T, T, F, E, E, E, F, T, F, E, T, E]), ([E, F, T, T, F, E, E, T, F, E, E, F, E, T], [F, E, T, T, F, E, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4385 (And.intro z_4590 (And.intro z_2031 trivial)))

theorem z_4592 : le (tf [E, F, T, T, F, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, E, F, E, E, E, T, F] [([E, F, T, E, F, T, T, E, F, E, E, E, T, F], [E, F, T, F, E, T, T, E, F, E, E, E, T, F]), ([E, F, T, T, F, E, E, T, F, E, E, E, T, F], [E, F, T, T, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4589 (And.intro z_4591 trivial))

theorem z_4593 : le (tf [E, F, T, T, F, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, T, E, E, E, F, E, E, T, F] [([E, F, T, T, F, E, T, E, E, F, E, E, T, F], [E, F, T, T, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4592 trivial)

theorem z_4594 : le (tf [F, E, T, T, F, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, E, E, T, F, E, F, E, T] [([F, E, T, E, F, T, E, E, T, F, E, F, E, T], [F, E, T, F, E, T, E, E, T, F, E, F, E, T]), ([F, E, T, T, F, E, E, E, E, F, T, F, E, T], [F, E, T, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1345 (And.intro z_2160 trivial))

theorem z_4595 : le (tf [E, F, T, T, F, E, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, T, F, E, F, T, E] [([E, F, T, E, F, T, E, E, T, F, E, F, T, E], [E, F, T, F, E, T, E, E, T, F, E, F, T, E]), ([E, F, T, T, F, E, E, E, E, F, T, F, T, E], [E, F, T, T, F, E, E, E, F, E, T, F, T, E]), ([E, F, T, T, F, E, E, E, T, F, E, F, E, T], [F, E, T, T, F, E, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 (And.intro z_4374 (And.intro z_4594 trivial)))

theorem z_4596 : le (tf [E, F, T, T, F, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, T, E, F, E, E, T, F] [([E, F, T, E, F, T, E, T, E, F, E, E, T, F], [E, F, T, F, E, T, E, T, E, F, E, E, T, F]), ([E, F, T, T, F, E, E, E, T, F, E, E, T, F], [E, F, T, T, F, E, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4134 (And.intro z_4595 trivial))

theorem z_4597 : le (tf [T, F, F, E, E, E, E, T, T, F, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, T, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4598 : le (tf [T, F, F, E, E, E, E, T, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, T, F, E, F, T, E] [([T, F, F, E, E, E, E, T, E, F, T, F, T, E], [T, F, F, E, E, E, E, T, F, E, T, F, T, E]), ([T, F, F, E, E, E, E, T, T, F, E, F, E, T], [T, F, F, E, E, E, E, T, T, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3916 (And.intro z_4597 trivial))

theorem z_4599 : le (tf [T, F, F, E, F, E, E, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4600 : le (tf [T, F, F, E, E, F, E, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, T, E, T, T, F] [([T, F, F, E, E, F, E, E, E, E, T, T, T, F], [T, F, F, E, F, E, E, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4599 trivial)

theorem z_4601 : le (tf [T, F, F, E, E, E, F, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, E, T, T, F] [([T, F, F, E, E, E, F, E, E, T, E, T, T, F], [T, F, F, E, E, F, E, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4600 trivial)

theorem z_4602 : le (tf [T, F, F, E, E, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, E, T, T, F] [([T, F, F, E, E, E, E, F, T, E, E, T, T, F], [T, F, F, E, E, E, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4601 trivial)

theorem z_4603 : le (tf [T, F, F, E, E, E, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, E, T, E, T, F] [([T, F, F, E, E, E, E, T, F, E, T, E, T, F], [T, F, F, E, E, E, E, T, F, E, T, F, T, E]), ([T, F, F, E, E, E, T, E, F, E, E, T, T, F], [T, F, F, E, E, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3916 (And.intro z_4602 trivial))

theorem z_4604 : le (tf [T, F, F, E, E, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, T, F, E, E, T, F] [([T, F, F, E, E, E, E, T, T, F, E, E, T, F], [T, F, F, E, E, E, E, T, T, F, E, F, T, E]), ([T, F, F, E, E, E, T, E, E, F, T, E, T, F], [T, F, F, E, E, E, T, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4598 (And.intro z_4603 trivial))

theorem z_4605 : le (tf [T, F, F, E, E, T, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, E, E, T, T, F] [([T, F, F, E, E, E, T, E, F, E, E, T, T, F], [T, F, F, E, E, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4602 trivial)

theorem z_4606 : le (tf [T, F, F, E, E, T, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, E, F, T, E, T, F] [([T, F, F, E, E, E, T, E, E, F, T, E, T, F], [T, F, F, E, E, E, T, E, F, E, T, E, T, F]), ([T, F, F, E, E, T, E, E, E, F, E, T, T, F], [T, F, F, E, E, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4603 (And.intro z_4605 trivial))

theorem z_4607 : le (tf [T, F, E, F, E, T, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, T, F, E, E, T, F] [([E, F, T, F, E, T, E, E, T, F, E, E, T, F], [E, F, T, F, E, T, E, E, T, F, E, F, T, E]), ([T, F, E, F, E, E, T, E, T, F, E, E, T, F], [T, F, F, E, E, E, T, E, T, F, E, E, T, F]), ([T, F, E, F, E, T, E, E, E, F, T, E, T, F], [T, F, F, E, E, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 (And.intro z_4604 (And.intro z_4606 trivial)))

theorem z_4608 : le (tf [T, F, E, T, F, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, T, F, T, E] [([E, F, T, T, F, E, E, E, E, F, T, F, T, E], [E, F, T, T, F, E, E, E, F, E, T, F, T, E]), ([T, F, E, E, F, T, E, E, E, F, T, F, T, E], [T, F, E, E, F, T, E, E, F, E, T, F, T, E]), ([T, F, E, T, F, E, E, E, E, F, T, F, E, T], [T, F, E, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4374 (And.intro z_4294 (And.intro z_4378 trivial)))

theorem z_4609 : le (tf [T, F, E, T, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, T, F, E, E, T, F] [([E, F, T, T, F, E, E, E, T, F, E, E, T, F], [E, F, T, T, F, E, E, E, T, F, E, F, T, E]), ([T, F, E, E, F, T, E, E, T, F, E, E, T, F], [T, F, E, F, E, T, E, E, T, F, E, E, T, F]), ([T, F, E, T, F, E, E, E, E, F, T, E, T, F], [T, F, E, T, F, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4595 (And.intro z_4607 (And.intro z_4608 trivial)))

theorem z_4610 : le (tf [T, F, E, T, E, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, T, E, F, E, E, T, F] [([E, F, T, T, E, F, E, T, E, F, E, E, T, F], [E, F, T, T, F, E, E, T, E, F, E, E, T, F]), ([T, F, E, E, T, F, E, T, E, F, E, E, T, F], [T, F, E, E, T, F, E, T, F, E, E, E, T, F]), ([T, F, E, T, E, F, E, E, T, F, E, E, T, F], [T, F, E, T, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4596 (And.intro z_4580 (And.intro z_4609 trivial)))

theorem z_4611 : le (tf [T, F, E, T, E, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, F, E, E, F, E, E, T, F] [([E, F, T, T, E, T, F, E, E, F, E, E, T, F], [E, F, T, T, F, T, E, E, E, F, E, E, T, F]), ([T, F, E, E, T, T, F, E, E, F, E, E, T, F], [T, F, E, E, T, T, F, E, F, E, E, E, T, F]), ([T, F, E, T, E, E, F, T, E, F, E, E, T, F], [T, F, E, T, E, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4593 (And.intro z_4586 (And.intro z_4610 trivial)))

theorem z_4612 : le (tf [T, E, F, T, E, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, F, E, E, F, E, T, E, F] [([E, T, F, T, E, T, F, E, E, F, E, T, E, F], [E, T, F, T, E, T, F, E, E, F, E, T, F, E]), ([T, E, F, E, T, T, F, E, E, F, E, T, E, F], [T, E, F, E, T, T, F, E, F, E, E, T, E, F]), ([T, E, F, T, E, E, F, T, E, F, E, T, E, F], [T, E, F, T, E, E, F, T, F, E, E, T, E, F]), ([T, E, F, T, E, T, F, E, E, F, E, E, T, F], [T, F, E, T, E, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2035 (And.intro z_4587 (And.intro z_4582 (And.intro z_4611 trivial))))

theorem z_4613 : le (tf [T, E, E, T, F, T, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, E, E, F, T, E, E, F] [([E, T, E, T, F, T, F, E, E, F, T, E, E, F], [E, T, F, T, E, T, F, E, E, F, T, E, E, F]), ([T, E, E, T, F, E, F, T, E, F, T, E, E, F], [T, E, E, T, F, E, F, T, F, E, T, E, E, F]), ([T, E, E, T, F, T, F, E, E, F, E, T, E, F], [T, E, F, T, E, T, F, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4535 (And.intro z_4583 (And.intro z_4612 trivial)))

theorem z_4614 : le (tf [F, E, E, E, T, F, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, F, E, T, E, E, F] [([F, E, E, E, T, F, T, E, F, T, T, E, E, F], [F, E, E, E, T, F, T, E, F, T, T, E, F, E]), ([F, E, E, E, T, F, T, T, F, E, E, T, E, F], [F, E, E, E, T, F, T, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3014 (And.intro z_2345 trivial))

theorem z_4615 : le (tf [F, E, E, E, T, F, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, T, F, E, E, E, F] [([F, E, E, E, T, F, T, T, E, F, T, E, E, F], [F, E, E, E, T, F, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4614 trivial)

theorem z_4616 : le (tf [E, F, E, T, E, F, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, T, F, E, E, E, F] [([E, F, E, E, T, F, T, T, T, F, E, E, E, F], [F, E, E, E, T, F, T, T, T, F, E, E, E, F]), ([E, F, E, T, E, F, T, T, E, F, T, E, E, F], [E, F, E, T, E, F, T, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4615 (And.intro z_3016 trivial))

theorem z_4617 : le (tf [E, E, F, T, T, F, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, T, F, E, E, E, F] [([E, E, F, T, E, F, T, T, T, F, E, E, E, F], [E, F, E, T, E, F, T, T, T, F, E, E, E, F]), ([E, E, F, T, T, F, E, T, E, F, T, E, E, F], [E, E, F, T, T, F, E, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4616 (And.intro z_3019 trivial))

theorem z_4618 : le (tf [E, T, F, E, E, F, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, T, F, E, E, E, F] [([E, E, F, T, E, F, T, T, T, F, E, E, E, F], [E, F, E, T, E, F, T, T, T, F, E, E, E, F]), ([E, T, F, E, E, F, T, T, E, F, T, E, E, F], [E, T, F, E, E, F, T, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4616 (And.intro z_3033 trivial))

theorem z_4619 : le (tf [E, E, F, E, T, T, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, T, T, F, E, F, E, E] [([E, E, F, E, T, T, F, T, E, F, T, F, E, E], [E, E, F, E, T, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3490 trivial)

theorem z_4620 : le (tf [E, F, T, E, E, T, F, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, E, F, T, T, F, E, E] [([E, F, E, T, E, T, F, E, F, T, T, F, E, E], [E, F, E, T, F, T, E, E, F, T, T, F, E, E]), ([E, F, T, E, E, E, F, T, F, T, T, F, E, E], [F, E, T, E, E, E, F, T, F, T, T, F, E, E]), ([E, F, T, E, E, T, F, E, F, T, E, F, T, E], [E, F, T, E, F, T, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2079 (And.intro z_4277 (And.intro z_4288 trivial)))

theorem z_4621 : le (tf [E, F, T, E, E, T, F, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, T, F, E, E, F, T, E] [([E, F, E, T, E, T, F, T, F, E, E, F, T, E], [E, F, E, T, F, T, E, T, F, E, E, F, T, E]), ([E, F, T, E, E, T, F, E, F, T, E, F, T, E], [E, F, T, E, F, T, E, E, F, T, E, F, T, E]), ([E, F, T, E, E, T, F, T, F, E, E, F, E, T], [F, E, T, E, E, T, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_4288 (And.intro z_4300 trivial)))

theorem z_4622 : le (tf [E, E, T, F, E, T, F, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, T, F, E, T, F, E, E] [([E, E, E, F, T, T, F, T, F, E, T, F, E, E], [E, E, F, E, T, T, F, T, F, E, T, F, E, E]), ([E, E, T, F, E, T, F, E, F, T, T, F, E, E], [E, F, T, E, E, T, F, E, F, T, T, F, E, E]), ([E, E, T, F, E, T, F, T, F, E, E, F, T, E], [E, F, T, E, E, T, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3490 (And.intro z_4620 (And.intro z_4621 trivial)))

theorem z_4623 : le (tf [E, E, T, F, E, T, F, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, T, T, F, E, F, E, E] [([E, E, E, F, T, T, F, T, T, F, E, F, E, E], [E, E, F, E, T, T, F, T, T, F, E, F, E, E]), ([E, E, T, F, E, T, F, T, E, F, T, F, E, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4619 (And.intro z_4622 trivial))

theorem z_4624 : le (tf [E, T, E, F, E, T, F, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, F, T, T, F, E, E, F, E] [([E, E, T, F, E, T, F, T, T, F, E, E, F, E], [E, E, T, F, E, T, F, T, T, F, E, F, E, E]), ([E, T, E, F, E, T, F, T, E, F, T, E, F, E], [E, T, F, E, E, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4623 (And.intro z_3171 trivial))

theorem z_4625 : le (tf [T, F, E, E, E, F, E, T, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, E, F, E, T] [([E, F, T, E, E, F, E, T, T, F, E, F, E, T], [F, E, T, E, E, F, E, T, T, F, E, F, E, T]), ([T, F, E, E, E, F, E, T, E, F, T, F, E, T], [T, F, E, E, F, E, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_658 (And.intro z_4023 trivial))

theorem z_4626 : le (tf [T, F, E, E, E, E, F, T, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, F, E, F, T, E] [([E, F, T, E, E, E, F, T, T, F, E, F, T, E], [F, E, T, E, E, E, F, T, T, F, E, F, T, E]), ([T, F, E, E, E, E, F, T, E, F, T, F, T, E], [T, F, E, E, E, F, E, T, E, F, T, F, T, E]), ([T, F, E, E, E, E, F, T, T, F, E, F, E, T], [T, F, E, E, E, F, E, T, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_659 (And.intro z_4024 (And.intro z_4625 trivial)))

theorem z_4627 : le (tf [T, E, F, E, E, E, F, T, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, T, F, E, E] [([E, T, F, E, E, E, F, T, T, F, T, F, E, E], [E, T, F, E, E, F, E, T, T, F, T, F, E, E]), ([T, E, F, E, E, E, F, T, T, F, E, F, T, E], [T, F, E, E, E, E, F, T, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2481 (And.intro z_4626 trivial))

theorem z_4628 : le (tf [T, F, E, E, E, T, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, F, E, F, E, T] [([E, F, T, E, E, T, F, E, T, F, E, F, E, T], [F, E, T, E, E, T, F, E, T, F, E, F, E, T]), ([T, F, E, E, E, E, F, T, T, F, E, F, E, T], [T, F, E, E, E, F, E, T, T, F, E, F, E, T]), ([T, F, E, E, E, T, F, E, E, F, T, F, E, T], [T, F, E, E, F, T, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_744 (And.intro z_4625 (And.intro z_4034 trivial)))

theorem z_4629 : le (tf [T, E, F, E, E, T, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, F, E, F, T, E] [([E, T, F, E, E, T, F, E, T, F, E, F, T, E], [E, T, F, E, F, T, E, E, T, F, E, F, T, E]), ([T, E, F, E, E, E, F, T, T, F, E, F, T, E], [T, F, E, E, E, E, F, T, T, F, E, F, T, E]), ([T, E, F, E, E, T, F, E, E, F, T, F, T, E], [T, F, E, E, E, T, F, E, E, F, T, F, T, E]), ([T, E, F, E, E, T, F, E, T, F, E, F, E, T], [T, F, E, E, E, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2482 (And.intro z_4626 (And.intro z_4035 (And.intro z_4628 trivial))))

theorem z_4630 : le (tf [T, E, E, F, E, T, F, E, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, F, E, E] [([E, T, E, F, E, T, F, E, T, F, T, F, E, E], [E, T, F, E, E, T, F, E, T, F, T, F, E, E]), ([T, E, E, F, E, E, F, T, T, F, T, F, E, E], [T, E, F, E, E, E, F, T, T, F, T, F, E, E]), ([T, E, E, F, E, T, F, E, T, F, E, F, T, E], [T, E, F, E, E, T, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2483 (And.intro z_4627 (And.intro z_4629 trivial)))

theorem z_4631 : le (tf [T, F, F, E, E, E, E, F, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4632 : le (tf [T, F, F, E, E, E, E, E, F, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, E, T, F, T] [([T, F, F, E, E, E, E, E, F, E, T, T, F, T], [T, F, F, E, E, E, E, F, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4631 trivial)

theorem z_4633 : le (tf [T, F, E, F, E, E, E, E, F, T, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, T, E, F, T] [([E, F, T, F, E, E, E, E, F, T, T, E, F, T], [F, E, T, F, E, E, E, E, F, T, T, E, F, T]), ([T, F, E, F, E, E, E, E, F, T, E, T, F, T], [T, F, F, E, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1074 (And.intro z_4632 trivial))

theorem z_4634 : le (tf [T, F, E, E, F, E, E, E, F, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, F, T, T, T, F, E] [([E, F, T, E, F, E, E, E, F, T, T, T, F, E], [F, E, T, E, F, E, E, E, F, T, T, T, F, E]), ([T, F, E, E, F, E, E, E, F, T, T, E, F, T], [T, F, E, F, E, E, E, E, F, T, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1075 (And.intro z_4633 trivial))

theorem z_4635 : le (tf [T, F, E, F, E, E, E, T, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, E, T, F, T] [([E, F, T, F, E, E, E, T, F, E, E, T, F, T], [F, E, T, F, E, E, E, T, F, E, E, T, F, T]), ([T, F, E, F, E, E, E, E, F, T, E, T, F, T], [T, F, F, E, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1076 (And.intro z_4632 trivial))

theorem z_4636 : le (tf [T, F, E, E, F, E, E, T, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, T, E, F, T] [([E, F, T, E, F, E, E, T, F, E, T, E, F, T], [F, E, T, E, F, E, E, T, F, E, T, E, F, T]), ([T, F, E, E, F, E, E, E, F, T, T, E, F, T], [T, F, E, F, E, E, E, E, F, T, T, E, F, T]), ([T, F, E, E, F, E, E, T, F, E, E, T, F, T], [T, F, E, F, E, E, E, T, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1077 (And.intro z_4633 (And.intro z_4635 trivial)))

theorem z_4637 : le (tf [T, F, E, E, E, F, E, T, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, E, T, T, F, E] [([E, F, T, E, E, F, E, T, F, E, T, T, F, E], [F, E, T, E, E, F, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, F, E, E, F, T, T, T, F, E], [T, F, E, E, F, E, E, E, F, T, T, T, F, E]), ([T, F, E, E, E, F, E, T, F, E, T, E, F, T], [T, F, E, E, F, E, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1078 (And.intro z_4634 (And.intro z_4636 trivial)))

theorem z_4638 : le (tf [T, F, E, E, E, F, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, E, F, T] [([E, F, T, E, E, F, E, T, F, T, E, E, F, T], [F, E, T, E, E, F, E, T, F, T, E, E, F, T]), ([T, F, E, E, E, F, E, T, F, E, T, E, F, T], [T, F, E, E, F, E, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1079 (And.intro z_4636 trivial))

theorem z_4639 : le (tf [T, F, E, E, E, E, F, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, E, T, F, E] [([E, F, T, E, E, E, F, T, F, T, E, T, F, E], [F, E, T, E, E, E, F, T, F, T, E, T, F, E]), ([T, F, E, E, E, E, F, T, F, E, T, T, F, E], [T, F, E, E, E, F, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, E, F, T, F, T, E, E, F, T], [T, F, E, E, E, F, E, T, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1080 (And.intro z_4637 (And.intro z_4638 trivial)))

theorem z_4640 : le (tf [T, F, F, F, E, E, E, E, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4641 : le (tf [T, F, F, E, F, E, E, E, E, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, T, E, T, F, T] [([T, F, F, E, F, E, E, E, E, E, T, T, F, T], [T, F, F, F, E, E, E, E, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4640 trivial)

theorem z_4642 : le (tf [T, F, F, E, E, F, E, E, T, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, E, E, T, F, T] [([T, F, F, E, E, F, E, E, E, T, E, T, F, T], [T, F, F, E, F, E, E, E, E, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4641 trivial)

theorem z_4643 : le (tf [T, F, F, E, E, E, F, T, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, E, E, E, T, F, T] [([T, F, F, E, E, E, F, E, T, E, E, T, F, T], [T, F, F, E, E, F, E, E, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4642 trivial)

theorem z_4644 : le (tf [T, F, F, E, E, E, T, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, F, E, E, T, F, T] [([T, F, F, E, E, E, E, T, F, E, E, T, F, T], [T, F, F, E, E, E, F, T, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4643 trivial)

theorem z_4645 : le (tf [T, F, E, F, E, E, T, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, T, E, F, T] [([E, F, T, F, E, E, T, E, F, E, T, E, F, T], [F, E, T, F, E, E, T, E, F, E, T, E, F, T]), ([T, F, E, F, E, E, E, T, F, E, T, E, F, T], [T, F, E, F, E, E, E, T, F, E, T, F, E, T]), ([T, F, E, F, E, E, T, E, F, E, E, T, F, T], [T, F, F, E, E, E, T, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_929 (And.intro z_4282 (And.intro z_4644 trivial)))

theorem z_4646 : le (tf [T, F, E, F, E, T, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, F, E, E, T, F, T] [([E, F, T, F, E, T, E, E, F, E, E, T, F, T], [F, E, T, F, E, T, E, E, F, E, E, T, F, T]), ([T, F, E, F, E, E, T, E, F, E, E, T, F, T], [T, F, F, E, E, E, T, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1255 (And.intro z_4644 trivial))

theorem z_4647 : le (tf [T, F, E, E, F, T, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, E, T, E, F, T] [([E, F, T, E, F, T, E, E, F, E, T, E, F, T], [F, E, T, E, F, T, E, E, F, E, T, E, F, T]), ([T, F, E, E, F, E, T, E, F, E, T, E, F, T], [T, F, E, F, E, E, T, E, F, E, T, E, F, T]), ([T, F, E, E, F, T, E, E, F, E, E, T, F, T], [T, F, E, F, E, T, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1256 (And.intro z_4645 (And.intro z_4646 trivial)))

theorem z_4648 : le (tf [T, F, E, E, E, T, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, F, E, T, T, F, E] [([E, F, T, E, E, T, F, E, F, E, T, T, F, E], [F, E, T, E, E, T, F, E, F, E, T, T, F, E]), ([T, F, E, E, E, E, F, T, F, E, T, T, F, E], [T, F, E, E, E, F, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, T, F, E, F, E, T, E, F, T], [T, F, E, E, F, T, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1257 (And.intro z_4637 (And.intro z_4647 trivial)))

theorem z_4649 : le (tf [T, F, E, E, E, T, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, F, T, E, E, F, T] [([E, F, T, E, E, T, F, E, F, T, E, E, F, T], [F, E, T, E, E, T, F, E, F, T, E, E, F, T]), ([T, F, E, E, E, E, F, T, F, T, E, E, F, T], [T, F, E, E, E, F, E, T, F, T, E, E, F, T]), ([T, F, E, E, E, T, F, E, F, E, T, E, F, T], [T, F, E, E, F, T, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2794 (And.intro z_4638 (And.intro z_4647 trivial)))

theorem z_4650 : le (tf [T, E, F, E, E, T, F, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, F, T, E, T, F, E] [([E, T, F, E, E, T, F, E, F, T, E, T, F, E], [E, T, F, E, F, T, E, E, F, T, E, T, F, E]), ([T, E, F, E, E, E, F, T, F, T, E, T, F, E], [T, F, E, E, E, E, F, T, F, T, E, T, F, E]), ([T, E, F, E, E, T, F, E, F, E, T, T, F, E], [T, F, E, E, E, T, F, E, F, E, T, T, F, E]), ([T, E, F, E, E, T, F, E, F, T, E, E, F, T], [T, F, E, E, E, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1245 (And.intro z_4639 (And.intro z_4648 (And.intro z_4649 trivial))))

theorem z_4651 : le (tf [T, E, F, E, E, T, F, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, F, E, E, E, F, T] [([E, T, F, E, E, T, F, T, F, E, E, E, F, T], [F, T, E, E, E, T, F, T, F, E, E, E, F, T]), ([T, E, F, E, E, T, F, E, F, T, E, E, F, T], [T, F, E, E, E, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3169 (And.intro z_4649 trivial))

theorem z_4652 : le (tf [T, E, E, F, E, T, F, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, E, E, T, F, E] [([E, T, E, F, E, T, F, T, F, E, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E]), ([T, E, E, F, E, T, F, E, F, T, E, T, F, E], [T, E, F, E, E, T, F, E, F, T, E, T, F, E]), ([T, E, E, F, E, T, F, T, F, E, E, E, F, T], [T, E, F, E, E, T, F, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3170 (And.intro z_4650 (And.intro z_4651 trivial)))

theorem z_4653 : le (tf [T, E, E, F, E, T, F, T, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, E, F, T, E, F, E] [([E, T, E, F, E, T, F, T, E, F, T, E, F, E], [E, T, F, E, E, T, F, T, E, F, T, E, F, E]), ([T, E, E, F, E, T, F, E, T, F, T, E, F, E], [T, E, E, F, E, T, F, E, T, F, T, F, E, E]), ([T, E, E, F, E, T, F, T, E, F, E, T, F, E], [T, E, E, F, E, T, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3171 (And.intro z_4630 (And.intro z_4652 trivial)))

theorem z_4654 : le (tf [T, E, E, E, F, T, F, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, F, T, T, F, E, E, F, E] [([E, T, E, E, F, T, F, T, T, F, E, E, F, E], [E, T, E, F, E, T, F, T, T, F, E, E, F, E]), ([T, E, E, E, F, T, F, T, E, F, T, E, F, E], [T, E, E, F, E, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4624 (And.intro z_4653 trivial))

theorem z_4655 : le (tf [T, F, F, E, E, E, T, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, T, F, E, F, E, T] [([T, F, F, E, E, E, E, T, T, F, E, F, E, T], [T, F, F, E, E, E, E, T, T, F, F, E, E, T]), ([T, F, F, E, E, E, T, E, E, F, T, F, E, T], [T, F, F, E, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4597 (And.intro z_4290 trivial))

theorem z_4656 : le (tf [T, F, E, F, E, E, T, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, T, F, E, F, T, E] [([E, F, T, F, E, E, T, E, T, F, E, F, T, E], [E, F, T, F, E, E, T, F, T, E, E, F, T, E]), ([T, F, E, F, E, E, E, T, T, F, E, F, T, E], [T, F, F, E, E, E, E, T, T, F, E, F, T, E]), ([T, F, E, F, E, E, T, E, E, F, T, F, T, E], [T, F, E, F, E, E, T, E, F, E, T, F, T, E]), ([T, F, E, F, E, E, T, E, T, F, E, F, E, T], [T, F, F, E, E, E, T, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4132 (And.intro z_4598 (And.intro z_4291 (And.intro z_4655 trivial))))

theorem z_4657 : le (tf [T, F, E, F, E, T, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, T, F, E, F, E, T] [([E, F, T, F, E, T, E, E, T, F, E, F, E, T], [F, E, T, F, E, T, E, E, T, F, E, F, E, T]), ([T, F, E, F, E, E, T, E, T, F, E, F, E, T], [T, F, F, E, E, E, T, E, T, F, E, F, E, T]), ([T, F, E, F, E, T, E, E, E, F, T, F, E, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1345 (And.intro z_4655 (And.intro z_4293 trivial)))

theorem z_4658 : le (tf [T, F, E, E, F, T, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, T, F, E, F, T, E] [([E, F, T, E, F, T, E, E, T, F, E, F, T, E], [E, F, T, F, E, T, E, E, T, F, E, F, T, E]), ([T, F, E, E, F, E, T, E, T, F, E, F, T, E], [T, F, E, F, E, E, T, E, T, F, E, F, T, E]), ([T, F, E, E, F, T, E, E, E, F, T, F, T, E], [T, F, E, E, F, T, E, E, F, E, T, F, T, E]), ([T, F, E, E, F, T, E, E, T, F, E, F, E, T], [T, F, E, F, E, T, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4133 (And.intro z_4656 (And.intro z_4294 (And.intro z_4657 trivial))))

theorem z_4659 : le (tf [T, F, E, E, F, E, T, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, T, F, T, E] [([E, F, T, E, F, E, T, E, E, F, T, F, T, E], [E, F, T, F, E, E, T, E, E, F, T, F, T, E]), ([T, F, E, E, F, E, E, T, E, F, T, F, T, E], [T, F, E, E, F, E, E, T, F, E, T, F, T, E]), ([T, F, E, E, F, E, T, E, E, F, T, F, E, T], [T, F, E, F, E, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_739 (And.intro z_4283 (And.intro z_4032 trivial)))

theorem z_4660 : le (tf [T, F, F, E, T, E, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, F, E, F, T, T] [([T, F, F, E, E, T, E, E, E, F, E, F, T, T], [T, F, F, E, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4292 trivial)

theorem z_4661 : le (tf [T, F, E, F, T, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, E, F, T, F, E, T] [([E, F, T, F, T, E, E, E, E, F, T, F, E, T], [F, E, T, F, T, E, E, E, E, F, T, F, E, T]), ([T, F, E, F, E, T, E, E, E, F, T, F, E, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T]), ([T, F, E, F, T, E, E, E, E, F, E, F, T, T], [T, F, F, E, T, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3135 (And.intro z_4293 (And.intro z_4660 trivial)))

theorem z_4662 : le (tf [T, F, E, E, T, F, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, F, T, E] [([E, F, T, E, T, F, E, E, E, F, T, F, T, E], [E, F, T, F, T, E, E, E, E, F, T, F, T, E]), ([T, F, E, E, E, F, T, E, E, F, T, F, T, E], [T, F, E, E, F, E, T, E, E, F, T, F, T, E]), ([T, F, E, E, T, F, E, E, E, F, T, F, E, T], [T, F, E, F, T, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3136 (And.intro z_4659 (And.intro z_4661 trivial)))

theorem z_4663 : le (tf [F, E, T, E, F, E, T, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, T, F, E, F, E, T] [([F, E, E, T, F, E, T, E, T, F, E, F, E, T], [F, E, E, T, F, E, T, F, T, E, E, F, E, T]), ([F, E, T, E, F, E, E, T, T, F, E, F, E, T], [F, E, T, F, E, E, E, T, T, F, E, F, E, T]), ([F, E, T, E, F, E, T, E, E, F, T, F, E, T], [F, E, T, F, E, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_697 (And.intro z_1212 (And.intro z_738 trivial)))

theorem z_4664 : le (tf [T, F, E, F, E, E, E, T, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, T, F, E, F, E, T] [([E, F, T, F, E, E, E, T, T, F, E, F, E, T], [F, E, T, F, E, E, E, T, T, F, E, F, E, T]), ([T, F, E, F, E, E, E, T, E, F, T, F, E, T], [T, F, F, E, E, E, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1212 (And.intro z_4030 trivial))

theorem z_4665 : le (tf [T, F, E, E, F, E, T, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, F, E, F, E, T] [([E, F, T, E, F, E, T, E, T, F, E, F, E, T], [F, E, T, E, F, E, T, E, T, F, E, F, E, T]), ([T, F, E, E, F, E, E, T, T, F, E, F, E, T], [T, F, E, F, E, E, E, T, T, F, E, F, E, T]), ([T, F, E, E, F, E, T, E, E, F, T, F, E, T], [T, F, E, F, E, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4663 (And.intro z_4664 (And.intro z_4032 trivial)))

theorem z_4666 : le (tf [T, F, E, E, T, F, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, F, E, F, E, T] [([E, F, T, E, T, F, E, E, T, F, E, F, E, T], [F, E, T, E, T, F, E, E, T, F, E, F, E, T]), ([T, F, E, E, E, F, T, E, T, F, E, F, E, T], [T, F, E, E, F, E, T, E, T, F, E, F, E, T]), ([T, F, E, E, T, F, E, E, E, F, T, F, E, T], [T, F, E, F, T, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3137 (And.intro z_4665 (And.intro z_4661 trivial)))

theorem z_4667 : le (tf [T, F, E, E, T, E, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, F, E, F, T, E] [([E, F, T, E, T, E, F, E, T, F, E, F, T, E], [E, F, T, E, T, F, E, E, T, F, E, F, T, E]), ([T, F, E, E, E, T, F, E, T, F, E, F, T, E], [T, F, E, E, F, T, E, E, T, F, E, F, T, E]), ([T, F, E, E, T, E, F, E, E, F, T, F, T, E], [T, F, E, E, T, F, E, E, E, F, T, F, T, E]), ([T, F, E, E, T, E, F, E, T, F, E, F, E, T], [T, F, E, E, T, F, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3138 (And.intro z_4658 (And.intro z_4662 (And.intro z_4666 trivial))))

theorem z_4668 : le (tf [F, E, T, T, F, E, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, E, E, E, F, E, F, T, T] [([F, E, T, E, F, T, E, E, E, F, E, F, T, T], [F, E, T, F, E, T, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_741 trivial)

theorem z_4669 : le (tf [F, E, T, T, E, F, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, E, F, T, F, E, T] [([F, E, T, E, T, F, E, E, E, F, T, F, E, T], [F, E, T, F, T, E, E, E, E, F, T, F, E, T]), ([F, E, T, T, E, F, E, E, E, F, E, F, T, T], [F, E, T, T, F, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3135 (And.intro z_4668 trivial))

theorem z_4670 : le (tf [E, F, T, T, E, F, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, E, F, T, F, T, E] [([E, F, T, E, T, F, E, E, E, F, T, F, T, E], [E, F, T, F, T, E, E, E, E, F, T, F, T, E]), ([E, F, T, T, E, F, E, E, E, F, T, F, E, T], [F, E, T, T, E, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3136 (And.intro z_4669 trivial))

theorem z_4671 : le (tf [T, F, E, T, F, E, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, E, F, T, T] [([E, F, T, T, F, E, E, E, E, F, E, F, T, T], [F, E, T, T, F, E, E, E, E, F, E, F, T, T]), ([T, F, E, E, F, T, E, E, E, F, E, F, T, T], [T, F, E, F, E, T, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4668 (And.intro z_4033 trivial))

theorem z_4672 : le (tf [T, F, E, T, E, F, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, F, T, F, E, T] [([E, F, T, T, E, F, E, E, E, F, T, F, E, T], [F, E, T, T, E, F, E, E, E, F, T, F, E, T]), ([T, F, E, E, T, F, E, E, E, F, T, F, E, T], [T, F, E, F, T, E, E, E, E, F, T, F, E, T]), ([T, F, E, T, E, F, E, E, E, F, E, F, T, T], [T, F, E, T, F, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4669 (And.intro z_4661 (And.intro z_4671 trivial)))

theorem z_4673 : le (tf [T, F, E, T, E, E, F, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, T, F, T, E] [([E, F, T, T, E, E, F, E, E, F, T, F, T, E], [E, F, T, T, E, F, E, E, E, F, T, F, T, E]), ([T, F, E, E, T, E, F, E, E, F, T, F, T, E], [T, F, E, E, T, F, E, E, E, F, T, F, T, E]), ([T, F, E, T, E, E, F, E, E, F, T, F, E, T], [T, F, E, T, E, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4670 (And.intro z_4662 (And.intro z_4672 trivial)))

theorem z_4674 : le (tf [F, E, T, T, E, E, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, T, F, E, F, E, T] [([F, E, T, E, T, E, F, E, T, F, E, F, E, T], [F, E, T, E, T, F, E, E, T, F, E, F, E, T]), ([F, E, T, T, E, E, F, E, E, F, T, F, E, T], [F, E, T, T, E, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3137 (And.intro z_4669 trivial))

theorem z_4675 : le (tf [T, F, E, T, E, E, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, F, E, F, E, T] [([E, F, T, T, E, E, F, E, T, F, E, F, E, T], [F, E, T, T, E, E, F, E, T, F, E, F, E, T]), ([T, F, E, E, T, E, F, E, T, F, E, F, E, T], [T, F, E, E, T, F, E, E, T, F, E, F, E, T]), ([T, F, E, T, E, E, F, E, E, F, T, F, E, T], [T, F, E, T, E, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4674 (And.intro z_4666 (And.intro z_4672 trivial)))

theorem z_4676 : le (tf [T, E, F, T, E, E, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, F, E, F, T, E] [([E, T, F, T, E, E, F, E, T, F, E, F, T, E], [E, T, F, T, E, F, E, E, T, F, E, F, T, E]), ([T, E, F, E, T, E, F, E, T, F, E, F, T, E], [T, F, E, E, T, E, F, E, T, F, E, F, T, E]), ([T, E, F, T, E, E, F, E, E, F, T, F, T, E], [T, F, E, T, E, E, F, E, E, F, T, F, T, E]), ([T, E, F, T, E, E, F, E, T, F, E, F, E, T], [T, F, E, T, E, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2168 (And.intro z_4667 (And.intro z_4673 (And.intro z_4675 trivial))))

theorem z_4677 : le (tf [T, E, E, T, F, E, F, E, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, F, E, E] [([E, T, E, T, F, E, F, E, T, F, T, F, E, E], [E, T, F, T, E, E, F, E, T, F, T, F, E, E]), ([T, E, E, E, F, T, F, E, T, F, T, F, E, E], [T, E, E, F, E, T, F, E, T, F, T, F, E, E]), ([T, E, E, T, F, E, F, E, T, F, E, F, T, E], [T, E, F, T, E, E, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2169 (And.intro z_4630 (And.intro z_4676 trivial)))

theorem z_4678 : le (tf [T, F, F, E, E, E, E, E, F, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, T, T, F, E] [([T, F, F, E, E, E, E, E, F, T, T, E, F, T], [T, F, F, E, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4280 trivial)

theorem z_4679 : le (tf [T, F, E, F, E, E, E, T, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, T, T, F, E] [([E, F, T, F, E, E, E, T, F, E, T, T, F, E], [E, F, T, F, E, E, F, T, E, E, T, T, F, E]), ([T, F, E, F, E, E, E, E, F, T, T, T, F, E], [T, F, F, E, E, E, E, E, F, T, T, T, F, E]), ([T, F, E, F, E, E, E, T, F, E, T, E, F, T], [T, F, E, F, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_918 (And.intro z_4678 (And.intro z_4282 trivial)))

theorem z_4680 : le (tf [T, F, E, E, F, E, E, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, E, T, F, E] [([E, F, T, E, F, E, E, T, F, T, E, T, F, E], [E, F, T, F, E, E, E, T, F, T, E, T, F, E]), ([T, F, E, E, F, E, E, T, F, E, T, T, F, E], [T, F, E, F, E, E, E, T, F, E, T, T, F, E]), ([T, F, E, E, F, E, E, T, F, T, E, E, F, T], [T, F, E, E, F, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_920 (And.intro z_4679 (And.intro z_4284 trivial)))

theorem z_4681 : le (tf [T, F, E, E, F, E, T, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, E, T, T, F, E] [([E, F, T, E, F, E, T, E, F, E, T, T, F, E], [E, F, T, F, E, E, T, E, F, E, T, T, F, E]), ([T, F, E, E, F, E, E, T, F, E, T, T, F, E], [T, F, E, F, E, E, E, T, F, E, T, T, F, E]), ([T, F, E, E, F, E, T, E, F, E, T, E, F, T], [T, F, E, F, E, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_930 (And.intro z_4679 (And.intro z_4645 trivial)))

theorem z_4682 : le (tf [T, F, E, E, F, E, T, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, T, E, E, F, T] [([E, F, T, E, F, E, T, E, F, T, E, E, F, T], [F, E, T, E, F, E, T, E, F, T, E, E, F, T]), ([T, F, E, E, F, E, E, T, F, T, E, E, F, T], [T, F, E, E, F, E, E, T, F, T, E, F, E, T]), ([T, F, E, E, F, E, T, E, F, E, T, E, F, T], [T, F, E, F, E, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_931 (And.intro z_4284 (And.intro z_4645 trivial)))

theorem z_4683 : le (tf [T, F, E, E, E, F, T, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, E, T, F, E] [([E, F, T, E, E, F, T, E, F, T, E, T, F, E], [E, F, T, E, F, E, T, E, F, T, E, T, F, E]), ([T, F, E, E, E, F, E, T, F, T, E, T, F, E], [T, F, E, E, F, E, E, T, F, T, E, T, F, E]), ([T, F, E, E, E, F, T, E, F, E, T, T, F, E], [T, F, E, E, F, E, T, E, F, E, T, T, F, E]), ([T, F, E, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, F, E, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_932 (And.intro z_4680 (And.intro z_4681 (And.intro z_4682 trivial))))

theorem z_4684 : le (tf [T, F, F, F, E, E, E, E, E, T, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, T, F, T, E, T] [([T, F, F, F, E, E, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, F, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4324 trivial)

theorem z_4685 : le (tf [T, F, F, F, E, E, E, E, T, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, E, E, T, F, T] [([T, F, F, F, E, E, E, E, E, T, E, T, F, T], [T, F, F, F, E, E, E, E, E, T, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4684 trivial)

theorem z_4686 : le (tf [T, F, F, E, F, E, E, T, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, E, T, F, T] [([T, F, F, E, F, E, E, E, T, E, E, T, F, T], [T, F, F, F, E, E, E, E, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4685 trivial)

theorem z_4687 : le (tf [T, F, F, E, E, F, T, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, E, T, F, T] [([T, F, F, E, E, F, E, T, E, E, E, T, F, T], [T, F, F, E, F, E, E, T, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4686 trivial)

theorem z_4688 : le (tf [T, F, F, E, E, T, E, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, E, T, F, T] [([T, F, F, E, E, E, T, F, E, E, E, T, F, T], [T, F, F, E, E, F, T, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4687 trivial)

theorem z_4689 : le (tf [T, F, F, E, T, E, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, E, T, F, T] [([T, F, F, E, E, T, E, E, F, E, E, T, F, T], [T, F, F, E, E, T, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4688 trivial)

theorem z_4690 : le (tf [T, F, E, F, T, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, F, E, T, E, F, T] [([E, F, T, F, T, E, E, E, F, E, T, E, F, T], [F, E, T, F, T, E, E, E, F, E, T, E, F, T]), ([T, F, E, F, E, T, E, E, F, E, T, E, F, T], [T, F, E, F, E, T, E, E, F, E, T, F, E, T]), ([T, F, E, F, T, E, E, E, F, E, E, T, F, T], [T, F, F, E, T, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_950 (And.intro z_4293 (And.intro z_4689 trivial)))

theorem z_4691 : le (tf [T, F, E, E, T, F, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, E, T, T, F, E] [([E, F, T, E, T, F, E, E, F, E, T, T, F, E], [F, E, T, E, T, F, E, E, F, E, T, T, F, E]), ([T, F, E, E, E, F, T, E, F, E, T, T, F, E], [T, F, E, E, F, E, T, E, F, E, T, T, F, E]), ([T, F, E, E, T, F, E, E, F, E, T, E, F, T], [T, F, E, F, T, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_951 (And.intro z_4681 (And.intro z_4690 trivial)))

theorem z_4692 : le (tf [T, F, E, E, T, F, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, T, E, E, F, T] [([E, F, T, E, T, F, E, E, F, T, E, E, F, T], [F, E, T, E, T, F, E, E, F, T, E, E, F, T]), ([T, F, E, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, F, E, T, E, F, T, E, E, F, T]), ([T, F, E, E, T, F, E, E, F, E, T, E, F, T], [T, F, E, F, T, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_952 (And.intro z_4682 (And.intro z_4690 trivial)))

theorem z_4693 : le (tf [T, E, F, E, T, F, E, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, E, T, F, E] [([E, T, F, E, T, F, E, E, F, T, E, T, F, E], [E, T, F, E, T, F, E, F, E, T, E, T, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, T, F, E], [T, F, E, E, E, F, T, E, F, T, E, T, F, E]), ([T, E, F, E, T, F, E, E, F, E, T, T, F, E], [T, F, E, E, T, F, E, E, F, E, T, T, F, E]), ([T, E, F, E, T, F, E, E, F, T, E, E, F, T], [T, F, E, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2013 (And.intro z_4683 (And.intro z_4691 (And.intro z_4692 trivial))))

theorem z_4694 : le (tf [F, E, T, T, E, F, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, F, E, T, E, F, T] [([F, E, T, E, T, F, E, E, F, E, T, E, F, T], [F, E, T, F, T, E, E, E, F, E, T, E, F, T]), ([F, E, T, T, E, F, E, E, F, E, E, T, F, T], [F, E, T, T, F, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_950 (And.intro z_2513 trivial))

theorem z_4695 : le (tf [F, E, T, T, E, E, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, F, E, T, T, F, E] [([F, E, T, E, T, E, F, E, F, E, T, T, F, E], [F, E, T, E, T, F, E, E, F, E, T, T, F, E]), ([F, E, T, T, E, E, F, E, F, E, T, E, F, T], [F, E, T, T, E, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_951 (And.intro z_4694 trivial))

theorem z_4696 : le (tf [T, F, E, T, F, E, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, F, E, E, T, F, T] [([E, F, T, T, F, E, E, E, F, E, E, T, F, T], [F, E, T, T, F, E, E, E, F, E, E, T, F, T]), ([T, F, E, E, F, T, E, E, F, E, E, T, F, T], [T, F, E, F, E, T, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2513 (And.intro z_4646 trivial))

theorem z_4697 : le (tf [T, F, E, T, E, F, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, F, E, T, E, F, T] [([E, F, T, T, E, F, E, E, F, E, T, E, F, T], [F, E, T, T, E, F, E, E, F, E, T, E, F, T]), ([T, F, E, E, T, F, E, E, F, E, T, E, F, T], [T, F, E, F, T, E, E, E, F, E, T, E, F, T]), ([T, F, E, T, E, F, E, E, F, E, E, T, F, T], [T, F, E, T, F, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4694 (And.intro z_4690 (And.intro z_4696 trivial)))

theorem z_4698 : le (tf [T, F, E, T, E, E, F, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, F, E, T, T, F, E] [([E, F, T, T, E, E, F, E, F, E, T, T, F, E], [F, E, T, T, E, E, F, E, F, E, T, T, F, E]), ([T, F, E, E, T, E, F, E, F, E, T, T, F, E], [T, F, E, E, T, F, E, E, F, E, T, T, F, E]), ([T, F, E, T, E, E, F, E, F, E, T, E, F, T], [T, F, E, T, E, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4695 (And.intro z_4691 (And.intro z_4697 trivial)))

theorem z_4699 : le (tf [F, E, T, T, E, E, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, F, T, E, E, F, T] [([F, E, T, E, T, E, F, E, F, T, E, E, F, T], [F, E, T, E, T, F, E, E, F, T, E, E, F, T]), ([F, E, T, T, E, E, F, E, F, E, T, E, F, T], [F, E, T, T, E, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_952 (And.intro z_4694 trivial))

theorem z_4700 : le (tf [T, F, E, T, E, E, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, F, T, E, E, F, T] [([E, F, T, T, E, E, F, E, F, T, E, E, F, T], [F, E, T, T, E, E, F, E, F, T, E, E, F, T]), ([T, F, E, E, T, E, F, E, F, T, E, E, F, T], [T, F, E, E, T, F, E, E, F, T, E, E, F, T]), ([T, F, E, T, E, E, F, E, F, E, T, E, F, T], [T, F, E, T, E, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4699 (And.intro z_4692 (And.intro z_4697 trivial)))

theorem z_4701 : le (tf [T, E, F, T, E, E, F, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, F, T, E, T, F, E] [([E, T, F, T, E, E, F, E, F, T, E, T, F, E], [E, T, F, T, E, F, E, E, F, T, E, T, F, E]), ([T, E, F, E, T, E, F, E, F, T, E, T, F, E], [T, E, F, E, T, F, E, E, F, T, E, T, F, E]), ([T, E, F, T, E, E, F, E, F, E, T, T, F, E], [T, F, E, T, E, E, F, E, F, E, T, T, F, E]), ([T, E, F, T, E, E, F, E, F, T, E, E, F, T], [T, F, E, T, E, E, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 (And.intro z_4693 (And.intro z_4698 (And.intro z_4700 trivial))))

theorem z_4702 : le (tf [T, F, E, E, T, E, F, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, T, F, E, E, E, F, T] [([E, F, T, E, T, E, F, T, F, E, E, E, F, T], [E, F, T, E, T, F, E, T, F, E, E, E, F, T]), ([T, F, E, E, E, T, F, T, F, E, E, E, F, T], [T, F, E, E, E, T, F, T, F, E, E, F, E, T]), ([T, F, E, E, T, E, F, E, F, T, E, E, F, T], [T, F, E, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_955 (And.intro z_4301 (And.intro z_4692 trivial)))

theorem z_4703 : le (tf [T, E, F, T, E, E, F, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, F, E, E, E, F, T] [([E, T, F, T, E, E, F, T, F, E, E, E, F, T], [F, T, E, T, E, E, F, T, F, E, E, E, F, T]), ([T, E, F, E, T, E, F, T, F, E, E, E, F, T], [T, F, E, E, T, E, F, T, F, E, E, E, F, T]), ([T, E, F, T, E, E, F, E, F, T, E, E, F, T], [T, F, E, T, E, E, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 (And.intro z_4702 (And.intro z_4700 trivial)))

theorem z_4704 : le (tf [T, E, E, T, F, E, F, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, E, E, T, F, E] [([E, T, E, T, F, E, F, T, F, E, E, T, F, E], [E, T, F, T, E, E, F, T, F, E, E, T, F, E]), ([T, E, E, E, F, T, F, T, F, E, E, T, F, E], [T, E, E, F, E, T, F, T, F, E, E, T, F, E]), ([T, E, E, T, F, E, F, E, F, T, E, T, F, E], [T, E, F, T, E, E, F, E, F, T, E, T, F, E]), ([T, E, E, T, F, E, F, T, F, E, E, E, F, T], [T, E, F, T, E, E, F, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_4652 (And.intro z_4701 (And.intro z_4703 trivial))))

theorem z_4705 : le (tf [T, E, E, T, F, E, F, T, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, E, F, T, E, F, E] [([E, T, E, T, F, E, F, T, E, F, T, E, F, E], [E, T, F, T, E, E, F, T, E, F, T, E, F, E]), ([T, E, E, E, F, T, F, T, E, F, T, E, F, E], [T, E, E, F, E, T, F, T, E, F, T, E, F, E]), ([T, E, E, T, F, E, F, E, T, F, T, E, F, E], [T, E, E, T, F, E, F, E, T, F, T, F, E, E]), ([T, E, E, T, F, E, F, T, E, F, E, T, F, E], [T, E, E, T, F, E, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3853 (And.intro z_4653 (And.intro z_4677 (And.intro z_4704 trivial))))

theorem z_4706 : le (tf [E, E, F, T, E, T, F, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, T, F, E, E, F, E] [([E, E, F, E, T, T, F, T, T, F, E, E, F, E], [E, E, F, E, T, T, F, T, T, F, E, F, E, E]), ([E, E, F, T, E, T, F, T, E, F, T, E, F, E], [E, E, F, T, F, T, E, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4619 (And.intro z_3167 trivial))

theorem z_4707 : le (tf [E, F, E, E, T, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, T, T, F, E, E, E, F] [([E, F, E, E, T, T, F, T, E, F, T, E, E, F], [E, F, E, E, T, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3362 trivial)

theorem z_4708 : le (tf [E, E, F, T, E, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, T, F, E, E, E, F] [([E, E, F, E, T, T, F, T, T, F, E, E, E, F], [E, F, E, E, T, T, F, T, T, F, E, E, E, F]), ([E, E, F, T, E, T, F, T, E, F, T, E, E, F], [E, E, F, T, E, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4707 (And.intro z_3377 trivial))

theorem z_4709 : le (tf [E, F, E, T, E, E, F, T, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, T, F, T, T, E, F, E] [([E, F, E, E, T, E, F, T, F, T, T, E, F, E], [E, F, E, E, T, E, F, T, F, T, T, F, E, E]), ([E, F, E, T, E, E, F, T, F, T, E, T, F, E], [F, E, E, T, E, E, F, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3744 (And.intro z_3370 trivial))

theorem z_4710 : le (tf [E, T, F, E, E, E, F, T, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, T, F, T, T, E, F, E] [([E, E, F, T, E, E, F, T, F, T, T, E, F, E], [E, F, E, T, E, E, F, T, F, T, T, E, F, E]), ([E, T, F, E, E, E, F, T, F, T, E, T, F, E], [F, T, E, E, E, E, F, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4709 (And.intro z_2605 trivial))

theorem z_4711 : le (tf [E, T, E, F, E, T, F, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, F, E, F, T, T, E, F, E] [([E, E, T, F, E, T, F, E, F, T, T, E, F, E], [E, E, T, F, E, T, F, E, F, T, T, F, E, E]), ([E, T, E, F, E, E, F, T, F, T, T, E, F, E], [E, T, F, E, E, E, F, T, F, T, T, E, F, E]), ([E, T, E, F, E, T, F, E, F, T, E, T, F, E], [E, T, F, E, E, T, F, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3803 (And.intro z_4710 (And.intro z_3502 trivial)))

theorem z_4712 : le (tf [F, E, T, E, E, F, E, T, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, E, T, T, E, F] [([F, E, E, T, E, F, E, T, F, E, T, T, E, F], [F, E, E, T, E, F, E, T, F, E, T, T, F, E]), ([F, E, T, E, E, F, E, E, F, T, T, T, E, F], [F, E, T, E, E, F, E, E, F, T, T, T, F, E]), ([F, E, T, E, E, F, E, T, F, E, T, E, T, F], [F, E, T, E, E, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3368 (And.intro z_3700 (And.intro z_3757 trivial)))

theorem z_4713 : le (tf [F, E, T, E, F, E, E, E, F, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, F, T, T, T, E, F] [([F, E, E, T, F, E, E, E, F, T, T, T, E, F], [F, E, E, T, F, E, E, E, F, T, T, T, F, E]), ([F, E, T, E, F, E, E, E, F, T, T, E, T, F], [F, E, T, E, F, E, E, E, F, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3365 (And.intro z_3754 trivial))

theorem z_4714 : le (tf [T, F, E, E, F, E, E, E, F, T, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, F, T, T, T, E, F] [([E, F, T, E, F, E, E, E, F, T, T, T, E, F], [F, E, T, E, F, E, E, E, F, T, T, T, E, F]), ([T, F, E, E, F, E, E, E, F, T, T, E, T, F], [T, F, E, E, F, E, E, E, F, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4713 (And.intro z_4426 trivial))

theorem z_4715 : le (tf [T, F, E, E, E, F, E, T, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, E, T, T, E, F] [([E, F, T, E, E, F, E, T, F, E, T, T, E, F], [F, E, T, E, E, F, E, T, F, E, T, T, E, F]), ([T, F, E, E, E, F, E, E, F, T, T, T, E, F], [T, F, E, E, F, E, E, E, F, T, T, T, E, F]), ([T, F, E, E, E, F, E, T, F, E, T, E, T, F], [T, F, E, E, E, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4712 (And.intro z_4714 (And.intro z_4429 trivial)))

theorem z_4716 : le (tf [T, F, E, E, E, E, F, T, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, F, T, E, T, E, F] [([E, F, T, E, E, E, F, T, F, T, E, T, E, F], [E, F, T, E, E, E, F, T, F, T, E, T, F, E]), ([T, F, E, E, E, E, F, T, F, E, T, T, E, F], [T, F, E, E, E, F, E, T, F, E, T, T, E, F]), ([T, F, E, E, E, E, F, T, F, T, E, E, T, F], [T, F, E, E, E, E, F, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3705 (And.intro z_4715 (And.intro z_4431 trivial)))

theorem z_4717 : le (tf [T, E, F, E, E, E, F, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, F, T, T, E, E, F] [([E, T, F, E, E, E, F, T, F, T, T, E, E, F], [E, T, F, E, E, E, F, T, F, T, T, E, F, E]), ([T, E, F, E, E, E, F, T, F, T, E, T, E, F], [T, F, E, E, E, E, F, T, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4710 (And.intro z_4716 trivial))

theorem z_4718 : le (tf [F, E, E, F, E, T, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, E, T, T, E, F] [([F, E, E, F, E, T, E, F, T, E, T, T, E, F], [F, E, E, F, E, T, E, F, T, E, T, T, F, E]), ([F, E, E, F, E, T, T, F, E, E, T, E, T, F], [F, E, E, F, E, T, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_1757 trivial))

theorem z_4719 : le (tf [F, E, F, E, T, E, E, F, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, F, E, T, T, T, E, F] [([F, E, F, E, E, T, E, F, E, T, T, T, E, F], [F, E, F, E, E, T, E, F, E, T, T, T, F, E]), ([F, E, F, E, T, E, E, F, E, T, T, E, T, F], [F, E, F, E, T, E, E, F, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2402 (And.intro z_2263 trivial))

theorem z_4720 : le (tf [F, E, E, F, T, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, E, T, T, E, F] [([F, E, E, F, E, T, E, F, T, E, T, T, E, F], [F, E, E, F, E, T, E, F, T, E, T, T, F, E]), ([F, E, E, F, T, E, E, F, E, T, T, T, E, F], [F, E, F, E, T, E, E, F, E, T, T, T, E, F]), ([F, E, E, F, T, E, E, F, T, E, T, E, T, F], [F, E, E, F, T, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_4719 (And.intro z_4433 trivial)))

theorem z_4721 : le (tf [E, F, E, F, T, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, E, T, T, E, F] [([E, F, E, F, E, T, T, F, E, E, T, T, E, F], [F, E, E, F, E, T, T, F, E, E, T, T, E, F]), ([E, F, E, F, T, E, E, F, T, E, T, T, E, F], [F, E, E, F, T, E, E, F, T, E, T, T, E, F]), ([E, F, E, F, T, E, T, F, E, E, T, E, T, F], [E, F, E, F, T, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4718 (And.intro z_4720 (And.intro z_4434 trivial)))

theorem z_4722 : le (tf [F, F, E, E, E, F, E, T, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, T, E, T, T, E, F] [([F, F, E, E, E, F, E, T, E, T, T, T, E, F], [F, F, E, E, E, F, E, T, E, T, T, T, F, E]), ([F, F, E, E, E, F, E, T, T, E, T, E, T, F], [F, F, E, E, E, F, E, T, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_60 (And.intro z_1606 trivial))

theorem z_4723 : le (tf [F, F, E, E, E, F, T, E, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, T, E, E, T, T, T, E, F] [([F, F, E, E, E, F, E, T, E, T, T, T, E, F], [F, F, E, E, E, F, E, T, E, T, T, T, F, E]), ([F, F, E, E, E, F, T, E, E, T, T, E, T, F], [F, F, E, E, E, F, T, E, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_60 (And.intro z_1607 trivial))

theorem z_4724 : le (tf [F, E, F, E, E, F, T, E, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, T, E, T, E, T, T, E, F] [([F, E, F, E, E, F, E, T, T, E, T, T, E, F], [F, F, E, E, E, F, E, T, T, E, T, T, E, F]), ([F, E, F, E, E, F, T, E, E, T, T, T, E, F], [F, F, E, E, E, F, T, E, E, T, T, T, E, F]), ([F, E, F, E, E, F, T, E, T, E, T, E, T, F], [F, E, F, E, E, F, T, E, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4722 (And.intro z_4723 (And.intro z_1608 trivial)))

theorem z_4725 : le (tf [F, E, E, F, E, F, T, T, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, T, E, E, T, T, E, F] [([F, E, E, F, E, F, T, E, T, E, T, T, E, F], [F, E, F, E, E, F, T, E, T, E, T, T, E, F]), ([F, E, E, F, E, F, T, T, E, E, T, E, T, F], [F, E, E, F, E, F, T, T, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4724 (And.intro z_4435 trivial))

theorem z_4726 : le (tf [F, E, F, E, T, F, E, E, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, F, E, E, E, T, T, T, E, F] [([F, E, F, E, E, F, T, E, E, T, T, T, E, F], [F, F, E, E, E, F, T, E, E, T, T, T, E, F]), ([F, E, F, E, T, F, E, E, E, T, T, E, T, F], [F, E, F, E, T, F, E, E, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4723 (And.intro z_1610 trivial))

theorem z_4727 : le (tf [F, E, E, F, T, F, E, E, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, F, E, E, T, E, T, T, E, F] [([F, E, E, F, E, F, T, E, T, E, T, T, E, F], [F, E, F, E, E, F, T, E, T, E, T, T, E, F]), ([F, E, E, F, T, F, E, E, E, T, T, T, E, F], [F, E, F, E, T, F, E, E, E, T, T, T, E, F]), ([F, E, E, F, T, F, E, E, T, E, T, E, T, F], [F, E, E, F, T, F, E, E, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4724 (And.intro z_4726 (And.intro z_1613 trivial)))

theorem z_4728 : le (tf [E, F, E, F, T, F, E, T, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, T, E, E, T, T, E, F] [([E, F, E, F, E, F, T, T, E, E, T, T, E, F], [F, E, E, F, E, F, T, T, E, E, T, T, E, F]), ([E, F, E, F, T, F, E, E, T, E, T, T, E, F], [F, E, E, F, T, F, E, E, T, E, T, T, E, F]), ([E, F, E, F, T, F, E, T, E, E, T, E, T, F], [E, F, E, F, T, F, E, T, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4725 (And.intro z_4727 (And.intro z_4436 trivial)))

theorem z_4729 : le (tf [F, E, T, F, E, F, E, E, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, F, E, E, E, T, T, T, E, F] [([F, E, E, F, T, F, E, E, E, T, T, T, E, F], [F, E, F, E, T, F, E, E, E, T, T, T, E, F]), ([F, E, T, F, E, F, E, E, E, T, T, E, T, F], [F, E, T, F, E, F, E, E, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4726 (And.intro z_1809 trivial))

theorem z_4730 : le (tf [F, E, T, F, E, E, F, E, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, E, T, E, T, T, E, F] [([F, E, E, F, T, E, F, E, T, E, T, T, E, F], [F, E, E, F, T, F, E, E, T, E, T, T, E, F]), ([F, E, T, F, E, E, F, E, E, T, T, T, E, F], [F, E, T, F, E, F, E, E, E, T, T, T, E, F]), ([F, E, T, F, E, E, F, E, T, E, T, E, T, F], [F, E, T, F, E, E, F, E, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4727 (And.intro z_4729 (And.intro z_1812 trivial)))

theorem z_4731 : le (tf [E, F, T, F, E, E, F, T, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, E, E, T, T, E, F] [([E, F, E, F, T, E, F, T, E, E, T, T, E, F], [E, F, E, F, T, F, E, T, E, E, T, T, E, F]), ([E, F, T, F, E, E, F, E, T, E, T, T, E, F], [F, E, T, F, E, E, F, E, T, E, T, T, E, F]), ([E, F, T, F, E, E, F, T, E, E, T, E, T, F], [E, F, T, F, E, E, F, T, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4728 (And.intro z_4730 (And.intro z_4437 trivial)))

theorem z_4732 : le (tf [E, F, T, F, E, E, T, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, F, E, T, T, E, F] [([E, F, E, F, T, E, T, E, F, E, T, T, E, F], [E, F, E, F, T, E, T, F, E, E, T, T, E, F]), ([E, F, T, F, E, E, E, T, F, E, T, T, E, F], [E, F, T, F, E, E, F, T, E, E, T, T, E, F]), ([E, F, T, F, E, E, T, E, F, E, T, E, T, F], [E, F, T, F, E, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4721 (And.intro z_4731 (And.intro z_4438 trivial)))

theorem z_4733 : le (tf [T, F, F, E, E, E, E, E, F, T, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, T, T, E, F] [([T, F, F, E, E, E, E, E, F, T, T, E, T, F], [T, F, F, E, E, E, E, E, F, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4442 trivial)

theorem z_4734 : le (tf [T, F, E, F, E, E, E, T, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, T, T, E, F] [([E, F, T, F, E, E, E, T, F, E, T, T, E, F], [E, F, T, F, E, E, F, T, E, E, T, T, E, F]), ([T, F, E, F, E, E, E, E, F, T, T, T, E, F], [T, F, F, E, E, E, E, E, F, T, T, T, E, F]), ([T, F, E, F, E, E, E, T, F, E, T, E, T, F], [T, F, E, F, E, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4731 (And.intro z_4733 (And.intro z_4448 trivial)))

theorem z_4735 : le (tf [T, F, E, E, F, E, T, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, E, T, T, E, F] [([E, F, T, E, F, E, T, E, F, E, T, T, E, F], [E, F, T, F, E, E, T, E, F, E, T, T, E, F]), ([T, F, E, E, F, E, E, T, F, E, T, T, E, F], [T, F, E, F, E, E, E, T, F, E, T, T, E, F]), ([T, F, E, E, F, E, T, E, F, E, T, E, T, F], [T, F, E, E, F, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4732 (And.intro z_4734 (And.intro z_4451 trivial)))

theorem z_4736 : le (tf [T, E, F, E, F, T, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, F, E, T, T, E, F] [([E, T, F, E, F, T, E, E, F, E, T, T, E, F], [E, T, F, E, F, T, E, E, F, E, T, T, F, E]), ([T, E, F, E, F, E, T, E, F, E, T, T, E, F], [T, F, E, E, F, E, T, E, F, E, T, T, E, F]), ([T, E, F, E, F, T, E, E, F, E, T, E, T, F], [T, E, F, E, F, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3499 (And.intro z_4735 (And.intro z_4455 trivial)))

theorem z_4737 : le (tf [T, E, F, E, E, T, F, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, F, T, E, T, E, F] [([E, T, F, E, E, T, F, E, F, T, E, T, E, F], [E, T, F, E, E, T, F, E, F, T, E, T, F, E]), ([T, E, F, E, E, E, F, T, F, T, E, T, E, F], [T, F, E, E, E, E, F, T, F, T, E, T, E, F]), ([T, E, F, E, E, T, F, E, F, E, T, T, E, F], [T, E, F, E, F, T, E, E, F, E, T, T, E, F]), ([T, E, F, E, E, T, F, E, F, T, E, E, T, F], [T, E, F, E, E, T, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3502 (And.intro z_4716 (And.intro z_4736 (And.intro z_4457 trivial))))

theorem z_4738 : le (tf [T, E, E, F, E, T, F, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, F, T, T, E, E, F] [([E, T, E, F, E, T, F, E, F, T, T, E, E, F], [E, T, E, F, E, T, F, E, F, T, T, E, F, E]), ([T, E, E, F, E, E, F, T, F, T, T, E, E, F], [T, E, F, E, E, E, F, T, F, T, T, E, E, F]), ([T, E, E, F, E, T, F, E, F, T, E, T, E, F], [T, E, F, E, E, T, F, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4711 (And.intro z_4717 (And.intro z_4737 trivial)))

theorem z_4739 : le (tf [E, T, F, E, E, T, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, F, E, E, T, E, F] [([E, E, F, T, E, T, F, T, F, E, E, T, E, F], [E, E, F, T, E, T, F, T, F, E, E, T, F, E]), ([E, T, F, E, E, T, F, E, F, T, E, T, E, F], [E, T, F, E, E, T, F, E, F, T, E, T, F, E]), ([E, T, F, E, E, T, F, T, F, E, E, E, T, F], [E, T, F, E, E, T, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3376 (And.intro z_3502 (And.intro z_3473 trivial)))

theorem z_4740 : le (tf [T, E, E, F, E, T, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, E, E, T, E, F] [([E, T, E, F, E, T, F, T, F, E, E, T, E, F], [E, T, F, E, E, T, F, T, F, E, E, T, E, F]), ([T, E, E, F, E, T, F, E, F, T, E, T, E, F], [T, E, F, E, E, T, F, E, F, T, E, T, E, F]), ([T, E, E, F, E, T, F, T, F, E, E, E, T, F], [T, E, E, F, E, T, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4739 (And.intro z_4737 (And.intro z_4460 trivial)))

theorem z_4741 : le (tf [E, T, E, F, E, T, F, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, F, T, F, E, T, E, F, E] [([E, E, T, F, E, T, F, T, F, E, T, E, F, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E]), ([E, T, E, F, E, T, F, E, F, T, T, E, F, E], [E, T, F, E, E, T, F, E, F, T, T, E, F, E]), ([E, T, E, F, E, T, F, T, F, E, E, T, F, E], [E, T, F, E, E, T, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4622 (And.intro z_3496 (And.intro z_3170 trivial)))

theorem z_4742 : le (tf [T, E, F, E, E, E, F, T, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, F, T, T, E, F, E] [([E, T, F, E, E, E, F, T, F, T, T, E, F, E], [E, T, F, E, E, F, E, T, F, T, T, E, F, E]), ([T, E, F, E, E, E, F, T, F, T, E, T, F, E], [T, F, E, E, E, E, F, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3495 (And.intro z_4639 trivial))

theorem z_4743 : le (tf [T, E, E, F, E, T, F, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, F, T, T, E, F, E] [([E, T, E, F, E, T, F, E, F, T, T, E, F, E], [E, T, F, E, E, T, F, E, F, T, T, E, F, E]), ([T, E, E, F, E, E, F, T, F, T, T, E, F, E], [T, E, F, E, E, E, F, T, F, T, T, E, F, E]), ([T, E, E, F, E, T, F, E, F, T, E, T, F, E], [T, E, F, E, E, T, F, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3496 (And.intro z_4742 (And.intro z_4650 trivial)))

theorem z_4744 : le (tf [T, E, E, E, F, T, F, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, F, T, F, E, T, E, F, E] [([E, T, E, E, F, T, F, T, F, E, T, E, F, E], [E, T, E, F, E, T, F, T, F, E, T, E, F, E]), ([T, E, E, E, F, T, F, E, F, T, T, E, F, E], [T, E, E, F, E, T, F, E, F, T, T, E, F, E]), ([T, E, E, E, F, T, F, T, F, E, E, T, F, E], [T, E, E, F, E, T, F, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4741 (And.intro z_4743 (And.intro z_4652 trivial)))

theorem z_4745 : le (tf [T, E, E, T, F, E, F, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, F, T, T, E, F, E] [([E, T, E, T, F, E, F, E, F, T, T, E, F, E], [E, T, F, T, E, E, F, E, F, T, T, E, F, E]), ([T, E, E, E, F, T, F, E, F, T, T, E, F, E], [T, E, E, F, E, T, F, E, F, T, T, E, F, E]), ([T, E, E, T, F, E, F, E, F, T, E, T, F, E], [T, E, F, T, E, E, F, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3724 (And.intro z_4743 (And.intro z_4701 trivial)))

theorem z_4746 : le (tf [F, E, F, E, E, E, T, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, F, T, T, E, E, F] [([F, E, F, E, E, E, T, T, F, T, E, T, E, F], [F, E, F, E, E, E, T, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 trivial)

theorem z_4747 : le (tf [F, E, E, F, E, T, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, T, T, E, E, F] [([F, E, E, F, E, E, T, T, F, T, T, E, E, F], [F, E, F, E, E, E, T, T, F, T, T, E, E, F]), ([F, E, E, F, E, T, E, T, F, T, E, T, E, F], [F, E, E, F, E, T, E, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4746 (And.intro z_2347 trivial))

theorem z_4748 : le (tf [F, E, E, T, F, E, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, T, T, E, E, F] [([F, E, E, E, F, T, E, T, F, T, T, E, E, F], [F, E, E, F, E, T, E, T, F, T, T, E, E, F]), ([F, E, E, T, F, E, E, T, F, T, E, T, E, F], [F, E, E, T, F, E, E, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4747 (And.intro z_2361 trivial))

theorem z_4749 : le (tf [F, E, E, T, E, F, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, F, T, T, E, E, F] [([F, E, E, E, T, F, T, E, F, T, T, E, E, F], [F, E, E, E, T, F, T, E, F, T, T, E, F, E]), ([F, E, E, T, E, F, E, T, F, T, T, E, E, F], [F, E, E, T, F, E, E, T, F, T, T, E, E, F]), ([F, E, E, T, E, F, T, E, F, T, E, T, E, F], [F, E, E, T, E, F, T, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3014 (And.intro z_4748 (And.intro z_2366 trivial)))

theorem z_4750 : le (tf [E, F, E, T, E, F, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, F, E, T, E, E, F] [([E, F, E, E, T, F, T, T, F, E, T, E, E, F], [F, E, E, E, T, F, T, T, F, E, T, E, E, F]), ([E, F, E, T, E, F, T, E, F, T, T, E, E, F], [F, E, E, T, E, F, T, E, F, T, T, E, E, F]), ([E, F, E, T, E, F, T, T, F, E, E, T, E, F], [E, F, E, T, E, F, T, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4614 (And.intro z_4749 (And.intro z_2368 trivial)))

theorem z_4751 : le (tf [E, F, E, T, T, F, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, F, T, T, E, E, F] [([E, F, E, T, E, F, T, E, F, T, T, E, E, F], [F, E, E, T, E, F, T, E, F, T, T, E, E, F]), ([E, F, E, T, T, F, E, E, F, T, E, T, E, F], [E, F, E, T, T, F, E, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4749 (And.intro z_2371 trivial))

theorem z_4752 : le (tf [E, E, F, T, T, F, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, F, E, T, E, E, F] [([E, E, F, T, E, F, T, T, F, E, T, E, E, F], [E, F, E, T, E, F, T, T, F, E, T, E, E, F]), ([E, E, F, T, T, F, E, E, F, T, T, E, E, F], [E, F, E, T, T, F, E, E, F, T, T, E, E, F]), ([E, E, F, T, T, F, E, T, F, E, E, T, E, F], [E, E, F, T, T, F, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4750 (And.intro z_4751 (And.intro z_2373 trivial)))

theorem z_4753 : le (tf [F, E, E, E, F, T, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, F, T, T, E, E, F] [([F, E, E, E, F, T, E, T, F, T, T, E, E, F], [F, E, E, F, E, T, E, T, F, T, T, E, E, F]), ([F, E, E, E, F, T, T, E, F, T, E, T, E, F], [F, E, E, E, F, T, T, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4747 (And.intro z_2376 trivial))

theorem z_4754 : le (tf [E, F, E, T, F, E, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, F, T, T, E, E, F] [([E, F, E, E, F, T, T, E, F, T, T, E, E, F], [F, E, E, E, F, T, T, E, F, T, T, E, E, F]), ([E, F, E, T, F, E, E, T, F, T, T, E, E, F], [F, E, E, T, F, E, E, T, F, T, T, E, E, F]), ([E, F, E, T, F, E, T, E, F, T, E, T, E, F], [E, F, E, T, F, E, T, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4753 (And.intro z_4748 (And.intro z_2377 trivial)))

theorem z_4755 : le (tf [E, T, F, F, E, E, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, F, T, T, E, E, F] [([E, T, F, F, E, E, E, T, F, T, E, T, E, F], [E, T, F, F, E, E, E, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2391 trivial)

theorem z_4756 : le (tf [E, T, F, E, F, E, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, F, T, T, E, E, F] [([E, E, F, T, F, E, T, E, F, T, T, E, E, F], [E, F, E, T, F, E, T, E, F, T, T, E, E, F]), ([E, T, F, E, F, E, E, T, F, T, T, E, E, F], [E, T, F, F, E, E, E, T, F, T, T, E, E, F]), ([E, T, F, E, F, E, T, E, F, T, E, T, E, F], [E, T, F, E, F, E, T, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4754 (And.intro z_4755 (And.intro z_2397 trivial)))

theorem z_4757 : le (tf [E, T, F, E, E, F, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, F, E, T, E, E, F] [([E, E, F, T, E, F, T, T, F, E, T, E, E, F], [E, F, E, T, E, F, T, T, F, E, T, E, E, F]), ([E, T, F, E, E, F, T, E, F, T, T, E, E, F], [E, T, F, E, F, E, T, E, F, T, T, E, E, F]), ([E, T, F, E, E, F, T, T, F, E, E, T, E, F], [E, T, F, E, E, F, T, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4750 (And.intro z_4756 (And.intro z_2400 trivial)))

theorem z_4758 : le (tf [E, T, F, E, T, F, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, F, T, T, E, E, F] [([E, E, F, T, T, F, E, E, F, T, T, E, E, F], [E, F, E, T, T, F, E, E, F, T, T, E, E, F]), ([E, T, F, E, E, F, T, E, F, T, T, E, E, F], [E, T, F, E, F, E, T, E, F, T, T, E, E, F]), ([E, T, F, E, T, F, E, E, F, T, E, T, E, F], [E, T, F, E, T, F, E, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4751 (And.intro z_4756 (And.intro z_2436 trivial)))

theorem z_4759 : le (tf [E, T, F, T, E, E, F, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, F, T, T, E, E, F] [([E, T, F, E, T, E, F, E, F, T, T, E, E, F], [E, T, F, E, T, F, E, E, F, T, T, E, E, F]), ([E, T, F, T, E, E, F, E, F, T, E, T, E, F], [E, T, F, T, E, E, F, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4758 (And.intro z_2449 trivial))

theorem z_4760 : le (tf [F, E, F, E, E, E, F, T, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, T, T, E, T, F, E] [([F, E, F, E, E, E, F, T, T, E, T, T, F, E], [F, F, E, E, E, E, F, T, T, E, T, T, F, E]), ([F, E, F, E, E, E, F, T, T, T, E, E, F, T], [F, F, E, E, E, E, F, T, T, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 (And.intro z_2356 trivial))

theorem z_4761 : le (tf [F, E, E, F, E, T, F, E, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, T, T, E, T, F, E] [([F, E, E, F, E, E, F, T, T, T, E, T, F, E], [F, E, F, E, E, E, F, T, T, T, E, T, F, E]), ([F, E, E, F, E, T, F, E, T, E, T, T, F, E], [F, E, F, E, E, T, F, E, T, E, T, T, F, E]), ([F, E, E, F, E, T, F, E, T, T, E, E, F, T], [F, E, F, E, E, T, F, E, T, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4760 (And.intro z_2349 (And.intro z_2357 trivial)))

theorem z_4762 : le (tf [E, F, E, F, E, T, F, T, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, F, E, T, F, T, E, T, E, T, F, E] [([E, F, E, F, E, T, F, E, T, T, E, T, F, E], [F, E, E, F, E, T, F, E, T, T, E, T, F, E]), ([E, F, E, F, E, T, F, T, E, E, T, T, F, E], [F, E, E, F, E, T, F, T, E, E, T, T, F, E]), ([E, F, E, F, E, T, F, T, E, T, E, E, F, T], [F, E, E, F, E, T, F, T, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4761 (And.intro z_2350 (And.intro z_2358 trivial)))

theorem z_4763 : le (tf [F, E, E, F, T, E, F, E, T, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, F, E, T, T, E, T, E, F] [([F, E, E, F, E, T, F, E, T, T, E, T, E, F], [F, E, E, F, E, T, F, E, T, T, E, T, F, E]), ([F, E, E, F, T, E, F, E, T, E, T, T, E, F], [F, E, E, F, T, F, E, E, T, E, T, T, E, F]), ([F, E, E, F, T, E, F, E, T, T, E, E, T, F], [F, E, E, F, T, E, F, E, T, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4761 (And.intro z_4727 (And.intro z_1615 trivial)))

theorem z_4764 : le (tf [E, F, E, F, T, E, F, T, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, F, T, E, T, E, T, E, F] [([E, F, E, F, E, T, F, T, E, T, E, T, E, F], [E, F, E, F, E, T, F, T, E, T, E, T, F, E]), ([E, F, E, F, T, E, F, E, T, T, E, T, E, F], [F, E, E, F, T, E, F, E, T, T, E, T, E, F]), ([E, F, E, F, T, E, F, T, E, E, T, T, E, F], [E, F, E, F, T, F, E, T, E, E, T, T, E, F]), ([E, F, E, F, T, E, F, T, E, T, E, E, T, F], [E, F, E, F, T, E, F, T, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4762 (And.intro z_4763 (And.intro z_4728 (And.intro z_4463 trivial))))

theorem z_4765 : le (tf [E, F, T, F, E, E, E, T, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, F, T, E, T, E, F] [([E, F, E, F, T, E, E, T, F, T, E, T, E, F], [E, F, E, F, T, E, F, T, E, T, E, T, E, F]), ([E, F, T, F, E, E, E, T, F, E, T, T, E, F], [E, F, T, F, E, E, F, T, E, E, T, T, E, F]), ([E, F, T, F, E, E, E, T, F, T, E, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4764 (And.intro z_4731 (And.intro z_4465 trivial)))

theorem z_4766 : le (tf [E, F, T, E, F, E, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, F, T, E, T, E, F] [([E, F, E, T, F, E, T, E, F, T, E, T, E, F], [E, F, E, T, F, E, T, E, F, T, E, T, F, E]), ([E, F, T, E, F, E, E, T, F, T, E, T, E, F], [E, F, T, F, E, E, E, T, F, T, E, T, E, F]), ([E, F, T, E, F, E, T, E, F, E, T, T, E, F], [E, F, T, F, E, E, T, E, F, E, T, T, E, F]), ([E, F, T, E, F, E, T, E, F, T, E, E, T, F], [E, F, T, E, F, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2377 (And.intro z_4765 (And.intro z_4732 (And.intro z_4467 trivial))))

theorem z_4767 : le (tf [T, F, E, E, F, E, E, T, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, E, T, E, F] [([E, F, T, E, F, E, E, T, F, T, E, T, E, F], [E, F, T, F, E, E, E, T, F, T, E, T, E, F]), ([T, F, E, E, F, E, E, T, F, E, T, T, E, F], [T, F, E, F, E, E, E, T, F, E, T, T, E, F]), ([T, F, E, E, F, E, E, T, F, T, E, E, T, F], [T, F, E, E, F, E, E, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4765 (And.intro z_4734 (And.intro z_4469 trivial)))

theorem z_4768 : le (tf [T, F, E, E, E, F, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, E, T, E, F] [([E, F, T, E, E, F, T, E, F, T, E, T, E, F], [E, F, T, E, F, E, T, E, F, T, E, T, E, F]), ([T, F, E, E, E, F, E, T, F, T, E, T, E, F], [T, F, E, E, F, E, E, T, F, T, E, T, E, F]), ([T, F, E, E, E, F, T, E, F, E, T, T, E, F], [T, F, E, E, F, E, T, E, F, E, T, T, E, F]), ([T, F, E, E, E, F, T, E, F, T, E, E, T, F], [T, F, E, E, E, F, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4766 (And.intro z_4767 (And.intro z_4735 (And.intro z_4471 trivial))))

theorem z_4769 : le (tf [F, E, T, F, E, E, E, F, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, E, T, T, T, E, F] [([F, E, E, F, T, E, E, F, E, T, T, T, E, F], [F, E, F, E, T, E, E, F, E, T, T, T, E, F]), ([F, E, T, F, E, E, E, F, E, T, T, E, T, F], [F, E, T, F, E, E, E, F, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4719 (And.intro z_2267 trivial))

theorem z_4770 : le (tf [F, E, T, E, F, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, F, T, E, T, T, E, F] [([F, E, E, T, F, E, E, F, T, E, T, T, E, F], [F, E, E, T, F, E, E, F, T, E, T, T, F, E]), ([F, E, T, E, F, E, E, F, E, T, T, T, E, F], [F, E, T, F, E, E, E, F, E, T, T, T, E, F]), ([F, E, T, E, F, E, E, F, T, E, T, E, T, F], [F, E, T, E, F, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2408 (And.intro z_4769 (And.intro z_4472 trivial)))

theorem z_4771 : le (tf [T, F, E, F, E, E, E, F, E, T, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, E, T, T, T, E, F] [([E, F, T, F, E, E, E, F, E, T, T, T, E, F], [F, E, T, F, E, E, E, F, E, T, T, T, E, F]), ([T, F, E, F, E, E, E, F, E, T, T, E, T, F], [T, F, E, F, E, E, E, F, E, T, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4769 (And.intro z_4473 trivial))

theorem z_4772 : le (tf [T, F, E, E, F, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, F, T, E, T, T, E, F] [([E, F, T, E, F, E, E, F, T, E, T, T, E, F], [F, E, T, E, F, E, E, F, T, E, T, T, E, F]), ([T, F, E, E, F, E, E, F, E, T, T, T, E, F], [T, F, E, F, E, E, E, F, E, T, T, T, E, F]), ([T, F, E, E, F, E, E, F, T, E, T, E, T, F], [T, F, E, E, F, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4770 (And.intro z_4771 (And.intro z_4476 trivial)))

theorem z_4773 : le (tf [T, E, F, E, F, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, T, F, E, E, T, T, E, F] [([E, T, F, E, F, E, T, F, E, E, T, T, E, F], [E, T, F, E, F, E, T, F, E, E, T, T, F, E]), ([T, E, F, E, F, E, E, F, T, E, T, T, E, F], [T, F, E, E, F, E, E, F, T, E, T, T, E, F]), ([T, E, F, E, F, E, T, F, E, E, T, E, T, F], [T, E, F, E, F, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2428 (And.intro z_4772 (And.intro z_4481 trivial)))

theorem z_4774 : le (tf [T, E, F, E, T, F, E, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, F, E, E, T, T, E, F] [([E, T, F, E, T, F, E, F, E, E, T, T, E, F], [E, T, F, E, T, F, E, F, E, E, T, T, F, E]), ([T, E, F, E, E, F, T, F, E, E, T, T, E, F], [T, E, F, E, F, E, T, F, E, E, T, T, E, F]), ([T, E, F, E, T, F, E, F, E, E, T, E, T, F], [T, E, F, E, T, F, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 (And.intro z_4773 (And.intro z_4493 trivial)))

theorem z_4775 : le (tf [T, E, F, E, T, F, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, E, T, E, F] [([E, T, F, E, T, F, E, E, F, T, E, T, E, F], [E, T, F, E, T, F, E, E, F, T, E, T, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, E, F, T, E, F, T, E, T, E, F]), ([T, E, F, E, T, F, E, E, F, E, T, T, E, F], [T, E, F, E, T, F, E, F, E, E, T, T, E, F]), ([T, E, F, E, T, F, E, E, F, T, E, E, T, F], [T, E, F, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_4768 (And.intro z_4774 (And.intro z_4499 trivial))))

theorem z_4776 : le (tf [T, E, F, T, E, F, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, F, E, E, F, E, T, T, E, F] [([E, T, F, T, E, F, E, E, F, E, T, T, E, F], [E, T, F, T, E, F, E, E, F, E, T, T, F, E]), ([T, E, F, E, T, F, E, E, F, E, T, T, E, F], [T, E, F, E, T, F, E, F, E, E, T, T, E, F]), ([T, E, F, T, E, F, E, E, F, E, T, E, T, F], [T, E, F, T, E, F, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2447 (And.intro z_4774 (And.intro z_4503 trivial)))

theorem z_4777 : le (tf [T, E, F, T, E, E, F, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, F, T, E, T, E, F] [([E, T, F, T, E, E, F, E, F, T, E, T, E, F], [E, T, F, T, E, E, F, E, F, T, E, T, F, E]), ([T, E, F, E, T, E, F, E, F, T, E, T, E, F], [T, E, F, E, T, F, E, E, F, T, E, T, E, F]), ([T, E, F, T, E, E, F, E, F, E, T, T, E, F], [T, E, F, T, E, F, E, E, F, E, T, T, E, F]), ([T, E, F, T, E, E, F, E, F, T, E, E, T, F], [T, E, F, T, E, E, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_4775 (And.intro z_4776 (And.intro z_4506 trivial))))

theorem z_4778 : le (tf [T, E, E, T, F, E, F, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, F, T, T, E, E, F] [([E, T, E, T, F, E, F, E, F, T, T, E, E, F], [E, T, F, T, E, E, F, E, F, T, T, E, E, F]), ([T, E, E, E, F, T, F, E, F, T, T, E, E, F], [T, E, E, F, E, T, F, E, F, T, T, E, E, F]), ([T, E, E, T, F, E, F, E, F, T, E, T, E, F], [T, E, F, T, E, E, F, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4759 (And.intro z_4738 (And.intro z_4777 trivial)))

theorem z_4779 : le (tf [E, T, F, E, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, F, E, E, T, E, F] [([E, E, F, T, T, F, E, T, F, E, E, T, E, F], [E, E, F, T, T, F, E, T, F, E, E, T, F, E]), ([E, T, F, E, E, F, T, T, F, E, E, T, E, F], [E, T, F, E, E, F, T, T, F, E, E, T, F, E]), ([E, T, F, E, T, F, E, E, F, T, E, T, E, F], [E, T, F, E, T, F, E, E, F, T, E, T, F, E]), ([E, T, F, E, T, F, E, T, F, E, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 (And.intro z_2400 (And.intro z_2436 (And.intro z_1941 trivial))))

theorem z_4780 : le (tf [E, T, F, T, E, E, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, F, E, E, T, E, F] [([E, T, F, E, T, E, F, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, E, F]), ([E, T, F, T, E, E, F, E, F, T, E, T, E, F], [E, T, F, T, E, E, F, E, F, T, E, T, F, E]), ([E, T, F, T, E, E, F, T, F, E, E, E, T, F], [E, T, F, T, E, E, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4779 (And.intro z_2449 (And.intro z_1973 trivial)))

theorem z_4781 : le (tf [T, E, E, T, F, E, F, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, E, E, T, E, F] [([E, T, E, T, F, E, F, T, F, E, E, T, E, F], [E, T, F, T, E, E, F, T, F, E, E, T, E, F]), ([T, E, E, E, F, T, F, T, F, E, E, T, E, F], [T, E, E, F, E, T, F, T, F, E, E, T, E, F]), ([T, E, E, T, F, E, F, E, F, T, E, T, E, F], [T, E, F, T, E, E, F, E, F, T, E, T, E, F]), ([T, E, E, T, F, E, F, T, F, E, E, E, T, F], [T, E, E, T, F, E, F, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4780 (And.intro z_4740 (And.intro z_4777 (And.intro z_4527 trivial))))

theorem z_4782 : le (tf [E, T, F, T, E, T, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, F, T, E, E, E, F] [([E, T, F, E, T, T, F, E, F, T, E, E, E, F], [E, T, F, E, T, T, F, E, F, T, E, E, F, E]), ([E, T, F, T, E, E, F, T, F, T, E, E, E, F], [E, T, F, T, E, E, F, T, F, T, E, E, F, E]), ([E, T, F, T, E, T, F, E, F, E, T, E, E, F], [E, T, F, T, E, T, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1997 (And.intro z_1999 (And.intro z_1557 trivial)))

theorem z_4783 : le (tf [T, E, E, F, E, T, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, F, T, E, E, F, E] [([E, T, E, F, E, T, F, T, F, T, E, E, F, E], [E, T, F, E, E, T, F, T, F, T, E, E, F, E]), ([T, E, E, F, E, T, F, T, F, E, T, E, F, E], [T, E, E, F, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2974 (And.intro z_4303 trivial))

theorem z_4784 : le (tf [T, E, E, T, F, E, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, F, T, E, E, F, E] [([E, T, E, T, F, E, F, T, F, T, E, E, F, E], [E, T, F, T, E, E, F, T, F, T, E, E, F, E]), ([T, E, E, E, F, T, F, T, F, T, E, E, F, E], [T, E, E, F, E, T, F, T, F, T, E, E, F, E]), ([T, E, E, T, F, E, F, T, F, E, T, E, F, E], [T, E, E, T, F, E, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1999 (And.intro z_4783 (And.intro z_4396 trivial)))

theorem z_4785 : le (tf [T, E, E, T, F, T, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, E, F, T, E, E, E, F] [([E, T, E, T, F, T, F, E, F, T, E, E, E, F], [E, T, F, T, E, T, F, E, F, T, E, E, E, F]), ([T, E, E, T, F, E, F, T, F, T, E, E, E, F], [T, E, E, T, F, E, F, T, F, T, E, E, F, E]), ([T, E, E, T, F, T, F, E, F, E, T, E, E, F], [T, E, E, T, F, T, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4782 (And.intro z_4784 (And.intro z_4401 trivial)))

theorem z_4786 : le (tf [E, F, E, E, T, T, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, T, F, T, E, E, F, E] [([E, F, E, E, T, T, F, T, F, E, T, E, F, E], [E, F, E, E, T, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3411 trivial)

theorem z_4787 : le (tf [E, E, F, T, E, T, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, F, T, E, E, F, E] [([E, E, F, E, T, T, F, T, F, T, E, E, F, E], [E, F, E, E, T, T, F, T, F, T, E, E, F, E]), ([E, E, F, T, E, T, F, T, F, E, T, E, F, E], [E, E, F, T, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4786 (And.intro z_3440 trivial))

theorem z_4788 : le (tf [E, E, F, E, T, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, T, T, F, E, E, E, F] [([E, E, F, E, T, T, F, T, E, F, T, E, E, F], [E, E, F, E, T, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2790 trivial)

theorem z_4789 : le (tf [E, E, T, F, E, T, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, T, T, F, E, E, E, F] [([E, E, E, F, T, T, F, T, T, F, E, E, E, F], [E, E, F, E, T, T, F, T, T, F, E, E, E, F]), ([E, E, T, F, E, T, F, T, E, F, T, E, E, F], [E, E, T, F, E, T, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4788 (And.intro z_2817 trivial))

theorem z_4790 : le (tf [E, E, T, T, F, E, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, F, T, T, F, E, E, E, F] [([E, E, T, E, F, T, F, T, T, F, E, E, E, F], [E, E, T, F, E, T, F, T, T, F, E, E, E, F]), ([E, E, T, T, F, E, F, T, E, F, T, E, E, F], [E, E, T, T, F, E, F, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4789 (And.intro z_2833 trivial))

theorem z_4791 : le (tf [E, E, F, E, T, T, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, T, F, T, E, E, F, E] [([E, E, F, E, T, T, F, T, F, E, T, E, F, E], [E, E, F, E, T, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3490 trivial)

theorem z_4792 : le (tf [E, E, T, F, E, T, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, T, F, T, E, E, F, E] [([E, E, E, F, T, T, F, T, F, T, E, E, F, E], [E, E, F, E, T, T, F, T, F, T, E, E, F, E]), ([E, E, T, F, E, T, F, T, F, E, T, E, F, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4791 (And.intro z_4622 trivial))

theorem z_4793 : le (tf [E, E, T, T, F, F, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, F, E, E, E, T, F, T, E] [([E, E, T, T, F, F, F, E, E, E, T, F, E, T], [E, E, T, T, F, F, F, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2827 trivial)

theorem z_4794 : le (tf [E, E, T, T, F, F, E, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, F, E, T, E, F, T, E] [([E, E, T, T, F, F, E, F, E, E, T, F, T, E], [E, E, T, T, F, F, F, E, E, E, T, F, T, E]), ([E, E, T, T, F, F, E, F, E, T, E, F, E, T], [E, E, T, T, F, F, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4793 (And.intro z_2828 trivial))

theorem z_4795 : le (tf [E, E, T, T, F, F, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, E, F, T, T, F, E, E] [([E, E, T, T, F, F, E, E, F, T, E, F, T, E], [E, E, T, T, F, F, E, F, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4794 trivial)

theorem z_4796 : le (tf [E, E, T, T, F, F, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, F, E, T, F, E, E, T] [([E, E, T, T, F, F, E, F, E, E, F, T, E, T], [E, E, T, T, F, F, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1106 trivial)

theorem z_4797 : le (tf [E, E, T, T, F, F, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, T, F, E, F, E, E, T] [([E, E, T, T, F, F, E, E, F, T, F, E, E, T], [E, E, T, T, F, F, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4796 trivial)

theorem z_4798 : le (tf [E, E, T, T, F, F, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, T, F, E, E, F, T, E] [([E, E, T, T, F, F, E, E, F, T, E, F, T, E], [E, E, T, T, F, F, E, F, E, T, E, F, T, E]), ([E, E, T, T, F, F, E, T, F, E, E, F, E, T], [E, E, T, T, F, F, E, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4794 (And.intro z_4797 trivial))

theorem z_4799 : le (tf [E, E, T, T, F, E, F, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, F, T, F, E, T, F, E, E] [([E, E, T, E, F, T, F, T, F, E, T, F, E, E], [E, E, T, F, E, T, F, T, F, E, T, F, E, E]), ([E, E, T, T, F, E, F, E, F, T, T, F, E, E], [E, E, T, T, F, F, E, E, F, T, T, F, E, E]), ([E, E, T, T, F, E, F, T, F, E, E, F, T, E], [E, E, T, T, F, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4622 (And.intro z_4795 (And.intro z_4798 trivial)))

theorem z_4800 : le (tf [E, E, T, T, F, E, F, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, F, T, F, T, E, E, F, E] [([E, E, T, E, F, T, F, T, F, T, E, E, F, E], [E, E, T, F, E, T, F, T, F, T, E, E, F, E]), ([E, E, T, T, F, E, F, T, F, E, T, E, F, E], [E, E, T, T, F, E, F, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4792 (And.intro z_4799 trivial))

theorem z_4801 : le (tf [E, E, T, T, F, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4802 : le (tf [E, E, T, T, F, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, E, E, T, F, E] [([E, E, T, T, F, T, F, F, E, E, E, E, F, T], [E, E, T, T, F, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4801 trivial)

theorem z_4803 : le (tf [E, E, T, T, F, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, F, E, E, T, E, E, F] [([E, E, T, T, F, T, F, F, E, E, E, T, E, F], [E, E, T, T, F, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4802 trivial)

theorem z_4804 : le (tf [E, E, T, T, F, T, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, E, F, T, E, E, E, F] [([E, E, T, T, F, E, F, T, F, T, E, E, E, F], [E, E, T, T, F, E, F, T, F, T, E, E, F, E]), ([E, E, T, T, F, T, F, E, F, E, T, E, E, F], [E, E, T, T, F, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4800 (And.intro z_4803 trivial))

theorem z_4805 : le (tf [E, E, T, T, F, T, F, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, T, F, E, T, E, F, E, E, F] [([E, E, T, T, F, E, F, T, T, E, F, E, E, F], [E, E, T, T, F, E, F, T, T, F, E, E, E, F]), ([E, E, T, T, F, T, F, E, E, T, F, E, E, F], [E, E, T, T, F, T, F, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4790 (And.intro z_4804 trivial))

theorem z_4806 : le (tf [E, T, F, T, E, E, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, T, E, F, E, E, F] [([E, T, F, E, T, E, T, F, T, E, F, E, E, F], [E, T, F, E, T, E, T, F, T, E, F, E, F, E]), ([E, T, F, T, E, E, T, F, E, T, F, E, E, F], [E, T, F, T, E, E, T, F, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2493 (And.intro z_2524 trivial))

theorem z_4807 : le (tf [E, T, F, E, T, T, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, T, F, E, E, F] [([E, E, F, T, T, T, F, E, E, T, F, E, E, F], [E, E, F, T, T, T, F, E, E, T, F, E, F, E]), ([E, T, F, E, T, E, F, T, E, T, F, E, E, F], [E, T, F, E, T, E, F, T, E, T, F, E, F, E]), ([E, T, F, E, T, T, F, E, E, E, F, T, E, F], [E, T, F, E, T, T, F, E, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3025 (And.intro z_3028 (And.intro z_3032 trivial)))

theorem z_4808 : le (tf [E, T, F, T, E, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, T, E, E, F, T, E, F] [([E, T, F, E, T, F, E, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, F, E]), ([E, T, F, T, E, F, E, E, T, E, F, T, E, F], [E, T, F, T, E, F, E, E, T, E, F, T, F, E]), ([E, T, F, T, E, F, E, T, E, E, F, E, T, F], [E, T, F, T, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3027 (And.intro z_2511 (And.intro z_4263 trivial)))

theorem z_4809 : le (tf [E, F, E, T, T, T, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, F, E, E, E, T, F] [([E, F, E, T, T, E, F, T, F, E, E, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4245 trivial)

theorem z_4810 : le (tf [E, T, F, E, T, T, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, F, E, E, E, T, F] [([E, E, F, T, T, T, F, E, F, E, E, E, T, F], [E, F, E, T, T, T, F, E, F, E, E, E, T, F]), ([E, T, F, E, T, E, F, T, F, E, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4809 (And.intro z_4258 trivial))

theorem z_4811 : le (tf [E, T, F, T, E, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, T, E, F, E, E, T, F] [([E, T, F, E, T, F, E, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, E, T, F]), ([E, T, F, T, E, F, E, E, T, F, E, E, T, F], [E, T, F, T, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4258 (And.intro z_4262 trivial))

theorem z_4812 : le (tf [E, T, F, T, E, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, E, F, E, E, T, F] [([E, T, F, E, T, T, F, E, E, F, E, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, E, T, F]), ([E, T, F, T, E, E, F, T, E, F, E, E, T, F], [E, T, F, T, E, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4810 (And.intro z_4811 trivial))

theorem z_4813 : le (tf [E, T, F, T, E, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, E, E, F, T, E, F] [([E, T, F, E, T, T, F, E, E, E, F, T, E, F], [E, T, F, E, T, T, F, E, E, E, F, T, F, E]), ([E, T, F, T, E, E, F, T, E, E, F, T, E, F], [E, T, F, T, E, F, E, T, E, E, F, T, E, F]), ([E, T, F, T, E, T, F, E, E, E, F, E, T, F], [E, T, F, T, E, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3032 (And.intro z_4808 (And.intro z_4812 trivial)))

theorem z_4814 : le (tf [E, T, F, T, E, T, E, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, E, F, E, T, F, E, E, F] [([E, T, F, E, T, T, E, F, E, T, F, E, E, F], [E, T, F, E, T, T, F, E, E, T, F, E, E, F]), ([E, T, F, T, E, E, T, F, E, T, F, E, E, F], [E, T, F, T, E, E, T, F, E, T, F, E, F, E]), ([E, T, F, T, E, T, E, F, E, E, F, T, E, F], [E, T, F, T, E, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4807 (And.intro z_2524 (And.intro z_4813 trivial)))

theorem z_4815 : le (tf [E, T, E, T, F, T, E, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, T, E, F, T, E, F, E, E, F] [([E, E, T, T, F, T, E, F, T, E, F, E, E, F], [E, E, T, T, F, T, F, E, T, E, F, E, E, F]), ([E, T, E, T, F, E, T, F, T, E, F, E, E, F], [E, T, F, T, E, E, T, F, T, E, F, E, E, F]), ([E, T, E, T, F, T, E, F, E, T, F, E, E, F], [E, T, F, T, E, T, E, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4805 (And.intro z_4806 (And.intro z_4814 trivial)))

theorem z_4816 : le (tf [F, E, E, E, T, T, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, T, E, F, E, E, F] [([F, E, E, E, T, T, T, F, E, T, F, E, E, F], [F, E, E, E, T, T, T, F, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1189 trivial)

theorem z_4817 : le (tf [E, F, E, T, E, T, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, T, E, F, E, E, F] [([E, F, E, E, T, T, T, F, T, E, F, E, E, F], [F, E, E, E, T, T, T, F, T, E, F, E, E, F]), ([E, F, E, T, E, T, T, F, E, T, F, E, E, F], [E, F, E, T, E, T, T, F, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4816 (And.intro z_1190 trivial))

theorem z_4818 : le (tf [E, T, F, E, E, T, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, T, E, F, E, E, F] [([E, E, F, T, E, T, T, F, T, E, F, E, E, F], [E, F, E, T, E, T, T, F, T, E, F, E, E, F]), ([E, T, F, E, E, T, T, F, E, T, F, E, E, F], [E, T, F, E, E, T, T, F, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4817 (And.intro z_1265 trivial))

theorem z_4819 : le (tf [T, E, E, F, E, T, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, T, E, F, E, E, F] [([E, T, E, F, E, T, T, F, T, E, F, E, E, F], [E, T, F, E, E, T, T, F, T, E, F, E, E, F]), ([T, E, E, F, E, T, T, F, E, T, F, E, E, F], [T, E, F, E, E, T, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4818 (And.intro z_4039 trivial))

theorem z_4820 : le (tf [T, F, F, E, E, F, E, E, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4821 : le (tf [T, F, F, E, E, E, F, E, E, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, T, E, T, F, T] [([T, F, F, E, E, E, F, E, E, E, T, T, F, T], [T, F, F, E, E, F, E, E, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4820 trivial)

theorem z_4822 : le (tf [T, F, F, E, E, E, E, F, T, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, T, E, E, T, F, T] [([T, F, F, E, E, E, E, F, E, T, E, T, F, T], [T, F, F, E, E, E, F, E, E, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4821 trivial)

theorem z_4823 : le (tf [T, F, F, E, E, E, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, F, E, T, F, T] [([T, F, F, E, E, E, E, E, T, F, E, T, F, T], [T, F, F, E, E, E, E, F, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4822 trivial)

theorem z_4824 : le (tf [T, F, F, E, E, E, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, T, F, E, F, T] [([T, F, F, E, E, E, E, E, T, T, F, E, F, T], [T, F, F, E, E, E, E, E, T, T, F, F, E, T]), ([T, F, F, E, E, E, E, T, E, E, F, T, F, T], [T, F, F, E, E, E, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3902 (And.intro z_4823 trivial))

theorem z_4825 : le (tf [T, F, E, F, E, E, E, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, T, E, F, E, F, T] [([E, F, T, F, E, E, E, T, T, E, F, E, F, T], [F, E, T, F, E, E, E, T, T, E, F, E, F, T]), ([T, F, E, F, E, E, E, T, E, T, F, E, F, T], [T, F, F, E, E, E, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1360 (And.intro z_4824 trivial))

theorem z_4826 : le (tf [T, F, E, E, F, E, E, T, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, E, F, T, F, E] [([E, F, T, E, F, E, E, T, T, E, F, T, F, E], [E, F, T, F, E, E, E, T, T, E, F, T, F, E]), ([T, F, E, E, F, E, E, T, E, T, F, T, F, E], [T, F, E, E, F, E, E, T, F, T, E, T, F, E]), ([T, F, E, E, F, E, E, T, T, E, F, E, F, T], [T, F, E, F, E, E, E, T, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3098 (And.intro z_4680 (And.intro z_4825 trivial)))

theorem z_4827 : le (tf [T, F, E, E, F, E, T, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, E, F, E, F, T] [([E, F, T, E, F, E, T, E, T, E, F, E, F, T], [F, E, T, E, F, E, T, E, T, E, F, E, F, T]), ([T, F, E, E, F, E, E, T, T, E, F, E, F, T], [T, F, E, F, E, E, E, T, T, E, F, E, F, T]), ([T, F, E, E, F, E, T, E, E, T, F, E, F, T], [T, F, E, E, F, E, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3099 (And.intro z_4825 (And.intro z_4682 trivial)))

theorem z_4828 : le (tf [T, F, E, E, E, F, T, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, F, T, F, E] [([E, F, T, E, E, F, T, E, T, E, F, T, F, E], [E, F, T, E, F, E, T, E, T, E, F, T, F, E]), ([T, F, E, E, E, F, E, T, T, E, F, T, F, E], [T, F, E, E, F, E, E, T, T, E, F, T, F, E]), ([T, F, E, E, E, F, T, E, E, T, F, T, F, E], [T, F, E, E, E, F, T, E, F, T, E, T, F, E]), ([T, F, E, E, E, F, T, E, T, E, F, E, F, T], [T, F, E, E, F, E, T, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3100 (And.intro z_4826 (And.intro z_4683 (And.intro z_4827 trivial))))

theorem z_4829 : le (tf [T, F, E, E, E, E, T, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, T, F, E, F, E] [([E, F, T, E, E, E, T, F, T, T, F, E, F, E], [F, E, T, E, E, E, T, F, T, T, F, E, F, E]), ([T, F, E, E, E, E, T, F, T, E, F, T, F, E], [T, F, E, E, E, F, T, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1059 (And.intro z_4828 trivial))

theorem z_4830 : le (tf [T, F, E, E, E, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, T, F, T, F, E] [([E, F, T, E, E, T, F, E, E, T, F, T, F, E], [E, F, T, E, F, T, E, E, E, T, F, T, F, E]), ([T, F, E, E, E, E, F, T, E, T, F, T, F, E], [T, F, E, E, E, E, F, T, F, T, E, T, F, E]), ([T, F, E, E, E, T, F, E, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1086 (And.intro z_4639 (And.intro z_4649 trivial)))

theorem z_4831 : le (tf [T, F, E, E, E, F, E, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, E, F, E, F, T] [([E, F, T, E, E, F, E, T, T, E, F, E, F, T], [F, E, T, E, E, F, E, T, T, E, F, E, F, T]), ([T, F, E, E, E, F, E, T, E, T, F, E, F, T], [T, F, E, E, E, F, E, T, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1081 (And.intro z_4638 trivial))

theorem z_4832 : le (tf [T, F, E, E, E, T, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, E, F, E, F, T] [([E, F, T, E, E, T, F, E, T, E, F, E, F, T], [F, E, T, E, E, T, F, E, T, E, F, E, F, T]), ([T, F, E, E, E, E, F, T, T, E, F, E, F, T], [T, F, E, E, E, F, E, T, T, E, F, E, F, T]), ([T, F, E, E, E, T, F, E, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1087 (And.intro z_4831 (And.intro z_4649 trivial)))

theorem z_4833 : le (tf [T, F, E, E, E, T, E, F, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, E, F, T, F, E] [([E, F, T, E, E, T, E, F, T, E, F, T, F, E], [E, F, T, E, E, T, F, E, T, E, F, T, F, E]), ([T, F, E, E, E, E, T, F, T, E, F, T, F, E], [T, F, E, E, E, F, T, E, T, E, F, T, F, E]), ([T, F, E, E, E, T, E, F, E, T, F, T, F, E], [T, F, E, E, E, T, F, E, E, T, F, T, F, E]), ([T, F, E, E, E, T, E, F, T, E, F, E, F, T], [T, F, E, E, E, T, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1088 (And.intro z_4828 (And.intro z_4830 (And.intro z_4832 trivial))))

theorem z_4834 : le (tf [T, E, F, E, E, T, E, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, T, F, E, F, E] [([E, T, F, E, E, T, E, F, T, T, F, E, F, E], [E, T, F, E, E, T, F, E, T, T, F, E, F, E]), ([T, E, F, E, E, E, T, F, T, T, F, E, F, E], [T, F, E, E, E, E, T, F, T, T, F, E, F, E]), ([T, E, F, E, E, T, E, F, T, E, F, T, F, E], [T, F, E, E, E, T, E, F, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1251 (And.intro z_4829 (And.intro z_4833 trivial)))

theorem z_4835 : le (tf [T, F, E, E, E, T, T, F, E, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, E, F, E, F, T] [([E, F, T, E, E, T, T, F, E, E, F, E, F, T], [F, E, T, E, E, T, T, F, E, E, F, E, F, T]), ([T, F, E, E, E, T, E, F, T, E, F, E, F, T], [T, F, E, E, E, T, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1092 (And.intro z_4832 trivial))

theorem z_4836 : le (tf [T, E, F, E, E, T, T, F, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, F, T, F, E] [([E, T, F, E, E, T, T, F, E, E, F, T, F, E], [E, T, F, E, E, T, T, F, E, F, E, T, F, E]), ([T, E, F, E, E, T, E, F, T, E, F, T, F, E], [T, F, E, E, E, T, E, F, T, E, F, T, F, E]), ([T, E, F, E, E, T, T, F, E, E, F, E, F, T], [T, F, E, E, E, T, T, F, E, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_4833 (And.intro z_4835 trivial)))

theorem z_4837 : le (tf [T, E, E, F, E, T, T, F, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, T, F, E, F, E] [([E, T, E, F, E, T, T, F, E, T, F, E, F, E], [E, T, F, E, E, T, T, F, E, T, F, E, F, E]), ([T, E, E, F, E, T, E, F, T, T, F, E, F, E], [T, E, F, E, E, T, E, F, T, T, F, E, F, E]), ([T, E, E, F, E, T, T, F, E, E, F, T, F, E], [T, E, F, E, E, T, T, F, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1265 (And.intro z_4834 (And.intro z_4836 trivial)))

theorem z_4838 : le (tf [T, F, E, E, E, E, F, T, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, E, F, T, F, E] [([E, F, T, E, E, E, F, T, T, E, F, T, F, E], [F, E, T, E, E, E, F, T, T, E, F, T, F, E]), ([T, F, E, E, E, E, F, T, E, T, F, T, F, E], [T, F, E, E, E, E, F, T, F, T, E, T, F, E]), ([T, F, E, E, E, E, F, T, T, E, F, E, F, T], [T, F, E, E, E, F, E, T, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1082 (And.intro z_4639 (And.intro z_4831 trivial)))

theorem z_4839 : le (tf [T, E, F, E, E, E, F, T, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, T, F, E, F, E] [([E, T, F, E, E, E, F, T, T, T, F, E, F, E], [F, T, E, E, E, E, F, T, T, T, F, E, F, E]), ([T, E, F, E, E, E, F, T, T, E, F, T, F, E], [T, F, E, E, E, E, F, T, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1203 (And.intro z_4838 trivial))

theorem z_4840 : le (tf [T, E, F, E, E, T, F, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, E, F, T, F, E] [([E, T, F, E, E, T, F, E, T, E, F, T, F, E], [E, T, F, E, F, T, E, E, T, E, F, T, F, E]), ([T, E, F, E, E, E, F, T, T, E, F, T, F, E], [T, F, E, E, E, E, F, T, T, E, F, T, F, E]), ([T, E, F, E, E, T, F, E, E, T, F, T, F, E], [T, F, E, E, E, T, F, E, E, T, F, T, F, E]), ([T, E, F, E, E, T, F, E, T, E, F, E, F, T], [T, F, E, E, E, T, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1250 (And.intro z_4838 (And.intro z_4830 (And.intro z_4832 trivial))))

theorem z_4841 : le (tf [T, E, E, F, E, T, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, T, F, E, F, E] [([E, T, E, F, E, T, F, E, T, T, F, E, F, E], [E, T, F, E, E, T, F, E, T, T, F, E, F, E]), ([T, E, E, F, E, E, F, T, T, T, F, E, F, E], [T, E, F, E, E, E, F, T, T, T, F, E, F, E]), ([T, E, E, F, E, T, F, E, T, E, F, T, F, E], [T, E, F, E, E, T, F, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1251 (And.intro z_4839 (And.intro z_4840 trivial)))

theorem z_4842 : le (tf [T, F, E, E, T, F, E, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, E, F, E, F, T] [([E, F, T, E, T, F, E, E, T, E, F, E, F, T], [F, E, T, E, T, F, E, E, T, E, F, E, F, T]), ([T, F, E, E, E, F, T, E, T, E, F, E, F, T], [T, F, E, E, F, E, T, E, T, E, F, E, F, T]), ([T, F, E, E, T, F, E, E, E, T, F, E, F, T], [T, F, E, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1303 (And.intro z_4827 (And.intro z_4692 trivial)))

theorem z_4843 : le (tf [T, E, F, E, T, F, E, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, E, F, T, F, E] [([E, T, F, E, T, F, E, E, T, E, F, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E]), ([T, E, F, E, E, F, T, E, T, E, F, T, F, E], [T, F, E, E, E, F, T, E, T, E, F, T, F, E]), ([T, E, F, E, T, F, E, E, E, T, F, T, F, E], [T, E, F, E, T, F, E, E, F, T, E, T, F, E]), ([T, E, F, E, T, F, E, E, T, E, F, E, F, T], [T, F, E, E, T, F, E, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2507 (And.intro z_4828 (And.intro z_4693 (And.intro z_4842 trivial))))

theorem z_4844 : le (tf [T, F, E, T, E, E, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, E, F, E, F, T] [([E, F, T, T, E, E, F, E, T, E, F, E, F, T], [F, E, T, T, E, E, F, E, T, E, F, E, F, T]), ([T, F, E, E, T, E, F, E, T, E, F, E, F, T], [T, F, E, E, T, F, E, E, T, E, F, E, F, T]), ([T, F, E, T, E, E, F, E, E, T, F, E, F, T], [T, F, E, T, E, E, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1414 (And.intro z_4842 (And.intro z_4700 trivial)))

theorem z_4845 : le (tf [T, E, F, T, E, E, F, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, E, F, T, F, E] [([E, T, F, T, E, E, F, E, T, E, F, T, F, E], [E, T, F, T, E, F, E, E, T, E, F, T, F, E]), ([T, E, F, E, T, E, F, E, T, E, F, T, F, E], [T, E, F, E, T, F, E, E, T, E, F, T, F, E]), ([T, E, F, T, E, E, F, E, E, T, F, T, F, E], [T, E, F, T, E, E, F, E, F, T, E, T, F, E]), ([T, E, F, T, E, E, F, E, T, E, F, E, F, T], [T, F, E, T, E, E, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2511 (And.intro z_4843 (And.intro z_4701 (And.intro z_4844 trivial))))

theorem z_4846 : le (tf [T, E, E, T, F, E, F, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, T, F, E, F, E] [([E, T, E, T, F, E, F, E, T, T, F, E, F, E], [E, T, F, T, E, E, F, E, T, T, F, E, F, E]), ([T, E, E, E, F, T, F, E, T, T, F, E, F, E], [T, E, E, F, E, T, F, E, T, T, F, E, F, E]), ([T, E, E, T, F, E, F, E, T, E, F, T, F, E], [T, E, F, T, E, E, F, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2512 (And.intro z_4841 (And.intro z_4845 trivial)))

theorem z_4847 : le (tf [T, F, E, F, E, E, T, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, F, E, T, F, T] [([E, F, T, F, E, E, T, E, E, F, E, T, F, T], [F, E, T, F, E, E, T, E, E, F, E, T, F, T]), ([T, F, E, F, E, E, E, T, E, F, E, T, F, T], [T, F, F, E, E, E, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1054 (And.intro z_4823 trivial))

theorem z_4848 : le (tf [T, F, E, E, F, E, T, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, T, E, F, T] [([E, F, T, E, F, E, T, E, E, F, T, E, F, T], [F, E, T, E, F, E, T, E, E, F, T, E, F, T]), ([T, F, E, E, F, E, E, T, E, F, T, E, F, T], [T, F, E, E, F, E, E, T, F, E, T, E, F, T]), ([T, F, E, E, F, E, T, E, E, F, E, T, F, T], [T, F, E, F, E, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1055 (And.intro z_4636 (And.intro z_4847 trivial)))

theorem z_4849 : le (tf [T, F, E, E, E, F, T, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, F, T, T, F, E] [([E, F, T, E, E, F, T, E, E, F, T, T, F, E], [F, E, T, E, E, F, T, E, E, F, T, T, F, E]), ([T, F, E, E, E, F, E, T, E, F, T, T, F, E], [T, F, E, E, E, F, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, F, T, E, E, F, T, E, F, T], [T, F, E, E, F, E, T, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1056 (And.intro z_4637 (And.intro z_4848 trivial)))

theorem z_4850 : le (tf [T, F, E, E, E, F, T, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, E, E, F, T] [([E, F, T, E, E, F, T, E, T, F, E, E, F, T], [F, E, T, E, E, F, T, E, T, F, E, E, F, T]), ([T, F, E, E, E, F, E, T, T, F, E, E, F, T], [T, F, E, E, E, F, E, T, T, F, E, F, E, T]), ([T, F, E, E, E, F, T, E, E, F, T, E, F, T], [T, F, E, E, F, E, T, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1057 (And.intro z_4625 (And.intro z_4848 trivial)))

theorem z_4851 : le (tf [T, F, E, E, E, E, T, F, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, F, E, T, F, E] [([E, F, T, E, E, E, T, F, T, F, E, T, F, E], [F, E, T, E, E, E, T, F, T, F, E, T, F, E]), ([T, F, E, E, E, E, T, F, E, F, T, T, F, E], [T, F, E, E, E, F, T, E, E, F, T, T, F, E]), ([T, F, E, E, E, E, T, F, T, F, E, E, F, T], [T, F, E, E, E, F, T, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1058 (And.intro z_4849 (And.intro z_4850 trivial)))

theorem z_4852 : le (tf [T, F, F, E, E, E, E, E, E, F, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, E, F, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4853 : le (tf [T, F, E, F, E, E, E, E, T, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, F, E, T, F, T] [([E, F, T, F, E, E, E, E, T, F, E, T, F, T], [F, E, T, F, E, E, E, E, T, F, E, T, F, T]), ([T, F, E, F, E, E, E, E, E, F, T, T, F, T], [T, F, F, E, E, E, E, E, E, F, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1150 (And.intro z_4852 trivial))

theorem z_4854 : le (tf [T, F, E, E, F, E, E, E, T, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, T, E, F, T] [([E, F, T, E, F, E, E, E, T, F, T, E, F, T], [F, E, T, E, F, E, E, E, T, F, T, E, F, T]), ([T, F, E, E, F, E, E, E, T, F, E, T, F, T], [T, F, E, F, E, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1151 (And.intro z_4853 trivial))

theorem z_4855 : le (tf [T, F, E, E, F, E, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, F, E, T, F, T] [([E, F, T, E, F, E, E, T, E, F, E, T, F, T], [F, E, T, E, F, E, E, T, E, F, E, T, F, T]), ([T, F, E, E, F, E, E, E, T, F, E, T, F, T], [T, F, E, F, E, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1152 (And.intro z_4853 trivial))

theorem z_4856 : le (tf [T, F, E, E, E, F, E, T, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, F, T, E, F, T] [([E, F, T, E, E, F, E, T, E, F, T, E, F, T], [F, E, T, E, E, F, E, T, E, F, T, E, F, T]), ([T, F, E, E, E, F, E, E, T, F, T, E, F, T], [T, F, E, E, F, E, E, E, T, F, T, E, F, T]), ([T, F, E, E, E, F, E, T, E, F, E, T, F, T], [T, F, E, E, F, E, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1153 (And.intro z_4854 (And.intro z_4855 trivial)))

theorem z_4857 : le (tf [T, F, E, E, F, T, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, F, E, T, F, T] [([E, F, T, E, F, T, E, E, E, F, E, T, F, T], [F, E, T, E, F, T, E, E, E, F, E, T, F, T]), ([T, F, E, E, F, E, T, E, E, F, E, T, F, T], [T, F, E, F, E, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1154 (And.intro z_4847 trivial))

theorem z_4858 : le (tf [T, F, E, E, E, T, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, F, T, E, F, T] [([E, F, T, E, E, T, F, E, E, F, T, E, F, T], [F, E, T, E, E, T, F, E, E, F, T, E, F, T]), ([T, F, E, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, F, E, T, E, F, T, E, F, T]), ([T, F, E, E, E, T, F, E, E, F, E, T, F, T], [T, F, E, E, F, T, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1155 (And.intro z_4856 (And.intro z_4857 trivial)))

theorem z_4859 : le (tf [T, F, E, E, E, T, E, F, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, F, T, T, F, E] [([E, F, T, E, E, T, E, F, E, F, T, T, F, E], [F, E, T, E, E, T, E, F, E, F, T, T, F, E]), ([T, F, E, E, E, E, T, F, E, F, T, T, F, E], [T, F, E, E, E, F, T, E, E, F, T, T, F, E]), ([T, F, E, E, E, T, E, F, E, F, T, E, F, T], [T, F, E, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1156 (And.intro z_4849 (And.intro z_4858 trivial)))

theorem z_4860 : le (tf [T, F, E, E, E, T, E, F, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, F, E, E, F, T] [([E, F, T, E, E, T, E, F, T, F, E, E, F, T], [F, E, T, E, E, T, E, F, T, F, E, E, F, T]), ([T, F, E, E, E, E, T, F, T, F, E, E, F, T], [T, F, E, E, E, F, T, E, T, F, E, E, F, T]), ([T, F, E, E, E, T, E, F, E, F, T, E, F, T], [T, F, E, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1157 (And.intro z_4850 (And.intro z_4858 trivial)))

theorem z_4861 : le (tf [T, E, F, E, E, T, E, F, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, E, T, F, E] [([E, T, F, E, E, T, E, F, T, F, E, T, F, E], [E, T, F, E, E, T, F, E, T, F, E, T, F, E]), ([T, E, F, E, E, E, T, F, T, F, E, T, F, E], [T, F, E, E, E, E, T, F, T, F, E, T, F, E]), ([T, E, F, E, E, T, E, F, E, F, T, T, F, E], [T, F, E, E, E, T, E, F, E, F, T, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, E, E, F, T], [T, F, E, E, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1262 (And.intro z_4851 (And.intro z_4859 (And.intro z_4860 trivial))))

theorem z_4862 : le (tf [T, E, F, E, E, T, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, E, E, F, T] [([E, T, F, E, E, T, T, F, E, F, E, E, F, T], [F, T, E, E, E, T, T, F, E, F, E, E, F, T]), ([T, E, F, E, E, T, E, F, T, F, E, E, F, T], [T, F, E, E, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1263 (And.intro z_4860 trivial))

theorem z_4863 : le (tf [T, E, E, F, E, T, T, F, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, E, T, F, E] [([E, T, E, F, E, T, T, F, E, F, E, T, F, E], [E, T, F, E, E, T, T, F, E, F, E, T, F, E]), ([T, E, E, F, E, T, E, F, T, F, E, T, F, E], [T, E, F, E, E, T, E, F, T, F, E, T, F, E]), ([T, E, E, F, E, T, T, F, E, F, E, E, F, T], [T, E, F, E, E, T, T, F, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_4861 (And.intro z_4862 trivial)))

theorem z_4864 : le (tf [T, F, E, E, E, F, E, E, T, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, F, T, T, F, E] [([E, F, T, E, E, F, E, E, T, F, T, T, F, E], [F, E, T, E, E, F, E, E, T, F, T, T, F, E]), ([T, F, E, E, E, F, E, E, T, F, T, E, F, T], [T, F, E, E, F, E, E, E, T, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1174 (And.intro z_4854 trivial))

theorem z_4865 : le (tf [T, F, E, E, E, E, F, T, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, E, F, T, T, F, E] [([E, F, T, E, E, E, F, T, E, F, T, T, F, E], [F, E, T, E, E, E, F, T, E, F, T, T, F, E]), ([T, F, E, E, E, E, F, E, T, F, T, T, F, E], [T, F, E, E, E, F, E, E, T, F, T, T, F, E]), ([T, F, E, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, F, E, T, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1175 (And.intro z_4864 (And.intro z_4856 trivial)))

theorem z_4866 : le (tf [T, F, E, E, E, E, F, T, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, F, E, E, F, T] [([E, F, T, E, E, E, F, T, T, F, E, E, F, T], [F, E, T, E, E, E, F, T, T, F, E, E, F, T]), ([T, F, E, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, F, E, T, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1176 (And.intro z_4856 trivial))

theorem z_4867 : le (tf [T, E, F, E, E, E, F, T, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, E, T, F, E] [([E, T, F, E, E, E, F, T, T, F, E, T, F, E], [F, T, E, E, E, E, F, T, T, F, E, T, F, E]), ([T, E, F, E, E, E, F, T, E, F, T, T, F, E], [T, F, E, E, E, E, F, T, E, F, T, T, F, E]), ([T, E, F, E, E, E, F, T, T, F, E, E, F, T], [T, F, E, E, E, E, F, T, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1202 (And.intro z_4865 (And.intro z_4866 trivial)))

theorem z_4868 : le (tf [T, E, F, E, E, T, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, E, F, T, T, F, E] [([E, T, F, E, E, T, F, E, E, F, T, T, F, E], [F, T, E, E, E, T, F, E, E, F, T, T, F, E]), ([T, E, F, E, E, E, F, T, E, F, T, T, F, E], [T, F, E, E, E, E, F, T, E, F, T, T, F, E]), ([T, E, F, E, E, T, F, E, E, F, T, E, F, T], [T, F, E, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1260 (And.intro z_4865 (And.intro z_4858 trivial)))

theorem z_4869 : le (tf [T, E, F, E, E, T, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, F, E, E, F, T] [([E, T, F, E, E, T, F, E, T, F, E, E, F, T], [F, T, E, E, E, T, F, E, T, F, E, E, F, T]), ([T, E, F, E, E, E, F, T, T, F, E, E, F, T], [T, F, E, E, E, E, F, T, T, F, E, E, F, T]), ([T, E, F, E, E, T, F, E, E, F, T, E, F, T], [T, F, E, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1261 (And.intro z_4866 (And.intro z_4858 trivial)))

theorem z_4870 : le (tf [T, E, E, F, E, T, F, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, E, T, F, E] [([E, T, E, F, E, T, F, E, T, F, E, T, F, E], [E, T, F, E, E, T, F, E, T, F, E, T, F, E]), ([T, E, E, F, E, E, F, T, T, F, E, T, F, E], [T, E, F, E, E, E, F, T, T, F, E, T, F, E]), ([T, E, E, F, E, T, F, E, E, F, T, T, F, E], [T, E, F, E, E, T, F, E, E, F, T, T, F, E]), ([T, E, E, F, E, T, F, E, T, F, E, E, F, T], [T, E, F, E, E, T, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1262 (And.intro z_4867 (And.intro z_4868 (And.intro z_4869 trivial))))

theorem z_4871 : le (tf [T, F, E, F, T, E, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, E, F, E, T, F, T] [([E, F, T, F, T, E, E, E, E, F, E, T, F, T], [F, E, T, F, T, E, E, E, E, F, E, T, F, T]), ([T, F, E, F, E, T, E, E, E, F, E, T, F, T], [T, F, E, F, E, T, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1287 (And.intro z_4646 trivial))

theorem z_4872 : le (tf [T, F, E, E, T, F, E, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, E, F, T] [([E, F, T, E, T, F, E, E, E, F, T, E, F, T], [F, E, T, E, T, F, E, E, E, F, T, E, F, T]), ([T, F, E, E, E, F, T, E, E, F, T, E, F, T], [T, F, E, E, F, E, T, E, E, F, T, E, F, T]), ([T, F, E, E, T, F, E, E, E, F, E, T, F, T], [T, F, E, F, T, E, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2729 (And.intro z_4848 (And.intro z_4871 trivial)))

theorem z_4873 : le (tf [T, F, E, E, T, E, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, F, T, T, F, E] [([E, F, T, E, T, E, F, E, E, F, T, T, F, E], [F, E, T, E, T, E, F, E, E, F, T, T, F, E]), ([T, F, E, E, E, T, F, E, E, F, T, T, F, E], [T, F, E, E, E, T, F, E, F, E, T, T, F, E]), ([T, F, E, E, T, E, F, E, E, F, T, E, F, T], [T, F, E, E, T, F, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2730 (And.intro z_4648 (And.intro z_4872 trivial)))

theorem z_4874 : le (tf [T, F, E, T, E, F, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, F, E, T, F, T] [([E, F, T, T, E, F, E, E, E, F, E, T, F, T], [F, E, T, T, E, F, E, E, E, F, E, T, F, T]), ([T, F, E, E, T, F, E, E, E, F, E, T, F, T], [T, F, E, F, T, E, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3569 (And.intro z_4871 trivial))

theorem z_4875 : le (tf [T, F, E, T, E, E, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, T, E, F, T] [([E, F, T, T, E, E, F, E, E, F, T, E, F, T], [F, E, T, T, E, E, F, E, E, F, T, E, F, T]), ([T, F, E, E, T, E, F, E, E, F, T, E, F, T], [T, F, E, E, T, F, E, E, E, F, T, E, F, T]), ([T, F, E, T, E, E, F, E, E, F, E, T, F, T], [T, F, E, T, E, F, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3570 (And.intro z_4872 (And.intro z_4874 trivial)))

theorem z_4876 : le (tf [T, E, F, T, E, E, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, F, T, T, F, E] [([E, T, F, T, E, E, F, E, E, F, T, T, F, E], [E, T, F, T, E, F, E, E, E, F, T, T, F, E]), ([T, E, F, E, T, E, F, E, E, F, T, T, F, E], [T, F, E, E, T, E, F, E, E, F, T, T, F, E]), ([T, E, F, T, E, E, F, E, E, F, T, E, F, T], [T, F, E, T, E, E, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2517 (And.intro z_4873 (And.intro z_4875 trivial)))

theorem z_4877 : le (tf [T, F, E, E, T, E, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, F, E, E, F, T] [([E, F, T, E, T, E, F, E, T, F, E, E, F, T], [F, E, T, E, T, E, F, E, T, F, E, E, F, T]), ([T, F, E, E, E, T, F, E, T, F, E, E, F, T], [T, F, E, E, E, T, F, E, T, F, E, F, E, T]), ([T, F, E, E, T, E, F, E, E, F, T, E, F, T], [T, F, E, E, T, F, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2735 (And.intro z_4628 (And.intro z_4872 trivial)))

theorem z_4878 : le (tf [T, E, F, T, E, E, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, F, E, E, F, T] [([E, T, F, T, E, E, F, E, T, F, E, E, F, T], [F, T, E, T, E, E, F, E, T, F, E, E, F, T]), ([T, E, F, E, T, E, F, E, T, F, E, E, F, T], [T, F, E, E, T, E, F, E, T, F, E, E, F, T]), ([T, E, F, T, E, E, F, E, E, F, T, E, F, T], [T, F, E, T, E, E, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2519 (And.intro z_4877 (And.intro z_4875 trivial)))

theorem z_4879 : le (tf [T, E, E, T, F, E, F, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, E, T, F, E] [([E, T, E, T, F, E, F, E, T, F, E, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, T, F, E]), ([T, E, E, E, F, T, F, E, T, F, E, T, F, E], [T, E, E, F, E, T, F, E, T, F, E, T, F, E]), ([T, E, E, T, F, E, F, E, E, F, T, T, F, E], [T, E, F, T, E, E, F, E, E, F, T, T, F, E]), ([T, E, E, T, F, E, F, E, T, F, E, E, F, T], [T, E, F, T, E, E, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2520 (And.intro z_4870 (And.intro z_4876 (And.intro z_4878 trivial))))

theorem z_4880 : le (tf [T, F, E, E, E, T, T, F, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, F, E, E, E, F, T] [([E, F, T, E, E, T, T, F, F, E, E, E, F, T], [E, F, T, E, E, T, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3730 trivial)

theorem z_4881 : le (tf [T, F, E, E, T, E, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, F, E, F, E, E, F, T] [([E, F, T, E, T, E, T, F, E, F, E, E, F, T], [E, F, T, E, T, F, T, E, E, F, E, E, F, T]), ([T, F, E, E, E, T, T, F, E, F, E, E, F, T], [T, F, E, E, E, T, T, F, F, E, E, E, F, T]), ([T, F, E, E, T, E, E, F, T, F, E, E, F, T], [T, F, E, E, T, E, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_958 (And.intro z_4880 (And.intro z_4877 trivial)))

theorem z_4882 : le (tf [T, E, F, T, E, E, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, F, E, E, F, T] [([E, T, F, T, E, E, T, F, E, F, E, E, F, T], [F, T, E, T, E, E, T, F, E, F, E, E, F, T]), ([T, E, F, E, T, E, T, F, E, F, E, E, F, T], [T, F, E, E, T, E, T, F, E, F, E, E, F, T]), ([T, E, F, T, E, E, E, F, T, F, E, E, F, T], [T, E, F, T, E, E, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2522 (And.intro z_4881 (And.intro z_4878 trivial)))

theorem z_4883 : le (tf [T, E, E, T, F, E, T, F, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, E, T, F, E] [([E, T, E, T, F, E, T, F, E, F, E, T, F, E], [E, T, F, T, E, E, T, F, E, F, E, T, F, E]), ([T, E, E, E, F, T, T, F, E, F, E, T, F, E], [T, E, E, F, E, T, T, F, E, F, E, T, F, E]), ([T, E, E, T, F, E, E, F, T, F, E, T, F, E], [T, E, E, T, F, E, F, E, T, F, E, T, F, E]), ([T, E, E, T, F, E, T, F, E, F, E, E, F, T], [T, E, F, T, E, E, T, F, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2523 (And.intro z_4863 (And.intro z_4879 (And.intro z_4882 trivial))))

theorem z_4884 : le (tf [T, E, E, T, F, E, T, F, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, T, F, E, F, E] [([E, T, E, T, F, E, T, F, E, T, F, E, F, E], [E, T, F, T, E, E, T, F, E, T, F, E, F, E]), ([T, E, E, E, F, T, T, F, E, T, F, E, F, E], [T, E, E, F, E, T, T, F, E, T, F, E, F, E]), ([T, E, E, T, F, E, E, F, T, T, F, E, F, E], [T, E, E, T, F, E, F, E, T, T, F, E, F, E]), ([T, E, E, T, F, E, T, F, E, E, F, T, F, E], [T, E, E, T, F, E, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2524 (And.intro z_4837 (And.intro z_4846 (And.intro z_4883 trivial))))

theorem z_4885 : le (tf [T, E, E, T, F, E, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, T, E, F, E, E, F] [([E, T, E, T, F, E, T, F, T, E, F, E, E, F], [E, T, F, T, E, E, T, F, T, E, F, E, E, F]), ([T, E, E, E, F, T, T, F, T, E, F, E, E, F], [T, E, E, F, E, T, T, F, T, E, F, E, E, F]), ([T, E, E, T, F, E, T, F, E, T, F, E, E, F], [T, E, E, T, F, E, T, F, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4806 (And.intro z_4819 (And.intro z_4884 trivial)))

theorem z_4886 : le (tf [F, E, E, F, E, T, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, T, E, F, E, E, T, F] [([F, E, E, F, E, T, T, E, T, F, E, E, T, F], [F, E, E, F, E, T, T, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3933 trivial)

theorem z_4887 : le (tf [F, E, E, F, T, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, T, E, E, F, E, T, F] [([F, E, E, F, E, T, T, T, E, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, F, E, E, T, F]), ([F, E, E, F, T, E, T, E, T, E, F, E, T, F], [F, E, E, F, T, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4886 (And.intro z_3934 trivial))

theorem z_4888 : le (tf [E, F, T, F, E, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, E, E, F, E, T, F] [([E, F, E, F, T, E, T, T, E, E, F, E, T, F], [F, E, E, F, T, E, T, T, E, E, F, E, T, F]), ([E, F, T, F, E, E, T, E, T, E, F, E, T, F], [E, F, T, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4887 (And.intro z_3935 trivial))

theorem z_4889 : le (tf [T, F, E, E, F, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, T, E, E, F, E, T, F] [([E, F, T, E, F, E, T, T, E, E, F, E, T, F], [E, F, T, F, E, E, T, T, E, E, F, E, T, F]), ([T, F, E, E, F, E, T, E, T, E, F, E, T, F], [T, F, E, F, E, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4888 (And.intro z_3936 trivial))

theorem z_4890 : le (tf [T, F, E, E, E, F, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, E, E, F, T, E, F] [([E, F, T, E, E, F, T, T, E, E, F, T, E, F], [E, F, T, E, E, F, T, T, E, E, F, T, F, E]), ([T, F, E, E, E, F, T, E, T, E, F, T, E, F], [T, F, E, E, F, E, T, E, T, E, F, T, E, F]), ([T, F, E, E, E, F, T, T, E, E, F, E, T, F], [T, F, E, E, F, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3103 (And.intro z_3937 (And.intro z_4889 trivial)))

theorem z_4891 : le (tf [T, F, F, E, E, T, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, T, E, E, T, F] [([T, F, F, E, E, E, T, E, F, T, E, E, T, F], [T, F, F, E, E, E, T, E, F, T, E, F, T, E]), ([T, F, F, E, E, T, E, E, F, E, T, E, T, F], [T, F, F, E, E, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4339 (And.intro z_4343 trivial))

theorem z_4892 : le (tf [T, F, F, E, T, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, F, E, T, T, F] [([T, F, F, E, E, T, E, E, E, F, E, T, T, F], [T, F, F, E, E, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4605 trivial)

theorem z_4893 : le (tf [T, F, F, E, T, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, T, F, E, T, F] [([T, F, F, E, E, T, E, E, E, T, F, E, T, F], [T, F, F, E, E, T, E, E, F, T, E, E, T, F]), ([T, F, F, E, T, E, E, E, E, E, F, T, T, F], [T, F, F, E, T, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4891 (And.intro z_4892 trivial))

theorem z_4894 : le (tf [T, F, E, F, T, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, T, E, F, E, T, F] [([E, F, T, F, T, E, E, E, T, E, F, E, T, F], [E, F, T, F, T, E, E, E, T, F, E, E, T, F]), ([T, F, E, F, E, T, E, E, T, E, F, E, T, F], [T, F, E, F, E, T, E, E, T, F, E, E, T, F]), ([T, F, E, F, T, E, E, E, E, T, F, E, T, F], [T, F, F, E, T, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4135 (And.intro z_4607 (And.intro z_4893 trivial)))

theorem z_4895 : le (tf [T, F, E, E, T, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, T, E, E, F, E, T, F] [([E, F, T, E, T, F, E, T, E, E, F, E, T, F], [E, F, T, F, T, E, E, T, E, E, F, E, T, F]), ([T, F, E, E, E, F, T, T, E, E, F, E, T, F], [T, F, E, E, F, E, T, T, E, E, F, E, T, F]), ([T, F, E, E, T, F, E, E, T, E, F, E, T, F], [T, F, E, F, T, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4136 (And.intro z_4889 (And.intro z_4894 trivial)))

theorem z_4896 : le (tf [T, E, F, E, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, E, E, F, T, E, F] [([E, T, F, E, T, F, E, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, F, E]), ([T, E, F, E, E, F, T, T, E, E, F, T, E, F], [T, F, E, E, E, F, T, T, E, E, F, T, E, F]), ([T, E, F, E, T, F, E, E, T, E, F, T, E, F], [T, E, F, E, T, F, E, E, T, E, F, T, F, E]), ([T, E, F, E, T, F, E, T, E, E, F, E, T, F], [T, F, E, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3027 (And.intro z_4890 (And.intro z_4843 (And.intro z_4895 trivial))))

theorem z_4897 : le (tf [E, F, T, E, F, E, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, T, E, F, E, E, T, F] [([E, F, E, T, F, E, T, T, E, F, E, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, E, T, F]), ([E, F, T, E, F, E, T, E, T, F, E, E, T, F], [E, F, T, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4247 (And.intro z_3935 trivial))

theorem z_4898 : le (tf [E, F, T, E, T, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, T, E, F, E, E, T, F] [([E, F, E, T, T, F, E, T, E, F, E, E, T, F], [F, E, E, T, T, F, E, T, E, F, E, E, T, F]), ([E, F, T, E, E, F, T, T, E, F, E, E, T, F], [E, F, T, E, F, E, T, T, E, F, E, E, T, F]), ([E, F, T, E, T, F, E, E, T, F, E, E, T, F], [E, F, T, F, T, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4126 (And.intro z_4897 (And.intro z_4135 trivial)))

theorem z_4899 : le (tf [E, F, T, E, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, E, E, F, E, E, T, F] [([E, F, E, T, T, T, F, E, E, F, E, E, T, F], [E, F, E, T, T, T, F, E, F, E, E, E, T, F]), ([E, F, T, E, T, E, F, T, E, F, E, E, T, F], [E, F, T, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4809 (And.intro z_4898 trivial))

theorem z_4900 : le (tf [T, F, E, E, T, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, E, E, E, F, E, T, F] [([E, F, T, E, T, T, F, E, E, E, F, E, T, F], [E, F, T, E, T, T, F, E, E, F, E, E, T, F]), ([T, F, E, E, T, E, F, T, E, E, F, E, T, F], [T, F, E, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4899 (And.intro z_4895 trivial))

theorem z_4901 : le (tf [T, E, F, E, T, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, E, E, F, T, E, F] [([E, T, F, E, T, T, F, E, E, E, F, T, E, F], [E, T, F, E, T, T, F, E, E, E, F, T, F, E]), ([T, E, F, E, T, E, F, T, E, E, F, T, E, F], [T, E, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, E, F, E, T, T, F, E, E, E, F, E, T, F], [T, F, E, E, T, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3032 (And.intro z_4896 (And.intro z_4900 trivial)))

theorem z_4902 : le (tf [E, F, T, E, T, F, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, F, E, E, E, T, F] [([E, F, E, T, T, F, T, E, F, E, E, E, T, F], [E, F, E, T, T, F, T, E, F, E, E, F, T, E]), ([E, F, T, E, T, F, E, T, F, E, E, E, T, F], [E, F, T, E, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2140 (And.intro z_867 trivial))

theorem z_4903 : le (tf [T, F, E, E, T, F, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, T, E, E, F, E, E, T, F] [([E, F, T, E, T, F, T, E, E, F, E, E, T, F], [E, F, T, E, T, F, T, E, F, E, E, E, T, F]), ([T, F, E, E, T, F, E, T, E, F, E, E, T, F], [T, F, E, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4902 (And.intro z_4580 trivial))

theorem z_4904 : le (tf [T, E, F, E, T, F, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, T, E, F] [([E, T, F, E, T, F, T, E, E, F, E, T, E, F], [E, T, F, E, T, F, T, E, E, F, E, T, F, E]), ([T, E, F, E, T, F, E, T, E, F, E, T, E, F], [T, E, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, E, F, E, T, F, T, E, E, F, E, E, T, F], [T, F, E, E, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2491 (And.intro z_4581 (And.intro z_4903 trivial)))

theorem z_4905 : le (tf [T, F, E, F, E, E, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, T, F, E, E, T, F] [([E, F, T, F, E, E, E, T, T, F, E, E, T, F], [F, E, T, F, E, E, E, T, T, F, E, E, T, F]), ([T, F, E, F, E, E, E, T, E, F, T, E, T, F], [T, F, E, F, E, E, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3899 (And.intro z_3966 trivial))

theorem z_4906 : le (tf [T, F, E, E, F, E, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, F, E, T, E, F] [([E, F, T, E, F, E, E, T, T, F, E, T, E, F], [F, E, T, E, F, E, E, T, T, F, E, T, E, F]), ([T, F, E, E, F, E, E, T, E, F, T, T, E, F], [T, F, E, E, F, E, E, T, F, E, T, T, E, F]), ([T, F, E, E, F, E, E, T, T, F, E, E, T, F], [T, F, E, F, E, E, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3900 (And.intro z_3967 (And.intro z_4905 trivial)))

theorem z_4907 : le (tf [T, F, E, E, F, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, F, E, E, T, F] [([E, F, T, E, F, E, T, E, T, F, E, E, T, F], [E, F, T, F, E, E, T, E, T, F, E, E, T, F]), ([T, F, E, E, F, E, E, T, T, F, E, E, T, F], [T, F, E, F, E, E, E, T, T, F, E, E, T, F]), ([T, F, E, E, F, E, T, E, E, F, T, E, T, F], [T, F, E, E, F, E, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3935 (And.intro z_4905 (And.intro z_4659 trivial)))

theorem z_4908 : le (tf [T, F, E, E, E, F, T, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, E, T, E, F] [([E, F, T, E, E, F, T, E, T, F, E, T, E, F], [E, F, T, E, E, F, T, E, T, F, E, T, F, E]), ([T, F, E, E, E, F, E, T, T, F, E, T, E, F], [T, F, E, E, F, E, E, T, T, F, E, T, E, F]), ([T, F, E, E, E, F, T, E, E, F, T, T, E, F], [T, F, E, E, E, F, T, E, E, F, T, T, F, E]), ([T, F, E, E, E, F, T, E, T, F, E, E, T, F], [T, F, E, E, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3534 (And.intro z_4906 (And.intro z_4849 (And.intro z_4907 trivial))))

theorem z_4909 : le (tf [T, F, E, E, T, F, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, T, E, F] [([E, F, T, E, T, F, E, E, E, F, T, T, E, F], [E, F, T, E, T, F, E, E, E, F, T, T, F, E]), ([T, F, E, E, E, F, T, E, E, F, T, T, E, F], [T, F, E, E, E, F, T, E, E, F, T, T, F, E]), ([T, F, E, E, T, F, E, E, E, F, T, E, T, F], [T, F, E, E, T, F, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3535 (And.intro z_4849 (And.intro z_4662 trivial)))

theorem z_4910 : le (tf [T, F, E, E, T, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, F, E, E, T, F] [([E, F, T, E, T, F, E, E, T, F, E, E, T, F], [E, F, T, F, T, E, E, E, T, F, E, E, T, F]), ([T, F, E, E, E, F, T, E, T, F, E, E, T, F], [T, F, E, E, F, E, T, E, T, F, E, E, T, F]), ([T, F, E, E, T, F, E, E, E, F, T, E, T, F], [T, F, E, E, T, F, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4135 (And.intro z_4907 (And.intro z_4662 trivial)))

theorem z_4911 : le (tf [T, E, F, E, T, F, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, F, E, T, E, F] [([E, T, F, E, T, F, E, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, F, E]), ([T, E, F, E, E, F, T, E, T, F, E, T, E, F], [T, F, E, E, E, F, T, E, T, F, E, T, E, F]), ([T, E, F, E, T, F, E, E, E, F, T, T, E, F], [T, F, E, E, T, F, E, E, E, F, T, T, E, F]), ([T, E, F, E, T, F, E, E, T, F, E, E, T, F], [T, F, E, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2507 (And.intro z_4908 (And.intro z_4909 (And.intro z_4910 trivial))))

theorem z_4912 : le (tf [T, E, F, T, E, E, F, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, F, E, T, E, F] [([E, T, F, T, E, E, F, E, T, F, E, T, E, F], [E, T, F, T, E, E, F, E, T, F, E, T, F, E]), ([T, E, F, E, T, E, F, E, T, F, E, T, E, F], [T, E, F, E, T, F, E, E, T, F, E, T, E, F]), ([T, E, F, T, E, E, F, E, E, F, T, T, E, F], [T, E, F, T, E, E, F, E, E, F, T, T, F, E]), ([T, E, F, T, E, E, F, E, T, F, E, E, T, F], [T, E, F, T, E, E, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2520 (And.intro z_4911 (And.intro z_4876 (And.intro z_4676 trivial))))

theorem z_4913 : le (tf [E, F, T, T, E, F, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, T, E, E, F, E, E, T, F] [([E, F, T, E, T, F, T, E, E, F, E, E, T, F], [E, F, T, E, T, F, T, E, F, E, E, E, T, F]), ([E, F, T, T, E, F, E, T, E, F, E, E, T, F], [E, F, T, T, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4902 (And.intro z_4596 trivial))

theorem z_4914 : le (tf [E, F, T, T, E, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, T, F, E, E, T, F] [([E, F, T, E, T, F, E, E, T, F, E, E, T, F], [E, F, T, F, T, E, E, E, T, F, E, E, T, F]), ([E, F, T, T, E, F, E, E, E, F, T, E, T, F], [E, F, T, T, E, F, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4135 (And.intro z_4670 trivial))

theorem z_4915 : le (tf [T, F, E, T, E, E, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, F, E, E, T, F] [([E, F, T, T, E, E, F, E, T, F, E, E, T, F], [E, F, T, T, E, F, E, E, T, F, E, E, T, F]), ([T, F, E, E, T, E, F, E, T, F, E, E, T, F], [T, F, E, E, T, F, E, E, T, F, E, E, T, F]), ([T, F, E, T, E, E, F, E, E, F, T, E, T, F], [T, F, E, T, E, E, F, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4914 (And.intro z_4910 (And.intro z_4673 trivial)))

theorem z_4916 : le (tf [T, F, E, T, E, E, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, T, F, E, F, E, E, T, F] [([E, F, T, T, E, E, T, F, E, F, E, E, T, F], [E, F, T, T, E, F, T, E, E, F, E, E, T, F]), ([T, F, E, E, T, E, T, F, E, F, E, E, T, F], [T, F, E, E, T, F, T, E, E, F, E, E, T, F]), ([T, F, E, T, E, E, E, F, T, F, E, E, T, F], [T, F, E, T, E, E, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4913 (And.intro z_4903 (And.intro z_4915 trivial)))

theorem z_4917 : le (tf [T, E, F, T, E, E, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, F, E, T, E, F] [([E, T, F, T, E, E, T, F, E, F, E, T, E, F], [E, T, F, T, E, E, T, F, E, F, E, T, F, E]), ([T, E, F, E, T, E, T, F, E, F, E, T, E, F], [T, E, F, E, T, F, T, E, E, F, E, T, E, F]), ([T, E, F, T, E, E, E, F, T, F, E, T, E, F], [T, E, F, T, E, E, F, E, T, F, E, T, E, F]), ([T, E, F, T, E, E, T, F, E, F, E, E, T, F], [T, F, E, T, E, E, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2523 (And.intro z_4904 (And.intro z_4912 (And.intro z_4916 trivial))))

theorem z_4918 : le (tf [E, F, T, T, E, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, T, E, E, F, E, T, F] [([E, F, T, E, T, F, E, T, E, E, F, E, T, F], [E, F, T, F, T, E, E, T, E, E, F, E, T, F]), ([E, F, T, T, E, F, E, E, T, E, F, E, T, F], [E, F, T, T, E, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4136 (And.intro z_4914 trivial))

theorem z_4919 : le (tf [E, F, T, T, E, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, T, F, E, E, E, F, E, T, F] [([E, F, T, E, T, T, F, E, E, E, F, E, T, F], [E, F, T, E, T, T, F, E, E, F, E, E, T, F]), ([E, F, T, T, E, E, F, T, E, E, F, E, T, F], [E, F, T, T, E, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4899 (And.intro z_4918 trivial))

theorem z_4920 : le (tf [T, F, E, T, E, T, E, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, E, F, E, E, F, E, T, F] [([E, F, T, T, E, T, E, F, E, E, F, E, T, F], [E, F, T, T, E, T, F, E, E, E, F, E, T, F]), ([T, F, E, E, T, T, E, F, E, E, F, E, T, F], [T, F, E, E, T, T, F, E, E, E, F, E, T, F]), ([T, F, E, T, E, E, T, F, E, E, F, E, T, F], [T, F, E, T, E, E, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4919 (And.intro z_4900 (And.intro z_4916 trivial)))

theorem z_4921 : le (tf [T, E, F, T, E, T, E, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, E, F, E, E, F, T, E, F] [([E, T, F, T, E, T, E, F, E, E, F, T, E, F], [E, T, F, T, E, T, F, E, E, E, F, T, E, F]), ([T, E, F, E, T, T, E, F, E, E, F, T, E, F], [T, E, F, E, T, T, F, E, E, E, F, T, E, F]), ([T, E, F, T, E, E, T, F, E, E, F, T, E, F], [T, E, F, T, E, E, T, F, E, F, E, T, E, F]), ([T, E, F, T, E, T, E, F, E, E, F, E, T, F], [T, F, E, T, E, T, E, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4813 (And.intro z_4901 (And.intro z_4917 (And.intro z_4920 trivial))))

theorem z_4922 : le (tf [T, E, E, T, F, T, E, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, E, F, E, T, F, E, E, F] [([E, T, E, T, F, T, E, F, E, T, F, E, E, F], [E, T, F, T, E, T, E, F, E, T, F, E, E, F]), ([T, E, E, T, F, E, T, F, E, T, F, E, E, F], [T, E, E, T, F, E, T, F, E, T, F, E, F, E]), ([T, E, E, T, F, T, E, F, E, E, F, T, E, F], [T, E, F, T, E, T, E, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4814 (And.intro z_4884 (And.intro z_4921 trivial)))

theorem z_4923 : le (tf [T, F, E, E, E, T, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, F, E, F, E, T] [([E, F, T, E, E, T, T, F, E, F, E, F, E, T], [F, E, T, E, E, T, T, F, E, F, E, F, E, T]), ([T, F, E, E, E, T, E, F, T, F, E, F, E, T], [T, F, E, E, E, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_751 (And.intro z_4628 trivial))

theorem z_4924 : le (tf [T, E, F, E, E, T, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, E, F, T, E] [([E, T, F, E, E, T, T, F, E, F, E, F, T, E], [E, T, F, E, E, T, T, F, F, E, E, F, T, E]), ([T, E, F, E, E, T, E, F, T, F, E, F, T, E], [T, E, F, E, E, T, F, E, T, F, E, F, T, E]), ([T, E, F, E, E, T, T, F, E, F, E, F, E, T], [T, F, E, E, E, T, T, F, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2486 (And.intro z_4629 (And.intro z_4923 trivial)))

theorem z_4925 : le (tf [T, E, E, F, E, T, T, F, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, T, F, E, E] [([E, T, E, F, E, T, T, F, E, F, T, F, E, E], [E, T, F, E, E, T, T, F, E, F, T, F, E, E]), ([T, E, E, F, E, T, E, F, T, F, T, F, E, E], [T, E, E, F, E, T, F, E, T, F, T, F, E, E]), ([T, E, E, F, E, T, T, F, E, F, E, F, T, E], [T, E, F, E, E, T, T, F, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2487 (And.intro z_4630 (And.intro z_4924 trivial)))

theorem z_4926 : le (tf [T, E, E, F, E, T, T, F, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, T, F, E, E, F, E] [([E, T, E, F, E, T, T, F, T, F, E, E, F, E], [E, T, F, E, E, T, T, F, T, F, E, E, F, E]), ([T, E, E, F, E, T, T, F, E, F, T, E, F, E], [T, E, E, F, E, T, T, F, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2488 (And.intro z_4925 trivial))

theorem z_4927 : le (tf [T, F, E, E, E, F, T, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, F, E, E, F, T, E] [([E, F, T, E, E, F, T, T, F, E, E, F, T, E], [E, F, T, E, F, E, T, T, F, E, E, F, T, E]), ([T, F, E, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, F, E, T, E, F, T, E, F, T, E]), ([T, F, E, E, E, F, T, T, F, E, E, F, E, T], [T, F, E, E, F, E, T, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_838 (And.intro z_4348 (And.intro z_4390 trivial)))

theorem z_4928 : le (tf [T, E, F, E, T, F, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, F, E, E, F, T, E] [([E, T, F, E, T, F, E, T, F, E, E, F, T, E], [E, T, F, E, T, F, E, T, F, E, F, E, T, E]), ([T, E, F, E, E, F, T, T, F, E, E, F, T, E], [T, F, E, E, E, F, T, T, F, E, E, F, T, E]), ([T, E, F, E, T, F, E, E, F, T, E, F, T, E], [T, F, E, E, T, F, E, E, F, T, E, F, T, E]), ([T, E, F, E, T, F, E, T, F, E, E, F, E, T], [T, F, E, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1507 (And.intro z_4927 (And.intro z_4372 (And.intro z_4391 trivial))))

theorem z_4929 : le (tf [F, E, T, E, T, F, T, E, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, T, E, E, F, E, F, E, T] [([F, E, E, T, T, F, T, E, E, F, E, F, E, T], [F, E, E, T, T, F, T, E, F, E, E, F, E, T]), ([F, E, T, E, T, F, E, T, E, F, E, F, E, T], [F, E, T, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2136 (And.intro z_866 trivial))

theorem z_4930 : le (tf [T, F, E, E, T, F, T, E, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, T, E, E, F, E, F, E, T] [([E, F, T, E, T, F, T, E, E, F, E, F, E, T], [F, E, T, E, T, F, T, E, E, F, E, F, E, T]), ([T, F, E, E, T, F, E, T, E, F, E, F, E, T], [T, F, E, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4929 (And.intro z_4391 trivial))

theorem z_4931 : le (tf [T, E, F, E, T, F, T, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, F, T, E] [([E, T, F, E, T, F, T, E, E, F, E, F, T, E], [E, T, F, E, T, F, T, E, F, E, E, F, T, E]), ([T, E, F, E, T, F, E, T, E, F, E, F, T, E], [T, E, F, E, T, F, E, T, F, E, E, F, T, E]), ([T, E, F, E, T, F, T, E, E, F, E, F, E, T], [T, F, E, E, T, F, T, E, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2143 (And.intro z_4928 (And.intro z_4930 trivial)))

theorem z_4932 : le (tf [F, E, T, T, E, E, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, T, F, E, F, E, F, E, T] [([F, E, T, E, T, E, T, F, E, F, E, F, E, T], [F, E, T, E, T, F, T, E, E, F, E, F, E, T]), ([F, E, T, T, E, E, E, F, T, F, E, F, E, T], [F, E, T, T, E, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4929 (And.intro z_4674 trivial))

theorem z_4933 : le (tf [T, F, E, T, E, E, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, T, F, E, F, E, F, E, T] [([E, F, T, T, E, E, T, F, E, F, E, F, E, T], [F, E, T, T, E, E, T, F, E, F, E, F, E, T]), ([T, F, E, E, T, E, T, F, E, F, E, F, E, T], [T, F, E, E, T, F, T, E, E, F, E, F, E, T]), ([T, F, E, T, E, E, E, F, T, F, E, F, E, T], [T, F, E, T, E, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4932 (And.intro z_4930 (And.intro z_4675 trivial)))

theorem z_4934 : le (tf [T, E, F, T, E, E, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, F, E, F, T, E] [([E, T, F, T, E, E, T, F, E, F, E, F, T, E], [E, T, F, T, E, F, T, E, E, F, E, F, T, E]), ([T, E, F, E, T, E, T, F, E, F, E, F, T, E], [T, E, F, E, T, F, T, E, E, F, E, F, T, E]), ([T, E, F, T, E, E, E, F, T, F, E, F, T, E], [T, E, F, T, E, E, F, E, T, F, E, F, T, E]), ([T, E, F, T, E, E, T, F, E, F, E, F, E, T], [T, F, E, T, E, E, T, F, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2174 (And.intro z_4931 (And.intro z_4676 (And.intro z_4933 trivial))))

theorem z_4935 : le (tf [T, E, E, T, F, E, T, F, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, F, E, E] [([E, T, E, T, F, E, T, F, E, F, T, F, E, E], [E, T, F, T, E, E, T, F, E, F, T, F, E, E]), ([T, E, E, E, F, T, T, F, E, F, T, F, E, E], [T, E, E, F, E, T, T, F, E, F, T, F, E, E]), ([T, E, E, T, F, E, E, F, T, F, T, F, E, E], [T, E, E, T, F, E, F, E, T, F, T, F, E, E]), ([T, E, E, T, F, E, T, F, E, F, E, F, T, E], [T, E, F, T, E, E, T, F, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2175 (And.intro z_4925 (And.intro z_4677 (And.intro z_4934 trivial))))

theorem z_4936 : le (tf [T, E, E, T, F, E, T, F, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, T, F, E, E, F, E] [([E, T, E, T, F, E, T, F, T, F, E, E, F, E], [E, T, F, T, E, E, T, F, T, F, E, E, F, E]), ([T, E, E, E, F, T, T, F, T, F, E, E, F, E], [T, E, E, F, E, T, T, F, T, F, E, E, F, E]), ([T, E, E, T, F, E, T, F, E, F, T, E, F, E], [T, E, E, T, F, E, T, F, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2176 (And.intro z_4926 (And.intro z_4935 trivial)))

theorem z_4937 : le (tf [E, E, F, E, T, T, T, F, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, T, F, T, F, E, F, E, E] [([E, E, F, E, T, T, T, F, E, F, T, F, E, E], [E, E, F, E, T, T, T, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_240 trivial)

theorem z_4938 : le (tf [E, E, T, F, E, T, T, F, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, T, F, T, F, E, F, E, E] [([E, E, E, F, T, T, T, F, T, F, E, F, E, E], [E, E, F, E, T, T, T, F, T, F, E, F, E, E]), ([E, E, T, F, E, T, T, F, E, F, T, F, E, E], [E, E, T, F, E, T, T, F, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4937 (And.intro z_247 trivial))

theorem z_4939 : le (tf [E, T, E, F, E, T, T, F, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, T, F, E, E, F, E] [([E, E, T, F, E, T, T, F, T, F, E, E, F, E], [E, E, T, F, E, T, T, F, T, F, E, F, E, E]), ([E, T, E, F, E, T, T, F, E, F, T, E, F, E], [E, T, F, E, E, T, T, F, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4938 (And.intro z_3292 trivial))

theorem z_4940 : le (tf [T, F, E, F, E, E, T, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, F, E, F, T, T] [([E, F, T, F, E, E, T, E, E, F, E, F, T, T], [F, E, T, F, E, E, T, E, E, F, E, F, T, T]), ([T, F, E, F, E, E, E, T, E, F, E, F, T, T], [T, F, E, F, E, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3318 (And.intro z_4427 trivial))

theorem z_4941 : le (tf [T, F, E, E, F, E, T, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, T, F, E, T] [([E, F, T, E, F, E, T, E, E, F, T, F, E, T], [F, E, T, E, F, E, T, E, E, F, T, F, E, T]), ([T, F, E, E, F, E, E, T, E, F, T, F, E, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T]), ([T, F, E, E, F, E, T, E, E, F, E, F, T, T], [T, F, E, F, E, E, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3319 (And.intro z_4428 (And.intro z_4940 trivial)))

theorem z_4942 : le (tf [T, F, E, E, E, F, T, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, F, T, F, T, E] [([E, F, T, E, E, F, T, E, E, F, T, F, T, E], [F, E, T, E, E, F, T, E, E, F, T, F, T, E]), ([T, F, E, E, E, F, E, T, E, F, T, F, T, E], [T, F, E, E, E, F, E, T, F, E, T, F, T, E]), ([T, F, E, E, E, F, T, E, E, F, T, F, E, T], [T, F, E, E, F, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3320 (And.intro z_4429 (And.intro z_4941 trivial)))

theorem z_4943 : le (tf [T, F, E, E, F, E, E, T, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, F, E, F, E, T] [([E, F, T, E, F, E, E, T, T, F, E, F, E, T], [F, E, T, E, F, E, E, T, T, F, E, F, E, T]), ([T, F, E, E, F, E, E, T, E, F, T, F, E, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3272 (And.intro z_4428 trivial))

theorem z_4944 : le (tf [T, F, E, E, E, F, T, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, E, F, E, T] [([E, F, T, E, E, F, T, E, T, F, E, F, E, T], [F, E, T, E, E, F, T, E, T, F, E, F, E, T]), ([T, F, E, E, E, F, E, T, T, F, E, F, E, T], [T, F, E, E, F, E, E, T, T, F, E, F, E, T]), ([T, F, E, E, E, F, T, E, E, F, T, F, E, T], [T, F, E, E, F, E, T, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3321 (And.intro z_4943 (And.intro z_4941 trivial)))

theorem z_4945 : le (tf [T, F, E, E, E, E, T, F, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, F, E, F, T, E] [([E, F, T, E, E, E, T, F, T, F, E, F, T, E], [E, F, T, E, E, F, T, E, T, F, E, F, T, E]), ([T, F, E, E, E, E, T, F, E, F, T, F, T, E], [T, F, E, E, E, F, T, E, E, F, T, F, T, E]), ([T, F, E, E, E, E, T, F, T, F, E, F, E, T], [T, F, E, E, E, F, T, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3322 (And.intro z_4942 (And.intro z_4944 trivial)))

theorem z_4946 : le (tf [T, E, F, E, E, E, T, F, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, F, T, F, E, E] [([E, T, F, E, E, E, T, F, T, F, T, F, E, E], [E, T, F, E, E, F, T, E, T, F, T, F, E, E]), ([T, E, F, E, E, E, T, F, T, F, E, F, T, E], [T, F, E, E, E, E, T, F, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2295 (And.intro z_4945 trivial))

theorem z_4947 : le (tf [T, F, F, E, E, E, E, E, E, F, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, E, F, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_4948 : le (tf [T, F, E, F, E, E, E, E, T, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, F, E, F, T, T] [([E, F, T, F, E, E, E, E, T, F, E, F, T, T], [F, E, T, F, E, E, E, E, T, F, E, F, T, T]), ([T, F, E, F, E, E, E, E, E, F, T, F, T, T], [T, F, F, E, E, E, E, E, E, F, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3656 (And.intro z_4947 trivial))

theorem z_4949 : le (tf [T, F, E, E, F, E, E, E, T, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, T, F, E, T] [([E, F, T, E, F, E, E, E, T, F, T, F, E, T], [F, E, T, E, F, E, E, E, T, F, T, F, E, T]), ([T, F, E, E, F, E, E, E, T, F, E, F, T, T], [T, F, E, F, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3657 (And.intro z_4948 trivial))

theorem z_4950 : le (tf [T, F, E, E, F, E, E, T, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, F, E, F, T, T] [([E, F, T, E, F, E, E, T, E, F, E, F, T, T], [F, E, T, E, F, E, E, T, E, F, E, F, T, T]), ([T, F, E, E, F, E, E, E, T, F, E, F, T, T], [T, F, E, F, E, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3659 (And.intro z_4948 trivial))

theorem z_4951 : le (tf [T, F, E, E, E, F, E, T, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, F, T, F, E, T] [([E, F, T, E, E, F, E, T, E, F, T, F, E, T], [F, E, T, E, E, F, E, T, E, F, T, F, E, T]), ([T, F, E, E, E, F, E, E, T, F, T, F, E, T], [T, F, E, E, F, E, E, E, T, F, T, F, E, T]), ([T, F, E, E, E, F, E, T, E, F, E, F, T, T], [T, F, E, E, F, E, E, T, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3660 (And.intro z_4949 (And.intro z_4950 trivial)))

theorem z_4952 : le (tf [T, F, E, E, F, T, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, F, E, F, T, T] [([E, F, T, E, F, T, E, E, E, F, E, F, T, T], [F, E, T, E, F, T, E, E, E, F, E, F, T, T]), ([T, F, E, E, F, E, T, E, E, F, E, F, T, T], [T, F, E, F, E, E, T, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3678 (And.intro z_4940 trivial))

theorem z_4953 : le (tf [T, F, E, E, E, T, F, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, F, T, F, E, T] [([E, F, T, E, E, T, F, E, E, F, T, F, E, T], [F, E, T, E, E, T, F, E, E, F, T, F, E, T]), ([T, F, E, E, E, E, F, T, E, F, T, F, E, T], [T, F, E, E, E, F, E, T, E, F, T, F, E, T]), ([T, F, E, E, E, T, F, E, E, F, E, F, T, T], [T, F, E, E, F, T, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3679 (And.intro z_4951 (And.intro z_4952 trivial)))

theorem z_4954 : le (tf [T, F, E, E, E, T, E, F, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, F, T, F, T, E] [([E, F, T, E, E, T, E, F, E, F, T, F, T, E], [E, F, T, E, E, T, F, E, E, F, T, F, T, E]), ([T, F, E, E, E, E, T, F, E, F, T, F, T, E], [T, F, E, E, E, F, T, E, E, F, T, F, T, E]), ([T, F, E, E, E, T, E, F, E, F, T, F, E, T], [T, F, E, E, E, T, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3680 (And.intro z_4942 (And.intro z_4953 trivial)))

theorem z_4955 : le (tf [T, F, E, E, E, T, E, F, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, F, E, F, E, T] [([E, F, T, E, E, T, E, F, T, F, E, F, E, T], [E, F, T, E, E, T, F, E, T, F, E, F, E, T]), ([T, F, E, E, E, E, T, F, T, F, E, F, E, T], [T, F, E, E, E, F, T, E, T, F, E, F, E, T]), ([T, F, E, E, E, T, E, F, E, F, T, F, E, T], [T, F, E, E, E, T, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3681 (And.intro z_4944 (And.intro z_4953 trivial)))

theorem z_4956 : le (tf [T, E, F, E, E, T, E, F, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, E, F, T, E] [([E, T, F, E, E, T, E, F, T, F, E, F, T, E], [E, T, F, E, E, T, F, E, T, F, E, F, T, E]), ([T, E, F, E, E, E, T, F, T, F, E, F, T, E], [T, F, E, E, E, E, T, F, T, F, E, F, T, E]), ([T, E, F, E, E, T, E, F, E, F, T, F, T, E], [T, F, E, E, E, T, E, F, E, F, T, F, T, E]), ([T, E, F, E, E, T, E, F, T, F, E, F, E, T], [T, F, E, E, E, T, E, F, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3288 (And.intro z_4945 (And.intro z_4954 (And.intro z_4955 trivial))))

theorem z_4957 : le (tf [T, E, E, F, E, T, E, F, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, F, T, F, E, E] [([E, T, E, F, E, T, E, F, T, F, T, F, E, E], [E, T, F, E, E, T, E, F, T, F, T, F, E, E]), ([T, E, E, F, E, E, T, F, T, F, T, F, E, E], [T, E, F, E, E, E, T, F, T, F, T, F, E, E]), ([T, E, E, F, E, T, E, F, T, F, E, F, T, E], [T, E, F, E, E, T, E, F, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3289 (And.intro z_4946 (And.intro z_4956 trivial)))

theorem z_4958 : le (tf [T, E, F, E, E, T, T, F, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, F, E, E, E, F, T] [([E, T, F, E, E, T, T, F, F, E, E, E, F, T], [F, T, E, E, E, T, T, F, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3290 trivial)

theorem z_4959 : le (tf [T, E, E, F, E, T, T, F, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, F, E, E, T, F, E] [([E, T, E, F, E, T, T, F, F, E, E, T, F, E], [E, T, F, E, E, T, T, F, F, E, E, T, F, E]), ([T, E, E, F, E, T, T, F, F, E, E, E, F, T], [T, E, F, E, E, T, T, F, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3291 (And.intro z_4958 trivial))

theorem z_4960 : le (tf [T, E, E, F, E, T, T, F, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, T, E, F, E] [([E, T, E, F, E, T, T, F, E, F, T, E, F, E], [E, T, F, E, E, T, T, F, E, F, T, E, F, E]), ([T, E, E, F, E, T, E, F, T, F, T, E, F, E], [T, E, E, F, E, T, E, F, T, F, T, F, E, E]), ([T, E, E, F, E, T, T, F, E, F, E, T, F, E], [T, E, E, F, E, T, T, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3292 (And.intro z_4957 (And.intro z_4959 trivial)))

theorem z_4961 : le (tf [T, E, E, E, F, T, T, F, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, T, F, E, E, F, E] [([E, T, E, E, F, T, T, F, T, F, E, E, F, E], [E, T, E, F, E, T, T, F, T, F, E, E, F, E]), ([T, E, E, E, F, T, T, F, E, F, T, E, F, E], [T, E, E, F, E, T, T, F, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4939 (And.intro z_4960 trivial))

theorem z_4962 : le (tf [F, E, E, T, E, T, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, F, E, F, E, T] [([F, E, E, E, T, T, T, F, E, F, E, F, E, T], [F, E, E, E, T, T, T, F, F, E, E, F, E, T]), ([F, E, E, T, E, T, E, F, T, F, E, F, E, T], [F, E, E, T, E, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_235 (And.intro z_3247 trivial))

theorem z_4963 : le (tf [E, F, E, T, E, T, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, F, E, F, T, E] [([E, F, E, E, T, T, T, F, E, F, E, F, T, E], [E, F, E, E, T, T, T, F, F, E, E, F, T, E]), ([E, F, E, T, E, T, E, F, T, F, E, F, T, E], [F, E, E, T, E, T, E, F, T, F, E, F, T, E]), ([E, F, E, T, E, T, T, F, E, F, E, F, E, T], [F, E, E, T, E, T, T, F, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_239 (And.intro z_3248 (And.intro z_4962 trivial)))

theorem z_4964 : le (tf [E, F, E, T, E, T, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, F, E, E, F, E, T] [([E, F, E, E, T, T, T, F, F, E, E, F, E, T], [F, E, E, E, T, T, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_235 trivial)

theorem z_4965 : le (tf [E, T, F, E, E, T, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, F, E, E, F, E, T] [([E, E, F, T, E, T, T, F, F, E, E, F, E, T], [E, F, E, T, E, T, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4964 trivial)

theorem z_4966 : le (tf [E, T, F, E, E, T, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, F, E, F, T, E] [([E, E, F, T, E, T, T, F, E, F, E, F, T, E], [E, F, E, T, E, T, T, F, E, F, E, F, T, E]), ([E, T, F, E, E, T, E, F, T, F, E, F, T, E], [E, T, F, E, E, T, F, E, T, F, E, F, T, E]), ([E, T, F, E, E, T, T, F, E, F, E, F, E, T], [E, T, F, E, E, T, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4963 (And.intro z_3288 (And.intro z_4965 trivial)))

theorem z_4967 : le (tf [E, T, E, F, E, T, T, F, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, F, T, F, E, E] [([E, E, T, F, E, T, T, F, E, F, T, F, E, E], [E, E, T, F, E, T, T, F, F, E, T, F, E, E]), ([E, T, E, F, E, T, E, F, T, F, T, F, E, E], [E, T, F, E, E, T, E, F, T, F, T, F, E, E]), ([E, T, E, F, E, T, T, F, E, F, E, F, T, E], [E, T, F, E, E, T, T, F, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_247 (And.intro z_3289 (And.intro z_4966 trivial)))

theorem z_4968 : le (tf [T, E, F, E, E, T, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, E, F, E, T] [([E, T, F, E, E, T, T, F, E, F, E, F, E, T], [E, T, F, E, E, T, T, F, F, E, E, F, E, T]), ([T, E, F, E, E, T, E, F, T, F, E, F, E, T], [T, F, E, E, E, T, E, F, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4965 (And.intro z_4955 trivial))

theorem z_4969 : le (tf [T, E, E, F, E, T, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, E, F, T, E] [([E, T, E, F, E, T, T, F, E, F, E, F, T, E], [E, T, F, E, E, T, T, F, E, F, E, F, T, E]), ([T, E, E, F, E, T, E, F, T, F, E, F, T, E], [T, E, F, E, E, T, E, F, T, F, E, F, T, E]), ([T, E, E, F, E, T, T, F, E, F, E, F, E, T], [T, E, F, E, E, T, T, F, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4966 (And.intro z_4956 (And.intro z_4968 trivial)))

theorem z_4970 : le (tf [T, E, E, E, F, T, T, F, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, F, T, F, E, E] [([E, T, E, E, F, T, T, F, E, F, T, F, E, E], [E, T, E, F, E, T, T, F, E, F, T, F, E, E]), ([T, E, E, E, F, T, E, F, T, F, T, F, E, E], [T, E, E, F, E, T, E, F, T, F, T, F, E, E]), ([T, E, E, E, F, T, T, F, E, F, E, F, T, E], [T, E, E, F, E, T, T, F, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4967 (And.intro z_4957 (And.intro z_4969 trivial)))

theorem z_4971 : le (tf [T, F, E, E, E, F, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, F, T, F, T, E] [([E, F, T, E, E, F, E, E, T, F, T, F, T, E], [F, E, T, E, E, F, E, E, T, F, T, F, T, E]), ([T, F, E, E, E, F, E, E, T, F, T, F, E, T], [T, F, E, E, F, E, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3658 (And.intro z_4949 trivial))

theorem z_4972 : le (tf [T, F, E, E, E, E, F, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, E, F, T, F, T, E] [([E, F, T, E, E, E, F, T, E, F, T, F, T, E], [F, E, T, E, E, E, F, T, E, F, T, F, T, E]), ([T, F, E, E, E, E, F, E, T, F, T, F, T, E], [T, F, E, E, E, F, E, E, T, F, T, F, T, E]), ([T, F, E, E, E, E, F, T, E, F, T, F, E, T], [T, F, E, E, E, F, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3661 (And.intro z_4971 (And.intro z_4951 trivial)))

theorem z_4973 : le (tf [T, F, E, E, E, E, F, T, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, F, E, F, E, T] [([E, F, T, E, E, E, F, T, T, F, E, F, E, T], [F, E, T, E, E, E, F, T, T, F, E, F, E, T]), ([T, F, E, E, E, E, F, T, E, F, T, F, E, T], [T, F, E, E, E, F, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3662 (And.intro z_4951 trivial))

theorem z_4974 : le (tf [T, E, F, E, E, E, F, T, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, E, F, T, E] [([E, T, F, E, E, E, F, T, T, F, E, F, T, E], [F, T, E, E, E, E, F, T, T, F, E, F, T, E]), ([T, E, F, E, E, E, F, T, E, F, T, F, T, E], [T, F, E, E, E, E, F, T, E, F, T, F, T, E]), ([T, E, F, E, E, E, F, T, T, F, E, F, E, T], [T, F, E, E, E, E, F, T, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3283 (And.intro z_4972 (And.intro z_4973 trivial)))

theorem z_4975 : le (tf [T, E, E, F, E, E, F, T, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, F, T, T, F, T, F, E, E] [([E, T, E, F, E, E, F, T, T, F, T, F, E, E], [E, T, F, E, E, E, F, T, T, F, T, F, E, E]), ([T, E, E, F, E, E, F, T, T, F, E, F, T, E], [T, E, F, E, E, E, F, T, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3307 (And.intro z_4974 trivial))

theorem z_4976 : le (tf [T, E, F, E, E, T, F, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, E, F, T, F, T, E] [([E, T, F, E, E, T, F, E, E, F, T, F, T, E], [E, T, F, E, F, T, E, E, E, F, T, F, T, E]), ([T, E, F, E, E, E, F, T, E, F, T, F, T, E], [T, F, E, E, E, E, F, T, E, F, T, F, T, E]), ([T, E, F, E, E, T, F, E, E, F, T, F, E, T], [T, F, E, E, E, T, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3285 (And.intro z_4972 (And.intro z_4953 trivial)))

theorem z_4977 : le (tf [T, E, F, E, E, T, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, F, E, F, E, T] [([E, T, F, E, E, T, F, E, T, F, E, F, E, T], [E, T, F, E, F, T, E, E, T, F, E, F, E, T]), ([T, E, F, E, E, E, F, T, T, F, E, F, E, T], [T, F, E, E, E, E, F, T, T, F, E, F, E, T]), ([T, E, F, E, E, T, F, E, E, F, T, F, E, T], [T, F, E, E, E, T, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3287 (And.intro z_4973 (And.intro z_4953 trivial)))

theorem z_4978 : le (tf [T, E, E, F, E, T, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, E, F, T, E] [([E, T, E, F, E, T, F, E, T, F, E, F, T, E], [E, T, F, E, E, T, F, E, T, F, E, F, T, E]), ([T, E, E, F, E, E, F, T, T, F, E, F, T, E], [T, E, F, E, E, E, F, T, T, F, E, F, T, E]), ([T, E, E, F, E, T, F, E, E, F, T, F, T, E], [T, E, F, E, E, T, F, E, E, F, T, F, T, E]), ([T, E, E, F, E, T, F, E, T, F, E, F, E, T], [T, E, F, E, E, T, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3288 (And.intro z_4974 (And.intro z_4976 (And.intro z_4977 trivial))))

theorem z_4979 : le (tf [E, F, E, F, T, T, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, E, E, F, E, T, F, T, E] [([E, F, E, F, T, E, T, E, F, E, T, F, T, E], [E, F, E, F, T, E, T, F, E, E, T, F, T, E]), ([E, F, E, F, T, T, E, E, F, E, T, F, E, T], [F, E, E, F, T, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4434 (And.intro z_2308 trivial))

theorem z_4980 : le (tf [E, F, T, F, E, T, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, E, F, T, F, T, E] [([E, F, E, F, T, T, E, E, E, F, T, F, T, E], [E, F, E, F, T, T, E, E, F, E, T, F, T, E]), ([E, F, T, F, E, E, T, E, E, F, T, F, T, E], [E, F, T, F, E, E, T, E, F, E, T, F, T, E]), ([E, F, T, F, E, T, E, E, E, F, T, F, E, T], [F, E, T, F, E, T, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4979 (And.intro z_4438 (And.intro z_2312 trivial)))

theorem z_4981 : le (tf [T, F, E, E, F, T, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, F, T, F, T, E] [([E, F, T, E, F, T, E, E, E, F, T, F, T, E], [E, F, T, F, E, T, E, E, E, F, T, F, T, E]), ([T, F, E, E, F, E, T, E, E, F, T, F, T, E], [T, F, E, E, F, E, T, E, F, E, T, F, T, E]), ([T, F, E, E, F, T, E, E, E, F, T, F, E, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4980 (And.intro z_4451 (And.intro z_4454 trivial)))

theorem z_4982 : le (tf [T, F, E, F, T, E, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, E, F, E, F, T, T] [([E, F, T, F, T, E, E, E, E, F, E, F, T, T], [F, E, T, F, T, E, E, E, E, F, E, F, T, T]), ([T, F, E, F, E, T, E, E, E, F, E, F, T, T], [T, F, E, F, E, T, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3324 (And.intro z_4453 trivial))

theorem z_4983 : le (tf [T, F, E, E, T, F, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, F, E, T] [([E, F, T, E, T, F, E, E, E, F, T, F, E, T], [F, E, T, E, T, F, E, E, E, F, T, F, E, T]), ([T, F, E, E, E, F, T, E, E, F, T, F, E, T], [T, F, E, E, F, E, T, E, E, F, T, F, E, T]), ([T, F, E, E, T, F, E, E, E, F, E, F, T, T], [T, F, E, F, T, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3325 (And.intro z_4941 (And.intro z_4982 trivial)))

theorem z_4984 : le (tf [T, F, E, E, T, E, F, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, F, T, F, T, E] [([E, F, T, E, T, E, F, E, E, F, T, F, T, E], [E, F, T, E, T, F, E, E, E, F, T, F, T, E]), ([T, F, E, E, E, T, F, E, E, F, T, F, T, E], [T, F, E, E, F, T, E, E, E, F, T, F, T, E]), ([T, F, E, E, T, E, F, E, E, F, T, F, E, T], [T, F, E, E, T, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3326 (And.intro z_4981 (And.intro z_4983 trivial)))

theorem z_4985 : le (tf [F, E, T, T, E, F, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, E, F, E, F, T, T] [([F, E, T, E, T, F, E, E, E, F, E, F, T, T], [F, E, T, F, T, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3324 trivial)

theorem z_4986 : le (tf [F, E, T, T, E, E, F, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, F, T, F, E, T] [([F, E, T, E, T, E, F, E, E, F, T, F, E, T], [F, E, T, E, T, F, E, E, E, F, T, F, E, T]), ([F, E, T, T, E, E, F, E, E, F, E, F, T, T], [F, E, T, T, E, F, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3325 (And.intro z_4985 trivial))

theorem z_4987 : le (tf [T, F, E, T, E, F, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, F, E, F, T, T] [([E, F, T, T, E, F, E, E, E, F, E, F, T, T], [F, E, T, T, E, F, E, E, E, F, E, F, T, T]), ([T, F, E, E, T, F, E, E, E, F, E, F, T, T], [T, F, E, F, T, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4985 (And.intro z_4982 trivial))

theorem z_4988 : le (tf [T, F, E, T, E, E, F, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, T, F, E, T] [([E, F, T, T, E, E, F, E, E, F, T, F, E, T], [F, E, T, T, E, E, F, E, E, F, T, F, E, T]), ([T, F, E, E, T, E, F, E, E, F, T, F, E, T], [T, F, E, E, T, F, E, E, E, F, T, F, E, T]), ([T, F, E, T, E, E, F, E, E, F, E, F, T, T], [T, F, E, T, E, F, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4986 (And.intro z_4983 (And.intro z_4987 trivial)))

theorem z_4989 : le (tf [T, E, F, T, E, E, F, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, F, T, F, T, E] [([E, T, F, T, E, E, F, E, E, F, T, F, T, E], [E, T, F, T, E, F, E, E, E, F, T, F, T, E]), ([T, E, F, E, T, E, F, E, E, F, T, F, T, E], [T, F, E, E, T, E, F, E, E, F, T, F, T, E]), ([T, E, F, T, E, E, F, E, E, F, T, F, E, T], [T, F, E, T, E, E, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2319 (And.intro z_4984 (And.intro z_4988 trivial)))

theorem z_4990 : le (tf [F, E, E, F, T, T, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, T, F, E, F, E, T] [([F, E, E, F, T, E, T, E, T, F, E, F, E, T], [F, E, E, F, T, E, T, F, T, E, E, F, E, T]), ([F, E, E, F, T, T, E, E, E, F, T, F, E, T], [F, E, E, F, T, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2193 (And.intro z_2308 trivial))

theorem z_4991 : le (tf [E, F, T, F, E, E, T, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, F, T, E, E, F, E, T] [([E, F, E, F, T, E, T, F, T, E, E, F, E, T], [F, E, E, F, T, E, T, F, T, E, E, F, E, T]), ([E, F, T, F, E, E, T, F, E, T, E, F, E, T], [E, F, T, F, E, E, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2193 (And.intro z_4495 trivial))

theorem z_4992 : le (tf [E, F, T, F, E, T, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, T, F, E, F, E, T] [([E, F, E, F, T, T, E, E, T, F, E, F, E, T], [F, E, E, F, T, T, E, E, T, F, E, F, E, T]), ([E, F, T, F, E, E, T, E, T, F, E, F, E, T], [E, F, T, F, E, E, T, F, T, E, E, F, E, T]), ([E, F, T, F, E, T, E, E, E, F, T, F, E, T], [F, E, T, F, E, T, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4990 (And.intro z_4991 (And.intro z_2312 trivial)))

theorem z_4993 : le (tf [T, F, F, E, E, E, E, T, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, T, F, E, F, E, T] [([T, F, F, E, E, E, E, T, E, F, T, F, E, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4447 trivial)

theorem z_4994 : le (tf [T, F, E, F, E, E, T, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, T, F, E, F, E, T] [([E, F, T, F, E, E, T, E, T, F, E, F, E, T], [E, F, T, F, E, E, T, F, T, E, E, F, E, T]), ([T, F, E, F, E, E, E, T, T, F, E, F, E, T], [T, F, F, E, E, E, E, T, T, F, E, F, E, T]), ([T, F, E, F, E, E, T, E, E, F, T, F, E, T], [T, F, E, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4991 (And.intro z_4993 (And.intro z_4450 trivial)))

theorem z_4995 : le (tf [T, F, E, E, F, T, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, T, F, E, F, E, T] [([E, F, T, E, F, T, E, E, T, F, E, F, E, T], [E, F, T, F, E, T, E, E, T, F, E, F, E, T]), ([T, F, E, E, F, E, T, E, T, F, E, F, E, T], [T, F, E, F, E, E, T, E, T, F, E, F, E, T]), ([T, F, E, E, F, T, E, E, E, F, T, F, E, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4992 (And.intro z_4994 (And.intro z_4454 trivial)))

theorem z_4996 : le (tf [T, F, E, E, T, E, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, F, E, F, E, T] [([E, F, T, E, T, E, F, E, T, F, E, F, E, T], [E, F, T, E, T, F, E, E, T, F, E, F, E, T]), ([T, F, E, E, E, T, F, E, T, F, E, F, E, T], [T, F, E, E, F, T, E, E, T, F, E, F, E, T]), ([T, F, E, E, T, E, F, E, E, F, T, F, E, T], [T, F, E, E, T, F, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3327 (And.intro z_4995 (And.intro z_4983 trivial)))

theorem z_4997 : le (tf [T, E, F, T, E, E, F, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, F, E, F, E, T] [([E, T, F, T, E, E, F, E, T, F, E, F, E, T], [E, T, F, T, E, F, E, E, T, F, E, F, E, T]), ([T, E, F, E, T, E, F, E, T, F, E, F, E, T], [T, F, E, E, T, E, F, E, T, F, E, F, E, T]), ([T, E, F, T, E, E, F, E, E, F, T, F, E, T], [T, F, E, T, E, E, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2320 (And.intro z_4996 (And.intro z_4988 trivial)))

theorem z_4998 : le (tf [T, E, E, T, F, E, F, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, E, F, T, E] [([E, T, E, T, F, E, F, E, T, F, E, F, T, E], [E, T, F, T, E, E, F, E, T, F, E, F, T, E]), ([T, E, E, E, F, T, F, E, T, F, E, F, T, E], [T, E, E, F, E, T, F, E, T, F, E, F, T, E]), ([T, E, E, T, F, E, F, E, E, F, T, F, T, E], [T, E, F, T, E, E, F, E, E, F, T, F, T, E]), ([T, E, E, T, F, E, F, E, T, F, E, F, E, T], [T, E, F, T, E, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 (And.intro z_4978 (And.intro z_4989 (And.intro z_4997 trivial))))

theorem z_4999 : le (tf [E, F, T, E, T, F, T, E, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, E, F, E, F, E, T] [([E, F, E, T, T, F, T, E, E, F, E, F, E, T], [F, E, E, T, T, F, T, E, E, F, E, F, E, T]), ([E, F, T, E, T, F, E, T, E, F, E, F, E, T], [E, F, T, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2186 (And.intro z_4509 trivial))

theorem z_5000 : le (tf [T, F, E, E, E, T, T, F, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, F, E, E, F, E, T] [([E, F, T, E, E, T, T, F, F, E, E, F, E, T], [F, E, T, E, E, T, T, F, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_245 trivial)

theorem z_5001 : le (tf [T, F, E, E, T, E, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, F, E, F, E, F, E, T] [([E, F, T, E, T, E, T, F, E, F, E, F, E, T], [E, F, T, E, T, F, T, E, E, F, E, F, E, T]), ([T, F, E, E, E, T, T, F, E, F, E, F, E, T], [T, F, E, E, E, T, T, F, F, E, E, F, E, T]), ([T, F, E, E, T, E, E, F, T, F, E, F, E, T], [T, F, E, E, T, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4999 (And.intro z_5000 (And.intro z_4996 trivial)))

theorem z_5002 : le (tf [T, E, F, T, E, E, T, F, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, F, E, F, E, T] [([E, T, F, T, E, E, T, F, E, F, E, F, E, T], [E, T, F, T, E, F, T, E, E, F, E, F, E, T]), ([T, E, F, E, T, E, T, F, E, F, E, F, E, T], [T, F, E, E, T, E, T, F, E, F, E, F, E, T]), ([T, E, F, T, E, E, E, F, T, F, E, F, E, T], [T, E, F, T, E, E, F, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2322 (And.intro z_5001 (And.intro z_4997 trivial)))

theorem z_5003 : le (tf [T, E, E, T, F, E, T, F, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, E, F, T, E] [([E, T, E, T, F, E, T, F, E, F, E, F, T, E], [E, T, F, T, E, E, T, F, E, F, E, F, T, E]), ([T, E, E, E, F, T, T, F, E, F, E, F, T, E], [T, E, E, F, E, T, T, F, E, F, E, F, T, E]), ([T, E, E, T, F, E, E, F, T, F, E, F, T, E], [T, E, E, T, F, E, F, E, T, F, E, F, T, E]), ([T, E, E, T, F, E, T, F, E, F, E, F, E, T], [T, E, F, T, E, E, T, F, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2323 (And.intro z_4969 (And.intro z_4998 (And.intro z_5002 trivial))))

theorem z_5004 : le (tf [E, E, T, T, F, F, T, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, T, E, F, E, E, F, E, T] [([E, E, T, T, F, F, E, T, F, E, E, F, E, T], [E, E, T, T, F, F, E, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4797 trivial)

theorem z_5005 : le (tf [E, E, T, T, F, F, T, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, T, E, E, F, E, F, T, E] [([E, E, T, T, F, F, E, T, E, F, E, F, T, E], [E, E, T, T, F, F, E, T, F, E, E, F, T, E]), ([E, E, T, T, F, F, T, E, E, F, E, F, E, T], [E, E, T, T, F, F, T, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4798 (And.intro z_5004 trivial))

theorem z_5006 : le (tf [E, E, T, T, F, E, T, F, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, T, F, E, F, T, F, E, E] [([E, E, T, E, F, T, T, F, E, F, T, F, E, E], [E, E, T, F, E, T, T, F, E, F, T, F, E, E]), ([E, E, T, T, F, E, E, F, T, F, T, F, E, E], [E, E, T, T, F, E, F, E, T, F, T, F, E, E]), ([E, E, T, T, F, E, T, F, E, F, E, F, T, E], [E, E, T, T, F, F, T, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_753 (And.intro z_2831 (And.intro z_5005 trivial)))

theorem z_5007 : le (tf [E, E, T, T, F, E, T, F, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, T, F, T, F, E, E, F, E] [([E, E, T, E, F, T, T, F, T, F, E, E, F, E], [E, E, T, F, E, T, T, F, T, F, E, E, F, E]), ([E, E, T, T, F, E, T, F, E, F, T, E, F, E], [E, E, T, T, F, E, T, F, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_754 (And.intro z_5006 trivial))

theorem z_5008 : le (tf [E, T, F, E, E, T, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, F, T, E, E, F] [([E, E, F, T, E, T, T, F, E, F, T, E, E, F], [E, E, F, T, E, T, T, F, E, F, T, E, F, E]), ([E, T, F, E, E, T, E, F, T, F, T, E, E, F], [E, T, F, E, E, T, E, F, T, F, T, E, F, E]), ([E, T, F, E, E, T, T, F, E, F, E, T, E, F], [E, T, F, E, E, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3390 (And.intro z_3158 (And.intro z_1264 trivial)))

theorem z_5009 : le (tf [E, T, E, F, E, T, T, F, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, T, F, E, E, E, F] [([E, E, T, F, E, T, T, F, T, F, E, E, E, F], [E, E, T, F, E, T, T, F, T, F, E, E, F, E]), ([E, T, E, F, E, T, T, F, E, F, T, E, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_754 (And.intro z_5008 trivial))

theorem z_5010 : le (tf [E, T, F, E, T, F, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, F, T, E, E, F] [([E, E, F, T, T, F, T, E, E, F, T, E, E, F], [E, E, F, T, T, F, T, E, E, F, T, E, F, E]), ([E, T, F, E, T, F, E, T, E, F, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, E, T, F, T, E, E, F, E, T, E, F], [E, T, F, E, T, F, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3308 (And.intro z_4559 (And.intro z_2491 trivial)))

theorem z_5011 : le (tf [E, T, F, T, E, E, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, E, F, T, E, E, F] [([E, T, F, E, T, E, T, F, E, F, T, E, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F]), ([E, T, F, T, E, E, E, F, T, F, T, E, E, F], [E, T, F, T, E, E, E, F, T, F, T, E, F, E]), ([E, T, F, T, E, E, T, F, E, F, E, T, E, F], [E, T, F, T, E, E, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5010 (And.intro z_2724 (And.intro z_2523 trivial)))

theorem z_5012 : le (tf [E, T, E, T, F, E, T, F, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, T, F, T, F, E, E, E, F] [([E, E, T, T, F, E, T, F, T, F, E, E, E, F], [E, E, T, T, F, E, T, F, T, F, E, E, F, E]), ([E, T, E, E, F, T, T, F, T, F, E, E, E, F], [E, T, E, F, E, T, T, F, T, F, E, E, E, F]), ([E, T, E, T, F, E, T, F, E, F, T, E, E, F], [E, T, F, T, E, E, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5007 (And.intro z_5009 (And.intro z_5011 trivial)))

theorem z_5013 : le (tf [T, F, E, E, E, E, T, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, F, T, E, E, F] [([E, F, T, E, E, E, T, F, T, F, T, E, E, F], [E, F, T, E, E, E, T, F, T, F, T, E, F, E]), ([T, F, E, E, E, E, T, F, T, F, E, T, E, F], [T, F, E, E, E, F, T, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2775 (And.intro z_4908 trivial))

theorem z_5014 : le (tf [T, E, F, E, E, T, E, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, T, E, E, F] [([E, T, F, E, E, T, E, F, T, F, T, E, E, F], [E, T, F, E, E, T, E, F, T, F, T, E, F, E]), ([T, E, F, E, E, E, T, F, T, F, T, E, E, F], [T, F, E, E, E, E, T, F, T, F, T, E, E, F]), ([T, E, F, E, E, T, E, F, T, F, E, T, E, F], [T, E, F, E, E, T, E, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3158 (And.intro z_5013 (And.intro z_4861 trivial)))

theorem z_5015 : le (tf [T, E, E, F, E, T, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, T, E, E, F] [([E, T, E, F, E, T, T, F, E, F, T, E, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F]), ([T, E, E, F, E, T, E, F, T, F, T, E, E, F], [T, E, F, E, E, T, E, F, T, F, T, E, E, F]), ([T, E, E, F, E, T, T, F, E, F, E, T, E, F], [T, E, E, F, E, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5008 (And.intro z_5014 (And.intro z_4863 trivial)))

theorem z_5016 : le (tf [T, E, E, E, F, T, T, F, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, T, F, E, E, E, F] [([E, T, E, E, F, T, T, F, T, F, E, E, E, F], [E, T, E, F, E, T, T, F, T, F, E, E, E, F]), ([T, E, E, E, F, T, T, F, E, F, T, E, E, F], [T, E, E, F, E, T, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5009 (And.intro z_5015 trivial))

theorem z_5017 : le (tf [T, E, F, E, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, T, E, E, F] [([E, T, F, E, E, E, F, T, T, F, T, E, E, F], [E, T, F, E, E, E, F, T, T, F, T, E, F, E]), ([T, E, F, E, E, E, F, T, T, F, E, T, E, F], [T, E, F, E, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2818 (And.intro z_4867 trivial))

theorem z_5018 : le (tf [T, E, E, F, E, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, E, E, F] [([E, T, E, F, E, T, F, E, T, F, T, E, E, F], [E, T, E, F, E, T, F, E, T, F, T, E, F, E]), ([T, E, E, F, E, E, F, T, T, F, T, E, E, F], [T, E, F, E, E, E, F, T, T, F, T, E, E, F]), ([T, E, E, F, E, T, F, E, T, F, E, T, E, F], [T, E, E, F, E, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2819 (And.intro z_5017 (And.intro z_4870 trivial)))

theorem z_5019 : le (tf [T, E, E, T, F, E, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, E, E, F] [([E, T, E, T, F, E, F, E, T, F, T, E, E, F], [E, T, E, T, F, E, F, E, T, F, T, E, F, E]), ([T, E, E, E, F, T, F, E, T, F, T, E, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, T, F, E, F, E, T, F, E, T, E, F], [T, E, F, T, E, E, F, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2834 (And.intro z_5018 (And.intro z_4912 trivial)))

theorem z_5020 : le (tf [T, E, E, T, F, E, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, E, E, F] [([E, T, E, T, F, E, T, F, E, F, T, E, E, F], [E, T, F, T, E, E, T, F, E, F, T, E, E, F]), ([T, E, E, E, F, T, T, F, E, F, T, E, E, F], [T, E, E, F, E, T, T, F, E, F, T, E, E, F]), ([T, E, E, T, F, E, E, F, T, F, T, E, E, F], [T, E, E, T, F, E, F, E, T, F, T, E, E, F]), ([T, E, E, T, F, E, T, F, E, F, E, T, E, F], [T, E, F, T, E, E, T, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5011 (And.intro z_5015 (And.intro z_5019 (And.intro z_4917 trivial))))

theorem z_5021 : le (tf [F, E, T, E, F, E, T, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, E, T, F, E, F, T] [([F, E, E, T, F, E, T, E, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, F, T, E, E, F, T]), ([F, E, T, E, F, E, E, T, E, T, F, E, F, T], [F, E, T, E, F, E, E, T, F, T, E, E, F, T]), ([F, E, T, E, F, E, T, E, E, E, F, T, F, T], [F, E, T, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2365 (And.intro z_2587 (And.intro z_3616 trivial)))

theorem z_5022 : le (tf [F, E, T, E, E, F, T, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, T, F, T, F, E] [([F, E, E, T, E, F, T, E, E, T, F, T, F, E], [F, E, E, T, E, F, T, E, F, T, E, T, F, E]), ([F, E, T, E, E, F, E, T, E, T, F, T, F, E], [F, E, T, E, E, F, E, T, F, T, E, T, F, E]), ([F, E, T, E, E, F, T, E, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2366 (And.intro z_2588 (And.intro z_5021 trivial)))

theorem z_5023 : le (tf [F, E, T, E, E, F, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, F, E, E, T, F] [([F, E, E, T, E, F, T, E, T, F, E, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, F, T, E]), ([F, E, T, E, E, F, E, T, T, F, E, E, T, F], [F, E, T, E, E, F, E, T, T, F, E, F, T, E]), ([F, E, T, E, E, F, T, E, E, F, T, E, T, F], [F, E, T, E, E, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2249 (And.intro z_3273 (And.intro z_3320 trivial)))

theorem z_5024 : le (tf [F, E, T, E, E, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, E, F, T, E, F] [([F, E, E, T, E, F, T, E, T, E, F, T, E, F], [F, E, E, T, E, F, T, E, T, E, F, T, F, E]), ([F, E, T, E, E, F, E, T, T, E, F, T, E, F], [F, E, T, E, E, F, E, T, T, E, F, T, F, E]), ([F, E, T, E, E, F, T, E, E, T, F, T, E, F], [F, E, T, E, E, F, T, E, E, T, F, T, F, E]), ([F, E, T, E, E, F, T, E, T, E, F, E, T, F], [F, E, T, E, E, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2536 (And.intro z_2590 (And.intro z_5022 (And.intro z_5023 trivial))))

theorem z_5025 : le (tf [F, E, T, E, E, E, T, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, F, T, T, F, E, E, F] [([F, E, E, T, E, E, T, F, T, T, F, E, E, F], [F, E, E, T, E, E, T, F, T, T, F, E, F, E]), ([F, E, T, E, E, E, T, F, T, E, F, T, E, F], [F, E, T, E, E, F, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2537 (And.intro z_5024 trivial))

theorem z_5026 : le (tf [F, E, E, F, E, T, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, F, E, T, E, F] [([F, E, E, F, E, E, T, T, T, F, E, T, E, F], [F, E, E, F, E, E, T, T, T, F, E, T, F, E]), ([F, E, E, F, E, T, E, T, E, F, T, T, E, F], [F, E, E, F, E, T, E, T, E, F, T, T, F, E]), ([F, E, E, F, E, T, E, T, T, F, E, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2695 (And.intro z_2677 (And.intro z_2207 trivial)))

theorem z_5027 : le (tf [F, E, E, F, T, E, E, T, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, E, F, T, T, E, F] [([F, E, E, F, E, T, E, T, E, F, T, T, E, F], [F, E, E, F, E, T, E, T, E, F, T, T, F, E]), ([F, E, E, F, T, E, E, E, T, F, T, T, E, F], [F, E, E, F, T, E, E, F, T, E, T, T, E, F]), ([F, E, E, F, T, E, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2677 (And.intro z_4720 (And.intro z_3204 trivial)))

theorem z_5028 : le (tf [F, E, E, F, T, E, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, T, F, E, E, T, F] [([F, E, E, F, E, T, E, T, T, F, E, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, F, T, E]), ([F, E, E, F, T, E, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2207 (And.intro z_3204 trivial))

theorem z_5029 : le (tf [E, F, E, F, T, E, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, E, T, T, F, E, T, E, F] [([E, F, E, F, E, T, E, T, T, F, E, T, E, F], [F, E, E, F, E, T, E, T, T, F, E, T, E, F]), ([E, F, E, F, T, E, E, T, E, F, T, T, E, F], [F, E, E, F, T, E, E, T, E, F, T, T, E, F]), ([E, F, E, F, T, E, E, T, T, F, E, E, T, F], [F, E, E, F, T, E, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5026 (And.intro z_5027 (And.intro z_5028 trivial)))

theorem z_5030 : le (tf [E, F, T, F, E, E, E, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, E, F, T, F, T, E] [([E, F, E, F, T, E, E, T, E, F, T, F, T, E], [F, E, E, F, T, E, E, T, E, F, T, F, T, E]), ([E, F, T, F, E, E, E, E, T, F, T, F, T, E], [F, E, T, F, E, E, E, E, T, F, T, F, T, E]), ([E, F, T, F, E, E, E, T, E, F, T, F, E, T], [F, E, T, F, E, E, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3204 (And.intro z_3267 (And.intro z_3270 trivial)))

theorem z_5031 : le (tf [E, F, T, F, E, E, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, T, F, E, E, T, F] [([E, F, E, F, T, E, E, T, T, F, E, E, T, F], [F, E, E, F, T, E, E, T, T, F, E, E, T, F]), ([E, F, T, F, E, E, E, T, E, F, T, E, T, F], [E, F, T, F, E, E, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5028 (And.intro z_5030 trivial))

theorem z_5032 : le (tf [E, F, T, F, E, E, E, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, T, E, F, T, E, F] [([E, F, E, F, T, E, E, T, T, E, F, T, E, F], [E, F, E, F, T, E, E, T, T, F, E, T, E, F]), ([E, F, T, F, E, E, E, T, E, T, F, T, E, F], [E, F, T, F, E, E, E, T, F, T, E, T, E, F]), ([E, F, T, F, E, E, E, T, T, E, F, E, T, F], [E, F, T, F, E, E, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5029 (And.intro z_4765 (And.intro z_5031 trivial)))

theorem z_5033 : le (tf [T, F, E, F, E, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, T, E, E, T, F] [([E, F, T, F, E, E, E, T, F, T, E, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, F, T, E]), ([T, F, E, F, E, E, E, T, F, E, T, E, T, F], [T, F, E, F, E, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4465 (And.intro z_4448 trivial))

theorem z_5034 : le (tf [T, F, E, F, E, E, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, T, E, F, E, T, F] [([E, F, T, F, E, E, E, T, T, E, F, E, T, F], [E, F, T, F, E, E, E, T, T, F, E, E, T, F]), ([T, F, E, F, E, E, E, T, E, T, F, E, T, F], [T, F, E, F, E, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5031 (And.intro z_5033 trivial))

theorem z_5035 : le (tf [T, F, E, E, F, E, E, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, E, F, T, E, F] [([E, F, T, E, F, E, E, T, T, E, F, T, E, F], [E, F, T, F, E, E, E, T, T, E, F, T, E, F]), ([T, F, E, E, F, E, E, T, E, T, F, T, E, F], [T, F, E, E, F, E, E, T, F, T, E, T, E, F]), ([T, F, E, E, F, E, E, T, T, E, F, E, T, F], [T, F, E, F, E, E, E, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5032 (And.intro z_4767 (And.intro z_5034 trivial)))

theorem z_5036 : le (tf [F, E, E, F, E, T, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, F, E, E, T, F] [([F, E, E, F, E, T, E, T, T, F, E, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, F, T, E]), ([F, E, E, F, E, T, T, E, E, F, T, E, T, F], [F, E, E, F, E, T, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2207 (And.intro z_2240 trivial))

theorem z_5037 : le (tf [F, F, E, F, E, E, E, E, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, F, E, E, E, E, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5038 : le (tf [F, F, E, E, F, E, E, E, T, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, F, E, E, E, T, E, T, T, T, F] [([F, F, E, E, F, E, E, E, E, T, T, T, T, F], [F, F, E, F, E, E, E, E, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5037 trivial)

theorem z_5039 : le (tf [F, F, E, E, E, F, E, E, T, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, E, T, T, E, T, T, F] [([F, F, E, E, E, F, E, E, T, E, T, T, T, F], [F, F, E, E, F, E, E, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5038 trivial)

theorem z_5040 : le (tf [F, F, E, E, E, F, E, T, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, E, E, T, T, T, F] [([F, F, E, E, E, F, E, E, T, E, T, T, T, F], [F, F, E, E, F, E, E, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5038 trivial)

theorem z_5041 : le (tf [F, F, E, E, E, E, F, T, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, T, E, T, E, T, T, F] [([F, F, E, E, E, E, F, E, T, T, E, T, T, F], [F, F, E, E, E, F, E, E, T, T, E, T, T, F]), ([F, F, E, E, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, F, E, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5039 (And.intro z_5040 trivial))

theorem z_5042 : le (tf [F, E, F, E, E, E, F, T, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, T, E, E, T, T, F] [([F, E, F, E, E, E, F, T, E, T, E, T, T, F], [F, F, E, E, E, E, F, T, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5041 trivial)

theorem z_5043 : le (tf [F, F, E, E, E, T, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, F, E, E, E, T, T, T, F] [([F, F, E, E, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, F, E, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5040 trivial)

theorem z_5044 : le (tf [F, E, F, E, E, T, F, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, E, E, T, E, T, T, F] [([F, E, F, E, E, E, F, T, E, T, E, T, T, F], [F, F, E, E, E, E, F, T, E, T, E, T, T, F]), ([F, E, F, E, E, T, F, E, E, E, T, T, T, F], [F, F, E, E, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5041 (And.intro z_5043 trivial))

theorem z_5045 : le (tf [F, E, E, F, E, T, F, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, T, E, E, T, T, F] [([F, E, E, F, E, E, F, T, T, E, E, T, T, F], [F, E, F, E, E, E, F, T, T, E, E, T, T, F]), ([F, E, E, F, E, T, F, E, E, T, E, T, T, F], [F, E, F, E, E, T, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5042 (And.intro z_5044 trivial))

theorem z_5046 : le (tf [F, E, E, F, E, T, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, E, E, T, T, F] [([F, E, E, F, E, T, E, F, T, E, E, T, T, F], [F, E, E, F, E, T, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5045 trivial)

theorem z_5047 : le (tf [F, E, E, F, E, T, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, E, T, E, T, F] [([F, E, E, F, E, T, E, T, F, E, T, E, T, F], [F, E, E, F, E, T, E, T, F, E, T, F, T, E]), ([F, E, E, F, E, T, T, E, F, E, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2216 (And.intro z_5046 trivial))

theorem z_5048 : le (tf [E, F, E, F, T, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, E, T, F, E, T, F, T, E] [([E, F, E, F, E, T, E, T, F, E, T, F, T, E], [F, E, E, F, E, T, E, T, F, E, T, F, T, E]), ([E, F, E, F, T, E, E, E, F, T, T, F, T, E], [F, E, E, F, T, E, E, E, F, T, T, F, T, E]), ([E, F, E, F, T, E, E, T, F, E, T, F, E, T], [F, E, E, F, T, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2216 (And.intro z_3223 (And.intro z_3225 trivial)))

theorem z_5049 : le (tf [F, F, E, E, T, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, F, E, E, T, T, T, F] [([F, F, E, E, E, T, E, F, E, E, T, T, T, F], [F, F, E, E, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5043 trivial)

theorem z_5050 : le (tf [F, E, F, E, T, E, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, F, E, T, E, T, T, F] [([F, E, F, E, E, T, E, F, E, T, E, T, T, F], [F, E, F, E, E, T, F, E, E, T, E, T, T, F]), ([F, E, F, E, T, E, E, F, E, E, T, T, T, F], [F, F, E, E, T, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5044 (And.intro z_5049 trivial))

theorem z_5051 : le (tf [F, E, E, F, T, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, E, E, T, T, F] [([F, E, E, F, E, T, E, F, T, E, E, T, T, F], [F, E, E, F, E, T, F, E, T, E, E, T, T, F]), ([F, E, E, F, T, E, E, F, E, T, E, T, T, F], [F, E, F, E, T, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5045 (And.intro z_5050 trivial))

theorem z_5052 : le (tf [E, F, E, F, T, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, E, E, T, T, F] [([E, F, E, F, E, T, T, F, E, E, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, E, T, T, F]), ([E, F, E, F, T, E, E, F, T, E, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5046 (And.intro z_5051 trivial))

theorem z_5053 : le (tf [E, F, E, F, T, E, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, E, F, E, T, E, T, F] [([E, F, E, F, E, T, T, E, F, E, T, E, T, F], [F, E, E, F, E, T, T, E, F, E, T, E, T, F]), ([E, F, E, F, T, E, E, T, F, E, T, E, T, F], [E, F, E, F, T, E, E, T, F, E, T, F, T, E]), ([E, F, E, F, T, E, T, E, F, E, E, T, T, F], [E, F, E, F, T, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5047 (And.intro z_5048 (And.intro z_5052 trivial)))

theorem z_5054 : le (tf [E, F, E, F, T, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, E, T, F, E, E, T, F] [([E, F, E, F, E, T, T, E, T, F, E, E, T, F], [F, E, E, F, E, T, T, E, T, F, E, E, T, F]), ([E, F, E, F, T, E, E, T, T, F, E, E, T, F], [F, E, E, F, T, E, E, T, T, F, E, E, T, F]), ([E, F, E, F, T, E, T, E, E, F, T, E, T, F], [E, F, E, F, T, E, T, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5036 (And.intro z_5028 (And.intro z_5053 trivial)))

theorem z_5055 : le (tf [F, E, E, F, E, T, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, T, E, E, T, F] [([F, E, E, F, E, T, E, F, T, T, E, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, F, T, E]), ([F, E, E, F, E, T, T, F, E, E, T, E, T, F], [F, E, E, F, E, T, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1755 (And.intro z_1757 trivial))

theorem z_5056 : le (tf [F, E, E, F, T, E, E, F, T, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, T, E, E, T, F] [([F, E, E, F, E, T, E, F, T, T, E, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, F, T, E]), ([F, E, E, F, T, E, E, F, T, E, T, E, T, F], [F, E, E, F, T, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1755 (And.intro z_4433 trivial))

theorem z_5057 : le (tf [E, F, E, F, T, E, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, T, E, E, T, F] [([E, F, E, F, E, T, T, F, E, T, E, E, T, F], [F, E, E, F, E, T, T, F, E, T, E, E, T, F]), ([E, F, E, F, T, E, E, F, T, T, E, E, T, F], [F, E, E, F, T, E, E, F, T, T, E, E, T, F]), ([E, F, E, F, T, E, T, F, E, E, T, E, T, F], [E, F, E, F, T, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5055 (And.intro z_5056 (And.intro z_4434 trivial)))

theorem z_5058 : le (tf [E, F, T, F, E, E, T, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, F, T, E, E, T, F] [([E, F, E, F, T, E, T, E, F, T, E, E, T, F], [E, F, E, F, T, E, T, F, E, T, E, E, T, F]), ([E, F, T, F, E, E, E, T, F, T, E, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, F, T, E]), ([E, F, T, F, E, E, T, E, F, E, T, E, T, F], [E, F, T, F, E, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5057 (And.intro z_4465 (And.intro z_4438 trivial)))

theorem z_5059 : le (tf [E, F, T, F, E, E, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, T, E, F, E, T, F] [([E, F, E, F, T, E, T, E, T, E, F, E, T, F], [E, F, E, F, T, E, T, E, T, F, E, E, T, F]), ([E, F, T, F, E, E, E, T, T, E, F, E, T, F], [E, F, T, F, E, E, E, T, T, F, E, E, T, F]), ([E, F, T, F, E, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5054 (And.intro z_5031 (And.intro z_5058 trivial)))

theorem z_5060 : le (tf [T, F, F, E, E, F, E, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5061 : le (tf [T, F, F, E, E, E, F, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, T, E, T, T, F] [([T, F, F, E, E, E, F, E, E, E, T, T, T, F], [T, F, F, E, E, F, E, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5060 trivial)

theorem z_5062 : le (tf [T, F, F, E, E, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, T, E, E, T, T, F] [([T, F, F, E, E, E, E, F, E, T, E, T, T, F], [T, F, F, E, E, E, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5061 trivial)

theorem z_5063 : le (tf [T, F, F, E, E, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, F, E, T, T, F] [([T, F, F, E, E, E, E, E, T, F, E, T, T, F], [T, F, F, E, E, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5062 trivial)

theorem z_5064 : le (tf [T, F, F, E, E, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, E, E, F, T, T, F] [([T, F, F, E, E, E, E, T, E, E, F, T, T, F], [T, F, F, E, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5063 trivial)

theorem z_5065 : le (tf [T, F, E, F, E, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, T, F, E, T, F] [([E, F, T, F, E, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, F, T, E, E, T, F]), ([T, F, E, F, E, E, E, T, E, T, F, E, T, F], [T, F, E, F, E, E, E, T, F, T, E, E, T, F]), ([T, F, E, F, E, E, T, E, E, E, F, T, T, F], [T, F, F, E, E, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5058 (And.intro z_5033 (And.intro z_5064 trivial)))

theorem z_5066 : le (tf [T, F, E, E, F, E, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, E, F, E, T, F] [([E, F, T, E, F, E, T, E, T, E, F, E, T, F], [E, F, T, F, E, E, T, E, T, E, F, E, T, F]), ([T, F, E, E, F, E, E, T, T, E, F, E, T, F], [T, F, E, F, E, E, E, T, T, E, F, E, T, F]), ([T, F, E, E, F, E, T, E, E, T, F, E, T, F], [T, F, E, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5059 (And.intro z_5034 (And.intro z_5065 trivial)))

theorem z_5067 : le (tf [T, F, E, E, E, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, F, T, E, F] [([E, F, T, E, E, F, T, E, T, E, F, T, E, F], [F, E, T, E, E, F, T, E, T, E, F, T, E, F]), ([T, F, E, E, E, F, E, T, T, E, F, T, E, F], [T, F, E, E, F, E, E, T, T, E, F, T, E, F]), ([T, F, E, E, E, F, T, E, E, T, F, T, E, F], [T, F, E, E, E, F, T, E, F, T, E, T, E, F]), ([T, F, E, E, E, F, T, E, T, E, F, E, T, F], [T, F, E, E, F, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5024 (And.intro z_5035 (And.intro z_4768 (And.intro z_5066 trivial))))

theorem z_5068 : le (tf [T, F, E, E, E, E, T, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, T, F, E, E, F] [([E, F, T, E, E, E, T, F, T, T, F, E, E, F], [F, E, T, E, E, E, T, F, T, T, F, E, E, F]), ([T, F, E, E, E, E, T, F, T, E, F, T, E, F], [T, F, E, E, E, F, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5025 (And.intro z_5067 trivial))

theorem z_5069 : le (tf [F, E, T, E, F, T, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, T, E, E, E, E, F, T, F, T] [([F, E, E, T, F, T, E, E, E, E, F, T, F, T], [F, E, F, T, E, T, E, E, E, E, F, T, F, T]), ([F, E, T, E, F, E, T, E, E, E, F, T, F, T], [F, E, T, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2554 (And.intro z_3616 trivial))

theorem z_5070 : le (tf [F, E, T, E, E, T, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, T, F, E, F, T] [([F, E, E, T, E, T, F, E, E, T, F, E, F, T], [F, E, E, T, F, T, E, E, E, T, F, E, F, T]), ([F, E, T, E, E, E, F, T, E, T, F, E, F, T], [F, E, T, E, E, E, F, T, F, T, E, E, F, T]), ([F, E, T, E, E, T, F, E, E, E, F, T, F, T], [F, E, T, E, F, T, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2555 (And.intro z_3704 (And.intro z_5069 trivial)))

theorem z_5071 : le (tf [F, E, T, E, E, T, E, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, E, T, F, T, F, E] [([F, E, E, T, E, T, E, F, E, T, F, T, F, E], [F, E, E, T, E, T, F, E, E, T, F, T, F, E]), ([F, E, T, E, E, E, T, F, E, T, F, T, F, E], [F, E, T, E, E, F, T, E, E, T, F, T, F, E]), ([F, E, T, E, E, T, E, F, E, T, F, E, F, T], [F, E, T, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2556 (And.intro z_5022 (And.intro z_5070 trivial)))

theorem z_5072 : le (tf [F, E, T, E, E, T, E, F, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, E, F, T, F, T, E] [([F, E, E, T, E, T, E, F, E, F, T, F, T, E], [F, E, E, T, E, T, F, E, E, F, T, F, T, E]), ([F, E, T, E, E, E, T, F, E, F, T, F, T, E], [F, E, T, E, E, F, T, E, E, F, T, F, T, E]), ([F, E, T, E, E, T, E, F, E, F, T, F, E, T], [F, E, T, E, E, T, F, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3245 (And.intro z_3320 (And.intro z_3679 trivial)))

theorem z_5073 : le (tf [F, E, T, E, E, T, E, F, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, T, F, E, E, T, F] [([F, E, E, T, E, T, E, F, T, F, E, E, T, F], [F, E, E, T, E, T, E, F, T, F, E, F, T, E]), ([F, E, T, E, E, E, T, F, T, F, E, E, T, F], [F, E, T, E, E, F, T, E, T, F, E, E, T, F]), ([F, E, T, E, E, T, E, F, E, F, T, E, T, F], [F, E, T, E, E, T, E, F, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3248 (And.intro z_5023 (And.intro z_5072 trivial)))

theorem z_5074 : le (tf [F, E, T, E, E, T, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, T, E, F, T, E, F] [([F, E, E, T, E, T, E, F, T, E, F, T, E, F], [F, E, E, T, E, T, E, F, T, E, F, T, F, E]), ([F, E, T, E, E, E, T, F, T, E, F, T, E, F], [F, E, T, E, E, F, T, E, T, E, F, T, E, F]), ([F, E, T, E, E, T, E, F, E, T, F, T, E, F], [F, E, T, E, E, T, E, F, E, T, F, T, F, E]), ([F, E, T, E, E, T, E, F, T, E, F, E, T, F], [F, E, T, E, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2559 (And.intro z_5024 (And.intro z_5071 (And.intro z_5073 trivial))))

theorem z_5075 : le (tf [T, F, E, F, E, E, E, E, F, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, T, T, F, E] [([E, F, T, F, E, E, E, E, F, T, T, T, F, E], [F, E, T, F, E, E, E, E, F, T, T, T, F, E]), ([T, F, E, F, E, E, E, E, F, T, T, E, F, T], [T, F, E, F, E, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2585 (And.intro z_4425 trivial))

theorem z_5076 : le (tf [T, F, E, E, F, E, E, T, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, T, T, F, E] [([E, F, T, E, F, E, E, T, F, E, T, T, F, E], [F, E, T, E, F, E, E, T, F, E, T, T, F, E]), ([T, F, E, E, F, E, E, E, F, T, T, T, F, E], [T, F, E, F, E, E, E, E, F, T, T, T, F, E]), ([T, F, E, E, F, E, E, T, F, E, T, E, F, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2586 (And.intro z_5075 (And.intro z_4428 trivial)))

theorem z_5077 : le (tf [T, F, E, E, E, F, E, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, T, F, E] [([E, F, T, E, E, F, E, T, F, T, E, T, F, E], [F, E, T, E, E, F, E, T, F, T, E, T, F, E]), ([T, F, E, E, E, F, E, T, F, E, T, T, F, E], [T, F, E, E, F, E, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, F, E, T, F, T, E, E, F, T], [T, F, E, E, E, F, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2588 (And.intro z_5076 (And.intro z_4430 trivial)))

theorem z_5078 : le (tf [E, F, T, F, E, E, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, F, T, E, E, F, T] [([E, F, E, F, T, E, E, T, F, T, E, E, F, T], [F, E, E, F, T, E, E, T, F, T, E, E, F, T]), ([E, F, T, F, E, E, E, T, F, E, T, E, F, T], [F, E, T, F, E, E, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_180 (And.intro z_2572 trivial))

theorem z_5079 : le (tf [T, F, F, E, E, E, E, E, F, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5080 : le (tf [T, F, F, E, E, E, E, E, T, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, F, E, T, F, T] [([T, F, F, E, E, E, E, E, E, F, T, T, F, T], [T, F, F, E, E, E, E, E, F, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5079 trivial)

theorem z_5081 : le (tf [T, F, F, E, E, E, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, T, F, E, F, T] [([T, F, F, E, E, E, E, E, T, E, F, T, F, T], [T, F, F, E, E, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5080 trivial)

theorem z_5082 : le (tf [T, F, F, E, E, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, E, F, T, F, T] [([T, F, F, E, E, E, E, E, T, E, F, T, F, T], [T, F, F, E, E, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5080 trivial)

theorem z_5083 : le (tf [T, F, E, F, E, E, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, T, F, E, F, T] [([E, F, T, F, E, E, E, T, E, T, F, E, F, T], [E, F, T, F, E, E, E, T, F, T, E, E, F, T]), ([T, F, E, F, E, E, E, E, T, T, F, E, F, T], [T, F, F, E, E, E, E, E, T, T, F, E, F, T]), ([T, F, E, F, E, E, E, T, E, E, F, T, F, T], [T, F, F, E, E, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5078 (And.intro z_5081 (And.intro z_5082 trivial)))

theorem z_5084 : le (tf [F, E, T, F, E, E, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, T, E, E, E, F, T, F, T] [([F, E, E, F, T, E, T, E, E, E, F, T, F, T], [F, E, E, F, T, E, T, E, E, F, E, T, F, T]), ([F, E, T, F, E, E, E, T, E, E, F, T, F, T], [F, E, T, F, E, E, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3597 (And.intro z_2640 trivial))

theorem z_5085 : le (tf [T, F, E, F, E, E, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, E, F, T, F, T] [([E, F, T, F, E, E, T, E, E, E, F, T, F, T], [F, E, T, F, E, E, T, E, E, E, F, T, F, T]), ([T, F, E, F, E, E, E, T, E, E, F, T, F, T], [T, F, F, E, E, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5084 (And.intro z_5082 trivial))

theorem z_5086 : le (tf [T, F, E, E, F, E, T, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, T, F, E, F, T] [([E, F, T, E, F, E, T, E, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, E, T, F, E, F, T]), ([T, F, E, E, F, E, E, T, E, T, F, E, F, T], [T, F, E, F, E, E, E, T, E, T, F, E, F, T]), ([T, F, E, E, F, E, T, E, E, E, F, T, F, T], [T, F, E, F, E, E, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5021 (And.intro z_5083 (And.intro z_5085 trivial)))

theorem z_5087 : le (tf [T, F, E, E, E, F, T, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, T, F, T, F, E] [([E, F, T, E, E, F, T, E, E, T, F, T, F, E], [F, E, T, E, E, F, T, E, E, T, F, T, F, E]), ([T, F, E, E, E, F, E, T, E, T, F, T, F, E], [T, F, E, E, E, F, E, T, F, T, E, T, F, E]), ([T, F, E, E, E, F, T, E, E, T, F, E, F, T], [T, F, E, E, F, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5022 (And.intro z_5077 (And.intro z_5086 trivial)))

theorem z_5088 : le (tf [F, E, T, E, F, E, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, T, F, E, F, T] [([F, E, E, T, F, E, E, E, T, T, F, E, F, T], [F, E, E, T, F, E, E, E, T, T, F, F, E, T]), ([F, E, T, E, F, E, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2543 (And.intro z_3613 trivial))

theorem z_5089 : le (tf [F, E, T, E, F, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, E, E, F, T, F, T] [([F, E, E, T, F, E, E, T, E, E, F, T, F, T], [F, E, F, T, E, E, E, T, E, E, F, T, F, T]), ([F, E, T, E, F, E, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2549 (And.intro z_3613 trivial))

theorem z_5090 : le (tf [F, E, T, E, E, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, T, F, E, F, T] [([F, E, E, T, E, F, E, T, E, T, F, E, F, T], [F, E, E, T, F, E, E, T, E, T, F, E, F, T]), ([F, E, T, E, E, F, E, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, E, T, T, F, E, F, T]), ([F, E, T, E, E, F, E, T, E, E, F, T, F, T], [F, E, T, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2550 (And.intro z_5088 (And.intro z_5089 trivial)))

theorem z_5091 : le (tf [F, E, T, F, E, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, T, E, F, T, F, T] [([F, E, E, F, T, E, E, E, T, E, F, T, F, T], [F, E, E, F, T, E, E, E, T, F, E, T, F, T]), ([F, E, T, F, E, E, E, E, E, T, F, T, F, T], [F, E, T, F, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3594 (And.intro z_3698 trivial))

theorem z_5092 : le (tf [T, F, F, E, E, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, E, T, F, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5093 : le (tf [T, F, E, F, E, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, E, F, T, F, T] [([E, F, T, F, E, E, E, E, T, E, F, T, F, T], [F, E, T, F, E, E, E, E, T, E, F, T, F, T]), ([T, F, E, F, E, E, E, E, E, T, F, T, F, T], [T, F, F, E, E, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5091 (And.intro z_5092 trivial))

theorem z_5094 : le (tf [T, F, E, E, F, E, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, T, F, E, F, T] [([E, F, T, E, F, E, E, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, E, T, T, F, E, F, T]), ([T, F, E, E, F, E, E, E, T, E, F, T, F, T], [T, F, E, F, E, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5088 (And.intro z_5093 trivial))

theorem z_5095 : le (tf [T, F, E, E, F, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, E, F, T, F, T] [([E, F, T, E, F, E, E, T, E, E, F, T, F, T], [F, E, T, E, F, E, E, T, E, E, F, T, F, T]), ([T, F, E, E, F, E, E, E, T, E, F, T, F, T], [T, F, E, F, E, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5089 (And.intro z_5093 trivial))

theorem z_5096 : le (tf [T, F, E, E, E, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, T, F, E, F, T] [([E, F, T, E, E, F, E, T, E, T, F, E, F, T], [F, E, T, E, E, F, E, T, E, T, F, E, F, T]), ([T, F, E, E, E, F, E, E, T, T, F, E, F, T], [T, F, E, E, F, E, E, E, T, T, F, E, F, T]), ([T, F, E, E, E, F, E, T, E, E, F, T, F, T], [T, F, E, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5090 (And.intro z_5094 (And.intro z_5095 trivial)))

theorem z_5097 : le (tf [T, F, E, E, F, T, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, E, F, T, F, T] [([E, F, T, E, F, T, E, E, E, E, F, T, F, T], [F, E, T, E, F, T, E, E, E, E, F, T, F, T]), ([T, F, E, E, F, E, T, E, E, E, F, T, F, T], [T, F, E, F, E, E, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5069 (And.intro z_5085 trivial))

theorem z_5098 : le (tf [T, F, E, E, E, T, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, T, F, E, F, T] [([E, F, T, E, E, T, F, E, E, T, F, E, F, T], [F, E, T, E, E, T, F, E, E, T, F, E, F, T]), ([T, F, E, E, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, E, F, E, T, E, T, F, E, F, T]), ([T, F, E, E, E, T, F, E, E, E, F, T, F, T], [T, F, E, E, F, T, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5070 (And.intro z_5096 (And.intro z_5097 trivial)))

theorem z_5099 : le (tf [T, F, E, E, E, T, E, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, T, F, T, F, E] [([E, F, T, E, E, T, E, F, E, T, F, T, F, E], [F, E, T, E, E, T, E, F, E, T, F, T, F, E]), ([T, F, E, E, E, E, T, F, E, T, F, T, F, E], [T, F, E, E, E, F, T, E, E, T, F, T, F, E]), ([T, F, E, E, E, T, E, F, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5071 (And.intro z_5087 (And.intro z_5098 trivial)))

theorem z_5100 : le (tf [T, F, E, E, E, T, E, F, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, F, E, E, T, F] [([E, F, T, E, E, T, E, F, T, F, E, E, T, F], [F, E, T, E, E, T, E, F, T, F, E, E, T, F]), ([T, F, E, E, E, E, T, F, T, F, E, E, T, F], [T, F, E, E, E, E, T, F, T, F, E, F, T, E]), ([T, F, E, E, E, T, E, F, E, F, T, E, T, F], [T, F, E, E, E, T, E, F, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5073 (And.intro z_4945 (And.intro z_4954 trivial)))

theorem z_5101 : le (tf [T, F, E, E, E, T, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, E, F, T, E, F] [([E, F, T, E, E, T, E, F, T, E, F, T, E, F], [F, E, T, E, E, T, E, F, T, E, F, T, E, F]), ([T, F, E, E, E, E, T, F, T, E, F, T, E, F], [T, F, E, E, E, F, T, E, T, E, F, T, E, F]), ([T, F, E, E, E, T, E, F, E, T, F, T, E, F], [T, F, E, E, E, T, E, F, E, T, F, T, F, E]), ([T, F, E, E, E, T, E, F, T, E, F, E, T, F], [T, F, E, E, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5074 (And.intro z_5067 (And.intro z_5099 (And.intro z_5100 trivial))))

theorem z_5102 : le (tf [T, E, F, E, E, T, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, T, F, E, E, F] [([E, T, F, E, E, T, E, F, T, T, F, E, E, F], [E, T, F, E, E, T, E, F, T, T, F, E, F, E]), ([T, E, F, E, E, E, T, F, T, T, F, E, E, F], [T, F, E, E, E, E, T, F, T, T, F, E, E, F]), ([T, E, F, E, E, T, E, F, T, E, F, T, E, F], [T, F, E, E, E, T, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2631 (And.intro z_5068 (And.intro z_5101 trivial)))

theorem z_5103 : le (tf [F, E, E, E, T, T, T, F, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5104 : le (tf [F, E, E, T, E, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, F, E, E, T, F] [([F, E, E, E, T, T, T, F, E, F, E, E, T, F], [F, E, E, E, T, T, T, F, F, E, E, E, T, F]), ([F, E, E, T, E, T, E, F, T, F, E, E, T, F], [F, E, E, T, E, T, E, F, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5103 (And.intro z_3248 trivial))

theorem z_5105 : le (tf [F, E, T, E, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, T, F, E, E, F, E, T, F] [([F, E, E, T, E, T, T, F, E, E, F, E, T, F], [F, E, E, T, E, T, T, F, E, F, E, E, T, F]), ([F, E, T, E, E, T, E, F, T, E, F, E, T, F], [F, E, T, E, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5104 (And.intro z_5073 trivial))

theorem z_5106 : le (tf [T, F, E, E, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, E, F, E, T, F] [([E, F, T, E, E, T, T, F, E, E, F, E, T, F], [F, E, T, E, E, T, T, F, E, E, F, E, T, F]), ([T, F, E, E, E, T, E, F, T, E, F, E, T, F], [T, F, E, E, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5105 (And.intro z_5100 trivial))

theorem z_5107 : le (tf [T, E, F, E, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, F, T, E, F] [([E, T, F, E, E, T, T, F, E, E, F, T, E, F], [E, T, F, E, E, T, T, F, E, E, F, T, F, E]), ([T, E, F, E, E, T, E, F, T, E, F, T, E, F], [T, F, E, E, E, T, E, F, T, E, F, T, E, F]), ([T, E, F, E, E, T, T, F, E, E, F, E, T, F], [T, F, E, E, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2648 (And.intro z_5101 (And.intro z_5106 trivial)))

theorem z_5108 : le (tf [T, E, E, F, E, T, T, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, T, F, E, E, F] [([E, T, E, F, E, T, T, F, E, T, F, E, E, F], [E, T, E, F, E, T, T, F, E, T, F, E, F, E]), ([T, E, E, F, E, T, E, F, T, T, F, E, E, F], [T, E, F, E, E, T, E, F, T, T, F, E, E, F]), ([T, E, E, F, E, T, T, F, E, E, F, T, E, F], [T, E, F, E, E, T, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2649 (And.intro z_5102 (And.intro z_5107 trivial)))

theorem z_5109 : le (tf [T, E, E, E, F, T, T, F, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, T, E, F, E, E, F] [([E, T, E, E, F, T, T, F, T, E, F, E, E, F], [E, T, E, E, F, T, T, F, T, E, F, E, F, E]), ([T, E, E, E, F, T, T, F, E, T, F, E, E, F], [T, E, E, F, E, T, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2650 (And.intro z_5108 trivial))

theorem z_5110 : le (tf [F, E, T, E, E, F, T, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, E, F, E, F, T] [([F, E, E, T, E, F, T, E, T, E, F, E, F, T], [F, E, E, T, F, E, T, E, T, E, F, E, F, T]), ([F, E, T, E, E, F, E, T, T, E, F, E, F, T], [F, E, T, E, F, E, E, T, T, E, F, E, F, T]), ([F, E, T, E, E, F, T, E, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2535 (And.intro z_2589 (And.intro z_5021 trivial)))

theorem z_5111 : le (tf [T, F, E, E, F, E, E, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, E, F, E, F, T] [([E, F, T, E, F, E, E, T, T, E, F, E, F, T], [F, E, T, E, F, E, E, T, T, E, F, E, F, T]), ([T, F, E, E, F, E, E, T, E, T, F, E, F, T], [T, F, E, F, E, E, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2589 (And.intro z_5083 trivial))

theorem z_5112 : le (tf [T, F, E, E, E, F, T, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, F, E, F, T] [([E, F, T, E, E, F, T, E, T, E, F, E, F, T], [F, E, T, E, E, F, T, E, T, E, F, E, F, T]), ([T, F, E, E, E, F, E, T, T, E, F, E, F, T], [T, F, E, E, F, E, E, T, T, E, F, E, F, T]), ([T, F, E, E, E, F, T, E, E, T, F, E, F, T], [T, F, E, E, F, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5110 (And.intro z_5111 (And.intro z_5086 trivial)))

theorem z_5113 : le (tf [T, F, E, E, E, E, T, F, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, E, F, T, F, E] [([E, F, T, E, E, E, T, F, T, E, F, T, F, E], [E, F, T, E, E, E, T, F, T, F, E, T, F, E]), ([T, F, E, E, E, E, T, F, E, T, F, T, F, E], [T, F, E, E, E, F, T, E, E, T, F, T, F, E]), ([T, F, E, E, E, E, T, F, T, E, F, E, F, T], [T, F, E, E, E, F, T, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3620 (And.intro z_5087 (And.intro z_5112 trivial)))

theorem z_5114 : le (tf [T, E, F, E, E, E, T, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, T, F, E, F, E] [([E, T, F, E, E, E, T, F, T, T, F, E, F, E], [E, T, F, E, E, F, T, E, T, T, F, E, F, E]), ([T, E, F, E, E, E, T, F, T, E, F, T, F, E], [T, F, E, E, E, E, T, F, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2582 (And.intro z_5113 trivial))

theorem z_5115 : le (tf [F, E, T, E, E, T, E, F, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, T, E, F, E, F, T] [([F, E, E, T, E, T, E, F, T, E, F, E, F, T], [F, E, E, T, E, T, F, E, T, E, F, E, F, T]), ([F, E, T, E, E, E, T, F, T, E, F, E, F, T], [F, E, T, E, E, F, T, E, T, E, F, E, F, T]), ([F, E, T, E, E, T, E, F, E, T, F, E, F, T], [F, E, T, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2558 (And.intro z_5110 (And.intro z_5070 trivial)))

theorem z_5116 : le (tf [T, F, E, E, E, T, E, F, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, E, F, E, F, T] [([E, F, T, E, E, T, E, F, T, E, F, E, F, T], [F, E, T, E, E, T, E, F, T, E, F, E, F, T]), ([T, F, E, E, E, E, T, F, T, E, F, E, F, T], [T, F, E, E, E, F, T, E, T, E, F, E, F, T]), ([T, F, E, E, E, T, E, F, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5115 (And.intro z_5112 (And.intro z_5098 trivial)))

theorem z_5117 : le (tf [T, E, F, E, E, T, E, F, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, E, F, T, F, E] [([E, T, F, E, E, T, E, F, T, E, F, T, F, E], [E, T, F, E, E, T, F, E, T, E, F, T, F, E]), ([T, E, F, E, E, E, T, F, T, E, F, T, F, E], [T, F, E, E, E, E, T, F, T, E, F, T, F, E]), ([T, E, F, E, E, T, E, F, E, T, F, T, F, E], [T, F, E, E, E, T, E, F, E, T, F, T, F, E]), ([T, E, F, E, E, T, E, F, T, E, F, E, F, T], [T, F, E, E, E, T, E, F, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2630 (And.intro z_5113 (And.intro z_5099 (And.intro z_5116 trivial))))

theorem z_5118 : le (tf [T, E, E, F, E, T, E, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, T, F, E, F, E] [([E, T, E, F, E, T, E, F, T, T, F, E, F, E], [E, T, F, E, E, T, E, F, T, T, F, E, F, E]), ([T, E, E, F, E, E, T, F, T, T, F, E, F, E], [T, E, F, E, E, E, T, F, T, T, F, E, F, E]), ([T, E, E, F, E, T, E, F, T, E, F, T, F, E], [T, E, F, E, E, T, E, F, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2631 (And.intro z_5114 (And.intro z_5117 trivial)))

theorem z_5119 : le (tf [T, E, F, E, E, T, T, F, E, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, F, E, F, T] [([E, T, F, E, E, T, T, F, E, E, F, E, F, T], [F, T, E, E, E, T, T, F, E, E, F, E, F, T]), ([T, E, F, E, E, T, E, F, T, E, F, E, F, T], [T, F, E, E, E, T, E, F, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2647 (And.intro z_5116 trivial))

theorem z_5120 : le (tf [T, E, E, F, E, T, T, F, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, E, F, T, F, E] [([E, T, E, F, E, T, T, F, E, E, F, T, F, E], [E, T, F, E, E, T, T, F, E, E, F, T, F, E]), ([T, E, E, F, E, T, E, F, T, E, F, T, F, E], [T, E, F, E, E, T, E, F, T, E, F, T, F, E]), ([T, E, E, F, E, T, T, F, E, E, F, E, F, T], [T, E, F, E, E, T, T, F, E, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2648 (And.intro z_5117 (And.intro z_5119 trivial)))

theorem z_5121 : le (tf [T, E, E, E, F, T, T, F, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, T, F, E, F, E] [([E, T, E, E, F, T, T, F, E, T, F, E, F, E], [E, T, E, F, E, T, T, F, E, T, F, E, F, E]), ([T, E, E, E, F, T, E, F, T, T, F, E, F, E], [T, E, E, F, E, T, E, F, T, T, F, E, F, E]), ([T, E, E, E, F, T, T, F, E, E, F, T, F, E], [T, E, E, F, E, T, T, F, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2649 (And.intro z_5118 (And.intro z_5120 trivial)))

theorem z_5122 : le (tf [F, E, T, E, E, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, T, F, T, F, E] [([F, E, E, T, E, F, E, E, T, T, F, T, F, E], [F, E, E, T, F, E, E, E, T, T, F, T, F, E]), ([F, E, T, E, E, F, E, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2544 (And.intro z_5088 trivial))

theorem z_5123 : le (tf [T, F, E, E, E, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, T, F, T, F, E] [([E, F, T, E, E, F, E, E, T, T, F, T, F, E], [F, E, T, E, E, F, E, E, T, T, F, T, F, E]), ([T, F, E, E, E, F, E, E, T, T, F, E, F, T], [T, F, E, E, F, E, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5122 (And.intro z_5094 trivial))

theorem z_5124 : le (tf [T, F, E, E, E, E, F, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, E, T, F, T, F, E] [([E, F, T, E, E, E, F, T, E, T, F, T, F, E], [E, F, T, E, E, E, F, T, F, T, E, T, F, E]), ([T, F, E, E, E, E, F, E, T, T, F, T, F, E], [T, F, E, E, E, F, E, E, T, T, F, T, F, E]), ([T, F, E, E, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, E, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3705 (And.intro z_5123 (And.intro z_5096 trivial)))

theorem z_5125 : le (tf [F, E, T, E, E, E, F, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, T, E, F, E, F, T] [([F, E, E, T, E, E, F, T, T, E, F, E, F, T], [F, E, E, T, E, F, E, T, T, E, F, E, F, T]), ([F, E, T, E, E, E, F, T, E, T, F, E, F, T], [F, E, T, E, E, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2557 (And.intro z_5090 trivial))

theorem z_5126 : le (tf [T, F, E, E, E, E, F, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, E, F, E, F, T] [([E, F, T, E, E, E, F, T, T, E, F, E, F, T], [F, E, T, E, E, E, F, T, T, E, F, E, F, T]), ([T, F, E, E, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, E, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5125 (And.intro z_5096 trivial))

theorem z_5127 : le (tf [T, E, F, E, E, E, F, T, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, E, F, T, F, E] [([E, T, F, E, E, E, F, T, T, E, F, T, F, E], [F, T, E, E, E, E, F, T, T, E, F, T, F, E]), ([T, E, F, E, E, E, F, T, E, T, F, T, F, E], [T, F, E, E, E, E, F, T, E, T, F, T, F, E]), ([T, E, F, E, E, E, F, T, T, E, F, E, F, T], [T, F, E, E, E, E, F, T, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2607 (And.intro z_5124 (And.intro z_5126 trivial)))

theorem z_5128 : le (tf [T, E, F, E, E, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, E, T, F, T, F, E] [([E, T, F, E, E, T, F, E, E, T, F, T, F, E], [E, T, F, E, F, T, E, E, E, T, F, T, F, E]), ([T, E, F, E, E, E, F, T, E, T, F, T, F, E], [T, F, E, E, E, E, F, T, E, T, F, T, F, E]), ([T, E, F, E, E, T, F, E, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2620 (And.intro z_5124 (And.intro z_5098 trivial)))

theorem z_5129 : le (tf [T, E, F, E, E, T, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, E, F, E, F, T] [([E, T, F, E, E, T, F, E, T, E, F, E, F, T], [F, T, E, E, E, T, F, E, T, E, F, E, F, T]), ([T, E, F, E, E, E, F, T, T, E, F, E, F, T], [T, F, E, E, E, E, F, T, T, E, F, E, F, T]), ([T, E, F, E, E, T, F, E, E, T, F, E, F, T], [T, F, E, E, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2629 (And.intro z_5126 (And.intro z_5098 trivial)))

theorem z_5130 : le (tf [T, E, E, F, E, T, F, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, E, F, T, F, E] [([E, T, E, F, E, T, F, E, T, E, F, T, F, E], [E, T, F, E, E, T, F, E, T, E, F, T, F, E]), ([T, E, E, F, E, E, F, T, T, E, F, T, F, E], [T, E, F, E, E, E, F, T, T, E, F, T, F, E]), ([T, E, E, F, E, T, F, E, E, T, F, T, F, E], [T, E, F, E, E, T, F, E, E, T, F, T, F, E]), ([T, E, E, F, E, T, F, E, T, E, F, E, F, T], [T, E, F, E, E, T, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2630 (And.intro z_5127 (And.intro z_5128 (And.intro z_5129 trivial))))

theorem z_5131 : le (tf [F, E, T, F, T, E, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, F, T, E, E, E, E, E, F, T, F, T] [([F, E, T, F, E, T, E, E, E, E, F, T, F, T], [F, E, T, F, E, T, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2613 trivial)

theorem z_5132 : le (tf [F, E, T, E, T, F, E, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, T, F, E, F, T] [([F, E, E, T, T, F, E, E, E, T, F, E, F, T], [F, E, E, T, T, F, E, E, F, T, E, E, F, T]), ([F, E, T, E, E, F, T, E, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, E, T, F, E, F, T]), ([F, E, T, E, T, F, E, E, E, E, F, T, F, T], [F, E, T, F, T, E, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2370 (And.intro z_5021 (And.intro z_5131 trivial)))

theorem z_5133 : le (tf [E, F, T, E, T, F, E, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, E, T, F, T, F, E] [([E, F, E, T, T, F, E, E, E, T, F, T, F, E], [E, F, E, T, T, F, E, E, F, T, E, T, F, E]), ([E, F, T, E, E, F, T, E, E, T, F, T, F, E], [F, E, T, E, E, F, T, E, E, T, F, T, F, E]), ([E, F, T, E, T, F, E, E, E, T, F, E, F, T], [F, E, T, E, T, F, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2371 (And.intro z_5022 (And.intro z_5132 trivial)))

theorem z_5134 : le (tf [F, E, E, F, E, T, T, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, T, E, T, F, E] [([F, E, E, F, E, T, E, F, T, T, E, T, F, E], [F, E, F, E, E, T, E, F, T, T, E, T, F, E]), ([F, E, E, F, E, T, T, F, E, E, T, T, F, E], [F, E, F, E, E, T, T, F, E, E, T, T, F, E]), ([F, E, E, F, E, T, T, F, E, T, E, E, F, T], [F, E, E, F, E, T, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2335 (And.intro z_2340 (And.intro z_1758 trivial)))

theorem z_5135 : le (tf [E, F, E, F, T, E, T, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, T, E, T, F, E] [([E, F, E, F, E, T, T, F, E, T, E, T, F, E], [F, E, E, F, E, T, T, F, E, T, E, T, F, E]), ([E, F, E, F, T, E, E, F, T, T, E, T, F, E], [F, E, E, F, T, E, E, F, T, T, E, T, F, E]), ([E, F, E, F, T, E, T, F, E, E, T, T, F, E], [F, E, E, F, T, E, T, F, E, E, T, T, F, E]), ([E, F, E, F, T, E, T, F, E, T, E, E, F, T], [F, E, E, F, T, E, T, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5134 (And.intro z_2339 (And.intro z_2341 (And.intro z_2342 trivial))))

theorem z_5136 : le (tf [F, E, E, F, T, T, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, E, F, E, T, T, F, E] [([F, E, E, F, T, E, T, E, F, E, T, T, F, E], [F, E, E, F, T, E, T, F, E, E, T, T, F, E]), ([F, E, E, F, T, T, E, E, F, E, T, E, F, T], [F, E, F, E, T, T, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2341 (And.intro z_2622 trivial))

theorem z_5137 : le (tf [E, F, E, F, T, T, E, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, E, E, F, T, E, T, F, E] [([E, F, E, F, T, E, T, E, F, T, E, T, F, E], [E, F, E, F, T, E, T, F, E, T, E, T, F, E]), ([E, F, E, F, T, T, E, E, F, E, T, T, F, E], [F, E, E, F, T, T, E, E, F, E, T, T, F, E]), ([E, F, E, F, T, T, E, E, F, T, E, E, F, T], [F, E, E, F, T, T, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5135 (And.intro z_5136 (And.intro z_2609 trivial)))

theorem z_5138 : le (tf [F, F, E, E, E, F, E, T, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, T, T, E, T, F, E] [([F, F, E, E, E, F, E, T, T, E, T, T, F, E], [F, F, E, E, F, E, E, T, T, E, T, T, F, E]), ([F, F, E, E, E, F, E, T, T, T, E, E, F, T], [F, F, E, E, F, E, E, T, T, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_53 (And.intro z_2331 trivial))

theorem z_5139 : le (tf [F, E, F, E, E, F, T, E, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, T, E, T, T, E, T, F, E] [([F, E, F, E, E, F, E, T, T, T, E, T, F, E], [F, F, E, E, E, F, E, T, T, T, E, T, F, E]), ([F, E, F, E, E, F, T, E, T, E, T, T, F, E], [F, F, E, E, E, F, T, E, T, E, T, T, F, E]), ([F, E, F, E, E, F, T, E, T, T, E, E, F, T], [F, F, E, E, E, F, T, E, T, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5138 (And.intro z_58 (And.intro z_2332 trivial)))

theorem z_5140 : le (tf [F, E, E, F, E, F, T, T, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, T, E, T, E, T, F, E] [([F, E, E, F, E, F, T, E, T, T, E, T, F, E], [F, E, F, E, E, F, T, E, T, T, E, T, F, E]), ([F, E, E, F, E, F, T, T, E, E, T, T, F, E], [F, E, F, E, E, F, T, T, E, E, T, T, F, E]), ([F, E, E, F, E, F, T, T, E, T, E, E, F, T], [F, E, F, E, E, F, T, T, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5139 (And.intro z_2378 (And.intro z_2386 trivial)))

theorem z_5141 : le (tf [F, E, E, F, T, F, E, E, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, F, E, E, T, T, E, T, F, E] [([F, E, E, F, E, F, T, E, T, T, E, T, F, E], [F, E, F, E, E, F, T, E, T, T, E, T, F, E]), ([F, E, E, F, T, F, E, E, T, E, T, T, F, E], [F, E, F, E, T, F, E, E, T, E, T, T, F, E]), ([F, E, E, F, T, F, E, E, T, T, E, E, F, T], [F, E, F, E, T, F, E, E, T, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5139 (And.intro z_2352 (And.intro z_2387 trivial)))

theorem z_5142 : le (tf [E, F, E, F, T, F, E, T, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, T, E, T, E, T, F, E] [([E, F, E, F, E, F, T, T, E, T, E, T, F, E], [F, E, E, F, E, F, T, T, E, T, E, T, F, E]), ([E, F, E, F, T, F, E, E, T, T, E, T, F, E], [F, E, E, F, T, F, E, E, T, T, E, T, F, E]), ([E, F, E, F, T, F, E, T, E, E, T, T, F, E], [F, E, E, F, T, F, E, T, E, E, T, T, F, E]), ([E, F, E, F, T, F, E, T, E, T, E, E, F, T], [F, E, E, F, T, F, E, T, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5140 (And.intro z_5141 (And.intro z_2379 (And.intro z_2388 trivial))))

theorem z_5143 : le (tf [F, E, T, F, E, E, F, E, T, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, E, T, T, E, T, F, E] [([F, E, E, F, T, E, F, E, T, T, E, T, F, E], [F, E, E, F, T, F, E, E, T, T, E, T, F, E]), ([F, E, T, F, E, E, F, E, T, E, T, T, F, E], [F, E, T, F, E, F, E, E, T, E, T, T, F, E]), ([F, E, T, F, E, E, F, E, T, T, E, E, F, T], [F, E, T, F, E, E, F, E, T, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5141 (And.intro z_2381 (And.intro z_1850 trivial)))

theorem z_5144 : le (tf [E, F, T, F, E, E, F, T, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, E, T, E, T, F, E] [([E, F, E, F, T, E, F, T, E, T, E, T, F, E], [E, F, E, F, T, F, E, T, E, T, E, T, F, E]), ([E, F, T, F, E, E, F, E, T, T, E, T, F, E], [F, E, T, F, E, E, F, E, T, T, E, T, F, E]), ([E, F, T, F, E, E, F, T, E, E, T, T, F, E], [F, E, T, F, E, E, F, T, E, E, T, T, F, E]), ([E, F, T, F, E, E, F, T, E, T, E, E, F, T], [F, E, T, F, E, E, F, T, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5142 (And.intro z_5143 (And.intro z_2382 (And.intro z_2389 trivial))))

theorem z_5145 : le (tf [E, F, T, F, E, E, T, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, F, T, E, T, F, E] [([E, F, E, F, T, E, T, E, F, T, E, T, F, E], [E, F, E, F, T, E, T, F, E, T, E, T, F, E]), ([E, F, T, F, E, E, E, T, F, T, E, T, F, E], [E, F, T, F, E, E, F, T, E, T, E, T, F, E]), ([E, F, T, F, E, E, T, E, F, E, T, T, F, E], [F, E, T, F, E, E, T, E, F, E, T, T, F, E]), ([E, F, T, F, E, E, T, E, F, T, E, E, F, T], [F, E, T, F, E, E, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5135 (And.intro z_5144 (And.intro z_2392 (And.intro z_2395 trivial))))

theorem z_5146 : le (tf [E, F, T, F, E, T, E, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, E, T, F, T, F, E] [([E, F, E, F, T, T, E, E, E, T, F, T, F, E], [E, F, E, F, T, T, E, E, F, T, E, T, F, E]), ([E, F, T, F, E, E, T, E, E, T, F, T, F, E], [E, F, T, F, E, E, T, E, F, T, E, T, F, E]), ([E, F, T, F, E, T, E, E, E, T, F, E, F, T], [F, E, T, F, E, T, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5137 (And.intro z_5145 (And.intro z_2614 trivial)))

theorem z_5147 : le (tf [T, F, F, E, E, E, E, F, E, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, T, T, T, F, E] [([T, F, F, E, E, E, E, F, E, T, T, E, F, T], [T, F, F, E, E, E, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4441 trivial)

theorem z_5148 : le (tf [T, F, F, E, E, E, E, T, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, E, T, T, F, E] [([T, F, F, E, E, E, E, E, F, T, T, T, F, E], [T, F, F, E, E, E, E, F, E, T, T, T, F, E]), ([T, F, F, E, E, E, E, T, F, E, T, E, F, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5147 (And.intro z_4447 trivial))

theorem z_5149 : le (tf [T, F, E, F, E, E, E, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, T, E, T, F, E] [([E, F, T, F, E, E, E, T, F, T, E, T, F, E], [E, F, T, F, E, E, F, T, E, T, E, T, F, E]), ([T, F, E, F, E, E, E, T, F, E, T, T, F, E], [T, F, F, E, E, E, E, T, F, E, T, T, F, E]), ([T, F, E, F, E, E, E, T, F, T, E, E, F, T], [T, F, E, F, E, E, E, T, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5144 (And.intro z_5148 (And.intro z_4468 trivial)))

theorem z_5150 : le (tf [T, F, F, E, E, E, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, T, E, E, F, T] [([T, F, F, E, E, E, E, T, F, E, T, E, F, T], [T, F, F, E, E, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4447 trivial)

theorem z_5151 : le (tf [T, F, F, E, E, E, F, E, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5152 : le (tf [T, F, F, E, E, E, E, F, E, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, T, E, T, F, T] [([T, F, F, E, E, E, E, F, E, E, T, T, F, T], [T, F, F, E, E, E, F, E, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5151 trivial)

theorem z_5153 : le (tf [T, F, F, E, E, E, E, T, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, F, E, E, T, F, T] [([T, F, F, E, E, E, E, E, F, T, E, T, F, T], [T, F, F, E, E, E, E, F, E, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5152 trivial)

theorem z_5154 : le (tf [T, F, F, E, E, E, T, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, E, F, E, T, F, T] [([T, F, F, E, E, E, E, T, E, F, E, T, F, T], [T, F, F, E, E, E, E, T, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5153 trivial)

theorem z_5155 : le (tf [T, F, F, E, E, E, T, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, E, E, T, F, E, F, T] [([T, F, F, E, E, E, E, T, E, T, F, E, F, T], [T, F, F, E, E, E, E, T, F, T, E, E, F, T]), ([T, F, F, E, E, E, T, E, E, E, F, T, F, T], [T, F, F, E, E, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5150 (And.intro z_5154 trivial))

theorem z_5156 : le (tf [T, F, E, F, E, E, T, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, T, F, T, F, E] [([E, F, T, F, E, E, T, E, E, T, F, T, F, E], [E, F, T, F, E, E, T, E, F, T, E, T, F, E]), ([T, F, E, F, E, E, E, T, E, T, F, T, F, E], [T, F, E, F, E, E, E, T, F, T, E, T, F, E]), ([T, F, E, F, E, E, T, E, E, T, F, E, F, T], [T, F, F, E, E, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5145 (And.intro z_5149 (And.intro z_5155 trivial)))

theorem z_5157 : le (tf [T, F, F, E, E, T, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, E, E, F, T, F, T] [([T, F, F, E, E, E, T, E, E, E, F, T, F, T], [T, F, F, E, E, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5154 trivial)

theorem z_5158 : le (tf [T, F, E, F, E, T, E, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, E, T, F, E, F, T] [([E, F, T, F, E, T, E, E, E, T, F, E, F, T], [F, E, T, F, E, T, E, E, E, T, F, E, F, T]), ([T, F, E, F, E, E, T, E, E, T, F, E, F, T], [T, F, F, E, E, E, T, E, E, T, F, E, F, T]), ([T, F, E, F, E, T, E, E, E, E, F, T, F, T], [T, F, F, E, E, T, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2614 (And.intro z_5155 (And.intro z_5157 trivial)))

theorem z_5159 : le (tf [T, F, E, E, F, T, E, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, T, F, T, F, E] [([E, F, T, E, F, T, E, E, E, T, F, T, F, E], [E, F, T, F, E, T, E, E, E, T, F, T, F, E]), ([T, F, E, E, F, E, T, E, E, T, F, T, F, E], [T, F, E, F, E, E, T, E, E, T, F, T, F, E]), ([T, F, E, E, F, T, E, E, E, T, F, E, F, T], [T, F, E, F, E, T, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5146 (And.intro z_5156 (And.intro z_5158 trivial)))

theorem z_5160 : le (tf [T, F, E, F, T, E, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, E, E, F, T, F, T] [([E, F, T, F, T, E, E, E, E, E, F, T, F, T], [F, E, T, F, T, E, E, E, E, E, F, T, F, T]), ([T, F, E, F, E, T, E, E, E, E, F, T, F, T], [T, F, F, E, E, T, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5131 (And.intro z_5157 trivial))

theorem z_5161 : le (tf [T, F, E, E, T, F, E, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, T, F, E, F, T] [([E, F, T, E, T, F, E, E, E, T, F, E, F, T], [F, E, T, E, T, F, E, E, E, T, F, E, F, T]), ([T, F, E, E, E, F, T, E, E, T, F, E, F, T], [T, F, E, E, F, E, T, E, E, T, F, E, F, T]), ([T, F, E, E, T, F, E, E, E, E, F, T, F, T], [T, F, E, F, T, E, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5132 (And.intro z_5086 (And.intro z_5160 trivial)))

theorem z_5162 : le (tf [T, F, E, E, T, E, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, T, F, T, F, E] [([E, F, T, E, T, E, F, E, E, T, F, T, F, E], [E, F, T, E, T, F, E, E, E, T, F, T, F, E]), ([T, F, E, E, E, T, F, E, E, T, F, T, F, E], [T, F, E, E, F, T, E, E, E, T, F, T, F, E]), ([T, F, E, E, T, E, F, E, E, T, F, E, F, T], [T, F, E, E, T, F, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5133 (And.intro z_5159 (And.intro z_5161 trivial)))

theorem z_5163 : le (tf [F, E, T, T, E, F, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, E, E, F, T, F, T] [([F, E, T, E, T, F, E, E, E, E, F, T, F, T], [F, E, T, F, T, E, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5131 trivial)

theorem z_5164 : le (tf [F, E, T, T, E, E, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, T, F, E, F, T] [([F, E, T, E, T, E, F, E, E, T, F, E, F, T], [F, E, T, E, T, F, E, E, E, T, F, E, F, T]), ([F, E, T, T, E, E, F, E, E, E, F, T, F, T], [F, E, T, T, E, F, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5132 (And.intro z_5163 trivial))

theorem z_5165 : le (tf [T, F, E, T, E, F, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, E, F, T, F, T] [([E, F, T, T, E, F, E, E, E, E, F, T, F, T], [F, E, T, T, E, F, E, E, E, E, F, T, F, T]), ([T, F, E, E, T, F, E, E, E, E, F, T, F, T], [T, F, E, F, T, E, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5163 (And.intro z_5160 trivial))

theorem z_5166 : le (tf [T, F, E, T, E, E, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, T, F, E, F, T] [([E, F, T, T, E, E, F, E, E, T, F, E, F, T], [F, E, T, T, E, E, F, E, E, T, F, E, F, T]), ([T, F, E, E, T, E, F, E, E, T, F, E, F, T], [T, F, E, E, T, F, E, E, E, T, F, E, F, T]), ([T, F, E, T, E, E, F, E, E, E, F, T, F, T], [T, F, E, T, E, F, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5164 (And.intro z_5161 (And.intro z_5165 trivial)))

theorem z_5167 : le (tf [T, E, F, T, E, E, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, T, F, T, F, E] [([E, T, F, T, E, E, F, E, E, T, F, T, F, E], [E, T, F, T, E, E, F, E, F, T, E, T, F, E]), ([T, E, F, E, T, E, F, E, E, T, F, T, F, E], [T, F, E, E, T, E, F, E, E, T, F, T, F, E]), ([T, E, F, T, E, E, F, E, E, T, F, E, F, T], [T, F, E, T, E, E, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_5162 (And.intro z_5166 trivial)))

theorem z_5168 : le (tf [F, E, T, E, T, E, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, F, E, T, E, F, E, F, T] [([F, E, E, T, T, E, F, E, T, E, F, E, F, T], [F, E, E, T, T, F, E, E, T, E, F, E, F, T]), ([F, E, T, E, E, T, F, E, T, E, F, E, F, T], [F, E, T, E, F, T, E, E, T, E, F, E, F, T]), ([F, E, T, E, T, E, F, E, E, T, F, E, F, T], [F, E, T, E, T, F, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2660 (And.intro z_2628 (And.intro z_5132 trivial)))

theorem z_5169 : le (tf [T, F, F, E, E, E, E, T, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, T, E, F, E, F, T] [([T, F, F, E, E, E, E, T, E, T, F, E, F, T], [T, F, F, E, E, E, E, T, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5150 trivial)

theorem z_5170 : le (tf [T, F, E, F, E, E, T, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, T, E, F, E, F, T] [([E, F, T, F, E, E, T, E, T, E, F, E, F, T], [F, E, T, F, E, E, T, E, T, E, F, E, F, T]), ([T, F, E, F, E, E, E, T, T, E, F, E, F, T], [T, F, F, E, E, E, E, T, T, E, F, E, F, T]), ([T, F, E, F, E, E, T, E, E, T, F, E, F, T], [T, F, F, E, E, E, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2579 (And.intro z_5169 (And.intro z_5155 trivial)))

theorem z_5171 : le (tf [T, F, E, E, F, T, E, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, T, E, F, E, F, T] [([E, F, T, E, F, T, E, E, T, E, F, E, F, T], [F, E, T, E, F, T, E, E, T, E, F, E, F, T]), ([T, F, E, E, F, E, T, E, T, E, F, E, F, T], [T, F, E, F, E, E, T, E, T, E, F, E, F, T]), ([T, F, E, E, F, T, E, E, E, T, F, E, F, T], [T, F, E, F, E, T, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2628 (And.intro z_5170 (And.intro z_5158 trivial)))

theorem z_5172 : le (tf [T, F, E, E, T, E, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, E, F, E, F, T] [([E, F, T, E, T, E, F, E, T, E, F, E, F, T], [F, E, T, E, T, E, F, E, T, E, F, E, F, T]), ([T, F, E, E, E, T, F, E, T, E, F, E, F, T], [T, F, E, E, F, T, E, E, T, E, F, E, F, T]), ([T, F, E, E, T, E, F, E, E, T, F, E, F, T], [T, F, E, E, T, F, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5168 (And.intro z_5171 (And.intro z_5161 trivial)))

theorem z_5173 : le (tf [T, E, F, T, E, E, F, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, E, F, E, F, T] [([E, T, F, T, E, E, F, E, T, E, F, E, F, T], [E, T, F, T, E, F, E, E, T, E, F, E, F, T]), ([T, E, F, E, T, E, F, E, T, E, F, E, F, T], [T, F, E, E, T, E, F, E, T, E, F, E, F, T]), ([T, E, F, T, E, E, F, E, E, T, F, E, F, T], [T, F, E, T, E, E, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2674 (And.intro z_5172 (And.intro z_5166 trivial)))

theorem z_5174 : le (tf [T, E, E, T, F, E, F, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, E, F, T, F, E] [([E, T, E, T, F, E, F, E, T, E, F, T, F, E], [E, T, F, T, E, E, F, E, T, E, F, T, F, E]), ([T, E, E, E, F, T, F, E, T, E, F, T, F, E], [T, E, E, F, E, T, F, E, T, E, F, T, F, E]), ([T, E, E, T, F, E, F, E, E, T, F, T, F, E], [T, E, F, T, E, E, F, E, E, T, F, T, F, E]), ([T, E, E, T, F, E, F, E, T, E, F, E, F, T], [T, E, F, T, E, E, F, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2675 (And.intro z_5130 (And.intro z_5167 (And.intro z_5173 trivial))))

theorem z_5175 : le (tf [T, E, E, T, F, E, E, F, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, F, T, T, F, E, F, E] [([E, T, E, T, F, E, E, F, T, T, F, E, F, E], [E, T, F, T, E, E, E, F, T, T, F, E, F, E]), ([T, E, E, E, F, T, E, F, T, T, F, E, F, E], [T, E, E, F, E, T, E, F, T, T, F, E, F, E]), ([T, E, E, T, F, E, E, F, T, E, F, T, F, E], [T, E, E, T, F, E, F, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2676 (And.intro z_5118 (And.intro z_5174 trivial)))

theorem z_5176 : le (tf [E, F, E, T, E, T, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, F, E, E, F, T] [([E, F, E, E, T, T, T, F, E, F, E, E, F, T], [F, E, E, E, T, T, T, F, E, F, E, E, F, T]), ([E, F, E, T, E, T, E, F, T, F, E, E, F, T], [F, E, E, T, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_231 (And.intro z_3356 trivial))

theorem z_5177 : le (tf [E, T, F, E, E, T, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, F, E, E, F, T] [([E, E, F, T, E, T, T, F, E, F, E, E, F, T], [E, F, E, T, E, T, T, F, E, F, E, E, F, T]), ([E, T, F, E, E, T, E, F, T, F, E, E, F, T], [F, T, E, E, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5176 (And.intro z_3403 trivial))

theorem z_5178 : le (tf [E, T, E, F, E, T, T, F, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, F, E, T, F, E] [([E, E, T, F, E, T, T, F, E, F, E, T, F, E], [E, E, T, F, E, T, T, F, F, E, E, T, F, E]), ([E, T, E, F, E, T, E, F, T, F, E, T, F, E], [E, T, F, E, E, T, E, F, T, F, E, T, F, E]), ([E, T, E, F, E, T, T, F, E, F, E, E, F, T], [E, T, F, E, E, T, T, F, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3736 (And.intro z_3404 (And.intro z_5177 trivial)))

theorem z_5179 : le (tf [T, F, E, F, E, E, E, E, E, F, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, E, F, T, T, F, T] [([E, F, T, F, E, E, E, E, E, F, T, T, F, T], [F, E, T, F, E, E, E, E, E, F, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3612 trivial)

theorem z_5180 : le (tf [T, F, E, E, F, E, E, E, T, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, E, T, F, T] [([E, F, T, E, F, E, E, E, T, F, E, T, F, T], [F, E, T, E, F, E, E, E, T, F, E, T, F, T]), ([T, F, E, E, F, E, E, E, E, F, T, T, F, T], [T, F, E, F, E, E, E, E, E, F, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3613 (And.intro z_5179 trivial))

theorem z_5181 : le (tf [T, F, E, E, E, F, E, E, T, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, F, T, E, F, T] [([E, F, T, E, E, F, E, E, T, F, T, E, F, T], [F, E, T, E, E, F, E, E, T, F, T, E, F, T]), ([T, F, E, E, E, F, E, E, T, F, E, T, F, T], [T, F, E, E, F, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3614 (And.intro z_5180 trivial))

theorem z_5182 : le (tf [T, F, E, E, E, E, F, E, T, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, F, T, T, F, E] [([E, F, T, E, E, E, F, E, T, F, T, T, F, E], [F, E, T, E, E, E, F, E, T, F, T, T, F, E]), ([T, F, E, E, E, E, F, E, T, F, T, E, F, T], [T, F, E, E, E, F, E, E, T, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3615 (And.intro z_5181 trivial))

theorem z_5183 : le (tf [T, F, E, F, E, E, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, F, E, T, F, T] [([E, F, T, F, E, E, E, T, E, F, E, T, F, T], [F, E, T, F, E, E, E, T, E, F, E, T, F, T]), ([T, F, E, F, E, E, E, E, T, F, E, T, F, T], [T, F, F, E, E, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2640 (And.intro z_5080 trivial))

theorem z_5184 : le (tf [T, F, E, E, F, E, T, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, E, T, F, T] [([E, F, T, E, F, E, T, E, E, F, E, T, F, T], [F, E, T, E, F, E, T, E, E, F, E, T, F, T]), ([T, F, E, E, F, E, E, T, E, F, E, T, F, T], [T, F, E, F, E, E, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3616 (And.intro z_5183 trivial))

theorem z_5185 : le (tf [T, F, E, E, E, F, T, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, F, T, E, F, T] [([E, F, T, E, E, F, T, E, E, F, T, E, F, T], [F, E, T, E, E, F, T, E, E, F, T, E, F, T]), ([T, F, E, E, E, F, E, T, E, F, T, E, F, T], [T, F, E, E, E, F, E, T, E, F, T, F, E, T]), ([T, F, E, E, E, F, T, E, E, F, E, T, F, T], [T, F, E, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3617 (And.intro z_4951 (And.intro z_5184 trivial)))

theorem z_5186 : le (tf [T, F, E, E, E, E, T, F, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, E, F, T, T, F, E] [([E, F, T, E, E, E, T, F, E, F, T, T, F, E], [F, E, T, E, E, E, T, F, E, F, T, T, F, E]), ([T, F, E, E, E, E, E, F, T, F, T, T, F, E], [T, F, E, E, E, E, F, E, T, F, T, T, F, E]), ([T, F, E, E, E, E, T, F, E, F, T, E, F, T], [T, F, E, E, E, F, T, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3618 (And.intro z_5182 (And.intro z_5185 trivial)))

theorem z_5187 : le (tf [T, F, E, E, E, E, T, F, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, F, E, E, F, T] [([E, F, T, E, E, E, T, F, T, F, E, E, F, T], [F, E, T, E, E, E, T, F, T, F, E, E, F, T]), ([T, F, E, E, E, E, T, F, E, F, T, E, F, T], [T, F, E, E, E, F, T, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3619 (And.intro z_5185 trivial))

theorem z_5188 : le (tf [T, E, F, E, E, E, T, F, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, F, E, T, F, E] [([E, T, F, E, E, E, T, F, T, F, E, T, F, E], [E, T, F, E, E, F, T, E, T, F, E, T, F, E]), ([T, E, F, E, E, E, T, F, E, F, T, T, F, E], [T, F, E, E, E, E, T, F, E, F, T, T, F, E]), ([T, E, F, E, E, E, T, F, T, F, E, E, F, T], [T, F, E, E, E, E, T, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2707 (And.intro z_5186 (And.intro z_5187 trivial)))

theorem z_5189 : le (tf [F, E, T, E, E, F, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, F, E, T, F, T] [([F, E, E, T, E, F, E, T, E, F, E, T, F, T], [F, E, E, T, F, E, E, T, E, F, E, T, F, T]), ([F, E, T, E, E, F, E, E, T, F, E, T, F, T], [F, E, T, E, F, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3351 (And.intro z_3613 trivial))

theorem z_5190 : le (tf [F, E, T, E, E, T, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, F, E, T, F, T] [([F, E, E, T, E, T, F, E, E, F, E, T, F, T], [F, E, E, T, F, T, E, E, E, F, E, T, F, T]), ([F, E, T, E, E, E, F, T, E, F, E, T, F, T], [F, E, T, E, E, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3353 (And.intro z_5189 trivial))

theorem z_5191 : le (tf [F, E, T, E, E, T, E, F, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, E, F, T, E, F, T] [([F, E, E, T, E, T, E, F, E, F, T, E, F, T], [F, E, E, T, E, T, F, E, E, F, T, E, F, T]), ([F, E, T, E, E, E, T, F, E, F, T, E, F, T], [F, E, T, E, E, F, T, E, E, F, T, E, F, T]), ([F, E, T, E, E, T, E, F, E, F, E, T, F, T], [F, E, T, E, E, T, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3354 (And.intro z_3617 (And.intro z_5190 trivial)))

theorem z_5192 : le (tf [T, F, E, E, E, F, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, F, E, T, F, T] [([E, F, T, E, E, F, E, T, E, F, E, T, F, T], [F, E, T, E, E, F, E, T, E, F, E, T, F, T]), ([T, F, E, E, E, F, E, E, T, F, E, T, F, T], [T, F, E, E, F, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5189 (And.intro z_5180 trivial))

theorem z_5193 : le (tf [T, F, E, E, E, T, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, F, E, T, F, T] [([E, F, T, E, E, T, F, E, E, F, E, T, F, T], [F, E, T, E, E, T, F, E, E, F, E, T, F, T]), ([T, F, E, E, E, E, F, T, E, F, E, T, F, T], [T, F, E, E, E, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5190 (And.intro z_5192 trivial))

theorem z_5194 : le (tf [T, F, E, E, E, T, E, F, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, F, T, E, F, T] [([E, F, T, E, E, T, E, F, E, F, T, E, F, T], [F, E, T, E, E, T, E, F, E, F, T, E, F, T]), ([T, F, E, E, E, E, T, F, E, F, T, E, F, T], [T, F, E, E, E, F, T, E, E, F, T, E, F, T]), ([T, F, E, E, E, T, E, F, E, F, E, T, F, T], [T, F, E, E, E, T, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5191 (And.intro z_5185 (And.intro z_5193 trivial)))

theorem z_5195 : le (tf [T, E, F, E, E, T, E, F, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, E, F, T, T, F, E] [([E, T, F, E, E, T, E, F, E, F, T, T, F, E], [F, T, E, E, E, T, E, F, E, F, T, T, F, E]), ([T, E, F, E, E, E, T, F, E, F, T, T, F, E], [T, F, E, E, E, E, T, F, E, F, T, T, F, E]), ([T, E, F, E, E, T, E, F, E, F, T, E, F, T], [T, F, E, E, E, T, E, F, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3402 (And.intro z_5186 (And.intro z_5194 trivial)))

theorem z_5196 : le (tf [T, E, F, E, E, T, E, F, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, E, E, F, T] [([E, T, F, E, E, T, E, F, T, F, E, E, F, T], [F, T, E, E, E, T, E, F, T, F, E, E, F, T]), ([T, E, F, E, E, E, T, F, T, F, E, E, F, T], [T, F, E, E, E, E, T, F, T, F, E, E, F, T]), ([T, E, F, E, E, T, E, F, E, F, T, E, F, T], [T, F, E, E, E, T, E, F, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3403 (And.intro z_5187 (And.intro z_5194 trivial)))

theorem z_5197 : le (tf [T, E, E, F, E, T, E, F, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, F, E, T, F, E] [([E, T, E, F, E, T, E, F, T, F, E, T, F, E], [E, T, F, E, E, T, E, F, T, F, E, T, F, E]), ([T, E, E, F, E, E, T, F, T, F, E, T, F, E], [T, E, F, E, E, E, T, F, T, F, E, T, F, E]), ([T, E, E, F, E, T, E, F, E, F, T, T, F, E], [T, E, F, E, E, T, E, F, E, F, T, T, F, E]), ([T, E, E, F, E, T, E, F, T, F, E, E, F, T], [T, E, F, E, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3404 (And.intro z_5188 (And.intro z_5195 (And.intro z_5196 trivial))))

theorem z_5198 : le (tf [T, E, E, F, E, T, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, E, E, F, T] [([E, T, E, F, E, T, T, F, E, F, E, E, F, T], [E, T, F, E, E, T, T, F, E, F, E, E, F, T]), ([T, E, E, F, E, T, E, F, T, F, E, E, F, T], [T, E, F, E, E, T, E, F, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5177 (And.intro z_5196 trivial))

theorem z_5199 : le (tf [T, E, E, E, F, T, T, F, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, F, E, T, F, E] [([E, T, E, E, F, T, T, F, E, F, E, T, F, E], [E, T, E, F, E, T, T, F, E, F, E, T, F, E]), ([T, E, E, E, F, T, E, F, T, F, E, T, F, E], [T, E, E, F, E, T, E, F, T, F, E, T, F, E]), ([T, E, E, E, F, T, T, F, E, F, E, E, F, T], [T, E, E, F, E, T, T, F, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5178 (And.intro z_5197 (And.intro z_5198 trivial)))

theorem z_5200 : le (tf [F, E, T, E, E, E, F, T, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, E, F, T, E, F, T] [([F, E, E, T, E, E, F, T, E, F, T, E, F, T], [F, E, E, T, E, F, E, T, E, F, T, E, F, T]), ([F, E, T, E, E, E, F, E, T, F, T, E, F, T], [F, E, T, E, E, F, E, E, T, F, T, E, F, T]), ([F, E, T, E, E, E, F, T, E, F, E, T, F, T], [F, E, T, E, E, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3352 (And.intro z_3614 (And.intro z_5189 trivial)))

theorem z_5201 : le (tf [T, F, E, E, E, E, F, T, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, E, F, T, E, F, T] [([E, F, T, E, E, E, F, T, E, F, T, E, F, T], [F, E, T, E, E, E, F, T, E, F, T, E, F, T]), ([T, F, E, E, E, E, F, E, T, F, T, E, F, T], [T, F, E, E, E, F, E, E, T, F, T, E, F, T]), ([T, F, E, E, E, E, F, T, E, F, E, T, F, T], [T, F, E, E, E, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5200 (And.intro z_5181 (And.intro z_5192 trivial)))

theorem z_5202 : le (tf [T, E, F, E, E, E, F, T, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, E, F, T, T, F, E] [([E, T, F, E, E, E, F, T, E, F, T, T, F, E], [F, T, E, E, E, E, F, T, E, F, T, T, F, E]), ([T, E, F, E, E, E, F, E, T, F, T, T, F, E], [T, F, E, E, E, E, F, E, T, F, T, T, F, E]), ([T, E, F, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, E, F, T, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3823 (And.intro z_5182 (And.intro z_5201 trivial)))

theorem z_5203 : le (tf [T, E, F, E, E, E, F, T, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, E, E, F, T] [([E, T, F, E, E, E, F, T, T, F, E, E, F, T], [F, T, E, E, E, E, F, T, T, F, E, E, F, T]), ([T, E, F, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, E, F, T, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3824 (And.intro z_5201 trivial))

theorem z_5204 : le (tf [T, E, E, F, E, E, F, T, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, F, T, T, F, E, T, F, E] [([E, T, E, F, E, E, F, T, T, F, E, T, F, E], [E, T, F, E, E, E, F, T, T, F, E, T, F, E]), ([T, E, E, F, E, E, F, T, E, F, T, T, F, E], [T, E, F, E, E, E, F, T, E, F, T, T, F, E]), ([T, E, E, F, E, E, F, T, T, F, E, E, F, T], [T, E, F, E, E, E, F, T, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3825 (And.intro z_5202 (And.intro z_5203 trivial)))

theorem z_5205 : le (tf [T, E, F, E, E, T, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, E, F, T, E, F, T] [([E, T, F, E, E, T, F, E, E, F, T, E, F, T], [F, T, E, E, E, T, F, E, E, F, T, E, F, T]), ([T, E, F, E, E, E, F, T, E, F, T, E, F, T], [T, F, E, E, E, E, F, T, E, F, T, E, F, T]), ([T, E, F, E, E, T, F, E, E, F, E, T, F, T], [T, F, E, E, E, T, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3401 (And.intro z_5201 (And.intro z_5193 trivial)))

theorem z_5206 : le (tf [T, E, E, F, E, T, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, E, F, T, T, F, E] [([E, T, E, F, E, T, F, E, E, F, T, T, F, E], [E, T, F, E, E, T, F, E, E, F, T, T, F, E]), ([T, E, E, F, E, E, F, T, E, F, T, T, F, E], [T, E, F, E, E, E, F, T, E, F, T, T, F, E]), ([T, E, E, F, E, T, F, E, E, F, T, E, F, T], [T, E, F, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3830 (And.intro z_5202 (And.intro z_5205 trivial)))

theorem z_5207 : le (tf [T, E, E, F, E, T, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, E, E, F, T] [([E, T, E, F, E, T, F, E, T, F, E, E, F, T], [E, T, F, E, E, T, F, E, T, F, E, E, F, T]), ([T, E, E, F, E, E, F, T, T, F, E, E, F, T], [T, E, F, E, E, E, F, T, T, F, E, E, F, T]), ([T, E, E, F, E, T, F, E, E, F, T, E, F, T], [T, E, F, E, E, T, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3831 (And.intro z_5203 (And.intro z_5205 trivial)))

theorem z_5208 : le (tf [F, E, T, E, T, F, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, F, E, T, F, T] [([F, E, E, T, T, F, E, E, E, F, E, T, F, T], [F, E, E, T, T, F, E, E, F, E, E, T, F, T]), ([F, E, T, E, E, F, T, E, E, F, E, T, F, T], [F, E, T, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2690 (And.intro z_3616 trivial))

theorem z_5209 : le (tf [F, E, T, E, T, E, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, F, E, E, F, T, E, F, T] [([F, E, E, T, T, E, F, E, E, F, T, E, F, T], [F, E, E, T, T, F, E, E, E, F, T, E, F, T]), ([F, E, T, E, E, T, F, E, E, F, T, E, F, T], [F, E, T, E, F, T, E, E, E, F, T, E, F, T]), ([F, E, T, E, T, E, F, E, E, F, E, T, F, T], [F, E, T, E, T, F, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2691 (And.intro z_2644 (And.intro z_5208 trivial)))

theorem z_5210 : le (tf [T, F, E, E, T, F, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, E, T, F, T] [([E, F, T, E, T, F, E, E, E, F, E, T, F, T], [F, E, T, E, T, F, E, E, E, F, E, T, F, T]), ([T, F, E, E, E, F, T, E, E, F, E, T, F, T], [T, F, E, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5208 (And.intro z_5184 trivial))

theorem z_5211 : le (tf [T, F, E, E, T, E, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, F, T, E, F, T] [([E, F, T, E, T, E, F, E, E, F, T, E, F, T], [F, E, T, E, T, E, F, E, E, F, T, E, F, T]), ([T, F, E, E, E, T, F, E, E, F, T, E, F, T], [T, F, E, E, E, T, F, E, E, F, T, F, E, T]), ([T, F, E, E, T, E, F, E, E, F, E, T, F, T], [T, F, E, E, T, F, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5209 (And.intro z_4953 (And.intro z_5210 trivial)))

theorem z_5212 : le (tf [F, E, T, T, E, E, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, F, E, T, F, T] [([F, E, T, E, T, E, F, E, E, F, E, T, F, T], [F, E, T, E, T, F, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5208 trivial)

theorem z_5213 : le (tf [T, F, E, T, E, E, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, E, T, F, T] [([E, F, T, T, E, E, F, E, E, F, E, T, F, T], [F, E, T, T, E, E, F, E, E, F, E, T, F, T]), ([T, F, E, E, T, E, F, E, E, F, E, T, F, T], [T, F, E, E, T, F, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5212 (And.intro z_5210 trivial))

theorem z_5214 : le (tf [T, E, F, T, E, E, F, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, F, T, E, F, T] [([E, T, F, T, E, E, F, E, E, F, T, E, F, T], [F, T, E, T, E, E, F, E, E, F, T, E, F, T]), ([T, E, F, E, T, E, F, E, E, F, T, E, F, T], [T, F, E, E, T, E, F, E, E, F, T, E, F, T]), ([T, E, F, T, E, E, F, E, E, F, E, T, F, T], [T, F, E, T, E, E, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2717 (And.intro z_5211 (And.intro z_5213 trivial)))

theorem z_5215 : le (tf [T, E, E, T, F, E, F, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, E, F, T, T, F, E] [([E, T, E, T, F, E, F, E, E, F, T, T, F, E], [E, T, F, T, E, E, F, E, E, F, T, T, F, E]), ([T, E, E, E, F, T, F, E, E, F, T, T, F, E], [T, E, E, F, E, T, F, E, E, F, T, T, F, E]), ([T, E, E, T, F, E, F, E, E, F, T, E, F, T], [T, E, F, T, E, E, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2718 (And.intro z_5206 (And.intro z_5214 trivial)))

theorem z_5216 : le (tf [T, E, E, T, F, E, F, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, E, E, F, T] [([E, T, E, T, F, E, F, E, T, F, E, E, F, T], [E, T, F, T, E, E, F, E, T, F, E, E, F, T]), ([T, E, E, E, F, T, F, E, T, F, E, E, F, T], [T, E, E, F, E, T, F, E, T, F, E, E, F, T]), ([T, E, E, T, F, E, F, E, E, F, T, E, F, T], [T, E, F, T, E, E, F, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2719 (And.intro z_5207 (And.intro z_5214 trivial)))

theorem z_5217 : le (tf [T, E, E, T, F, E, T, F, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, E, E, F, T] [([E, T, E, T, F, E, T, F, E, F, E, E, F, T], [E, T, F, T, E, E, T, F, E, F, E, E, F, T]), ([T, E, E, E, F, T, T, F, E, F, E, E, F, T], [T, E, E, F, E, T, T, F, E, F, E, E, F, T]), ([T, E, E, T, F, E, E, F, T, F, E, E, F, T], [T, E, E, T, F, E, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2720 (And.intro z_5198 (And.intro z_5216 trivial)))

theorem z_5218 : le (tf [E, T, F, E, E, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, F, T, E, E, F] [([E, E, F, T, E, T, F, E, T, F, T, E, E, F], [E, E, F, T, E, T, F, E, T, F, T, E, F, E]), ([E, T, F, E, E, E, F, T, T, F, T, E, E, F], [E, T, F, E, E, E, F, T, T, F, T, E, F, E]), ([E, T, F, E, E, T, F, E, T, F, E, T, E, F], [E, T, F, E, E, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2779 (And.intro z_2818 (And.intro z_1262 trivial)))

theorem z_5219 : le (tf [F, E, E, F, E, T, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, E, F, T, T, F] [([F, E, E, F, E, T, E, T, E, E, F, T, T, F], [F, E, E, F, E, T, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4198 trivial)

theorem z_5220 : le (tf [F, E, E, T, F, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, E, F, T, T, F] [([F, E, E, E, F, T, T, E, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, E, F, T, T, F]), ([F, E, E, T, F, E, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5219 (And.intro z_4199 trivial))

theorem z_5221 : le (tf [F, E, E, T, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, T, F, E, T, F] [([F, E, E, E, T, F, T, E, E, T, F, E, T, F], [F, E, E, F, T, E, T, E, E, T, F, E, T, F]), ([F, E, E, T, E, F, E, T, E, T, F, E, T, F], [F, E, E, T, E, F, E, T, F, T, E, E, T, F]), ([F, E, E, T, E, F, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4043 (And.intro z_4152 (And.intro z_5220 trivial)))

theorem z_5222 : le (tf [F, E, E, T, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, E, E, F, T, T, F] [([F, E, E, T, E, F, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5220 trivial)

theorem z_5223 : le (tf [E, F, E, T, T, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, E, T, F, E, T, F] [([E, F, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, E, F, T, E, E, T, F, E, T, F]), ([E, F, E, T, T, F, E, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5221 (And.intro z_5222 trivial))

theorem z_5224 : le (tf [F, E, E, E, F, T, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, F, T, E, E, T, F] [([F, E, E, E, F, E, T, T, F, T, E, E, T, F], [F, E, E, E, F, E, T, T, F, T, E, F, T, E]), ([F, E, E, E, F, T, E, T, F, E, T, E, T, F], [F, E, E, F, E, T, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3477 (And.intro z_4082 trivial))

theorem z_5225 : le (tf [F, E, E, E, F, T, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, E, T, F, E, T, F] [([F, E, E, E, F, T, E, T, E, T, F, E, T, F], [F, E, E, E, F, T, E, T, F, T, E, E, T, F]), ([F, E, E, E, F, T, T, E, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5224 (And.intro z_5219 trivial))

theorem z_5226 : le (tf [E, F, E, T, F, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, F, T, E, E, T, F] [([E, F, E, E, F, T, E, T, F, T, E, E, T, F], [F, E, E, E, F, T, E, T, F, T, E, E, T, F]), ([E, F, E, T, F, E, E, T, F, E, T, E, T, F], [E, F, E, T, F, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5224 (And.intro z_4093 trivial))

theorem z_5227 : le (tf [E, F, E, T, F, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, E, T, F, E, T, F] [([E, F, E, E, F, T, T, E, E, T, F, E, T, F], [F, E, E, E, F, T, T, E, E, T, F, E, T, F]), ([E, F, E, T, F, E, E, T, E, T, F, E, T, F], [E, F, E, T, F, E, E, T, F, T, E, E, T, F]), ([E, F, E, T, F, E, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5225 (And.intro z_5226 (And.intro z_5220 trivial)))

theorem z_5228 : le (tf [E, T, F, E, F, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, F, T, E, E, T, F] [([E, E, F, T, F, E, E, T, F, T, E, E, T, F], [E, F, E, T, F, E, E, T, F, T, E, E, T, F]), ([E, T, F, E, F, E, E, T, F, E, T, E, T, F], [E, T, F, E, F, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5226 (And.intro z_4232 trivial))

theorem z_5229 : le (tf [E, T, F, F, E, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, E, F, E, T, T, F] [([E, T, F, F, E, E, E, E, T, F, E, T, T, F], [E, T, F, F, E, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4235 trivial)

theorem z_5230 : le (tf [E, T, F, F, E, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, E, E, F, T, T, F] [([E, T, F, F, E, E, E, T, E, E, F, T, T, F], [E, T, F, F, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5229 trivial)

theorem z_5231 : le (tf [E, T, F, E, F, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, E, T, F, E, T, F] [([E, E, F, T, F, E, T, E, E, T, F, E, T, F], [E, F, E, T, F, E, T, E, E, T, F, E, T, F]), ([E, T, F, E, F, E, E, T, E, T, F, E, T, F], [E, T, F, E, F, E, E, T, F, T, E, E, T, F]), ([E, T, F, E, F, E, T, E, E, E, F, T, T, F], [E, T, F, F, E, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5227 (And.intro z_5228 (And.intro z_5230 trivial)))

theorem z_5232 : le (tf [F, E, E, T, E, F, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, F, E, T, T, F] [([F, E, E, E, T, F, T, E, E, F, E, T, T, F], [F, E, E, F, T, E, T, E, E, F, E, T, T, F]), ([F, E, E, T, E, F, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4042 (And.intro z_4199 trivial))

theorem z_5233 : le (tf [E, F, E, T, T, F, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, E, F, E, T, T, F] [([E, F, E, T, E, F, T, E, E, F, E, T, T, F], [F, E, E, T, E, F, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5232 trivial)

theorem z_5234 : le (tf [F, E, E, E, F, T, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, E, F, E, T, T, F] [([F, E, E, E, F, T, E, T, E, F, E, T, T, F], [F, E, E, F, E, T, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4198 trivial)

theorem z_5235 : le (tf [E, F, E, T, F, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, E, F, E, T, T, F] [([E, F, E, E, F, T, T, E, E, F, E, T, T, F], [F, E, E, E, F, T, T, E, E, F, E, T, T, F]), ([E, F, E, T, F, E, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5234 (And.intro z_4199 trivial))

theorem z_5236 : le (tf [E, T, F, E, F, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, E, F, E, T, T, F] [([E, E, F, T, F, E, T, E, E, F, E, T, T, F], [E, F, E, T, F, E, T, E, E, F, E, T, T, F]), ([E, T, F, E, F, E, E, T, E, F, E, T, T, F], [E, T, F, F, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5235 (And.intro z_5229 trivial))

theorem z_5237 : le (tf [E, T, F, E, T, F, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, F, E, T, T, F] [([E, E, F, T, T, F, E, E, E, F, E, T, T, F], [E, F, E, T, T, F, E, E, E, F, E, T, T, F]), ([E, T, F, E, E, F, T, E, E, F, E, T, T, F], [E, T, F, E, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5233 (And.intro z_5236 trivial))

theorem z_5238 : le (tf [E, T, F, E, T, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, T, F, E, T, F] [([E, E, F, T, T, F, E, E, E, T, F, E, T, F], [E, F, E, T, T, F, E, E, E, T, F, E, T, F]), ([E, T, F, E, E, F, T, E, E, T, F, E, T, F], [E, T, F, E, F, E, T, E, E, T, F, E, T, F]), ([E, T, F, E, T, F, E, E, E, E, F, T, T, F], [E, T, F, E, T, F, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5223 (And.intro z_5231 (And.intro z_5237 trivial)))

theorem z_5239 : le (tf [E, T, F, E, T, F, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, T, T, F, E, F] [([E, E, F, T, T, F, E, E, E, T, T, F, E, F], [E, E, F, T, T, F, E, E, E, T, T, F, F, E]), ([E, T, F, E, E, F, T, E, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, F, E]), ([E, T, F, E, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3153 (And.intro z_2848 (And.intro z_5238 trivial)))

theorem z_5240 : le (tf [F, E, E, F, E, T, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, E, F, E, T, F] [([F, E, E, F, E, T, E, T, T, E, F, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, E, T, F]), ([F, E, E, F, E, T, T, E, E, T, F, E, T, F], [F, E, E, F, E, T, T, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3960 (And.intro z_4040 trivial))

theorem z_5241 : le (tf [F, E, E, F, T, E, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, T, E, E, F, T, F] [([F, E, E, F, E, T, T, E, T, E, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, F, E, T, F]), ([F, E, E, F, T, E, E, T, T, E, E, F, T, F], [F, E, E, F, T, E, E, T, T, E, F, E, T, F]), ([F, E, E, F, T, E, T, E, E, T, E, F, T, F], [F, E, E, F, T, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5240 (And.intro z_3961 (And.intro z_4043 trivial)))

theorem z_5242 : le (tf [F, E, E, T, E, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, E, E, F, T, F] [([F, E, E, E, T, F, T, E, T, E, E, F, T, F], [F, E, E, F, T, E, T, E, T, E, E, F, T, F]), ([F, E, E, T, E, F, E, T, T, E, E, F, T, F], [F, E, E, T, E, F, E, T, T, E, F, E, T, F]), ([F, E, E, T, E, F, T, E, E, T, E, F, T, F], [F, E, E, T, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5241 (And.intro z_4171 (And.intro z_5221 trivial)))

theorem z_5243 : le (tf [E, F, E, T, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, E, E, F, T, F] [([E, F, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, E, F, T, E, T, E, E, F, T, F]), ([E, F, E, T, T, F, E, E, E, T, E, F, T, F], [E, F, E, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5242 (And.intro z_5223 trivial))

theorem z_5244 : le (tf [F, E, E, F, E, E, T, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, F, T, E, E, T, F] [([F, E, E, F, E, E, T, T, F, E, T, E, T, F], [F, E, E, F, E, E, T, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3476 trivial)

theorem z_5245 : le (tf [F, E, E, F, E, E, T, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, T, E, F, E, T, F] [([F, E, E, F, E, E, T, T, E, T, F, E, T, F], [F, E, E, F, E, E, T, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5244 trivial)

theorem z_5246 : le (tf [F, E, E, E, F, T, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, T, E, F, E, T, F] [([F, E, E, E, F, E, T, T, T, E, F, E, T, F], [F, E, E, F, E, E, T, T, T, E, F, E, T, F]), ([F, E, E, E, F, T, E, T, E, T, F, E, T, F], [F, E, E, E, F, T, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5245 (And.intro z_5224 trivial))

theorem z_5247 : le (tf [F, E, E, E, F, T, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, E, E, F, T, F] [([F, E, E, E, F, T, E, T, T, E, E, F, T, F], [F, E, E, E, F, T, E, T, T, E, F, E, T, F]), ([F, E, E, E, F, T, T, E, E, T, E, F, T, F], [F, E, E, E, F, T, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5246 (And.intro z_5225 trivial))

theorem z_5248 : le (tf [E, F, E, T, F, E, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, T, E, F, E, T, F] [([E, F, E, E, F, T, E, T, T, E, F, E, T, F], [F, E, E, E, F, T, E, T, T, E, F, E, T, F]), ([E, F, E, T, F, E, E, T, E, T, F, E, T, F], [E, F, E, T, F, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5246 (And.intro z_5226 trivial))

theorem z_5249 : le (tf [E, F, E, T, F, E, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, E, E, F, T, F] [([E, F, E, E, F, T, T, E, T, E, E, F, T, F], [F, E, E, E, F, T, T, E, T, E, E, F, T, F]), ([E, F, E, T, F, E, E, T, T, E, E, F, T, F], [E, F, E, T, F, E, E, T, T, E, F, E, T, F]), ([E, F, E, T, F, E, T, E, E, T, E, F, T, F], [E, F, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5247 (And.intro z_5248 (And.intro z_5227 trivial)))

theorem z_5250 : le (tf [E, T, F, E, F, E, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, T, E, F, E, T, F] [([E, E, F, T, F, E, E, T, T, E, F, E, T, F], [E, F, E, T, F, E, E, T, T, E, F, E, T, F]), ([E, T, F, E, F, E, E, T, E, T, F, E, T, F], [E, T, F, E, F, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5248 (And.intro z_5228 trivial))

theorem z_5251 : le (tf [E, T, F, E, F, E, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, E, E, F, T, F] [([E, E, F, T, F, E, T, E, T, E, E, F, T, F], [E, F, E, T, F, E, T, E, T, E, E, F, T, F]), ([E, T, F, E, F, E, E, T, T, E, E, F, T, F], [E, T, F, E, F, E, E, T, T, E, F, E, T, F]), ([E, T, F, E, F, E, T, E, E, T, E, F, T, F], [E, T, F, E, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5249 (And.intro z_5250 (And.intro z_5231 trivial)))

theorem z_5252 : le (tf [E, T, F, E, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, E, E, F, T, F] [([E, E, F, T, T, F, E, E, T, E, E, F, T, F], [E, F, E, T, T, F, E, E, T, E, E, F, T, F]), ([E, T, F, E, E, F, T, E, T, E, E, F, T, F], [E, T, F, E, F, E, T, E, T, E, E, F, T, F]), ([E, T, F, E, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5243 (And.intro z_5251 (And.intro z_5238 trivial)))

theorem z_5253 : le (tf [E, T, F, E, T, E, F, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, T, E, T, F, E, F] [([E, E, F, T, T, E, F, E, T, E, T, F, E, F], [E, E, F, T, T, E, F, E, T, E, T, F, F, E]), ([E, T, F, E, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F]), ([E, T, F, E, T, E, F, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F]), ([E, T, F, E, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3154 (And.intro z_5218 (And.intro z_5239 (And.intro z_5252 trivial))))

theorem z_5254 : le (tf [E, T, T, F, F, E, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, F, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5255 : le (tf [E, T, T, F, F, E, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, F, T, E, T, F] [([E, T, T, F, F, E, E, E, E, F, E, T, T, F], [E, T, T, F, F, E, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5254 trivial)

theorem z_5256 : le (tf [E, T, T, F, F, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, T, E, F, T, F] [([E, T, T, F, F, E, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5255 trivial)

theorem z_5257 : le (tf [E, T, T, F, E, F, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, T, T, F, E, F] [([E, T, E, F, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F]), ([E, T, T, F, E, F, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5239 (And.intro z_5256 trivial))

theorem z_5258 : le (tf [E, T, T, F, E, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, T, E, E, F, T, F] [([E, T, E, F, T, F, E, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F]), ([E, T, T, F, E, F, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5252 (And.intro z_5256 trivial))

theorem z_5259 : le (tf [E, T, T, F, E, E, F, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, E, T, E, T, F, E, F] [([E, T, E, F, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([E, T, T, F, E, E, F, E, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, E, T, T, F, E, F]), ([E, T, T, F, E, E, F, E, T, E, E, F, T, F], [E, T, T, F, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5253 (And.intro z_5257 (And.intro z_5258 trivial)))

theorem z_5260 : le (tf [F, E, T, E, E, F, E, E, T, T, T, F, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, T, T, F, F, E] [([F, E, E, T, E, F, E, E, T, T, T, F, F, E], [F, E, E, T, F, E, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2843 trivial)

theorem z_5261 : le (tf [T, F, E, E, E, F, E, E, T, T, T, F, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, T, T, F, F, E] [([E, F, T, E, E, F, E, E, T, T, T, F, F, E], [F, E, T, E, E, F, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5260 trivial)

theorem z_5262 : le (tf [T, E, F, E, E, F, E, T, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, E, T, T, F, F, E] [([E, T, F, E, E, F, E, T, E, T, T, F, F, E], [E, T, F, E, F, E, E, T, E, T, T, F, F, E]), ([T, E, F, E, E, F, E, E, T, T, T, F, F, E], [T, F, E, E, E, F, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2847 (And.intro z_5261 trivial))

theorem z_5263 : le (tf [T, E, F, E, E, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, F, T, E, E, T, F] [([E, T, F, E, E, F, E, T, F, T, E, E, T, F], [E, T, F, E, F, E, E, T, F, T, E, E, T, F]), ([T, E, F, E, E, F, E, T, F, E, T, E, T, F], [T, F, E, E, E, F, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5228 (And.intro z_4165 trivial))

theorem z_5264 : le (tf [F, E, F, E, E, T, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, T, F, E, T, T, F] [([F, E, F, E, E, E, T, E, T, F, E, T, T, F], [F, E, F, E, E, E, T, F, T, E, E, T, T, F]), ([F, E, F, E, E, T, E, E, E, F, T, T, T, F], [F, E, F, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4196 (And.intro z_4204 trivial))

theorem z_5265 : le (tf [F, E, F, E, T, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, E, T, E, F, T, T, F] [([F, E, F, E, E, T, E, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, E, T, F, E, T, T, F]), ([F, E, F, E, T, E, E, E, E, T, F, T, T, F], [F, E, F, E, T, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5264 (And.intro z_3992 trivial))

theorem z_5266 : le (tf [F, E, T, F, E, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, T, E, F, T, T, F] [([F, E, E, F, T, E, E, E, T, E, F, T, T, F], [F, E, F, E, T, E, E, E, T, E, F, T, T, F]), ([F, E, T, F, E, E, E, E, E, T, F, T, T, F], [F, E, T, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5265 (And.intro z_4009 trivial))

theorem z_5267 : le (tf [F, E, T, E, F, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, E, E, F, T, T, F] [([F, E, E, T, F, E, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F]), ([F, E, T, E, F, E, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4199 (And.intro z_5266 trivial))

theorem z_5268 : le (tf [F, E, T, E, E, F, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, E, F, T, T, F] [([F, E, E, T, E, F, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, E, F, T, T, F]), ([F, E, T, E, E, F, E, T, E, E, F, T, T, F], [F, E, T, E, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5220 (And.intro z_5267 trivial))

theorem z_5269 : le (tf [T, F, E, F, E, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, E, F, T, T, F] [([E, F, T, F, E, E, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, E, T, E, F, T, T, F]), ([T, F, E, F, E, E, E, E, E, T, F, T, T, F], [T, F, E, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5266 (And.intro z_4162 trivial))

theorem z_5270 : le (tf [T, F, E, E, F, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, E, F, T, T, F] [([E, F, T, E, F, E, E, T, E, E, F, T, T, F], [F, E, T, E, F, E, E, T, E, E, F, T, T, F]), ([T, F, E, E, F, E, E, E, T, E, F, T, T, F], [T, F, E, F, E, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5267 (And.intro z_5269 trivial))

theorem z_5271 : le (tf [T, F, E, E, E, F, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, E, F, T, T, F] [([E, F, T, E, E, F, T, E, E, E, F, T, T, F], [F, E, T, E, E, F, T, E, E, E, F, T, T, F]), ([T, F, E, E, E, F, E, T, E, E, F, T, T, F], [T, F, E, E, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5268 (And.intro z_5270 trivial))

theorem z_5272 : le (tf [T, E, F, E, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, E, T, F, E, T, F] [([E, T, F, E, E, F, T, E, E, T, F, E, T, F], [E, T, F, E, F, E, T, E, E, T, F, E, T, F]), ([T, E, F, E, E, F, E, T, E, T, F, E, T, F], [T, E, F, E, E, F, E, T, F, T, E, E, T, F]), ([T, E, F, E, E, F, T, E, E, E, F, T, T, F], [T, F, E, E, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5231 (And.intro z_5263 (And.intro z_5271 trivial)))

theorem z_5273 : le (tf [T, E, F, E, E, F, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, E, T, T, F, E, F] [([E, T, F, E, E, F, T, E, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, F, E]), ([T, E, F, E, E, F, E, T, E, T, T, F, E, F], [T, E, F, E, E, F, E, T, E, T, T, F, F, E]), ([T, E, F, E, E, F, T, E, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2848 (And.intro z_5262 (And.intro z_5272 trivial)))

theorem z_5274 : le (tf [E, F, E, T, T, F, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, F, E, T, E, T, F] [([E, F, E, T, E, F, T, E, F, E, T, E, T, F], [E, F, E, T, F, E, T, E, F, E, T, E, T, F]), ([E, F, E, T, T, F, E, E, F, E, E, T, T, F], [E, F, E, T, T, F, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4105 (And.intro z_4112 trivial))

theorem z_5275 : le (tf [E, F, T, E, F, E, T, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, E, F, T, E, T, F] [([E, F, E, T, F, E, T, E, E, F, T, E, T, F], [E, F, E, T, F, E, T, E, F, E, T, E, T, F]), ([E, F, T, E, F, E, E, T, E, F, T, E, T, F], [E, F, T, F, E, E, E, T, E, F, T, E, T, F]), ([E, F, T, E, F, E, T, E, E, F, E, T, T, F], [E, F, T, F, E, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4105 (And.intro z_4011 (And.intro z_4044 trivial)))

theorem z_5276 : le (tf [E, F, T, E, T, F, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, E, F, T, E, T, F] [([E, F, E, T, T, F, E, E, E, F, T, E, T, F], [E, F, E, T, T, F, E, E, F, E, T, E, T, F]), ([E, F, T, E, E, F, T, E, E, F, T, E, T, F], [E, F, T, E, F, E, T, E, E, F, T, E, T, F]), ([E, F, T, E, T, F, E, E, E, F, E, T, T, F], [E, F, T, E, T, F, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5274 (And.intro z_5275 (And.intro z_4114 trivial)))

theorem z_5277 : le (tf [T, F, E, E, F, E, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, E, T, F, T, F] [([E, F, T, E, F, E, T, E, E, E, T, F, T, F], [E, F, T, E, F, E, T, E, E, F, T, E, T, F]), ([T, F, E, E, F, E, E, T, E, E, T, F, T, F], [T, F, E, E, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5275 (And.intro z_4016 trivial))

theorem z_5278 : le (tf [T, F, E, E, T, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, E, T, F, T, F] [([E, F, T, E, T, F, E, E, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F]), ([T, F, E, E, E, F, T, E, E, E, T, F, T, F], [T, F, E, E, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5276 (And.intro z_5277 trivial))

theorem z_5279 : le (tf [T, E, F, E, T, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, T, E, F, T, F] [([E, T, F, E, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F]), ([T, E, F, E, E, F, T, E, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, F, E, T, F]), ([T, E, F, E, T, F, E, E, E, E, T, F, T, F], [T, F, E, E, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5238 (And.intro z_5272 (And.intro z_5278 trivial)))

theorem z_5280 : le (tf [T, E, E, F, T, F, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, E, T, T, F, E, F] [([E, T, E, F, T, F, E, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F]), ([T, E, E, F, E, F, T, E, E, T, T, F, E, F], [T, E, F, E, E, F, T, E, E, T, T, F, E, F]), ([T, E, E, F, T, F, E, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5239 (And.intro z_5273 (And.intro z_5279 trivial)))

theorem z_5281 : le (tf [T, F, E, E, E, E, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, E, F, E, T, F] [([E, F, T, E, E, E, F, T, T, E, F, E, T, F], [F, E, T, E, E, E, F, T, T, E, F, E, T, F]), ([T, F, E, E, E, E, F, T, E, T, F, E, T, F], [T, F, E, E, E, E, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4179 (And.intro z_4166 trivial))

theorem z_5282 : le (tf [T, F, E, E, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, E, E, F, T, F] [([E, F, T, E, E, T, F, E, T, E, E, F, T, F], [E, F, T, E, E, T, F, E, T, E, F, E, T, F]), ([T, F, E, E, E, E, F, T, T, E, E, F, T, F], [T, F, E, E, E, E, F, T, T, E, F, E, T, F]), ([T, F, E, E, E, T, F, E, E, T, E, F, T, F], [T, F, E, E, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4180 (And.intro z_5281 (And.intro z_4168 trivial)))

theorem z_5283 : le (tf [T, E, F, E, T, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, E, T, E, E, F, T, F] [([E, T, F, E, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F]), ([T, E, F, E, E, T, F, E, T, E, E, F, T, F], [T, F, E, E, E, T, F, E, T, E, E, F, T, F]), ([T, E, F, E, T, E, F, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5252 (And.intro z_5282 (And.intro z_5279 trivial)))

theorem z_5284 : le (tf [T, E, E, F, T, E, F, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, E, T, E, T, F, E, F] [([E, T, E, F, T, E, F, E, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([T, E, E, F, E, T, F, E, T, E, T, F, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, F, T, E, F, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, T, F, E, F]), ([T, E, E, F, T, E, F, E, T, E, E, F, T, F], [T, E, F, E, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5253 (And.intro z_5018 (And.intro z_5280 (And.intro z_5283 trivial))))

theorem z_5285 : le (tf [T, E, T, F, F, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, E, T, F, T, F] [([E, T, T, F, F, E, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5255 trivial)

theorem z_5286 : le (tf [T, E, T, F, E, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, E, T, E, F, T, F] [([E, T, T, F, E, F, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, E, F, T, F]), ([T, E, E, F, T, F, E, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, E, F, T, F]), ([T, E, T, F, E, F, E, E, E, E, T, F, T, F], [T, E, T, F, F, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5256 (And.intro z_5279 (And.intro z_5285 trivial)))

theorem z_5287 : le (tf [T, E, T, F, E, E, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, E, T, T, F, E, F] [([E, T, T, F, E, E, F, E, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, E, T, T, F, E, F]), ([T, E, E, F, T, E, F, E, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, E, T, T, F, E, F]), ([T, E, T, F, E, E, F, E, E, T, E, F, T, F], [T, E, T, F, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5257 (And.intro z_5280 (And.intro z_5286 trivial)))

theorem z_5288 : le (tf [T, F, T, E, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, E, E, E, F, T, T, F] [([T, F, E, T, E, E, F, E, E, E, F, T, T, F], [T, F, E, T, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4187 trivial)

theorem z_5289 : le (tf [T, F, T, E, E, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, E, T, F, E, T, F] [([T, F, E, T, E, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F]), ([T, F, T, E, E, E, E, F, E, E, F, T, T, F], [T, F, T, E, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4188 (And.intro z_5288 trivial))

theorem z_5290 : le (tf [T, F, T, E, E, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, T, E, E, F, T, F] [([T, F, E, T, E, E, E, F, T, E, E, F, T, F], [T, F, E, T, E, E, E, F, T, E, F, E, T, F]), ([T, F, T, E, E, E, E, F, E, T, E, F, T, F], [T, F, T, E, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4191 (And.intro z_5289 trivial))

theorem z_5291 : le (tf [T, E, T, F, E, E, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, F, T, E, T, F, E, F] [([E, T, T, F, E, E, E, F, T, E, T, F, E, F], [E, T, T, F, E, E, F, E, T, E, T, F, E, F]), ([T, E, E, F, T, E, E, F, T, E, T, F, E, F], [T, E, E, F, T, E, F, E, T, E, T, F, E, F]), ([T, E, T, F, E, E, E, F, E, T, T, F, E, F], [T, E, T, F, E, E, F, E, E, T, T, F, E, F]), ([T, E, T, F, E, E, E, F, T, E, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5259 (And.intro z_5284 (And.intro z_5287 (And.intro z_5290 trivial))))

theorem z_5292 : le (tf [T, E, T, E, F, E, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, E, F, T, T, E, F, E, F] [([E, T, T, E, F, E, E, F, T, T, E, F, E, F], [E, T, T, E, F, E, E, F, T, T, E, F, F, E]), ([T, E, E, T, F, E, E, F, T, T, E, F, E, F], [T, E, E, T, F, E, E, F, T, T, F, E, E, F]), ([T, E, T, E, F, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2752 (And.intro z_4193 (And.intro z_5291 trivial)))

theorem z_5293 : le (tf [F, E, E, T, E, F, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, F, E, T, F] [([F, E, E, E, T, F, T, T, E, E, F, E, T, F], [F, E, E, F, T, E, T, T, E, E, F, E, T, F]), ([F, E, E, T, E, F, T, E, T, E, F, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4887 (And.intro z_4077 trivial))

theorem z_5294 : le (tf [F, E, E, T, T, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, T, E, E, E, F, T, F] [([F, E, E, T, E, F, T, T, E, E, E, F, T, F], [F, E, E, T, E, F, T, T, E, E, F, E, T, F]), ([F, E, E, T, T, F, E, E, T, E, E, F, T, F], [F, E, E, T, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5293 (And.intro z_4078 trivial))

theorem z_5295 : le (tf [E, F, E, T, T, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, E, E, F, T, F] [([E, F, E, T, T, F, E, T, E, E, E, F, T, F], [F, E, E, T, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5294 trivial)

theorem z_5296 : le (tf [E, F, E, T, T, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, F, E, T, F] [([E, F, E, T, E, F, T, T, E, E, F, E, T, F], [F, E, E, T, E, F, T, T, E, E, F, E, T, F]), ([E, F, E, T, T, F, E, E, T, E, F, E, T, F], [F, E, E, T, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5293 (And.intro z_4078 trivial))

theorem z_5297 : le (tf [F, E, E, E, F, T, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, F, E, T, F] [([F, E, E, E, F, T, T, E, T, E, F, E, T, F], [F, E, E, F, E, T, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5240 trivial)

theorem z_5298 : le (tf [E, F, E, T, F, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, F, E, T, F] [([E, F, E, E, F, T, T, T, E, E, F, E, T, F], [F, E, E, E, F, T, T, T, E, E, F, E, T, F]), ([E, F, E, T, F, E, T, E, T, E, F, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5297 (And.intro z_4106 trivial))

theorem z_5299 : le (tf [E, T, F, E, F, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, F, E, E, T, F] [([E, E, F, T, F, E, T, E, T, F, E, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, E, T, F]), ([E, T, F, E, F, E, E, T, T, F, E, E, T, F], [E, T, F, E, F, E, E, T, T, F, E, F, T, E]), ([E, T, F, E, F, E, T, E, E, F, T, E, T, F], [E, T, F, E, F, E, T, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4106 (And.intro z_2480 (And.intro z_4237 trivial)))

theorem z_5300 : le (tf [E, T, F, E, F, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, F, E, T, F] [([E, E, F, T, F, E, T, T, E, E, F, E, T, F], [E, F, E, T, F, E, T, T, E, E, F, E, T, F]), ([E, T, F, E, F, E, T, E, T, E, F, E, T, F], [E, T, F, E, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5298 (And.intro z_5299 trivial))

theorem z_5301 : le (tf [E, F, E, T, T, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, F, E, E, T, F] [([E, F, E, T, E, F, T, E, T, F, E, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, E, T, F]), ([E, F, E, T, T, F, E, E, E, F, T, E, T, F], [E, F, E, T, T, F, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4077 (And.intro z_5274 trivial))

theorem z_5302 : le (tf [E, T, F, E, T, F, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, E, E, E, T, T, F] [([E, E, F, T, T, F, E, F, E, E, E, T, T, F], [E, F, E, T, T, F, E, F, E, E, E, T, T, F]), ([E, T, F, E, E, F, T, F, E, E, E, T, T, F], [E, T, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4112 (And.intro z_4236 trivial))

theorem z_5303 : le (tf [E, T, F, E, T, F, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, F, E, T, E, T, F] [([E, E, F, T, T, F, E, E, F, E, T, E, T, F], [E, F, E, T, T, F, E, E, F, E, T, E, T, F]), ([E, T, F, E, E, F, T, E, F, E, T, E, T, F], [E, T, F, E, F, E, T, E, F, E, T, E, T, F]), ([E, T, F, E, T, F, E, E, F, E, E, T, T, F], [E, T, F, E, T, F, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5274 (And.intro z_4237 (And.intro z_5302 trivial)))

theorem z_5304 : le (tf [E, T, F, E, T, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, F, E, E, T, F] [([E, E, F, T, T, F, E, E, T, F, E, E, T, F], [E, F, E, T, T, F, E, E, T, F, E, E, T, F]), ([E, T, F, E, E, F, T, E, T, F, E, E, T, F], [E, T, F, E, F, E, T, E, T, F, E, E, T, F]), ([E, T, F, E, T, F, E, E, E, F, T, E, T, F], [E, T, F, E, T, F, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5301 (And.intro z_5299 (And.intro z_5303 trivial)))

theorem z_5305 : le (tf [E, T, F, E, T, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, F, E, T, F] [([E, E, F, T, T, F, E, T, E, E, F, E, T, F], [E, F, E, T, T, F, E, T, E, E, F, E, T, F]), ([E, T, F, E, E, F, T, T, E, E, F, E, T, F], [E, T, F, E, F, E, T, T, E, E, F, E, T, F]), ([E, T, F, E, T, F, E, E, T, E, F, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5296 (And.intro z_5300 (And.intro z_5304 trivial)))

theorem z_5306 : le (tf [E, T, F, E, T, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, E, E, F, T, F] [([E, E, F, T, T, F, T, E, E, E, E, F, T, F], [E, F, E, T, T, F, T, E, E, E, E, F, T, F]), ([E, T, F, E, T, F, E, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5295 (And.intro z_5305 trivial))

theorem z_5307 : le (tf [E, T, T, F, F, E, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, F, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5308 : le (tf [E, T, T, F, F, E, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, F, E, E, T, E, T, F] [([E, T, T, F, F, E, E, F, E, E, E, T, T, F], [E, T, T, F, F, E, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5307 trivial)

theorem z_5309 : le (tf [E, T, T, F, F, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, F, T, E, E, T, F] [([E, T, T, F, F, E, E, E, F, E, T, E, T, F], [E, T, T, F, F, E, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5308 trivial)

theorem z_5310 : le (tf [E, T, T, F, F, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, F, E, T, F] [([E, T, T, F, F, E, E, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5309 trivial)

theorem z_5311 : le (tf [E, T, T, F, F, E, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, E, F, T, F] [([E, T, T, F, F, E, E, E, T, E, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5310 trivial)

theorem z_5312 : le (tf [E, T, T, F, E, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, E, E, E, F, T, F] [([E, T, E, F, T, F, T, E, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, E, F, T, F]), ([E, T, T, F, E, F, E, T, E, E, E, F, T, F], [E, T, T, F, F, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5306 (And.intro z_5311 trivial))

theorem z_5313 : le (tf [T, E, F, E, T, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, E, E, F, T, F] [([E, T, F, E, T, E, T, F, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, E, F, T, F]), ([T, E, F, E, E, T, T, F, E, E, E, F, T, F], [T, E, F, E, E, T, T, F, E, E, F, E, T, F]), ([T, E, F, E, T, E, E, F, T, E, E, F, T, F], [T, E, F, E, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5306 (And.intro z_4242 (And.intro z_5283 trivial)))

theorem z_5314 : le (tf [T, E, T, F, E, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, E, E, F, T, F] [([E, T, T, F, E, E, T, F, E, E, E, F, T, F], [E, T, T, F, E, F, T, E, E, E, E, F, T, F]), ([T, E, E, F, T, E, T, F, E, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, E, F, T, F]), ([T, E, T, F, E, E, E, F, T, E, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5312 (And.intro z_5313 (And.intro z_5290 trivial)))

theorem z_5315 : le (tf [T, E, T, E, F, E, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, T, F, E, E, T, F, E, F] [([E, T, T, E, F, E, T, F, E, E, T, F, E, F], [E, T, T, E, F, E, T, F, E, E, T, F, F, E]), ([T, E, E, T, F, E, T, F, E, E, T, F, E, F], [T, E, E, T, F, E, T, F, E, F, T, E, E, F]), ([T, E, T, E, F, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F]), ([T, E, T, E, F, E, T, F, E, E, E, F, T, F], [T, E, T, F, E, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2756 (And.intro z_5020 (And.intro z_5291 (And.intro z_5314 trivial))))

theorem z_5316 : le (tf [T, E, T, E, E, F, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, F, T, F, E, T, E, F, E, F] [([E, T, T, E, E, F, T, F, E, T, E, F, E, F], [E, T, T, E, E, F, T, F, E, T, E, F, F, E]), ([T, E, E, T, E, F, T, F, E, T, E, F, E, F], [T, E, E, T, E, F, T, F, E, T, F, E, E, F]), ([T, E, T, E, E, F, E, F, T, T, E, F, E, F], [T, E, T, E, F, E, E, F, T, T, E, F, E, F]), ([T, E, T, E, E, F, T, F, E, E, T, F, E, F], [T, E, T, E, F, E, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2757 (And.intro z_4267 (And.intro z_5292 (And.intro z_5315 trivial))))

theorem z_5317 : le (tf [E, F, E, T, F, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, T, E, E, E, F, T, F] [([E, F, E, T, F, E, T, T, E, E, E, F, T, F], [E, F, E, T, F, E, T, T, E, E, F, E, T, F]), ([E, F, E, T, F, T, E, E, T, E, E, F, T, F], [E, F, E, T, F, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5298 (And.intro z_4170 trivial))

theorem z_5318 : le (tf [E, T, F, E, F, T, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, F, T, E, E, T, F] [([E, E, F, T, F, T, E, E, F, T, E, E, T, F], [E, F, E, T, F, T, E, E, F, T, E, E, T, F]), ([E, T, F, E, F, E, T, E, F, T, E, E, T, F], [E, T, F, E, F, E, T, F, E, T, E, E, T, F]), ([E, T, F, E, F, T, E, E, F, E, T, E, T, F], [E, T, F, E, F, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4157 (And.intro z_4249 (And.intro z_2156 trivial)))

theorem z_5319 : le (tf [E, T, F, E, F, T, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, T, E, F, E, T, F] [([E, E, F, T, F, T, E, E, T, E, F, E, T, F], [E, F, E, T, F, T, E, E, T, E, F, E, T, F]), ([E, T, F, E, F, E, T, E, T, E, F, E, T, F], [E, T, F, E, F, E, T, E, T, F, E, E, T, F]), ([E, T, F, E, F, T, E, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4170 (And.intro z_5299 (And.intro z_5318 trivial)))

theorem z_5320 : le (tf [E, T, F, E, F, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, T, E, E, E, F, T, F] [([E, E, F, T, F, T, E, T, E, E, E, F, T, F], [E, F, E, T, F, T, E, T, E, E, E, F, T, F]), ([E, T, F, E, F, E, T, T, E, E, E, F, T, F], [E, T, F, E, F, E, T, T, E, E, F, E, T, F]), ([E, T, F, E, F, T, E, E, T, E, E, F, T, F], [E, T, F, E, F, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5317 (And.intro z_5300 (And.intro z_5319 trivial)))

theorem z_5321 : le (tf [T, E, F, E, E, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, E, E, E, F, T, F] [([E, T, F, E, E, T, F, T, E, E, E, F, T, F], [E, T, F, E, F, T, E, T, E, E, E, F, T, F]), ([T, E, F, E, E, T, F, E, T, E, E, F, T, F], [T, F, E, E, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5320 (And.intro z_5282 trivial))

theorem z_5322 : le (tf [T, E, E, F, E, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, E, E, T, F, E, F] [([E, T, E, F, E, T, F, T, E, E, T, F, E, F], [E, T, E, F, E, T, F, T, E, E, T, F, F, E]), ([T, E, E, F, E, T, F, E, T, E, T, F, E, F], [T, E, E, F, E, T, F, E, T, F, T, E, E, F]), ([T, E, E, F, E, T, F, T, E, E, E, F, T, F], [T, E, F, E, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2820 (And.intro z_5018 (And.intro z_5321 trivial)))

theorem z_5323 : le (tf [F, E, F, E, E, E, E, T, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, F, T, T, E, T, F] [([F, E, F, E, E, E, E, T, F, T, E, T, T, F], [F, E, F, E, E, E, F, T, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4098 trivial)

theorem z_5324 : le (tf [F, E, E, F, E, E, T, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, F, T, T, E, T, F] [([F, E, E, F, E, E, E, T, F, T, T, E, T, F], [F, E, F, E, E, E, E, T, F, T, T, E, T, F]), ([F, E, E, F, E, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5323 (And.intro z_4203 trivial))

theorem z_5325 : le (tf [F, E, E, F, E, E, T, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, F, E, E, T, T, F] [([F, E, E, F, E, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4203 trivial)

theorem z_5326 : le (tf [F, E, E, E, F, E, T, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, F, E, T, E, T, F] [([F, E, E, E, F, E, T, E, F, T, T, E, T, F], [F, E, E, F, E, E, T, E, F, T, T, E, T, F]), ([F, E, E, E, F, E, T, T, F, E, E, T, T, F], [F, E, E, F, E, E, T, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5324 (And.intro z_5325 trivial))

theorem z_5327 : le (tf [F, E, E, F, T, E, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, F, T, T, E, T, F] [([F, E, E, F, E, T, E, E, F, T, T, E, T, F], [F, E, F, E, E, T, E, E, F, T, T, E, T, F]), ([F, E, E, F, T, E, E, E, F, T, E, T, T, F], [F, E, F, E, T, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4081 (And.intro z_3992 trivial))

theorem z_5328 : le (tf [F, E, E, E, T, F, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, F, E, T, E, T, F] [([F, E, E, E, E, F, T, T, F, E, T, E, T, F], [F, E, E, E, F, E, T, T, F, E, T, E, T, F]), ([F, E, E, E, T, F, E, E, F, T, T, E, T, F], [F, E, E, F, T, E, E, E, F, T, T, E, T, F]), ([F, E, E, E, T, F, E, T, F, E, E, T, T, F], [F, E, E, F, T, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5326 (And.intro z_5327 (And.intro z_3993 trivial)))

theorem z_5329 : le (tf [F, E, E, E, T, E, F, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, T, F, T, E, E, T, F] [([F, E, E, E, E, T, F, T, F, T, E, E, T, F], [F, E, E, E, F, T, E, T, F, T, E, E, T, F]), ([F, E, E, E, T, E, F, T, F, E, T, E, T, F], [F, E, E, E, T, F, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5224 (And.intro z_5328 trivial))

theorem z_5330 : le (tf [F, E, E, E, T, E, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, T, T, E, F, E, T, F] [([F, E, E, E, E, T, F, T, T, E, F, E, T, F], [F, E, E, E, F, T, E, T, T, E, F, E, T, F]), ([F, E, E, E, T, E, F, T, E, T, F, E, T, F], [F, E, E, E, T, E, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5246 (And.intro z_5329 trivial))

theorem z_5331 : le (tf [F, F, E, E, E, E, F, E, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, E, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5332 : le (tf [F, F, E, E, E, E, E, F, T, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, F, T, E, T, T, T, F] [([F, F, E, E, E, E, E, F, E, T, T, T, T, F], [F, F, E, E, E, E, F, E, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5331 trivial)

theorem z_5333 : le (tf [F, F, E, E, E, E, E, T, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, T, E, F, T, T, T, F] [([F, F, E, E, E, E, E, E, T, F, T, T, T, F], [F, F, E, E, E, E, E, F, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5332 trivial)

theorem z_5334 : le (tf [F, E, F, E, E, E, E, T, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, F, E, T, T, F] [([F, E, F, E, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, E, T, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5333 trivial)

theorem z_5335 : le (tf [F, E, F, E, E, E, T, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, E, F, T, T, T, F] [([F, E, F, E, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, E, T, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5333 trivial)

theorem z_5336 : le (tf [F, E, E, F, E, E, T, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, F, E, T, T, F] [([F, E, E, F, E, E, E, T, T, F, E, T, T, F], [F, E, F, E, E, E, E, T, T, F, E, T, T, F]), ([F, E, E, F, E, E, T, E, E, F, T, T, T, F], [F, E, F, E, E, E, T, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5334 (And.intro z_5335 trivial))

theorem z_5337 : le (tf [F, E, E, E, F, E, T, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, E, F, E, T, T, F] [([F, E, E, E, F, E, T, E, T, F, E, T, T, F], [F, E, E, F, E, E, T, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5336 trivial)

theorem z_5338 : le (tf [F, E, F, E, T, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, E, E, F, T, T, T, F] [([F, E, F, E, E, T, E, E, E, F, T, T, T, F], [F, E, F, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4204 trivial)

theorem z_5339 : le (tf [F, E, E, F, T, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, T, F, E, T, T, F] [([F, E, E, F, E, T, E, E, T, F, E, T, T, F], [F, E, F, E, E, T, E, E, T, F, E, T, T, F]), ([F, E, E, F, T, E, E, E, E, F, T, T, T, F], [F, E, F, E, T, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5264 (And.intro z_5338 trivial))

theorem z_5340 : le (tf [F, E, E, E, T, F, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, E, F, E, T, T, F] [([F, E, E, E, E, F, T, T, E, F, E, T, T, F], [F, E, E, E, F, E, T, T, E, F, E, T, T, F]), ([F, E, E, E, T, F, E, E, T, F, E, T, T, F], [F, E, E, F, T, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5337 (And.intro z_5339 trivial))

theorem z_5341 : le (tf [F, E, E, E, T, T, F, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, F, E, T, T, F] [([F, E, E, E, T, E, F, T, E, F, E, T, T, F], [F, E, E, E, T, F, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5340 trivial)

theorem z_5342 : le (tf [F, E, E, E, T, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, T, F, E, T, F] [([F, E, E, E, T, E, F, T, E, T, F, E, T, F], [F, E, E, E, T, E, F, T, F, T, E, E, T, F]), ([F, E, E, E, T, T, F, E, E, E, F, T, T, F], [F, E, E, E, T, T, F, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5329 (And.intro z_5341 trivial))

theorem z_5343 : le (tf [F, E, E, E, T, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, E, E, F, T, F] [([F, E, E, E, T, E, F, T, T, E, E, F, T, F], [F, E, E, E, T, E, F, T, T, E, F, E, T, F]), ([F, E, E, E, T, T, F, E, E, T, E, F, T, F], [F, E, E, E, T, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5330 (And.intro z_5342 trivial))

theorem z_5344 : le (tf [F, E, E, E, T, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, E, E, F, T, F] [([F, E, E, E, T, T, E, F, T, E, E, F, T, F], [F, E, E, E, T, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5343 trivial)

theorem z_5345 : le (tf [F, E, E, F, E, T, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, T, E, F, T, T, F] [([F, E, E, F, E, E, T, E, T, E, F, T, T, F], [F, E, E, F, E, E, T, E, T, F, E, T, T, F]), ([F, E, E, F, E, T, E, E, E, T, F, T, T, F], [F, E, E, F, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5336 (And.intro z_4205 trivial))

theorem z_5346 : le (tf [F, E, E, T, F, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, T, E, F, T, T, F] [([F, E, E, E, F, T, E, E, T, E, F, T, T, F], [F, E, E, F, E, T, E, E, T, E, F, T, T, F]), ([F, E, E, T, F, E, E, E, E, T, F, T, T, F], [F, E, E, T, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5345 (And.intro z_4207 trivial))

theorem z_5347 : le (tf [F, E, E, T, E, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, E, E, F, T, T, F] [([F, E, E, E, T, F, E, T, E, E, F, T, T, F], [F, E, E, E, T, F, E, T, E, F, E, T, T, F]), ([F, E, E, T, E, F, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5340 (And.intro z_5346 trivial))

theorem z_5348 : le (tf [F, E, E, T, E, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, E, E, F, T, T, F] [([F, E, E, E, T, T, F, E, E, E, F, T, T, F], [F, E, E, E, T, T, F, E, E, F, E, T, T, F]), ([F, E, E, T, E, E, F, T, E, E, F, T, T, F], [F, E, E, T, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5341 (And.intro z_5347 trivial))

theorem z_5349 : le (tf [F, E, E, T, E, T, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, E, T, F, E, T, F] [([F, E, E, E, T, T, E, F, E, T, F, E, T, F], [F, E, E, E, T, T, F, E, E, T, F, E, T, F]), ([F, E, E, T, E, E, T, F, E, T, F, E, T, F], [F, E, E, T, E, F, T, E, E, T, F, E, T, F]), ([F, E, E, T, E, T, E, F, E, E, F, T, T, F], [F, E, E, T, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5342 (And.intro z_5221 (And.intro z_5348 trivial)))

theorem z_5350 : le (tf [F, E, E, T, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, E, E, F, T, F] [([F, E, E, E, T, T, E, F, T, E, E, F, T, F], [F, E, E, E, T, T, F, E, T, E, E, F, T, F]), ([F, E, E, T, E, E, T, F, T, E, E, F, T, F], [F, E, E, T, E, F, T, E, T, E, E, F, T, F]), ([F, E, E, T, E, T, E, F, E, T, E, F, T, F], [F, E, E, T, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5343 (And.intro z_5242 (And.intro z_5349 trivial)))

theorem z_5351 : le (tf [E, F, E, T, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, E, E, F, T, F] [([E, F, E, E, T, T, T, F, E, E, E, F, T, F], [F, E, E, E, T, T, T, F, E, E, E, F, T, F]), ([E, F, E, T, E, T, E, F, T, E, E, F, T, F], [F, E, E, T, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5344 (And.intro z_5350 trivial))

theorem z_5352 : le (tf [F, E, F, E, E, E, E, T, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, T, F, E, T, F] [([F, E, F, E, E, E, E, T, T, E, F, T, T, F], [F, E, F, E, E, E, E, T, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5334 trivial)

theorem z_5353 : le (tf [F, E, E, F, E, E, T, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, T, F, E, T, F] [([F, E, E, F, E, E, E, T, T, T, F, E, T, F], [F, E, F, E, E, E, E, T, T, T, F, E, T, F]), ([F, E, E, F, E, E, T, E, T, E, F, T, T, F], [F, E, E, F, E, E, T, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5352 (And.intro z_5336 trivial))

theorem z_5354 : le (tf [F, E, E, E, F, E, T, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, E, T, F, E, T, F] [([F, E, E, E, F, E, T, E, T, T, F, E, T, F], [F, E, E, F, E, E, T, E, T, T, F, E, T, F]), ([F, E, E, E, F, E, T, T, E, E, F, T, T, F], [F, E, E, E, F, E, T, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5353 (And.intro z_5337 trivial))

theorem z_5355 : le (tf [F, E, E, E, E, F, T, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, T, T, E, F, E, T, F] [([F, E, E, E, E, F, T, T, E, T, F, E, T, F], [F, E, E, E, F, E, T, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5354 trivial)

theorem z_5356 : le (tf [F, E, E, E, E, F, T, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, T, F, T, E, E, T, F] [([F, E, E, E, E, F, T, T, F, E, T, E, T, F], [F, E, E, E, F, E, T, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5326 trivial)

theorem z_5357 : le (tf [E, F, E, E, T, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, T, F, T, E, E, T, F] [([E, F, E, E, E, F, T, T, F, T, E, E, T, F], [F, E, E, E, E, F, T, T, F, T, E, E, T, F]), ([E, F, E, E, T, F, E, T, F, E, T, E, T, F], [F, E, E, E, T, F, E, T, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5356 (And.intro z_5328 trivial))

theorem z_5358 : le (tf [E, F, E, E, T, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, T, T, E, F, E, T, F] [([E, F, E, E, E, F, T, T, T, E, F, E, T, F], [F, E, E, E, E, F, T, T, T, E, F, E, T, F]), ([E, F, E, E, T, F, E, T, E, T, F, E, T, F], [E, F, E, E, T, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5355 (And.intro z_5357 trivial))

theorem z_5359 : le (tf [F, E, E, F, E, T, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, T, T, E, F, T, F] [([F, E, E, F, E, E, T, E, T, T, E, F, T, F], [F, E, E, F, E, E, T, E, T, T, F, E, T, F]), ([F, E, E, F, E, T, E, E, T, E, T, F, T, F], [F, E, E, F, E, T, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5353 (And.intro z_4194 trivial))

theorem z_5360 : le (tf [F, E, F, E, E, E, T, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, T, F, T, E, T, F] [([F, E, F, E, E, E, E, T, T, F, T, E, T, F], [F, E, F, E, E, E, E, T, T, F, T, F, T, E]), ([F, E, F, E, E, E, T, E, T, F, E, T, T, F], [F, E, F, E, E, E, T, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_611 (And.intro z_4196 trivial))

theorem z_5361 : le (tf [F, E, F, E, E, E, T, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, E, E, T, F, T, F] [([F, E, F, E, E, E, T, E, T, E, T, F, T, F], [F, E, F, E, E, E, T, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5360 trivial)

theorem z_5362 : le (tf [F, E, E, F, E, T, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, E, T, F, T, F] [([F, E, E, F, E, E, T, T, E, E, T, F, T, F], [F, E, F, E, E, E, T, T, E, E, T, F, T, F]), ([F, E, E, F, E, T, E, E, T, E, T, F, T, F], [F, E, E, F, E, T, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5361 (And.intro z_4194 trivial))

theorem z_5363 : le (tf [F, E, E, E, F, T, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, E, T, E, F, T, F] [([F, E, E, E, F, E, T, T, E, T, E, F, T, F], [F, E, E, E, F, E, T, T, E, T, F, E, T, F]), ([F, E, E, E, F, T, E, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, E, T, T, E, F, T, F]), ([F, E, E, E, F, T, E, T, E, E, T, F, T, F], [F, E, E, F, E, T, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5354 (And.intro z_5359 (And.intro z_5362 trivial)))

theorem z_5364 : le (tf [F, E, E, T, F, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, T, T, E, F, T, F] [([F, E, E, E, F, T, E, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, E, T, T, E, F, T, F]), ([F, E, E, T, F, E, E, E, T, E, T, F, T, F], [F, E, E, T, F, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5359 (And.intro z_4195 trivial))

theorem z_5365 : le (tf [F, E, E, T, F, E, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, E, T, F, T, F] [([F, E, E, E, F, T, E, T, E, E, T, F, T, F], [F, E, E, F, E, T, E, T, E, E, T, F, T, F]), ([F, E, E, T, F, E, E, E, T, E, T, F, T, F], [F, E, E, T, F, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5362 (And.intro z_4195 trivial))

theorem z_5366 : le (tf [E, F, E, T, F, E, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, E, T, E, F, T, F] [([E, F, E, E, F, T, E, T, E, T, E, F, T, F], [F, E, E, E, F, T, E, T, E, T, E, F, T, F]), ([E, F, E, T, F, E, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, E, F, T, F]), ([E, F, E, T, F, E, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5363 (And.intro z_5364 (And.intro z_5365 trivial)))

theorem z_5367 : le (tf [E, F, E, T, E, F, E, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, E, T, T, E, E, F, T, F] [([E, F, E, E, T, F, E, T, T, E, E, F, T, F], [E, F, E, E, T, F, E, T, T, E, F, E, T, F]), ([E, F, E, T, E, F, E, T, E, T, E, F, T, F], [E, F, E, T, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5358 (And.intro z_5366 trivial))

theorem z_5368 : le (tf [E, F, E, T, F, T, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, E, T, E, F, T, F] [([E, F, E, T, F, E, T, E, E, T, E, F, T, F], [E, F, E, T, F, E, T, E, E, T, F, E, T, F]), ([E, F, E, T, F, T, E, E, E, E, T, F, T, F], [E, F, E, T, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5227 (And.intro z_4225 trivial))

theorem z_5369 : le (tf [E, F, E, T, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, E, E, F, T, F] [([E, F, E, E, T, T, F, E, T, E, E, F, T, F], [F, E, E, E, T, T, F, E, T, E, E, F, T, F]), ([E, F, E, T, E, E, F, T, T, E, E, F, T, F], [E, F, E, T, E, F, E, T, T, E, E, F, T, F]), ([E, F, E, T, E, T, F, E, E, T, E, F, T, F], [E, F, E, T, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5343 (And.intro z_5367 (And.intro z_5368 trivial)))

theorem z_5370 : le (tf [E, T, F, F, E, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, F, T, E, T, F] [([E, T, F, F, E, E, E, E, T, F, E, T, T, F], [E, T, F, F, E, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4235 trivial)

theorem z_5371 : le (tf [E, T, F, F, E, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, T, E, F, T, F] [([E, T, F, F, E, E, E, E, T, E, T, F, T, F], [E, T, F, F, E, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5370 trivial)

theorem z_5372 : le (tf [E, T, F, F, E, E, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, E, E, T, F, T, F] [([E, T, F, F, E, E, E, E, T, E, T, F, T, F], [E, T, F, F, E, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5370 trivial)

theorem z_5373 : le (tf [E, T, F, E, F, E, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, E, T, E, F, T, F] [([E, E, F, T, F, E, E, T, E, T, E, F, T, F], [E, F, E, T, F, E, E, T, E, T, E, F, T, F]), ([E, T, F, E, F, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, E, T, T, E, F, T, F]), ([E, T, F, E, F, E, E, T, E, E, T, F, T, F], [E, T, F, F, E, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5366 (And.intro z_5371 (And.intro z_5372 trivial)))

theorem z_5374 : le (tf [E, T, F, E, E, F, E, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, T, T, E, E, F, T, F] [([E, E, F, T, E, F, E, T, T, E, E, F, T, F], [E, F, E, T, E, F, E, T, T, E, E, F, T, F]), ([E, T, F, E, E, F, E, T, E, T, E, F, T, F], [E, T, F, E, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5367 (And.intro z_5373 trivial))

theorem z_5375 : le (tf [E, T, F, E, F, T, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, E, T, E, F, T, F] [([E, E, F, T, F, T, E, E, E, T, E, F, T, F], [E, F, E, T, F, T, E, E, E, T, E, F, T, F]), ([E, T, F, E, F, E, T, E, E, T, E, F, T, F], [E, T, F, E, F, E, T, E, E, T, F, E, T, F]), ([E, T, F, E, F, T, E, E, E, E, T, F, T, F], [E, T, F, E, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5368 (And.intro z_5231 (And.intro z_4239 trivial)))

theorem z_5376 : le (tf [E, T, F, E, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, E, E, F, T, F] [([E, E, F, T, E, T, F, E, T, E, E, F, T, F], [E, F, E, T, E, T, F, E, T, E, E, F, T, F]), ([E, T, F, E, E, E, F, T, T, E, E, F, T, F], [E, T, F, E, E, F, E, T, T, E, E, F, T, F]), ([E, T, F, E, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5369 (And.intro z_5374 (And.intro z_5375 trivial)))

theorem z_5377 : le (tf [E, T, F, E, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, E, F, T, F] [([E, E, F, T, E, T, T, F, E, E, E, F, T, F], [E, F, E, T, E, T, T, F, E, E, E, F, T, F]), ([E, T, F, E, E, T, E, F, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5351 (And.intro z_5376 trivial))

theorem z_5378 : le (tf [T, E, F, E, E, T, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, E, F, E, E, F, T, F] [([E, T, F, E, E, T, T, E, F, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, E, F, T, F]), ([T, E, F, E, E, T, E, T, F, E, E, F, T, F], [T, E, F, E, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5377 (And.intro z_5321 trivial))

theorem z_5379 : le (tf [T, E, E, F, E, T, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, E, F, E, T, F, E, F] [([E, T, E, F, E, T, T, E, F, E, T, F, E, F], [E, T, E, F, E, T, T, E, F, E, T, F, F, E]), ([T, E, E, F, E, T, E, T, F, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F]), ([T, E, E, F, E, T, T, E, F, E, E, F, T, F], [T, E, F, E, E, T, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2821 (And.intro z_5322 (And.intro z_5378 trivial)))

theorem z_5380 : le (tf [E, T, F, T, F, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, F, E, T, T, F] [([E, T, F, E, F, T, E, E, E, F, E, T, T, F], [E, T, F, E, F, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4238 trivial)

theorem z_5381 : le (tf [E, T, F, T, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, T, F, E, T, F] [([E, T, F, E, F, T, E, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, F, T, E, E, T, F]), ([E, T, F, T, F, E, E, E, E, E, F, T, T, F], [E, T, F, T, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5318 (And.intro z_5380 trivial))

theorem z_5382 : le (tf [E, T, F, T, F, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, T, E, E, F, T, F] [([E, T, F, E, F, T, E, E, T, E, E, F, T, F], [E, T, F, E, F, T, E, E, T, E, F, E, T, F]), ([E, T, F, T, F, E, E, E, E, T, E, F, T, F], [E, T, F, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5319 (And.intro z_5381 trivial))

theorem z_5383 : le (tf [E, T, F, T, E, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, T, E, E, E, F, T, F] [([E, T, F, E, T, F, E, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, E, T, F]), ([E, T, F, T, E, F, E, E, T, E, E, F, T, F], [E, T, F, T, F, E, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5305 (And.intro z_5382 trivial))

theorem z_5384 : le (tf [E, F, T, E, F, E, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, T, E, E, E, F, T, F] [([E, F, E, T, F, E, T, T, E, E, E, F, T, F], [E, F, E, T, F, E, T, T, E, E, F, E, T, F]), ([E, F, T, E, F, E, T, E, T, E, E, F, T, F], [E, F, T, E, F, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5298 (And.intro z_4107 trivial))

theorem z_5385 : le (tf [E, F, T, E, T, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, T, E, E, E, F, T, F] [([E, F, E, T, T, F, E, T, E, E, E, F, T, F], [F, E, E, T, T, F, E, T, E, E, E, F, T, F]), ([E, F, T, E, E, F, T, T, E, E, E, F, T, F], [E, F, T, E, F, E, T, T, E, E, E, F, T, F]), ([E, F, T, E, T, F, E, E, T, E, E, F, T, F], [E, F, T, E, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5294 (And.intro z_5384 (And.intro z_4108 trivial)))

theorem z_5386 : le (tf [F, E, E, F, T, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, E, E, E, F, T, F] [([F, E, E, F, T, E, T, T, E, E, E, F, T, F], [F, E, E, F, T, E, T, T, E, E, F, E, T, F]), ([F, E, E, F, T, T, E, E, T, E, E, F, T, F], [F, E, E, F, T, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4887 (And.intro z_3977 trivial))

theorem z_5387 : le (tf [E, F, T, F, E, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, E, E, E, F, T, F] [([E, F, E, F, T, T, E, T, E, E, E, F, T, F], [F, E, E, F, T, T, E, T, E, E, E, F, T, F]), ([E, F, T, F, E, E, T, T, E, E, E, F, T, F], [E, F, T, F, E, E, T, T, E, E, F, E, T, F]), ([E, F, T, F, E, T, E, E, T, E, E, F, T, F], [E, F, T, F, E, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5386 (And.intro z_4888 (And.intro z_3978 trivial)))

theorem z_5388 : le (tf [T, F, E, E, F, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, T, E, E, E, F, T, F] [([E, F, T, E, F, T, E, T, E, E, E, F, T, F], [E, F, T, F, E, T, E, T, E, E, E, F, T, F]), ([T, F, E, E, F, E, T, T, E, E, E, F, T, F], [T, F, E, E, F, E, T, T, E, E, F, E, T, F]), ([T, F, E, E, F, T, E, E, T, E, E, F, T, F], [T, F, E, E, F, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5387 (And.intro z_4889 (And.intro z_3979 trivial)))

theorem z_5389 : le (tf [T, F, E, E, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, T, E, E, E, F, T, F] [([E, F, T, E, T, E, F, T, E, E, E, F, T, F], [E, F, T, E, T, F, E, T, E, E, E, F, T, F]), ([T, F, E, E, E, T, F, T, E, E, E, F, T, F], [T, F, E, E, F, T, E, T, E, E, E, F, T, F]), ([T, F, E, E, T, E, F, E, T, E, E, F, T, F], [T, F, E, E, T, E, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5385 (And.intro z_5388 (And.intro z_4119 trivial)))

theorem z_5390 : le (tf [T, F, E, T, E, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, E, E, F, T, F] [([E, F, T, T, E, E, F, E, T, E, E, F, T, F], [E, F, T, T, E, E, F, E, T, E, F, E, T, F]), ([T, F, E, E, T, E, F, E, T, E, E, F, T, F], [T, F, E, E, T, E, F, E, T, E, F, E, T, F]), ([T, F, E, T, E, E, F, E, E, T, E, F, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4190 (And.intro z_4119 (And.intro z_4188 trivial)))

theorem z_5391 : le (tf [T, E, F, T, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, E, E, E, F, T, F] [([E, T, F, T, E, E, F, T, E, E, E, F, T, F], [E, T, F, T, E, F, E, T, E, E, E, F, T, F]), ([T, E, F, E, T, E, F, T, E, E, E, F, T, F], [T, F, E, E, T, E, F, T, E, E, E, F, T, F]), ([T, E, F, T, E, E, F, E, T, E, E, F, T, F], [T, F, E, T, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5383 (And.intro z_5389 (And.intro z_5390 trivial)))

theorem z_5392 : le (tf [T, E, E, T, F, E, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, E, E, T, F, E, F] [([E, T, E, T, F, E, F, T, E, E, T, F, E, F], [E, T, E, T, F, E, F, T, E, E, T, F, F, E]), ([T, E, E, E, F, T, F, T, E, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F]), ([T, E, E, T, F, E, F, E, T, E, T, F, E, F], [T, E, E, T, F, E, F, E, T, F, T, E, E, F]), ([T, E, E, T, F, E, F, T, E, E, E, F, T, F], [T, E, F, T, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2835 (And.intro z_5322 (And.intro z_5019 (And.intro z_5391 trivial))))

theorem z_5393 : le (tf [E, T, F, T, F, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, E, T, F, T, F] [([E, T, F, E, F, T, E, E, E, E, T, F, T, F], [E, T, F, E, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4239 trivial)

theorem z_5394 : le (tf [E, T, F, T, E, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, E, T, E, F, T, F] [([E, T, F, E, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F]), ([E, T, F, T, E, F, E, E, E, E, T, F, T, F], [E, T, F, T, F, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5238 (And.intro z_5393 trivial))

theorem z_5395 : le (tf [E, T, F, T, E, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, T, E, E, F, T, F] [([E, T, F, E, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F]), ([E, T, F, T, E, E, F, E, E, T, E, F, T, F], [E, T, F, T, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5252 (And.intro z_5394 trivial))

theorem z_5396 : le (tf [E, T, F, T, E, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, E, E, E, F, T, F] [([E, T, F, E, T, E, T, F, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, E, F, T, F]), ([E, T, F, T, E, E, E, F, T, E, E, F, T, F], [E, T, F, T, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5306 (And.intro z_5395 trivial))

theorem z_5397 : le (tf [T, E, F, T, E, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, E, F, E, E, F, T, F] [([E, T, F, T, E, E, T, E, F, E, E, F, T, F], [E, T, F, T, E, E, T, F, E, E, E, F, T, F]), ([T, E, F, E, T, E, T, E, F, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, E, F, T, F]), ([T, E, F, T, E, E, E, T, F, E, E, F, T, F], [T, E, F, T, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5396 (And.intro z_5313 (And.intro z_5391 trivial)))

theorem z_5398 : le (tf [T, E, E, T, F, E, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, E, F, E, T, F, E, F] [([E, T, E, T, F, E, T, E, F, E, T, F, E, F], [E, T, E, T, F, E, T, E, F, E, T, F, F, E]), ([T, E, E, E, F, T, T, E, F, E, T, F, E, F], [T, E, E, F, E, T, T, E, F, E, T, F, E, F]), ([T, E, E, T, F, E, E, T, F, E, T, F, E, F], [T, E, E, T, F, E, F, T, E, E, T, F, E, F]), ([T, E, E, T, F, E, T, E, F, E, E, F, T, F], [T, E, F, T, E, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2836 (And.intro z_5379 (And.intro z_5392 (And.intro z_5397 trivial))))

theorem z_5399 : le (tf [E, E, T, T, T, F, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, E, E, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5400 : le (tf [E, T, E, T, T, F, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, E, E, E, E, F, T, F] [([E, E, T, T, T, F, F, E, E, E, E, F, T, F], [E, E, T, T, T, F, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5399 trivial)

theorem z_5401 : le (tf [E, F, T, E, E, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, T, E, F, E, T, F] [([E, F, E, T, E, F, E, T, T, E, F, E, T, F], [F, E, E, T, E, F, E, T, T, E, F, E, T, F]), ([E, F, T, E, E, F, E, T, E, T, F, E, T, F], [E, F, T, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4171 (And.intro z_4155 trivial))

theorem z_5402 : le (tf [E, F, T, E, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, E, E, T, F, E, T, F] [([E, F, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, E, F, T, E, E, T, F, E, T, F]), ([E, F, T, E, E, F, E, T, E, T, F, E, T, F], [E, F, T, E, E, F, E, T, F, T, E, E, T, F]), ([E, F, T, E, E, F, T, E, E, E, F, T, T, F], [F, E, T, E, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5221 (And.intro z_4155 (And.intro z_5268 trivial)))

theorem z_5403 : le (tf [E, F, T, E, E, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, E, T, E, E, F, T, F] [([E, F, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, E, F, T, E, T, E, E, F, T, F]), ([E, F, T, E, E, F, E, T, T, E, E, F, T, F], [E, F, T, E, E, F, E, T, T, E, F, E, T, F]), ([E, F, T, E, E, F, T, E, E, T, E, F, T, F], [E, F, T, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5242 (And.intro z_5401 (And.intro z_5402 trivial)))

theorem z_5404 : le (tf [F, E, E, E, F, T, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, E, T, T, F, E, T, F] [([F, E, E, E, F, E, T, E, T, T, F, E, T, F], [F, E, E, F, E, E, T, E, T, T, F, E, T, F]), ([F, E, E, E, F, T, E, E, T, E, F, T, T, F], [F, E, E, F, E, T, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5353 (And.intro z_5345 trivial))

theorem z_5405 : le (tf [E, F, E, T, F, E, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, T, T, F, E, T, F] [([E, F, E, E, F, T, E, E, T, T, F, E, T, F], [F, E, E, E, F, T, E, E, T, T, F, E, T, F]), ([E, F, E, T, F, E, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5404 (And.intro z_5346 trivial))

theorem z_5406 : le (tf [F, E, T, E, F, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, T, F, T, T, F] [([F, E, E, T, F, E, E, E, E, T, F, T, T, F], [F, E, E, T, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4207 trivial)

theorem z_5407 : le (tf [F, E, T, E, E, F, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, E, F, T, T, F] [([F, E, E, T, E, F, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, E, F, T, T, F]), ([F, E, T, E, E, F, E, E, E, T, F, T, T, F], [F, E, T, E, F, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5346 (And.intro z_5406 trivial))

theorem z_5408 : le (tf [E, F, T, E, E, F, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, E, T, T, F, E, T, F] [([E, F, E, T, E, F, E, E, T, T, F, E, T, F], [E, F, E, T, F, E, E, E, T, T, F, E, T, F]), ([E, F, T, E, E, F, E, E, T, E, F, T, T, F], [F, E, T, E, E, F, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5405 (And.intro z_5407 trivial))

theorem z_5409 : le (tf [T, F, E, E, F, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, T, F, T, T, F] [([E, F, T, E, F, E, E, E, E, T, F, T, T, F], [F, E, T, E, F, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5406 trivial)

theorem z_5410 : le (tf [T, F, E, E, E, F, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, E, F, T, T, F] [([E, F, T, E, E, F, E, E, T, E, F, T, T, F], [F, E, T, E, E, F, E, E, T, E, F, T, T, F]), ([T, F, E, E, E, F, E, E, E, T, F, T, T, F], [T, F, E, E, F, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5407 (And.intro z_5409 trivial))

theorem z_5411 : le (tf [T, F, E, E, E, E, F, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, T, F, E, T, F] [([E, F, T, E, E, E, F, E, T, T, F, E, T, F], [E, F, T, E, E, F, E, E, T, T, F, E, T, F]), ([T, F, E, E, E, E, F, E, T, E, F, T, T, F], [T, F, E, E, E, F, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5408 (And.intro z_5410 trivial))

theorem z_5412 : le (tf [T, F, E, E, E, E, T, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, E, T, F, E, T, F] [([E, F, T, E, E, E, T, F, E, T, F, E, T, F], [E, F, T, E, E, F, T, E, E, T, F, E, T, F]), ([T, F, E, E, E, E, E, F, T, T, F, E, T, F], [T, F, E, E, E, E, F, E, T, T, F, E, T, F]), ([T, F, E, E, E, E, T, F, E, E, F, T, T, F], [T, F, E, E, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5402 (And.intro z_5411 (And.intro z_5271 trivial)))

theorem z_5413 : le (tf [T, F, E, E, E, E, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, T, E, E, F, T, F] [([E, F, T, E, E, E, T, F, T, E, E, F, T, F], [E, F, T, E, E, F, T, E, T, E, E, F, T, F]), ([T, F, E, E, E, E, T, F, E, T, E, F, T, F], [T, F, E, E, E, E, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5403 (And.intro z_5412 trivial))

theorem z_5414 : le (tf [F, E, T, F, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, F, T, T, T, F] [([F, E, E, F, T, E, E, E, E, F, T, T, T, F], [F, E, F, E, T, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5338 trivial)

theorem z_5415 : le (tf [F, E, T, E, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, F, E, T, T, F] [([F, E, E, T, F, E, E, E, T, F, E, T, T, F], [F, E, E, T, F, E, E, F, T, E, E, T, T, F]), ([F, E, T, E, F, E, E, E, E, F, T, T, T, F], [F, E, T, F, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4103 (And.intro z_5414 trivial))

theorem z_5416 : le (tf [F, E, T, E, E, F, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, F, T, E, T, F] [([F, E, E, T, E, F, E, E, T, F, T, E, T, F], [F, E, E, T, F, E, E, E, T, F, T, E, T, F]), ([F, E, T, E, E, F, E, E, T, F, E, T, T, F], [F, E, T, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4195 (And.intro z_5415 trivial))

theorem z_5417 : le (tf [F, E, T, E, E, F, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, E, T, F, T, F] [([F, E, E, T, E, F, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, E, T, E, E, T, F, T, F]), ([F, E, T, E, E, F, E, E, T, E, T, F, T, F], [F, E, T, E, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5365 (And.intro z_5416 trivial))

theorem z_5418 : le (tf [E, F, T, E, E, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, E, T, E, F, T, F] [([E, F, E, T, E, F, E, T, E, T, E, F, T, F], [E, F, E, T, F, E, E, T, E, T, E, F, T, F]), ([E, F, T, E, E, F, E, E, T, T, E, F, T, F], [E, F, T, E, E, F, E, E, T, T, F, E, T, F]), ([E, F, T, E, E, F, E, T, E, E, T, F, T, F], [F, E, T, E, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5366 (And.intro z_5408 (And.intro z_5417 trivial)))

theorem z_5419 : le (tf [F, E, T, E, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, E, T, F, T, F] [([F, E, E, T, E, T, F, E, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, F, T, E, T, F]), ([F, E, T, E, E, E, F, T, E, E, T, F, T, F], [F, E, T, E, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4210 (And.intro z_5417 trivial))

theorem z_5420 : le (tf [E, F, T, E, E, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, E, E, T, E, F, T, F] [([E, F, E, T, E, T, F, E, E, T, E, F, T, F], [E, F, E, T, F, T, E, E, E, T, E, F, T, F]), ([E, F, T, E, E, E, F, T, E, T, E, F, T, F], [E, F, T, E, E, F, E, T, E, T, E, F, T, F]), ([E, F, T, E, E, T, F, E, E, E, T, F, T, F], [F, E, T, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5368 (And.intro z_5418 (And.intro z_5419 trivial)))

theorem z_5421 : le (tf [T, F, E, F, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, E, F, T, T, T, F] [([E, F, T, F, E, E, E, E, E, F, T, T, T, F], [F, E, T, F, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5414 trivial)

theorem z_5422 : le (tf [T, F, E, E, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, E, T, T, F] [([E, F, T, E, F, E, E, E, T, F, E, T, T, F], [F, E, T, E, F, E, E, E, T, F, E, T, T, F]), ([T, F, E, E, F, E, E, E, E, F, T, T, T, F], [T, F, E, F, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5415 (And.intro z_5421 trivial))

theorem z_5423 : le (tf [T, F, E, E, E, F, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, F, T, E, T, F] [([E, F, T, E, E, F, E, E, T, F, T, E, T, F], [F, E, T, E, E, F, E, E, T, F, T, E, T, F]), ([T, F, E, E, E, F, E, E, T, F, E, T, T, F], [T, F, E, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5416 (And.intro z_5422 trivial))

theorem z_5424 : le (tf [T, F, E, E, E, F, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, E, T, F, T, F] [([E, F, T, E, E, F, E, T, E, E, T, F, T, F], [F, E, T, E, E, F, E, T, E, E, T, F, T, F]), ([T, F, E, E, E, F, E, E, T, E, T, F, T, F], [T, F, E, E, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5417 (And.intro z_5423 trivial))

theorem z_5425 : le (tf [T, F, E, E, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, E, T, F, T, F] [([E, F, T, E, E, T, F, E, E, E, T, F, T, F], [F, E, T, E, E, T, F, E, E, E, T, F, T, F]), ([T, F, E, E, E, E, F, T, E, E, T, F, T, F], [T, F, E, E, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5419 (And.intro z_5424 trivial))

theorem z_5426 : le (tf [T, F, E, E, E, T, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, T, E, F, T, F] [([E, F, T, E, E, T, E, F, E, T, E, F, T, F], [E, F, T, E, E, T, F, E, E, T, E, F, T, F]), ([T, F, E, E, E, E, T, F, E, T, E, F, T, F], [T, F, E, E, E, E, T, F, E, T, F, E, T, F]), ([T, F, E, E, E, T, E, F, E, E, T, F, T, F], [T, F, E, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5420 (And.intro z_5412 (And.intro z_5425 trivial)))

theorem z_5427 : le (tf [T, E, F, E, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, E, E, F, T, F] [([E, T, F, E, E, T, E, F, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, E, F, T, F]), ([T, E, F, E, E, E, T, F, T, E, E, F, T, F], [T, F, E, E, E, E, T, F, T, E, E, F, T, F]), ([T, E, F, E, E, T, E, F, E, T, E, F, T, F], [T, F, E, E, E, T, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5376 (And.intro z_5413 (And.intro z_5426 trivial)))

theorem z_5428 : le (tf [T, E, E, F, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, E, E, F, T, F] [([E, T, E, F, E, T, T, F, E, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, E, F, T, F]), ([T, E, E, F, E, T, E, F, T, E, E, F, T, F], [T, E, F, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5377 (And.intro z_5427 trivial))

theorem z_5429 : le (tf [E, F, T, E, T, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, E, T, E, F, T, F] [([E, F, E, T, T, F, E, E, E, T, E, F, T, F], [E, F, E, T, T, F, E, E, E, T, F, E, T, F]), ([E, F, T, E, E, F, T, E, E, T, E, F, T, F], [E, F, T, E, E, F, T, E, E, T, F, E, T, F]), ([E, F, T, E, T, F, E, E, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5223 (And.intro z_5402 (And.intro z_5276 trivial)))

theorem z_5430 : le (tf [E, F, T, T, E, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, E, E, T, F, T, F] [([E, F, T, E, T, F, E, E, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5276 trivial)

theorem z_5431 : le (tf [E, F, T, T, E, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, E, T, E, F, T, F] [([E, F, T, E, T, E, F, E, E, T, E, F, T, F], [E, F, T, E, T, F, E, E, E, T, E, F, T, F]), ([E, F, T, T, E, E, F, E, E, E, T, F, T, F], [E, F, T, T, E, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5429 (And.intro z_5430 trivial))

theorem z_5432 : le (tf [T, F, E, E, T, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, T, E, F, T, F] [([E, F, T, E, T, E, F, E, E, T, E, F, T, F], [E, F, T, E, T, F, E, E, E, T, E, F, T, F]), ([T, F, E, E, E, T, F, E, E, T, E, F, T, F], [T, F, E, E, E, T, F, E, E, T, F, E, T, F]), ([T, F, E, E, T, E, F, E, E, E, T, F, T, F], [T, F, E, E, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5429 (And.intro z_4168 (And.intro z_5278 trivial)))

theorem z_5433 : le (tf [T, F, E, T, E, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, E, T, F, T, F] [([E, F, T, T, E, E, F, E, E, E, T, F, T, F], [E, F, T, T, E, F, E, E, E, E, T, F, T, F]), ([T, F, E, E, T, E, F, E, E, E, T, F, T, F], [T, F, E, E, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5430 (And.intro z_5278 trivial))

theorem z_5434 : le (tf [T, F, E, T, E, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, E, T, E, F, T, F] [([E, F, T, T, E, E, E, F, E, T, E, F, T, F], [E, F, T, T, E, E, F, E, E, T, E, F, T, F]), ([T, F, E, E, T, E, E, F, E, T, E, F, T, F], [T, F, E, E, T, E, F, E, E, T, E, F, T, F]), ([T, F, E, T, E, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5431 (And.intro z_5432 (And.intro z_5433 trivial)))

theorem z_5435 : le (tf [T, E, F, T, E, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, F, T, E, E, F, T, F] [([E, T, F, T, E, E, E, F, T, E, E, F, T, F], [E, T, F, T, E, E, F, E, T, E, E, F, T, F]), ([T, E, F, E, T, E, E, F, T, E, E, F, T, F], [T, E, F, E, T, E, F, E, T, E, E, F, T, F]), ([T, E, F, T, E, E, E, F, E, T, E, F, T, F], [T, F, E, T, E, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5395 (And.intro z_5283 (And.intro z_5434 trivial)))

theorem z_5436 : le (tf [T, E, E, T, F, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, E, E, F, T, F] [([E, T, E, T, F, E, T, F, E, E, E, F, T, F], [E, T, F, T, E, E, T, F, E, E, E, F, T, F]), ([T, E, E, E, F, T, T, F, E, E, E, F, T, F], [T, E, E, F, E, T, T, F, E, E, E, F, T, F]), ([T, E, E, T, F, E, E, F, T, E, E, F, T, F], [T, E, F, T, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5396 (And.intro z_5428 (And.intro z_5435 trivial)))

theorem z_5437 : le (tf [T, E, E, T, T, F, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, E, F, E, E, E, F, T, F] [([E, T, E, T, T, F, E, F, E, E, E, F, T, F], [E, T, E, T, T, F, F, E, E, E, E, F, T, F]), ([T, E, E, T, E, F, T, F, E, E, E, F, T, F], [T, E, E, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5400 (And.intro z_5436 trivial))

theorem z_5438 : le (tf [T, E, E, T, T, F, E, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, E, E, F, E, T, F, E, F] [([E, T, E, T, T, F, E, E, F, E, T, F, E, F], [E, T, E, T, T, F, E, E, F, E, T, F, F, E]), ([T, E, E, T, E, F, T, E, F, E, T, F, E, F], [T, E, E, T, F, E, T, E, F, E, T, F, E, F]), ([T, E, E, T, T, F, E, E, F, E, E, F, T, F], [T, E, E, T, T, F, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2837 (And.intro z_5398 (And.intro z_5437 trivial)))

theorem z_5439 : le (tf [E, F, E, T, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, T, E, E, E, F, T, F] [([E, F, E, T, E, T, F, T, E, E, E, F, T, F], [E, F, E, T, F, T, E, T, E, E, E, F, T, F]), ([E, F, E, T, T, E, F, E, T, E, E, F, T, F], [E, F, E, T, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5317 (And.intro z_5243 trivial))

theorem z_5440 : le (tf [E, T, F, E, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, E, E, F, T, F] [([E, E, F, T, T, E, F, T, E, E, E, F, T, F], [E, F, E, T, T, E, F, T, E, E, E, F, T, F]), ([E, T, F, E, E, T, F, T, E, E, E, F, T, F], [E, T, F, E, F, T, E, T, E, E, E, F, T, F]), ([E, T, F, E, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5439 (And.intro z_5320 (And.intro z_5252 trivial)))

theorem z_5441 : le (tf [E, T, T, F, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, T, E, E, E, F, T, F] [([E, T, E, F, T, E, F, T, E, E, E, F, T, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F]), ([E, T, T, F, E, E, F, E, T, E, E, F, T, F], [E, T, T, F, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5440 (And.intro z_5258 trivial))

theorem z_5442 : le (tf [E, T, T, F, E, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, T, F, E, T, F, E, F] [([E, T, E, F, T, E, E, T, F, E, T, F, E, F], [E, T, E, F, T, E, E, T, F, E, T, F, F, E]), ([E, T, T, F, E, E, E, E, F, T, T, F, E, F], [E, T, T, F, E, E, E, E, F, T, T, F, F, E]), ([E, T, T, F, E, E, E, T, F, E, E, F, T, F], [E, T, T, F, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3834 (And.intro z_2851 (And.intro z_5441 trivial)))

theorem z_5443 : le (tf [E, F, E, T, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, E, T, T, F, E, F] [([E, F, E, E, T, T, F, E, E, T, T, F, E, F], [E, F, E, E, T, T, F, E, E, T, T, F, F, E]), ([E, F, E, T, E, E, F, T, E, T, T, F, E, F], [E, F, E, T, E, E, F, T, E, T, T, F, F, E]), ([E, F, E, T, E, T, F, E, E, T, E, F, T, F], [E, F, E, T, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2771 (And.intro z_2839 (And.intro z_5368 trivial)))

theorem z_5444 : le (tf [E, F, E, T, F, E, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, E, T, T, F, E, F] [([E, F, E, E, F, T, T, E, E, T, T, F, E, F], [E, F, E, E, F, T, T, E, E, T, T, F, F, E]), ([E, F, E, T, F, E, E, T, E, T, T, F, E, F], [E, F, E, T, F, E, E, T, E, T, T, F, F, E]), ([E, F, E, T, F, E, T, E, E, T, E, F, T, F], [E, F, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2842 (And.intro z_2844 (And.intro z_5227 trivial)))

theorem z_5445 : le (tf [E, F, T, E, E, F, E, T, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, E, T, T, F, F, E] [([E, F, E, T, E, F, E, T, E, T, T, F, F, E], [E, F, E, T, F, E, E, T, E, T, T, F, F, E]), ([E, F, T, E, E, F, E, E, T, T, T, F, F, E], [F, E, T, E, E, F, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2844 (And.intro z_5260 trivial))

theorem z_5446 : le (tf [E, F, T, E, E, F, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, E, E, T, T, F, E, F] [([E, F, E, T, E, F, T, E, E, T, T, F, E, F], [E, F, E, T, F, E, T, E, E, T, T, F, E, F]), ([E, F, T, E, E, F, E, T, E, T, T, F, E, F], [E, F, T, E, E, F, E, T, E, T, T, F, F, E]), ([E, F, T, E, E, F, T, E, E, T, E, F, T, F], [E, F, T, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5444 (And.intro z_5445 (And.intro z_5402 trivial)))

theorem z_5447 : le (tf [E, F, T, E, E, T, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, E, F, E, T, T, F, E, F] [([E, F, E, T, E, T, E, F, E, T, T, F, E, F], [E, F, E, T, E, T, F, E, E, T, T, F, E, F]), ([E, F, T, E, E, E, T, F, E, T, T, F, E, F], [E, F, T, E, E, F, T, E, E, T, T, F, E, F]), ([E, F, T, E, E, T, E, F, E, T, E, F, T, F], [E, F, T, E, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5443 (And.intro z_5446 (And.intro z_5420 trivial)))

theorem z_5448 : le (tf [F, E, T, E, E, F, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, T, E, F, T, F] [([F, E, E, T, E, F, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, E, F, T, F]), ([F, E, T, E, E, F, E, E, T, E, T, F, T, F], [F, E, T, E, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5364 (And.intro z_5416 trivial))

theorem z_5449 : le (tf [F, E, T, E, E, E, F, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, T, T, T, F, E, F] [([F, E, E, T, E, E, F, E, T, T, T, F, E, F], [F, E, E, T, E, E, F, E, T, T, T, F, F, E]), ([F, E, T, E, E, E, F, E, T, T, E, F, T, F], [F, E, T, E, E, F, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2838 (And.intro z_5448 trivial))

theorem z_5450 : le (tf [T, F, E, E, E, E, F, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, T, T, F, E, F] [([E, F, T, E, E, E, F, E, T, T, T, F, E, F], [F, E, T, E, E, E, F, E, T, T, T, F, E, F]), ([T, F, E, E, E, E, F, E, T, T, E, F, T, F], [T, F, E, E, E, E, F, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5449 (And.intro z_5411 trivial))

theorem z_5451 : le (tf [T, F, E, E, E, E, T, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, E, T, T, F, E, F] [([E, F, T, E, E, E, T, F, E, T, T, F, E, F], [E, F, T, E, E, F, T, E, E, T, T, F, E, F]), ([T, F, E, E, E, E, E, F, T, T, T, F, E, F], [T, F, E, E, E, E, F, E, T, T, T, F, E, F]), ([T, F, E, E, E, E, T, F, E, T, E, F, T, F], [T, F, E, E, E, E, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5446 (And.intro z_5450 (And.intro z_5412 trivial)))

theorem z_5452 : le (tf [T, F, E, E, E, T, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, F, T, T, F, E, F] [([E, F, T, E, E, T, E, E, F, T, T, F, E, F], [E, F, T, E, E, T, E, F, E, T, T, F, E, F]), ([T, F, E, E, E, E, T, E, F, T, T, F, E, F], [T, F, E, E, E, E, T, F, E, T, T, F, E, F]), ([T, F, E, E, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, E, T, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5447 (And.intro z_5451 (And.intro z_5426 trivial)))

theorem z_5453 : le (tf [F, E, E, T, T, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, F, E, E, E, T, F, T, F] [([F, E, E, T, E, T, F, E, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4210 trivial)

theorem z_5454 : le (tf [F, E, E, T, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, F, E, T, E, F, T, F] [([F, E, E, T, E, T, E, F, E, T, E, F, T, F], [F, E, E, T, E, T, E, F, E, T, F, E, T, F]), ([F, E, E, T, T, E, E, F, E, E, T, F, T, F], [F, E, E, T, T, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5349 (And.intro z_5453 trivial))

theorem z_5455 : le (tf [F, E, T, E, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, F, E, E, T, F, T, F] [([F, E, E, T, T, E, E, F, E, E, T, F, T, F], [F, E, E, T, T, E, F, E, E, E, T, F, T, F]), ([F, E, T, E, E, T, E, F, E, E, T, F, T, F], [F, E, T, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5453 (And.intro z_5419 trivial))

theorem z_5456 : le (tf [E, F, T, E, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, E, F, E, T, E, F, T, F] [([E, F, E, T, T, E, E, F, E, T, E, F, T, F], [F, E, E, T, T, E, E, F, E, T, E, F, T, F]), ([E, F, T, E, E, T, E, F, E, T, E, F, T, F], [E, F, T, E, E, T, F, E, E, T, E, F, T, F]), ([E, F, T, E, T, E, E, F, E, E, T, F, T, F], [F, E, T, E, T, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5454 (And.intro z_5420 (And.intro z_5455 trivial)))

theorem z_5457 : le (tf [T, F, E, E, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, E, E, T, F, T, F] [([E, F, T, E, T, E, E, F, E, E, T, F, T, F], [F, E, T, E, T, E, E, F, E, E, T, F, T, F]), ([T, F, E, E, E, T, E, F, E, E, T, F, T, F], [T, F, E, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5455 (And.intro z_5425 trivial))

theorem z_5458 : le (tf [T, F, E, E, T, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, F, T, E, F, T, F] [([E, F, T, E, T, E, E, E, F, T, E, F, T, F], [E, F, T, E, T, E, E, F, E, T, E, F, T, F]), ([T, F, E, E, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, E, T, E, F, E, T, E, F, T, F]), ([T, F, E, E, T, E, E, E, F, E, T, F, T, F], [T, F, E, E, T, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5456 (And.intro z_5426 (And.intro z_5457 trivial)))

theorem z_5459 : le (tf [T, E, F, E, T, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, F, T, T, F, E, F] [([E, T, F, E, T, E, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, E, E, F, T, T, F, F, E]), ([T, E, F, E, E, T, E, E, F, T, T, F, E, F], [T, F, E, E, E, T, E, E, F, T, T, F, E, F]), ([T, E, F, E, T, E, E, E, F, T, E, F, T, F], [T, F, E, E, T, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2850 (And.intro z_5452 (And.intro z_5458 trivial)))

theorem z_5460 : le (tf [T, E, F, E, T, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, T, F, E, E, F, T, F] [([E, T, F, E, T, E, E, T, F, E, E, F, T, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F]), ([T, E, F, E, E, T, E, T, F, E, E, F, T, F], [T, E, F, E, E, T, F, T, E, E, E, F, T, F]), ([T, E, F, E, T, E, E, E, F, T, E, F, T, F], [T, F, E, E, T, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5440 (And.intro z_5321 (And.intro z_5458 trivial)))

theorem z_5461 : le (tf [T, E, E, F, T, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, T, F, E, T, F, E, F] [([E, T, E, F, T, E, E, T, F, E, T, F, E, F], [E, T, E, F, T, E, E, T, F, E, T, F, F, E]), ([T, E, E, F, E, T, E, T, F, E, T, F, E, F], [T, E, E, F, E, T, F, T, E, E, T, F, E, F]), ([T, E, E, F, T, E, E, E, F, T, T, F, E, F], [T, E, F, E, T, E, E, E, F, T, T, F, E, F]), ([T, E, E, F, T, E, E, T, F, E, E, F, T, F], [T, E, F, E, T, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3834 (And.intro z_5322 (And.intro z_5459 (And.intro z_5460 trivial))))

theorem z_5462 : le (tf [E, F, T, T, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, T, E, E, E, F, T, F] [([E, F, T, E, T, E, F, T, E, E, E, F, T, F], [E, F, T, E, T, F, E, T, E, E, E, F, T, F]), ([E, F, T, T, E, E, F, E, T, E, E, F, T, F], [E, F, T, T, E, E, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5385 (And.intro z_4190 trivial))

theorem z_5463 : le (tf [T, F, E, T, E, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, T, F, E, E, F, T, F] [([E, F, T, T, E, E, E, T, F, E, E, F, T, F], [E, F, T, T, E, E, F, T, E, E, E, F, T, F]), ([T, F, E, E, T, E, E, T, F, E, E, F, T, F], [T, F, E, E, T, E, F, T, E, E, E, F, T, F]), ([T, F, E, T, E, E, E, E, F, T, E, F, T, F], [T, F, E, T, E, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5462 (And.intro z_5389 (And.intro z_5434 trivial)))

theorem z_5464 : le (tf [T, F, T, E, E, E, E, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, T, E, F, E, F, T, F] [([T, F, E, T, E, E, E, T, E, F, E, F, T, F], [T, F, E, T, E, E, E, T, F, E, E, F, T, F]), ([T, F, T, E, E, E, E, E, T, F, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5463 (And.intro z_5290 trivial))

theorem z_5465 : le (tf [T, E, T, F, E, E, E, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, E, F, T, F, E, F] [([E, T, T, F, E, E, E, T, E, F, T, F, E, F], [E, T, T, F, E, E, E, T, F, E, T, F, E, F]), ([T, E, E, F, T, E, E, T, E, F, T, F, E, F], [T, E, E, F, T, E, E, T, F, E, T, F, E, F]), ([T, E, T, F, E, E, E, E, T, F, T, F, E, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F]), ([T, E, T, F, E, E, E, T, E, F, E, F, T, F], [T, F, T, E, E, E, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5442 (And.intro z_5461 (And.intro z_5291 (And.intro z_5464 trivial))))

theorem z_5466 : le (tf [E, F, E, T, T, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, E, F, E, E, F, T, F] [([E, F, E, T, E, T, T, E, F, E, E, F, T, F], [E, F, E, T, E, T, T, F, E, E, E, F, T, F]), ([E, F, E, T, T, E, E, T, F, E, E, F, T, F], [E, F, E, T, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5351 (And.intro z_5439 trivial))

theorem z_5467 : le (tf [E, T, F, E, T, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, F, E, E, F, T, F] [([E, E, F, T, T, E, T, E, F, E, E, F, T, F], [E, F, E, T, T, E, T, E, F, E, E, F, T, F]), ([E, T, F, E, E, T, T, E, F, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, E, F, T, F]), ([E, T, F, E, T, E, E, T, F, E, E, F, T, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5466 (And.intro z_5377 (And.intro z_5440 trivial)))

theorem z_5468 : le (tf [E, T, T, F, E, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, E, F, E, E, F, T, F] [([E, T, E, F, T, E, T, E, F, E, E, F, T, F], [E, T, F, E, T, E, T, E, F, E, E, F, T, F]), ([E, T, T, F, E, E, E, T, F, E, E, F, T, F], [E, T, T, F, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5467 (And.intro z_5441 trivial))

theorem z_5469 : le (tf [T, E, F, E, T, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, E, E, F, E, F, T, F] [([E, T, F, E, T, E, T, E, E, F, E, F, T, F], [E, T, F, E, T, E, T, E, F, E, E, F, T, F]), ([T, E, F, E, E, T, T, E, E, F, E, F, T, F], [T, E, F, E, E, T, T, E, F, E, E, F, T, F]), ([T, E, F, E, T, E, E, T, E, F, E, F, T, F], [T, E, F, E, T, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5467 (And.intro z_5378 (And.intro z_5460 trivial)))

theorem z_5470 : le (tf [T, E, T, F, E, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, E, F, E, F, T, F] [([E, T, T, F, E, E, T, E, E, F, E, F, T, F], [E, T, T, F, E, E, T, E, F, E, E, F, T, F]), ([T, E, E, F, T, E, T, E, E, F, E, F, T, F], [T, E, F, E, T, E, T, E, E, F, E, F, T, F]), ([T, E, T, F, E, E, E, T, E, F, E, F, T, F], [T, F, T, E, E, E, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5468 (And.intro z_5469 (And.intro z_5464 trivial)))

theorem z_5471 : le (tf [T, E, T, E, F, E, T, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, T, E, E, F, T, F, E, F] [([E, T, T, E, F, E, T, E, E, F, T, F, E, F], [E, T, T, E, F, E, T, E, E, F, T, F, F, E]), ([T, E, E, T, F, E, T, E, E, F, T, F, E, F], [T, E, E, T, F, E, T, E, F, E, T, F, E, F]), ([T, E, T, E, F, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F]), ([T, E, T, E, F, E, T, E, E, F, E, F, T, F], [T, E, T, F, E, E, T, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2853 (And.intro z_5398 (And.intro z_5465 (And.intro z_5470 trivial))))

theorem z_5472 : le (tf [E, F, E, T, T, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, E, E, F, T, F] [([E, F, E, T, T, E, T, F, E, E, E, F, T, F], [E, F, E, T, T, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5295 trivial)

theorem z_5473 : le (tf [E, T, F, E, T, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, E, E, F, T, F] [([E, E, F, T, T, T, E, F, E, E, E, F, T, F], [E, F, E, T, T, T, E, F, E, E, E, F, T, F]), ([E, T, F, E, T, E, T, F, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5472 (And.intro z_5306 trivial))

theorem z_5474 : le (tf [E, T, T, F, E, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, F, E, E, E, F, T, F] [([E, T, E, F, T, T, E, F, E, E, E, F, T, F], [E, T, F, E, T, T, E, F, E, E, E, F, T, F]), ([E, T, T, F, E, E, T, F, E, E, E, F, T, F], [E, T, T, F, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5473 (And.intro z_5312 trivial))

theorem z_5475 : le (tf [E, T, T, F, T, E, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, E, E, F, E, E, F, T, F] [([E, T, T, F, E, T, E, E, F, E, E, F, T, F], [E, T, T, F, E, T, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5474 trivial)

theorem z_5476 : le (tf [F, E, E, T, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, E, E, E, E, F, T, F] [([F, E, E, T, T, E, F, T, E, E, E, F, T, F], [F, E, E, T, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5294 trivial)

theorem z_5477 : le (tf [E, F, T, E, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, E, E, E, E, F, T, F] [([E, F, E, T, T, T, F, E, E, E, E, F, T, F], [F, E, E, T, T, T, F, E, E, E, E, F, T, F]), ([E, F, T, E, T, E, F, T, E, E, E, F, T, F], [E, F, T, E, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5476 (And.intro z_5385 trivial))

theorem z_5478 : le (tf [E, F, T, T, E, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, T, E, E, E, E, F, T, F] [([E, F, T, E, T, F, T, E, E, E, E, F, T, F], [E, F, T, E, T, F, T, E, E, E, F, E, T, F]), ([E, F, T, T, E, F, E, T, E, E, E, F, T, F], [E, F, T, T, E, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4137 (And.intro z_4918 trivial))

theorem z_5479 : le (tf [E, F, T, T, E, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, T, E, F, E, E, E, F, T, F] [([E, F, T, E, T, T, E, F, E, E, E, F, T, F], [E, F, T, E, T, T, F, E, E, E, E, F, T, F]), ([E, F, T, T, E, E, T, F, E, E, E, F, T, F], [E, F, T, T, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5477 (And.intro z_5478 trivial))

theorem z_5480 : le (tf [T, F, E, E, T, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, E, F, E, E, E, F, T, F] [([E, F, T, E, T, T, E, F, E, E, E, F, T, F], [E, F, T, E, T, T, F, E, E, E, E, F, T, F]), ([T, F, E, E, T, E, T, F, E, E, E, F, T, F], [T, F, E, E, T, E, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5477 (And.intro z_4138 trivial))

theorem z_5481 : le (tf [T, F, E, T, E, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, T, F, E, E, E, F, T, F] [([E, F, T, T, E, E, T, F, E, E, E, F, T, F], [E, F, T, T, E, F, T, E, E, E, E, F, T, F]), ([T, F, E, E, T, E, T, F, E, E, E, F, T, F], [T, F, E, E, T, E, T, F, E, E, F, E, T, F]), ([T, F, E, T, E, E, E, F, T, E, E, F, T, F], [T, F, E, T, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5478 (And.intro z_4138 (And.intro z_5390 trivial)))

theorem z_5482 : le (tf [T, F, E, T, E, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, E, E, F, E, E, F, T, F] [([E, F, T, T, E, T, E, E, F, E, E, F, T, F], [E, F, T, T, E, T, E, F, E, E, E, F, T, F]), ([T, F, E, E, T, T, E, E, F, E, E, F, T, F], [T, F, E, E, T, T, E, F, E, E, E, F, T, F]), ([T, F, E, T, E, E, T, E, F, E, E, F, T, F], [T, F, E, T, E, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5479 (And.intro z_5480 (And.intro z_5481 trivial)))

theorem z_5483 : le (tf [E, F, T, T, F, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, F, T, E, E, T, F] [([E, F, T, E, F, T, E, E, F, T, E, E, T, F], [E, F, T, F, E, T, E, E, F, T, E, E, T, F]), ([E, F, T, T, F, E, E, E, F, E, T, E, T, F], [E, F, T, T, F, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3973 (And.intro z_4374 trivial))

theorem z_5484 : le (tf [E, F, T, T, F, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, T, E, F, E, T, F] [([E, F, T, E, F, T, E, E, T, E, F, E, T, F], [E, F, T, F, E, T, E, E, T, E, F, E, T, F]), ([E, F, T, T, F, E, E, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3978 (And.intro z_5483 trivial))

theorem z_5485 : le (tf [T, F, F, T, E, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, E, E, F, T, T, F] [([T, F, F, E, T, E, E, E, E, E, F, T, T, F], [T, F, F, E, T, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4892 trivial)

theorem z_5486 : le (tf [T, F, E, T, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, T, F, E, T, F] [([E, F, T, T, F, E, E, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, F, T, E, E, T, F]), ([T, F, E, E, F, T, E, E, E, T, F, E, T, F], [T, F, E, F, E, T, E, E, E, T, F, E, T, F]), ([T, F, E, T, F, E, E, E, E, E, F, T, T, F], [T, F, F, T, E, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5483 (And.intro z_3975 (And.intro z_5485 trivial)))

theorem z_5487 : le (tf [T, F, E, T, F, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, T, E, E, F, T, F] [([E, F, T, T, F, E, E, E, T, E, E, F, T, F], [E, F, T, T, F, E, E, E, T, E, F, E, T, F]), ([T, F, E, E, F, T, E, E, T, E, E, F, T, F], [T, F, E, E, F, T, E, E, T, E, F, E, T, F]), ([T, F, E, T, F, E, E, E, E, T, E, F, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5484 (And.intro z_3979 (And.intro z_5486 trivial)))

theorem z_5488 : le (tf [T, F, E, T, E, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, T, E, E, E, F, T, F] [([E, F, T, T, E, F, E, T, E, E, E, F, T, F], [E, F, T, T, E, F, E, T, E, E, F, E, T, F]), ([T, F, E, E, T, F, E, T, E, E, E, F, T, F], [T, F, E, E, T, F, E, T, E, E, F, E, T, F]), ([T, F, E, T, E, F, E, E, T, E, E, F, T, F], [T, F, E, T, F, E, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4918 (And.intro z_4895 (And.intro z_5487 trivial)))

theorem z_5489 : le (tf [T, F, F, E, T, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, E, T, F, T, F] [([T, F, F, E, E, T, E, E, E, E, T, F, T, F], [T, F, F, E, E, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4606 trivial)

theorem z_5490 : le (tf [T, F, T, F, E, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, E, E, T, F, T, F] [([T, F, E, F, T, E, E, E, E, E, T, F, T, F], [T, F, F, E, T, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5489 trivial)

theorem z_5491 : le (tf [T, F, T, E, F, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, E, T, E, F, T, F] [([T, F, E, T, F, E, E, E, E, T, E, F, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F]), ([T, F, T, E, F, E, E, E, E, E, T, F, T, F], [T, F, T, F, E, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5486 (And.intro z_5490 trivial))

theorem z_5492 : le (tf [T, F, T, E, E, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, E, E, T, E, E, F, T, F] [([T, F, E, T, E, F, E, E, T, E, E, F, T, F], [T, F, E, T, F, E, E, E, T, E, E, F, T, F]), ([T, F, T, E, E, F, E, E, E, T, E, F, T, F], [T, F, T, E, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5487 (And.intro z_5491 trivial))

theorem z_5493 : le (tf [T, F, T, E, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, T, E, E, E, F, T, F] [([T, F, E, T, E, E, F, T, E, E, E, F, T, F], [T, F, E, T, E, F, E, T, E, E, E, F, T, F]), ([T, F, T, E, E, E, F, E, T, E, E, F, T, F], [T, F, T, E, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5488 (And.intro z_5492 trivial))

theorem z_5494 : le (tf [T, F, T, E, E, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, T, E, F, E, E, F, T, F] [([T, F, E, T, E, E, T, E, F, E, E, F, T, F], [T, F, E, T, E, E, T, F, E, E, E, F, T, F]), ([T, F, T, E, E, E, E, T, F, E, E, F, T, F], [T, F, T, E, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5481 (And.intro z_5493 trivial))

theorem z_5495 : le (tf [T, F, T, E, E, T, E, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, E, E, E, F, E, F, T, F] [([T, F, E, T, E, T, E, E, E, F, E, F, T, F], [T, F, E, T, E, T, E, E, F, E, E, F, T, F]), ([T, F, T, E, E, E, T, E, E, F, E, F, T, F], [T, F, T, E, E, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5482 (And.intro z_5494 trivial))

theorem z_5496 : le (tf [T, E, T, F, T, E, E, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, E, E, F, E, F, T, F] [([E, T, T, F, T, E, E, E, E, F, E, F, T, F], [E, T, T, F, T, E, E, E, F, E, E, F, T, F]), ([T, E, T, F, E, T, E, E, E, F, E, F, T, F], [T, F, T, E, E, T, E, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5475 (And.intro z_5495 trivial))

theorem z_5497 : le (tf [T, E, T, E, T, F, E, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, T, F, E, E, E, F, T, F, E, F] [([E, T, T, E, T, F, E, E, E, F, T, F, E, F], [E, T, T, E, T, F, E, E, E, F, T, F, F, E]), ([T, E, E, T, T, F, E, E, E, F, T, F, E, F], [T, E, E, T, T, F, E, E, F, E, T, F, E, F]), ([T, E, T, E, E, F, T, E, E, F, T, F, E, F], [T, E, T, E, F, E, T, E, E, F, T, F, E, F]), ([T, E, T, E, T, F, E, E, E, F, E, F, T, F], [T, E, T, F, T, E, E, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2854 (And.intro z_5438 (And.intro z_5471 (And.intro z_5496 trivial))))

theorem z_5498 : le (tf [E, T, T, F, E, F, E, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, F, E, T, F, E, E] [([E, T, E, F, T, F, E, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E]), ([E, T, T, F, E, F, E, E, F, T, T, F, E, E], [E, T, T, F, F, E, E, E, F, T, T, F, E, E]), ([E, T, T, F, E, F, E, T, F, E, E, F, T, E], [E, T, T, F, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1508 (And.intro z_2896 (And.intro z_2878 trivial)))

theorem z_5499 : le (tf [E, T, T, F, E, T, F, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, F, E, T, F, E, E] [([E, T, E, F, T, T, F, E, F, E, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E]), ([E, T, T, F, E, E, F, T, F, E, T, F, E, E], [E, T, T, F, E, F, E, T, F, E, T, F, E, E]), ([E, T, T, F, E, T, F, E, F, E, E, F, T, E], [E, T, T, F, E, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1515 (And.intro z_5498 (And.intro z_2917 trivial)))

theorem z_5500 : le (tf [E, T, T, F, E, T, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, T, F, E, F, E, E] [([E, T, E, F, T, T, F, E, T, F, E, F, E, E], [E, T, F, E, T, T, F, E, T, F, E, F, E, E]), ([E, T, T, F, E, E, F, T, T, F, E, F, E, E], [E, T, T, F, E, E, F, T, T, F, F, E, E, E]), ([E, T, T, F, E, T, F, E, E, F, T, F, E, E], [E, T, T, F, E, T, F, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1516 (And.intro z_2857 (And.intro z_5499 trivial)))

theorem z_5501 : le (tf [T, F, E, E, F, E, E, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, T, F, E, E] [([E, F, T, E, F, E, E, T, F, T, T, F, E, E], [E, F, T, F, E, E, E, T, F, T, T, F, E, E]), ([T, F, E, E, F, E, E, T, F, T, E, F, T, E], [T, F, E, F, E, E, E, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_825 (And.intro z_4347 trivial))

theorem z_5502 : le (tf [T, F, E, E, E, F, T, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, T, F, E, E] [([E, F, T, E, E, F, T, E, F, T, T, F, E, E], [E, F, T, E, F, E, T, E, F, T, T, F, E, E]), ([T, F, E, E, E, F, E, T, F, T, T, F, E, E], [T, F, E, E, F, E, E, T, F, T, T, F, E, E]), ([T, F, E, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, F, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_834 (And.intro z_5501 (And.intro z_4348 trivial)))

theorem z_5503 : le (tf [T, E, F, E, E, F, T, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, T, F, E, E] [([E, T, F, E, E, F, T, T, F, E, T, F, E, E], [E, T, F, E, F, E, T, T, F, E, T, F, E, E]), ([T, E, F, E, E, F, T, E, F, T, T, F, E, E], [T, F, E, E, E, F, T, E, F, T, T, F, E, E]), ([T, E, F, E, E, F, T, T, F, E, E, F, T, E], [T, F, E, E, E, F, T, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1463 (And.intro z_5502 (And.intro z_4927 trivial)))

theorem z_5504 : le (tf [T, E, F, E, E, F, T, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, T, F, E, F, E, E] [([E, T, F, E, E, F, T, T, T, F, E, F, E, E], [E, T, F, E, F, E, T, T, T, F, E, F, E, E]), ([T, E, F, E, E, F, T, T, E, F, T, F, E, E], [T, E, F, E, E, F, T, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1464 (And.intro z_5503 trivial))

theorem z_5505 : le (tf [T, E, F, E, T, F, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, T, F, E, E] [([E, T, F, E, T, F, E, E, F, T, T, F, E, E], [E, T, F, E, T, F, E, F, E, T, T, F, E, E]), ([T, E, F, E, E, F, T, E, F, T, T, F, E, E], [T, F, E, E, E, F, T, E, F, T, T, F, E, E]), ([T, E, F, E, T, F, E, E, F, T, E, F, T, E], [T, F, E, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1497 (And.intro z_5502 (And.intro z_4372 trivial)))

theorem z_5506 : le (tf [T, E, E, F, T, F, E, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, T, F, E, E] [([E, T, E, F, T, F, E, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E]), ([T, E, E, F, E, F, T, T, F, E, T, F, E, E], [T, E, F, E, E, F, T, T, F, E, T, F, E, E]), ([T, E, E, F, T, F, E, E, F, T, T, F, E, E], [T, E, F, E, T, F, E, E, F, T, T, F, E, E]), ([T, E, E, F, T, F, E, T, F, E, E, F, T, E], [T, E, F, E, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1508 (And.intro z_5503 (And.intro z_5505 (And.intro z_4928 trivial))))

theorem z_5507 : le (tf [T, E, E, F, T, F, E, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, T, F, E, F, E, E] [([E, T, E, F, T, F, E, T, T, F, E, F, E, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, E, F, T, T, T, F, E, F, E, E], [T, E, F, E, E, F, T, T, T, F, E, F, E, E]), ([T, E, E, F, T, F, E, T, E, F, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1509 (And.intro z_5504 (And.intro z_5506 trivial)))

theorem z_5508 : le (tf [F, E, T, E, T, T, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, T, F, E, F, E, E, F, E, T] [([F, E, E, T, T, T, F, E, F, E, E, F, E, T], [F, E, E, T, T, T, F, F, E, E, E, F, E, T]), ([F, E, T, E, T, E, F, T, F, E, E, F, E, T], [F, E, T, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1429 (And.intro z_866 trivial))

theorem z_5509 : le (tf [T, F, E, E, T, T, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, E, F, E, E, F, E, T] [([E, F, T, E, T, T, F, E, F, E, E, F, E, T], [F, E, T, E, T, T, F, E, F, E, E, F, E, T]), ([T, F, E, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5508 (And.intro z_4391 trivial))

theorem z_5510 : le (tf [T, E, F, E, T, T, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, F, E, E, F, T, E] [([E, T, F, E, T, T, F, E, F, E, E, F, T, E], [E, T, F, E, T, T, F, F, E, E, E, F, T, E]), ([T, E, F, E, T, E, F, T, F, E, E, F, T, E], [T, F, E, E, T, E, F, T, F, E, E, F, T, E]), ([T, E, F, E, T, T, F, E, F, E, E, F, E, T], [T, F, E, E, T, T, F, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1514 (And.intro z_4392 (And.intro z_5509 trivial)))

theorem z_5511 : le (tf [T, E, E, F, T, T, F, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, F, E, T, F, E, E] [([E, T, E, F, T, T, F, E, F, E, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E]), ([T, E, E, F, T, E, F, T, F, E, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E]), ([T, E, E, F, T, T, F, E, F, E, E, F, T, E], [T, E, F, E, T, T, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1515 (And.intro z_5506 (And.intro z_5510 trivial)))

theorem z_5512 : le (tf [T, E, E, F, T, T, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, T, F, E, F, E, E] [([E, T, E, F, T, T, F, E, T, F, E, F, E, E], [E, T, F, E, T, T, F, E, T, F, E, F, E, E]), ([T, E, E, F, T, E, F, T, T, F, E, F, E, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, T, T, F, E, E, F, T, F, E, E], [T, E, E, F, T, T, F, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1516 (And.intro z_5507 (And.intro z_5511 trivial)))

theorem z_5513 : le (tf [E, T, T, F, F, E, E, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, T, F, E, E, F, E] [([E, T, T, F, F, E, E, T, E, F, T, E, F, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2879 trivial)

theorem z_5514 : le (tf [F, E, T, T, F, F, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, F, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5515 : le (tf [F, E, T, T, F, F, E, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, F, E, E, T, E, T] [([F, E, T, T, F, F, E, E, F, E, E, E, T, T], [F, E, T, T, F, F, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5514 trivial)

theorem z_5516 : le (tf [F, E, T, T, F, F, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, F, T, E, E, T] [([F, E, T, T, F, F, E, E, E, F, E, T, E, T], [F, E, T, T, F, F, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5515 trivial)

theorem z_5517 : le (tf [F, E, T, T, F, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, E, T, F, T, E] [([F, E, T, T, F, F, E, E, E, E, T, F, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5516 trivial)

theorem z_5518 : le (tf [T, F, F, F, E, E, F, E, E, E, T, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, F, E, E, E, T, T, E, T] [([T, F, F, F, E, E, F, E, E, E, T, E, T, T], [T, F, F, F, E, F, E, E, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4315 trivial)

theorem z_5519 : le (tf [T, F, F, F, E, E, E, F, E, T, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, T, E, T, E, T] [([T, F, F, F, E, E, E, F, E, E, T, T, E, T], [T, F, F, F, E, E, F, E, E, E, T, T, E, T]), ([T, F, F, F, E, E, E, F, E, T, E, E, T, T], [T, F, F, F, E, E, F, E, E, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5518 (And.intro z_4316 trivial))

theorem z_5520 : le (tf [T, F, F, E, F, E, E, F, T, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, F, T, E, E, T, E, T] [([T, F, F, E, F, E, E, F, E, T, E, T, E, T], [T, F, F, F, E, E, E, F, E, T, E, T, E, T]), ([T, F, F, E, F, E, E, F, T, E, E, E, T, T], [T, F, F, F, E, E, E, F, T, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5519 (And.intro z_4317 trivial))

theorem z_5521 : le (tf [T, F, F, E, F, E, T, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, F, E, E, E, E, T, T] [([T, F, F, E, F, E, E, F, T, E, E, E, T, T], [T, F, F, F, E, E, E, F, T, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4317 trivial)

theorem z_5522 : le (tf [T, F, F, E, E, F, T, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, F, E, E, E, T, E, T] [([T, F, F, E, E, F, E, F, T, E, E, T, E, T], [T, F, F, E, F, E, E, F, T, E, E, T, E, T]), ([T, F, F, E, E, F, T, F, E, E, E, E, T, T], [T, F, F, E, F, E, T, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5520 (And.intro z_5521 trivial))

theorem z_5523 : le (tf [T, F, F, E, T, F, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, F, E, E, E, E, T, T] [([T, F, F, E, E, F, T, F, E, E, E, E, T, T], [T, F, F, E, F, E, T, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5521 trivial)

theorem z_5524 : le (tf [T, F, F, E, T, F, E, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, F, E, E, T, E, T] [([T, F, F, E, E, F, T, E, F, E, E, T, E, T], [T, F, F, E, E, F, T, F, E, E, E, T, E, T]), ([T, F, F, E, T, F, E, E, F, E, E, E, T, T], [T, F, F, E, T, F, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5522 (And.intro z_5523 trivial))

theorem z_5525 : le (tf [T, F, F, E, F, T, E, E, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, F, E, E, E, T, T] [([T, F, F, E, F, E, T, E, F, E, E, E, T, T], [T, F, F, E, F, E, T, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5521 trivial)

theorem z_5526 : le (tf [T, F, F, T, F, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, F, E, E, E, E, F, E, E, T, T] [([T, F, F, E, F, T, E, E, E, F, E, E, T, T], [T, F, F, E, F, T, E, E, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5525 trivial)

theorem z_5527 : le (tf [T, F, F, T, E, F, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, E, E, F, E, T, E, T] [([T, F, F, E, T, F, E, E, E, F, E, T, E, T], [T, F, F, E, T, F, E, E, F, E, E, T, E, T]), ([T, F, F, T, E, F, E, E, E, F, E, E, T, T], [T, F, F, T, F, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5524 (And.intro z_5526 trivial))

theorem z_5528 : le (tf [T, F, E, T, F, F, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, E, F, T, E, E, T] [([E, F, T, T, F, F, E, E, E, F, T, E, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, E, T]), ([T, F, E, T, F, F, E, E, E, F, E, T, E, T], [T, F, F, T, E, F, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5516 (And.intro z_5527 trivial))

theorem z_5529 : le (tf [T, F, E, T, F, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, E, E, T, F, T, E] [([E, F, T, T, F, F, E, E, E, E, T, F, T, E], [F, E, T, T, F, F, E, E, E, E, T, F, T, E]), ([T, F, E, T, F, F, E, E, E, E, T, F, E, T], [T, F, E, T, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5517 (And.intro z_5528 trivial))

theorem z_5530 : le (tf [T, F, F, F, E, E, E, T, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, T, E, F, E, E, T, T] [([T, F, F, F, E, E, E, E, T, F, E, E, T, T], [T, F, F, F, E, E, E, F, T, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4317 trivial)

theorem z_5531 : le (tf [T, F, F, E, F, E, E, T, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, F, E, T, E, T] [([T, F, F, E, F, E, E, E, T, F, E, T, E, T], [T, F, F, F, E, E, E, E, T, F, E, T, E, T]), ([T, F, F, E, F, E, E, T, E, F, E, E, T, T], [T, F, F, F, E, E, E, T, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4318 (And.intro z_5530 trivial))

theorem z_5532 : le (tf [T, F, F, E, E, F, E, T, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, F, T, E, E, T] [([T, F, F, E, E, F, E, E, T, F, T, E, E, T], [T, F, F, E, F, E, E, E, T, F, T, E, E, T]), ([T, F, F, E, E, F, E, T, E, F, E, T, E, T], [T, F, F, E, F, E, E, T, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4320 (And.intro z_5531 trivial))

theorem z_5533 : le (tf [T, F, F, E, F, E, E, E, F, T, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, F, T, E, T, E, T] [([T, F, F, E, F, E, E, E, F, E, T, T, E, T], [T, F, F, F, E, E, E, E, F, E, T, T, E, T]), ([T, F, F, E, F, E, E, E, F, T, E, E, T, T], [T, F, F, F, E, E, E, E, F, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4312 (And.intro z_4324 trivial))

theorem z_5534 : le (tf [T, F, F, E, F, E, E, T, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, F, E, E, E, T, T] [([T, F, F, E, F, E, E, E, F, T, E, E, T, T], [T, F, F, F, E, E, E, E, F, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4324 trivial)

theorem z_5535 : le (tf [T, F, F, E, E, F, E, T, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, F, E, E, T, E, T] [([T, F, F, E, E, F, E, E, F, T, E, T, E, T], [T, F, F, E, F, E, E, E, F, T, E, T, E, T]), ([T, F, F, E, E, F, E, T, F, E, E, E, T, T], [T, F, F, E, F, E, E, T, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5533 (And.intro z_5534 trivial))

theorem z_5536 : le (tf [T, F, F, E, E, T, F, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, F, E, E, T, E, T] [([T, F, F, E, E, E, F, T, F, E, E, T, E, T], [T, F, F, E, E, F, E, T, F, E, E, T, E, T]), ([T, F, F, E, E, T, F, E, F, E, E, E, T, T], [T, F, F, E, F, T, E, E, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5535 (And.intro z_5525 trivial))

theorem z_5537 : le (tf [T, F, F, E, E, T, F, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, F, T, E, E, T] [([T, F, F, E, E, E, F, T, E, F, T, E, E, T], [T, F, F, E, E, F, E, T, E, F, T, E, E, T]), ([T, F, F, E, E, T, F, E, E, F, E, T, E, T], [T, F, F, E, E, T, F, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5532 (And.intro z_5536 trivial))

theorem z_5538 : le (tf [T, F, F, E, T, F, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, E, E, F, T, T] [([T, F, F, E, E, F, T, E, E, E, E, F, T, T], [T, F, F, E, F, E, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4334 trivial)

theorem z_5539 : le (tf [T, F, F, E, T, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, E, T, F, E, T] [([T, F, F, E, E, T, F, E, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, F, T, E, E, T]), ([T, F, F, E, T, E, F, E, E, E, E, F, T, T], [T, F, F, E, T, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5537 (And.intro z_5538 trivial))

theorem z_5540 : le (tf [T, F, T, F, E, F, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, F, E, E, E, E, E, F, T, T] [([T, F, E, F, T, F, E, E, E, E, E, F, T, T], [T, F, F, E, T, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5538 trivial)

theorem z_5541 : le (tf [T, F, T, F, E, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, F, E, E, E, T, F, E, T] [([T, F, E, F, T, E, F, E, E, E, T, F, E, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T]), ([T, F, T, F, E, E, F, E, E, E, E, F, T, T], [T, F, T, F, E, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5539 (And.intro z_5540 trivial))

theorem z_5542 : le (tf [T, F, T, E, F, E, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, F, E, E, E, T, F, T, E] [([T, F, E, T, F, E, F, E, E, E, T, F, T, E], [T, F, E, T, F, F, E, E, E, E, T, F, T, E]), ([T, F, T, E, F, E, F, E, E, E, T, F, E, T], [T, F, T, F, E, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5529 (And.intro z_5541 trivial))

theorem z_5543 : le (tf [F, E, T, T, F, F, E, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, T, E, F, E, T] [([F, E, T, T, F, F, E, E, E, E, T, F, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5516 trivial)

theorem z_5544 : le (tf [T, F, E, T, F, F, E, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, E, T, E, F, E, T] [([E, F, T, T, F, F, E, E, E, T, E, F, E, T], [F, E, T, T, F, F, E, E, E, T, E, F, E, T]), ([T, F, E, T, F, F, E, E, E, E, T, F, E, T], [T, F, E, T, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5543 (And.intro z_5528 trivial))

theorem z_5545 : le (tf [T, F, T, E, F, E, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, F, E, E, T, E, F, E, T] [([T, F, E, T, F, E, F, E, E, T, E, F, E, T], [T, F, E, T, F, F, E, E, E, T, E, F, E, T]), ([T, F, T, E, F, E, F, E, E, E, T, F, E, T], [T, F, T, F, E, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5544 (And.intro z_5541 trivial))

theorem z_5546 : le (tf [T, E, T, F, F, E, F, E, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, F, E, E, T, E, F, T, E] [([E, T, T, F, F, E, F, E, E, T, E, F, T, E], [E, T, T, F, F, F, E, E, E, T, E, F, T, E]), ([T, E, T, F, F, E, F, E, E, E, T, F, T, E], [T, F, T, E, F, E, F, E, E, E, T, F, T, E]), ([T, E, T, F, F, E, F, E, E, T, E, F, E, T], [T, F, T, E, F, E, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2867 (And.intro z_5542 (And.intro z_5545 trivial)))

theorem z_5547 : le (tf [T, E, T, F, F, E, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, F, E, T, E, E, F, E, T] [([E, T, T, F, F, E, F, E, T, E, E, F, E, T], [E, T, T, F, F, F, E, E, T, E, E, F, E, T]), ([T, E, T, F, F, E, F, E, E, T, E, F, E, T], [T, F, T, E, F, E, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2869 (And.intro z_5545 trivial))

theorem z_5548 : le (tf [T, E, T, F, F, E, E, F, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, F, T, E, E, F, T, E] [([E, T, T, F, F, E, E, F, T, E, E, F, T, E], [E, T, T, F, F, E, F, E, T, E, E, F, T, E]), ([T, E, T, F, F, E, E, F, E, T, E, F, T, E], [T, E, T, F, F, E, F, E, E, T, E, F, T, E]), ([T, E, T, F, F, E, E, F, T, E, E, F, E, T], [T, E, T, F, F, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2870 (And.intro z_5546 (And.intro z_5547 trivial)))

theorem z_5549 : le (tf [T, E, T, F, F, E, E, E, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, F, T, F, E, E] [([E, T, T, F, F, E, E, E, T, F, T, F, E, E], [E, T, T, F, F, E, E, F, T, E, T, F, E, E]), ([T, E, T, F, F, E, E, E, T, F, E, F, T, E], [T, E, T, F, F, E, E, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2871 (And.intro z_5548 trivial))

theorem z_5550 : le (tf [T, F, F, F, E, E, T, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, T, E, E, E, F, E, T, T] [([T, F, F, F, E, E, E, T, E, E, F, E, T, T], [T, F, F, F, E, E, E, T, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5530 trivial)

theorem z_5551 : le (tf [T, F, F, E, F, E, T, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, E, F, T, E, T] [([T, F, F, E, F, E, E, T, E, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, F, E, T, E, T]), ([T, F, F, E, F, E, T, E, E, E, F, E, T, T], [T, F, F, F, E, E, T, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5531 (And.intro z_5550 trivial))

theorem z_5552 : le (tf [T, F, F, E, F, E, T, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, F, E, E, T, T] [([T, F, F, E, F, E, E, T, E, F, E, E, T, T], [T, F, F, F, E, E, E, T, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5530 trivial)

theorem z_5553 : le (tf [T, F, F, E, T, F, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, F, E, E, T, T] [([T, F, F, E, E, F, T, E, E, F, E, E, T, T], [T, F, F, E, F, E, T, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5552 trivial)

theorem z_5554 : le (tf [T, F, F, E, T, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, E, F, T, E, T] [([T, F, F, E, E, F, T, E, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, E, F, T, E, T]), ([T, F, F, E, T, F, E, E, E, E, F, E, T, T], [T, F, F, E, T, F, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5551 (And.intro z_5553 trivial))

theorem z_5555 : le (tf [T, F, F, T, E, F, E, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, E, E, E, E, T, F, T] [([T, F, F, E, T, F, E, E, E, E, E, T, F, T], [T, F, F, E, T, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5554 trivial)

theorem z_5556 : le (tf [T, F, F, T, E, E, F, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, E, T, E, F, T] [([T, F, F, E, T, E, F, E, E, E, T, E, F, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T]), ([T, F, F, T, E, E, F, E, E, E, E, T, F, T], [T, F, F, T, E, F, E, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5539 (And.intro z_5555 trivial))

theorem z_5557 : le (tf [T, F, F, E, F, T, E, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, E, E, E, T, F, T] [([T, F, F, E, F, E, T, E, E, E, E, T, F, T], [T, F, F, E, F, E, T, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5551 trivial)

theorem z_5558 : le (tf [T, F, F, E, T, E, F, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, E, E, T, F, T] [([T, F, F, E, E, T, F, E, E, E, E, T, F, T], [T, F, F, E, F, T, E, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5557 trivial)

theorem z_5559 : le (tf [T, F, T, F, E, E, F, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, F, E, E, E, E, T, F, T] [([T, F, E, F, T, E, F, E, E, E, E, T, F, T], [T, F, F, E, T, E, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5558 trivial)

theorem z_5560 : le (tf [T, F, T, E, F, E, F, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, F, E, E, E, T, E, F, T] [([T, F, E, T, F, E, F, E, E, E, T, E, F, T], [T, F, F, T, E, E, F, E, E, E, T, E, F, T]), ([T, F, T, E, F, E, F, E, E, E, E, T, F, T], [T, F, T, F, E, E, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5556 (And.intro z_5559 trivial))

theorem z_5561 : le (tf [T, E, T, F, F, E, F, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, F, E, E, E, T, T, F, E] [([E, T, T, F, F, E, F, E, E, E, T, T, F, E], [E, T, T, F, F, F, E, E, E, E, T, T, F, E]), ([T, E, T, F, F, E, F, E, E, E, T, E, F, T], [T, F, T, E, F, E, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2925 (And.intro z_5560 trivial))

theorem z_5562 : le (tf [T, F, F, E, E, T, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, E, F, E, T] [([T, F, F, E, E, E, F, T, E, T, E, F, E, T], [T, F, F, E, E, F, E, T, E, T, E, F, E, T]), ([T, F, F, E, E, T, F, E, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4329 (And.intro z_5537 trivial))

theorem z_5563 : le (tf [T, F, F, E, T, E, F, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, T, E, E, F, T] [([T, F, F, E, E, T, F, E, E, T, E, E, F, T], [T, F, F, E, E, T, F, E, E, T, E, F, E, T]), ([T, F, F, E, T, E, F, E, E, E, T, E, F, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5562 (And.intro z_5539 trivial))

theorem z_5564 : le (tf [T, F, F, T, E, E, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, T, E, E, F, T] [([T, F, F, E, T, E, E, F, E, T, E, E, F, T], [T, F, F, E, T, E, F, E, E, T, E, E, F, T]), ([T, F, F, T, E, E, E, F, E, E, T, E, F, T], [T, F, F, T, E, E, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5563 (And.intro z_5556 trivial))

theorem z_5565 : le (tf [T, F, T, E, F, E, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, F, E, T, E, E, F, T] [([T, F, E, T, F, E, E, F, E, T, E, E, F, T], [T, F, F, T, E, E, E, F, E, T, E, E, F, T]), ([T, F, T, E, F, E, E, F, E, E, T, E, F, T], [T, F, T, E, F, E, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5564 (And.intro z_5560 trivial))

theorem z_5566 : le (tf [T, E, T, F, F, E, E, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, F, E, T, E, T, F, E] [([E, T, T, F, F, E, E, F, E, T, E, T, F, E], [E, T, T, F, F, E, F, E, E, T, E, T, F, E]), ([T, E, T, F, F, E, E, F, E, E, T, T, F, E], [T, E, T, F, F, E, F, E, E, E, T, T, F, E]), ([T, E, T, F, F, E, E, F, E, T, E, E, F, T], [T, F, T, E, F, E, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2926 (And.intro z_5561 (And.intro z_5565 trivial)))

theorem z_5567 : le (tf [T, F, F, E, E, E, T, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, T, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5568 : le (tf [T, F, F, F, E, E, E, E, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, T, F, E, E, T] [([T, F, F, F, E, E, E, E, T, E, F, T, E, T], [T, F, F, F, E, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4318 trivial)

theorem z_5569 : le (tf [T, F, F, E, F, E, E, T, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, T, F, E, E, T] [([T, F, F, E, F, E, E, E, T, T, F, E, E, T], [T, F, F, F, E, E, E, E, T, T, F, E, E, T]), ([T, F, F, E, F, E, E, T, E, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5568 (And.intro z_5531 trivial))

theorem z_5570 : le (tf [T, F, F, E, E, F, T, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, T, F, E, E, T] [([T, F, F, E, E, F, E, T, E, T, F, E, E, T], [T, F, F, E, F, E, E, T, E, T, F, E, E, T]), ([T, F, F, E, E, F, T, E, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5569 (And.intro z_5551 trivial))

theorem z_5571 : le (tf [T, F, F, E, F, E, E, E, T, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, E, F, T, E, T] [([T, F, F, E, F, E, E, E, E, T, F, T, E, T], [T, F, F, F, E, E, E, E, E, T, F, T, E, T]), ([T, F, F, E, F, E, E, E, T, E, F, E, T, T], [T, F, F, F, E, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4684 (And.intro z_4325 trivial))

theorem z_5572 : le (tf [T, F, F, E, F, E, E, T, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, F, E, T, T] [([T, F, F, E, F, E, E, E, T, E, F, E, T, T], [T, F, F, F, E, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4325 trivial)

theorem z_5573 : le (tf [T, F, F, E, E, F, E, T, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, F, T, E, T] [([T, F, F, E, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, E, T, E, F, T, E, T]), ([T, F, F, E, E, F, E, T, E, E, F, E, T, T], [T, F, F, E, F, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5571 (And.intro z_5572 trivial))

theorem z_5574 : le (tf [T, F, F, E, F, T, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, E, E, F, E, T, T] [([T, F, F, E, F, E, T, E, E, E, F, E, T, T], [T, F, F, F, E, E, T, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5550 trivial)

theorem z_5575 : le (tf [T, F, F, E, E, T, F, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, F, T, E, T] [([T, F, F, E, E, E, F, T, E, E, F, T, E, T], [T, F, F, E, E, F, E, T, E, E, F, T, E, T]), ([T, F, F, E, E, T, F, E, E, E, F, E, T, T], [T, F, F, E, F, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5573 (And.intro z_5574 trivial))

theorem z_5576 : le (tf [T, F, F, E, E, T, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, T, F, E, E, T] [([T, F, F, E, E, E, T, F, E, T, F, E, E, T], [T, F, F, E, E, F, T, E, E, T, F, E, E, T]), ([T, F, F, E, E, T, E, F, E, E, F, T, E, T], [T, F, F, E, E, T, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5570 (And.intro z_5575 trivial))

theorem z_5577 : le (tf [T, F, F, E, E, T, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, T, F, E, F, E, E, T] [([T, F, F, E, E, E, T, T, F, E, F, E, E, T], [T, F, F, E, E, E, T, T, F, F, E, E, E, T]), ([T, F, F, E, E, T, E, E, F, T, F, E, E, T], [T, F, F, E, E, T, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5567 (And.intro z_5576 trivial))

theorem z_5578 : le (tf [T, F, F, E, T, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, T, E, F, E, T] [([T, F, F, E, E, T, E, F, E, T, E, F, E, T], [T, F, F, E, E, T, F, E, E, T, E, F, E, T]), ([T, F, F, E, T, E, E, F, E, E, T, F, E, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5562 (And.intro z_5539 trivial))

theorem z_5579 : le (tf [T, F, F, E, T, E, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, T, F, E, E, F, E, T] [([T, F, F, E, E, T, E, T, F, E, E, F, E, T], [T, F, F, E, E, T, E, T, F, E, F, E, E, T]), ([T, F, F, E, T, E, E, E, F, T, E, F, E, T], [T, F, F, E, T, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5577 (And.intro z_5578 trivial))

theorem z_5580 : le (tf [T, F, F, T, E, E, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, T, F, E, E, E, F, T] [([T, F, F, E, T, E, E, T, F, E, E, E, F, T], [T, F, F, E, T, E, E, T, F, E, E, F, E, T]), ([T, F, F, T, E, E, E, E, F, T, E, E, F, T], [T, F, F, T, E, E, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5579 (And.intro z_5564 trivial))

theorem z_5581 : le (tf [T, F, T, E, F, E, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, T, F, E, E, E, F, T] [([T, F, E, T, F, E, E, T, F, E, E, E, F, T], [T, F, F, T, E, E, E, T, F, E, E, E, F, T]), ([T, F, T, E, F, E, E, E, F, T, E, E, F, T], [T, F, T, E, F, E, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5580 (And.intro z_5565 trivial))

theorem z_5582 : le (tf [T, E, T, F, F, E, E, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, F, E, E, T, F, E] [([E, T, T, F, F, E, E, T, F, E, E, T, F, E], [E, T, T, F, F, E, E, T, F, E, F, T, E, E]), ([T, E, T, F, F, E, E, E, F, T, E, T, F, E], [T, E, T, F, F, E, E, F, E, T, E, T, F, E]), ([T, E, T, F, F, E, E, T, F, E, E, E, F, T], [T, F, T, E, F, E, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2942 (And.intro z_5566 (And.intro z_5581 trivial)))

theorem z_5583 : le (tf [T, E, T, F, F, E, E, T, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, F, T, E, F, E] [([E, T, T, F, F, E, E, T, E, F, T, E, F, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E]), ([T, E, T, F, F, E, E, E, T, F, T, E, F, E], [T, E, T, F, F, E, E, E, T, F, T, F, E, E]), ([T, E, T, F, F, E, E, T, E, F, E, T, F, E], [T, E, T, F, F, E, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2879 (And.intro z_5549 (And.intro z_5582 trivial)))

theorem z_5584 : le (tf [T, E, T, F, E, F, E, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, T, F, E, E, F, E] [([E, T, T, F, E, F, E, T, T, F, E, E, F, E], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([T, E, E, F, T, F, E, T, T, F, E, E, F, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, T, F, E, F, E, T, E, F, T, E, F, E], [T, E, T, F, F, E, E, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5513 (And.intro z_5507 (And.intro z_5583 trivial)))

theorem z_5585 : le (tf [T, E, T, F, F, E, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, T, T, E, F, E] [([E, T, T, F, F, E, E, E, F, T, T, E, F, E], [E, T, T, F, F, E, E, F, E, T, T, E, F, E]), ([T, E, T, F, F, E, E, E, F, T, E, T, F, E], [T, E, T, F, F, E, E, F, E, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3082 (And.intro z_5566 trivial))

theorem z_5586 : le (tf [T, E, T, F, E, F, E, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, F, E, T, E, F, E] [([E, T, T, F, E, F, E, T, F, E, T, E, F, E], [E, T, T, F, E, F, E, T, F, E, T, F, E, E]), ([T, E, E, F, T, F, E, T, F, E, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E]), ([T, E, T, F, E, F, E, E, F, T, T, E, F, E], [T, E, T, F, F, E, E, E, F, T, T, E, F, E]), ([T, E, T, F, E, F, E, T, F, E, E, T, F, E], [T, E, T, F, F, E, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5498 (And.intro z_5506 (And.intro z_5585 (And.intro z_5582 trivial))))

theorem z_5587 : le (tf [T, E, F, E, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, E, T, F, E] [([E, T, F, E, T, T, F, F, E, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, F, T, E, E]), ([T, E, F, E, T, T, F, F, E, E, E, E, F, T], [T, F, E, E, T, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1553 (And.intro z_4398 trivial))

theorem z_5588 : le (tf [T, F, E, E, T, T, F, F, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, F, E, E, T] [([E, F, T, E, T, T, F, F, E, E, F, E, E, T], [F, E, T, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1512 trivial)

theorem z_5589 : le (tf [T, F, E, T, E, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, F, F, E, E, E, F, E, T] [([E, F, T, T, E, T, F, F, E, E, E, F, E, T], [F, E, T, T, E, T, F, F, E, E, E, F, E, T]), ([T, F, E, E, T, T, F, F, E, E, E, F, E, T], [T, F, E, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1554 (And.intro z_5588 trivial))

theorem z_5590 : le (tf [T, F, T, E, E, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, F, F, E, E, E, E, F, T] [([T, F, E, T, E, T, F, F, E, E, E, E, F, T], [T, F, E, T, E, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5589 trivial)

theorem z_5591 : le (tf [T, E, T, F, E, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, F, E, E, E, T, F, E] [([E, T, T, F, E, T, F, F, E, E, E, T, F, E], [E, T, T, F, F, T, E, F, E, E, E, T, F, E]), ([T, E, E, F, T, T, F, F, E, E, E, T, F, E], [T, E, F, E, T, T, F, F, E, E, E, T, F, E]), ([T, E, T, F, E, T, F, F, E, E, E, E, F, T], [T, F, T, E, E, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3089 (And.intro z_5587 (And.intro z_5590 trivial)))

theorem z_5592 : le (tf [T, E, T, F, E, T, F, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, F, E, T, E, F, E] [([E, T, T, F, E, T, F, E, F, E, T, E, F, E], [E, T, T, F, F, T, E, E, F, E, T, E, F, E]), ([T, E, E, F, T, T, F, E, F, E, T, E, F, E], [T, E, E, F, T, T, F, E, F, E, T, F, E, E]), ([T, E, T, F, E, E, F, T, F, E, T, E, F, E], [T, E, T, F, E, F, E, T, F, E, T, E, F, E]), ([T, E, T, F, E, T, F, E, F, E, E, T, F, E], [T, E, T, F, E, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3090 (And.intro z_5511 (And.intro z_5586 (And.intro z_5591 trivial))))

theorem z_5593 : le (tf [T, E, T, F, E, T, F, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, T, F, E, E, F, E] [([E, T, T, F, E, T, F, E, T, F, E, E, F, E], [E, T, T, F, E, T, F, E, T, F, E, F, E, E]), ([T, E, E, F, T, T, F, E, T, F, E, E, F, E], [T, E, E, F, T, T, F, E, T, F, E, F, E, E]), ([T, E, T, F, E, E, F, T, T, F, E, E, F, E], [T, E, T, F, E, F, E, T, T, F, E, E, F, E]), ([T, E, T, F, E, T, F, E, E, F, T, E, F, E], [T, E, T, F, E, T, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5500 (And.intro z_5512 (And.intro z_5584 (And.intro z_5592 trivial))))

theorem z_5594 : le (tf [T, E, F, E, E, F, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, T, F, F, E, E, E] [([E, T, F, E, E, F, T, T, T, F, F, E, E, E], [E, T, F, E, F, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1566 trivial)

theorem z_5595 : le (tf [T, E, E, F, T, F, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, T, F, F, E, E, E] [([E, T, E, F, T, F, E, T, T, F, F, E, E, E], [E, T, F, E, T, F, E, T, T, F, F, E, E, E]), ([T, E, E, F, E, F, T, T, T, F, F, E, E, E], [T, E, F, E, E, F, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1567 (And.intro z_5594 trivial))

theorem z_5596 : le (tf [T, E, E, F, T, T, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, T, F, F, E, E, E] [([E, T, E, F, T, T, F, E, T, F, F, E, E, E], [E, T, F, E, T, T, F, E, T, F, F, E, E, E]), ([T, E, E, F, T, E, F, T, T, F, F, E, E, E], [T, E, E, F, T, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1568 (And.intro z_5595 trivial))

theorem z_5597 : le (tf [T, E, F, E, E, T, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, T, F, F, E, E, E] [([E, T, F, E, E, T, F, T, T, F, F, E, E, E], [E, T, F, E, F, T, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1578 trivial)

theorem z_5598 : le (tf [T, E, E, F, T, E, F, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, T, F, F, E, E, E] [([E, T, E, F, T, E, F, T, T, F, F, E, E, E], [E, T, F, E, T, E, F, T, T, F, F, E, E, E]), ([T, E, E, F, E, T, F, T, T, F, F, E, E, E], [T, E, F, E, E, T, F, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1579 (And.intro z_5597 trivial))

theorem z_5599 : le (tf [T, E, E, F, E, F, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, F, F, E, E, E] [([E, T, E, F, E, F, T, T, T, F, F, E, E, E], [E, T, F, E, E, F, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1750 trivial)

theorem z_5600 : le (tf [T, F, E, E, E, F, E, T, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, T, F, E, E] [([E, F, T, E, E, F, E, T, F, T, T, F, E, E], [F, E, T, E, E, F, E, T, F, T, T, F, E, E]), ([T, F, E, E, E, F, E, T, F, T, E, F, T, E], [T, F, E, E, F, E, E, T, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3447 (And.intro z_4469 trivial))

theorem z_5601 : le (tf [T, E, F, E, E, F, T, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, F, T, T, F, E, E] [([E, T, F, E, E, F, T, E, F, T, T, F, E, E], [E, T, F, E, F, E, T, E, F, T, T, F, E, E]), ([T, E, F, E, E, F, E, T, F, T, T, F, E, E], [T, F, E, E, E, F, E, T, F, T, T, F, E, E]), ([T, E, F, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, E, F, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1854 (And.intro z_5600 (And.intro z_4471 trivial)))

theorem z_5602 : le (tf [T, F, E, E, E, F, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, F, E, E, F, E, T] [([E, F, T, E, E, F, T, T, F, E, E, F, E, T], [F, E, T, E, E, F, T, T, F, E, E, F, E, T]), ([T, F, E, E, E, F, T, E, F, T, E, F, E, T], [T, F, E, E, F, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4508 (And.intro z_4470 trivial))

theorem z_5603 : le (tf [T, E, F, E, E, F, T, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, E, F, T, E] [([E, T, F, E, E, F, T, T, F, E, E, F, T, E], [E, T, F, E, F, E, T, T, F, E, E, F, T, E]), ([T, E, F, E, E, F, T, E, F, T, E, F, T, E], [T, F, E, E, E, F, T, E, F, T, E, F, T, E]), ([T, E, F, E, E, F, T, T, F, E, E, F, E, T], [T, F, E, E, E, F, T, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1873 (And.intro z_4471 (And.intro z_5602 trivial)))

theorem z_5604 : le (tf [T, E, E, F, E, F, T, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, E, T, F, E, E] [([E, T, E, F, E, F, T, T, F, E, T, F, E, E], [E, T, F, E, E, F, T, T, F, E, T, F, E, E]), ([T, E, E, F, E, F, T, E, F, T, T, F, E, E], [T, E, F, E, E, F, T, E, F, T, T, F, E, E]), ([T, E, E, F, E, F, T, T, F, E, E, F, T, E], [T, E, F, E, E, F, T, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1874 (And.intro z_5601 (And.intro z_5603 trivial)))

theorem z_5605 : le (tf [T, E, E, F, E, F, T, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, F, E, F, E, E] [([E, T, E, F, E, F, T, T, T, F, E, F, E, E], [E, T, F, E, E, F, T, T, T, F, E, F, E, E]), ([T, E, E, F, E, F, T, T, E, F, T, F, E, E], [T, E, E, F, E, F, T, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1875 (And.intro z_5604 trivial))

theorem z_5606 : le (tf [T, E, E, F, T, F, E, E, F, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, F, T, T, F, E, E] [([E, T, E, F, T, F, E, E, F, T, T, F, E, E], [E, T, F, E, T, F, E, E, F, T, T, F, E, E]), ([T, E, E, F, E, F, T, E, F, T, T, F, E, E], [T, E, F, E, E, F, T, E, F, T, T, F, E, E]), ([T, E, E, F, T, F, E, E, F, T, E, F, T, E], [T, E, F, E, T, F, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1914 (And.intro z_5601 (And.intro z_4499 trivial)))

theorem z_5607 : le (tf [T, E, F, E, T, F, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, F, E, E, F, E, T] [([E, T, F, E, T, F, E, T, F, E, E, F, E, T], [E, T, F, E, T, F, E, T, F, E, F, E, E, T]), ([T, E, F, E, E, F, T, T, F, E, E, F, E, T], [T, F, E, E, E, F, T, T, F, E, E, F, E, T]), ([T, E, F, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, E, T, F, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1940 (And.intro z_5602 (And.intro z_4498 trivial)))

theorem z_5608 : le (tf [T, E, E, F, T, F, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, F, T, E] [([E, T, E, F, T, F, E, T, F, E, E, F, T, E], [E, T, F, E, T, F, E, T, F, E, E, F, T, E]), ([T, E, E, F, E, F, T, T, F, E, E, F, T, E], [T, E, F, E, E, F, T, T, F, E, E, F, T, E]), ([T, E, E, F, T, F, E, E, F, T, E, F, T, E], [T, E, F, E, T, F, E, E, F, T, E, F, T, E]), ([T, E, E, F, T, F, E, T, F, E, E, F, E, T], [T, E, F, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1941 (And.intro z_5603 (And.intro z_4499 (And.intro z_5607 trivial))))

theorem z_5609 : le (tf [F, E, T, E, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, T, F, F, E, E, E, F, E, T] [([F, E, E, T, T, T, F, F, E, E, E, F, E, T], [F, E, E, T, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1942 trivial)

theorem z_5610 : le (tf [T, F, E, E, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, E, F, E, T] [([E, F, T, E, T, T, F, F, E, E, E, F, E, T], [F, E, T, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5609 trivial)

theorem z_5611 : le (tf [T, E, F, E, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, E, F, T, E] [([E, T, F, E, T, T, F, F, E, E, E, F, T, E], [F, T, E, E, T, T, F, F, E, E, E, F, T, E]), ([T, E, F, E, T, T, F, F, E, E, E, F, E, T], [T, F, E, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1950 (And.intro z_5610 trivial))

theorem z_5612 : le (tf [T, E, E, F, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, E, E, T, F, E, E] [([E, T, E, F, T, T, F, F, E, E, T, F, E, E], [E, T, F, E, T, T, F, F, E, E, T, F, E, E]), ([T, E, E, F, T, T, F, F, E, E, E, F, T, E], [T, E, F, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1951 (And.intro z_5611 trivial))

theorem z_5613 : le (tf [T, E, F, E, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, E, F, E, T] [([E, T, F, E, T, T, F, F, E, E, E, F, E, T], [F, T, E, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1513 trivial)

theorem z_5614 : le (tf [T, E, E, F, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, E, E, E, F, T, E] [([E, T, E, F, T, T, F, F, E, E, E, F, T, E], [E, T, F, E, T, T, F, F, E, E, E, F, T, E]), ([T, E, E, F, T, T, F, F, E, E, E, F, E, T], [T, E, F, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1514 (And.intro z_5613 trivial))

theorem z_5615 : le (tf [T, E, F, E, T, T, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, F, E, E, F, E, T] [([E, T, F, E, T, T, F, E, F, E, E, F, E, T], [E, T, F, E, T, T, F, F, E, E, E, F, E, T]), ([T, E, F, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, E, T, E, F, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1954 (And.intro z_4525 trivial))

theorem z_5616 : le (tf [T, E, E, F, T, T, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, F, E, E, F, T, E] [([E, T, E, F, T, T, F, E, F, E, E, F, T, E], [E, T, F, E, T, T, F, E, F, E, E, F, T, E]), ([T, E, E, F, T, E, F, T, F, E, E, F, T, E], [T, E, E, F, T, F, E, T, F, E, E, F, T, E]), ([T, E, E, F, T, T, F, E, F, E, E, F, E, T], [T, E, F, E, T, T, F, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1955 (And.intro z_5608 (And.intro z_5615 trivial)))

theorem z_5617 : le (tf [T, F, F, F, E, E, E, F, E, E, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5618 : le (tf [T, F, F, F, E, E, E, E, F, E, T, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, E, T, E, T, T] [([T, F, F, F, E, E, E, E, F, E, E, T, T, T], [T, F, F, F, E, E, E, F, E, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5617 trivial)

theorem z_5619 : le (tf [T, F, F, F, E, E, E, E, E, F, T, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, F, T, T, E, T] [([T, F, F, F, E, E, E, E, E, F, T, E, T, T], [T, F, F, F, E, E, E, E, F, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5618 trivial)

theorem z_5620 : le (tf [T, F, F, E, F, E, E, E, E, F, T, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, F, T, T, T, E] [([T, F, F, E, F, E, E, E, E, F, T, T, E, T], [T, F, F, F, E, E, E, E, E, F, T, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5619 trivial)

theorem z_5621 : le (tf [T, F, F, F, E, E, E, E, T, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, F, E, E, T, T] [([T, F, F, F, E, E, E, E, E, F, T, E, T, T], [T, F, F, F, E, E, E, E, F, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5618 trivial)

theorem z_5622 : le (tf [T, F, F, E, F, E, E, E, T, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, F, E, T, E, T] [([T, F, F, E, F, E, E, E, E, F, T, T, E, T], [T, F, F, F, E, E, E, E, E, F, T, T, E, T]), ([T, F, F, E, F, E, E, E, T, F, E, E, T, T], [T, F, F, F, E, E, E, E, T, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5619 (And.intro z_5621 trivial))

theorem z_5623 : le (tf [T, F, F, E, E, F, E, E, T, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, F, E, T, T, E] [([T, F, F, E, E, F, E, E, E, F, T, T, T, E], [T, F, F, E, F, E, E, E, E, F, T, T, T, E]), ([T, F, F, E, E, F, E, E, T, F, E, T, E, T], [T, F, F, E, F, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5620 (And.intro z_5622 trivial))

theorem z_5624 : le (tf [T, F, F, E, E, F, E, E, T, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, F, T, E, E, T] [([T, F, F, E, E, F, E, E, T, F, E, T, E, T], [T, F, F, E, F, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5622 trivial)

theorem z_5625 : le (tf [T, F, F, E, E, E, F, E, T, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, F, T, E, T, E] [([T, F, F, E, E, E, F, E, T, F, E, T, T, E], [T, F, F, E, E, F, E, E, T, F, E, T, T, E]), ([T, F, F, E, E, E, F, E, T, F, T, E, E, T], [T, F, F, E, E, F, E, E, T, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5623 (And.intro z_5624 trivial))

theorem z_5626 : le (tf [T, F, F, F, E, F, E, E, E, E, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, F, E, E, E, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5627 : le (tf [T, F, F, F, E, E, F, E, E, E, T, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, F, E, E, E, T, E, T, T] [([T, F, F, F, E, E, F, E, E, E, E, T, T, T], [T, F, F, F, E, F, E, E, E, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5626 trivial)

theorem z_5628 : le (tf [T, F, F, F, E, E, E, F, E, E, T, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, E, T, T, E, T] [([T, F, F, F, E, E, E, F, E, E, T, E, T, T], [T, F, F, F, E, E, F, E, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5627 trivial)

theorem z_5629 : le (tf [T, F, F, F, E, E, E, E, F, E, T, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, E, T, T, T, E] [([T, F, F, F, E, E, E, E, F, E, T, T, E, T], [T, F, F, F, E, E, E, F, E, E, T, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5628 trivial)

theorem z_5630 : le (tf [T, F, F, F, E, E, E, F, E, T, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, T, E, E, T, T] [([T, F, F, F, E, E, E, F, E, E, T, E, T, T], [T, F, F, F, E, E, F, E, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5627 trivial)

theorem z_5631 : le (tf [T, F, F, F, E, E, E, E, F, T, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, T, E, T, E, T] [([T, F, F, F, E, E, E, E, F, E, T, T, E, T], [T, F, F, F, E, E, E, F, E, E, T, T, E, T]), ([T, F, F, F, E, E, E, E, F, T, E, E, T, T], [T, F, F, F, E, E, E, F, E, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5628 (And.intro z_5630 trivial))

theorem z_5632 : le (tf [T, F, F, E, F, E, E, E, F, T, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, F, T, E, T, T, E] [([T, F, F, E, F, E, E, E, F, E, T, T, T, E], [T, F, F, F, E, E, E, E, F, E, T, T, T, E]), ([T, F, F, E, F, E, E, E, F, T, E, T, E, T], [T, F, F, F, E, E, E, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5629 (And.intro z_5631 trivial))

theorem z_5633 : le (tf [T, F, F, F, E, E, E, T, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, T, F, E, E, E, T, T] [([T, F, F, F, E, E, E, E, F, T, E, E, T, T], [T, F, F, F, E, E, E, F, E, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5630 trivial)

theorem z_5634 : le (tf [T, F, F, E, F, E, E, T, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, F, E, E, T, E, T] [([T, F, F, E, F, E, E, E, F, T, E, T, E, T], [T, F, F, F, E, E, E, E, F, T, E, T, E, T]), ([T, F, F, E, F, E, E, T, F, E, E, E, T, T], [T, F, F, F, E, E, E, T, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5631 (And.intro z_5633 trivial))

theorem z_5635 : le (tf [T, F, F, E, E, F, E, T, F, E, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, F, E, E, T, T, E] [([T, F, F, E, E, F, E, E, F, T, E, T, T, E], [T, F, F, E, F, E, E, E, F, T, E, T, T, E]), ([T, F, F, E, E, F, E, T, F, E, E, T, E, T], [T, F, F, E, F, E, E, T, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5632 (And.intro z_5634 trivial))

theorem z_5636 : le (tf [T, F, F, F, E, E, T, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, T, E, E, F, E, E, T, T] [([T, F, F, F, E, E, E, T, E, F, E, E, T, T], [T, F, F, F, E, E, E, T, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5633 trivial)

theorem z_5637 : le (tf [T, F, F, E, F, E, T, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, F, E, T, E, T] [([T, F, F, E, F, E, E, T, E, F, E, T, E, T], [T, F, F, E, F, E, E, T, F, E, E, T, E, T]), ([T, F, F, E, F, E, T, E, E, F, E, E, T, T], [T, F, F, F, E, E, T, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5634 (And.intro z_5636 trivial))

theorem z_5638 : le (tf [T, F, F, E, E, F, T, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, F, E, T, T, E] [([T, F, F, E, E, F, E, T, E, F, E, T, T, E], [T, F, F, E, E, F, E, T, F, E, E, T, T, E]), ([T, F, F, E, E, F, T, E, E, F, E, T, E, T], [T, F, F, E, F, E, T, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5635 (And.intro z_5637 trivial))

theorem z_5639 : le (tf [T, F, F, E, F, E, E, E, F, T, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, F, T, T, E, E, T] [([T, F, F, E, F, E, E, E, F, T, E, T, E, T], [T, F, F, F, E, E, E, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5631 trivial)

theorem z_5640 : le (tf [T, F, F, E, E, F, E, T, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, F, E, T, E, E, T] [([T, F, F, E, E, F, E, E, F, T, T, E, E, T], [T, F, F, E, F, E, E, E, F, T, T, E, E, T]), ([T, F, F, E, E, F, E, T, F, E, E, T, E, T], [T, F, F, E, F, E, E, T, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5639 (And.intro z_5634 trivial))

theorem z_5641 : le (tf [T, F, F, E, E, F, T, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, F, T, E, E, T] [([T, F, F, E, E, F, E, T, E, F, T, E, E, T], [T, F, F, E, E, F, E, T, F, E, T, E, E, T]), ([T, F, F, E, E, F, T, E, E, F, E, T, E, T], [T, F, F, E, F, E, T, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5640 (And.intro z_5637 trivial))

theorem z_5642 : le (tf [T, F, F, E, E, E, T, F, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, F, T, E, T, E] [([T, F, F, E, E, E, E, F, T, F, T, E, T, E], [T, F, F, E, E, E, F, E, T, F, T, E, T, E]), ([T, F, F, E, E, E, T, F, E, F, E, T, T, E], [T, F, F, E, E, F, T, E, E, F, E, T, T, E]), ([T, F, F, E, E, E, T, F, E, F, T, E, E, T], [T, F, F, E, E, F, T, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5625 (And.intro z_5638 (And.intro z_5641 trivial)))

theorem z_5643 : le (tf [T, F, F, F, E, E, E, T, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, T, E, E, F, E, T, T] [([T, F, F, F, E, E, E, E, T, E, F, E, T, T], [T, F, F, F, E, E, E, E, T, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5621 trivial)

theorem z_5644 : le (tf [T, F, F, F, E, E, T, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, T, E, E, E, E, F, T, T] [([T, F, F, F, E, E, E, T, E, E, E, F, T, T], [T, F, F, F, E, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5643 trivial)

theorem z_5645 : le (tf [T, F, F, E, F, T, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, E, E, E, F, T, T] [([T, F, F, E, F, E, T, E, E, E, E, F, T, T], [T, F, F, F, E, E, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5644 trivial)

theorem z_5646 : le (tf [T, F, F, E, E, T, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, T, F, E, T] [([T, F, F, E, E, E, F, T, E, E, T, F, E, T], [T, F, F, E, E, F, E, T, E, E, T, F, E, T]), ([T, F, F, E, E, T, F, E, E, E, E, F, T, T], [T, F, F, E, F, T, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4515 (And.intro z_5645 trivial))

theorem z_5647 : le (tf [T, F, F, E, E, T, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, T, F, T, E] [([T, F, F, E, E, E, T, F, E, E, T, F, T, E], [T, F, F, E, E, E, T, F, E, F, T, E, T, E]), ([T, F, F, E, E, T, E, F, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5642 (And.intro z_5646 trivial))

theorem z_5648 : le (tf [T, F, F, E, T, E, F, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, E, E, F, T, T] [([T, F, F, E, E, T, F, E, E, E, E, F, T, T], [T, F, F, E, F, T, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5645 trivial)

theorem z_5649 : le (tf [T, F, F, E, T, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, E, T, F, E, T] [([T, F, F, E, E, T, E, F, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, E, T, F, E, T]), ([T, F, F, E, T, E, E, F, E, E, E, F, T, T], [T, F, F, E, T, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5646 (And.intro z_5648 trivial))

theorem z_5650 : le (tf [T, F, F, E, T, E, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, T, F, T, E] [([T, F, F, E, E, T, E, E, F, E, T, F, T, E], [T, F, F, E, E, T, E, F, E, E, T, F, T, E]), ([T, F, F, E, T, E, E, E, F, E, T, F, E, T], [T, F, F, E, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5647 (And.intro z_5649 trivial))

theorem z_5651 : le (tf [T, F, F, T, E, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, E, E, F, T, T] [([T, F, F, E, T, E, E, F, E, E, E, F, T, T], [T, F, F, E, T, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5648 trivial)

theorem z_5652 : le (tf [T, F, F, T, E, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, T, F, E, T] [([T, F, F, E, T, E, E, E, F, E, T, F, E, T], [T, F, F, E, T, E, E, F, E, E, T, F, E, T]), ([T, F, F, T, E, E, E, E, F, E, E, F, T, T], [T, F, F, T, E, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5649 (And.intro z_5651 trivial))

theorem z_5653 : le (tf [T, F, F, T, E, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, E, F, T, F, T, E] [([T, F, F, E, T, E, E, E, E, F, T, F, T, E], [T, F, F, E, T, E, E, E, F, E, T, F, T, E]), ([T, F, F, T, E, E, E, E, E, F, T, F, E, T], [T, F, F, T, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5650 (And.intro z_5652 trivial))

theorem z_5654 : le (tf [T, F, F, E, T, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, E, F, T, T] [([T, F, F, E, E, T, E, E, F, E, E, F, T, T], [T, F, F, E, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4490 trivial)

theorem z_5655 : le (tf [T, F, F, E, T, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, F, T, F, E, T] [([T, F, F, E, E, T, E, E, E, F, T, F, E, T], [T, F, F, E, E, T, E, E, F, E, T, F, E, T]), ([T, F, F, E, T, E, E, E, E, F, E, F, T, T], [T, F, F, E, T, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4522 (And.intro z_5654 trivial))

theorem z_5656 : le (tf [T, F, T, F, E, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, F, E, E, F, T, T] [([T, F, E, F, T, E, E, E, F, E, E, F, T, T], [T, F, F, E, T, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5654 trivial)

theorem z_5657 : le (tf [T, F, T, F, E, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, E, F, T, F, E, T] [([T, F, E, F, T, E, E, E, E, F, T, F, E, T], [T, F, F, E, T, E, E, E, E, F, T, F, E, T]), ([T, F, T, F, E, E, E, E, E, F, E, F, T, T], [T, F, T, F, E, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5655 (And.intro z_5656 trivial))

theorem z_5658 : le (tf [T, F, T, E, F, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, E, F, T, F, T, E] [([T, F, E, T, F, E, E, E, E, F, T, F, T, E], [T, F, F, T, E, E, E, E, E, F, T, F, T, E]), ([T, F, T, E, F, E, E, E, E, F, T, F, E, T], [T, F, T, F, E, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5653 (And.intro z_5657 trivial))

theorem z_5659 : le (tf [T, F, F, E, F, E, E, E, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, T, F, E, E, T] [([T, F, F, E, F, E, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5622 trivial)

theorem z_5660 : le (tf [T, F, F, E, F, E, E, T, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, F, T, E, T] [([T, F, F, E, F, E, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, E, T, F, E, T, E, T]), ([T, F, F, E, F, E, E, T, E, E, F, E, T, T], [T, F, F, F, E, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5622 (And.intro z_5643 trivial))

theorem z_5661 : le (tf [T, F, F, E, E, F, E, T, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, T, F, E, E, T] [([T, F, F, E, E, F, E, E, T, T, F, E, E, T], [T, F, F, E, F, E, E, E, T, T, F, E, E, T]), ([T, F, F, E, E, F, E, T, E, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5659 (And.intro z_5660 trivial))

theorem z_5662 : le (tf [T, F, F, E, E, F, E, T, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, T, E, E, F, E, T] [([T, F, F, E, E, F, E, T, E, T, E, F, E, T], [T, F, F, E, E, F, E, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5661 trivial)

theorem z_5663 : le (tf [T, F, F, F, E, T, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, T, E, E, E, E, F, E, T, T] [([T, F, F, F, E, E, T, E, E, E, F, E, T, T], [T, F, F, F, E, E, T, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5636 trivial)

theorem z_5664 : le (tf [T, F, F, E, F, T, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, E, E, F, T, E, T] [([T, F, F, E, F, E, T, E, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, F, E, T, E, T]), ([T, F, F, E, F, T, E, E, E, E, F, E, T, T], [T, F, F, F, E, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5637 (And.intro z_5663 trivial))

theorem z_5665 : le (tf [T, F, F, E, E, T, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, F, E, E, T] [([T, F, F, E, E, E, F, T, E, T, F, E, E, T], [T, F, F, E, E, F, E, T, E, T, F, E, E, T]), ([T, F, F, E, E, T, F, E, E, E, F, T, E, T], [T, F, F, E, F, T, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5661 (And.intro z_5664 trivial))

theorem z_5666 : le (tf [T, F, F, E, E, T, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, T, E, E, F, E, T] [([T, F, F, E, E, E, F, T, T, E, E, F, E, T], [T, F, F, E, E, F, E, T, T, E, E, F, E, T]), ([T, F, F, E, E, T, F, E, E, T, E, F, E, T], [T, F, F, E, E, T, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5662 (And.intro z_5665 trivial))

theorem z_5667 : le (tf [T, F, F, F, T, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, T, E, E, E, E, E, E, F, T, T] [([T, F, F, F, E, T, E, E, E, E, E, F, T, T], [T, F, F, F, E, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5663 trivial)

theorem z_5668 : le (tf [T, F, F, E, T, F, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, E, T, F, E, T] [([T, F, F, E, E, F, T, E, E, E, T, F, E, T], [T, F, F, E, E, F, T, E, E, F, T, E, E, T]), ([T, F, F, E, T, F, E, E, E, E, E, F, T, T], [T, F, F, F, T, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5641 (And.intro z_5667 trivial))

theorem z_5669 : le (tf [T, F, F, E, T, E, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, T, E, F, E, T] [([T, F, F, E, E, T, F, E, E, T, E, F, E, T], [T, F, F, E, E, T, F, E, E, T, F, E, E, T]), ([T, F, F, E, T, E, F, E, E, E, T, F, E, T], [T, F, F, E, T, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5665 (And.intro z_5668 trivial))

theorem z_5670 : le (tf [T, F, F, E, T, E, E, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, T, E, E, F, E, T] [([T, F, F, E, E, T, E, F, T, E, E, F, E, T], [T, F, F, E, E, T, F, E, T, E, E, F, E, T]), ([T, F, F, E, T, E, E, F, E, T, E, F, E, T], [T, F, F, E, T, E, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5666 (And.intro z_5669 trivial))

theorem z_5671 : le (tf [T, F, F, T, E, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, T, F, E, F, E, T] [([T, F, F, E, T, E, E, E, T, F, E, F, E, T], [T, F, F, E, T, E, E, F, T, E, E, F, E, T]), ([T, F, F, T, E, E, E, E, E, F, T, F, E, T], [T, F, F, T, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5670 (And.intro z_5652 trivial))

theorem z_5672 : le (tf [T, F, T, E, F, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, T, F, E, F, E, T] [([T, F, E, T, F, E, E, E, T, F, E, F, E, T], [T, F, F, T, E, E, E, E, T, F, E, F, E, T]), ([T, F, T, E, F, E, E, E, E, F, T, F, E, T], [T, F, T, F, E, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5671 (And.intro z_5657 trivial))

theorem z_5673 : le (tf [T, E, T, F, F, E, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, F, E, F, T, E] [([E, T, T, F, F, E, E, E, T, F, E, F, T, E], [E, T, T, F, F, E, E, F, T, E, E, F, T, E]), ([T, E, T, F, F, E, E, E, E, F, T, F, T, E], [T, F, T, E, F, E, E, E, E, F, T, F, T, E]), ([T, E, T, F, F, E, E, E, T, F, E, F, E, T], [T, F, T, E, F, E, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2898 (And.intro z_5658 (And.intro z_5672 trivial)))

theorem z_5674 : le (tf [T, F, F, F, E, E, E, E, E, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, E, T, T, T, F, E] [([T, F, F, F, E, E, E, E, E, T, T, E, F, T], [T, F, F, F, E, E, E, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4512 trivial)

theorem z_5675 : le (tf [T, F, F, E, F, E, E, E, T, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, E, T, T, F, E] [([T, F, F, E, F, E, E, E, E, T, T, T, F, E], [T, F, F, F, E, E, E, E, E, T, T, T, F, E]), ([T, F, F, E, F, E, E, E, T, E, T, E, F, T], [T, F, F, E, F, E, E, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5674 (And.intro z_4513 trivial))

theorem z_5676 : le (tf [T, F, F, E, E, F, E, T, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, T, T, F, E] [([T, F, F, E, E, F, E, E, T, E, T, T, F, E], [T, F, F, E, F, E, E, E, T, E, T, T, F, E]), ([T, F, F, E, E, F, E, T, E, E, T, E, F, T], [T, F, F, E, E, F, E, T, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5675 (And.intro z_4515 trivial))

theorem z_5677 : le (tf [T, F, F, E, E, T, F, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, T, T, F, E] [([T, F, F, E, E, E, F, T, E, E, T, T, F, E], [T, F, F, E, E, F, E, T, E, E, T, T, F, E]), ([T, F, F, E, E, T, F, E, E, E, T, E, F, T], [T, F, F, E, E, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5676 (And.intro z_5646 trivial))

theorem z_5678 : le (tf [T, F, F, E, T, E, E, F, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, E, T, T, F, E] [([T, F, F, E, E, T, E, F, E, E, T, T, F, E], [T, F, F, E, E, T, F, E, E, E, T, T, F, E]), ([T, F, F, E, T, E, E, F, E, E, T, E, F, T], [T, F, F, E, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5677 (And.intro z_5649 trivial))

theorem z_5679 : le (tf [T, F, F, T, E, E, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, T, T, F, E] [([T, F, F, E, T, E, E, E, F, E, T, T, F, E], [T, F, F, E, T, E, E, F, E, E, T, T, F, E]), ([T, F, F, T, E, E, E, E, F, E, T, E, F, T], [T, F, F, T, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5678 (And.intro z_5652 trivial))

theorem z_5680 : le (tf [T, F, F, E, F, E, E, E, E, T, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, T, F, T, E, T] [([T, F, F, E, F, E, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4486 trivial)

theorem z_5681 : le (tf [T, F, F, E, F, E, E, E, T, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, E, E, T, F, T] [([T, F, F, E, F, E, E, E, E, T, E, T, F, T], [T, F, F, E, F, E, E, E, E, T, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5680 trivial)

theorem z_5682 : le (tf [T, F, F, E, E, F, E, T, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, E, T, F, T] [([T, F, F, E, E, F, E, E, T, E, E, T, F, T], [T, F, F, E, F, E, E, E, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5681 trivial)

theorem z_5683 : le (tf [T, F, F, E, E, T, F, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, E, T, F, T] [([T, F, F, E, E, E, F, T, E, E, E, T, F, T], [T, F, F, E, E, F, E, T, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5682 trivial)

theorem z_5684 : le (tf [T, F, F, E, T, E, E, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, E, E, T, F, T] [([T, F, F, E, E, T, E, F, E, E, E, T, F, T], [T, F, F, E, E, T, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5683 trivial)

theorem z_5685 : le (tf [T, F, F, E, T, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, T, E, F, T] [([T, F, F, E, E, T, E, E, F, E, T, E, F, T], [T, F, F, E, E, T, E, E, F, E, T, F, E, T]), ([T, F, F, E, T, E, E, E, F, E, E, T, F, T], [T, F, F, E, T, E, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4522 (And.intro z_5684 trivial))

theorem z_5686 : le (tf [T, F, T, F, E, E, E, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, F, E, E, E, T, F, T] [([T, F, E, F, T, E, E, F, E, E, E, T, F, T], [T, F, F, E, T, E, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5684 trivial)

theorem z_5687 : le (tf [T, F, T, F, E, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, F, E, T, E, F, T] [([T, F, E, F, T, E, E, E, F, E, T, E, F, T], [T, F, F, E, T, E, E, E, F, E, T, E, F, T]), ([T, F, T, F, E, E, E, E, F, E, E, T, F, T], [T, F, T, F, E, E, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5685 (And.intro z_5686 trivial))

theorem z_5688 : le (tf [T, F, T, E, F, E, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, F, E, T, T, F, E] [([T, F, E, T, F, E, E, E, F, E, T, T, F, E], [T, F, F, T, E, E, E, E, F, E, T, T, F, E]), ([T, F, T, E, F, E, E, E, F, E, T, E, F, T], [T, F, T, F, E, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5679 (And.intro z_5687 trivial))

theorem z_5689 : le (tf [T, F, F, E, E, T, F, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, E, E, F, T] [([T, F, F, E, E, E, F, T, E, T, E, E, F, T], [T, F, F, E, E, E, F, T, E, T, E, F, E, T]), ([T, F, F, E, E, T, F, E, E, E, T, E, F, T], [T, F, F, E, E, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4516 (And.intro z_5646 trivial))

theorem z_5690 : le (tf [T, F, F, E, T, E, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, T, E, E, F, T] [([T, F, F, E, E, T, E, F, E, T, E, E, F, T], [T, F, F, E, E, T, F, E, E, T, E, E, F, T]), ([T, F, F, E, T, E, E, F, E, E, T, E, F, T], [T, F, F, E, T, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5689 (And.intro z_5649 trivial))

theorem z_5691 : le (tf [T, F, F, T, E, E, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, T, E, E, F, T] [([T, F, F, E, T, E, E, E, F, T, E, E, F, T], [T, F, F, E, T, E, E, F, E, T, E, E, F, T]), ([T, F, F, T, E, E, E, E, F, E, T, E, F, T], [T, F, F, T, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5690 (And.intro z_5652 trivial))

theorem z_5692 : le (tf [T, F, T, E, F, E, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, F, T, E, E, F, T] [([T, F, E, T, F, E, E, E, F, T, E, E, F, T], [T, F, F, T, E, E, E, E, F, T, E, E, F, T]), ([T, F, T, E, F, E, E, E, F, E, T, E, F, T], [T, F, T, F, E, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5691 (And.intro z_5687 trivial))

theorem z_5693 : le (tf [T, E, T, F, F, E, E, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, T, E, T, F, E] [([E, T, T, F, F, E, E, E, F, T, E, T, F, E], [E, T, T, F, F, E, E, F, E, T, E, T, F, E]), ([T, E, T, F, F, E, E, E, F, E, T, T, F, E], [T, F, T, E, F, E, E, E, F, E, T, T, F, E]), ([T, E, T, F, F, E, E, E, F, T, E, E, F, T], [T, F, T, E, F, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3059 (And.intro z_5688 (And.intro z_5692 trivial)))

theorem z_5694 : le (tf [T, E, T, F, F, E, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, F, E, E, E, F, T] [([E, T, T, F, F, E, E, T, F, E, E, E, F, T], [E, T, T, F, F, E, E, T, F, E, E, F, E, T]), ([T, E, T, F, F, E, E, E, F, T, E, E, F, T], [T, F, T, E, F, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2903 (And.intro z_5692 trivial))

theorem z_5695 : le (tf [T, E, T, F, E, F, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, F, T, T, E, F, E] [([E, T, T, F, E, F, E, E, F, T, T, E, F, E], [E, T, T, F, E, F, E, E, F, T, T, F, E, E]), ([T, E, E, F, T, F, E, E, F, T, T, E, F, E], [T, E, E, F, T, F, E, E, F, T, T, F, E, E]), ([T, E, T, F, E, F, E, E, F, T, E, T, F, E], [T, E, T, F, F, E, E, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2920 (And.intro z_5606 (And.intro z_5693 trivial)))

theorem z_5696 : le (tf [T, E, F, E, T, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, E, E, F, T] [([E, T, F, E, T, T, F, F, E, E, E, E, F, T], [E, T, F, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1954 trivial)

theorem z_5697 : le (tf [T, E, E, F, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, E, E, E, T, F, E] [([E, T, E, F, T, T, F, F, E, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, E, T, F, E]), ([T, E, E, F, T, T, F, F, E, E, E, E, F, T], [T, E, F, E, T, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1975 (And.intro z_5696 trivial))

theorem z_5698 : le (tf [T, E, T, F, E, T, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, F, E, E, E, E, F, T] [([E, T, T, F, E, T, F, F, E, E, E, E, F, T], [E, T, T, F, F, T, E, F, E, E, E, E, F, T]), ([T, E, E, F, T, T, F, F, E, E, E, E, F, T], [T, E, F, E, T, T, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3092 (And.intro z_5696 trivial))

theorem z_5699 : le (tf [E, T, F, E, T, T, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, T, F, E, E, E, F] [([E, E, F, T, T, T, F, E, T, F, E, E, E, F], [E, E, F, T, T, T, F, E, T, F, E, E, F, E]), ([E, T, F, E, T, E, F, T, T, F, E, E, E, F], [E, T, F, E, T, E, F, T, T, F, E, E, F, E]), ([E, T, F, E, T, T, F, E, E, F, T, E, E, F], [E, T, F, E, T, T, F, E, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2074 (And.intro z_2120 (And.intro z_2121 trivial)))

theorem z_5700 : le (tf [E, T, F, E, T, F, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, T, F, E, E, E, F] [([E, E, F, T, T, F, E, T, T, F, E, E, E, F], [E, E, F, T, T, F, E, T, T, F, E, E, F, E]), ([E, T, F, E, E, F, T, T, T, F, E, E, E, F], [E, T, F, E, E, F, T, T, T, F, E, E, F, E]), ([E, T, F, E, T, F, E, T, E, F, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2072 (And.intro z_2130 (And.intro z_4559 trivial)))

theorem z_5701 : le (tf [T, E, F, E, E, F, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, T, E, E, F] [([E, T, F, E, E, F, T, T, F, E, T, E, E, F], [E, T, F, E, E, F, T, T, F, E, T, E, F, E]), ([T, E, F, E, E, F, T, E, F, T, T, E, E, F], [T, F, E, E, E, F, T, E, F, T, T, E, E, F]), ([T, E, F, E, E, F, T, T, F, E, E, T, E, F], [T, F, E, E, E, F, T, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2110 (And.intro z_4564 (And.intro z_4579 trivial)))

theorem z_5702 : le (tf [T, E, F, E, E, F, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, T, F, E, E, E, F] [([E, T, F, E, E, F, T, T, T, F, E, E, E, F], [E, T, F, E, E, F, T, T, T, F, E, E, F, E]), ([T, E, F, E, E, F, T, T, E, F, T, E, E, F], [T, E, F, E, E, F, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2130 (And.intro z_5701 trivial))

theorem z_5703 : le (tf [T, E, E, F, T, F, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, T, E, E, F] [([E, T, E, F, T, F, E, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([T, E, E, F, E, F, T, T, F, E, T, E, E, F], [T, E, F, E, E, F, T, T, F, E, T, E, E, F]), ([T, E, E, F, T, F, E, E, F, T, T, E, E, F], [T, E, F, E, T, F, E, E, F, T, T, E, E, F]), ([T, E, E, F, T, F, E, T, F, E, E, T, E, F], [T, E, F, E, T, F, E, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4559 (And.intro z_5701 (And.intro z_4572 (And.intro z_4581 trivial))))

theorem z_5704 : le (tf [T, E, E, F, T, F, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, T, F, E, E, E, F] [([E, T, E, F, T, F, E, T, T, F, E, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, E, F, T, T, T, F, E, E, E, F], [T, E, F, E, E, F, T, T, T, F, E, E, E, F]), ([T, E, E, F, T, F, E, T, E, F, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5700 (And.intro z_5702 (And.intro z_5703 trivial)))

theorem z_5705 : le (tf [E, T, F, E, T, T, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, F, E, T, E, E, F] [([E, E, F, T, T, T, F, E, F, E, T, E, E, F], [E, E, F, T, T, T, F, E, F, E, T, E, F, E]), ([E, T, F, E, T, E, F, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F]), ([E, T, F, E, T, T, F, E, F, E, E, T, E, F], [E, T, F, E, T, T, F, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3052 (And.intro z_4559 (And.intro z_2018 trivial)))

theorem z_5706 : le (tf [T, E, E, F, T, T, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, F, E, T, E, E, F] [([E, T, E, F, T, T, F, E, F, E, T, E, E, F], [E, T, F, E, T, T, F, E, F, E, T, E, E, F]), ([T, E, E, F, T, E, F, T, F, E, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F]), ([T, E, E, F, T, T, F, E, F, E, E, T, E, F], [T, E, F, E, T, T, F, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5705 (And.intro z_5703 (And.intro z_4587 trivial)))

theorem z_5707 : le (tf [T, E, E, F, T, T, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, T, F, E, E, E, F] [([E, T, E, F, T, T, F, E, T, F, E, E, E, F], [E, T, F, E, T, T, F, E, T, F, E, E, E, F]), ([T, E, E, F, T, E, F, T, T, F, E, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, T, T, F, E, E, F, T, E, E, F], [T, E, E, F, T, T, F, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5699 (And.intro z_5704 (And.intro z_5706 trivial)))

theorem z_5708 : le (tf [T, E, T, F, F, E, E, F, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, F, T, E, E, T, E, F] [([E, T, T, F, F, E, E, F, T, E, E, T, E, F], [E, T, T, F, F, E, E, F, T, E, E, T, F, E]), ([T, E, T, F, F, E, E, F, E, T, E, T, E, F], [T, E, T, F, F, E, E, F, E, T, E, T, F, E]), ([T, E, T, F, F, E, E, F, T, E, E, E, T, F], [T, E, T, F, F, E, E, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2928 (And.intro z_5566 (And.intro z_5548 trivial)))

theorem z_5709 : le (tf [T, E, T, F, F, E, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, F, T, E, E, F] [([E, T, T, F, F, E, E, E, T, F, T, E, E, F], [E, T, T, F, F, E, E, E, T, F, T, E, F, E]), ([T, E, T, F, F, E, E, E, T, F, E, T, E, F], [T, E, T, F, F, E, E, F, T, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2929 (And.intro z_5708 trivial))

theorem z_5710 : le (tf [T, F, F, E, E, T, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, T, F, T, E] [([T, F, F, E, E, E, F, T, E, E, T, F, T, E], [T, F, F, E, E, F, E, T, E, E, T, F, T, E]), ([T, F, F, E, E, T, F, E, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4328 (And.intro z_5537 trivial))

theorem z_5711 : le (tf [T, F, F, E, E, T, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, E, E, T, F] [([T, F, F, E, E, E, F, T, E, T, E, E, T, F], [T, F, F, E, E, E, F, T, E, T, E, F, T, E]), ([T, F, F, E, E, T, F, E, E, E, T, E, T, F], [T, F, F, E, E, T, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4330 (And.intro z_5710 trivial))

theorem z_5712 : le (tf [T, F, F, E, T, E, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, E, T, F, T, E] [([T, F, F, E, E, T, E, F, E, E, T, F, T, E], [T, F, F, E, E, T, F, E, E, E, T, F, T, E]), ([T, F, F, E, T, E, E, F, E, E, T, F, E, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5710 (And.intro z_5539 trivial))

theorem z_5713 : le (tf [T, F, F, E, T, E, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, T, E, E, T, F] [([T, F, F, E, E, T, E, F, E, T, E, E, T, F], [T, F, F, E, E, T, F, E, E, T, E, E, T, F]), ([T, F, F, E, T, E, E, F, E, E, T, E, T, F], [T, F, F, E, T, E, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5711 (And.intro z_5712 trivial))

theorem z_5714 : le (tf [T, F, F, T, E, E, F, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, E, E, F, T, T] [([T, F, F, E, T, E, F, E, E, E, E, F, T, T], [T, F, F, E, T, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5538 trivial)

theorem z_5715 : le (tf [T, F, F, T, E, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, E, T, F, E, T] [([T, F, F, E, T, E, E, F, E, E, T, F, E, T], [T, F, F, E, T, E, F, E, E, E, T, F, E, T]), ([T, F, F, T, E, E, E, F, E, E, E, F, T, T], [T, F, F, T, E, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5539 (And.intro z_5714 trivial))

theorem z_5716 : le (tf [T, F, F, T, E, E, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, T, F, T, E] [([T, F, F, E, T, E, E, E, F, E, T, F, T, E], [T, F, F, E, T, E, E, F, E, E, T, F, T, E]), ([T, F, F, T, E, E, E, E, F, E, T, F, E, T], [T, F, F, T, E, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5712 (And.intro z_5715 trivial))

theorem z_5717 : le (tf [T, F, F, T, E, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, T, E, E, T, F] [([T, F, F, E, T, E, E, E, F, T, E, E, T, F], [T, F, F, E, T, E, E, F, E, T, E, E, T, F]), ([T, F, F, T, E, E, E, E, F, E, T, E, T, F], [T, F, F, T, E, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5713 (And.intro z_5716 trivial))

theorem z_5718 : le (tf [T, F, E, T, F, E, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, T, F, E, E, E, T, F] [([E, F, T, T, F, E, E, T, F, E, E, E, T, F], [E, F, T, T, F, E, E, T, F, E, E, F, T, E]), ([T, F, E, E, F, T, E, T, F, E, E, E, T, F], [T, F, E, E, F, T, E, T, F, E, E, F, T, E]), ([T, F, E, T, F, E, E, E, F, T, E, E, T, F], [T, F, F, T, E, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4591 (And.intro z_4389 (And.intro z_5717 trivial)))

theorem z_5719 : le (tf [T, F, F, E, F, E, E, E, E, T, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, T, F, T, T, E] [([T, F, F, E, F, E, E, E, E, T, F, T, E, T], [T, F, F, F, E, E, E, E, E, T, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4684 trivial)

theorem z_5720 : le (tf [T, F, F, E, E, F, E, E, T, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, E, F, T, T, E] [([T, F, F, E, E, F, E, E, E, T, F, T, T, E], [T, F, F, E, F, E, E, E, E, T, F, T, T, E]), ([T, F, F, E, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5719 (And.intro z_5571 trivial))

theorem z_5721 : le (tf [T, F, F, E, E, F, E, E, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, T, F, E, E, T] [([T, F, F, E, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5571 trivial)

theorem z_5722 : le (tf [T, F, F, E, E, E, F, E, T, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, T, F, E, T, E] [([T, F, F, E, E, E, F, E, T, E, F, T, T, E], [T, F, F, E, E, F, E, E, T, E, F, T, T, E]), ([T, F, F, E, E, E, F, E, T, T, F, E, E, T], [T, F, F, E, E, F, E, E, T, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5720 (And.intro z_5721 trivial))

theorem z_5723 : le (tf [T, F, F, E, F, E, E, T, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, F, T, T, E] [([T, F, F, E, F, E, E, E, T, E, F, T, T, E], [T, F, F, E, F, E, E, E, T, F, E, T, T, E]), ([T, F, F, E, F, E, E, T, E, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4319 (And.intro z_5531 trivial))

theorem z_5724 : le (tf [T, F, F, E, E, F, T, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, F, T, T, E] [([T, F, F, E, E, F, E, T, E, E, F, T, T, E], [T, F, F, E, F, E, E, T, E, E, F, T, T, E]), ([T, F, F, E, E, F, T, E, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5723 (And.intro z_5551 trivial))

theorem z_5725 : le (tf [T, F, F, E, E, E, T, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, T, F, E, T, E] [([T, F, F, E, E, E, E, F, T, T, F, E, T, E], [T, F, F, E, E, E, F, E, T, T, F, E, T, E]), ([T, F, F, E, E, E, T, F, E, E, F, T, T, E], [T, F, F, E, E, F, T, E, E, E, F, T, T, E]), ([T, F, F, E, E, E, T, F, E, T, F, E, E, T], [T, F, F, E, E, F, T, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5722 (And.intro z_5724 (And.intro z_5570 trivial)))

theorem z_5726 : le (tf [T, F, F, E, F, E, E, T, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, T, E, E, F, E, T] [([T, F, F, E, F, E, E, T, E, T, E, F, E, T], [T, F, F, E, F, E, E, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5569 trivial)

theorem z_5727 : le (tf [T, F, F, E, E, F, T, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, T, E, E, F, E, T] [([T, F, F, E, E, F, E, T, T, E, E, F, E, T], [T, F, F, E, F, E, E, T, T, E, E, F, E, T]), ([T, F, F, E, E, F, T, E, E, T, E, F, E, T], [T, F, F, E, E, F, T, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5726 (And.intro z_5570 trivial))

theorem z_5728 : le (tf [T, F, F, E, E, E, T, F, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, T, E, E, F, T, E] [([T, F, F, E, E, E, T, F, E, T, E, F, T, E], [T, F, F, E, E, E, T, F, E, T, F, E, T, E]), ([T, F, F, E, E, E, T, F, T, E, E, F, E, T], [T, F, F, E, E, F, T, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5725 (And.intro z_5727 trivial))

theorem z_5729 : le (tf [T, F, F, E, E, T, E, F, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, E, E, E, T, F] [([T, F, F, E, E, E, T, F, T, E, E, E, T, F], [T, F, F, E, E, E, T, F, T, E, E, F, T, E]), ([T, F, F, E, E, T, E, F, E, T, E, E, T, F], [T, F, F, E, E, T, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5728 (And.intro z_5711 trivial))

theorem z_5730 : le (tf [T, F, F, E, T, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, T, F, E, T] [([T, F, F, E, E, T, E, E, F, E, T, F, E, T], [T, F, F, E, E, T, E, F, E, E, T, F, E, T]), ([T, F, F, E, T, E, E, E, F, E, E, F, T, T], [T, F, F, E, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4342 (And.intro z_4362 trivial))

theorem z_5731 : le (tf [T, F, F, E, T, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, E, F, T, F, T, E] [([T, F, F, E, E, T, E, E, E, F, T, F, T, E], [T, F, F, E, E, T, E, E, F, E, T, F, T, E]), ([T, F, F, E, T, E, E, E, E, F, T, F, E, T], [T, F, F, E, T, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4343 (And.intro z_5730 trivial))

theorem z_5732 : le (tf [T, F, F, E, T, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, T, F, E, E, T, F] [([T, F, F, E, E, T, E, E, T, F, E, E, T, F], [T, F, F, E, E, T, E, F, T, E, E, E, T, F]), ([T, F, F, E, T, E, E, E, E, F, T, E, T, F], [T, F, F, E, T, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5729 (And.intro z_5731 trivial))

theorem z_5733 : le (tf [T, F, T, F, E, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, F, E, E, E, F, T, T] [([T, F, E, F, T, E, E, F, E, E, E, F, T, T], [T, F, F, E, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4362 trivial)

theorem z_5734 : le (tf [T, F, T, F, E, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, F, E, T, F, E, T] [([T, F, E, F, T, E, E, E, F, E, T, F, E, T], [T, F, F, E, T, E, E, E, F, E, T, F, E, T]), ([T, F, T, F, E, E, E, E, F, E, E, F, T, T], [T, F, T, F, E, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5730 (And.intro z_5733 trivial))

theorem z_5735 : le (tf [T, F, T, F, E, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, E, F, T, F, T, E] [([T, F, E, F, T, E, E, E, E, F, T, F, T, E], [T, F, F, E, T, E, E, E, E, F, T, F, T, E]), ([T, F, T, F, E, E, E, E, E, F, T, F, E, T], [T, F, T, F, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5731 (And.intro z_5734 trivial))

theorem z_5736 : le (tf [T, F, T, F, E, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, T, F, E, E, T, F] [([T, F, E, F, T, E, E, E, T, F, E, E, T, F], [T, F, F, E, T, E, E, E, T, F, E, E, T, F]), ([T, F, T, F, E, E, E, E, E, F, T, E, T, F], [T, F, T, F, E, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5732 (And.intro z_5735 trivial))

theorem z_5737 : le (tf [T, F, T, E, F, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, T, E, F, E, E, T, F] [([T, F, E, T, F, E, E, T, E, F, E, E, T, F], [T, F, E, T, F, E, E, T, F, E, E, E, T, F]), ([T, F, T, E, F, E, E, E, T, F, E, E, T, F], [T, F, T, F, E, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5718 (And.intro z_5736 trivial))

theorem z_5738 : le (tf [T, E, T, F, F, E, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, F, E, T, E, F] [([E, T, T, F, F, E, E, T, E, F, E, T, E, F], [E, T, T, F, F, E, E, T, E, F, E, T, F, E]), ([T, E, T, F, F, E, E, E, T, F, E, T, E, F], [T, E, T, F, F, E, E, F, T, E, E, T, E, F]), ([T, E, T, F, F, E, E, T, E, F, E, E, T, F], [T, F, T, E, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2934 (And.intro z_5708 (And.intro z_5737 trivial)))

theorem z_5739 : le (tf [T, E, T, F, E, F, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, E, F, T, E, E, F] [([E, T, T, F, E, F, E, T, E, F, T, E, E, F], [E, T, T, F, E, F, E, T, E, F, T, E, F, E]), ([T, E, E, F, T, F, E, T, E, F, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F]), ([T, E, T, F, E, F, E, E, T, F, T, E, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F]), ([T, E, T, F, E, F, E, T, E, F, E, T, E, F], [T, E, T, F, F, E, E, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2935 (And.intro z_5703 (And.intro z_5709 (And.intro z_5738 trivial))))

theorem z_5740 : le (tf [T, E, T, F, E, E, F, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, T, F, E, E, E, F] [([E, T, T, F, E, E, F, T, T, F, E, E, E, F], [E, T, T, F, E, E, F, T, T, F, E, E, F, E]), ([T, E, E, F, T, E, F, T, T, F, E, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, T, F, E, E, F, T, E, F, T, E, E, F], [T, E, T, F, E, F, E, T, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2936 (And.intro z_5704 (And.intro z_5739 trivial)))

theorem z_5741 : le (tf [E, T, T, F, F, E, T, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, F, E, E, E, F, T, E] [([E, T, T, F, F, E, E, F, T, E, E, F, T, E], [E, T, T, F, F, E, F, E, T, E, E, F, T, E]), ([E, T, T, F, F, E, T, F, E, E, E, F, E, T], [E, T, T, F, F, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2870 (And.intro z_2915 trivial))

theorem z_5742 : le (tf [T, E, T, F, F, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, F, E, E, E, E, T, F] [([E, T, T, F, F, E, T, F, E, E, E, E, T, F], [E, T, T, F, F, E, T, F, E, E, E, F, T, E]), ([T, E, T, F, F, E, E, F, T, E, E, E, T, F], [T, E, T, F, F, E, E, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5741 (And.intro z_5548 trivial))

theorem z_5743 : le (tf [T, E, T, F, F, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, F, E, E, T, E, F] [([E, T, T, F, F, E, T, E, F, E, E, T, E, F], [E, T, T, F, F, E, T, E, F, E, E, T, F, E]), ([T, E, T, F, F, E, E, T, F, E, E, T, E, F], [T, E, T, F, F, E, E, T, F, E, E, T, F, E]), ([T, E, T, F, F, E, T, E, F, E, E, E, T, F], [T, E, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 (And.intro z_5582 (And.intro z_5742 trivial)))

theorem z_5744 : le (tf [E, T, T, F, F, T, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, F, E, E, E, E, T, F] [([E, T, T, F, F, E, T, F, E, E, E, E, T, F], [E, T, T, F, F, E, T, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5741 trivial)

theorem z_5745 : le (tf [T, E, T, F, F, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, F, E, E, E, T, F] [([E, T, T, F, F, T, E, E, F, E, E, E, T, F], [E, T, T, F, F, T, E, F, E, E, E, E, T, F]), ([T, E, T, F, F, E, T, E, F, E, E, E, T, F], [T, E, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5744 (And.intro z_5742 trivial))

theorem z_5746 : le (tf [T, E, T, F, F, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, E, F, E, T, E, F] [([E, T, T, F, F, T, E, E, E, F, E, T, E, F], [E, T, T, F, F, T, E, E, E, F, E, T, F, E]), ([T, E, T, F, F, E, T, E, E, F, E, T, E, F], [T, E, T, F, F, E, T, E, F, E, E, T, E, F]), ([T, E, T, F, F, T, E, E, E, F, E, E, T, F], [T, E, T, F, F, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2946 (And.intro z_5743 (And.intro z_5745 trivial)))

theorem z_5747 : le (tf [T, E, T, F, E, T, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, F, T, E, E, F] [([E, T, T, F, E, T, F, E, E, F, T, E, E, F], [E, T, T, F, E, T, F, E, E, F, T, E, F, E]), ([T, E, E, F, T, T, F, E, E, F, T, E, E, F], [T, E, E, F, T, T, F, E, F, E, T, E, E, F]), ([T, E, T, F, E, E, F, T, E, F, T, E, E, F], [T, E, T, F, E, F, E, T, E, F, T, E, E, F]), ([T, E, T, F, E, T, F, E, E, F, E, T, E, F], [T, E, T, F, F, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2947 (And.intro z_5706 (And.intro z_5739 (And.intro z_5746 trivial))))

theorem z_5748 : le (tf [E, F, E, T, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, F, T, E, E, E, E, F] [([E, F, E, T, T, T, F, F, E, T, E, E, E, F], [E, F, E, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2133 trivial)

theorem z_5749 : le (tf [E, T, F, E, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, F, T, E, E, E, E, F] [([E, E, F, T, T, T, F, F, T, E, E, E, E, F], [E, F, E, T, T, T, F, F, T, E, E, E, E, F]), ([E, T, F, E, T, T, F, F, E, T, E, E, E, F], [E, T, F, E, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5748 (And.intro z_2134 trivial))

theorem z_5750 : le (tf [F, E, E, T, T, T, F, F, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, E, F, T, E, E] [([F, E, E, T, T, T, F, F, E, E, F, E, T, E], [F, E, E, T, T, T, F, F, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1946 trivial)

theorem z_5751 : le (tf [F, E, E, T, T, T, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, E, T, E, F, E] [([F, E, E, T, T, T, F, F, E, E, E, T, F, E], [F, E, E, T, T, T, F, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5750 trivial)

theorem z_5752 : le (tf [F, E, T, E, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, T, T, F, F, E, E, E, T, F, E] [([F, E, E, T, T, T, F, F, E, E, E, T, F, E], [F, E, E, T, T, T, F, F, E, E, F, T, E, E]), ([F, E, T, E, T, T, F, F, E, E, E, E, F, T], [F, E, T, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5750 (And.intro z_5609 trivial))

theorem z_5753 : le (tf [F, E, T, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, T, F, F, E, E, T, E, E, F] [([F, E, E, T, T, T, F, F, E, E, T, E, E, F], [F, E, E, T, T, T, F, F, E, E, T, E, F, E]), ([F, E, T, E, T, T, F, F, E, E, E, T, E, F], [F, E, T, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5751 (And.intro z_5752 trivial))

theorem z_5754 : le (tf [T, F, E, E, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, E, T, F, E] [([E, F, T, E, T, T, F, F, E, E, E, T, F, E], [F, E, T, E, T, T, F, F, E, E, E, T, F, E]), ([T, F, E, E, T, T, F, F, E, E, E, E, F, T], [T, F, E, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5752 (And.intro z_5610 trivial))

theorem z_5755 : le (tf [T, F, E, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, T, E, E, F] [([E, F, T, E, T, T, F, F, E, E, T, E, E, F], [F, E, T, E, T, T, F, F, E, E, T, E, E, F]), ([T, F, E, E, T, T, F, F, E, E, E, T, E, F], [T, F, E, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5753 (And.intro z_5754 trivial))

theorem z_5756 : le (tf [T, E, F, E, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, T, E, E, E, F] [([E, T, F, E, T, T, F, F, E, T, E, E, E, F], [E, T, F, E, T, T, F, F, E, T, E, E, F, E]), ([T, E, F, E, T, T, F, F, E, E, T, E, E, F], [T, F, E, E, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2134 (And.intro z_5755 trivial))

theorem z_5757 : le (tf [T, E, E, F, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, T, E, E, E, E, F] [([E, T, E, F, T, T, F, F, T, E, E, E, E, F], [E, T, F, E, T, T, F, F, T, E, E, E, E, F]), ([T, E, E, F, T, T, F, F, E, T, E, E, E, F], [T, E, F, E, T, T, F, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5749 (And.intro z_5756 trivial))

theorem z_5758 : le (tf [F, E, E, T, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, E, T, F, E, E] [([F, E, E, T, T, T, F, F, E, E, E, F, T, E], [F, E, E, T, T, T, F, F, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1547 trivial)

theorem z_5759 : le (tf [F, E, E, T, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, T, E, E, F, E] [([F, E, E, T, T, T, F, F, E, E, T, E, F, E], [F, E, E, T, T, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5758 trivial)

theorem z_5760 : le (tf [F, E, E, T, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, T, E, E, E, E, F] [([F, E, E, T, T, T, F, F, E, T, E, E, E, F], [F, E, E, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5759 trivial)

theorem z_5761 : le (tf [F, E, T, E, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, T, T, F, F, E, E, E, F, T, E] [([F, E, E, T, T, T, F, F, E, E, E, F, T, E], [F, E, E, T, T, T, F, F, E, E, F, E, T, E]), ([F, E, T, E, T, T, F, F, E, E, E, F, E, T], [F, E, T, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1547 (And.intro z_1512 trivial))

theorem z_5762 : le (tf [E, F, T, E, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, E, E, T, F, E, E] [([E, F, E, T, T, T, F, F, E, E, T, F, E, E], [F, E, E, T, T, T, F, F, E, E, T, F, E, E]), ([E, F, T, E, T, T, F, F, E, E, E, F, T, E], [F, E, T, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5758 (And.intro z_5761 trivial))

theorem z_5763 : le (tf [E, F, T, E, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, E, T, E, E, F, E] [([E, F, E, T, T, T, F, F, E, T, E, E, F, E], [F, E, E, T, T, T, F, F, E, T, E, E, F, E]), ([E, F, T, E, T, T, F, F, E, E, T, E, F, E], [E, F, T, E, T, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5759 (And.intro z_5762 trivial))

theorem z_5764 : le (tf [E, F, T, E, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, T, E, E, E, E, F] [([E, F, E, T, T, T, F, F, T, E, E, E, E, F], [F, E, E, T, T, T, F, F, T, E, E, E, E, F]), ([E, F, T, E, T, T, F, F, E, T, E, E, E, F], [E, F, T, E, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5760 (And.intro z_5763 trivial))

theorem z_5765 : le (tf [E, T, F, E, T, T, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, F, E, E, T, E, F, E] [([E, E, F, T, T, T, F, F, E, E, T, E, F, E], [E, E, F, T, T, T, F, F, E, E, T, F, E, E]), ([E, T, F, E, T, T, F, F, E, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1952 (And.intro z_1553 trivial))

theorem z_5766 : le (tf [E, T, F, E, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, F, E, T, E, E, E, F] [([E, E, F, T, T, T, F, F, E, T, E, E, E, F], [E, E, F, T, T, T, F, F, E, T, E, E, F, E]), ([E, T, F, E, T, T, F, F, E, E, T, E, E, F], [E, T, F, E, T, T, F, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2135 (And.intro z_5765 trivial))

theorem z_5767 : le (tf [E, T, E, F, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, F, T, E, E, E, E, F] [([E, E, T, F, T, T, F, F, T, E, E, E, E, F], [E, F, T, E, T, T, F, F, T, E, E, E, E, F]), ([E, T, E, F, T, T, F, F, E, T, E, E, E, F], [E, T, F, E, T, T, F, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5764 (And.intro z_5766 trivial))

theorem z_5768 : le (tf [T, E, F, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, T, E, E, F] [([E, T, F, E, T, T, F, F, E, E, T, E, E, F], [E, T, F, E, T, T, F, F, E, E, T, E, F, E]), ([T, E, F, E, T, T, F, F, E, E, E, T, E, F], [T, E, F, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5765 (And.intro z_5587 trivial))

theorem z_5769 : le (tf [T, E, E, F, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, E, T, E, E, E, F] [([E, T, E, F, T, T, F, F, E, T, E, E, E, F], [E, T, F, E, T, T, F, F, E, T, E, E, E, F]), ([T, E, E, F, T, T, F, F, E, E, T, E, E, F], [T, E, F, E, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5766 (And.intro z_5768 trivial))

theorem z_5770 : le (tf [E, E, F, T, T, T, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, T, F, E, E, E, F] [([E, E, F, T, T, E, F, T, T, F, E, E, E, F], [E, E, F, T, T, F, E, T, T, F, E, E, E, F]), ([E, E, F, T, T, T, F, E, E, F, T, E, E, F], [E, E, F, T, T, T, F, E, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4617 (And.intro z_3021 trivial))

theorem z_5771 : le (tf [T, F, E, E, E, F, E, T, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, T, E, F, E] [([E, F, T, E, E, F, E, T, F, T, T, E, F, E], [E, F, T, E, F, E, E, T, F, T, T, E, F, E]), ([T, F, E, E, E, F, E, T, F, T, E, T, F, E], [T, F, E, E, F, E, E, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3113 (And.intro z_4680 trivial))

theorem z_5772 : le (tf [T, E, F, E, E, F, T, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, F, T, T, E, F, E] [([E, T, F, E, E, F, T, E, F, T, T, E, F, E], [E, T, F, E, F, E, T, E, F, T, T, E, F, E]), ([T, E, F, E, E, F, E, T, F, T, T, E, F, E], [T, F, E, E, E, F, E, T, F, T, T, E, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, T, F, E], [T, F, E, E, E, F, T, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2109 (And.intro z_5771 (And.intro z_4683 trivial)))

theorem z_5773 : le (tf [T, F, E, E, E, F, T, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, F, E, E, E, F, T] [([E, F, T, E, E, F, T, T, F, E, E, E, F, T], [F, E, T, E, E, F, T, T, F, E, E, E, F, T]), ([T, F, E, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, F, E, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_933 (And.intro z_4682 trivial))

theorem z_5774 : le (tf [T, E, F, E, E, F, T, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, E, T, F, E] [([E, T, F, E, E, F, T, T, F, E, E, T, F, E], [E, T, F, E, F, E, T, T, F, E, E, T, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, T, F, E], [T, F, E, E, E, F, T, E, F, T, E, T, F, E]), ([T, E, F, E, E, F, T, T, F, E, E, E, F, T], [T, F, E, E, E, F, T, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2007 (And.intro z_4683 (And.intro z_5773 trivial)))

theorem z_5775 : le (tf [T, E, E, F, E, F, T, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, E, T, E, F, E] [([E, T, E, F, E, F, T, T, F, E, T, E, F, E], [E, T, F, E, E, F, T, T, F, E, T, E, F, E]), ([T, E, E, F, E, F, T, E, F, T, T, E, F, E], [T, E, F, E, E, F, T, E, F, T, T, E, F, E]), ([T, E, E, F, E, F, T, T, F, E, E, T, F, E], [T, E, F, E, E, F, T, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2110 (And.intro z_5772 (And.intro z_5774 trivial)))

theorem z_5776 : le (tf [T, E, E, F, E, F, T, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, F, E, E, F, E] [([E, T, E, F, E, F, T, T, T, F, E, E, F, E], [E, T, F, E, E, F, T, T, T, F, E, E, F, E]), ([T, E, E, F, E, F, T, T, E, F, T, E, F, E], [T, E, E, F, E, F, T, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2130 (And.intro z_5775 trivial))

theorem z_5777 : le (tf [T, F, E, F, E, E, E, F, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, T, T, E, F, E, T] [([E, F, T, F, E, E, E, F, T, T, E, F, E, T], [F, E, T, F, E, E, E, F, T, T, E, F, E, T]), ([T, F, E, F, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_849 (And.intro z_4026 trivial))

theorem z_5778 : le (tf [T, F, E, E, F, E, E, F, T, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, F, T, T, E, F, T, E] [([E, F, T, E, F, E, E, F, T, T, E, F, T, E], [F, E, T, E, F, E, E, F, T, T, E, F, T, E]), ([T, F, E, E, F, E, E, F, T, E, T, F, T, E], [T, F, E, F, E, E, E, F, T, E, T, F, T, E]), ([T, F, E, E, F, E, E, F, T, T, E, F, E, T], [T, F, E, F, E, E, E, F, T, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_850 (And.intro z_4349 (And.intro z_5777 trivial)))

theorem z_5779 : le (tf [T, F, E, E, E, F, E, F, T, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, F, T, T, T, F, E, E] [([E, F, T, E, E, F, E, F, T, T, T, F, E, E], [F, E, T, E, E, F, E, F, T, T, T, F, E, E]), ([T, F, E, E, E, F, E, F, T, T, E, F, T, E], [T, F, E, E, F, E, E, F, T, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3127 (And.intro z_5778 trivial))

theorem z_5780 : le (tf [T, F, E, E, F, E, T, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, F, E, T, E, F, E, T] [([E, F, T, E, F, E, T, F, E, T, E, F, E, T], [F, E, T, E, F, E, T, F, E, T, E, F, E, T]), ([T, F, E, E, F, E, E, F, T, T, E, F, E, T], [T, F, E, F, E, E, E, F, T, T, E, F, E, T]), ([T, F, E, E, F, E, T, F, E, E, T, F, E, T], [T, F, E, F, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_851 (And.intro z_5777 (And.intro z_4350 trivial)))

theorem z_5781 : le (tf [T, F, E, E, E, F, T, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, F, E, T, E, F, T, E] [([E, F, T, E, E, F, T, F, E, T, E, F, T, E], [E, F, T, E, F, E, T, F, E, T, E, F, T, E]), ([T, F, E, E, E, F, E, F, T, T, E, F, T, E], [T, F, E, E, F, E, E, F, T, T, E, F, T, E]), ([T, F, E, E, E, F, T, F, E, E, T, F, T, E], [T, F, E, E, F, E, T, F, E, E, T, F, T, E]), ([T, F, E, E, E, F, T, F, E, T, E, F, E, T], [T, F, E, E, F, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_852 (And.intro z_5778 (And.intro z_4351 (And.intro z_5780 trivial))))

theorem z_5782 : le (tf [T, E, F, E, E, F, T, F, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, F, E, T, T, F, E, E] [([E, T, F, E, E, F, T, F, E, T, T, F, E, E], [E, T, F, E, F, E, T, F, E, T, T, F, E, E]), ([T, E, F, E, E, F, E, F, T, T, T, F, E, E], [T, F, E, E, E, F, E, F, T, T, T, F, E, E]), ([T, E, F, E, E, F, T, F, E, T, E, F, T, E], [T, F, E, E, E, F, T, F, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1459 (And.intro z_5779 (And.intro z_5781 trivial)))

theorem z_5783 : le (tf [T, F, E, E, E, F, T, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, F, T, E, E, F, E, T] [([E, F, T, E, E, F, T, F, T, E, E, F, E, T], [F, E, T, E, E, F, T, F, T, E, E, F, E, T]), ([T, F, E, E, E, F, T, F, E, T, E, F, E, T], [T, F, E, E, F, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3129 (And.intro z_5780 trivial))

theorem z_5784 : le (tf [T, E, F, E, E, F, T, F, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, F, T, E, E, F, T, E] [([E, T, F, E, E, F, T, F, T, E, E, F, T, E], [E, T, F, E, F, E, T, F, T, E, E, F, T, E]), ([T, E, F, E, E, F, T, F, E, T, E, F, T, E], [T, F, E, E, E, F, T, F, E, T, E, F, T, E]), ([T, E, F, E, E, F, T, F, T, E, E, F, E, T], [T, F, E, E, E, F, T, F, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2112 (And.intro z_5781 (And.intro z_5783 trivial)))

theorem z_5785 : le (tf [T, E, E, F, E, F, T, F, T, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, F, T, E, T, F, E, E] [([E, T, E, F, E, F, T, F, T, E, T, F, E, E], [E, T, F, E, E, F, T, F, T, E, T, F, E, E]), ([T, E, E, F, E, F, T, F, E, T, T, F, E, E], [T, E, F, E, E, F, T, F, E, T, T, F, E, E]), ([T, E, E, F, E, F, T, F, T, E, E, F, T, E], [T, E, F, E, E, F, T, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2113 (And.intro z_5782 (And.intro z_5784 trivial)))

theorem z_5786 : le (tf [T, E, F, E, T, F, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, F, E, F, T, E] [([E, T, F, E, T, F, E, E, T, F, E, F, T, E], [E, T, F, E, T, F, E, F, T, E, E, F, T, E]), ([T, E, F, E, E, F, T, E, T, F, E, F, T, E], [T, E, F, E, E, F, T, F, T, E, E, F, T, E]), ([T, E, F, E, T, F, E, E, E, F, T, F, T, E], [T, F, E, E, T, F, E, E, E, F, T, F, T, E]), ([T, E, F, E, T, F, E, E, T, F, E, F, E, T], [T, F, E, E, T, F, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2117 (And.intro z_5784 (And.intro z_4662 (And.intro z_4666 trivial))))

theorem z_5787 : le (tf [T, E, E, F, T, F, E, E, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, F, T, F, E, E] [([E, T, E, F, T, F, E, E, T, F, T, F, E, E], [E, T, F, E, T, F, E, E, T, F, T, F, E, E]), ([T, E, E, F, E, F, T, E, T, F, T, F, E, E], [T, E, E, F, E, F, T, F, T, E, T, F, E, E]), ([T, E, E, F, T, F, E, E, T, F, E, F, T, E], [T, E, F, E, T, F, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2118 (And.intro z_5785 (And.intro z_5786 trivial)))

theorem z_5788 : le (tf [T, E, F, E, T, F, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, F, E, E, E, F, T] [([E, T, F, E, T, F, E, T, F, E, E, E, F, T], [F, T, E, E, T, F, E, T, F, E, E, E, F, T]), ([T, E, F, E, E, F, T, T, F, E, E, E, F, T], [T, F, E, E, E, F, T, T, F, E, E, E, F, T]), ([T, E, F, E, T, F, E, E, F, T, E, E, F, T], [T, F, E, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2014 (And.intro z_5773 (And.intro z_4692 trivial)))

theorem z_5789 : le (tf [T, E, E, F, T, F, E, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, T, F, E] [([E, T, E, F, T, F, E, T, F, E, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E]), ([T, E, E, F, E, F, T, T, F, E, E, T, F, E], [T, E, F, E, E, F, T, T, F, E, E, T, F, E]), ([T, E, E, F, T, F, E, E, F, T, E, T, F, E], [T, E, F, E, T, F, E, E, F, T, E, T, F, E]), ([T, E, E, F, T, F, E, T, F, E, E, E, F, T], [T, E, F, E, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2015 (And.intro z_5774 (And.intro z_4693 (And.intro z_5788 trivial))))

theorem z_5790 : le (tf [T, E, E, F, T, F, E, T, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, F, T, E, F, E] [([E, T, E, F, T, F, E, T, E, F, T, E, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E]), ([T, E, E, F, E, F, T, T, E, F, T, E, F, E], [T, E, E, F, E, F, T, T, F, E, T, E, F, E]), ([T, E, E, F, T, F, E, E, T, F, T, E, F, E], [T, E, E, F, T, F, E, E, T, F, T, F, E, E]), ([T, E, E, F, T, F, E, T, E, F, E, T, F, E], [T, E, E, F, T, F, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2119 (And.intro z_5775 (And.intro z_5787 (And.intro z_5789 trivial))))

theorem z_5791 : le (tf [F, E, T, E, E, F, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, T, T, E, E, F] [([F, E, E, T, E, F, E, T, F, T, T, E, E, F], [F, E, E, T, F, E, E, T, F, T, T, E, E, F]), ([F, E, T, E, E, F, E, T, F, T, E, T, E, F], [F, E, T, E, E, F, E, T, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4748 (And.intro z_2588 trivial))

theorem z_5792 : le (tf [T, F, E, E, E, F, E, T, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, T, E, E, F] [([E, F, T, E, E, F, E, T, F, T, T, E, E, F], [F, E, T, E, E, F, E, T, F, T, T, E, E, F]), ([T, F, E, E, E, F, E, T, F, T, E, T, E, F], [T, F, E, E, F, E, E, T, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5791 (And.intro z_4767 trivial))

theorem z_5793 : le (tf [T, E, F, E, E, F, T, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, F, T, T, E, E, F] [([E, T, F, E, E, F, T, E, F, T, T, E, E, F], [E, T, F, E, F, E, T, E, F, T, T, E, E, F]), ([T, E, F, E, E, F, E, T, F, T, T, E, E, F], [T, F, E, E, E, F, E, T, F, T, T, E, E, F]), ([T, E, F, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, E, F, T, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4756 (And.intro z_5792 (And.intro z_4768 trivial)))

theorem z_5794 : le (tf [T, E, F, E, E, F, T, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, E, T, E, F] [([E, T, F, E, E, F, T, T, F, E, E, T, E, F], [E, T, F, E, E, F, T, T, F, E, E, T, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, T, E, F], [T, F, E, E, E, F, T, E, F, T, E, T, E, F]), ([T, E, F, E, E, F, T, T, F, E, E, E, T, F], [T, E, F, E, E, F, T, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2400 (And.intro z_4768 (And.intro z_5603 trivial)))

theorem z_5795 : le (tf [T, E, E, F, E, F, T, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, E, T, E, E, F] [([E, T, E, F, E, F, T, T, F, E, T, E, E, F], [E, T, F, E, E, F, T, T, F, E, T, E, E, F]), ([T, E, E, F, E, F, T, E, F, T, T, E, E, F], [T, E, F, E, E, F, T, E, F, T, T, E, E, F]), ([T, E, E, F, E, F, T, T, F, E, E, T, E, F], [T, E, F, E, E, F, T, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4757 (And.intro z_5793 (And.intro z_5794 trivial)))

theorem z_5796 : le (tf [T, E, E, F, E, F, T, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, F, E, E, E, F] [([E, T, E, F, E, F, T, T, T, F, E, E, E, F], [E, T, F, E, E, F, T, T, T, F, E, E, E, F]), ([T, E, E, F, E, F, T, T, E, F, T, E, E, F], [T, E, E, F, E, F, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4618 (And.intro z_5795 trivial))

theorem z_5797 : le (tf [T, E, E, F, T, F, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, F, T, T, E, F, E] [([E, T, E, F, T, F, E, E, F, T, T, E, F, E], [E, T, F, E, T, F, E, E, F, T, T, E, F, E]), ([T, E, E, F, E, F, T, E, F, T, T, E, F, E], [T, E, F, E, E, F, T, E, F, T, T, E, F, E]), ([T, E, E, F, T, F, E, E, F, T, E, T, F, E], [T, E, F, E, T, F, E, E, F, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 (And.intro z_5772 (And.intro z_4693 trivial)))

theorem z_5798 : le (tf [T, E, E, F, T, F, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, F, T, T, E, E, F] [([E, T, E, F, T, F, E, E, F, T, T, E, E, F], [E, T, F, E, T, F, E, E, F, T, T, E, E, F]), ([T, E, E, F, E, F, T, E, F, T, T, E, E, F], [T, E, F, E, E, F, T, E, F, T, T, E, E, F]), ([T, E, E, F, T, F, E, E, F, T, E, T, E, F], [T, E, F, E, T, F, E, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4758 (And.intro z_5793 (And.intro z_4775 trivial)))

theorem z_5799 : le (tf [T, E, E, F, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, T, E, F] [([E, T, E, F, T, F, E, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, E, E, F, E, F, T, T, F, E, E, T, E, F], [T, E, F, E, E, F, T, T, F, E, E, T, E, F]), ([T, E, E, F, T, F, E, E, F, T, E, T, E, F], [T, E, F, E, T, F, E, E, F, T, E, T, E, F]), ([T, E, E, F, T, F, E, T, F, E, E, E, T, F], [T, E, E, F, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4779 (And.intro z_5794 (And.intro z_4775 (And.intro z_5608 trivial))))

theorem z_5800 : le (tf [F, E, E, T, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, E, E, T, F, E] [([F, E, E, T, T, T, F, F, E, E, E, E, F, T], [F, E, E, T, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1429 trivial)

theorem z_5801 : le (tf [F, E, E, T, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, F, E, E, T, E, E, F] [([F, E, E, T, T, T, F, F, E, E, E, T, E, F], [F, E, E, T, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5800 trivial)

theorem z_5802 : le (tf [E, F, T, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, E, E, T, E, E, F] [([E, F, E, T, T, T, F, F, E, E, T, E, E, F], [F, E, E, T, T, T, F, F, E, E, T, E, E, F]), ([E, F, T, E, T, T, F, F, E, E, E, T, E, F], [E, F, T, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5801 (And.intro z_2962 trivial))

theorem z_5803 : le (tf [T, F, E, E, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, E, F, T, E] [([E, F, T, E, T, T, F, F, E, E, E, F, T, E], [F, E, T, E, T, T, F, F, E, E, E, F, T, E]), ([T, F, E, E, T, T, F, F, E, E, E, F, E, T], [T, F, E, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5761 (And.intro z_5588 trivial))

theorem z_5804 : le (tf [T, F, E, E, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, E, T, E, F] [([E, F, T, E, T, T, F, F, E, E, E, T, E, F], [E, F, T, E, T, T, F, F, E, E, E, T, F, E]), ([T, F, E, E, T, T, F, F, E, E, E, E, T, F], [T, F, E, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2962 (And.intro z_5803 trivial))

theorem z_5805 : le (tf [E, F, E, T, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, F, E, E, T, E, E, F] [([E, F, E, T, T, T, F, F, E, E, E, T, E, F], [E, F, E, T, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1974 trivial)

theorem z_5806 : le (tf [E, T, F, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, F, E, E, T, E, E, F] [([E, E, F, T, T, T, F, F, E, E, T, E, E, F], [E, F, E, T, T, T, F, F, E, E, T, E, E, F]), ([E, T, F, E, T, T, F, F, E, E, E, T, E, F], [E, T, F, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5805 (And.intro z_1975 trivial))

theorem z_5807 : le (tf [T, E, F, E, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, F, E, E, E, T, E, F] [([E, T, F, E, T, T, F, F, E, E, E, T, E, F], [E, T, F, E, T, T, F, F, E, E, E, T, F, E]), ([T, E, F, E, T, T, F, F, E, E, E, E, T, F], [T, E, F, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1975 (And.intro z_5611 trivial))

theorem z_5808 : le (tf [E, T, F, E, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, F, E, E, E, T, E, F] [([E, E, F, T, T, T, F, F, E, E, E, T, E, F], [E, E, F, T, T, T, F, F, E, E, E, T, F, E]), ([E, T, F, E, T, T, F, F, E, E, E, E, T, F], [E, T, F, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2329 (And.intro z_1514 trivial))

theorem z_5809 : le (tf [E, T, E, F, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, F, E, E, T, E, E, F] [([E, E, T, F, T, T, F, F, E, E, T, E, E, F], [E, F, T, E, T, T, F, F, E, E, T, E, E, F]), ([E, T, E, F, T, T, F, F, E, E, E, T, E, F], [E, T, F, E, T, T, F, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5802 (And.intro z_5808 trivial))

theorem z_5810 : le (tf [T, E, E, F, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, F, E, E, E, T, E, F] [([E, T, E, F, T, T, F, F, E, E, E, T, E, F], [E, T, F, E, T, T, F, F, E, E, E, T, E, F]), ([T, E, E, F, T, T, F, F, E, E, E, E, T, F], [T, E, E, F, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5808 (And.intro z_5614 trivial))

theorem z_5811 : le (tf [E, E, F, T, T, T, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, F, E, T, E, E, F] [([E, E, F, T, T, E, F, T, F, E, T, E, E, F], [E, E, F, T, T, F, E, T, F, E, T, E, E, F]), ([E, E, F, T, T, T, F, E, F, E, E, T, E, F], [E, E, F, T, T, T, F, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4752 (And.intro z_2375 trivial))

theorem z_5812 : le (tf [E, T, F, E, T, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, F, E, E, T, E, F] [([E, E, F, T, T, T, F, E, F, E, E, T, E, F], [E, E, F, T, T, T, F, E, F, E, E, T, F, E]), ([E, T, F, E, T, E, F, T, F, E, E, T, E, F], [E, T, F, E, T, F, E, T, F, E, E, T, E, F]), ([E, T, F, E, T, T, F, E, F, E, E, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2375 (And.intro z_4779 (And.intro z_1955 trivial)))

theorem z_5813 : le (tf [T, E, E, F, T, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, F, E, E, T, E, F] [([E, T, E, F, T, T, F, E, F, E, E, T, E, F], [E, T, F, E, T, T, F, E, F, E, E, T, E, F]), ([T, E, E, F, T, E, F, T, F, E, E, T, E, F], [T, E, E, F, T, F, E, T, F, E, E, T, E, F]), ([T, E, E, F, T, T, F, E, F, E, E, E, T, F], [T, E, E, F, T, T, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5812 (And.intro z_5799 (And.intro z_5616 trivial)))

theorem z_5814 : le (tf [T, E, T, F, F, E, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, T, F, E, E, E, F] [([E, T, T, F, F, E, E, T, T, F, E, E, E, F], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([T, E, T, F, F, E, E, T, E, F, T, E, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5513 (And.intro z_5583 trivial))

theorem z_5815 : le (tf [T, F, T, F, E, E, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, E, E, F, E, E, T, F, T] [([T, F, E, F, T, E, E, E, F, E, E, T, F, T], [T, F, F, E, T, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4689 trivial)

theorem z_5816 : le (tf [T, F, T, E, F, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, F, E, T, E, F, T] [([T, F, E, T, F, E, E, E, F, E, T, E, F, T], [T, F, E, T, F, E, E, E, F, E, T, F, E, T]), ([T, F, T, E, F, E, E, E, F, E, E, T, F, T], [T, F, T, F, E, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4378 (And.intro z_5815 trivial))

theorem z_5817 : le (tf [T, E, T, F, F, E, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, E, T, T, F, E] [([E, T, T, F, F, E, E, E, F, E, T, T, F, E], [E, T, T, F, F, E, E, F, E, E, T, T, F, E]), ([T, E, T, F, F, E, E, E, F, E, T, E, F, T], [T, F, T, E, F, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3069 (And.intro z_5816 trivial))

theorem z_5818 : le (tf [T, F, F, E, E, F, E, T, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, T, E, E, E, F, T] [([T, F, F, E, E, F, E, T, E, T, E, E, F, T], [T, F, F, E, E, F, E, T, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4329 trivial)

theorem z_5819 : le (tf [T, F, F, E, E, T, F, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, T, E, E, E, F, T] [([T, F, F, E, E, E, F, T, T, E, E, E, F, T], [T, F, F, E, E, F, E, T, T, E, E, E, F, T]), ([T, F, F, E, E, T, F, E, E, T, E, E, F, T], [T, F, F, E, E, T, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5818 (And.intro z_5562 trivial))

theorem z_5820 : le (tf [T, F, F, E, T, E, E, F, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, T, E, E, E, F, T] [([T, F, F, E, E, T, E, F, T, E, E, E, F, T], [T, F, F, E, E, T, F, E, T, E, E, E, F, T]), ([T, F, F, E, T, E, E, F, E, T, E, E, F, T], [T, F, F, E, T, E, F, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5819 (And.intro z_5563 trivial))

theorem z_5821 : le (tf [T, F, F, T, E, E, E, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, E, E, T, F, T] [([T, F, F, E, T, E, E, F, E, E, E, T, F, T], [T, F, F, E, T, E, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5558 trivial)

theorem z_5822 : le (tf [T, F, F, T, E, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, T, E, F, T] [([T, F, F, E, T, E, E, E, F, E, T, E, F, T], [T, F, F, E, T, E, E, E, F, E, T, F, E, T]), ([T, F, F, T, E, E, E, E, F, E, E, T, F, T], [T, F, F, T, E, E, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5730 (And.intro z_5821 trivial))

theorem z_5823 : le (tf [T, F, F, T, E, E, E, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, T, F, E, E, F, T] [([T, F, F, E, T, E, E, E, T, F, E, E, F, T], [T, F, F, E, T, E, E, F, T, E, E, E, F, T]), ([T, F, F, T, E, E, E, E, E, F, T, E, F, T], [T, F, F, T, E, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5820 (And.intro z_5822 trivial))

theorem z_5824 : le (tf [T, F, T, E, F, E, E, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, T, F, E, E, F, T] [([T, F, E, T, F, E, E, E, T, F, E, E, F, T], [T, F, F, T, E, E, E, E, T, F, E, E, F, T]), ([T, F, T, E, F, E, E, E, E, F, T, E, F, T], [T, F, T, E, F, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5823 (And.intro z_5816 trivial))

theorem z_5825 : le (tf [T, E, T, F, F, E, E, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, F, E, T, F, E] [([E, T, T, F, F, E, E, E, T, F, E, T, F, E], [E, T, T, F, F, E, E, F, T, E, E, T, F, E]), ([T, E, T, F, F, E, E, E, E, F, T, T, F, E], [T, E, T, F, F, E, E, E, F, E, T, T, F, E]), ([T, E, T, F, F, E, E, E, T, F, E, E, F, T], [T, F, T, E, F, E, E, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2928 (And.intro z_5817 (And.intro z_5824 trivial)))

theorem z_5826 : le (tf [T, E, T, F, F, E, E, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, T, F, E, F, E] [([E, T, T, F, F, E, E, E, T, T, F, E, F, E], [E, T, T, F, F, E, E, E, T, T, F, F, E, E]), ([T, E, T, F, F, E, E, E, T, E, F, T, F, E], [T, E, T, F, F, E, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2948 (And.intro z_5825 trivial))

theorem z_5827 : le (tf [T, E, T, F, F, E, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, T, F, E, E, F] [([E, T, T, F, F, E, E, T, E, T, F, E, E, F], [E, T, T, F, F, E, E, T, E, T, F, E, F, E]), ([T, E, T, F, F, E, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, F, E]), ([T, E, T, F, F, E, E, T, E, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2949 (And.intro z_5826 (And.intro z_5738 trivial)))

theorem z_5828 : le (tf [T, F, F, E, E, F, E, E, E, T, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, T, T, T, F, E] [([T, F, F, E, E, F, E, E, E, T, T, E, F, T], [T, F, F, E, E, F, E, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4517 trivial)

theorem z_5829 : le (tf [T, F, F, E, E, E, F, E, T, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, T, T, F, E] [([T, F, F, E, E, E, F, E, E, T, T, T, F, E], [T, F, F, E, E, F, E, E, E, T, T, T, F, E]), ([T, F, F, E, E, E, F, E, T, E, T, E, F, T], [T, F, F, E, E, E, F, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5828 (And.intro z_4518 trivial))

theorem z_5830 : le (tf [T, F, F, E, E, E, T, F, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, T, T, F, E] [([T, F, F, E, E, E, E, F, T, E, T, T, F, E], [T, F, F, E, E, E, F, E, T, E, T, T, F, E]), ([T, F, F, E, E, E, T, F, E, E, T, E, F, T], [T, F, F, E, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5829 (And.intro z_4519 trivial))

theorem z_5831 : le (tf [T, F, F, E, E, T, E, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, T, T, E, F] [([T, F, F, E, E, E, T, F, E, E, T, T, E, F], [T, F, F, E, E, E, T, F, E, E, T, T, F, E]), ([T, F, F, E, E, T, E, F, E, E, T, E, T, F], [T, F, F, E, E, T, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5830 (And.intro z_5647 trivial))

theorem z_5832 : le (tf [T, F, F, E, T, E, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, F, E, T, T, E, F] [([T, F, F, E, E, T, E, E, F, E, T, T, E, F], [T, F, F, E, E, T, E, F, E, E, T, T, E, F]), ([T, F, F, E, T, E, E, E, F, E, T, E, T, F], [T, F, F, E, T, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5831 (And.intro z_5650 trivial))

theorem z_5833 : le (tf [T, F, F, T, E, E, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, E, F, T, T, E, F] [([T, F, F, E, T, E, E, E, E, F, T, T, E, F], [T, F, F, E, T, E, E, E, F, E, T, T, E, F]), ([T, F, F, T, E, E, E, E, E, F, T, E, T, F], [T, F, F, T, E, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5832 (And.intro z_5653 trivial))

theorem z_5834 : le (tf [T, F, T, E, F, E, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, E, F, T, T, E, F] [([T, F, E, T, F, E, E, E, E, F, T, T, E, F], [T, F, F, T, E, E, E, E, E, F, T, T, E, F]), ([T, F, T, E, F, E, E, E, E, F, T, E, T, F], [T, F, T, E, F, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5833 (And.intro z_5658 trivial))

theorem z_5835 : le (tf [T, E, T, F, F, E, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, F, E, T, E, F] [([E, T, T, F, F, E, E, E, T, F, E, T, E, F], [E, T, T, F, F, E, E, E, T, F, E, T, F, E]), ([T, E, T, F, F, E, E, E, E, F, T, T, E, F], [T, F, T, E, F, E, E, E, E, F, T, T, E, F]), ([T, E, T, F, F, E, E, E, T, F, E, E, T, F], [T, E, T, F, F, E, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 (And.intro z_5834 (And.intro z_5673 trivial)))

theorem z_5836 : le (tf [T, E, T, F, F, E, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, T, F, E, E, F] [([E, T, T, F, F, E, E, E, T, T, F, E, E, F], [E, T, T, F, F, E, E, E, T, T, F, E, F, E]), ([T, E, T, F, F, E, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2956 (And.intro z_5835 trivial))

theorem z_5837 : le (tf [T, E, T, F, F, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, F, E, E, T, F] [([E, T, T, F, F, E, E, T, E, F, E, E, T, F], [E, T, T, F, F, E, E, T, E, F, E, F, T, E]), ([T, E, T, F, F, E, E, E, T, F, E, E, T, F], [T, E, T, F, F, E, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2904 (And.intro z_5673 trivial))

theorem z_5838 : le (tf [T, E, T, F, F, E, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, E, F, T, E, F] [([E, T, T, F, F, E, E, T, E, E, F, T, E, F], [E, T, T, F, F, E, E, T, E, E, F, T, F, E]), ([T, E, T, F, F, E, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, F, E, T, E, F]), ([T, E, T, F, F, E, E, T, E, E, F, E, T, F], [T, E, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2958 (And.intro z_5835 (And.intro z_5837 trivial)))

theorem z_5839 : le (tf [E, T, T, F, F, E, E, F, T, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, F, T, T, E, E, F, E] [([E, T, T, F, F, E, E, F, T, E, T, E, F, E], [E, T, T, F, F, E, E, F, T, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2871 trivial)

theorem z_5840 : le (tf [E, T, T, F, F, E, T, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, F, E, T, E, E, E, F] [([E, T, T, F, F, E, E, F, T, T, E, E, E, F], [E, T, T, F, F, E, E, F, T, T, E, E, F, E]), ([E, T, T, F, F, E, T, F, E, E, T, E, E, F], [E, T, T, F, F, E, T, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5839 (And.intro z_3088 trivial))

theorem z_5841 : le (tf [E, T, T, F, F, T, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, F, T, E, E, E, F] [([E, T, T, F, F, E, T, E, F, T, E, E, E, F], [E, T, T, F, F, E, T, F, E, T, E, E, E, F]), ([E, T, T, F, F, T, E, E, F, E, T, E, E, F], [E, T, T, F, F, T, E, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5840 (And.intro z_3090 trivial))

theorem z_5842 : le (tf [E, T, T, F, F, E, E, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, F, E, T, E, F, E] [([E, T, T, F, F, E, E, E, F, T, T, E, F, E], [E, T, T, F, F, E, E, F, E, T, T, E, F, E]), ([E, T, T, F, F, E, E, T, F, E, E, T, F, E], [E, T, T, F, F, E, E, T, F, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3082 (And.intro z_2942 trivial))

theorem z_5843 : le (tf [E, T, T, F, F, E, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, F, T, E, E, E, F] [([E, T, T, F, F, E, E, T, F, E, T, E, E, F], [E, T, T, F, F, E, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5842 trivial)

theorem z_5844 : le (tf [T, E, F, E, E, F, T, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, T, E, E, F, E] [([E, T, F, E, E, F, T, T, F, T, E, E, F, E], [E, T, F, E, F, E, T, T, F, T, E, E, F, E]), ([T, E, F, E, E, F, T, T, F, E, T, E, F, E], [T, E, F, E, E, F, T, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1993 (And.intro z_5503 trivial))

theorem z_5845 : le (tf [T, E, E, F, T, F, E, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, T, E, E, F, E] [([E, T, E, F, T, F, E, T, F, T, E, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([T, E, E, F, E, F, T, T, F, T, E, E, F, E], [T, E, F, E, E, F, T, T, F, T, E, E, F, E]), ([T, E, E, F, T, F, E, T, F, E, T, E, F, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1995 (And.intro z_5844 (And.intro z_5506 trivial)))

theorem z_5846 : le (tf [T, E, T, F, E, F, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, F, T, E, E, E, F] [([E, T, T, F, E, F, E, T, F, T, E, E, E, F], [E, T, T, F, F, E, E, T, F, T, E, E, E, F]), ([T, E, E, F, T, F, E, T, F, T, E, E, E, F], [T, E, E, F, T, F, E, T, F, T, E, E, F, E]), ([T, E, T, F, E, F, E, T, F, E, T, E, E, F], [T, E, T, F, E, F, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5843 (And.intro z_5845 (And.intro z_5586 trivial)))

theorem z_5847 : le (tf [T, E, T, F, E, T, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, F, T, E, E, E, F] [([E, T, T, F, E, T, F, E, F, T, E, E, E, F], [E, T, T, F, F, T, E, E, F, T, E, E, E, F]), ([T, E, E, F, T, T, F, E, F, T, E, E, E, F], [T, E, E, F, T, T, F, F, E, T, E, E, E, F]), ([T, E, T, F, E, E, F, T, F, T, E, E, E, F], [T, E, T, F, E, F, E, T, F, T, E, E, E, F]), ([T, E, T, F, E, T, F, E, F, E, T, E, E, F], [T, E, T, F, E, T, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5841 (And.intro z_5769 (And.intro z_5846 (And.intro z_5592 trivial))))

theorem z_5848 : le (tf [E, F, T, E, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, F, E, T, E, E, E, F] [([E, F, E, T, T, T, F, F, E, T, E, E, E, F], [E, F, E, T, T, T, F, F, E, T, E, E, F, E]), ([E, F, T, E, T, T, F, F, E, E, T, E, E, F], [F, E, T, E, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2133 (And.intro z_5753 trivial))

theorem z_5849 : le (tf [E, T, E, F, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, F, E, T, E, E, E, F] [([E, E, T, F, T, T, F, F, E, T, E, E, E, F], [E, F, T, E, T, T, F, F, E, T, E, E, E, F]), ([E, T, E, F, T, T, F, F, E, E, T, E, E, F], [E, T, F, E, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5848 (And.intro z_5806 trivial))

theorem z_5850 : le (tf [T, E, E, F, E, F, T, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, T, E, E, F, E] [([E, T, E, F, E, F, T, T, F, T, E, E, F, E], [E, T, F, E, E, F, T, T, F, T, E, E, F, E]), ([T, E, E, F, E, F, T, T, F, E, T, E, F, E], [T, E, E, F, E, F, T, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2131 (And.intro z_5604 trivial))

theorem z_5851 : le (tf [F, E, E, F, E, T, T, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, F, E, T, E, F] [([F, E, E, F, E, T, E, T, T, F, E, T, E, F], [F, E, E, F, E, T, E, T, T, F, E, T, F, E]), ([F, E, E, F, E, T, T, E, E, F, T, T, E, F], [F, E, E, F, E, T, T, E, E, F, T, T, F, E]), ([F, E, E, F, E, T, T, E, T, F, E, E, T, F], [F, E, E, F, E, T, T, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1006 (And.intro z_1020 (And.intro z_3933 trivial)))

theorem z_5852 : le (tf [F, E, E, F, E, T, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, T, F, E, E, F] [([F, E, E, F, E, T, E, T, T, T, F, E, E, F], [F, E, E, F, E, T, E, T, T, T, F, E, F, E]), ([F, E, E, F, E, T, T, E, T, E, F, T, E, F], [F, E, E, F, E, T, T, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1007 (And.intro z_5851 trivial))

theorem z_5853 : le (tf [F, E, E, F, E, T, T, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, T, E, T, E, F, E, F] [([F, E, E, F, E, T, T, E, T, T, E, F, E, F], [F, E, E, F, E, T, T, E, T, T, F, E, E, F]), ([F, E, E, F, E, T, T, T, E, E, T, F, E, F], [F, E, E, F, E, T, T, T, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5852 (And.intro z_4539 trivial))

theorem z_5854 : le (tf [F, E, E, E, F, T, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, T, E, E, F, E, F] [([F, E, E, E, F, T, T, T, E, T, E, F, E, F], [F, E, E, F, E, T, T, T, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5853 trivial)

theorem z_5855 : le (tf [E, F, E, T, F, E, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, T, F, E, E, F] [([E, F, E, E, F, T, T, T, E, T, F, E, E, F], [E, F, E, E, F, T, T, T, E, T, F, E, F, E]), ([E, F, E, T, F, E, T, E, T, T, F, E, E, F], [E, F, E, T, F, E, T, E, T, T, F, E, F, E]), ([E, F, E, T, F, E, T, T, E, E, F, T, E, F], [E, F, E, T, F, E, T, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3859 (And.intro z_2497 (And.intro z_2977 trivial)))

theorem z_5856 : le (tf [E, F, E, T, F, E, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, T, E, E, F, E, F] [([E, F, E, E, F, T, T, T, T, E, E, F, E, F], [F, E, E, E, F, T, T, T, T, E, E, F, E, F]), ([E, F, E, T, F, E, T, T, E, T, E, F, E, F], [E, F, E, T, F, E, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5854 (And.intro z_5855 trivial))

theorem z_5857 : le (tf [E, T, F, E, F, E, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, T, F, E, E, F] [([E, E, F, T, F, E, T, T, E, T, F, E, E, F], [E, F, E, T, F, E, T, T, E, T, F, E, E, F]), ([E, T, F, E, F, E, T, E, T, T, F, E, E, F], [E, T, F, E, F, E, T, E, T, T, F, E, F, E]), ([E, T, F, E, F, E, T, T, E, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5855 (And.intro z_2499 (And.intro z_2980 trivial)))

theorem z_5858 : le (tf [E, T, F, E, F, E, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, T, E, E, F, E, F] [([E, E, F, T, F, E, T, T, T, E, E, F, E, F], [E, F, E, T, F, E, T, T, T, E, E, F, E, F]), ([E, T, F, E, F, E, T, T, E, T, E, F, E, F], [E, T, F, E, F, E, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5856 (And.intro z_5857 trivial))

theorem z_5859 : le (tf [E, T, F, E, T, F, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, T, E, E, F, E, F] [([E, E, F, T, T, F, E, T, T, E, E, F, E, F], [E, E, F, T, T, F, E, T, T, E, E, F, F, E]), ([E, T, F, E, E, F, T, T, T, E, E, F, E, F], [E, T, F, E, F, E, T, T, T, E, E, F, E, F]), ([E, T, F, E, T, F, E, T, E, T, E, F, E, F], [E, T, F, E, T, F, E, T, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2971 (And.intro z_5858 (And.intro z_2982 trivial)))

theorem z_5860 : le (tf [T, E, F, E, E, F, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, E, T, F, E, E, F] [([E, T, F, E, E, F, T, T, E, T, F, E, E, F], [E, T, F, E, F, E, T, T, E, T, F, E, E, F]), ([T, E, F, E, E, F, T, E, T, T, F, E, E, F], [T, F, E, E, E, F, T, E, T, T, F, E, E, F]), ([T, E, F, E, E, F, T, T, E, E, F, T, E, F], [T, F, E, E, E, F, T, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5857 (And.intro z_3938 (And.intro z_4890 trivial)))

theorem z_5861 : le (tf [T, E, F, E, E, F, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, T, E, E, F, E, F] [([E, T, F, E, E, F, T, T, T, E, E, F, E, F], [E, T, F, E, F, E, T, T, T, E, E, F, E, F]), ([T, E, F, E, E, F, T, T, E, T, E, F, E, F], [T, E, F, E, E, F, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5858 (And.intro z_5860 trivial))

theorem z_5862 : le (tf [E, T, F, E, T, F, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, T, F, E, E, F] [([E, E, F, T, T, F, E, T, E, T, F, E, E, F], [E, E, F, T, T, F, E, T, E, T, F, E, F, E]), ([E, T, F, E, E, F, T, T, E, T, F, E, E, F], [E, T, F, E, F, E, T, T, E, T, F, E, E, F]), ([E, T, F, E, T, F, E, E, T, T, F, E, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F, E]), ([E, T, F, E, T, F, E, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 (And.intro z_5857 (And.intro z_2508 (And.intro z_3027 trivial))))

theorem z_5863 : le (tf [T, E, F, E, T, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, T, F, E, E, F] [([E, T, F, E, T, F, E, E, T, T, F, E, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F, E]), ([T, E, F, E, E, F, T, E, T, T, F, E, E, F], [T, F, E, E, E, F, T, E, T, T, F, E, E, F]), ([T, E, F, E, T, F, E, E, T, E, F, T, E, F], [T, E, F, E, T, F, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2508 (And.intro z_3938 (And.intro z_4911 trivial)))

theorem z_5864 : le (tf [T, E, E, F, T, F, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, T, F, E, E, F] [([E, T, E, F, T, F, E, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F]), ([T, E, E, F, E, F, T, T, E, T, F, E, E, F], [T, E, F, E, E, F, T, T, E, T, F, E, E, F]), ([T, E, E, F, T, F, E, E, T, T, F, E, E, F], [T, E, F, E, T, F, E, E, T, T, F, E, E, F]), ([T, E, E, F, T, F, E, T, E, E, F, T, E, F], [T, E, F, E, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5862 (And.intro z_5860 (And.intro z_5863 (And.intro z_4896 trivial))))

theorem z_5865 : le (tf [T, E, E, F, T, F, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, T, E, E, F, E, F] [([E, T, E, F, T, F, E, T, T, E, E, F, E, F], [E, T, F, E, T, F, E, T, T, E, E, F, E, F]), ([T, E, E, F, E, F, T, T, T, E, E, F, E, F], [T, E, F, E, E, F, T, T, T, E, E, F, E, F]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5859 (And.intro z_5861 (And.intro z_5864 trivial)))

theorem z_5866 : le (tf [T, E, E, F, T, T, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, T, F, E, E, F] [([E, T, E, F, T, T, F, E, E, T, F, E, E, F], [E, T, F, E, T, T, F, E, E, T, F, E, E, F]), ([T, E, E, F, T, E, F, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, E, F, T, T, F, E, E, E, F, T, E, F], [T, E, F, E, T, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4807 (And.intro z_5864 (And.intro z_4901 trivial)))

theorem z_5867 : le (tf [T, E, E, F, T, T, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, T, E, E, F, E, F] [([E, T, E, F, T, T, F, E, T, E, E, F, E, F], [E, T, E, F, T, T, F, E, T, E, E, F, F, E]), ([T, E, E, F, T, E, F, T, T, E, E, F, E, F], [T, E, E, F, T, F, E, T, T, E, E, F, E, F]), ([T, E, E, F, T, T, F, E, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2986 (And.intro z_5865 (And.intro z_5866 trivial)))

theorem z_5868 : le (tf [T, E, T, F, F, E, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, T, E, F, E, F] [([E, T, T, F, F, E, E, E, T, T, E, F, E, F], [E, T, T, F, F, E, E, E, T, T, E, F, F, E]), ([T, E, T, F, F, E, E, E, T, E, T, F, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2987 (And.intro z_5709 trivial))

theorem z_5869 : le (tf [T, E, T, F, E, F, E, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, E, T, E, F, E, F] [([E, T, T, F, E, F, E, T, E, T, E, F, E, F], [E, T, T, F, E, F, E, T, E, T, E, F, F, E]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, T, F, E, F, E, E, T, T, E, F, E, F], [T, E, T, F, F, E, E, E, T, T, E, F, E, F]), ([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, E, F, E, T, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2988 (And.intro z_5864 (And.intro z_5868 (And.intro z_5739 trivial))))

theorem z_5870 : le (tf [T, E, T, F, E, E, F, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, T, E, E, F, E, F] [([E, T, T, F, E, E, F, T, T, E, E, F, E, F], [E, T, T, F, E, E, F, T, T, E, E, F, F, E]), ([T, E, E, F, T, E, F, T, T, E, E, F, E, F], [T, E, E, F, T, F, E, T, T, E, E, F, E, F]), ([T, E, T, F, E, E, F, T, E, T, E, F, E, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2989 (And.intro z_5865 (And.intro z_5869 trivial)))

theorem z_5871 : le (tf [T, E, T, F, E, T, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, T, E, F, E, F] [([E, T, T, F, E, T, F, E, E, T, E, F, E, F], [E, T, T, F, E, T, F, E, E, T, E, F, F, E]), ([T, E, E, F, T, T, F, E, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, E, F]), ([T, E, T, F, E, E, F, T, E, T, E, F, E, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F]), ([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2990 (And.intro z_5866 (And.intro z_5869 (And.intro z_5747 trivial))))

theorem z_5872 : le (tf [F, E, E, E, T, F, T, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, T, E, F, E, E, F] [([F, E, E, E, T, F, T, T, E, T, F, E, E, F], [F, E, E, E, T, F, T, T, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2966 trivial)

theorem z_5873 : le (tf [E, F, E, T, E, F, T, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, T, E, F, E, E, F] [([E, F, E, E, T, F, T, T, T, E, F, E, E, F], [F, E, E, E, T, F, T, T, T, E, F, E, E, F]), ([E, F, E, T, E, F, T, T, E, T, F, E, E, F], [E, F, E, T, F, E, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5872 (And.intro z_5855 trivial))

theorem z_5874 : le (tf [E, E, F, T, T, F, E, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, T, E, F, E, E, F] [([E, E, F, T, E, F, T, T, T, E, F, E, E, F], [E, F, E, T, E, F, T, T, T, E, F, E, E, F]), ([E, E, F, T, T, F, E, T, E, T, F, E, E, F], [E, E, F, T, T, F, E, T, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5873 (And.intro z_3024 trivial))

theorem z_5875 : le (tf [E, T, F, E, T, E, F, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, T, E, F, E, E, F] [([E, E, F, T, T, E, F, T, T, E, F, E, E, F], [E, E, F, T, T, F, E, T, T, E, F, E, E, F]), ([E, T, F, E, E, T, F, T, T, E, F, E, E, F], [E, T, F, E, E, T, F, T, T, F, E, E, E, F]), ([E, T, F, E, T, E, F, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5874 (And.intro z_4544 (And.intro z_5862 trivial)))

theorem z_5876 : le (tf [E, T, E, F, T, T, F, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, E, T, E, F, E, E, F] [([E, E, T, F, T, T, F, E, T, E, F, E, E, F], [E, E, T, F, T, T, F, E, T, E, F, E, F, E]), ([E, T, E, F, T, E, F, T, T, E, F, E, E, F], [E, T, F, E, T, E, F, T, T, E, F, E, E, F]), ([E, T, E, F, T, T, F, E, E, T, F, E, E, F], [E, T, F, E, T, T, F, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2965 (And.intro z_5875 (And.intro z_4807 trivial)))

theorem z_5877 : le (tf [T, E, E, F, T, E, F, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, T, E, F, E, E, F] [([E, T, E, F, T, E, F, T, T, E, F, E, E, F], [E, T, F, E, T, E, F, T, T, E, F, E, E, F]), ([T, E, E, F, E, T, F, T, T, E, F, E, E, F], [T, E, E, F, E, T, F, T, T, F, E, E, E, F]), ([T, E, E, F, T, E, F, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5875 (And.intro z_4558 (And.intro z_5864 trivial)))

theorem z_5878 : le (tf [F, E, E, E, T, F, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, T, F, E, E, F] [([F, E, E, E, T, F, T, E, T, T, F, E, E, F], [F, E, E, E, T, F, T, E, T, T, F, E, F, E]), ([F, E, E, E, T, F, T, T, E, E, F, T, E, F], [F, E, E, E, T, F, T, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_145 (And.intro z_2995 trivial))

theorem z_5879 : le (tf [F, E, E, E, T, F, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, T, E, E, F, E, F] [([F, E, E, E, T, F, T, T, E, T, E, F, E, F], [F, E, E, E, T, F, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5878 trivial)

theorem z_5880 : le (tf [E, F, E, T, E, F, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, T, E, E, F, E, F] [([E, F, E, E, T, F, T, T, T, E, E, F, E, F], [F, E, E, E, T, F, T, T, T, E, E, F, E, F]), ([E, F, E, T, E, F, T, T, E, T, E, F, E, F], [E, F, E, T, E, F, T, T, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5879 (And.intro z_3017 trivial))

theorem z_5881 : le (tf [E, E, F, T, T, F, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, T, E, E, F, E, F] [([E, E, F, T, E, F, T, T, T, E, E, F, E, F], [E, F, E, T, E, F, T, T, T, E, E, F, E, F]), ([E, E, F, T, T, F, E, T, E, T, E, F, E, F], [E, E, F, T, T, F, E, T, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5880 (And.intro z_3020 trivial))

theorem z_5882 : le (tf [E, E, F, T, T, T, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, T, E, E, F, E, F] [([E, E, F, T, T, E, F, T, T, E, E, F, E, F], [E, E, F, T, T, F, E, T, T, E, E, F, E, F]), ([E, E, F, T, T, T, F, E, E, T, E, F, E, F], [E, E, F, T, T, T, F, E, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5881 (And.intro z_3022 trivial))

theorem z_5883 : le (tf [E, T, F, E, E, F, T, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, T, E, F, E, E, F] [([E, E, F, T, E, F, T, T, T, E, F, E, E, F], [E, F, E, T, E, F, T, T, T, E, F, E, E, F]), ([E, T, F, E, E, F, T, T, E, T, F, E, E, F], [E, T, F, E, F, E, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5873 (And.intro z_5857 trivial))

theorem z_5884 : le (tf [E, T, F, E, E, F, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, T, E, E, F, E, F] [([E, E, F, T, E, F, T, T, T, E, E, F, E, F], [E, F, E, T, E, F, T, T, T, E, E, F, E, F]), ([E, T, F, E, E, F, T, T, E, T, E, F, E, F], [E, T, F, E, E, F, T, T, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5880 (And.intro z_3034 trivial))

theorem z_5885 : le (tf [T, E, E, F, E, F, T, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, E, F, E, E, F] [([E, T, E, F, E, F, T, T, T, E, F, E, E, F], [E, T, F, E, E, F, T, T, T, E, F, E, E, F]), ([T, E, E, F, E, F, T, T, E, T, F, E, E, F], [T, E, F, E, E, F, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5883 (And.intro z_5860 trivial))

theorem z_5886 : le (tf [F, E, E, F, E, T, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, T, E, E, F, E, T, F] [([F, E, E, F, E, T, T, E, T, E, F, E, T, F], [F, E, E, F, E, T, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5036 trivial)

theorem z_5887 : le (tf [F, E, E, T, F, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, T, F, E, E, T, F] [([F, E, E, E, F, T, T, E, T, F, E, E, T, F], [F, E, E, F, E, T, T, E, T, F, E, E, T, F]), ([F, E, E, T, F, E, E, T, T, F, E, E, T, F], [F, E, E, T, F, E, E, T, T, F, E, F, T, E]), ([F, E, E, T, F, E, T, E, E, F, T, E, T, F], [F, E, E, T, F, E, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5036 (And.intro z_2236 (And.intro z_2246 trivial)))

theorem z_5888 : le (tf [F, E, E, T, F, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, T, E, E, F, E, T, F] [([F, E, E, E, F, T, T, T, E, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, E, F, E, T, F]), ([F, E, E, T, F, E, T, E, T, E, F, E, T, F], [F, E, E, T, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5886 (And.intro z_5887 trivial))

theorem z_5889 : le (tf [F, E, E, T, E, F, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, F, T, E, F] [([F, E, E, E, T, F, T, T, E, E, F, T, E, F], [F, E, E, E, T, F, T, T, E, E, F, T, F, E]), ([F, E, E, T, E, F, T, E, T, E, F, T, E, F], [F, E, E, T, E, F, T, E, T, E, F, T, F, E]), ([F, E, E, T, E, F, T, T, E, E, F, E, T, F], [F, E, E, T, F, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2995 (And.intro z_2536 (And.intro z_5888 trivial)))

theorem z_5890 : le (tf [E, F, E, T, E, F, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, E, T, F, E, E, F] [([E, F, E, E, T, F, T, T, E, T, F, E, E, F], [F, E, E, E, T, F, T, T, E, T, F, E, E, F]), ([E, F, E, T, E, F, T, E, T, T, F, E, E, F], [E, F, E, T, E, F, T, E, T, T, F, E, F, E]), ([E, F, E, T, E, F, T, T, E, E, F, T, E, F], [F, E, E, T, E, F, T, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5878 (And.intro z_2562 (And.intro z_5889 trivial)))

theorem z_5891 : le (tf [F, E, E, E, F, T, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, F, T, E, F] [([F, E, E, E, F, T, T, E, T, E, F, T, E, F], [F, E, E, E, F, T, T, E, T, E, F, T, F, E]), ([F, E, E, E, F, T, T, T, E, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2577 (And.intro z_5886 trivial))

theorem z_5892 : le (tf [E, F, E, T, F, E, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, F, T, E, F] [([E, F, E, E, F, T, T, T, E, E, F, T, E, F], [F, E, E, E, F, T, T, T, E, E, F, T, E, F]), ([E, F, E, T, F, E, T, E, T, E, F, T, E, F], [E, F, E, T, F, E, T, E, T, E, F, T, F, E]), ([E, F, E, T, F, E, T, T, E, E, F, E, T, F], [F, E, E, T, F, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5891 (And.intro z_2578 (And.intro z_5888 trivial)))

theorem z_5893 : le (tf [E, T, F, F, E, E, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, T, F, E, E, T, F] [([E, T, F, F, E, E, E, T, T, F, E, E, T, F], [E, T, F, F, E, E, E, T, T, F, E, F, T, E]), ([E, T, F, F, E, E, T, E, E, F, T, E, T, F], [E, T, F, F, E, E, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2281 (And.intro z_2292 trivial))

theorem z_5894 : le (tf [E, T, F, F, E, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, T, E, E, F, E, T, F] [([E, T, F, F, E, E, T, E, T, E, F, E, T, F], [E, T, F, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5893 trivial)

theorem z_5895 : le (tf [E, T, F, E, F, E, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, F, T, E, F] [([E, E, F, T, F, E, T, T, E, E, F, T, E, F], [E, F, E, T, F, E, T, T, E, E, F, T, E, F]), ([E, T, F, E, F, E, T, E, T, E, F, T, E, F], [E, T, F, E, F, E, T, E, T, E, F, T, F, E]), ([E, T, F, E, F, E, T, T, E, E, F, E, T, F], [E, T, F, F, E, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5892 (And.intro z_2581 (And.intro z_5894 trivial)))

theorem z_5896 : le (tf [E, T, F, E, E, F, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, E, T, F, E, E, F] [([E, E, F, T, E, F, T, T, E, T, F, E, E, F], [E, F, E, T, E, F, T, T, E, T, F, E, E, F]), ([E, T, F, E, E, F, T, E, T, T, F, E, E, F], [E, T, F, E, E, F, T, E, T, T, F, E, F, E]), ([E, T, F, E, E, F, T, T, E, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5890 (And.intro z_2582 (And.intro z_5895 trivial)))

theorem z_5897 : le (tf [F, E, T, E, E, F, E, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, T, F, E, E, F] [([F, E, E, T, E, F, E, T, T, T, F, E, E, F], [F, E, E, T, E, F, E, T, T, T, F, E, F, E]), ([F, E, T, E, E, F, E, T, T, E, F, T, E, F], [F, E, T, E, E, F, E, T, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2561 (And.intro z_2590 trivial))

theorem z_5898 : le (tf [T, F, E, E, E, F, E, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, T, F, E, E, F] [([E, F, T, E, E, F, E, T, T, T, F, E, E, F], [F, E, T, E, E, F, E, T, T, T, F, E, E, F]), ([T, F, E, E, E, F, E, T, T, E, F, T, E, F], [T, F, E, E, F, E, E, T, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5897 (And.intro z_5035 trivial))

theorem z_5899 : le (tf [T, E, F, E, E, F, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, T, F, E, E, F] [([E, T, F, E, E, F, T, E, T, T, F, E, E, F], [E, T, F, E, E, F, T, E, T, T, F, E, F, E]), ([T, E, F, E, E, F, E, T, T, T, F, E, E, F], [T, F, E, E, E, F, E, T, T, T, F, E, E, F]), ([T, E, F, E, E, F, T, E, T, E, F, T, E, F], [T, F, E, E, E, F, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2582 (And.intro z_5898 (And.intro z_5067 trivial)))

theorem z_5900 : le (tf [F, E, T, E, E, F, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, T, E, E, F, E, T, F] [([F, E, E, T, E, F, T, T, E, E, F, E, T, F], [F, E, E, T, F, E, T, T, E, E, F, E, T, F]), ([F, E, T, E, E, F, T, E, T, E, F, E, T, F], [F, E, T, E, E, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5888 (And.intro z_5023 trivial))

theorem z_5901 : le (tf [T, F, E, E, E, F, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, E, E, F, E, T, F] [([E, F, T, E, E, F, T, T, E, E, F, E, T, F], [F, E, T, E, E, F, T, T, E, E, F, E, T, F]), ([T, F, E, E, E, F, T, E, T, E, F, E, T, F], [T, F, E, E, F, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5900 (And.intro z_5066 trivial))

theorem z_5902 : le (tf [T, E, F, E, E, F, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, E, E, F, T, E, F] [([E, T, F, E, E, F, T, T, E, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, E, F, T, E, F]), ([T, E, F, E, E, F, T, E, T, E, F, T, E, F], [T, F, E, E, E, F, T, E, T, E, F, T, E, F]), ([T, E, F, E, E, F, T, T, E, E, F, E, T, F], [T, F, E, E, E, F, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5895 (And.intro z_5067 (And.intro z_5901 trivial)))

theorem z_5903 : le (tf [T, E, E, F, E, F, T, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, E, T, F, E, E, F] [([E, T, E, F, E, F, T, T, E, T, F, E, E, F], [E, T, F, E, E, F, T, T, E, T, F, E, E, F]), ([T, E, E, F, E, F, T, E, T, T, F, E, E, F], [T, E, F, E, E, F, T, E, T, T, F, E, E, F]), ([T, E, E, F, E, F, T, T, E, E, F, T, E, F], [T, E, F, E, E, F, T, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5896 (And.intro z_5899 (And.intro z_5902 trivial)))

theorem z_5904 : le (tf [T, E, E, F, E, F, T, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, T, E, E, F, E, F] [([E, T, E, F, E, F, T, T, T, E, E, F, E, F], [E, T, F, E, E, F, T, T, T, E, E, F, E, F]), ([T, E, E, F, E, F, T, T, E, T, E, F, E, F], [T, E, E, F, E, F, T, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5884 (And.intro z_5903 trivial))

theorem z_5905 : le (tf [F, E, E, E, T, F, T, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, F, T, E, E, E, F] [([F, E, E, E, T, F, T, T, F, E, T, E, E, F], [F, E, E, E, T, F, T, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2039 trivial)

theorem z_5906 : le (tf [E, F, E, T, E, F, T, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, F, T, E, E, E, F] [([E, F, E, E, T, F, T, T, F, T, E, E, E, F], [F, E, E, E, T, F, T, T, F, T, E, E, E, F]), ([E, F, E, T, E, F, T, T, F, E, T, E, E, F], [E, F, E, T, F, E, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5905 (And.intro z_4541 trivial))

theorem z_5907 : le (tf [E, T, F, E, E, F, T, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, F, T, E, E, E, F] [([E, E, F, T, E, F, T, T, F, T, E, E, E, F], [E, F, E, T, E, F, T, T, F, T, E, E, E, F]), ([E, T, F, E, E, F, T, T, F, E, T, E, E, F], [E, T, F, E, E, F, T, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5906 (And.intro z_2110 trivial))

theorem z_5908 : le (tf [E, T, E, F, T, F, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, F, E, T, F, T, E, E, E, F] [([E, E, T, F, T, F, E, T, F, T, E, E, E, F], [E, E, T, F, T, F, E, T, F, T, E, E, F, E]), ([E, T, E, F, E, F, T, T, F, T, E, E, E, F], [E, T, F, E, E, F, T, T, F, T, E, E, E, F]), ([E, T, E, F, T, F, E, T, F, E, T, E, E, F], [E, T, F, E, T, F, E, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_869 (And.intro z_5907 (And.intro z_4559 trivial)))

theorem z_5909 : le (tf [T, E, E, F, E, F, T, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, T, E, E, E, F] [([E, T, E, F, E, F, T, T, F, T, E, E, E, F], [E, T, F, E, E, F, T, T, F, T, E, E, E, F]), ([T, E, E, F, E, F, T, T, F, E, T, E, E, F], [T, E, F, E, E, F, T, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5907 (And.intro z_5701 trivial))

theorem z_5910 : le (tf [F, E, E, T, T, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, T, F, E, E, T, F] [([F, E, E, T, E, F, T, E, T, F, E, E, T, F], [F, E, E, T, F, E, T, E, T, F, E, E, T, F]), ([F, E, E, T, T, F, E, E, E, F, T, E, T, F], [F, E, E, T, T, F, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5887 (And.intro z_2259 trivial))

theorem z_5911 : le (tf [F, E, E, T, T, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, T, E, E, F, E, T, F] [([F, E, E, T, E, F, T, T, E, E, F, E, T, F], [F, E, E, T, F, E, T, T, E, E, F, E, T, F]), ([F, E, E, T, T, F, E, E, T, E, F, E, T, F], [F, E, E, T, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5888 (And.intro z_5910 trivial))

theorem z_5912 : le (tf [E, F, E, T, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, F, T, E, F] [([E, F, E, T, E, F, T, T, E, E, F, T, E, F], [F, E, E, T, E, F, T, T, E, E, F, T, E, F]), ([E, F, E, T, T, F, E, E, T, E, F, T, E, F], [E, F, E, T, T, F, E, E, T, E, F, T, F, E]), ([E, F, E, T, T, F, E, T, E, E, F, E, T, F], [F, E, E, T, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5889 (And.intro z_2661 (And.intro z_5911 trivial)))

theorem z_5913 : le (tf [E, E, F, T, T, F, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, E, T, F, E, E, F] [([E, E, F, T, E, F, T, T, E, T, F, E, E, F], [E, F, E, T, E, F, T, T, E, T, F, E, E, F]), ([E, E, F, T, T, F, E, E, T, T, F, E, E, F], [E, E, F, T, T, F, E, E, T, T, F, E, F, E]), ([E, E, F, T, T, F, E, T, E, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5890 (And.intro z_3018 (And.intro z_5912 trivial)))

theorem z_5914 : le (tf [F, E, E, E, T, F, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, E, E, T, F, T, E] [([F, E, E, E, T, F, E, F, T, E, T, F, T, E], [F, E, E, F, T, E, E, F, T, E, T, F, T, E]), ([F, E, E, E, T, F, T, F, E, E, T, F, E, T], [F, E, E, F, T, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4433 (And.intro z_2287 trivial))

theorem z_5915 : le (tf [F, E, E, E, T, F, T, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, E, T, E, E, T, F] [([F, E, E, E, T, F, E, F, T, T, E, E, T, F], [F, E, E, F, T, E, E, F, T, T, E, E, T, F]), ([F, E, E, E, T, F, T, F, E, E, T, E, T, F], [F, E, E, E, T, F, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5056 (And.intro z_5914 trivial))

theorem z_5916 : le (tf [F, E, E, E, T, F, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, F, E, E, E, T, F] [([F, E, E, E, T, F, T, E, F, T, E, E, T, F], [F, E, E, E, T, F, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5915 trivial)

theorem z_5917 : le (tf [F, E, E, T, E, F, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, F, E, E, T, F] [([F, E, E, E, T, F, T, T, E, F, E, E, T, F], [F, E, E, E, T, F, T, T, F, E, E, E, T, F]), ([F, E, E, T, E, F, T, E, T, F, E, E, T, F], [F, E, E, T, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5916 (And.intro z_5887 trivial))

theorem z_5918 : le (tf [E, F, E, T, T, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, F, E, E, T, F] [([E, F, E, T, E, F, T, T, E, F, E, E, T, F], [F, E, E, T, E, F, T, T, E, F, E, E, T, F]), ([E, F, E, T, T, F, E, E, T, F, E, E, T, F], [F, E, E, T, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5917 (And.intro z_5910 trivial))

theorem z_5919 : le (tf [F, E, E, E, F, T, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, F, E, E, T, F] [([F, E, E, E, F, T, T, E, T, F, E, E, T, F], [F, E, E, F, E, T, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5036 trivial)

theorem z_5920 : le (tf [E, F, E, T, F, E, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, F, E, E, T, F] [([E, F, E, E, F, T, T, T, E, F, E, E, T, F], [F, E, E, E, F, T, T, T, E, F, E, E, T, F]), ([E, F, E, T, F, E, T, E, T, F, E, E, T, F], [F, E, E, T, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5919 (And.intro z_5887 trivial))

theorem z_5921 : le (tf [E, T, F, E, F, E, T, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, F, E, E, T, F] [([E, E, F, T, F, E, T, T, E, F, E, E, T, F], [E, F, E, T, F, E, T, T, E, F, E, E, T, F]), ([E, T, F, E, F, E, T, E, T, F, E, E, T, F], [E, T, F, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5920 (And.intro z_5893 trivial))

theorem z_5922 : le (tf [E, T, F, E, T, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, F, E, E, T, F] [([E, E, F, T, T, F, E, T, E, F, E, E, T, F], [E, F, E, T, T, F, E, T, E, F, E, E, T, F]), ([E, T, F, E, E, F, T, T, E, F, E, E, T, F], [E, T, F, E, F, E, T, T, E, F, E, E, T, F]), ([E, T, F, E, T, F, E, E, T, F, E, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5918 (And.intro z_5921 (And.intro z_2306 trivial)))

theorem z_5923 : le (tf [E, T, F, E, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, F, T, E, F] [([E, E, F, T, T, F, E, T, E, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, E, F, T, E, F]), ([E, T, F, E, E, F, T, T, E, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, E, F, T, E, F]), ([E, T, F, E, T, F, E, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, E, T, E, F, T, F, E]), ([E, T, F, E, T, F, E, T, E, E, F, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5912 (And.intro z_5895 (And.intro z_2672 (And.intro z_5922 trivial))))

theorem z_5924 : le (tf [E, T, F, E, T, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, T, F, E, E, F] [([E, E, F, T, T, F, E, E, T, T, F, E, E, F], [E, E, F, T, T, F, E, E, T, T, F, E, F, E]), ([E, T, F, E, E, F, T, E, T, T, F, E, E, F], [E, T, F, E, E, F, T, E, T, T, F, E, F, E]), ([E, T, F, E, T, F, E, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3018 (And.intro z_2582 (And.intro z_2672 trivial)))

theorem z_5925 : le (tf [T, F, F, E, E, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, F, T, E, T, F] [([T, F, F, E, E, E, E, E, T, F, E, T, T, F], [T, F, F, E, E, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5062 trivial)

theorem z_5926 : le (tf [T, F, E, F, E, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, F, T, E, T, F] [([E, F, T, F, E, E, E, T, E, F, T, E, T, F], [E, F, T, F, E, E, E, T, E, F, T, F, T, E]), ([T, F, E, F, E, E, E, E, T, F, T, E, T, F], [T, F, F, E, E, E, E, E, T, F, T, E, T, F]), ([T, F, E, F, E, E, E, T, E, F, E, T, T, F], [T, F, F, E, E, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5030 (And.intro z_5925 (And.intro z_5063 trivial)))

theorem z_5927 : le (tf [T, F, E, E, F, E, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, F, E, E, T, F] [([E, F, T, E, F, E, E, T, T, F, E, E, T, F], [E, F, T, F, E, E, E, T, T, F, E, E, T, F]), ([T, F, E, E, F, E, E, T, E, F, T, E, T, F], [T, F, E, F, E, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5031 (And.intro z_5926 trivial))

theorem z_5928 : le (tf [T, F, E, E, E, F, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, E, E, T, F] [([E, F, T, E, E, F, T, E, T, F, E, E, T, F], [F, E, T, E, E, F, T, E, T, F, E, E, T, F]), ([T, F, E, E, E, F, E, T, T, F, E, E, T, F], [T, F, E, E, F, E, E, T, T, F, E, E, T, F]), ([T, F, E, E, E, F, T, E, E, F, T, E, T, F], [T, F, E, E, E, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5023 (And.intro z_5927 (And.intro z_4942 trivial)))

theorem z_5929 : le (tf [F, E, F, E, E, T, E, F, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, F, E, T, T, F, E, T] [([F, E, F, E, E, E, T, F, E, T, T, F, E, T], [F, F, E, E, E, E, T, F, E, T, T, F, E, T]), ([F, E, F, E, E, T, E, F, E, T, E, F, T, T], [F, F, E, E, E, T, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_32 (And.intro z_2202 trivial))

theorem z_5930 : le (tf [F, E, E, F, E, T, E, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, F, E, T, T, F, T, E] [([F, E, E, F, E, E, T, F, E, T, T, F, T, E], [F, E, F, E, E, E, T, F, E, T, T, F, T, E]), ([F, E, E, F, E, T, E, F, E, T, T, F, E, T], [F, E, F, E, E, T, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3193 (And.intro z_5929 trivial))

theorem z_5931 : le (tf [F, E, F, T, E, E, E, F, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, F, E, T, T, F, E, T] [([F, E, F, E, T, E, E, F, E, T, T, F, E, T], [F, F, E, E, T, E, E, F, E, T, T, F, E, T]), ([F, E, F, T, E, E, E, F, E, T, E, F, T, T], [F, F, E, T, E, E, E, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2217 (And.intro z_2221 trivial))

theorem z_5932 : le (tf [F, E, E, T, F, E, E, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, F, E, T, T, F, T, E] [([F, E, E, E, F, T, E, F, E, T, T, F, T, E], [F, E, E, F, E, T, E, F, E, T, T, F, T, E]), ([F, E, E, T, F, E, E, F, E, T, T, F, E, T], [F, E, F, T, E, E, E, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5930 (And.intro z_5931 trivial))

theorem z_5933 : le (tf [F, E, E, F, E, T, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, F, T, E, T, F, E, T] [([F, E, E, F, E, E, T, F, T, E, T, F, E, T], [F, E, F, E, E, E, T, F, T, E, T, F, E, T]), ([F, E, E, F, E, T, E, F, E, T, T, F, E, T], [F, E, F, E, E, T, E, F, E, T, T, F, E, T]), ([F, E, E, F, E, T, E, F, T, E, E, F, T, T], [F, E, F, E, E, T, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3194 (And.intro z_5929 (And.intro z_2252 trivial)))

theorem z_5934 : le (tf [F, E, E, T, F, E, E, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, F, T, E, T, F, E, T] [([F, E, E, E, F, T, E, F, T, E, T, F, E, T], [F, E, E, F, E, T, E, F, T, E, T, F, E, T]), ([F, E, E, T, F, E, E, F, E, T, T, F, E, T], [F, E, F, T, E, E, E, F, E, T, T, F, E, T]), ([F, E, E, T, F, E, E, F, T, E, E, F, T, T], [F, E, F, T, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5933 (And.intro z_5931 (And.intro z_2255 trivial)))

theorem z_5935 : le (tf [F, E, E, T, E, F, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, F, T, E, T, F, T, E] [([F, E, E, E, T, F, E, F, T, E, T, F, T, E], [F, E, E, F, T, E, E, F, T, E, T, F, T, E]), ([F, E, E, T, E, F, E, F, E, T, T, F, T, E], [F, E, E, T, F, E, E, F, E, T, T, F, T, E]), ([F, E, E, T, E, F, E, F, T, E, T, F, E, T], [F, E, E, T, F, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4433 (And.intro z_5932 (And.intro z_5934 trivial)))

theorem z_5936 : le (tf [F, E, E, T, E, F, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, F, E, E, T, F, E, T] [([F, E, E, E, T, F, T, F, E, E, T, F, E, T], [F, E, E, F, T, E, T, F, E, E, T, F, E, T]), ([F, E, E, T, E, F, E, F, T, E, T, F, E, T], [F, E, E, T, F, E, E, F, T, E, T, F, E, T]), ([F, E, E, T, E, F, T, F, E, E, E, F, T, T], [F, E, E, T, F, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2287 (And.intro z_5934 (And.intro z_2256 trivial)))

theorem z_5937 : le (tf [E, F, E, T, E, F, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, F, E, E, T, F, T, E] [([E, F, E, E, T, F, T, F, E, E, T, F, T, E], [F, E, E, E, T, F, T, F, E, E, T, F, T, E]), ([E, F, E, T, E, F, E, F, T, E, T, F, T, E], [F, E, E, T, E, F, E, F, T, E, T, F, T, E]), ([E, F, E, T, E, F, T, F, E, E, T, F, E, T], [F, E, E, T, E, F, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5914 (And.intro z_5935 (And.intro z_5936 trivial)))

theorem z_5938 : le (tf [E, F, E, T, T, F, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, F, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5939 : le (tf [E, F, E, T, T, F, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, E, E, T, E, T, F] [([E, F, E, T, E, F, T, F, E, E, T, E, T, F], [E, F, E, T, E, F, T, F, E, E, T, F, T, E]), ([E, F, E, T, T, F, E, F, E, E, E, T, T, F], [E, F, E, T, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5937 (And.intro z_5938 trivial))

theorem z_5940 : le (tf [F, E, E, E, F, T, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, F, T, E, T, F, T, E] [([F, E, E, E, F, E, T, F, T, E, T, F, T, E], [F, E, E, F, E, E, T, F, T, E, T, F, T, E]), ([F, E, E, E, F, T, E, F, E, T, T, F, T, E], [F, E, E, F, E, T, E, F, E, T, T, F, T, E]), ([F, E, E, E, F, T, E, F, T, E, T, F, E, T], [F, E, E, F, E, T, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3195 (And.intro z_5930 (And.intro z_5933 trivial)))

theorem z_5941 : le (tf [F, E, E, E, F, T, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, F, E, E, T, F, E, T] [([F, E, E, E, F, T, E, F, T, E, T, F, E, T], [F, E, E, F, E, T, E, F, T, E, T, F, E, T]), ([F, E, E, E, F, T, T, F, E, E, E, F, T, T], [F, E, E, F, E, T, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5933 (And.intro z_2253 trivial))

theorem z_5942 : le (tf [E, F, E, E, F, T, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, T, F, E, E, T, F, T, E] [([E, F, E, E, F, T, E, F, T, E, T, F, T, E], [F, E, E, E, F, T, E, F, T, E, T, F, T, E]), ([E, F, E, E, F, T, T, F, E, E, T, F, E, T], [F, E, E, E, F, T, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5940 (And.intro z_5941 trivial))

theorem z_5943 : le (tf [E, F, E, T, F, E, E, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, F, T, E, T, F, T, E] [([E, F, E, E, F, T, E, F, T, E, T, F, T, E], [F, E, E, E, F, T, E, F, T, E, T, F, T, E]), ([E, F, E, T, F, E, E, F, E, T, T, F, T, E], [F, E, E, T, F, E, E, F, E, T, T, F, T, E]), ([E, F, E, T, F, E, E, F, T, E, T, F, E, T], [F, E, E, T, F, E, E, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5940 (And.intro z_5932 (And.intro z_5934 trivial)))

theorem z_5944 : le (tf [E, F, E, T, F, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, F, E, E, T, F, E, T] [([E, F, E, E, F, T, T, F, E, E, T, F, E, T], [F, E, E, E, F, T, T, F, E, E, T, F, E, T]), ([E, F, E, T, F, E, E, F, T, E, T, F, E, T], [F, E, E, T, F, E, E, F, T, E, T, F, E, T]), ([E, F, E, T, F, E, T, F, E, E, E, F, T, T], [F, E, E, T, F, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5941 (And.intro z_5934 (And.intro z_2256 trivial)))

theorem z_5945 : le (tf [E, E, F, T, F, E, T, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, T, F, E, E, T, F, T, E] [([E, E, F, E, F, T, T, F, E, E, T, F, T, E], [E, F, E, E, F, T, T, F, E, E, T, F, T, E]), ([E, E, F, T, F, E, E, F, T, E, T, F, T, E], [E, F, E, T, F, E, E, F, T, E, T, F, T, E]), ([E, E, F, T, F, E, T, F, E, E, T, F, E, T], [E, F, E, T, F, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5942 (And.intro z_5943 (And.intro z_5944 trivial)))

theorem z_5946 : le (tf [F, E, T, F, F, E, E, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, F, E, E, E, E, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5947 : le (tf [F, T, E, F, E, F, E, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, F, E, E, E, E, T, T, T, F] [([F, E, T, F, E, F, E, E, E, E, T, T, T, F], [F, E, T, F, F, E, E, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5946 trivial)

theorem z_5948 : le (tf [E, T, F, F, E, F, E, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, F, E, E, E, T, E, T, T, F] [([E, T, F, F, E, F, E, E, E, E, T, T, T, F], [F, T, E, F, E, F, E, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5947 trivial)

theorem z_5949 : le (tf [E, T, F, F, E, E, F, E, E, T, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, F, E, E, T, T, E, T, F] [([E, T, F, F, E, E, F, E, E, T, E, T, T, F], [E, T, F, F, E, F, E, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5948 trivial)

theorem z_5950 : le (tf [E, T, F, F, E, E, F, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, F, E, T, E, E, T, T, F] [([E, T, F, F, E, E, F, E, E, T, E, T, T, F], [E, T, F, F, E, F, E, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5948 trivial)

theorem z_5951 : le (tf [E, T, F, F, E, E, E, F, T, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, F, T, E, T, E, T, F] [([E, T, F, F, E, E, E, F, E, T, T, E, T, F], [E, T, F, F, E, E, F, E, E, T, T, E, T, F]), ([E, T, F, F, E, E, E, F, T, E, E, T, T, F], [E, T, F, F, E, E, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5949 (And.intro z_5950 trivial))

theorem z_5952 : le (tf [E, T, F, F, E, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, F, E, E, E, T, T, F] [([E, T, F, F, E, E, E, F, T, E, E, T, T, F], [E, T, F, F, E, E, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5950 trivial)

theorem z_5953 : le (tf [E, T, F, E, F, E, T, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, F, E, E, T, E, T, F] [([E, E, F, T, F, E, T, F, E, E, T, E, T, F], [E, E, F, T, F, E, T, F, E, E, T, F, T, E]), ([E, T, F, E, F, E, E, F, T, E, T, E, T, F], [E, T, F, F, E, E, E, F, T, E, T, E, T, F]), ([E, T, F, E, F, E, T, F, E, E, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5945 (And.intro z_5951 (And.intro z_5952 trivial)))

theorem z_5954 : le (tf [E, T, F, E, T, F, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, F, E, E, E, E, T, T, F] [([E, E, F, T, T, F, F, E, E, E, E, T, T, F], [E, F, E, T, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5938 trivial)

theorem z_5955 : le (tf [E, T, F, E, T, F, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, E, E, T, E, T, F] [([E, E, F, T, T, F, E, F, E, E, T, E, T, F], [E, F, E, T, T, F, E, F, E, E, T, E, T, F]), ([E, T, F, E, E, F, T, F, E, E, T, E, T, F], [E, T, F, E, F, E, T, F, E, E, T, E, T, F]), ([E, T, F, E, T, F, E, F, E, E, E, T, T, F], [E, T, F, E, T, F, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5939 (And.intro z_5953 (And.intro z_5954 trivial)))

theorem z_5956 : le (tf [T, E, F, E, F, E, E, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, E, T, F, E, T, F, T, E] [([E, T, F, E, F, E, E, T, F, E, T, F, T, E], [E, T, F, F, E, E, E, T, F, E, T, F, T, E]), ([T, E, F, E, F, E, E, E, F, T, T, F, T, E], [T, F, E, E, F, E, E, E, F, T, T, F, T, E]), ([T, E, F, E, F, E, E, T, F, E, T, F, E, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2279 (And.intro z_4426 (And.intro z_4428 trivial)))

theorem z_5957 : le (tf [F, E, F, E, T, E, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, F, E, E, E, T, T, T, F] [([F, E, F, E, E, T, F, E, E, E, T, T, T, F], [F, F, E, E, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5043 trivial)

theorem z_5958 : le (tf [F, E, T, F, E, E, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, E, E, E, T, T, T, F] [([F, E, E, F, T, E, F, E, E, E, T, T, T, F], [F, E, F, E, T, E, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5957 trivial)

theorem z_5959 : le (tf [F, E, T, F, E, E, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, E, T, E, T, T, F] [([F, E, E, F, T, E, E, F, E, T, E, T, T, F], [F, E, F, E, T, E, E, F, E, T, E, T, T, F]), ([F, E, T, F, E, E, E, F, E, E, T, T, T, F], [F, E, T, F, E, E, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5050 (And.intro z_5958 trivial))

theorem z_5960 : le (tf [E, F, T, F, E, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, F, T, E, E, T, T, F] [([E, F, E, F, T, E, E, F, T, E, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, E, T, T, F]), ([E, F, T, F, E, E, E, F, E, T, E, T, T, F], [F, E, T, F, E, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5051 (And.intro z_5959 trivial))

theorem z_5961 : le (tf [T, F, F, E, E, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, E, E, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5962 : le (tf [T, F, E, F, E, E, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, F, E, T, E, T, T, F] [([E, F, T, F, E, E, E, F, E, T, E, T, T, F], [F, E, T, F, E, E, E, F, E, T, E, T, T, F]), ([T, F, E, F, E, E, E, F, E, E, T, T, T, F], [T, F, F, E, E, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5959 (And.intro z_5961 trivial))

theorem z_5963 : le (tf [T, F, E, E, F, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, F, T, E, E, T, T, F] [([E, F, T, E, F, E, E, F, T, E, E, T, T, F], [E, F, T, F, E, E, E, F, T, E, E, T, T, F]), ([T, F, E, E, F, E, E, F, E, T, E, T, T, F], [T, F, E, F, E, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5960 (And.intro z_5962 trivial))

theorem z_5964 : le (tf [T, E, F, E, F, E, T, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, T, F, E, E, E, T, T, F] [([E, T, F, E, F, E, T, F, E, E, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, E, T, T, F]), ([T, E, F, E, F, E, E, F, T, E, E, T, T, F], [T, F, E, E, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5952 (And.intro z_5963 trivial))

theorem z_5965 : le (tf [T, E, F, E, F, E, T, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, T, E, F, E, T, E, T, F] [([E, T, F, E, F, E, T, E, F, E, T, E, T, F], [E, T, F, E, F, E, T, F, E, E, T, E, T, F]), ([T, E, F, E, F, E, E, T, F, E, T, E, T, F], [T, E, F, E, F, E, E, T, F, E, T, F, T, E]), ([T, E, F, E, F, E, T, E, F, E, E, T, T, F], [T, E, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5953 (And.intro z_5956 (And.intro z_5964 trivial)))

theorem z_5966 : le (tf [T, E, F, E, T, F, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, F, E, E, E, T, T, F] [([E, T, F, E, T, F, E, F, E, E, E, T, T, F], [E, T, F, E, T, F, F, E, E, E, E, T, T, F]), ([T, E, F, E, E, F, T, F, E, E, E, T, T, F], [T, E, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5954 (And.intro z_5964 trivial))

theorem z_5967 : le (tf [T, E, F, E, T, F, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, E, T, E, T, F] [([E, T, F, E, T, F, E, E, F, E, T, E, T, F], [E, T, F, E, T, F, E, F, E, E, T, E, T, F]), ([T, E, F, E, E, F, T, E, F, E, T, E, T, F], [T, E, F, E, F, E, T, E, F, E, T, E, T, F]), ([T, E, F, E, T, F, E, E, F, E, E, T, T, F], [T, E, F, E, T, F, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5955 (And.intro z_5965 (And.intro z_5966 trivial)))

theorem z_5968 : le (tf [T, E, F, E, T, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, F, E, E, T, F] [([E, T, F, E, T, F, E, E, T, F, E, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, F, T, E]), ([T, E, F, E, E, F, T, E, T, F, E, E, T, F], [T, F, E, E, E, F, T, E, T, F, E, E, T, F]), ([T, E, F, E, T, F, E, E, E, F, T, E, T, F], [T, E, F, E, T, F, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2306 (And.intro z_5928 (And.intro z_5967 trivial)))

theorem z_5969 : le (tf [T, E, F, E, T, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, E, F, T, E, F] [([E, T, F, E, T, F, E, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, E, T, E, F, T, F, E]), ([T, E, F, E, E, F, T, E, T, E, F, T, E, F], [T, F, E, E, E, F, T, E, T, E, F, T, E, F]), ([T, E, F, E, T, F, E, E, E, T, F, T, E, F], [T, E, F, E, T, F, E, E, F, T, E, T, E, F]), ([T, E, F, E, T, F, E, E, T, E, F, E, T, F], [T, E, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2672 (And.intro z_5067 (And.intro z_4775 (And.intro z_5968 trivial))))

theorem z_5970 : le (tf [T, E, E, F, T, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, T, F, E, E, F] [([E, T, E, F, T, F, E, E, T, T, F, E, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, E, F]), ([T, E, E, F, E, F, T, E, T, T, F, E, E, F], [T, E, F, E, E, F, T, E, T, T, F, E, E, F]), ([T, E, E, F, T, F, E, E, T, E, F, T, E, F], [T, E, F, E, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5924 (And.intro z_5899 (And.intro z_5969 trivial)))

theorem z_5971 : le (tf [T, E, F, E, T, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, E, E, F, E, T, F] [([E, T, F, E, T, F, E, T, E, E, F, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F]), ([T, E, F, E, E, F, T, T, E, E, F, E, T, F], [T, F, E, E, E, F, T, T, E, E, F, E, T, F]), ([T, E, F, E, T, F, E, E, T, E, F, E, T, F], [T, E, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5922 (And.intro z_5901 (And.intro z_5968 trivial)))

theorem z_5972 : le (tf [T, E, E, F, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, E, F, T, E, F] [([E, T, E, F, T, F, E, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, E, E, F, E, F, T, T, E, E, F, T, E, F], [T, E, F, E, E, F, T, T, E, E, F, T, E, F]), ([T, E, E, F, T, F, E, E, T, E, F, T, E, F], [T, E, F, E, T, F, E, E, T, E, F, T, E, F]), ([T, E, E, F, T, F, E, T, E, E, F, E, T, F], [T, E, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5923 (And.intro z_5902 (And.intro z_5969 (And.intro z_5971 trivial))))

theorem z_5973 : le (tf [E, T, E, F, T, T, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, E, F, T, E, E, E, F] [([E, E, T, F, T, T, F, E, F, T, E, E, E, F], [E, E, T, F, T, T, F, E, F, T, E, E, F, E]), ([E, T, E, F, T, E, F, T, F, T, E, E, E, F], [E, T, E, F, T, F, E, T, F, T, E, E, E, F]), ([E, T, E, F, T, T, F, E, F, E, T, E, E, F], [E, T, F, E, T, T, F, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2964 (And.intro z_5908 (And.intro z_5705 trivial)))

theorem z_5974 : le (tf [F, E, E, T, T, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, E, E, E, F, E, T, F] [([F, E, E, T, T, E, F, T, E, E, F, E, T, F], [F, E, E, T, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5911 trivial)

theorem z_5975 : le (tf [E, F, E, T, T, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, F, T, E, F] [([E, F, E, T, T, E, F, T, E, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, E, F, T, E, F]), ([E, F, E, T, T, T, F, E, E, E, F, E, T, F], [F, E, E, T, T, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5912 (And.intro z_5974 trivial))

theorem z_5976 : le (tf [E, E, F, T, T, T, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, E, T, F, E, E, F] [([E, E, F, T, T, E, F, T, E, T, F, E, E, F], [E, E, F, T, T, F, E, T, E, T, F, E, E, F]), ([E, E, F, T, T, T, F, E, E, E, F, T, E, F], [E, F, E, T, T, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5913 (And.intro z_5975 trivial))

theorem z_5977 : le (tf [E, F, E, T, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, F, E, E, T, F] [([E, F, E, T, T, E, F, T, E, F, E, E, T, F], [E, F, E, T, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5918 trivial)

theorem z_5978 : le (tf [E, T, F, E, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, F, E, E, T, F] [([E, E, F, T, T, T, F, E, E, F, E, E, T, F], [E, F, E, T, T, T, F, E, E, F, E, E, T, F]), ([E, T, F, E, T, E, F, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5977 (And.intro z_5922 trivial))

theorem z_5979 : le (tf [E, T, F, E, T, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, F, T, E, F] [([E, E, F, T, T, T, F, E, E, E, F, T, E, F], [E, F, E, T, T, T, F, E, E, E, F, T, E, F]), ([E, T, F, E, T, E, F, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, E, F]), ([E, T, F, E, T, T, F, E, E, E, F, E, T, F], [E, T, F, E, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5975 (And.intro z_5923 (And.intro z_5978 trivial)))

theorem z_5980 : le (tf [T, E, F, E, T, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, E, E, F, E, T, F] [([E, T, F, E, T, T, F, E, E, E, F, E, T, F], [E, T, F, E, T, T, F, E, E, F, E, E, T, F]), ([T, E, F, E, T, E, F, T, E, E, F, E, T, F], [T, E, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5978 (And.intro z_5971 trivial))

theorem z_5981 : le (tf [T, E, E, F, T, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, E, F, T, E, F] [([E, T, E, F, T, T, F, E, E, E, F, T, E, F], [E, T, F, E, T, T, F, E, E, E, F, T, E, F]), ([T, E, E, F, T, E, F, T, E, E, F, T, E, F], [T, E, E, F, T, F, E, T, E, E, F, T, E, F]), ([T, E, E, F, T, T, F, E, E, E, F, E, T, F], [T, E, F, E, T, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5979 (And.intro z_5972 (And.intro z_5980 trivial)))

theorem z_5982 : le (tf [E, T, T, F, F, E, T, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, T, F, E, E, E, F] [([E, T, T, F, F, E, E, T, T, F, E, E, E, F], [E, T, T, F, F, E, E, T, T, F, E, E, F, E]), ([E, T, T, F, F, E, T, E, E, F, T, E, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5513 (And.intro z_3057 trivial))

theorem z_5983 : le (tf [T, E, E, F, T, F, T, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, F, E, E] [([E, T, E, F, T, F, T, E, E, F, T, F, E, E], [E, T, F, E, T, F, T, E, E, F, T, F, E, E]), ([T, E, E, F, T, F, E, T, E, F, T, F, E, E], [T, E, E, F, T, F, E, T, F, E, T, F, E, E]), ([T, E, E, F, T, F, T, E, E, F, E, F, T, E], [T, E, F, E, T, F, T, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2144 (And.intro z_5506 (And.intro z_4931 trivial)))

theorem z_5984 : le (tf [T, E, E, F, T, F, T, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, T, F, E, E, F, E] [([E, T, E, F, T, F, T, E, T, F, E, E, F, E], [E, T, F, E, T, F, T, E, T, F, E, E, F, E]), ([T, E, E, F, T, F, E, T, T, F, E, E, F, E], [T, E, E, F, T, F, E, T, T, F, E, F, E, E]), ([T, E, E, F, T, F, T, E, E, F, T, E, F, E], [T, E, E, F, T, F, T, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2145 (And.intro z_5507 (And.intro z_5983 trivial)))

end Cgt.Cert_4_6
