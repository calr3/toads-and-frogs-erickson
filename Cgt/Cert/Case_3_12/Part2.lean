module

public import Cgt.Cert.Case_3_12.Part1

@[expose] public section

/-! Machine-generated certificate: `T^3 □^12 F^3` is infinitesimal (part 2 of 3). -/

namespace Cgt.Cert_3_12
open Cell Game

theorem z_3990 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, T, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2305 (And.intro z_3988 (And.intro z_3989 trivial)))

theorem z_3991 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E] [([E, F, T, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2306 (And.intro z_3990 trivial))

theorem z_3992 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, E, T, T, E, F, E] [([E, F, T, E, E, E, E, E, E, E, F, E, E, T, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, E, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3983 (And.intro z_3991 trivial))

theorem z_3993 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T] [([F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, E, F, T], [F, E, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, T]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2162 (And.intro z_2285 trivial))

theorem z_3994 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T] [([F, E, E, T, E, E, E, F, E, E, E, E, E, E, T, E, F, T], [F, E, E, T, E, E, F, E, E, E, E, E, E, E, T, E, F, T]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, E, E, T, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2161 (And.intro z_2302 trivial))

theorem z_3995 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T] [([E, F, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, E, E, T, F, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3994 (And.intro z_3987 trivial))

theorem z_3996 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T] [([E, F, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3993 (And.intro z_3995 trivial))

theorem z_3997 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T] [([E, F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, E, F, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2307 (And.intro z_3996 trivial))

theorem z_3998 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E] [([E, F, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2308 (And.intro z_3991 (And.intro z_3997 trivial)))

theorem z_3999 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, E, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3984 (And.intro z_3992 (And.intro z_3998 trivial)))

theorem z_4000 : le (tf [T, F, E, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F] [([E, F, T, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F], [F, E, T, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3985 (And.intro z_3999 trivial))

theorem z_4001 : le (tf [F, E, T, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F] [([F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2166 (And.intro z_3984 (And.intro z_2310 trivial)))

theorem z_4002 : le (tf [F, E, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E] [([F, E, E, T, E, E, F, E, E, E, E, E, E, E, F, T, T, E], [F, E, E, T, E, F, E, E, E, E, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1382 (And.intro z_2322 trivial))

theorem z_4003 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T] [([F, E, E, T, E, F, E, E, E, E, E, E, E, E, F, T, E, T], [F, E, E, T, F, E, E, E, E, E, E, E, E, E, F, T, E, T]), ([F, E, T, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1381 (And.intro z_2321 trivial))

theorem z_4004 : le (tf [F, E, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T] [([F, E, E, T, F, E, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, F, T, E, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1380 trivial)

theorem z_4005 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T] [([E, F, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4004 trivial)

theorem z_4006 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T] [([E, F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4003 (And.intro z_4005 trivial))

theorem z_4007 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E] [([E, F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4002 (And.intro z_4006 trivial))

theorem z_4008 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2493 (And.intro z_4006 trivial))

theorem z_4009 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T, E], [T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2494 (And.intro z_4007 (And.intro z_4008 trivial)))

theorem z_4010 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E, E] [([E, F, T, E, E, E, E, E, F, E, E, E, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T, E], [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2877 (And.intro z_4009 trivial))

theorem z_4011 : le (tf [F, E, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T] [([F, E, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, T], [F, E, E, T, E, E, F, E, E, E, E, E, E, T, E, F, E, T]), ([F, E, T, E, E, E, F, E, E, E, E, E, E, E, T, E, F, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1488 (And.intro z_2291 trivial))

theorem z_4012 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T] [([E, F, T, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T], [E, F, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, T]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, E, E, T, F, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2476 (And.intro z_4006 trivial))

theorem z_4013 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, E, T, E, F, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4011 (And.intro z_4012 trivial))

theorem z_4014 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T] [([E, F, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, E, F, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2496 (And.intro z_4013 trivial))

theorem z_4015 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E] [([E, F, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E], [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T], [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2878 (And.intro z_4010 (And.intro z_4014 trivial)))

theorem z_4016 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T] [([E, F, T, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T], [E, F, T, E, F, E, E, E, E, E, E, E, E, F, T, E, E, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, E, E, E, F, T, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_4005 trivial))

theorem z_4017 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, F, T, E] [([E, F, T, E, E, F, E, E, E, E, E, E, E, E, T, F, T, E], [E, F, T, E, F, E, E, E, E, E, E, E, E, E, T, F, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, F, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2479 (And.intro z_4016 trivial))

theorem z_4018 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, T, E, E, T, F] [([E, F, T, E, E, F, E, E, E, E, E, E, E, T, E, E, T, F], [E, F, T, E, F, E, E, E, E, E, E, E, E, T, E, E, T, F]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, E, T, F], [T, F, E, E, E, F, E, E, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2480 (And.intro z_4017 trivial))

theorem z_4019 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, E, T, F] [([E, F, T, E, E, E, F, E, E, E, E, E, T, E, E, E, T, F], [E, F, T, E, E, F, E, E, E, E, E, E, T, E, E, E, T, F]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, T, E, E, T, F], [T, F, E, E, E, F, E, E, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2489 (And.intro z_4018 trivial))

theorem z_4020 : le (tf [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F] [([E, F, T, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, E, T, F], [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2501 (And.intro z_4019 trivial))

theorem z_4021 : le (tf [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, E, F] [([E, F, T, E, E, E, E, E, F, E, E, T, E, E, E, T, E, F], [E, F, T, E, E, E, E, F, E, E, E, T, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, E, F], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2498 (And.intro z_4015 (And.intro z_4020 trivial)))

theorem z_4022 : le (tf [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2502 (And.intro z_4020 trivial))

theorem z_4023 : le (tf [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F], [E, F, T, E, E, E, E, E, F, E, T, E, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2503 (And.intro z_4021 (And.intro z_4022 trivial)))

theorem z_4024 : le (tf [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4001 (And.intro z_3999 (And.intro z_4023 trivial)))

theorem z_4025 : le (tf [T, E, F, E, E, E, E, E, E, E, T, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, E, T, F, E, T, E, E, E, F] [([E, T, F, E, E, E, E, E, E, E, T, F, E, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, F, T, E, E, T, E, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F], [T, F, E, E, E, E, E, E, E, E, E, F, T, T, E, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2867 (And.intro z_4000 (And.intro z_4024 trivial)))

theorem z_4026 : le (tf [T, E, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F] [([E, T, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F], [E, T, F, E, E, E, E, E, E, E, T, F, T, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F], [T, E, F, E, E, E, E, E, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2868 (And.intro z_4025 trivial))

theorem z_4027 : le (tf [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1493 (And.intro z_2296 trivial))

theorem z_4028 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F] [([F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1491 (And.intro z_2294 trivial))

theorem z_4029 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F] [([F, E, E, T, E, E, E, F, E, E, E, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, F, E, E, E, E, E, T, E, F, T, E]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1489 (And.intro z_2292 trivial))

theorem z_4030 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, E, E, F, T, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2291 (And.intro z_3986 trivial))

theorem z_4031 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2292 (And.intro z_4030 trivial))

theorem z_4032 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F] [([E, F, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4029 (And.intro z_4031 trivial))

theorem z_4033 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F] [([E, F, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4028 (And.intro z_4032 trivial))

theorem z_4034 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4027 (And.intro z_4033 trivial))

theorem z_4035 : le (tf [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2314 (And.intro z_4034 trivial))

theorem z_4036 : le (tf [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2315 (And.intro z_4023 (And.intro z_4035 trivial)))

theorem z_4037 : le (tf [T, E, F, E, E, E, E, E, E, T, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, T, E, F, E, E, T, E, E, F] [([E, T, F, E, E, E, E, E, E, T, E, F, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, E, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2931 (And.intro z_4024 (And.intro z_4036 trivial)))

theorem z_4038 : le (tf [T, E, E, F, E, E, E, E, E, T, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, E, F, E, T, E, E, E, F] [([E, T, E, F, E, E, E, E, E, T, E, F, E, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, E, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F], [T, E, F, E, E, E, E, E, E, E, T, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2932 (And.intro z_4025 (And.intro z_4037 trivial)))

theorem z_4039 : le (tf [T, E, E, E, F, E, E, E, E, T, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, E, T, E, F, T, E, E, E, E, F] [([E, T, E, E, F, E, E, E, E, T, E, F, T, E, E, E, E, F], [E, T, E, F, E, E, E, E, E, T, E, F, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F], [T, E, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, E, F, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3476 (And.intro z_4026 (And.intro z_4038 trivial)))

theorem z_4040 : le (tf [T, E, E, E, E, F, E, E, E, T, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, E, E, T, T, F, E, E, E, E, E, F] [([E, T, E, E, E, F, E, E, E, T, T, F, E, E, E, E, E, F], [E, T, E, E, F, E, E, E, E, T, T, F, E, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, E, T, E, F, T, E, E, E, E, F], [T, E, E, E, F, E, E, E, E, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3477 (And.intro z_4039 trivial))

theorem z_4041 : le (tf [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2523 (And.intro z_4035 trivial))

theorem z_4042 : le (tf [T, E, F, E, E, E, E, E, T, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, F, E, E, E, T, E, F] [([E, T, F, E, E, E, E, E, T, E, E, F, E, E, E, T, E, F], [E, T, F, E, E, E, E, E, T, E, F, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2936 (And.intro z_4036 (And.intro z_4041 trivial)))

theorem z_4043 : le (tf [T, E, E, F, E, E, E, E, T, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, F, E, E, T, E, E, F] [([E, T, E, F, E, E, E, E, T, E, E, F, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, F, E, E, E, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2937 (And.intro z_4037 (And.intro z_4042 trivial)))

theorem z_4044 : le (tf [T, E, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F] [([E, T, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, E, F, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, E, F, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, E, F, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, F, E, E, T, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3478 (And.intro z_4038 (And.intro z_4043 trivial)))

theorem z_4045 : le (tf [T, E, E, E, E, F, E, E, T, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, E, T, E, E, F, T, E, E, E, E, F] [([E, T, E, E, E, F, E, E, T, E, E, F, T, E, E, E, E, F], [E, T, E, E, F, E, E, E, T, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, E, T, E, F, T, E, E, E, E, F], [T, E, E, E, F, E, E, E, E, T, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, E, E, F, E, T, E, E, E, F], [T, E, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3479 (And.intro z_4039 (And.intro z_4044 trivial)))

theorem z_4046 : le (tf [T, E, E, E, E, E, F, E, T, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, E, T, E, T, F, E, E, E, E, E, F] [([E, T, E, E, E, E, F, E, T, E, T, F, E, E, E, E, E, F], [E, T, E, E, E, F, E, E, T, E, T, F, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, E, T, T, F, E, E, E, E, E, F], [T, E, E, E, E, F, E, E, E, T, T, F, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, E, E, F, T, E, E, E, E, F], [T, E, E, E, E, F, E, E, T, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3480 (And.intro z_4040 (And.intro z_4045 trivial)))

theorem z_4047 : le (tf [T, E, E, E, E, E, F, E, T, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, E, T, T, E, E, F, E, E, E, E, F] [([E, T, E, E, E, E, F, E, T, T, E, E, F, E, E, E, E, F], [E, T, E, E, E, F, E, E, T, T, E, E, F, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, E, T, E, F, E, E, E, E, F], [T, E, E, E, E, E, F, E, T, E, T, F, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3481 (And.intro z_4046 trivial))

theorem z_4048 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T] [([E, F, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T], [F, E, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 trivial)

theorem z_4049 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, E, T, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2322 (And.intro z_4048 trivial))

theorem z_4050 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2323 (And.intro z_4049 trivial))

theorem z_4051 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T] [([E, F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2324 (And.intro z_4049 trivial))

theorem z_4052 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E] [([E, F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, F, E, T, T, E], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2325 (And.intro z_4050 (And.intro z_4051 trivial)))

theorem z_4053 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E] [([E, F, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E], [F, E, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2326 (And.intro z_4052 trivial))

theorem z_4054 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T] [([E, F, T, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2327 (And.intro z_4051 trivial))

theorem z_4055 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, E, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2328 (And.intro z_4052 (And.intro z_4054 trivial)))

theorem z_4056 : le (tf [T, E, F, E, E, E, E, E, E, F, E, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, F, E, E, T, F, E, T, E, E] [([E, T, F, E, E, E, E, E, E, F, E, E, T, F, E, T, E, E], [E, T, F, E, E, E, E, E, F, E, E, E, T, F, E, T, E, E]), ([T, E, F, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E], [T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E]), ([T, E, F, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2842 (And.intro z_4053 (And.intro z_4055 trivial)))

theorem z_4057 : le (tf [T, E, E, F, E, E, E, E, E, F, E, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, E, T, F, T, E, E, E] [([E, T, E, F, E, E, E, E, E, F, E, E, T, F, T, E, E, E], [E, T, F, E, E, E, E, E, E, F, E, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E], [T, E, F, E, E, E, E, E, E, F, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2843 (And.intro z_4056 trivial))

theorem z_4058 : le (tf [T, E, E, F, E, E, E, E, E, F, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, E, T, T, E, F, E, E] [([E, T, E, F, E, E, E, E, E, F, E, E, T, T, E, F, E, E], [E, T, F, E, E, E, E, E, E, F, E, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, E, E, F, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2844 (And.intro z_4057 trivial))

theorem z_4059 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T] [([E, F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2295 (And.intro z_3989 trivial))

theorem z_4060 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, F, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2296 (And.intro z_3990 (And.intro z_4059 trivial)))

theorem z_4061 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T] [([E, F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2297 (And.intro z_4059 trivial))

theorem z_4062 : le (tf [T, E, F, E, E, E, E, E, E, F, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, F, E, T, E, E, E, F, T, E] [([E, T, F, E, E, E, E, E, E, F, E, T, E, E, E, F, T, E], [F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T, E]), ([T, E, F, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([T, E, F, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2851 (And.intro z_4060 (And.intro z_4061 trivial)))

theorem z_4063 : le (tf [T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, F, E, E] [([E, T, E, F, E, E, E, E, E, F, E, T, E, E, T, F, E, E], [E, T, F, E, E, E, E, E, E, F, E, T, E, E, T, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, E, E, F, E, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, E, E, F, T, E], [T, E, F, E, E, E, E, E, E, F, E, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2852 (And.intro z_4057 (And.intro z_4062 trivial)))

theorem z_4064 : le (tf [T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, F, E] [([E, T, E, F, E, E, E, E, E, F, E, T, E, T, E, E, F, E], [E, T, F, E, E, E, E, E, E, F, E, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, E, E, F, E, E, T, T, E, E, F, E], [T, E, E, F, E, E, E, E, E, F, E, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, E, F, E], [T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2853 (And.intro z_4058 (And.intro z_4063 trivial)))

theorem z_4065 : le (tf [T, E, E, F, E, E, E, E, E, F, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, T, T, E, E, E, E, F] [([E, T, E, F, E, E, E, E, E, F, E, T, T, E, E, E, E, F], [E, T, F, E, E, E, E, E, E, F, E, T, T, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2986 (And.intro z_4064 trivial))

theorem z_4066 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E] [([E, F, T, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F, E], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2879 (And.intro z_4015 (And.intro z_4061 trivial)))

theorem z_4067 : le (tf [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T] [([E, F, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2309 (And.intro z_4061 trivial))

theorem z_4068 : le (tf [T, E, F, E, E, E, E, E, E, F, T, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, F, T, E, E, E, E, T, F, E] [([E, T, F, E, E, E, E, E, E, F, T, E, E, E, E, T, F, E], [E, T, F, E, E, E, E, E, F, E, T, E, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2865 (And.intro z_4066 (And.intro z_4067 trivial)))

theorem z_4069 : le (tf [T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, F, E] [([E, T, E, F, E, E, E, E, E, F, T, E, E, E, T, E, F, E], [E, T, F, E, E, E, E, E, E, F, T, E, E, E, T, E, F, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, E, F, E], [T, E, E, F, E, E, E, E, E, F, E, T, E, E, T, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E], [T, E, F, E, E, E, E, E, E, F, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2866 (And.intro z_4063 (And.intro z_4068 trivial)))

theorem z_4070 : le (tf [T, E, E, F, E, E, E, E, E, F, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, T, E, E, T, E, E, E, F] [([E, T, E, F, E, E, E, E, E, F, T, E, E, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, F, T, E, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, E, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2867 (And.intro z_4064 (And.intro z_4069 trivial)))

theorem z_4071 : le (tf [T, E, E, E, F, E, E, E, E, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, E, F, T, E, T, E, E, E, E, F] [([E, T, E, E, F, E, E, E, E, F, T, E, T, E, E, E, E, F], [E, T, E, F, E, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, F, E, T, T, E, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, E, T, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2987 (And.intro z_4065 (And.intro z_4070 trivial)))

theorem z_4072 : le (tf [T, E, E, E, E, F, E, E, E, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, E, E, F, T, T, E, E, E, E, E, F] [([E, T, E, E, E, F, E, E, E, F, T, T, E, E, E, E, E, F], [E, T, E, E, F, E, E, E, E, F, T, T, E, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F], [T, E, E, E, F, E, E, E, E, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3482 (And.intro z_4071 trivial))

theorem z_4073 : le (tf [T, F, E, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2505 (And.intro z_4022 trivial))

theorem z_4074 : le (tf [T, E, F, E, E, E, E, E, T, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, F, E, E, E, E, E, T, E, F] [([E, T, F, E, E, E, E, E, T, F, E, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, E, T, F, E, E, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2989 (And.intro z_4023 (And.intro z_4073 trivial)))

theorem z_4075 : le (tf [T, E, E, F, E, E, E, E, T, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, F, E, E, E, E, T, E, E, F] [([E, T, E, F, E, E, E, E, T, F, E, E, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, T, F, E, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, E, E, F, T, E, E, E, T, E, F, E]), ([T, E, E, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, E, T, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2990 (And.intro z_4069 (And.intro z_4074 trivial)))

theorem z_4076 : le (tf [T, E, E, E, F, E, E, E, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, F, E, E, E, T, E, E, E, F] [([E, T, E, E, F, E, E, E, T, F, E, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, T, E, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, E, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2991 (And.intro z_4070 (And.intro z_4075 trivial)))

theorem z_4077 : le (tf [T, E, E, E, E, F, E, E, T, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, E, T, F, E, E, T, E, E, E, E, F] [([E, T, E, E, E, F, E, E, T, F, E, E, T, E, E, E, E, F], [E, T, E, E, F, E, E, E, T, F, E, E, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F], [T, E, E, E, F, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, F, E, E, E, T, E, E, E, F], [T, E, E, E, F, E, E, E, T, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2992 (And.intro z_4071 (And.intro z_4076 trivial)))

theorem z_4078 : le (tf [T, E, E, E, E, E, F, E, T, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, E, T, F, E, T, E, E, E, E, E, F] [([E, T, E, E, E, E, F, E, T, F, E, T, E, E, E, E, E, F], [E, T, E, E, E, F, E, E, T, F, E, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, E, F, T, T, E, E, E, E, E, F], [T, E, E, E, E, F, E, E, E, F, T, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F], [T, E, E, E, E, F, E, E, T, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3483 (And.intro z_4072 (And.intro z_4077 trivial)))

theorem z_4079 : le (tf [T, F, E, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, T, E, F, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2627 (And.intro z_4073 trivial))

theorem z_4080 : le (tf [T, E, F, E, E, E, E, T, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, F, E, E, E, E, T, E, F] [([E, T, F, E, E, E, E, T, E, E, F, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, T, E, F, E, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, F, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, E, T, F, E, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2994 (And.intro z_4074 (And.intro z_4079 trivial)))

theorem z_4081 : le (tf [T, E, E, F, E, E, E, T, E, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, F, E, E, E, T, E, E, F] [([E, T, E, F, E, E, E, T, E, E, F, E, E, E, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, F, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, F, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, E, T, F, E, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, T, E, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2995 (And.intro z_4075 (And.intro z_4080 trivial)))

theorem z_4082 : le (tf [T, E, E, E, F, E, E, T, E, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, F, E, E, T, E, E, E, F] [([E, T, E, E, F, E, E, T, E, E, F, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, F, E, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F], [T, E, E, E, F, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, T, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2996 (And.intro z_4076 (And.intro z_4081 trivial)))

theorem z_4083 : le (tf [T, E, E, E, E, F, E, T, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, E, F, E, T, E, E, E, E, F] [([E, T, E, E, E, F, E, T, E, E, F, E, T, E, E, E, E, F], [E, T, E, E, F, E, E, T, E, E, F, E, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, E, F, E, T, E, E, E, E, F], [T, E, E, E, E, F, E, E, T, F, E, E, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, F, E, E, T, E, E, E, F], [T, E, E, E, F, E, E, T, E, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2997 (And.intro z_4077 (And.intro z_4082 trivial)))

theorem z_4084 : le (tf [T, E, E, E, E, E, F, T, E, E, F, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, T, E, E, F, T, E, E, E, E, E, F] [([E, T, E, E, E, E, F, T, E, E, F, T, E, E, E, E, E, F], [E, T, E, E, E, F, E, T, E, E, F, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, E, F], [T, E, E, E, E, E, F, E, T, F, E, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, F, E, T, E, E, E, E, F], [T, E, E, E, E, F, E, T, E, E, F, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3484 (And.intro z_4078 (And.intro z_4083 trivial)))

theorem z_4085 : le (tf [T, E, E, E, E, E, F, T, E, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, T, E, E, T, E, F, E, E, E, E, F] [([E, T, E, E, E, E, F, T, E, E, T, E, F, E, E, E, E, F], [E, T, E, E, E, F, E, T, E, E, T, E, F, E, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, E, T, E, F, E, E, E, E, F], [T, E, E, E, E, E, F, E, T, E, T, F, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, E, T, F, E, E, E, E, F], [T, E, E, E, E, E, F, T, E, E, F, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3485 (And.intro z_4046 (And.intro z_4084 trivial)))

theorem z_4086 : le (tf [T, E, E, E, E, E, F, T, E, T, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, T, E, T, E, E, E, F, E, E, E, F] [([E, T, E, E, E, E, F, T, E, T, E, E, E, F, E, E, E, F], [E, T, E, E, E, F, E, T, E, T, E, E, E, F, E, E, E, F]), ([T, E, E, E, E, E, F, E, T, T, E, E, E, F, E, E, E, F], [T, E, E, E, E, E, F, E, T, T, E, E, F, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, T, E, E, F, E, E, E, F], [T, E, E, E, E, E, F, T, E, E, T, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3486 (And.intro z_4047 (And.intro z_4085 trivial)))

theorem z_4087 : le (tf [T, E, E, E, E, E, F, T, T, E, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, E, F, T, T, E, E, E, E, E, F, E, E, F] [([E, T, E, E, E, E, F, T, T, E, E, E, E, E, F, E, E, F], [E, T, E, E, E, F, E, T, T, E, E, E, E, E, F, E, E, F]), ([T, E, E, E, E, E, F, T, E, T, E, E, E, E, F, E, E, F], [T, E, E, E, E, E, F, T, E, T, E, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3487 (And.intro z_4086 trivial))

theorem z_4088 : le (tf [T, F, E, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F] [([E, F, T, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2634 (And.intro z_4079 trivial))

theorem z_4089 : le (tf [T, E, F, E, E, E, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, E, F, E, E, E, T, E, F] [([E, T, F, E, E, E, T, E, E, E, E, F, E, E, E, T, E, F], [E, T, F, E, E, E, T, E, E, E, F, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, F, E, E, E, T, E, F], [T, E, F, E, E, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2999 (And.intro z_4080 (And.intro z_4088 trivial)))

theorem z_4090 : le (tf [T, E, E, F, E, E, T, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, F, E, E, T, E, E, F] [([E, T, E, F, E, E, T, E, E, E, E, F, E, E, T, E, E, F], [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, F, E, E, T, E, E, F], [T, E, E, F, E, E, E, T, E, E, F, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3000 (And.intro z_4081 (And.intro z_4089 trivial)))

theorem z_4091 : le (tf [T, E, E, E, F, E, T, E, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, F, E, T, E, E, E, F] [([E, T, E, E, F, E, T, E, E, E, E, F, E, T, E, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, F, E, T, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, F, E, T, E, E, E, F], [T, E, E, E, F, E, E, T, E, E, F, E, E, T, E, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3001 (And.intro z_4082 (And.intro z_4090 trivial)))

theorem z_4092 : le (tf [T, F, E, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F] [([E, F, T, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2663 (And.intro z_4088 trivial))

theorem z_4093 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, F, E, E, T, E, F] [([E, T, F, E, E, T, E, E, E, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, F, E, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3910 (And.intro z_4089 (And.intro z_4092 trivial)))

theorem z_4094 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, F, E, T, E, E, F] [([E, T, E, F, E, T, E, E, E, E, E, E, F, E, T, E, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F], [T, E, F, E, E, T, E, E, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3911 (And.intro z_4090 (And.intro z_4093 trivial)))

theorem z_4095 : le (tf [T, E, E, E, F, T, E, E, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, E, E, E, E, E, E, F, T, E, E, E, F] [([E, T, E, E, F, T, E, E, E, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F], [T, E, E, E, F, E, T, E, E, E, E, F, E, T, E, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3912 (And.intro z_4091 (And.intro z_4094 trivial)))

theorem z_4096 : le (tf [T, E, E, E, E, T, F, E, E, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, E, T, F, E, E, E, E, F] [([E, T, E, E, E, T, F, E, E, E, E, T, F, E, E, E, E, F], [E, T, E, E, E, T, F, E, E, E, F, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, E, T, F, E, E, E, E, F], [T, E, E, E, E, E, F, T, E, E, F, T, E, E, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, E, F, T, E, E, E, F], [T, E, E, E, F, T, E, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3821 (And.intro z_4084 (And.intro z_4095 trivial)))

theorem z_4097 : le (tf [T, E, E, E, E, T, F, E, E, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, T, E, E, F, E, E, E, F] [([E, T, E, E, E, T, F, E, E, E, T, E, E, F, E, E, E, F], [E, T, E, E, E, T, F, E, E, E, T, E, F, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, T, E, E, F, E, E, E, F], [T, E, E, E, E, E, F, T, E, E, T, E, F, E, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F], [T, E, E, E, E, T, F, E, E, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3822 (And.intro z_4085 (And.intro z_4096 trivial)))

theorem z_4098 : le (tf [T, E, E, E, E, T, F, E, E, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, T, E, E, E, E, F, E, E, F] [([E, T, E, E, E, T, F, E, E, T, E, E, E, E, F, E, E, F], [E, T, E, E, E, T, F, E, E, T, E, E, E, F, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, T, E, E, E, E, F, E, E, F], [T, E, E, E, E, E, F, T, E, T, E, E, E, F, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F], [T, E, E, E, E, T, F, E, E, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3823 (And.intro z_4086 (And.intro z_4097 trivial)))

theorem z_4099 : le (tf [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, E, F] [([E, T, E, E, E, T, F, E, T, E, E, E, E, E, E, F, E, F], [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, E, F]), ([T, E, E, E, E, E, F, T, T, E, E, E, E, E, E, F, E, F], [T, E, E, E, E, E, F, T, T, E, E, E, E, E, F, E, E, F]), ([T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F], [T, E, E, E, E, T, F, E, E, T, E, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3824 (And.intro z_4087 (And.intro z_4098 trivial)))

theorem z_4100 : le (tf [T, E, E, E, E, T, F, T, E, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, T, E, E, E, E, E, E, E, E, F, F] [([E, T, E, E, E, T, F, T, E, E, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, F, T, E, E, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3825 (And.intro z_4099 trivial))

theorem z_4101 : le (tf [T, E, E, E, E, T, T, E, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, T, E, F, E, E, E, E, E, E, E, F, F] [([E, T, E, E, E, T, T, E, F, E, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, T, F, E, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, T, E, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3027 (And.intro z_4100 trivial))

theorem z_4102 : le (tf [T, E, E, F, E, E, E, E, E, E, T, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, E, T, T, E, F, E, E, E, F] [([E, T, E, F, E, E, E, E, E, E, T, T, E, F, E, E, E, F], [E, T, F, E, E, E, E, E, E, E, T, T, E, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, T, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2869 (And.intro z_4026 trivial))

theorem z_4103 : le (tf [F, E, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E] [([F, E, E, E, T, E, E, E, E, E, E, F, E, T, T, E, F, E], [F, E, E, E, T, E, E, E, E, E, F, E, E, T, T, E, F, E]), ([F, E, E, T, E, E, E, E, E, E, E, F, E, T, E, T, F, E], [F, E, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2231 (And.intro z_2813 trivial))

theorem z_4104 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T] [([F, E, E, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2808 trivial)

theorem z_4105 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T] [([F, E, E, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, E, T, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2809 (And.intro z_4104 trivial))

theorem z_4106 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E] [([F, E, E, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2810 (And.intro z_4105 trivial))

theorem z_4107 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T] [([F, E, E, T, E, E, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T]), ([F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2811 (And.intro z_4105 trivial))

theorem z_4108 : le (tf [F, E, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E] [([F, E, E, T, E, E, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E]), ([F, E, T, E, E, E, E, E, E, E, E, F, E, E, F, T, T, E], [F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, E, E, E, E, E, F, E, T, F, E, E, T], [F, E, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2812 (And.intro z_4106 (And.intro z_4107 trivial)))

theorem z_4109 : le (tf [F, E, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E] [([F, E, E, T, E, E, E, E, E, E, E, E, F, T, F, T, E, E], [F, E, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E]), ([F, E, T, E, E, E, E, E, E, E, E, E, F, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2813 (And.intro z_4108 trivial))

theorem z_4110 : le (tf [F, E, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E] [([F, E, E, T, E, E, E, E, E, E, E, E, F, T, T, E, F, E], [F, E, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, E, E, F, T, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4103 (And.intro z_4109 trivial))

theorem z_4111 : le (tf [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F] [([F, E, E, T, E, E, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2167 (And.intro z_2308 (And.intro z_4027 trivial)))

theorem z_4112 : le (tf [F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F] [([F, E, E, T, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, F, T, E, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, E, E, F, T, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2807 (And.intro z_4110 (And.intro z_4111 trivial)))

theorem z_4113 : le (tf [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F] [([F, E, E, E, T, E, E, E, E, F, E, E, T, E, E, E, T, F], [F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, E, T, F]), ([F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2246 (And.intro z_2282 trivial))

theorem z_4114 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, E, F, E, T, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, F, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4113 (And.intro z_2288 trivial))

theorem z_4115 : le (tf [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, E, E, F, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2818 (And.intro z_4114 trivial))

theorem z_4116 : le (tf [F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F] [([F, E, E, T, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2819 (And.intro z_4111 (And.intro z_4115 trivial)))

theorem z_4117 : le (tf [F, E, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F] [([F, E, E, T, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2820 (And.intro z_4112 (And.intro z_4116 trivial)))

theorem z_4118 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T] [([E, F, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4104 trivial)

theorem z_4119 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T] [([E, F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, E, T, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4105 (And.intro z_4118 trivial))

theorem z_4120 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E] [([E, F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4106 (And.intro z_4119 trivial))

theorem z_4121 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T] [([E, F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [T, F, E, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4107 (And.intro z_4119 trivial))

theorem z_4122 : le (tf [T, F, E, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E] [([E, F, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, E, E, E, E, F, E, E, F, T, T, E], [T, F, E, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, E, E, E, E, F, E, T, F, E, E, T], [T, F, E, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4108 (And.intro z_4120 (And.intro z_4121 trivial)))

theorem z_4123 : le (tf [T, F, E, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E] [([E, F, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E], [F, E, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, E, E, E, E, F, T, F, E, T, E], [T, F, E, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4109 (And.intro z_4122 trivial))

theorem z_4124 : le (tf [T, F, E, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E] [([E, F, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, E, E, F, T, E, T, F, E], [T, F, E, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4110 (And.intro z_4123 trivial))

theorem z_4125 : le (tf [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4111 (And.intro z_3998 (And.intro z_4034 trivial)))

theorem z_4126 : le (tf [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, E, F, T, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4112 (And.intro z_4124 (And.intro z_4125 trivial)))

theorem z_4127 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F] [([F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, E, T, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2282 (And.intro z_2286 trivial))

theorem z_4128 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T] [([E, F, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2285 (And.intro z_4118 trivial))

theorem z_4129 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2286 (And.intro z_4128 trivial))

theorem z_4130 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F] [([E, F, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, E, T, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4127 (And.intro z_4129 trivial))

theorem z_4131 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4114 (And.intro z_4130 trivial))

theorem z_4132 : le (tf [T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, E, E, F, T, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4115 (And.intro z_4131 trivial))

theorem z_4133 : le (tf [T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4116 (And.intro z_4125 (And.intro z_4132 trivial)))

theorem z_4134 : le (tf [T, F, E, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4117 (And.intro z_4126 (And.intro z_4133 trivial)))

theorem z_4135 : le (tf [F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2821 (And.intro z_4115 trivial))

theorem z_4136 : le (tf [F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F] [([F, E, E, T, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2822 (And.intro z_4116 (And.intro z_4135 trivial)))

theorem z_4137 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4135 (And.intro z_4132 trivial))

theorem z_4138 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F] [([E, F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4136 (And.intro z_4133 (And.intro z_4137 trivial)))

theorem z_4139 : le (tf [T, E, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F] [([E, T, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [F, T, E, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2902 (And.intro z_4134 (And.intro z_4138 trivial)))

theorem z_4140 : le (tf [T, E, E, F, E, E, E, E, E, T, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, E, E, T, F, E, E, E, F] [([E, T, E, F, E, E, E, E, E, T, E, E, T, F, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, E, E, T, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, T, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, E, E, E, T, F, T, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2903 (And.intro z_4026 (And.intro z_4139 trivial)))

theorem z_4141 : le (tf [T, E, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F] [([E, T, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F], [E, T, F, E, E, E, E, E, E, T, E, T, E, E, F, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, T, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, E, E, E, T, T, E, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, E, E, T, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2904 (And.intro z_4102 (And.intro z_4140 trivial)))

theorem z_4142 : le (tf [T, E, E, F, E, E, E, E, E, T, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, T, E, E, E, E, F, E, F] [([E, T, E, F, E, E, E, E, E, T, T, E, E, E, E, F, E, F], [E, T, F, E, E, E, E, E, E, T, T, E, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2905 (And.intro z_4141 trivial))

theorem z_4143 : le (tf [T, F, E, E, E, E, E, E, E, E, E, F, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, F, E, T, T, F, E, E] [([E, F, T, E, E, E, E, E, E, E, E, F, E, T, T, F, E, E], [F, E, T, E, E, E, E, E, E, E, E, F, E, T, T, F, E, E]), ([T, F, E, E, E, E, E, E, E, E, E, F, E, T, E, F, T, E], [T, F, E, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2289 (And.intro z_4122 trivial))

theorem z_4144 : le (tf [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E] [([E, F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, F, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, E, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2298 (And.intro z_4060 (And.intro z_4061 trivial)))

theorem z_4145 : le (tf [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, F, E, E] [([E, F, T, E, E, E, E, E, E, E, E, T, F, E, T, F, E, E], [F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, F, E, E]), ([T, F, E, E, E, E, E, E, E, E, E, E, F, T, T, F, E, E], [T, F, E, E, E, E, E, E, E, E, E, F, E, T, T, F, E, E]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, E, E, F, T, E], [T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2299 (And.intro z_4143 (And.intro z_4144 trivial)))

theorem z_4146 : le (tf [T, F, E, E, E, E, E, E, E, E, E, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, E, T, F, T, E, E, F, E] [([E, F, T, E, E, E, E, E, E, E, E, T, F, T, E, E, F, E], [F, E, T, E, E, E, E, E, E, E, E, T, F, T, E, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, E, F, E], [T, F, E, E, E, E, E, E, E, E, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2300 (And.intro z_4145 trivial))

theorem z_4147 : le (tf [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, E, F] [([E, F, T, E, E, E, E, E, E, E, T, E, F, T, E, E, E, F], [E, F, T, E, E, E, E, E, E, E, T, E, F, T, E, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, T, E, E, E, F], [T, F, E, E, E, E, E, E, E, E, E, T, F, T, E, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2312 (And.intro z_4146 (And.intro z_4024 trivial)))

theorem z_4148 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, E, T, F, E, E, F] [([E, F, T, E, E, E, E, E, E, T, E, E, E, T, F, E, E, F], [E, F, T, E, E, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, E, T, F, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2317 (And.intro z_4147 (And.intro z_4138 trivial)))

theorem z_4149 : le (tf [F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F] [([F, E, E, T, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 (And.intro z_4135 trivial))

theorem z_4150 : le (tf [F, E, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F] [([F, E, E, T, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2945 (And.intro z_4136 (And.intro z_4149 trivial)))

theorem z_4151 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F] [([E, F, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4149 (And.intro z_4137 trivial))

theorem z_4152 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F] [([E, F, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4150 (And.intro z_4138 (And.intro z_4151 trivial)))

theorem z_4153 : le (tf [T, E, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F] [([E, T, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, E, T, F, E, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, E, T, F, E, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2938 (And.intro z_4148 (And.intro z_4152 trivial)))

theorem z_4154 : le (tf [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F] [([E, T, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, E, T, E, F, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, E, E, T, E, E, T, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2939 (And.intro z_4140 (And.intro z_4153 trivial)))

theorem z_4155 : le (tf [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F] [([E, T, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F], [E, T, F, E, E, E, E, E, T, E, E, T, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2940 (And.intro z_4141 (And.intro z_4154 trivial)))

theorem z_4156 : le (tf [T, E, E, F, E, E, E, E, T, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, T, E, E, E, E, E, F, F] [([E, T, E, F, E, E, E, E, T, E, T, E, E, E, E, E, F, F], [E, T, F, E, E, E, E, E, T, E, T, E, E, E, E, E, F, F]), ([T, E, E, F, E, E, E, E, E, T, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, E, E, T, T, E, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2941 (And.intro z_4142 (And.intro z_4155 trivial)))

theorem z_4157 : le (tf [T, E, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F] [([E, T, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F], [E, T, E, F, E, E, E, E, T, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, E, T, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2942 (And.intro z_4156 trivial))

theorem z_4158 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, E, F] [([E, F, T, E, E, E, E, E, E, T, E, E, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2316 (And.intro z_4024 (And.intro z_4036 trivial)))

theorem z_4159 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F] [([E, F, T, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2524 (And.intro z_4036 (And.intro z_4041 trivial)))

theorem z_4160 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F] [([E, F, T, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2525 (And.intro z_4158 (And.intro z_4159 trivial)))

theorem z_4161 : le (tf [F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F] [([F, E, E, T, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2980 (And.intro z_4149 trivial))

theorem z_4162 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F] [([E, F, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4161 (And.intro z_4151 trivial))

theorem z_4163 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F] [([E, F, T, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F], [E, F, T, E, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, E, T, F, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2528 (And.intro z_4160 (And.intro z_4162 trivial)))

theorem z_4164 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F] [([E, T, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, E, T, F, E, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, T, E, F, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 (And.intro z_4153 (And.intro z_4163 trivial)))

theorem z_4165 : le (tf [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F] [([E, T, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2956 (And.intro z_4154 (And.intro z_4164 trivial)))

theorem z_4166 : le (tf [T, E, E, F, E, E, E, T, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, T, E, E, E, E, F, F] [([E, T, E, F, E, E, E, T, E, E, E, T, E, E, E, E, F, F], [E, T, F, E, E, E, E, T, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2957 (And.intro z_4155 (And.intro z_4165 trivial)))

theorem z_4167 : le (tf [T, E, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F] [([E, T, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F], [E, T, E, F, E, E, E, T, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, E, T, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2958 (And.intro z_4156 (And.intro z_4166 trivial)))

theorem z_4168 : le (tf [T, E, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, F, E, E, T, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, F, E, E, T, T, E, E, E, E, E, E, F, F], [T, E, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2959 (And.intro z_4157 (And.intro z_4167 trivial)))

theorem z_4169 : le (tf [T, E, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F] [([E, T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, E, T, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2961 (And.intro z_4142 (And.intro z_4155 trivial)))

theorem z_4170 : le (tf [T, E, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F] [([E, T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, T, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2963 (And.intro z_4155 (And.intro z_4165 trivial)))

theorem z_4171 : le (tf [T, E, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F] [([E, T, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F], [E, T, E, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F], [T, E, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, E, F, E, T, E, E, E, T, E, E, E, F, E, F], [T, E, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2964 (And.intro z_4169 (And.intro z_4170 trivial)))

theorem z_4172 : le (tf [T, E, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F] [([E, T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, E, E, T, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2968 (And.intro z_4141 (And.intro z_4154 trivial)))

theorem z_4173 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F] [([E, T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, T, E, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2954 (And.intro z_4152 (And.intro z_4162 trivial)))

theorem z_4174 : le (tf [T, E, E, F, E, E, E, T, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, E, E, T, F, E, E, F] [([E, T, E, F, E, E, E, T, E, E, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 (And.intro z_4153 (And.intro z_4173 trivial)))

theorem z_4175 : le (tf [T, E, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F] [([E, T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2970 (And.intro z_4154 (And.intro z_4174 trivial)))

theorem z_4176 : le (tf [T, E, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F] [([E, T, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F], [E, T, E, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, E, F, E, E, T, E, E, T, E, E, F, E, E, F], [T, E, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, E, E, T, E, F, E, E, F], [T, E, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2971 (And.intro z_4172 (And.intro z_4175 trivial)))

theorem z_4177 : le (tf [T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F] [([E, T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, T, E, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2952 (And.intro z_4138 (And.intro z_4151 trivial)))

theorem z_4178 : le (tf [T, E, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F] [([E, T, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2977 (And.intro z_4139 (And.intro z_4177 trivial)))

theorem z_4179 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F] [([E, T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, T, E, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2953 (And.intro z_4151 trivial))

theorem z_4180 : le (tf [T, E, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F] [([E, T, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2982 (And.intro z_4177 (And.intro z_4179 trivial)))

theorem z_4181 : le (tf [T, E, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F] [([E, T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, E, E, F, T, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, E, F, E, T, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2983 (And.intro z_4178 (And.intro z_4180 trivial)))

theorem z_4182 : le (tf [T, E, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F] [([E, T, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F], [E, T, E, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, E, E, E, T, F, E, E, E, F], [T, E, E, E, E, F, E, E, T, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, E, E, E, F, T, E, E, F], [T, E, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2984 (And.intro z_4045 (And.intro z_4181 trivial)))

theorem z_4183 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F] [([E, F, T, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2526 (And.intro z_4041 trivial))

theorem z_4184 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F] [([E, F, T, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2527 (And.intro z_4159 (And.intro z_4183 trivial)))

theorem z_4185 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, E, F] [([E, T, F, E, E, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, F, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3010 (And.intro z_4160 (And.intro z_4184 trivial)))

theorem z_4186 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3871 (And.intro z_4183 trivial))

theorem z_4187 : le (tf [T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, E, E, T, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3014 (And.intro z_4184 (And.intro z_4186 trivial)))

theorem z_4188 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, E, F, T, E, E, F] [([E, T, E, F, E, E, T, E, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3015 (And.intro z_4185 (And.intro z_4187 trivial)))

theorem z_4189 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F] [([E, T, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3019 (And.intro z_4186 trivial))

theorem z_4190 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F] [([E, T, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3020 (And.intro z_4187 (And.intro z_4189 trivial)))

theorem z_4191 : le (tf [T, E, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F] [([E, T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, E, F, E, T, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3021 (And.intro z_4188 (And.intro z_4190 trivial)))

theorem z_4192 : le (tf [T, E, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F] [([E, T, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F], [E, T, E, E, F, T, E, E, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, E, E, T, F, E, E, E, F], [T, E, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3022 (And.intro z_4182 (And.intro z_4191 trivial)))

theorem z_4193 : le (tf [T, E, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F] [([E, T, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F], [E, T, E, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, E, T, E, E, F, E, E, F], [T, E, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, E, T, E, F, E, E, F], [T, E, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3023 (And.intro z_4176 (And.intro z_4192 trivial)))

theorem z_4194 : le (tf [T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F] [([E, T, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F], [E, T, E, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, F], [T, E, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, T, E, E, E, F, E, F], [T, E, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 (And.intro z_4171 (And.intro z_4193 trivial)))

theorem z_4195 : le (tf [T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, E, F, T, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3025 (And.intro z_4168 (And.intro z_4194 trivial)))

theorem z_4196 : le (tf [F, E, T, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F] [([F, E, E, T, E, E, E, T, E, E, E, E, E, E, T, F, E, F], [F, E, E, T, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, E, E, T, F, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2947 (And.intro z_2525 (And.intro z_4161 trivial)))

theorem z_4197 : le (tf [F, E, T, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F] [([F, E, E, T, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, E, T, E, F, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F]), ([F, E, T, E, E, E, T, E, E, E, E, E, E, E, E, T, F, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3896 (And.intro z_4196 (And.intro z_3872 trivial)))

theorem z_4198 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3872 (And.intro z_4184 (And.intro z_4186 trivial)))

theorem z_4199 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, E, T, E, F, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, E, T, F, E, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, E, E, T, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4197 (And.intro z_4163 (And.intro z_4198 trivial)))

theorem z_4200 : le (tf [T, E, F, E, E, E, T, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, E, E, E, T, E, E, F, F] [([E, T, F, E, E, E, T, E, E, E, E, E, E, T, E, E, F, F], [E, T, F, E, E, E, T, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, E, F, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3900 (And.intro z_4164 (And.intro z_4199 trivial)))

theorem z_4201 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, F, E, E, T, E, E, E, E, E, T, E, E, E, F, F], [E, T, F, E, E, E, T, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F], [T, E, F, E, E, E, T, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3901 (And.intro z_4165 (And.intro z_4200 trivial)))

theorem z_4202 : le (tf [T, E, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, E, E, T, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3902 (And.intro z_4166 (And.intro z_4201 trivial)))

theorem z_4203 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, E, T, E, F, E, F] [([E, T, E, F, E, E, T, E, E, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3900 (And.intro z_4164 (And.intro z_4188 trivial)))

theorem z_4204 : le (tf [T, E, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F] [([E, T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3904 (And.intro z_4165 (And.intro z_4203 trivial)))

theorem z_4205 : le (tf [E, F, E, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([E, F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [E, F, E, T, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3868 (And.intro z_2981 (And.intro z_3895 trivial)))

theorem z_4206 : le (tf [E, T, F, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, E, F, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F], [E, F, E, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, T, E, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([E, T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, T, E, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4205 (And.intro z_2954 (And.intro z_3928 trivial)))

theorem z_4207 : le (tf [T, E, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F] [([E, T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, T, E, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3928 (And.intro z_4162 trivial))

theorem z_4208 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [T, E, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4206 (And.intro z_4173 (And.intro z_4207 trivial)))

theorem z_4209 : le (tf [T, E, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F] [([E, T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, E, E, F, T, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3828 (And.intro z_4174 (And.intro z_4208 trivial)))

theorem z_4210 : le (tf [T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F] [([E, T, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, E, F, E, T, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3916 (And.intro z_4189 trivial))

theorem z_4211 : le (tf [T, E, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, E, F, T, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3917 (And.intro z_4190 (And.intro z_4210 trivial)))

theorem z_4212 : le (tf [T, E, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F] [([E, T, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, F, T, E, E, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, E, E, T, F, E, E, F], [T, E, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3918 (And.intro z_4209 (And.intro z_4211 trivial)))

theorem z_4213 : le (tf [T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F] [([E, T, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, E, T, E, E, F, E, F], [T, E, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3919 (And.intro z_4204 (And.intro z_4212 trivial)))

theorem z_4214 : le (tf [T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3920 (And.intro z_4202 (And.intro z_4213 trivial)))

theorem z_4215 : le (tf [T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F] [([E, T, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3921 (And.intro z_4194 (And.intro z_4214 trivial)))

theorem z_4216 : le (tf [T, E, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3922 (And.intro z_4195 (And.intro z_4215 trivial)))

theorem z_4217 : le (tf [T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, E, T, F, E, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, F, T, E, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, T, E, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, E, F, T, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3857 (And.intro z_4100 (And.intro z_4216 trivial)))

theorem z_4218 : le (tf [T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, T, E, E, F, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, T, E, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, T, E, E, F, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, T, E, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3858 (And.intro z_4101 (And.intro z_4217 trivial)))

theorem z_4219 : le (tf [T, E, E, E, T, T, E, E, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, T, E, E, E, E, F, E, E, E, E, E, F, F] [([E, T, E, E, T, T, E, E, E, E, F, E, E, E, E, E, F, F], [E, T, E, E, T, T, E, E, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F], [T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3859 (And.intro z_4218 trivial))

theorem z_4220 : le (tf [T, E, E, E, E, F, T, E, E, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, T, E, E, E, E, F, T, E, E, E, E, F] [([E, T, E, E, E, F, T, E, E, E, E, F, T, E, E, E, E, F], [E, T, E, E, F, E, T, E, E, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, E, F, T, E, E, E, E, F], [T, E, E, E, E, F, E, T, E, E, F, E, T, E, E, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, F, E, T, E, E, E, F], [T, E, E, E, F, E, T, E, E, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3002 (And.intro z_4083 (And.intro z_4091 trivial)))

theorem z_4221 : le (tf [F, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F] [([F, E, E, T, T, E, E, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, T, E, E, E, E, E, E, E, F, E, E, E, T, F]), ([F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3934 (And.intro z_2663 trivial))

theorem z_4222 : le (tf [T, F, E, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F] [([E, F, T, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F]), ([T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, T, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4221 (And.intro z_4092 trivial))

theorem z_4223 : le (tf [T, E, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, T, E, E, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3940 (And.intro z_4093 (And.intro z_4222 trivial)))

theorem z_4224 : le (tf [T, E, E, F, T, E, E, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, E, E, E, E, E, F, T, E, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, F, E, T, E, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3941 (And.intro z_4094 (And.intro z_4223 trivial)))

theorem z_4225 : le (tf [T, E, E, E, T, F, E, E, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, E, E, T, F, E, E, E, F] [([E, T, E, E, T, F, E, E, E, E, E, E, T, F, E, E, E, F], [E, T, E, E, T, F, E, E, E, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, E, T, F, E, E, E, F], [T, E, E, E, E, F, T, E, E, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3852 (And.intro z_4220 (And.intro z_4224 trivial)))

theorem z_4226 : le (tf [T, E, E, E, T, E, F, E, E, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, E, E, E, T, E, F, E, E, E, F] [([E, T, E, E, T, E, F, E, E, E, E, T, E, F, E, E, E, F], [E, T, E, E, T, F, E, E, E, E, E, T, E, F, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F], [T, E, E, E, E, T, F, E, E, E, E, T, F, E, E, E, E, F]), ([T, E, E, E, T, E, F, E, E, E, E, E, T, F, E, E, E, F], [T, E, E, E, T, F, E, E, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3853 (And.intro z_4096 (And.intro z_4225 trivial)))

theorem z_4227 : le (tf [T, E, E, E, T, E, F, E, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, E, E, T, E, E, E, F, E, E, F] [([E, T, E, E, T, E, F, E, E, E, T, E, E, E, F, E, E, F], [E, T, E, E, T, F, E, E, E, E, T, E, E, E, F, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F], [T, E, E, E, E, T, F, E, E, E, T, E, E, F, E, E, E, F]), ([T, E, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, F], [T, E, E, E, T, E, F, E, E, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3854 (And.intro z_4097 (And.intro z_4226 trivial)))

theorem z_4228 : le (tf [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, E, F] [([E, T, E, E, T, E, F, E, E, T, E, E, E, E, E, F, E, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F], [T, E, E, E, E, T, F, E, E, T, E, E, E, E, F, E, E, F]), ([T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, F, E, F], [T, E, E, E, T, E, F, E, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3855 (And.intro z_4098 (And.intro z_4227 trivial)))

theorem z_4229 : le (tf [T, E, E, E, T, E, F, E, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, T, E, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, F, E, T, E, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, E, F]), ([T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3856 (And.intro z_4099 (And.intro z_4228 trivial)))

theorem z_4230 : le (tf [E, T, F, T, E, E, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, E, E, E, F, E, E, E, T, F] [([E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3939 trivial)

theorem z_4231 : le (tf [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, E, F]), ([E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, T, E, E, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3940 (And.intro z_4230 trivial))

theorem z_4232 : le (tf [F, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F] [([F, E, T, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4221 trivial)

theorem z_4233 : le (tf [T, F, E, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F] [([E, F, T, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F], [F, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F]), ([T, F, E, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4232 (And.intro z_4222 trivial))

theorem z_4234 : le (tf [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, E, F] [([E, T, F, T, E, E, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, F, E, T, E, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4231 (And.intro z_4223 (And.intro z_4233 trivial)))

theorem z_4235 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, E, F] [([E, T, E, T, F, E, E, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, T, F, E, E, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F], [T, E, E, E, F, T, E, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3962 (And.intro z_4095 (And.intro z_4234 trivial)))

theorem z_4236 : le (tf [T, E, E, T, E, F, E, E, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, E, E, E, E, E, E, T, E, F, E, E, F] [([E, T, E, T, E, F, E, E, E, E, E, E, T, E, F, E, E, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F], [T, E, E, E, T, F, E, E, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3963 (And.intro z_4225 (And.intro z_4235 trivial)))

theorem z_4237 : le (tf [T, E, E, T, E, E, F, E, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, E, E, E, T, E, E, F, E, E, F] [([E, T, E, T, E, E, F, E, E, E, E, T, E, E, F, E, E, F], [E, T, E, T, E, F, E, E, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, F], [T, E, E, E, T, E, F, E, E, E, E, T, E, F, E, E, E, F]), ([T, E, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, F], [T, E, E, T, E, F, E, E, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3964 (And.intro z_4226 (And.intro z_4236 trivial)))

theorem z_4238 : le (tf [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, E, F] [([E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, F, E, F], [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, F, E, F], [T, E, E, E, T, E, F, E, E, E, T, E, E, E, F, E, E, F]), ([T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, F], [T, E, E, T, E, E, F, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3965 (And.intro z_4227 (And.intro z_4237 trivial)))

theorem z_4239 : le (tf [T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, E, T, E, E, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, E, F]), ([T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3966 (And.intro z_4228 (And.intro z_4238 trivial)))

theorem z_4240 : le (tf [T, E, E, T, E, E, E, F, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, E, F, T, E, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, F, T, E, E, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, E, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, T, E, E, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3967 (And.intro z_4229 (And.intro z_4239 trivial)))

theorem z_4241 : le (tf [T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, T, E, F, E, E, E, E, E, E, F, F], [E, T, E, T, E, E, E, T, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, F, T, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3949 (And.intro z_4217 (And.intro z_4240 trivial)))

theorem z_4242 : le (tf [T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, E, F, F] [([E, T, E, T, E, E, T, E, E, E, F, E, E, E, E, E, F, F], [E, T, E, T, E, E, T, E, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F], [T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3950 (And.intro z_4218 (And.intro z_4241 trivial)))

theorem z_4243 : le (tf [T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, E, F, F] [([E, T, E, T, E, T, E, E, E, E, E, F, E, E, E, E, F, F], [E, T, E, T, E, T, E, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, E, T, T, E, E, E, E, E, F, E, E, E, E, F, F], [T, E, E, E, T, T, E, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F], [T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3951 (And.intro z_4219 (And.intro z_4242 trivial)))

theorem z_4244 : le (tf [T, E, E, T, T, E, E, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, E, E, E, E, E, E, E, F, E, E, E, F, F] [([E, T, E, T, T, E, E, E, E, E, E, E, F, E, E, E, F, F], [E, T, E, T, T, E, E, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, E, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F], [T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3952 (And.intro z_4243 trivial))

theorem z_4245 : le (tf [E, F, E, T, T, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, E, E, E, E, T, E, F, F] [([E, F, E, T, E, T, E, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, E, T, E, F, F]), ([E, F, E, T, T, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, F, E, T, T, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3924 (And.intro z_3914 trivial))

theorem z_4246 : le (tf [E, T, F, E, T, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, E, E, E, E, T, E, F, F] [([E, E, F, T, T, E, E, E, E, E, E, E, E, E, T, E, F, F], [E, F, E, T, T, E, E, E, E, E, E, E, E, E, T, E, F, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, E, T, F, E, F]), ([E, T, F, E, T, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4245 (And.intro z_3930 (And.intro z_3917 trivial)))

theorem z_4247 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3916 trivial)

theorem z_4248 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, E, E, F, T, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, E, F, T, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, E, E, F, E, T, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3917 (And.intro z_4247 trivial))

theorem z_4249 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, E, T, E, F, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4246 (And.intro z_4248 trivial))

theorem z_4250 : le (tf [E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F]), ([E, T, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3944 (And.intro z_4249 trivial))

theorem z_4251 : le (tf [E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F]), ([E, T, T, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3945 (And.intro z_4250 trivial))

theorem z_4252 : le (tf [E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([E, T, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3946 (And.intro z_4251 trivial))

theorem z_4253 : le (tf [E, T, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3947 (And.intro z_4252 trivial))

theorem z_4254 : le (tf [T, F, E, E, E, T, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, E, E, E, E, E, E, E, T, F, F] [([E, F, T, E, E, T, E, E, E, E, E, E, E, E, E, T, F, F], [E, F, T, E, E, T, E, E, E, E, E, E, E, E, F, T, E, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, E, E, T, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3874 (And.intro z_4198 trivial))

theorem z_4255 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, E, E, T, E, F, F] [([E, T, F, E, E, T, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, E, T, E, F, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, E, E, T, F, F], [T, F, E, E, E, T, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3930 (And.intro z_4199 (And.intro z_4254 trivial)))

theorem z_4256 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, F, E, T, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F], [T, E, F, E, E, E, T, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3931 (And.intro z_4200 (And.intro z_4255 trivial)))

theorem z_4257 : le (tf [T, E, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F] [([E, T, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F], [E, T, F, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3942 (And.intro z_4210 trivial))

theorem z_4258 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F] [([E, T, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, F, T, E, E, E, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, E, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3943 (And.intro z_4191 (And.intro z_4257 trivial)))

theorem z_4259 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3944 (And.intro z_4256 (And.intro z_4258 trivial)))

theorem z_4260 : le (tf [T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3945 (And.intro z_4213 (And.intro z_4259 trivial)))

theorem z_4261 : le (tf [T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3946 (And.intro z_4214 (And.intro z_4260 trivial)))

theorem z_4262 : le (tf [T, E, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3947 (And.intro z_4215 (And.intro z_4261 trivial)))

theorem z_4263 : le (tf [T, E, T, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F] [([E, T, T, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, E, F, T, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4248 (And.intro z_4211 trivial))

theorem z_4264 : le (tf [T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F] [([E, T, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, T, E, F, E, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4249 (And.intro z_4258 (And.intro z_4263 trivial)))

theorem z_4265 : le (tf [T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, T, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, T, E, E, F, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4250 (And.intro z_4259 (And.intro z_4264 trivial)))

theorem z_4266 : le (tf [T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F] [([E, T, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, F], [T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4251 (And.intro z_4260 (And.intro z_4265 trivial)))

theorem z_4267 : le (tf [T, E, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F] [([E, T, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4252 (And.intro z_4261 (And.intro z_4266 trivial)))

theorem z_4268 : le (tf [T, E, T, E, E, E, E, E, F, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, E, F, E, T, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, E, F, E, T, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, E, F, E, T, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, E, F, E, E, T, E, E, E, E, F, F], [T, E, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4253 (And.intro z_4262 (And.intro z_4267 trivial)))

theorem z_4269 : le (tf [T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, E, T, F, E, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, F, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, F, T, E, E, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, E, F, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3976 (And.intro z_4240 (And.intro z_4268 trivial)))

theorem z_4270 : le (tf [T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, T, E, E, F, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, T, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, E, T, E, F, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3977 (And.intro z_4241 (And.intro z_4269 trivial)))

theorem z_4271 : le (tf [T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, E, F, F] [([E, T, T, E, E, E, T, E, E, E, E, F, E, E, E, E, F, F], [E, T, T, E, E, E, T, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F], [T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, T, E, E, E, F, E, E, E, E, F, F], [T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3978 (And.intro z_4242 (And.intro z_4270 trivial)))

theorem z_4272 : le (tf [T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, F, F] [([E, T, T, E, E, T, E, E, E, E, E, E, F, E, E, E, F, F], [E, T, T, E, E, T, E, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, E, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F], [T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, T, E, E, E, T, E, E, E, E, E, F, E, E, E, F, F], [T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3979 (And.intro z_4243 (And.intro z_4271 trivial)))

theorem z_4273 : le (tf [T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, F, F] [([E, T, T, E, T, E, E, E, E, E, E, E, E, F, E, E, F, F], [E, T, T, E, T, E, E, E, E, E, E, E, F, E, E, E, F, F]), ([T, E, E, T, T, E, E, E, E, E, E, E, E, F, E, E, F, F], [T, E, E, T, T, E, E, E, E, E, E, E, F, E, E, E, F, F]), ([T, E, T, E, E, T, E, E, E, E, E, E, E, F, E, E, F, F], [T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3980 (And.intro z_4244 (And.intro z_4272 trivial)))

theorem z_4274 : le (tf [T, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, F, F] [([E, T, T, T, E, E, E, E, E, E, E, E, E, E, F, E, F, F], [E, T, T, T, E, E, E, E, E, E, E, E, E, F, E, E, F, F]), ([T, E, T, E, T, E, E, E, E, E, E, E, E, E, F, E, F, F], [T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3981 (And.intro z_4273 trivial))

theorem z_4275 : le (tf [T, F, T, E, E, E, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, E, E, E, E, E, E, E, E, F, T, F] [([T, F, E, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, F, E, T, E, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4233 trivial)

theorem z_4276 : le (tf [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, E, F] [([E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, T, F, E, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, F, T, E, E, E, E, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3970 (And.intro z_4224 (And.intro z_4275 trivial)))

theorem z_4277 : le (tf [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, E, F] [([E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, F, E, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, F, E, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3971 (And.intro z_4235 (And.intro z_4276 trivial)))

theorem z_4278 : le (tf [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, E, F] [([E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, F, E, F], [E, T, T, E, F, E, E, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, F, E, F], [T, E, E, T, E, F, E, E, E, E, E, E, T, E, F, E, E, F]), ([T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, F, E, F], [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3972 (And.intro z_4236 (And.intro z_4277 trivial)))

theorem z_4279 : le (tf [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, E, F] [([E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, F, E, F], [E, T, T, E, E, F, E, E, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, F], [T, E, E, T, E, E, F, E, E, E, E, T, E, E, F, E, E, F]), ([T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, F], [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3973 (And.intro z_4237 (And.intro z_4278 trivial)))

theorem z_4280 : le (tf [T, E, T, E, E, E, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, F, E, E, E, T, E, E, E, E, E, F, F] [([E, T, T, E, E, E, F, E, E, E, T, E, E, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, E, F]), ([T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3974 (And.intro z_4238 (And.intro z_4279 trivial)))

theorem z_4281 : le (tf [T, E, T, E, E, E, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, F, E, T, E, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, F, E, T, E, E, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, T, E, E, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3975 (And.intro z_4239 (And.intro z_4280 trivial)))

theorem z_4282 : le (tf [T, T, F, E, E, E, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, E, E, E, E, E, E, E, E, T, F, F] [([T, E, F, T, E, E, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4234 trivial)

theorem z_4283 : le (tf [T, T, E, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F] [([T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, E, F]), ([T, T, E, F, E, E, E, E, E, E, E, E, E, E, E, T, F, F], [T, T, F, E, E, E, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4276 (And.intro z_4282 trivial))

theorem z_4284 : le (tf [T, T, E, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F] [([T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, T, E, E, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [T, T, E, F, E, E, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4277 (And.intro z_4283 trivial))

theorem z_4285 : le (tf [T, T, E, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F] [([T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F], [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, E, F]), ([T, T, E, E, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [T, T, E, E, F, E, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4278 (And.intro z_4284 trivial))

theorem z_4286 : le (tf [T, T, E, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F] [([T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, E, F]), ([T, T, E, E, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [T, T, E, E, E, F, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4279 (And.intro z_4285 trivial))

theorem z_4287 : le (tf [T, T, E, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F] [([T, E, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [T, T, E, E, E, E, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4280 (And.intro z_4286 trivial))

theorem z_4288 : le (tf [T, T, E, E, E, E, E, E, F, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, E, F, T, E, E, E, E, E, E, F, F] [([T, E, T, E, E, E, E, E, F, T, E, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, F, E, T, E, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, F, E, T, E, E, E, E, E, F, F], [T, T, E, E, E, E, E, F, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4281 (And.intro z_4287 trivial))

theorem z_4289 : le (tf [T, T, E, E, E, E, E, E, T, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, E, T, E, F, E, E, E, E, E, F, F] [([T, E, T, E, E, E, E, E, T, E, F, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, E, T, F, E, E, E, E, E, F, F], [T, T, E, E, E, E, E, E, F, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4269 (And.intro z_4288 trivial))

theorem z_4290 : le (tf [T, T, E, E, E, E, E, T, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, T, E, E, E, F, E, E, E, E, F, F] [([T, E, T, E, E, E, E, T, E, E, E, F, E, E, E, E, F, F], [T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, T, E, E, F, E, E, E, E, F, F], [T, T, E, E, E, E, E, E, T, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4270 (And.intro z_4289 trivial))

theorem z_4291 : le (tf [T, T, E, E, E, E, T, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, T, E, E, E, E, E, F, E, E, E, F, F] [([T, E, T, E, E, E, T, E, E, E, E, E, F, E, E, E, F, F], [T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, T, E, E, E, E, F, E, E, E, F, F], [T, T, E, E, E, E, E, T, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4271 (And.intro z_4290 trivial))

theorem z_4292 : le (tf [T, T, E, E, E, T, E, E, E, E, E, E, E, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, T, E, E, E, E, E, E, E, F, E, E, F, F] [([T, E, T, E, E, T, E, E, E, E, E, E, E, F, E, E, F, F], [T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, E, F, F]), ([T, T, E, E, E, E, T, E, E, E, E, E, E, F, E, E, F, F], [T, T, E, E, E, E, T, E, E, E, E, E, F, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4272 (And.intro z_4291 trivial))

theorem z_4293 : le (tf [T, T, E, E, T, E, E, E, E, E, E, E, E, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, E, E, E, E, E, E, E, E, E, F, E, F, F] [([T, E, T, E, T, E, E, E, E, E, E, E, E, E, F, E, F, F], [T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, E, F, F]), ([T, T, E, E, E, T, E, E, E, E, E, E, E, E, F, E, F, F], [T, T, E, E, E, T, E, E, E, E, E, E, E, F, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4273 (And.intro z_4292 trivial))

theorem z_4294 : le (tf [T, T, E, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F] [([T, E, T, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F], [T, E, T, T, E, E, E, E, E, E, E, E, E, E, F, E, F, F]), ([T, T, E, E, T, E, E, E, E, E, E, E, E, E, E, F, F, F], [T, T, E, E, T, E, E, E, E, E, E, E, E, E, F, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4274 (And.intro z_4293 trivial))

theorem n_0 : UpperZero (tf [T, T, T, E, E, E, E, E, E, E, E, E, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, E, E, E, E, E, E, E, E, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, E, E, E, E, E, E, E, E, E, E, F, F, F] (by decide +kernel)) [[T, T, E, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_4294 trivial)
    trivial

end Cgt.Cert_3_12
