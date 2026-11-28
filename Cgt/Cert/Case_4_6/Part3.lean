module

public import Cgt.Cert.Case_4_6.Part2

@[expose] public section

/-! Machine-generated certificate: `T^4 □^6 F^4` is infinitesimal (part 3 of 5). -/

namespace Cgt.Cert_4_6
open Cell Game

theorem z_5985 : le (tf [T, E, T, F, F, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, F, T, E, E, F] [([E, T, T, F, F, E, T, E, E, F, T, E, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F, E]), ([T, E, T, F, F, E, E, T, E, F, T, E, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F, E]), ([T, E, T, F, F, E, T, E, E, F, E, T, E, F], [T, E, T, F, F, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3057 (And.intro z_5583 (And.intro z_5743 trivial)))

theorem z_5986 : le (tf [T, E, T, F, E, F, T, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, T, F, E, E, E, F] [([E, T, T, F, E, F, T, E, T, F, E, E, E, F], [E, T, T, F, F, E, T, E, T, F, E, E, E, F]), ([T, E, E, F, T, F, T, E, T, F, E, E, E, F], [T, E, E, F, T, F, T, E, T, F, E, E, F, E]), ([T, E, T, F, E, F, E, T, T, F, E, E, E, F], [T, E, T, F, F, E, E, T, T, F, E, E, E, F]), ([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5982 (And.intro z_5984 (And.intro z_5814 (And.intro z_5985 trivial))))

theorem z_5987 : le (tf [T, E, F, E, T, F, T, E, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, F, E, T] [([E, T, F, E, T, F, T, E, E, F, E, F, E, T], [E, T, F, E, T, F, T, E, F, E, E, F, E, T]), ([T, E, F, E, T, F, E, T, E, F, E, F, E, T], [T, E, F, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2190 (And.intro z_5607 trivial))

theorem z_5988 : le (tf [T, E, E, F, T, F, T, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, E, F, T, E] [([E, T, E, F, T, F, T, E, E, F, E, F, T, E], [E, T, F, E, T, F, T, E, E, F, E, F, T, E]), ([T, E, E, F, T, F, E, T, E, F, E, F, T, E], [T, E, E, F, T, F, E, T, F, E, E, F, T, E]), ([T, E, E, F, T, F, T, E, E, F, E, F, E, T], [T, E, F, E, T, F, T, E, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2191 (And.intro z_5608 (And.intro z_5987 trivial)))

theorem z_5989 : le (tf [T, F, F, T, E, F, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, E, E, E, E, F, T, T] [([T, F, F, E, T, F, E, E, E, E, E, F, T, T], [T, F, F, F, T, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5667 trivial)

theorem z_5990 : le (tf [T, F, F, T, E, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, E, T, F, E, T] [([T, F, F, E, T, E, F, E, E, E, T, F, E, T], [T, F, F, E, T, F, E, E, E, E, T, F, E, T]), ([T, F, F, T, E, E, F, E, E, E, E, F, T, T], [T, F, F, T, E, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5668 (And.intro z_5989 trivial))

theorem z_5991 : le (tf [T, F, T, F, E, E, F, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, T, F, E, E, F, E, E, E, E, F, T, T] [([T, F, E, F, T, E, F, E, E, E, E, F, T, T], [T, F, F, E, T, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5648 trivial)

theorem z_5992 : le (tf [T, F, T, E, F, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, F, E, E, E, T, F, E, T] [([T, F, E, T, F, E, F, E, E, E, T, F, E, T], [T, F, F, T, E, E, F, E, E, E, T, F, E, T]), ([T, F, T, E, F, E, F, E, E, E, E, F, T, T], [T, F, T, F, E, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5990 (And.intro z_5991 trivial))

theorem z_5993 : le (tf [T, E, T, F, F, E, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, F, E, E, E, T, F, T, E] [([E, T, T, F, F, E, F, E, E, E, T, F, T, E], [E, T, T, F, F, F, E, E, E, E, T, F, T, E]), ([T, E, T, F, F, E, F, E, E, E, T, F, E, T], [T, F, T, E, F, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2883 (And.intro z_5992 trivial))

theorem z_5994 : le (tf [T, F, F, T, E, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, T, E, F, E, T] [([T, F, F, E, T, E, E, F, E, T, E, F, E, T], [T, F, F, E, T, E, F, E, E, T, E, F, E, T]), ([T, F, F, T, E, E, E, F, E, E, T, F, E, T], [T, F, F, T, E, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5669 (And.intro z_5990 trivial))

theorem z_5995 : le (tf [T, F, T, E, F, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, F, E, T, E, F, E, T] [([T, F, E, T, F, E, E, F, E, T, E, F, E, T], [T, F, F, T, E, E, E, F, E, T, E, F, E, T]), ([T, F, T, E, F, E, E, F, E, E, T, F, E, T], [T, F, T, E, F, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5994 (And.intro z_5992 trivial))

theorem z_5996 : le (tf [T, E, T, F, F, E, E, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, F, E, T, E, F, T, E] [([E, T, T, F, F, E, E, F, E, T, E, F, T, E], [E, T, T, F, F, E, F, E, E, T, E, F, T, E]), ([T, E, T, F, F, E, E, F, E, E, T, F, T, E], [T, E, T, F, F, E, F, E, E, E, T, F, T, E]), ([T, E, T, F, F, E, E, F, E, T, E, F, E, T], [T, F, T, E, F, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2885 (And.intro z_5993 (And.intro z_5995 trivial)))

theorem z_5997 : le (tf [F, F, E, E, E, T, T, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, T, T, F, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_5998 : le (tf [F, E, F, E, T, E, T, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, T, T, F, F, E, E, E, T] [([F, E, F, E, E, T, T, T, F, F, E, E, E, T], [F, F, E, E, E, T, T, T, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5997 trivial)

theorem z_5999 : le (tf [F, E, E, F, T, T, E, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, E, T, F, F, E, E, E, T] [([F, E, E, F, T, E, T, T, F, F, E, E, E, T], [F, E, F, E, T, E, T, T, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5998 trivial)

theorem z_6000 : le (tf [F, E, T, F, E, E, T, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, T, T, F, F, E, E, E, T] [([F, E, E, F, T, E, T, T, F, F, E, E, E, T], [F, E, F, E, T, E, T, T, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5998 trivial)

theorem z_6001 : le (tf [E, F, T, F, E, T, E, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, T, F, F, E, E, E, T] [([E, F, E, F, T, T, E, T, F, F, E, E, E, T], [F, E, E, F, T, T, E, T, F, F, E, E, E, T]), ([E, F, T, F, E, E, T, T, F, F, E, E, E, T], [F, E, T, F, E, E, T, T, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5999 (And.intro z_6000 trivial))

theorem z_6002 : le (tf [E, F, T, T, F, E, E, T, F, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, T, F, F, E, E, E, T] [([E, F, T, E, F, T, E, T, F, F, E, E, E, T], [E, F, T, F, E, T, E, T, F, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6001 trivial)

theorem z_6003 : le (tf [T, F, F, E, F, E, E, E, T, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, E, F, E, T, T] [([T, F, F, E, F, E, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4486 trivial)

theorem z_6004 : le (tf [T, F, F, E, E, F, E, E, T, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, E, F, T, E, T] [([T, F, F, E, E, F, E, E, E, T, F, T, E, T], [T, F, F, E, F, E, E, E, E, T, F, T, E, T]), ([T, F, F, E, E, F, E, E, T, E, F, E, T, T], [T, F, F, E, F, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5680 (And.intro z_6003 trivial))

theorem z_6005 : le (tf [T, F, F, E, E, E, F, E, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, T, F, E, E, T] [([T, F, F, E, E, E, F, E, T, E, F, T, E, T], [T, F, F, E, E, F, E, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6004 trivial)

theorem z_6006 : le (tf [T, F, F, E, F, E, T, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, E, F, E, T, T] [([T, F, F, E, F, E, E, T, E, E, F, E, T, T], [T, F, F, F, E, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5643 trivial)

theorem z_6007 : le (tf [T, F, F, E, E, F, T, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, F, T, E, T] [([T, F, F, E, E, F, E, T, E, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, E, F, T, E, T]), ([T, F, F, E, E, F, T, E, E, E, F, E, T, T], [T, F, F, E, F, E, T, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5660 (And.intro z_6006 trivial))

theorem z_6008 : le (tf [T, F, F, E, E, E, T, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, T, F, E, E, T] [([T, F, F, E, E, E, E, F, T, T, F, E, E, T], [T, F, F, E, E, E, F, E, T, T, F, E, E, T]), ([T, F, F, E, E, E, T, F, E, E, F, T, E, T], [T, F, F, E, E, F, T, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6005 (And.intro z_6007 trivial))

theorem z_6009 : le (tf [T, F, F, E, E, E, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, T, F, E, F, E, E, T] [([T, F, F, E, E, E, T, E, F, T, F, E, E, T], [T, F, F, E, E, E, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6008 trivial)

theorem z_6010 : le (tf [T, F, F, E, E, F, E, T, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, E, F, E, T, T] [([T, F, F, E, E, F, E, E, T, E, F, E, T, T], [T, F, F, E, F, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6003 trivial)

theorem z_6011 : le (tf [T, F, F, E, E, T, F, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, E, F, E, T, T] [([T, F, F, E, E, E, F, T, E, E, F, E, T, T], [T, F, F, E, E, F, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6010 trivial)

theorem z_6012 : le (tf [T, F, F, E, E, T, E, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, F, T, E, T] [([T, F, F, E, E, E, T, F, E, E, F, T, E, T], [T, F, F, E, E, F, T, E, E, E, F, T, E, T]), ([T, F, F, E, E, T, E, F, E, E, F, E, T, T], [T, F, F, E, E, T, F, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6007 (And.intro z_6011 trivial))

theorem z_6013 : le (tf [T, F, F, E, E, T, E, E, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, T, F, E, E, T] [([T, F, F, E, E, E, T, E, F, T, F, E, E, T], [T, F, F, E, E, E, T, F, E, T, F, E, E, T]), ([T, F, F, E, E, T, E, E, F, E, F, T, E, T], [T, F, F, E, E, T, E, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6008 (And.intro z_6012 trivial))

theorem z_6014 : le (tf [T, F, E, F, E, T, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, T, F, E, F, E, E, T] [([E, F, T, F, E, T, E, T, F, E, F, E, E, T], [E, F, T, F, E, T, E, T, F, F, E, E, E, T]), ([T, F, E, F, E, E, T, T, F, E, F, E, E, T], [T, F, F, E, E, E, T, T, F, E, F, E, E, T]), ([T, F, E, F, E, T, E, E, F, T, F, E, E, T], [T, F, F, E, E, T, E, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6001 (And.intro z_6009 (And.intro z_6013 trivial)))

theorem z_6015 : le (tf [T, F, F, E, T, F, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, E, F, E, T, T] [([T, F, F, E, E, F, T, E, E, E, F, E, T, T], [T, F, F, E, F, E, T, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6006 trivial)

theorem z_6016 : le (tf [T, F, F, E, T, E, F, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, E, E, F, T, E, T] [([T, F, F, E, E, T, F, E, E, E, F, T, E, T], [T, F, F, E, F, T, E, E, E, E, F, T, E, T]), ([T, F, F, E, T, E, F, E, E, E, F, E, T, T], [T, F, F, E, T, F, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5664 (And.intro z_6015 trivial))

theorem z_6017 : le (tf [T, F, F, E, T, E, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, T, F, E, E, T] [([T, F, F, E, E, T, E, F, E, T, F, E, E, T], [T, F, F, E, E, T, F, E, E, T, F, E, E, T]), ([T, F, F, E, T, E, E, F, E, E, F, T, E, T], [T, F, F, E, T, E, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5665 (And.intro z_6016 trivial))

theorem z_6018 : le (tf [T, F, F, T, E, E, F, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, E, F, E, T, T] [([T, F, F, E, T, E, F, E, E, E, F, E, T, T], [T, F, F, E, T, F, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6015 trivial)

theorem z_6019 : le (tf [T, F, F, T, E, E, E, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, E, F, T, E, T] [([T, F, F, E, T, E, E, F, E, E, F, T, E, T], [T, F, F, E, T, E, F, E, E, E, F, T, E, T]), ([T, F, F, T, E, E, E, F, E, E, F, E, T, T], [T, F, F, T, E, E, F, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6016 (And.intro z_6018 trivial))

theorem z_6020 : le (tf [T, F, F, T, E, E, E, E, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, T, F, E, E, T] [([T, F, F, E, T, E, E, E, F, T, F, E, E, T], [T, F, F, E, T, E, E, F, E, T, F, E, E, T]), ([T, F, F, T, E, E, E, E, F, E, F, T, E, T], [T, F, F, T, E, E, E, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6017 (And.intro z_6019 trivial))

theorem z_6021 : le (tf [T, F, E, T, F, E, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, T, F, E, F, E, E, T] [([E, F, T, T, F, E, E, T, F, E, F, E, E, T], [E, F, T, T, F, E, E, T, F, F, E, E, E, T]), ([T, F, E, E, F, T, E, T, F, E, F, E, E, T], [T, F, E, F, E, T, E, T, F, E, F, E, E, T]), ([T, F, E, T, F, E, E, E, F, T, F, E, E, T], [T, F, F, T, E, E, E, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6002 (And.intro z_6014 (And.intro z_6020 trivial)))

theorem z_6022 : le (tf [T, F, T, E, F, E, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, T, F, E, E, F, E, T] [([T, F, E, T, F, E, E, T, F, E, E, F, E, T], [T, F, E, T, F, E, E, T, F, E, F, E, E, T]), ([T, F, T, E, F, E, E, E, F, T, E, F, E, T], [T, F, T, E, F, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6021 (And.intro z_5995 trivial))

theorem z_6023 : le (tf [T, E, T, F, F, E, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, F, E, E, F, T, E] [([E, T, T, F, F, E, E, T, F, E, E, F, T, E], [E, T, T, F, F, E, E, T, F, E, F, E, T, E]), ([T, E, T, F, F, E, E, E, F, T, E, F, T, E], [T, E, T, F, F, E, E, F, E, T, E, F, T, E]), ([T, E, T, F, F, E, E, T, F, E, E, F, E, T], [T, F, T, E, F, E, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2894 (And.intro z_5996 (And.intro z_6022 trivial)))

theorem z_6024 : le (tf [T, E, T, F, F, E, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, F, E, E, T, E, F] [([E, T, T, F, F, E, E, T, F, E, E, T, E, F], [E, T, T, F, F, E, E, T, F, E, E, T, F, E]), ([T, E, T, F, F, E, E, E, F, T, E, T, E, F], [T, E, T, F, F, E, E, E, F, T, E, T, F, E]), ([T, E, T, F, F, E, E, T, F, E, E, E, T, F], [T, E, T, F, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3060 (And.intro z_5693 (And.intro z_6023 trivial)))

theorem z_6025 : le (tf [T, E, T, F, F, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, F, E, E, E, T, F] [([E, T, T, F, F, E, T, E, F, E, E, E, T, F], [E, T, T, F, F, E, T, E, F, E, E, F, T, E]), ([T, E, T, F, F, E, E, T, F, E, E, E, T, F], [T, E, T, F, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3054 (And.intro z_6023 trivial))

theorem z_6026 : le (tf [T, E, T, F, F, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, F, E, T, E, F] [([E, T, T, F, F, E, T, E, E, F, E, T, E, F], [E, T, T, F, F, E, T, E, E, F, E, T, F, E]), ([T, E, T, F, F, E, E, T, E, F, E, T, E, F], [T, E, T, F, F, E, E, T, F, E, E, T, E, F]), ([T, E, T, F, F, E, T, E, E, F, E, E, T, F], [T, E, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3062 (And.intro z_6024 (And.intro z_6025 trivial)))

theorem z_6027 : le (tf [E, T, F, E, T, F, T, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, T, E, F, E, E, F] [([E, E, F, T, T, F, T, E, T, E, F, E, E, F], [E, E, F, T, T, F, T, E, T, E, F, E, F, E]), ([E, T, F, E, T, F, E, T, T, E, F, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([E, T, F, E, T, F, T, E, E, T, F, E, E, F], [E, T, F, E, T, F, T, E, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2454 (And.intro z_5700 (And.intro z_2492 trivial)))

theorem z_6028 : le (tf [E, T, T, F, F, E, E, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, T, E, F, E, E, F] [([E, T, T, F, F, E, E, T, E, T, F, E, E, F], [E, T, T, F, F, E, E, T, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5843 trivial)

theorem z_6029 : le (tf [E, T, T, F, F, E, T, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, T, F, E, E, F] [([E, T, T, F, F, E, E, T, E, T, F, E, E, F], [E, T, T, F, F, E, E, T, F, T, E, E, E, F]), ([E, T, T, F, F, E, T, E, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5843 (And.intro z_3066 trivial))

theorem z_6030 : le (tf [E, T, T, F, E, F, T, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, T, E, F, E, E, F] [([E, T, E, F, T, F, T, E, T, E, F, E, E, F], [E, T, F, E, T, F, T, E, T, E, F, E, E, F]), ([E, T, T, F, E, F, E, T, T, E, F, E, E, F], [E, T, T, F, F, E, E, T, T, E, F, E, E, F]), ([E, T, T, F, E, F, T, E, E, T, F, E, E, F], [E, T, T, F, F, E, T, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6027 (And.intro z_6028 (And.intro z_6029 trivial)))

theorem z_6031 : le (tf [T, E, F, E, T, F, T, E, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, E, F, T] [([E, T, F, E, T, F, T, E, E, F, E, E, F, T], [F, T, E, E, T, F, T, E, E, F, E, E, F, T]), ([T, E, F, E, T, F, E, T, E, F, E, E, F, T], [T, E, F, E, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2490 (And.intro z_5788 trivial))

theorem z_6032 : le (tf [T, E, E, F, T, F, T, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, E, T, F, E] [([E, T, E, F, T, F, T, E, E, F, E, T, F, E], [E, T, F, E, T, F, T, E, E, F, E, T, F, E]), ([T, E, E, F, T, F, E, T, E, F, E, T, F, E], [T, E, E, F, T, F, E, T, F, E, E, T, F, E]), ([T, E, E, F, T, F, T, E, E, F, E, E, F, T], [T, E, F, E, T, F, T, E, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2491 (And.intro z_5789 (And.intro z_6031 trivial)))

theorem z_6033 : le (tf [T, E, E, F, T, F, T, E, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, T, F, E, F, E] [([E, T, E, F, T, F, T, E, E, T, F, E, F, E], [E, T, F, E, T, F, T, E, E, T, F, E, F, E]), ([T, E, E, F, T, F, E, T, E, T, F, E, F, E], [T, E, E, F, T, F, E, T, F, T, E, E, F, E]), ([T, E, E, F, T, F, T, E, E, E, F, T, F, E], [T, E, E, F, T, F, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2492 (And.intro z_5845 (And.intro z_6032 trivial)))

theorem z_6034 : le (tf [T, E, E, F, T, F, T, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, T, E, F, E, E, F] [([E, T, E, F, T, F, T, E, T, E, F, E, E, F], [E, T, F, E, T, F, T, E, T, E, F, E, E, F]), ([T, E, E, F, T, F, E, T, T, E, F, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, E, E, F]), ([T, E, E, F, T, F, T, E, E, T, F, E, E, F], [T, E, E, F, T, F, T, E, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6027 (And.intro z_5704 (And.intro z_6033 trivial)))

theorem z_6035 : le (tf [T, F, F, E, E, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, T, F, E, E, E, T, F] [([T, F, F, E, E, E, T, E, F, T, E, E, T, F], [T, F, F, E, E, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4339 trivial)

theorem z_6036 : le (tf [T, F, F, E, E, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, T, E, F, E, E, T, F] [([T, F, F, E, E, E, T, T, E, F, E, E, T, F], [T, F, F, E, E, E, T, T, F, E, E, E, T, F]), ([T, F, F, E, E, T, E, E, T, F, E, E, T, F], [T, F, F, E, E, T, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6035 (And.intro z_5729 trivial))

theorem z_6037 : le (tf [T, F, E, F, E, T, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, E, E, F, E, E, T, F] [([E, F, T, F, E, T, T, E, E, F, E, E, T, F], [E, F, T, F, E, T, T, E, F, E, E, E, T, F]), ([T, F, E, F, E, T, E, T, E, F, E, E, T, F], [T, F, F, E, E, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4589 (And.intro z_6036 trivial))

theorem z_6038 : le (tf [T, F, E, T, F, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, E, E, F, E, E, T, F] [([E, F, T, T, F, E, T, E, E, F, E, E, T, F], [E, F, T, T, F, E, T, E, F, E, E, E, T, F]), ([T, F, E, E, F, T, T, E, E, F, E, E, T, F], [T, F, E, F, E, T, T, E, E, F, E, E, T, F]), ([T, F, E, T, F, E, E, T, E, F, E, E, T, F], [T, F, E, T, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4592 (And.intro z_6037 (And.intro z_5718 trivial)))

theorem z_6039 : le (tf [T, F, T, E, F, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, T, E, E, E, F, E, T, F] [([T, F, E, T, F, E, T, E, E, E, F, E, T, F], [T, F, E, T, F, E, T, E, E, F, E, E, T, F]), ([T, F, T, E, F, E, E, T, E, E, F, E, T, F], [T, F, T, E, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6038 (And.intro z_5737 trivial))

theorem z_6040 : le (tf [T, E, T, F, F, E, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, E, F, T, E, F] [([E, T, T, F, F, E, T, E, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, E, F, T, F, E]), ([T, E, T, F, F, E, E, T, E, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, F, E, T, E, F]), ([T, E, T, F, F, E, T, E, E, E, F, E, T, F], [T, F, T, E, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 (And.intro z_5738 (And.intro z_6039 trivial)))

theorem z_6041 : le (tf [T, E, T, F, E, F, T, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, T, F, E, E, F] [([E, T, T, F, E, F, T, E, E, T, F, E, E, F], [E, T, T, F, F, E, T, E, E, T, F, E, E, F]), ([T, E, E, F, T, F, T, E, E, T, F, E, E, F], [T, E, E, F, T, F, T, E, E, T, F, E, F, E]), ([T, E, T, F, E, F, E, T, E, T, F, E, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F]), ([T, E, T, F, E, F, T, E, E, E, F, T, E, F], [T, E, T, F, F, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6029 (And.intro z_6033 (And.intro z_5827 (And.intro z_6040 trivial))))

theorem z_6042 : le (tf [E, F, T, E, E, F, T, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, T, T, T, F, E, F, E, E] [([E, F, E, T, E, F, T, T, T, F, E, F, E, E], [F, E, E, T, E, F, T, T, T, F, E, F, E, E]), ([E, F, T, E, E, F, T, T, E, F, T, F, E, E], [E, F, T, E, E, F, T, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1426 (And.intro z_839 trivial))

theorem z_6043 : le (tf [E, E, T, F, T, F, E, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, T, F, E, T, T, F, E, F, E, E] [([E, E, T, F, E, F, T, T, T, F, E, F, E, E], [E, F, T, E, E, F, T, T, T, F, E, F, E, E]), ([E, E, T, F, T, F, E, T, E, F, T, F, E, E], [E, E, T, F, T, F, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6042 (And.intro z_868 trivial))

theorem z_6044 : le (tf [E, F, T, E, T, F, T, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, E, F, E, F, T, E] [([E, F, E, T, T, F, T, E, E, F, E, F, T, E], [F, E, E, T, T, F, T, E, E, F, E, F, T, E]), ([E, F, T, E, T, F, E, T, E, F, E, F, T, E], [E, F, T, E, T, F, E, T, F, E, E, F, T, E]), ([E, F, T, E, T, F, T, E, E, F, E, F, E, T], [F, E, T, E, T, F, T, E, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2137 (And.intro z_867 (And.intro z_4929 trivial)))

theorem z_6045 : le (tf [E, E, T, F, T, F, T, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, T, F, T, E, E, F, T, F, E, E] [([E, E, T, F, T, F, E, T, E, F, T, F, E, E], [E, E, T, F, T, F, E, T, F, E, T, F, E, E]), ([E, E, T, F, T, F, T, E, E, F, E, F, T, E], [E, F, T, E, T, F, T, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_868 (And.intro z_6044 trivial))

theorem z_6046 : le (tf [E, E, T, F, T, F, T, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, T, F, T, E, T, F, E, E, F, E] [([E, E, T, F, T, F, E, T, T, F, E, E, F, E], [E, E, T, F, T, F, E, T, T, F, E, F, E, E]), ([E, E, T, F, T, F, T, E, E, F, T, E, F, E], [E, E, T, F, T, F, T, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6043 (And.intro z_6045 trivial))

theorem z_6047 : le (tf [E, T, E, F, T, F, T, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, F, T, E, T, F, E, E, E, F] [([E, E, T, F, T, F, T, E, T, F, E, E, E, F], [E, E, T, F, T, F, T, E, T, F, E, E, F, E]), ([E, T, E, F, T, F, E, T, T, F, E, E, E, F], [E, T, F, E, T, F, E, T, T, F, E, E, E, F]), ([E, T, E, F, T, F, T, E, E, F, T, E, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6046 (And.intro z_5700 (And.intro z_5010 trivial)))

theorem z_6048 : le (tf [T, E, E, F, T, F, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, E, E, F] [([E, T, E, F, T, F, T, E, E, F, T, E, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F]), ([T, E, E, F, T, F, E, T, E, F, T, E, E, F], [T, E, E, F, T, F, E, T, F, E, T, E, E, F]), ([T, E, E, F, T, F, T, E, E, F, E, T, E, F], [T, E, F, E, T, F, T, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5010 (And.intro z_5703 (And.intro z_4904 trivial)))

theorem z_6049 : le (tf [E, E, F, T, T, F, T, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, T, E, T, E, F, E, E, F] [([E, E, F, T, T, F, E, T, T, E, F, E, E, F], [E, E, F, T, T, F, E, T, T, F, E, E, E, F]), ([E, E, F, T, T, F, T, E, E, T, F, E, E, F], [E, E, F, T, T, F, T, E, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4617 (And.intro z_2653 trivial))

theorem z_6050 : le (tf [F, E, T, E, F, E, T, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, F, E, T, E, F, T] [([F, E, E, T, F, E, T, E, F, E, T, E, F, T], [F, E, F, T, E, E, T, E, F, E, T, E, F, T]), ([F, E, T, E, F, E, E, T, F, E, T, E, F, T], [F, E, T, F, E, E, E, T, F, E, T, E, F, T]), ([F, E, T, E, F, E, T, E, F, E, E, T, F, T], [F, E, T, F, E, E, T, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2624 (And.intro z_2572 (And.intro z_2612 trivial)))

theorem z_6051 : le (tf [F, E, T, E, E, F, T, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, F, E, T, T, F, E] [([F, E, E, T, E, F, T, E, F, E, T, T, F, E], [F, E, E, T, F, E, T, E, F, E, T, T, F, E]), ([F, E, T, E, E, F, E, T, F, E, T, T, F, E], [F, E, T, E, F, E, E, T, F, E, T, T, F, E]), ([F, E, T, E, E, F, T, E, F, E, T, E, F, T], [F, E, T, E, F, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2363 (And.intro z_2586 (And.intro z_6050 trivial)))

theorem z_6052 : le (tf [T, F, E, F, E, E, T, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, E, T, F, T] [([E, F, T, F, E, E, T, E, F, E, E, T, F, T], [F, E, T, F, E, E, T, E, F, E, E, T, F, T]), ([T, F, E, F, E, E, E, T, F, E, E, T, F, T], [T, F, F, E, E, E, E, T, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2612 (And.intro z_5153 trivial))

theorem z_6053 : le (tf [T, F, E, E, F, E, T, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, E, T, E, F, T] [([E, F, T, E, F, E, T, E, F, E, T, E, F, T], [F, E, T, E, F, E, T, E, F, E, T, E, F, T]), ([T, F, E, E, F, E, E, T, F, E, T, E, F, T], [T, F, E, E, F, E, E, T, F, E, T, F, E, T]), ([T, F, E, E, F, E, T, E, F, E, E, T, F, T], [T, F, E, F, E, E, T, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6050 (And.intro z_4428 (And.intro z_6052 trivial)))

theorem z_6054 : le (tf [T, F, E, E, E, F, T, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, E, T, T, F, E] [([E, F, T, E, E, F, T, E, F, E, T, T, F, E], [F, E, T, E, E, F, T, E, F, E, T, T, F, E]), ([T, F, E, E, E, F, E, T, F, E, T, T, F, E], [T, F, E, E, F, E, E, T, F, E, T, T, F, E]), ([T, F, E, E, E, F, T, E, F, E, T, E, F, T], [T, F, E, E, F, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6051 (And.intro z_5076 (And.intro z_6053 trivial)))

theorem z_6055 : le (tf [F, E, T, E, E, F, T, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, F, T, E, E, F, T] [([F, E, E, T, E, F, T, E, F, T, E, E, F, T], [F, E, E, T, F, E, T, E, F, T, E, E, F, T]), ([F, E, T, E, E, F, E, T, F, T, E, E, F, T], [F, E, T, E, F, E, E, T, F, T, E, E, F, T]), ([F, E, T, E, E, F, T, E, F, E, T, E, F, T], [F, E, T, E, F, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2365 (And.intro z_2587 (And.intro z_6050 trivial)))

theorem z_6056 : le (tf [T, F, E, E, E, F, T, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, E, E, F, T] [([E, F, T, E, E, F, T, E, F, T, E, E, F, T], [F, E, T, E, E, F, T, E, F, T, E, E, F, T]), ([T, F, E, E, E, F, E, T, F, T, E, E, F, T], [T, F, E, E, E, F, E, T, F, T, E, F, E, T]), ([T, F, E, E, E, F, T, E, F, E, T, E, F, T], [T, F, E, E, F, E, T, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6055 (And.intro z_4430 (And.intro z_6053 trivial)))

theorem z_6057 : le (tf [T, E, F, E, E, F, T, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, F, T, E, T, F, E] [([E, T, F, E, E, F, T, E, F, T, E, T, F, E], [E, T, F, E, F, E, T, E, F, T, E, T, F, E]), ([T, E, F, E, E, F, E, T, F, T, E, T, F, E], [T, F, E, E, E, F, E, T, F, T, E, T, F, E]), ([T, E, F, E, E, F, T, E, F, E, T, T, F, E], [T, F, E, E, E, F, T, E, F, E, T, T, F, E]), ([T, E, F, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, E, F, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2397 (And.intro z_5077 (And.intro z_6054 (And.intro z_6056 trivial))))

theorem z_6058 : le (tf [T, E, F, E, E, F, T, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, E, E, F, T] [([E, T, F, E, E, F, T, T, F, E, E, E, F, T], [F, T, E, E, E, F, T, T, F, E, E, E, F, T]), ([T, E, F, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, E, F, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2399 (And.intro z_6056 trivial))

theorem z_6059 : le (tf [T, E, E, F, E, F, T, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, T, F, E, E, T, F, E] [([E, T, E, F, E, F, T, T, F, E, E, T, F, E], [E, T, F, E, E, F, T, T, F, E, E, T, F, E]), ([T, E, E, F, E, F, T, E, F, T, E, T, F, E], [T, E, F, E, E, F, T, E, F, T, E, T, F, E]), ([T, E, E, F, E, F, T, T, F, E, E, E, F, T], [T, E, F, E, E, F, T, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2400 (And.intro z_6057 (And.intro z_6058 trivial)))

theorem z_6060 : le (tf [F, E, T, E, T, F, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, F, E, T, E, F, T] [([F, E, E, T, T, F, E, E, F, E, T, E, F, T], [F, E, E, T, T, F, E, F, E, E, T, E, F, T]), ([F, E, T, E, E, F, T, E, F, E, T, E, F, T], [F, E, T, E, F, E, T, E, F, E, T, E, F, T]), ([F, E, T, E, T, F, E, E, F, E, E, T, F, T], [F, E, T, F, T, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2412 (And.intro z_6050 (And.intro z_2708 trivial)))

theorem z_6061 : le (tf [T, F, F, E, F, E, E, E, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6062 : le (tf [T, F, F, E, E, F, E, E, E, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, E, T, E, T, F, T] [([T, F, F, E, E, F, E, E, E, E, T, T, F, T], [T, F, F, E, F, E, E, E, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6061 trivial)

theorem z_6063 : le (tf [T, F, F, E, E, E, F, E, T, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, E, E, T, F, T] [([T, F, F, E, E, E, F, E, E, T, E, T, F, T], [T, F, F, E, E, F, E, E, E, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6062 trivial)

theorem z_6064 : le (tf [T, F, F, E, E, E, T, F, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, E, E, T, F, T] [([T, F, F, E, E, E, E, F, T, E, E, T, F, T], [T, F, F, E, E, E, F, E, T, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6063 trivial)

theorem z_6065 : le (tf [T, F, F, E, E, T, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, E, E, T, F, T] [([T, F, F, E, E, E, T, E, F, E, E, T, F, T], [T, F, F, E, E, E, T, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6064 trivial)

theorem z_6066 : le (tf [T, F, E, F, T, E, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, F, E, E, T, F, T] [([E, F, T, F, T, E, E, E, F, E, E, T, F, T], [F, E, T, F, T, E, E, E, F, E, E, T, F, T]), ([T, F, E, F, E, T, E, E, F, E, E, T, F, T], [T, F, F, E, E, T, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2708 (And.intro z_6065 trivial))

theorem z_6067 : le (tf [T, F, E, E, T, F, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, E, T, E, F, T] [([E, F, T, E, T, F, E, E, F, E, T, E, F, T], [F, E, T, E, T, F, E, E, F, E, T, E, F, T]), ([T, F, E, E, E, F, T, E, F, E, T, E, F, T], [T, F, E, E, F, E, T, E, F, E, T, E, F, T]), ([T, F, E, E, T, F, E, E, F, E, E, T, F, T], [T, F, E, F, T, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6060 (And.intro z_6053 (And.intro z_6066 trivial)))

theorem z_6068 : le (tf [T, E, F, E, T, F, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, E, T, T, F, E] [([E, T, F, E, T, F, E, E, F, E, T, T, F, E], [E, T, F, E, T, F, E, F, E, E, T, T, F, E]), ([T, E, F, E, E, F, T, E, F, E, T, T, F, E], [T, F, E, E, E, F, T, E, F, E, T, T, F, E]), ([T, E, F, E, T, F, E, E, F, E, T, E, F, T], [T, F, E, E, T, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 (And.intro z_6054 (And.intro z_6067 trivial)))

theorem z_6069 : le (tf [T, E, F, E, T, F, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, E, E, F, T] [([E, T, F, E, T, F, E, E, F, T, E, E, F, T], [E, T, F, F, T, E, E, E, F, T, E, E, F, T]), ([T, E, F, E, E, F, T, E, F, T, E, E, F, T], [T, F, E, E, E, F, T, E, F, T, E, E, F, T]), ([T, E, F, E, T, F, E, E, F, E, T, E, F, T], [T, F, E, E, T, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 (And.intro z_6056 (And.intro z_6067 trivial)))

theorem z_6070 : le (tf [T, E, E, F, T, F, E, E, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, F, T, E, T, F, E] [([E, T, E, F, T, F, E, E, F, T, E, T, F, E], [E, T, F, E, T, F, E, E, F, T, E, T, F, E]), ([T, E, E, F, E, F, T, E, F, T, E, T, F, E], [T, E, F, E, E, F, T, E, F, T, E, T, F, E]), ([T, E, E, F, T, F, E, E, F, E, T, T, F, E], [T, E, F, E, T, F, E, E, F, E, T, T, F, E]), ([T, E, E, F, T, F, E, E, F, T, E, E, F, T], [T, E, F, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_6057 (And.intro z_6068 (And.intro z_6069 trivial))))

theorem z_6071 : le (tf [T, E, E, F, T, F, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, E, F, T] [([E, T, E, F, T, F, E, T, F, E, E, E, F, T], [E, T, F, E, T, F, E, T, F, E, E, E, F, T]), ([T, E, E, F, E, F, T, T, F, E, E, E, F, T], [T, E, F, E, E, F, T, T, F, E, E, E, F, T]), ([T, E, E, F, T, F, E, E, F, T, E, E, F, T], [T, E, F, E, T, F, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2437 (And.intro z_6058 (And.intro z_6069 trivial)))

theorem z_6072 : le (tf [T, E, E, F, T, F, T, E, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, E, E, F, T] [([E, T, E, F, T, F, T, E, E, F, E, E, F, T], [E, T, F, E, T, F, T, E, E, F, E, E, F, T]), ([T, E, E, F, T, F, E, T, E, F, E, E, F, T], [T, E, E, F, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2654 (And.intro z_6071 trivial))

theorem z_6073 : le (tf [T, E, T, F, F, E, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, T, E, F, E, F] [([E, T, T, F, F, E, T, E, E, T, E, F, E, F], [E, T, T, F, F, E, T, E, E, T, F, E, E, F]), ([T, E, T, F, F, E, E, T, E, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F]), ([T, E, T, F, F, E, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6029 (And.intro z_5827 (And.intro z_5985 trivial)))

theorem z_6074 : le (tf [T, F, T, E, F, E, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, F, E, T, F, T, E] [([T, F, E, T, F, E, E, E, F, E, T, F, T, E], [T, F, F, T, E, E, E, E, F, E, T, F, T, E]), ([T, F, T, E, F, E, E, E, F, E, T, F, E, T], [T, F, T, F, E, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5716 (And.intro z_5734 trivial))

theorem z_6075 : le (tf [T, F, T, E, F, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, F, T, E, E, T, F] [([T, F, E, T, F, E, E, E, F, T, E, E, T, F], [T, F, F, T, E, E, E, E, F, T, E, E, T, F]), ([T, F, T, E, F, E, E, E, F, E, T, E, T, F], [T, F, T, E, F, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5717 (And.intro z_6074 trivial))

theorem z_6076 : le (tf [T, E, T, F, F, E, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, T, E, T, E, F] [([E, T, T, F, F, E, E, E, F, T, E, T, E, F], [E, T, T, F, F, E, E, E, F, T, E, T, F, E]), ([T, E, T, F, F, E, E, E, F, E, T, T, E, F], [T, E, T, F, F, E, E, E, F, E, T, T, F, E]), ([T, E, T, F, F, E, E, E, F, T, E, E, T, F], [T, F, T, E, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3070 (And.intro z_5817 (And.intro z_6075 trivial)))

theorem z_6077 : le (tf [T, F, T, E, F, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, T, E, F, E, T, F] [([T, F, E, T, F, E, E, E, T, E, F, E, T, F], [T, F, E, T, F, E, E, E, T, F, E, E, T, F]), ([T, F, T, E, F, E, E, E, E, T, F, E, T, F], [T, F, T, E, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4609 (And.intro z_6075 trivial))

theorem z_6078 : le (tf [T, E, T, F, F, E, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, E, F, T, E, F] [([E, T, T, F, F, E, E, E, T, E, F, T, E, F], [E, T, T, F, F, E, E, E, T, E, F, T, F, E]), ([T, E, T, F, F, E, E, E, E, T, F, T, E, F], [T, E, T, F, F, E, E, E, F, T, E, T, E, F]), ([T, E, T, F, F, E, E, E, T, E, F, E, T, F], [T, F, T, E, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3074 (And.intro z_6076 (And.intro z_6077 trivial)))

theorem z_6079 : le (tf [T, E, T, F, E, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, T, T, F, E, E, F] [([E, T, T, F, E, F, E, E, T, T, F, E, E, F], [E, T, T, F, E, F, E, E, T, T, F, E, F, E]), ([T, E, E, F, T, F, E, E, T, T, F, E, E, F], [T, E, F, E, T, F, E, E, T, T, F, E, E, F]), ([T, E, T, F, E, F, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3075 (And.intro z_5863 (And.intro z_6078 trivial)))

theorem z_6080 : le (tf [T, F, T, E, E, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, E, T, E, E, F, E, T, F] [([T, F, E, T, E, F, E, T, E, E, F, E, T, F], [T, F, E, T, E, F, E, T, E, F, E, E, T, F]), ([T, F, T, E, E, F, E, E, T, E, F, E, T, F], [T, F, T, E, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4610 (And.intro z_6077 trivial))

theorem z_6081 : le (tf [T, E, T, F, E, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, E, E, F, T, E, F] [([E, T, T, F, E, F, E, T, E, E, F, T, E, F], [E, T, T, F, E, F, E, T, E, E, F, T, F, E]), ([T, E, E, F, T, F, E, T, E, E, F, T, E, F], [T, E, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, E, T, F, E, F, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, E, F, T, E, F]), ([T, E, T, F, E, F, E, T, E, E, F, E, T, F], [T, F, T, E, E, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3077 (And.intro z_4896 (And.intro z_6078 (And.intro z_6080 trivial))))

theorem z_6082 : le (tf [T, E, T, F, E, E, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, E, T, F, E, E, F] [([E, T, T, F, E, E, F, T, E, T, F, E, E, F], [E, T, T, F, E, E, F, T, E, T, F, E, F, E]), ([T, E, E, F, T, E, F, T, E, T, F, E, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, T, F, E, E, F, E, T, T, F, E, E, F], [T, E, T, F, E, F, E, E, T, T, F, E, E, F]), ([T, E, T, F, E, E, F, T, E, E, F, T, E, F], [T, E, T, F, E, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3078 (And.intro z_5864 (And.intro z_6079 (And.intro z_6081 trivial))))

theorem z_6083 : le (tf [T, F, T, E, E, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, F, E, E, E, F, E, T, F] [([T, F, E, T, E, T, F, E, E, E, F, E, T, F], [T, F, E, T, E, T, F, E, E, F, E, E, T, F]), ([T, F, T, E, E, E, F, T, E, E, F, E, T, F], [T, F, T, E, E, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4611 (And.intro z_6080 trivial))

theorem z_6084 : le (tf [T, E, T, F, E, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, E, F, T, E, F] [([E, T, T, F, E, T, F, E, E, E, F, T, E, F], [E, T, T, F, E, T, F, E, E, E, F, T, F, E]), ([T, E, E, F, T, T, F, E, E, E, F, T, E, F], [T, E, F, E, T, T, F, E, E, E, F, T, E, F]), ([T, E, T, F, E, E, F, T, E, E, F, T, E, F], [T, E, T, F, E, F, E, T, E, E, F, T, E, F]), ([T, E, T, F, E, T, F, E, E, E, F, E, T, F], [T, F, T, E, E, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3080 (And.intro z_4901 (And.intro z_6081 (And.intro z_6083 trivial))))

theorem z_6085 : le (tf [T, F, F, E, T, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, T, E, E, F, E, T, F] [([T, F, F, E, E, T, E, T, E, E, F, E, T, F], [T, F, F, E, E, T, E, T, E, F, E, E, T, F]), ([T, F, F, E, T, E, E, E, T, E, F, E, T, F], [T, F, F, E, T, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6036 (And.intro z_5732 trivial))

theorem z_6086 : le (tf [T, F, F, T, E, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, T, E, F, E, T, F] [([T, F, F, E, T, E, E, E, T, E, F, E, T, F], [T, F, F, E, T, E, E, E, T, F, E, E, T, F]), ([T, F, F, T, E, E, E, E, E, T, F, E, T, F], [T, F, F, T, E, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5732 (And.intro z_5717 trivial))

theorem z_6087 : le (tf [T, F, F, T, E, E, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, T, E, E, E, F, T, F] [([T, F, F, E, T, E, E, T, E, E, E, F, T, F], [T, F, F, E, T, E, E, T, E, E, F, E, T, F]), ([T, F, F, T, E, E, E, E, T, E, E, F, T, F], [T, F, F, T, E, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6085 (And.intro z_6086 trivial))

theorem z_6088 : le (tf [T, F, T, E, F, E, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, T, E, E, E, F, T, F] [([T, F, E, T, F, E, E, T, E, E, E, F, T, F], [T, F, F, T, E, E, E, T, E, E, E, F, T, F]), ([T, F, T, E, F, E, E, E, T, E, E, F, T, F], [T, F, T, E, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6087 (And.intro z_6077 trivial))

theorem z_6089 : le (tf [T, E, T, F, F, E, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, E, T, F, E, F] [([E, T, T, F, F, E, E, T, E, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, E, T, F, F, E]), ([T, E, T, F, F, E, E, E, T, E, T, F, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F]), ([T, E, T, F, F, E, E, T, E, E, E, F, T, F], [T, F, T, E, F, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3081 (And.intro z_5709 (And.intro z_6088 trivial)))

theorem z_6090 : le (tf [T, F, F, E, E, F, T, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, T, E, F, E, T] [([T, F, F, E, E, F, E, T, E, T, E, F, E, T], [T, F, F, E, E, F, E, T, E, T, F, E, E, T]), ([T, F, F, E, E, F, T, E, E, E, T, F, E, T], [T, F, F, E, E, F, T, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5661 (And.intro z_5641 trivial))

theorem z_6091 : le (tf [T, F, F, E, E, F, T, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, T, E, E, E, F, T] [([T, F, F, E, E, F, E, T, T, E, E, E, F, T], [T, F, F, E, E, F, E, T, T, E, E, F, E, T]), ([T, F, F, E, E, F, T, E, E, T, E, E, F, T], [T, F, F, E, E, F, T, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5662 (And.intro z_6090 trivial))

theorem z_6092 : le (tf [T, F, F, E, E, T, E, F, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, E, E, E, F, T] [([T, F, F, E, E, E, T, F, T, E, E, E, F, T], [T, F, F, E, E, F, T, E, T, E, E, E, F, T]), ([T, F, F, E, E, T, E, F, E, T, E, E, F, T], [T, F, F, E, E, T, F, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6091 (And.intro z_5689 trivial))

theorem z_6093 : le (tf [T, F, F, E, T, E, E, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, E, T, F, E, E, F, T] [([T, F, F, E, E, T, E, E, T, F, E, E, F, T], [T, F, F, E, E, T, E, F, T, E, E, E, F, T]), ([T, F, F, E, T, E, E, E, E, F, T, E, F, T], [T, F, F, E, T, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6092 (And.intro z_5685 trivial))

theorem z_6094 : le (tf [T, F, F, T, E, E, E, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, T, E, F, E, F, T] [([T, F, F, E, T, E, E, E, T, E, F, E, F, T], [T, F, F, E, T, E, E, E, T, F, E, E, F, T]), ([T, F, F, T, E, E, E, E, E, T, F, E, F, T], [T, F, F, T, E, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6093 (And.intro z_5691 trivial))

theorem z_6095 : le (tf [T, F, T, E, F, E, E, E, T, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, T, E, F, E, F, T] [([T, F, E, T, F, E, E, E, T, E, F, E, F, T], [T, F, F, T, E, E, E, E, T, E, F, E, F, T]), ([T, F, T, E, F, E, E, E, E, T, F, E, F, T], [T, F, T, E, F, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6094 (And.intro z_5692 trivial))

theorem z_6096 : le (tf [T, E, T, F, F, E, E, E, T, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, E, F, T, F, E] [([E, T, T, F, F, E, E, E, T, E, F, T, F, E], [E, T, T, F, F, E, E, E, T, F, E, T, F, E]), ([T, E, T, F, F, E, E, E, E, T, F, T, F, E], [T, E, T, F, F, E, E, E, F, T, E, T, F, E]), ([T, E, T, F, F, E, E, E, T, E, F, E, F, T], [T, F, T, E, F, E, E, E, T, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 (And.intro z_5693 (And.intro z_6095 trivial)))

theorem z_6097 : le (tf [E, T, T, F, F, E, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6098 : le (tf [E, T, T, F, F, E, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, F, E, T, E, T, F] [([E, T, T, F, F, E, E, E, F, E, E, T, T, F], [E, T, T, F, F, E, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6097 trivial)

theorem z_6099 : le (tf [E, T, T, F, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, F, E, E, T, F] [([E, T, T, F, F, E, E, E, E, F, T, E, T, F], [E, T, T, F, F, E, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6098 trivial)

theorem z_6100 : le (tf [E, T, T, F, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, F, E, T, F] [([E, T, T, F, F, E, E, E, T, E, F, E, T, F], [E, T, T, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6099 trivial)

theorem z_6101 : le (tf [E, T, T, F, F, F, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, F, E, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6102 : le (tf [T, E, T, F, F, E, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, F, E, E, E, E, T, T, F] [([E, T, T, F, F, E, F, E, E, E, E, T, T, F], [E, T, T, F, F, F, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6101 trivial)

theorem z_6103 : le (tf [T, E, T, F, F, E, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, F, E, E, T, E, T, F] [([E, T, T, F, F, E, E, F, E, E, T, E, T, F], [E, T, T, F, F, E, E, F, E, E, T, F, T, E]), ([T, E, T, F, F, E, E, F, E, E, E, T, T, F], [T, E, T, F, F, E, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2918 (And.intro z_6102 trivial))

theorem z_6104 : le (tf [T, E, T, F, F, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, T, E, E, T, F] [([E, T, T, F, F, E, E, E, F, T, E, E, T, F], [E, T, T, F, F, E, E, E, F, T, E, F, T, E]), ([T, E, T, F, F, E, E, E, F, E, T, E, T, F], [T, E, T, F, F, E, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2919 (And.intro z_6103 trivial))

theorem z_6105 : le (tf [T, E, T, F, F, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, E, F, E, T, F] [([E, T, T, F, F, E, E, E, T, E, F, E, T, F], [E, T, T, F, F, E, E, E, T, F, E, E, T, F]), ([T, E, T, F, F, E, E, E, E, T, F, E, T, F], [T, E, T, F, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6099 (And.intro z_6104 trivial))

theorem z_6106 : le (tf [T, E, T, F, F, E, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, E, E, E, F, T, F] [([E, T, T, F, F, E, E, T, E, E, E, F, T, F], [E, T, T, F, F, E, E, T, E, E, F, E, T, F]), ([T, E, T, F, F, E, E, E, T, E, E, F, T, F], [T, E, T, F, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6100 (And.intro z_6105 trivial))

theorem z_6107 : le (tf [E, T, T, F, F, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, F, T, E, E, F] [([E, T, T, F, F, E, T, E, E, F, T, E, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F, E]), ([E, T, T, F, F, T, E, E, E, F, E, T, E, F], [E, T, T, F, F, T, E, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3057 (And.intro z_2946 trivial))

theorem z_6108 : le (tf [T, F, E, T, F, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, E, E, E, E, F, E, T, F] [([E, F, T, T, F, T, E, E, E, E, F, E, T, F], [E, F, T, T, F, T, E, E, E, F, E, E, T, F]), ([T, F, E, T, F, E, T, E, E, E, F, E, T, F], [T, F, E, T, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4593 (And.intro z_6038 trivial))

theorem z_6109 : le (tf [T, F, T, E, F, T, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, T, E, E, E, E, E, F, T, F] [([T, F, E, T, F, T, E, E, E, E, E, F, T, F], [T, F, E, T, F, T, E, E, E, E, F, E, T, F]), ([T, F, T, E, F, E, T, E, E, E, E, F, T, F], [T, F, T, E, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6108 (And.intro z_6039 trivial))

theorem z_6110 : le (tf [T, E, T, F, F, T, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, E, E, T, F, E, F] [([E, T, T, F, F, T, E, E, E, E, T, F, E, F], [E, T, T, F, F, T, E, E, E, F, T, E, E, F]), ([T, E, T, F, F, E, T, E, E, E, T, F, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, E, T, F, F, T, E, E, E, E, E, F, T, F], [T, F, T, E, F, T, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6107 (And.intro z_5985 (And.intro z_6109 trivial)))

theorem z_6111 : le (tf [E, T, T, F, F, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, F, E, E, T, F] [([E, T, T, F, F, E, E, T, E, F, E, E, T, F], [E, T, T, F, F, E, E, T, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2904 trivial)

theorem z_6112 : le (tf [E, T, T, F, F, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, F, E, T, F] [([E, T, T, F, F, E, T, E, E, E, F, E, T, F], [E, T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6111 trivial)

theorem z_6113 : le (tf [T, E, T, F, F, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, E, F, E, T, F] [([E, T, T, F, F, E, T, E, E, E, F, E, T, F], [E, T, T, F, F, E, T, E, E, F, E, E, T, F]), ([T, E, T, F, F, E, E, T, E, E, F, E, T, F], [T, E, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6111 (And.intro z_5837 trivial))

theorem z_6114 : le (tf [T, E, T, F, F, T, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, E, E, E, F, T, F] [([E, T, T, F, F, T, E, E, E, E, E, F, T, F], [E, T, T, F, F, T, E, E, E, E, F, E, T, F]), ([T, E, T, F, F, E, T, E, E, E, E, F, T, F], [T, E, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6112 (And.intro z_6113 trivial))

theorem z_6115 : le (tf [T, E, E, F, T, E, T, F, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, T, E, E, F, E, F] [([E, T, E, F, T, E, T, F, T, E, E, F, E, F], [E, T, E, F, T, E, T, F, T, E, E, F, F, E]), ([T, E, E, F, E, T, T, F, T, E, E, F, E, F], [T, E, E, F, E, T, T, F, T, E, F, E, E, F]), ([T, E, E, F, T, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, E, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3150 (And.intro z_4819 (And.intro z_4140 trivial)))

theorem z_6116 : le (tf [T, E, E, F, T, E, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, E, E, T, F, E, F] [([E, T, E, F, T, E, T, F, E, E, T, F, E, F], [E, T, E, F, T, E, T, F, E, E, T, F, F, E]), ([T, E, E, F, E, T, T, F, E, E, T, F, E, F], [T, E, E, F, E, T, T, F, E, F, T, E, E, F]), ([T, E, E, F, T, E, E, F, T, E, T, F, E, F], [T, E, E, F, T, E, F, E, T, E, T, F, E, F]), ([T, E, E, F, T, E, T, F, E, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3540 (And.intro z_5015 (And.intro z_5284 (And.intro z_5313 trivial))))

theorem z_6117 : le (tf [T, E, F, E, T, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, F, E, E, F, T, F] [([E, T, F, E, T, T, E, E, F, E, E, F, T, F], [E, T, F, E, T, T, E, F, E, E, E, F, T, F]), ([T, E, F, E, T, E, T, E, F, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5473 (And.intro z_5313 trivial))

theorem z_6118 : le (tf [T, E, E, F, T, T, E, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, E, F, E, T, F, E, F] [([E, T, E, F, T, T, E, E, F, E, T, F, E, F], [E, T, E, F, T, T, E, E, F, E, T, F, F, E]), ([T, E, E, F, T, E, T, E, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F]), ([T, E, E, F, T, T, E, E, F, E, E, F, T, F], [T, E, F, E, T, T, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3334 (And.intro z_6116 (And.intro z_6117 trivial)))

theorem z_6119 : le (tf [T, E, E, F, T, T, E, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, E, T, F, E, F, E, F] [([E, T, E, F, T, T, E, E, T, F, E, F, E, F], [E, T, E, F, T, T, E, E, T, F, E, F, F, E]), ([T, E, E, F, T, E, T, E, T, F, E, F, E, F], [T, E, E, F, T, E, T, F, T, E, E, F, E, F]), ([T, E, E, F, T, T, E, E, E, F, T, F, E, F], [T, E, E, F, T, T, E, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3175 (And.intro z_6115 (And.intro z_6118 trivial)))

theorem z_6120 : le (tf [E, T, F, E, T, F, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, F, T, E, E, F] [([E, E, F, T, T, F, E, E, T, F, T, E, E, F], [E, E, F, T, T, F, E, E, T, F, T, E, F, E]), ([E, T, F, E, E, F, T, E, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, F, E]), ([E, T, F, E, T, F, E, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2722 (And.intro z_3157 (And.intro z_2507 trivial)))

theorem z_6121 : le (tf [E, T, F, E, T, F, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, T, E, F, E, F] [([E, E, F, T, T, F, E, E, T, T, E, F, E, F], [E, E, F, T, T, F, E, E, T, T, E, F, F, E]), ([E, T, F, E, E, F, T, E, T, T, E, F, E, F], [E, T, F, E, E, F, T, E, T, T, E, F, F, E]), ([E, T, F, E, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3179 (And.intro z_3300 (And.intro z_6120 trivial)))

theorem z_6122 : le (tf [F, E, T, E, E, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, F, T, E, E, F] [([F, E, E, T, E, F, E, T, T, F, T, E, E, F], [F, E, E, T, E, F, E, T, T, F, T, E, F, E]), ([F, E, T, E, E, F, E, T, T, F, E, T, E, F], [F, E, T, E, F, E, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3176 (And.intro z_3900 trivial))

theorem z_6123 : le (tf [F, E, T, E, E, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, T, E, F, E, F] [([F, E, E, T, E, F, E, T, T, T, E, F, E, F], [F, E, E, T, E, F, E, T, T, T, E, F, F, E]), ([F, E, T, E, E, F, E, T, T, E, T, F, E, F], [F, E, T, E, E, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3177 (And.intro z_6122 trivial))

theorem z_6124 : le (tf [T, F, E, E, E, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, T, E, E, F] [([E, F, T, E, E, F, E, T, T, F, T, E, E, F], [F, E, T, E, E, F, E, T, T, F, T, E, E, F]), ([T, F, E, E, E, F, E, T, T, F, E, T, E, F], [T, F, E, E, F, E, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6122 (And.intro z_4906 trivial))

theorem z_6125 : le (tf [T, F, E, E, E, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, T, E, F, E, F] [([E, F, T, E, E, F, E, T, T, T, E, F, E, F], [F, E, T, E, E, F, E, T, T, T, E, F, E, F]), ([T, F, E, E, E, F, E, T, T, E, T, F, E, F], [T, F, E, E, E, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6123 (And.intro z_6124 trivial))

theorem z_6126 : le (tf [T, E, F, E, E, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, F, T, E, E, F] [([E, T, F, E, E, F, T, E, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, F, E]), ([T, E, F, E, E, F, E, T, T, F, T, E, E, F], [T, F, E, E, E, F, E, T, T, F, T, E, E, F]), ([T, E, F, E, E, F, T, E, T, F, E, T, E, F], [T, F, E, E, E, F, T, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3157 (And.intro z_6124 (And.intro z_4908 trivial)))

theorem z_6127 : le (tf [T, E, F, E, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, T, E, F, E, F] [([E, T, F, E, E, F, T, E, T, T, E, F, E, F], [E, T, F, E, E, F, T, E, T, T, E, F, F, E]), ([T, E, F, E, E, F, E, T, T, T, E, F, E, F], [T, F, E, E, E, F, E, T, T, T, E, F, E, F]), ([T, E, F, E, E, F, T, E, T, E, T, F, E, F], [T, E, F, E, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3300 (And.intro z_6125 (And.intro z_6126 trivial)))

theorem z_6128 : le (tf [T, E, E, F, T, F, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, F, T, E, E, F] [([E, T, E, F, T, F, E, E, T, F, T, E, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F]), ([T, E, E, F, E, F, T, E, T, F, T, E, E, F], [T, E, F, E, E, F, T, E, T, F, T, E, E, F]), ([T, E, E, F, T, F, E, E, T, F, E, T, E, F], [T, E, F, E, T, F, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6120 (And.intro z_6126 (And.intro z_4911 trivial)))

theorem z_6129 : le (tf [T, E, E, F, T, F, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, T, E, F, E, F] [([E, T, E, F, T, F, E, E, T, T, E, F, E, F], [E, T, F, E, T, F, E, E, T, T, E, F, E, F]), ([T, E, E, F, E, F, T, E, T, T, E, F, E, F], [T, E, F, E, E, F, T, E, T, T, E, F, E, F]), ([T, E, E, F, T, F, E, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6121 (And.intro z_6127 (And.intro z_6128 trivial)))

theorem z_6130 : le (tf [T, E, T, F, F, E, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, T, T, F, E, F] [([E, T, T, F, F, E, E, E, E, T, T, F, E, F], [E, T, T, F, F, E, E, E, E, T, T, F, F, E]), ([T, E, T, F, F, E, E, E, E, T, E, F, T, F], [T, F, T, E, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3182 (And.intro z_5491 trivial))

theorem z_6131 : le (tf [T, E, T, F, E, F, E, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, T, E, T, F, E, F] [([E, T, T, F, E, F, E, E, T, E, T, F, E, F], [E, T, T, F, E, F, E, E, T, E, T, F, F, E]), ([T, E, E, F, T, F, E, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F]), ([T, E, T, F, E, F, E, E, E, T, T, F, E, F], [T, E, T, F, F, E, E, E, E, T, T, F, E, F]), ([T, E, T, F, E, F, E, E, T, E, E, F, T, F], [T, F, T, E, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3183 (And.intro z_6128 (And.intro z_6130 (And.intro z_5492 trivial))))

theorem z_6132 : le (tf [T, E, T, F, E, E, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, T, T, E, F, E, F] [([E, T, T, F, E, E, F, E, T, T, E, F, E, F], [E, T, T, F, E, E, F, E, T, T, E, F, F, E]), ([T, E, E, F, T, E, F, E, T, T, E, F, E, F], [T, E, E, F, T, F, E, E, T, T, E, F, E, F]), ([T, E, T, F, E, E, F, E, T, E, T, F, E, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3184 (And.intro z_6129 (And.intro z_6131 trivial)))

theorem z_6133 : le (tf [F, E, E, F, T, T, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, E, E, E, F, E, T, F] [([F, E, E, F, T, T, E, T, E, E, F, E, T, F], [F, E, E, F, T, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4129 trivial)

theorem z_6134 : le (tf [E, F, T, F, E, T, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, E, E, E, F, E, T, F] [([E, F, E, F, T, T, T, E, E, E, F, E, T, F], [F, E, E, F, T, T, T, E, E, E, F, E, T, F]), ([E, F, T, F, E, T, E, T, E, E, F, E, T, F], [E, F, T, F, E, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6133 (And.intro z_4134 trivial))

theorem z_6135 : le (tf [E, F, T, T, F, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, E, E, E, F, E, T, F] [([E, F, T, E, F, T, T, E, E, E, F, E, T, F], [E, F, T, F, E, T, T, E, E, E, F, E, T, F]), ([E, F, T, T, F, E, E, T, E, E, F, E, T, F], [E, F, T, T, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6134 (And.intro z_4596 trivial))

theorem z_6136 : le (tf [T, F, F, E, E, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, T, E, E, F, E, T, F] [([T, F, F, E, E, E, T, E, T, E, F, E, T, F], [T, F, F, E, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4604 trivial)

theorem z_6137 : le (tf [T, F, F, E, E, T, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, T, E, F, E, T, F] [([T, F, F, E, E, E, T, E, T, E, F, E, T, F], [T, F, F, E, E, E, T, E, T, F, E, E, T, F]), ([T, F, F, E, E, T, E, E, E, T, F, E, T, F], [T, F, F, E, E, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4604 (And.intro z_4891 trivial))

theorem z_6138 : le (tf [T, F, F, E, E, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, T, E, E, E, F, T, F] [([T, F, F, E, E, E, T, T, E, E, E, F, T, F], [T, F, F, E, E, E, T, T, E, E, F, E, T, F]), ([T, F, F, E, E, T, E, E, T, E, E, F, T, F], [T, F, F, E, E, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6136 (And.intro z_6137 trivial))

theorem z_6139 : le (tf [T, F, E, F, E, T, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, E, E, E, E, F, T, F] [([E, F, T, F, E, T, T, E, E, E, E, F, T, F], [E, F, T, F, E, T, T, E, E, E, F, E, T, F]), ([T, F, E, F, E, T, E, T, E, E, E, F, T, F], [T, F, F, E, E, T, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6134 (And.intro z_6138 trivial))

theorem z_6140 : le (tf [T, F, E, T, F, E, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, E, E, E, E, F, T, F] [([E, F, T, T, F, E, T, E, E, E, E, F, T, F], [E, F, T, T, F, E, T, E, E, E, F, E, T, F]), ([T, F, E, E, F, T, T, E, E, E, E, F, T, F], [T, F, E, F, E, T, T, E, E, E, E, F, T, F]), ([T, F, E, T, F, E, E, T, E, E, E, F, T, F], [T, F, F, T, E, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6135 (And.intro z_6139 (And.intro z_6087 trivial)))

theorem z_6141 : le (tf [T, F, T, E, E, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, T, E, E, E, E, F, T, F] [([T, F, E, T, E, F, T, E, E, E, E, F, T, F], [T, F, E, T, F, E, T, E, E, E, E, F, T, F]), ([T, F, T, E, E, F, E, T, E, E, E, F, T, F], [T, F, T, E, F, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6140 (And.intro z_6088 trivial))

theorem z_6142 : le (tf [T, E, T, F, E, F, T, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, E, T, F, E, F] [([E, T, T, F, E, F, T, E, E, E, T, F, E, F], [E, T, T, F, E, F, T, E, E, E, T, F, F, E]), ([T, E, E, F, T, F, T, E, E, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, F, T, E, E, F]), ([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F]), ([T, E, T, F, E, F, T, E, E, E, E, F, T, F], [T, F, T, E, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3185 (And.intro z_6048 (And.intro z_6089 (And.intro z_6141 trivial))))

theorem z_6143 : le (tf [T, E, T, F, E, E, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, T, E, F, E, F] [([E, T, T, F, E, E, T, F, E, T, E, F, E, F], [E, T, T, F, E, E, T, F, E, T, E, F, F, E]), ([T, E, E, F, T, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, E, T, F, E, T, F, E, E, F]), ([T, E, T, F, E, E, E, F, T, T, E, F, E, F], [T, E, T, F, E, E, F, E, T, T, E, F, E, F]), ([T, E, T, F, E, E, T, F, E, E, T, F, E, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3186 (And.intro z_4140 (And.intro z_6132 (And.intro z_6142 trivial))))

theorem z_6144 : le (tf [E, T, F, E, T, F, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, T, F, E, F] [([E, E, F, T, T, F, E, T, E, E, T, F, E, F], [E, E, F, T, T, F, E, T, E, E, T, F, F, E]), ([E, T, F, E, E, F, T, T, E, E, T, F, E, F], [E, T, F, E, E, F, T, T, E, E, T, F, F, E]), ([E, T, F, E, T, F, E, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F]), ([E, T, F, E, T, F, E, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3162 (And.intro z_3405 (And.intro z_6120 (And.intro z_5305 trivial))))

theorem z_6145 : le (tf [T, F, E, E, E, F, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, T, E, E, E, F, T, F] [([E, F, T, E, E, F, T, T, E, E, E, F, T, F], [E, F, T, E, F, E, T, T, E, E, E, F, T, F]), ([T, F, E, E, E, F, T, E, T, E, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5384 (And.intro z_4144 trivial))

theorem z_6146 : le (tf [T, E, F, E, E, F, T, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, E, E, T, F, E, F] [([E, T, F, E, E, F, T, T, E, E, T, F, E, F], [E, T, F, E, E, F, T, T, E, E, T, F, F, E]), ([T, E, F, E, E, F, T, E, T, E, T, F, E, F], [T, E, F, E, E, F, T, E, T, F, T, E, E, F]), ([T, E, F, E, E, F, T, T, E, E, E, F, T, F], [T, F, E, E, E, F, T, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3405 (And.intro z_6126 (And.intro z_6145 trivial)))

theorem z_6147 : le (tf [T, F, E, E, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, E, E, F, T, F] [([E, F, T, E, T, F, E, E, T, E, E, F, T, F], [E, F, T, E, T, F, E, E, T, E, F, E, T, F]), ([T, F, E, E, E, F, T, E, T, E, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F]), ([T, F, E, E, T, F, E, E, E, T, E, F, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4108 (And.intro z_4144 (And.intro z_4117 trivial)))

theorem z_6148 : le (tf [T, E, F, E, T, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, T, E, E, E, F, T, F] [([E, T, F, E, T, F, E, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, E, T, F]), ([T, E, F, E, E, F, T, T, E, E, E, F, T, F], [T, F, E, E, E, F, T, T, E, E, E, F, T, F]), ([T, E, F, E, T, F, E, E, T, E, E, F, T, F], [T, F, E, E, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5305 (And.intro z_6145 (And.intro z_6147 trivial)))

theorem z_6149 : le (tf [T, E, E, F, T, F, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, E, T, F, E, F] [([E, T, E, F, T, F, E, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F]), ([T, E, E, F, E, F, T, T, E, E, T, F, E, F], [T, E, F, E, E, F, T, T, E, E, T, F, E, F]), ([T, E, E, F, T, F, E, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F]), ([T, E, E, F, T, F, E, T, E, E, E, F, T, F], [T, E, F, E, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6144 (And.intro z_6146 (And.intro z_6128 (And.intro z_6148 trivial))))

theorem z_6150 : le (tf [T, E, T, F, E, E, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, E, E, T, F, E, F] [([E, T, T, F, E, E, F, T, E, E, T, F, E, F], [E, T, T, F, E, E, F, T, E, E, T, F, F, E]), ([T, E, E, F, T, E, F, T, E, E, T, F, E, F], [T, E, E, F, T, F, E, T, E, E, T, F, E, F]), ([T, E, T, F, E, E, F, E, T, E, T, F, E, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F]), ([T, E, T, F, E, E, F, T, E, E, E, F, T, F], [T, F, T, E, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3187 (And.intro z_6149 (And.intro z_6131 (And.intro z_5493 trivial))))

theorem z_6151 : le (tf [T, E, T, F, E, E, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, F, E, T, F, E, F] [([E, T, T, F, E, E, T, E, F, E, T, F, E, F], [E, T, T, F, E, E, T, E, F, E, T, F, F, E]), ([T, E, E, F, T, E, T, E, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F]), ([T, E, T, F, E, E, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, F, E, E, F, T, F], [T, F, T, E, E, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3188 (And.intro z_6116 (And.intro z_6150 (And.intro z_5494 trivial))))

theorem z_6152 : le (tf [T, E, T, F, E, T, E, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, E, F, T, F, E, F] [([E, T, T, F, E, T, E, E, E, F, T, F, E, F], [E, T, T, F, E, T, E, E, E, F, T, F, F, E]), ([T, E, E, F, T, T, E, E, E, F, T, F, E, F], [T, E, E, F, T, T, E, E, F, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, E, F, T, F, E, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F]), ([T, E, T, F, E, T, E, E, E, F, E, F, T, F], [T, F, T, E, E, T, E, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3189 (And.intro z_6118 (And.intro z_6151 (And.intro z_5495 trivial))))

theorem z_6153 : le (tf [T, E, E, F, T, F, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, T, E, F, E, F] [([E, T, E, F, T, F, T, E, E, T, E, F, E, F], [E, T, E, F, T, F, T, E, E, T, E, F, F, E]), ([T, E, E, F, T, F, E, T, E, T, E, F, E, F], [T, E, E, F, T, F, E, T, E, T, F, E, E, F]), ([T, E, E, F, T, F, T, E, E, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3190 (And.intro z_5864 (And.intro z_6048 trivial)))

theorem z_6154 : le (tf [E, F, E, T, T, F, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, E, F, T, E, F] [([E, F, E, T, T, F, E, T, E, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, E, F, T, F, E]), ([E, F, E, T, T, F, T, E, E, E, F, E, T, F], [F, E, E, T, T, F, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2462 (And.intro z_4127 trivial))

theorem z_6155 : le (tf [E, T, F, E, T, F, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, E, F, T, E, F] [([E, E, F, T, T, F, T, E, E, E, F, T, E, F], [E, F, E, T, T, F, T, E, E, E, F, T, E, F]), ([E, T, F, E, T, F, E, T, E, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, E, F, T, F, E]), ([E, T, F, E, T, F, T, E, E, E, F, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6154 (And.intro z_3027 (And.intro z_4259 trivial)))

theorem z_6156 : le (tf [E, T, E, F, T, F, T, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, F, T, E, E, T, F, E, E, F] [([E, E, T, F, T, F, T, E, E, T, F, E, E, F], [E, E, T, F, T, F, T, E, E, T, F, E, F, E]), ([E, T, E, F, T, F, E, T, E, T, F, E, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F]), ([E, T, E, F, T, F, T, E, E, E, F, T, E, F], [E, T, F, E, T, F, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_960 (And.intro z_5862 (And.intro z_6155 trivial)))

theorem z_6157 : le (tf [T, E, F, E, T, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, E, F, E, T, F] [([E, T, F, E, T, F, T, E, E, E, F, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F]), ([T, E, F, E, T, F, E, T, E, E, F, E, T, F], [T, F, E, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4259 (And.intro z_4895 trivial))

theorem z_6158 : le (tf [T, E, E, F, T, F, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, E, F, T, E, F] [([E, T, E, F, T, F, T, E, E, E, F, T, E, F], [E, T, F, E, T, F, T, E, E, E, F, T, E, F]), ([T, E, E, F, T, F, E, T, E, E, F, T, E, F], [T, E, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, E, E, F, T, F, T, E, E, E, F, E, T, F], [T, E, F, E, T, F, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6155 (And.intro z_4896 (And.intro z_6157 trivial)))

theorem z_6159 : le (tf [E, E, F, T, T, F, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, T, E, E, T, E, F, E, F] [([E, E, F, T, T, F, E, T, E, T, E, F, E, F], [E, E, F, T, T, F, E, T, E, T, F, E, E, F]), ([E, E, F, T, T, F, T, E, E, E, T, F, E, F], [E, E, F, T, T, F, T, E, E, E, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5913 (And.intro z_3263 trivial))

theorem z_6160 : le (tf [E, E, F, T, T, F, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, T, E, E, F, T, E, E, F] [([E, E, F, T, T, F, E, T, E, F, T, E, E, F], [E, E, F, T, T, F, E, T, F, E, T, E, E, F]), ([E, E, F, T, T, F, T, E, E, F, E, T, E, F], [E, E, F, T, T, F, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4752 (And.intro z_2652 trivial))

theorem z_6161 : le (tf [F, E, E, T, E, F, E, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, T, F, E, E, F] [([F, E, E, E, T, F, E, T, T, T, F, E, E, F], [F, E, E, E, T, F, E, T, T, T, F, E, F, E]), ([F, E, E, T, E, F, E, T, T, E, F, T, E, F], [F, E, E, T, E, F, E, T, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_998 (And.intro z_1069 trivial))

theorem z_6162 : le (tf [E, F, E, T, E, F, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, E, T, T, F, E, E, F] [([E, F, E, E, T, F, T, E, T, T, F, E, E, F], [E, F, E, E, T, F, T, E, T, T, F, E, F, E]), ([E, F, E, T, E, F, E, T, T, T, F, E, E, F], [F, E, E, T, E, F, E, T, T, T, F, E, E, F]), ([E, F, E, T, E, F, T, E, T, E, F, T, E, F], [E, F, E, T, E, F, T, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3093 (And.intro z_6161 (And.intro z_1357 trivial)))

theorem z_6163 : le (tf [F, T, E, E, F, E, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, T, F, E, E, T, F] [([F, E, T, E, F, E, E, T, T, F, E, E, T, F], [F, E, T, F, E, E, E, T, T, F, E, E, T, F]), ([F, T, E, E, F, E, E, T, E, F, T, E, T, F], [F, T, E, E, F, E, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3899 (And.intro z_2478 trivial))

theorem z_6164 : le (tf [F, T, E, E, E, F, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, T, F, E, T, E, F] [([F, E, T, E, E, F, E, T, T, F, E, T, E, F], [F, E, T, E, F, E, E, T, T, F, E, T, E, F]), ([F, T, E, E, E, F, E, T, E, F, T, T, E, F], [F, T, E, E, E, F, E, T, E, F, T, T, F, E]), ([F, T, E, E, E, F, E, T, T, F, E, E, T, F], [F, T, E, E, F, E, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3900 (And.intro z_1200 (And.intro z_6163 trivial)))

theorem z_6165 : le (tf [F, T, E, E, E, F, E, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, T, T, F, E, E, F] [([F, E, T, E, E, F, E, T, T, T, F, E, E, F], [F, E, T, E, F, E, E, T, T, T, F, E, E, F]), ([F, T, E, E, E, F, E, T, T, E, F, T, E, F], [F, T, E, E, E, F, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3901 (And.intro z_6164 trivial))

theorem z_6166 : le (tf [E, T, F, E, E, F, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, T, T, F, E, E, F] [([E, E, F, T, E, F, T, E, T, T, F, E, E, F], [E, F, E, T, E, F, T, E, T, T, F, E, E, F]), ([E, T, F, E, E, F, E, T, T, T, F, E, E, F], [F, T, E, E, E, F, E, T, T, T, F, E, E, F]), ([E, T, F, E, E, F, T, E, T, E, F, T, E, F], [E, T, F, E, E, F, T, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6162 (And.intro z_6165 (And.intro z_1364 trivial)))

theorem z_6167 : le (tf [E, F, E, T, T, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, E, F, T, E, F] [([E, F, E, T, E, F, T, E, T, E, F, T, E, F], [E, F, E, T, E, F, T, E, T, E, F, T, F, E]), ([E, F, E, T, T, F, E, E, E, T, F, T, E, F], [E, F, E, T, T, F, E, E, E, T, F, T, F, E]), ([E, F, E, T, T, F, E, E, T, E, F, E, T, F], [F, E, E, T, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1357 (And.intro z_1275 (And.intro z_4078 trivial)))

theorem z_6168 : le (tf [E, T, F, E, T, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, E, F, T, E, F] [([E, E, F, T, T, F, E, E, T, E, F, T, E, F], [E, F, E, T, T, F, E, E, T, E, F, T, E, F]), ([E, T, F, E, E, F, T, E, T, E, F, T, E, F], [E, T, F, E, E, F, T, E, T, E, F, T, F, E]), ([E, T, F, E, T, F, E, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, E, T, F, T, F, E]), ([E, T, F, E, T, F, E, E, T, E, F, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6167 (And.intro z_1364 (And.intro z_1290 (And.intro z_5304 trivial))))

theorem z_6169 : le (tf [E, T, E, F, T, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, F, E, E, T, T, F, E, E, F] [([E, E, T, F, T, F, E, E, T, T, F, E, E, F], [E, E, T, F, T, F, E, E, T, T, F, E, F, E]), ([E, T, E, F, E, F, T, E, T, T, F, E, E, F], [E, T, F, E, E, F, T, E, T, T, F, E, E, F]), ([E, T, E, F, T, F, E, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3106 (And.intro z_6166 (And.intro z_6168 trivial)))

theorem z_6170 : le (tf [T, E, F, E, E, F, E, T, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, T, T, F, E, E, F] [([E, T, F, E, E, F, E, T, T, T, F, E, E, F], [F, T, E, E, E, F, E, T, T, T, F, E, E, F]), ([T, E, F, E, E, F, E, T, T, E, F, T, E, F], [T, F, E, E, E, F, E, T, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6165 (And.intro z_3971 trivial))

theorem z_6171 : le (tf [T, E, F, E, E, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, E, F, T, E, F] [([E, T, F, E, E, F, T, E, T, E, F, T, E, F], [E, T, F, E, E, F, T, E, T, E, F, T, F, E]), ([T, E, F, E, E, F, E, T, T, E, F, T, E, F], [T, F, E, E, E, F, E, T, T, E, F, T, E, F]), ([T, E, F, E, E, F, T, E, E, T, F, T, E, F], [T, F, E, E, E, F, T, E, E, T, F, T, E, F]), ([T, E, F, E, E, F, T, E, T, E, F, E, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1364 (And.intro z_3971 (And.intro z_4143 (And.intro z_4144 trivial))))

theorem z_6172 : le (tf [T, E, E, F, E, F, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, E, T, T, F, E, E, F] [([E, T, E, F, E, F, T, E, T, T, F, E, E, F], [E, T, F, E, E, F, T, E, T, T, F, E, E, F]), ([T, E, E, F, E, F, E, T, T, T, F, E, E, F], [T, E, F, E, E, F, E, T, T, T, F, E, E, F]), ([T, E, E, F, E, F, T, E, T, E, F, T, E, F], [T, E, F, E, E, F, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6166 (And.intro z_6170 (And.intro z_6171 trivial)))

theorem z_6173 : le (tf [T, E, F, E, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, T, F, T, E, F] [([E, T, F, E, T, F, E, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, E, T, F, T, F, E]), ([T, E, F, E, E, F, T, E, E, T, F, T, E, F], [T, F, E, E, E, F, T, E, E, T, F, T, E, F]), ([T, E, F, E, T, F, E, E, E, T, F, E, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1290 (And.intro z_4143 (And.intro z_4117 trivial)))

theorem z_6174 : le (tf [T, E, F, E, T, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, E, F, E, T, F] [([E, T, F, E, T, F, E, E, T, E, F, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, E, T, F]), ([T, E, F, E, E, F, T, E, T, E, F, E, T, F], [T, F, E, E, E, F, T, E, T, E, F, E, T, F]), ([T, E, F, E, T, F, E, E, E, T, F, E, T, F], [T, F, E, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5304 (And.intro z_4144 (And.intro z_4117 trivial)))

theorem z_6175 : le (tf [T, E, E, F, T, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, E, F, T, E, F] [([E, T, E, F, T, F, E, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, E, T, E, F, T, E, F]), ([T, E, E, F, E, F, T, E, T, E, F, T, E, F], [T, E, F, E, E, F, T, E, T, E, F, T, E, F]), ([T, E, E, F, T, F, E, E, E, T, F, T, E, F], [T, E, F, E, T, F, E, E, E, T, F, T, E, F]), ([T, E, E, F, T, F, E, E, T, E, F, E, T, F], [T, E, F, E, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6168 (And.intro z_6171 (And.intro z_6173 (And.intro z_6174 trivial))))

theorem z_6176 : le (tf [F, F, E, E, E, E, T, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, T, T, F, T, E, E, F] [([F, F, E, E, E, E, T, T, T, F, E, T, E, F], [F, F, E, E, E, E, T, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_45 trivial)

theorem z_6177 : le (tf [F, F, E, E, E, E, T, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, T, T, T, E, F, E, F] [([F, F, E, E, E, E, T, T, T, E, T, F, E, F], [F, F, E, E, E, E, T, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6176 trivial)

theorem z_6178 : le (tf [F, E, F, E, E, T, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, T, T, F, T, E, E, F] [([F, E, F, E, E, E, T, T, T, F, T, E, E, F], [F, F, E, E, E, E, T, T, T, F, T, E, E, F]), ([F, E, F, E, E, T, E, T, T, F, E, T, E, F], [F, E, F, E, E, T, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6176 (And.intro z_117 trivial))

theorem z_6179 : le (tf [F, E, F, E, E, T, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, T, T, T, E, F, E, F] [([F, E, F, E, E, E, T, T, T, T, E, F, E, F], [F, F, E, E, E, E, T, T, T, T, E, F, E, F]), ([F, E, F, E, E, T, E, T, T, E, T, F, E, F], [F, E, F, E, E, T, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6177 (And.intro z_6178 trivial))

theorem z_6180 : le (tf [F, E, E, F, T, E, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, T, F, T, E, E, F] [([F, E, E, F, E, T, E, T, T, F, T, E, E, F], [F, E, F, E, E, T, E, T, T, F, T, E, E, F]), ([F, E, E, F, T, E, E, T, T, F, E, T, E, F], [F, E, E, F, T, E, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6178 (And.intro z_134 trivial))

theorem z_6181 : le (tf [F, E, E, F, T, E, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, T, T, E, F, E, F] [([F, E, E, F, E, T, E, T, T, T, E, F, E, F], [F, E, F, E, E, T, E, T, T, T, E, F, E, F]), ([F, E, E, F, T, E, E, T, T, E, T, F, E, F], [F, E, E, F, T, E, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6179 (And.intro z_6180 trivial))

theorem z_6182 : le (tf [F, E, E, E, T, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, F, T, E, E, F] [([F, E, E, E, T, F, E, T, T, F, T, E, E, F], [F, E, E, F, T, E, E, T, T, F, T, E, E, F]), ([F, E, E, E, T, F, T, E, T, F, E, T, E, F], [F, E, E, E, T, F, T, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6180 (And.intro z_144 trivial))

theorem z_6183 : le (tf [F, E, E, E, T, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, T, E, F, E, F] [([F, E, E, E, T, F, E, T, T, T, E, F, E, F], [F, E, E, F, T, E, E, T, T, T, E, F, E, F]), ([F, E, E, E, T, F, T, E, T, E, T, F, E, F], [F, E, E, E, T, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6181 (And.intro z_6182 trivial))

theorem z_6184 : le (tf [F, E, E, T, E, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, F, T, E, E, F] [([F, E, E, E, T, F, E, T, T, F, T, E, E, F], [F, E, E, F, T, E, E, T, T, F, T, E, E, F]), ([F, E, E, T, E, F, E, T, T, F, E, T, E, F], [F, E, E, T, E, F, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6180 (And.intro z_2679 trivial))

theorem z_6185 : le (tf [F, E, E, T, E, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, T, E, F, E, F] [([F, E, E, E, T, F, E, T, T, T, E, F, E, F], [F, E, E, F, T, E, E, T, T, T, E, F, E, F]), ([F, E, E, T, E, F, E, T, T, E, T, F, E, F], [F, E, E, T, E, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6181 (And.intro z_6184 trivial))

theorem z_6186 : le (tf [E, F, E, T, E, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, E, T, F, T, E, E, F] [([E, F, E, E, T, F, T, E, T, F, T, E, E, F], [F, E, E, E, T, F, T, E, T, F, T, E, E, F]), ([E, F, E, T, E, F, E, T, T, F, T, E, E, F], [F, E, E, T, E, F, E, T, T, F, T, E, E, F]), ([E, F, E, T, E, F, T, E, T, F, E, T, E, F], [E, F, E, T, E, F, T, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6182 (And.intro z_6184 (And.intro z_2686 trivial)))

theorem z_6187 : le (tf [E, F, E, T, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, E, T, T, E, F, E, F] [([E, F, E, E, T, F, T, E, T, T, E, F, E, F], [F, E, E, E, T, F, T, E, T, T, E, F, E, F]), ([E, F, E, T, E, F, E, T, T, T, E, F, E, F], [F, E, E, T, E, F, E, T, T, T, E, F, E, F]), ([E, F, E, T, E, F, T, E, T, E, T, F, E, F], [E, F, E, T, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6183 (And.intro z_6185 (And.intro z_6186 trivial)))

theorem z_6188 : le (tf [E, E, F, T, T, F, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, E, T, F, T, E, E, F] [([E, E, F, T, E, F, T, E, T, F, T, E, E, F], [E, F, E, T, E, F, T, E, T, F, T, E, E, F]), ([E, E, F, T, T, F, E, E, T, F, E, T, E, F], [E, E, F, T, T, F, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6186 (And.intro z_2694 trivial))

theorem z_6189 : le (tf [E, E, F, T, T, F, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, E, T, T, E, F, E, F] [([E, E, F, T, E, F, T, E, T, T, E, F, E, F], [E, F, E, T, E, F, T, E, T, T, E, F, E, F]), ([E, E, F, T, T, F, E, E, T, E, T, F, E, F], [E, E, F, T, T, F, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6187 (And.intro z_6188 trivial))

theorem z_6190 : le (tf [F, E, E, F, E, E, T, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, T, F, T, E, E, F] [([F, E, E, F, E, E, T, T, T, F, E, T, E, F], [F, E, E, F, E, E, T, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2695 trivial)

theorem z_6191 : le (tf [F, E, E, F, E, E, T, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, T, T, E, F, E, F] [([F, E, E, F, E, E, T, T, T, E, T, F, E, F], [F, E, E, F, E, E, T, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6190 trivial)

theorem z_6192 : le (tf [F, E, E, E, F, T, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, T, F, T, E, E, F] [([F, E, E, E, F, E, T, T, T, F, T, E, E, F], [F, E, E, F, E, E, T, T, T, F, T, E, E, F]), ([F, E, E, E, F, T, E, T, T, F, E, T, E, F], [F, E, E, F, E, T, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6190 (And.intro z_5026 trivial))

theorem z_6193 : le (tf [F, E, E, E, F, T, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, T, T, E, F, E, F] [([F, E, E, E, F, E, T, T, T, T, E, F, E, F], [F, E, E, F, E, E, T, T, T, T, E, F, E, F]), ([F, E, E, E, F, T, E, T, T, E, T, F, E, F], [F, E, E, E, F, T, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6191 (And.intro z_6192 trivial))

theorem z_6194 : le (tf [E, F, E, T, F, E, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, T, F, T, E, E, F] [([E, F, E, E, F, T, E, T, T, F, T, E, E, F], [F, E, E, E, F, T, E, T, T, F, T, E, E, F]), ([E, F, E, T, F, E, E, T, T, F, E, T, E, F], [E, F, E, T, F, E, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6192 (And.intro z_2697 trivial))

theorem z_6195 : le (tf [E, F, E, T, F, E, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, T, T, E, F, E, F] [([E, F, E, E, F, T, E, T, T, T, E, F, E, F], [F, E, E, E, F, T, E, T, T, T, E, F, E, F]), ([E, F, E, T, F, E, E, T, T, E, T, F, E, F], [E, F, E, T, F, E, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6193 (And.intro z_6194 trivial))

theorem z_6196 : le (tf [E, T, F, E, F, E, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, T, F, T, E, E, F] [([E, E, F, T, F, E, E, T, T, F, T, E, E, F], [E, F, E, T, F, E, E, T, T, F, T, E, E, F]), ([E, T, F, E, F, E, E, T, T, F, E, T, E, F], [E, T, F, E, F, E, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6194 (And.intro z_2700 trivial))

theorem z_6197 : le (tf [E, T, F, E, F, E, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, T, T, E, F, E, F] [([E, E, F, T, F, E, E, T, T, T, E, F, E, F], [E, F, E, T, F, E, E, T, T, T, E, F, E, F]), ([E, T, F, E, F, E, E, T, T, E, T, F, E, F], [E, T, F, E, F, E, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6195 (And.intro z_6196 trivial))

theorem z_6198 : le (tf [E, T, F, E, E, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, T, F, T, E, E, F] [([E, E, F, T, E, F, T, E, T, F, T, E, E, F], [E, F, E, T, E, F, T, E, T, F, T, E, E, F]), ([E, T, F, E, E, F, E, T, T, F, T, E, E, F], [E, T, F, E, F, E, E, T, T, F, T, E, E, F]), ([E, T, F, E, E, F, T, E, T, F, E, T, E, F], [E, T, F, E, E, F, T, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6186 (And.intro z_6196 (And.intro z_2707 trivial)))

theorem z_6199 : le (tf [E, T, F, E, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, T, T, E, F, E, F] [([E, E, F, T, E, F, T, E, T, T, E, F, E, F], [E, F, E, T, E, F, T, E, T, T, E, F, E, F]), ([E, T, F, E, E, F, E, T, T, T, E, F, E, F], [E, T, F, E, F, E, E, T, T, T, E, F, E, F]), ([E, T, F, E, E, F, T, E, T, E, T, F, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6187 (And.intro z_6197 (And.intro z_6198 trivial)))

theorem z_6200 : le (tf [F, E, T, E, E, F, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, F, E, T, E, F] [([F, E, E, T, E, F, E, T, T, F, E, T, E, F], [F, E, E, T, E, F, E, T, T, F, E, T, F, E]), ([F, E, T, E, E, F, E, T, E, F, T, T, E, F], [F, E, T, E, E, F, E, T, F, E, T, T, E, F]), ([F, E, T, E, E, F, E, T, T, F, E, E, T, F], [F, E, T, E, E, F, E, T, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2679 (And.intro z_4712 (And.intro z_3273 trivial)))

theorem z_6201 : le (tf [T, F, E, E, E, F, E, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, E, T, E, F] [([E, F, T, E, E, F, E, T, T, F, E, T, E, F], [F, E, T, E, E, F, E, T, T, F, E, T, E, F]), ([T, F, E, E, E, F, E, T, E, F, T, T, E, F], [T, F, E, E, E, F, E, T, F, E, T, T, E, F]), ([T, F, E, E, E, F, E, T, T, F, E, E, T, F], [T, F, E, E, F, E, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6200 (And.intro z_4715 (And.intro z_5927 trivial)))

theorem z_6202 : le (tf [T, E, F, E, E, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, T, F, T, E, E, F] [([E, T, F, E, E, F, E, T, T, F, T, E, E, F], [E, T, F, E, F, E, E, T, T, F, T, E, E, F]), ([T, E, F, E, E, F, E, T, T, F, E, T, E, F], [T, F, E, E, E, F, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6196 (And.intro z_6201 trivial))

theorem z_6203 : le (tf [T, E, F, E, E, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, T, T, E, F, E, F] [([E, T, F, E, E, F, E, T, T, T, E, F, E, F], [E, T, F, E, F, E, E, T, T, T, E, F, E, F]), ([T, E, F, E, E, F, E, T, T, E, T, F, E, F], [T, E, F, E, E, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6197 (And.intro z_6202 trivial))

theorem z_6204 : le (tf [F, E, T, E, E, F, T, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, F, T, T, E, F] [([F, E, E, T, E, F, T, E, E, F, T, T, E, F], [F, E, E, T, E, F, T, E, E, F, T, T, F, E]), ([F, E, T, E, E, F, E, T, E, F, T, T, E, F], [F, E, T, E, E, F, E, T, F, E, T, T, E, F]), ([F, E, T, E, E, F, T, E, E, F, T, E, T, F], [F, E, T, E, E, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2684 (And.intro z_4712 (And.intro z_3320 trivial)))

theorem z_6205 : le (tf [T, F, E, E, E, F, T, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, F, T, T, E, F] [([E, F, T, E, E, F, T, E, E, F, T, T, E, F], [F, E, T, E, E, F, T, E, E, F, T, T, E, F]), ([T, F, E, E, E, F, E, T, E, F, T, T, E, F], [T, F, E, E, E, F, E, T, F, E, T, T, E, F]), ([T, F, E, E, E, F, T, E, E, F, T, E, T, F], [T, F, E, E, E, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6204 (And.intro z_4715 (And.intro z_4942 trivial)))

theorem z_6206 : le (tf [T, E, F, E, E, F, T, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, F, E, T, E, F] [([E, T, F, E, E, F, T, E, T, F, E, T, E, F], [E, T, F, E, E, F, T, E, T, F, E, T, F, E]), ([T, E, F, E, E, F, E, T, T, F, E, T, E, F], [T, F, E, E, E, F, E, T, T, F, E, T, E, F]), ([T, E, F, E, E, F, T, E, E, F, T, T, E, F], [T, F, E, E, E, F, T, E, E, F, T, T, E, F]), ([T, E, F, E, E, F, T, E, T, F, E, E, T, F], [T, F, E, E, E, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2707 (And.intro z_6201 (And.intro z_6205 (And.intro z_5928 trivial))))

theorem z_6207 : le (tf [T, E, E, F, E, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, E, T, F, T, E, E, F] [([E, T, E, F, E, F, T, E, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F]), ([T, E, E, F, E, F, E, T, T, F, T, E, E, F], [T, E, F, E, E, F, E, T, T, F, T, E, E, F]), ([T, E, E, F, E, F, T, E, T, F, E, T, E, F], [T, E, F, E, E, F, T, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6198 (And.intro z_6202 (And.intro z_6206 trivial)))

theorem z_6208 : le (tf [T, E, E, F, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, E, T, T, E, F, E, F] [([E, T, E, F, E, F, T, E, T, T, E, F, E, F], [E, T, F, E, E, F, T, E, T, T, E, F, E, F]), ([T, E, E, F, E, F, E, T, T, T, E, F, E, F], [T, E, F, E, E, F, E, T, T, T, E, F, E, F]), ([T, E, E, F, E, F, T, E, T, E, T, F, E, F], [T, E, E, F, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6199 (And.intro z_6203 (And.intro z_6207 trivial)))

theorem z_6209 : le (tf [E, T, F, E, T, F, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, F, E, T, E, F] [([E, E, F, T, T, F, E, E, T, F, E, T, E, F], [E, E, F, T, T, F, E, E, T, F, E, T, F, E]), ([E, T, F, E, E, F, T, E, T, F, E, T, E, F], [E, T, F, E, E, F, T, E, T, F, E, T, F, E]), ([E, T, F, E, T, F, E, E, E, F, T, T, E, F], [E, T, F, E, T, F, E, E, E, F, T, T, F, E]), ([E, T, F, E, T, F, E, E, T, F, E, E, T, F], [E, T, F, E, T, F, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2694 (And.intro z_2707 (And.intro z_2712 (And.intro z_2306 trivial))))

theorem z_6210 : le (tf [T, E, F, E, T, F, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, F, T, T, E, F] [([E, T, F, E, T, F, E, E, E, F, T, T, E, F], [E, T, F, E, T, F, E, E, E, F, T, T, F, E]), ([T, E, F, E, E, F, T, E, E, F, T, T, E, F], [T, F, E, E, E, F, T, E, E, F, T, T, E, F]), ([T, E, F, E, T, F, E, E, E, F, T, E, T, F], [T, E, F, E, T, F, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2712 (And.intro z_6205 (And.intro z_5967 trivial)))

theorem z_6211 : le (tf [T, E, E, F, T, F, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, F, E, T, E, F] [([E, T, E, F, T, F, E, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, E, F]), ([T, E, E, F, E, F, T, E, T, F, E, T, E, F], [T, E, F, E, E, F, T, E, T, F, E, T, E, F]), ([T, E, E, F, T, F, E, E, E, F, T, T, E, F], [T, E, F, E, T, F, E, E, E, F, T, T, E, F]), ([T, E, E, F, T, F, E, E, T, F, E, E, T, F], [T, E, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6209 (And.intro z_6206 (And.intro z_6210 (And.intro z_5968 trivial))))

theorem z_6212 : le (tf [E, T, T, F, F, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6213 : le (tf [E, T, T, F, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, T, F, E, T, F] [([E, T, T, F, F, E, E, E, E, E, F, T, T, F], [E, T, T, F, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6212 trivial)

theorem z_6214 : le (tf [T, E, T, F, F, E, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, F, E, E, T, T, F] [([E, T, T, F, F, E, E, E, F, E, E, T, T, F], [E, T, T, F, F, E, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6097 trivial)

theorem z_6215 : le (tf [T, E, T, F, F, E, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, F, T, E, T, F] [([E, T, T, F, F, E, E, E, E, F, T, E, T, F], [E, T, T, F, F, E, E, E, F, E, T, E, T, F]), ([T, E, T, F, F, E, E, E, E, F, E, T, T, F], [T, E, T, F, F, E, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6098 (And.intro z_6214 trivial))

theorem z_6216 : le (tf [T, E, T, F, F, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, T, E, F, T, F] [([E, T, T, F, F, E, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, F, E, T, F]), ([T, E, T, F, F, E, E, E, E, E, T, F, T, F], [T, E, T, F, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6213 (And.intro z_6215 trivial))

theorem z_6217 : le (tf [E, T, T, F, F, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, E, F, T, F] [([E, T, T, F, F, E, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6213 trivial)

theorem z_6218 : le (tf [E, T, F, F, E, T, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, F, T, E, E, T, F] [([E, T, F, F, E, E, T, E, F, T, E, E, T, F], [E, T, F, F, E, E, T, E, F, T, E, F, T, E]), ([E, T, F, F, E, T, E, E, F, E, T, E, T, F], [E, T, F, F, E, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1853 (And.intro z_1963 trivial))

theorem z_6219 : le (tf [E, T, F, F, E, T, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, T, E, F, E, T, F] [([E, T, F, F, E, E, T, E, T, E, F, E, T, F], [E, T, F, F, E, E, T, E, T, F, E, E, T, F]), ([E, T, F, F, E, T, E, E, E, T, F, E, T, F], [E, T, F, F, E, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5893 (And.intro z_6218 trivial))

theorem z_6220 : le (tf [E, T, F, F, E, T, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, F, E, E, T, T, F] [([E, T, F, F, E, E, T, E, F, E, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5952 trivial)

theorem z_6221 : le (tf [E, T, F, F, T, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, T, E, E, E, E, F, E, T, T, F] [([E, T, F, F, E, T, E, E, E, F, E, T, T, F], [E, T, F, F, E, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6220 trivial)

theorem z_6222 : le (tf [E, T, F, F, T, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, T, E, E, E, E, T, F, E, T, F] [([E, T, F, F, E, T, E, E, E, T, F, E, T, F], [E, T, F, F, E, T, E, E, F, T, E, E, T, F]), ([E, T, F, F, T, E, E, E, E, E, F, T, T, F], [E, T, F, F, T, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6218 (And.intro z_6221 trivial))

theorem z_6223 : le (tf [E, T, F, F, T, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, T, E, E, E, T, E, E, F, T, F] [([E, T, F, F, E, T, E, E, T, E, E, F, T, F], [E, T, F, F, E, T, E, E, T, E, F, E, T, F]), ([E, T, F, F, T, E, E, E, E, T, E, F, T, F], [E, T, F, F, T, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6219 (And.intro z_6222 trivial))

theorem z_6224 : le (tf [F, E, F, E, E, E, T, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, F, T, E, E, T, F] [([F, E, F, E, E, E, T, T, F, E, T, E, T, F], [F, E, F, E, E, E, T, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2212 trivial)

theorem z_6225 : le (tf [F, E, F, E, E, E, T, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, E, F, E, T, F] [([F, E, F, E, E, E, T, T, E, T, F, E, T, F], [F, E, F, E, E, E, T, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6224 trivial)

theorem z_6226 : le (tf [F, E, E, F, E, T, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, T, E, E, T, F] [([F, E, E, F, E, E, T, T, F, T, E, E, T, F], [F, E, F, E, E, E, T, T, F, T, E, E, T, F]), ([F, E, E, F, E, T, E, T, F, E, T, E, T, F], [F, E, E, F, E, T, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6224 (And.intro z_2216 trivial))

theorem z_6227 : le (tf [F, E, E, F, E, T, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, E, F, E, T, F] [([F, E, E, F, E, E, T, T, T, E, F, E, T, F], [F, E, F, E, E, E, T, T, T, E, F, E, T, F]), ([F, E, E, F, E, T, E, T, E, T, F, E, T, F], [F, E, E, F, E, T, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6225 (And.intro z_6226 trivial))

theorem z_6228 : le (tf [F, F, E, E, E, F, E, E, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, E, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6229 : le (tf [F, F, E, E, E, E, F, E, T, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, E, T, E, T, T, T, F] [([F, F, E, E, E, E, F, E, E, T, T, T, T, F], [F, F, E, E, E, F, E, E, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6228 trivial)

theorem z_6230 : le (tf [F, F, E, E, E, E, T, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, F, E, E, T, T, T, F] [([F, F, E, E, E, E, E, F, T, E, T, T, T, F], [F, F, E, E, E, E, F, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6229 trivial)

theorem z_6231 : le (tf [F, F, E, E, E, E, T, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, E, F, T, E, T, T, F] [([F, F, E, E, E, E, E, T, F, T, E, T, T, F], [F, F, E, E, E, E, F, T, E, T, E, T, T, F]), ([F, F, E, E, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, E, T, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5041 (And.intro z_6230 trivial))

theorem z_6232 : le (tf [F, E, F, E, E, E, T, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, F, E, E, T, T, F] [([F, E, F, E, E, E, T, E, F, T, E, T, T, F], [F, F, E, E, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6231 trivial)

theorem z_6233 : le (tf [F, F, E, E, E, T, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, E, E, F, E, T, T, T, F] [([F, F, E, E, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, E, T, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6230 trivial)

theorem z_6234 : le (tf [F, E, F, E, E, T, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, F, T, E, T, T, F] [([F, E, F, E, E, E, T, E, F, T, E, T, T, F], [F, F, E, E, E, E, T, E, F, T, E, T, T, F]), ([F, E, F, E, E, T, E, E, F, E, T, T, T, F], [F, F, E, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6231 (And.intro z_6233 trivial))

theorem z_6235 : le (tf [F, E, E, F, E, T, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, E, E, T, T, F] [([F, E, E, F, E, E, T, T, F, E, E, T, T, F], [F, E, F, E, E, E, T, T, F, E, E, T, T, F]), ([F, E, E, F, E, T, E, E, F, T, E, T, T, F], [F, E, F, E, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6232 (And.intro z_6234 trivial))

theorem z_6236 : le (tf [F, E, E, F, E, T, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, F, E, T, T, F] [([F, E, E, F, E, T, E, T, E, F, E, T, T, F], [F, E, E, F, E, T, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6235 trivial)

theorem z_6237 : le (tf [F, E, E, F, E, T, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, T, F, E, T, F] [([F, E, E, F, E, T, E, T, E, T, F, E, T, F], [F, E, E, F, E, T, E, T, F, T, E, E, T, F]), ([F, E, E, F, E, T, T, E, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6226 (And.intro z_6236 trivial))

theorem z_6238 : le (tf [F, E, E, F, E, T, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, E, E, F, T, F] [([F, E, E, F, E, T, E, T, T, E, E, F, T, F], [F, E, E, F, E, T, E, T, T, E, F, E, T, F]), ([F, E, E, F, E, T, T, E, E, T, E, F, T, F], [F, E, E, F, E, T, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6227 (And.intro z_6237 trivial))

theorem z_6239 : le (tf [F, E, E, T, F, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, T, E, E, T, F] [([F, E, E, E, F, T, E, T, F, T, E, E, T, F], [F, E, E, F, E, T, E, T, F, T, E, E, T, F]), ([F, E, E, T, F, E, E, T, F, E, T, E, T, F], [F, E, E, T, F, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6226 (And.intro z_2232 trivial))

theorem z_6240 : le (tf [F, E, E, T, F, E, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, E, F, E, T, F] [([F, E, E, E, F, T, E, T, T, E, F, E, T, F], [F, E, E, F, E, T, E, T, T, E, F, E, T, F]), ([F, E, E, T, F, E, E, T, E, T, F, E, T, F], [F, E, E, T, F, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6227 (And.intro z_6239 trivial))

theorem z_6241 : le (tf [F, F, E, T, E, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, T, E, E, E, E, F, E, T, T, T, F] [([F, F, E, E, T, E, E, E, F, E, T, T, T, F], [F, F, E, E, T, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5049 trivial)

theorem z_6242 : le (tf [F, E, F, T, E, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, F, T, E, T, T, F] [([F, E, F, E, T, E, E, E, F, T, E, T, T, F], [F, E, F, E, T, E, E, F, E, T, E, T, T, F]), ([F, E, F, T, E, E, E, E, F, E, T, T, T, F], [F, F, E, T, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5050 (And.intro z_6241 trivial))

theorem z_6243 : le (tf [F, E, E, T, F, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, E, E, T, T, F] [([F, E, E, E, F, T, E, T, F, E, E, T, T, F], [F, E, E, F, E, T, E, T, F, E, E, T, T, F]), ([F, E, E, T, F, E, E, E, F, T, E, T, T, F], [F, E, F, T, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6235 (And.intro z_6242 trivial))

theorem z_6244 : le (tf [F, E, E, T, F, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, F, E, T, T, F] [([F, E, E, E, F, T, T, E, E, F, E, T, T, F], [F, E, E, F, E, T, T, E, E, F, E, T, T, F]), ([F, E, E, T, F, E, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6236 (And.intro z_6243 trivial))

theorem z_6245 : le (tf [F, E, E, T, F, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, T, F, E, T, F] [([F, E, E, E, F, T, T, E, E, T, F, E, T, F], [F, E, E, F, E, T, T, E, E, T, F, E, T, F]), ([F, E, E, T, F, E, E, T, E, T, F, E, T, F], [F, E, E, T, F, E, E, T, F, T, E, E, T, F]), ([F, E, E, T, F, E, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6237 (And.intro z_6239 (And.intro z_6244 trivial)))

theorem z_6246 : le (tf [F, E, E, T, F, E, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, T, E, E, F, T, F] [([F, E, E, E, F, T, T, E, T, E, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, E, F, T, F]), ([F, E, E, T, F, E, E, T, T, E, E, F, T, F], [F, E, E, T, F, E, E, T, T, E, F, E, T, F]), ([F, E, E, T, F, E, T, E, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6238 (And.intro z_6240 (And.intro z_6245 trivial)))

theorem z_6247 : le (tf [F, E, T, E, E, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, T, E, E, T, F] [([F, E, E, T, E, F, E, T, F, T, E, E, T, F], [F, E, E, T, F, E, E, T, F, T, E, E, T, F]), ([F, E, T, E, E, F, E, T, F, E, T, E, T, F], [F, E, T, E, E, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6239 (And.intro z_3757 trivial))

theorem z_6248 : le (tf [F, E, T, E, E, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, E, F, E, T, F] [([F, E, E, T, E, F, E, T, T, E, F, E, T, F], [F, E, E, T, F, E, E, T, T, E, F, E, T, F]), ([F, E, T, E, E, F, E, T, E, T, F, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6240 (And.intro z_6247 trivial))

theorem z_6249 : le (tf [F, E, E, F, T, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, E, F, E, T, T, F] [([F, E, E, F, E, T, E, T, E, F, E, T, T, F], [F, E, E, F, E, T, E, T, F, E, E, T, T, F]), ([F, E, E, F, T, E, E, E, T, F, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6235 (And.intro z_5051 trivial))

theorem z_6250 : le (tf [F, F, T, E, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, T, E, E, E, E, E, E, F, T, T, T, F] [([F, F, E, T, E, E, E, E, E, F, T, T, T, F], [F, F, E, T, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6241 trivial)

theorem z_6251 : le (tf [F, E, T, F, E, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, T, F, E, T, T, F] [([F, E, E, F, T, E, E, E, T, F, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, E, T, T, F]), ([F, E, T, F, E, E, E, E, E, F, T, T, T, F], [F, F, T, E, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5051 (And.intro z_6250 trivial))

theorem z_6252 : le (tf [F, E, T, F, E, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, T, E, E, F, T, T, F] [([F, E, E, F, T, E, E, T, E, E, F, T, T, F], [F, E, E, F, T, E, E, T, E, F, E, T, T, F]), ([F, E, T, F, E, E, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6249 (And.intro z_6251 trivial))

theorem z_6253 : le (tf [F, E, T, E, F, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, E, E, F, T, T, F] [([F, E, E, T, F, E, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, E, T, T, F]), ([F, E, T, E, F, E, E, T, E, E, F, T, T, F], [F, E, T, F, E, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6244 (And.intro z_6252 trivial))

theorem z_6254 : le (tf [F, E, T, E, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, T, F, E, T, F] [([F, E, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F]), ([F, E, T, E, E, F, E, T, E, T, F, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, E, T, F]), ([F, E, T, E, E, F, T, E, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6245 (And.intro z_6247 (And.intro z_6253 trivial)))

theorem z_6255 : le (tf [F, E, T, E, E, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, E, E, F, T, F] [([F, E, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, E, F, T, F]), ([F, E, T, E, E, F, E, T, T, E, E, F, T, F], [F, E, T, E, E, F, E, T, T, E, F, E, T, F]), ([F, E, T, E, E, F, T, E, E, T, E, F, T, F], [F, E, T, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6246 (And.intro z_6248 (And.intro z_6254 trivial)))

theorem z_6256 : le (tf [T, F, E, E, E, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, E, T, F] [([E, F, T, E, E, F, E, T, F, T, E, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, E, T, F]), ([T, F, E, E, E, F, E, T, F, E, T, E, T, F], [T, F, E, E, E, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6247 (And.intro z_4429 trivial))

theorem z_6257 : le (tf [T, F, E, E, E, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, E, F, E, T, F] [([E, F, T, E, E, F, E, T, T, E, F, E, T, F], [F, E, T, E, E, F, E, T, T, E, F, E, T, F]), ([T, F, E, E, E, F, E, T, E, T, F, E, T, F], [T, F, E, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6248 (And.intro z_6256 trivial))

theorem z_6258 : le (tf [T, F, F, E, E, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, E, T, T, F] [([T, F, F, E, E, E, E, E, F, E, T, T, T, F], [T, F, F, E, E, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5961 trivial)

theorem z_6259 : le (tf [T, F, F, E, E, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, T, E, F, T, T, F] [([T, F, F, E, E, E, E, E, E, T, F, T, T, F], [T, F, F, E, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6258 trivial)

theorem z_6260 : le (tf [T, F, E, F, E, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, E, E, F, T, T, F] [([E, F, T, F, E, E, E, T, E, E, F, T, T, F], [F, E, T, F, E, E, E, T, E, E, F, T, T, F]), ([T, F, E, F, E, E, E, E, T, E, F, T, T, F], [T, F, F, E, E, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6252 (And.intro z_6259 trivial))

theorem z_6261 : le (tf [T, F, E, E, F, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, E, F, T, T, F] [([E, F, T, E, F, E, T, E, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, E, F, T, T, F]), ([T, F, E, E, F, E, E, T, E, E, F, T, T, F], [T, F, E, F, E, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6253 (And.intro z_6260 trivial))

theorem z_6262 : le (tf [T, F, E, E, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, T, F, E, T, F] [([E, F, T, E, E, F, T, E, E, T, F, E, T, F], [F, E, T, E, E, F, T, E, E, T, F, E, T, F]), ([T, F, E, E, E, F, E, T, E, T, F, E, T, F], [T, F, E, E, E, F, E, T, F, T, E, E, T, F]), ([T, F, E, E, E, F, T, E, E, E, F, T, T, F], [T, F, E, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6254 (And.intro z_6256 (And.intro z_6261 trivial)))

theorem z_6263 : le (tf [T, F, E, E, E, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, E, F, T, F] [([E, F, T, E, E, F, T, E, T, E, E, F, T, F], [F, E, T, E, E, F, T, E, T, E, E, F, T, F]), ([T, F, E, E, E, F, E, T, T, E, E, F, T, F], [T, F, E, E, E, F, E, T, T, E, F, E, T, F]), ([T, F, E, E, E, F, T, E, E, T, E, F, T, F], [T, F, E, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6255 (And.intro z_6257 (And.intro z_6262 trivial)))

theorem z_6264 : le (tf [F, E, E, T, T, F, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, E, F, E, T, T, F] [([F, E, E, T, E, F, T, E, E, F, E, T, T, F], [F, E, E, T, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6244 trivial)

theorem z_6265 : le (tf [F, E, T, E, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, E, F, T, T, F] [([F, E, E, T, T, F, E, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, E, F, E, T, T, F]), ([F, E, T, E, E, F, T, E, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6264 (And.intro z_6253 trivial))

theorem z_6266 : le (tf [T, F, E, E, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, E, F, T, T, F] [([E, F, T, E, T, F, E, E, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, E, E, F, T, T, F]), ([T, F, E, E, E, F, T, E, E, E, F, T, T, F], [T, F, E, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6265 (And.intro z_6261 trivial))

theorem z_6267 : le (tf [T, E, F, E, T, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, T, F, E, T, F] [([E, T, F, E, T, F, E, E, E, T, F, E, T, F], [E, T, F, F, T, E, E, E, E, T, F, E, T, F]), ([T, E, F, E, E, F, T, E, E, T, F, E, T, F], [T, F, E, E, E, F, T, E, E, T, F, E, T, F]), ([T, E, F, E, T, F, E, E, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6222 (And.intro z_6262 (And.intro z_6266 trivial)))

theorem z_6268 : le (tf [T, E, F, E, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, E, E, F, T, F] [([E, T, F, E, T, F, E, E, T, E, E, F, T, F], [E, T, F, F, T, E, E, E, T, E, E, F, T, F]), ([T, E, F, E, E, F, T, E, T, E, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, E, F, T, F]), ([T, E, F, E, T, F, E, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6223 (And.intro z_6263 (And.intro z_6267 trivial)))

theorem z_6269 : le (tf [T, E, T, F, E, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, T, E, E, F, T, F] [([E, T, T, F, E, F, E, E, T, E, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, E, F, T, F]), ([T, E, E, F, T, F, E, E, T, E, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, E, F, T, F]), ([T, E, T, F, E, F, E, E, E, T, E, F, T, F], [T, E, T, F, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6217 (And.intro z_6268 (And.intro z_6216 trivial)))

theorem z_6270 : le (tf [E, T, T, F, F, E, E, F, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, F, T, E, E, E, T, F] [([E, T, T, F, F, E, E, F, E, T, E, E, T, F], [E, T, T, F, F, E, E, F, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2876 trivial)

theorem z_6271 : le (tf [E, T, T, F, F, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, F, E, E, T, F] [([E, T, T, F, F, E, E, E, T, F, E, E, T, F], [E, T, T, F, F, E, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6270 trivial)

theorem z_6272 : le (tf [E, T, T, F, F, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, F, E, T, F] [([E, T, T, F, F, E, E, T, E, E, F, E, T, F], [E, T, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6271 trivial)

theorem z_6273 : le (tf [T, E, T, F, F, E, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, E, E, F, T, F] [([E, T, T, F, F, E, T, E, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, F, E, T, F]), ([T, E, T, F, F, E, E, T, E, E, E, F, T, F], [T, F, T, E, F, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6272 (And.intro z_6088 trivial))

theorem z_6274 : le (tf [E, T, T, F, F, E, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, E, F, T, F] [([E, T, T, F, F, E, E, T, E, E, E, F, T, F], [E, T, T, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6100 trivial)

theorem z_6275 : le (tf [E, F, E, T, T, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, E, F, E, T, F] [([E, F, E, T, T, F, E, T, E, E, F, E, T, F], [F, E, E, T, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5911 trivial)

theorem z_6276 : le (tf [E, T, F, E, T, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, E, F, E, T, F] [([E, E, F, T, T, F, T, E, E, E, F, E, T, F], [E, F, E, T, T, F, T, E, E, E, F, E, T, F]), ([E, T, F, E, T, F, E, T, E, E, F, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6275 (And.intro z_5922 trivial))

theorem z_6277 : le (tf [T, E, F, E, T, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, E, E, F, T, F] [([E, T, F, E, T, F, T, E, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, F, E, T, F]), ([T, E, F, E, T, F, E, T, E, E, E, F, T, F], [T, E, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6276 (And.intro z_5971 trivial))

theorem z_6278 : le (tf [T, E, T, F, E, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, E, E, F, T, F] [([E, T, T, F, E, F, T, E, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, E, F, T, F]), ([T, E, E, F, T, F, T, E, E, E, E, F, T, F], [T, E, F, E, T, F, T, E, E, E, E, F, T, F]), ([T, E, T, F, E, F, E, T, E, E, E, F, T, F], [T, E, T, F, F, E, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6274 (And.intro z_6277 (And.intro z_6106 trivial)))

theorem z_6279 : le (tf [T, E, T, F, E, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, E, E, F, T, F] [([E, T, T, F, E, T, E, E, F, E, E, F, T, F], [E, T, T, F, E, T, E, F, E, E, E, F, T, F]), ([T, E, E, F, T, T, E, E, F, E, E, F, T, F], [T, E, F, E, T, T, E, E, F, E, E, F, T, F]), ([T, E, T, F, E, E, T, E, F, E, E, F, T, F], [T, F, T, E, E, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5474 (And.intro z_6117 (And.intro z_5494 trivial)))

theorem z_6280 : le (tf [E, E, T, F, T, F, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, F, T, E, E, F, T, E, E, F] [([E, E, T, F, T, F, E, T, E, F, T, E, E, F], [E, E, T, F, T, F, E, T, E, F, T, E, F, E]), ([E, E, T, F, T, F, T, E, E, F, E, T, E, F], [E, E, T, F, T, F, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3140 (And.intro z_959 trivial))

theorem z_6281 : le (tf [F, E, E, T, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, T, F, E, E, T, E, F] [([F, E, E, T, E, F, T, T, F, E, E, T, E, F], [F, E, E, T, E, F, T, T, F, E, E, T, F, E]), ([F, E, E, T, T, F, E, E, F, T, E, T, E, F], [F, E, E, T, T, F, E, E, F, T, E, T, F, E]), ([F, E, E, T, T, F, E, T, F, E, E, E, T, F], [F, E, E, T, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_896 (And.intro z_938 (And.intro z_865 trivial)))

theorem z_6282 : le (tf [F, E, E, T, T, F, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, T, E, E, F, E, T, E, F] [([F, E, E, T, T, F, E, T, E, F, E, T, E, F], [F, E, E, T, T, F, E, T, F, E, E, T, E, F]), ([F, E, E, T, T, F, T, E, E, F, E, E, T, F], [F, E, E, T, T, F, T, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6281 (And.intro z_2137 trivial))

theorem z_6283 : le (tf [F, E, E, T, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, F, E, E, F, E, E, T, F] [([F, E, E, T, T, E, F, T, E, F, E, E, T, F], [F, E, E, T, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4126 trivial)

theorem z_6284 : le (tf [F, E, E, T, T, T, E, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, E, F, E, F, E, T, E, F] [([F, E, E, T, T, E, T, F, E, F, E, T, E, F], [F, E, E, T, T, F, T, E, E, F, E, T, E, F]), ([F, E, E, T, T, T, E, F, E, F, E, E, T, F], [F, E, E, T, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6282 (And.intro z_6283 trivial))

theorem z_6285 : le (tf [E, F, T, E, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, T, F, E, E, T, E, F] [([E, F, E, T, T, F, E, T, F, E, E, T, E, F], [F, E, E, T, T, F, E, T, F, E, E, T, E, F]), ([E, F, T, E, E, F, T, T, F, E, E, T, E, F], [E, F, T, E, E, F, T, T, F, E, E, T, F, E]), ([E, F, T, E, T, F, E, E, F, T, E, T, E, F], [E, F, T, E, T, F, E, E, F, T, E, T, F, E]), ([E, F, T, E, T, F, E, T, F, E, E, E, T, F], [E, F, T, E, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6281 (And.intro z_934 (And.intro z_953 (And.intro z_867 trivial))))

theorem z_6286 : le (tf [E, F, T, E, T, F, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, E, F, E, T, E, F] [([E, F, E, T, T, F, T, E, E, F, E, T, E, F], [F, E, E, T, T, F, T, E, E, F, E, T, E, F]), ([E, F, T, E, T, F, E, T, E, F, E, T, E, F], [E, F, T, E, T, F, E, T, F, E, E, T, E, F]), ([E, F, T, E, T, F, T, E, E, F, E, E, T, F], [E, F, T, E, T, F, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6282 (And.intro z_6285 (And.intro z_4902 trivial)))

theorem z_6287 : le (tf [E, F, T, E, T, T, E, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, E, F, E, F, E, T, E, F] [([E, F, E, T, T, T, E, F, E, F, E, T, E, F], [F, E, E, T, T, T, E, F, E, F, E, T, E, F]), ([E, F, T, E, T, E, T, F, E, F, E, T, E, F], [E, F, T, E, T, F, T, E, E, F, E, T, E, F]), ([E, F, T, E, T, T, E, F, E, F, E, E, T, F], [E, F, T, E, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6284 (And.intro z_6286 (And.intro z_4899 trivial)))

theorem z_6288 : le (tf [E, E, T, F, T, T, E, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, T, E, F, E, F, T, E, E, F] [([E, E, T, F, T, E, T, F, E, F, T, E, E, F], [E, E, T, F, T, F, T, E, E, F, T, E, E, F]), ([E, E, T, F, T, T, E, F, E, F, E, T, E, F], [E, F, T, E, T, T, E, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6280 (And.intro z_6287 trivial))

theorem z_6289 : le (tf [E, F, E, T, T, E, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, F, E, F, E, T, E, F] [([E, F, E, T, E, T, T, F, E, F, E, T, E, F], [E, F, E, T, E, T, T, F, E, F, E, T, F, E]), ([E, F, E, T, T, E, E, F, T, F, E, T, E, F], [E, F, E, T, T, E, E, F, T, F, E, T, F, E]), ([E, F, E, T, T, E, T, F, E, F, E, E, T, F], [E, F, E, T, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1252 (And.intro z_2728 (And.intro z_4244 trivial)))

theorem z_6290 : le (tf [E, E, F, T, T, E, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, T, F, E, F, T, E, E, F] [([E, E, F, T, E, T, T, F, E, F, T, E, E, F], [E, E, F, T, E, T, T, F, E, F, T, E, F, E]), ([E, E, F, T, T, E, E, F, T, F, T, E, E, F], [E, E, F, T, T, E, E, F, T, F, T, E, F, E]), ([E, E, F, T, T, E, T, F, E, F, E, T, E, F], [E, F, E, T, T, E, T, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3390 (And.intro z_3381 (And.intro z_6289 trivial)))

theorem z_6291 : le (tf [F, E, E, E, T, F, T, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, F, T, E, E, F] [([F, E, E, E, T, F, T, E, T, F, T, E, E, F], [F, E, E, E, T, F, T, E, T, F, T, E, F, E]), ([F, E, E, E, T, F, T, T, E, F, E, T, E, F], [F, E, E, E, T, F, T, T, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_473 (And.intro z_2456 trivial))

theorem z_6292 : le (tf [F, E, E, T, E, F, T, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, F, E, T, E, F] [([F, E, E, E, T, F, T, T, E, F, E, T, E, F], [F, E, E, E, T, F, T, T, E, F, E, T, F, E]), ([F, E, E, T, E, F, T, E, T, F, E, T, E, F], [F, E, E, T, E, F, T, E, T, F, E, T, F, E]), ([F, E, E, T, E, F, T, T, E, F, E, E, T, F], [F, E, E, T, E, F, T, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2456 (And.intro z_1028 (And.intro z_4125 trivial)))

theorem z_6293 : le (tf [E, F, E, T, E, F, T, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, E, F, T, E, E, F] [([E, F, E, E, T, F, T, T, E, F, T, E, E, F], [F, E, E, E, T, F, T, T, E, F, T, E, E, F]), ([E, F, E, T, E, F, T, E, T, F, T, E, E, F], [E, F, E, T, E, F, T, E, T, F, T, E, F, E]), ([E, F, E, T, E, F, T, T, E, F, E, T, E, F], [F, E, E, T, E, F, T, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6291 (And.intro z_2721 (And.intro z_6292 trivial)))

theorem z_6294 : le (tf [E, F, E, T, T, F, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, F, E, T, E, F] [([E, F, E, T, E, F, T, T, E, F, E, T, E, F], [F, E, E, T, E, F, T, T, E, F, E, T, E, F]), ([E, F, E, T, T, F, E, E, T, F, E, T, E, F], [E, F, E, T, T, F, E, E, T, F, E, T, F, E]), ([E, F, E, T, T, F, E, T, E, F, E, E, T, F], [F, E, E, T, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6292 (And.intro z_2501 (And.intro z_4126 trivial)))

theorem z_6295 : le (tf [E, E, F, T, T, F, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, E, F, T, E, E, F] [([E, E, F, T, E, F, T, T, E, F, T, E, E, F], [E, F, E, T, E, F, T, T, E, F, T, E, E, F]), ([E, E, F, T, T, F, E, E, T, F, T, E, E, F], [E, E, F, T, T, F, E, E, T, F, T, E, F, E]), ([E, E, F, T, T, F, E, T, E, F, E, T, E, F], [E, F, E, T, T, F, E, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6293 (And.intro z_2722 (And.intro z_6294 trivial)))

theorem z_6296 : le (tf [F, E, E, E, F, T, T, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, F, E, T, E, F] [([F, E, E, E, F, T, T, E, T, F, E, T, E, F], [F, E, E, F, E, T, T, E, T, F, E, T, E, F]), ([F, E, E, E, F, T, T, T, E, F, E, E, T, F], [F, E, E, F, E, T, T, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5851 (And.intro z_4886 trivial))

theorem z_6297 : le (tf [E, F, E, T, F, E, T, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, F, E, T, E, F] [([E, F, E, E, F, T, T, T, E, F, E, T, E, F], [F, E, E, E, F, T, T, T, E, F, E, T, E, F]), ([E, F, E, T, F, E, T, E, T, F, E, T, E, F], [E, F, E, T, F, E, T, E, T, F, E, T, F, E]), ([E, F, E, T, F, E, T, T, E, F, E, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6296 (And.intro z_1061 (And.intro z_4247 trivial)))

theorem z_6298 : le (tf [E, T, F, E, F, E, T, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, F, E, T, E, F] [([E, E, F, T, F, E, T, T, E, F, E, T, E, F], [E, F, E, T, F, E, T, T, E, F, E, T, E, F]), ([E, T, F, E, F, E, T, E, T, F, E, T, E, F], [E, T, F, E, F, E, T, E, T, F, E, T, F, E]), ([E, T, F, E, F, E, T, T, E, F, E, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6297 (And.intro z_1220 (And.intro z_4250 trivial)))

theorem z_6299 : le (tf [E, T, F, E, T, F, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, F, E, T, E, F] [([E, E, F, T, T, F, E, T, E, F, E, T, E, F], [E, F, E, T, T, F, E, T, E, F, E, T, E, F]), ([E, T, F, E, E, F, T, T, E, F, E, T, E, F], [E, T, F, E, F, E, T, T, E, F, E, T, E, F]), ([E, T, F, E, T, F, E, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, F, E]), ([E, T, F, E, T, F, E, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6294 (And.intro z_6298 (And.intro z_2507 (And.intro z_4258 trivial))))

theorem z_6300 : le (tf [E, T, F, E, T, E, F, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, F, T, E, E, F] [([E, E, F, T, T, E, F, T, E, F, T, E, E, F], [E, E, F, T, T, F, E, T, E, F, T, E, E, F]), ([E, T, F, E, E, T, F, T, E, F, T, E, E, F], [E, T, F, E, E, T, F, T, F, E, T, E, E, F]), ([E, T, F, E, T, E, F, E, T, F, T, E, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F]), ([E, T, F, E, T, E, F, T, E, F, E, T, E, F], [E, T, F, E, T, F, E, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6295 (And.intro z_4545 (And.intro z_6120 (And.intro z_6299 trivial))))

theorem z_6301 : le (tf [E, T, F, E, T, E, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, F, E, F, E, T, E, F] [([E, E, F, T, T, E, T, F, E, F, E, T, E, F], [E, F, E, T, T, E, T, F, E, F, E, T, E, F]), ([E, T, F, E, E, T, T, F, E, F, E, T, E, F], [E, T, F, E, E, T, T, F, E, F, E, T, F, E]), ([E, T, F, E, T, E, E, F, T, F, E, T, E, F], [E, T, F, E, T, E, E, F, T, F, E, T, F, E]), ([E, T, F, E, T, E, T, F, E, F, E, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6289 (And.intro z_1264 (And.intro z_2737 (And.intro z_4259 trivial))))

theorem z_6302 : le (tf [E, T, F, E, T, E, T, E, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, F, F, T, E, E, F] [([E, E, F, T, T, E, T, E, F, F, T, E, E, F], [E, E, F, T, T, E, T, F, E, F, T, E, E, F]), ([E, T, F, E, E, T, T, E, F, F, T, E, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F]), ([E, T, F, E, T, E, E, T, F, F, T, E, E, F], [E, T, F, E, T, E, F, T, E, F, T, E, E, F]), ([E, T, F, E, T, E, T, E, F, F, E, T, E, F], [E, T, F, E, T, E, T, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6290 (And.intro z_5008 (And.intro z_6300 (And.intro z_6301 trivial))))

theorem z_6303 : le (tf [E, F, E, T, T, T, E, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, F, E, E, T, F] [([E, F, E, T, T, E, T, F, E, F, E, E, T, F], [E, F, E, T, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4244 trivial)

theorem z_6304 : le (tf [E, F, E, T, T, T, E, E, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, E, F, F, E, T, E, F] [([E, F, E, T, T, E, T, E, F, F, E, T, E, F], [E, F, E, T, T, E, T, F, E, F, E, T, E, F]), ([E, F, E, T, T, T, E, E, F, F, E, E, T, F], [E, F, E, T, T, T, E, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6289 (And.intro z_6303 trivial))

theorem z_6305 : le (tf [E, T, F, E, T, T, E, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, F, E, E, T, F] [([E, E, F, T, T, T, E, F, E, F, E, E, T, F], [E, F, E, T, T, T, E, F, E, F, E, E, T, F]), ([E, T, F, E, T, E, T, F, E, F, E, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6303 (And.intro z_4259 trivial))

theorem z_6306 : le (tf [E, T, F, E, T, T, E, E, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, E, F, F, E, T, E, F] [([E, E, F, T, T, T, E, E, F, F, E, T, E, F], [E, F, E, T, T, T, E, E, F, F, E, T, E, F]), ([E, T, F, E, T, E, T, E, F, F, E, T, E, F], [E, T, F, E, T, E, T, F, E, F, E, T, E, F]), ([E, T, F, E, T, T, E, E, F, F, E, E, T, F], [E, T, F, E, T, T, E, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6304 (And.intro z_6301 (And.intro z_6305 trivial)))

theorem z_6307 : le (tf [E, T, E, F, T, T, E, E, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, E, E, F, F, T, E, E, F] [([E, E, T, F, T, T, E, E, F, F, T, E, E, F], [E, E, T, F, T, T, E, F, E, F, T, E, E, F]), ([E, T, E, F, T, E, T, E, F, F, T, E, E, F], [E, T, F, E, T, E, T, E, F, F, T, E, E, F]), ([E, T, E, F, T, T, E, E, F, F, E, T, E, F], [E, T, F, E, T, T, E, E, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6288 (And.intro z_6302 (And.intro z_6306 trivial)))

theorem z_6308 : le (tf [T, F, E, E, F, T, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, T, E, F, E, E, T, F] [([E, F, T, E, F, T, E, T, E, F, E, E, T, F], [E, F, T, F, E, T, E, T, E, F, E, E, T, F]), ([T, F, E, E, F, E, T, T, E, F, E, E, T, F], [T, F, E, E, F, E, T, T, F, E, E, E, T, F]), ([T, F, E, E, F, T, E, E, T, F, E, E, T, F], [T, F, E, F, E, T, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4134 (And.intro z_4578 (And.intro z_4607 trivial)))

theorem z_6309 : le (tf [T, F, E, E, T, E, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, T, E, F, E, E, T, F] [([E, F, T, E, T, E, F, T, E, F, E, E, T, F], [E, F, T, E, T, F, E, T, E, F, E, E, T, F]), ([T, F, E, E, E, T, F, T, E, F, E, E, T, F], [T, F, E, E, F, T, E, T, E, F, E, E, T, F]), ([T, F, E, E, T, E, F, E, T, F, E, E, T, F], [T, F, E, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4898 (And.intro z_6308 (And.intro z_4910 trivial)))

theorem z_6310 : le (tf [T, E, F, E, T, E, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, T, E, F, E, T, E, F] [([E, T, F, E, T, E, F, T, E, F, E, T, E, F], [E, T, F, E, T, F, E, T, E, F, E, T, E, F]), ([T, E, F, E, E, T, F, T, E, F, E, T, E, F], [T, E, F, E, E, T, F, T, F, E, E, T, E, F]), ([T, E, F, E, T, E, F, E, T, F, E, T, E, F], [T, E, F, E, T, F, E, E, T, F, E, T, E, F]), ([T, E, F, E, T, E, F, T, E, F, E, E, T, F], [T, F, E, E, T, E, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6299 (And.intro z_4556 (And.intro z_4911 (And.intro z_6309 trivial))))

theorem z_6311 : le (tf [T, E, E, F, T, E, F, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, E, F, T, E, E, F] [([E, T, E, F, T, E, F, T, E, F, T, E, E, F], [E, T, F, E, T, E, F, T, E, F, T, E, E, F]), ([T, E, E, F, E, T, F, T, E, F, T, E, E, F], [T, E, E, F, E, T, F, T, F, E, T, E, E, F]), ([T, E, E, F, T, E, F, E, T, F, T, E, E, F], [T, E, E, F, T, F, E, E, T, F, T, E, E, F]), ([T, E, E, F, T, E, F, T, E, F, E, T, E, F], [T, E, F, E, T, E, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6300 (And.intro z_4557 (And.intro z_6128 (And.intro z_6310 trivial))))

theorem z_6312 : le (tf [T, E, F, E, E, T, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, E, T, E, F] [([E, T, F, E, E, T, T, F, E, F, E, T, E, F], [E, T, F, E, E, T, T, F, E, F, E, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, E, T, E, F], [T, E, F, E, E, T, E, F, T, F, E, T, F, E]), ([T, E, F, E, E, T, T, F, E, F, E, E, T, F], [T, F, E, E, E, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_4861 (And.intro z_4037 trivial)))

theorem z_6313 : le (tf [E, F, T, E, T, E, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, T, F, E, E, T, F] [([E, F, E, T, T, E, F, E, T, F, E, E, T, F], [E, F, E, T, T, F, E, E, T, F, E, E, T, F]), ([E, F, T, E, E, T, F, E, T, F, E, E, T, F], [E, F, T, E, E, T, F, E, T, F, E, F, T, E]), ([E, F, T, E, T, E, F, E, E, F, T, E, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5301 (And.intro z_745 (And.intro z_5276 trivial)))

theorem z_6314 : le (tf [E, F, T, E, T, E, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, T, F, E, F, E, E, T, F] [([E, F, E, T, T, E, T, F, E, F, E, E, T, F], [E, F, E, T, T, F, T, E, E, F, E, E, T, F]), ([E, F, T, E, E, T, T, F, E, F, E, E, T, F], [E, F, T, E, E, T, T, F, E, F, E, F, T, E]), ([E, F, T, E, T, E, E, F, T, F, E, E, T, F], [E, F, T, E, T, E, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4244 (And.intro z_752 (And.intro z_6313 trivial)))

theorem z_6315 : le (tf [T, F, E, E, T, E, T, E, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, E, F, F, E, E, T, F] [([E, F, T, E, T, E, T, E, F, F, E, E, T, F], [E, F, T, E, T, E, T, F, E, F, E, E, T, F]), ([T, F, E, E, E, T, T, E, F, F, E, E, T, F], [T, F, E, E, E, T, T, F, E, F, E, E, T, F]), ([T, F, E, E, T, E, E, T, F, F, E, E, T, F], [T, F, E, E, T, E, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6314 (And.intro z_4037 (And.intro z_6309 trivial)))

theorem z_6316 : le (tf [T, E, F, E, T, E, T, E, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, E, F, F, E, T, E, F] [([E, T, F, E, T, E, T, E, F, F, E, T, E, F], [E, T, F, E, T, E, T, F, E, F, E, T, E, F]), ([T, E, F, E, E, T, T, E, F, F, E, T, E, F], [T, E, F, E, E, T, T, F, E, F, E, T, E, F]), ([T, E, F, E, T, E, E, T, F, F, E, T, E, F], [T, E, F, E, T, E, F, T, E, F, E, T, E, F]), ([T, E, F, E, T, E, T, E, F, F, E, E, T, F], [T, F, E, E, T, E, T, E, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6301 (And.intro z_6312 (And.intro z_6310 (And.intro z_6315 trivial))))

theorem z_6317 : le (tf [T, E, E, F, T, E, T, E, F, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, E, F, F, T, E, E, F] [([E, T, E, F, T, E, T, E, F, F, T, E, E, F], [E, T, F, E, T, E, T, E, F, F, T, E, E, F]), ([T, E, E, F, E, T, T, E, F, F, T, E, E, F], [T, E, E, F, E, T, T, F, E, F, T, E, E, F]), ([T, E, E, F, T, E, E, T, F, F, T, E, E, F], [T, E, E, F, T, E, F, T, E, F, T, E, E, F]), ([T, E, E, F, T, E, T, E, F, F, E, T, E, F], [T, E, F, E, T, E, T, E, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6302 (And.intro z_5015 (And.intro z_6311 (And.intro z_6316 trivial))))

theorem z_6318 : le (tf [T, E, F, E, T, T, E, E, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, F, F, E, E, T, F] [([E, T, F, E, T, T, E, E, F, F, E, E, T, F], [E, T, F, E, T, T, E, F, E, F, E, E, T, F]), ([T, E, F, E, T, E, T, E, F, F, E, E, T, F], [T, F, E, E, T, E, T, E, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6305 (And.intro z_6315 trivial))

theorem z_6319 : le (tf [T, E, E, F, T, T, E, E, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, E, F, F, E, T, E, F] [([E, T, E, F, T, T, E, E, F, F, E, T, E, F], [E, T, F, E, T, T, E, E, F, F, E, T, E, F]), ([T, E, E, F, T, E, T, E, F, F, E, T, E, F], [T, E, F, E, T, E, T, E, F, F, E, T, E, F]), ([T, E, E, F, T, T, E, E, F, F, E, E, T, F], [T, E, F, E, T, T, E, E, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6306 (And.intro z_6316 (And.intro z_6318 trivial)))

theorem z_6320 : le (tf [F, F, E, E, E, E, E, F, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, F, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6321 : le (tf [F, F, E, E, E, E, E, T, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, T, F, E, T, T, T, F] [([F, F, E, E, E, E, E, E, F, T, T, T, T, F], [F, F, E, E, E, E, E, F, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6320 trivial)

theorem z_6322 : le (tf [F, F, E, E, E, E, E, T, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, T, T, F, E, T, T, F] [([F, F, E, E, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, E, T, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6321 trivial)

theorem z_6323 : le (tf [F, F, E, E, E, E, E, T, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, E, T, T, T, F, E, T, F] [([F, F, E, E, E, E, E, T, T, E, F, T, T, F], [F, F, E, E, E, E, E, T, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6322 trivial)

theorem z_6324 : le (tf [F, F, E, E, E, E, T, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, E, T, E, F, T, T, F] [([F, F, E, E, E, E, E, T, T, E, F, T, T, F], [F, F, E, E, E, E, E, T, T, F, E, T, T, F]), ([F, F, E, E, E, E, T, E, E, T, F, T, T, F], [F, F, E, E, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6322 (And.intro z_6231 trivial))

theorem z_6325 : le (tf [F, E, F, E, E, E, T, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, T, T, F, E, T, F] [([F, E, F, E, E, E, E, T, T, T, F, E, T, F], [F, F, E, E, E, E, E, T, T, T, F, E, T, F]), ([F, E, F, E, E, E, T, E, T, E, F, T, T, F], [F, F, E, E, E, E, T, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6323 (And.intro z_6324 trivial))

theorem z_6326 : le (tf [F, E, F, E, E, E, T, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, E, E, F, T, T, F] [([F, E, F, E, E, E, T, E, T, E, F, T, T, F], [F, F, E, E, E, E, T, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6324 trivial)

theorem z_6327 : le (tf [F, E, E, F, E, E, T, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, E, T, F, E, T, F] [([F, E, E, F, E, E, T, E, T, T, F, E, T, F], [F, E, F, E, E, E, T, E, T, T, F, E, T, F]), ([F, E, E, F, E, E, T, T, E, E, F, T, T, F], [F, E, F, E, E, E, T, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6325 (And.intro z_6326 trivial))

theorem z_6328 : le (tf [F, E, E, E, F, E, T, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, T, E, F, E, T, F] [([F, E, E, E, F, E, T, T, E, T, F, E, T, F], [F, E, E, F, E, E, T, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6327 trivial)

theorem z_6329 : le (tf [F, E, E, E, F, E, T, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, F, T, E, E, T, F] [([F, E, E, E, F, E, T, T, F, E, T, E, T, F], [F, E, E, E, F, E, T, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3219 trivial)

theorem z_6330 : le (tf [F, E, E, E, T, F, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, F, T, E, E, T, F] [([F, E, E, E, E, F, T, T, F, T, E, E, T, F], [F, E, E, E, F, E, T, T, F, T, E, E, T, F]), ([F, E, E, E, T, F, E, T, F, E, T, E, T, F], [F, E, E, E, T, F, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6329 (And.intro z_3226 trivial))

theorem z_6331 : le (tf [F, E, E, E, T, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, T, E, F, E, T, F] [([F, E, E, E, E, F, T, T, T, E, F, E, T, F], [F, E, E, E, F, E, T, T, T, E, F, E, T, F]), ([F, E, E, E, T, F, E, T, E, T, F, E, T, F], [F, E, E, E, T, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6328 (And.intro z_6330 trivial))

theorem z_6332 : le (tf [F, E, E, E, T, T, F, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, F, T, E, E, T, F] [([F, E, E, E, T, E, F, T, F, T, E, E, T, F], [F, E, E, E, T, F, E, T, F, T, E, E, T, F]), ([F, E, E, E, T, T, F, E, F, E, T, E, T, F], [F, E, E, E, T, T, F, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6330 (And.intro z_3227 trivial))

theorem z_6333 : le (tf [F, E, E, E, T, T, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, E, F, E, T, F] [([F, E, E, E, T, E, F, T, T, E, F, E, T, F], [F, E, E, E, T, F, E, T, T, E, F, E, T, F]), ([F, E, E, E, T, T, F, E, E, T, F, E, T, F], [F, E, E, E, T, T, F, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6331 (And.intro z_6332 trivial))

theorem z_6334 : le (tf [F, E, E, E, T, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, E, F, E, T, F] [([F, E, E, E, T, T, E, F, T, E, F, E, T, F], [F, E, E, E, T, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6333 trivial)

theorem z_6335 : le (tf [F, E, F, E, E, T, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, T, E, F, T, T, F] [([F, E, F, E, E, E, T, E, T, E, F, T, T, F], [F, F, E, E, E, E, T, E, T, E, F, T, T, F]), ([F, E, F, E, E, T, E, E, E, T, F, T, T, F], [F, E, F, E, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6324 (And.intro z_6234 trivial))

theorem z_6336 : le (tf [F, E, E, F, E, T, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, T, T, F, E, T, F] [([F, E, E, F, E, E, T, E, T, T, F, E, T, F], [F, E, F, E, E, E, T, E, T, T, F, E, T, F]), ([F, E, E, F, E, T, E, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6325 (And.intro z_6335 trivial))

theorem z_6337 : le (tf [F, E, E, F, E, T, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, F, T, E, T, F] [([F, E, E, F, E, E, T, T, E, F, T, E, T, F], [F, E, E, F, E, E, T, T, E, F, T, F, T, E]), ([F, E, E, F, E, T, E, E, T, F, T, E, T, F], [F, E, E, F, E, T, E, E, T, F, T, F, T, E]), ([F, E, E, F, E, T, E, T, E, F, E, T, T, F], [F, E, E, F, E, T, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3198 (And.intro z_3235 (And.intro z_6235 trivial)))

theorem z_6338 : le (tf [F, E, E, F, E, T, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, T, E, F, T, F] [([F, E, E, F, E, E, T, T, E, T, E, F, T, F], [F, E, E, F, E, E, T, T, E, T, F, E, T, F]), ([F, E, E, F, E, T, E, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, E, T, T, F, E, T, F]), ([F, E, E, F, E, T, E, T, E, E, T, F, T, F], [F, E, E, F, E, T, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6327 (And.intro z_6336 (And.intro z_6337 trivial)))

theorem z_6339 : le (tf [F, F, E, E, E, E, T, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, E, E, F, T, T, T, F] [([F, F, E, E, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, E, T, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6321 trivial)

theorem z_6340 : le (tf [F, E, F, E, E, E, T, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, T, F, E, T, T, F] [([F, E, F, E, E, E, E, T, T, F, E, T, T, F], [F, F, E, E, E, E, E, T, T, F, E, T, T, F]), ([F, E, F, E, E, E, T, E, E, F, T, T, T, F], [F, F, E, E, E, E, T, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6322 (And.intro z_6339 trivial))

theorem z_6341 : le (tf [F, E, F, E, E, T, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, E, F, T, T, T, F] [([F, E, F, E, E, E, T, E, E, F, T, T, T, F], [F, F, E, E, E, E, T, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6339 trivial)

theorem z_6342 : le (tf [F, E, E, F, E, T, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, E, T, F, E, T, T, F] [([F, E, E, F, E, E, T, E, T, F, E, T, T, F], [F, E, F, E, E, E, T, E, T, F, E, T, T, F]), ([F, E, E, F, E, T, E, E, E, F, T, T, T, F], [F, E, F, E, E, T, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6340 (And.intro z_6341 trivial))

theorem z_6343 : le (tf [F, F, E, E, T, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, E, E, F, T, T, T, F] [([F, F, E, E, E, T, E, E, E, F, T, T, T, F], [F, F, E, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6233 trivial)

theorem z_6344 : le (tf [F, E, F, T, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, E, F, T, T, T, F] [([F, E, F, E, T, E, E, E, E, F, T, T, T, F], [F, F, E, E, T, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6343 trivial)

theorem z_6345 : le (tf [F, E, E, T, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, T, F, E, T, T, F] [([F, E, E, E, F, T, E, E, T, F, E, T, T, F], [F, E, E, F, E, T, E, E, T, F, E, T, T, F]), ([F, E, E, T, F, E, E, E, E, F, T, T, T, F], [F, E, F, T, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6342 (And.intro z_6344 trivial))

theorem z_6346 : le (tf [F, E, E, T, F, E, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, E, T, T, F, E, T, F] [([F, E, E, E, F, T, E, E, T, T, F, E, T, F], [F, E, E, F, E, T, E, E, T, T, F, E, T, F]), ([F, E, E, T, F, E, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6336 (And.intro z_6345 trivial))

theorem z_6347 : le (tf [F, E, E, T, F, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, F, T, E, T, F] [([F, E, E, E, F, T, E, T, E, F, T, E, T, F], [F, E, E, F, E, T, E, T, E, F, T, E, T, F]), ([F, E, E, T, F, E, E, E, T, F, T, E, T, F], [F, E, E, T, F, E, E, E, T, F, T, F, T, E]), ([F, E, E, T, F, E, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6337 (And.intro z_3237 (And.intro z_6243 trivial)))

theorem z_6348 : le (tf [F, E, E, T, F, E, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, T, E, F, T, F] [([F, E, E, E, F, T, E, T, E, T, E, F, T, F], [F, E, E, F, E, T, E, T, E, T, E, F, T, F]), ([F, E, E, T, F, E, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, F, E, T, F]), ([F, E, E, T, F, E, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6338 (And.intro z_6346 (And.intro z_6347 trivial)))

theorem z_6349 : le (tf [F, E, E, T, E, F, E, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, E, E, F, T, F] [([F, E, E, E, T, F, E, T, T, E, E, F, T, F], [F, E, E, E, T, F, E, T, T, E, F, E, T, F]), ([F, E, E, T, E, F, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6331 (And.intro z_6348 trivial))

theorem z_6350 : le (tf [F, E, E, F, E, T, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, E, F, T, T, F] [([F, E, E, F, E, E, T, T, E, E, F, T, T, F], [F, E, F, E, E, E, T, T, E, E, F, T, T, F]), ([F, E, E, F, E, T, E, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6326 (And.intro z_6335 trivial))

theorem z_6351 : le (tf [F, E, E, T, F, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, E, F, T, T, F] [([F, E, E, E, F, T, E, T, E, E, F, T, T, F], [F, E, E, F, E, T, E, T, E, E, F, T, T, F]), ([F, E, E, T, F, E, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6350 (And.intro z_6345 trivial))

theorem z_6352 : le (tf [F, E, E, T, E, F, E, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, E, T, F, E, T, F] [([F, E, E, E, T, F, E, T, E, T, F, E, T, F], [F, E, E, E, T, F, E, T, F, T, E, E, T, F]), ([F, E, E, T, E, F, E, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, E, T, T, F, E, T, F]), ([F, E, E, T, E, F, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6330 (And.intro z_6346 (And.intro z_6351 trivial)))

theorem z_6353 : le (tf [F, E, E, T, F, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, T, E, E, E, E, F, T, T, F] [([F, E, E, T, F, E, T, E, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6244 trivial)

theorem z_6354 : le (tf [F, E, E, T, E, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, E, T, F, E, T, F] [([F, E, E, E, T, T, F, E, E, T, F, E, T, F], [F, E, E, E, T, T, F, E, F, T, E, E, T, F]), ([F, E, E, T, E, E, F, T, E, T, F, E, T, F], [F, E, E, T, E, F, E, T, E, T, F, E, T, F]), ([F, E, E, T, E, T, F, E, E, E, F, T, T, F], [F, E, E, T, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6332 (And.intro z_6352 (And.intro z_6353 trivial)))

theorem z_6355 : le (tf [F, E, E, T, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, T, E, E, F, T, F] [([F, E, E, E, T, T, F, E, T, E, E, F, T, F], [F, E, E, E, T, T, F, E, T, E, F, E, T, F]), ([F, E, E, T, E, E, F, T, T, E, E, F, T, F], [F, E, E, T, E, F, E, T, T, E, E, F, T, F]), ([F, E, E, T, E, T, F, E, E, T, E, F, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6333 (And.intro z_6349 (And.intro z_6354 trivial)))

theorem z_6356 : le (tf [F, E, E, T, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, E, E, F, T, F] [([F, E, E, E, T, T, T, F, E, E, E, F, T, F], [F, E, E, E, T, T, T, F, E, E, F, E, T, F]), ([F, E, E, T, E, T, E, F, T, E, E, F, T, F], [F, E, E, T, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6334 (And.intro z_6355 trivial))

theorem z_6357 : le (tf [F, E, E, E, T, T, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, F, E, E, T, F] [([F, E, E, E, T, T, F, E, T, F, E, E, T, F], [F, E, E, E, T, T, F, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3232 trivial)

theorem z_6358 : le (tf [F, E, E, T, E, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, T, F, E, E, T, F] [([F, E, E, E, T, T, F, E, T, F, E, E, T, F], [F, E, E, E, T, T, F, E, T, F, E, F, T, E]), ([F, E, E, T, E, E, F, T, T, F, E, E, T, F], [F, E, E, T, E, E, F, T, T, F, E, F, T, E]), ([F, E, E, T, E, T, F, E, E, F, T, E, T, F], [F, E, E, T, E, T, F, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3232 (And.intro z_3257 (And.intro z_3245 trivial)))

theorem z_6359 : le (tf [F, E, E, T, E, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, T, E, E, F, E, T, F] [([F, E, E, E, T, T, F, T, E, E, F, E, T, F], [F, E, E, E, T, T, F, T, E, F, E, E, T, F]), ([F, E, E, T, E, T, F, E, T, E, F, E, T, F], [F, E, E, T, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6357 (And.intro z_6358 trivial))

theorem z_6360 : le (tf [F, E, E, T, T, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, E, T, F, E, T, F] [([F, E, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F]), ([F, E, E, T, T, F, E, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6245 (And.intro z_6264 trivial))

theorem z_6361 : le (tf [F, E, E, T, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, T, E, E, F, T, F] [([F, E, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, E, F, T, F]), ([F, E, E, T, T, F, E, E, E, T, E, F, T, F], [F, E, E, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6246 (And.intro z_6360 trivial))

theorem z_6362 : le (tf [F, E, E, T, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, F, T, E, E, E, F, T, F] [([F, E, E, T, E, T, F, T, E, E, E, F, T, F], [F, E, E, T, E, T, F, T, E, E, F, E, T, F]), ([F, E, E, T, T, E, F, E, T, E, E, F, T, F], [F, E, E, T, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6359 (And.intro z_6361 trivial))

theorem z_6363 : le (tf [F, E, E, T, T, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, T, E, F, E, E, F, T, F] [([F, E, E, T, E, T, T, E, F, E, E, F, T, F], [F, E, E, T, E, T, T, F, E, E, E, F, T, F]), ([F, E, E, T, T, E, E, T, F, E, E, F, T, F], [F, E, E, T, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6356 (And.intro z_6362 trivial))

theorem z_6364 : le (tf [E, F, E, T, T, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, E, F, E, E, F, T, F] [([E, F, E, T, T, E, T, E, F, E, E, F, T, F], [F, E, E, T, T, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6363 trivial)

theorem z_6365 : le (tf [E, E, F, T, T, T, E, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, E, E, F, E, T, F, E, F] [([E, E, F, T, T, E, T, E, F, E, T, F, E, F], [E, E, F, T, T, E, T, E, F, E, T, F, F, E]), ([E, E, F, T, T, T, E, E, F, E, E, F, T, F], [E, F, E, T, T, T, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3379 (And.intro z_6364 trivial))

theorem z_6366 : le (tf [F, E, E, F, E, T, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, E, T, F, T, F] [([F, E, E, F, E, T, E, T, E, E, T, F, T, F], [F, E, E, F, E, T, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6337 trivial)

theorem z_6367 : le (tf [F, E, E, T, F, E, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, E, T, F, T, F] [([F, E, E, E, F, T, T, E, E, E, T, F, T, F], [F, E, E, F, E, T, T, E, E, E, T, F, T, F]), ([F, E, E, T, F, E, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6366 (And.intro z_6347 trivial))

theorem z_6368 : le (tf [F, E, E, T, T, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, E, E, T, F, T, F] [([F, E, E, T, E, F, T, E, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6367 trivial)

theorem z_6369 : le (tf [F, E, E, T, T, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, F, E, E, T, E, F, T, F] [([F, E, E, T, E, T, F, E, E, T, E, F, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F]), ([F, E, E, T, T, E, F, E, E, E, T, F, T, F], [F, E, E, T, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6354 (And.intro z_6368 trivial))

theorem z_6370 : le (tf [F, E, E, T, T, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, F, T, E, E, F, T, F] [([F, E, E, T, E, T, E, F, T, E, E, F, T, F], [F, E, E, T, E, T, F, E, T, E, E, F, T, F]), ([F, E, E, T, T, E, E, F, E, T, E, F, T, F], [F, E, E, T, T, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6355 (And.intro z_6369 trivial))

theorem z_6371 : le (tf [E, F, E, T, T, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, F, E, E, E, F, T, F] [([E, F, E, T, E, T, T, F, E, E, E, F, T, F], [F, E, E, T, E, T, T, F, E, E, E, F, T, F]), ([E, F, E, T, T, E, E, F, T, E, E, F, T, F], [F, E, E, T, T, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6356 (And.intro z_6370 trivial))

theorem z_6372 : le (tf [F, E, E, E, T, F, T, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, F, E, E, T, F] [([F, E, E, E, T, F, E, T, T, F, E, E, T, F], [F, E, E, F, T, E, E, T, T, F, E, E, T, F]), ([F, E, E, E, T, F, T, E, E, F, T, E, T, F], [F, E, E, E, T, F, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5028 (And.intro z_3313 trivial))

theorem z_6373 : le (tf [F, E, E, T, E, F, T, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, E, F, E, T, F] [([F, E, E, E, T, F, T, E, T, E, F, E, T, F], [F, E, E, E, T, F, T, E, T, F, E, E, T, F]), ([F, E, E, T, E, F, E, T, T, E, F, E, T, F], [F, E, E, T, F, E, E, T, T, E, F, E, T, F]), ([F, E, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6372 (And.intro z_6240 (And.intro z_6245 trivial)))

theorem z_6374 : le (tf [F, E, E, T, E, T, E, F, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, E, F, E, T, F] [([F, E, E, E, T, T, E, F, T, E, F, E, T, F], [F, E, E, E, T, T, F, E, T, E, F, E, T, F]), ([F, E, E, T, E, E, T, F, T, E, F, E, T, F], [F, E, E, T, E, F, T, E, T, E, F, E, T, F]), ([F, E, E, T, E, T, E, F, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6333 (And.intro z_6373 (And.intro z_6354 trivial)))

theorem z_6375 : le (tf [E, F, E, T, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, E, F, E, T, F] [([E, F, E, E, T, T, T, F, E, E, F, E, T, F], [F, E, E, E, T, T, T, F, E, E, F, E, T, F]), ([E, F, E, T, E, T, E, F, T, E, F, E, T, F], [F, E, E, T, E, T, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6334 (And.intro z_6374 trivial))

theorem z_6376 : le (tf [F, E, E, T, E, E, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, E, F, E, T, F] [([F, E, E, E, T, E, F, T, T, E, F, E, T, F], [F, E, E, E, T, F, E, T, T, E, F, E, T, F]), ([F, E, E, T, E, E, F, T, E, T, F, E, T, F], [F, E, E, T, E, F, E, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6331 (And.intro z_6352 trivial))

theorem z_6377 : le (tf [E, F, E, T, E, T, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, E, F, E, T, F] [([E, F, E, E, T, T, F, E, T, E, F, E, T, F], [F, E, E, E, T, T, F, E, T, E, F, E, T, F]), ([E, F, E, T, E, E, F, T, T, E, F, E, T, F], [F, E, E, T, E, E, F, T, T, E, F, E, T, F]), ([E, F, E, T, E, T, F, E, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6333 (And.intro z_6376 (And.intro z_6354 trivial)))

theorem z_6378 : le (tf [F, T, E, F, E, E, E, E, F, T, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, F, T, E, F, T, T] [([F, E, T, F, E, E, E, E, F, T, E, F, T, T], [F, F, T, E, E, E, E, E, F, T, E, F, T, T]), ([F, T, E, F, E, E, E, E, F, E, T, F, T, T], [F, T, F, E, E, E, E, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3752 (And.intro z_3275 trivial))

theorem z_6379 : le (tf [F, T, E, E, F, E, E, E, F, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, F, T, T, F, E, T] [([F, E, T, E, F, E, E, E, F, T, T, F, E, T], [F, E, T, F, E, E, E, E, F, T, T, F, E, T]), ([F, T, E, E, F, E, E, E, F, T, E, F, T, T], [F, T, E, F, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3753 (And.intro z_6378 trivial))

theorem z_6380 : le (tf [F, T, E, E, E, F, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, F, T, T, F, T, E] [([F, E, T, E, E, F, E, E, F, T, T, F, T, E], [F, E, T, E, F, E, E, E, F, T, T, F, T, E]), ([F, T, E, E, E, F, E, E, F, T, T, F, E, T], [F, T, E, E, F, E, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3754 (And.intro z_6379 trivial))

theorem z_6381 : le (tf [F, T, E, E, F, E, E, T, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, F, E, E, F, T, T] [([F, E, T, E, F, E, E, T, F, E, E, F, T, T], [F, E, T, F, E, E, E, T, F, E, E, F, T, T]), ([F, T, E, E, F, E, E, E, F, T, E, F, T, T], [F, T, E, F, E, E, E, E, F, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3755 (And.intro z_6378 trivial))

theorem z_6382 : le (tf [F, T, E, E, E, F, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, F, E, T, F, E, T] [([F, E, T, E, E, F, E, T, F, E, T, F, E, T], [F, E, T, E, F, E, E, T, F, E, T, F, E, T]), ([F, T, E, E, E, F, E, E, F, T, T, F, E, T], [F, T, E, E, F, E, E, E, F, T, T, F, E, T]), ([F, T, E, E, E, F, E, T, F, E, E, F, T, T], [F, T, E, E, F, E, E, T, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3756 (And.intro z_6379 (And.intro z_6381 trivial)))

theorem z_6383 : le (tf [F, T, E, E, E, E, F, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, F, E, T, F, T, E] [([F, E, T, E, E, E, F, T, F, E, T, F, T, E], [F, E, T, E, E, F, E, T, F, E, T, F, T, E]), ([F, T, E, E, E, E, F, E, F, T, T, F, T, E], [F, T, E, E, E, F, E, E, F, T, T, F, T, E]), ([F, T, E, E, E, E, F, T, F, E, T, F, E, T], [F, T, E, E, E, F, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3757 (And.intro z_6380 (And.intro z_6382 trivial)))

theorem z_6384 : le (tf [F, T, E, E, E, E, F, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, F, T, E, E, T, F] [([F, E, T, E, E, E, F, T, F, T, E, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, E, T, F]), ([F, T, E, E, E, E, F, T, F, E, T, E, T, F], [F, T, E, E, E, E, F, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6247 (And.intro z_6383 trivial))

theorem z_6385 : le (tf [F, T, E, E, E, E, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, E, F, E, T, F] [([F, E, T, E, E, E, F, T, T, E, F, E, T, F], [F, E, T, E, E, F, E, T, T, E, F, E, T, F]), ([F, T, E, E, E, E, F, T, E, T, F, E, T, F], [F, T, E, E, E, E, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6248 (And.intro z_6384 trivial))

theorem z_6386 : le (tf [E, F, E, T, F, T, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, E, T, F, E, T, F] [([E, F, E, T, F, E, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F]), ([E, F, E, T, F, T, E, E, E, E, F, T, T, F], [F, E, E, T, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6245 (And.intro z_6353 trivial))

theorem z_6387 : le (tf [E, T, F, F, E, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, F, T, E, E, T, F] [([E, T, F, F, E, E, E, T, F, E, T, E, T, F], [E, T, F, F, E, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2279 trivial)

theorem z_6388 : le (tf [F, T, F, E, E, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, E, F, E, T, T, T, F] [([F, E, F, T, E, E, E, E, F, E, T, T, T, F], [F, F, E, T, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6241 trivial)

theorem z_6389 : le (tf [F, T, E, F, E, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, F, T, E, T, T, F] [([F, E, T, F, E, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, E, F, E, T, E, T, T, F]), ([F, T, E, F, E, E, E, E, F, E, T, T, T, F], [F, T, F, E, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5959 (And.intro z_6388 trivial))

theorem z_6390 : le (tf [E, T, F, F, E, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, F, E, E, T, T, F] [([E, T, F, F, E, E, E, E, F, T, E, T, T, F], [F, T, E, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6389 trivial)

theorem z_6391 : le (tf [E, T, F, F, E, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, E, F, E, T, T, F] [([E, T, F, F, E, E, E, T, E, F, E, T, T, F], [E, T, F, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6390 trivial)

theorem z_6392 : le (tf [E, T, F, F, E, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, E, T, F, E, T, F] [([E, T, F, F, E, E, E, T, E, T, F, E, T, F], [E, T, F, F, E, E, E, T, F, T, E, E, T, F]), ([E, T, F, F, E, E, T, E, E, E, F, T, T, F], [E, T, F, F, E, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6387 (And.intro z_6391 trivial))

theorem z_6393 : le (tf [E, T, F, F, E, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, E, E, F, T, T, F] [([E, T, F, F, E, E, T, E, E, E, F, T, T, F], [E, T, F, F, E, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6391 trivial)

theorem z_6394 : le (tf [E, T, F, E, F, T, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, E, T, F, E, T, F] [([E, E, F, T, F, T, E, E, E, T, F, E, T, F], [E, F, E, T, F, T, E, E, E, T, F, E, T, F]), ([E, T, F, E, F, E, T, E, E, T, F, E, T, F], [E, T, F, F, E, E, T, E, E, T, F, E, T, F]), ([E, T, F, E, F, T, E, E, E, E, F, T, T, F], [E, T, F, F, E, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6386 (And.intro z_6392 (And.intro z_6393 trivial)))

theorem z_6395 : le (tf [E, T, F, E, E, T, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, E, F, E, T, F] [([E, E, F, T, E, T, F, E, T, E, F, E, T, F], [E, F, E, T, E, T, F, E, T, E, F, E, T, F]), ([E, T, F, E, E, E, F, T, T, E, F, E, T, F], [F, T, E, E, E, E, F, T, T, E, F, E, T, F]), ([E, T, F, E, E, T, F, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6377 (And.intro z_6385 (And.intro z_6394 trivial)))

theorem z_6396 : le (tf [E, T, F, E, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, F, E, T, F] [([E, E, F, T, E, T, T, F, E, E, F, E, T, F], [E, F, E, T, E, T, T, F, E, E, F, E, T, F]), ([E, T, F, E, E, T, E, F, T, E, F, E, T, F], [E, T, F, E, E, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6375 (And.intro z_6395 trivial))

theorem z_6397 : le (tf [E, F, E, T, T, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, E, T, E, E, F, T, F] [([E, F, E, T, E, T, F, E, T, E, E, F, T, F], [F, E, E, T, E, T, F, E, T, E, E, F, T, F]), ([E, F, E, T, T, E, F, E, E, T, E, F, T, F], [F, E, E, T, T, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6355 (And.intro z_6369 trivial))

theorem z_6398 : le (tf [F, E, E, F, T, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, E, E, F, T, T, F] [([F, E, E, F, E, T, T, E, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, F, E, T, T, F]), ([F, E, E, F, T, E, E, T, E, E, F, T, T, F], [F, E, E, F, T, E, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6236 (And.intro z_6249 trivial))

theorem z_6399 : le (tf [F, E, E, E, T, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, E, T, F, E, T, F] [([F, E, E, E, T, F, E, T, E, T, F, E, T, F], [F, E, E, E, T, F, E, T, F, T, E, E, T, F]), ([F, E, E, E, T, F, T, E, E, E, F, T, T, F], [F, E, E, F, T, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6330 (And.intro z_6398 trivial))

theorem z_6400 : le (tf [F, E, E, T, E, F, T, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, T, E, F, T, F] [([F, E, E, E, T, F, T, E, E, T, E, F, T, F], [F, E, E, E, T, F, T, E, E, T, F, E, T, F]), ([F, E, E, T, E, F, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, E, T, E, T, E, F, T, F]), ([F, E, E, T, E, F, T, E, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6399 (And.intro z_6348 (And.intro z_6367 trivial)))

theorem z_6401 : le (tf [E, F, E, T, T, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, E, T, E, F, T, F] [([E, F, E, T, E, F, T, E, E, T, E, F, T, F], [F, E, E, T, E, F, T, E, E, T, E, F, T, F]), ([E, F, E, T, T, F, E, E, E, E, T, F, T, F], [F, E, E, T, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6400 (And.intro z_6368 trivial))

theorem z_6402 : le (tf [F, E, E, E, F, T, T, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, E, T, E, F, T, F] [([F, E, E, E, F, T, E, T, E, T, E, F, T, F], [F, E, E, F, E, T, E, T, E, T, E, F, T, F]), ([F, E, E, E, F, T, T, E, E, E, T, F, T, F], [F, E, E, F, E, T, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6338 (And.intro z_6366 trivial))

theorem z_6403 : le (tf [E, F, E, T, F, E, T, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, E, T, E, F, T, F] [([E, F, E, E, F, T, T, E, E, T, E, F, T, F], [F, E, E, E, F, T, T, E, E, T, E, F, T, F]), ([E, F, E, T, F, E, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, E, T, E, T, E, F, T, F]), ([E, F, E, T, F, E, T, E, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6402 (And.intro z_6348 (And.intro z_6367 trivial)))

theorem z_6404 : le (tf [F, T, E, F, E, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, T, E, F, T, T, F] [([F, E, T, F, E, E, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, E, T, F, E, T, T, F]), ([F, T, E, F, E, E, E, E, E, T, F, T, T, F], [F, T, E, F, E, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6251 (And.intro z_6389 trivial))

theorem z_6405 : le (tf [E, T, F, F, E, E, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, T, F, E, T, F] [([E, T, F, F, E, E, E, E, T, E, F, T, T, F], [F, T, E, F, E, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6404 trivial)

theorem z_6406 : le (tf [E, T, F, F, E, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, E, F, T, E, T, F] [([E, T, F, F, E, E, E, E, T, F, T, E, T, F], [E, T, F, F, E, E, E, F, T, E, T, E, T, F]), ([E, T, F, F, E, E, E, T, E, F, E, T, T, F], [E, T, F, F, E, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5951 (And.intro z_6390 trivial))

theorem z_6407 : le (tf [E, T, F, F, E, E, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, E, T, E, F, T, F] [([E, T, F, F, E, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, E, T, T, F, E, T, F]), ([E, T, F, F, E, E, E, T, E, E, T, F, T, F], [E, T, F, F, E, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6405 (And.intro z_6406 trivial))

theorem z_6408 : le (tf [E, T, F, F, E, E, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, E, E, T, F, T, F] [([E, T, F, F, E, E, E, T, E, E, T, F, T, F], [E, T, F, F, E, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6406 trivial)

theorem z_6409 : le (tf [E, T, F, E, F, E, T, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, E, T, E, F, T, F] [([E, E, F, T, F, E, T, E, E, T, E, F, T, F], [E, F, E, T, F, E, T, E, E, T, E, F, T, F]), ([E, T, F, E, F, E, E, T, E, T, E, F, T, F], [E, T, F, F, E, E, E, T, E, T, E, F, T, F]), ([E, T, F, E, F, E, T, E, E, E, T, F, T, F], [E, T, F, F, E, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6403 (And.intro z_6407 (And.intro z_6408 trivial)))

theorem z_6410 : le (tf [E, T, F, F, E, T, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, E, F, T, E, T, F] [([E, T, F, F, E, E, T, E, E, F, T, E, T, F], [E, T, F, F, E, E, T, E, E, F, T, F, T, E]), ([E, T, F, F, E, T, E, E, E, F, E, T, T, F], [E, T, F, F, E, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2292 (And.intro z_6220 trivial))

theorem z_6411 : le (tf [E, T, F, F, T, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, T, E, E, E, E, E, T, F, T, F] [([E, T, F, F, E, T, E, E, E, E, T, F, T, F], [E, T, F, F, E, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6410 trivial)

theorem z_6412 : le (tf [E, T, F, E, T, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, T, E, F, T, F] [([E, E, F, T, T, F, E, E, E, T, E, F, T, F], [E, F, E, T, T, F, E, E, E, T, E, F, T, F]), ([E, T, F, E, E, F, T, E, E, T, E, F, T, F], [E, T, F, E, F, E, T, E, E, T, E, F, T, F]), ([E, T, F, E, T, F, E, E, E, E, T, F, T, F], [E, T, F, F, T, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6401 (And.intro z_6409 (And.intro z_6411 trivial)))

theorem z_6413 : le (tf [E, T, F, E, T, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, T, E, E, F, T, F] [([E, E, F, T, T, E, F, E, T, E, E, F, T, F], [E, F, E, T, T, E, F, E, T, E, E, F, T, F]), ([E, T, F, E, E, T, F, E, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, F, E, T, F]), ([E, T, F, E, T, E, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6397 (And.intro z_6395 (And.intro z_6412 trivial)))

theorem z_6414 : le (tf [E, T, F, E, T, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, F, E, E, E, F, T, F] [([E, E, F, T, T, E, T, F, E, E, E, F, T, F], [E, F, E, T, T, E, T, F, E, E, E, F, T, F]), ([E, T, F, E, E, T, T, F, E, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, F, E, T, F]), ([E, T, F, E, T, E, E, F, T, E, E, F, T, F], [E, T, F, E, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6371 (And.intro z_6396 (And.intro z_6413 trivial)))

theorem z_6415 : le (tf [E, T, F, E, T, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, E, F, E, E, F, T, F] [([E, E, F, T, T, T, E, E, F, E, E, F, T, F], [E, F, E, T, T, T, E, E, F, E, E, F, T, F]), ([E, T, F, E, T, E, T, E, F, E, E, F, T, F], [E, T, F, E, T, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6364 (And.intro z_6414 trivial))

theorem z_6416 : le (tf [E, T, E, F, T, E, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, T, F, E, F, T, E, E, F] [([E, E, T, F, T, E, T, F, E, F, T, E, E, F], [E, E, T, F, T, F, T, E, E, F, T, E, E, F]), ([E, T, E, F, E, T, T, F, E, F, T, E, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F]), ([E, T, E, F, T, E, E, F, T, F, T, E, E, F], [E, T, E, F, T, E, E, F, T, F, T, E, F, E]), ([E, T, E, F, T, E, T, F, E, F, E, T, E, F], [E, T, F, E, T, E, T, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6280 (And.intro z_5008 (And.intro z_3539 (And.intro z_6301 trivial))))

theorem z_6417 : le (tf [E, F, T, E, T, E, F, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, E, F, T, T, E, F] [([E, F, E, T, T, E, F, E, E, F, T, T, E, F], [E, F, E, T, T, E, F, E, E, F, T, T, F, E]), ([E, F, T, E, E, T, F, E, E, F, T, T, E, F], [E, F, T, E, E, T, F, E, E, F, T, T, F, E]), ([E, F, T, E, T, E, F, E, E, F, T, E, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2738 (And.intro z_1178 (And.intro z_5276 trivial)))

theorem z_6418 : le (tf [T, F, E, E, T, E, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, F, T, E, T, F] [([E, F, T, E, T, E, F, E, E, F, T, E, T, F], [E, F, T, E, T, F, E, E, E, F, T, E, T, F]), ([T, F, E, E, E, T, F, E, E, F, T, E, T, F], [T, F, E, E, E, T, F, E, E, F, T, F, T, E]), ([T, F, E, E, T, E, F, E, E, F, E, T, T, F], [T, F, E, E, T, F, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5276 (And.intro z_4035 (And.intro z_4116 trivial)))

theorem z_6419 : le (tf [T, F, E, E, T, E, E, F, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, E, F, T, T, E, F] [([E, F, T, E, T, E, E, F, E, F, T, T, E, F], [E, F, T, E, T, E, F, E, E, F, T, T, E, F]), ([T, F, E, E, E, T, E, F, E, F, T, T, E, F], [T, F, E, E, E, T, E, F, E, F, T, T, F, E]), ([T, F, E, E, T, E, E, F, E, F, T, E, T, F], [T, F, E, E, T, E, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6417 (And.intro z_4859 (And.intro z_6418 trivial)))

theorem z_6420 : le (tf [T, F, E, E, T, E, E, F, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, T, F, E, E, T, F] [([E, F, T, E, T, E, E, F, T, F, E, E, T, F], [E, F, T, E, T, E, F, E, T, F, E, E, T, F]), ([T, F, E, E, E, T, E, F, T, F, E, E, T, F], [T, F, E, E, E, T, F, E, T, F, E, E, T, F]), ([T, F, E, E, T, E, E, F, E, F, T, E, T, F], [T, F, E, E, T, E, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6313 (And.intro z_4036 (And.intro z_6418 trivial)))

theorem z_6421 : le (tf [T, E, F, E, T, E, E, F, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, F, T, F, E, T, E, F] [([E, T, F, E, T, E, E, F, T, F, E, T, E, F], [E, T, F, E, T, E, E, F, T, F, E, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, E, T, E, F], [T, E, F, E, E, T, E, F, T, F, E, T, F, E]), ([T, E, F, E, T, E, E, F, E, F, T, T, E, F], [T, F, E, E, T, E, E, F, E, F, T, T, E, F]), ([T, E, F, E, T, E, E, F, T, F, E, E, T, F], [T, F, E, E, T, E, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2737 (And.intro z_4861 (And.intro z_6419 (And.intro z_6420 trivial))))

theorem z_6422 : le (tf [T, E, E, F, T, E, E, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, F, T, F, T, E, E, F] [([E, T, E, F, T, E, E, F, T, F, T, E, E, F], [E, T, E, F, T, E, E, F, T, F, T, E, F, E]), ([T, E, E, F, E, T, E, F, T, F, T, E, E, F], [T, E, F, E, E, T, E, F, T, F, T, E, E, F]), ([T, E, E, F, T, E, E, F, T, F, E, T, E, F], [T, E, F, E, T, E, E, F, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3539 (And.intro z_5014 (And.intro z_6421 trivial)))

theorem z_6423 : le (tf [T, E, F, E, T, E, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, F, E, E, T, F] [([E, T, F, E, T, E, T, F, E, F, E, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, E, T, F]), ([T, E, F, E, E, T, T, F, E, F, E, E, T, F], [T, F, E, E, E, T, T, F, E, F, E, E, T, F]), ([T, E, F, E, T, E, E, F, T, F, E, E, T, F], [T, F, E, E, T, E, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4259 (And.intro z_4037 (And.intro z_6420 trivial)))

theorem z_6424 : le (tf [T, E, E, F, T, E, T, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, E, F, E, T, E, F] [([E, T, E, F, T, E, T, F, E, F, E, T, E, F], [E, T, F, E, T, E, T, F, E, F, E, T, E, F]), ([T, E, E, F, E, T, T, F, E, F, E, T, E, F], [T, E, F, E, E, T, T, F, E, F, E, T, E, F]), ([T, E, E, F, T, E, E, F, T, F, E, T, E, F], [T, E, F, E, T, E, E, F, T, F, E, T, E, F]), ([T, E, E, F, T, E, T, F, E, F, E, E, T, F], [T, E, F, E, T, E, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6301 (And.intro z_6312 (And.intro z_6421 (And.intro z_6423 trivial))))

theorem z_6425 : le (tf [F, E, E, E, T, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, T, T, F, T, E, E, F] [([F, E, E, E, E, T, F, T, T, F, T, E, E, F], [F, E, E, E, F, T, E, T, T, F, T, E, E, F]), ([F, E, E, E, T, E, F, T, T, F, E, T, E, F], [F, E, E, E, T, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6192 (And.intro z_3812 trivial))

theorem z_6426 : le (tf [E, F, E, T, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, T, T, F, T, E, E, F] [([E, F, E, E, T, E, F, T, T, F, T, E, E, F], [F, E, E, E, T, E, F, T, T, F, T, E, E, F]), ([E, F, E, T, E, E, F, T, T, F, E, T, E, F], [E, F, E, T, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6425 (And.intro z_3821 trivial))

theorem z_6427 : le (tf [E, E, F, T, E, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, E, T, F, T, E, E, F] [([E, E, F, E, T, T, F, E, T, F, T, E, E, F], [E, E, F, E, T, T, F, E, T, F, T, E, F, E]), ([E, E, F, T, E, E, F, T, T, F, T, E, E, F], [E, F, E, T, E, E, F, T, T, F, T, E, E, F]), ([E, E, F, T, E, T, F, E, T, F, E, T, E, F], [E, E, F, T, E, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3814 (And.intro z_6426 (And.intro z_3829 trivial)))

theorem z_6428 : le (tf [F, E, E, F, E, E, T, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, E, T, T, F, E, F] [([F, E, E, F, E, E, T, E, T, T, T, F, E, F], [F, E, E, F, E, E, T, E, T, T, T, F, F, E]), ([F, E, E, F, E, E, T, T, E, T, E, F, T, F], [F, E, E, F, E, E, T, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3604 (And.intro z_6327 trivial))

theorem z_6429 : le (tf [F, E, E, E, F, T, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, E, T, T, F, E, F] [([F, E, E, E, F, E, T, T, E, T, T, F, E, F], [F, E, E, F, E, E, T, T, E, T, T, F, E, F]), ([F, E, E, E, F, T, E, E, T, T, T, F, E, F], [F, E, E, E, F, T, E, E, T, T, T, F, F, E]), ([F, E, E, E, F, T, E, T, E, T, E, F, T, F], [F, E, E, F, E, T, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6428 (And.intro z_3605 (And.intro z_6338 trivial)))

theorem z_6430 : le (tf [E, F, E, E, F, T, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, T, E, E, T, T, F, E, F] [([E, F, E, E, F, T, E, T, E, T, T, F, E, F], [F, E, E, E, F, T, E, T, E, T, T, F, E, F]), ([E, F, E, E, F, T, T, E, E, T, E, F, T, F], [F, E, E, E, F, T, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6429 (And.intro z_6402 trivial))

theorem z_6431 : le (tf [E, F, E, T, F, E, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, E, T, T, F, E, F] [([E, F, E, E, F, T, E, T, E, T, T, F, E, F], [F, E, E, E, F, T, E, T, E, T, T, F, E, F]), ([E, F, E, T, F, E, E, E, T, T, T, F, E, F], [E, F, E, T, F, E, E, E, T, T, T, F, F, E]), ([E, F, E, T, F, E, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6429 (And.intro z_3627 (And.intro z_6348 trivial)))

theorem z_6432 : le (tf [E, E, F, T, F, E, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, T, E, E, T, T, F, E, F] [([E, E, F, E, F, T, T, E, E, T, T, F, E, F], [E, F, E, E, F, T, T, E, E, T, T, F, E, F]), ([E, E, F, T, F, E, E, T, E, T, T, F, E, F], [E, F, E, T, F, E, E, T, E, T, T, F, E, F]), ([E, E, F, T, F, E, T, E, E, T, E, F, T, F], [E, F, E, T, F, E, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6430 (And.intro z_6431 (And.intro z_6403 trivial)))

theorem z_6433 : le (tf [E, E, F, T, T, F, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, E, E, T, T, F, E, F] [([E, E, F, T, E, F, T, E, E, T, T, F, E, F], [E, E, F, T, F, E, T, E, E, T, T, F, E, F]), ([E, E, F, T, T, F, E, E, E, T, E, F, T, F], [E, F, E, T, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6432 (And.intro z_6401 trivial))

theorem z_6434 : le (tf [E, E, F, T, T, E, F, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, F, E, T, E, T, F, E, F] [([E, E, F, T, E, T, F, E, T, E, T, F, E, F], [E, E, F, T, E, T, F, E, T, F, T, E, E, F]), ([E, E, F, T, T, E, F, E, E, T, T, F, E, F], [E, E, F, T, T, F, E, E, E, T, T, F, E, F]), ([E, E, F, T, T, E, F, E, T, E, E, F, T, F], [E, F, E, T, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6427 (And.intro z_6433 (And.intro z_6397 trivial)))

theorem z_6435 : le (tf [E, E, F, T, T, E, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, T, F, E, E, T, F, E, F] [([E, E, F, T, E, T, T, F, E, E, T, F, E, F], [E, E, F, T, E, T, T, F, E, E, T, F, F, E]), ([E, E, F, T, T, E, E, F, T, E, T, F, E, F], [E, E, F, T, T, E, F, E, T, E, T, F, E, F]), ([E, E, F, T, T, E, T, F, E, E, E, F, T, F], [E, F, E, T, T, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 (And.intro z_6434 (And.intro z_6371 trivial)))

theorem z_6436 : le (tf [F, E, E, E, F, E, T, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, T, F, T, E, E, F] [([F, E, E, E, F, E, T, T, T, F, E, T, E, F], [F, E, E, E, F, E, T, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_491 trivial)

theorem z_6437 : le (tf [F, E, E, E, T, F, E, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, T, F, T, E, E, F] [([F, E, E, E, E, F, T, T, T, F, T, E, E, F], [F, E, E, E, F, E, T, T, T, F, T, E, E, F]), ([F, E, E, E, T, F, E, T, T, F, E, T, E, F], [F, E, E, E, T, F, E, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6436 (And.intro z_525 trivial))

theorem z_6438 : le (tf [E, F, E, E, T, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, T, E, T, F, T, E, E, F] [([E, F, E, E, T, F, E, T, T, F, T, E, E, F], [F, E, E, E, T, F, E, T, T, F, T, E, E, F]), ([E, F, E, E, T, F, T, E, T, F, E, T, E, F], [E, F, E, E, T, F, T, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6437 (And.intro z_1119 trivial))

theorem z_6439 : le (tf [F, E, E, E, F, T, E, T, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, T, E, T, F, E, F] [([F, E, E, E, F, E, T, T, T, E, T, F, E, F], [F, E, E, E, F, E, T, T, T, F, T, E, E, F]), ([F, E, E, E, F, T, E, T, E, T, T, F, E, F], [F, E, E, E, F, T, E, T, E, T, T, F, F, E]), ([F, E, E, E, F, T, E, T, T, E, E, F, T, F], [F, E, E, E, F, T, E, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6436 (And.intro z_2766 (And.intro z_5246 trivial)))

theorem z_6440 : le (tf [E, F, E, T, F, E, E, T, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, T, E, T, F, E, F] [([E, F, E, E, F, T, E, T, T, E, T, F, E, F], [F, E, E, E, F, T, E, T, T, E, T, F, E, F]), ([E, F, E, T, F, E, E, T, E, T, T, F, E, F], [E, F, E, T, F, E, E, T, E, T, T, F, F, E]), ([E, F, E, T, F, E, E, T, T, E, E, F, T, F], [E, F, E, T, F, E, E, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6439 (And.intro z_2844 (And.intro z_5248 trivial)))

theorem z_6441 : le (tf [E, F, E, T, E, F, T, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, E, T, E, T, F, E, F] [([E, F, E, E, T, F, T, E, T, E, T, F, E, F], [E, F, E, E, T, F, T, E, T, F, T, E, E, F]), ([E, F, E, T, E, F, E, T, T, E, T, F, E, F], [E, F, E, T, F, E, E, T, T, E, T, F, E, F]), ([E, F, E, T, E, F, T, E, E, T, T, F, E, F], [E, F, E, T, F, E, T, E, E, T, T, F, E, F]), ([E, F, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, E, F, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6438 (And.intro z_6440 (And.intro z_5444 (And.intro z_5242 trivial))))

theorem z_6442 : le (tf [E, E, F, T, T, F, E, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, E, T, E, T, F, E, F] [([E, E, F, T, E, F, T, E, T, E, T, F, E, F], [E, F, E, T, E, F, T, E, T, E, T, F, E, F]), ([E, E, F, T, T, F, E, E, E, T, T, F, E, F], [E, E, F, T, T, F, E, E, E, T, T, F, F, E]), ([E, E, F, T, T, F, E, E, T, E, E, F, T, F], [E, F, E, T, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6441 (And.intro z_3153 (And.intro z_5243 trivial)))

theorem z_6443 : le (tf [E, T, F, E, F, E, E, T, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, T, E, T, F, E, F] [([E, E, F, T, F, E, E, T, T, E, T, F, E, F], [E, F, E, T, F, E, E, T, T, E, T, F, E, F]), ([E, T, F, E, F, E, E, T, E, T, T, F, E, F], [E, T, F, E, F, E, E, T, E, T, T, F, F, E]), ([E, T, F, E, F, E, E, T, T, E, E, F, T, F], [E, T, F, E, F, E, E, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6440 (And.intro z_2847 (And.intro z_5250 trivial)))

theorem z_6444 : le (tf [E, T, F, E, E, F, T, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, T, E, T, F, E, F] [([E, E, F, T, E, F, T, E, T, E, T, F, E, F], [E, F, E, T, E, F, T, E, T, E, T, F, E, F]), ([E, T, F, E, E, F, E, T, T, E, T, F, E, F], [E, T, F, E, F, E, E, T, T, E, T, F, E, F]), ([E, T, F, E, E, F, T, E, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, F, E]), ([E, T, F, E, E, F, T, E, T, E, E, F, T, F], [E, T, F, E, F, E, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6441 (And.intro z_6443 (And.intro z_2848 (And.intro z_5251 trivial))))

theorem z_6445 : le (tf [E, T, F, E, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, T, T, F, T, E, E, F] [([E, E, F, T, E, E, F, T, T, F, T, E, E, F], [E, F, E, T, E, E, F, T, T, F, T, E, E, F]), ([E, T, F, E, E, E, F, T, T, F, E, T, E, F], [E, T, F, E, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6426 (And.intro z_3825 trivial))

theorem z_6446 : le (tf [E, T, F, F, E, E, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, T, T, F, E, F] [([E, T, F, F, E, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6405 trivial)

theorem z_6447 : le (tf [E, T, F, E, F, E, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, T, E, T, T, F, E, F] [([E, E, F, T, F, E, E, T, E, T, T, F, E, F], [E, F, E, T, F, E, E, T, E, T, T, F, E, F]), ([E, T, F, E, F, E, E, E, T, T, T, F, E, F], [E, T, F, F, E, E, E, E, T, T, T, F, E, F]), ([E, T, F, E, F, E, E, T, E, T, E, F, T, F], [E, T, F, F, E, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6431 (And.intro z_6446 (And.intro z_6407 trivial)))

theorem z_6448 : le (tf [E, T, F, E, E, F, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, E, T, T, F, E, F] [([E, E, F, T, E, F, T, E, E, T, T, F, E, F], [E, E, F, T, F, E, T, E, E, T, T, F, E, F]), ([E, T, F, E, E, F, E, T, E, T, T, F, E, F], [E, T, F, E, F, E, E, T, E, T, T, F, E, F]), ([E, T, F, E, E, F, T, E, E, T, E, F, T, F], [E, T, F, E, F, E, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6432 (And.intro z_6447 (And.intro z_6409 trivial)))

theorem z_6449 : le (tf [E, T, F, E, E, T, E, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, F, T, F, T, E, E, F] [([E, E, F, T, E, T, E, F, T, F, T, E, E, F], [E, E, F, T, E, T, F, E, T, F, T, E, E, F]), ([E, T, F, E, E, E, T, F, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F]), ([E, T, F, E, E, T, E, F, T, F, E, T, E, F], [E, T, F, E, E, T, E, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6427 (And.intro z_6198 (And.intro z_3404 trivial)))

theorem z_6450 : le (tf [E, T, F, E, E, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, T, F, E, F] [([E, E, F, T, E, T, T, F, E, E, T, F, E, F], [E, E, F, T, E, T, T, F, E, E, T, F, F, E]), ([E, T, F, E, E, T, E, F, T, E, T, F, E, F], [E, T, F, E, E, T, E, F, T, F, T, E, E, F]), ([E, T, F, E, E, T, T, F, E, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 (And.intro z_6449 (And.intro z_6396 trivial)))

theorem z_6451 : le (tf [T, E, E, F, E, T, E, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, F, T, E, E, F] [([E, T, E, F, E, T, E, F, T, F, T, E, E, F], [E, T, F, E, E, T, E, F, T, F, T, E, E, F]), ([T, E, E, F, E, E, T, F, T, F, T, E, E, F], [T, E, E, F, E, F, T, E, T, F, T, E, E, F]), ([T, E, E, F, E, T, E, F, T, F, E, T, E, F], [T, E, E, F, E, T, E, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6449 (And.intro z_6207 (And.intro z_5197 trivial)))

theorem z_6452 : le (tf [F, E, F, E, T, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, E, E, T, F, T, T, F] [([F, E, F, E, E, T, E, E, E, T, F, T, T, F], [F, E, F, E, E, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6234 trivial)

theorem z_6453 : le (tf [F, E, T, F, E, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, T, F, T, T, F] [([F, E, E, F, T, E, E, E, E, T, F, T, T, F], [F, E, F, E, T, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6452 trivial)

theorem z_6454 : le (tf [F, E, T, E, F, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, E, F, T, T, F] [([F, E, E, T, F, E, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, E, T, F, E, T, T, F]), ([F, E, T, E, F, E, E, E, E, T, F, T, T, F], [F, E, T, F, E, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6345 (And.intro z_6453 trivial))

theorem z_6455 : le (tf [F, E, T, E, E, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, E, F, T, T, F] [([F, E, E, T, E, F, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, E, T, E, E, F, T, T, F]), ([F, E, T, E, E, F, E, E, T, E, F, T, T, F], [F, E, T, E, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6351 (And.intro z_6454 trivial))

theorem z_6456 : le (tf [F, E, T, E, E, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, E, F, T, T, F] [([F, E, E, T, E, T, F, E, E, E, F, T, T, F], [F, E, E, T, F, T, E, E, E, E, F, T, T, F]), ([F, E, T, E, E, E, F, T, E, E, F, T, T, F], [F, E, T, E, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6353 (And.intro z_6455 trivial))

theorem z_6457 : le (tf [F, E, T, E, E, T, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, E, T, F, E, T, F] [([F, E, E, T, E, T, E, F, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F]), ([F, E, T, E, E, E, T, F, E, T, F, E, T, F], [F, E, T, E, E, F, T, E, E, T, F, E, T, F]), ([F, E, T, E, E, T, E, F, E, E, F, T, T, F], [F, E, T, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6354 (And.intro z_6254 (And.intro z_6456 trivial)))

theorem z_6458 : le (tf [F, E, T, E, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, T, E, E, F, T, F] [([F, E, E, T, E, T, E, F, T, E, E, F, T, F], [F, E, E, T, E, T, F, E, T, E, E, F, T, F]), ([F, E, T, E, E, E, T, F, T, E, E, F, T, F], [F, E, T, E, E, F, T, E, T, E, E, F, T, F]), ([F, E, T, E, E, T, E, F, E, T, E, F, T, F], [F, E, T, E, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6355 (And.intro z_6255 (And.intro z_6457 trivial)))

theorem z_6459 : le (tf [T, F, E, F, E, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, E, T, F, T, T, F] [([E, F, T, F, E, E, E, E, E, T, F, T, T, F], [F, E, T, F, E, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6453 trivial)

theorem z_6460 : le (tf [T, F, E, E, F, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, E, F, T, T, F] [([E, F, T, E, F, E, E, E, T, E, F, T, T, F], [F, E, T, E, F, E, E, E, T, E, F, T, T, F]), ([T, F, E, E, F, E, E, E, E, T, F, T, T, F], [T, F, E, F, E, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6454 (And.intro z_6459 trivial))

theorem z_6461 : le (tf [T, F, E, E, E, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, E, F, T, T, F] [([E, F, T, E, E, F, E, T, E, E, F, T, T, F], [F, E, T, E, E, F, E, T, E, E, F, T, T, F]), ([T, F, E, E, E, F, E, E, T, E, F, T, T, F], [T, F, E, E, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6455 (And.intro z_6460 trivial))

theorem z_6462 : le (tf [T, F, E, E, E, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, E, F, T, T, F] [([E, F, T, E, E, T, F, E, E, E, F, T, T, F], [F, E, T, E, E, T, F, E, E, E, F, T, T, F]), ([T, F, E, E, E, E, F, T, E, E, F, T, T, F], [T, F, E, E, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6456 (And.intro z_6461 trivial))

theorem z_6463 : le (tf [T, F, E, E, E, T, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, T, F, E, T, F] [([E, F, T, E, E, T, E, F, E, T, F, E, T, F], [F, E, T, E, E, T, E, F, E, T, F, E, T, F]), ([T, F, E, E, E, E, T, F, E, T, F, E, T, F], [T, F, E, E, E, F, T, E, E, T, F, E, T, F]), ([T, F, E, E, E, T, E, F, E, E, F, T, T, F], [T, F, E, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6457 (And.intro z_6262 (And.intro z_6462 trivial)))

theorem z_6464 : le (tf [T, F, E, E, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, E, E, F, T, F] [([E, F, T, E, E, T, E, F, T, E, E, F, T, F], [F, E, T, E, E, T, E, F, T, E, E, F, T, F]), ([T, F, E, E, E, E, T, F, T, E, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, E, F, T, F]), ([T, F, E, E, E, T, E, F, E, T, E, F, T, F], [T, F, E, E, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6458 (And.intro z_6263 (And.intro z_6463 trivial)))

theorem z_6465 : le (tf [T, E, F, E, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, E, F, T, F] [([E, T, F, E, E, T, T, F, E, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, F, E, T, F]), ([T, E, F, E, E, T, E, F, T, E, E, F, T, F], [T, F, E, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6396 (And.intro z_6464 trivial))

theorem z_6466 : le (tf [T, E, E, F, E, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, E, T, F, E, F] [([E, T, E, F, E, T, T, F, E, E, T, F, E, F], [E, T, F, E, E, T, T, F, E, E, T, F, E, F]), ([T, E, E, F, E, T, E, F, T, E, T, F, E, F], [T, E, E, F, E, T, E, F, T, F, T, E, E, F]), ([T, E, E, F, E, T, T, F, E, E, E, F, T, F], [T, E, F, E, E, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6450 (And.intro z_6451 (And.intro z_6465 trivial)))

theorem z_6467 : le (tf [T, E, F, E, E, F, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, T, E, F, E, T, F] [([E, T, F, E, E, F, E, T, T, E, F, E, T, F], [E, T, F, E, F, E, E, T, T, E, F, E, T, F]), ([T, E, F, E, E, F, E, T, E, T, F, E, T, F], [T, E, F, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5250 (And.intro z_5263 trivial))

theorem z_6468 : le (tf [T, E, F, E, E, F, E, T, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, T, E, T, F, E, F] [([E, T, F, E, E, F, E, T, T, E, T, F, E, F], [E, T, F, E, F, E, E, T, T, E, T, F, E, F]), ([T, E, F, E, E, F, E, T, E, T, T, F, E, F], [T, E, F, E, E, F, E, T, E, T, T, F, F, E]), ([T, E, F, E, E, F, E, T, T, E, E, F, T, F], [T, E, F, E, E, F, E, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6443 (And.intro z_5262 (And.intro z_6467 trivial)))

theorem z_6469 : le (tf [T, E, F, E, E, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, E, E, F, T, F] [([E, T, F, E, E, F, T, E, T, E, E, F, T, F], [E, T, F, E, F, E, T, E, T, E, E, F, T, F]), ([T, E, F, E, E, F, E, T, T, E, E, F, T, F], [T, E, F, E, E, F, E, T, T, E, F, E, T, F]), ([T, E, F, E, E, F, T, E, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5251 (And.intro z_6467 (And.intro z_5272 trivial)))

theorem z_6470 : le (tf [T, E, E, F, E, F, T, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, E, T, E, T, F, E, F] [([E, T, E, F, E, F, T, E, T, E, T, F, E, F], [E, T, F, E, E, F, T, E, T, E, T, F, E, F]), ([T, E, E, F, E, F, E, T, T, E, T, F, E, F], [T, E, F, E, E, F, E, T, T, E, T, F, E, F]), ([T, E, E, F, E, F, T, E, E, T, T, F, E, F], [T, E, F, E, E, F, T, E, E, T, T, F, E, F]), ([T, E, E, F, E, F, T, E, T, E, E, F, T, F], [T, E, F, E, E, F, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6444 (And.intro z_6468 (And.intro z_5273 (And.intro z_6469 trivial))))

theorem z_6471 : le (tf [T, E, E, F, T, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, E, E, F, T, F] [([E, T, E, F, T, F, E, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, E, T, E, E, F, T, F]), ([T, E, E, F, E, F, T, E, T, E, E, F, T, F], [T, E, F, E, E, F, T, E, T, E, E, F, T, F]), ([T, E, E, F, T, F, E, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5252 (And.intro z_6469 (And.intro z_5279 trivial)))

theorem z_6472 : le (tf [T, E, E, F, E, E, F, T, T, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, F, T, T, F, T, E, F, E] [([E, T, E, F, E, E, F, T, T, F, T, E, F, E], [E, T, F, E, E, E, F, T, T, F, T, E, F, E]), ([T, E, E, F, E, E, F, T, T, F, E, T, F, E], [T, E, F, E, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2818 (And.intro z_4867 trivial))

theorem z_6473 : le (tf [T, E, E, F, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, F, T, T, F, T, E, E, F] [([E, T, E, F, E, E, F, T, T, F, T, E, E, F], [E, T, F, E, E, E, F, T, T, F, T, E, E, F]), ([T, E, E, F, E, E, F, T, T, F, E, T, E, F], [T, E, E, F, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6445 (And.intro z_5204 trivial))

theorem z_6474 : le (tf [F, E, T, E, F, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, F, T, E, T, F] [([F, E, E, T, F, E, E, E, T, F, T, E, T, F], [F, E, E, T, F, E, E, E, T, F, T, F, T, E]), ([F, E, T, E, F, E, E, E, T, F, E, T, T, F], [F, E, T, F, E, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3237 (And.intro z_6251 trivial))

theorem z_6475 : le (tf [F, E, T, E, F, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, T, E, F, T, F] [([F, E, E, T, F, E, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, F, E, T, F]), ([F, E, T, E, F, E, E, E, T, E, T, F, T, F], [F, E, T, E, F, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6346 (And.intro z_6474 trivial))

theorem z_6476 : le (tf [F, E, E, F, T, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, T, F, T, E, T, F] [([F, E, E, F, E, T, E, E, T, F, T, E, T, F], [F, E, E, F, E, T, E, E, T, F, T, F, T, E]), ([F, E, E, F, T, E, E, E, T, F, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3235 (And.intro z_5051 trivial))

theorem z_6477 : le (tf [E, F, T, F, E, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, E, T, F, T, E, T, F] [([E, F, E, F, T, E, E, E, T, F, T, E, T, F], [F, E, E, F, T, E, E, E, T, F, T, E, T, F]), ([E, F, T, F, E, E, E, E, T, F, E, T, T, F], [F, E, T, F, E, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6476 (And.intro z_6251 trivial))

theorem z_6478 : le (tf [T, F, F, E, E, E, E, E, E, T, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, E, T, T, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6479 : le (tf [T, F, E, F, E, E, E, E, T, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, E, T, F, T, F] [([E, F, T, F, E, E, E, E, T, E, T, F, T, F], [E, F, T, F, E, E, E, E, T, F, T, E, T, F]), ([T, F, E, F, E, E, E, E, E, T, T, F, T, F], [T, F, F, E, E, E, E, E, E, T, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6477 (And.intro z_6478 trivial))

theorem z_6480 : le (tf [T, F, E, E, F, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, T, E, F, T, F] [([E, F, T, E, F, E, E, E, T, T, E, F, T, F], [F, E, T, E, F, E, E, E, T, T, E, F, T, F]), ([T, F, E, E, F, E, E, E, T, E, T, F, T, F], [T, F, E, F, E, E, E, E, T, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6475 (And.intro z_6479 trivial))

theorem z_6481 : le (tf [T, F, E, E, E, F, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, T, T, F, E, F] [([E, F, T, E, E, F, E, E, T, T, T, F, E, F], [E, F, T, E, E, F, E, E, T, T, T, F, F, E]), ([T, F, E, E, E, F, E, E, T, T, E, F, T, F], [T, F, E, E, F, E, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3628 (And.intro z_6480 trivial))

theorem z_6482 : le (tf [F, E, T, E, F, E, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, E, E, T, F, T, F] [([F, E, E, T, F, E, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, E, T, E, F, T, E, T, F]), ([F, E, T, E, F, E, E, E, T, E, T, F, T, F], [F, E, T, E, F, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6347 (And.intro z_6474 trivial))

theorem z_6483 : le (tf [F, E, T, E, E, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, T, E, F, T, F] [([F, E, E, T, E, F, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, E, T, E, T, E, F, T, F]), ([F, E, T, E, E, F, E, E, T, T, E, F, T, F], [F, E, T, E, F, E, E, E, T, T, E, F, T, F]), ([F, E, T, E, E, F, E, T, E, E, T, F, T, F], [F, E, T, E, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6348 (And.intro z_6475 (And.intro z_6482 trivial)))

theorem z_6484 : le (tf [T, F, E, E, F, E, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, E, T, F, T, F] [([E, F, T, E, F, E, E, T, E, E, T, F, T, F], [F, E, T, E, F, E, E, T, E, E, T, F, T, F]), ([T, F, E, E, F, E, E, E, T, E, T, F, T, F], [T, F, E, F, E, E, E, E, T, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6482 (And.intro z_6479 trivial))

theorem z_6485 : le (tf [T, F, E, E, E, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, T, E, F, T, F] [([E, F, T, E, E, F, E, T, E, T, E, F, T, F], [F, E, T, E, E, F, E, T, E, T, E, F, T, F]), ([T, F, E, E, E, F, E, E, T, T, E, F, T, F], [T, F, E, E, F, E, E, E, T, T, E, F, T, F]), ([T, F, E, E, E, F, E, T, E, E, T, F, T, F], [T, F, E, E, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6483 (And.intro z_6480 (And.intro z_6484 trivial)))

theorem z_6486 : le (tf [T, E, F, E, E, F, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, T, E, T, T, F, E, F] [([E, T, F, E, E, F, E, T, E, T, T, F, E, F], [E, T, F, E, F, E, E, T, E, T, T, F, E, F]), ([T, E, F, E, E, F, E, E, T, T, T, F, E, F], [T, F, E, E, E, F, E, E, T, T, T, F, E, F]), ([T, E, F, E, E, F, E, T, E, T, E, F, T, F], [T, F, E, E, E, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6447 (And.intro z_6481 (And.intro z_6485 trivial)))

theorem z_6487 : le (tf [F, E, T, E, E, F, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, E, T, F, T, F] [([F, E, E, T, E, F, T, E, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, E, T, F, T, F]), ([F, E, T, E, E, F, E, T, E, E, T, F, T, F], [F, E, T, E, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6367 (And.intro z_6482 trivial))

theorem z_6488 : le (tf [T, F, E, E, E, F, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, E, E, T, F, T, F] [([E, F, T, E, E, F, T, E, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, E, E, T, F, T, F]), ([T, F, E, E, E, F, E, T, E, E, T, F, T, F], [T, F, E, E, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6487 (And.intro z_6484 trivial))

theorem z_6489 : le (tf [T, E, F, E, E, F, T, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, E, T, E, F, T, F] [([E, T, F, E, E, F, T, E, E, T, E, F, T, F], [E, T, F, E, F, E, T, E, E, T, E, F, T, F]), ([T, E, F, E, E, F, E, T, E, T, E, F, T, F], [T, F, E, E, E, F, E, T, E, T, E, F, T, F]), ([T, E, F, E, E, F, T, E, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6409 (And.intro z_6485 (And.intro z_6488 trivial)))

theorem z_6490 : le (tf [T, E, E, F, E, F, T, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, F, T, E, E, T, T, F, E, F] [([E, T, E, F, E, F, T, E, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, E, F]), ([T, E, E, F, E, F, E, T, E, T, T, F, E, F], [T, E, F, E, E, F, E, T, E, T, T, F, E, F]), ([T, E, E, F, E, F, T, E, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6448 (And.intro z_6486 (And.intro z_6489 trivial)))

theorem z_6491 : le (tf [T, E, F, E, T, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, E, T, F, T, F] [([E, T, F, E, T, F, E, E, E, E, T, F, T, F], [E, T, F, F, T, E, E, E, E, E, T, F, T, F]), ([T, E, F, E, E, F, T, E, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6411 (And.intro z_6488 trivial))

theorem z_6492 : le (tf [T, E, E, F, T, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, E, T, E, F, T, F] [([E, T, E, F, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, E, F, T, F]), ([T, E, E, F, E, F, T, E, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, E, F, T, F]), ([T, E, E, F, T, F, E, E, E, E, T, F, T, F], [T, E, F, E, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6412 (And.intro z_6489 (And.intro z_6491 trivial)))

theorem z_6493 : le (tf [F, E, T, E, E, E, F, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, T, E, E, F, T, F] [([F, E, E, T, E, E, F, T, T, E, E, F, T, F], [F, E, E, T, E, F, E, T, T, E, E, F, T, F]), ([F, E, T, E, E, E, F, T, E, T, E, F, T, F], [F, E, T, E, E, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6349 (And.intro z_6483 trivial))

theorem z_6494 : le (tf [T, F, E, E, E, E, F, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, E, E, F, T, F] [([E, F, T, E, E, E, F, T, T, E, E, F, T, F], [F, E, T, E, E, E, F, T, T, E, E, F, T, F]), ([T, F, E, E, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6493 (And.intro z_6485 trivial))

theorem z_6495 : le (tf [T, E, F, E, F, E, E, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, E, T, F, T, E, E, T, F] [([E, T, F, E, F, E, E, T, F, T, E, E, T, F], [E, T, F, F, E, E, E, T, F, T, E, E, T, F]), ([T, E, F, E, F, E, E, T, F, E, T, E, T, F], [T, E, F, E, F, E, E, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6387 (And.intro z_5956 trivial))

theorem z_6496 : le (tf [T, E, F, E, F, E, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, E, T, E, E, T, F, E, T, F] [([E, T, F, E, F, E, T, E, E, T, F, E, T, F], [E, T, F, F, E, E, T, E, E, T, F, E, T, F]), ([T, E, F, E, F, E, E, T, E, T, F, E, T, F], [T, E, F, E, F, E, E, T, F, T, E, E, T, F]), ([T, E, F, E, F, E, T, E, E, E, F, T, T, F], [T, F, E, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6392 (And.intro z_6495 (And.intro z_6261 trivial)))

theorem z_6497 : le (tf [T, E, F, E, F, T, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, F, E, E, T, T, F] [([E, T, F, E, F, T, E, E, F, E, E, T, T, F], [E, T, F, F, E, T, E, E, F, E, E, T, T, F]), ([T, E, F, E, F, E, T, E, F, E, E, T, T, F], [T, E, F, E, F, E, T, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6220 (And.intro z_5964 trivial))

theorem z_6498 : le (tf [T, E, F, E, F, T, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, E, F, T, E, T, F] [([E, T, F, E, F, T, E, E, E, F, T, E, T, F], [E, T, F, F, E, T, E, E, E, F, T, E, T, F]), ([T, E, F, E, F, E, T, E, E, F, T, E, T, F], [T, E, F, E, F, E, T, E, F, E, T, E, T, F]), ([T, E, F, E, F, T, E, E, E, F, E, T, T, F], [T, E, F, E, F, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6410 (And.intro z_5965 (And.intro z_6497 trivial)))

theorem z_6499 : le (tf [T, E, F, E, F, T, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, E, T, E, F, T, F] [([E, T, F, E, F, T, E, E, E, T, E, F, T, F], [E, T, F, E, F, T, E, E, E, T, F, E, T, F]), ([T, E, F, E, F, E, T, E, E, T, E, F, T, F], [T, E, F, E, F, E, T, E, E, T, F, E, T, F]), ([T, E, F, E, F, T, E, E, E, E, T, F, T, F], [T, E, F, E, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6394 (And.intro z_6496 (And.intro z_6498 trivial)))

theorem z_6500 : le (tf [T, E, F, E, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, E, E, F, T, F] [([E, T, F, E, E, T, F, E, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, F, E, T, F]), ([T, E, F, E, E, E, F, T, T, E, E, F, T, F], [T, F, E, E, E, E, F, T, T, E, E, F, T, F]), ([T, E, F, E, E, T, F, E, E, T, E, F, T, F], [T, E, F, E, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6395 (And.intro z_6494 (And.intro z_6499 trivial)))

theorem z_6501 : le (tf [T, E, E, F, T, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, E, T, E, E, F, T, F] [([E, T, E, F, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, E, F, E, T, E, E, F, T, F]), ([T, E, E, F, E, T, F, E, T, E, E, F, T, F], [T, E, F, E, E, T, F, E, T, E, E, F, T, F]), ([T, E, E, F, T, E, F, E, E, T, E, F, T, F], [T, E, E, F, T, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6413 (And.intro z_6500 (And.intro z_6492 trivial)))

theorem z_6502 : le (tf [T, E, E, F, T, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, E, E, E, F, T, F] [([E, T, E, F, T, E, T, F, E, E, E, F, T, F], [E, T, F, E, T, E, T, F, E, E, E, F, T, F]), ([T, E, E, F, E, T, T, F, E, E, E, F, T, F], [T, E, F, E, E, T, T, F, E, E, E, F, T, F]), ([T, E, E, F, T, E, E, F, T, E, E, F, T, F], [T, E, E, F, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6414 (And.intro z_6465 (And.intro z_6501 trivial)))

theorem z_6503 : le (tf [T, E, E, F, T, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, E, F, E, E, F, T, F] [([E, T, E, F, T, T, E, E, F, E, E, F, T, F], [E, T, F, E, T, T, E, E, F, E, E, F, T, F]), ([T, E, E, F, T, E, T, E, F, E, E, F, T, F], [T, E, E, F, T, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6415 (And.intro z_6502 trivial))

theorem z_6504 : le (tf [F, E, E, T, T, E, F, T, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, F, T, E, F, E, F, E, T] [([F, E, E, T, E, T, F, T, E, F, E, F, E, T], [F, E, E, T, E, T, F, T, F, E, E, F, E, T]), ([F, E, E, T, T, E, F, E, T, F, E, F, E, T], [F, E, E, T, T, F, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3438 (And.intro z_2260 trivial))

theorem z_6505 : le (tf [E, F, T, E, T, E, F, T, E, F, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, T, E, F, E, F, E, T] [([E, F, E, T, T, E, F, T, E, F, E, F, E, T], [F, E, E, T, T, E, F, T, E, F, E, F, E, T]), ([E, F, T, E, E, T, F, T, E, F, E, F, E, T], [E, F, T, E, E, T, F, T, F, E, E, F, E, T]), ([E, F, T, E, T, E, F, E, T, F, E, F, E, T], [E, F, T, E, T, F, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6504 (And.intro z_3804 (And.intro z_3327 trivial)))

theorem z_6506 : le (tf [E, E, T, F, T, E, F, T, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, F, T, E, F, E, F, T, E] [([E, E, T, F, E, T, F, T, E, F, E, F, T, E], [E, E, T, F, E, T, F, T, F, E, E, F, T, E]), ([E, E, T, F, T, E, F, E, T, F, E, F, T, E], [E, E, T, F, T, F, E, E, T, F, E, F, T, E]), ([E, E, T, F, T, E, F, T, E, F, E, F, E, T], [E, F, T, E, T, E, F, T, E, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3805 (And.intro z_3328 (And.intro z_6505 trivial)))

theorem z_6507 : le (tf [E, F, E, T, T, E, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, T, E, F, E, E, F, T] [([E, F, E, T, E, T, F, T, E, F, E, E, F, T], [E, F, E, T, E, T, F, T, F, E, E, E, F, T]), ([E, F, E, T, T, E, F, E, T, F, E, E, F, T], [E, F, E, T, T, F, E, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3375 (And.intro z_2693 trivial))

theorem z_6508 : le (tf [E, E, F, T, T, E, F, T, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, F, T, E, F, E, T, F, E] [([E, E, F, T, E, T, F, T, E, F, E, T, F, E], [E, E, F, T, E, T, F, T, F, E, E, T, F, E]), ([E, E, F, T, T, E, F, E, T, F, E, T, F, E], [E, E, F, T, T, F, E, E, T, F, E, T, F, E]), ([E, E, F, T, T, E, F, T, E, F, E, E, F, T], [E, F, E, T, T, E, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3376 (And.intro z_2694 (And.intro z_6507 trivial)))

theorem z_6509 : le (tf [E, T, F, E, T, E, F, T, E, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, F, E, E, F, T] [([E, E, F, T, T, E, F, T, E, F, E, E, F, T], [E, F, E, T, T, E, F, T, E, F, E, E, F, T]), ([E, T, F, E, E, T, F, T, E, F, E, E, F, T], [E, T, F, E, E, T, F, T, F, E, E, E, F, T]), ([E, T, F, E, T, E, F, E, T, F, E, E, F, T], [E, T, F, E, T, F, E, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6507 (And.intro z_3503 (And.intro z_2713 trivial)))

theorem z_6510 : le (tf [E, T, F, E, T, E, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, F, E, T, E, F] [([E, E, F, T, T, E, F, T, E, F, E, T, E, F], [E, E, F, T, T, E, F, T, E, F, E, T, F, E]), ([E, T, F, E, E, T, F, T, E, F, E, T, E, F], [E, T, F, E, E, T, F, T, F, E, E, T, E, F]), ([E, T, F, E, T, E, F, E, T, F, E, T, E, F], [E, T, F, E, T, F, E, E, T, F, E, T, E, F]), ([E, T, F, E, T, E, F, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6508 (And.intro z_4739 (And.intro z_6209 (And.intro z_5922 trivial))))

theorem z_6511 : le (tf [T, E, F, E, E, T, F, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, F, E, E, E, T, F] [([E, T, F, E, E, T, F, T, F, E, E, E, T, F], [E, T, F, E, E, T, F, T, F, E, E, F, T, E]), ([T, E, F, E, E, T, F, E, F, T, E, E, T, F], [T, E, F, E, E, T, F, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3473 (And.intro z_4457 trivial))

theorem z_6512 : le (tf [T, E, F, E, T, E, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, T, E, F, E, E, T, F] [([E, T, F, E, T, E, F, T, E, F, E, E, T, F], [E, T, F, E, T, F, E, T, E, F, E, E, T, F]), ([T, E, F, E, E, T, F, T, E, F, E, E, T, F], [T, E, F, E, E, T, F, T, F, E, E, E, T, F]), ([T, E, F, E, T, E, F, E, T, F, E, E, T, F], [T, E, F, E, T, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5922 (And.intro z_6511 (And.intro z_5968 trivial)))

theorem z_6513 : le (tf [T, E, E, F, T, E, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, E, F, E, T, E, F] [([E, T, E, F, T, E, F, T, E, F, E, T, E, F], [E, T, F, E, T, E, F, T, E, F, E, T, E, F]), ([T, E, E, F, E, T, F, T, E, F, E, T, E, F], [T, E, E, F, E, T, F, T, F, E, E, T, E, F]), ([T, E, E, F, T, E, F, E, T, F, E, T, E, F], [T, E, E, F, T, F, E, E, T, F, E, T, E, F]), ([T, E, E, F, T, E, F, T, E, F, E, E, T, F], [T, E, F, E, T, E, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6510 (And.intro z_4740 (And.intro z_6211 (And.intro z_6512 trivial))))

theorem z_6514 : le (tf [F, E, E, E, T, F, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, E, F, E, T, F] [([F, E, E, E, T, F, T, E, T, E, F, E, T, F], [F, E, E, E, T, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6372 trivial)

theorem z_6515 : le (tf [F, E, E, T, E, F, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, E, F, T, F] [([F, E, E, E, T, F, T, T, E, E, E, F, T, F], [F, E, E, E, T, F, T, T, E, E, F, E, T, F]), ([F, E, E, T, E, F, T, E, T, E, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6514 (And.intro z_6246 trivial))

theorem z_6516 : le (tf [E, F, E, T, T, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, E, F, T, F] [([E, F, E, T, E, F, T, T, E, E, E, F, T, F], [F, E, E, T, E, F, T, T, E, E, E, F, T, F]), ([E, F, E, T, T, F, E, E, T, E, E, F, T, F], [F, E, E, T, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6515 (And.intro z_6361 trivial))

theorem z_6517 : le (tf [F, E, E, E, F, T, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, E, F, T, F] [([F, E, E, E, F, T, T, E, T, E, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6238 trivial)

theorem z_6518 : le (tf [E, F, E, T, F, E, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, E, F, T, F] [([E, F, E, E, F, T, T, T, E, E, E, F, T, F], [F, E, E, E, F, T, T, T, E, E, E, F, T, F]), ([E, F, E, T, F, E, T, E, T, E, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6517 (And.intro z_6246 trivial))

theorem z_6519 : le (tf [E, T, F, F, E, E, E, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, E, F, E, T, F] [([E, T, F, F, E, E, E, T, E, T, F, E, T, F], [E, T, F, F, E, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6387 trivial)

theorem z_6520 : le (tf [E, T, F, F, E, E, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, T, E, E, F, T, F] [([E, T, F, F, E, E, E, T, T, E, E, F, T, F], [E, T, F, F, E, E, E, T, T, E, F, E, T, F]), ([E, T, F, F, E, E, T, E, E, T, E, F, T, F], [E, T, F, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6519 (And.intro z_6392 trivial))

theorem z_6521 : le (tf [E, T, F, E, F, E, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, E, F, T, F] [([E, E, F, T, F, E, T, T, E, E, E, F, T, F], [E, F, E, T, F, E, T, T, E, E, E, F, T, F]), ([E, T, F, E, F, E, T, E, T, E, E, F, T, F], [E, T, F, F, E, E, T, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6518 (And.intro z_6520 trivial))

theorem z_6522 : le (tf [E, T, F, E, T, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, E, F, T, F] [([E, E, F, T, T, F, E, T, E, E, E, F, T, F], [E, F, E, T, T, F, E, T, E, E, E, F, T, F]), ([E, T, F, E, E, F, T, T, E, E, E, F, T, F], [E, T, F, E, F, E, T, T, E, E, E, F, T, F]), ([E, T, F, E, T, F, E, E, T, E, E, F, T, F], [E, T, F, F, T, E, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6516 (And.intro z_6521 (And.intro z_6223 trivial)))

theorem z_6523 : le (tf [E, T, T, F, E, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, E, E, E, F, T, F] [([E, T, E, F, T, F, E, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, E, F, T, F]), ([E, T, T, F, E, F, E, E, T, E, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6522 (And.intro z_6217 trivial))

theorem z_6524 : le (tf [E, T, F, F, E, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, T, E, E, E, F, T, F] [([E, T, F, F, E, E, T, T, E, E, E, F, T, F], [E, T, F, F, E, E, T, T, E, E, F, E, T, F]), ([E, T, F, F, E, T, E, E, T, E, E, F, T, F], [E, T, F, F, E, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5894 (And.intro z_6219 trivial))

theorem z_6525 : le (tf [E, F, E, F, T, E, T, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, T, E, E, F, E, T, F] [([E, F, E, F, E, T, T, T, E, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, E, F, E, T, F]), ([E, F, E, F, T, E, T, E, T, E, F, E, T, F], [E, F, E, F, T, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5886 (And.intro z_5054 trivial))

theorem z_6526 : le (tf [E, F, T, F, E, E, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, E, E, E, F, T, F] [([E, F, E, F, T, E, T, T, E, E, E, F, T, F], [E, F, E, F, T, E, T, T, E, E, F, E, T, F]), ([E, F, T, F, E, E, T, E, T, E, E, F, T, F], [E, F, T, F, E, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6525 (And.intro z_5059 trivial))

theorem z_6527 : le (tf [T, F, E, E, F, E, T, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, T, E, E, E, F, T, F] [([E, F, T, E, F, E, T, T, E, E, E, F, T, F], [E, F, T, F, E, E, T, T, E, E, E, F, T, F]), ([T, F, E, E, F, E, T, E, T, E, E, F, T, F], [T, F, E, E, F, E, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6526 (And.intro z_5066 trivial))

theorem z_6528 : le (tf [T, F, E, E, F, E, T, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, T, E, E, T, F] [([E, F, T, E, F, E, T, E, F, T, E, E, T, F], [E, F, T, F, E, E, T, E, F, T, E, E, T, F]), ([T, F, E, E, F, E, E, T, F, T, E, E, T, F], [T, F, E, F, E, E, E, T, F, T, E, E, T, F]), ([T, F, E, E, F, E, T, E, F, E, T, E, T, F], [T, F, E, E, F, E, T, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5058 (And.intro z_5033 (And.intro z_4451 trivial)))

theorem z_6529 : le (tf [T, E, F, E, F, T, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, F, T, E, E, T, F] [([E, T, F, E, F, T, E, E, F, T, E, E, T, F], [E, T, F, F, E, T, E, E, F, T, E, E, T, F]), ([T, E, F, E, F, E, T, E, F, T, E, E, T, F], [T, F, E, E, F, E, T, E, F, T, E, E, T, F]), ([T, E, F, E, F, T, E, E, F, E, T, E, T, F], [T, E, F, E, F, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6218 (And.intro z_6528 (And.intro z_4455 trivial)))

theorem z_6530 : le (tf [T, E, F, E, F, T, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, T, E, F, E, T, F] [([E, T, F, E, F, T, E, E, T, E, F, E, T, F], [E, T, F, F, E, T, E, E, T, E, F, E, T, F]), ([T, E, F, E, F, E, T, E, T, E, F, E, T, F], [T, F, E, E, F, E, T, E, T, E, F, E, T, F]), ([T, E, F, E, F, T, E, E, E, T, F, E, T, F], [T, E, F, E, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6219 (And.intro z_5066 (And.intro z_6529 trivial)))

theorem z_6531 : le (tf [T, E, F, E, F, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, T, E, E, E, F, T, F] [([E, T, F, E, F, T, E, T, E, E, E, F, T, F], [E, T, F, F, E, T, E, T, E, E, E, F, T, F]), ([T, E, F, E, F, E, T, T, E, E, E, F, T, F], [T, F, E, E, F, E, T, T, E, E, E, F, T, F]), ([T, E, F, E, F, T, E, E, T, E, E, F, T, F], [T, E, F, E, F, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6524 (And.intro z_6527 (And.intro z_6530 trivial)))

theorem z_6532 : le (tf [T, E, F, E, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, T, E, E, E, F, T, F] [([E, T, F, E, T, E, F, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, E, F, T, F]), ([T, E, F, E, E, T, F, T, E, E, E, F, T, F], [T, E, F, E, F, T, E, T, E, E, E, F, T, F]), ([T, E, F, E, T, E, F, E, T, E, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6522 (And.intro z_6531 (And.intro z_6268 trivial)))

theorem z_6533 : le (tf [T, E, T, F, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, E, E, E, F, T, F] [([E, T, T, F, E, E, F, T, E, E, E, F, T, F], [E, T, T, F, E, F, E, T, E, E, E, F, T, F]), ([T, E, E, F, T, E, F, T, E, E, E, F, T, F], [T, E, F, E, T, E, F, T, E, E, E, F, T, F]), ([T, E, T, F, E, E, F, E, T, E, E, F, T, F], [T, E, T, F, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6523 (And.intro z_6532 (And.intro z_6269 trivial)))

theorem z_6534 : le (tf [E, T, T, F, F, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, E, T, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6535 : le (tf [E, T, T, F, E, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, T, E, F, T, F] [([E, T, E, F, T, F, E, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, E, F, T, F]), ([E, T, T, F, E, F, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6412 (And.intro z_6534 trivial))

theorem z_6536 : le (tf [E, T, T, F, E, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, E, T, E, E, F, T, F] [([E, T, E, F, T, E, F, E, T, E, E, F, T, F], [E, T, F, E, T, E, F, E, T, E, E, F, T, F]), ([E, T, T, F, E, E, F, E, E, T, E, F, T, F], [E, T, T, F, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6413 (And.intro z_6535 trivial))

theorem z_6537 : le (tf [E, T, T, F, E, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, F, E, E, E, F, T, F] [([E, T, E, F, T, E, T, F, E, E, E, F, T, F], [E, T, F, E, T, E, T, F, E, E, E, F, T, F]), ([E, T, T, F, E, E, E, F, T, E, E, F, T, F], [E, T, T, F, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6414 (And.intro z_6536 trivial))

theorem z_6538 : le (tf [T, E, T, F, E, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, F, E, E, F, T, F] [([E, T, T, F, E, E, T, E, F, E, E, F, T, F], [E, T, T, F, E, E, T, F, E, E, E, F, T, F]), ([T, E, E, F, T, E, T, E, F, E, E, F, T, F], [T, E, E, F, T, E, T, F, E, E, E, F, T, F]), ([T, E, T, F, E, E, E, T, F, E, E, F, T, F], [T, E, T, F, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6537 (And.intro z_6502 (And.intro z_6533 trivial)))

theorem z_6539 : le (tf [E, T, T, F, E, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, E, F, E, E, F, T, F] [([E, T, E, F, T, T, E, E, F, E, E, F, T, F], [E, T, F, E, T, T, E, E, F, E, E, F, T, F]), ([E, T, T, F, E, E, T, E, F, E, E, F, T, F], [E, T, T, F, E, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6415 (And.intro z_6537 trivial))

theorem z_6540 : le (tf [T, E, T, F, E, T, E, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, E, F, E, F, T, F] [([E, T, T, F, E, T, E, E, E, F, E, F, T, F], [E, T, T, F, E, T, E, E, F, E, E, F, T, F]), ([T, E, E, F, T, T, E, E, E, F, E, F, T, F], [T, E, E, F, T, T, E, E, F, E, E, F, T, F]), ([T, E, T, F, E, E, T, E, E, F, E, F, T, F], [T, E, T, F, E, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6539 (And.intro z_6503 (And.intro z_6538 trivial)))

theorem z_6541 : le (tf [E, E, T, T, T, F, F, F, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6542 : le (tf [E, E, T, T, T, F, F, F, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, F, E, E, T, E] [([E, E, T, T, T, F, F, F, E, F, E, E, E, T], [E, E, T, T, T, F, F, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6541 trivial)

theorem z_6543 : le (tf [E, E, T, T, T, F, F, F, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, E, F, T, E, E] [([E, E, T, T, T, F, F, F, E, E, F, E, T, E], [E, E, T, T, T, F, F, F, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6542 trivial)

theorem z_6544 : le (tf [E, E, T, T, T, F, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, E, T, E, F, E] [([E, E, T, T, T, F, F, F, E, E, E, T, F, E], [E, E, T, T, T, F, F, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6543 trivial)

theorem z_6545 : le (tf [E, T, E, T, T, F, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, F, E, E, E, T, F, E] [([E, E, T, T, T, F, F, F, E, E, E, T, F, E], [E, E, T, T, T, F, F, F, E, E, F, T, E, E]), ([E, T, E, T, T, F, F, F, E, E, E, E, F, T], [E, T, E, T, T, F, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6543 (And.intro z_3521 trivial))

theorem z_6546 : le (tf [E, T, E, T, T, F, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, F, E, E, T, E, E, F] [([E, E, T, T, T, F, F, F, E, E, T, E, E, F], [E, E, T, T, T, F, F, F, E, E, T, E, F, E]), ([E, T, E, T, T, F, F, F, E, E, E, T, E, F], [E, T, E, T, T, F, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6544 (And.intro z_6545 trivial))

theorem z_6547 : le (tf [E, T, E, T, T, F, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, F, E, F, E, E, E, T] [([E, E, T, T, T, F, F, F, E, F, E, E, E, T], [E, E, T, T, T, F, F, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6541 trivial)

theorem z_6548 : le (tf [E, T, E, T, T, F, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, F, E, E, F, E, T, E] [([E, E, T, T, T, F, F, F, E, E, F, E, T, E], [E, E, T, T, T, F, F, F, E, F, E, E, T, E]), ([E, T, E, T, T, F, F, F, E, E, F, E, E, T], [E, T, E, T, T, F, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6542 (And.intro z_6547 trivial))

theorem z_6549 : le (tf [T, E, E, T, T, F, F, F, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, F, E, E, F, E, E, T] [([E, T, E, T, T, F, F, F, E, E, F, E, E, T], [E, T, E, T, T, F, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6547 trivial)

theorem z_6550 : le (tf [T, E, E, T, T, F, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, F, E, E, E, F, T, E] [([E, T, E, T, T, F, F, F, E, E, E, F, T, E], [E, T, E, T, T, F, F, F, E, E, F, E, T, E]), ([T, E, E, T, T, F, F, F, E, E, E, F, E, T], [T, E, E, T, T, F, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6548 (And.intro z_6549 trivial))

theorem z_6551 : le (tf [T, E, E, T, T, F, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, F, E, E, E, T, E, F] [([E, T, E, T, T, F, F, F, E, E, E, T, E, F], [E, T, E, T, T, F, F, F, E, E, E, T, F, E]), ([T, E, E, T, T, F, F, F, E, E, E, E, T, F], [T, E, E, T, T, F, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6545 (And.intro z_6550 trivial))

theorem z_6552 : le (tf [T, E, E, T, T, F, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, F, E, T, E, E, F] [([E, T, E, T, T, F, F, E, F, E, T, E, E, F], [E, T, E, T, T, F, F, F, E, E, T, E, E, F]), ([T, E, E, T, T, F, F, E, F, E, E, T, E, F], [T, E, E, T, T, F, F, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6546 (And.intro z_6551 trivial))

theorem z_6553 : le (tf [T, E, E, T, T, F, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, F, E, E, E, E, T, F] [([E, T, E, T, T, F, F, F, E, E, E, E, T, F], [E, T, E, T, T, F, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3516 trivial)

theorem z_6554 : le (tf [T, E, E, T, T, F, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, F, E, E, T, E, F] [([E, T, E, T, T, F, F, E, F, E, E, T, E, F], [E, T, E, T, T, F, F, E, F, E, E, T, F, E]), ([T, E, E, T, T, F, F, E, F, E, E, E, T, F], [T, E, E, T, T, F, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3527 (And.intro z_6553 trivial))

theorem z_6555 : le (tf [T, E, E, T, T, F, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, F, E, E, E, T, F] [([E, T, E, T, T, F, F, E, F, E, E, E, T, F], [E, T, E, T, T, F, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3522 trivial)

theorem z_6556 : le (tf [T, E, E, T, T, F, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, E, F, E, T, E, F] [([E, T, E, T, T, F, F, E, E, F, E, T, E, F], [E, T, E, T, T, F, F, E, E, F, E, T, F, E]), ([T, E, E, T, T, F, F, E, E, F, E, E, T, F], [T, E, E, T, T, F, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3532 (And.intro z_6555 trivial))

theorem z_6557 : le (tf [E, E, T, T, T, F, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, E, E, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6558 : le (tf [E, T, E, T, T, F, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, E, E, E, F, E, T, F] [([E, E, T, T, T, F, F, E, E, E, F, E, T, F], [E, E, T, T, T, F, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6557 trivial)

theorem z_6559 : le (tf [T, E, E, T, T, F, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, E, E, E, F, T, F] [([E, T, E, T, T, F, F, E, E, E, E, F, T, F], [E, T, E, T, T, F, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6558 trivial)

theorem z_6560 : le (tf [E, T, F, T, E, E, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, E, T, T, F, E, F] [([E, T, F, E, T, E, F, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F]), ([E, T, F, T, E, E, F, E, E, T, E, F, T, F], [E, T, F, T, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5239 (And.intro z_5394 trivial))

theorem z_6561 : le (tf [E, T, F, T, E, E, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, F, T, E, T, F, E, F] [([E, T, F, E, T, E, E, F, T, E, T, F, E, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([E, T, F, T, E, E, E, F, E, T, T, F, E, F], [E, T, F, T, E, E, F, E, E, T, T, F, E, F]), ([E, T, F, T, E, E, E, F, T, E, E, F, T, F], [E, T, F, T, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5253 (And.intro z_6560 (And.intro z_5395 trivial)))

theorem z_6562 : le (tf [E, F, E, T, E, T, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, F, T, E, T, F, E, F] [([E, F, E, E, T, T, E, F, T, E, T, F, E, F], [E, F, E, E, T, T, E, F, T, E, T, F, F, E]), ([E, F, E, T, E, E, T, F, T, E, T, F, E, F], [E, F, E, T, E, F, T, E, T, E, T, F, E, F]), ([E, F, E, T, E, T, E, F, E, T, T, F, E, F], [E, F, E, T, E, T, F, E, E, T, T, F, E, F]), ([E, F, E, T, E, T, E, F, T, E, E, F, T, F], [F, E, E, T, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2772 (And.intro z_6441 (And.intro z_5443 (And.intro z_5350 trivial))))

theorem z_6563 : le (tf [E, T, F, E, E, T, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, F, T, E, T, F, E, F] [([E, E, F, T, E, T, E, F, T, E, T, F, E, F], [E, F, E, T, E, T, E, F, T, E, T, F, E, F]), ([E, T, F, E, E, E, T, F, T, E, T, F, E, F], [E, T, F, E, E, F, T, E, T, E, T, F, E, F]), ([E, T, F, E, E, T, E, F, E, T, T, F, E, F], [E, T, F, E, E, T, E, F, E, T, T, F, F, E]), ([E, T, F, E, E, T, E, F, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6562 (And.intro z_6444 (And.intro z_2849 (And.intro z_5376 trivial))))

theorem z_6564 : le (tf [T, E, F, E, E, T, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, E, T, T, F, E, F] [([E, T, F, E, E, T, E, F, E, T, T, F, E, F], [E, T, F, E, E, T, E, F, E, T, T, F, F, E]), ([T, E, F, E, E, E, T, F, E, T, T, F, E, F], [T, F, E, E, E, E, T, F, E, T, T, F, E, F]), ([T, E, F, E, E, T, E, F, E, T, E, F, T, F], [T, F, E, E, E, T, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 (And.intro z_5451 (And.intro z_5426 trivial)))

theorem z_6565 : le (tf [T, E, E, F, E, T, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, E, T, F, E, F] [([E, T, E, F, E, T, E, F, T, E, T, F, E, F], [E, T, F, E, E, T, E, F, T, E, T, F, E, F]), ([T, E, E, F, E, E, T, F, T, E, T, F, E, F], [T, E, E, F, E, F, T, E, T, E, T, F, E, F]), ([T, E, E, F, E, T, E, F, E, T, T, F, E, F], [T, E, F, E, E, T, E, F, E, T, T, F, E, F]), ([T, E, E, F, E, T, E, F, T, E, E, F, T, F], [T, E, F, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6563 (And.intro z_6470 (And.intro z_6564 (And.intro z_5427 trivial))))

theorem z_6566 : le (tf [F, E, E, E, E, F, T, T, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, T, E, T, T, F, F, E] [([F, E, E, E, E, F, T, E, T, T, T, F, F, E], [F, E, E, E, F, E, T, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2768 trivial)

theorem z_6567 : le (tf [E, F, E, E, T, F, E, T, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, T, E, T, T, F, F, E] [([E, F, E, E, E, F, T, T, E, T, T, F, F, E], [F, E, E, E, E, F, T, T, E, T, T, F, F, E]), ([E, F, E, E, T, F, E, E, T, T, T, F, F, E], [F, E, E, E, T, F, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6566 (And.intro z_2769 trivial))

theorem z_6568 : le (tf [F, E, E, T, E, F, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, T, T, T, F, E, F] [([F, E, E, E, T, F, E, E, T, T, T, F, E, F], [F, E, E, E, T, F, E, E, T, T, T, F, F, E]), ([F, E, E, T, E, F, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2769 (And.intro z_5364 trivial))

theorem z_6569 : le (tf [E, F, E, T, E, F, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, E, T, E, T, T, F, E, F] [([E, F, E, E, T, F, E, T, E, T, T, F, E, F], [E, F, E, E, T, F, E, T, E, T, T, F, F, E]), ([E, F, E, T, E, F, E, E, T, T, T, F, E, F], [F, E, E, T, E, F, E, E, T, T, T, F, E, F]), ([E, F, E, T, E, F, E, T, E, T, E, F, T, F], [E, F, E, T, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6567 (And.intro z_6568 (And.intro z_5366 trivial)))

theorem z_6570 : le (tf [F, E, E, E, F, T, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, E, T, T, T, F, E, F] [([F, E, E, E, F, E, T, E, T, T, T, F, E, F], [F, E, E, E, F, E, T, E, T, T, T, F, F, E]), ([F, E, E, E, F, T, E, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2768 (And.intro z_5359 trivial))

theorem z_6571 : le (tf [E, F, E, T, F, E, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, T, T, T, F, E, F] [([E, F, E, E, F, T, E, E, T, T, T, F, E, F], [F, E, E, E, F, T, E, E, T, T, T, F, E, F]), ([E, F, E, T, F, E, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6570 (And.intro z_5364 trivial))

theorem z_6572 : le (tf [E, T, F, E, F, E, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, T, T, T, F, E, F] [([E, E, F, T, F, E, E, E, T, T, T, F, E, F], [E, F, E, T, F, E, E, E, T, T, T, F, E, F]), ([E, T, F, E, F, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6571 (And.intro z_5371 trivial))

theorem z_6573 : le (tf [E, T, F, E, E, F, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, T, E, T, T, F, E, F] [([E, E, F, T, E, F, E, T, E, T, T, F, E, F], [E, F, E, T, E, F, E, T, E, T, T, F, E, F]), ([E, T, F, E, E, F, E, E, T, T, T, F, E, F], [E, T, F, E, F, E, E, E, T, T, T, F, E, F]), ([E, T, F, E, E, F, E, T, E, T, E, F, T, F], [E, T, F, E, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6569 (And.intro z_6572 (And.intro z_5373 trivial)))

theorem z_6574 : le (tf [E, T, F, E, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, E, T, T, F, E, F] [([E, E, F, T, E, T, F, E, E, T, T, F, E, F], [E, F, E, T, E, T, F, E, E, T, T, F, E, F]), ([E, T, F, E, E, E, F, T, E, T, T, F, E, F], [E, T, F, E, E, F, E, T, E, T, T, F, E, F]), ([E, T, F, E, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5443 (And.intro z_6573 (And.intro z_5375 trivial)))

theorem z_6575 : le (tf [T, F, E, E, E, E, F, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, E, T, E, F, T, F] [([E, F, T, E, E, E, F, T, E, T, E, F, T, F], [E, F, T, E, E, F, E, T, E, T, E, F, T, F]), ([T, F, E, E, E, E, F, E, T, T, E, F, T, F], [T, F, E, E, E, E, F, E, T, T, F, E, T, F]), ([T, F, E, E, E, E, F, T, E, E, T, F, T, F], [T, F, E, E, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5418 (And.intro z_5411 (And.intro z_5424 trivial)))

theorem z_6576 : le (tf [T, E, F, E, E, E, F, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, E, T, T, F, E, F] [([E, T, F, E, E, E, F, T, E, T, T, F, E, F], [E, T, F, E, E, F, E, T, E, T, T, F, E, F]), ([T, E, F, E, E, E, F, E, T, T, T, F, E, F], [T, F, E, E, E, E, F, E, T, T, T, F, E, F]), ([T, E, F, E, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, E, F, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6573 (And.intro z_5450 (And.intro z_6575 trivial)))

theorem z_6577 : le (tf [T, E, F, E, E, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, E, T, E, F, T, F] [([E, T, F, E, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, F, T, E, E, E, T, E, F, T, F]), ([T, E, F, E, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, E, F, T, E, T, E, F, T, F]), ([T, E, F, E, E, T, F, E, E, E, T, F, T, F], [T, F, E, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5375 (And.intro z_6575 (And.intro z_5425 trivial)))

theorem z_6578 : le (tf [T, E, E, F, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, E, T, T, F, E, F] [([E, T, E, F, E, T, F, E, E, T, T, F, E, F], [E, T, F, E, E, T, F, E, E, T, T, F, E, F]), ([T, E, E, F, E, E, F, T, E, T, T, F, E, F], [T, E, F, E, E, E, F, T, E, T, T, F, E, F]), ([T, E, E, F, E, T, F, E, E, T, E, F, T, F], [T, E, F, E, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6574 (And.intro z_6576 (And.intro z_6577 trivial)))

theorem z_6579 : le (tf [T, E, F, T, E, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, T, E, F, T, F] [([E, T, F, T, E, E, F, E, E, T, E, F, T, F], [E, T, F, T, E, F, E, E, E, T, E, F, T, F]), ([T, E, F, E, T, E, F, E, E, T, E, F, T, F], [T, F, E, E, T, E, F, E, E, T, E, F, T, F]), ([T, E, F, T, E, E, F, E, E, E, T, F, T, F], [T, F, E, T, E, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5394 (And.intro z_5432 (And.intro z_5433 trivial)))

theorem z_6580 : le (tf [T, E, E, T, F, E, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, E, T, T, F, E, F] [([E, T, E, T, F, E, F, E, E, T, T, F, E, F], [E, T, F, T, E, E, F, E, E, T, T, F, E, F]), ([T, E, E, E, F, T, F, E, E, T, T, F, E, F], [T, E, E, F, E, T, F, E, E, T, T, F, E, F]), ([T, E, E, T, F, E, F, E, E, T, E, F, T, F], [T, E, F, T, E, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6560 (And.intro z_6578 (And.intro z_6579 trivial)))

theorem z_6581 : le (tf [T, E, E, T, F, E, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, F, T, E, T, F, E, F] [([E, T, E, T, F, E, E, F, T, E, T, F, E, F], [E, T, F, T, E, E, E, F, T, E, T, F, E, F]), ([T, E, E, E, F, T, E, F, T, E, T, F, E, F], [T, E, E, F, E, T, E, F, T, E, T, F, E, F]), ([T, E, E, T, F, E, E, F, E, T, T, F, E, F], [T, E, E, T, F, E, F, E, E, T, T, F, E, F]), ([T, E, E, T, F, E, E, F, T, E, E, F, T, F], [T, E, F, T, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6561 (And.intro z_6565 (And.intro z_6580 (And.intro z_5435 trivial))))

theorem z_6582 : le (tf [T, E, E, T, E, F, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, T, F, E, E, T, F, E, F] [([E, T, E, T, E, F, T, F, E, E, T, F, E, F], [E, T, E, T, E, F, T, F, E, E, T, F, F, E]), ([T, E, E, E, T, F, T, F, E, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F]), ([T, E, E, T, E, F, E, F, T, E, T, F, E, F], [T, E, E, T, F, E, E, F, T, E, T, F, E, F]), ([T, E, E, T, E, F, T, F, E, E, E, F, T, F], [T, E, E, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3577 (And.intro z_6116 (And.intro z_6581 (And.intro z_5436 trivial))))

theorem z_6583 : le (tf [E, T, E, F, E, T, T, F, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, F, T, E, F, E] [([E, E, T, F, E, T, T, F, E, F, T, E, F, E], [E, E, T, F, E, T, T, F, E, F, T, F, E, E]), ([E, T, E, F, E, T, E, F, T, F, T, E, F, E], [E, T, F, E, E, T, E, F, T, F, T, E, F, E]), ([E, T, E, F, E, T, T, F, E, F, E, T, F, E], [E, T, F, E, E, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_753 (And.intro z_3158 (And.intro z_1264 trivial)))

theorem z_6584 : le (tf [T, E, F, E, E, E, T, F, T, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, F, T, E, F, E] [([E, T, F, E, E, E, T, F, T, F, T, E, F, E], [E, T, F, E, E, F, T, E, T, F, T, E, F, E]), ([T, E, F, E, E, E, T, F, T, F, E, T, F, E], [T, F, E, E, E, E, T, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3157 (And.intro z_4851 trivial))

theorem z_6585 : le (tf [T, E, E, F, E, T, E, F, T, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, F, T, F, T, E, F, E] [([E, T, E, F, E, T, E, F, T, F, T, E, F, E], [E, T, F, E, E, T, E, F, T, F, T, E, F, E]), ([T, E, E, F, E, E, T, F, T, F, T, E, F, E], [T, E, F, E, E, E, T, F, T, F, T, E, F, E]), ([T, E, E, F, E, T, E, F, T, F, E, T, F, E], [T, E, F, E, E, T, E, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3158 (And.intro z_6584 (And.intro z_4861 trivial)))

theorem z_6586 : le (tf [T, E, E, E, F, T, T, F, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, F, T, E, F, E] [([E, T, E, E, F, T, T, F, E, F, T, E, F, E], [E, T, E, F, E, T, T, F, E, F, T, E, F, E]), ([T, E, E, E, F, T, E, F, T, F, T, E, F, E], [T, E, E, F, E, T, E, F, T, F, T, E, F, E]), ([T, E, E, E, F, T, T, F, E, F, E, T, F, E], [T, E, E, F, E, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6583 (And.intro z_6585 (And.intro z_4863 trivial)))

theorem z_6587 : le (tf [T, E, E, T, F, E, E, F, T, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, F, T, F, T, E, F, E] [([E, T, E, T, F, E, E, F, T, F, T, E, F, E], [E, T, F, T, E, E, E, F, T, F, T, E, F, E]), ([T, E, E, E, F, T, E, F, T, F, T, E, F, E], [T, E, E, F, E, T, E, F, T, F, T, E, F, E]), ([T, E, E, T, F, E, E, F, T, F, E, T, F, E], [T, E, E, T, F, E, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2724 (And.intro z_6585 (And.intro z_4879 trivial)))

theorem z_6588 : le (tf [E, E, T, F, E, T, T, F, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, T, F, F, E, T, E, E, F] [([E, E, E, F, T, T, T, F, F, E, T, E, E, F], [E, E, E, F, T, T, T, F, F, E, T, E, F, E]), ([E, E, T, F, E, T, T, F, F, E, E, T, E, F], [E, E, T, F, E, T, T, F, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3734 (And.intro z_3736 trivial))

theorem z_6589 : le (tf [E, T, E, F, E, T, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, F, T, E, E, F] [([E, E, T, F, E, T, T, F, E, F, T, E, E, F], [E, E, T, F, E, T, T, F, F, E, T, E, E, F]), ([E, T, E, F, E, T, E, F, T, F, T, E, E, F], [E, T, F, E, E, T, E, F, T, F, T, E, E, F]), ([E, T, E, F, E, T, T, F, E, F, E, T, E, F], [E, T, E, F, E, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6588 (And.intro z_6449 (And.intro z_5178 trivial)))

theorem z_6590 : le (tf [T, E, E, E, F, T, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, F, T, E, E, F] [([E, T, E, E, F, T, T, F, E, F, T, E, E, F], [E, T, E, F, E, T, T, F, E, F, T, E, E, F]), ([T, E, E, E, F, T, E, F, T, F, T, E, E, F], [T, E, E, F, E, T, E, F, T, F, T, E, E, F]), ([T, E, E, E, F, T, T, F, E, F, E, T, E, F], [T, E, E, E, F, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6589 (And.intro z_6451 (And.intro z_5199 trivial)))

theorem z_6591 : le (tf [E, T, E, F, E, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, E, T, F, E, F] [([E, E, T, F, E, T, T, F, E, E, T, F, E, F], [E, E, T, F, E, T, T, F, E, E, T, F, F, E]), ([E, T, E, F, E, T, E, F, T, E, T, F, E, F], [E, T, F, E, E, T, E, F, T, E, T, F, E, F]), ([E, T, E, F, E, T, T, F, E, E, E, F, T, F], [E, T, F, E, E, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2777 (And.intro z_6563 (And.intro z_5377 trivial)))

theorem z_6592 : le (tf [E, T, E, T, F, E, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, T, F, E, E, T, F, E, F] [([E, E, T, T, F, E, T, F, E, E, T, F, E, F], [E, E, T, T, F, E, T, F, E, E, T, F, F, E]), ([E, T, E, E, F, T, T, F, E, E, T, F, E, F], [E, T, E, F, E, T, T, F, E, E, T, F, E, F]), ([E, T, E, T, F, E, E, F, T, E, T, F, E, F], [E, T, F, T, E, E, E, F, T, E, T, F, E, F]), ([E, T, E, T, F, E, T, F, E, E, E, F, T, F], [E, T, F, T, E, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2786 (And.intro z_6591 (And.intro z_6561 (And.intro z_5396 trivial))))

theorem z_6593 : le (tf [T, E, E, E, F, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, T, F, E, E, T, F, E, F] [([E, T, E, E, F, T, T, F, E, E, T, F, E, F], [E, T, E, F, E, T, T, F, E, E, T, F, E, F]), ([T, E, E, E, F, T, E, F, T, E, T, F, E, F], [T, E, E, F, E, T, E, F, T, E, T, F, E, F]), ([T, E, E, E, F, T, T, F, E, E, E, F, T, F], [T, E, E, F, E, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6591 (And.intro z_6565 (And.intro z_5428 trivial)))

theorem z_6594 : le (tf [T, E, F, E, E, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, E, T, F, E, F] [([E, T, F, E, E, T, T, F, E, E, T, F, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F]), ([T, E, F, E, E, T, E, F, T, E, T, F, E, F], [T, E, F, E, E, T, E, F, T, F, T, E, E, F]), ([T, E, F, E, E, T, T, F, E, E, E, F, T, F], [T, E, F, E, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5008 (And.intro z_5014 (And.intro z_4242 trivial)))

theorem z_6595 : le (tf [T, E, F, E, E, E, T, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, T, F, T, E, E, F] [([E, T, F, E, E, E, T, F, T, F, T, E, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F]), ([T, E, F, E, E, E, T, F, T, F, E, T, E, F], [T, E, F, E, E, F, T, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6198 (And.intro z_6206 trivial))

theorem z_6596 : le (tf [T, E, F, E, E, T, E, F, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, E, T, E, F] [([E, T, F, E, E, T, E, F, T, F, E, T, E, F], [E, T, F, E, E, T, E, F, T, F, E, T, F, E]), ([T, E, F, E, E, E, T, F, T, F, E, T, E, F], [T, E, F, E, E, F, T, E, T, F, E, T, E, F]), ([T, E, F, E, E, T, E, F, E, F, T, T, E, F], [T, E, F, E, E, T, E, F, E, F, T, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, E, E, T, F], [T, F, E, E, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3404 (And.intro z_6206 (And.intro z_5195 (And.intro z_5100 trivial))))

theorem z_6597 : le (tf [E, F, E, T, E, T, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, T, E, F, E, T, E, F] [([E, F, E, E, T, T, F, T, E, F, E, T, E, F], [E, F, E, E, T, T, F, T, E, F, E, T, F, E]), ([E, F, E, T, E, T, F, E, T, F, E, T, E, F], [E, F, E, T, E, T, F, E, T, F, E, T, F, E]), ([E, F, E, T, E, T, F, T, E, F, E, E, T, F], [E, F, E, T, F, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2789 (And.intro z_1253 (And.intro z_4260 trivial)))

theorem z_6598 : le (tf [E, T, F, E, E, T, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, E, F, E, T, E, F] [([E, E, F, T, E, T, F, T, E, F, E, T, E, F], [E, F, E, T, E, T, F, T, E, F, E, T, E, F]), ([E, T, F, E, E, T, F, E, T, F, E, T, E, F], [E, T, F, E, E, T, F, E, T, F, E, T, F, E]), ([E, T, F, E, E, T, F, T, E, F, E, E, T, F], [E, T, F, E, F, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6597 (And.intro z_1262 (And.intro z_4261 trivial)))

theorem z_6599 : le (tf [E, T, E, F, E, T, F, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, F, T, E, F, T, E, E, F] [([E, E, T, F, E, T, F, T, E, F, T, E, E, F], [E, E, T, F, E, T, F, T, E, F, T, E, F, E]), ([E, T, E, F, E, T, F, E, T, F, T, E, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F]), ([E, T, E, F, E, T, F, T, E, F, E, T, E, F], [E, T, F, E, E, T, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2817 (And.intro z_5218 (And.intro z_6598 trivial)))

theorem z_6600 : le (tf [T, E, F, E, E, T, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, E, F, E, E, T, F] [([E, T, F, E, E, T, F, T, E, F, E, E, T, F], [E, T, F, E, F, T, E, T, E, F, E, E, T, F]), ([T, E, F, E, E, T, F, E, T, F, E, E, T, F], [T, F, E, E, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4261 (And.intro z_4036 trivial))

theorem z_6601 : le (tf [T, E, E, F, E, T, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, E, F, E, T, E, F] [([E, T, E, F, E, T, F, T, E, F, E, T, E, F], [E, T, F, E, E, T, F, T, E, F, E, T, E, F]), ([T, E, E, F, E, T, F, E, T, F, E, T, E, F], [T, E, E, F, E, T, F, E, T, F, E, T, F, E]), ([T, E, E, F, E, T, F, T, E, F, E, E, T, F], [T, E, F, E, E, T, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6598 (And.intro z_4870 (And.intro z_6600 trivial)))

theorem z_6602 : le (tf [F, E, E, E, T, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, E, E, F, T, F] [([F, E, E, E, T, T, F, E, T, E, E, F, T, F], [F, E, E, E, T, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6333 trivial)

theorem z_6603 : le (tf [E, F, E, T, E, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, T, E, E, E, F, T, F] [([E, F, E, E, T, T, F, T, E, E, E, F, T, F], [F, E, E, E, T, T, F, T, E, E, E, F, T, F]), ([E, F, E, T, E, T, F, E, T, E, E, F, T, F], [F, E, E, T, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6602 (And.intro z_6355 trivial))

theorem z_6604 : le (tf [E, T, F, E, E, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, E, E, E, F, T, F] [([E, E, F, T, E, T, F, T, E, E, E, F, T, F], [E, F, E, T, E, T, F, T, E, E, E, F, T, F]), ([E, T, F, E, E, T, F, E, T, E, E, F, T, F], [E, T, F, E, E, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6603 (And.intro z_6395 trivial))

theorem z_6605 : le (tf [T, E, E, F, E, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, E, E, E, F, T, F] [([E, T, E, F, E, T, F, T, E, E, E, F, T, F], [E, T, F, E, E, T, F, T, E, E, E, F, T, F]), ([T, E, E, F, E, T, F, E, T, E, E, F, T, F], [T, E, F, E, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6604 (And.intro z_6500 trivial))

theorem z_6606 : le (tf [F, E, E, E, T, T, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, E, F, E, E, F, T, F] [([F, E, E, E, T, T, E, T, F, E, E, F, T, F], [F, E, E, E, T, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6602 trivial)

theorem z_6607 : le (tf [E, F, E, T, E, T, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, E, F, E, E, F, T, F] [([E, F, E, E, T, T, T, E, F, E, E, F, T, F], [F, E, E, E, T, T, T, E, F, E, E, F, T, F]), ([E, F, E, T, E, T, E, T, F, E, E, F, T, F], [E, F, E, T, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6606 (And.intro z_6603 trivial))

theorem z_6608 : le (tf [E, T, F, E, E, T, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, E, F, E, E, F, T, F] [([E, E, F, T, E, T, T, E, F, E, E, F, T, F], [E, F, E, T, E, T, T, E, F, E, E, F, T, F]), ([E, T, F, E, E, T, E, T, F, E, E, F, T, F], [E, T, F, E, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6607 (And.intro z_6604 trivial))

theorem z_6609 : le (tf [T, E, E, F, E, T, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, E, F, E, E, F, T, F] [([E, T, E, F, E, T, T, E, F, E, E, F, T, F], [E, T, F, E, E, T, T, E, F, E, E, F, T, F]), ([T, E, E, F, E, T, E, T, F, E, E, F, T, F], [T, E, E, F, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6608 (And.intro z_6605 trivial))

theorem z_6610 : le (tf [E, T, F, T, E, E, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, E, F, E, T, E, F] [([E, T, F, E, T, E, F, T, E, F, E, T, E, F], [E, T, F, E, T, F, E, T, E, F, E, T, E, F]), ([E, T, F, T, E, E, F, E, T, F, E, T, E, F], [E, T, F, T, E, E, F, E, T, F, E, T, F, E]), ([E, T, F, T, E, E, F, T, E, F, E, E, T, F], [E, T, F, T, E, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6299 (And.intro z_2520 (And.intro z_4811 trivial)))

theorem z_6611 : le (tf [E, T, E, T, F, E, F, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, F, T, E, F, T, E, E, F] [([E, E, T, T, F, E, F, T, E, F, T, E, E, F], [E, E, T, T, F, E, F, T, E, F, T, E, F, E]), ([E, T, E, E, F, T, F, T, E, F, T, E, E, F], [E, T, E, F, E, T, F, T, E, F, T, E, E, F]), ([E, T, E, T, F, E, F, E, T, F, T, E, E, F], [E, T, E, T, F, E, F, E, T, F, T, E, F, E]), ([E, T, E, T, F, E, F, T, E, F, E, T, E, F], [E, T, F, T, E, E, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2833 (And.intro z_6599 (And.intro z_2834 (And.intro z_6610 trivial))))

theorem z_6612 : le (tf [T, E, F, T, E, E, F, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, T, E, F, E, E, T, F] [([E, T, F, T, E, E, F, T, E, F, E, E, T, F], [E, T, F, T, E, F, E, T, E, F, E, E, T, F]), ([T, E, F, E, T, E, F, T, E, F, E, E, T, F], [T, F, E, E, T, E, F, T, E, F, E, E, T, F]), ([T, E, F, T, E, E, F, E, T, F, E, E, T, F], [T, F, E, T, E, E, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4811 (And.intro z_6309 (And.intro z_4915 trivial)))

theorem z_6613 : le (tf [T, E, E, T, F, E, F, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, E, F, E, T, E, F] [([E, T, E, T, F, E, F, T, E, F, E, T, E, F], [E, T, F, T, E, E, F, T, E, F, E, T, E, F]), ([T, E, E, E, F, T, F, T, E, F, E, T, E, F], [T, E, E, F, E, T, F, T, E, F, E, T, E, F]), ([T, E, E, T, F, E, F, E, T, F, E, T, E, F], [T, E, F, T, E, E, F, E, T, F, E, T, E, F]), ([T, E, E, T, F, E, F, T, E, F, E, E, T, F], [T, E, F, T, E, E, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6610 (And.intro z_6601 (And.intro z_4912 (And.intro z_6612 trivial))))

theorem z_6614 : le (tf [E, T, F, T, F, E, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, F, E, E, T, T, F] [([E, T, F, E, F, T, E, E, F, E, E, T, T, F], [E, T, F, F, E, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6220 trivial)

theorem z_6615 : le (tf [E, T, F, T, F, E, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, F, T, E, T, F] [([E, T, F, E, F, T, E, E, E, F, T, E, T, F], [E, T, F, F, E, T, E, E, E, F, T, E, T, F]), ([E, T, F, T, F, E, E, E, E, F, E, T, T, F], [E, T, F, T, F, E, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6410 (And.intro z_6614 trivial))

theorem z_6616 : le (tf [E, T, F, T, F, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, T, E, F, T, F] [([E, T, F, E, F, T, E, E, E, T, E, F, T, F], [E, T, F, E, F, T, E, E, E, T, F, E, T, F]), ([E, T, F, T, F, E, E, E, E, E, T, F, T, F], [E, T, F, T, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6394 (And.intro z_6615 trivial))

theorem z_6617 : le (tf [E, T, F, T, E, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, T, E, E, F, T, F] [([E, T, F, E, T, F, E, E, T, E, E, F, T, F], [E, T, F, F, T, E, E, E, T, E, E, F, T, F]), ([E, T, F, T, E, F, E, E, E, T, E, F, T, F], [E, T, F, T, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6223 (And.intro z_6616 trivial))

theorem z_6618 : le (tf [E, T, F, T, E, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, E, E, E, F, T, F] [([E, T, F, E, T, E, F, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, E, F, T, F]), ([E, T, F, T, E, E, F, E, T, E, E, F, T, F], [E, T, F, T, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6522 (And.intro z_6617 trivial))

theorem z_6619 : le (tf [T, E, F, T, F, E, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, E, E, T, F, T, F] [([E, T, F, T, F, E, E, E, E, E, T, F, T, F], [E, T, F, T, F, E, E, E, E, F, T, E, T, F]), ([T, E, F, E, F, T, E, E, E, E, T, F, T, F], [T, E, F, E, F, T, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6615 (And.intro z_6498 trivial))

theorem z_6620 : le (tf [T, E, F, T, E, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, F, E, E, E, T, E, F, T, F] [([E, T, F, T, E, F, E, E, E, T, E, F, T, F], [E, T, F, T, F, E, E, E, E, T, E, F, T, F]), ([T, E, F, E, T, F, E, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F]), ([T, E, F, T, E, F, E, E, E, E, T, F, T, F], [T, E, F, T, F, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6616 (And.intro z_6267 (And.intro z_6619 trivial)))

theorem z_6621 : le (tf [T, E, F, T, E, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, E, E, F, T, F] [([E, T, F, T, E, E, F, E, T, E, E, F, T, F], [E, T, F, T, E, F, E, E, T, E, E, F, T, F]), ([T, E, F, E, T, E, F, E, T, E, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, E, F, T, F]), ([T, E, F, T, E, E, F, E, E, T, E, F, T, F], [T, E, F, T, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6617 (And.intro z_6268 (And.intro z_6620 trivial)))

theorem z_6622 : le (tf [T, E, E, T, F, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, T, E, E, E, F, T, F] [([E, T, E, T, F, E, F, T, E, E, E, F, T, F], [E, T, F, T, E, E, F, T, E, E, E, F, T, F]), ([T, E, E, E, F, T, F, T, E, E, E, F, T, F], [T, E, E, F, E, T, F, T, E, E, E, F, T, F]), ([T, E, E, T, F, E, F, E, T, E, E, F, T, F], [T, E, F, T, E, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6618 (And.intro z_6605 (And.intro z_6621 trivial)))

theorem z_6623 : le (tf [E, T, F, T, E, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, E, F, E, E, F, T, F] [([E, T, F, E, T, E, T, E, F, E, E, F, T, F], [E, T, F, E, T, E, T, F, E, E, E, F, T, F]), ([E, T, F, T, E, E, E, T, F, E, E, F, T, F], [E, T, F, T, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6414 (And.intro z_6618 trivial))

theorem z_6624 : le (tf [T, E, E, T, F, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, E, F, E, E, F, T, F] [([E, T, E, T, F, E, T, E, F, E, E, F, T, F], [E, T, F, T, E, E, T, E, F, E, E, F, T, F]), ([T, E, E, E, F, T, T, E, F, E, E, F, T, F], [T, E, E, F, E, T, T, E, F, E, E, F, T, F]), ([T, E, E, T, F, E, E, T, F, E, E, F, T, F], [T, E, E, T, F, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6623 (And.intro z_6609 (And.intro z_6622 trivial)))

theorem z_6625 : le (tf [E, E, T, T, T, F, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, E, E, E, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6626 : le (tf [E, E, T, T, F, F, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6627 : le (tf [E, E, T, T, F, F, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, E, F, E, T, E, T, F] [([E, E, T, T, F, F, E, E, F, E, E, T, T, F], [E, E, T, T, F, F, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6626 trivial)

theorem z_6628 : le (tf [E, E, T, T, F, F, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, E, T, F, E, E, T, F] [([E, E, T, T, F, F, E, E, E, F, T, E, T, F], [E, E, T, T, F, F, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6627 trivial)

theorem z_6629 : le (tf [E, E, T, T, F, F, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, E, T, E, E, F, E, T, F] [([E, E, T, T, F, F, E, E, T, E, F, E, T, F], [E, E, T, T, F, F, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6628 trivial)

theorem z_6630 : le (tf [E, E, T, T, F, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, F, T, E, E, E, E, F, T, F] [([E, E, T, T, F, F, E, T, E, E, E, F, T, F], [E, E, T, T, F, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6629 trivial)

theorem z_6631 : le (tf [E, F, T, E, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, T, F, E, E, E, F, T, F] [([E, F, E, T, E, T, T, F, E, E, E, F, T, F], [F, E, E, T, E, T, T, F, E, E, E, F, T, F]), ([E, F, T, E, E, T, E, F, T, E, E, F, T, F], [F, E, T, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6356 (And.intro z_6458 trivial))

theorem z_6632 : le (tf [F, E, E, E, T, F, T, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, E, E, F, T, F] [([F, E, E, E, T, F, E, T, T, E, E, F, T, F], [F, E, E, E, T, F, E, T, T, E, F, E, T, F]), ([F, E, E, E, T, F, T, E, E, T, E, F, T, F], [F, E, E, E, T, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6331 (And.intro z_6399 trivial))

theorem z_6633 : le (tf [F, E, F, E, E, E, E, T, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, F, T, E, T, F] [([F, E, F, E, E, E, E, T, T, F, E, T, T, F], [F, F, E, E, E, E, E, T, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6322 trivial)

theorem z_6634 : le (tf [F, E, F, E, E, E, E, T, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, T, E, F, T, F] [([F, E, F, E, E, E, E, T, T, E, T, F, T, F], [F, E, F, E, E, E, E, T, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6633 trivial)

theorem z_6635 : le (tf [F, E, E, F, E, E, T, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, F, T, E, T, F] [([F, E, E, F, E, E, E, T, T, F, T, E, T, F], [F, E, F, E, E, E, E, T, T, F, T, E, T, F]), ([F, E, E, F, E, E, T, E, T, F, E, T, T, F], [F, E, F, E, E, E, T, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6633 (And.intro z_6340 trivial))

theorem z_6636 : le (tf [F, E, E, F, E, E, T, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, T, E, F, T, F] [([F, E, E, F, E, E, E, T, T, T, E, F, T, F], [F, E, F, E, E, E, E, T, T, T, E, F, T, F]), ([F, E, E, F, E, E, T, E, T, E, T, F, T, F], [F, E, E, F, E, E, T, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6634 (And.intro z_6635 trivial))

theorem z_6637 : le (tf [F, E, E, F, E, E, T, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, E, E, T, F, T, F] [([F, E, E, F, E, E, T, E, T, E, T, F, T, F], [F, E, E, F, E, E, T, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6635 trivial)

theorem z_6638 : le (tf [F, E, E, E, F, E, T, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, E, T, E, F, T, F] [([F, E, E, E, F, E, T, E, T, T, E, F, T, F], [F, E, E, F, E, E, T, E, T, T, E, F, T, F]), ([F, E, E, E, F, E, T, T, E, E, T, F, T, F], [F, E, E, F, E, E, T, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6636 (And.intro z_6637 trivial))

theorem z_6639 : le (tf [F, E, E, F, T, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, T, T, E, F, T, F] [([F, E, E, F, E, T, E, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, E, T, T, F, E, T, F]), ([F, E, E, F, T, E, E, E, T, E, T, F, T, F], [F, E, E, F, T, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6336 (And.intro z_6476 trivial))

theorem z_6640 : le (tf [F, E, E, F, T, E, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, E, E, T, F, T, F] [([F, E, E, F, E, T, E, T, E, E, T, F, T, F], [F, E, E, F, E, T, E, T, E, F, T, E, T, F]), ([F, E, E, F, T, E, E, E, T, E, T, F, T, F], [F, E, E, F, T, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6337 (And.intro z_6476 trivial))

theorem z_6641 : le (tf [F, E, E, E, T, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, E, T, E, F, T, F] [([F, E, E, E, E, F, T, T, E, T, E, F, T, F], [F, E, E, E, F, E, T, T, E, T, E, F, T, F]), ([F, E, E, E, T, F, E, E, T, T, E, F, T, F], [F, E, E, F, T, E, E, E, T, T, E, F, T, F]), ([F, E, E, E, T, F, E, T, E, E, T, F, T, F], [F, E, E, F, T, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6638 (And.intro z_6639 (And.intro z_6640 trivial)))

theorem z_6642 : le (tf [F, E, F, E, E, E, E, T, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, F, T, E, T, T, F] [([F, E, F, E, E, E, E, T, F, E, T, T, T, F], [F, F, E, E, E, E, E, T, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6321 trivial)

theorem z_6643 : le (tf [F, E, F, E, E, E, T, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, E, F, E, T, T, T, F] [([F, E, F, E, E, E, E, T, F, E, T, T, T, F], [F, F, E, E, E, E, E, T, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6321 trivial)

theorem z_6644 : le (tf [F, E, E, F, E, E, T, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, F, T, E, T, T, F] [([F, E, E, F, E, E, E, T, F, T, E, T, T, F], [F, E, F, E, E, E, E, T, F, T, E, T, T, F]), ([F, E, E, F, E, E, T, E, F, E, T, T, T, F], [F, E, F, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6642 (And.intro z_6643 trivial))

theorem z_6645 : le (tf [F, E, E, E, F, E, T, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, F, E, E, T, T, F] [([F, E, E, E, F, E, T, E, F, T, E, T, T, F], [F, E, E, F, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6644 trivial)

theorem z_6646 : le (tf [F, E, F, E, T, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, E, F, E, T, T, T, F] [([F, E, F, E, E, T, E, E, F, E, T, T, T, F], [F, F, E, E, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6233 trivial)

theorem z_6647 : le (tf [F, E, E, F, T, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, F, T, E, T, T, F] [([F, E, E, F, E, T, E, E, F, T, E, T, T, F], [F, E, F, E, E, T, E, E, F, T, E, T, T, F]), ([F, E, E, F, T, E, E, E, F, E, T, T, T, F], [F, E, F, E, T, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6234 (And.intro z_6646 trivial))

theorem z_6648 : le (tf [F, E, E, E, T, F, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, F, E, E, T, T, F] [([F, E, E, E, E, F, T, T, F, E, E, T, T, F], [F, E, E, E, F, E, T, T, F, E, E, T, T, F]), ([F, E, E, E, T, F, E, E, F, T, E, T, T, F], [F, E, E, F, T, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6645 (And.intro z_6647 trivial))

theorem z_6649 : le (tf [F, E, E, E, T, T, F, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, F, E, E, T, T, F] [([F, E, E, E, T, E, F, T, F, E, E, T, T, F], [F, E, E, E, T, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6648 trivial)

theorem z_6650 : le (tf [F, E, E, E, T, T, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, F, T, E, T, F] [([F, E, E, E, T, E, F, T, E, F, T, E, T, F], [F, E, E, E, T, E, F, T, E, F, T, F, T, E]), ([F, E, E, E, T, T, F, E, E, F, E, T, T, F], [F, E, E, E, T, T, F, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3651 (And.intro z_6649 trivial))

theorem z_6651 : le (tf [F, E, E, E, T, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, T, E, F, T, F] [([F, E, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, E, T, F, E, T, E, T, E, F, T, F]), ([F, E, E, E, T, T, F, E, E, E, T, F, T, F], [F, E, E, E, T, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6641 (And.intro z_6650 trivial))

theorem z_6652 : le (tf [F, E, E, E, T, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, F, T, E, E, F, T, F] [([F, E, E, E, T, E, T, F, T, E, E, F, T, F], [F, E, E, E, T, F, T, E, T, E, E, F, T, F]), ([F, E, E, E, T, T, E, F, E, T, E, F, T, F], [F, E, E, E, T, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6632 (And.intro z_6651 trivial))

theorem z_6653 : le (tf [F, E, E, T, E, E, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, F, T, E, E, F, T, F] [([F, E, E, E, T, E, T, F, T, E, E, F, T, F], [F, E, E, E, T, F, T, E, T, E, E, F, T, F]), ([F, E, E, T, E, E, T, F, E, T, E, F, T, F], [F, E, E, T, E, F, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6632 (And.intro z_6400 trivial))

theorem z_6654 : le (tf [F, E, E, T, E, F, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, T, F, T, E, T, F] [([F, E, E, E, T, F, E, E, T, F, T, E, T, F], [F, E, E, F, T, E, E, E, T, F, T, E, T, F]), ([F, E, E, T, E, F, E, E, T, F, E, T, T, F], [F, E, E, T, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6476 (And.intro z_6345 trivial))

theorem z_6655 : le (tf [F, E, E, T, E, F, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, E, E, T, F, T, F] [([F, E, E, E, T, F, E, T, E, E, T, F, T, F], [F, E, E, F, T, E, E, T, E, E, T, F, T, F]), ([F, E, E, T, E, F, E, E, T, E, T, F, T, F], [F, E, E, T, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6640 (And.intro z_6654 trivial))

theorem z_6656 : le (tf [F, E, E, T, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, E, E, T, F, T, F] [([F, E, E, E, T, T, F, E, E, E, T, F, T, F], [F, E, E, E, T, T, F, E, E, F, T, E, T, F]), ([F, E, E, T, E, E, F, T, E, E, T, F, T, F], [F, E, E, T, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6650 (And.intro z_6655 trivial))

theorem z_6657 : le (tf [F, E, E, T, E, T, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, E, T, E, F, T, F] [([F, E, E, E, T, T, E, F, E, T, E, F, T, F], [F, E, E, E, T, T, F, E, E, T, E, F, T, F]), ([F, E, E, T, E, E, T, F, E, T, E, F, T, F], [F, E, E, T, E, F, T, E, E, T, E, F, T, F]), ([F, E, E, T, E, T, E, F, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6651 (And.intro z_6400 (And.intro z_6656 trivial)))

theorem z_6658 : le (tf [E, F, E, T, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, F, T, E, E, F, T, F] [([E, F, E, E, T, T, E, F, T, E, E, F, T, F], [F, E, E, E, T, T, E, F, T, E, E, F, T, F]), ([E, F, E, T, E, E, T, F, T, E, E, F, T, F], [F, E, E, T, E, E, T, F, T, E, E, F, T, F]), ([E, F, E, T, E, T, E, F, E, T, E, F, T, F], [F, E, E, T, E, T, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6652 (And.intro z_6653 (And.intro z_6657 trivial)))

theorem z_6659 : le (tf [F, E, T, E, E, F, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, T, F, E, T, F] [([F, E, E, T, E, F, E, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, E, T, T, F, E, T, F]), ([F, E, T, E, E, F, E, E, T, E, F, T, T, F], [F, E, T, E, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6346 (And.intro z_6454 trivial))

theorem z_6660 : le (tf [F, T, E, E, F, E, E, E, E, T, F, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, T, F, T, T, F] [([F, E, T, E, F, E, E, E, E, T, F, T, T, F], [F, E, T, F, E, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6453 trivial)

theorem z_6661 : le (tf [F, T, E, E, E, F, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, T, E, F, T, T, F] [([F, E, T, E, E, F, E, E, T, E, F, T, T, F], [F, E, T, E, F, E, E, E, T, E, F, T, T, F]), ([F, T, E, E, E, F, E, E, E, T, F, T, T, F], [F, T, E, E, F, E, E, E, E, T, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6454 (And.intro z_6660 trivial))

theorem z_6662 : le (tf [F, T, E, E, E, E, F, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, T, T, F, E, T, F] [([F, E, T, E, E, E, F, E, T, T, F, E, T, F], [F, E, T, E, E, F, E, E, T, T, F, E, T, F]), ([F, T, E, E, E, E, F, E, T, E, F, T, T, F], [F, T, E, E, E, F, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6659 (And.intro z_6661 trivial))

theorem z_6663 : le (tf [F, T, E, E, F, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, E, E, F, T, T, F] [([F, E, T, E, F, E, E, T, E, E, F, T, T, F], [F, E, T, F, E, E, E, T, E, E, F, T, T, F]), ([F, T, E, E, F, E, E, E, T, E, F, T, T, F], [F, T, E, F, E, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6252 (And.intro z_6404 trivial))

theorem z_6664 : le (tf [F, T, E, E, E, F, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, T, E, E, E, F, T, T, F] [([F, E, T, E, E, F, T, E, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, E, F, T, T, F]), ([F, T, E, E, E, F, E, T, E, E, F, T, T, F], [F, T, E, E, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6253 (And.intro z_6663 trivial))

theorem z_6665 : le (tf [F, T, E, E, E, E, T, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, T, F, E, T, F, E, T, F] [([F, E, T, E, E, E, T, F, E, T, F, E, T, F], [F, E, T, E, E, F, T, E, E, T, F, E, T, F]), ([F, T, E, E, E, E, E, F, T, T, F, E, T, F], [F, T, E, E, E, E, F, E, T, T, F, E, T, F]), ([F, T, E, E, E, E, T, F, E, E, F, T, T, F], [F, T, E, E, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6254 (And.intro z_6662 (And.intro z_6664 trivial)))

theorem z_6666 : le (tf [F, T, E, E, E, E, T, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, T, F, T, E, E, F, T, F] [([F, E, T, E, E, E, T, F, T, E, E, F, T, F], [F, E, T, E, E, F, T, E, T, E, E, F, T, F]), ([F, T, E, E, E, E, T, F, E, T, E, F, T, F], [F, T, E, E, E, E, T, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6255 (And.intro z_6665 trivial))

theorem z_6667 : le (tf [F, E, E, T, E, F, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, T, T, E, F, T, F] [([F, E, E, E, T, F, E, E, T, T, E, F, T, F], [F, E, E, F, T, E, E, E, T, T, E, F, T, F]), ([F, E, E, T, E, F, E, E, T, E, T, F, T, F], [F, E, E, T, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6639 (And.intro z_6654 trivial))

theorem z_6668 : le (tf [F, E, E, T, E, E, F, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, E, T, E, F, T, F] [([F, E, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, E, T, F, E, T, E, T, E, F, T, F]), ([F, E, E, T, E, E, F, E, T, T, E, F, T, F], [F, E, E, T, E, F, E, E, T, T, E, F, T, F]), ([F, E, E, T, E, E, F, T, E, E, T, F, T, F], [F, E, E, T, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6641 (And.intro z_6667 (And.intro z_6655 trivial)))

theorem z_6669 : le (tf [E, F, E, T, E, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, E, T, E, F, T, F] [([E, F, E, E, T, T, F, E, E, T, E, F, T, F], [F, E, E, E, T, T, F, E, E, T, E, F, T, F]), ([E, F, E, T, E, E, F, T, E, T, E, F, T, F], [F, E, E, T, E, E, F, T, E, T, E, F, T, F]), ([E, F, E, T, E, T, F, E, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6651 (And.intro z_6668 (And.intro z_6656 trivial)))

theorem z_6670 : le (tf [F, T, E, F, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, F, T, T, T, F] [([F, E, T, F, E, E, E, E, E, F, T, T, T, F], [F, F, T, E, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6250 trivial)

theorem z_6671 : le (tf [F, T, E, E, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, T, F, E, T, T, F] [([F, E, T, E, F, E, E, E, T, F, E, T, T, F], [F, E, T, F, E, E, E, E, T, F, E, T, T, F]), ([F, T, E, E, F, E, E, E, E, F, T, T, T, F], [F, T, E, F, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6251 (And.intro z_6670 trivial))

theorem z_6672 : le (tf [F, T, E, E, E, F, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, T, F, T, E, T, F] [([F, E, T, E, E, F, E, E, T, F, T, E, T, F], [F, E, T, E, F, E, E, E, T, F, T, E, T, F]), ([F, T, E, E, E, F, E, E, T, F, E, T, T, F], [F, T, E, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6474 (And.intro z_6671 trivial))

theorem z_6673 : le (tf [F, T, E, E, E, F, E, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, E, E, T, F, T, F] [([F, E, T, E, E, F, E, T, E, E, T, F, T, F], [F, E, T, E, F, E, E, T, E, E, T, F, T, F]), ([F, T, E, E, E, F, E, E, T, E, T, F, T, F], [F, T, E, E, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6482 (And.intro z_6672 trivial))

theorem z_6674 : le (tf [F, T, E, E, E, E, F, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, E, T, E, F, T, F] [([F, E, T, E, E, E, F, T, E, T, E, F, T, F], [F, E, T, E, E, F, E, T, E, T, E, F, T, F]), ([F, T, E, E, E, E, F, E, T, T, E, F, T, F], [F, T, E, E, E, E, F, E, T, T, F, E, T, F]), ([F, T, E, E, E, E, F, T, E, E, T, F, T, F], [F, T, E, E, E, F, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6483 (And.intro z_6662 (And.intro z_6673 trivial)))

theorem z_6675 : le (tf [E, F, E, T, F, T, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, E, E, T, F, T, F] [([E, F, E, T, F, E, T, E, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6367 trivial)

theorem z_6676 : le (tf [E, T, F, E, F, T, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, E, E, T, F, T, F] [([E, E, F, T, F, T, E, E, E, E, T, F, T, F], [E, F, E, T, F, T, E, E, E, E, T, F, T, F]), ([E, T, F, E, F, E, T, E, E, E, T, F, T, F], [E, T, F, F, E, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6675 (And.intro z_6408 trivial))

theorem z_6677 : le (tf [E, T, F, E, E, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, E, T, E, F, T, F] [([E, E, F, T, E, T, F, E, E, T, E, F, T, F], [E, F, E, T, E, T, F, E, E, T, E, F, T, F]), ([E, T, F, E, E, E, F, T, E, T, E, F, T, F], [F, T, E, E, E, E, F, T, E, T, E, F, T, F]), ([E, T, F, E, E, T, F, E, E, E, T, F, T, F], [E, T, F, E, F, T, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6669 (And.intro z_6674 (And.intro z_6676 trivial)))

theorem z_6678 : le (tf [E, T, F, E, E, T, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, F, T, E, E, F, T, F] [([E, E, F, T, E, T, E, F, T, E, E, F, T, F], [E, F, E, T, E, T, E, F, T, E, E, F, T, F]), ([E, T, F, E, E, E, T, F, T, E, E, F, T, F], [F, T, E, E, E, E, T, F, T, E, E, F, T, F]), ([E, T, F, E, E, T, E, F, E, T, E, F, T, F], [E, T, F, E, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6658 (And.intro z_6666 (And.intro z_6677 trivial)))

theorem z_6679 : le (tf [E, T, E, F, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, T, F, E, E, E, F, T, F] [([E, E, T, F, E, T, T, F, E, E, E, F, T, F], [E, F, T, E, E, T, T, F, E, E, E, F, T, F]), ([E, T, E, F, E, T, E, F, T, E, E, F, T, F], [E, T, F, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6631 (And.intro z_6678 trivial))

theorem z_6680 : le (tf [E, T, F, T, E, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, E, E, T, F, T, F] [([E, T, F, E, T, F, E, E, E, E, T, F, T, F], [E, T, F, F, T, E, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6411 trivial)

theorem z_6681 : le (tf [E, T, F, T, E, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, E, T, E, F, T, F] [([E, T, F, E, T, E, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, E, T, E, F, T, F]), ([E, T, F, T, E, E, F, E, E, E, T, F, T, F], [E, T, F, T, E, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6412 (And.intro z_6680 trivial))

theorem z_6682 : le (tf [E, T, F, T, E, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, F, T, E, E, F, T, F] [([E, T, F, E, T, E, E, F, T, E, E, F, T, F], [E, T, F, E, T, E, F, E, T, E, E, F, T, F]), ([E, T, F, T, E, E, E, F, E, T, E, F, T, F], [E, T, F, T, E, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6413 (And.intro z_6681 trivial))

theorem z_6683 : le (tf [E, T, E, T, F, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, T, F, E, E, E, F, T, F] [([E, E, T, T, F, E, T, F, E, E, E, F, T, F], [E, E, T, T, F, F, T, E, E, E, E, F, T, F]), ([E, T, E, E, F, T, T, F, E, E, E, F, T, F], [E, T, E, F, E, T, T, F, E, E, E, F, T, F]), ([E, T, E, T, F, E, E, F, T, E, E, F, T, F], [E, T, F, T, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6630 (And.intro z_6679 (And.intro z_6682 trivial)))

theorem z_6684 : le (tf [E, T, E, T, T, F, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, E, F, E, E, E, F, T, F] [([E, E, T, T, T, F, E, F, E, E, E, F, T, F], [E, E, T, T, T, F, F, E, E, E, E, F, T, F]), ([E, T, E, T, E, F, T, F, E, E, E, F, T, F], [E, T, E, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6625 (And.intro z_6683 trivial))

theorem z_6685 : le (tf [T, E, E, T, T, F, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, E, E, F, E, E, F, T, F] [([E, T, E, T, T, F, E, E, F, E, E, F, T, F], [E, T, E, T, T, F, E, F, E, E, E, F, T, F]), ([T, E, E, T, E, F, T, E, F, E, E, F, T, F], [T, E, E, T, F, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6684 (And.intro z_6624 trivial))

theorem z_6686 : le (tf [T, E, E, F, T, E, T, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, E, E, F, T, F, E, F] [([E, T, E, F, T, E, T, E, E, F, T, F, E, F], [E, T, E, F, T, E, T, E, E, F, T, F, F, E]), ([T, E, E, F, E, T, T, E, E, F, T, F, E, F], [T, E, E, F, E, T, T, E, F, E, T, F, E, F]), ([T, E, E, F, T, E, E, T, E, F, T, F, E, F], [T, E, E, F, T, E, E, T, F, E, T, F, E, F]), ([T, E, E, F, T, E, T, E, E, F, E, F, T, F], [T, E, F, E, T, E, T, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3835 (And.intro z_5379 (And.intro z_5461 (And.intro z_5469 trivial))))

theorem z_6687 : le (tf [T, F, T, E, E, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, E, E, T, F, T, F] [([T, F, E, T, E, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5433 trivial)

theorem z_6688 : le (tf [T, F, T, E, E, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, E, F, T, E, F, T, F] [([T, F, E, T, E, E, E, E, F, T, E, F, T, F], [T, F, E, T, E, E, E, F, E, T, E, F, T, F]), ([T, F, T, E, E, E, E, E, F, E, T, F, T, F], [T, F, T, E, E, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5434 (And.intro z_6687 trivial))

theorem z_6689 : le (tf [T, E, T, F, E, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, F, T, T, F, E, F] [([E, T, T, F, E, E, E, E, F, T, T, F, E, F], [E, T, T, F, E, E, E, E, F, T, T, F, F, E]), ([T, E, E, F, T, E, E, E, F, T, T, F, E, F], [T, E, F, E, T, E, E, E, F, T, T, F, E, F]), ([T, E, T, F, E, E, E, E, F, T, E, F, T, F], [T, F, T, E, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2851 (And.intro z_5459 (And.intro z_6688 trivial)))

theorem z_6690 : le (tf [T, E, T, F, E, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, F, E, E, F, T, F] [([E, T, T, F, E, E, E, T, F, E, E, F, T, F], [E, T, T, F, E, E, F, T, E, E, E, F, T, F]), ([T, E, E, F, T, E, E, T, F, E, E, F, T, F], [T, E, F, E, T, E, E, T, F, E, E, F, T, F]), ([T, E, T, F, E, E, E, E, F, T, E, F, T, F], [T, F, T, E, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5441 (And.intro z_5460 (And.intro z_6688 trivial)))

theorem z_6691 : le (tf [E, E, F, T, T, E, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, F, T, E, E, T, F, E, F] [([E, E, F, T, E, T, F, T, E, E, T, F, E, F], [E, E, F, T, E, T, F, T, E, E, T, F, F, E]), ([E, E, F, T, T, E, F, E, T, E, T, F, E, F], [E, E, F, T, T, F, E, E, T, E, T, F, E, F]), ([E, E, F, T, T, E, F, T, E, E, E, F, T, F], [E, F, E, T, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3725 (And.intro z_6442 (And.intro z_5439 trivial)))

theorem z_6692 : le (tf [E, F, E, E, T, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, E, T, F, T, E, E, F] [([E, F, E, E, T, E, F, T, T, F, T, E, E, F], [F, E, E, E, T, E, F, T, T, F, T, E, E, F]), ([E, F, E, E, T, T, F, E, T, F, E, T, E, F], [E, F, E, E, T, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6425 (And.intro z_3813 trivial))

theorem z_6693 : le (tf [E, F, E, E, T, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, T, E, E, T, F, E, F] [([E, F, E, E, T, T, F, E, T, E, T, F, E, F], [E, F, E, E, T, T, F, E, T, F, T, E, E, F]), ([E, F, E, E, T, T, F, T, E, E, E, F, T, F], [F, E, E, E, T, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6692 (And.intro z_6602 trivial))

theorem z_6694 : le (tf [E, E, F, T, E, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, T, E, E, T, F, E, F] [([E, E, F, E, T, T, F, T, E, E, T, F, E, F], [E, F, E, E, T, T, F, T, E, E, T, F, E, F]), ([E, E, F, T, E, T, F, E, T, E, T, F, E, F], [E, E, F, T, E, T, F, E, T, F, T, E, E, F]), ([E, E, F, T, E, T, F, T, E, E, E, F, T, F], [E, F, E, T, E, T, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6693 (And.intro z_6427 (And.intro z_6603 trivial)))

theorem z_6695 : le (tf [E, F, E, T, E, E, F, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, T, E, T, T, F, E, F] [([E, F, E, E, T, E, F, T, E, T, T, F, E, F], [E, F, E, E, T, E, F, T, E, T, T, F, F, E]), ([E, F, E, T, E, E, F, E, T, T, T, F, E, F], [E, F, E, T, E, E, F, E, T, T, T, F, F, E]), ([E, F, E, T, E, E, F, T, E, T, E, F, T, F], [F, E, E, T, E, E, F, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3608 (And.intro z_3837 (And.intro z_6668 trivial)))

theorem z_6696 : le (tf [E, E, F, T, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, E, E, T, T, F, E, F] [([E, E, F, E, T, T, F, E, E, T, T, F, E, F], [E, E, F, E, T, T, F, E, E, T, T, F, F, E]), ([E, E, F, T, E, E, F, T, E, T, T, F, E, F], [E, F, E, T, E, E, F, T, E, T, T, F, E, F]), ([E, E, F, T, E, T, F, E, E, T, E, F, T, F], [E, F, E, T, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3609 (And.intro z_6695 (And.intro z_6669 trivial)))

theorem z_6697 : le (tf [F, E, E, T, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, F, E, E, T, F, T, F] [([F, E, E, T, E, T, E, F, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6656 trivial)

theorem z_6698 : le (tf [E, F, E, T, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, F, E, T, E, F, T, F] [([E, F, E, T, E, T, E, F, E, T, E, F, T, F], [F, E, E, T, E, T, E, F, E, T, E, F, T, F]), ([E, F, E, T, T, E, E, F, E, E, T, F, T, F], [F, E, E, T, T, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6657 (And.intro z_6697 trivial))

theorem z_6699 : le (tf [E, E, F, T, T, E, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, E, F, E, T, T, F, E, F] [([E, E, F, T, E, T, E, F, E, T, T, F, E, F], [E, E, F, T, E, T, F, E, E, T, T, F, E, F]), ([E, E, F, T, T, E, E, F, E, T, E, F, T, F], [E, F, E, T, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6696 (And.intro z_6698 trivial))

theorem z_6700 : le (tf [E, F, E, T, T, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, T, F, E, E, F, T, F] [([E, F, E, T, E, T, E, T, F, E, E, F, T, F], [E, F, E, T, E, T, F, T, E, E, E, F, T, F]), ([E, F, E, T, T, E, E, E, F, T, E, F, T, F], [E, F, E, T, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6603 (And.intro z_6698 trivial))

theorem z_6701 : le (tf [E, E, F, T, T, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, E, T, F, E, T, F, E, F] [([E, E, F, T, E, T, E, T, F, E, T, F, E, F], [E, E, F, T, E, T, F, T, E, E, T, F, E, F]), ([E, E, F, T, T, E, E, E, F, T, T, F, E, F], [E, E, F, T, T, E, E, F, E, T, T, F, E, F]), ([E, E, F, T, T, E, E, T, F, E, E, F, T, F], [E, F, E, T, T, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6694 (And.intro z_6699 (And.intro z_6700 trivial)))

theorem z_6702 : le (tf [E, T, F, E, E, T, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, F, E, T, T, F, E, F] [([E, E, F, T, E, T, E, F, E, T, T, F, E, F], [E, E, F, T, E, T, F, E, E, T, T, F, E, F]), ([E, T, F, E, E, E, T, F, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, E, F]), ([E, T, F, E, E, T, E, F, E, T, E, F, T, F], [E, T, F, E, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6696 (And.intro z_6448 (And.intro z_6677 trivial)))

theorem z_6703 : le (tf [E, F, E, T, T, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, E, E, E, T, F, T, F] [([E, F, E, T, E, T, F, E, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6656 trivial)

theorem z_6704 : le (tf [E, T, F, E, T, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, E, E, T, F, T, F] [([E, E, F, T, T, E, F, E, E, E, T, F, T, F], [E, F, E, T, T, E, F, E, E, E, T, F, T, F]), ([E, T, F, E, E, T, F, E, E, E, T, F, T, F], [E, T, F, E, F, T, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6703 (And.intro z_6676 trivial))

theorem z_6705 : le (tf [E, T, F, E, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, F, E, T, E, F, T, F] [([E, E, F, T, T, E, E, F, E, T, E, F, T, F], [E, F, E, T, T, E, E, F, E, T, E, F, T, F]), ([E, T, F, E, E, T, E, F, E, T, E, F, T, F], [E, T, F, E, E, T, F, E, E, T, E, F, T, F]), ([E, T, F, E, T, E, E, F, E, E, T, F, T, F], [E, T, F, E, T, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6698 (And.intro z_6677 (And.intro z_6704 trivial)))

theorem z_6706 : le (tf [E, T, F, E, T, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, F, T, T, F, E, F] [([E, E, F, T, T, E, E, E, F, T, T, F, E, F], [E, E, F, T, T, E, E, F, E, T, T, F, E, F]), ([E, T, F, E, E, T, E, E, F, T, T, F, E, F], [E, T, F, E, E, T, E, F, E, T, T, F, E, F]), ([E, T, F, E, T, E, E, E, F, T, E, F, T, F], [E, T, F, E, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6699 (And.intro z_6702 (And.intro z_6705 trivial)))

theorem z_6707 : le (tf [E, T, F, E, T, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, T, F, E, E, F, T, F] [([E, E, F, T, T, E, E, T, F, E, E, F, T, F], [E, F, E, T, T, E, E, T, F, E, E, F, T, F]), ([E, T, F, E, E, T, E, T, F, E, E, F, T, F], [E, T, F, E, E, T, F, T, E, E, E, F, T, F]), ([E, T, F, E, T, E, E, E, F, T, E, F, T, F], [E, T, F, E, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6700 (And.intro z_6604 (And.intro z_6705 trivial)))

theorem z_6708 : le (tf [E, T, T, F, E, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, E, E, E, T, F, T, F] [([E, T, E, F, T, E, F, E, E, E, T, F, T, F], [E, T, F, E, T, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6704 trivial)

theorem z_6709 : le (tf [E, T, T, F, E, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, F, E, T, E, F, T, F] [([E, T, E, F, T, E, E, F, E, T, E, F, T, F], [E, T, F, E, T, E, E, F, E, T, E, F, T, F]), ([E, T, T, F, E, E, E, F, E, E, T, F, T, F], [E, T, T, F, E, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6705 (And.intro z_6708 trivial))

theorem z_6710 : le (tf [E, T, T, F, E, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, F, T, T, F, E, F] [([E, T, E, F, T, E, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, E, E, F, T, T, F, E, F]), ([E, T, T, F, E, E, E, E, F, T, E, F, T, F], [E, T, T, F, E, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6706 (And.intro z_6709 trivial))

theorem z_6711 : le (tf [E, T, T, F, E, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, T, F, E, E, F, T, F] [([E, T, E, F, T, E, E, T, F, E, E, F, T, F], [E, T, F, E, T, E, E, T, F, E, E, F, T, F]), ([E, T, T, F, E, E, E, E, F, T, E, F, T, F], [E, T, T, F, E, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6707 (And.intro z_6709 trivial))

theorem z_6712 : le (tf [T, E, E, F, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, E, E, E, F, T, F] [([E, T, E, F, T, E, F, T, E, E, E, F, T, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F]), ([T, E, E, F, E, T, F, T, E, E, E, F, T, F], [T, E, F, E, E, T, F, T, E, E, E, F, T, F]), ([T, E, E, F, T, E, F, E, T, E, E, F, T, F], [T, E, F, E, T, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5440 (And.intro z_5321 (And.intro z_5283 trivial)))

theorem z_6713 : le (tf [F, E, E, T, E, E, F, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, T, T, T, F, E, F] [([F, E, E, E, T, E, F, E, T, T, T, F, E, F], [F, E, E, E, T, E, F, E, T, T, T, F, F, E]), ([F, E, E, T, E, E, F, E, T, T, E, F, T, F], [F, E, E, T, E, F, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3607 (And.intro z_6667 trivial))

theorem z_6714 : le (tf [F, E, T, E, F, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, F, T, T, T, F] [([F, E, E, T, F, E, E, E, E, F, T, T, T, F], [F, E, F, T, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6344 trivial)

theorem z_6715 : le (tf [F, E, T, E, E, F, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, T, F, E, T, T, F] [([F, E, E, T, E, F, E, E, T, F, E, T, T, F], [F, E, E, T, F, E, E, E, T, F, E, T, T, F]), ([F, E, T, E, E, F, E, E, E, F, T, T, T, F], [F, E, T, E, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6345 (And.intro z_6714 trivial))

theorem z_6716 : le (tf [F, E, T, E, E, E, F, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, T, F, T, E, T, F] [([F, E, E, T, E, E, F, E, T, F, T, E, T, F], [F, E, E, T, E, F, E, E, T, F, T, E, T, F]), ([F, E, T, E, E, E, F, E, T, F, E, T, T, F], [F, E, T, E, E, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6654 (And.intro z_6715 trivial))

theorem z_6717 : le (tf [F, E, T, E, E, E, F, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, T, T, E, F, T, F] [([F, E, E, T, E, E, F, E, T, T, E, F, T, F], [F, E, E, T, E, F, E, E, T, T, E, F, T, F]), ([F, E, T, E, E, E, F, E, T, E, T, F, T, F], [F, E, T, E, E, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6667 (And.intro z_6716 trivial))

theorem z_6718 : le (tf [F, E, T, E, E, E, E, F, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, T, T, T, F, E, F] [([F, E, E, T, E, E, E, F, T, T, T, F, E, F], [F, E, E, T, E, E, F, E, T, T, T, F, E, F]), ([F, E, T, E, E, E, E, F, T, T, E, F, T, F], [F, E, T, E, E, E, F, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6713 (And.intro z_6717 trivial))

theorem z_6719 : le (tf [T, F, E, E, F, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, F, T, T, T, F] [([E, F, T, E, F, E, E, E, E, F, T, T, T, F], [F, E, T, E, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6714 trivial)

theorem z_6720 : le (tf [T, F, E, E, E, F, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, F, E, T, T, F] [([E, F, T, E, E, F, E, E, T, F, E, T, T, F], [F, E, T, E, E, F, E, E, T, F, E, T, T, F]), ([T, F, E, E, E, F, E, E, E, F, T, T, T, F], [T, F, E, E, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6715 (And.intro z_6719 trivial))

theorem z_6721 : le (tf [T, F, E, E, E, E, F, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, F, T, E, T, F] [([E, F, T, E, E, E, F, E, T, F, T, E, T, F], [F, E, T, E, E, E, F, E, T, F, T, E, T, F]), ([T, F, E, E, E, E, F, E, T, F, E, T, T, F], [T, F, E, E, E, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6716 (And.intro z_6720 trivial))

theorem z_6722 : le (tf [T, F, E, E, E, E, F, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, T, E, F, T, F] [([E, F, T, E, E, E, F, E, T, T, E, F, T, F], [F, E, T, E, E, E, F, E, T, T, E, F, T, F]), ([T, F, E, E, E, E, F, E, T, E, T, F, T, F], [T, F, E, E, E, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6717 (And.intro z_6721 trivial))

theorem z_6723 : le (tf [T, F, E, E, E, E, E, F, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, T, T, T, F, E, F] [([E, F, T, E, E, E, E, F, T, T, T, F, E, F], [F, E, T, E, E, E, E, F, T, T, T, F, E, F]), ([T, F, E, E, E, E, E, F, T, T, E, F, T, F], [T, F, E, E, E, E, F, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6718 (And.intro z_6722 trivial))

theorem z_6724 : le (tf [T, E, F, E, E, E, T, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, F, E, T, T, F, E, F] [([E, T, F, E, E, E, T, F, E, T, T, F, E, F], [E, T, F, E, E, F, T, E, E, T, T, F, E, F]), ([T, E, F, E, E, E, E, F, T, T, T, F, E, F], [T, F, E, E, E, E, E, F, T, T, T, F, E, F]), ([T, E, F, E, E, E, T, F, E, T, E, F, T, F], [T, E, F, E, E, F, T, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6448 (And.intro z_6723 (And.intro z_6489 trivial)))

theorem z_6725 : le (tf [F, E, T, E, E, E, T, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, F, E, T, E, F, T, F] [([F, E, E, T, E, E, T, F, E, T, E, F, T, F], [F, E, E, T, E, F, T, E, E, T, E, F, T, F]), ([F, E, T, E, E, E, E, F, T, T, E, F, T, F], [F, E, T, E, E, E, F, E, T, T, E, F, T, F]), ([F, E, T, E, E, E, T, F, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6400 (And.intro z_6717 (And.intro z_6487 trivial)))

theorem z_6726 : le (tf [F, E, T, E, E, T, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, E, E, T, F, T, F] [([F, E, E, T, E, T, E, F, E, E, T, F, T, F], [F, E, E, T, E, T, F, E, E, E, T, F, T, F]), ([F, E, T, E, E, E, T, F, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6656 (And.intro z_6487 trivial))

theorem z_6727 : le (tf [F, E, T, E, E, T, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, E, F, T, E, F, T, F] [([F, E, E, T, E, T, E, E, F, T, E, F, T, F], [F, E, E, T, E, T, E, F, E, T, E, F, T, F]), ([F, E, T, E, E, E, T, E, F, T, E, F, T, F], [F, E, T, E, E, E, T, F, E, T, E, F, T, F]), ([F, E, T, E, E, T, E, E, F, E, T, F, T, F], [F, E, T, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6657 (And.intro z_6725 (And.intro z_6726 trivial)))

theorem z_6728 : le (tf [T, F, E, E, E, E, T, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, E, T, E, F, T, F] [([E, F, T, E, E, E, T, F, E, T, E, F, T, F], [F, E, T, E, E, E, T, F, E, T, E, F, T, F]), ([T, F, E, E, E, E, E, F, T, T, E, F, T, F], [T, F, E, E, E, E, F, E, T, T, E, F, T, F]), ([T, F, E, E, E, E, T, F, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6725 (And.intro z_6722 (And.intro z_6488 trivial)))

theorem z_6729 : le (tf [T, F, E, E, E, T, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, E, E, T, F, T, F] [([E, F, T, E, E, T, E, F, E, E, T, F, T, F], [F, E, T, E, E, T, E, F, E, E, T, F, T, F]), ([T, F, E, E, E, E, T, F, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6726 (And.intro z_6488 trivial))

theorem z_6730 : le (tf [T, F, E, E, E, T, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, F, T, E, F, T, F] [([E, F, T, E, E, T, E, E, F, T, E, F, T, F], [F, E, T, E, E, T, E, E, F, T, E, F, T, F]), ([T, F, E, E, E, E, T, E, F, T, E, F, T, F], [T, F, E, E, E, E, T, F, E, T, E, F, T, F]), ([T, F, E, E, E, T, E, E, F, E, T, F, T, F], [T, F, E, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6727 (And.intro z_6728 (And.intro z_6729 trivial)))

theorem z_6731 : le (tf [T, E, F, E, E, T, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, F, T, T, F, E, F] [([E, T, F, E, E, T, E, E, F, T, T, F, E, F], [E, T, F, E, E, T, E, F, E, T, T, F, E, F]), ([T, E, F, E, E, E, T, E, F, T, T, F, E, F], [T, E, F, E, E, E, T, F, E, T, T, F, E, F]), ([T, E, F, E, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, E, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6702 (And.intro z_6724 (And.intro z_6730 trivial)))

theorem z_6732 : le (tf [F, E, T, E, T, E, E, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, E, F, E, T, F, T, F] [([F, E, E, T, T, E, E, E, F, E, T, F, T, F], [F, E, E, T, T, E, E, F, E, E, T, F, T, F]), ([F, E, T, E, E, T, E, E, F, E, T, F, T, F], [F, E, T, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6697 (And.intro z_6726 trivial))

theorem z_6733 : le (tf [T, F, E, E, T, E, E, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, F, E, T, F, T, F] [([E, F, T, E, T, E, E, E, F, E, T, F, T, F], [F, E, T, E, T, E, E, E, F, E, T, F, T, F]), ([T, F, E, E, E, T, E, E, F, E, T, F, T, F], [T, F, E, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6732 (And.intro z_6729 trivial))

theorem z_6734 : le (tf [T, E, F, E, T, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, F, T, E, F, T, F] [([E, T, F, E, T, E, E, E, F, T, E, F, T, F], [E, T, F, E, T, E, E, F, E, T, E, F, T, F]), ([T, E, F, E, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, E, T, E, E, F, T, E, F, T, F]), ([T, E, F, E, T, E, E, E, F, E, T, F, T, F], [T, F, E, E, T, E, E, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6705 (And.intro z_6730 (And.intro z_6733 trivial)))

theorem z_6735 : le (tf [T, E, E, F, T, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, F, T, T, F, E, F] [([E, T, E, F, T, E, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, E, E, F, T, T, F, E, F]), ([T, E, E, F, E, T, E, E, F, T, T, F, E, F], [T, E, F, E, E, T, E, E, F, T, T, F, E, F]), ([T, E, E, F, T, E, E, E, F, T, E, F, T, F], [T, E, F, E, T, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6706 (And.intro z_6731 (And.intro z_6734 trivial)))

theorem z_6736 : le (tf [T, E, E, F, T, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, T, F, E, E, F, T, F] [([E, T, E, F, T, E, E, T, F, E, E, F, T, F], [E, T, F, E, T, E, E, T, F, E, E, F, T, F]), ([T, E, E, F, E, T, E, T, F, E, E, F, T, F], [T, E, E, F, E, T, F, T, E, E, E, F, T, F]), ([T, E, E, F, T, E, E, E, F, T, E, F, T, F], [T, E, F, E, T, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6707 (And.intro z_6605 (And.intro z_6734 trivial)))

theorem z_6737 : le (tf [T, E, T, F, E, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, T, E, E, F, T, F] [([E, T, T, F, E, E, F, E, T, E, E, F, T, F], [E, T, T, F, E, F, E, E, T, E, E, F, T, F]), ([T, E, E, F, T, E, F, E, T, E, E, F, T, F], [T, E, F, E, T, E, F, E, T, E, E, F, T, F]), ([T, E, T, F, E, E, F, E, E, T, E, F, T, F], [T, E, T, F, E, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5258 (And.intro z_5283 (And.intro z_5286 trivial)))

theorem z_6738 : le (tf [T, E, T, F, E, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, E, E, T, F, T, F] [([E, T, T, F, E, F, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, E, E, T, F, T, F]), ([T, E, E, F, T, F, E, E, E, E, T, F, T, F], [T, E, F, E, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6534 (And.intro z_6491 trivial))

theorem z_6739 : le (tf [T, E, T, F, E, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, E, T, E, F, T, F] [([E, T, T, F, E, E, F, E, E, T, E, F, T, F], [E, T, T, F, E, F, E, E, E, T, E, F, T, F]), ([T, E, E, F, T, E, F, E, E, T, E, F, T, F], [T, E, E, F, T, F, E, E, E, T, E, F, T, F]), ([T, E, T, F, E, E, F, E, E, E, T, F, T, F], [T, E, T, F, E, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6535 (And.intro z_6492 (And.intro z_6738 trivial)))

theorem z_6740 : le (tf [T, E, T, F, E, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, F, T, E, E, F, T, F] [([E, T, T, F, E, E, E, F, T, E, E, F, T, F], [E, T, T, F, E, E, F, E, T, E, E, F, T, F]), ([T, E, E, F, T, E, E, F, T, E, E, F, T, F], [T, E, E, F, T, E, F, E, T, E, E, F, T, F]), ([T, E, T, F, E, E, E, F, E, T, E, F, T, F], [T, E, T, F, E, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6536 (And.intro z_6501 (And.intro z_6739 trivial)))

theorem z_6741 : le (tf [T, E, T, F, E, E, E, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, E, F, E, F, T, F] [([E, T, T, F, E, E, E, T, E, F, E, F, T, F], [E, T, T, F, E, E, E, T, F, E, E, F, T, F]), ([T, E, E, F, T, E, E, T, E, F, E, F, T, F], [T, E, E, F, T, E, E, T, F, E, E, F, T, F]), ([T, E, T, F, E, E, E, E, T, F, E, F, T, F], [T, E, T, F, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6711 (And.intro z_6736 (And.intro z_6740 trivial)))

theorem z_6742 : le (tf [E, F, E, T, T, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, E, E, F, E, F, T, F] [([E, F, E, T, E, T, T, E, E, F, E, F, T, F], [E, F, E, T, E, T, T, E, F, E, E, F, T, F]), ([E, F, E, T, T, E, E, T, E, F, E, F, T, F], [E, F, E, T, T, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6607 (And.intro z_6700 trivial))

theorem z_6743 : le (tf [E, T, F, E, T, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, E, F, E, F, T, F] [([E, E, F, T, T, E, T, E, E, F, E, F, T, F], [E, F, E, T, T, E, T, E, E, F, E, F, T, F]), ([E, T, F, E, E, T, T, E, E, F, E, F, T, F], [E, T, F, E, E, T, T, E, F, E, E, F, T, F]), ([E, T, F, E, T, E, E, T, E, F, E, F, T, F], [E, T, F, E, T, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6742 (And.intro z_6608 (And.intro z_6707 trivial)))

theorem z_6744 : le (tf [E, T, T, F, E, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, E, E, F, E, F, T, F] [([E, T, E, F, T, E, T, E, E, F, E, F, T, F], [E, T, F, E, T, E, T, E, E, F, E, F, T, F]), ([E, T, T, F, E, E, E, T, E, F, E, F, T, F], [E, T, T, F, E, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6743 (And.intro z_6711 trivial))

theorem z_6745 : le (tf [T, E, T, E, F, E, T, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, T, E, E, F, E, F, T, F] [([E, T, T, E, F, E, T, E, E, F, E, F, T, F], [E, T, T, F, E, E, T, E, E, F, E, F, T, F]), ([T, E, E, T, F, E, T, E, E, F, E, F, T, F], [T, E, E, T, F, E, T, E, F, E, E, F, T, F]), ([T, E, T, E, F, E, E, T, E, F, E, F, T, F], [T, E, T, F, E, E, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6744 (And.intro z_6624 (And.intro z_6741 trivial)))

theorem z_6746 : le (tf [E, T, T, F, T, E, E, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, E, E, E, F, E, F, T, F] [([E, T, T, F, E, T, E, E, E, F, E, F, T, F], [E, T, T, F, E, T, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6539 trivial)

theorem z_6747 : le (tf [T, E, T, E, T, F, E, E, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, E, T, F, E, E, E, F, E, F, T, F] [([E, T, T, E, T, F, E, E, E, F, E, F, T, F], [E, T, T, F, T, E, E, E, E, F, E, F, T, F]), ([T, E, E, T, T, F, E, E, E, F, E, F, T, F], [T, E, E, T, T, F, E, E, F, E, E, F, T, F]), ([T, E, T, E, E, F, T, E, E, F, E, F, T, F], [T, E, T, E, F, E, T, E, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6746 (And.intro z_6685 (And.intro z_6745 trivial)))

theorem z_6748 : le (tf [E, F, E, T, T, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, F, E, T, F] [([E, F, E, T, T, E, F, T, E, E, F, E, T, F], [E, F, E, T, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5296 trivial)

theorem z_6749 : le (tf [E, T, F, E, T, T, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, F, E, T, F] [([E, E, F, T, T, T, F, E, E, E, F, E, T, F], [E, F, E, T, T, T, F, E, E, E, F, E, T, F]), ([E, T, F, E, T, E, F, T, E, E, F, E, T, F], [E, T, F, E, T, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6748 (And.intro z_5305 trivial))

theorem z_6750 : le (tf [E, T, F, E, T, T, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, T, F, E, F] [([E, E, F, T, T, T, F, E, E, E, T, F, E, F], [E, E, F, T, T, T, F, E, E, E, T, F, F, E]), ([E, T, F, E, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F]), ([E, T, F, E, T, T, F, E, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3335 (And.intro z_6144 (And.intro z_6749 trivial)))

theorem z_6751 : le (tf [T, E, F, E, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, E, E, E, F, T, F] [([E, T, F, E, T, T, F, E, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, E, T, F]), ([T, E, F, E, T, E, F, T, E, E, E, F, T, F], [T, F, E, E, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6749 (And.intro z_5389 trivial))

theorem z_6752 : le (tf [T, E, E, F, T, T, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, E, T, F, E, F] [([E, T, E, F, T, T, F, E, E, E, T, F, E, F], [E, T, F, E, T, T, F, E, E, E, T, F, E, F]), ([T, E, E, F, T, E, F, T, E, E, T, F, E, F], [T, E, E, F, T, F, E, T, E, E, T, F, E, F]), ([T, E, E, F, T, T, F, E, E, E, E, F, T, F], [T, E, F, E, T, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6750 (And.intro z_6149 (And.intro z_6751 trivial)))

theorem z_6753 : le (tf [T, E, E, F, T, T, E, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, F, E, T, E, F, E, F] [([E, T, E, F, T, T, E, F, E, T, E, F, E, F], [E, T, E, F, T, T, E, F, E, T, E, F, F, E]), ([T, E, E, F, T, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, F, T, E, E, T, E, F, E, F]), ([T, E, E, F, T, T, E, F, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3895 (And.intro z_6153 (And.intro z_6752 trivial)))

theorem z_6754 : le (tf [T, F, T, E, E, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, E, F, E, E, E, F, T, F] [([T, F, E, T, E, T, E, F, E, E, E, F, T, F], [T, F, E, T, E, T, E, F, E, E, F, E, T, F]), ([T, F, T, E, E, E, T, F, E, E, E, F, T, F], [T, F, T, E, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4920 (And.intro z_6141 trivial))

theorem z_6755 : le (tf [T, E, T, F, E, T, E, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, F, E, E, T, F, E, F] [([E, T, T, F, E, T, E, F, E, E, T, F, E, F], [E, T, T, F, E, T, E, F, E, E, T, F, F, E]), ([T, E, E, F, T, T, E, F, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F]), ([T, E, T, F, E, E, T, F, E, E, T, F, E, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F]), ([T, E, T, F, E, T, E, F, E, E, E, F, T, F], [T, F, T, E, E, T, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3849 (And.intro z_6752 (And.intro z_6142 (And.intro z_6754 trivial))))

theorem z_6756 : le (tf [T, E, T, F, E, T, E, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, T, E, F, E, F] [([E, T, T, F, E, T, E, E, F, T, E, F, E, F], [E, T, T, F, E, T, E, E, F, T, E, F, F, E]), ([T, E, E, F, T, T, E, E, F, T, E, F, E, F], [T, E, E, F, T, T, E, F, E, T, E, F, E, F]), ([T, E, T, F, E, E, T, E, F, T, E, F, E, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F]), ([T, E, T, F, E, T, E, E, F, E, T, F, E, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3850 (And.intro z_6753 (And.intro z_6143 (And.intro z_6755 trivial))))

theorem z_6757 : le (tf [T, E, T, F, T, E, E, E, E, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, E, E, T, F, F, E, F] [([E, T, T, F, T, E, E, E, E, T, F, F, E, F], [E, T, T, F, T, E, E, E, E, T, F, F, F, E]), ([T, E, T, F, E, T, E, E, E, T, F, F, E, F], [T, E, T, F, E, T, E, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3851 (And.intro z_6756 trivial))

theorem z_6758 : le (tf [T, E, T, T, E, F, E, E, E, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, E, F, E, E, E, T, F, F, E, F] [([E, T, T, T, E, F, E, E, E, T, F, F, E, F], [E, T, T, T, E, F, E, E, E, T, F, F, F, E]), ([T, E, T, E, T, F, E, E, E, T, F, F, E, F], [T, E, T, F, T, E, E, E, E, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3852 (And.intro z_6757 trivial))

theorem z_6759 : le (tf [E, T, F, T, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, E, E, E, F, T, F] [([E, T, F, E, T, T, F, E, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, E, T, F]), ([E, T, F, T, E, E, F, T, E, E, E, F, T, F], [E, T, F, T, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6749 (And.intro z_5383 trivial))

theorem z_6760 : le (tf [E, T, F, T, E, T, E, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, E, F, E, E, T, F, E, F] [([E, T, F, E, T, T, E, F, E, E, T, F, E, F], [E, T, F, E, T, T, F, E, E, E, T, F, E, F]), ([E, T, F, T, E, E, T, F, E, E, T, F, E, F], [E, T, F, T, E, E, T, F, E, F, T, E, E, F]), ([E, T, F, T, E, T, E, F, E, E, E, F, T, F], [E, T, F, T, E, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6750 (And.intro z_5011 (And.intro z_6759 trivial)))

theorem z_6761 : le (tf [E, T, F, T, E, T, E, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, E, E, F, T, E, F, E, F] [([E, T, F, E, T, T, E, E, F, T, E, F, E, F], [E, T, F, E, T, T, E, E, F, T, E, F, F, E]), ([E, T, F, T, E, E, T, E, F, T, E, F, E, F], [E, T, F, T, E, E, T, E, F, T, E, F, F, E]), ([E, T, F, T, E, T, E, E, F, E, T, F, E, F], [E, T, F, T, E, T, E, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3848 (And.intro z_3855 (And.intro z_6760 trivial)))

theorem z_6762 : le (tf [E, T, F, T, E, E, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, T, F, T, E, E, F] [([E, T, F, E, T, E, F, E, T, F, T, E, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, E, F]), ([E, T, F, T, E, E, F, E, T, F, E, T, E, F], [E, T, F, T, E, E, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6120 (And.intro z_2520 trivial))

theorem z_6763 : le (tf [E, T, F, T, E, E, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, T, T, E, F, E, F] [([E, T, F, E, T, E, F, E, T, T, E, F, E, F], [E, T, F, E, T, F, E, E, T, T, E, F, E, F]), ([E, T, F, T, E, E, F, E, T, E, T, F, E, F], [E, T, F, T, E, E, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6121 (And.intro z_6762 trivial))

theorem z_6764 : le (tf [E, T, F, T, E, E, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, E, T, E, F, E, F] [([E, T, F, E, T, E, T, F, E, T, E, F, E, F], [E, T, F, E, T, E, T, F, E, T, E, F, F, E]), ([E, T, F, T, E, E, E, F, T, T, E, F, E, F], [E, T, F, T, E, E, F, E, T, T, E, F, E, F]), ([E, T, F, T, E, E, T, F, E, E, T, F, E, F], [E, T, F, T, E, E, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3846 (And.intro z_6763 (And.intro z_5011 trivial)))

theorem z_6765 : le (tf [F, E, E, E, F, E, T, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, T, T, E, F, E, F] [([F, E, E, E, F, E, T, T, T, E, T, F, E, F], [F, E, E, E, F, E, T, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6436 trivial)

theorem z_6766 : le (tf [F, E, E, E, T, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, T, T, E, F, E, F] [([F, E, E, E, E, F, T, T, T, T, E, F, E, F], [F, E, E, E, F, E, T, T, T, T, E, F, E, F]), ([F, E, E, E, T, F, E, T, T, E, T, F, E, F], [F, E, E, E, T, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6765 (And.intro z_6437 trivial))

theorem z_6767 : le (tf [F, E, E, E, T, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, F, T, E, E, F] [([F, E, E, E, T, E, F, T, T, F, T, E, E, F], [F, E, E, E, T, F, E, T, T, F, T, E, E, F]), ([F, E, E, E, T, T, F, E, T, F, E, T, E, F], [F, E, E, E, T, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6437 (And.intro z_595 trivial))

theorem z_6768 : le (tf [F, E, E, E, T, T, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, T, E, F, E, F] [([F, E, E, E, T, E, F, T, T, T, E, F, E, F], [F, E, E, E, T, F, E, T, T, T, E, F, E, F]), ([F, E, E, E, T, T, F, E, T, E, T, F, E, F], [F, E, E, E, T, T, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6766 (And.intro z_6767 trivial))

theorem z_6769 : le (tf [F, E, E, T, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, F, T, E, E, F] [([F, E, E, E, T, E, F, T, T, F, T, E, E, F], [F, E, E, E, T, F, E, T, T, F, T, E, E, F]), ([F, E, E, T, E, E, F, T, T, F, E, T, E, F], [F, E, E, T, E, E, F, T, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6437 (And.intro z_1173 trivial))

theorem z_6770 : le (tf [F, E, E, T, E, E, F, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, T, E, F, E, F] [([F, E, E, E, T, E, F, T, T, T, E, F, E, F], [F, E, E, E, T, F, E, T, T, T, E, F, E, F]), ([F, E, E, T, E, E, F, T, T, E, T, F, E, F], [F, E, E, T, E, E, F, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6766 (And.intro z_6769 trivial))

theorem z_6771 : le (tf [E, F, E, T, E, T, F, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, F, T, E, E, F] [([E, F, E, E, T, T, F, E, T, F, T, E, E, F], [F, E, E, E, T, T, F, E, T, F, T, E, E, F]), ([E, F, E, T, E, E, F, T, T, F, T, E, E, F], [F, E, E, T, E, E, F, T, T, F, T, E, E, F]), ([E, F, E, T, E, T, F, E, T, F, E, T, E, F], [E, F, E, T, E, T, F, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6767 (And.intro z_6769 (And.intro z_1253 trivial)))

theorem z_6772 : le (tf [E, F, E, T, E, T, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, T, E, F, E, F] [([E, F, E, E, T, T, F, E, T, T, E, F, E, F], [F, E, E, E, T, T, F, E, T, T, E, F, E, F]), ([E, F, E, T, E, E, F, T, T, T, E, F, E, F], [F, E, E, T, E, E, F, T, T, T, E, F, E, F]), ([E, F, E, T, E, T, F, E, T, E, T, F, E, F], [E, F, E, T, E, T, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6768 (And.intro z_6770 (And.intro z_6771 trivial)))

theorem z_6773 : le (tf [F, T, E, E, E, E, F, T, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, F, T, E, E, F] [([F, E, T, E, E, E, F, T, T, F, T, E, E, F], [F, E, T, E, E, F, E, T, T, F, T, E, E, F]), ([F, T, E, E, E, E, F, T, T, F, E, T, E, F], [F, T, E, E, E, F, E, T, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6122 (And.intro z_6164 trivial))

theorem z_6774 : le (tf [F, T, E, E, E, E, F, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, T, E, F, E, F] [([F, E, T, E, E, E, F, T, T, T, E, F, E, F], [F, E, T, E, E, F, E, T, T, T, E, F, E, F]), ([F, T, E, E, E, E, F, T, T, E, T, F, E, F], [F, T, E, E, E, E, F, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6123 (And.intro z_6773 trivial))

theorem z_6775 : le (tf [E, T, F, E, E, T, F, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, T, E, F, E, F] [([E, E, F, T, E, T, F, E, T, T, E, F, E, F], [E, F, E, T, E, T, F, E, T, T, E, F, E, F]), ([E, T, F, E, E, E, F, T, T, T, E, F, E, F], [F, T, E, E, E, E, F, T, T, T, E, F, E, F]), ([E, T, F, E, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6772 (And.intro z_6774 (And.intro z_5218 trivial)))

theorem z_6776 : le (tf [E, T, F, E, E, T, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, T, E, F, E, F] [([E, E, F, T, E, T, T, F, E, T, E, F, E, F], [E, E, F, T, E, T, T, F, E, T, E, F, F, E]), ([E, T, F, E, E, T, E, F, T, T, E, F, E, F], [E, T, F, E, E, T, F, E, T, T, E, F, E, F]), ([E, T, F, E, E, T, T, F, E, E, T, F, E, F], [E, T, F, E, E, T, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3858 (And.intro z_6775 (And.intro z_5008 trivial)))

theorem z_6777 : le (tf [T, E, E, F, E, T, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, T, E, F, E, F] [([E, T, E, F, E, T, T, F, E, T, E, F, E, F], [E, T, F, E, E, T, T, F, E, T, E, F, E, F]), ([T, E, E, F, E, T, E, F, T, T, E, F, E, F], [T, E, E, F, E, T, E, F, T, T, F, E, E, F]), ([T, E, E, F, E, T, T, F, E, E, T, F, E, F], [T, E, F, E, E, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6776 (And.intro z_4183 (And.intro z_6594 trivial)))

theorem z_6778 : le (tf [T, E, E, T, F, E, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, T, E, F, E, F] [([E, T, E, T, F, E, T, F, E, T, E, F, E, F], [E, T, F, T, E, E, T, F, E, T, E, F, E, F]), ([T, E, E, E, F, T, T, F, E, T, E, F, E, F], [T, E, E, F, E, T, T, F, E, T, E, F, E, F]), ([T, E, E, T, F, E, E, F, T, T, E, F, E, F], [T, E, E, T, F, E, E, F, T, T, F, E, E, F]), ([T, E, E, T, F, E, T, F, E, E, T, F, E, F], [T, E, E, T, F, E, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6764 (And.intro z_6777 (And.intro z_4193 (And.intro z_5020 trivial))))

theorem z_6779 : le (tf [T, E, F, T, E, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, E, F, E, E, E, F, T, F] [([E, T, F, T, E, T, E, F, E, E, E, F, T, F], [E, T, F, T, E, T, F, E, E, E, E, F, T, F]), ([T, E, F, E, T, T, E, F, E, E, E, F, T, F], [T, F, E, E, T, T, E, F, E, E, E, F, T, F]), ([T, E, F, T, E, E, T, F, E, E, E, F, T, F], [T, F, E, T, E, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6759 (And.intro z_5480 (And.intro z_5481 trivial)))

theorem z_6780 : le (tf [T, E, E, T, F, T, E, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, E, F, E, E, T, F, E, F] [([E, T, E, T, F, T, E, F, E, E, T, F, E, F], [E, T, F, T, E, T, E, F, E, E, T, F, E, F]), ([T, E, E, T, F, E, T, F, E, E, T, F, E, F], [T, E, E, T, F, E, T, F, E, F, T, E, E, F]), ([T, E, E, T, F, T, E, F, E, E, E, F, T, F], [T, E, F, T, E, T, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6760 (And.intro z_5020 (And.intro z_6779 trivial)))

theorem z_6781 : le (tf [T, E, E, T, F, T, E, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, E, E, F, T, E, F, E, F] [([E, T, E, T, F, T, E, E, F, T, E, F, E, F], [E, T, F, T, E, T, E, E, F, T, E, F, E, F]), ([T, E, E, T, F, E, T, E, F, T, E, F, E, F], [T, E, E, T, F, E, T, F, E, T, E, F, E, F]), ([T, E, E, T, F, T, E, E, F, E, T, F, E, F], [T, E, E, T, F, T, E, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6761 (And.intro z_6778 (And.intro z_6780 trivial)))

theorem z_6782 : le (tf [E, T, F, E, T, E, T, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, F, T, E, F, E, F] [([E, E, F, T, T, E, T, E, F, T, E, F, E, F], [E, E, F, T, T, E, T, E, F, T, E, F, F, E]), ([E, T, F, E, E, T, T, E, F, T, E, F, E, F], [E, T, F, E, E, T, T, F, E, T, E, F, E, F]), ([E, T, F, E, T, E, E, T, F, T, E, F, E, F], [E, T, F, E, T, E, E, T, F, T, E, F, F, E]), ([E, T, F, E, T, E, T, E, F, E, T, F, E, F], [E, T, F, E, T, E, T, E, F, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3864 (And.intro z_6776 (And.intro z_3867 (And.intro z_6302 trivial))))

theorem z_6783 : le (tf [E, T, F, E, T, E, F, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, T, E, F, E, F] [([E, E, F, T, T, E, F, T, E, T, E, F, E, F], [E, E, F, T, T, E, F, T, E, T, E, F, F, E]), ([E, T, F, E, E, T, F, T, E, T, E, F, E, F], [E, T, F, E, E, T, F, T, E, T, E, F, F, E]), ([E, T, F, E, T, E, F, E, T, T, E, F, E, F], [E, T, F, E, T, F, E, E, T, T, E, F, E, F]), ([E, T, F, E, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3863 (And.intro z_3865 (And.intro z_6121 (And.intro z_6144 trivial))))

theorem z_6784 : le (tf [F, E, E, E, T, T, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, E, F, T, F, E] [([F, E, E, E, T, T, F, E, T, E, F, T, F, E], [F, E, E, E, T, T, F, E, T, F, E, T, F, E]), ([F, E, E, E, T, T, F, T, E, E, F, E, F, T], [F, E, E, E, T, T, F, T, E, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_595 (And.intro z_2788 trivial))

theorem z_6785 : le (tf [F, E, E, E, T, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, T, F, E, E, F] [([F, E, E, E, T, T, F, E, T, T, F, E, E, F], [F, E, E, E, T, T, F, E, T, T, F, E, F, E]), ([F, E, E, E, T, T, F, T, E, E, F, T, E, F], [F, E, E, E, T, T, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_999 (And.intro z_6784 trivial))

theorem z_6786 : le (tf [E, F, E, T, E, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, T, E, T, F, E, E, F] [([E, F, E, E, T, T, F, T, E, T, F, E, E, F], [F, E, E, E, T, T, F, T, E, T, F, E, E, F]), ([E, F, E, T, E, T, F, E, T, T, F, E, E, F], [E, F, E, T, E, T, F, E, T, T, F, E, F, E]), ([E, F, E, T, E, T, F, T, E, E, F, T, E, F], [E, F, E, T, E, T, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6785 (And.intro z_1191 (And.intro z_6597 trivial)))

theorem z_6787 : le (tf [E, T, F, E, E, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, E, T, F, E, E, F] [([E, E, F, T, E, T, F, T, E, T, F, E, E, F], [E, F, E, T, E, T, F, T, E, T, F, E, E, F]), ([E, T, F, E, E, T, F, E, T, T, F, E, E, F], [E, T, F, E, E, T, F, E, T, T, F, E, F, E]), ([E, T, F, E, E, T, F, T, E, E, F, T, E, F], [E, T, F, E, E, T, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6786 (And.intro z_1251 (And.intro z_6598 trivial)))

theorem z_6788 : le (tf [T, E, E, F, E, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, T, E, T, F, E, E, F] [([E, T, E, F, E, T, F, T, E, T, F, E, E, F], [E, T, F, E, E, T, F, T, E, T, F, E, E, F]), ([T, E, E, F, E, T, F, E, T, T, F, E, E, F], [T, E, E, F, E, T, F, E, T, T, F, E, F, E]), ([T, E, E, F, E, T, F, T, E, E, F, T, E, F], [T, E, E, F, E, T, F, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6787 (And.intro z_4841 (And.intro z_6601 trivial)))

theorem z_6789 : le (tf [T, E, E, F, T, E, F, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, F, T, E, T, E, F, E, F] [([E, T, E, F, T, E, F, T, E, T, E, F, E, F], [E, T, F, E, T, E, F, T, E, T, E, F, E, F]), ([T, E, E, F, E, T, F, T, E, T, E, F, E, F], [T, E, E, F, E, T, F, T, E, T, F, E, E, F]), ([T, E, E, F, T, E, F, E, T, T, E, F, E, F], [T, E, E, F, T, F, E, E, T, T, E, F, E, F]), ([T, E, E, F, T, E, F, T, E, E, T, F, E, F], [T, E, E, F, T, F, E, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6783 (And.intro z_6788 (And.intro z_6129 (And.intro z_6149 trivial))))

theorem z_6790 : le (tf [T, E, E, F, T, E, T, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, E, F, T, E, F, E, F] [([E, T, E, F, T, E, T, E, F, T, E, F, E, F], [E, T, F, E, T, E, T, E, F, T, E, F, E, F]), ([T, E, E, F, E, T, T, E, F, T, E, F, E, F], [T, E, E, F, E, T, T, F, E, T, E, F, E, F]), ([T, E, E, F, T, E, E, T, F, T, E, F, E, F], [T, E, E, F, T, E, F, T, E, T, E, F, E, F]), ([T, E, E, F, T, E, T, E, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6782 (And.intro z_6777 (And.intro z_6789 (And.intro z_6116 trivial))))

theorem z_6791 : le (tf [T, E, T, F, E, E, E, T, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, F, T, E, F, E, F] [([E, T, T, F, E, E, E, T, F, T, E, F, E, F], [E, T, T, F, E, E, E, T, F, T, E, F, F, E]), ([T, E, E, F, T, E, E, T, F, T, E, F, E, F], [T, E, E, F, T, E, F, T, E, T, E, F, E, F]), ([T, E, T, F, E, E, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3869 (And.intro z_6789 (And.intro z_6150 trivial)))

theorem z_6792 : le (tf [T, E, T, F, E, E, T, E, E, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, E, T, F, F, E, F] [([E, T, T, F, E, E, T, E, E, T, F, F, E, F], [E, T, T, F, E, E, T, E, E, T, F, F, F, E]), ([T, E, E, F, T, E, T, E, E, T, F, F, E, F], [T, E, E, F, T, E, T, E, F, T, E, F, E, F]), ([T, E, T, F, E, E, E, T, E, T, F, F, E, F], [T, E, T, F, E, E, E, T, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3870 (And.intro z_6790 (And.intro z_6791 trivial)))

theorem z_6793 : le (tf [T, E, T, E, F, T, E, E, E, T, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, E, E, E, T, F, F, E, F] [([E, T, T, E, F, T, E, E, E, T, F, F, E, F], [E, T, T, E, F, T, E, E, E, T, F, F, F, E]), ([T, E, E, T, F, T, E, E, E, T, F, F, E, F], [T, E, E, T, F, T, E, E, F, T, E, F, E, F]), ([T, E, T, E, F, E, T, E, E, T, F, F, E, F], [T, E, T, F, E, E, T, E, E, T, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3871 (And.intro z_6781 (And.intro z_6792 trivial)))

theorem z_6794 : le (tf [E, T, T, F, T, F, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, E, T, F, E, E, F] [([E, T, T, F, E, F, T, E, E, T, F, E, E, F], [E, T, T, F, F, E, T, E, E, T, F, E, E, F]), ([E, T, T, F, T, F, E, E, E, E, F, T, E, F], [E, T, T, F, T, F, E, E, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6029 (And.intro z_3876 trivial))

theorem z_6795 : le (tf [E, T, T, F, F, E, T, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, F, E, T, E, E, F] [([E, T, T, F, F, E, E, T, F, E, T, E, E, F], [E, T, T, F, F, E, E, T, F, E, T, E, F, E]), ([E, T, T, F, F, E, T, E, F, E, E, T, E, F], [E, T, T, F, F, E, T, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5842 (And.intro z_2944 trivial))

theorem z_6796 : le (tf [E, T, T, F, T, F, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, F, E, T, E, E, F] [([E, T, T, F, E, F, T, E, F, E, T, E, E, F], [E, T, T, F, F, E, T, E, F, E, T, E, E, F]), ([E, T, T, F, T, F, E, E, F, E, E, T, E, F], [E, T, T, F, T, F, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6795 (And.intro z_3893 trivial))

theorem z_6797 : le (tf [E, T, T, F, T, F, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6798 : le (tf [T, E, T, F, T, F, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, F, E, E, E, E, T, F] [([E, T, T, F, T, F, E, F, E, E, E, E, T, F], [E, T, T, F, T, F, F, E, E, E, E, E, T, F]), ([T, E, T, F, E, F, T, F, E, E, E, E, T, F], [T, E, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6797 (And.intro z_5742 trivial))

theorem z_6799 : le (tf [T, E, T, F, T, F, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, F, E, E, T, E, F] [([E, T, T, F, T, F, E, E, F, E, E, T, E, F], [E, T, T, F, T, F, E, E, F, E, E, T, F, E]), ([T, E, T, F, E, F, T, E, F, E, E, T, E, F], [T, E, T, F, F, E, T, E, F, E, E, T, E, F]), ([T, E, T, F, T, F, E, E, F, E, E, E, T, F], [T, E, T, F, T, F, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3893 (And.intro z_5743 (And.intro z_6798 trivial)))

theorem z_6800 : le (tf [T, E, T, F, T, F, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, F, T, E, E, F] [([E, T, T, F, T, F, E, E, E, F, T, E, E, F], [E, T, T, F, T, F, E, E, F, E, T, E, E, F]), ([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, E, T, F, T, F, E, E, E, F, E, T, E, F], [T, E, T, F, T, F, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6796 (And.intro z_5985 (And.intro z_6799 trivial)))

theorem z_6801 : le (tf [T, E, T, F, T, F, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, T, E, F, E, F] [([E, T, T, F, T, F, E, E, E, T, E, F, E, F], [E, T, T, F, T, F, E, E, E, T, F, E, E, F]), ([T, E, T, F, E, F, T, E, E, T, E, F, E, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, E, T, F, T, F, E, E, E, E, T, F, E, F], [T, E, T, F, T, F, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6794 (And.intro z_6073 (And.intro z_6800 trivial)))

theorem z_6802 : le (tf [E, T, T, F, F, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, F, E, E, E, E, T, F] [([E, T, T, F, F, E, E, F, T, E, E, E, T, F], [E, T, T, F, F, E, E, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2898 trivial)

theorem z_6803 : le (tf [E, T, T, F, T, F, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, F, E, E, E, E, T, F] [([E, T, T, F, E, F, T, F, E, E, E, E, T, F], [E, T, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6802 trivial)

theorem z_6804 : le (tf [T, E, T, F, T, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, F, E, E, E, T, F] [([E, T, T, F, T, F, E, E, F, E, E, E, T, F], [E, T, T, F, T, F, E, F, E, E, E, E, T, F]), ([T, E, T, F, E, F, T, E, F, E, E, E, T, F], [T, E, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6803 (And.intro z_6025 trivial))

theorem z_6805 : le (tf [T, E, T, F, T, F, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, F, E, T, E, F] [([E, T, T, F, T, F, E, E, E, F, E, T, E, F], [E, T, T, F, T, F, E, E, E, F, E, T, F, E]), ([T, E, T, F, E, F, T, E, E, F, E, T, E, F], [T, E, T, F, F, E, T, E, E, F, E, T, E, F]), ([T, E, T, F, T, F, E, E, E, F, E, E, T, F], [T, E, T, F, T, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3873 (And.intro z_6026 (And.intro z_6804 trivial)))

theorem z_6806 : le (tf [E, F, T, T, T, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, E, E, E, F, E, T, F] [([E, F, T, T, E, F, T, E, E, E, F, E, T, F], [E, F, T, T, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6135 trivial)

theorem z_6807 : le (tf [T, F, E, T, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, E, E, E, E, F, T, F] [([E, F, T, T, T, F, E, E, E, E, E, F, T, F], [E, F, T, T, T, F, E, E, E, E, F, E, T, F]), ([T, F, E, T, E, F, T, E, E, E, E, F, T, F], [T, F, E, T, F, E, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6806 (And.intro z_6140 trivial))

theorem z_6808 : le (tf [T, F, T, E, T, E, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, E, F, E, E, E, E, F, T, F] [([T, F, E, T, T, E, F, E, E, E, E, F, T, F], [T, F, E, T, T, F, E, E, E, E, E, F, T, F]), ([T, F, T, E, E, T, F, E, E, E, E, F, T, F], [T, F, T, E, F, T, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6807 (And.intro z_6109 trivial))

theorem z_6809 : le (tf [T, E, T, F, T, E, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, F, E, E, E, T, F, E, F] [([E, T, T, F, T, E, F, E, E, E, T, F, E, F], [E, T, T, F, T, E, F, E, E, E, T, F, F, E]), ([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, F, T, E, E, E, E, T, F, E, F]), ([T, E, T, F, T, E, F, E, E, E, E, F, T, F], [T, F, T, E, T, E, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3878 (And.intro z_6110 (And.intro z_6808 trivial)))

theorem z_6810 : le (tf [E, T, T, F, T, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, E, E, F, E, T, F] [([E, T, T, F, E, F, T, E, E, E, F, E, T, F], [E, T, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6272 trivial)

theorem z_6811 : le (tf [T, E, T, F, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, E, E, F, T, F] [([E, T, T, F, T, F, E, E, E, E, E, F, T, F], [E, T, T, F, T, F, E, E, E, E, F, E, T, F]), ([T, E, T, F, E, F, T, E, E, E, E, F, T, F], [T, F, T, E, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6810 (And.intro z_6141 trivial))

theorem z_6812 : le (tf [E, T, T, F, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, E, E, E, F, T, F] [([E, T, T, F, E, F, T, E, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6274 trivial)

theorem z_6813 : le (tf [T, E, T, F, T, E, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, F, E, E, E, E, F, T, F] [([E, T, T, F, T, E, F, E, E, E, E, F, T, F], [E, T, T, F, T, F, E, E, E, E, E, F, T, F]), ([T, E, T, F, E, T, F, E, E, E, E, F, T, F], [T, E, T, F, F, T, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6812 (And.intro z_6114 trivial))

theorem z_6814 : le (tf [E, F, T, T, T, E, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, E, F, E, E, E, E, F, T, F] [([E, F, T, T, E, T, F, E, E, E, E, F, T, F], [E, F, T, T, E, T, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4919 trivial)

theorem z_6815 : le (tf [T, F, E, T, T, E, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, E, E, F, E, E, E, F, T, F] [([E, F, T, T, T, E, E, F, E, E, E, F, T, F], [E, F, T, T, T, E, F, E, E, E, E, F, T, F]), ([T, F, E, T, E, T, E, F, E, E, E, F, T, F], [T, F, E, T, E, T, E, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6814 (And.intro z_4920 trivial))

theorem z_6816 : le (tf [T, F, T, E, T, E, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, E, E, E, F, E, E, F, T, F] [([T, F, E, T, T, E, E, E, F, E, E, F, T, F], [T, F, E, T, T, E, E, F, E, E, E, F, T, F]), ([T, F, T, E, E, T, E, E, F, E, E, F, T, F], [T, F, T, E, E, T, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6815 (And.intro z_6754 trivial))

theorem z_6817 : le (tf [T, E, T, F, T, E, E, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, E, F, E, T, F, E, F] [([E, T, T, F, T, E, E, E, F, E, T, F, E, F], [E, T, T, F, T, E, E, E, F, E, T, F, F, E]), ([T, E, T, F, E, T, E, E, F, E, T, F, E, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F]), ([T, E, T, F, T, E, E, E, F, E, E, F, T, F], [T, F, T, E, T, E, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3894 (And.intro z_6755 (And.intro z_6816 trivial)))

theorem z_6818 : le (tf [E, T, E, F, T, T, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, E, E, T, E, F, E, F] [([E, E, T, F, T, T, F, E, E, T, E, F, E, F], [E, E, T, F, T, T, F, E, E, T, E, F, F, E]), ([E, T, E, F, T, E, F, T, E, T, E, F, E, F], [E, T, F, E, T, E, F, T, E, T, E, F, E, F]), ([E, T, E, F, T, T, F, E, E, E, T, F, E, F], [E, T, F, E, T, T, F, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3145 (And.intro z_6783 (And.intro z_6750 trivial)))

theorem z_6819 : le (tf [E, E, F, T, T, T, E, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, E, F, E, T, E, F, E, F] [([E, E, F, T, T, E, T, F, E, T, E, F, E, F], [E, E, F, T, T, F, T, E, E, T, E, F, E, F]), ([E, E, F, T, T, T, E, F, E, E, T, F, E, F], [E, E, F, T, T, T, E, F, E, E, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6159 (And.intro z_3336 trivial))

theorem z_6820 : le (tf [E, F, E, T, T, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, F, E, T, E, F] [([E, F, E, T, T, E, F, T, E, F, E, T, E, F], [E, F, E, T, T, F, E, T, E, F, E, T, E, F]), ([E, F, E, T, T, T, F, E, E, F, E, E, T, F], [F, E, E, T, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6294 (And.intro z_6283 trivial))

theorem z_6821 : le (tf [E, T, F, E, T, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, F, E, T, E, F] [([E, E, F, T, T, T, F, E, E, F, E, T, E, F], [E, F, E, T, T, T, F, E, E, F, E, T, E, F]), ([E, T, F, E, T, E, F, T, E, F, E, T, E, F], [E, T, F, E, T, F, E, T, E, F, E, T, E, F]), ([E, T, F, E, T, T, F, E, E, F, E, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6820 (And.intro z_6299 (And.intro z_4810 trivial)))

theorem z_6822 : le (tf [E, T, E, F, T, T, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, E, E, F, T, E, E, F] [([E, E, T, F, T, T, F, E, E, F, T, E, E, F], [E, E, T, F, T, T, F, E, E, F, T, E, F, E]), ([E, T, E, F, T, E, F, T, E, F, T, E, E, F], [E, T, F, E, T, E, F, T, E, F, T, E, E, F]), ([E, T, E, F, T, T, F, E, E, F, E, T, E, F], [E, T, F, E, T, T, F, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3144 (And.intro z_6300 (And.intro z_6821 trivial)))

theorem z_6823 : le (tf [T, E, F, E, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, F, E, E, F, E, E, T, F] [([E, T, F, E, T, T, F, E, E, F, E, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, E, T, F]), ([T, E, F, E, T, E, F, T, E, F, E, E, T, F], [T, F, E, E, T, E, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4810 (And.intro z_6309 trivial))

theorem z_6824 : le (tf [T, E, E, F, T, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, F, E, T, E, F] [([E, T, E, F, T, T, F, E, E, F, E, T, E, F], [E, T, F, E, T, T, F, E, E, F, E, T, E, F]), ([T, E, E, F, T, E, F, T, E, F, E, T, E, F], [T, E, F, E, T, E, F, T, E, F, E, T, E, F]), ([T, E, E, F, T, T, F, E, E, F, E, E, T, F], [T, E, F, E, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6821 (And.intro z_6310 (And.intro z_6823 trivial)))

theorem z_6825 : le (tf [E, F, E, T, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, E, F, T, F] [([E, F, E, T, T, E, F, T, E, E, E, F, T, F], [F, E, E, T, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6362 trivial)

theorem z_6826 : le (tf [E, E, F, T, T, T, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, E, E, T, F, E, F] [([E, E, F, T, T, E, F, T, E, E, T, F, E, F], [E, E, F, T, T, E, F, T, E, E, T, F, F, E]), ([E, E, F, T, T, T, F, E, E, E, E, F, T, F], [E, F, E, T, T, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3378 (And.intro z_6825 trivial))

theorem z_6827 : le (tf [E, T, F, E, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, E, F, T, F] [([E, E, F, T, T, T, F, E, E, E, E, F, T, F], [E, F, E, T, T, T, F, E, E, E, E, F, T, F]), ([E, T, F, E, T, E, F, T, E, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6825 (And.intro z_6522 trivial))

theorem z_6828 : le (tf [T, E, E, F, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, E, E, F, T, F] [([E, T, E, F, T, T, F, E, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, E, F, T, F]), ([T, E, E, F, T, E, F, T, E, E, E, F, T, F], [T, E, F, E, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6827 (And.intro z_6532 trivial))

theorem z_6829 : le (tf [E, T, T, F, F, T, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, E, F, T, F] [([E, T, T, F, F, E, T, E, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6272 trivial)

theorem z_6830 : le (tf [T, E, T, F, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, E, E, F, T, F] [([E, T, T, F, E, T, F, E, E, E, E, F, T, F], [E, T, T, F, F, T, E, E, E, E, E, F, T, F]), ([T, E, E, F, T, T, F, E, E, E, E, F, T, F], [T, E, F, E, T, T, F, E, E, E, E, F, T, F]), ([T, E, T, F, E, E, F, T, E, E, E, F, T, F], [T, F, T, E, E, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6829 (And.intro z_6751 (And.intro z_5493 trivial)))

theorem z_6831 : le (tf [E, T, T, F, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, E, E, E, F, T, F] [([E, T, E, F, T, T, F, E, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, E, F, T, F]), ([E, T, T, F, E, E, F, T, E, E, E, F, T, F], [E, T, T, F, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6827 (And.intro z_6523 trivial))

theorem z_6832 : le (tf [T, E, T, F, E, T, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, F, E, E, E, F, T, F] [([E, T, T, F, E, T, E, F, E, E, E, F, T, F], [E, T, T, F, E, T, F, E, E, E, E, F, T, F]), ([T, E, E, F, T, T, E, F, E, E, E, F, T, F], [T, E, E, F, T, T, F, E, E, E, E, F, T, F]), ([T, E, T, F, E, E, T, F, E, E, E, F, T, F], [T, E, T, F, E, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6831 (And.intro z_6828 (And.intro z_6278 trivial)))

theorem z_6833 : le (tf [F, E, E, E, T, T, T, F, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, F, T, E, E, F] [([F, E, E, E, T, T, E, F, T, F, T, E, E, F], [F, E, E, E, T, T, F, E, T, F, T, E, E, F]), ([F, E, E, E, T, T, T, F, E, F, E, T, E, F], [F, E, E, E, T, T, T, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6767 (And.intro z_598 trivial))

theorem z_6834 : le (tf [F, E, E, E, T, T, T, F, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, T, E, F, E, F] [([F, E, E, E, T, T, E, F, T, T, E, F, E, F], [F, E, E, E, T, T, F, E, T, T, E, F, E, F]), ([F, E, E, E, T, T, T, F, E, E, T, F, E, F], [F, E, E, E, T, T, T, F, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6768 (And.intro z_6833 trivial))

theorem z_6835 : le (tf [F, E, E, E, T, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, T, E, E, E, F, F] [([F, E, E, E, T, T, T, F, E, T, E, E, F, F], [F, E, E, E, T, T, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6834 trivial)

theorem z_6836 : le (tf [F, E, E, E, T, F, T, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, T, F, E, E, F] [([F, E, E, E, T, F, E, T, T, T, F, E, E, F], [F, E, E, E, T, F, E, T, T, T, F, E, F, E]), ([F, E, E, E, T, F, T, E, T, E, F, T, E, F], [F, E, E, E, T, F, T, E, T, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_998 (And.intro z_977 trivial))

theorem z_6837 : le (tf [F, E, E, T, E, F, T, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, F, T, E, E, F] [([F, E, E, E, T, F, T, E, T, F, T, E, E, F], [F, E, E, E, T, F, T, E, T, F, T, E, F, E]), ([F, E, E, T, E, F, E, T, T, F, T, E, E, F], [F, E, E, T, E, F, E, T, T, F, T, E, F, E]), ([F, E, E, T, E, F, T, E, T, F, E, T, E, F], [F, E, E, T, E, F, T, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_473 (And.intro z_3176 (And.intro z_1028 trivial)))

theorem z_6838 : le (tf [F, E, E, T, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, T, E, F, E, F] [([F, E, E, E, T, F, T, E, T, T, E, F, E, F], [F, E, E, E, T, F, T, E, T, T, F, E, E, F]), ([F, E, E, T, E, F, E, T, T, T, E, F, E, F], [F, E, E, T, E, F, E, T, T, T, F, E, E, F]), ([F, E, E, T, E, F, T, E, T, E, T, F, E, F], [F, E, E, T, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6836 (And.intro z_6161 (And.intro z_6837 trivial)))

theorem z_6839 : le (tf [F, E, E, T, E, T, E, F, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, F, T, E, E, F] [([F, E, E, E, T, T, E, F, T, F, T, E, E, F], [F, E, E, E, T, T, F, E, T, F, T, E, E, F]), ([F, E, E, T, E, E, T, F, T, F, T, E, E, F], [F, E, E, T, E, F, T, E, T, F, T, E, E, F]), ([F, E, E, T, E, T, E, F, T, F, E, T, E, F], [F, E, E, T, E, T, E, F, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6767 (And.intro z_6837 (And.intro z_1049 trivial)))

theorem z_6840 : le (tf [F, E, E, T, E, T, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, T, E, F, E, F] [([F, E, E, E, T, T, E, F, T, T, E, F, E, F], [F, E, E, E, T, T, F, E, T, T, E, F, E, F]), ([F, E, E, T, E, E, T, F, T, T, E, F, E, F], [F, E, E, T, E, F, T, E, T, T, E, F, E, F]), ([F, E, E, T, E, T, E, F, T, E, T, F, E, F], [F, E, E, T, E, T, E, F, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6768 (And.intro z_6838 (And.intro z_6839 trivial)))

theorem z_6841 : le (tf [F, E, E, E, T, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, F, E, E, T, F] [([F, E, E, E, T, T, E, F, T, F, E, E, T, F], [F, E, E, E, T, T, E, F, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_618 trivial)

theorem z_6842 : le (tf [F, E, E, T, E, T, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, E, F, E, T, F] [([F, E, E, E, T, T, T, F, E, E, F, E, T, F], [F, E, E, E, T, T, T, F, E, F, E, E, T, F]), ([F, E, E, T, E, T, E, F, T, E, F, E, T, F], [F, E, E, T, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6841 (And.intro z_4211 trivial))

theorem z_6843 : le (tf [F, E, E, T, E, T, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, E, T, F, E, F] [([F, E, E, E, T, T, T, F, E, E, T, F, E, F], [F, E, E, E, T, T, T, F, E, F, T, E, E, F]), ([F, E, E, T, E, T, E, F, T, E, T, F, E, F], [F, E, E, T, E, T, E, F, T, F, T, E, E, F]), ([F, E, E, T, E, T, T, F, E, E, E, F, T, F], [F, E, E, T, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6833 (And.intro z_6839 (And.intro z_6842 trivial)))

theorem z_6844 : le (tf [F, E, E, T, E, T, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, T, E, E, F, F] [([F, E, E, E, T, T, T, F, E, T, E, E, F, F], [F, E, E, E, T, T, T, F, E, T, E, F, E, F]), ([F, E, E, T, E, T, E, F, T, T, E, E, F, F], [F, E, E, T, E, T, E, F, T, T, E, F, E, F]), ([F, E, E, T, E, T, T, F, E, E, T, E, F, F], [F, E, E, T, E, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6834 (And.intro z_6840 (And.intro z_6843 trivial)))

theorem z_6845 : le (tf [E, F, E, T, E, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, T, E, E, E, F, F] [([E, F, E, E, T, T, T, F, T, E, E, E, F, F], [F, E, E, E, T, T, T, F, T, E, E, E, F, F]), ([E, F, E, T, E, T, T, F, E, T, E, E, F, F], [F, E, E, T, E, T, T, F, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6835 (And.intro z_6844 trivial))

theorem z_6846 : le (tf [F, E, E, E, E, T, T, T, T, F, F, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, T, T, T, F, F, F, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6847 : le (tf [F, E, E, E, T, E, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, T, T, F, F, E, F, E] [([F, E, E, E, E, T, T, T, T, F, F, E, F, E], [F, E, E, E, E, T, T, T, T, F, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6846 trivial)

theorem z_6848 : le (tf [F, E, E, E, T, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, T, T, F, F, E, E, F] [([F, E, E, E, T, E, T, T, T, F, F, E, E, F], [F, E, E, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6847 trivial)

theorem z_6849 : le (tf [F, E, E, T, E, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, T, T, F, F, E, E, F] [([F, E, E, E, T, E, T, T, T, F, F, E, E, F], [F, E, E, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6847 trivial)

theorem z_6850 : le (tf [E, F, E, T, E, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, T, T, F, F, E, E, F] [([E, F, E, E, T, T, E, T, T, F, F, E, E, F], [F, E, E, E, T, T, E, T, T, F, F, E, E, F]), ([E, F, E, T, E, E, T, T, T, F, F, E, E, F], [F, E, E, T, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6848 (And.intro z_6849 trivial))

theorem z_6851 : le (tf [F, E, E, E, T, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, F, E, E, T, F] [([F, E, E, E, T, E, F, T, T, F, E, E, T, F], [F, E, E, E, T, E, F, T, T, F, E, F, T, E]), ([F, E, E, E, T, T, F, E, E, F, T, E, T, F], [F, E, E, E, T, T, F, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_627 (And.intro z_617 trivial))

theorem z_6852 : le (tf [F, E, E, E, T, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, E, F, E, T, F] [([F, E, E, E, T, T, F, E, T, E, F, E, T, F], [F, E, E, E, T, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6851 trivial)

theorem z_6853 : le (tf [F, E, E, E, T, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, E, T, F, E, F] [([F, E, E, E, T, T, F, E, T, E, T, F, E, F], [F, E, E, E, T, T, F, E, T, F, T, E, E, F]), ([F, E, E, E, T, T, F, T, E, E, E, F, T, F], [F, E, E, E, T, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6767 (And.intro z_6852 trivial))

theorem z_6854 : le (tf [E, F, E, T, E, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, T, E, E, T, F, E, F] [([E, F, E, E, T, T, F, T, E, E, T, F, E, F], [F, E, E, E, T, T, F, T, E, E, T, F, E, F]), ([E, F, E, T, E, T, F, E, T, E, T, F, E, F], [E, F, E, T, E, T, F, E, T, F, T, E, E, F]), ([E, F, E, T, E, T, F, T, E, E, E, F, T, F], [E, F, E, T, F, T, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6853 (And.intro z_6771 (And.intro z_5317 trivial)))

theorem z_6855 : le (tf [E, F, E, T, T, E, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, F, E, T, T, F, E, F] [([E, F, E, T, E, T, E, F, E, T, T, F, E, F], [E, F, E, T, E, T, F, E, E, T, T, F, E, F]), ([E, F, E, T, T, E, E, F, E, T, E, F, T, F], [F, E, E, T, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5443 (And.intro z_5454 trivial))

theorem z_6856 : le (tf [E, F, E, T, T, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, T, F, E, T, F, E, F] [([E, F, E, T, E, T, E, T, F, E, T, F, E, F], [E, F, E, T, E, T, F, T, E, E, T, F, E, F]), ([E, F, E, T, T, E, E, E, F, T, T, F, E, F], [E, F, E, T, T, E, E, F, E, T, T, F, E, F]), ([E, F, E, T, T, E, E, T, F, E, E, F, T, F], [E, F, E, T, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6854 (And.intro z_6855 (And.intro z_5439 trivial)))

theorem z_6857 : le (tf [E, F, E, T, T, E, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, T, T, F, E, F, E, F] [([E, F, E, T, E, T, E, T, T, F, E, F, E, F], [E, F, E, T, E, T, E, T, T, F, F, E, E, F]), ([E, F, E, T, T, E, E, T, E, F, T, F, E, F], [E, F, E, T, T, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6850 (And.intro z_6856 trivial))

theorem z_6858 : le (tf [F, E, E, E, T, E, F, T, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, T, T, E, T, F, E, F] [([F, E, E, E, E, T, F, T, T, E, T, F, E, F], [F, E, E, E, F, T, E, T, T, E, T, F, E, F]), ([F, E, E, E, T, E, F, T, E, T, T, F, E, F], [F, E, E, E, T, E, F, T, E, T, T, F, F, E]), ([F, E, E, E, T, E, F, T, T, E, E, F, T, F], [F, E, E, E, T, E, F, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6439 (And.intro z_2770 (And.intro z_5330 trivial)))

theorem z_6859 : le (tf [F, E, E, E, T, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, T, T, F, E, F] [([F, E, E, E, T, E, F, T, E, T, T, F, E, F], [F, E, E, E, T, E, F, T, E, T, T, F, F, E]), ([F, E, E, E, T, T, F, E, E, T, E, F, T, F], [F, E, E, E, T, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2770 (And.intro z_5342 trivial))

theorem z_6860 : le (tf [F, E, E, E, T, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, E, F, T, E, F] [([F, E, E, E, T, E, F, T, T, E, F, T, E, F], [F, E, E, E, T, E, F, T, T, E, F, T, F, E]), ([F, E, E, E, T, T, F, E, E, T, F, T, E, F], [F, E, E, E, T, T, F, E, E, T, F, T, F, E]), ([F, E, E, E, T, T, F, E, T, E, F, E, T, F], [F, E, E, E, T, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1098 (And.intro z_988 (And.intro z_6851 trivial)))

theorem z_6861 : le (tf [F, E, E, E, T, T, F, E, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, E, T, E, F, F] [([F, E, E, E, T, E, F, T, T, E, T, E, F, F], [F, E, E, E, T, E, F, T, T, E, T, F, E, F]), ([F, E, E, E, T, T, F, E, E, T, T, E, F, F], [F, E, E, E, T, T, F, E, E, T, T, F, E, F]), ([F, E, E, E, T, T, F, E, T, E, E, T, F, F], [F, E, E, E, T, T, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6858 (And.intro z_6859 (And.intro z_6860 trivial)))

theorem z_6862 : le (tf [F, E, E, E, T, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, E, F, T, E, F] [([F, E, E, E, T, T, E, F, T, E, F, T, E, F], [F, E, E, E, T, T, F, E, T, E, F, T, E, F]), ([F, E, E, E, T, T, T, F, E, E, F, E, T, F], [F, E, E, E, T, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6860 (And.intro z_6841 trivial))

theorem z_6863 : le (tf [F, E, E, E, T, T, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, E, T, E, F, F] [([F, E, E, E, T, T, E, F, T, E, T, E, F, F], [F, E, E, E, T, T, F, E, T, E, T, E, F, F]), ([F, E, E, E, T, T, T, F, E, E, E, T, F, F], [F, E, E, E, T, T, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6861 (And.intro z_6862 trivial))

theorem z_6864 : le (tf [F, E, E, T, E, T, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, E, F, T, E, F] [([F, E, E, E, T, T, E, F, T, E, F, T, E, F], [F, E, E, E, T, T, F, E, T, E, F, T, E, F]), ([F, E, E, T, E, E, T, F, T, E, F, T, E, F], [F, E, E, T, E, E, T, F, T, E, F, T, F, E]), ([F, E, E, T, E, T, E, F, E, T, F, T, E, F], [F, E, E, T, E, T, E, F, E, T, F, T, F, E]), ([F, E, E, T, E, T, E, F, T, E, F, E, T, F], [F, E, E, T, E, T, E, F, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6860 (And.intro z_1355 (And.intro z_1378 (And.intro z_4211 trivial))))

theorem z_6865 : le (tf [F, E, E, T, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, E, E, T, F, F] [([F, E, E, E, T, T, T, F, E, E, E, T, F, F], [F, E, E, E, T, T, T, F, E, E, F, T, E, F]), ([F, E, E, T, E, T, E, F, T, E, E, T, F, F], [F, E, E, T, E, T, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6862 (And.intro z_6864 trivial))

theorem z_6866 : le (tf [E, F, E, T, E, T, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, E, T, E, F, F] [([E, F, E, E, T, T, T, F, E, E, T, E, F, F], [F, E, E, E, T, T, T, F, E, E, T, E, F, F]), ([E, F, E, T, E, T, E, F, T, E, T, E, F, F], [E, F, E, T, E, T, E, F, T, E, T, F, E, F]), ([E, F, E, T, E, T, T, F, E, E, E, T, F, F], [F, E, E, T, E, T, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6863 (And.intro z_6562 (And.intro z_6865 trivial)))

theorem z_6867 : le (tf [F, E, E, E, F, T, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, E, F, T, E, F] [([F, E, E, E, F, T, E, T, T, E, F, T, E, F], [F, E, E, E, F, T, E, T, T, E, F, T, F, E]), ([F, E, E, E, F, T, T, E, E, T, F, T, E, F], [F, E, E, E, F, T, T, E, E, T, F, T, F, E]), ([F, E, E, E, F, T, T, E, T, E, F, E, T, F], [F, E, E, F, E, T, T, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1096 (And.intro z_1279 (And.intro z_5240 trivial)))

theorem z_6868 : le (tf [E, F, E, T, F, E, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, E, F, T, E, F] [([E, F, E, E, F, T, T, E, T, E, F, T, E, F], [F, E, E, E, F, T, T, E, T, E, F, T, E, F]), ([E, F, E, T, F, E, E, T, T, E, F, T, E, F], [E, F, E, T, F, E, E, T, T, E, F, T, F, E]), ([E, F, E, T, F, E, T, E, E, T, F, T, E, F], [E, F, E, T, F, E, T, E, E, T, F, T, F, E]), ([E, F, E, T, F, E, T, E, T, E, F, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6867 (And.intro z_1359 (And.intro z_1281 (And.intro z_4106 trivial))))

theorem z_6869 : le (tf [E, F, E, T, F, T, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, E, T, F, T, E, F] [([E, F, E, T, F, E, T, E, E, T, F, T, E, F], [E, F, E, T, F, E, T, E, E, T, F, T, F, E]), ([E, F, E, T, F, T, E, E, E, T, F, E, T, F], [E, F, E, T, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1281 (And.intro z_4157 trivial))

theorem z_6870 : le (tf [E, F, E, T, F, T, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, T, E, E, T, F, F] [([E, F, E, T, F, E, T, E, T, E, E, T, F, F], [E, F, E, T, F, E, T, E, T, E, F, T, E, F]), ([E, F, E, T, F, T, E, E, E, T, E, T, F, F], [E, F, E, T, F, T, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6868 (And.intro z_6869 trivial))

theorem z_6871 : le (tf [E, F, E, T, T, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, E, E, T, F, T, E, F] [([E, F, E, T, E, T, F, E, E, T, F, T, E, F], [E, F, E, T, F, T, E, E, E, T, F, T, E, F]), ([E, F, E, T, T, E, F, E, E, T, F, E, T, F], [E, F, E, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6869 (And.intro z_5223 trivial))

theorem z_6872 : le (tf [E, F, E, T, T, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, E, T, E, E, T, F, F] [([E, F, E, T, E, T, F, E, T, E, E, T, F, F], [E, F, E, T, F, T, E, E, T, E, E, T, F, F]), ([E, F, E, T, T, E, F, E, E, T, E, T, F, F], [E, F, E, T, T, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6870 (And.intro z_6871 trivial))

theorem z_6873 : le (tf [E, F, E, T, T, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, F, E, E, E, T, F, F] [([E, F, E, T, E, T, T, F, E, E, E, T, F, F], [F, E, E, T, E, T, T, F, E, E, E, T, F, F]), ([E, F, E, T, T, E, E, F, T, E, E, T, F, F], [E, F, E, T, T, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6865 (And.intro z_6872 trivial))

theorem z_6874 : le (tf [E, F, E, T, T, E, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, E, F, E, T, E, F, F] [([E, F, E, T, E, T, T, E, F, E, T, E, F, F], [E, F, E, T, E, T, T, F, E, E, T, E, F, F]), ([E, F, E, T, T, E, E, T, F, E, T, E, F, F], [E, F, E, T, T, E, E, T, F, E, T, F, E, F]), ([E, F, E, T, T, E, T, E, F, E, E, T, F, F], [E, F, E, T, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6866 (And.intro z_6856 (And.intro z_6873 trivial)))

theorem z_6875 : le (tf [E, F, E, T, T, E, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, E, T, F, E, E, F, F] [([E, F, E, T, E, T, T, E, T, F, E, E, F, F], [E, F, E, T, E, T, T, F, T, E, E, E, F, F]), ([E, F, E, T, T, E, E, T, T, F, E, E, F, F], [E, F, E, T, T, E, E, T, T, F, E, F, E, F]), ([E, F, E, T, T, E, T, E, E, F, T, E, F, F], [E, F, E, T, T, E, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6845 (And.intro z_6857 (And.intro z_6874 trivial)))

theorem z_6876 : le (tf [E, T, F, E, E, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, T, E, E, E, F, F] [([E, E, F, T, E, T, T, F, T, E, E, E, F, F], [E, F, E, T, E, T, T, F, T, E, E, E, F, F]), ([E, T, F, E, E, T, T, F, E, T, E, E, F, F], [E, T, F, E, E, T, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6845 (And.intro z_6776 trivial))

theorem z_6877 : le (tf [E, F, E, T, E, E, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, T, T, F, F, E, F, E] [([E, F, E, E, T, E, T, T, T, F, F, E, F, E], [F, E, E, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6847 trivial)

theorem z_6878 : le (tf [E, T, F, E, E, E, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, T, T, F, F, E, F, E] [([E, E, F, T, E, E, T, T, T, F, F, E, F, E], [E, F, E, T, E, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6877 trivial)

theorem z_6879 : le (tf [E, T, F, E, E, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, T, T, F, F, E, E, F] [([E, E, F, T, E, T, E, T, T, F, F, E, E, F], [E, F, E, T, E, T, E, T, T, F, F, E, E, F]), ([E, T, F, E, E, E, T, T, T, F, F, E, E, F], [E, T, F, E, E, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6850 (And.intro z_6878 trivial))

theorem z_6880 : le (tf [E, T, F, E, E, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, T, E, E, T, F, E, F] [([E, E, F, T, E, T, F, T, E, E, T, F, E, F], [E, F, E, T, E, T, F, T, E, E, T, F, E, F]), ([E, T, F, E, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, E, T, F, E, T, F, T, E, E, F]), ([E, T, F, E, E, T, F, T, E, E, E, F, T, F], [E, T, F, E, F, T, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6854 (And.intro z_5218 (And.intro z_5320 trivial)))

theorem z_6881 : le (tf [E, T, F, E, T, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, T, F, E, T, F, E, F] [([E, E, F, T, T, E, E, T, F, E, T, F, E, F], [E, F, E, T, T, E, E, T, F, E, T, F, E, F]), ([E, T, F, E, E, T, E, T, F, E, T, F, E, F], [E, T, F, E, E, T, F, T, E, E, T, F, E, F]), ([E, T, F, E, T, E, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, E, E, F, T, T, F, F, E]), ([E, T, F, E, T, E, E, T, F, E, E, F, T, F], [E, T, F, E, T, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6856 (And.intro z_6880 (And.intro z_2850 (And.intro z_5440 trivial))))

theorem z_6882 : le (tf [E, T, F, E, T, E, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, T, T, F, E, F, E, F] [([E, E, F, T, T, E, E, T, T, F, E, F, E, F], [E, F, E, T, T, E, E, T, T, F, E, F, E, F]), ([E, T, F, E, E, T, E, T, T, F, E, F, E, F], [E, T, F, E, E, T, E, T, T, F, F, E, E, F]), ([E, T, F, E, T, E, E, T, E, F, T, F, E, F], [E, T, F, E, T, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6857 (And.intro z_6879 (And.intro z_6881 trivial)))

theorem z_6883 : le (tf [E, F, E, T, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, E, F, T, E, F] [([E, F, E, E, T, T, T, F, E, E, F, T, E, F], [F, E, E, E, T, T, T, F, E, E, F, T, E, F]), ([E, F, E, T, E, T, E, F, T, E, F, T, E, F], [F, E, E, T, E, T, E, F, T, E, F, T, E, F]), ([E, F, E, T, E, T, T, F, E, E, F, E, T, F], [F, E, E, T, E, T, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6862 (And.intro z_6864 (And.intro z_6842 trivial)))

theorem z_6884 : le (tf [E, T, F, E, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, F, T, E, F] [([E, E, F, T, E, T, T, F, E, E, F, T, E, F], [E, F, E, T, E, T, T, F, E, E, F, T, E, F]), ([E, T, F, E, E, T, E, F, T, E, F, T, E, F], [E, T, F, E, E, T, E, F, T, E, F, T, F, E]), ([E, T, F, E, E, T, T, F, E, E, F, E, T, F], [E, T, F, E, E, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6883 (And.intro z_1407 (And.intro z_4241 trivial)))

theorem z_6885 : le (tf [E, T, F, E, E, T, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, T, E, F, F] [([E, E, F, T, E, T, T, F, E, E, T, E, F, F], [E, F, E, T, E, T, T, F, E, E, T, E, F, F]), ([E, T, F, E, E, T, E, F, T, E, T, E, F, F], [E, T, F, E, E, T, E, F, T, E, T, F, E, F]), ([E, T, F, E, E, T, T, F, E, E, E, T, F, F], [E, T, F, E, E, T, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6866 (And.intro z_6563 (And.intro z_6884 trivial)))

theorem z_6886 : le (tf [E, T, F, E, F, E, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, E, F, T, E, F] [([E, E, F, T, F, E, T, E, T, E, F, T, E, F], [E, F, E, T, F, E, T, E, T, E, F, T, E, F]), ([E, T, F, E, F, E, E, T, T, E, F, T, E, F], [E, T, F, E, F, E, E, T, T, E, F, T, F, E]), ([E, T, F, E, F, E, T, E, E, T, F, T, E, F], [E, T, F, E, F, E, T, E, E, T, F, T, F, E]), ([E, T, F, E, F, E, T, E, T, E, F, E, T, F], [E, T, F, E, F, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6868 (And.intro z_1362 (And.intro z_1286 (And.intro z_5299 trivial))))

theorem z_6887 : le (tf [E, T, F, E, F, T, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, E, T, F, T, E, F] [([E, E, F, T, F, T, E, E, E, T, F, T, E, F], [E, F, E, T, F, T, E, E, E, T, F, T, E, F]), ([E, T, F, E, F, E, T, E, E, T, F, T, E, F], [E, T, F, E, F, E, T, E, E, T, F, T, F, E]), ([E, T, F, E, F, T, E, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6869 (And.intro z_1286 (And.intro z_5318 trivial)))

theorem z_6888 : le (tf [E, T, F, E, F, T, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, T, E, E, T, F, F] [([E, E, F, T, F, T, E, E, T, E, E, T, F, F], [E, F, E, T, F, T, E, E, T, E, E, T, F, F]), ([E, T, F, E, F, E, T, E, T, E, E, T, F, F], [E, T, F, E, F, E, T, E, T, E, F, T, E, F]), ([E, T, F, E, F, T, E, E, E, T, E, T, F, F], [E, T, F, E, F, T, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6870 (And.intro z_6886 (And.intro z_6887 trivial)))

theorem z_6889 : le (tf [E, T, F, E, T, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, E, T, F, T, E, F] [([E, E, F, T, T, E, F, E, E, T, F, T, E, F], [E, F, E, T, T, E, F, E, E, T, F, T, E, F]), ([E, T, F, E, E, T, F, E, E, T, F, T, E, F], [E, T, F, E, F, T, E, E, E, T, F, T, E, F]), ([E, T, F, E, T, E, F, E, E, T, F, E, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6871 (And.intro z_6887 (And.intro z_5238 trivial)))

theorem z_6890 : le (tf [E, T, F, E, T, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, T, E, E, T, F, F] [([E, E, F, T, T, E, F, E, T, E, E, T, F, F], [E, F, E, T, T, E, F, E, T, E, E, T, F, F]), ([E, T, F, E, E, T, F, E, T, E, E, T, F, F], [E, T, F, E, F, T, E, E, T, E, E, T, F, F]), ([E, T, F, E, T, E, F, E, E, T, E, T, F, F], [E, T, F, E, T, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6872 (And.intro z_6888 (And.intro z_6889 trivial)))

theorem z_6891 : le (tf [E, T, F, E, T, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, F, E, E, E, T, F, F] [([E, E, F, T, T, E, T, F, E, E, E, T, F, F], [E, F, E, T, T, E, T, F, E, E, E, T, F, F]), ([E, T, F, E, E, T, T, F, E, E, E, T, F, F], [E, T, F, E, E, T, T, F, E, E, F, T, E, F]), ([E, T, F, E, T, E, E, F, T, E, E, T, F, F], [E, T, F, E, T, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6873 (And.intro z_6884 (And.intro z_6890 trivial)))

theorem z_6892 : le (tf [E, T, F, E, T, E, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, F, E, T, E, F, F] [([E, E, F, T, T, E, T, E, F, E, T, E, F, F], [E, F, E, T, T, E, T, E, F, E, T, E, F, F]), ([E, T, F, E, E, T, T, E, F, E, T, E, F, F], [E, T, F, E, E, T, T, F, E, E, T, E, F, F]), ([E, T, F, E, T, E, E, T, F, E, T, E, F, F], [E, T, F, E, T, E, E, T, F, E, T, F, E, F]), ([E, T, F, E, T, E, T, E, F, E, E, T, F, F], [E, T, F, E, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6874 (And.intro z_6885 (And.intro z_6881 (And.intro z_6891 trivial))))

theorem z_6893 : le (tf [E, T, F, E, T, E, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, T, F, E, E, F, F] [([E, E, F, T, T, E, T, E, T, F, E, E, F, F], [E, F, E, T, T, E, T, E, T, F, E, E, F, F]), ([E, T, F, E, E, T, T, E, T, F, E, E, F, F], [E, T, F, E, E, T, T, F, T, E, E, E, F, F]), ([E, T, F, E, T, E, E, T, T, F, E, E, F, F], [E, T, F, E, T, E, E, T, T, F, E, F, E, F]), ([E, T, F, E, T, E, T, E, E, F, T, E, F, F], [E, T, F, E, T, E, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6875 (And.intro z_6876 (And.intro z_6882 (And.intro z_6892 trivial))))

theorem z_6894 : le (tf [E, T, T, F, E, E, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, T, T, F, E, F, E, F] [([E, T, E, F, T, E, E, T, T, F, E, F, E, F], [E, T, F, E, T, E, E, T, T, F, E, F, E, F]), ([E, T, T, F, E, E, E, T, E, F, T, F, E, F], [E, T, T, F, E, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6882 (And.intro z_5442 trivial))

theorem z_6895 : le (tf [F, E, E, E, T, F, E, T, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, F, T, E, T, E, F] [([F, E, E, E, E, F, T, T, F, T, E, T, E, F], [F, E, E, E, E, F, T, T, F, T, E, T, F, E]), ([F, E, E, E, T, F, E, T, F, E, T, T, E, F], [F, E, E, F, T, E, E, T, F, E, T, T, E, F]), ([F, E, E, E, T, F, E, T, F, T, E, E, T, F], [F, E, E, F, T, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1381 (And.intro z_3939 (And.intro z_3957 trivial)))

theorem z_6896 : le (tf [F, E, E, E, T, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, E, T, F, T, E, F] [([F, E, E, E, T, F, E, T, E, T, F, T, E, F], [F, E, E, E, T, F, E, T, F, T, E, T, E, F]), ([F, E, E, E, T, F, T, E, E, T, F, E, T, F], [F, E, E, F, T, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6895 (And.intro z_4043 trivial))

theorem z_6897 : le (tf [E, F, E, T, E, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, E, E, T, F, T, E, F] [([E, F, E, E, T, F, T, E, E, T, F, T, E, F], [F, E, E, E, T, F, T, E, E, T, F, T, E, F]), ([E, F, E, T, E, F, E, T, E, T, F, T, E, F], [E, F, E, T, E, F, E, T, E, T, F, T, F, E]), ([E, F, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6896 (And.intro z_1387 (And.intro z_5221 trivial)))

theorem z_6898 : le (tf [E, T, F, E, E, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, E, E, T, F, T, E, F] [([E, E, F, T, E, F, T, E, E, T, F, T, E, F], [E, F, E, T, E, F, T, E, E, T, F, T, E, F]), ([E, T, F, E, E, F, E, T, E, T, F, T, E, F], [E, T, F, E, E, F, E, T, E, T, F, T, F, E]), ([E, T, F, E, E, F, T, E, E, T, F, E, T, F], [E, T, F, E, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6897 (And.intro z_1397 (And.intro z_5231 trivial)))

theorem z_6899 : le (tf [E, T, E, F, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, F, E, E, E, T, F, T, E, F] [([E, E, T, F, T, F, E, E, E, T, F, T, E, F], [E, F, T, E, T, F, E, E, E, T, F, T, E, F]), ([E, T, E, F, E, F, T, E, E, T, F, T, E, F], [E, T, F, E, E, F, T, E, E, T, F, T, E, F]), ([E, T, E, F, T, F, E, E, E, T, F, E, T, F], [E, T, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4071 (And.intro z_6898 (And.intro z_5238 trivial)))

theorem z_6900 : le (tf [E, T, T, F, F, E, E, E, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_6901 : le (tf [E, T, T, F, E, F, E, E, E, T, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, T, E, T, F, F] [([E, T, E, F, T, F, E, E, E, T, E, T, F, F], [E, T, E, F, T, F, E, E, E, T, F, T, E, F]), ([E, T, T, F, E, F, E, E, E, E, T, T, F, F], [E, T, T, F, F, E, E, E, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6899 (And.intro z_6900 trivial))

theorem z_6902 : le (tf [E, T, T, F, E, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, E, T, E, E, T, F, F] [([E, T, E, F, T, E, F, E, T, E, E, T, F, F], [E, T, F, E, T, E, F, E, T, E, E, T, F, F]), ([E, T, T, F, E, E, F, E, E, T, E, T, F, F], [E, T, T, F, E, F, E, E, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6890 (And.intro z_6901 trivial))

theorem z_6903 : le (tf [E, T, T, F, E, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, F, E, E, E, T, F, F] [([E, T, E, F, T, E, T, F, E, E, E, T, F, F], [E, T, F, E, T, E, T, F, E, E, E, T, F, F]), ([E, T, T, F, E, E, E, F, T, E, E, T, F, F], [E, T, T, F, E, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6891 (And.intro z_6902 trivial))

theorem z_6904 : le (tf [E, T, T, F, E, E, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, E, F, E, T, E, F, F] [([E, T, E, F, T, E, T, E, F, E, T, E, F, F], [E, T, F, E, T, E, T, E, F, E, T, E, F, F]), ([E, T, T, F, E, E, E, T, F, E, T, E, F, F], [E, T, T, F, E, E, E, T, F, E, T, F, E, F]), ([E, T, T, F, E, E, T, E, F, E, E, T, F, F], [E, T, T, F, E, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6892 (And.intro z_5442 (And.intro z_6903 trivial)))

theorem z_6905 : le (tf [E, T, T, F, E, E, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, E, T, F, E, E, F, F] [([E, T, E, F, T, E, T, E, T, F, E, E, F, F], [E, T, F, E, T, E, T, E, T, F, E, E, F, F]), ([E, T, T, F, E, E, E, T, T, F, E, E, F, F], [E, T, T, F, E, E, E, T, T, F, E, F, E, F]), ([E, T, T, F, E, E, T, E, E, F, T, E, F, F], [E, T, T, F, E, E, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6893 (And.intro z_6894 (And.intro z_6904 trivial)))

theorem z_6906 : le (tf [E, F, E, T, T, F, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, T, E, E, F, E, F] [([E, F, E, T, E, F, T, T, T, E, E, F, E, F], [E, F, E, T, F, E, T, T, T, E, E, F, E, F]), ([E, F, E, T, T, F, E, T, E, T, E, F, E, F], [E, F, E, T, T, F, E, T, E, T, E, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5856 (And.intro z_2970 trivial))

theorem z_6907 : le (tf [E, F, E, T, T, F, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, T, E, F, E, F] [([E, F, E, T, T, F, E, T, E, T, E, F, E, F], [E, F, E, T, T, F, E, T, E, T, E, F, F, E]), ([E, F, E, T, T, F, T, E, E, E, T, F, E, F], [E, F, E, T, T, F, T, E, E, E, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2970 (And.intro z_2753 trivial))

theorem z_6908 : le (tf [E, F, E, T, T, F, T, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, T, E, E, E, F, F] [([E, F, E, T, T, F, E, T, T, E, E, E, F, F], [E, F, E, T, T, F, E, T, T, E, E, F, E, F]), ([E, F, E, T, T, F, T, E, E, T, E, E, F, F], [E, F, E, T, T, F, T, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6906 (And.intro z_6907 trivial))

theorem z_6909 : le (tf [E, T, F, E, T, F, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, T, E, F, E, F] [([E, E, F, T, T, F, T, E, E, T, E, F, E, F], [E, F, E, T, T, F, T, E, E, T, E, F, E, F]), ([E, T, F, E, T, F, E, T, E, T, E, F, E, F], [E, T, F, E, T, F, E, T, E, T, F, E, E, F]), ([E, T, F, E, T, F, T, E, E, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6907 (And.intro z_5862 (And.intro z_5010 trivial)))

theorem z_6910 : le (tf [E, T, F, E, T, F, T, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, T, E, E, E, F, F] [([E, E, F, T, T, F, T, E, T, E, E, E, F, F], [E, F, E, T, T, F, T, E, T, E, E, E, F, F]), ([E, T, F, E, T, F, E, T, T, E, E, E, F, F], [E, T, F, E, T, F, E, T, T, E, E, F, E, F]), ([E, T, F, E, T, F, T, E, E, T, E, E, F, F], [E, T, F, E, T, F, T, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6908 (And.intro z_5859 (And.intro z_6909 trivial)))

theorem z_6911 : le (tf [E, T, F, T, E, E, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, T, E, E, E, F, F] [([E, T, F, E, T, E, T, F, T, E, E, E, F, F], [E, T, F, E, T, F, T, E, T, E, E, E, F, F]), ([E, T, F, T, E, E, T, F, E, T, E, E, F, F], [E, T, F, T, E, E, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6910 (And.intro z_6764 trivial))

theorem z_6912 : le (tf [T, E, E, F, E, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, T, E, E, E, F, F] [([E, T, E, F, E, T, T, F, T, E, E, E, F, F], [E, T, F, E, E, T, T, F, T, E, E, E, F, F]), ([T, E, E, F, E, T, T, F, E, T, E, E, F, F], [T, E, E, F, E, T, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6876 (And.intro z_6777 trivial))

theorem z_6913 : le (tf [T, E, E, T, F, E, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, T, E, E, E, F, F] [([E, T, E, T, F, E, T, F, T, E, E, E, F, F], [E, T, F, T, E, E, T, F, T, E, E, E, F, F]), ([T, E, E, E, F, T, T, F, T, E, E, E, F, F], [T, E, E, F, E, T, T, F, T, E, E, E, F, F]), ([T, E, E, T, F, E, T, F, E, T, E, E, F, F], [T, E, E, T, F, E, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6911 (And.intro z_6912 (And.intro z_6778 trivial)))

theorem z_6914 : le (tf [T, E, F, E, E, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, T, T, F, F, E, E, F] [([E, T, F, E, E, E, T, T, T, F, F, E, E, F], [E, T, F, E, E, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6878 trivial)

theorem z_6915 : le (tf [T, E, E, F, E, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, T, T, F, F, E, E, F] [([E, T, E, F, E, T, E, T, T, F, F, E, E, F], [E, T, F, E, E, T, E, T, T, F, F, E, E, F]), ([T, E, E, F, E, E, T, T, T, F, F, E, E, F], [T, E, F, E, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6879 (And.intro z_6914 trivial))

theorem z_6916 : le (tf [T, E, E, F, T, E, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, T, T, F, E, F, E, F] [([E, T, E, F, T, E, E, T, T, F, E, F, E, F], [E, T, F, E, T, E, E, T, T, F, E, F, E, F]), ([T, E, E, F, E, T, E, T, T, F, E, F, E, F], [T, E, E, F, E, T, E, T, T, F, F, E, E, F]), ([T, E, E, F, T, E, E, T, E, F, T, F, E, F], [T, E, E, F, T, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6882 (And.intro z_6915 (And.intro z_5461 trivial)))

theorem z_6917 : le (tf [T, E, T, F, E, E, E, T, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, T, F, E, E, F, F] [([E, T, T, F, E, E, E, T, T, F, E, E, F, F], [E, T, T, F, E, E, E, T, T, F, E, F, E, F]), ([T, E, E, F, T, E, E, T, T, F, E, E, F, F], [T, E, E, F, T, E, E, T, T, F, E, F, E, F]), ([T, E, T, F, E, E, E, T, E, F, T, E, F, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6894 (And.intro z_6916 (And.intro z_5465 trivial)))

theorem z_6918 : le (tf [T, E, T, E, F, E, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, T, E, T, F, E, E, F, F] [([E, T, T, E, F, E, T, E, T, F, E, E, F, F], [E, T, T, F, E, E, T, E, T, F, E, E, F, F]), ([T, E, E, T, F, E, T, E, T, F, E, E, F, F], [T, E, E, T, F, E, T, F, T, E, E, E, F, F]), ([T, E, T, E, F, E, E, T, T, F, E, E, F, F], [T, E, T, F, E, E, E, T, T, F, E, E, F, F]), ([T, E, T, E, F, E, T, E, E, F, T, E, F, F], [T, E, T, E, F, E, T, E, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6905 (And.intro z_6913 (And.intro z_6917 (And.intro z_5471 trivial))))

theorem z_6919 : le (tf [T, E, F, E, T, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, E, T, T, E, F, F] [([E, T, F, E, T, F, E, E, E, T, T, E, F, F], [E, T, F, E, T, F, E, E, E, T, T, F, E, F]), ([T, E, F, E, E, F, T, E, E, T, T, E, F, F], [T, E, F, E, E, F, T, E, E, T, T, F, E, F]), ([T, E, F, E, T, F, E, E, E, T, E, T, F, F], [T, E, F, E, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5239 (And.intro z_5273 (And.intro z_6173 trivial)))

theorem z_6920 : le (tf [T, E, F, T, E, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, T, F, T, E, F] [([E, T, F, T, E, E, F, E, E, T, F, T, E, F], [E, T, F, T, E, E, F, E, E, T, F, T, F, E]), ([T, E, F, E, T, E, F, E, E, T, F, T, E, F], [T, F, E, E, T, E, F, E, E, T, F, T, E, F]), ([T, E, F, T, E, E, F, E, E, T, F, E, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1413 (And.intro z_4118 (And.intro z_4188 trivial)))

theorem z_6921 : le (tf [T, E, F, T, E, E, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, T, T, E, F, F] [([E, T, F, T, E, E, F, E, E, T, T, E, F, F], [E, T, F, T, E, E, F, E, E, T, T, F, E, F]), ([T, E, F, E, T, E, F, E, E, T, T, E, F, F], [T, E, F, E, T, F, E, E, E, T, T, E, F, F]), ([T, E, F, T, E, E, F, E, E, T, E, T, F, F], [T, E, F, T, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6560 (And.intro z_6919 (And.intro z_6920 trivial)))

theorem z_6922 : le (tf [T, T, F, E, E, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, E, F, T, T, F] [([T, E, F, T, E, F, E, E, E, E, F, T, T, F], [T, F, E, T, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4187 trivial)

theorem z_6923 : le (tf [T, T, F, E, E, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, E, T, F, E, T, F] [([T, E, F, T, E, E, F, E, E, T, F, E, T, F], [T, F, E, T, E, E, F, E, E, T, F, E, T, F]), ([T, T, F, E, E, E, F, E, E, E, F, T, T, F], [T, T, F, E, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4188 (And.intro z_6922 trivial))

theorem z_6924 : le (tf [T, T, F, E, E, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, E, T, F, T, E, F] [([T, E, F, T, E, E, E, F, E, T, F, T, E, F], [T, F, E, T, E, E, E, F, E, T, F, T, E, F]), ([T, T, F, E, E, E, E, F, E, T, F, E, T, F], [T, T, F, E, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4189 (And.intro z_6923 trivial))

theorem z_6925 : le (tf [T, T, F, E, E, E, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, E, T, T, E, F, F] [([T, E, F, T, E, E, E, F, E, T, T, E, F, F], [T, E, F, T, E, E, F, E, E, T, T, E, F, F]), ([T, T, F, E, E, E, E, F, E, T, E, T, F, F], [T, T, F, E, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6921 (And.intro z_6924 trivial))

theorem z_6926 : le (tf [T, T, F, E, E, E, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, T, E, E, T, F, F] [([T, E, F, T, E, E, E, F, T, E, E, T, F, F], [T, E, F, T, E, E, E, F, T, E, F, T, E, F]), ([T, T, F, E, E, E, E, F, E, T, E, T, F, F], [T, T, F, E, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4192 (And.intro z_6924 trivial))

theorem z_6927 : le (tf [T, T, E, F, E, E, E, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, T, E, T, E, F, F] [([T, E, T, F, E, E, E, F, T, E, T, E, F, F], [T, E, T, F, E, E, E, F, T, E, T, F, E, F]), ([T, T, E, F, E, E, E, F, E, T, T, E, F, F], [T, T, F, E, E, E, E, F, E, T, T, E, F, F]), ([T, T, E, F, E, E, E, F, T, E, E, T, F, F], [T, T, F, E, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5291 (And.intro z_6925 (And.intro z_6926 trivial)))

theorem z_6928 : le (tf [F, E, E, E, T, F, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, E, F, T, E, F] [([F, E, E, E, T, F, T, E, T, E, F, T, E, F], [F, E, E, E, T, F, T, E, T, E, F, T, F, E]), ([F, E, E, E, T, F, T, T, E, E, F, E, T, F], [F, E, E, F, T, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_977 (And.intro z_4887 trivial))

theorem z_6929 : le (tf [F, E, E, T, E, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, E, F, T, E, F] [([F, E, E, E, T, F, T, E, T, E, F, T, E, F], [F, E, E, E, T, F, T, E, T, E, F, T, F, E]), ([F, E, E, T, E, F, E, T, T, E, F, T, E, F], [F, E, E, T, E, F, E, T, T, E, F, T, F, E]), ([F, E, E, T, E, F, T, E, E, T, F, T, E, F], [F, E, E, T, E, F, T, E, E, T, F, T, F, E]), ([F, E, E, T, E, F, T, E, T, E, F, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_977 (And.intro z_1069 (And.intro z_1270 (And.intro z_4077 trivial))))

theorem z_6930 : le (tf [F, E, E, T, E, F, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, E, T, F, F] [([F, E, E, E, T, F, T, T, E, E, E, T, F, F], [F, E, E, E, T, F, T, T, E, E, F, T, E, F]), ([F, E, E, T, E, F, T, E, T, E, E, T, F, F], [F, E, E, T, E, F, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6928 (And.intro z_6929 trivial))

theorem z_6931 : le (tf [E, F, E, T, T, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, E, T, F, F] [([E, F, E, T, E, F, T, T, E, E, E, T, F, F], [F, E, E, T, E, F, T, T, E, E, E, T, F, F]), ([E, F, E, T, T, F, E, E, T, E, E, T, F, F], [E, F, E, T, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6930 (And.intro z_6167 trivial))

theorem z_6932 : le (tf [E, F, E, T, F, T, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, T, E, E, F, T, E, F] [([E, F, E, T, F, E, T, T, E, E, F, T, E, F], [E, F, E, T, F, E, T, T, E, F, E, T, E, F]), ([E, F, E, T, F, T, E, E, T, E, F, T, E, F], [E, F, E, T, F, T, E, E, T, E, F, T, F, E]), ([E, F, E, T, F, T, E, T, E, E, F, E, T, F], [E, F, E, T, F, T, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6297 (And.intro z_1066 (And.intro z_4260 trivial)))

theorem z_6933 : le (tf [F, E, E, F, E, T, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, T, E, E, F, T, E, F] [([F, E, E, F, E, T, T, E, T, E, F, T, E, F], [F, E, E, F, E, T, T, E, T, F, E, T, E, F]), ([F, E, E, F, E, T, T, T, E, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5851 (And.intro z_4886 trivial))

theorem z_6934 : le (tf [F, E, E, F, T, E, T, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, E, F, T, T, E, F] [([F, E, E, F, E, T, T, E, E, F, T, T, E, F], [F, E, E, F, E, T, T, E, E, F, T, T, F, E]), ([F, E, E, F, T, E, E, T, E, F, T, T, E, F], [F, E, E, F, T, E, E, T, F, E, T, T, E, F]), ([F, E, E, F, T, E, T, E, E, F, T, E, T, F], [F, E, E, F, T, E, T, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1020 (And.intro z_3939 (And.intro z_606 trivial)))

theorem z_6935 : le (tf [E, F, E, F, T, E, T, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, E, T, F, E, T, E, F] [([E, F, E, F, E, T, T, E, T, F, E, T, E, F], [F, E, E, F, E, T, T, E, T, F, E, T, E, F]), ([E, F, E, F, T, E, E, T, T, F, E, T, E, F], [E, F, E, F, T, E, E, T, T, F, E, T, F, E]), ([E, F, E, F, T, E, T, E, E, F, T, T, E, F], [F, E, E, F, T, E, T, E, E, F, T, T, E, F]), ([E, F, E, F, T, E, T, E, T, F, E, E, T, F], [F, E, E, F, T, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5851 (And.intro z_3097 (And.intro z_6934 (And.intro z_3934 trivial))))

theorem z_6936 : le (tf [E, F, E, F, T, E, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, T, E, E, F, T, E, F] [([E, F, E, F, E, T, T, T, E, E, F, T, E, F], [F, E, E, F, E, T, T, T, E, E, F, T, E, F]), ([E, F, E, F, T, E, T, E, T, E, F, T, E, F], [E, F, E, F, T, E, T, E, T, F, E, T, E, F]), ([E, F, E, F, T, E, T, T, E, E, F, E, T, F], [F, E, E, F, T, E, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6933 (And.intro z_6935 (And.intro z_4887 trivial)))

theorem z_6937 : le (tf [E, F, T, F, E, E, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, T, E, F, T, E, F] [([E, F, E, F, T, E, T, E, T, E, F, T, E, F], [E, F, E, F, T, E, T, E, T, F, E, T, E, F]), ([E, F, T, F, E, E, E, T, T, E, F, T, E, F], [E, F, T, F, E, E, E, T, T, E, F, T, F, E]), ([E, F, T, F, E, E, T, E, E, T, F, T, E, F], [E, F, T, F, E, E, T, E, F, T, E, T, E, F]), ([E, F, T, F, E, E, T, E, T, E, F, E, T, F], [E, F, T, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6935 (And.intro z_3098 (And.intro z_3926 (And.intro z_3935 trivial))))

theorem z_6938 : le (tf [E, F, T, F, E, E, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, T, E, E, E, T, F, F] [([E, F, E, F, T, E, T, T, E, E, E, T, F, F], [E, F, E, F, T, E, T, T, E, E, F, T, E, F]), ([E, F, T, F, E, E, T, E, T, E, E, T, F, F], [E, F, T, F, E, E, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6936 (And.intro z_6937 trivial))

theorem z_6939 : le (tf [E, F, E, F, T, T, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, E, E, F, T, E, T, E, F] [([E, F, E, F, T, E, T, E, F, T, E, T, E, F], [E, F, E, F, T, E, T, F, E, T, E, T, E, F]), ([E, F, E, F, T, T, E, E, F, E, T, T, E, F], [F, E, E, F, T, T, E, E, F, E, T, T, E, F]), ([E, F, E, F, T, T, E, E, F, T, E, E, T, F], [F, E, E, F, T, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3925 (And.intro z_4548 (And.intro z_3972 trivial)))

theorem z_6940 : le (tf [E, F, E, F, T, T, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, T, E, E, T, E, F, T, E, F] [([E, F, E, F, T, E, T, E, T, E, F, T, E, F], [E, F, E, F, T, E, T, E, T, F, E, T, E, F]), ([E, F, E, F, T, T, E, E, E, T, F, T, E, F], [E, F, E, F, T, T, E, E, F, T, E, T, E, F]), ([E, F, E, F, T, T, E, E, T, E, F, E, T, F], [F, E, E, F, T, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6935 (And.intro z_6939 (And.intro z_3977 trivial)))

theorem z_6941 : le (tf [E, F, T, F, E, T, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, E, T, F, T, E, F] [([E, F, E, F, T, T, E, E, E, T, F, T, E, F], [E, F, E, F, T, T, E, E, F, T, E, T, E, F]), ([E, F, T, F, E, E, T, E, E, T, F, T, E, F], [E, F, T, F, E, E, T, E, F, T, E, T, E, F]), ([E, F, T, F, E, T, E, E, E, T, F, E, T, F], [E, F, T, F, E, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6939 (And.intro z_3926 (And.intro z_3973 trivial)))

theorem z_6942 : le (tf [E, F, T, F, E, T, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, T, E, E, T, F, F] [([E, F, E, F, T, T, E, E, T, E, E, T, F, F], [E, F, E, F, T, T, E, E, T, E, F, T, E, F]), ([E, F, T, F, E, E, T, E, T, E, E, T, F, F], [E, F, T, F, E, E, T, E, T, E, F, T, E, F]), ([E, F, T, F, E, T, E, E, E, T, E, T, F, F], [E, F, T, F, E, T, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6940 (And.intro z_6937 (And.intro z_6941 trivial)))

theorem z_6943 : le (tf [E, F, T, E, F, T, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, T, E, T, E, E, E, T, F, F] [([E, F, E, T, F, T, E, T, E, E, E, T, F, F], [E, F, E, T, F, T, E, T, E, E, F, T, E, F]), ([E, F, T, E, F, E, T, T, E, E, E, T, F, F], [E, F, T, F, E, E, T, T, E, E, E, T, F, F]), ([E, F, T, E, F, T, E, E, T, E, E, T, F, F], [E, F, T, F, E, T, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6932 (And.intro z_6938 (And.intro z_6942 trivial)))

theorem z_6944 : le (tf [E, F, T, E, T, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, T, E, E, E, T, F, F] [([E, F, E, T, T, E, F, T, E, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, E, T, F, F]), ([E, F, T, E, E, T, F, T, E, E, E, T, F, F], [E, F, T, E, F, T, E, T, E, E, E, T, F, F]), ([E, F, T, E, T, E, F, E, T, E, E, T, F, F], [E, F, T, E, T, E, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6931 (And.intro z_6943 (And.intro z_4109 trivial)))

theorem z_6945 : le (tf [F, E, T, E, E, F, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, F, E, T, T, F] [([F, E, E, T, E, F, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, E, T, E, F, E, T, T, F]), ([F, E, T, E, E, F, E, E, T, F, E, T, T, F], [F, E, T, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4199 (And.intro z_5415 trivial))

theorem z_6946 : le (tf [F, E, T, E, E, T, F, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, F, E, T, T, F] [([F, E, E, T, E, T, F, E, E, F, E, T, T, F], [F, E, E, T, E, T, F, E, F, E, E, T, T, F]), ([F, E, T, E, E, E, F, T, E, F, E, T, T, F], [F, E, T, E, E, F, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4209 (And.intro z_6945 trivial))

theorem z_6947 : le (tf [F, E, T, E, T, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, F, E, E, E, F, T, T, F] [([F, E, E, T, T, E, F, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, E, E, F, T, T, F]), ([F, E, T, E, E, T, F, E, E, E, F, T, T, F], [F, E, T, E, E, T, F, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5222 (And.intro z_6946 trivial))

theorem z_6948 : le (tf [E, F, T, E, T, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, E, T, F, E, T, F] [([E, F, E, T, T, E, F, E, E, T, F, E, T, F], [E, F, E, T, T, F, E, E, E, T, F, E, T, F]), ([E, F, T, E, E, T, F, E, E, T, F, E, T, F], [E, F, T, E, F, T, E, E, E, T, F, E, T, F]), ([E, F, T, E, T, E, F, E, E, E, F, T, T, F], [F, E, T, E, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5223 (And.intro z_4160 (And.intro z_6947 trivial)))

theorem z_6949 : le (tf [E, F, T, E, T, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, E, F, E, T, F, T, E, F] [([E, F, E, T, T, E, E, F, E, T, F, T, E, F], [E, F, E, T, T, E, F, E, E, T, F, T, E, F]), ([E, F, T, E, E, T, E, F, E, T, F, T, E, F], [E, F, T, E, E, T, F, E, E, T, F, T, E, F]), ([E, F, T, E, T, E, E, F, E, T, F, E, T, F], [E, F, T, E, T, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6871 (And.intro z_4161 (And.intro z_6948 trivial)))

theorem z_6950 : le (tf [F, E, T, T, E, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, E, F, E, E, F, T, T, F] [([F, E, T, E, T, E, E, F, E, E, F, T, T, F], [F, E, T, E, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6947 trivial)

theorem z_6951 : le (tf [E, F, T, T, E, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, E, F, E, T, F, E, T, F] [([E, F, T, E, T, E, E, F, E, T, F, E, T, F], [E, F, T, E, T, E, F, E, E, T, F, E, T, F]), ([E, F, T, T, E, E, E, F, E, E, F, T, T, F], [F, E, T, T, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6948 (And.intro z_6950 trivial))

theorem z_6952 : le (tf [E, F, T, T, E, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, E, E, F, T, F, T, E, F] [([E, F, T, E, T, E, E, E, F, T, F, T, E, F], [E, F, T, E, T, E, E, F, E, T, F, T, E, F]), ([E, F, T, T, E, E, E, E, F, T, F, E, T, F], [E, F, T, T, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6949 (And.intro z_6951 trivial))

theorem z_6953 : le (tf [E, F, T, T, E, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, E, T, F, E, E, T, F, F] [([E, F, T, E, T, E, E, T, F, E, E, T, F, F], [E, F, T, E, T, E, F, T, E, E, E, T, F, F]), ([E, F, T, T, E, E, E, E, F, T, E, T, F, F], [E, F, T, T, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6944 (And.intro z_6952 trivial))

theorem z_6954 : le (tf [T, F, E, E, E, T, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, T, E, E, E, T, F, F] [([E, F, T, E, E, T, F, T, E, E, E, T, F, F], [E, F, T, E, F, T, E, T, E, E, E, T, F, F]), ([T, F, E, E, E, T, F, E, T, E, E, T, F, F], [T, F, E, E, E, T, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6943 (And.intro z_3980 trivial))

theorem z_6955 : le (tf [T, F, E, E, T, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, E, F, T, T, F] [([E, F, T, E, T, E, F, E, E, E, F, T, T, F], [F, E, T, E, T, E, F, E, E, E, F, T, T, F]), ([T, F, E, E, E, T, F, E, E, E, F, T, T, F], [T, F, E, E, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6947 (And.intro z_4167 trivial))

theorem z_6956 : le (tf [T, F, E, E, T, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, E, T, F, E, T, F] [([E, F, T, E, T, E, E, F, E, T, F, E, T, F], [E, F, T, E, T, E, F, E, E, T, F, E, T, F]), ([T, F, E, E, E, T, E, F, E, T, F, E, T, F], [T, F, E, E, E, T, F, E, E, T, F, E, T, F]), ([T, F, E, E, T, E, E, F, E, E, F, T, T, F], [T, F, E, E, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6948 (And.intro z_4168 (And.intro z_6955 trivial)))

theorem z_6957 : le (tf [T, F, E, E, T, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, F, T, F, T, E, F] [([E, F, T, E, T, E, E, E, F, T, F, T, E, F], [E, F, T, E, T, E, E, F, E, T, F, T, E, F]), ([T, F, E, E, E, T, E, E, F, T, F, T, E, F], [T, F, E, E, E, T, E, F, E, T, F, T, E, F]), ([T, F, E, E, T, E, E, E, F, T, F, E, T, F], [T, F, E, E, T, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6949 (And.intro z_4169 (And.intro z_6956 trivial)))

theorem z_6958 : le (tf [T, F, E, E, T, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, T, F, E, E, T, F, F] [([E, F, T, E, T, E, E, T, F, E, E, T, F, F], [E, F, T, E, T, E, F, T, E, E, E, T, F, F]), ([T, F, E, E, E, T, E, T, F, E, E, T, F, F], [T, F, E, E, E, T, F, T, E, E, E, T, F, F]), ([T, F, E, E, T, E, E, E, F, T, E, T, F, F], [T, F, E, E, T, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6944 (And.intro z_6954 (And.intro z_6957 trivial)))

theorem z_6959 : le (tf [E, F, T, T, E, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, T, E, E, T, F, F] [([E, F, T, E, T, E, F, E, T, E, E, T, F, F], [E, F, T, E, T, E, F, E, T, E, F, T, E, F]), ([E, F, T, T, E, E, F, E, E, T, E, T, F, F], [E, F, T, T, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4109 (And.intro z_4186 trivial))

theorem z_6960 : le (tf [T, F, E, T, E, E, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, T, E, E, T, F, F] [([E, F, T, T, E, E, E, F, T, E, E, T, F, F], [E, F, T, T, E, E, F, E, T, E, E, T, F, F]), ([T, F, E, E, T, E, E, F, T, E, E, T, F, F], [T, F, E, E, T, E, E, F, T, E, F, T, E, F]), ([T, F, E, T, E, E, E, F, E, T, E, T, F, F], [T, F, E, T, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6959 (And.intro z_4120 (And.intro z_4189 trivial)))

theorem z_6961 : le (tf [T, F, E, T, E, E, E, T, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, T, E, F, E, T, F, F] [([E, F, T, T, E, E, E, T, E, F, E, T, F, F], [E, F, T, T, E, E, E, T, F, E, E, T, F, F]), ([T, F, E, E, T, E, E, T, E, F, E, T, F, F], [T, F, E, E, T, E, E, T, F, E, E, T, F, F]), ([T, F, E, T, E, E, E, E, T, F, E, T, F, F], [T, F, E, T, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6953 (And.intro z_6958 (And.intro z_6960 trivial)))

theorem z_6962 : le (tf [T, T, F, E, E, E, E, T, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, T, E, F, E, T, F, F] [([T, E, F, T, E, E, E, T, E, F, E, T, F, F], [T, F, E, T, E, E, E, T, E, F, E, T, F, F]), ([T, T, F, E, E, E, E, E, T, F, E, T, F, F], [T, T, F, E, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6961 (And.intro z_6926 trivial))

theorem z_6963 : le (tf [T, T, E, F, E, E, E, T, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, T, E, F, T, E, F, F] [([T, E, T, F, E, E, E, T, E, F, T, E, F, F], [T, E, T, F, E, E, E, T, E, F, T, F, E, F]), ([T, T, E, F, E, E, E, E, T, F, T, E, F, F], [T, T, E, F, E, E, E, F, T, E, T, E, F, F]), ([T, T, E, F, E, E, E, T, E, F, E, T, F, F], [T, T, F, E, E, E, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5465 (And.intro z_6927 (And.intro z_6962 trivial)))

theorem z_6964 : le (tf [T, T, E, E, F, E, E, T, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, E, T, T, F, E, E, F, F] [([T, E, T, E, F, E, E, T, T, F, E, E, F, F], [T, E, T, F, E, E, E, T, T, F, E, E, F, F]), ([T, T, E, E, F, E, E, T, E, F, T, E, F, F], [T, T, E, F, E, E, E, T, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6917 (And.intro z_6963 trivial))

theorem z_6965 : le (tf [E, F, T, E, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, T, E, E, F, T, E, F] [([E, F, E, T, T, F, E, T, E, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, F, E, T, E, F]), ([E, F, T, E, E, F, T, T, E, E, F, T, E, F], [E, F, T, E, E, F, T, T, E, E, F, T, F, E]), ([E, F, T, E, T, F, E, E, T, E, F, T, E, F], [E, F, T, E, T, F, E, E, T, E, F, T, F, E]), ([E, F, T, E, T, F, E, T, E, E, F, E, T, F], [E, F, T, F, T, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6294 (And.intro z_3103 (And.intro z_3105 (And.intro z_4136 trivial))))

theorem z_6966 : le (tf [E, F, T, E, T, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, T, E, E, E, E, T, F, F] [([E, F, E, T, T, F, T, E, E, E, E, T, F, F], [E, F, E, T, T, F, T, E, E, E, F, T, E, F]), ([E, F, T, E, T, F, E, T, E, E, E, T, F, F], [E, F, T, E, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6154 (And.intro z_6965 trivial))

theorem z_6967 : le (tf [E, F, T, T, E, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, T, F, E, E, E, T, F, F] [([E, F, T, E, T, E, T, F, E, E, E, T, F, F], [E, F, T, E, T, F, T, E, E, E, E, T, F, F]), ([E, F, T, T, E, E, E, F, T, E, E, T, F, F], [E, F, T, T, E, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6966 (And.intro z_6959 trivial))

theorem z_6968 : le (tf [T, F, E, E, T, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, F, E, E, E, T, F, F] [([E, F, T, E, T, E, T, F, E, E, E, T, F, F], [E, F, T, E, T, F, T, E, E, E, E, T, F, F]), ([T, F, E, E, E, T, T, F, E, E, E, T, F, F], [T, F, E, E, E, T, T, F, E, E, F, T, E, F]), ([T, F, E, E, T, E, E, F, T, E, E, T, F, F], [T, F, E, E, T, E, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6966 (And.intro z_4038 (And.intro z_4120 trivial)))

theorem z_6969 : le (tf [E, F, T, T, F, E, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, E, T, F, T, E, F] [([E, F, T, E, F, T, E, E, E, T, F, T, E, F], [E, F, T, F, E, T, E, E, E, T, F, T, E, F]), ([E, F, T, T, F, E, E, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6941 (And.intro z_5483 trivial))

theorem z_6970 : le (tf [E, F, T, T, F, E, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, T, E, E, T, F, F] [([E, F, T, E, F, T, E, E, T, E, E, T, F, F], [E, F, T, F, E, T, E, E, T, E, E, T, F, F]), ([E, F, T, T, F, E, E, E, E, T, E, T, F, F], [E, F, T, T, F, E, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6942 (And.intro z_6969 trivial))

theorem z_6971 : le (tf [E, F, T, T, E, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, T, E, E, E, T, F, F] [([E, F, T, E, T, F, E, T, E, E, E, T, F, F], [E, F, T, E, T, F, E, T, E, E, F, T, E, F]), ([E, F, T, T, E, F, E, E, T, E, E, T, F, F], [E, F, T, T, F, E, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6965 (And.intro z_6970 trivial))

theorem z_6972 : le (tf [T, F, E, E, T, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, E, F, T, E, F] [([E, F, T, E, T, F, E, E, T, E, F, T, E, F], [E, F, T, E, T, F, E, E, T, E, F, T, F, E]), ([T, F, E, E, E, F, T, E, T, E, F, T, E, F], [T, F, E, E, F, E, T, E, T, E, F, T, E, F]), ([T, F, E, E, T, F, E, E, E, T, F, T, E, F], [T, F, E, E, T, F, E, E, F, T, E, T, E, F]), ([T, F, E, E, T, F, E, E, T, E, F, E, T, F], [T, F, E, F, T, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3105 (And.intro z_3937 (And.intro z_4571 (And.intro z_4894 trivial))))

theorem z_6973 : le (tf [T, F, E, E, T, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, T, E, E, E, T, F, F] [([E, F, T, E, T, F, E, T, E, E, E, T, F, F], [E, F, T, E, T, F, E, T, E, E, F, T, E, F]), ([T, F, E, E, E, F, T, T, E, E, E, T, F, F], [T, F, E, E, E, F, T, T, E, E, F, T, E, F]), ([T, F, E, E, T, F, E, E, T, E, E, T, F, F], [T, F, E, E, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6965 (And.intro z_4890 (And.intro z_6972 trivial)))

theorem z_6974 : le (tf [T, F, E, T, E, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, T, F, T, E, F] [([E, F, T, T, E, F, E, E, E, T, F, T, E, F], [E, F, T, T, F, E, E, E, E, T, F, T, E, F]), ([T, F, E, E, T, F, E, E, E, T, F, T, E, F], [T, F, E, E, T, F, E, E, F, T, E, T, E, F]), ([T, F, E, T, E, F, E, E, E, T, F, E, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6969 (And.intro z_4571 (And.intro z_5486 trivial)))

theorem z_6975 : le (tf [T, F, E, T, E, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, T, E, E, T, F, F] [([E, F, T, T, E, F, E, E, T, E, E, T, F, F], [E, F, T, T, F, E, E, E, T, E, E, T, F, F]), ([T, F, E, E, T, F, E, E, T, E, E, T, F, F], [T, F, E, E, T, F, E, E, T, E, F, T, E, F]), ([T, F, E, T, E, F, E, E, E, T, E, T, F, F], [T, F, E, T, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6970 (And.intro z_6972 (And.intro z_6974 trivial)))

theorem z_6976 : le (tf [T, F, E, T, E, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, T, E, E, E, T, F, F] [([E, F, T, T, E, E, F, T, E, E, E, T, F, F], [E, F, T, T, E, F, E, T, E, E, E, T, F, F]), ([T, F, E, E, T, E, F, T, E, E, E, T, F, F], [T, F, E, E, T, F, E, T, E, E, E, T, F, F]), ([T, F, E, T, E, E, F, E, T, E, E, T, F, F], [T, F, E, T, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6971 (And.intro z_6973 (And.intro z_6975 trivial)))

theorem z_6977 : le (tf [T, F, E, T, E, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, T, E, F, E, E, T, F, F] [([E, F, T, T, E, E, T, E, F, E, E, T, F, F], [E, F, T, T, E, E, T, F, E, E, E, T, F, F]), ([T, F, E, E, T, E, T, E, F, E, E, T, F, F], [T, F, E, E, T, E, T, F, E, E, E, T, F, F]), ([T, F, E, T, E, E, E, T, F, E, E, T, F, F], [T, F, E, T, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6967 (And.intro z_6968 (And.intro z_6976 trivial)))

theorem z_6978 : le (tf [T, F, T, E, E, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, E, F, T, F, T, E, F] [([T, F, E, T, E, E, E, E, F, T, F, T, E, F], [T, F, E, T, E, E, E, F, E, T, F, T, E, F]), ([T, F, T, E, E, E, E, E, F, T, F, E, T, F], [T, F, T, E, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4189 (And.intro z_5289 trivial))

theorem z_6979 : le (tf [T, F, T, E, E, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, T, F, E, E, T, F, F] [([T, F, E, T, E, E, E, T, F, E, E, T, F, F], [T, F, E, T, E, E, F, T, E, E, E, T, F, F]), ([T, F, T, E, E, E, E, E, F, T, E, T, F, F], [T, F, T, E, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6976 (And.intro z_6978 trivial))

theorem z_6980 : le (tf [T, F, T, E, E, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, T, E, E, F, E, T, F, F] [([T, F, E, T, E, E, T, E, E, F, E, T, F, F], [T, F, E, T, E, E, T, E, F, E, E, T, F, F]), ([T, F, T, E, E, E, E, T, E, F, E, T, F, F], [T, F, T, E, E, E, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6977 (And.intro z_6979 trivial))

theorem z_6981 : le (tf [T, T, E, F, E, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, E, F, E, T, F, F] [([T, E, T, F, E, E, T, E, E, F, E, T, F, F], [T, F, T, E, E, E, T, E, E, F, E, T, F, F]), ([T, T, E, F, E, E, E, T, E, F, E, T, F, F], [T, T, F, E, E, E, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6980 (And.intro z_6962 trivial))

theorem z_6982 : le (tf [T, T, E, E, F, E, T, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, E, E, F, T, E, F, F] [([T, E, T, E, F, E, T, E, E, F, T, E, F, F], [T, E, T, E, F, E, T, E, E, F, T, F, E, F]), ([T, T, E, E, F, E, E, T, E, F, T, E, F, F], [T, T, E, F, E, E, E, T, E, F, T, E, F, F]), ([T, T, E, E, F, E, T, E, E, F, E, T, F, F], [T, T, E, F, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5471 (And.intro z_6963 (And.intro z_6981 trivial)))

theorem z_6983 : le (tf [T, T, E, E, E, F, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, F, T, E, T, F, E, E, F, F] [([T, E, T, E, E, F, T, E, T, F, E, E, F, F], [T, E, T, E, F, E, T, E, T, F, E, E, F, F]), ([T, T, E, E, E, F, E, T, T, F, E, E, F, F], [T, T, E, E, F, E, E, T, T, F, E, E, F, F]), ([T, T, E, E, E, F, T, E, E, F, T, E, F, F], [T, T, E, E, F, E, T, E, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6918 (And.intro z_6964 (And.intro z_6982 trivial)))

theorem z_6984 : le (tf [E, F, E, T, T, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, E, T, F, F] [([E, F, E, T, T, E, F, T, E, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6931 trivial)

theorem z_6985 : le (tf [F, E, E, E, F, T, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, E, T, F, F] [([F, E, E, E, F, T, T, E, T, E, E, T, F, F], [F, E, E, E, F, T, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6867 trivial)

theorem z_6986 : le (tf [E, F, E, T, F, E, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, E, T, F, F] [([E, F, E, E, F, T, T, T, E, E, E, T, F, F], [F, E, E, E, F, T, T, T, E, E, E, T, F, F]), ([E, F, E, T, F, E, T, E, T, E, E, T, F, F], [E, F, E, T, F, E, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6985 (And.intro z_6868 trivial))

theorem z_6987 : le (tf [E, T, F, E, F, E, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, E, T, F, F] [([E, E, F, T, F, E, T, T, E, E, E, T, F, F], [E, F, E, T, F, E, T, T, E, E, E, T, F, F]), ([E, T, F, E, F, E, T, E, T, E, E, T, F, F], [E, T, F, E, F, E, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6986 (And.intro z_6886 trivial))

theorem z_6988 : le (tf [E, T, F, E, T, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, E, T, F, F] [([E, E, F, T, T, F, E, T, E, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, E, T, F, F]), ([E, T, F, E, E, F, T, T, E, E, E, T, F, F], [E, T, F, E, F, E, T, T, E, E, E, T, F, F]), ([E, T, F, E, T, F, E, E, T, E, E, T, F, F], [E, T, F, E, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6931 (And.intro z_6987 (And.intro z_6168 trivial)))

theorem z_6989 : le (tf [E, T, F, E, T, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, E, T, F, F] [([E, E, F, T, T, T, F, E, E, E, E, T, F, F], [E, F, E, T, T, T, F, E, E, E, E, T, F, F]), ([E, T, F, E, T, E, F, T, E, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6984 (And.intro z_6988 trivial))

theorem z_6990 : le (tf [E, T, T, F, F, E, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, T, F, T, E, F] [([E, T, T, F, F, E, E, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5309 trivial)

theorem z_6991 : le (tf [E, T, T, F, F, E, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, E, T, F, F] [([E, T, T, F, F, E, E, E, E, T, E, T, F, F], [E, T, T, F, F, E, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6990 trivial)

theorem z_6992 : le (tf [E, T, T, F, E, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, E, E, E, T, F, F] [([E, T, E, F, T, F, E, T, E, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, E, T, F, F]), ([E, T, T, F, E, F, E, E, T, E, E, T, F, F], [E, T, T, F, F, E, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6988 (And.intro z_6991 trivial))

theorem z_6993 : le (tf [E, T, T, F, E, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, E, E, E, T, F, F] [([E, T, E, F, T, T, F, E, E, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, E, T, F, F]), ([E, T, T, F, E, E, F, T, E, E, E, T, F, F], [E, T, T, F, E, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6989 (And.intro z_6992 trivial))

theorem z_6994 : le (tf [E, T, T, F, T, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, E, F, E, E, E, T, F, F] [([E, T, T, F, E, T, E, F, E, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6993 trivial)

theorem z_6995 : le (tf [T, E, F, E, T, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, F, E, E, E, T, F, F] [([E, T, F, E, T, T, E, F, E, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, E, T, F, F]), ([T, E, F, E, T, E, T, F, E, E, E, T, F, F], [T, F, E, E, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6989 (And.intro z_6968 trivial))

theorem z_6996 : le (tf [E, T, T, F, F, E, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, F, T, E, F] [([E, T, T, F, F, E, E, E, T, E, F, T, E, F], [E, T, T, F, F, E, E, E, T, E, F, T, F, E]), ([E, T, T, F, F, E, E, T, E, E, F, E, T, F], [E, T, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3074 (And.intro z_6271 trivial))

theorem z_6997 : le (tf [E, T, T, F, F, E, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, E, T, F, F] [([E, T, T, F, F, E, E, T, E, E, E, T, F, F], [E, T, T, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6996 trivial)

theorem z_6998 : le (tf [T, E, T, F, E, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, E, E, T, F, F] [([E, T, T, F, E, F, T, E, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, E, E, T, F, F]), ([T, E, E, F, T, F, T, E, E, E, E, T, F, F], [T, E, E, F, T, F, T, E, E, E, F, T, E, F]), ([T, E, T, F, E, F, E, T, E, E, E, T, F, F], [T, E, T, F, E, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6997 (And.intro z_6158 (And.intro z_6081 trivial)))

theorem z_6999 : le (tf [T, E, T, F, E, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, F, E, E, E, T, F, F] [([E, T, T, F, E, T, E, F, E, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F]), ([T, E, E, F, T, T, E, F, E, E, E, T, F, F], [T, E, F, E, T, T, E, F, E, E, E, T, F, F]), ([T, E, T, F, E, E, T, F, E, E, E, T, F, F], [T, E, T, F, E, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6993 (And.intro z_6995 (And.intro z_6998 trivial)))

theorem z_7000 : le (tf [T, E, T, F, T, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, E, F, E, E, T, F, F] [([E, T, T, F, T, E, E, E, F, E, E, T, F, F], [E, T, T, F, T, E, E, F, E, E, E, T, F, F]), ([T, E, T, F, E, T, E, E, F, E, E, T, F, F], [T, E, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6994 (And.intro z_6999 trivial))

theorem z_7001 : le (tf [E, F, T, E, T, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, E, F, E, E, E, T, F, F] [([E, F, E, T, T, T, E, F, E, E, E, T, F, F], [E, F, E, T, T, T, F, E, E, E, E, T, F, F]), ([E, F, T, E, T, E, T, F, E, E, E, T, F, F], [E, F, T, E, T, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6984 (And.intro z_6966 trivial))

theorem z_7002 : le (tf [E, F, T, T, E, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, T, E, E, F, E, E, T, F, F] [([E, F, T, E, T, T, E, E, F, E, E, T, F, F], [E, F, T, E, T, T, E, F, E, E, E, T, F, F]), ([E, F, T, T, E, E, T, E, F, E, E, T, F, F], [E, F, T, T, E, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7001 (And.intro z_6967 trivial))

theorem z_7003 : le (tf [T, F, E, E, T, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, E, E, F, E, E, T, F, F] [([E, F, T, E, T, T, E, E, F, E, E, T, F, F], [E, F, T, E, T, T, E, F, E, E, E, T, F, F]), ([T, F, E, E, T, E, T, E, F, E, E, T, F, F], [T, F, E, E, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7001 (And.intro z_6968 trivial))

theorem z_7004 : le (tf [T, F, E, T, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, E, E, E, F, E, T, F, F] [([E, F, T, T, E, T, E, E, E, F, E, T, F, F], [E, F, T, T, E, T, E, E, F, E, E, T, F, F]), ([T, F, E, E, T, T, E, E, E, F, E, T, F, F], [T, F, E, E, T, T, E, E, F, E, E, T, F, F]), ([T, F, E, T, E, E, T, E, E, F, E, T, F, F], [T, F, E, T, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7002 (And.intro z_7003 (And.intro z_6977 trivial)))

theorem z_7005 : le (tf [F, T, E, T, F, E, E, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, T, F, E, E, E, E, T, F, E, F, T] [([F, E, T, T, F, E, E, E, E, T, F, E, F, T], [F, E, T, T, F, E, E, E, F, T, E, E, F, T]), ([F, T, E, E, F, T, E, E, E, T, F, E, F, T], [F, T, E, E, F, T, E, E, F, T, E, E, F, T]), ([F, T, E, T, F, E, E, E, E, E, F, T, F, T], [F, T, E, T, F, E, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2022 (And.intro z_1244 (And.intro z_2515 trivial)))

theorem z_7006 : le (tf [E, T, F, T, F, E, E, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, T, F, T, F, E] [([E, T, F, E, F, T, E, E, E, T, F, T, F, E], [E, T, F, E, F, T, E, E, F, T, E, T, F, E]), ([E, T, F, T, F, E, E, E, E, T, F, E, F, T], [F, T, E, T, F, E, E, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1245 (And.intro z_7005 trivial))

theorem z_7007 : le (tf [T, E, F, T, F, E, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, E, T, F, T, E, F] [([E, T, F, T, F, E, E, E, E, T, F, T, E, F], [E, T, F, T, F, E, E, E, E, T, F, T, F, E]), ([T, E, F, E, F, T, E, E, E, T, F, T, E, F], [T, F, E, E, F, T, E, E, E, T, F, T, E, F]), ([T, E, F, T, F, E, E, E, E, T, F, E, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7006 (And.intro z_3976 (And.intro z_5486 trivial)))

theorem z_7008 : le (tf [T, T, F, F, E, E, E, E, E, E, T, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, E, T, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7009 : le (tf [T, T, F, E, F, E, E, E, E, T, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, T, E, T, F, F] [([T, E, F, T, F, E, E, E, E, T, E, T, F, F], [T, E, F, T, F, E, E, E, E, T, F, T, E, F]), ([T, T, F, E, F, E, E, E, E, E, T, T, F, F], [T, T, F, F, E, E, E, E, E, E, T, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7007 (And.intro z_7008 trivial))

theorem z_7010 : le (tf [T, T, F, E, E, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, E, E, T, F, F] [([T, E, F, T, E, F, E, E, T, E, E, T, F, F], [T, F, E, T, E, F, E, E, T, E, E, T, F, F]), ([T, T, F, E, E, F, E, E, E, T, E, T, F, F], [T, T, F, E, F, E, E, E, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6975 (And.intro z_7009 trivial))

theorem z_7011 : le (tf [T, T, F, E, E, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, T, E, E, E, T, F, F] [([T, E, F, T, E, E, F, T, E, E, E, T, F, F], [T, F, E, T, E, E, F, T, E, E, E, T, F, F]), ([T, T, F, E, E, E, F, E, T, E, E, T, F, F], [T, T, F, E, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6976 (And.intro z_7010 trivial))

theorem z_7012 : le (tf [T, T, F, E, E, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, T, E, F, E, E, T, F, F] [([T, E, F, T, E, E, T, E, F, E, E, T, F, F], [T, F, E, T, E, E, T, E, F, E, E, T, F, F]), ([T, T, F, E, E, E, E, T, F, E, E, T, F, F], [T, T, F, E, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6977 (And.intro z_7011 trivial))

theorem z_7013 : le (tf [T, T, F, E, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, E, E, E, F, E, T, F, F] [([T, E, F, T, E, T, E, E, E, F, E, T, F, F], [T, F, E, T, E, T, E, E, E, F, E, T, F, F]), ([T, T, F, E, E, E, T, E, E, F, E, T, F, F], [T, T, F, E, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7004 (And.intro z_7012 trivial))

theorem z_7014 : le (tf [T, T, E, F, T, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, E, E, F, E, T, F, F] [([T, E, T, F, T, E, E, E, E, F, E, T, F, F], [T, E, T, F, T, E, E, E, F, E, E, T, F, F]), ([T, T, E, F, E, T, E, E, E, F, E, T, F, F], [T, T, F, E, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7000 (And.intro z_7013 trivial))

theorem z_7015 : le (tf [T, T, E, E, T, F, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, E, E, F, T, E, F, F] [([T, E, T, E, T, F, E, E, E, F, T, E, F, F], [T, E, T, E, T, F, E, E, E, F, T, F, E, F]), ([T, T, E, E, E, F, T, E, E, F, T, E, F, F], [T, T, E, E, F, E, T, E, E, F, T, E, F, F]), ([T, T, E, E, T, F, E, E, E, F, E, T, F, F], [T, T, E, F, T, E, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5497 (And.intro z_6982 (And.intro z_7014 trivial)))

theorem z_7016 : le (tf [F, T, F, F, E, F, E, E, E, E, E, T, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, F, E, E, E, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7017 : le (tf [F, T, F, F, E, E, F, E, E, E, T, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, E, F, E, E, E, T, E, T, T] [([F, T, F, F, E, E, F, E, E, E, E, T, T, T], [F, T, F, F, E, F, E, E, E, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7016 trivial)

theorem z_7018 : le (tf [F, T, F, F, E, E, E, F, E, T, E, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, E, E, F, E, T, E, E, T, T] [([F, T, F, F, E, E, E, F, E, E, T, E, T, T], [F, T, F, F, E, E, F, E, E, E, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7017 trivial)

theorem z_7019 : le (tf [F, T, F, F, E, E, E, T, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, E, E, T, F, E, E, E, T, T] [([F, T, F, F, E, E, E, E, F, T, E, E, T, T], [F, T, F, F, E, E, E, F, E, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7018 trivial)

theorem z_7020 : le (tf [F, T, F, F, E, E, T, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, E, T, E, E, F, E, E, T, T] [([F, T, F, F, E, E, E, T, E, F, E, E, T, T], [F, T, F, F, E, E, E, T, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7019 trivial)

theorem z_7021 : le (tf [F, T, F, F, E, T, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, E, T, E, E, E, E, F, E, T, T] [([F, T, F, F, E, E, T, E, E, E, F, E, T, T], [F, T, F, F, E, E, T, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7020 trivial)

theorem z_7022 : le (tf [F, T, F, F, T, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, F, T, E, E, E, E, E, E, F, T, T] [([F, T, F, F, E, T, E, E, E, E, E, F, T, T], [F, T, F, F, E, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7021 trivial)

theorem z_7023 : le (tf [F, T, F, T, E, F, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, T, F, T, E, F, E, E, E, E, E, F, T, T] [([F, T, F, E, T, F, E, E, E, E, E, F, T, T], [F, T, F, F, T, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7022 trivial)

theorem z_7024 : le (tf [F, T, E, T, F, F, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, T, F, F, E, E, E, E, T, F, E, T] [([F, E, T, T, F, F, E, E, E, E, T, F, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, E, T]), ([F, T, E, T, F, F, E, E, E, E, E, F, T, T], [F, T, F, T, E, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5516 (And.intro z_7023 trivial))

theorem z_7025 : le (tf [E, T, F, T, F, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, T, F, F, E, E, E, E, T, F, T, E] [([E, T, F, T, F, F, E, E, E, E, T, F, E, T], [F, T, E, T, F, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7024 trivial)

theorem z_7026 : le (tf [F, E, T, T, F, F, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7027 : le (tf [T, F, E, T, F, F, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, E, E, E, T, T, F] [([E, F, T, T, F, F, E, E, E, E, E, T, T, F], [F, E, T, T, F, F, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7026 trivial)

theorem z_7028 : le (tf [T, E, F, T, F, F, E, E, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, F, E, E, E, E, T, E, T, F] [([E, T, F, T, F, F, E, E, E, E, T, E, T, F], [E, T, F, T, F, F, E, E, E, E, T, F, T, E]), ([T, E, F, T, F, F, E, E, E, E, E, T, T, F], [T, F, E, T, F, F, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7025 (And.intro z_7027 trivial))

theorem z_7029 : le (tf [T, T, F, F, E, E, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7030 : le (tf [T, T, F, E, F, E, F, E, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, F, E, E, E, T, E, T, F] [([T, E, F, T, F, E, F, E, E, E, T, E, T, F], [T, E, F, T, F, F, E, E, E, E, T, E, T, F]), ([T, T, F, E, F, E, F, E, E, E, E, T, T, F], [T, T, F, F, E, E, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7028 (And.intro z_7029 trivial))

theorem z_7031 : le (tf [T, T, E, F, F, E, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, F, E, E, E, T, T, E, F] [([T, E, T, F, F, E, F, E, E, E, T, T, E, F], [T, E, T, F, F, E, F, E, E, E, T, T, F, E]), ([T, T, E, F, F, E, F, E, E, E, T, E, T, F], [T, T, F, E, F, E, F, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5561 (And.intro z_7030 trivial))

theorem z_7032 : le (tf [T, T, E, F, F, E, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, F, E, E, T, E, E, T, F] [([T, E, T, F, F, E, F, E, E, T, E, E, T, F], [T, E, T, F, F, E, F, E, E, T, E, F, T, E]), ([T, T, E, F, F, E, F, E, E, E, T, E, T, F], [T, T, F, E, F, E, F, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5546 (And.intro z_7030 trivial))

theorem z_7033 : le (tf [T, T, E, F, F, E, E, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, E, T, E, T, E, F] [([T, E, T, F, F, E, E, F, E, T, E, T, E, F], [T, E, T, F, F, E, E, F, E, T, E, T, F, E]), ([T, T, E, F, F, E, E, F, E, E, T, T, E, F], [T, T, E, F, F, E, F, E, E, E, T, T, E, F]), ([T, T, E, F, F, E, E, F, E, T, E, E, T, F], [T, T, E, F, F, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5566 (And.intro z_7031 (And.intro z_7032 trivial)))

theorem z_7034 : le (tf [T, T, E, F, F, E, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, F, T, T, E, E, F] [([T, E, T, F, F, E, E, E, F, T, T, E, E, F], [T, E, T, F, F, E, E, E, F, T, T, E, F, E]), ([T, T, E, F, F, E, E, E, F, T, E, T, E, F], [T, T, E, F, F, E, E, F, E, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5585 (And.intro z_7033 trivial))

theorem z_7035 : le (tf [T, T, F, F, E, E, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, E, T, E, T, F] [([T, T, F, F, E, E, E, F, E, E, E, T, T, F], [T, T, F, F, E, E, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7029 trivial)

theorem z_7036 : le (tf [T, T, F, F, E, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, F, T, E, E, T, F] [([T, T, F, F, E, E, E, E, F, E, T, E, T, F], [T, T, F, F, E, E, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7035 trivial)

theorem z_7037 : le (tf [T, T, F, E, F, E, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, T, F, E, E, E, T, F] [([T, E, F, T, F, E, E, T, F, E, E, E, T, F], [T, F, E, T, F, E, E, T, F, E, E, E, T, F]), ([T, T, F, E, F, E, E, E, F, T, E, E, T, F], [T, T, F, F, E, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5718 (And.intro z_7036 trivial))

theorem z_7038 : le (tf [T, T, E, F, F, E, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, T, F, E, E, T, E, F] [([T, E, T, F, F, E, E, T, F, E, E, T, E, F], [T, E, T, F, F, E, E, T, F, E, E, T, F, E]), ([T, T, E, F, F, E, E, E, F, T, E, T, E, F], [T, T, E, F, F, E, E, F, E, T, E, T, E, F]), ([T, T, E, F, F, E, E, T, F, E, E, E, T, F], [T, T, F, E, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5582 (And.intro z_7033 (And.intro z_7037 trivial)))

theorem z_7039 : le (tf [T, T, E, F, E, F, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, F, E, T, E, E, F] [([T, E, T, F, E, F, E, T, F, E, T, E, E, F], [T, E, T, F, E, F, E, T, F, E, T, E, F, E]), ([T, T, E, F, E, F, E, E, F, T, T, E, E, F], [T, T, E, F, F, E, E, E, F, T, T, E, E, F]), ([T, T, E, F, E, F, E, T, F, E, E, T, E, F], [T, T, E, F, F, E, E, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5586 (And.intro z_7034 (And.intro z_7038 trivial)))

theorem z_7040 : le (tf [T, T, E, F, E, F, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, T, F, E, E, E, F] [([T, E, T, F, E, F, E, T, T, F, E, E, E, F], [T, E, T, F, F, E, E, T, T, F, E, E, E, F]), ([T, T, E, F, E, F, E, T, E, F, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5814 (And.intro z_7039 trivial))

theorem z_7041 : le (tf [F, E, T, T, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, T, F, F, E, E, E, E, T, F] [([F, E, T, E, T, T, F, F, E, E, E, E, T, F], [F, E, T, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5761 trivial)

theorem z_7042 : le (tf [T, F, E, T, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, F, F, E, E, E, E, T, F] [([E, F, T, T, E, T, F, F, E, E, E, E, T, F], [F, E, T, T, E, T, F, F, E, E, E, E, T, F]), ([T, F, E, E, T, T, F, F, E, E, E, E, T, F], [T, F, E, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7041 (And.intro z_5803 trivial))

theorem z_7043 : le (tf [T, T, F, E, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, F, F, E, E, E, E, T, F] [([T, E, F, T, E, T, F, F, E, E, E, E, T, F], [T, F, E, T, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7042 trivial)

theorem z_7044 : le (tf [T, T, E, F, E, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, F, E, E, E, T, E, F] [([T, E, T, F, E, T, F, F, E, E, E, T, E, F], [T, E, T, F, E, T, F, F, E, E, E, T, F, E]), ([T, T, E, F, E, T, F, F, E, E, E, E, T, F], [T, T, F, E, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5591 (And.intro z_7043 trivial))

theorem z_7045 : le (tf [T, T, E, F, E, T, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, F, E, T, E, E, F] [([T, E, T, F, E, T, F, E, F, E, T, E, E, F], [T, E, T, F, E, T, F, E, F, E, T, E, F, E]), ([T, T, E, F, E, E, F, T, F, E, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F]), ([T, T, E, F, E, T, F, E, F, E, E, T, E, F], [T, T, E, F, E, T, F, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5592 (And.intro z_7039 (And.intro z_7044 trivial)))

theorem z_7046 : le (tf [T, T, E, F, E, T, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, T, F, E, E, E, F] [([T, E, T, F, E, T, F, E, T, F, E, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F, E]), ([T, T, E, F, E, E, F, T, T, F, E, E, E, F], [T, T, E, F, E, F, E, T, T, F, E, E, E, F]), ([T, T, E, F, E, T, F, E, E, F, T, E, E, F], [T, T, E, F, E, T, F, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5593 (And.intro z_7040 (And.intro z_7045 trivial)))

theorem z_7047 : le (tf [E, F, E, T, F, T, F, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, F, E, E, E, T, T, F, E] [([E, F, E, T, F, E, F, T, E, E, T, T, F, E], [F, E, E, T, F, E, F, T, E, E, T, T, F, E]), ([E, F, E, T, F, T, F, E, E, E, T, E, F, T], [E, F, E, T, F, T, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2355 (And.intro z_3465 trivial))

theorem z_7048 : le (tf [F, T, F, E, E, E, F, E, E, T, T, T, F, E]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, F, E, E, T, T, T, F, E] [([F, E, F, T, E, E, F, E, E, T, T, T, F, E], [F, F, E, T, E, E, F, E, E, T, T, T, F, E]), ([F, T, F, E, E, E, F, E, E, T, T, E, F, T], [F, T, F, E, E, E, F, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2353 (And.intro z_1815 trivial))

theorem z_7049 : le (tf [F, T, F, E, E, E, F, E, T, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, F, E, T, E, T, E, F, T] [([F, E, F, T, E, E, F, E, T, E, T, E, F, T], [F, E, F, T, E, E, F, E, T, E, T, F, E, T]), ([F, T, F, E, E, E, F, E, E, T, T, E, F, T], [F, T, F, E, E, E, F, E, E, T, T, F, E, T]), ([F, T, F, E, E, E, F, E, T, E, E, T, F, T], [F, T, F, E, E, E, F, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1818 (And.intro z_1815 (And.intro z_1907 trivial)))

theorem z_7050 : le (tf [F, T, E, F, E, E, F, E, T, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, F, E, T, E, T, T, F, E] [([F, E, T, F, E, E, F, E, T, E, T, T, F, E], [F, E, T, F, E, F, E, E, T, E, T, T, F, E]), ([F, T, E, F, E, E, F, E, E, T, T, T, F, E], [F, T, F, E, E, E, F, E, E, T, T, T, F, E]), ([F, T, E, F, E, E, F, E, T, E, T, E, F, T], [F, T, F, E, E, E, F, E, T, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2381 (And.intro z_7048 (And.intro z_7049 trivial)))

theorem z_7051 : le (tf [F, T, E, F, E, E, F, T, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, F, T, E, E, T, E, F, T] [([F, E, T, F, E, E, F, T, E, E, T, E, F, T], [F, E, T, F, E, E, F, T, E, E, T, F, E, T]), ([F, T, E, F, E, E, F, E, T, E, T, E, F, T], [F, T, F, E, E, E, F, E, T, E, T, E, F, T]), ([F, T, E, F, E, E, F, T, E, E, E, T, F, T], [F, T, E, F, E, E, F, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2276 (And.intro z_7049 (And.intro z_1909 trivial)))

theorem z_7052 : le (tf [F, T, E, E, F, E, F, T, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, F, T, E, E, T, T, F, E] [([F, E, T, E, F, E, F, T, E, E, T, T, F, E], [F, E, T, F, E, E, F, T, E, E, T, T, F, E]), ([F, T, E, E, F, E, F, E, T, E, T, T, F, E], [F, T, E, F, E, E, F, E, T, E, T, T, F, E]), ([F, T, E, E, F, E, F, T, E, E, T, E, F, T], [F, T, E, F, E, E, F, T, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 (And.intro z_7050 (And.intro z_7051 trivial)))

theorem z_7053 : le (tf [F, T, E, F, E, T, F, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, T, F, E, E, E, E, T, F, T] [([F, E, T, F, E, T, F, E, E, E, E, T, F, T], [F, E, T, F, E, T, F, E, E, E, F, T, E, T]), ([F, T, E, F, E, E, F, T, E, E, E, T, F, T], [F, T, E, F, E, E, F, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1933 (And.intro z_1909 trivial))

theorem z_7054 : le (tf [F, T, E, E, F, T, F, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, T, F, E, E, E, T, E, F, T] [([F, E, T, E, F, T, F, E, E, E, T, E, F, T], [F, E, T, F, E, T, F, E, E, E, T, E, F, T]), ([F, T, E, E, F, E, F, T, E, E, T, E, F, T], [F, T, E, F, E, E, F, T, E, E, T, E, F, T]), ([F, T, E, E, F, T, F, E, E, E, E, T, F, T], [F, T, E, F, E, T, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2431 (And.intro z_7051 (And.intro z_7053 trivial)))

theorem z_7055 : le (tf [E, T, F, E, F, T, F, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, F, E, E, E, T, T, F, E] [([E, E, F, T, F, T, F, E, E, E, T, T, F, E], [E, F, E, T, F, T, F, E, E, E, T, T, F, E]), ([E, T, F, E, F, E, F, T, E, E, T, T, F, E], [F, T, E, E, F, E, F, T, E, E, T, T, F, E]), ([E, T, F, E, F, T, F, E, E, E, T, E, F, T], [F, T, E, E, F, T, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7047 (And.intro z_7052 (And.intro z_7054 trivial)))

theorem z_7056 : le (tf [E, T, F, T, F, E, E, F, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, F, E, E, T, T, F, E] [([E, T, F, E, F, T, E, F, E, E, T, T, F, E], [E, T, F, E, F, T, F, E, E, E, T, T, F, E]), ([E, T, F, T, F, E, E, F, E, E, T, E, F, T], [E, T, F, T, F, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7055 (And.intro z_1966 trivial))

theorem z_7057 : le (tf [E, F, T, F, E, T, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, E, E, F, E, T, T, F, E] [([E, F, E, F, T, T, E, E, F, E, T, T, F, E], [F, E, E, F, T, T, E, E, F, E, T, T, F, E]), ([E, F, T, F, E, E, T, E, F, E, T, T, F, E], [F, E, T, F, E, E, T, E, F, E, T, T, F, E]), ([E, F, T, F, E, T, E, E, F, E, T, E, F, T], [F, E, T, F, E, T, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5136 (And.intro z_2392 (And.intro z_2441 trivial)))

theorem z_7058 : le (tf [T, F, E, F, E, E, T, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, F, E, T, T, F, E] [([E, F, T, F, E, E, T, E, F, E, T, T, F, E], [F, E, T, F, E, E, T, E, F, E, T, T, F, E]), ([T, F, E, F, E, E, E, T, F, E, T, T, F, E], [T, F, F, E, E, E, E, T, F, E, T, T, F, E]), ([T, F, E, F, E, E, T, E, F, E, T, E, F, T], [T, F, E, F, E, E, T, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2392 (And.intro z_5148 (And.intro z_4450 trivial)))

theorem z_7059 : le (tf [T, F, E, E, F, T, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, F, E, T, T, F, E] [([E, F, T, E, F, T, E, E, F, E, T, T, F, E], [E, F, T, F, E, T, E, E, F, E, T, T, F, E]), ([T, F, E, E, F, E, T, E, F, E, T, T, F, E], [T, F, E, F, E, E, T, E, F, E, T, T, F, E]), ([T, F, E, E, F, T, E, E, F, E, T, E, F, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7057 (And.intro z_7058 (And.intro z_4454 trivial)))

theorem z_7060 : le (tf [T, F, F, T, E, E, E, E, F, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, E, E, T, F, T] [([T, F, F, E, T, E, E, E, F, E, E, T, F, T], [T, F, F, E, T, E, E, F, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5684 trivial)

theorem z_7061 : le (tf [T, F, E, T, F, E, E, E, F, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, F, E, T, E, F, T] [([E, F, T, T, F, E, E, E, F, E, T, E, F, T], [F, E, T, T, F, E, E, E, F, E, T, E, F, T]), ([T, F, E, E, F, T, E, E, F, E, T, E, F, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T]), ([T, F, E, T, F, E, E, E, F, E, E, T, F, T], [T, F, F, T, E, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2443 (And.intro z_4454 (And.intro z_7060 trivial)))

theorem z_7062 : le (tf [T, E, F, T, F, E, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, F, E, T, T, F, E] [([E, T, F, T, F, E, E, E, F, E, T, T, F, E], [E, T, F, T, F, E, E, F, E, E, T, T, F, E]), ([T, E, F, E, F, T, E, E, F, E, T, T, F, E], [T, F, E, E, F, T, E, E, F, E, T, T, F, E]), ([T, E, F, T, F, E, E, E, F, E, T, E, F, T], [T, F, E, T, F, E, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7056 (And.intro z_7059 (And.intro z_7061 trivial)))

theorem z_7063 : le (tf [T, T, F, F, E, E, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7064 : le (tf [T, T, F, F, E, E, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, F, E, T, E, T, F] [([T, T, F, F, E, E, E, E, F, E, E, T, T, F], [T, T, F, F, E, E, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7063 trivial)

theorem z_7065 : le (tf [T, T, F, E, F, E, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, F, E, T, T, E, F] [([T, E, F, T, F, E, E, E, F, E, T, T, E, F], [T, E, F, T, F, E, E, E, F, E, T, T, F, E]), ([T, T, F, E, F, E, E, E, F, E, T, E, T, F], [T, T, F, F, E, E, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7062 (And.intro z_7064 trivial))

theorem z_7066 : le (tf [E, F, T, T, F, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, F, E, E, E, T, F, E, T] [([E, F, T, E, F, T, F, E, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, E, T, F, E, T]), ([E, F, T, T, F, E, F, E, E, E, E, F, T, T], [F, E, T, T, F, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4483 (And.intro z_1964 trivial))

theorem z_7067 : le (tf [T, F, E, F, E, T, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, F, E, E, T, F, E, T] [([E, F, T, F, E, T, E, F, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, E, T, F, E, T]), ([T, F, E, F, E, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, E, T, F, E, E, T, F, E, T]), ([T, F, E, F, E, T, E, F, E, E, E, F, T, T], [T, F, F, E, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4483 (And.intro z_4519 (And.intro z_4490 trivial)))

theorem z_7068 : le (tf [T, F, E, T, F, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, F, E, E, T, F, E, T] [([E, F, T, T, F, E, E, F, E, E, T, F, E, T], [E, F, T, T, F, E, F, E, E, E, T, F, E, T]), ([T, F, E, E, F, T, E, F, E, E, T, F, E, T], [T, F, E, F, E, T, E, F, E, E, T, F, E, T]), ([T, F, E, T, F, E, E, F, E, E, E, F, T, T], [T, F, F, T, E, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7066 (And.intro z_7067 (And.intro z_5651 trivial)))

theorem z_7069 : le (tf [T, T, F, F, E, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7070 : le (tf [T, T, F, E, F, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, F, E, E, T, F, E, T] [([T, E, F, T, F, E, E, F, E, E, T, F, E, T], [T, F, E, T, F, E, E, F, E, E, T, F, E, T]), ([T, T, F, E, F, E, E, F, E, E, E, F, T, T], [T, T, F, F, E, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7068 (And.intro z_7069 trivial))

theorem z_7071 : le (tf [T, T, E, F, F, E, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, E, E, T, F, T, E] [([T, E, T, F, F, E, E, F, E, E, T, F, T, E], [T, E, T, F, F, E, F, E, E, E, T, F, T, E]), ([T, T, E, F, F, E, E, F, E, E, T, F, E, T], [T, T, F, E, F, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5993 (And.intro z_7070 trivial))

theorem z_7072 : le (tf [T, T, E, F, F, E, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, E, T, E, E, T, F] [([T, E, T, F, F, E, E, F, E, T, E, E, T, F], [T, E, T, F, F, E, E, F, E, T, E, F, T, E]), ([T, T, E, F, F, E, E, F, E, E, T, E, T, F], [T, T, E, F, F, E, E, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5996 (And.intro z_7071 trivial))

theorem z_7073 : le (tf [T, T, E, F, F, E, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, F, T, E, T, E, F] [([T, E, T, F, F, E, E, E, F, T, E, T, E, F], [T, E, T, F, F, E, E, E, F, T, E, T, F, E]), ([T, T, E, F, F, E, E, E, F, E, T, T, E, F], [T, T, F, E, F, E, E, E, F, E, T, T, E, F]), ([T, T, E, F, F, E, E, E, F, T, E, E, T, F], [T, T, E, F, F, E, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5693 (And.intro z_7065 (And.intro z_7072 trivial)))

theorem z_7074 : le (tf [T, T, E, F, E, F, E, E, F, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, F, T, T, E, E, F] [([T, E, T, F, E, F, E, E, F, T, T, E, E, F], [T, E, T, F, E, F, E, E, F, T, T, E, F, E]), ([T, T, E, F, E, F, E, E, F, T, E, T, E, F], [T, T, E, F, F, E, E, E, F, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5695 (And.intro z_7073 trivial))

theorem z_7075 : le (tf [T, T, E, F, F, E, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, T, F, E, E, E, T, F] [([T, E, T, F, F, E, E, T, F, E, E, E, T, F], [T, E, T, F, F, E, E, T, F, E, E, F, T, E]), ([T, T, E, F, F, E, E, E, F, T, E, E, T, F], [T, T, E, F, F, E, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6023 (And.intro z_7072 trivial))

theorem z_7076 : le (tf [T, T, E, F, E, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, F, E, E, T, E, F] [([T, E, T, F, E, F, E, T, F, E, E, T, E, F], [T, E, T, F, F, E, E, T, F, E, E, T, E, F]), ([T, T, E, F, E, F, E, E, F, T, E, T, E, F], [T, T, E, F, F, E, E, E, F, T, E, T, E, F]), ([T, T, E, F, E, F, E, T, F, E, E, E, T, F], [T, T, E, F, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6024 (And.intro z_7073 (And.intro z_7075 trivial)))

theorem z_7077 : le (tf [E, T, T, F, E, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, F, E, E, E, T, F, E] [([E, T, E, F, T, T, F, F, E, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, E, T, F, E]), ([E, T, T, F, E, T, F, F, E, E, E, E, F, T], [E, T, T, F, F, T, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1975 (And.intro z_3092 trivial))

theorem z_7078 : le (tf [F, E, T, T, F, F, F, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, F, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7079 : le (tf [F, E, T, T, F, F, E, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, F, E, E, E, T, E, T] [([F, E, T, T, F, F, E, F, E, E, E, E, T, T], [F, E, T, T, F, F, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7078 trivial)

theorem z_7080 : le (tf [F, E, T, T, F, F, E, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, F, E, T, E, E, T] [([F, E, T, T, F, F, E, E, F, E, E, T, E, T], [F, E, T, T, F, F, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7079 trivial)

theorem z_7081 : le (tf [F, E, T, T, F, F, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, T, F, E, E, E, T] [([F, E, T, T, F, F, E, E, E, F, T, E, E, T], [F, E, T, T, F, F, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7080 trivial)

theorem z_7082 : le (tf [F, E, T, T, F, F, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, E, E, F, E, E, T] [([F, E, T, T, F, F, E, E, T, E, F, E, E, T], [F, E, T, T, F, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7081 trivial)

theorem z_7083 : le (tf [F, E, T, T, F, F, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, T, E, E, E, E, F, E, T] [([F, E, T, T, F, F, E, T, E, E, E, F, E, T], [F, E, T, T, F, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7082 trivial)

theorem z_7084 : le (tf [F, E, T, T, F, T, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, T, E, F, E, E, E, F, E, T] [([F, E, T, T, F, E, T, F, E, E, E, F, E, T], [F, E, T, T, F, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7083 trivial)

theorem z_7085 : le (tf [F, E, T, T, E, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, E, T, F, F, E, E, E, F, T, E] [([F, E, T, E, T, T, F, F, E, E, E, F, T, E], [F, E, T, E, T, T, F, F, E, E, F, E, T, E]), ([F, E, T, T, E, T, F, F, E, E, E, F, E, T], [F, E, T, T, F, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1948 (And.intro z_7084 trivial))

theorem z_7086 : le (tf [T, F, E, E, T, T, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, F, E, E, E, T] [([E, F, T, E, T, T, F, F, E, F, E, E, E, T], [F, E, T, E, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1947 trivial)

theorem z_7087 : le (tf [T, F, E, E, T, T, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, F, E, E, F, E, T, E] [([E, F, T, E, T, T, F, F, E, E, F, E, T, E], [F, E, T, E, T, T, F, F, E, E, F, E, T, E]), ([T, F, E, E, T, T, F, F, E, E, F, E, E, T], [T, F, E, E, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1948 (And.intro z_7086 trivial))

theorem z_7088 : le (tf [T, F, F, E, T, F, F, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, F, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7089 : le (tf [T, F, F, T, E, F, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, F, E, E, E, E, T, T] [([T, F, F, E, T, F, E, F, E, E, E, E, T, T], [T, F, F, E, T, F, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7088 trivial)

theorem z_7090 : le (tf [T, F, E, T, F, F, E, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, F, E, E, E, T, E, T] [([E, F, T, T, F, F, E, F, E, E, E, T, E, T], [F, E, T, T, F, F, E, F, E, E, E, T, E, T]), ([T, F, E, T, F, F, E, F, E, E, E, E, T, T], [T, F, F, T, E, F, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7079 (And.intro z_7089 trivial))

theorem z_7091 : le (tf [T, F, E, T, F, F, E, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, F, E, T, E, E, T] [([E, F, T, T, F, F, E, E, F, E, T, E, E, T], [F, E, T, T, F, F, E, E, F, E, T, E, E, T]), ([T, F, E, T, F, F, E, E, F, E, E, T, E, T], [T, F, E, T, F, F, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7080 (And.intro z_7090 trivial))

theorem z_7092 : le (tf [T, F, E, T, F, F, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, T, F, E, E, E, T] [([E, F, T, T, F, F, E, E, T, F, E, E, E, T], [F, E, T, T, F, F, E, E, T, F, E, E, E, T]), ([T, F, E, T, F, F, E, E, E, F, T, E, E, T], [T, F, E, T, F, F, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7081 (And.intro z_7091 trivial))

theorem z_7093 : le (tf [T, F, E, T, F, F, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, T, E, E, F, E, E, T] [([E, F, T, T, F, F, E, T, E, E, F, E, E, T], [F, E, T, T, F, F, E, T, E, E, F, E, E, T]), ([T, F, E, T, F, F, E, E, T, E, F, E, E, T], [T, F, E, T, F, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7082 (And.intro z_7092 trivial))

theorem z_7094 : le (tf [T, F, E, T, F, F, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, T, E, E, E, E, F, E, T] [([E, F, T, T, F, F, T, E, E, E, E, F, E, T], [F, E, T, T, F, F, T, E, E, E, E, F, E, T]), ([T, F, E, T, F, F, E, T, E, E, E, F, E, T], [T, F, E, T, F, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7083 (And.intro z_7093 trivial))

theorem z_7095 : le (tf [T, F, E, T, F, T, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, E, F, E, E, E, F, E, T] [([E, F, T, T, F, T, E, F, E, E, E, F, E, T], [F, E, T, T, F, T, E, F, E, E, E, F, E, T]), ([T, F, E, T, F, E, T, F, E, E, E, F, E, T], [T, F, E, T, F, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7084 (And.intro z_7094 trivial))

theorem z_7096 : le (tf [T, F, E, T, E, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, F, F, E, E, E, F, T, E] [([E, F, T, T, E, T, F, F, E, E, E, F, T, E], [F, E, T, T, E, T, F, F, E, E, E, F, T, E]), ([T, F, E, E, T, T, F, F, E, E, E, F, T, E], [T, F, E, E, T, T, F, F, E, E, F, E, T, E]), ([T, F, E, T, E, T, F, F, E, E, E, F, E, T], [T, F, E, T, F, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7085 (And.intro z_7087 (And.intro z_7095 trivial)))

theorem z_7097 : le (tf [T, F, T, E, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, F, F, E, E, E, E, T, F] [([T, F, E, T, E, T, F, F, E, E, E, E, T, F], [T, F, E, T, E, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7096 trivial)

theorem z_7098 : le (tf [T, E, T, F, E, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, F, E, E, E, T, E, F] [([E, T, T, F, E, T, F, F, E, E, E, T, E, F], [E, T, T, F, E, T, F, F, E, E, E, T, F, E]), ([T, E, E, F, T, T, F, F, E, E, E, T, E, F], [T, E, F, E, T, T, F, F, E, E, E, T, E, F]), ([T, E, T, F, E, T, F, F, E, E, E, E, T, F], [T, F, T, E, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7077 (And.intro z_5807 (And.intro z_7097 trivial)))

theorem z_7099 : le (tf [T, T, E, F, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, F, E, E, E, E, T, F] [([T, E, T, F, E, T, F, F, E, E, E, E, T, F], [T, F, T, E, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7097 trivial)

theorem z_7100 : le (tf [T, T, E, F, E, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, F, E, E, T, E, F] [([T, E, T, F, E, T, F, E, F, E, E, T, E, F], [T, E, T, F, E, T, F, F, E, E, E, T, E, F]), ([T, T, E, F, E, E, F, T, F, E, E, T, E, F], [T, T, E, F, E, F, E, T, F, E, E, T, E, F]), ([T, T, E, F, E, T, F, E, F, E, E, E, T, F], [T, T, E, F, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7098 (And.intro z_7076 (And.intro z_7099 trivial)))

theorem z_7101 : le (tf [T, F, E, T, F, E, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, T, T, E, F] [([E, F, T, T, F, E, E, E, E, F, T, T, E, F], [E, F, T, T, F, E, E, E, F, E, T, T, E, F]), ([T, F, E, E, F, T, E, E, E, F, T, T, E, F], [T, F, E, E, F, T, E, E, F, E, T, T, E, F]), ([T, F, E, T, F, E, E, E, E, F, T, E, T, F], [T, F, E, T, F, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4573 (And.intro z_4553 (And.intro z_4608 trivial)))

theorem z_7102 : le (tf [T, T, F, F, E, E, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, F, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7103 : le (tf [T, T, F, F, E, E, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, F, T, E, T, F] [([T, T, F, F, E, E, E, E, E, F, E, T, T, F], [T, T, F, F, E, E, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7102 trivial)

theorem z_7104 : le (tf [T, T, F, E, F, E, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, T, E, F] [([T, E, F, T, F, E, E, E, E, F, T, T, E, F], [T, F, E, T, F, E, E, E, E, F, T, T, E, F]), ([T, T, F, E, F, E, E, E, E, F, T, E, T, F], [T, T, F, F, E, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7101 (And.intro z_7103 trivial))

theorem z_7105 : le (tf [T, T, F, E, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, T, F, E, E, T, F] [([T, E, F, T, F, E, E, E, T, F, E, E, T, F], [T, F, E, T, F, E, E, E, T, F, E, E, T, F]), ([T, T, F, E, F, E, E, E, E, F, T, E, T, F], [T, T, F, F, E, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4609 (And.intro z_7103 trivial))

theorem z_7106 : le (tf [T, T, E, F, F, E, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, F, E, T, E, F] [([T, E, T, F, F, E, E, E, T, F, E, T, E, F], [T, E, T, F, F, E, E, F, T, E, E, T, E, F]), ([T, T, E, F, F, E, E, E, E, F, T, T, E, F], [T, T, F, E, F, E, E, E, E, F, T, T, E, F]), ([T, T, E, F, F, E, E, E, T, F, E, E, T, F], [T, T, F, E, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5708 (And.intro z_7104 (And.intro z_7105 trivial)))

theorem z_7107 : le (tf [T, T, E, F, F, E, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, T, F, E, E, F] [([T, E, T, F, F, E, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, F, E]), ([T, T, E, F, F, E, E, E, T, E, F, T, E, F], [T, T, E, F, F, E, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5826 (And.intro z_7106 trivial))

theorem z_7108 : le (tf [T, F, E, T, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, T, E, E, F, E, T, F] [([E, F, T, T, F, E, E, T, E, E, F, E, T, F], [E, F, T, T, F, E, E, T, E, F, E, E, T, F]), ([T, F, E, E, F, T, E, T, E, E, F, E, T, F], [T, F, E, E, F, T, E, T, E, F, E, E, T, F]), ([T, F, E, T, F, E, E, E, T, E, F, E, T, F], [T, F, F, T, E, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4596 (And.intro z_6308 (And.intro z_6086 trivial)))

theorem z_7109 : le (tf [T, T, F, E, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, T, E, E, F, E, T, F] [([T, E, F, T, F, E, E, T, E, E, F, E, T, F], [T, F, E, T, F, E, E, T, E, E, F, E, T, F]), ([T, T, F, E, F, E, E, E, T, E, F, E, T, F], [T, T, F, E, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7108 (And.intro z_7105 trivial))

theorem z_7110 : le (tf [T, T, E, F, F, E, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, T, E, E, F, T, E, F] [([T, E, T, F, F, E, E, T, E, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, F, E, T, E, F]), ([T, T, E, F, F, E, E, E, T, E, F, T, E, F], [T, T, E, F, F, E, E, E, T, F, E, T, E, F]), ([T, T, E, F, F, E, E, T, E, E, F, E, T, F], [T, T, F, E, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5738 (And.intro z_7106 (And.intro z_7109 trivial)))

theorem z_7111 : le (tf [T, T, E, F, E, F, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, T, F, E, E, F] [([T, E, T, F, E, F, E, T, E, T, F, E, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F]), ([T, T, E, F, E, F, E, E, T, T, F, E, E, F], [T, T, E, F, F, E, E, E, T, T, F, E, E, F]), ([T, T, E, F, E, F, E, T, E, E, F, T, E, F], [T, T, E, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5827 (And.intro z_7107 (And.intro z_7110 trivial)))

theorem z_7112 : le (tf [T, T, E, F, E, E, F, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, T, E, F, E, E, F] [([T, E, T, F, E, E, F, T, T, E, F, E, E, F], [T, E, T, F, E, E, F, T, T, F, E, E, E, F]), ([T, T, E, F, E, E, F, T, E, T, F, E, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5740 (And.intro z_7111 trivial))

theorem z_7113 : le (tf [T, T, F, E, F, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, E, E, F, E, E, T, F] [([T, E, F, T, F, E, T, E, E, F, E, E, T, F], [T, F, E, T, F, E, T, E, E, F, E, E, T, F]), ([T, T, F, E, F, E, E, T, E, F, E, E, T, F], [T, T, F, E, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6038 (And.intro z_7037 trivial))

theorem z_7114 : le (tf [T, T, E, F, F, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, T, E, E, F, E, T, E, F] [([T, E, T, F, F, E, T, E, E, F, E, T, E, F], [T, E, T, F, F, E, T, E, F, E, E, T, E, F]), ([T, T, E, F, F, E, E, T, E, F, E, T, E, F], [T, T, E, F, F, E, E, T, F, E, E, T, E, F]), ([T, T, E, F, F, E, T, E, E, F, E, E, T, F], [T, T, F, E, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5743 (And.intro z_7038 (And.intro z_7113 trivial)))

theorem z_7115 : le (tf [T, T, F, E, F, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, E, E, E, E, F, E, T, F] [([T, E, F, T, F, T, E, E, E, E, F, E, T, F], [T, F, E, T, F, T, E, E, E, E, F, E, T, F]), ([T, T, F, E, F, E, T, E, E, E, F, E, T, F], [T, T, F, E, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6108 (And.intro z_7113 trivial))

theorem z_7116 : le (tf [T, T, E, F, F, T, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, T, E, E, E, E, F, T, E, F] [([T, E, T, F, F, T, E, E, E, E, F, T, E, F], [T, E, T, F, F, T, E, E, E, F, E, T, E, F]), ([T, T, E, F, F, E, T, E, E, E, F, T, E, F], [T, T, E, F, F, E, T, E, E, F, E, T, E, F]), ([T, T, E, F, F, T, E, E, E, E, F, E, T, F], [T, T, F, E, F, T, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5746 (And.intro z_7114 (And.intro z_7115 trivial)))

theorem z_7117 : le (tf [T, T, E, F, E, T, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, T, F, E, E, F] [([T, E, T, F, E, T, F, E, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, F, T, E, E, E, F]), ([T, T, E, F, E, E, F, T, E, T, F, E, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F]), ([T, T, E, F, E, T, F, E, E, E, F, T, E, F], [T, T, E, F, F, T, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5847 (And.intro z_7111 (And.intro z_7116 trivial)))

theorem z_7118 : le (tf [T, F, E, T, F, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, T, F, E, T] [([E, F, T, T, F, E, E, E, E, F, T, F, E, T], [E, F, T, T, F, E, E, E, F, E, T, F, E, T]), ([T, F, E, E, F, T, E, E, E, F, T, F, E, T], [T, F, E, E, F, T, E, E, F, E, T, F, E, T]), ([T, F, E, T, F, E, E, E, E, F, E, F, T, T], [T, F, E, T, F, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4500 (And.intro z_4454 (And.intro z_4501 trivial)))

theorem z_7119 : le (tf [T, E, F, T, F, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, E, F, T, F, T, E] [([E, T, F, T, F, E, E, E, E, F, T, F, T, E], [E, T, F, T, F, E, E, E, F, E, T, F, T, E]), ([T, E, F, E, F, T, E, E, E, F, T, F, T, E], [T, F, E, E, F, T, E, E, E, F, T, F, T, E]), ([T, E, F, T, F, E, E, E, E, F, T, F, E, T], [T, F, E, T, F, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1967 (And.intro z_4981 (And.intro z_7118 trivial)))

theorem z_7120 : le (tf [T, T, F, F, E, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7121 : le (tf [T, T, F, E, F, E, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, E, T, F] [([T, E, F, T, F, E, E, E, E, F, T, E, T, F], [T, E, F, T, F, E, E, E, E, F, T, F, T, E]), ([T, T, F, E, F, E, E, E, E, F, E, T, T, F], [T, T, F, F, E, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7119 (And.intro z_7120 trivial))

theorem z_7122 : le (tf [T, T, E, F, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, F, E, E, T, F] [([T, E, T, F, F, E, E, E, T, F, E, E, T, F], [T, E, T, F, F, E, E, E, T, F, E, F, T, E]), ([T, T, E, F, F, E, E, E, E, F, T, E, T, F], [T, T, F, E, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5673 (And.intro z_7121 trivial))

theorem z_7123 : le (tf [T, T, E, F, F, E, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, E, F, T, E, F] [([T, E, T, F, F, E, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, F, E, T, E, F]), ([T, T, E, F, F, E, E, E, E, T, F, T, E, F], [T, T, E, F, F, E, E, E, F, T, E, T, E, F]), ([T, T, E, F, F, E, E, E, T, E, F, E, T, F], [T, T, E, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5835 (And.intro z_7073 (And.intro z_7122 trivial)))

theorem z_7124 : le (tf [T, T, E, F, E, F, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, T, F, E, E, F] [([T, E, T, F, E, F, E, E, T, T, F, E, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, E, F]), ([T, T, E, F, E, F, E, E, T, E, F, T, E, F], [T, T, E, F, F, E, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5836 (And.intro z_7123 trivial))

theorem z_7125 : le (tf [T, T, E, F, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, T, E, E, F, E, T, F] [([T, E, T, F, F, E, E, T, E, E, F, E, T, F], [T, E, T, F, F, E, E, T, E, F, E, E, T, F]), ([T, T, E, F, F, E, E, E, T, E, F, E, T, F], [T, T, E, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5837 (And.intro z_7122 trivial))

theorem z_7126 : le (tf [T, T, E, F, E, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, E, F, T, E, F] [([T, E, T, F, E, F, E, T, E, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, E, F, T, E, F]), ([T, T, E, F, E, F, E, E, T, E, F, T, E, F], [T, T, E, F, F, E, E, E, T, E, F, T, E, F]), ([T, T, E, F, E, F, E, T, E, E, F, E, T, F], [T, T, E, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5838 (And.intro z_7123 (And.intro z_7125 trivial)))

theorem z_7127 : le (tf [E, T, T, F, F, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, F, E, E, E, T, F] [([E, T, T, F, F, E, T, E, F, E, E, E, T, F], [E, T, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6802 trivial)

theorem z_7128 : le (tf [E, T, T, F, F, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, F, E, T, E, F] [([E, T, T, F, F, E, T, E, E, F, E, T, E, F], [E, T, T, F, F, E, T, E, E, F, E, T, F, E]), ([E, T, T, F, F, T, E, E, E, F, E, E, T, F], [E, T, T, F, F, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3062 (And.intro z_7127 trivial))

theorem z_7129 : le (tf [T, E, T, F, F, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, E, F, E, E, T, F] [([E, T, T, F, F, T, E, E, E, F, E, E, T, F], [E, T, T, F, F, T, E, E, F, E, E, E, T, F]), ([T, E, T, F, F, E, T, E, E, F, E, E, T, F], [T, E, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7127 (And.intro z_6025 trivial))

theorem z_7130 : le (tf [T, E, T, F, F, T, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, T, E, E, E, E, F, T, E, F] [([E, T, T, F, F, T, E, E, E, E, F, T, E, F], [E, T, T, F, F, T, E, E, E, F, E, T, E, F]), ([T, E, T, F, F, E, T, E, E, E, F, T, E, F], [T, E, T, F, F, E, T, E, E, F, E, T, E, F]), ([T, E, T, F, F, T, E, E, E, E, F, E, T, F], [T, E, T, F, F, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7128 (And.intro z_6026 (And.intro z_7129 trivial)))

theorem z_7131 : le (tf [T, T, E, F, F, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, T, E, E, F, E, E, T, F] [([T, E, T, F, F, E, T, E, E, F, E, E, T, F], [T, E, T, F, F, E, T, E, F, E, E, E, T, F]), ([T, T, E, F, F, E, E, T, E, F, E, E, T, F], [T, T, E, F, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6025 (And.intro z_7075 trivial))

theorem z_7132 : le (tf [T, T, E, F, F, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, T, E, E, E, E, F, E, T, F] [([T, E, T, F, F, T, E, E, E, E, F, E, T, F], [T, E, T, F, F, T, E, E, E, F, E, E, T, F]), ([T, T, E, F, F, E, T, E, E, E, F, E, T, F], [T, T, E, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7129 (And.intro z_7131 trivial))

theorem z_7133 : le (tf [T, T, E, F, E, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, E, F, T, E, F] [([T, E, T, F, E, T, F, E, E, E, F, T, E, F], [T, E, T, F, F, T, E, E, E, E, F, T, E, F]), ([T, T, E, F, E, E, F, T, E, E, F, T, E, F], [T, T, E, F, E, F, E, T, E, E, F, T, E, F]), ([T, T, E, F, E, T, F, E, E, E, F, E, T, F], [T, T, E, F, F, T, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7130 (And.intro z_7126 (And.intro z_7132 trivial)))

theorem z_7134 : le (tf [T, T, E, F, E, F, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, T, E, E, F] [([T, E, T, F, E, F, E, E, T, F, T, E, E, F], [T, E, T, F, F, E, E, E, T, F, T, E, E, F]), ([T, T, E, F, E, F, E, E, T, F, E, T, E, F], [T, T, E, F, F, E, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5709 (And.intro z_7106 trivial))

theorem z_7135 : le (tf [T, T, E, F, E, F, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, T, E, F, E, F] [([T, E, T, F, E, F, E, E, T, T, E, F, E, F], [T, E, T, F, F, E, E, E, T, T, E, F, E, F]), ([T, T, E, F, E, F, E, E, T, E, T, F, E, F], [T, T, E, F, E, F, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5868 (And.intro z_7134 trivial))

theorem z_7136 : le (tf [T, T, F, F, E, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, T, E, F, T, F] [([T, T, F, F, E, E, E, E, E, E, T, F, T, F], [T, T, F, F, E, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7103 trivial)

theorem z_7137 : le (tf [T, T, F, E, F, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, T, E, E, F, T, F] [([T, E, F, T, F, E, E, E, T, E, E, F, T, F], [T, F, E, T, F, E, E, E, T, E, E, F, T, F]), ([T, T, F, E, F, E, E, E, E, T, E, F, T, F], [T, T, F, F, E, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5487 (And.intro z_7136 trivial))

theorem z_7138 : le (tf [T, T, F, E, E, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, T, E, E, E, F, T, F] [([T, E, F, T, E, F, E, T, E, E, E, F, T, F], [T, F, E, T, E, F, E, T, E, E, E, F, T, F]), ([T, T, F, E, E, F, E, E, T, E, E, F, T, F], [T, T, F, E, F, E, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5488 (And.intro z_7137 trivial))

theorem z_7139 : le (tf [T, T, E, F, E, F, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, E, T, F, E, F] [([T, E, T, F, E, F, E, T, E, E, T, F, E, F], [T, E, T, F, F, E, E, T, E, E, T, F, E, F]), ([T, T, E, F, E, F, E, E, T, E, T, F, E, F], [T, T, E, F, E, F, E, E, T, F, T, E, E, F]), ([T, T, E, F, E, F, E, T, E, E, E, F, T, F], [T, T, F, E, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6089 (And.intro z_7134 (And.intro z_7138 trivial)))

theorem z_7140 : le (tf [T, T, E, F, E, F, E, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, T, E, E, F, F] [([T, E, T, F, E, F, E, T, E, T, E, E, F, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F]), ([T, T, E, F, E, F, E, E, T, T, E, E, F, F], [T, T, E, F, E, F, E, E, T, T, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5869 (And.intro z_7135 (And.intro z_7139 trivial)))

theorem z_7141 : le (tf [T, T, E, F, E, E, F, T, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, T, E, E, E, F, F] [([T, E, T, F, E, E, F, T, T, E, E, E, F, F], [T, E, T, F, E, E, F, T, T, E, E, F, E, F]), ([T, T, E, F, E, E, F, T, E, T, E, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5870 (And.intro z_7140 trivial))

theorem z_7142 : le (tf [T, F, E, T, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, F, E, E, E, E, F, T, F] [([E, F, T, T, E, T, F, E, E, E, E, F, T, F], [E, F, T, T, E, T, F, E, E, E, F, E, T, F]), ([T, F, E, E, T, T, F, E, E, E, E, F, T, F], [T, F, E, E, T, T, F, E, E, E, F, E, T, F]), ([T, F, E, T, E, E, F, T, E, E, E, F, T, F], [T, F, E, T, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4919 (And.intro z_4900 (And.intro z_5488 trivial)))

theorem z_7143 : le (tf [T, T, F, E, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, F, E, E, E, E, F, T, F] [([T, E, F, T, E, T, F, E, E, E, E, F, T, F], [T, F, E, T, E, T, F, E, E, E, E, F, T, F]), ([T, T, F, E, E, E, F, T, E, E, E, F, T, F], [T, T, F, E, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7142 (And.intro z_7138 trivial))

theorem z_7144 : le (tf [T, T, E, F, E, T, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, E, T, F, E, F] [([T, E, T, F, E, T, F, E, E, E, T, F, E, F], [T, E, T, F, F, T, E, E, E, E, T, F, E, F]), ([T, T, E, F, E, E, F, T, E, E, T, F, E, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F]), ([T, T, E, F, E, T, F, E, E, E, E, F, T, F], [T, T, F, E, E, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6110 (And.intro z_7139 (And.intro z_7143 trivial)))

theorem z_7145 : le (tf [T, T, E, F, E, T, F, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, T, E, E, F, F] [([T, E, T, F, E, T, F, E, E, T, E, E, F, F], [T, E, T, F, E, T, F, E, E, T, E, F, E, F]), ([T, T, E, F, E, E, F, T, E, T, E, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, E, F, F]), ([T, T, E, F, E, T, F, E, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5871 (And.intro z_7140 (And.intro z_7144 trivial)))

theorem z_7146 : le (tf [E, T, T, F, F, E, T, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, T, E, E, F, E, F] [([E, T, T, F, F, E, E, T, T, E, E, F, E, F], [E, T, T, F, F, E, E, T, T, E, F, E, E, F]), ([E, T, T, F, F, E, T, E, E, T, E, F, E, F], [E, T, T, F, F, E, T, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6028 (And.intro z_6029 trivial))

theorem z_7147 : le (tf [T, E, T, F, F, E, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, T, T, E, E, F, E, F] [([E, T, T, F, F, E, E, T, T, E, E, F, E, F], [E, T, T, F, F, E, E, T, T, E, F, E, E, F]), ([T, E, T, F, F, E, E, T, E, T, E, F, E, F], [T, E, T, F, F, E, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6028 (And.intro z_5827 trivial))

theorem z_7148 : le (tf [T, E, T, F, F, E, T, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, T, E, E, E, F, F] [([E, T, T, F, F, E, T, E, T, E, E, E, F, F], [E, T, T, F, F, E, T, E, T, E, E, F, E, F]), ([T, E, T, F, F, E, E, T, T, E, E, E, F, F], [T, E, T, F, F, E, E, T, T, E, E, F, E, F]), ([T, E, T, F, F, E, T, E, E, T, E, E, F, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7146 (And.intro z_7147 (And.intro z_6073 trivial)))

theorem z_7149 : le (tf [T, T, E, F, E, F, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, T, E, E, F, E, F] [([T, E, T, F, E, F, E, T, T, E, E, F, E, F], [T, E, T, F, F, E, E, T, T, E, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, T, E, F, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7147 (And.intro z_7111 trivial))

theorem z_7150 : le (tf [T, T, E, F, E, F, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, F, T, E, E, F] [([T, E, T, F, E, F, T, E, E, F, T, E, E, F], [T, E, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, T, E, F, E, F, E, T, E, F, T, E, E, F], [T, T, E, F, E, F, E, T, F, E, T, E, E, F]), ([T, T, E, F, E, F, T, E, E, F, E, T, E, F], [T, T, E, F, F, E, T, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5985 (And.intro z_7039 (And.intro z_7114 trivial)))

theorem z_7151 : le (tf [T, T, E, F, E, F, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, T, E, F, E, F] [([T, E, T, F, E, F, T, E, E, T, E, F, E, F], [T, E, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, T, E, F, E, F, E, T, E, T, E, F, E, F], [T, T, E, F, E, F, E, T, E, T, F, E, E, F]), ([T, T, E, F, E, F, T, E, E, E, T, F, E, F], [T, T, E, F, E, F, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6073 (And.intro z_7111 (And.intro z_7150 trivial)))

theorem z_7152 : le (tf [T, T, E, F, E, F, T, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, T, E, E, E, F, F] [([T, E, T, F, E, F, T, E, T, E, E, E, F, F], [T, E, T, F, F, E, T, E, T, E, E, E, F, F]), ([T, T, E, F, E, F, E, T, T, E, E, E, F, F], [T, T, E, F, E, F, E, T, T, E, E, F, E, F]), ([T, T, E, F, E, F, T, E, E, T, E, E, F, F], [T, T, E, F, E, F, T, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7148 (And.intro z_7149 (And.intro z_7151 trivial)))

theorem z_7153 : le (tf [T, T, E, F, E, F, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, F, E, T, E, F] [([T, E, T, F, E, F, T, E, E, F, E, T, E, F], [T, E, T, F, F, E, T, E, E, F, E, T, E, F]), ([T, T, E, F, E, F, E, T, E, F, E, T, E, F], [T, T, E, F, E, F, E, T, F, E, E, T, E, F]), ([T, T, E, F, E, F, T, E, E, F, E, E, T, F], [T, T, E, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6026 (And.intro z_7076 (And.intro z_7131 trivial)))

theorem z_7154 : le (tf [T, T, E, F, E, E, F, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, T, E, F, E, F] [([T, E, T, F, E, E, F, T, E, T, E, F, E, F], [T, E, T, F, E, F, E, T, E, T, E, F, E, F]), ([T, T, E, F, E, E, F, E, T, T, E, F, E, F], [T, T, E, F, E, F, E, E, T, T, E, F, E, F]), ([T, T, E, F, E, E, F, T, E, E, T, F, E, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5869 (And.intro z_7135 (And.intro z_7139 trivial)))

theorem z_7155 : le (tf [T, T, F, F, E, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, E, F, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7156 : le (tf [T, T, F, E, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, T, F, E, T, F] [([T, E, F, T, F, E, E, E, E, T, F, E, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F]), ([T, T, F, E, F, E, E, E, E, E, F, T, T, F], [T, T, F, F, E, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5486 (And.intro z_7155 trivial))

theorem z_7157 : le (tf [T, T, F, E, E, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, T, F, T, E, F] [([T, E, F, T, E, F, E, E, E, T, F, T, E, F], [T, F, E, T, E, F, E, E, E, T, F, T, E, F]), ([T, T, F, E, E, F, E, E, E, T, F, E, T, F], [T, T, F, E, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6974 (And.intro z_7156 trivial))

theorem z_7158 : le (tf [T, F, E, T, E, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, T, E, F, E, T, F] [([E, F, T, T, E, F, E, E, T, E, F, E, T, F], [E, F, T, T, F, E, E, E, T, E, F, E, T, F]), ([T, F, E, E, T, F, E, E, T, E, F, E, T, F], [T, F, E, F, T, E, E, E, T, E, F, E, T, F]), ([T, F, E, T, E, F, E, E, E, T, F, E, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5484 (And.intro z_4894 (And.intro z_5486 trivial)))

theorem z_7159 : le (tf [T, T, F, E, E, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, E, F, E, T, F] [([T, E, F, T, E, F, E, E, T, E, F, E, T, F], [T, F, E, T, E, F, E, E, T, E, F, E, T, F]), ([T, T, F, E, E, F, E, E, E, T, F, E, T, F], [T, T, F, E, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7158 (And.intro z_7156 trivial))

theorem z_7160 : le (tf [T, T, E, F, E, F, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, E, F, T, E, F] [([T, E, T, F, E, F, E, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, E, T, E, F, T, E, F]), ([T, T, E, F, E, F, E, E, E, T, F, T, E, F], [T, T, F, E, E, F, E, E, E, T, F, T, E, F]), ([T, T, E, F, E, F, E, E, T, E, F, E, T, F], [T, T, F, E, E, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6078 (And.intro z_7157 (And.intro z_7159 trivial)))

theorem z_7161 : le (tf [T, T, F, F, E, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, F, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7162 : le (tf [T, T, F, F, E, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, F, T, F, E, T] [([T, T, F, F, E, E, E, E, E, F, E, F, T, T], [T, T, F, F, E, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7161 trivial)

theorem z_7163 : le (tf [T, T, F, E, F, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, F, T, E] [([T, E, F, T, F, E, E, E, E, F, T, F, T, E], [T, F, E, T, F, E, E, E, E, F, T, F, T, E]), ([T, T, F, E, F, E, E, E, E, F, T, F, E, T], [T, T, F, F, E, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4608 (And.intro z_7162 trivial))

theorem z_7164 : le (tf [T, F, E, T, F, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, T, F, E, F, E, T] [([E, F, T, T, F, E, E, E, T, F, E, F, E, T], [F, E, T, T, F, E, E, E, T, F, E, F, E, T]), ([T, F, E, E, F, T, E, E, T, F, E, F, E, T], [T, F, E, F, E, T, E, E, T, F, E, F, E, T]), ([T, F, E, T, F, E, E, E, E, F, T, F, E, T], [T, F, E, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4594 (And.intro z_4657 (And.intro z_4378 trivial)))

theorem z_7165 : le (tf [T, T, F, E, F, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, T, F, E, F, E, T] [([T, E, F, T, F, E, E, E, T, F, E, F, E, T], [T, F, E, T, F, E, E, E, T, F, E, F, E, T]), ([T, T, F, E, F, E, E, E, E, F, T, F, E, T], [T, T, F, F, E, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7164 (And.intro z_7162 trivial))

theorem z_7166 : le (tf [T, T, E, F, F, E, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, F, E, F, T, E] [([T, E, T, F, F, E, E, E, T, F, E, F, T, E], [T, E, T, F, F, E, E, F, T, E, E, F, T, E]), ([T, T, E, F, F, E, E, E, E, F, T, F, T, E], [T, T, F, E, F, E, E, E, E, F, T, F, T, E]), ([T, T, E, F, F, E, E, E, T, F, E, F, E, T], [T, T, F, E, F, E, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5548 (And.intro z_7163 (And.intro z_7165 trivial)))

theorem z_7167 : le (tf [T, T, E, F, E, F, E, E, T, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, T, F, E, E] [([T, E, T, F, E, F, E, E, T, F, T, F, E, E], [T, E, T, F, F, E, E, E, T, F, T, F, E, E]), ([T, T, E, F, E, F, E, E, T, F, E, F, T, E], [T, T, E, F, F, E, E, E, T, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5549 (And.intro z_7166 trivial))

theorem z_7168 : le (tf [T, T, F, F, E, E, E, E, E, F, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, F, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7169 : le (tf [T, T, F, E, F, E, E, E, E, F, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, F, E, T] [([T, E, F, T, F, E, E, E, E, F, T, F, E, T], [T, F, E, T, F, E, E, E, E, F, T, F, E, T]), ([T, T, F, E, F, E, E, E, E, F, E, F, T, T], [T, T, F, F, E, E, E, E, E, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7118 (And.intro z_7168 trivial))

theorem z_7170 : le (tf [T, T, F, E, E, F, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, F, T, F, T, E] [([T, E, F, T, E, F, E, E, E, F, T, F, T, E], [T, E, F, T, F, E, E, E, E, F, T, F, T, E]), ([T, T, F, E, E, F, E, E, E, F, T, F, E, T], [T, T, F, E, F, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7119 (And.intro z_7169 trivial))

theorem z_7171 : le (tf [E, F, T, T, F, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, T, F, E, F, E, T] [([E, F, T, E, F, T, E, E, T, F, E, F, E, T], [E, F, T, F, E, T, E, E, T, F, E, F, E, T]), ([E, F, T, T, F, E, E, E, E, F, T, F, E, T], [E, F, T, T, F, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4992 (And.intro z_4500 trivial))

theorem z_7172 : le (tf [F, E, F, E, E, F, T, T, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, T, T, T, E, E, F, E, T] [([F, E, F, E, E, F, T, T, E, T, E, F, E, T], [F, E, F, E, E, F, T, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1800 trivial)

theorem z_7173 : le (tf [F, E, E, F, T, F, E, T, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, F, E, T, T, E, E, F, E, T] [([F, E, E, F, E, F, T, T, T, E, E, F, E, T], [F, E, F, E, E, F, T, T, T, E, E, F, E, T]), ([F, E, E, F, T, F, E, T, E, T, E, F, E, T], [F, E, E, F, T, F, E, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7172 (And.intro z_1801 trivial))

theorem z_7174 : le (tf [F, E, E, F, T, T, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, E, T, F, E, E, T] [([F, E, E, F, T, E, F, T, E, T, F, E, E, T], [F, E, E, F, T, F, E, T, E, T, F, E, E, T]), ([F, E, E, F, T, T, F, E, E, E, F, T, E, T], [F, E, F, E, T, T, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1801 (And.intro z_1931 trivial))

theorem z_7175 : le (tf [F, E, E, F, T, T, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, T, E, E, F, E, T] [([F, E, E, F, T, E, F, T, T, E, E, F, E, T], [F, E, E, F, T, F, E, T, T, E, E, F, E, T]), ([F, E, E, F, T, T, F, E, E, T, E, F, E, T], [F, E, E, F, T, T, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7173 (And.intro z_7174 trivial))

theorem z_7176 : le (tf [F, E, T, F, E, E, F, T, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, T, T, E, E, F, E, T] [([F, E, E, F, T, E, F, T, T, E, E, F, E, T], [F, E, E, F, T, F, E, T, T, E, E, F, E, T]), ([F, E, T, F, E, E, F, T, E, T, E, F, E, T], [F, E, T, F, E, E, F, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7173 (And.intro z_1803 trivial))

theorem z_7177 : le (tf [E, F, T, F, E, T, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, E, T, F, E, E, T] [([E, F, E, F, T, T, F, E, E, T, F, E, E, T], [F, E, E, F, T, T, F, E, E, T, F, E, E, T]), ([E, F, T, F, E, E, F, T, E, T, F, E, E, T], [F, E, T, F, E, E, F, T, E, T, F, E, E, T]), ([E, F, T, F, E, T, F, E, E, E, F, T, E, T], [F, E, T, F, E, T, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7174 (And.intro z_1803 (And.intro z_1933 trivial)))

theorem z_7178 : le (tf [E, F, T, F, E, T, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, T, E, E, F, E, T] [([E, F, E, F, T, T, F, E, T, E, E, F, E, T], [F, E, E, F, T, T, F, E, T, E, E, F, E, T]), ([E, F, T, F, E, E, F, T, T, E, E, F, E, T], [F, E, T, F, E, E, F, T, T, E, E, F, E, T]), ([E, F, T, F, E, T, F, E, E, T, E, F, E, T], [E, F, T, F, E, T, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7175 (And.intro z_7176 (And.intro z_7177 trivial)))

theorem z_7179 : le (tf [E, F, T, F, T, E, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, F, E, T, F, E, E, T] [([E, F, T, F, E, T, E, F, E, T, F, E, E, T], [E, F, T, F, E, T, F, E, E, T, F, E, E, T]), ([E, F, T, F, T, E, E, F, E, E, F, T, E, T], [F, E, T, F, T, E, E, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7177 (And.intro z_1935 trivial))

theorem z_7180 : le (tf [E, F, T, F, T, E, E, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, E, F, T, E, E, F, E, T] [([E, F, T, F, E, T, E, F, T, E, E, F, E, T], [E, F, T, F, E, T, F, E, T, E, E, F, E, T]), ([E, F, T, F, T, E, E, F, E, T, E, F, E, T], [E, F, T, F, T, E, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7178 (And.intro z_7179 trivial))

theorem z_7181 : le (tf [T, F, F, E, E, E, T, F, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, T, E, E, F, E, T] [([T, F, F, E, E, E, T, F, E, T, E, F, E, T], [T, F, F, E, E, F, T, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6090 trivial)

theorem z_7182 : le (tf [T, F, F, E, E, T, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, T, F, E, F, E, T] [([T, F, F, E, E, E, T, E, T, F, E, F, E, T], [T, F, F, E, E, E, T, F, T, E, E, F, E, T]), ([T, F, F, E, E, T, E, E, E, F, T, F, E, T], [T, F, F, E, E, T, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7181 (And.intro z_4522 trivial))

theorem z_7183 : le (tf [T, F, E, F, T, E, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, E, E, T, F, E, F, E, T] [([E, F, T, F, T, E, E, E, T, F, E, F, E, T], [E, F, T, F, T, E, E, F, T, E, E, F, E, T]), ([T, F, E, F, E, T, E, E, T, F, E, F, E, T], [T, F, F, E, E, T, E, E, T, F, E, F, E, T]), ([T, F, E, F, T, E, E, E, E, F, T, F, E, T], [T, F, F, E, T, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7180 (And.intro z_7182 (And.intro z_5655 trivial)))

theorem z_7184 : le (tf [T, F, E, T, E, F, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, T, F, E, F, E, T] [([E, F, T, T, E, F, E, E, T, F, E, F, E, T], [E, F, T, T, F, E, E, E, T, F, E, F, E, T]), ([T, F, E, E, T, F, E, E, T, F, E, F, E, T], [T, F, E, F, T, E, E, E, T, F, E, F, E, T]), ([T, F, E, T, E, F, E, E, E, F, T, F, E, T], [T, F, E, T, F, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7171 (And.intro z_7183 (And.intro z_7118 trivial)))

theorem z_7185 : le (tf [T, T, F, E, E, F, E, E, T, F, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, F, E, F, E, T] [([T, E, F, T, E, F, E, E, T, F, E, F, E, T], [T, F, E, T, E, F, E, E, T, F, E, F, E, T]), ([T, T, F, E, E, F, E, E, E, F, T, F, E, T], [T, T, F, E, F, E, E, E, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7184 (And.intro z_7169 trivial))

theorem z_7186 : le (tf [T, T, E, F, E, F, E, E, T, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, E, F, T, E] [([T, E, T, F, E, F, E, E, T, F, E, F, T, E], [T, E, T, F, F, E, E, E, T, F, E, F, T, E]), ([T, T, E, F, E, F, E, E, E, F, T, F, T, E], [T, T, F, E, E, F, E, E, E, F, T, F, T, E]), ([T, T, E, F, E, F, E, E, T, F, E, F, E, T], [T, T, F, E, E, F, E, E, T, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5673 (And.intro z_7170 (And.intro z_7185 trivial)))

theorem z_7187 : le (tf [F, E, T, T, E, F, E, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, E, F, T, T, F, E] [([F, E, T, E, T, F, E, E, E, F, T, T, F, E], [F, E, T, E, T, F, E, E, F, E, T, T, F, E]), ([F, E, T, T, E, F, E, E, E, F, T, E, F, T], [F, E, T, T, F, E, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_951 (And.intro z_2514 trivial))

theorem z_7188 : le (tf [T, F, E, T, E, F, E, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, F, T, T, F, E] [([E, F, T, T, E, F, E, E, E, F, T, T, F, E], [F, E, T, T, E, F, E, E, E, F, T, T, F, E]), ([T, F, E, E, T, F, E, E, E, F, T, T, F, E], [T, F, E, E, T, F, E, E, F, E, T, T, F, E]), ([T, F, E, T, E, F, E, E, E, F, T, E, F, T], [T, F, E, T, E, F, E, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7187 (And.intro z_4691 (And.intro z_4697 trivial)))

theorem z_7189 : le (tf [T, F, E, T, F, E, E, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, T, E, F, T] [([E, F, T, T, F, E, E, E, E, F, T, E, F, T], [F, E, T, T, F, E, E, E, E, F, T, E, F, T]), ([T, F, E, E, F, T, E, E, E, F, T, E, F, T], [T, F, E, E, F, T, E, E, F, E, T, E, F, T]), ([T, F, E, T, F, E, E, E, E, F, E, T, F, T], [T, F, E, T, F, E, E, E, F, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2514 (And.intro z_4647 (And.intro z_4696 trivial)))

theorem z_7190 : le (tf [T, T, F, F, E, E, E, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, E, F, E, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7191 : le (tf [T, T, F, E, F, E, E, E, E, F, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, E, F, T] [([T, E, F, T, F, E, E, E, E, F, T, E, F, T], [T, F, E, T, F, E, E, E, E, F, T, E, F, T]), ([T, T, F, E, F, E, E, E, E, F, E, T, F, T], [T, T, F, F, E, E, E, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7189 (And.intro z_7190 trivial))

theorem z_7192 : le (tf [T, T, F, E, E, F, E, E, E, F, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, F, T, T, F, E] [([T, E, F, T, E, F, E, E, E, F, T, T, F, E], [T, F, E, T, E, F, E, E, E, F, T, T, F, E]), ([T, T, F, E, E, F, E, E, E, F, T, E, F, T], [T, T, F, E, F, E, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7188 (And.intro z_7191 trivial))

theorem z_7193 : le (tf [T, F, E, T, E, F, E, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, T, F, E, E, F, T] [([E, F, T, T, E, F, E, E, T, F, E, E, F, T], [F, E, T, T, E, F, E, E, T, F, E, E, F, T]), ([T, F, E, E, T, F, E, E, T, F, E, E, F, T], [T, F, E, E, T, F, E, E, T, F, E, F, E, T]), ([T, F, E, T, E, F, E, E, E, F, T, E, F, T], [T, F, E, T, F, E, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2518 (And.intro z_4666 (And.intro z_7189 trivial)))

theorem z_7194 : le (tf [T, T, F, E, E, F, E, E, T, F, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, F, E, E, F, T] [([T, E, F, T, E, F, E, E, T, F, E, E, F, T], [T, F, E, T, E, F, E, E, T, F, E, E, F, T]), ([T, T, F, E, E, F, E, E, E, F, T, E, F, T], [T, T, F, E, F, E, E, E, E, F, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7193 (And.intro z_7191 trivial))

theorem z_7195 : le (tf [T, T, E, F, E, F, E, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, E, T, F, E] [([T, E, T, F, E, F, E, E, T, F, E, T, F, E], [T, E, T, F, F, E, E, E, T, F, E, T, F, E]), ([T, T, E, F, E, F, E, E, E, F, T, T, F, E], [T, T, F, E, E, F, E, E, E, F, T, T, F, E]), ([T, T, E, F, E, F, E, E, T, F, E, E, F, T], [T, T, F, E, E, F, E, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5825 (And.intro z_7192 (And.intro z_7194 trivial)))

theorem z_7196 : le (tf [T, T, F, E, E, F, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, F, T, T, E, F] [([T, E, F, T, E, F, E, E, E, F, T, T, E, F], [T, E, F, T, E, F, E, E, F, E, T, T, E, F]), ([T, T, F, E, E, F, E, E, E, F, T, E, T, F], [T, T, F, E, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4776 (And.intro z_7121 trivial))

theorem z_7197 : le (tf [T, T, E, F, E, F, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, E, T, E, F] [([T, E, T, F, E, F, E, E, T, F, E, T, E, F], [T, E, T, F, F, E, E, E, T, F, E, T, E, F]), ([T, T, E, F, E, F, E, E, E, F, T, T, E, F], [T, T, F, E, E, F, E, E, E, F, T, T, E, F]), ([T, T, E, F, E, F, E, E, T, F, E, E, T, F], [T, T, E, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5835 (And.intro z_7196 (And.intro z_7122 trivial)))

theorem z_7198 : le (tf [T, T, F, E, E, F, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, T, E, F, E, E, T, F] [([T, E, F, T, E, F, E, T, E, F, E, E, T, F], [T, F, E, T, E, F, E, T, E, F, E, E, T, F]), ([T, T, F, E, E, F, E, E, T, F, E, E, T, F], [T, T, F, E, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4610 (And.intro z_7105 trivial))

theorem z_7199 : le (tf [T, T, E, F, E, F, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, F, E, T, E, F] [([T, E, T, F, E, F, E, T, E, F, E, T, E, F], [T, E, T, F, F, E, E, T, E, F, E, T, E, F]), ([T, T, E, F, E, F, E, E, T, F, E, T, E, F], [T, T, E, F, F, E, E, E, T, F, E, T, E, F]), ([T, T, E, F, E, F, E, T, E, F, E, E, T, F], [T, T, F, E, E, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5738 (And.intro z_7106 (And.intro z_7198 trivial)))

theorem z_7200 : le (tf [E, T, F, T, F, E, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, F, T, E, E, T, F] [([E, T, F, E, F, T, E, E, F, T, E, E, T, F], [E, T, F, F, E, T, E, E, F, T, E, E, T, F]), ([E, T, F, T, F, E, E, E, F, E, T, E, T, F], [E, T, F, T, F, E, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6218 (And.intro z_1967 trivial))

theorem z_7201 : le (tf [E, T, F, T, F, E, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, T, E, F, E, T, F] [([E, T, F, E, F, T, E, E, T, E, F, E, T, F], [E, T, F, F, E, T, E, E, T, E, F, E, T, F]), ([E, T, F, T, F, E, E, E, E, T, F, E, T, F], [E, T, F, T, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6219 (And.intro z_7200 trivial))

theorem z_7202 : le (tf [T, E, F, T, F, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, E, F, E, T, T, F] [([E, T, F, T, F, E, E, E, E, F, E, T, T, F], [E, T, F, T, F, E, E, E, F, E, E, T, T, F]), ([T, E, F, E, F, T, E, E, E, F, E, T, T, F], [T, E, F, E, F, T, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6614 (And.intro z_6497 trivial))

theorem z_7203 : le (tf [T, E, F, T, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, E, T, F, E, T, F] [([E, T, F, T, F, E, E, E, E, T, F, E, T, F], [E, T, F, T, F, E, E, E, F, T, E, E, T, F]), ([T, E, F, E, F, T, E, E, E, T, F, E, T, F], [T, E, F, E, F, T, E, E, F, T, E, E, T, F]), ([T, E, F, T, F, E, E, E, E, E, F, T, T, F], [T, E, F, T, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7200 (And.intro z_6529 (And.intro z_7202 trivial)))

theorem z_7204 : le (tf [T, E, F, T, F, E, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, F, E, E, E, T, E, E, F, T, F] [([E, T, F, T, F, E, E, E, T, E, E, F, T, F], [E, T, F, T, F, E, E, E, T, E, F, E, T, F]), ([T, E, F, E, F, T, E, E, T, E, E, F, T, F], [T, E, F, E, F, T, E, E, T, E, F, E, T, F]), ([T, E, F, T, F, E, E, E, E, T, E, F, T, F], [T, E, F, T, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7201 (And.intro z_6530 (And.intro z_7203 trivial)))

theorem z_7205 : le (tf [T, T, F, E, F, E, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, T, E, F, T, F] [([T, E, F, T, F, E, E, E, E, T, E, F, T, F], [T, E, F, T, F, E, E, E, E, T, F, E, T, F]), ([T, T, F, E, F, E, E, E, E, E, T, F, T, F], [T, T, F, E, F, E, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7203 (And.intro z_7121 trivial))

theorem z_7206 : le (tf [T, T, F, E, E, F, E, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, E, E, F, T, F] [([T, E, F, T, E, F, E, E, T, E, E, F, T, F], [T, E, F, T, F, E, E, E, T, E, E, F, T, F]), ([T, T, F, E, E, F, E, E, E, T, E, F, T, F], [T, T, F, E, F, E, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7204 (And.intro z_7205 trivial))

theorem z_7207 : le (tf [T, T, E, F, E, F, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, E, E, F, T, F] [([T, E, T, F, E, F, E, T, E, E, E, F, T, F], [T, E, T, F, F, E, E, T, E, E, E, F, T, F]), ([T, T, E, F, E, F, E, E, T, E, E, F, T, F], [T, T, F, E, E, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6106 (And.intro z_7206 trivial))

theorem z_7208 : le (tf [T, T, F, E, E, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, F, E, E, F, E, E, T, F] [([T, E, F, T, E, T, F, E, E, F, E, E, T, F], [T, F, E, T, E, T, F, E, E, F, E, E, T, F]), ([T, T, F, E, E, E, F, T, E, F, E, E, T, F], [T, T, F, E, E, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4611 (And.intro z_7198 trivial))

theorem z_7209 : le (tf [T, T, E, F, E, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, F, E, T, E, F] [([T, E, T, F, E, T, F, E, E, F, E, T, E, F], [T, E, T, F, F, T, E, E, E, F, E, T, E, F]), ([T, T, E, F, E, E, F, T, E, F, E, T, E, F], [T, T, E, F, E, F, E, T, E, F, E, T, E, F]), ([T, T, E, F, E, T, F, E, E, F, E, E, T, F], [T, T, F, E, E, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5746 (And.intro z_7199 (And.intro z_7208 trivial)))

theorem z_7210 : le (tf [T, T, E, F, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, E, E, F, T, F] [([T, E, T, F, E, T, F, E, E, E, E, F, T, F], [T, E, T, F, F, T, E, E, E, E, E, F, T, F]), ([T, T, E, F, E, E, F, T, E, E, E, F, T, F], [T, T, E, F, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6114 (And.intro z_7207 trivial))

theorem z_7211 : le (tf [T, T, E, F, F, E, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, E, T, T, E, F, F] [([T, E, T, F, F, E, E, E, E, T, T, E, F, F], [T, E, T, F, F, E, E, E, E, T, T, F, E, F]), ([T, T, E, F, F, E, E, E, E, T, E, T, F, F], [T, T, F, E, F, E, E, E, E, T, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6130 (And.intro z_7009 trivial))

theorem z_7212 : le (tf [T, T, E, F, E, F, E, E, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, E, T, E, F, F] [([T, E, T, F, E, F, E, E, T, E, T, E, F, F], [T, E, T, F, E, F, E, E, T, E, T, F, E, F]), ([T, T, E, F, E, F, E, E, E, T, T, E, F, F], [T, T, E, F, F, E, E, E, E, T, T, E, F, F]), ([T, T, E, F, E, F, E, E, T, E, E, T, F, F], [T, T, F, E, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6131 (And.intro z_7211 (And.intro z_7010 trivial)))

theorem z_7213 : le (tf [T, T, E, F, E, E, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, T, T, E, E, F, F] [([T, E, T, F, E, E, F, E, T, T, E, E, F, F], [T, E, T, F, E, E, F, E, T, T, E, F, E, F]), ([T, T, E, F, E, E, F, E, T, E, T, E, F, F], [T, T, E, F, E, F, E, E, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6132 (And.intro z_7212 trivial))

theorem z_7214 : le (tf [T, T, E, F, F, E, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, T, E, E, E, E, T, F, F] [([T, E, T, F, F, E, T, E, E, E, E, T, F, F], [T, E, T, F, F, E, T, E, E, E, F, T, E, F]), ([T, T, E, F, F, E, E, T, E, E, E, T, F, F], [T, T, E, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6040 (And.intro z_7110 trivial))

theorem z_7215 : le (tf [T, T, E, F, E, F, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, E, T, E, F, F] [([T, E, T, F, E, F, T, E, E, E, T, E, F, F], [T, E, T, F, E, F, T, E, E, E, T, F, E, F]), ([T, T, E, F, E, F, E, T, E, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, E, T, F, E, F]), ([T, T, E, F, E, F, T, E, E, E, E, T, F, F], [T, T, E, F, F, E, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6142 (And.intro z_7139 (And.intro z_7214 trivial)))

theorem z_7216 : le (tf [T, T, E, F, E, E, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, T, E, E, F, F] [([T, E, T, F, E, E, T, F, E, T, E, E, F, F], [T, E, T, F, E, E, T, F, E, T, E, F, E, F]), ([T, T, E, F, E, E, E, F, T, T, E, E, F, F], [T, T, E, F, E, E, F, E, T, T, E, E, F, F]), ([T, T, E, F, E, E, T, F, E, E, T, E, F, F], [T, T, E, F, E, F, T, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6143 (And.intro z_7213 (And.intro z_7215 trivial)))

theorem z_7217 : le (tf [T, T, E, F, E, E, F, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, E, T, E, F, F] [([T, E, T, F, E, E, F, T, E, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F]), ([T, T, E, F, E, E, F, E, T, E, T, E, F, F], [T, T, E, F, E, F, E, E, T, E, T, E, F, F]), ([T, T, E, F, E, E, F, T, E, E, E, T, F, F], [T, T, F, E, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6150 (And.intro z_7212 (And.intro z_7011 trivial)))

theorem z_7218 : le (tf [T, T, E, F, E, E, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, F, E, T, E, F, F] [([T, E, T, F, E, E, T, E, F, E, T, E, F, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F]), ([T, T, E, F, E, E, E, T, F, E, T, E, F, F], [T, T, E, F, E, E, F, T, E, E, T, E, F, F]), ([T, T, E, F, E, E, T, E, F, E, E, T, F, F], [T, T, F, E, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6151 (And.intro z_7217 (And.intro z_7012 trivial)))

theorem z_7219 : le (tf [T, T, E, F, E, T, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, E, F, T, E, F, F] [([T, E, T, F, E, T, E, E, E, F, T, E, F, F], [T, E, T, F, E, T, E, E, E, F, T, F, E, F]), ([T, T, E, F, E, E, T, E, E, F, T, E, F, F], [T, T, E, F, E, E, T, E, F, E, T, E, F, F]), ([T, T, E, F, E, T, E, E, E, F, E, T, F, F], [T, T, F, E, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6152 (And.intro z_7218 (And.intro z_7013 trivial)))

theorem z_7220 : le (tf [E, T, T, F, F, E, E, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, E, T, T, F, E, F] [([E, T, T, F, F, E, E, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6213 trivial)

theorem z_7221 : le (tf [E, T, T, F, F, E, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, F, T, E, T, E, F] [([E, T, T, F, F, E, E, E, F, E, T, T, E, F], [E, T, T, F, F, E, E, E, F, E, T, T, F, E]), ([E, T, T, F, F, E, E, E, F, T, E, E, T, F], [E, T, T, F, F, E, E, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2953 (And.intro z_2919 trivial))

theorem z_7222 : le (tf [T, E, T, F, F, E, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, T, F, T, E, F] [([E, T, T, F, F, E, E, E, E, T, F, T, E, F], [E, T, T, F, F, E, E, E, F, T, E, T, E, F]), ([T, E, T, F, F, E, E, E, E, T, F, E, T, F], [T, E, T, F, F, E, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7221 (And.intro z_6104 trivial))

theorem z_7223 : le (tf [T, E, T, F, F, E, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, T, T, E, F, F] [([E, T, T, F, F, E, E, E, E, T, T, E, F, F], [E, T, T, F, F, E, E, E, E, T, T, F, E, F]), ([T, E, T, F, F, E, E, E, E, T, E, T, F, F], [T, E, T, F, F, E, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7220 (And.intro z_7222 trivial))

theorem z_7224 : le (tf [T, T, F, E, F, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, E, F, T, T, F] [([T, E, F, T, F, E, E, E, E, E, F, T, T, F], [T, E, F, T, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7202 trivial)

theorem z_7225 : le (tf [T, T, F, E, E, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, T, F, E, T, F] [([T, E, F, T, E, F, E, E, E, T, F, E, T, F], [T, E, F, T, F, E, E, E, E, T, F, E, T, F]), ([T, T, F, E, E, F, E, E, E, E, F, T, T, F], [T, T, F, E, F, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7203 (And.intro z_7224 trivial))

theorem z_7226 : le (tf [T, T, E, F, E, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, E, T, F, T, E, F] [([T, E, T, F, E, F, E, E, E, T, F, T, E, F], [T, E, T, F, F, E, E, E, E, T, F, T, E, F]), ([T, T, E, F, E, F, E, E, E, T, F, E, T, F], [T, T, F, E, E, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7222 (And.intro z_7225 trivial))

theorem z_7227 : le (tf [T, T, E, F, E, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, E, T, T, E, F, F] [([T, E, T, F, E, F, E, E, E, T, T, E, F, F], [T, E, T, F, F, E, E, E, E, T, T, E, F, F]), ([T, T, E, F, E, F, E, E, E, T, E, T, F, F], [T, T, E, F, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7223 (And.intro z_7226 trivial))

theorem z_7228 : le (tf [E, T, T, F, F, E, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, F, T, E, F] [([E, T, T, F, F, E, E, E, E, T, F, T, E, F], [E, T, T, F, F, E, E, E, F, T, E, T, E, F]), ([E, T, T, F, F, E, E, E, T, E, F, E, T, F], [E, T, T, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7221 (And.intro z_6099 trivial))

theorem z_7229 : le (tf [T, E, T, F, F, E, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, T, E, E, T, F, F] [([E, T, T, F, F, E, E, E, T, E, E, T, F, F], [E, T, T, F, F, E, E, E, T, E, F, T, E, F]), ([T, E, T, F, F, E, E, E, E, T, E, T, F, F], [T, E, T, F, F, E, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7228 (And.intro z_7222 trivial))

theorem z_7230 : le (tf [T, T, E, F, E, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, E, E, T, F, F] [([T, E, T, F, E, F, E, E, T, E, E, T, F, F], [T, E, T, F, F, E, E, E, T, E, E, T, F, F]), ([T, T, E, F, E, F, E, E, E, T, E, T, F, F], [T, T, E, F, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7229 (And.intro z_7226 trivial))

theorem z_7231 : le (tf [T, T, E, F, E, F, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, E, E, F, T, F] [([T, E, T, F, E, F, T, E, E, E, E, F, T, F], [T, F, T, E, E, F, T, E, E, E, E, F, T, F]), ([T, T, E, F, E, F, E, T, E, E, E, F, T, F], [T, T, F, E, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6141 (And.intro z_7138 trivial))

theorem z_7232 : le (tf [E, T, T, F, F, E, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, F, T, E, F] [([E, T, T, F, F, E, E, T, E, E, F, T, E, F], [E, T, T, F, F, E, E, T, E, E, F, T, F, E]), ([E, T, T, F, F, E, T, E, E, E, F, E, T, F], [E, T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2958 (And.intro z_6111 trivial))

theorem z_7233 : le (tf [T, E, T, F, F, E, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, T, E, E, E, E, T, F, F] [([E, T, T, F, F, E, T, E, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, E, F, T, E, F]), ([T, E, T, F, F, E, E, T, E, E, E, T, F, F], [T, E, T, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7232 (And.intro z_5838 trivial))

theorem z_7234 : le (tf [T, T, E, F, E, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, E, E, T, F, F] [([T, E, T, F, E, F, T, E, E, E, E, T, F, F], [T, E, T, F, F, E, T, E, E, E, E, T, F, F]), ([T, T, E, F, E, F, E, T, E, E, E, T, F, F], [T, T, E, F, E, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7233 (And.intro z_7126 trivial))

theorem z_7235 : le (tf [T, T, E, F, E, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, F, E, E, T, F, F] [([T, E, T, F, E, T, E, E, F, E, E, T, F, F], [T, E, T, F, E, T, E, F, E, E, E, T, F, F]), ([T, T, E, F, E, E, T, E, F, E, E, T, F, F], [T, T, F, E, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6999 (And.intro z_7012 trivial))

theorem z_7236 : le (tf [T, T, E, F, E, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, E, E, T, F, F] [([T, E, T, F, E, E, T, F, E, E, E, T, F, F], [T, E, T, F, E, F, T, E, E, E, E, T, F, F]), ([T, T, E, F, E, E, E, F, T, E, E, T, F, F], [T, T, F, E, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6998 (And.intro z_6926 trivial))

theorem z_7237 : le (tf [E, T, T, F, F, E, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, E, T, F, F] [([E, T, T, F, F, E, E, E, T, E, E, T, F, F], [E, T, T, F, F, E, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7228 trivial)

theorem z_7238 : le (tf [T, E, T, F, E, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, E, E, E, T, F, F] [([E, T, T, F, E, F, E, T, E, E, E, T, F, F], [E, T, T, F, F, E, E, T, E, E, E, T, F, F]), ([T, E, E, F, T, F, E, T, E, E, E, T, F, F], [T, E, E, F, T, F, E, T, E, E, F, T, E, F]), ([T, E, T, F, E, F, E, E, T, E, E, T, F, F], [T, E, T, F, F, E, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7237 (And.intro z_5972 (And.intro z_7229 trivial)))

theorem z_7239 : le (tf [T, T, E, F, E, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, E, E, T, F, F] [([T, E, T, F, E, E, F, T, E, E, E, T, F, F], [T, E, T, F, E, F, E, T, E, E, E, T, F, F]), ([T, T, E, F, E, E, F, E, T, E, E, T, F, F], [T, T, E, F, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7238 (And.intro z_7230 trivial))

theorem z_7240 : le (tf [E, F, E, T, T, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, E, E, T, F, F] [([E, F, E, T, T, F, E, T, E, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5912 trivial)

theorem z_7241 : le (tf [E, T, F, E, T, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, E, E, T, F, F] [([E, E, F, T, T, F, T, E, E, E, E, T, F, F], [E, F, E, T, T, F, T, E, E, E, E, T, F, F]), ([E, T, F, E, T, F, E, T, E, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7240 (And.intro z_5923 trivial))

theorem z_7242 : le (tf [E, T, T, F, E, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, E, E, E, T, F, F] [([E, T, E, F, T, F, T, E, E, E, E, T, F, F], [E, T, F, E, T, F, T, E, E, E, E, T, F, F]), ([E, T, T, F, E, F, E, T, E, E, E, T, F, F], [E, T, T, F, F, E, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7241 (And.intro z_7237 trivial))

theorem z_7243 : le (tf [F, E, E, E, T, F, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, E, E, T, T, E, F] [([F, E, E, E, T, F, E, F, T, E, T, T, E, F], [F, E, E, F, T, E, E, F, T, E, T, T, E, F]), ([F, E, E, E, T, F, T, F, E, E, T, E, T, F], [F, E, E, E, T, F, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4720 (And.intro z_5914 trivial))

theorem z_7244 : le (tf [F, E, E, E, T, F, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, F, T, E, T, E, F] [([F, E, E, E, T, F, E, T, F, T, E, T, E, F], [F, E, E, E, T, F, E, T, F, T, E, T, F, E]), ([F, E, E, E, T, F, T, E, F, E, T, T, E, F], [F, E, E, E, T, F, T, F, E, E, T, T, E, F]), ([F, E, E, E, T, F, T, E, F, T, E, E, T, F], [F, E, E, E, T, F, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_181 (And.intro z_7243 (And.intro z_5915 trivial)))

theorem z_7245 : le (tf [F, E, E, E, T, F, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, E, F, T, E, F] [([F, E, E, E, T, F, E, T, T, E, F, T, E, F], [F, E, E, E, T, F, E, T, T, E, F, T, F, E]), ([F, E, E, E, T, F, T, E, E, T, F, T, E, F], [F, E, E, E, T, F, T, E, F, T, E, T, E, F]), ([F, E, E, E, T, F, T, E, T, E, F, E, T, F], [F, E, E, E, T, F, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_185 (And.intro z_7244 (And.intro z_6372 trivial)))

theorem z_7246 : le (tf [F, E, F, E, E, E, T, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, E, T, F, T, E, F] [([F, E, F, E, E, E, T, E, T, T, F, T, E, F], [F, E, F, E, E, E, T, E, T, T, F, T, F, E]), ([F, E, F, E, E, E, T, T, E, T, F, E, T, F], [F, E, F, E, E, E, T, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_149 (And.intro z_6224 trivial))

theorem z_7247 : le (tf [F, E, F, E, E, E, T, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, E, E, T, F, F] [([F, E, F, E, E, E, T, T, E, T, E, T, F, F], [F, E, F, E, E, E, T, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7246 trivial)

theorem z_7248 : le (tf [F, E, E, F, E, T, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, T, F, T, E, F] [([F, E, E, F, E, E, T, T, E, T, F, T, E, F], [F, E, F, E, E, E, T, T, E, T, F, T, E, F]), ([F, E, E, F, E, T, E, E, T, T, F, T, E, F], [F, E, E, F, E, T, E, E, T, T, F, T, F, E]), ([F, E, E, F, E, T, E, T, E, T, F, E, T, F], [F, E, E, F, E, T, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7246 (And.intro z_2541 (And.intro z_6226 trivial)))

theorem z_7249 : le (tf [F, E, E, F, E, T, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, E, E, T, F, F] [([F, E, E, F, E, E, T, T, T, E, E, T, F, F], [F, E, F, E, E, E, T, T, T, E, E, T, F, F]), ([F, E, E, F, E, T, E, T, E, T, E, T, F, F], [F, E, E, F, E, T, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7247 (And.intro z_7248 trivial))

theorem z_7250 : le (tf [F, E, E, T, F, E, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, T, F, T, E, F] [([F, E, E, E, F, T, E, T, E, T, F, T, E, F], [F, E, E, F, E, T, E, T, E, T, F, T, E, F]), ([F, E, E, T, F, E, E, E, T, T, F, T, E, F], [F, E, E, T, F, E, E, E, T, T, F, T, F, E]), ([F, E, E, T, F, E, E, T, E, T, F, E, T, F], [F, E, E, T, F, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7248 (And.intro z_2544 (And.intro z_6239 trivial)))

theorem z_7251 : le (tf [F, E, E, T, F, E, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, E, E, T, F, F] [([F, E, E, E, F, T, E, T, T, E, E, T, F, F], [F, E, E, F, E, T, E, T, T, E, E, T, F, F]), ([F, E, E, T, F, E, E, T, E, T, E, T, F, F], [F, E, E, T, F, E, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7249 (And.intro z_7250 trivial))

theorem z_7252 : le (tf [F, E, E, T, E, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, T, F, T, E, F] [([F, E, E, E, T, F, T, E, E, T, F, T, E, F], [F, E, E, E, T, F, T, E, F, T, E, T, E, F]), ([F, E, E, T, E, F, E, T, E, T, F, T, E, F], [F, E, E, T, F, E, E, T, E, T, F, T, E, F]), ([F, E, E, T, E, F, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7244 (And.intro z_7250 (And.intro z_6245 trivial)))

theorem z_7253 : le (tf [F, E, E, T, E, F, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, E, E, T, F, F] [([F, E, E, E, T, F, T, E, T, E, E, T, F, F], [F, E, E, E, T, F, T, E, T, E, F, T, E, F]), ([F, E, E, T, E, F, E, T, T, E, E, T, F, F], [F, E, E, T, F, E, E, T, T, E, E, T, F, F]), ([F, E, E, T, E, F, T, E, E, T, E, T, F, F], [F, E, E, T, E, F, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7245 (And.intro z_7251 (And.intro z_7252 trivial)))

theorem z_7254 : le (tf [E, F, E, T, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, E, T, F, T, E, F] [([E, F, E, T, E, F, T, E, E, T, F, T, E, F], [F, E, E, T, E, F, T, E, E, T, F, T, E, F]), ([E, F, E, T, T, F, E, E, E, T, F, E, T, F], [F, E, E, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7252 (And.intro z_6360 trivial))

theorem z_7255 : le (tf [E, F, E, T, T, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, E, E, T, F, F] [([E, F, E, T, E, F, T, E, T, E, E, T, F, F], [F, E, E, T, E, F, T, E, T, E, E, T, F, F]), ([E, F, E, T, T, F, E, E, E, T, E, T, F, F], [E, F, E, T, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7253 (And.intro z_7254 trivial))

theorem z_7256 : le (tf [F, E, E, E, F, T, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, E, T, F, T, E, F] [([F, E, E, E, F, T, E, T, E, T, F, T, E, F], [F, E, E, F, E, T, E, T, E, T, F, T, E, F]), ([F, E, E, E, F, T, T, E, E, T, F, E, T, F], [F, E, E, F, E, T, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7248 (And.intro z_6237 trivial))

theorem z_7257 : le (tf [F, E, E, E, F, T, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, E, E, T, F, F] [([F, E, E, E, F, T, E, T, T, E, E, T, F, F], [F, E, E, F, E, T, E, T, T, E, E, T, F, F]), ([F, E, E, E, F, T, T, E, E, T, E, T, F, F], [F, E, E, E, F, T, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7249 (And.intro z_7256 trivial))

theorem z_7258 : le (tf [E, F, E, T, F, E, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, E, T, F, T, E, F] [([E, F, E, E, F, T, T, E, E, T, F, T, E, F], [F, E, E, E, F, T, T, E, E, T, F, T, E, F]), ([E, F, E, T, F, E, E, T, E, T, F, T, E, F], [F, E, E, T, F, E, E, T, E, T, F, T, E, F]), ([E, F, E, T, F, E, T, E, E, T, F, E, T, F], [F, E, E, T, F, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7256 (And.intro z_7250 (And.intro z_6245 trivial)))

theorem z_7259 : le (tf [E, F, E, T, F, E, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, E, E, T, F, F] [([E, F, E, E, F, T, T, E, T, E, E, T, F, F], [F, E, E, E, F, T, T, E, T, E, E, T, F, F]), ([E, F, E, T, F, E, E, T, T, E, E, T, F, F], [F, E, E, T, F, E, E, T, T, E, E, T, F, F]), ([E, F, E, T, F, E, T, E, E, T, E, T, F, F], [E, F, E, T, F, E, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7257 (And.intro z_7251 (And.intro z_7258 trivial)))

theorem z_7260 : le (tf [E, T, F, F, E, E, E, E, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, T, F, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7261 : le (tf [E, T, F, F, E, E, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, T, T, F, T, F, E] [([E, T, F, F, E, E, E, E, T, T, F, E, F, T], [E, T, F, F, E, E, E, E, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7260 trivial)

theorem z_7262 : le (tf [E, T, F, F, E, E, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, E, T, F, T, E, F] [([E, T, F, F, E, E, E, E, T, T, F, T, E, F], [E, T, F, F, E, E, E, E, T, T, F, T, F, E]), ([E, T, F, F, E, E, E, T, E, T, F, E, T, F], [E, T, F, F, E, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7261 (And.intro z_6387 trivial))

theorem z_7263 : le (tf [E, T, F, F, E, E, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, E, E, T, F, F] [([E, T, F, F, E, E, E, T, E, T, E, T, F, F], [E, T, F, F, E, E, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7262 trivial)

theorem z_7264 : le (tf [E, T, F, E, F, E, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, E, T, F, T, E, F] [([E, E, F, T, F, E, T, E, E, T, F, T, E, F], [E, F, E, T, F, E, T, E, E, T, F, T, E, F]), ([E, T, F, E, F, E, E, T, E, T, F, T, E, F], [E, T, F, F, E, E, E, T, E, T, F, T, E, F]), ([E, T, F, E, F, E, T, E, E, T, F, E, T, F], [E, T, F, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7258 (And.intro z_7262 (And.intro z_6392 trivial)))

theorem z_7265 : le (tf [E, T, F, E, F, E, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, E, E, T, F, F] [([E, E, F, T, F, E, T, E, T, E, E, T, F, F], [E, F, E, T, F, E, T, E, T, E, E, T, F, F]), ([E, T, F, E, F, E, E, T, T, E, E, T, F, F], [E, T, F, F, E, E, E, T, T, E, E, T, F, F]), ([E, T, F, E, F, E, T, E, E, T, E, T, F, F], [E, T, F, E, F, E, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7259 (And.intro z_7263 (And.intro z_7264 trivial)))

theorem z_7266 : le (tf [E, T, F, E, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, T, F, T, E, F] [([E, E, F, T, T, F, E, E, E, T, F, T, E, F], [E, F, E, T, T, F, E, E, E, T, F, T, E, F]), ([E, T, F, E, E, F, T, E, E, T, F, T, E, F], [E, T, F, E, F, E, T, E, E, T, F, T, E, F]), ([E, T, F, E, T, F, E, E, E, T, F, E, T, F], [E, T, F, F, T, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7254 (And.intro z_7264 (And.intro z_6222 trivial)))

theorem z_7267 : le (tf [E, T, F, E, T, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, E, E, T, F, F] [([E, E, F, T, T, F, E, E, T, E, E, T, F, F], [E, F, E, T, T, F, E, E, T, E, E, T, F, F]), ([E, T, F, E, E, F, T, E, T, E, E, T, F, F], [E, T, F, E, F, E, T, E, T, E, E, T, F, F]), ([E, T, F, E, T, F, E, E, E, T, E, T, F, F], [E, T, F, E, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7255 (And.intro z_7265 (And.intro z_7266 trivial)))

theorem z_7268 : le (tf [F, T, E, F, E, E, E, F, T, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, F, T, E, T, T, E, F] [([F, E, T, F, E, E, E, F, T, E, T, T, E, F], [F, E, T, F, E, E, F, E, T, E, T, T, E, F]), ([F, T, E, F, E, E, E, F, E, T, T, T, E, F], [F, T, E, F, E, E, E, F, E, T, T, T, F, E]), ([F, T, E, F, E, E, E, F, T, E, T, E, T, F], [F, T, E, F, E, E, E, F, T, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4730 (And.intro z_2423 (And.intro z_1821 trivial)))

theorem z_7269 : le (tf [E, T, F, F, E, E, T, F, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, F, E, E, T, T, E, F] [([E, T, F, F, E, E, E, F, T, E, T, T, E, F], [F, T, E, F, E, E, E, F, T, E, T, T, E, F]), ([E, T, F, F, E, E, T, F, E, E, T, E, T, F], [E, T, F, F, E, E, T, F, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7268 (And.intro z_1849 trivial))

theorem z_7270 : le (tf [E, T, F, F, E, E, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, F, T, E, T, E, F] [([E, T, F, F, E, E, E, T, F, T, E, T, E, F], [E, T, F, F, E, E, E, T, F, T, E, T, F, E]), ([E, T, F, F, E, E, T, E, F, E, T, T, E, F], [E, T, F, F, E, E, T, F, E, E, T, T, E, F]), ([E, T, F, F, E, E, T, E, F, T, E, E, T, F], [E, T, F, F, E, E, T, E, F, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2391 (And.intro z_7269 (And.intro z_1853 trivial)))

theorem z_7271 : le (tf [E, T, F, F, E, E, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, T, E, F, T, E, F] [([E, T, F, F, E, E, E, T, T, E, F, T, E, F], [E, T, F, F, E, E, E, T, T, E, F, T, F, E]), ([E, T, F, F, E, E, T, E, E, T, F, T, E, F], [E, T, F, F, E, E, T, E, F, T, E, T, E, F]), ([E, T, F, F, E, E, T, E, T, E, F, E, T, F], [E, T, F, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 (And.intro z_7270 (And.intro z_5893 trivial)))

theorem z_7272 : le (tf [E, T, F, F, E, T, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, E, T, F, T, E, F] [([E, T, F, F, E, E, T, E, E, T, F, T, E, F], [E, T, F, F, E, E, T, E, F, T, E, T, E, F]), ([E, T, F, F, E, T, E, E, E, T, F, E, T, F], [E, T, F, F, E, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7270 (And.intro z_6218 trivial))

theorem z_7273 : le (tf [E, T, F, F, E, T, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, T, E, E, T, F, F] [([E, T, F, F, E, E, T, E, T, E, E, T, F, F], [E, T, F, F, E, E, T, E, T, E, F, T, E, F]), ([E, T, F, F, E, T, E, E, E, T, E, T, F, F], [E, T, F, F, E, T, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7271 (And.intro z_7272 trivial))

theorem z_7274 : le (tf [F, E, E, F, E, T, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, T, E, T, E, F] [([F, E, E, F, E, T, E, T, F, T, E, T, E, F], [F, E, E, F, E, T, E, T, F, T, E, T, F, E]), ([F, E, E, F, E, T, T, E, F, E, T, T, E, F], [F, E, E, F, E, T, T, F, E, E, T, T, E, F]), ([F, E, E, F, E, T, T, E, F, T, E, E, T, F], [F, E, E, F, E, T, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 (And.intro z_4718 (And.intro z_5055 trivial)))

theorem z_7275 : le (tf [F, E, E, F, E, T, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, E, F, T, E, F] [([F, E, E, F, E, T, E, T, T, E, F, T, E, F], [F, E, E, F, E, T, E, T, T, F, E, T, E, F]), ([F, E, E, F, E, T, T, E, E, T, F, T, E, F], [F, E, E, F, E, T, T, E, F, T, E, T, E, F]), ([F, E, E, F, E, T, T, E, T, E, F, E, T, F], [F, E, E, F, E, T, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5026 (And.intro z_7274 (And.intro z_5036 trivial)))

theorem z_7276 : le (tf [E, F, E, F, T, E, T, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, E, F, T, E, T, E, F] [([E, F, E, F, E, T, T, E, F, T, E, T, E, F], [F, E, E, F, E, T, T, E, F, T, E, T, E, F]), ([E, F, E, F, T, E, E, T, F, T, E, T, E, F], [E, F, E, F, T, E, F, T, E, T, E, T, E, F]), ([E, F, E, F, T, E, T, E, F, E, T, T, E, F], [E, F, E, F, T, E, T, F, E, E, T, T, E, F]), ([E, F, E, F, T, E, T, E, F, T, E, E, T, F], [E, F, E, F, T, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7274 (And.intro z_4764 (And.intro z_4721 (And.intro z_5057 trivial))))

theorem z_7277 : le (tf [E, F, E, F, T, E, T, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, E, T, E, F, T, E, F] [([E, F, E, F, E, T, T, E, T, E, F, T, E, F], [F, E, E, F, E, T, T, E, T, E, F, T, E, F]), ([E, F, E, F, T, E, E, T, T, E, F, T, E, F], [E, F, E, F, T, E, E, T, T, F, E, T, E, F]), ([E, F, E, F, T, E, T, E, E, T, F, T, E, F], [E, F, E, F, T, E, T, E, F, T, E, T, E, F]), ([E, F, E, F, T, E, T, E, T, E, F, E, T, F], [E, F, E, F, T, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7275 (And.intro z_5029 (And.intro z_7276 (And.intro z_5054 trivial))))

theorem z_7278 : le (tf [E, F, T, F, E, E, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, E, T, F, T, E, F] [([E, F, E, F, T, E, T, E, E, T, F, T, E, F], [E, F, E, F, T, E, T, E, F, T, E, T, E, F]), ([E, F, T, F, E, E, E, T, E, T, F, T, E, F], [E, F, T, F, E, E, E, T, F, T, E, T, E, F]), ([E, F, T, F, E, E, T, E, E, T, F, E, T, F], [E, F, T, F, E, E, T, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7276 (And.intro z_4765 (And.intro z_5058 trivial)))

theorem z_7279 : le (tf [E, F, T, F, E, E, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, T, E, E, T, F, F] [([E, F, E, F, T, E, T, E, T, E, E, T, F, F], [E, F, E, F, T, E, T, E, T, E, F, T, E, F]), ([E, F, T, F, E, E, E, T, T, E, E, T, F, F], [E, F, T, F, E, E, E, T, T, E, F, T, E, F]), ([E, F, T, F, E, E, T, E, E, T, E, T, F, F], [E, F, T, F, E, E, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7277 (And.intro z_5032 (And.intro z_7278 trivial)))

theorem z_7280 : le (tf [T, F, E, E, F, E, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, T, F, T, E, F] [([E, F, T, E, F, E, T, E, E, T, F, T, E, F], [E, F, T, F, E, E, T, E, E, T, F, T, E, F]), ([T, F, E, E, F, E, E, T, E, T, F, T, E, F], [T, F, E, E, F, E, E, T, F, T, E, T, E, F]), ([T, F, E, E, F, E, T, E, E, T, F, E, T, F], [T, F, E, F, E, E, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7278 (And.intro z_4767 (And.intro z_5065 trivial)))

theorem z_7281 : le (tf [T, F, E, E, F, E, T, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, E, E, T, F, F] [([E, F, T, E, F, E, T, E, T, E, E, T, F, F], [E, F, T, F, E, E, T, E, T, E, E, T, F, F]), ([T, F, E, E, F, E, E, T, T, E, E, T, F, F], [T, F, E, E, F, E, E, T, T, E, F, T, E, F]), ([T, F, E, E, F, E, T, E, E, T, E, T, F, F], [T, F, E, E, F, E, T, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7279 (And.intro z_5035 (And.intro z_7280 trivial)))

theorem z_7282 : le (tf [T, E, F, E, F, T, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, E, T, F, T, E, F] [([E, T, F, E, F, T, E, E, E, T, F, T, E, F], [E, T, F, F, E, T, E, E, E, T, F, T, E, F]), ([T, E, F, E, F, E, T, E, E, T, F, T, E, F], [T, F, E, E, F, E, T, E, E, T, F, T, E, F]), ([T, E, F, E, F, T, E, E, E, T, F, E, T, F], [T, E, F, E, F, T, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7272 (And.intro z_7280 (And.intro z_6529 trivial)))

theorem z_7283 : le (tf [T, E, F, E, F, T, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, F, T, E, E, T, E, E, T, F, F] [([E, T, F, E, F, T, E, E, T, E, E, T, F, F], [E, T, F, F, E, T, E, E, T, E, E, T, F, F]), ([T, E, F, E, F, E, T, E, T, E, E, T, F, F], [T, F, E, E, F, E, T, E, T, E, E, T, F, F]), ([T, E, F, E, F, T, E, E, E, T, E, T, F, F], [T, E, F, E, F, T, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7273 (And.intro z_7281 (And.intro z_7282 trivial)))

theorem z_7284 : le (tf [T, E, F, E, T, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, E, E, T, F, T, E, F] [([E, T, F, E, T, E, F, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, E, T, F, T, E, F]), ([T, E, F, E, E, T, F, E, E, T, F, T, E, F], [T, E, F, E, F, T, E, E, E, T, F, T, E, F]), ([T, E, F, E, T, E, F, E, E, T, F, E, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7266 (And.intro z_7282 (And.intro z_6267 trivial)))

theorem z_7285 : le (tf [T, E, F, E, T, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, E, T, E, E, T, F, F] [([E, T, F, E, T, E, F, E, T, E, E, T, F, F], [E, T, F, E, T, F, E, E, T, E, E, T, F, F]), ([T, E, F, E, E, T, F, E, T, E, E, T, F, F], [T, E, F, E, F, T, E, E, T, E, E, T, F, F]), ([T, E, F, E, T, E, F, E, E, T, E, T, F, F], [T, E, F, E, T, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7267 (And.intro z_7283 (And.intro z_7284 trivial)))

theorem z_7286 : le (tf [T, E, F, E, T, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, E, E, T, F, F] [([E, T, F, E, T, E, T, F, E, E, E, T, F, F], [E, T, F, E, T, F, T, E, E, E, E, T, F, F]), ([T, E, F, E, E, T, T, F, E, E, E, T, F, F], [T, E, F, E, E, T, T, F, E, E, F, T, E, F]), ([T, E, F, E, T, E, E, F, T, E, E, T, F, F], [T, E, F, E, T, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7241 (And.intro z_5107 (And.intro z_7285 trivial)))

theorem z_7287 : le (tf [E, T, T, F, E, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, T, F, T, E, F] [([E, T, E, F, T, F, E, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, E, T, F, T, E, F]), ([E, T, T, F, E, F, E, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7266 (And.intro z_6213 trivial))

theorem z_7288 : le (tf [E, T, T, F, E, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, T, E, E, T, F, F] [([E, T, E, F, T, F, E, E, T, E, E, T, F, F], [E, T, F, E, T, F, E, E, T, E, E, T, F, F]), ([E, T, T, F, E, F, E, E, E, T, E, T, F, F], [E, T, T, F, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7267 (And.intro z_7287 trivial))

theorem z_7289 : le (tf [T, E, T, F, F, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, E, F, T, T, F] [([E, T, T, F, F, E, E, E, E, E, F, T, T, F], [E, T, T, F, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6212 trivial)

theorem z_7290 : le (tf [T, E, T, F, E, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, E, T, F, E, T, F] [([E, T, T, F, E, F, E, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, E, E, T, F, E, T, F]), ([T, E, E, F, T, F, E, E, E, T, F, E, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F]), ([T, E, T, F, E, F, E, E, E, E, F, T, T, F], [T, E, T, F, F, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6213 (And.intro z_6267 (And.intro z_7289 trivial)))

theorem z_7291 : le (tf [T, E, T, F, E, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, E, T, F, T, E, F] [([E, T, T, F, E, E, F, E, E, T, F, T, E, F], [E, T, T, F, E, F, E, E, E, T, F, T, E, F]), ([T, E, E, F, T, E, F, E, E, T, F, T, E, F], [T, E, F, E, T, E, F, E, E, T, F, T, E, F]), ([T, E, T, F, E, E, F, E, E, T, F, E, T, F], [T, E, T, F, E, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7287 (And.intro z_7284 (And.intro z_7290 trivial)))

theorem z_7292 : le (tf [T, E, T, F, E, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, T, E, E, T, F, F] [([E, T, T, F, E, E, F, E, T, E, E, T, F, F], [E, T, T, F, E, F, E, E, T, E, E, T, F, F]), ([T, E, E, F, T, E, F, E, T, E, E, T, F, F], [T, E, F, E, T, E, F, E, T, E, E, T, F, F]), ([T, E, T, F, E, E, F, E, E, T, E, T, F, F], [T, E, T, F, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7288 (And.intro z_7285 (And.intro z_7291 trivial)))

theorem z_7293 : le (tf [T, E, T, F, E, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, E, E, T, F, F] [([E, T, T, F, E, E, T, F, E, E, E, T, F, F], [E, T, T, F, E, F, T, E, E, E, E, T, F, F]), ([T, E, E, F, T, E, T, F, E, E, E, T, F, F], [T, E, F, E, T, E, T, F, E, E, E, T, F, F]), ([T, E, T, F, E, E, E, F, T, E, E, T, F, F], [T, E, T, F, E, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7242 (And.intro z_7286 (And.intro z_7292 trivial)))

theorem z_7294 : le (tf [T, T, E, F, E, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, F, E, E, T, F, F] [([T, E, T, F, E, E, T, E, F, E, E, T, F, F], [T, E, T, F, E, E, T, F, E, E, E, T, F, F]), ([T, T, E, F, E, E, E, T, F, E, E, T, F, F], [T, T, E, F, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7293 (And.intro z_7239 trivial))

theorem z_7295 : le (tf [E, F, E, T, T, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, E, E, T, F, F] [([E, F, E, T, T, E, T, F, E, E, E, T, F, F], [E, F, E, T, T, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7240 trivial)

theorem z_7296 : le (tf [E, T, F, E, T, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, E, E, T, F, F] [([E, E, F, T, T, T, E, F, E, E, E, T, F, F], [E, F, E, T, T, T, E, F, E, E, E, T, F, F]), ([E, T, F, E, T, E, T, F, E, E, E, T, F, F], [E, T, F, E, T, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7295 (And.intro z_7241 trivial))

theorem z_7297 : le (tf [E, T, T, F, E, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, F, E, E, E, T, F, F] [([E, T, E, F, T, T, E, F, E, E, E, T, F, F], [E, T, F, E, T, T, E, F, E, E, E, T, F, F]), ([E, T, T, F, E, E, T, F, E, E, E, T, F, F], [E, T, T, F, E, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7296 (And.intro z_7242 trivial))

theorem z_7298 : le (tf [T, E, F, E, T, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, F, E, E, T, F, F] [([E, T, F, E, T, T, E, E, F, E, E, T, F, F], [E, T, F, E, T, T, E, F, E, E, E, T, F, F]), ([T, E, F, E, T, E, T, E, F, E, E, T, F, F], [T, E, F, E, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7296 (And.intro z_7286 trivial))

theorem z_7299 : le (tf [T, E, T, F, E, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, E, E, T, F, F] [([E, T, T, F, E, T, E, E, F, E, E, T, F, F], [E, T, T, F, E, T, E, F, E, E, E, T, F, F]), ([T, E, E, F, T, T, E, E, F, E, E, T, F, F], [T, E, F, E, T, T, E, E, F, E, E, T, F, F]), ([T, E, T, F, E, E, T, E, F, E, E, T, F, F], [T, E, T, F, E, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7297 (And.intro z_7298 (And.intro z_7293 trivial)))

theorem z_7300 : le (tf [T, T, E, F, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, E, F, E, T, F, F] [([T, E, T, F, E, T, E, E, E, F, E, T, F, F], [T, E, T, F, E, T, E, E, F, E, E, T, F, F]), ([T, T, E, F, E, E, T, E, E, F, E, T, F, F], [T, T, E, F, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7299 (And.intro z_7294 trivial))

theorem z_7301 : le (tf [T, F, E, T, E, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, E, E, F, T, T, F] [([E, F, T, T, E, E, E, F, E, E, F, T, T, F], [F, E, T, T, E, E, E, F, E, E, F, T, T, F]), ([T, F, E, E, T, E, E, F, E, E, F, T, T, F], [T, F, E, E, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6950 (And.intro z_6955 trivial))

theorem z_7302 : le (tf [T, F, E, T, E, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, E, F, T, F, E, T, F] [([E, F, T, T, E, E, E, E, F, T, F, E, T, F], [E, F, T, T, E, E, E, F, E, T, F, E, T, F]), ([T, F, E, E, T, E, E, E, F, T, F, E, T, F], [T, F, E, E, T, E, E, F, E, T, F, E, T, F]), ([T, F, E, T, E, E, E, E, F, E, F, T, T, F], [T, F, E, T, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6951 (And.intro z_6956 (And.intro z_7301 trivial)))

theorem z_7303 : le (tf [T, T, F, E, E, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, E, E, F, T, T, F] [([T, E, F, T, E, E, E, F, E, E, F, T, T, F], [T, F, E, T, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7301 trivial)

theorem z_7304 : le (tf [T, T, F, E, E, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, E, F, T, F, E, T, F] [([T, E, F, T, E, E, E, E, F, T, F, E, T, F], [T, F, E, T, E, E, E, E, F, T, F, E, T, F]), ([T, T, F, E, E, E, E, E, F, E, F, T, T, F], [T, T, F, E, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7302 (And.intro z_7303 trivial))

theorem z_7305 : le (tf [T, T, E, F, E, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, E, F, T, F, T, E, F] [([T, E, T, F, E, E, E, E, F, T, F, T, E, F], [T, F, T, E, E, E, E, E, F, T, F, T, E, F]), ([T, T, E, F, E, E, E, E, F, T, F, E, T, F], [T, T, F, E, E, E, E, E, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6978 (And.intro z_7304 trivial))

theorem z_7306 : le (tf [T, T, E, F, E, E, E, E, F, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, E, F, T, T, E, F, F] [([T, E, T, F, E, E, E, E, F, T, T, E, F, F], [T, E, T, F, E, E, E, E, F, T, T, F, E, F]), ([T, T, E, F, E, E, E, E, F, T, E, T, F, F], [T, T, E, F, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6689 (And.intro z_7305 trivial))

theorem z_7307 : le (tf [T, T, E, F, E, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, T, F, E, E, T, F, F] [([T, E, T, F, E, E, E, T, F, E, E, T, F, F], [T, F, T, E, E, E, E, T, F, E, E, T, F, F]), ([T, T, E, F, E, E, E, E, F, T, E, T, F, F], [T, T, E, F, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6979 (And.intro z_7305 trivial))

theorem z_7308 : le (tf [T, F, T, E, F, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, F, E, E, E, E, E, F, T, T, F] [([T, F, E, T, F, E, E, E, E, E, F, T, T, F], [T, F, F, T, E, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5485 trivial)

theorem z_7309 : le (tf [T, F, T, E, E, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, E, E, E, T, F, E, T, F] [([T, F, E, T, E, F, E, E, E, T, F, E, T, F], [T, F, E, T, F, E, E, E, E, T, F, E, T, F]), ([T, F, T, E, E, F, E, E, E, E, F, T, T, F], [T, F, T, E, F, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5486 (And.intro z_7308 trivial))

theorem z_7310 : le (tf [T, F, T, E, E, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, E, E, T, F, T, E, F] [([T, F, E, T, E, E, F, E, E, T, F, T, E, F], [T, F, E, T, E, F, E, E, E, T, F, T, E, F]), ([T, F, T, E, E, E, F, E, E, T, F, E, T, F], [T, F, T, E, E, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6974 (And.intro z_7309 trivial))

theorem z_7311 : le (tf [T, T, E, F, E, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, E, T, F, T, E, F] [([T, E, T, F, E, E, F, E, E, T, F, T, E, F], [T, F, T, E, E, E, F, E, E, T, F, T, E, F]), ([T, T, E, F, E, E, F, E, E, T, F, E, T, F], [T, T, F, E, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7310 (And.intro z_6923 trivial))

theorem z_7312 : le (tf [T, T, E, F, E, E, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, E, T, T, E, F, F] [([T, E, T, F, E, E, F, E, E, T, T, E, F, F], [T, E, T, F, E, E, F, E, E, T, T, F, E, F]), ([T, T, E, F, E, E, F, E, E, T, E, T, F, F], [T, T, E, F, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5287 (And.intro z_7311 trivial))

theorem z_7313 : le (tf [T, F, T, E, E, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, E, T, E, E, T, F, F] [([T, F, E, T, E, E, F, E, T, E, E, T, F, F], [T, F, E, T, E, F, E, E, T, E, E, T, F, F]), ([T, F, T, E, E, E, F, E, E, T, E, T, F, F], [T, F, T, E, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6975 (And.intro z_7310 trivial))

theorem z_7314 : le (tf [T, T, E, F, E, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, T, E, E, T, F, F] [([T, E, T, F, E, E, F, E, T, E, E, T, F, F], [T, F, T, E, E, E, F, E, T, E, E, T, F, F]), ([T, T, E, F, E, E, F, E, E, T, E, T, F, F], [T, T, E, F, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7313 (And.intro z_7311 trivial))

theorem z_7315 : le (tf [E, T, F, E, T, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, T, T, E, F, F] [([E, E, F, T, T, F, E, E, E, T, T, E, F, F], [E, E, F, T, T, F, E, E, E, T, T, F, E, F]), ([E, T, F, E, E, F, T, E, E, T, T, E, F, F], [E, T, F, E, E, F, T, E, E, T, T, F, E, F]), ([E, T, F, E, T, F, E, E, E, T, E, T, F, F], [E, T, F, E, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6433 (And.intro z_6448 (And.intro z_7266 trivial)))

theorem z_7316 : le (tf [E, T, T, F, E, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, T, T, E, F, F] [([E, T, E, F, T, F, E, E, E, T, T, E, F, F], [E, T, F, E, T, F, E, E, E, T, T, E, F, F]), ([E, T, T, F, E, F, E, E, E, T, E, T, F, F], [E, T, T, F, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7315 (And.intro z_7287 trivial))

theorem z_7317 : le (tf [F, E, T, E, E, F, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, T, F, T, E, F] [([F, E, E, T, E, F, E, T, E, T, F, T, E, F], [F, E, E, T, F, E, E, T, E, T, F, T, E, F]), ([F, E, T, E, E, F, E, E, T, T, F, T, E, F], [F, E, T, E, E, F, E, E, T, T, F, T, F, E]), ([F, E, T, E, E, F, E, T, E, T, F, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7250 (And.intro z_5122 (And.intro z_6247 trivial)))

theorem z_7318 : le (tf [T, F, E, E, E, F, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, T, F, T, E, F] [([E, F, T, E, E, F, E, T, E, T, F, T, E, F], [F, E, T, E, E, F, E, T, E, T, F, T, E, F]), ([T, F, E, E, E, F, E, E, T, T, F, T, E, F], [T, F, E, E, E, F, E, E, T, T, F, T, F, E]), ([T, F, E, E, E, F, E, T, E, T, F, E, T, F], [T, F, E, E, E, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7317 (And.intro z_5123 (And.intro z_6256 trivial)))

theorem z_7319 : le (tf [T, E, F, E, E, F, T, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, E, T, F, T, E, F] [([E, T, F, E, E, F, T, E, E, T, F, T, E, F], [E, T, F, E, F, E, T, E, E, T, F, T, E, F]), ([T, E, F, E, E, F, E, T, E, T, F, T, E, F], [T, F, E, E, E, F, E, T, E, T, F, T, E, F]), ([T, E, F, E, E, F, T, E, E, T, F, E, T, F], [T, F, E, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7264 (And.intro z_7318 (And.intro z_6262 trivial)))

theorem z_7320 : le (tf [T, E, E, F, T, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, E, T, F, T, E, F] [([E, T, E, F, T, F, E, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, E, T, F, T, E, F]), ([T, E, E, F, E, F, T, E, E, T, F, T, E, F], [T, E, F, E, E, F, T, E, E, T, F, T, E, F]), ([T, E, E, F, T, F, E, E, E, T, F, E, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7266 (And.intro z_7319 (And.intro z_6267 trivial)))

theorem z_7321 : le (tf [T, E, E, F, T, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, E, T, T, E, F, F] [([E, T, E, F, T, F, E, E, E, T, T, E, F, F], [E, T, F, E, T, F, E, E, E, T, T, E, F, F]), ([T, E, E, F, E, F, T, E, E, T, T, E, F, F], [T, E, E, F, E, F, T, E, E, T, T, F, E, F]), ([T, E, E, F, T, F, E, E, E, T, E, T, F, F], [T, E, E, F, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7315 (And.intro z_6490 (And.intro z_7320 trivial)))

theorem z_7322 : le (tf [T, E, T, F, E, E, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, E, T, T, E, F, F] [([E, T, T, F, E, E, F, E, E, T, T, E, F, F], [E, T, T, F, E, F, E, E, E, T, T, E, F, F]), ([T, E, E, F, T, E, F, E, E, T, T, E, F, F], [T, E, E, F, T, F, E, E, E, T, T, E, F, F]), ([T, E, T, F, E, E, F, E, E, T, E, T, F, F], [T, E, T, F, E, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7316 (And.intro z_7321 (And.intro z_7291 trivial)))

theorem z_7323 : le (tf [E, T, F, T, F, E, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, E, F, T, T, F] [([E, T, F, E, F, T, E, E, E, E, F, T, T, F], [E, T, F, F, E, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6393 trivial)

theorem z_7324 : le (tf [E, T, F, T, E, F, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, E, T, F, E, T, F] [([E, T, F, E, T, F, E, E, E, T, F, E, T, F], [E, T, F, F, T, E, E, E, E, T, F, E, T, F]), ([E, T, F, T, E, F, E, E, E, E, F, T, T, F], [E, T, F, T, F, E, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6222 (And.intro z_7323 trivial))

theorem z_7325 : le (tf [F, E, T, T, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, E, F, T, T, F] [([F, E, T, E, T, E, F, E, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6265 trivial)

theorem z_7326 : le (tf [T, F, E, T, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, E, F, T, T, F] [([E, F, T, T, E, E, F, E, E, E, F, T, T, F], [F, E, T, T, E, E, F, E, E, E, F, T, T, F]), ([T, F, E, E, T, E, F, E, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7325 (And.intro z_6266 trivial))

theorem z_7327 : le (tf [T, E, F, T, E, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, E, T, F, E, T, F] [([E, T, F, T, E, E, F, E, E, T, F, E, T, F], [E, T, F, T, E, F, E, E, E, T, F, E, T, F]), ([T, E, F, E, T, E, F, E, E, T, F, E, T, F], [T, E, F, E, T, F, E, E, E, T, F, E, T, F]), ([T, E, F, T, E, E, F, E, E, E, F, T, T, F], [T, F, E, T, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7324 (And.intro z_6267 (And.intro z_7326 trivial)))

theorem z_7328 : le (tf [T, T, F, E, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, E, E, F, T, T, F] [([T, E, F, T, E, E, F, E, E, E, F, T, T, F], [T, F, E, T, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7326 trivial)

theorem z_7329 : le (tf [T, T, F, E, E, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, E, T, F, E, T, F] [([T, E, F, T, E, E, E, F, E, T, F, E, T, F], [T, E, F, T, E, E, F, E, E, T, F, E, T, F]), ([T, T, F, E, E, E, E, F, E, E, F, T, T, F], [T, T, F, E, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7327 (And.intro z_7328 trivial))

theorem z_7330 : le (tf [T, T, E, F, E, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, E, T, F, T, E, F] [([T, E, T, F, E, E, E, F, E, T, F, T, E, F], [T, E, T, F, E, E, F, E, E, T, F, T, E, F]), ([T, T, E, F, E, E, E, F, E, T, F, E, T, F], [T, T, F, E, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7291 (And.intro z_7329 trivial))

theorem z_7331 : le (tf [T, T, E, F, E, E, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, E, T, T, E, F, F] [([T, E, T, F, E, E, E, F, E, T, T, E, F, F], [T, E, T, F, E, E, F, E, E, T, T, E, F, F]), ([T, T, E, F, E, E, E, F, E, T, E, T, F, F], [T, T, E, F, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7322 (And.intro z_7330 trivial))

theorem z_7332 : le (tf [T, T, E, F, E, E, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, T, E, E, T, F, F] [([T, E, T, F, E, E, E, F, T, E, E, T, F, F], [T, E, T, F, E, E, F, E, T, E, E, T, F, F]), ([T, T, E, F, E, E, E, F, E, T, E, T, F, F], [T, T, E, F, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7292 (And.intro z_7330 trivial))

theorem z_7333 : le (tf [F, E, E, E, T, T, F, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, T, E, E, F, T, E, F] [([F, E, E, E, T, T, F, E, T, E, F, T, E, F], [F, E, E, E, T, T, F, E, T, E, F, T, F, E]), ([F, E, E, E, T, T, F, T, E, E, F, E, T, F], [F, E, E, E, T, T, F, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_229 (And.intro z_6357 trivial))

theorem z_7334 : le (tf [F, E, E, T, E, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, T, E, F, T, E, F] [([F, E, E, E, T, T, F, E, T, E, F, T, E, F], [F, E, E, E, T, T, F, E, T, E, F, T, F, E]), ([F, E, E, T, E, E, F, T, T, E, F, T, E, F], [F, E, E, T, E, E, F, T, T, E, F, T, F, E]), ([F, E, E, T, E, T, F, E, E, T, F, T, E, F], [F, E, E, T, E, T, F, E, E, T, F, T, F, E]), ([F, E, E, T, E, T, F, E, T, E, F, E, T, F], [F, E, E, T, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_229 (And.intro z_2583 (And.intro z_2556 (And.intro z_6358 trivial))))

theorem z_7335 : le (tf [F, E, E, T, E, T, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, T, E, E, E, T, F, F] [([F, E, E, E, T, T, F, T, E, E, E, T, F, F], [F, E, E, E, T, T, F, T, E, E, F, T, E, F]), ([F, E, E, T, E, T, F, E, T, E, E, T, F, F], [F, E, E, T, E, T, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7333 (And.intro z_7334 trivial))

theorem z_7336 : le (tf [E, F, E, T, T, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, T, E, E, E, T, F, F] [([E, F, E, T, E, T, F, T, E, E, E, T, F, F], [F, E, E, T, E, T, F, T, E, E, E, T, F, F]), ([E, F, E, T, T, E, F, E, T, E, E, T, F, F], [E, F, E, T, T, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7335 (And.intro z_7255 trivial))

theorem z_7337 : le (tf [E, F, E, T, F, T, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, T, F, E, E, T, F] [([E, F, E, T, F, E, T, E, T, F, E, E, T, F], [F, E, E, T, F, E, T, E, T, F, E, E, T, F]), ([E, F, E, T, F, T, E, E, E, F, T, E, T, F], [E, F, E, T, F, T, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5887 (And.intro z_3284 trivial))

theorem z_7338 : le (tf [E, F, E, T, F, T, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, T, E, F, T, E, F] [([E, F, E, T, F, E, T, E, T, E, F, T, E, F], [E, F, E, T, F, E, T, E, T, E, F, T, F, E]), ([E, F, E, T, F, T, E, E, E, T, F, T, E, F], [E, F, E, T, F, T, E, E, E, T, F, T, F, E]), ([E, F, E, T, F, T, E, E, T, E, F, E, T, F], [E, F, E, T, F, T, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2578 (And.intro z_2608 (And.intro z_7337 trivial)))

theorem z_7339 : le (tf [E, F, E, T, F, T, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, T, E, E, E, T, F, F] [([E, F, E, T, F, E, T, T, E, E, E, T, F, F], [E, F, E, T, F, E, T, T, E, E, F, T, E, F]), ([E, F, E, T, F, T, E, E, T, E, E, T, F, F], [E, F, E, T, F, T, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5892 (And.intro z_7338 trivial))

theorem z_7340 : le (tf [E, T, F, E, F, T, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, T, E, E, E, T, F, F] [([E, E, F, T, F, T, E, T, E, E, E, T, F, F], [E, F, E, T, F, T, E, T, E, E, E, T, F, F]), ([E, T, F, E, F, E, T, T, E, E, E, T, F, F], [E, T, F, E, F, E, T, T, E, E, F, T, E, F]), ([E, T, F, E, F, T, E, E, T, E, E, T, F, F], [E, T, F, F, E, T, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7339 (And.intro z_5895 (And.intro z_7273 trivial)))

theorem z_7341 : le (tf [E, T, F, E, T, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, E, E, T, F, F] [([E, E, F, T, T, E, F, T, E, E, E, T, F, F], [E, F, E, T, T, E, F, T, E, E, E, T, F, F]), ([E, T, F, E, E, T, F, T, E, E, E, T, F, F], [E, T, F, E, F, T, E, T, E, E, E, T, F, F]), ([E, T, F, E, T, E, F, E, T, E, E, T, F, F], [E, T, F, E, T, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7336 (And.intro z_7340 (And.intro z_7267 trivial)))

theorem z_7342 : le (tf [E, T, T, F, E, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, T, E, E, E, T, F, F] [([E, T, E, F, T, E, F, T, E, E, E, T, F, F], [E, T, F, E, T, E, F, T, E, E, E, T, F, F]), ([E, T, T, F, E, E, F, E, T, E, E, T, F, F], [E, T, T, F, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7341 (And.intro z_7288 trivial))

theorem z_7343 : le (tf [T, E, F, E, E, T, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, E, E, E, T, F, F] [([E, T, F, E, E, T, F, T, E, E, E, T, F, F], [E, T, F, E, F, T, E, T, E, E, E, T, F, F]), ([T, E, F, E, E, T, F, E, T, E, E, T, F, F], [T, E, F, E, F, T, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7340 (And.intro z_7283 trivial))

theorem z_7344 : le (tf [F, E, F, E, E, E, E, T, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, T, F, T, E, F] [([F, E, F, E, E, E, E, T, T, T, F, E, T, F], [F, F, E, E, E, E, E, T, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6323 trivial)

theorem z_7345 : le (tf [F, E, E, F, E, E, T, E, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, T, F, T, E, F] [([F, E, E, F, E, E, E, T, T, T, F, T, E, F], [F, E, F, E, E, E, E, T, T, T, F, T, E, F]), ([F, E, E, F, E, E, T, E, T, T, F, E, T, F], [F, E, F, E, E, E, T, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7344 (And.intro z_6325 trivial))

theorem z_7346 : le (tf [F, E, E, E, F, E, T, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, E, T, F, T, E, F] [([F, E, E, E, F, E, T, E, T, T, F, T, E, F], [F, E, E, F, E, E, T, E, T, T, F, T, E, F]), ([F, E, E, E, F, E, T, T, E, T, F, E, T, F], [F, E, E, F, E, E, T, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7345 (And.intro z_6327 trivial))

theorem z_7347 : le (tf [F, E, F, E, E, E, E, T, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, T, T, F, E, F, T] [([F, E, F, E, E, E, E, T, T, E, F, T, F, T], [F, E, F, E, E, E, E, T, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3588 trivial)

theorem z_7348 : le (tf [F, E, E, F, E, E, E, T, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, T, T, T, F, T, F, E] [([F, E, E, F, E, E, E, T, T, T, F, E, F, T], [F, E, F, E, E, E, E, T, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7347 trivial)

theorem z_7349 : le (tf [F, E, E, F, E, E, T, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, E, T, T, F, E, F, T] [([F, E, E, F, E, E, E, T, T, T, F, E, F, T], [F, E, F, E, E, E, E, T, T, T, F, E, F, T]), ([F, E, E, F, E, E, T, E, T, E, F, T, F, T], [F, E, E, F, E, E, T, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7347 (And.intro z_3591 trivial))

theorem z_7350 : le (tf [F, E, E, E, F, E, T, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, E, T, T, F, T, F, E] [([F, E, E, E, F, E, E, T, T, T, F, T, F, E], [F, E, E, F, E, E, E, T, T, T, F, T, F, E]), ([F, E, E, E, F, E, T, E, T, T, F, E, F, T], [F, E, E, F, E, E, T, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7348 (And.intro z_7349 trivial))

theorem z_7351 : le (tf [F, E, E, F, T, E, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, E, T, T, F, E, F, T] [([F, E, E, F, E, T, E, E, T, T, F, E, F, T], [F, E, F, E, E, T, E, E, T, T, F, E, F, T]), ([F, E, E, F, T, E, E, E, T, E, F, T, F, T], [F, E, E, F, T, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2540 (And.intro z_3594 trivial))

theorem z_7352 : le (tf [F, E, E, E, T, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, E, T, T, F, T, F, E] [([F, E, E, E, E, F, T, E, T, T, F, T, F, E], [F, E, E, E, F, E, T, E, T, T, F, T, F, E]), ([F, E, E, E, T, F, E, E, T, T, F, E, F, T], [F, E, E, F, T, E, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7350 (And.intro z_7351 trivial))

theorem z_7353 : le (tf [F, E, E, E, T, F, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, E, T, F, T, E, F] [([F, E, E, E, E, F, T, T, E, T, F, T, E, F], [F, E, E, E, F, E, T, T, E, T, F, T, E, F]), ([F, E, E, E, T, F, E, E, T, T, F, T, E, F], [F, E, E, E, T, F, E, E, T, T, F, T, F, E]), ([F, E, E, E, T, F, E, T, E, T, F, E, T, F], [F, E, E, E, T, F, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7346 (And.intro z_7352 (And.intro z_6330 trivial)))

theorem z_7354 : le (tf [F, E, E, E, T, T, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, E, T, F, T, E, F] [([F, E, E, E, T, E, F, T, E, T, F, T, E, F], [F, E, E, E, T, F, E, T, E, T, F, T, E, F]), ([F, E, E, E, T, T, F, E, E, T, F, E, T, F], [F, E, E, E, T, T, F, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7353 (And.intro z_6332 trivial))

theorem z_7355 : le (tf [F, E, E, T, E, T, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, E, T, F, T, E, F] [([F, E, E, E, T, T, E, F, E, T, F, T, E, F], [F, E, E, E, T, T, F, E, E, T, F, T, E, F]), ([F, E, E, T, E, E, T, F, E, T, F, T, E, F], [F, E, E, T, E, F, T, E, E, T, F, T, E, F]), ([F, E, E, T, E, T, E, F, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7354 (And.intro z_7252 (And.intro z_6354 trivial)))

theorem z_7356 : le (tf [F, E, E, T, T, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, F, E, E, E, F, T, T, F] [([F, E, E, T, E, T, F, E, E, E, F, T, T, F], [F, E, E, T, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6353 trivial)

theorem z_7357 : le (tf [F, E, E, T, T, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, F, E, T, F, E, T, F] [([F, E, E, T, E, T, E, F, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F]), ([F, E, E, T, T, E, E, F, E, E, F, T, T, F], [F, E, E, T, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6354 (And.intro z_7356 trivial))

theorem z_7358 : le (tf [E, F, E, T, T, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, F, E, T, F, T, E, F] [([E, F, E, T, E, T, E, F, E, T, F, T, E, F], [F, E, E, T, E, T, E, F, E, T, F, T, E, F]), ([E, F, E, T, T, E, E, F, E, T, F, E, T, F], [F, E, E, T, T, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7355 (And.intro z_7357 trivial))

theorem z_7359 : le (tf [F, E, E, T, E, F, E, E, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, T, T, F, T, E, F] [([F, E, E, E, T, F, E, E, T, T, F, T, E, F], [F, E, E, E, T, F, E, E, T, T, F, T, F, E]), ([F, E, E, T, E, F, E, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7352 (And.intro z_6346 trivial))

theorem z_7360 : le (tf [F, E, E, T, E, E, F, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, E, T, F, T, E, F] [([F, E, E, E, T, E, F, T, E, T, F, T, E, F], [F, E, E, E, T, F, E, T, E, T, F, T, E, F]), ([F, E, E, T, E, E, F, E, T, T, F, T, E, F], [F, E, E, T, E, F, E, E, T, T, F, T, E, F]), ([F, E, E, T, E, E, F, T, E, T, F, E, T, F], [F, E, E, T, E, F, E, T, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7353 (And.intro z_7359 (And.intro z_6352 trivial)))

theorem z_7361 : le (tf [E, F, E, T, E, T, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, E, T, F, T, E, F] [([E, F, E, E, T, T, F, E, E, T, F, T, E, F], [F, E, E, E, T, T, F, E, E, T, F, T, E, F]), ([E, F, E, T, E, E, F, T, E, T, F, T, E, F], [F, E, E, T, E, E, F, T, E, T, F, T, E, F]), ([E, F, E, T, E, T, F, E, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7354 (And.intro z_7360 (And.intro z_6354 trivial)))

theorem z_7362 : le (tf [F, T, E, F, E, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, T, F, T, F, T] [([F, E, T, F, E, E, E, E, E, T, F, T, F, T], [F, E, T, F, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3698 trivial)

theorem z_7363 : le (tf [F, T, E, E, F, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, T, E, F, T, F, T] [([F, E, T, E, F, E, E, E, T, E, F, T, F, T], [F, E, T, F, E, E, E, E, T, E, F, T, F, T]), ([F, T, E, E, F, E, E, E, E, T, F, T, F, T], [F, T, E, F, E, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5091 (And.intro z_7362 trivial))

theorem z_7364 : le (tf [F, T, E, E, E, F, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, T, T, F, E, F, T] [([F, E, T, E, E, F, E, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, E, T, T, F, E, F, T]), ([F, T, E, E, E, F, E, E, T, E, F, T, F, T], [F, T, E, E, F, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5088 (And.intro z_7363 trivial))

theorem z_7365 : le (tf [F, T, E, E, E, E, F, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, T, T, F, T, F, E] [([F, E, T, E, E, E, F, E, T, T, F, T, F, E], [F, E, T, E, E, F, E, E, T, T, F, T, F, E]), ([F, T, E, E, E, E, F, E, T, T, F, E, F, T], [F, T, E, E, E, F, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_5122 (And.intro z_7364 trivial))

theorem z_7366 : le (tf [F, T, E, E, E, E, F, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, E, T, F, T, E, F] [([F, E, T, E, E, E, F, T, E, T, F, T, E, F], [F, E, T, E, E, F, E, T, E, T, F, T, E, F]), ([F, T, E, E, E, E, F, E, T, T, F, T, E, F], [F, T, E, E, E, E, F, E, T, T, F, T, F, E]), ([F, T, E, E, E, E, F, T, E, T, F, E, T, F], [F, T, E, E, E, E, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7317 (And.intro z_7365 (And.intro z_6384 trivial)))

theorem z_7367 : le (tf [E, T, F, E, E, T, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, E, T, F, T, E, F] [([E, E, F, T, E, T, F, E, E, T, F, T, E, F], [E, F, E, T, E, T, F, E, E, T, F, T, E, F]), ([E, T, F, E, E, E, F, T, E, T, F, T, E, F], [F, T, E, E, E, E, F, T, E, T, F, T, E, F]), ([E, T, F, E, E, T, F, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7361 (And.intro z_7366 (And.intro z_6394 trivial)))

theorem z_7368 : le (tf [E, F, E, T, T, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, F, E, E, T, F, E, T, F] [([E, F, E, T, E, T, F, E, E, T, F, E, T, F], [F, E, E, T, E, T, F, E, E, T, F, E, T, F]), ([E, F, E, T, T, E, F, E, E, E, F, T, T, F], [F, E, E, T, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6354 (And.intro z_7356 trivial))

theorem z_7369 : le (tf [F, E, E, T, E, F, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, E, E, F, T, T, F] [([F, E, E, E, T, F, T, E, E, E, F, T, T, F], [F, E, E, F, T, E, T, E, E, E, F, T, T, F]), ([F, E, E, T, E, F, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6398 (And.intro z_6351 trivial))

theorem z_7370 : le (tf [E, F, E, T, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, E, E, F, T, T, F] [([E, F, E, T, E, F, T, E, E, E, F, T, T, F], [F, E, E, T, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7369 trivial)

theorem z_7371 : le (tf [E, T, F, E, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, E, E, F, T, T, F] [([E, E, F, T, T, F, E, E, E, E, F, T, T, F], [E, F, E, T, T, F, E, E, E, E, F, T, T, F]), ([E, T, F, E, E, F, T, E, E, E, F, T, T, F], [F, T, E, E, E, F, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7370 (And.intro z_6664 trivial))

theorem z_7372 : le (tf [E, T, F, E, T, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, E, E, T, F, E, T, F] [([E, E, F, T, T, E, F, E, E, T, F, E, T, F], [E, F, E, T, T, E, F, E, E, T, F, E, T, F]), ([E, T, F, E, E, T, F, E, E, T, F, E, T, F], [E, T, F, E, F, T, E, E, E, T, F, E, T, F]), ([E, T, F, E, T, E, F, E, E, E, F, T, T, F], [E, T, F, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7368 (And.intro z_6394 (And.intro z_7371 trivial)))

theorem z_7373 : le (tf [E, T, F, E, T, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, F, E, T, F, T, E, F] [([E, E, F, T, T, E, E, F, E, T, F, T, E, F], [E, F, E, T, T, E, E, F, E, T, F, T, E, F]), ([E, T, F, E, E, T, E, F, E, T, F, T, E, F], [E, T, F, E, E, T, F, E, E, T, F, T, E, F]), ([E, T, F, E, T, E, E, F, E, T, F, E, T, F], [E, T, F, E, T, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7358 (And.intro z_7367 (And.intro z_7372 trivial)))

theorem z_7374 : le (tf [F, E, T, E, E, E, F, E, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, T, T, F, T, E, F] [([F, E, E, T, E, E, F, E, T, T, F, T, E, F], [F, E, E, T, E, F, E, E, T, T, F, T, E, F]), ([F, E, T, E, E, E, F, E, T, T, F, E, T, F], [F, E, T, E, E, F, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7359 (And.intro z_6659 trivial))

theorem z_7375 : le (tf [F, E, T, E, E, E, T, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, F, E, T, F, T, E, F] [([F, E, E, T, E, E, T, F, E, T, F, T, E, F], [F, E, E, T, E, F, T, E, E, T, F, T, E, F]), ([F, E, T, E, E, E, E, F, T, T, F, T, E, F], [F, E, T, E, E, E, F, E, T, T, F, T, E, F]), ([F, E, T, E, E, E, T, F, E, T, F, E, T, F], [F, E, T, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7252 (And.intro z_7374 (And.intro z_6254 trivial)))

theorem z_7376 : le (tf [F, E, T, E, E, T, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, E, F, T, F, T, E, F] [([F, E, E, T, E, T, E, E, F, T, F, T, E, F], [F, E, E, T, E, T, E, F, E, T, F, T, E, F]), ([F, E, T, E, E, E, T, E, F, T, F, T, E, F], [F, E, T, E, E, E, T, F, E, T, F, T, E, F]), ([F, E, T, E, E, T, E, E, F, T, F, E, T, F], [F, E, T, E, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7355 (And.intro z_7375 (And.intro z_6457 trivial)))

theorem z_7377 : le (tf [T, F, E, E, E, F, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, T, T, F, E, T, F] [([E, F, T, E, E, F, E, E, T, T, F, E, T, F], [F, E, T, E, E, F, E, E, T, T, F, E, T, F]), ([T, F, E, E, E, F, E, E, T, E, F, T, T, F], [T, F, E, E, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6659 (And.intro z_6460 trivial))

theorem z_7378 : le (tf [T, F, E, E, E, E, F, E, T, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, T, T, F, T, E, F] [([E, F, T, E, E, E, F, E, T, T, F, T, E, F], [F, E, T, E, E, E, F, E, T, T, F, T, E, F]), ([T, F, E, E, E, E, F, E, T, T, F, E, T, F], [T, F, E, E, E, F, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7374 (And.intro z_7377 trivial))

theorem z_7379 : le (tf [T, F, E, E, E, E, T, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, F, E, T, F, T, E, F] [([E, F, T, E, E, E, T, F, E, T, F, T, E, F], [F, E, T, E, E, E, T, F, E, T, F, T, E, F]), ([T, F, E, E, E, E, E, F, T, T, F, T, E, F], [T, F, E, E, E, E, F, E, T, T, F, T, E, F]), ([T, F, E, E, E, E, T, F, E, T, F, E, T, F], [T, F, E, E, E, F, T, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7375 (And.intro z_7378 (And.intro z_6262 trivial)))

theorem z_7380 : le (tf [T, F, E, E, E, T, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, F, T, F, T, E, F] [([E, F, T, E, E, T, E, E, F, T, F, T, E, F], [F, E, T, E, E, T, E, E, F, T, F, T, E, F]), ([T, F, E, E, E, E, T, E, F, T, F, T, E, F], [T, F, E, E, E, E, T, F, E, T, F, T, E, F]), ([T, F, E, E, E, T, E, E, F, T, F, E, T, F], [T, F, E, E, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7376 (And.intro z_7379 (And.intro z_6463 trivial)))

theorem z_7381 : le (tf [F, E, T, E, T, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, F, E, E, F, T, T, F] [([F, E, E, T, T, E, E, F, E, E, F, T, T, F], [F, E, E, T, T, E, F, E, E, E, F, T, T, F]), ([F, E, T, E, E, T, E, F, E, E, F, T, T, F], [F, E, T, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7356 (And.intro z_6456 trivial))

theorem z_7382 : le (tf [F, E, T, E, T, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, E, F, T, F, E, T, F] [([F, E, E, T, T, E, E, E, F, T, F, E, T, F], [F, E, E, T, T, E, E, F, E, T, F, E, T, F]), ([F, E, T, E, E, T, E, E, F, T, F, E, T, F], [F, E, T, E, E, T, E, F, E, T, F, E, T, F]), ([F, E, T, E, T, E, E, E, F, E, F, T, T, F], [F, E, T, E, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7357 (And.intro z_6457 (And.intro z_7381 trivial)))

theorem z_7383 : le (tf [T, F, E, E, T, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, E, E, F, T, T, F] [([E, F, T, E, T, E, E, F, E, E, F, T, T, F], [F, E, T, E, T, E, E, F, E, E, F, T, T, F]), ([T, F, E, E, E, T, E, F, E, E, F, T, T, F], [T, F, E, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7381 (And.intro z_6462 trivial))

theorem z_7384 : le (tf [T, F, E, E, T, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, F, T, F, E, T, F] [([E, F, T, E, T, E, E, E, F, T, F, E, T, F], [F, E, T, E, T, E, E, E, F, T, F, E, T, F]), ([T, F, E, E, E, T, E, E, F, T, F, E, T, F], [T, F, E, E, E, T, E, F, E, T, F, E, T, F]), ([T, F, E, E, T, E, E, E, F, E, F, T, T, F], [T, F, E, E, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7382 (And.intro z_6463 (And.intro z_7383 trivial)))

theorem z_7385 : le (tf [T, E, F, E, T, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, F, T, F, T, E, F] [([E, T, F, E, T, E, E, E, F, T, F, T, E, F], [E, T, F, E, T, E, E, F, E, T, F, T, E, F]), ([T, E, F, E, E, T, E, E, F, T, F, T, E, F], [T, F, E, E, E, T, E, E, F, T, F, T, E, F]), ([T, E, F, E, T, E, E, E, F, T, F, E, T, F], [T, F, E, E, T, E, E, E, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7373 (And.intro z_7380 (And.intro z_7384 trivial)))

theorem z_7386 : le (tf [T, E, F, E, T, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, T, F, E, E, T, F, F] [([E, T, F, E, T, E, E, T, F, E, E, T, F, F], [E, T, F, E, T, E, F, T, E, E, E, T, F, F]), ([T, E, F, E, E, T, E, T, F, E, E, T, F, F], [T, E, F, E, E, T, F, T, E, E, E, T, F, F]), ([T, E, F, E, T, E, E, E, F, T, E, T, F, F], [T, E, F, E, T, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7341 (And.intro z_7343 (And.intro z_7385 trivial)))

theorem z_7387 : le (tf [E, T, T, F, E, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, E, E, F, T, T, F] [([E, T, E, F, T, F, E, E, E, E, F, T, T, F], [E, T, F, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7371 trivial)

theorem z_7388 : le (tf [E, T, T, F, E, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, E, E, T, F, E, T, F] [([E, T, E, F, T, E, F, E, E, T, F, E, T, F], [E, T, F, E, T, E, F, E, E, T, F, E, T, F]), ([E, T, T, F, E, E, F, E, E, E, F, T, T, F], [E, T, T, F, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7372 (And.intro z_7387 trivial))

theorem z_7389 : le (tf [E, T, T, F, E, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, F, E, T, F, T, E, F] [([E, T, E, F, T, E, E, F, E, T, F, T, E, F], [E, T, F, E, T, E, E, F, E, T, F, T, E, F]), ([E, T, T, F, E, E, E, F, E, T, F, E, T, F], [E, T, T, F, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7373 (And.intro z_7388 trivial))

theorem z_7390 : le (tf [T, E, F, E, T, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, F, E, T, F, E, T, F] [([E, T, F, E, T, E, E, F, E, T, F, E, T, F], [E, T, F, E, T, E, F, E, E, T, F, E, T, F]), ([T, E, F, E, E, T, E, F, E, T, F, E, T, F], [T, F, E, E, E, T, E, F, E, T, F, E, T, F]), ([T, E, F, E, T, E, E, F, E, E, F, T, T, F], [T, F, E, E, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7372 (And.intro z_6463 (And.intro z_7383 trivial)))

theorem z_7391 : le (tf [T, F, T, E, E, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, E, E, F, T, T, F] [([T, F, E, T, E, E, E, F, E, E, F, T, T, F], [T, F, E, T, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7326 trivial)

theorem z_7392 : le (tf [T, E, T, F, E, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, F, E, T, F, E, T, F] [([E, T, T, F, E, E, E, F, E, T, F, E, T, F], [E, T, T, F, E, E, F, E, E, T, F, E, T, F]), ([T, E, E, F, T, E, E, F, E, T, F, E, T, F], [T, E, F, E, T, E, E, F, E, T, F, E, T, F]), ([T, E, T, F, E, E, E, F, E, E, F, T, T, F], [T, F, T, E, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7388 (And.intro z_7390 (And.intro z_7391 trivial)))

theorem z_7393 : le (tf [T, E, T, F, E, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, F, T, F, T, E, F] [([E, T, T, F, E, E, E, E, F, T, F, T, E, F], [E, T, T, F, E, E, E, F, E, T, F, T, E, F]), ([T, E, E, F, T, E, E, E, F, T, F, T, E, F], [T, E, F, E, T, E, E, E, F, T, F, T, E, F]), ([T, E, T, F, E, E, E, E, F, T, F, E, T, F], [T, E, T, F, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7389 (And.intro z_7385 (And.intro z_7392 trivial)))

theorem z_7394 : le (tf [T, E, T, F, E, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, T, F, E, E, T, F, F] [([E, T, T, F, E, E, E, T, F, E, E, T, F, F], [E, T, T, F, E, E, F, T, E, E, E, T, F, F]), ([T, E, E, F, T, E, E, T, F, E, E, T, F, F], [T, E, F, E, T, E, E, T, F, E, E, T, F, F]), ([T, E, T, F, E, E, E, E, F, T, E, T, F, F], [T, E, T, F, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7342 (And.intro z_7386 (And.intro z_7393 trivial)))

theorem z_7395 : le (tf [T, T, E, F, E, E, E, T, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, T, E, F, E, T, F, F] [([T, E, T, F, E, E, E, T, E, F, E, T, F, F], [T, E, T, F, E, E, E, T, F, E, E, T, F, F]), ([T, T, E, F, E, E, E, E, T, F, E, T, F, F], [T, T, E, F, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7394 (And.intro z_7332 trivial))

theorem z_7396 : le (tf [F, E, E, E, F, E, T, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, T, E, E, T, F, F] [([F, E, E, E, F, E, T, T, E, T, E, T, F, F], [F, E, E, E, F, E, T, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7346 trivial)

theorem z_7397 : le (tf [F, E, E, E, T, F, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, T, E, E, T, F, F] [([F, E, E, E, E, F, T, T, T, E, E, T, F, F], [F, E, E, E, F, E, T, T, T, E, E, T, F, F]), ([F, E, E, E, T, F, E, T, E, T, E, T, F, F], [F, E, E, E, T, F, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7396 (And.intro z_7353 trivial))

theorem z_7398 : le (tf [F, E, E, E, T, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, E, E, T, F, F] [([F, E, E, E, T, E, F, T, T, E, E, T, F, F], [F, E, E, E, T, F, E, T, T, E, E, T, F, F]), ([F, E, E, E, T, T, F, E, E, T, E, T, F, F], [F, E, E, E, T, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7397 (And.intro z_7354 trivial))

theorem z_7399 : le (tf [F, E, E, E, T, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, E, E, T, F, F] [([F, E, E, E, T, T, E, F, T, E, E, T, F, F], [F, E, E, E, T, T, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7398 trivial)

theorem z_7400 : le (tf [F, E, E, T, E, T, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, E, F, E, E, T, F, F] [([F, E, E, E, T, T, T, E, F, E, E, T, F, F], [F, E, E, E, T, T, T, F, E, E, E, T, F, F]), ([F, E, E, T, E, T, E, T, F, E, E, T, F, F], [F, E, E, T, E, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7399 (And.intro z_7335 trivial))

theorem z_7401 : le (tf [E, F, E, T, T, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, E, F, E, E, T, F, F] [([E, F, E, T, E, T, T, E, F, E, E, T, F, F], [F, E, E, T, E, T, T, E, F, E, E, T, F, F]), ([E, F, E, T, T, E, E, T, F, E, E, T, F, F], [E, F, E, T, T, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7400 (And.intro z_7336 trivial))

theorem z_7402 : le (tf [F, E, E, T, E, T, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, E, E, T, F, F] [([F, E, E, E, T, T, E, F, T, E, E, T, F, F], [F, E, E, E, T, T, F, E, T, E, E, T, F, F]), ([F, E, E, T, E, E, T, F, T, E, E, T, F, F], [F, E, E, T, E, F, T, E, T, E, E, T, F, F]), ([F, E, E, T, E, T, E, F, E, T, E, T, F, F], [F, E, E, T, E, T, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7398 (And.intro z_7253 (And.intro z_7355 trivial)))

theorem z_7403 : le (tf [E, F, E, T, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, E, E, T, F, F] [([E, F, E, E, T, T, T, F, E, E, E, T, F, F], [F, E, E, E, T, T, T, F, E, E, E, T, F, F]), ([E, F, E, T, E, T, E, F, T, E, E, T, F, F], [F, E, E, T, E, T, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7399 (And.intro z_7402 trivial))

theorem z_7404 : le (tf [F, E, E, T, E, E, F, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, E, E, T, F, F] [([F, E, E, E, T, E, F, T, T, E, E, T, F, F], [F, E, E, E, T, F, E, T, T, E, E, T, F, F]), ([F, E, E, T, E, E, F, T, E, T, E, T, F, F], [F, E, E, T, E, E, F, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7397 (And.intro z_7360 trivial))

theorem z_7405 : le (tf [E, F, E, T, E, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, E, E, T, F, F] [([E, F, E, E, T, T, F, E, T, E, E, T, F, F], [F, E, E, E, T, T, F, E, T, E, E, T, F, F]), ([E, F, E, T, E, E, F, T, T, E, E, T, F, F], [F, E, E, T, E, E, F, T, T, E, E, T, F, F]), ([E, F, E, T, E, T, F, E, E, T, E, T, F, F], [E, F, E, T, E, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7398 (And.intro z_7404 (And.intro z_7361 trivial)))

theorem z_7406 : le (tf [F, E, T, E, E, F, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, E, E, T, F, F] [([F, E, E, T, E, F, E, T, T, E, E, T, F, F], [F, E, E, T, F, E, E, T, T, E, E, T, F, F]), ([F, E, T, E, E, F, E, T, E, T, E, T, F, F], [F, E, T, E, E, F, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7251 (And.intro z_7317 trivial))

theorem z_7407 : le (tf [F, T, E, E, E, E, F, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, E, E, T, F, F] [([F, E, T, E, E, E, F, T, T, E, E, T, F, F], [F, E, T, E, E, F, E, T, T, E, E, T, F, F]), ([F, T, E, E, E, E, F, T, E, T, E, T, F, F], [F, T, E, E, E, E, F, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7406 (And.intro z_7366 trivial))

theorem z_7408 : le (tf [E, T, F, E, E, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, E, E, T, F, F] [([E, E, F, T, E, T, F, E, T, E, E, T, F, F], [E, F, E, T, E, T, F, E, T, E, E, T, F, F]), ([E, T, F, E, E, E, F, T, T, E, E, T, F, F], [F, T, E, E, E, E, F, T, T, E, E, T, F, F]), ([E, T, F, E, E, T, F, E, E, T, E, T, F, F], [E, T, F, E, E, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7405 (And.intro z_7407 (And.intro z_7367 trivial)))

theorem z_7409 : le (tf [E, T, F, E, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, E, E, T, F, F] [([E, E, F, T, E, T, T, F, E, E, E, T, F, F], [E, F, E, T, E, T, T, F, E, E, E, T, F, F]), ([E, T, F, E, E, T, E, F, T, E, E, T, F, F], [E, T, F, E, E, T, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7403 (And.intro z_7408 trivial))

theorem z_7410 : le (tf [E, T, F, E, T, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, E, F, E, E, T, F, F] [([E, E, F, T, T, E, T, E, F, E, E, T, F, F], [E, F, E, T, T, E, T, E, F, E, E, T, F, F]), ([E, T, F, E, E, T, T, E, F, E, E, T, F, F], [E, T, F, E, E, T, T, F, E, E, E, T, F, F]), ([E, T, F, E, T, E, E, T, F, E, E, T, F, F], [E, T, F, E, T, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7401 (And.intro z_7409 (And.intro z_7341 trivial)))

theorem z_7411 : le (tf [E, T, T, F, E, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, E, F, E, E, T, F, F] [([E, T, E, F, T, E, T, E, F, E, E, T, F, F], [E, T, F, E, T, E, T, E, F, E, E, T, F, F]), ([E, T, T, F, E, E, E, T, F, E, E, T, F, F], [E, T, T, F, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7410 (And.intro z_7342 trivial))

theorem z_7412 : le (tf [T, E, F, E, E, T, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, E, F, E, E, T, F, F] [([E, T, F, E, E, T, T, E, F, E, E, T, F, F], [E, T, F, E, E, T, T, F, E, E, E, T, F, F]), ([T, E, F, E, E, T, E, T, F, E, E, T, F, F], [T, E, F, E, E, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7409 (And.intro z_7343 trivial))

theorem z_7413 : le (tf [T, E, F, E, T, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, E, E, F, E, T, F, F] [([E, T, F, E, T, E, T, E, E, F, E, T, F, F], [E, T, F, E, T, E, T, E, F, E, E, T, F, F]), ([T, E, F, E, E, T, T, E, E, F, E, T, F, F], [T, E, F, E, E, T, T, E, F, E, E, T, F, F]), ([T, E, F, E, T, E, E, T, E, F, E, T, F, F], [T, E, F, E, T, E, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7410 (And.intro z_7412 (And.intro z_7386 trivial)))

theorem z_7414 : le (tf [T, E, T, F, E, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, E, F, E, T, F, F] [([E, T, T, F, E, E, T, E, E, F, E, T, F, F], [E, T, T, F, E, E, T, E, F, E, E, T, F, F]), ([T, E, E, F, T, E, T, E, E, F, E, T, F, F], [T, E, F, E, T, E, T, E, E, F, E, T, F, F]), ([T, E, T, F, E, E, E, T, E, F, E, T, F, F], [T, E, T, F, E, E, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7411 (And.intro z_7413 (And.intro z_7394 trivial)))

theorem z_7415 : le (tf [T, T, E, E, F, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, E, E, F, E, T, F, F] [([T, E, T, E, F, E, T, E, E, F, E, T, F, F], [T, E, T, F, E, E, T, E, E, F, E, T, F, F]), ([T, T, E, E, F, E, E, T, E, F, E, T, F, F], [T, T, E, F, E, E, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7414 (And.intro z_7395 trivial))

theorem z_7416 : le (tf [E, T, T, F, T, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, E, E, F, E, E, T, F, F] [([E, T, T, F, E, T, E, E, F, E, E, T, F, F], [E, T, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7297 trivial)

theorem z_7417 : le (tf [T, E, T, F, T, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, E, E, F, E, T, F, F] [([E, T, T, F, T, E, E, E, E, F, E, T, F, F], [E, T, T, F, T, E, E, E, F, E, E, T, F, F]), ([T, E, T, F, E, T, E, E, E, F, E, T, F, F], [T, E, T, F, E, T, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7416 (And.intro z_7299 trivial))

theorem z_7418 : le (tf [T, T, E, E, T, F, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, E, E, F, E, T, F, F] [([T, E, T, E, T, F, E, E, E, F, E, T, F, F], [T, E, T, F, T, E, E, E, E, F, E, T, F, F]), ([T, T, E, E, E, F, T, E, E, F, E, T, F, F], [T, T, E, E, F, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7417 (And.intro z_7415 trivial))

theorem z_7419 : le (tf [T, T, F, E, E, E, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, T, E, F, T, E, F] [([T, E, F, T, E, E, F, E, T, E, F, T, E, F], [T, E, F, T, E, E, F, E, T, F, E, T, E, F]), ([T, T, F, E, E, E, F, E, E, T, F, T, E, F], [T, T, F, E, E, F, E, E, E, T, F, T, E, F]), ([T, T, F, E, E, E, F, E, T, E, F, E, T, F], [T, T, F, E, E, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4912 (And.intro z_7157 (And.intro z_7159 trivial)))

theorem z_7420 : le (tf [T, F, E, T, E, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, T, E, E, E, F, E, T, F] [([E, F, T, T, E, F, T, E, E, E, F, E, T, F], [E, F, T, T, F, E, T, E, E, E, F, E, T, F]), ([T, F, E, E, T, F, T, E, E, E, F, E, T, F], [T, F, E, E, T, F, T, E, E, F, E, E, T, F]), ([T, F, E, T, E, F, E, T, E, E, F, E, T, F], [T, F, E, T, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6135 (And.intro z_4903 (And.intro z_7108 trivial)))

theorem z_7421 : le (tf [T, T, F, E, E, F, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, T, E, E, E, F, E, T, F] [([T, E, F, T, E, F, T, E, E, E, F, E, T, F], [T, F, E, T, E, F, T, E, E, E, F, E, T, F]), ([T, T, F, E, E, F, E, T, E, E, F, E, T, F], [T, T, F, E, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7420 (And.intro z_7109 trivial))

theorem z_7422 : le (tf [T, T, F, E, E, E, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, T, F, E, E, F, T, E, F] [([T, E, F, T, E, E, T, F, E, E, F, T, E, F], [T, E, F, T, E, E, T, F, E, F, E, T, E, F]), ([T, T, F, E, E, E, E, F, T, E, F, T, E, F], [T, T, F, E, E, E, F, E, T, E, F, T, E, F]), ([T, T, F, E, E, E, T, F, E, E, F, E, T, F], [T, T, F, E, E, F, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4917 (And.intro z_7419 (And.intro z_7421 trivial)))

theorem z_7423 : le (tf [T, T, F, E, E, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, E, F, E, E, E, T, F, F] [([T, E, F, T, E, T, E, F, E, E, E, T, F, F], [T, E, F, T, E, T, E, F, E, E, F, T, E, F]), ([T, T, F, E, E, E, T, F, E, E, E, T, F, F], [T, T, F, E, E, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4921 (And.intro z_7422 trivial))

theorem z_7424 : le (tf [T, T, E, F, E, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, F, E, E, T, E, F, F] [([T, E, T, F, E, T, E, F, E, E, T, E, F, F], [T, E, T, F, E, T, E, F, E, E, T, F, E, F]), ([T, T, E, F, E, E, T, F, E, E, T, E, F, F], [T, T, E, F, E, F, T, E, E, E, T, E, F, F]), ([T, T, E, F, E, T, E, F, E, E, E, T, F, F], [T, T, F, E, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6755 (And.intro z_7215 (And.intro z_7423 trivial)))

theorem z_7425 : le (tf [T, T, E, F, E, T, E, E, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, F, T, E, E, F, F] [([T, E, T, F, E, T, E, E, F, T, E, E, F, F], [T, E, T, F, E, T, E, E, F, T, E, F, E, F]), ([T, T, E, F, E, E, T, E, F, T, E, E, F, F], [T, T, E, F, E, E, T, F, E, T, E, E, F, F]), ([T, T, E, F, E, T, E, E, F, E, T, E, F, F], [T, T, E, F, E, T, E, F, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6756 (And.intro z_7216 (And.intro z_7424 trivial)))

theorem z_7426 : le (tf [T, T, E, F, T, E, E, E, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, E, E, T, F, E, F, F] [([T, E, T, F, T, E, E, E, E, T, F, E, F, F], [T, E, T, F, T, E, E, E, E, T, F, F, E, F]), ([T, T, E, F, E, T, E, E, E, T, F, E, F, F], [T, T, E, F, E, T, E, E, F, T, E, E, F, F]), ([T, T, E, F, T, E, E, E, E, E, F, T, F, F], [T, T, E, F, T, E, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6757 (And.intro z_7425 (And.intro z_7014 trivial)))

theorem z_7427 : le (tf [E, F, E, T, T, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, E, F, E, E, T, F, F] [([E, F, E, T, T, E, T, E, F, E, E, T, F, F], [E, F, E, T, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6873 trivial)

theorem z_7428 : le (tf [E, T, F, E, T, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, E, F, E, E, T, F, F] [([E, E, F, T, T, T, E, E, F, E, E, T, F, F], [E, F, E, T, T, T, E, E, F, E, E, T, F, F]), ([E, T, F, E, T, E, T, E, F, E, E, T, F, F], [E, T, F, E, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7427 (And.intro z_6891 trivial))

theorem z_7429 : le (tf [E, T, T, F, E, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, E, F, E, E, T, F, F] [([E, T, E, F, T, T, E, E, F, E, E, T, F, F], [E, T, F, E, T, T, E, E, F, E, E, T, F, F]), ([E, T, T, F, E, E, T, E, F, E, E, T, F, F], [E, T, T, F, E, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7428 (And.intro z_6903 trivial))

theorem z_7430 : le (tf [E, T, T, T, F, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, E, F, E, E, T, F, F] [([E, T, T, E, F, T, E, E, F, E, E, T, F, F], [E, T, T, F, E, T, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7429 trivial)

theorem z_7431 : le (tf [F, E, E, F, E, E, T, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, E, T, F, T, E, F] [([F, E, E, F, E, E, T, E, T, T, F, T, E, F], [F, E, E, F, E, E, T, E, T, T, F, T, F, E]), ([F, E, E, F, E, E, T, T, E, T, F, E, T, F], [F, E, E, F, E, E, T, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1384 (And.intro z_5244 trivial))

theorem z_7432 : le (tf [F, E, E, F, E, E, T, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, T, E, E, T, F, F] [([F, E, E, F, E, E, T, T, E, T, E, T, F, F], [F, E, E, F, E, E, T, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7431 trivial)

theorem z_7433 : le (tf [F, E, E, E, F, T, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, E, T, F, T, E, F] [([F, E, E, E, F, E, T, T, E, T, F, T, E, F], [F, E, E, F, E, E, T, T, E, T, F, T, E, F]), ([F, E, E, E, F, T, E, E, T, T, F, T, E, F], [F, E, E, E, F, T, E, E, T, T, F, T, F, E]), ([F, E, E, E, F, T, E, T, E, T, F, E, T, F], [F, E, E, E, F, T, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7431 (And.intro z_1385 (And.intro z_5224 trivial)))

theorem z_7434 : le (tf [F, E, E, E, F, T, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, T, T, E, E, T, F, F] [([F, E, E, E, F, E, T, T, T, E, E, T, F, F], [F, E, E, F, E, E, T, T, T, E, E, T, F, F]), ([F, E, E, E, F, T, E, T, E, T, E, T, F, F], [F, E, E, E, F, T, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7432 (And.intro z_7433 trivial))

theorem z_7435 : le (tf [E, F, E, T, F, E, E, T, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, E, T, F, T, E, F] [([E, F, E, E, F, T, E, T, E, T, F, T, E, F], [F, E, E, E, F, T, E, T, E, T, F, T, E, F]), ([E, F, E, T, F, E, E, E, T, T, F, T, E, F], [E, F, E, T, F, E, E, E, T, T, F, T, F, E]), ([E, F, E, T, F, E, E, T, E, T, F, E, T, F], [E, F, E, T, F, E, E, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7433 (And.intro z_1386 (And.intro z_5226 trivial)))

theorem z_7436 : le (tf [E, F, E, T, F, E, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, T, T, E, E, T, F, F] [([E, F, E, E, F, T, E, T, T, E, E, T, F, F], [F, E, E, E, F, T, E, T, T, E, E, T, F, F]), ([E, F, E, T, F, E, E, T, E, T, E, T, F, F], [E, F, E, T, F, E, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7434 (And.intro z_7435 trivial))

theorem z_7437 : le (tf [E, F, T, E, E, F, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, T, T, E, E, T, F, F] [([E, F, E, T, E, F, E, T, T, E, E, T, F, F], [E, F, E, T, F, E, E, T, T, E, E, T, F, F]), ([E, F, T, E, E, F, E, T, E, T, E, T, F, F], [E, F, T, E, E, F, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7436 (And.intro z_4156 trivial))

theorem z_7438 : le (tf [E, F, T, E, E, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, F, E, T, E, E, T, F, F] [([E, F, E, T, E, T, F, E, T, E, E, T, F, F], [E, F, E, T, F, T, E, E, T, E, E, T, F, F]), ([E, F, T, E, E, E, F, T, T, E, E, T, F, F], [E, F, T, E, E, F, E, T, T, E, E, T, F, F]), ([E, F, T, E, E, T, F, E, E, T, E, T, F, F], [E, F, T, E, E, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6870 (And.intro z_7437 (And.intro z_4161 trivial)))

theorem z_7439 : le (tf [E, F, T, E, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, T, F, E, E, E, T, F, F] [([E, F, E, T, E, T, T, F, E, E, E, T, F, F], [F, E, E, T, E, T, T, F, E, E, E, T, F, F]), ([E, F, T, E, E, T, E, F, T, E, E, T, F, F], [E, F, T, E, E, T, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6865 (And.intro z_7438 trivial))

theorem z_7440 : le (tf [E, F, T, E, T, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, T, E, F, E, E, T, F, F] [([E, F, E, T, T, E, T, E, F, E, E, T, F, F], [E, F, E, T, T, E, T, F, E, E, E, T, F, F]), ([E, F, T, E, E, T, T, E, F, E, E, T, F, F], [E, F, T, E, E, T, T, F, E, E, E, T, F, F]), ([E, F, T, E, T, E, E, T, F, E, E, T, F, F], [E, F, T, E, T, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6873 (And.intro z_7439 (And.intro z_6944 trivial)))

theorem z_7441 : le (tf [T, F, E, E, E, T, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, E, F, E, E, T, F, F] [([E, F, T, E, E, T, T, E, F, E, E, T, F, F], [E, F, T, E, E, T, T, F, E, E, E, T, F, F]), ([T, F, E, E, E, T, E, T, F, E, E, T, F, F], [T, F, E, E, E, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7439 (And.intro z_6954 trivial))

theorem z_7442 : le (tf [T, F, E, E, T, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, E, E, F, E, T, F, F] [([E, F, T, E, T, E, T, E, E, F, E, T, F, F], [E, F, T, E, T, E, T, E, F, E, E, T, F, F]), ([T, F, E, E, E, T, T, E, E, F, E, T, F, F], [T, F, E, E, E, T, T, E, F, E, E, T, F, F]), ([T, F, E, E, T, E, E, T, E, F, E, T, F, F], [T, F, E, E, T, E, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7440 (And.intro z_7441 (And.intro z_6958 trivial)))

theorem z_7443 : le (tf [T, E, F, E, T, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, E, F, E, T, F, F] [([E, T, F, E, T, T, E, E, E, F, E, T, F, F], [E, T, F, E, T, T, E, E, F, E, E, T, F, F]), ([T, E, F, E, T, E, T, E, E, F, E, T, F, F], [T, F, E, E, T, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7428 (And.intro z_7442 trivial))

theorem z_7444 : le (tf [T, E, T, F, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, E, F, E, T, F, F] [([E, T, T, F, E, T, E, E, E, F, E, T, F, F], [E, T, T, F, E, T, E, E, F, E, E, T, F, F]), ([T, E, E, F, T, T, E, E, E, F, E, T, F, F], [T, E, F, E, T, T, E, E, E, F, E, T, F, F]), ([T, E, T, F, E, E, T, E, E, F, E, T, F, F], [T, F, T, E, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7429 (And.intro z_7443 (And.intro z_6980 trivial)))

theorem z_7445 : le (tf [T, E, T, T, F, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, E, E, F, E, T, F, F] [([E, T, T, T, F, E, E, E, E, F, E, T, F, F], [E, T, T, T, F, E, E, E, F, E, E, T, F, F]), ([T, E, T, E, F, T, E, E, E, F, E, T, F, F], [T, E, T, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7430 (And.intro z_7444 trivial))

theorem z_7446 : le (tf [T, T, E, F, E, T, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, E, E, F, T, F, F] [([T, E, T, F, E, T, E, E, E, E, F, T, F, F], [T, E, T, F, E, T, E, E, E, F, E, T, F, F]), ([T, T, E, F, E, E, T, E, E, E, F, T, F, F], [T, T, E, F, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7444 (And.intro z_6981 trivial))

theorem z_7447 : le (tf [T, T, E, T, F, E, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, E, E, E, F, T, F, F] [([T, E, T, T, F, E, E, E, E, E, F, T, F, F], [T, E, T, T, F, E, E, E, E, F, E, T, F, F]), ([T, T, E, E, F, T, E, E, E, E, F, T, F, F], [T, T, E, F, E, T, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7445 (And.intro z_7446 trivial))

theorem z_7448 : le (tf [T, T, E, T, E, F, E, E, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, E, F, E, E, E, T, F, E, F, F] [([T, E, T, T, E, F, E, E, E, T, F, E, F, F], [T, E, T, T, E, F, E, E, E, T, F, F, E, F]), ([T, T, E, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, F, T, E, E, E, E, T, F, E, F, F]), ([T, T, E, T, E, F, E, E, E, E, F, T, F, F], [T, T, E, T, F, E, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6758 (And.intro z_7426 (And.intro z_7447 trivial)))

theorem z_7449 : le (tf [T, T, E, F, E, E, E, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, T, F, T, E, E, F, F] [([T, E, T, F, E, E, E, T, F, T, E, E, F, F], [T, E, T, F, E, E, E, T, F, T, E, F, E, F]), ([T, T, E, F, E, E, E, T, F, E, T, E, F, F], [T, T, E, F, E, E, F, T, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6791 (And.intro z_7217 trivial))

theorem z_7450 : le (tf [T, T, E, F, E, E, T, E, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, E, T, F, E, F, F] [([T, E, T, F, E, E, T, E, E, T, F, E, F, F], [T, E, T, F, E, E, T, E, E, T, F, F, E, F]), ([T, T, E, F, E, E, E, T, E, T, F, E, F, F], [T, T, E, F, E, E, E, T, F, T, E, E, F, F]), ([T, T, E, F, E, E, T, E, E, E, F, T, F, F], [T, T, E, F, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6792 (And.intro z_7449 (And.intro z_6981 trivial)))

theorem z_7451 : le (tf [T, T, E, E, F, T, E, E, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, E, E, E, T, F, E, F, F] [([T, E, T, E, F, T, E, E, E, T, F, E, F, F], [T, E, T, E, F, T, E, E, E, T, F, F, E, F]), ([T, T, E, E, F, E, T, E, E, T, F, E, F, F], [T, T, E, F, E, E, T, E, E, T, F, E, F, F]), ([T, T, E, E, F, T, E, E, E, E, F, T, F, F], [T, T, E, F, E, T, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6793 (And.intro z_7450 (And.intro z_7446 trivial)))

theorem z_7452 : le (tf [T, T, F, E, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, E, E, E, E, F, T, F] [([T, E, F, T, T, F, E, E, E, E, E, F, T, F], [T, F, E, T, T, F, E, E, E, E, E, F, T, F]), ([T, T, F, E, E, F, T, E, E, E, E, F, T, F], [T, T, F, E, E, F, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6807 (And.intro z_7421 trivial))

theorem z_7453 : le (tf [T, T, E, F, T, F, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, E, E, E, T, F, E, F] [([T, E, T, F, T, F, E, E, E, E, T, F, E, F], [T, E, T, F, T, F, E, E, E, F, T, E, E, F]), ([T, T, E, F, E, F, T, E, E, E, T, F, E, F], [T, T, E, F, E, F, T, E, E, F, T, E, E, F]), ([T, T, E, F, T, F, E, E, E, E, E, F, T, F], [T, T, F, E, T, F, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6800 (And.intro z_7150 (And.intro z_7452 trivial)))

theorem z_7454 : le (tf [T, T, E, F, T, F, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, E, E, T, E, E, F, F] [([T, E, T, F, T, F, E, E, E, T, E, E, F, F], [T, E, T, F, T, F, E, E, E, T, E, F, E, F]), ([T, T, E, F, E, F, T, E, E, T, E, E, F, F], [T, T, E, F, E, F, T, E, E, T, E, F, E, F]), ([T, T, E, F, T, F, E, E, E, E, T, E, F, F], [T, T, E, F, T, F, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6801 (And.intro z_7151 (And.intro z_7453 trivial)))

theorem z_7455 : le (tf [E, T, T, F, T, F, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, E, F, E, E, T, F] [([E, T, T, F, E, F, T, E, E, F, E, E, T, F], [E, T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6111 trivial)

theorem z_7456 : le (tf [T, E, T, F, T, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, E, F, E, T, F] [([E, T, T, F, T, F, E, E, E, E, F, E, T, F], [E, T, T, F, T, F, E, E, E, F, E, E, T, F]), ([T, E, T, F, E, F, T, E, E, E, F, E, T, F], [T, E, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7455 (And.intro z_6113 trivial))

theorem z_7457 : le (tf [T, T, E, F, F, E, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, T, E, E, E, E, F, T, F] [([T, E, T, F, F, E, T, E, E, E, E, F, T, F], [T, E, T, F, F, E, T, E, E, E, F, E, T, F]), ([T, T, E, F, F, E, E, T, E, E, E, F, T, F], [T, T, E, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6113 (And.intro z_7125 trivial))

theorem z_7458 : le (tf [T, T, E, F, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, E, E, E, E, F, T, F] [([T, E, T, F, T, F, E, E, E, E, E, F, T, F], [T, E, T, F, T, F, E, E, E, E, F, E, T, F]), ([T, T, E, F, E, F, T, E, E, E, E, F, T, F], [T, T, E, F, F, E, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7456 (And.intro z_7457 trivial))

theorem z_7459 : le (tf [E, F, T, T, T, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, E, F, E, E, E, T, F] [([E, F, T, T, E, F, T, E, F, E, E, E, T, F], [E, F, T, T, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4592 trivial)

theorem z_7460 : le (tf [T, F, E, T, T, F, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, E, E, F, E, E, T, F] [([E, F, T, T, T, F, E, E, E, F, E, E, T, F], [E, F, T, T, T, F, E, E, F, E, E, E, T, F]), ([T, F, E, T, E, F, T, E, E, F, E, E, T, F], [T, F, E, T, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7459 (And.intro z_6038 trivial))

theorem z_7461 : le (tf [T, F, T, E, T, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, E, E, E, E, F, E, T, F] [([T, F, E, T, T, F, E, E, E, E, F, E, T, F], [T, F, E, T, T, F, E, E, E, F, E, E, T, F]), ([T, F, T, E, E, F, T, E, E, E, F, E, T, F], [T, F, T, E, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7460 (And.intro z_6039 trivial))

theorem z_7462 : le (tf [T, E, T, F, T, F, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, E, F, T, E, F] [([E, T, T, F, T, F, E, E, E, E, F, T, E, F], [E, T, T, F, T, F, E, E, E, E, F, T, F, E]), ([T, E, T, F, E, F, T, E, E, E, F, T, E, F], [T, E, T, F, F, E, T, E, E, E, F, T, E, F]), ([T, E, T, F, T, F, E, E, E, E, F, E, T, F], [T, F, T, E, T, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3876 (And.intro z_6040 (And.intro z_7461 trivial)))

theorem z_7463 : le (tf [T, T, E, F, T, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, E, E, E, E, T, F, F] [([T, E, T, F, T, F, E, E, E, E, E, T, F, F], [T, E, T, F, T, F, E, E, E, E, F, T, E, F]), ([T, T, E, F, E, F, T, E, E, E, E, T, F, F], [T, T, E, F, F, E, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7462 (And.intro z_7214 trivial))

theorem z_7464 : le (tf [T, T, E, F, T, E, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, F, E, E, E, T, E, F, F] [([T, E, T, F, T, E, F, E, E, E, T, E, F, F], [T, E, T, F, T, E, F, E, E, E, T, F, E, F]), ([T, T, E, F, E, T, F, E, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, E, T, F, E, F]), ([T, T, E, F, T, E, F, E, E, E, E, T, F, F], [T, T, E, F, T, F, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6809 (And.intro z_7144 (And.intro z_7463 trivial)))

theorem z_7465 : le (tf [E, T, T, F, T, F, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, E, E, E, E, F, T, E, F] [([E, T, T, F, E, F, T, E, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, E, F, T, E, F]), ([E, T, T, F, T, F, E, E, E, E, F, E, T, F], [E, T, T, F, T, F, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7232 (And.intro z_7455 trivial))

theorem z_7466 : le (tf [T, E, T, F, T, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, E, E, E, E, T, F, F] [([E, T, T, F, T, F, E, E, E, E, E, T, F, F], [E, T, T, F, T, F, E, E, E, E, F, T, E, F]), ([T, E, T, F, E, F, T, E, E, E, E, T, F, F], [T, E, T, F, F, E, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7465 (And.intro z_7233 trivial))

theorem z_7467 : le (tf [T, T, E, F, T, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, F, E, E, E, E, T, F, F] [([T, E, T, F, T, E, F, E, E, E, E, T, F, F], [T, E, T, F, T, F, E, E, E, E, E, T, F, F]), ([T, T, E, F, E, T, F, E, E, E, E, T, F, F], [T, T, E, F, E, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7466 (And.intro z_7133 trivial))

theorem z_7468 : le (tf [E, T, F, T, T, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, E, F, E, E, E, E, T, F, F] [([E, T, F, T, E, T, F, E, E, E, E, T, F, F], [E, T, F, T, E, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_4813 trivial)

theorem z_7469 : le (tf [T, E, F, T, T, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, E, E, F, E, E, E, T, F, F] [([E, T, F, T, T, E, E, F, E, E, E, T, F, F], [E, T, F, T, T, E, F, E, E, E, E, T, F, F]), ([T, E, F, T, E, T, E, F, E, E, E, T, F, F], [T, E, F, T, E, T, E, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7468 (And.intro z_4921 trivial))

theorem z_7470 : le (tf [T, T, F, E, T, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, E, E, E, F, E, E, T, F, F] [([T, E, F, T, T, E, E, E, F, E, E, T, F, F], [T, E, F, T, T, E, E, F, E, E, E, T, F, F]), ([T, T, F, E, E, T, E, E, F, E, E, T, F, F], [T, T, F, E, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7469 (And.intro z_7423 trivial))

theorem z_7471 : le (tf [T, T, E, F, T, E, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, E, F, E, T, E, F, F] [([T, E, T, F, T, E, E, E, F, E, T, E, F, F], [T, E, T, F, T, E, E, E, F, E, T, F, E, F]), ([T, T, E, F, E, T, E, E, F, E, T, E, F, F], [T, T, E, F, E, T, E, F, E, E, T, E, F, F]), ([T, T, E, F, T, E, E, E, F, E, E, T, F, F], [T, T, F, E, T, E, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6817 (And.intro z_7424 (And.intro z_7470 trivial)))

theorem z_7472 : le (tf [T, T, E, F, E, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, E, E, T, F, F] [([T, E, T, F, E, T, F, E, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, F, T, E, F]), ([T, T, E, F, E, E, F, T, E, E, E, T, F, F], [T, T, F, E, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6084 (And.intro z_7011 trivial))

theorem z_7473 : le (tf [E, T, T, F, F, T, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, E, T, F, F] [([E, T, T, F, F, E, T, E, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7232 trivial)

theorem z_7474 : le (tf [T, E, T, F, E, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, E, E, T, F, F] [([E, T, T, F, E, T, F, E, E, E, E, T, F, F], [E, T, T, F, F, T, E, E, E, E, E, T, F, F]), ([T, E, E, F, T, T, F, E, E, E, E, T, F, F], [T, E, E, F, T, T, F, E, E, E, F, T, E, F]), ([T, E, T, F, E, E, F, T, E, E, E, T, F, F], [T, E, T, F, E, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7473 (And.intro z_5981 (And.intro z_7238 trivial)))

theorem z_7475 : le (tf [T, T, E, F, E, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, F, E, E, E, T, F, F] [([T, E, T, F, E, T, E, F, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, E, T, F, F]), ([T, T, E, F, E, E, T, F, E, E, E, T, F, F], [T, T, E, F, E, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7474 (And.intro z_7234 trivial))

theorem z_7476 : le (tf [T, T, E, F, T, E, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, E, E, E, F, T, F, F] [([T, E, T, F, T, E, E, E, E, E, F, T, F, F], [T, E, T, F, T, E, E, E, E, F, E, T, F, F]), ([T, T, E, F, E, T, E, E, E, E, F, T, F, F], [T, T, E, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7417 (And.intro z_7300 trivial))

theorem z_7477 : le (tf [E, F, E, T, T, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, E, E, F, E, T, F, F] [([E, F, E, T, T, E, T, E, E, F, E, T, F, F], [E, F, E, T, T, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7401 trivial)

theorem z_7478 : le (tf [E, T, F, E, T, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, E, E, F, E, T, F, F] [([E, E, F, T, T, T, E, E, E, F, E, T, F, F], [E, F, E, T, T, T, E, E, E, F, E, T, F, F]), ([E, T, F, E, T, E, T, E, E, F, E, T, F, F], [E, T, F, E, T, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7477 (And.intro z_7410 trivial))

theorem z_7479 : le (tf [E, T, T, F, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, E, E, F, E, T, F, F] [([E, T, E, F, T, T, E, E, E, F, E, T, F, F], [E, T, F, E, T, T, E, E, E, F, E, T, F, F]), ([E, T, T, F, E, E, T, E, E, F, E, T, F, F], [E, T, T, F, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7478 (And.intro z_7411 trivial))

theorem z_7480 : le (tf [E, T, T, T, F, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, E, E, F, E, T, F, F] [([E, T, T, E, F, T, E, E, E, F, E, T, F, F], [E, T, T, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7479 trivial)

theorem z_7481 : le (tf [T, E, F, E, T, T, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, E, E, F, T, F, F] [([E, T, F, E, T, T, E, E, E, E, F, T, F, F], [E, T, F, E, T, T, E, E, E, F, E, T, F, F]), ([T, E, F, E, T, E, T, E, E, E, F, T, F, F], [T, E, F, E, T, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7478 (And.intro z_7413 trivial))

theorem z_7482 : le (tf [T, E, T, F, E, T, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, E, E, F, T, F, F] [([E, T, T, F, E, T, E, E, E, E, F, T, F, F], [E, T, T, F, E, T, E, E, E, F, E, T, F, F]), ([T, E, E, F, T, T, E, E, E, E, F, T, F, F], [T, E, F, E, T, T, E, E, E, E, F, T, F, F]), ([T, E, T, F, E, E, T, E, E, E, F, T, F, F], [T, E, T, F, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7479 (And.intro z_7481 (And.intro z_7414 trivial)))

theorem z_7483 : le (tf [T, E, T, T, F, E, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, E, E, E, F, T, F, F] [([E, T, T, T, F, E, E, E, E, E, F, T, F, F], [E, T, T, T, F, E, E, E, E, F, E, T, F, F]), ([T, E, T, E, F, T, E, E, E, E, F, T, F, F], [T, E, T, F, E, T, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7480 (And.intro z_7482 trivial))

theorem z_7484 : le (tf [T, T, E, T, E, F, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, E, F, E, E, E, E, F, T, F, F] [([T, E, T, T, E, F, E, E, E, E, F, T, F, F], [T, E, T, T, F, E, E, E, E, E, F, T, F, F]), ([T, T, E, E, T, F, E, E, E, E, F, T, F, F], [T, T, E, F, T, E, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7483 (And.intro z_7476 trivial))

theorem z_7485 : le (tf [E, F, E, T, T, F, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, F, T, E, E, F] [([E, F, E, T, E, F, T, E, T, F, T, E, E, F], [F, E, E, T, E, F, T, E, T, F, T, E, E, F]), ([E, F, E, T, T, F, E, E, T, F, E, T, E, F], [E, F, E, T, T, F, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6837 (And.intro z_2501 trivial))

theorem z_7486 : le (tf [E, F, E, T, T, F, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, T, F, E, F] [([E, F, E, T, E, F, T, T, E, E, T, F, E, F], [E, F, E, T, E, F, T, T, E, F, T, E, E, F]), ([E, F, E, T, T, F, E, E, T, E, T, F, E, F], [E, F, E, T, T, F, E, E, T, F, T, E, E, F]), ([E, F, E, T, T, F, E, T, E, E, E, F, T, F], [F, E, E, T, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6293 (And.intro z_7485 (And.intro z_5294 trivial)))

theorem z_7487 : le (tf [E, F, E, T, T, F, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, E, T, E, F, F] [([E, F, E, T, T, F, E, T, E, E, T, E, F, F], [E, F, E, T, T, F, E, T, E, E, T, F, E, F]), ([E, F, E, T, T, F, T, E, E, E, E, T, F, F], [E, F, E, T, T, F, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7486 (And.intro z_6154 trivial))

theorem z_7488 : le (tf [E, F, E, T, T, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, E, T, E, F, F] [([E, F, E, T, T, E, T, F, E, E, T, E, F, F], [E, F, E, T, T, F, T, E, E, E, T, E, F, F]), ([E, F, E, T, T, T, E, F, E, E, E, T, F, F], [E, F, E, T, T, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7487 (And.intro z_6984 trivial))

theorem z_7489 : le (tf [E, T, F, E, T, F, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, E, T, E, F, F] [([E, E, F, T, T, F, T, E, E, E, T, E, F, F], [E, F, E, T, T, F, T, E, E, E, T, E, F, F]), ([E, T, F, E, T, F, E, T, E, E, T, E, F, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F]), ([E, T, F, E, T, F, T, E, E, E, E, T, F, F], [E, T, F, E, T, F, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7487 (And.intro z_6144 (And.intro z_6155 trivial)))

theorem z_7490 : le (tf [E, T, F, E, T, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, E, T, E, F, F] [([E, E, F, T, T, T, E, F, E, E, T, E, F, F], [E, F, E, T, T, T, E, F, E, E, T, E, F, F]), ([E, T, F, E, T, E, T, F, E, E, T, E, F, F], [E, T, F, E, T, F, T, E, E, E, T, E, F, F]), ([E, T, F, E, T, T, E, F, E, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7488 (And.intro z_7489 (And.intro z_6989 trivial)))

theorem z_7491 : le (tf [E, T, T, F, F, E, E, E, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, T, F, E, F] [([E, T, T, F, F, E, E, E, E, T, T, F, E, F], [E, T, T, F, F, E, E, E, E, T, T, F, F, E]), ([E, T, T, F, F, E, E, E, T, E, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3182 (And.intro z_5310 trivial))

theorem z_7492 : le (tf [E, T, T, F, F, E, E, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, E, F, F] [([E, T, T, F, F, E, E, E, T, E, T, E, F, F], [E, T, T, F, F, E, E, E, T, E, T, F, E, F]), ([E, T, T, F, F, E, E, T, E, E, E, T, F, F], [E, T, T, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7491 (And.intro z_6996 trivial))

theorem z_7493 : le (tf [E, T, T, F, E, F, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, E, E, T, E, F, F] [([E, T, E, F, T, F, T, E, E, E, T, E, F, F], [E, T, F, E, T, F, T, E, E, E, T, E, F, F]), ([E, T, T, F, E, F, E, T, E, E, T, E, F, F], [E, T, T, F, F, E, E, T, E, E, T, E, F, F]), ([E, T, T, F, E, F, T, E, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7489 (And.intro z_7492 (And.intro z_6997 trivial)))

theorem z_7494 : le (tf [E, T, T, F, E, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, F, E, E, T, E, F, F] [([E, T, E, F, T, T, E, F, E, E, T, E, F, F], [E, T, F, E, T, T, E, F, E, E, T, E, F, F]), ([E, T, T, F, E, E, T, F, E, E, T, E, F, F], [E, T, T, F, E, F, T, E, E, E, T, E, F, F]), ([E, T, T, F, E, T, E, F, E, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7490 (And.intro z_7493 (And.intro z_6993 trivial)))

theorem z_7495 : le (tf [E, T, T, T, F, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, F, E, E, E, E, T, F, F] [([E, T, T, E, F, T, F, E, E, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6993 trivial)

theorem z_7496 : le (tf [E, T, T, T, F, E, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, F, E, E, T, E, F, F] [([E, T, T, E, F, T, E, F, E, E, T, E, F, F], [E, T, T, F, E, T, E, F, E, E, T, E, F, F]), ([E, T, T, T, F, E, E, F, E, E, E, T, F, F], [E, T, T, T, F, E, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7494 (And.intro z_7495 trivial))

theorem z_7497 : le (tf [T, E, T, F, E, T, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, E, T, E, F, F] [([E, T, T, F, E, T, E, E, F, E, T, E, F, F], [E, T, T, F, E, T, E, F, E, E, T, E, F, F]), ([T, E, E, F, T, T, E, E, F, E, T, E, F, F], [T, E, E, F, T, T, E, E, F, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, F, E, T, E, F, F], [T, E, T, F, E, E, T, E, F, E, T, F, E, F]), ([T, E, T, F, E, T, E, E, F, E, E, T, F, F], [T, E, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7494 (And.intro z_6118 (And.intro z_6151 (And.intro z_6999 trivial))))

theorem z_7498 : le (tf [T, E, T, T, F, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, F, E, E, E, T, F, F] [([E, T, T, T, F, E, E, F, E, E, E, T, F, F], [E, T, T, T, F, E, F, E, E, E, E, T, F, F]), ([T, E, T, E, F, T, E, F, E, E, E, T, F, F], [T, E, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7495 (And.intro z_6999 trivial))

theorem z_7499 : le (tf [T, E, T, T, F, E, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, E, F, E, T, E, F, F] [([E, T, T, T, F, E, E, E, F, E, T, E, F, F], [E, T, T, T, F, E, E, F, E, E, T, E, F, F]), ([T, E, T, E, F, T, E, E, F, E, T, E, F, F], [T, E, T, F, E, T, E, E, F, E, T, E, F, F]), ([T, E, T, T, F, E, E, E, F, E, E, T, F, F], [T, E, T, T, F, E, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7496 (And.intro z_7497 (And.intro z_7498 trivial)))

theorem z_7500 : le (tf [T, T, F, T, E, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, E, E, E, E, F, E, T, F, F] [([T, T, F, E, T, E, E, E, E, F, E, T, F, F], [T, T, F, E, T, E, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7470 trivial)

theorem z_7501 : le (tf [T, T, E, T, F, E, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, E, E, F, T, E, F, F] [([T, E, T, T, F, E, E, E, E, F, T, E, F, F], [T, E, T, T, F, E, E, E, F, E, T, E, F, F]), ([T, T, E, E, F, T, E, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, E, F, T, E, F, F]), ([T, T, E, T, F, E, E, E, E, F, E, T, F, F], [T, T, F, T, E, E, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7499 (And.intro z_7219 (And.intro z_7500 trivial)))

theorem z_7502 : le (tf [T, T, T, E, F, E, E, E, E, E, T, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, E, E, E, T, F, F, F] [([T, T, E, T, F, E, E, E, E, E, T, F, F, F], [T, T, E, T, F, E, E, E, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7501 trivial)

theorem z_7503 : le (tf [T, T, T, E, E, F, E, E, E, T, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, E, F, E, E, E, T, E, F, F, F] [([T, T, E, T, E, F, E, E, E, T, E, F, F, F], [T, T, E, T, E, F, E, E, E, T, F, E, F, F]), ([T, T, T, E, E, F, E, E, E, E, T, F, F, F], [T, T, T, E, F, E, E, E, E, E, T, F, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7448 (And.intro z_7502 trivial))

theorem z_7504 : le (tf [T, T, F, T, F, F, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7505 : le (tf [T, T, F, T, F, F, E, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, E, E, E, T, E] [([T, T, F, T, F, F, E, F, E, E, E, E, E, T], [T, T, F, T, F, F, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7504 trivial)

theorem z_7506 : le (tf [T, T, F, T, F, F, E, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, E, T, E, E] [([T, T, F, T, F, F, E, E, F, E, E, E, T, E], [T, T, F, T, F, F, E, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7505 trivial)

theorem z_7507 : le (tf [T, T, F, T, F, F, E, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, F, T, E, E, E] [([T, T, F, T, F, F, E, E, E, F, E, T, E, E], [T, T, F, T, F, F, E, E, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7506 trivial)

theorem z_7508 : le (tf [T, T, F, T, F, F, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7509 : le (tf [T, T, F, T, F, F, E, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, E, E, T, E] [([T, T, F, T, F, F, E, E, F, E, E, E, E, T], [T, T, F, T, F, F, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7508 trivial)

theorem z_7510 : le (tf [T, T, F, T, F, F, E, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, F, E, T, E, E] [([T, T, F, T, F, F, E, E, E, F, E, E, T, E], [T, T, F, T, F, F, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7509 trivial)

theorem z_7511 : le (tf [T, T, F, T, F, F, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7512 : le (tf [T, T, F, T, F, F, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, F, T, E] [([T, T, F, T, F, F, E, E, E, E, E, F, E, T], [T, T, F, T, F, F, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7511 trivial)

theorem z_7513 : le (tf [T, T, F, T, F, F, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7514 : le (tf [T, T, F, T, F, F, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, T, F, E] [([T, T, F, T, F, F, E, E, E, E, E, E, F, T], [T, T, F, T, F, F, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7513 trivial)

theorem z_7515 : le (tf [T, T, F, T, F, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, T, E, F] [([T, T, F, T, F, F, E, E, E, E, E, E, T, F], [T, T, F, T, F, F, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7512 trivial)

theorem z_7516 : le (tf [T, T, F, F, F, E, F, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, F, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7517 : le (tf [T, T, F, F, F, E, E, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, E, T, E, T] [([T, T, F, F, F, E, E, F, E, E, E, E, T, T], [T, T, F, F, F, E, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7516 trivial)

theorem z_7518 : le (tf [T, T, F, F, F, E, E, E, F, E, E, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, E, T, T, E] [([T, T, F, F, F, E, E, E, F, E, E, T, E, T], [T, T, F, F, F, E, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7517 trivial)

theorem z_7519 : le (tf [T, T, F, F, F, E, E, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, T, E, E, T] [([T, T, F, F, F, E, E, E, F, E, E, T, E, T], [T, T, F, F, F, E, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7517 trivial)

theorem z_7520 : le (tf [T, T, F, F, F, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, T, E, T, E] [([T, T, F, F, F, E, E, E, E, F, E, T, T, E], [T, T, F, F, F, E, E, E, F, E, E, T, T, E]), ([T, T, F, F, F, E, E, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7518 (And.intro z_7519 trivial))

theorem z_7521 : le (tf [T, T, F, F, F, E, E, E, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7522 : le (tf [T, T, F, F, F, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, E, T, E, T] [([T, T, F, F, F, E, E, E, E, F, E, E, T, T], [T, T, F, F, F, E, E, E, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7521 trivial)

theorem z_7523 : le (tf [T, T, F, F, F, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, F, E, E, T] [([T, T, F, F, F, E, E, E, E, E, F, T, E, T], [T, T, F, F, F, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7522 trivial)

theorem z_7524 : le (tf [T, T, F, F, F, E, E, E, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, F, T, E] [([T, T, F, F, F, E, E, E, E, E, T, F, T, E], [T, T, F, F, F, E, E, E, E, F, T, E, T, E]), ([T, T, F, F, F, E, E, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7520 (And.intro z_7523 trivial))

theorem z_7525 : le (tf [T, T, F, F, E, F, E, E, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, T, F, E, E] [([T, T, F, F, E, F, E, E, E, T, E, F, T, E], [T, T, F, F, F, E, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7524 trivial)

theorem z_7526 : le (tf [T, T, F, F, F, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, E, F, E, T] [([T, T, F, F, F, E, E, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7523 trivial)

theorem z_7527 : le (tf [T, T, F, F, E, F, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, F, T, E] [([T, T, F, F, E, F, E, E, E, T, E, F, T, E], [T, T, F, F, F, E, E, E, E, T, E, F, T, E]), ([T, T, F, F, E, F, E, E, T, E, E, F, E, T], [T, T, F, F, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7524 (And.intro z_7526 trivial))

theorem z_7528 : le (tf [T, T, F, F, E, E, F, E, T, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, T, F, E, E] [([T, T, F, F, E, E, F, E, E, T, T, F, E, E], [T, T, F, F, E, F, E, E, E, T, T, F, E, E]), ([T, T, F, F, E, E, F, E, T, E, E, F, T, E], [T, T, F, F, E, F, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7525 (And.intro z_7527 trivial))

theorem z_7529 : le (tf [T, T, F, F, E, F, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, F, T, T, E, E] [([T, T, F, F, E, F, E, E, E, F, T, E, T, E], [T, T, F, F, F, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7520 trivial)

theorem z_7530 : le (tf [T, T, F, F, F, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, F, E, E, E, T] [([T, T, F, F, F, E, E, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7519 trivial)

theorem z_7531 : le (tf [T, T, F, F, E, F, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, F, E, E, T, E] [([T, T, F, F, E, F, E, E, E, F, T, E, T, E], [T, T, F, F, F, E, E, E, E, F, T, E, T, E]), ([T, T, F, F, E, F, E, E, T, F, E, E, E, T], [T, T, F, F, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7520 (And.intro z_7530 trivial))

theorem z_7532 : le (tf [T, T, F, F, E, E, F, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, F, E, T, E, E] [([T, T, F, F, E, E, F, E, E, F, T, T, E, E], [T, T, F, F, E, F, E, E, E, F, T, T, E, E]), ([T, T, F, F, E, E, F, E, T, F, E, E, T, E], [T, T, F, F, E, F, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7529 (And.intro z_7531 trivial))

theorem z_7533 : le (tf [T, T, F, F, F, E, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, E, F, E, E, T] [([T, T, F, F, F, E, E, E, T, E, F, E, E, T], [T, T, F, F, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7530 trivial)

theorem z_7534 : le (tf [T, T, F, F, E, F, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, F, E, T, E] [([T, T, F, F, E, F, E, E, T, E, F, E, T, E], [T, T, F, F, E, F, E, E, T, F, E, E, T, E]), ([T, T, F, F, E, F, E, T, E, E, F, E, E, T], [T, T, F, F, F, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7531 (And.intro z_7533 trivial))

theorem z_7535 : le (tf [T, T, F, F, E, E, F, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, F, T, E, E] [([T, T, F, F, E, E, F, E, T, E, F, T, E, E], [T, T, F, F, E, E, F, E, T, F, E, T, E, E]), ([T, T, F, F, E, E, F, T, E, E, F, E, T, E], [T, T, F, F, E, F, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7532 (And.intro z_7534 trivial))

theorem z_7536 : le (tf [T, T, F, F, E, E, F, T, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, T, E, F, E] [([T, T, F, F, E, E, F, E, T, E, T, E, F, E], [T, T, F, F, E, E, F, E, T, E, T, F, E, E]), ([T, T, F, F, E, E, F, T, E, E, E, T, F, E], [T, T, F, F, E, E, F, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7528 (And.intro z_7535 trivial))

theorem z_7537 : le (tf [T, T, F, F, F, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, T, E, E, E, E, F, E, T] [([T, T, F, F, F, E, E, T, E, E, E, F, E, T], [T, T, F, F, F, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7533 trivial)

theorem z_7538 : le (tf [T, T, F, F, F, T, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, E, E, E, E, F, T] [([T, T, F, F, F, E, T, E, E, E, E, E, F, T], [T, T, F, F, F, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7537 trivial)

theorem z_7539 : le (tf [T, T, F, F, E, T, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, T, F, E] [([T, T, F, F, E, E, F, T, E, E, E, T, F, E], [T, T, F, F, E, E, F, T, E, E, F, T, E, E]), ([T, T, F, F, E, T, F, E, E, E, E, E, F, T], [T, T, F, F, F, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7535 (And.intro z_7538 trivial))

theorem z_7540 : le (tf [T, T, F, F, E, T, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, T, E, E, F] [([T, T, F, F, E, E, F, T, E, E, T, E, E, F], [T, T, F, F, E, E, F, T, E, E, T, E, F, E]), ([T, T, F, F, E, T, F, E, E, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7536 (And.intro z_7539 trivial))

theorem z_7541 : le (tf [T, T, F, F, F, E, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7542 : le (tf [T, T, F, F, F, E, E, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, E, T, E, T] [([T, T, F, F, F, E, E, E, F, E, E, E, T, T], [T, T, F, F, F, E, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7541 trivial)

theorem z_7543 : le (tf [T, T, F, F, F, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, E, T, T, E] [([T, T, F, F, F, E, E, E, E, F, E, T, E, T], [T, T, F, F, F, E, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7542 trivial)

theorem z_7544 : le (tf [T, T, F, F, F, F, E, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, F, E, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7545 : le (tf [T, T, F, F, F, E, F, E, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, F, E, E, E, E, T, E, T] [([T, T, F, F, F, E, F, E, E, E, E, E, T, T], [T, T, F, F, F, F, E, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7544 trivial)

theorem z_7546 : le (tf [T, T, F, F, F, E, E, F, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, T, E, E, T] [([T, T, F, F, F, E, E, F, E, E, E, T, E, T], [T, T, F, F, F, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7545 trivial)

theorem z_7547 : le (tf [T, T, F, F, F, E, E, E, F, T, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, T, E, E, E, T] [([T, T, F, F, F, E, E, E, F, E, T, E, E, T], [T, T, F, F, F, E, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7546 trivial)

theorem z_7548 : le (tf [T, T, F, F, F, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, F, E, T, E] [([T, T, F, F, F, E, E, E, E, E, F, T, T, E], [T, T, F, F, F, E, E, E, E, F, E, T, T, E]), ([T, T, F, F, F, E, E, E, E, T, F, E, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7543 (And.intro z_7547 trivial))

theorem z_7549 : le (tf [T, T, F, F, E, F, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, F, T, E, E] [([T, T, F, F, E, F, E, E, E, T, F, E, T, E], [T, T, F, F, F, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7548 trivial)

theorem z_7550 : le (tf [T, T, F, F, E, F, E, E, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, T, E, F, E] [([T, T, F, F, E, F, E, E, E, T, E, T, F, E], [T, T, F, F, E, F, E, E, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7549 trivial)

theorem z_7551 : le (tf [T, T, F, F, F, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, T, E, E, T] [([T, T, F, F, F, E, E, E, E, F, E, T, E, T], [T, T, F, F, F, E, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7542 trivial)

theorem z_7552 : le (tf [T, T, F, F, F, E, E, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, F, E, T] [([T, T, F, F, F, E, E, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7551 trivial)

theorem z_7553 : le (tf [T, T, F, F, F, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, E, E, F, T] [([T, T, F, F, F, E, E, E, E, T, E, E, F, T], [T, T, F, F, F, E, E, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7552 trivial)

theorem z_7554 : le (tf [T, T, F, F, E, F, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, T, F, E] [([T, T, F, F, E, F, E, E, E, T, E, T, F, E], [T, T, F, F, E, F, E, E, E, T, F, T, E, E]), ([T, T, F, F, E, F, E, E, T, E, E, E, F, T], [T, T, F, F, F, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7549 (And.intro z_7553 trivial))

theorem z_7555 : le (tf [T, T, F, F, E, F, E, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, T, E, E, F] [([T, T, F, F, E, F, E, E, E, T, T, E, E, F], [T, T, F, F, E, F, E, E, E, T, T, E, F, E]), ([T, T, F, F, E, F, E, E, T, E, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7550 (And.intro z_7554 trivial))

theorem z_7556 : le (tf [T, T, F, F, F, E, E, E, T, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, F, E, E, T] [([T, T, F, F, F, E, E, E, E, T, F, E, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7547 trivial)

theorem z_7557 : le (tf [T, T, F, F, F, E, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, E, F, T, E] [([T, T, F, F, F, E, E, E, E, T, E, F, T, E], [T, T, F, F, F, E, E, E, E, T, F, E, T, E]), ([T, T, F, F, F, E, E, E, T, E, E, F, E, T], [T, T, F, F, F, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7548 (And.intro z_7556 trivial))

theorem z_7558 : le (tf [T, T, F, F, F, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, E, E, E, T, F] [([T, T, F, F, F, E, E, E, T, E, E, E, T, F], [T, T, F, F, F, E, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7557 trivial)

theorem z_7559 : le (tf [T, T, F, F, E, F, E, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, E, T, E, F] [([T, T, F, F, E, F, E, E, T, E, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, E, T, F, E]), ([T, T, F, F, E, F, E, T, E, E, E, E, T, F], [T, T, F, F, F, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7554 (And.intro z_7558 trivial))

theorem z_7560 : le (tf [T, T, F, F, E, E, F, T, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, T, E, E, F] [([T, T, F, F, E, E, F, E, T, E, T, E, E, F], [T, T, F, F, E, F, E, E, T, E, T, E, E, F]), ([T, T, F, F, E, E, F, T, E, E, E, T, E, F], [T, T, F, F, E, F, E, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7555 (And.intro z_7559 trivial))

theorem z_7561 : le (tf [T, T, F, F, F, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, E, E, F, E, T] [([T, T, F, F, F, E, E, E, T, E, E, F, E, T], [T, T, F, F, F, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7556 trivial)

theorem z_7562 : le (tf [T, T, F, F, E, F, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, E, F, T, E] [([T, T, F, F, E, F, E, E, T, E, E, F, T, E], [T, T, F, F, F, E, E, E, T, E, E, F, T, E]), ([T, T, F, F, E, F, E, T, E, E, E, F, E, T], [T, T, F, F, F, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7557 (And.intro z_7561 trivial))

theorem z_7563 : le (tf [T, T, F, F, E, F, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, F, E, E, T] [([T, T, F, F, E, F, E, E, T, E, F, E, E, T], [T, T, F, F, F, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7556 trivial)

theorem z_7564 : le (tf [T, T, F, F, E, T, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, F, E, E, T] [([T, T, F, F, E, E, F, T, E, E, F, E, E, T], [T, T, F, F, E, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7563 trivial)

theorem z_7565 : le (tf [T, T, F, F, E, T, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, F, T, E] [([T, T, F, F, E, E, F, T, E, E, E, F, T, E], [T, T, F, F, E, F, E, T, E, E, E, F, T, E]), ([T, T, F, F, E, T, F, E, E, E, E, F, E, T], [T, T, F, F, E, T, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7562 (And.intro z_7564 trivial))

theorem z_7566 : le (tf [T, T, F, F, E, T, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, T, E, F] [([T, T, F, F, E, E, F, T, E, E, E, T, E, F], [T, T, F, F, E, F, E, T, E, E, E, T, E, F]), ([T, T, F, F, E, T, F, E, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7559 (And.intro z_7565 trivial))

theorem z_7567 : le (tf [T, T, F, T, F, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7568 : le (tf [T, T, F, T, F, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, E, E, E, T, E, F] [([T, T, F, E, F, T, F, E, E, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, E, T, E, F]), ([T, T, F, T, F, E, F, E, E, E, E, E, T, F], [T, T, F, T, F, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7566 (And.intro z_7567 trivial))

theorem z_7569 : le (tf [T, T, F, F, F, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, F, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7570 : le (tf [T, T, F, F, F, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, T, F, E, T] [([T, T, F, F, F, E, E, E, E, E, E, F, T, T], [T, T, F, F, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7569 trivial)

theorem z_7571 : le (tf [T, T, F, F, F, E, E, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, T, T, F, E] [([T, T, F, F, F, E, E, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7570 trivial)

theorem z_7572 : le (tf [T, T, F, F, F, E, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, T, E, F] [([T, T, F, F, F, E, E, E, E, E, T, T, E, F], [T, T, F, F, F, E, E, E, E, E, T, T, F, E]), ([T, T, F, F, F, E, E, E, E, T, E, E, T, F], [T, T, F, F, F, E, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7571 (And.intro z_7524 trivial))

theorem z_7573 : le (tf [T, T, F, F, E, F, E, E, E, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, T, E, E, F] [([T, T, F, F, E, F, E, E, E, T, E, T, E, F], [T, T, F, F, F, E, E, E, E, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7572 trivial)

theorem z_7574 : le (tf [T, T, F, F, E, F, E, E, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, T, E, F] [([T, T, F, F, E, F, E, E, E, T, E, T, E, F], [T, T, F, F, F, E, E, E, E, T, E, T, E, F]), ([T, T, F, F, E, F, E, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7572 (And.intro z_7527 trivial))

theorem z_7575 : le (tf [T, T, F, F, E, E, F, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, T, E, E, F] [([T, T, F, F, E, E, F, E, E, T, T, E, E, F], [T, T, F, F, E, F, E, E, E, T, T, E, E, F]), ([T, T, F, F, E, E, F, E, T, E, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7573 (And.intro z_7574 trivial))

theorem z_7576 : le (tf [T, T, F, F, F, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, E, F, T] [([T, T, F, F, F, E, E, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7570 trivial)

theorem z_7577 : le (tf [T, T, F, F, E, F, E, E, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, E, T, F, E] [([T, T, F, F, E, F, E, E, E, E, T, T, F, E], [T, T, F, F, F, E, E, E, E, E, T, T, F, E]), ([T, T, F, F, E, F, E, E, E, T, E, E, F, T], [T, T, F, F, F, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7571 (And.intro z_7576 trivial))

theorem z_7578 : le (tf [T, T, F, F, E, F, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, E, F, T] [([T, T, F, F, E, F, E, E, E, T, E, E, F, T], [T, T, F, F, F, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7576 trivial)

theorem z_7579 : le (tf [T, T, F, F, E, E, F, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, E, T, F, E] [([T, T, F, F, E, E, F, E, E, T, E, T, F, E], [T, T, F, F, E, F, E, E, E, T, E, T, F, E]), ([T, T, F, F, E, E, F, E, T, E, E, E, F, T], [T, T, F, F, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7577 (And.intro z_7578 trivial))

theorem z_7580 : le (tf [T, T, F, F, F, E, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, E, E, E, F, T] [([T, T, F, F, F, E, E, E, T, E, E, E, F, T], [T, T, F, F, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7526 trivial)

theorem z_7581 : le (tf [T, T, F, F, E, F, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, E, E, F, T] [([T, T, F, F, E, F, E, T, E, E, E, E, F, T], [T, T, F, F, F, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7580 trivial)

theorem z_7582 : le (tf [T, T, F, F, E, E, T, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, E, T, F, E] [([T, T, F, F, E, E, E, F, T, E, E, T, F, E], [T, T, F, F, E, E, F, E, T, E, E, T, F, E]), ([T, T, F, F, E, E, T, F, E, E, E, E, F, T], [T, T, F, F, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7579 (And.intro z_7581 trivial))

theorem z_7583 : le (tf [T, T, F, F, E, E, T, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, T, E, E, F] [([T, T, F, F, E, E, E, F, T, E, T, E, E, F], [T, T, F, F, E, E, F, E, T, E, T, E, E, F]), ([T, T, F, F, E, E, T, F, E, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7575 (And.intro z_7582 trivial))

theorem z_7584 : le (tf [T, T, F, F, E, F, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, E, E, T, F] [([T, T, F, F, E, F, E, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7527 trivial)

theorem z_7585 : le (tf [T, T, F, F, E, T, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, E, T, F] [([T, T, F, F, E, E, F, T, E, E, E, E, T, F], [T, T, F, F, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7584 trivial)

theorem z_7586 : le (tf [T, T, F, F, E, T, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, E, T, E, F] [([T, T, F, F, E, E, T, F, E, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, E, T, F, E]), ([T, T, F, F, E, T, E, F, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7582 (And.intro z_7585 trivial))

theorem z_7587 : le (tf [T, T, F, T, F, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, E, E, E, E, T, F] [([T, T, F, E, F, T, F, E, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7585 trivial)

theorem z_7588 : le (tf [T, T, F, T, F, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, E, T, E, F] [([T, T, F, E, F, T, E, F, E, E, E, T, E, F], [T, T, F, F, E, T, E, F, E, E, E, T, E, F]), ([T, T, F, T, F, E, E, F, E, E, E, E, T, F], [T, T, F, T, F, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7586 (And.intro z_7587 trivial))

theorem z_7589 : le (tf [T, T, F, F, F, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, T, F, T, E] [([T, T, F, F, F, E, E, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7551 trivial)

theorem z_7590 : le (tf [T, T, F, F, F, E, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, T, T, E, F] [([T, T, F, F, F, E, E, E, E, E, T, E, T, F], [T, T, F, F, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7589 trivial)

theorem z_7591 : le (tf [T, T, F, F, F, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, E, T, F] [([T, T, F, F, F, E, E, E, E, E, T, E, T, F], [T, T, F, F, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7589 trivial)

theorem z_7592 : le (tf [T, T, F, F, E, F, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, E, T, E, F] [([T, T, F, F, E, F, E, E, E, E, T, T, E, F], [T, T, F, F, F, E, E, E, E, E, T, T, E, F]), ([T, T, F, F, E, F, E, E, E, T, E, E, T, F], [T, T, F, F, F, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7590 (And.intro z_7591 trivial))

theorem z_7593 : le (tf [T, T, F, F, E, F, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, E, T, F] [([T, T, F, F, E, F, E, E, E, T, E, E, T, F], [T, T, F, F, F, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7591 trivial)

theorem z_7594 : le (tf [T, T, F, F, E, E, F, E, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, E, T, E, F] [([T, T, F, F, E, E, F, E, E, T, E, T, E, F], [T, T, F, F, E, F, E, E, E, T, E, T, E, F]), ([T, T, F, F, E, E, F, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7592 (And.intro z_7593 trivial))

theorem z_7595 : le (tf [T, T, F, F, E, F, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, E, E, T, F] [([T, T, F, F, E, F, E, T, E, E, E, E, T, F], [T, T, F, F, F, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7558 trivial)

theorem z_7596 : le (tf [T, T, F, F, E, E, T, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, E, T, E, F] [([T, T, F, F, E, E, E, F, T, E, E, T, E, F], [T, T, F, F, E, E, F, E, T, E, E, T, E, F]), ([T, T, F, F, E, E, T, F, E, E, E, E, T, F], [T, T, F, F, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7594 (And.intro z_7595 trivial))

theorem z_7597 : le (tf [T, T, F, F, E, E, T, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, E, T, E, E, F] [([T, T, F, F, E, E, E, T, F, E, T, E, E, F], [T, T, F, F, E, E, F, T, E, E, T, E, E, F]), ([T, T, F, F, E, E, T, E, F, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7560 (And.intro z_7596 trivial))

theorem z_7598 : le (tf [T, T, F, F, E, T, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, E, E, T, F] [([T, T, F, F, E, E, T, F, E, E, E, E, T, F], [T, T, F, F, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7595 trivial)

theorem z_7599 : le (tf [T, T, F, F, E, T, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, E, T, E, F] [([T, T, F, F, E, E, T, E, F, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, E, T, E, F]), ([T, T, F, F, E, T, E, E, F, E, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7596 (And.intro z_7598 trivial))

theorem z_7600 : le (tf [T, T, F, T, F, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, E, E, T, F] [([T, T, F, E, F, T, E, F, E, E, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7598 trivial)

theorem z_7601 : le (tf [T, T, F, T, F, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, E, T, E, F] [([T, T, F, E, F, T, E, E, F, E, E, T, E, F], [T, T, F, F, E, T, E, E, F, E, E, T, E, F]), ([T, T, F, T, F, E, E, E, F, E, E, E, T, F], [T, T, F, T, F, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7599 (And.intro z_7600 trivial))

theorem z_7602 : le (tf [T, T, F, F, E, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, T, F, T, E] [([T, T, F, F, E, F, E, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7570 trivial)

theorem z_7603 : le (tf [T, T, F, F, E, F, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, T, T, E, F] [([T, T, F, F, E, F, E, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7602 trivial)

theorem z_7604 : le (tf [T, T, F, F, E, F, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, E, E, T, F] [([T, T, F, F, E, F, E, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7602 trivial)

theorem z_7605 : le (tf [T, T, F, F, E, E, F, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, E, T, E, F] [([T, T, F, F, E, E, F, E, E, E, T, T, E, F], [T, T, F, F, E, F, E, E, E, E, T, T, E, F]), ([T, T, F, F, E, E, F, E, E, T, E, E, T, F], [T, T, F, F, E, F, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7603 (And.intro z_7604 trivial))

theorem z_7606 : le (tf [T, T, F, F, E, E, E, F, E, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, T, E, E, F] [([T, T, F, F, E, E, E, F, E, T, E, T, E, F], [T, T, F, F, E, E, F, E, E, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7605 trivial)

theorem z_7607 : le (tf [T, T, F, F, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, E, T, E, F] [([T, T, F, F, E, E, F, E, T, E, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, E, T, E, F]), ([T, T, F, F, E, E, F, T, E, E, E, E, T, F], [T, T, F, F, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7574 (And.intro z_7584 trivial))

theorem z_7608 : le (tf [T, T, F, F, E, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, T, E, E, F] [([T, T, F, F, E, E, E, E, F, T, T, E, E, F], [T, T, F, F, E, E, E, F, E, T, T, E, E, F]), ([T, T, F, F, E, E, E, T, F, E, E, T, E, F], [T, T, F, F, E, E, F, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7606 (And.intro z_7607 trivial))

theorem z_7609 : le (tf [T, T, F, F, E, E, F, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, E, E, T, F] [([T, T, F, F, E, E, F, E, E, T, E, E, T, F], [T, T, F, F, E, F, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7604 trivial)

theorem z_7610 : le (tf [T, T, F, F, E, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, E, E, T, F] [([T, T, F, F, E, E, E, F, T, E, E, E, T, F], [T, T, F, F, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7609 trivial)

theorem z_7611 : le (tf [T, T, F, F, E, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, E, E, T, E, F] [([T, T, F, F, E, E, E, T, F, E, E, T, E, F], [T, T, F, F, E, E, F, T, E, E, E, T, E, F]), ([T, T, F, F, E, E, T, E, F, E, E, E, T, F], [T, T, F, F, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7607 (And.intro z_7610 trivial))

theorem z_7612 : le (tf [T, T, F, F, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, F, T, E, E, F] [([T, T, F, F, E, E, E, T, E, F, T, E, E, F], [T, T, F, F, E, E, E, T, F, E, T, E, E, F]), ([T, T, F, F, E, E, T, E, E, F, E, T, E, F], [T, T, F, F, E, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7608 (And.intro z_7611 trivial))

theorem z_7613 : le (tf [T, T, F, F, E, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, E, E, T, F] [([T, T, F, F, E, E, T, E, F, E, E, E, T, F], [T, T, F, F, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7610 trivial)

theorem z_7614 : le (tf [T, T, F, F, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, F, E, T, E, F] [([T, T, F, F, E, E, T, E, E, F, E, T, E, F], [T, T, F, F, E, E, T, E, F, E, E, T, E, F]), ([T, T, F, F, E, T, E, E, E, F, E, E, T, F], [T, T, F, F, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7611 (And.intro z_7613 trivial))

theorem z_7615 : le (tf [T, T, F, T, F, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, E, E, T, F] [([T, T, F, E, F, T, E, E, F, E, E, E, T, F], [T, T, F, F, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7613 trivial)

theorem z_7616 : le (tf [T, T, F, T, F, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, F, E, T, E, F] [([T, T, F, E, F, T, E, E, E, F, E, T, E, F], [T, T, F, F, E, T, E, E, E, F, E, T, E, F]), ([T, T, F, T, F, E, E, E, E, F, E, E, T, F], [T, T, F, T, F, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7614 (And.intro z_7615 trivial))

theorem z_7617 : le (tf [T, T, F, F, E, E, F, E, E, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, T, E, E, F] [([T, T, F, F, E, E, F, E, E, T, E, T, E, F], [T, T, F, F, E, F, E, E, E, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7592 trivial)

theorem z_7618 : le (tf [T, T, F, F, E, E, E, F, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, T, E, E, F] [([T, T, F, F, E, E, E, F, E, T, T, E, E, F], [T, T, F, F, E, E, F, E, E, T, T, E, E, F]), ([T, T, F, F, E, E, E, F, T, E, E, T, E, F], [T, T, F, F, E, E, F, E, T, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7617 (And.intro z_7594 trivial))

theorem z_7619 : le (tf [T, T, F, F, F, E, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7620 : le (tf [T, T, F, F, E, F, E, E, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, T, E, T, F] [([T, T, F, F, E, F, E, E, E, E, E, T, T, F], [T, T, F, F, F, E, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7619 trivial)

theorem z_7621 : le (tf [T, T, F, F, E, E, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, E, T, T, E, F] [([T, T, F, F, E, E, F, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7620 trivial)

theorem z_7622 : le (tf [T, T, F, F, E, E, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, E, E, T, F] [([T, T, F, F, E, E, F, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7620 trivial)

theorem z_7623 : le (tf [T, T, F, F, E, E, E, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, E, T, E, F] [([T, T, F, F, E, E, E, F, E, E, T, T, E, F], [T, T, F, F, E, E, F, E, E, E, T, T, E, F]), ([T, T, F, F, E, E, E, F, E, T, E, E, T, F], [T, T, F, F, E, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7621 (And.intro z_7622 trivial))

theorem z_7624 : le (tf [T, T, F, F, E, E, F, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, E, E, T, F] [([T, T, F, F, E, E, F, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7593 trivial)

theorem z_7625 : le (tf [T, T, F, F, E, E, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, E, T, E, F] [([T, T, F, F, E, E, E, E, F, T, E, T, E, F], [T, T, F, F, E, E, E, F, E, T, E, T, E, F]), ([T, T, F, F, E, E, E, T, F, E, E, E, T, F], [T, T, F, F, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7623 (And.intro z_7624 trivial))

theorem z_7626 : le (tf [T, T, F, F, E, E, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, F, T, E, E, F] [([T, T, F, F, E, E, E, E, T, F, T, E, E, F], [T, T, F, F, E, E, E, F, T, E, T, E, E, F]), ([T, T, F, F, E, E, E, T, E, F, E, T, E, F], [T, T, F, F, E, E, E, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7618 (And.intro z_7625 trivial))

theorem z_7627 : le (tf [T, T, F, F, E, E, E, F, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, E, E, T, F] [([T, T, F, F, E, E, E, F, E, T, E, E, T, F], [T, T, F, F, E, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7622 trivial)

theorem z_7628 : le (tf [T, T, F, F, E, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, F, E, E, T, F] [([T, T, F, F, E, E, E, E, T, F, E, E, T, F], [T, T, F, F, E, E, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7627 trivial)

theorem z_7629 : le (tf [T, T, F, F, E, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, E, F, E, T, F] [([T, T, F, F, E, E, E, T, E, E, F, E, T, F], [T, T, F, F, E, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7628 trivial)

theorem z_7630 : le (tf [T, T, F, F, E, E, T, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, E, T, F, E, F] [([T, T, F, F, E, E, E, T, E, E, T, F, E, F], [T, T, F, F, E, E, E, T, E, F, T, E, E, F]), ([T, T, F, F, E, E, T, E, E, E, E, F, T, F], [T, T, F, F, E, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7626 (And.intro z_7629 trivial))

theorem z_7631 : le (tf [T, T, F, F, E, T, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, E, F, T, F] [([T, T, F, F, E, E, T, E, E, E, E, F, T, F], [T, T, F, F, E, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7629 trivial)

theorem z_7632 : le (tf [T, T, F, T, F, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, E, E, F, T, F] [([T, T, F, E, F, T, E, E, E, E, E, F, T, F], [T, T, F, F, E, T, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7631 trivial)

theorem z_7633 : le (tf [T, T, F, F, E, E, E, F, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, E, T, E, F] [([T, T, F, F, E, E, E, F, E, T, E, T, E, F], [T, T, F, F, E, E, F, E, E, T, E, T, E, F]), ([T, T, F, F, E, E, E, F, T, E, E, E, T, F], [T, T, F, F, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7605 (And.intro z_7609 trivial))

theorem z_7634 : le (tf [T, T, F, F, E, E, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, T, F, T, E, E, F] [([T, T, F, F, E, E, E, E, T, F, E, T, E, F], [T, T, F, F, E, E, E, F, T, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7633 trivial)

theorem z_7635 : le (tf [T, T, F, F, E, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, T, F, E, E, T, F] [([T, T, F, F, E, E, E, E, E, F, T, E, T, F], [T, T, F, F, E, E, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7064 trivial)

theorem z_7636 : le (tf [T, T, F, F, E, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, E, F, E, T, F] [([T, T, F, F, E, E, E, E, T, E, F, E, T, F], [T, T, F, F, E, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7635 trivial)

theorem z_7637 : le (tf [T, T, F, F, E, E, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, E, T, F, E, F] [([T, T, F, F, E, E, E, E, T, E, T, F, E, F], [T, T, F, F, E, E, E, E, T, F, T, E, E, F]), ([T, T, F, F, E, E, E, T, E, E, E, F, T, F], [T, T, F, F, E, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7634 (And.intro z_7636 trivial))

theorem z_7638 : le (tf [T, T, F, F, E, F, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7639 : le (tf [T, T, F, F, E, E, F, E, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, E, T, E, T, F] [([T, T, F, F, E, E, F, E, E, E, E, T, T, F], [T, T, F, F, E, F, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7638 trivial)

theorem z_7640 : le (tf [T, T, F, F, E, E, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, E, E, T, F] [([T, T, F, F, E, E, E, F, E, E, T, E, T, F], [T, T, F, F, E, E, F, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7639 trivial)

theorem z_7641 : le (tf [T, T, F, F, E, E, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, E, E, T, F] [([T, T, F, F, E, E, E, E, F, T, E, E, T, F], [T, T, F, F, E, E, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7640 trivial)

theorem z_7642 : le (tf [T, T, F, F, E, E, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, F, E, T, E, F] [([T, T, F, F, E, E, E, E, T, F, E, T, E, F], [T, T, F, F, E, E, E, F, T, E, E, T, E, F]), ([T, T, F, F, E, E, E, T, E, F, E, E, T, F], [T, T, F, F, E, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7633 (And.intro z_7641 trivial))

theorem z_7643 : le (tf [T, T, F, F, E, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, F, E, E, T, F] [([T, T, F, F, E, E, E, T, E, F, E, E, T, F], [T, T, F, F, E, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7641 trivial)

theorem z_7644 : le (tf [T, T, F, F, E, E, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, E, F, T, E, F] [([T, T, F, F, E, E, E, T, E, E, F, T, E, F], [T, T, F, F, E, E, E, T, E, F, E, T, E, F]), ([T, T, F, F, E, E, T, E, E, E, F, E, T, F], [T, T, F, F, E, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7642 (And.intro z_7643 trivial))

theorem z_7645 : le (tf [T, T, F, F, E, E, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, E, T, E, F, F] [([T, T, F, F, E, E, E, T, E, E, T, E, F, F], [T, T, F, F, E, E, E, T, E, E, T, F, E, F]), ([T, T, F, F, E, E, T, E, E, E, E, T, F, F], [T, T, F, F, E, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7637 (And.intro z_7644 trivial))

theorem z_7646 : le (tf [T, T, F, F, E, T, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, E, T, F, F] [([T, T, F, F, E, E, T, E, E, E, E, T, F, F], [T, T, F, F, E, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7644 trivial)

theorem z_7647 : le (tf [T, T, F, T, F, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, E, E, T, F, F] [([T, T, F, E, F, T, E, E, E, E, E, T, F, F], [T, T, F, F, E, T, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7646 trivial)

theorem z_7648 : le (tf [T, T, F, F, E, F, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, E, F, T, E] [([T, T, F, F, E, F, E, T, E, E, E, F, T, E], [T, T, F, F, E, F, E, T, E, E, F, E, T, E]), ([T, T, F, F, E, F, T, E, E, E, E, F, E, T], [T, T, F, F, F, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7534 (And.intro z_7537 trivial))

theorem z_7649 : le (tf [T, T, F, F, T, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, E, E, E, E, E, T, F] [([T, T, F, F, E, F, T, E, E, E, E, E, T, F], [T, T, F, F, E, F, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7648 trivial)

theorem z_7650 : le (tf [T, T, F, F, T, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, E, T, E, F] [([T, T, F, F, E, T, F, E, E, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, E, T, F, E]), ([T, T, F, F, T, E, F, E, E, E, E, E, T, F], [T, T, F, F, T, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7539 (And.intro z_7649 trivial))

theorem z_7651 : le (tf [T, T, F, F, T, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, T, E, E, F] [([T, T, F, F, E, T, E, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, E, F]), ([T, T, F, F, T, E, E, F, E, E, E, T, E, F], [T, T, F, F, T, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7540 (And.intro z_7650 trivial))

theorem z_7652 : le (tf [T, T, F, F, T, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, E, E, T, F] [([T, T, F, F, E, T, F, E, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7565 trivial)

theorem z_7653 : le (tf [T, T, F, F, T, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, E, T, E, F] [([T, T, F, F, E, T, E, F, E, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, E, T, E, F]), ([T, T, F, F, T, E, E, F, E, E, E, E, T, F], [T, T, F, F, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7566 (And.intro z_7652 trivial))

theorem z_7654 : le (tf [T, T, F, F, T, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, E, E, T, F] [([T, T, F, F, E, T, E, F, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7585 trivial)

theorem z_7655 : le (tf [T, T, F, F, T, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, F, E, E, T, E, F] [([T, T, F, F, E, T, E, E, F, E, E, T, E, F], [T, T, F, F, E, T, E, F, E, E, E, T, E, F]), ([T, T, F, F, T, E, E, E, F, E, E, E, T, F], [T, T, F, F, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7586 (And.intro z_7654 trivial))

theorem z_7656 : le (tf [T, T, F, F, T, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, F, E, E, E, T, F] [([T, T, F, F, E, T, E, E, F, E, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7598 trivial)

theorem z_7657 : le (tf [T, T, F, F, T, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, F, E, T, E, F] [([T, T, F, F, E, T, E, E, E, F, E, T, E, F], [T, T, F, F, E, T, E, E, F, E, E, T, E, F]), ([T, T, F, F, T, E, E, E, E, F, E, E, T, F], [T, T, F, F, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7599 (And.intro z_7656 trivial))

theorem z_7658 : le (tf [T, T, F, F, E, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, F, E, T, F] [([T, T, F, F, E, E, T, E, E, E, F, E, T, F], [T, T, F, F, E, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7643 trivial)

theorem z_7659 : le (tf [T, T, F, F, T, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, E, E, F, T, F] [([T, T, F, F, E, T, E, E, E, E, E, F, T, F], [T, T, F, F, E, T, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7658 trivial)

theorem z_7660 : le (tf [T, T, F, F, E, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, E, E, E, T, F] [([T, T, F, F, E, E, E, T, F, E, E, E, T, F], [T, T, F, F, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7624 trivial)

theorem z_7661 : le (tf [T, T, F, F, E, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, F, E, T, E, F] [([T, T, F, F, E, E, E, T, E, F, E, T, E, F], [T, T, F, F, E, E, E, T, F, E, E, T, E, F]), ([T, T, F, F, E, E, T, E, E, F, E, E, T, F], [T, T, F, F, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7625 (And.intro z_7660 trivial))

theorem z_7662 : le (tf [T, T, F, F, E, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, F, E, E, T, F] [([T, T, F, F, E, E, T, E, E, F, E, E, T, F], [T, T, F, F, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7660 trivial)

theorem z_7663 : le (tf [T, T, F, F, E, T, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, F, T, E, F] [([T, T, F, F, E, E, T, E, E, E, F, T, E, F], [T, T, F, F, E, E, T, E, E, F, E, T, E, F]), ([T, T, F, F, E, T, E, E, E, E, F, E, T, F], [T, T, F, F, E, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7661 (And.intro z_7662 trivial))

theorem z_7664 : le (tf [T, T, F, F, T, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, E, E, T, F, F] [([T, T, F, F, E, T, E, E, E, E, E, T, F, F], [T, T, F, F, E, T, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7663 trivial)

theorem z_7665 : le (tf [T, T, F, T, E, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, E, E, E, T, F, F] [([T, T, F, E, T, F, E, E, E, E, E, T, F, F], [T, T, F, F, T, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7664 trivial)

theorem z_7666 : le (tf [E, T, T, T, F, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7667 : le (tf [E, T, T, T, F, F, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, T, F, E, F] [([E, T, T, T, F, F, E, E, E, E, E, F, T, F], [E, T, T, T, F, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7666 trivial)

theorem z_7668 : le (tf [E, T, T, T, F, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7669 : le (tf [E, T, T, T, F, F, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, F, E, T, E, F] [([E, T, T, T, F, F, E, E, E, F, E, E, T, F], [E, T, T, T, F, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7668 trivial)

theorem z_7670 : le (tf [T, E, T, T, F, F, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, F, E, E, T, F] [([E, T, T, T, F, F, E, E, E, F, E, E, T, F], [E, T, T, T, F, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7668 trivial)

theorem z_7671 : le (tf [T, E, T, T, F, F, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, F, T, E, F] [([E, T, T, T, F, F, E, E, E, E, F, T, E, F], [E, T, T, T, F, F, E, E, E, F, E, T, E, F]), ([T, E, T, T, F, F, E, E, E, E, F, E, T, F], [T, E, T, T, F, F, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7669 (And.intro z_7670 trivial))

theorem z_7672 : le (tf [T, E, T, T, F, F, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, T, E, F, F] [([E, T, T, T, F, F, E, E, E, E, T, E, F, F], [E, T, T, T, F, F, E, E, E, E, T, F, E, F]), ([T, E, T, T, F, F, E, E, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7667 (And.intro z_7671 trivial))

theorem z_7673 : le (tf [T, T, E, T, F, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, E, E, E, T, F, F] [([T, E, T, T, F, F, E, E, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7671 trivial)

theorem z_7674 : le (tf [E, T, T, T, F, F, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7675 : le (tf [E, T, T, T, F, F, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, F, T, E, F] [([E, T, T, T, F, F, E, E, E, E, F, E, T, F], [E, T, T, T, F, F, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7674 trivial)

theorem z_7676 : le (tf [E, T, T, T, F, F, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, T, E, F, F] [([E, T, T, T, F, F, E, E, E, E, E, T, F, F], [E, T, T, T, F, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7675 trivial)

theorem z_7677 : le (tf [E, T, T, F, F, E, T, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, T, F, E, F] [([E, T, T, F, F, E, E, T, E, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, E, T, F, F, E]), ([E, T, T, F, F, E, T, E, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3081 (And.intro z_6272 trivial))

theorem z_7678 : le (tf [E, T, T, F, F, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, F, E, E, E, T, F] [([E, T, T, F, F, E, E, T, F, E, E, E, T, F], [E, T, T, F, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2878 trivial)

theorem z_7679 : le (tf [E, T, T, F, F, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, F, E, E, T, F] [([E, T, T, F, F, E, T, E, E, F, E, E, T, F], [E, T, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7678 trivial)

theorem z_7680 : le (tf [E, T, T, F, F, T, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, F, T, E, F] [([E, T, T, F, F, E, T, E, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, E, F, T, F, E]), ([E, T, T, F, F, T, E, E, E, E, F, E, T, F], [E, T, T, F, F, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 (And.intro z_7679 trivial))

theorem z_7681 : le (tf [E, T, T, F, F, T, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, T, E, F, F] [([E, T, T, F, F, E, T, E, E, E, T, E, F, F], [E, T, T, F, F, E, T, E, E, E, T, F, E, F]), ([E, T, T, F, F, T, E, E, E, E, E, T, F, F], [E, T, T, F, F, T, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7677 (And.intro z_7680 trivial))

theorem z_7682 : le (tf [T, E, T, F, E, T, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, E, T, E, F, F] [([E, T, T, F, E, T, F, E, E, E, T, E, F, F], [E, T, T, F, F, T, E, E, E, E, T, E, F, F]), ([T, E, E, F, T, T, F, E, E, E, T, E, F, F], [T, E, E, F, T, T, F, E, E, E, T, F, E, F]), ([T, E, T, F, E, E, F, T, E, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, E, T, F, E, F]), ([T, E, T, F, E, T, F, E, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7681 (And.intro z_6752 (And.intro z_6150 (And.intro z_6084 trivial))))

theorem z_7683 : le (tf [T, E, T, T, F, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, E, T, F, F] [([E, T, T, T, F, F, E, E, E, E, E, T, F, F], [E, T, T, T, F, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7675 trivial)

theorem z_7684 : le (tf [T, E, T, T, F, E, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, E, T, E, F, F] [([E, T, T, T, F, E, F, E, E, E, T, E, F, F], [E, T, T, T, F, F, E, E, E, E, T, E, F, F]), ([T, E, T, E, F, T, F, E, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, E, T, E, F, F]), ([T, E, T, T, F, E, F, E, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7676 (And.intro z_7682 (And.intro z_7683 trivial)))

theorem z_7685 : le (tf [T, T, E, T, F, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, F, E, E, E, E, T, F, F] [([T, E, T, T, F, E, F, E, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, E, E, T, F, F]), ([T, T, E, E, F, T, F, E, E, E, E, T, F, F], [T, T, E, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7683 (And.intro z_7472 trivial))

theorem z_7686 : le (tf [E, T, T, T, F, F, F, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7687 : le (tf [E, T, T, T, F, F, F, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, F, E, T, E] [([E, T, T, T, F, F, F, E, E, E, F, E, E, T], [E, T, T, T, F, F, F, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7686 trivial)

theorem z_7688 : le (tf [E, T, T, T, F, F, F, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, F, E, E] [([E, T, T, T, F, F, F, E, E, E, E, F, T, E], [E, T, T, T, F, F, F, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7687 trivial)

theorem z_7689 : le (tf [E, T, T, T, F, F, F, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, F, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7690 : le (tf [E, T, T, T, F, F, F, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, F, E, E, E, T, E] [([E, T, T, T, F, F, F, E, F, E, E, E, E, T], [E, T, T, T, F, F, F, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7689 trivial)

theorem z_7691 : le (tf [E, T, T, T, F, F, F, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, F, E, T, E, E] [([E, T, T, T, F, F, F, E, E, F, E, E, T, E], [E, T, T, T, F, F, F, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7690 trivial)

theorem z_7692 : le (tf [T, E, T, T, F, F, F, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, F, E, E, E, E, T] [([E, T, T, T, F, F, F, E, F, E, E, E, E, T], [E, T, T, T, F, F, F, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7689 trivial)

theorem z_7693 : le (tf [T, E, T, T, F, F, F, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, F, E, E, T, E] [([E, T, T, T, F, F, F, E, E, F, E, E, T, E], [E, T, T, T, F, F, F, E, F, E, E, E, T, E]), ([T, E, T, T, F, F, F, E, E, F, E, E, E, T], [T, E, T, T, F, F, F, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7690 (And.intro z_7692 trivial))

theorem z_7694 : le (tf [T, E, T, T, F, F, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, F, T, E, E] [([E, T, T, T, F, F, F, E, E, E, F, T, E, E], [E, T, T, T, F, F, F, E, E, F, E, T, E, E]), ([T, E, T, T, F, F, F, E, E, E, F, E, T, E], [T, E, T, T, F, F, F, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7691 (And.intro z_7693 trivial))

theorem z_7695 : le (tf [T, E, T, T, F, F, F, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, T, E, F, E] [([E, T, T, T, F, F, F, E, E, E, T, E, F, E], [E, T, T, T, F, F, F, E, E, E, T, F, E, E]), ([T, E, T, T, F, F, F, E, E, E, E, T, F, E], [T, E, T, T, F, F, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7688 (And.intro z_7694 trivial))

theorem z_7696 : le (tf [E, T, T, T, F, F, F, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7697 : le (tf [E, T, T, T, F, F, F, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, F, E, E, T, E] [([E, T, T, T, F, F, F, E, E, F, E, E, E, T], [E, T, T, T, F, F, F, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7696 trivial)

theorem z_7698 : le (tf [E, T, T, T, F, F, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, F, T, E, E] [([E, T, T, T, F, F, F, E, E, E, F, E, T, E], [E, T, T, T, F, F, F, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7697 trivial)

theorem z_7699 : le (tf [E, T, T, T, F, F, F, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, E, F, E] [([E, T, T, T, F, F, F, E, E, E, E, T, F, E], [E, T, T, T, F, F, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7698 trivial)

theorem z_7700 : le (tf [E, T, T, T, F, F, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7701 : le (tf [T, E, T, T, F, F, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, F, E, T] [([E, T, T, T, F, F, F, E, E, E, E, F, E, T], [E, T, T, T, F, F, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7700 trivial)

theorem z_7702 : le (tf [T, E, T, T, F, F, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, T, F, E] [([E, T, T, T, F, F, F, E, E, E, E, T, F, E], [E, T, T, T, F, F, F, E, E, E, F, T, E, E]), ([T, E, T, T, F, F, F, E, E, E, E, E, F, T], [T, E, T, T, F, F, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7698 (And.intro z_7701 trivial))

theorem z_7703 : le (tf [E, T, T, T, F, F, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7704 : le (tf [E, T, T, T, F, F, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, E, T, F, E] [([E, T, T, T, F, F, F, E, E, E, E, E, F, T], [E, T, T, T, F, F, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7703 trivial)

theorem z_7705 : le (tf [E, T, T, T, F, F, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, T, E, E, F] [([E, T, T, T, F, F, F, E, E, E, E, T, E, F], [E, T, T, T, F, F, F, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7704 trivial)

theorem z_7706 : le (tf [T, E, T, T, F, F, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, F, E, E, T] [([E, T, T, T, F, F, F, E, E, E, F, E, E, T], [E, T, T, T, F, F, F, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7686 trivial)

theorem z_7707 : le (tf [T, E, T, T, F, F, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, F, T, E] [([E, T, T, T, F, F, F, E, E, E, E, F, T, E], [E, T, T, T, F, F, F, E, E, E, F, E, T, E]), ([T, E, T, T, F, F, F, E, E, E, E, F, E, T], [T, E, T, T, F, F, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7687 (And.intro z_7706 trivial))

theorem z_7708 : le (tf [T, E, T, T, F, F, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, T, E, F] [([E, T, T, T, F, F, F, E, E, E, E, T, E, F], [E, T, T, T, F, F, F, E, E, E, E, T, F, E]), ([T, E, T, T, F, F, F, E, E, E, E, E, T, F], [T, E, T, T, F, F, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7704 (And.intro z_7707 trivial))

theorem z_7709 : le (tf [E, T, T, T, F, F, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, E, F, T, E] [([E, T, T, T, F, F, F, E, E, E, E, F, E, T], [E, T, T, T, F, F, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7700 trivial)

theorem z_7710 : le (tf [E, T, T, T, F, F, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, E, T, E, F] [([E, T, T, T, F, F, F, E, E, E, E, E, T, F], [E, T, T, T, F, F, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7709 trivial)

theorem z_7711 : le (tf [E, T, T, T, F, F, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, E, T, E, E, F] [([E, T, T, T, F, F, E, F, E, E, E, T, E, F], [E, T, T, T, F, F, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7710 trivial)

theorem z_7712 : le (tf [T, E, T, T, F, F, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, E, T, F] [([E, T, T, T, F, F, F, E, E, E, E, E, T, F], [E, T, T, T, F, F, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7709 trivial)

theorem z_7713 : le (tf [T, E, T, T, F, F, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, E, E, T, E, F] [([E, T, T, T, F, F, E, F, E, E, E, T, E, F], [E, T, T, T, F, F, F, E, E, E, E, T, E, F]), ([T, E, T, T, F, F, E, F, E, E, E, E, T, F], [T, E, T, T, F, F, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7710 (And.intro z_7712 trivial))

theorem z_7714 : le (tf [E, T, T, T, F, F, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, F, E, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7715 : le (tf [E, T, T, T, F, F, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, E, E, T, E, F] [([E, T, T, T, F, F, E, F, E, E, E, E, T, F], [E, T, T, T, F, F, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7714 trivial)

theorem z_7716 : le (tf [E, T, T, T, F, F, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, E, T, E, E, F] [([E, T, T, T, F, F, E, E, F, E, E, T, E, F], [E, T, T, T, F, F, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7715 trivial)

theorem z_7717 : le (tf [T, E, T, T, F, F, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, E, E, E, T, F] [([E, T, T, T, F, F, E, F, E, E, E, E, T, F], [E, T, T, T, F, F, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7714 trivial)

theorem z_7718 : le (tf [T, E, T, T, F, F, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, E, E, T, E, F] [([E, T, T, T, F, F, E, E, F, E, E, T, E, F], [E, T, T, T, F, F, E, F, E, E, E, T, E, F]), ([T, E, T, T, F, F, E, E, F, E, E, E, T, F], [T, E, T, T, F, F, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7715 (And.intro z_7717 trivial))

theorem z_7719 : le (tf [E, T, T, T, F, F, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7720 : le (tf [E, T, T, T, F, F, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, E, E, T, E, F] [([E, T, T, T, F, F, E, E, F, E, E, E, T, F], [E, T, T, T, F, F, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7719 trivial)

theorem z_7721 : le (tf [E, T, T, T, F, F, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, F, T, E, E, F] [([E, T, T, T, F, F, E, E, E, F, E, T, E, F], [E, T, T, T, F, F, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7720 trivial)

theorem z_7722 : le (tf [T, E, T, T, F, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, E, E, E, T, F] [([E, T, T, T, F, F, E, E, F, E, E, E, T, F], [E, T, T, T, F, F, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7719 trivial)

theorem z_7723 : le (tf [T, E, T, T, F, F, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, F, E, T, E, F] [([E, T, T, T, F, F, E, E, E, F, E, T, E, F], [E, T, T, T, F, F, E, E, F, E, E, T, E, F]), ([T, E, T, T, F, F, E, E, E, F, E, E, T, F], [T, E, T, T, F, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7720 (And.intro z_7722 trivial))

theorem z_7724 : le (tf [T, E, T, T, F, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, E, F, T, F] [([E, T, T, T, F, F, E, E, E, E, E, F, T, F], [E, T, T, T, F, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7666 trivial)

theorem z_7725 : le (tf [E, T, T, T, F, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, E, F, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7726 : le (tf [E, T, T, T, F, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_7727 : le (tf [E, T, T, F, F, E, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, F, T, E, E, F] [([E, T, T, F, F, E, E, E, T, F, E, T, E, F], [E, T, T, F, F, E, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 trivial)

theorem z_7728 : le (tf [E, T, T, F, F, E, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, F, E, F] [([E, T, T, F, F, E, E, E, T, E, T, F, E, F], [E, T, T, F, F, E, E, E, T, F, T, E, E, F]), ([E, T, T, F, F, E, E, T, E, E, E, F, T, F], [E, T, T, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7727 (And.intro z_6100 trivial))

theorem z_7729 : le (tf [E, T, T, F, F, E, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, T, E, E, E, T, E, F, F] [([E, T, T, F, F, E, E, T, E, E, T, E, F, F], [E, T, T, F, F, E, E, T, E, E, T, F, E, F]), ([E, T, T, F, F, E, T, E, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7728 (And.intro z_7232 trivial))

theorem z_7730 : le (tf [T, E, T, T, F, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, E, E, T, F, F] [([E, T, T, T, F, E, F, E, E, E, E, T, F, F], [E, T, T, T, F, F, E, E, E, E, E, T, F, F]), ([T, E, T, E, F, T, F, E, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7726 (And.intro z_7474 trivial))

theorem z_7731 : le (tf [T, T, E, T, F, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, F, E, E, E, T, F, F] [([T, E, T, T, F, E, E, F, E, E, E, T, F, F], [T, E, T, T, F, E, F, E, E, E, E, T, F, F]), ([T, T, E, E, F, T, E, F, E, E, E, T, F, F], [T, T, E, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7730 (And.intro z_7475 trivial))

theorem z_7732 : le (tf [T, T, E, T, F, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, E, F, E, E, T, F, F] [([T, E, T, T, F, E, E, E, F, E, E, T, F, F], [T, E, T, T, F, E, E, F, E, E, E, T, F, F]), ([T, T, E, E, F, T, E, E, F, E, E, T, F, F], [T, T, E, F, E, T, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7498 (And.intro z_7235 trivial))

theorem z_7733 : le (tf [T, E, T, E, F, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, E, F, E, E, T, E, F, F] [([E, T, T, E, F, T, E, F, E, E, T, E, F, F], [E, T, T, F, E, T, E, F, E, E, T, E, F, F]), ([T, E, E, T, F, T, E, F, E, E, T, E, F, F], [T, E, E, T, F, T, E, F, E, E, T, F, E, F]), ([T, E, T, E, F, E, T, F, E, E, T, E, F, F], [T, E, T, E, F, E, T, F, E, E, T, F, E, F]), ([T, E, T, E, F, T, E, F, E, E, E, T, F, F], [T, E, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7494 (And.intro z_6780 (And.intro z_5315 (And.intro z_6999 trivial))))

theorem z_7734 : le (tf [E, T, F, T, E, E, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, T, E, E, T, F, E, F] [([E, T, F, E, T, E, F, T, E, E, T, F, E, F], [E, T, F, E, T, F, E, T, E, E, T, F, E, F]), ([E, T, F, T, E, E, F, E, T, E, T, F, E, F], [E, T, F, T, E, E, F, E, T, F, T, E, E, F]), ([E, T, F, T, E, E, F, T, E, E, E, F, T, F], [E, T, F, T, E, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6144 (And.intro z_6762 (And.intro z_5383 trivial)))

theorem z_7735 : le (tf [E, T, F, T, E, T, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, E, E, E, T, E, F, F] [([E, T, F, E, T, T, F, E, E, E, T, E, F, F], [E, T, F, E, T, T, F, E, E, E, T, F, E, F]), ([E, T, F, T, E, E, F, T, E, E, T, E, F, F], [E, T, F, T, E, E, F, T, E, E, T, F, E, F]), ([E, T, F, T, E, T, F, E, E, E, E, T, F, F], [E, T, F, T, E, T, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6750 (And.intro z_7734 (And.intro z_4813 trivial)))

theorem z_7736 : le (tf [E, T, F, E, T, E, F, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, F, T, E, E, T, E, F, F] [([E, E, F, T, T, E, F, T, E, E, T, E, F, F], [E, E, F, T, T, E, F, T, E, E, T, F, E, F]), ([E, T, F, E, E, T, F, T, E, E, T, E, F, F], [E, T, F, E, E, T, F, T, E, E, T, F, E, F]), ([E, T, F, E, T, E, F, E, T, E, T, E, F, F], [E, T, F, E, T, E, F, E, T, E, T, F, E, F]), ([E, T, F, E, T, E, F, T, E, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6691 (And.intro z_6880 (And.intro z_5253 (And.intro z_6988 trivial))))

theorem z_7737 : le (tf [E, T, T, F, E, E, F, T, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, F, T, E, E, T, E, F, F] [([E, T, E, F, T, E, F, T, E, E, T, E, F, F], [E, T, F, E, T, E, F, T, E, E, T, E, F, F]), ([E, T, T, F, E, E, F, E, T, E, T, E, F, F], [E, T, T, F, E, E, F, E, T, E, T, F, E, F]), ([E, T, T, F, E, E, F, T, E, E, E, T, F, F], [E, T, T, F, E, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7736 (And.intro z_5259 (And.intro z_6992 trivial)))

theorem z_7738 : le (tf [E, T, T, E, F, T, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, F, T, F, E, E, E, T, E, F, F] [([E, T, E, T, F, T, F, E, E, E, T, E, F, F], [E, T, F, T, E, T, F, E, E, E, T, E, F, F]), ([E, T, T, E, F, E, F, T, E, E, T, E, F, F], [E, T, T, F, E, E, F, T, E, E, T, E, F, F]), ([E, T, T, E, F, T, F, E, E, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7735 (And.intro z_7737 (And.intro z_6993 trivial)))

theorem z_7739 : le (tf [E, E, T, F, T, T, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, T, F, E, E, E, T, F, E, F] [([E, E, T, F, T, E, F, T, E, E, T, F, E, F], [E, E, T, F, T, E, F, T, E, E, T, F, F, E]), ([E, E, T, F, T, T, F, E, E, E, E, F, T, F], [E, F, T, E, T, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3832 (And.intro z_5477 trivial))

theorem z_7740 : le (tf [E, T, E, F, T, T, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, T, F, E, E, E, T, E, F, F] [([E, E, T, F, T, T, F, E, E, E, T, E, F, F], [E, E, T, F, T, T, F, E, E, E, T, F, E, F]), ([E, T, E, F, T, E, F, T, E, E, T, E, F, F], [E, T, F, E, T, E, F, T, E, E, T, E, F, F]), ([E, T, E, F, T, T, F, E, E, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7739 (And.intro z_7736 (And.intro z_6989 trivial)))

theorem z_7741 : le (tf [E, E, F, T, T, T, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, F, E, E, E, T, E, F, F] [([E, E, F, T, T, E, F, T, E, E, T, E, F, F], [E, E, F, T, T, E, F, T, E, E, T, F, E, F]), ([E, E, F, T, T, T, F, E, E, E, E, T, F, F], [E, F, E, T, T, T, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6691 (And.intro z_6984 trivial))

theorem z_7742 : le (tf [E, E, F, T, T, T, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, T, E, F, E, E, T, E, F, F] [([E, E, F, T, T, E, T, F, E, E, T, E, F, F], [E, E, F, T, T, E, T, F, E, E, T, F, E, F]), ([E, E, F, T, T, T, E, F, E, E, E, T, F, F], [E, F, E, T, T, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6435 (And.intro z_7295 trivial))

theorem z_7743 : le (tf [E, E, F, T, T, F, T, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, T, E, E, E, T, F, E, F] [([E, E, F, T, T, F, E, T, E, E, T, F, E, F], [E, F, E, T, T, F, E, T, E, E, T, F, E, F]), ([E, E, F, T, T, F, T, E, E, E, E, F, T, F], [E, F, E, T, T, F, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7486 (And.intro z_5295 trivial))

theorem z_7744 : le (tf [F, E, E, E, T, F, T, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, E, T, F, E, F] [([F, E, E, E, T, F, T, E, T, E, T, F, E, F], [F, E, E, E, T, F, T, E, T, F, T, E, E, F]), ([F, E, E, E, T, F, T, T, E, E, E, F, T, F], [F, E, E, E, T, F, T, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_6182 (And.intro z_6514 trivial))

theorem z_7745 : le (tf [E, F, E, T, E, F, T, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, T, T, E, E, T, F, E, F] [([E, F, E, E, T, F, T, T, E, E, T, F, E, F], [F, E, E, E, T, F, T, T, E, E, T, F, E, F]), ([E, F, E, T, E, F, T, E, T, E, T, F, E, F], [E, F, E, T, E, F, T, E, T, F, T, E, E, F]), ([E, F, E, T, E, F, T, T, E, E, E, F, T, F], [F, E, E, T, E, F, T, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7744 (And.intro z_6186 (And.intro z_6515 trivial)))

theorem z_7746 : le (tf [E, E, F, T, T, F, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, E, T, E, E, T, F, E, F] [([E, E, F, T, E, F, T, T, E, E, T, F, E, F], [E, F, E, T, E, F, T, T, E, E, T, F, E, F]), ([E, E, F, T, T, F, E, E, T, E, T, F, E, F], [E, E, F, T, T, F, E, E, T, F, T, E, E, F]), ([E, E, F, T, T, F, E, T, E, E, E, F, T, F], [E, F, E, T, T, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7745 (And.intro z_6188 (And.intro z_6516 trivial)))

theorem z_7747 : le (tf [E, E, F, T, T, F, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, F, T, E, E, E, T, E, F, F] [([E, E, F, T, T, F, E, T, E, E, T, E, F, F], [E, E, F, T, T, F, E, T, E, E, T, F, E, F]), ([E, E, F, T, T, F, T, E, E, E, E, T, F, F], [E, F, E, T, T, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7746 (And.intro z_7240 trivial))

theorem z_7748 : le (tf [E, T, F, E, E, F, T, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, T, T, E, E, T, F, E, F] [([E, E, F, T, E, F, T, T, E, E, T, F, E, F], [E, F, E, T, E, F, T, T, E, E, T, F, E, F]), ([E, T, F, E, E, F, T, E, T, E, T, F, E, F], [E, T, F, E, E, F, T, E, T, F, T, E, E, F]), ([E, T, F, E, E, F, T, T, E, E, E, F, T, F], [E, T, F, E, F, E, T, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7745 (And.intro z_6198 (And.intro z_6521 trivial)))

theorem z_7749 : le (tf [E, T, T, F, F, E, E, E, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, T, E, F, F] [([E, T, T, F, F, E, E, E, E, T, T, E, F, F], [E, T, T, F, F, E, E, E, E, T, T, F, E, F]), ([E, T, T, F, F, E, E, E, T, E, E, T, F, F], [E, T, T, F, F, E, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7220 (And.intro z_7228 trivial))

theorem z_7750 : le (tf [E, T, T, T, F, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, F, E, E, E, T, F, F] [([E, T, T, E, F, T, E, F, E, E, E, T, F, F], [E, T, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7297 trivial)

theorem z_7751 : le (tf [T, E, T, T, F, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, E, F, E, E, T, F, F] [([E, T, T, T, F, E, E, E, F, E, E, T, F, F], [E, T, T, T, F, E, E, F, E, E, E, T, F, F]), ([T, E, T, E, F, T, E, E, F, E, E, T, F, F], [T, E, T, F, E, T, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7750 (And.intro z_7299 trivial))

theorem z_7752 : le (tf [T, T, E, T, F, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, E, E, F, E, T, F, F] [([T, E, T, T, F, E, E, E, E, F, E, T, F, F], [T, E, T, T, F, E, E, E, F, E, E, T, F, F]), ([T, T, E, E, F, T, E, E, E, F, E, T, F, F], [T, T, E, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_7751 (And.intro z_7300 trivial))

theorem n_0 : UpperZero (tf [E, T, E, T, E, T, T, F, F, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, E, T, T, F, F, E, F, E, F, E] (lfZero_of_mirror_dec [E, T, E, T, E, T, T, F, F, E, F, E, F, E] (by decide +kernel)) [[E, E, T, T, E, T, T, F, F, E, F, E, F, E], [E, T, E, E, T, T, T, F, F, E, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2 (And.intro z_276 trivial))
    trivial

theorem n_1 : UpperZero (tf [E, T, E, T, E, F, T, F, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, E, F, T, F, T, E, F, E, F, E] (lfZero_of_mirror_dec [E, T, E, T, E, F, T, F, T, E, F, E, F, E] (by decide +kernel)) [[E, E, T, T, E, F, T, F, T, E, F, E, F, E], [E, T, E, E, T, F, T, F, T, E, F, E, F, E], [E, T, E, T, E, F, T, F, E, T, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1187 (And.intro z_1353 (And.intro z_1423 trivial)))
    trivial

theorem n_2 : UpperZero (tf [E, T, E, T, T, F, E, E, T, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, F, E, E, T, F, F, E, F, E] (lfZero_of_mirror_dec [E, T, E, T, T, F, E, E, T, F, F, E, F, E] (by decide +kernel)) [[E, E, T, T, T, F, E, E, T, F, F, E, F, E]] [([E, T, E, T, E, F, T, E, T, F, F, E, F, E], [E, T, E, T, E, F, T, F, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1188 trivial)
    (And.intro n_1 trivial)

theorem n_3 : UpperZero (tf [E, T, F, E, T, T, F, E, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1568)) [[E, E, F, T, T, T, F, E, T, F, F, E, E, E], [E, T, F, E, T, E, F, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1573 (And.intro z_1579 trivial))
    trivial

theorem n_4 : UpperZero (tf [E, T, F, E, T, F, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1567)) [[E, E, F, T, T, F, E, T, T, F, F, E, E, E], [E, T, F, E, E, F, T, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1749 (And.intro z_1750 trivial))
    trivial

theorem n_5 : UpperZero (tf [E, T, F, E, T, F, E, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1508)) [[E, E, F, T, T, F, E, T, F, E, T, F, E, E], [E, T, F, E, E, F, T, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, E, F, T, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1741 (And.intro z_1874 (And.intro z_1914 (And.intro z_1941 trivial))))
    trivial

theorem n_6 : UpperZero (tf [E, T, F, E, T, F, E, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, F, E, F, E, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, F, E, F, E, E] [E, T, F, E, T, F, E, T, T, F, F, E, E, E] (by decide +kernel) n_4) [[E, E, F, T, T, F, E, T, T, F, E, F, E, E], [E, T, F, E, E, F, T, T, T, F, E, F, E, E]] [([E, T, F, E, T, F, E, T, E, F, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1742 (And.intro z_1875 trivial))
    (And.intro n_5 trivial)

theorem n_7 : UpperZero (tf [E, T, F, E, T, T, F, F, E, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, F, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1951)) [[E, E, F, T, T, T, F, F, E, E, T, F, E, E], [E, T, F, E, T, T, F, F, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1952 (And.intro z_1514 trivial))
    trivial

theorem n_8 : UpperZero (tf [E, T, F, E, T, T, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, F, E, T, F, E, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, F, E, T, F, E, E] [E, T, F, E, T, T, F, F, E, E, T, F, E, E] (by decide +kernel) n_7) [[E, E, F, T, T, T, F, E, F, E, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, E, F, T, E]] [([E, T, F, E, T, E, F, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1745 (And.intro z_1955 trivial))
    (And.intro n_5 trivial)

theorem n_9 : UpperZero (tf [E, T, F, E, T, T, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, F, E, F, E, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, F, E, F, E, E] [E, T, F, E, T, T, F, E, T, F, F, E, E, E] (by decide +kernel) n_3) [[E, E, F, T, T, T, F, E, T, F, E, F, E, E]] [([E, T, F, E, T, E, F, T, T, F, E, F, E, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([E, T, F, E, T, T, F, E, E, F, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1746 trivial)
    (And.intro n_6 (And.intro n_8 trivial))

theorem n_10 : UpperZero (tf [E, T, F, T, E, E, F, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1956)) [] [([E, T, F, E, T, E, F, T, T, F, F, E, E, E], [E, T, F, E, T, F, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_4 trivial)

theorem n_11 : UpperZero (tf [E, T, F, T, E, E, F, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1545)) [[E, T, F, T, E, E, F, E, F, T, T, F, E, E], [E, T, F, T, E, E, F, T, F, E, E, F, T, E]] [([E, T, F, E, T, E, F, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1971 (And.intro z_1973 trivial))
    (And.intro n_5 trivial)

theorem n_12 : UpperZero (tf [E, T, F, T, E, E, F, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, T, F, E, F, E, E] (lfZero_of_reply [E, T, F, T, E, E, F, T, T, F, E, F, E, E] [E, T, F, T, E, E, F, T, T, F, F, E, E, E] (by decide +kernel) n_10) [] [([E, T, F, E, T, E, F, T, T, F, E, F, E, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([E, T, F, T, E, E, F, T, E, F, T, F, E, E], [E, T, F, T, E, E, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_6 (And.intro n_11 trivial))

theorem n_13 : UpperZero (tf [E, T, F, T, E, T, F, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, F, E, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1556)) [[E, T, F, E, T, T, F, F, E, E, E, T, F, E], [E, T, F, T, E, T, F, F, E, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1975 (And.intro z_1976 trivial))
    trivial

theorem n_14 : UpperZero (tf [E, T, F, T, E, T, F, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, F, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1557)) [] [([E, T, F, E, T, T, F, E, F, E, T, E, F, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E]), ([E, T, F, T, E, E, F, T, F, E, T, E, F, E], [E, T, F, T, E, E, F, T, F, E, T, F, E, E]), ([E, T, F, T, E, T, F, E, F, E, E, T, F, E], [E, T, F, T, E, T, F, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_8 (And.intro n_11 (And.intro n_13 trivial)))

theorem n_15 : UpperZero (tf [E, T, F, T, E, T, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1558)) [] [([E, T, F, E, T, T, F, E, T, F, E, E, F, E], [E, T, F, E, T, T, F, E, T, F, E, F, E, E]), ([E, T, F, T, E, E, F, T, T, F, E, E, F, E], [E, T, F, T, E, E, F, T, T, F, E, F, E, E]), ([E, T, F, T, E, T, F, E, E, F, T, E, F, E], [E, T, F, T, E, T, F, E, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_9 (And.intro n_12 (And.intro n_14 trivial)))

theorem n_16 : UpperZero (tf [E, T, F, T, E, T, F, E, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, T, E, T, F, E, T, E, F, E, F, E] [E, T, F, T, E, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_15) [[E, T, F, E, T, T, F, E, T, E, F, E, F, E], [E, T, F, T, E, E, F, T, T, E, F, E, F, E], [E, T, F, T, E, T, F, E, E, T, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1998 (And.intro z_2000 (And.intro z_2036 trivial)))
    trivial

theorem n_17 : UpperZero (tf [E, T, F, E, T, T, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, F, E, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, F, E, E, F, E] [E, T, F, E, T, T, F, E, T, F, E, F, E, E] (by decide +kernel) n_9) [[E, E, F, T, T, T, F, E, T, F, E, E, F, E], [E, T, F, E, T, E, F, T, T, F, E, E, F, E], [E, T, F, E, T, T, F, E, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2074 (And.intro z_2120 (And.intro z_2121 trivial)))
    trivial

theorem n_18 : UpperZero (tf [E, T, F, E, T, F, E, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, F, E, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, F, E, E, F, E] [E, T, F, E, T, F, E, T, T, F, E, F, E, E] (by decide +kernel) n_6) [[E, E, F, T, T, F, E, T, T, F, E, E, F, E], [E, T, F, E, E, F, T, T, T, F, E, E, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2072 (And.intro z_2130 (And.intro z_2119 trivial)))
    trivial

theorem n_19 : UpperZero (tf [E, T, F, E, T, F, E, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1995)) [[E, E, F, T, T, F, E, T, F, T, E, E, F, E], [E, T, F, E, E, F, T, T, F, T, E, E, F, E]] [([E, T, F, E, T, F, E, T, F, E, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2126 (And.intro z_2131 trivial))
    (And.intro n_5 trivial)

theorem n_20 : UpperZero (tf [E, T, F, E, T, F, E, T, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, T, E, F, E, F, E] [E, T, F, E, T, F, E, T, T, F, E, E, F, E] (by decide +kernel) n_18) [[E, E, F, T, T, F, E, T, T, E, F, E, F, E], [E, T, F, E, E, F, T, T, T, E, F, E, F, E]] [([E, T, F, E, T, F, E, T, E, T, F, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2127 (And.intro z_2132 trivial))
    (And.intro n_19 trivial)

theorem n_21 : UpperZero (tf [E, T, F, E, T, T, F, F, E, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, F, E, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2134)) [[E, E, F, T, T, T, F, F, E, T, E, E, F, E]] [([E, T, F, E, T, T, F, F, E, E, T, E, F, E], [E, T, F, E, T, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2135 trivial)
    (And.intro n_7 trivial)

theorem n_22 : UpperZero (tf [E, T, F, E, T, T, F, E, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, F, T, E, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, F, T, E, E, F, E] [E, T, F, E, T, T, F, F, E, T, E, E, F, E] (by decide +kernel) n_21) [[E, E, F, T, T, T, F, E, F, T, E, E, F, E]] [([E, T, F, E, T, E, F, T, F, T, E, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([E, T, F, E, T, T, F, E, F, E, T, E, F, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2128 trivial)
    (And.intro n_19 (And.intro n_8 trivial))

theorem n_23 : UpperZero (tf [E, T, F, E, T, T, F, E, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, E, F, E, F, E] [E, T, F, E, T, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_17) [[E, E, F, T, T, T, F, E, T, E, F, E, F, E]] [([E, T, F, E, T, E, F, T, T, E, F, E, F, E], [E, T, F, E, T, F, E, T, T, E, F, E, F, E]), ([E, T, F, E, T, T, F, E, E, T, F, E, F, E], [E, T, F, E, T, T, F, E, F, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2129 trivial)
    (And.intro n_20 (And.intro n_22 trivial))

theorem n_24 : UpperZero (tf [E, T, F, E, T, F, T, E, E, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2144)) [[E, E, F, T, T, F, T, E, E, F, T, F, E, E], [E, T, F, E, T, F, T, E, E, F, E, F, T, E]] [([E, T, F, E, T, F, E, T, E, F, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2188 (And.intro z_2191 trivial))
    (And.intro n_5 trivial)

theorem n_25 : UpperZero (tf [E, T, F, E, T, F, T, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2145)) [[E, E, F, T, T, F, T, E, T, F, E, E, F, E]] [([E, T, F, E, T, F, E, T, T, F, E, E, F, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([E, T, F, E, T, F, T, E, E, F, T, E, F, E], [E, T, F, E, T, F, T, E, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2185 trivial)
    (And.intro n_6 (And.intro n_24 trivial))

theorem n_26 : UpperZero (tf [E, T, F, E, T, F, E, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2118)) [[E, E, F, T, T, F, E, E, T, F, T, F, E, E], [E, T, F, E, E, F, T, E, T, F, T, F, E, E], [E, T, F, E, T, F, E, E, T, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2262 (And.intro z_2295 (And.intro z_2306 trivial)))
    trivial

theorem n_27 : UpperZero (tf [E, T, F, T, E, E, F, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2169)) [[E, T, F, T, E, E, F, E, T, F, E, F, T, E]] [([E, T, F, E, T, E, F, E, T, F, T, F, E, E], [E, T, F, E, T, F, E, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 trivial)
    (And.intro n_26 trivial)

theorem n_28 : UpperZero (tf [E, T, F, T, E, E, T, F, E, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2175)) [[E, T, F, T, E, E, T, F, E, F, E, F, T, E]] [([E, T, F, E, T, E, T, F, E, F, T, F, E, E], [E, T, F, E, T, F, T, E, E, F, T, F, E, E]), ([E, T, F, T, E, E, E, F, T, F, T, F, E, E], [E, T, F, T, E, E, F, E, T, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2323 trivial)
    (And.intro n_24 (And.intro n_27 trivial))

theorem n_29 : UpperZero (tf [E, T, F, T, E, E, T, F, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2176)) [] [([E, T, F, E, T, E, T, F, T, F, E, E, F, E], [E, T, F, E, T, F, T, E, T, F, E, E, F, E]), ([E, T, F, T, E, E, T, F, E, F, T, E, F, E], [E, T, F, T, E, E, T, F, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_25 (And.intro n_28 trivial))

theorem n_30 : UpperZero (tf [E, T, F, T, E, E, F, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1999)) [] [([E, T, F, E, T, E, F, T, F, T, E, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([E, T, F, T, E, E, F, T, F, E, T, E, F, E], [E, T, F, T, E, E, F, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_19 (And.intro n_11 trivial))

theorem n_31 : UpperZero (tf [E, T, F, T, E, T, F, E, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, F, E, E, T, F, E] (lfZero_of_reply [E, T, F, T, E, T, F, E, F, E, E, T, F, E] [E, T, F, T, E, T, F, F, E, E, E, T, F, E] (by decide +kernel) n_13) [[E, T, F, E, T, T, F, E, F, E, E, T, F, E], [E, T, F, T, E, E, F, T, F, E, E, T, F, E], [E, T, F, T, E, T, F, E, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2018 (And.intro z_2027 (And.intro z_2324 trivial)))
    trivial

theorem n_32 : UpperZero (tf [E, T, F, E, T, T, F, F, E, E, F, T, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, F, E, E, F, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_1553)) [[E, E, F, T, T, T, F, F, E, E, F, T, E, E], [E, T, F, E, T, T, F, F, E, E, F, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2326 (And.intro z_2327 trivial))
    trivial

theorem n_33 : UpperZero (tf [E, T, F, E, T, T, F, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, F, E, E, E, T, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, F, E, E, E, T, F, E] [E, T, F, E, T, T, F, F, E, E, F, T, E, E] (by decide +kernel) n_32) [[E, E, F, T, T, T, F, F, E, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2329 (And.intro z_2330 trivial))
    trivial

theorem n_34 : UpperZero (tf [E, T, F, E, T, F, E, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2015)) [[E, E, F, T, T, F, E, T, F, E, E, T, F, E], [E, T, F, E, E, F, T, T, F, E, E, T, F, E], [E, T, F, E, T, F, E, E, F, T, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 (And.intro z_2400 (And.intro z_2436 (And.intro z_2437 trivial))))
    trivial

theorem n_35 : UpperZero (tf [E, T, F, E, T, T, F, E, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, F, E, E, T, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, F, E, E, T, F, E] [E, T, F, E, T, T, F, F, E, E, E, T, F, E] (by decide +kernel) n_33) [[E, E, F, T, T, T, F, E, F, E, E, T, F, E], [E, T, F, E, T, T, F, E, F, E, E, E, F, T]] [([E, T, F, E, T, E, F, T, F, E, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2375 (And.intro z_2438 trivial))
    (And.intro n_34 trivial)

theorem n_36 : UpperZero (tf [E, T, F, T, E, E, F, T, F, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, T, F, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2027)) [[E, T, F, T, E, E, F, E, F, T, E, T, F, E], [E, T, F, T, E, E, F, T, F, E, E, E, F, T]] [([E, T, F, E, T, E, F, T, F, E, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_2450 trivial))
    (And.intro n_34 trivial)

theorem n_37 : UpperZero (tf [E, T, F, T, E, T, F, E, E, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, E, F, E, T, F, E] (lfZero_of_reply [E, T, F, T, E, T, F, E, E, F, E, T, F, E] [E, T, F, T, E, T, F, E, F, E, E, T, F, E] (by decide +kernel) n_31) [[E, T, F, T, E, T, F, E, E, F, E, E, F, T]] [([E, T, F, E, T, T, F, E, E, F, E, T, F, E], [E, T, F, E, T, T, F, E, F, E, E, T, F, E]), ([E, T, F, T, E, E, F, T, E, F, E, T, F, E], [E, T, F, T, E, E, F, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2451 trivial)
    (And.intro n_35 (And.intro n_36 trivial))

theorem n_38 : UpperZero (tf [E, T, F, T, E, T, F, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, F, E, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2036)) [] [([E, T, F, E, T, T, F, E, E, T, F, E, F, E], [E, T, F, E, T, T, F, E, F, T, E, E, F, E]), ([E, T, F, T, E, E, F, T, E, T, F, E, F, E], [E, T, F, T, E, E, F, T, F, T, E, E, F, E]), ([E, T, F, T, E, T, F, E, E, E, F, T, F, E], [E, T, F, T, E, T, F, E, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_22 (And.intro n_30 (And.intro n_37 trivial)))

theorem n_39 : UpperZero (tf [E, T, F, T, E, T, E, F, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, E, F, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, T, E, T, E, F, T, E, F, E, F, E] [E, T, F, T, E, T, F, E, T, E, F, E, F, E] (by decide +kernel) n_16) [] [([E, T, F, E, T, T, E, F, T, E, F, E, F, E], [E, T, F, E, T, T, F, E, T, E, F, E, F, E]), ([E, T, F, T, E, E, T, F, T, E, F, E, F, E], [E, T, F, T, E, E, T, F, T, F, E, E, F, E]), ([E, T, F, T, E, T, E, F, E, T, F, E, F, E], [E, T, F, T, E, T, F, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_23 (And.intro n_29 (And.intro n_38 trivial)))

theorem n_40 : UpperZero (tf [E, T, F, T, E, E, T, F, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, T, E, E, T, F, T, E, F, E, F, E] [E, T, F, T, E, E, T, F, T, F, E, E, F, E] (by decide +kernel) n_29) [[E, T, F, E, T, E, T, F, T, E, F, E, F, E], [E, T, F, T, E, E, T, F, E, T, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2493 (And.intro z_2524 trivial))
    trivial

theorem n_41 : UpperZero (tf [E, T, F, T, E, T, E, E, T, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, T, E, E, T, F, F, E, F, E] (lfZero_of_reply [E, T, F, T, E, T, E, E, T, F, F, E, F, E] [E, T, F, T, E, T, E, F, T, E, F, E, F, E] (by decide +kernel) n_39) [[E, T, F, E, T, T, E, E, T, F, F, E, F, E]] [([E, T, F, T, E, E, T, E, T, F, F, E, F, E], [E, T, F, T, E, E, T, F, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2494 trivial)
    (And.intro n_40 trivial)

theorem n_42 : UpperZero (tf [E, T, F, E, T, F, T, E, E, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2491)) [[E, E, F, T, T, F, T, E, E, F, E, T, F, E], [E, T, F, E, T, F, T, E, E, F, E, E, F, T]] [([E, T, F, E, T, F, E, T, E, F, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2652 (And.intro z_2654 trivial))
    (And.intro n_34 trivial)

theorem n_43 : UpperZero (tf [E, T, F, E, T, F, T, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2492)) [[E, E, F, T, T, F, T, E, E, T, F, E, F, E]] [([E, T, F, E, T, F, E, T, E, T, F, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([E, T, F, E, T, F, T, E, E, E, F, T, F, E], [E, T, F, E, T, F, T, E, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2653 trivial)
    (And.intro n_19 (And.intro n_42 trivial))

theorem n_44 : UpperZero (tf [E, T, F, E, T, F, E, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, F, E, T, F, E] (lfZero_of_mirror_dec [E, T, F, E, T, F, E, E, T, F, E, T, F, E] (by decide +kernel)) [[E, E, F, T, T, F, E, E, T, F, E, T, F, E], [E, T, F, E, E, F, T, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, E, F, T, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, E, F, T]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2694 (And.intro z_2707 (And.intro z_2712 (And.intro z_2713 trivial))))
    trivial

theorem n_45 : UpperZero (tf [E, T, F, T, E, E, F, E, T, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, F, E, T, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2520)) [[E, T, F, T, E, E, F, E, E, F, T, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, E, F, T]] [([E, T, F, E, T, E, F, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2718 (And.intro z_2719 trivial))
    (And.intro n_44 trivial)

theorem n_46 : UpperZero (tf [E, T, F, T, E, E, T, F, E, F, E, T, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, F, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2523)) [[E, T, F, T, E, E, T, F, E, F, E, E, F, T]] [([E, T, F, E, T, E, T, F, E, F, E, T, F, E], [E, T, F, E, T, F, T, E, E, F, E, T, F, E]), ([E, T, F, T, E, E, E, F, T, F, E, T, F, E], [E, T, F, T, E, E, F, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2720 trivial)
    (And.intro n_42 (And.intro n_45 trivial))

theorem n_47 : UpperZero (tf [E, T, F, T, E, E, T, F, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, T, E, E, T, F, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2524)) [[E, T, F, T, E, E, E, F, T, T, F, E, F, E]] [([E, T, F, E, T, E, T, F, E, T, F, E, F, E], [E, T, F, E, T, F, T, E, E, T, F, E, F, E]), ([E, T, F, T, E, E, T, F, E, E, F, T, F, E], [E, T, F, T, E, E, T, F, E, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2676 trivial)
    (And.intro n_43 (And.intro n_46 trivial))

theorem n_48 : UpperZero (tf [E, T, E, T, F, E, T, F, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, F, E, T, F, T, E, F, E, F, E] (lfZero_of_reply [E, T, E, T, F, E, T, F, T, E, F, E, F, E] [E, T, F, T, E, E, T, F, T, E, F, E, F, E] (by decide +kernel) n_40) [[E, E, T, T, F, E, T, F, T, E, F, E, F, E], [E, T, E, E, F, T, T, F, T, E, F, E, F, E]] [([E, T, E, T, F, E, T, F, E, T, F, E, F, E], [E, T, F, T, E, E, T, F, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_271 (And.intro z_2650 trivial))
    (And.intro n_47 trivial)

theorem n_49 : UpperZero (tf [E, T, E, T, F, T, E, E, T, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, F, T, E, E, T, F, F, E, F, E] (lfZero_of_reply [E, T, E, T, F, T, E, E, T, F, F, E, F, E] [E, T, F, T, E, T, E, E, T, F, F, E, F, E] (by decide +kernel) n_41) [[E, E, T, T, F, T, E, E, T, F, F, E, F, E]] [([E, T, E, T, F, E, T, E, T, F, F, E, F, E], [E, T, E, T, F, E, T, F, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_272 trivial)
    (And.intro n_48 trivial)

theorem n_50 : UpperZero (tf [E, T, E, T, T, E, F, E, T, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, E, F, E, T, F, F, E, F, E] (lfZero_of_reply [E, T, E, T, T, E, F, E, T, F, F, E, F, E] [E, T, E, T, T, F, E, E, T, F, F, E, F, E] (by decide +kernel) n_2) [[E, E, T, T, T, E, F, E, T, F, F, E, F, E]] [([E, T, E, T, E, T, F, E, T, F, F, E, F, E], [E, T, E, T, F, T, E, E, T, F, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_273 trivial)
    (And.intro n_49 trivial)

theorem n_51 : UpperZero (tf [E, T, E, T, T, E, T, F, E, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, E, T, F, E, F, F, E, F, E] (lfZero_of_mirror_dec [E, T, E, T, T, E, T, F, E, F, F, E, F, E] (by decide +kernel)) [[E, E, T, T, T, E, T, F, E, F, F, E, F, E]] [([E, T, E, T, E, T, T, F, E, F, F, E, F, E], [E, T, E, T, E, T, T, F, F, E, F, E, F, E]), ([E, T, E, T, T, E, E, F, T, F, F, E, F, E], [E, T, E, T, T, E, F, E, T, F, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_274 trivial)
    (And.intro n_0 (And.intro n_50 trivial))

theorem n_52 : UpperZero (tf [E, T, E, T, T, T, E, E, F, F, F, E, F, E]) :=
  upperZero_of_pairs [E, T, E, T, T, T, E, E, F, F, F, E, F, E] (lfZero_of_mirror_dec [E, T, E, T, T, T, E, E, F, F, F, E, F, E] (by decide +kernel)) [[E, E, T, T, T, T, E, E, F, F, F, E, F, E]] [([E, T, E, T, T, E, T, E, F, F, F, E, F, E], [E, T, E, T, T, E, T, F, E, F, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_275 trivial)
    (And.intro n_51 trivial)

theorem n_53 : UpperZero (tf [E, T, T, E, E, T, T, F, F, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, E, T, T, F, F, E, E, F, F, E] (lfZero_of_mirror_dec [E, T, T, E, E, T, T, F, F, E, E, F, F, E] (by decide +kernel)) [] [([E, T, E, T, E, T, T, F, F, E, E, F, F, E], [E, T, E, T, E, T, T, F, F, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_0 trivial)

theorem n_54 : UpperZero (tf [E, T, T, E, E, F, T, F, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, E, F, T, F, T, E, E, F, F, E] (lfZero_of_mirror_dec [E, T, T, E, E, F, T, F, T, E, E, F, F, E] (by decide +kernel)) [[E, T, T, E, E, F, T, F, E, T, E, F, F, E]] [([E, T, E, T, E, F, T, F, T, E, E, F, F, E], [E, T, E, T, E, F, T, F, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2757 trivial)
    (And.intro n_1 trivial)

theorem n_55 : UpperZero (tf [E, T, T, E, T, F, E, E, T, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, T, F, E, E, T, F, E, F, F, E] (lfZero_of_mirror_dec [E, T, T, E, T, F, E, E, T, F, E, F, F, E] (by decide +kernel)) [[E, T, T, E, T, F, E, E, E, F, T, F, F, E]] [([E, T, E, T, T, F, E, E, T, F, E, F, F, E], [E, T, E, T, T, F, E, E, T, F, F, E, F, E]), ([E, T, T, E, E, F, T, E, T, F, E, F, F, E], [E, T, T, E, E, F, T, F, T, E, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2854 trivial)
    (And.intro n_2 (And.intro n_54 trivial))

theorem n_56 : UpperZero (tf [E, T, T, F, E, T, F, E, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2856)) [[E, T, T, F, E, E, F, T, T, F, F, E, E, E]] [([E, T, E, F, T, T, F, E, T, F, F, E, E, E], [E, T, F, E, T, T, F, E, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 trivial)
    (And.intro n_3 trivial)

theorem n_57 : UpperZero (tf [E, T, T, F, F, E, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2858)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_58 : UpperZero (tf [E, T, T, F, F, E, E, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, T, F, E, F, E, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, T, F, E, F, E, E] [E, T, T, F, F, E, E, T, T, F, F, E, E, E] (by decide +kernel) n_57) [[E, T, T, F, F, E, E, T, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2879 trivial)
    trivial

theorem n_59 : UpperZero (tf [E, T, T, F, F, E, E, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2895)) [[E, T, T, F, F, E, E, E, F, T, T, F, E, E], [E, T, T, F, F, E, E, T, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2896 (And.intro z_2878 trivial))
    trivial

theorem n_60 : UpperZero (tf [E, T, T, F, F, E, E, T, E, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, F, T, F, E, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, F, T, F, E, E] [E, T, T, F, F, E, E, T, F, E, T, F, E, E] (by decide +kernel) n_59) [[E, T, T, F, F, E, E, E, T, F, T, F, E, E], [E, T, T, F, F, E, E, T, E, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2899 (And.intro z_2904 trivial))
    trivial

theorem n_61 : UpperZero (tf [E, T, T, F, E, F, E, T, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, T, T, F, E, F, E, E] (lfZero_of_reply [E, T, T, F, E, F, E, T, T, F, E, F, E, E] [E, T, T, F, F, E, E, T, T, F, E, F, E, E] (by decide +kernel) n_58) [] [([E, T, E, F, T, F, E, T, T, F, E, F, E, E], [E, T, F, E, T, F, E, T, T, F, E, F, E, E]), ([E, T, T, F, E, F, E, T, E, F, T, F, E, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_6 (And.intro n_60 trivial))

theorem n_62 : UpperZero (tf [E, T, T, F, E, T, F, F, E, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, F, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2912)) [[E, T, T, F, E, T, F, F, E, E, E, F, T, E]] [([E, T, E, F, T, T, F, F, E, E, T, F, E, E], [E, T, F, E, T, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2917 trivial)
    (And.intro n_7 trivial)

theorem n_63 : UpperZero (tf [E, T, T, F, E, F, E, T, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, T, F, E, T, F, E, E] (lfZero_of_reply [E, T, T, F, E, F, E, T, F, E, T, F, E, E] [E, T, T, F, F, E, E, T, F, E, T, F, E, E] (by decide +kernel) n_59) [[E, T, T, F, E, F, E, E, F, T, T, F, E, E], [E, T, T, F, E, F, E, T, F, E, E, F, T, E]] [([E, T, E, F, T, F, E, T, F, E, T, F, E, E], [E, T, F, E, T, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2920 (And.intro z_2921 trivial))
    (And.intro n_5 trivial)

theorem n_64 : UpperZero (tf [E, T, T, F, E, T, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, F, E, T, F, E, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, F, E, T, F, E, E] [E, T, T, F, E, T, F, F, E, E, T, F, E, E] (by decide +kernel) n_62) [[E, T, T, F, E, T, F, E, F, E, E, F, T, E]] [([E, T, E, F, T, T, F, E, F, E, T, F, E, E], [E, T, F, E, T, T, F, E, F, E, T, F, E, E]), ([E, T, T, F, E, E, F, T, F, E, T, F, E, E], [E, T, T, F, E, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2924 trivial)
    (And.intro n_8 (And.intro n_63 trivial))

theorem n_65 : UpperZero (tf [E, T, T, F, E, T, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, T, F, E, F, E, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, T, F, E, F, E, E] [E, T, T, F, E, T, F, E, T, F, F, E, E, E] (by decide +kernel) n_56) [] [([E, T, E, F, T, T, F, E, T, F, E, F, E, E], [E, T, F, E, T, T, F, E, T, F, E, F, E, E]), ([E, T, T, F, E, E, F, T, T, F, E, F, E, E], [E, T, T, F, E, F, E, T, T, F, E, F, E, E]), ([E, T, T, F, E, T, F, E, E, F, T, F, E, E], [E, T, T, F, E, T, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_9 (And.intro n_61 (And.intro n_64 trivial)))

theorem n_66 : UpperZero (tf [E, T, T, F, E, T, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, T, F, E, E, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, T, F, E, E, F, E] [E, T, T, F, E, T, F, E, T, F, E, F, E, E] (by decide +kernel) n_65) [[E, T, T, F, E, E, F, T, T, F, E, E, F, E], [E, T, T, F, E, T, F, E, E, F, T, E, F, E]] [([E, T, E, F, T, T, F, E, T, F, E, E, F, E], [E, T, F, E, T, T, F, E, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2936 (And.intro z_2947 trivial))
    (And.intro n_17 trivial)

theorem n_67 : UpperZero (tf [E, T, T, F, F, E, E, T, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, T, F, E, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, T, F, E, E, F, E] [E, T, T, F, F, E, E, T, T, F, E, F, E, E] (by decide +kernel) n_58) [] [([E, T, T, F, F, E, E, T, E, F, T, E, F, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_60 trivial)

theorem n_68 : UpperZero (tf [E, T, T, F, F, E, E, T, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, T, E, F, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, T, E, F, E, F, E] [E, T, T, F, F, E, E, T, T, F, E, E, F, E] (by decide +kernel) n_67) [[E, T, T, F, F, E, E, T, E, T, F, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2949 trivial)
    trivial

theorem n_69 : UpperZero (tf [E, T, T, F, F, E, E, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2950)) [] [([E, T, T, F, F, E, E, T, F, E, T, E, F, E], [E, T, T, F, F, E, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_59 trivial)

theorem n_70 : UpperZero (tf [E, T, T, F, F, E, E, T, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, T, F, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, T, F, E, F, E] [E, T, T, F, F, E, E, T, F, T, E, E, F, E] (by decide +kernel) n_69) [[E, T, T, F, F, E, E, E, T, T, F, E, F, E], [E, T, T, F, F, E, E, T, E, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2956 (And.intro z_2958 trivial))
    trivial

theorem n_71 : UpperZero (tf [E, T, T, F, E, F, E, T, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, T, T, E, F, E, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, T, T, E, F, E, F, E] [E, T, T, F, F, E, E, T, T, E, F, E, F, E] (by decide +kernel) n_68) [] [([E, T, E, F, T, F, E, T, T, E, F, E, F, E], [E, T, F, E, T, F, E, T, T, E, F, E, F, E]), ([E, T, T, F, E, F, E, T, E, T, F, E, F, E], [E, T, T, F, F, E, E, T, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_20 (And.intro n_70 trivial))

theorem n_72 : UpperZero (tf [E, T, T, F, E, T, F, F, E, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, F, E, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2959)) [] [([E, T, E, F, T, T, F, F, E, T, E, E, F, E], [E, T, F, E, T, T, F, F, E, T, E, E, F, E]), ([E, T, T, F, E, T, F, F, E, E, T, E, F, E], [E, T, T, F, E, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_21 (And.intro n_62 trivial))

theorem n_73 : UpperZero (tf [E, T, T, F, E, F, E, T, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, T, F, T, E, E, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, T, F, T, E, E, F, E] [E, T, T, F, F, E, E, T, F, T, E, E, F, E] (by decide +kernel) n_69) [] [([E, T, E, F, T, F, E, T, F, T, E, E, F, E], [E, T, F, E, T, F, E, T, F, T, E, E, F, E]), ([E, T, T, F, E, F, E, T, F, E, T, E, F, E], [E, T, T, F, E, F, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_19 (And.intro n_63 trivial))

theorem n_74 : UpperZero (tf [E, T, T, F, E, T, F, E, F, T, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, F, T, E, E, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, F, T, E, E, F, E] [E, T, T, F, E, T, F, F, E, T, E, E, F, E] (by decide +kernel) n_72) [] [([E, T, E, F, T, T, F, E, F, T, E, E, F, E], [E, T, F, E, T, T, F, E, F, T, E, E, F, E]), ([E, T, T, F, E, E, F, T, F, T, E, E, F, E], [E, T, T, F, E, F, E, T, F, T, E, E, F, E]), ([E, T, T, F, E, T, F, E, F, E, T, E, F, E], [E, T, T, F, E, T, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_22 (And.intro n_73 (And.intro n_64 trivial)))

theorem n_75 : UpperZero (tf [E, T, T, F, E, T, F, E, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, T, E, F, E, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, T, E, F, E, F, E] [E, T, T, F, E, T, F, E, T, F, E, E, F, E] (by decide +kernel) n_66) [] [([E, T, E, F, T, T, F, E, T, E, F, E, F, E], [E, T, F, E, T, T, F, E, T, E, F, E, F, E]), ([E, T, T, F, E, E, F, T, T, E, F, E, F, E], [E, T, T, F, E, F, E, T, T, E, F, E, F, E]), ([E, T, T, F, E, T, F, E, E, T, F, E, F, E], [E, T, T, F, E, T, F, E, F, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_23 (And.intro n_71 (And.intro n_74 trivial)))

theorem n_76 : UpperZero (tf [E, T, T, F, E, T, F, E, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, T, E, E, F, F, E] [E, T, T, F, E, T, F, E, T, E, F, E, F, E] (by decide +kernel) n_75) [[E, T, E, F, T, T, F, E, T, E, E, F, F, E], [E, T, T, F, E, E, F, T, T, E, E, F, F, E], [E, T, T, F, E, T, F, E, E, T, E, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2986 (And.intro z_2989 (And.intro z_2990 trivial)))
    trivial

theorem n_77 : UpperZero (tf [E, T, F, E, T, T, F, E, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, T, E, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, T, E, E, F, F, E] [E, T, F, E, T, T, F, E, T, E, F, E, F, E] (by decide +kernel) n_23) [[E, E, F, T, T, T, F, E, T, E, E, F, F, E], [E, T, F, E, T, E, F, T, T, E, E, F, F, E], [E, T, F, E, T, T, F, E, E, T, E, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2991 (And.intro z_2983 (And.intro z_2985 trivial)))
    trivial

theorem n_78 : UpperZero (tf [E, T, F, E, T, F, T, E, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, T, E, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, T, E, T, E, F, E, F, E] [E, T, F, E, T, F, T, E, T, F, E, E, F, E] (by decide +kernel) n_25) [[E, E, F, T, T, F, T, E, T, E, F, E, F, E], [E, T, F, E, T, F, T, E, E, T, F, E, F, E]] [([E, T, F, E, T, F, E, T, T, E, F, E, F, E], [E, T, F, E, T, F, E, T, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2454 (And.intro z_2492 trivial))
    (And.intro n_18 trivial)

theorem n_79 : UpperZero (tf [E, T, F, E, T, F, T, E, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, T, E, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, T, E, T, E, E, F, F, E] [E, T, F, E, T, F, T, E, T, E, F, E, F, E] (by decide +kernel) n_78) [[E, E, F, T, T, F, T, E, T, E, E, F, F, E]] [([E, T, F, E, T, F, E, T, T, E, E, F, F, E], [E, T, F, E, T, F, E, T, T, E, F, E, F, E]), ([E, T, F, E, T, F, T, E, E, T, E, F, F, E], [E, T, F, E, T, F, T, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2992 trivial)
    (And.intro n_20 (And.intro n_43 trivial))

theorem n_80 : UpperZero (tf [E, T, F, E, T, T, F, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, T, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, T, F, E, F, E] [E, T, F, E, T, T, F, E, F, T, E, E, F, E] (by decide +kernel) n_22) [[E, E, F, T, T, T, F, E, E, T, F, E, F, E], [E, T, F, E, T, E, F, T, E, T, F, E, F, E], [E, T, F, E, T, T, F, E, E, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3025 (And.intro z_3028 (And.intro z_3032 trivial)))
    trivial

theorem n_81 : UpperZero (tf [E, T, F, E, T, F, E, T, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, T, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, T, F, E, F, E] [E, T, F, E, T, F, E, T, F, T, E, E, F, E] (by decide +kernel) n_19) [[E, E, F, T, T, F, E, T, E, T, F, E, F, E], [E, T, F, E, E, F, T, T, E, T, F, E, F, E], [E, T, F, E, T, F, E, E, T, T, F, E, F, E], [E, T, F, E, T, F, E, T, E, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 (And.intro z_2981 (And.intro z_2508 (And.intro z_3027 trivial))))
    trivial

theorem n_82 : UpperZero (tf [E, T, F, E, T, F, E, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3040)) [[E, E, F, T, T, F, E, E, T, T, F, F, E, E], [E, T, F, E, E, F, T, E, T, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3043 (And.intro z_3048 trivial))
    trivial

theorem n_83 : UpperZero (tf [E, T, F, E, T, F, E, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, T, F, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, T, F, E, F, E] [E, T, F, E, T, F, E, E, T, T, F, F, E, E] (by decide +kernel) n_82) [[E, E, F, T, T, F, E, E, T, T, F, E, F, E], [E, T, F, E, E, F, T, E, T, T, F, E, F, E]] [([E, T, F, E, T, F, E, E, T, E, F, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3018 (And.intro z_2582 trivial))
    (And.intro n_44 trivial)

theorem n_84 : UpperZero (tf [E, T, F, E, T, F, E, T, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, F, E, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, F, E, T, E, F, E] [E, T, F, E, T, F, E, T, F, E, T, F, E, E] (by decide +kernel) n_5) [[E, E, F, T, T, F, E, T, F, E, T, E, F, E], [E, T, F, E, E, F, T, T, F, E, T, E, F, E], [E, T, F, E, T, F, E, E, F, T, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3050 (And.intro z_2110 (And.intro z_3051 (And.intro z_2015 trivial))))
    trivial

theorem n_85 : UpperZero (tf [E, T, F, E, T, F, E, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, F, T, E, F, E] [E, T, F, E, T, F, E, T, F, E, T, E, F, E] (by decide +kernel) n_84) [[E, E, F, T, T, F, E, T, E, F, T, E, F, E], [E, T, F, E, E, F, T, T, E, F, T, E, F, E]] [([E, T, F, E, T, F, E, E, T, F, T, E, F, E], [E, T, F, E, T, F, E, E, T, F, T, F, E, E]), ([E, T, F, E, T, F, E, T, E, F, E, T, F, E], [E, T, F, E, T, F, E, T, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3019 (And.intro z_3033 trivial))
    (And.intro n_26 (And.intro n_34 trivial))

theorem n_86 : UpperZero (tf [E, T, F, E, T, F, E, T, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, T, E, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, T, E, T, E, F, F, E] [E, T, F, E, T, F, E, T, E, T, F, E, F, E] (by decide +kernel) n_81) [[E, E, F, T, T, F, E, T, E, T, E, F, F, E], [E, T, F, E, E, F, T, T, E, T, E, F, F, E]] [([E, T, F, E, T, F, E, E, T, T, E, F, F, E], [E, T, F, E, T, F, E, E, T, T, F, E, F, E]), ([E, T, F, E, T, F, E, T, E, E, T, F, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3020 (And.intro z_3034 trivial))
    (And.intro n_83 (And.intro n_85 trivial))

theorem n_87 : UpperZero (tf [E, T, F, E, T, T, F, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, F, E, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, F, E, T, E, F, E] [E, T, F, E, T, T, F, E, F, E, T, F, E, E] (by decide +kernel) n_8) [[E, E, F, T, T, T, F, E, F, E, T, E, F, E]] [([E, T, F, E, T, E, F, T, F, E, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, T, E, F, E]), ([E, T, F, E, T, T, F, E, F, E, E, T, F, E], [E, T, F, E, T, T, F, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3052 trivial)
    (And.intro n_84 (And.intro n_33 trivial))

theorem n_88 : UpperZero (tf [E, T, F, E, T, T, F, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, F, T, E, F, E] [E, T, F, E, T, T, F, E, F, E, T, E, F, E] (by decide +kernel) n_87) [[E, E, F, T, T, T, F, E, E, F, T, E, F, E]] [([E, T, F, E, T, E, F, T, E, F, T, E, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E]), ([E, T, F, E, T, T, F, E, E, F, E, T, F, E], [E, T, F, E, T, T, F, E, F, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3021 trivial)
    (And.intro n_85 (And.intro n_35 trivial))

theorem n_89 : UpperZero (tf [E, T, F, E, T, T, F, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, T, E, F, F, E] [E, T, F, E, T, T, F, E, E, T, F, E, F, E] (by decide +kernel) n_80) [[E, E, F, T, T, T, F, E, E, T, E, F, F, E]] [([E, T, F, E, T, E, F, T, E, T, E, F, F, E], [E, T, F, E, T, F, E, T, E, T, E, F, F, E]), ([E, T, F, E, T, T, F, E, E, E, T, F, F, E], [E, T, F, E, T, T, F, E, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3022 trivial)
    (And.intro n_86 (And.intro n_88 trivial))

theorem n_90 : UpperZero (tf [E, T, F, E, T, T, E, F, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, F, T, E, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, F, T, E, E, F, F, E] [E, T, F, E, T, T, F, E, T, E, E, F, F, E] (by decide +kernel) n_77) [[E, E, F, T, T, T, E, F, T, E, E, F, F, E]] [([E, T, F, E, T, E, T, F, T, E, E, F, F, E], [E, T, F, E, T, F, T, E, T, E, E, F, F, E]), ([E, T, F, E, T, T, E, F, E, T, E, F, F, E], [E, T, F, E, T, T, F, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3023 trivial)
    (And.intro n_79 (And.intro n_89 trivial))

theorem n_91 : UpperZero (tf [E, T, T, F, F, E, T, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3056)) [[E, T, T, F, F, E, T, E, E, F, T, E, F, E]] [([E, T, T, F, F, E, E, T, T, F, E, E, F, E], [E, T, T, F, F, E, E, T, T, F, E, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3057 trivial)
    (And.intro n_58 trivial)

theorem n_92 : UpperZero (tf [E, T, T, F, F, E, T, E, T, E, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, T, E, F, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, T, E, F, E, F, E] [E, T, T, F, F, E, T, E, T, F, E, E, F, E] (by decide +kernel) n_91) [[E, T, T, F, F, E, T, E, E, T, F, E, F, E]] [([E, T, T, F, F, E, E, T, T, E, F, E, F, E], [E, T, T, F, F, E, E, T, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3063 trivial)
    (And.intro n_67 trivial)

theorem n_93 : UpperZero (tf [E, T, T, F, F, E, T, E, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, T, E, E, F, F, E] [E, T, T, F, F, E, T, E, T, E, F, E, F, E] (by decide +kernel) n_92) [[E, T, T, F, F, E, T, E, E, T, E, F, F, E]] [([E, T, T, F, F, E, E, T, T, E, E, F, F, E], [E, T, T, F, F, E, E, T, T, E, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3064 trivial)
    (And.intro n_68 trivial)

theorem n_94 : UpperZero (tf [E, T, T, F, F, E, T, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, T, F, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3063)) [[E, T, T, F, F, E, T, E, E, E, F, T, F, E]] [([E, T, T, F, F, E, E, T, E, T, F, E, F, E], [E, T, T, F, F, E, E, T, F, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 trivial)
    (And.intro n_69 trivial)

theorem n_95 : UpperZero (tf [E, T, T, F, F, E, T, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, E, T, E, F, F, E] [E, T, T, F, F, E, T, E, E, T, F, E, F, E] (by decide +kernel) n_94) [[E, T, T, F, F, E, T, E, E, E, T, F, F, E]] [([E, T, T, F, F, E, E, T, E, T, E, F, F, E], [E, T, T, F, F, E, E, T, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3068 trivial)
    (And.intro n_70 trivial)

theorem n_96 : UpperZero (tf [E, T, T, F, E, F, T, E, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, T, E, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, F, T, E, T, E, E, F, F, E] [E, T, T, F, F, E, T, E, T, E, E, F, F, E] (by decide +kernel) n_93) [] [([E, T, E, F, T, F, T, E, T, E, E, F, F, E], [E, T, F, E, T, F, T, E, T, E, E, F, F, E]), ([E, T, T, F, E, F, E, T, T, E, E, F, F, E], [E, T, T, F, E, F, E, T, T, E, F, E, F, E]), ([E, T, T, F, E, F, T, E, E, T, E, F, F, E], [E, T, T, F, F, E, T, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_79 (And.intro n_71 (And.intro n_95 trivial)))

theorem n_97 : UpperZero (tf [E, T, T, F, E, T, F, E, E, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, E, T, F, E, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, E, T, F, E, F, E] [E, T, T, F, E, T, F, E, F, T, E, E, F, E] (by decide +kernel) n_74) [[E, T, T, F, E, E, F, T, E, T, F, E, F, E], [E, T, T, F, E, T, F, E, E, E, F, T, F, E]] [([E, T, E, F, T, T, F, E, E, T, F, E, F, E], [E, T, F, E, T, T, F, E, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3078 (And.intro z_3080 trivial))
    (And.intro n_80 trivial)

theorem n_98 : UpperZero (tf [E, T, T, F, F, E, E, T, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, T, E, F, F, E] [E, T, T, F, F, E, E, T, E, T, F, E, F, E] (by decide +kernel) n_70) [[E, T, T, F, F, E, E, E, T, T, E, F, F, E], [E, T, T, F, F, E, E, T, E, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2987 (And.intro z_3081 trivial))
    trivial

theorem n_99 : UpperZero (tf [E, T, T, F, F, E, E, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2948)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_100 : UpperZero (tf [E, T, T, F, F, E, E, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, T, T, F, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, E, T, T, F, E, F, E] [E, T, T, F, F, E, E, E, T, T, F, F, E, E] (by decide +kernel) n_99) [[E, T, T, F, F, E, E, E, T, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3074 trivial)
    trivial

theorem n_101 : UpperZero (tf [E, T, T, F, F, E, E, F, T, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, F, T, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2871)) [[E, T, T, F, F, E, E, F, E, T, T, F, E, E], [E, T, T, F, F, E, E, F, T, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2886 (And.intro z_2898 trivial))
    trivial

theorem n_102 : UpperZero (tf [E, T, T, F, F, E, E, F, T, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, F, T, E, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, F, T, E, T, E, F, E] [E, T, T, F, F, E, E, F, T, E, T, F, E, E] (by decide +kernel) n_101) [[E, T, T, F, F, E, E, F, E, T, T, E, F, E], [E, T, T, F, F, E, E, F, T, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3082 (And.intro z_2928 trivial))
    trivial

theorem n_103 : UpperZero (tf [E, T, T, F, F, E, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, E, T, F, T, E, F, E] [E, T, T, F, F, E, E, F, T, E, T, E, F, E] (by decide +kernel) n_102) [[E, T, T, F, F, E, E, E, T, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 trivial)
    trivial

theorem n_104 : UpperZero (tf [E, T, T, F, F, E, E, E, T, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, T, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, E, T, T, E, F, F, E] [E, T, T, F, F, E, E, E, T, T, F, E, F, E] (by decide +kernel) n_100) [] [([E, T, T, F, F, E, E, E, T, E, T, F, F, E], [E, T, T, F, F, E, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_103 trivial)

theorem n_105 : UpperZero (tf [E, T, T, F, F, E, E, T, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, F, T, E, F, E] [E, T, T, F, F, E, E, T, E, F, T, F, E, E] (by decide +kernel) n_60) [[E, T, T, F, F, E, E, T, E, F, E, T, F, E]] [([E, T, T, F, F, E, E, E, T, F, T, E, F, E], [E, T, T, F, F, E, E, F, T, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2934 trivial)
    (And.intro n_102 trivial)

theorem n_106 : UpperZero (tf [E, T, T, F, F, E, E, T, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, E, T, E, E, T, F, F, E] [E, T, T, F, F, E, E, T, E, F, T, E, F, E] (by decide +kernel) n_105) [] [([E, T, T, F, F, E, E, E, T, E, T, F, F, E], [E, T, T, F, F, E, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_103 trivial)

theorem n_107 : UpperZero (tf [E, T, T, F, E, F, E, T, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, T, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, T, E, T, E, F, F, E] [E, T, T, F, F, E, E, T, E, T, E, F, F, E] (by decide +kernel) n_98) [] [([E, T, E, F, T, F, E, T, E, T, E, F, F, E], [E, T, F, E, T, F, E, T, E, T, E, F, F, E]), ([E, T, T, F, E, F, E, E, T, T, E, F, F, E], [E, T, T, F, F, E, E, E, T, T, E, F, F, E]), ([E, T, T, F, E, F, E, T, E, E, T, F, F, E], [E, T, T, F, F, E, E, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_86 (And.intro n_104 (And.intro n_106 trivial)))

theorem n_108 : UpperZero (tf [E, T, T, F, F, E, E, F, T, F, E, T, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, F, T, F, E, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3084)) [[E, T, T, F, F, E, E, F, E, F, T, T, E, E], [E, T, T, F, F, E, E, F, T, F, E, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3091 (And.intro z_2907 trivial))
    trivial

theorem n_109 : UpperZero (tf [E, T, T, F, F, E, T, F, E, E, F, T, E, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, F, E, E, F, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3087)) [[E, T, T, F, F, E, T, F, E, E, F, E, T, E]] [([E, T, T, F, F, E, E, F, T, E, F, T, E, E], [E, T, T, F, F, E, E, F, T, F, E, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2909 trivial)
    (And.intro n_108 trivial)

theorem n_110 : UpperZero (tf [E, T, T, F, F, E, T, F, E, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, F, E, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3088)) [] [([E, T, T, F, F, E, E, F, T, E, T, E, F, E], [E, T, T, F, F, E, E, F, T, E, T, F, E, E]), ([E, T, T, F, F, E, T, F, E, E, E, T, F, E], [E, T, T, F, F, E, T, F, E, E, F, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_101 (And.intro n_109 trivial))

theorem n_111 : UpperZero (tf [E, T, T, F, F, T, E, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, F, E, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3089)) [[E, T, T, F, F, T, E, F, E, E, E, E, F, T]] [([E, T, T, F, F, E, T, F, E, E, E, T, F, E], [E, T, T, F, F, E, T, F, E, E, F, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3092 trivial)
    (And.intro n_109 trivial)

theorem n_112 : UpperZero (tf [E, T, T, F, F, T, E, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, E, F, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3090)) [] [([E, T, T, F, F, E, T, E, F, E, T, E, F, E], [E, T, T, F, F, E, T, F, E, E, T, E, F, E]), ([E, T, T, F, F, T, E, E, F, E, E, T, F, E], [E, T, T, F, F, T, E, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_110 (And.intro n_111 trivial))

theorem n_113 : UpperZero (tf [E, T, T, F, F, T, E, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, T, E, E, E, F, T, E, F, E] [E, T, T, F, F, T, E, E, F, E, T, E, F, E] (by decide +kernel) n_112) [[E, T, T, F, F, E, T, E, E, F, T, E, F, E], [E, T, T, F, F, T, E, E, E, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3057 (And.intro z_2946 trivial))
    trivial

theorem n_114 : UpperZero (tf [E, T, T, F, F, T, E, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, T, E, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, F, T, E, E, E, E, T, F, F, E] [E, T, T, F, F, T, E, E, E, F, T, E, F, E] (by decide +kernel) n_113) [[E, T, T, F, F, E, T, E, E, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3068 trivial)
    trivial

theorem n_115 : UpperZero (tf [E, T, T, F, E, T, F, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, F, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, F, E, E, T, E, F, F, E] [E, T, T, F, E, T, F, E, E, T, F, E, F, E] (by decide +kernel) n_97) [] [([E, T, E, F, T, T, F, E, E, T, E, F, F, E], [E, T, F, E, T, T, F, E, E, T, E, F, F, E]), ([E, T, T, F, E, E, F, T, E, T, E, F, F, E], [E, T, T, F, E, F, E, T, E, T, E, F, F, E]), ([E, T, T, F, E, T, F, E, E, E, T, F, F, E], [E, T, T, F, F, T, E, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_89 (And.intro n_107 (And.intro n_114 trivial)))

theorem n_116 : UpperZero (tf [E, T, T, F, E, T, E, F, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, F, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, F, T, E, E, F, F, E] [E, T, T, F, E, T, F, E, T, E, E, F, F, E] (by decide +kernel) n_76) [] [([E, T, E, F, T, T, E, F, T, E, E, F, F, E], [E, T, F, E, T, T, E, F, T, E, E, F, F, E]), ([E, T, T, F, E, E, T, F, T, E, E, F, F, E], [E, T, T, F, E, F, T, E, T, E, E, F, F, E]), ([E, T, T, F, E, T, E, F, E, T, E, F, F, E], [E, T, T, F, E, T, F, E, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_90 (And.intro n_96 (And.intro n_115 trivial)))

theorem n_117 : UpperZero (tf [E, T, T, F, E, E, T, F, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, T, F, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, T, F, T, E, E, F, F, E] [E, T, T, F, E, F, T, E, T, E, E, F, F, E] (by decide +kernel) n_96) [[E, T, E, F, T, E, T, F, T, E, E, F, F, E], [E, T, T, F, E, E, T, F, E, T, E, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3150 (And.intro z_3186 trivial))
    trivial

theorem n_118 : UpperZero (tf [E, T, T, F, E, T, E, E, T, F, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, E, T, F, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, T, E, E, T, F, E, F, F, E] [E, T, T, F, E, T, E, F, T, E, E, F, F, E] (by decide +kernel) n_116) [[E, T, E, F, T, T, E, E, T, F, E, F, F, E], [E, T, T, F, E, T, E, E, E, F, T, F, F, E]] [([E, T, T, F, E, E, T, E, T, F, E, F, F, E], [E, T, T, F, E, E, T, F, T, E, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3175 (And.intro z_3189 trivial))
    (And.intro n_117 trivial)

theorem n_119 : UpperZero (tf [E, T, T, F, E, F, T, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, T, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, F, T, E, E, T, E, F, F, E] [E, T, T, F, F, E, T, E, E, T, E, F, F, E] (by decide +kernel) n_95) [[E, T, E, F, T, F, T, E, E, T, E, F, F, E], [E, T, T, F, E, F, T, E, E, E, T, F, F, E]] [([E, T, T, F, E, F, E, T, E, T, E, F, F, E], [E, T, T, F, F, E, E, T, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3190 (And.intro z_3185 trivial))
    (And.intro n_98 trivial)

theorem n_120 : UpperZero (tf [E, T, F, E, T, F, T, E, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, T, E, F, F, E] [E, T, F, E, T, F, T, E, E, T, F, E, F, E] (by decide +kernel) n_43) [[E, E, F, T, T, F, T, E, E, T, E, F, F, E], [E, T, F, E, T, F, T, E, E, E, T, F, F, E]] [([E, T, F, E, T, F, E, T, E, T, E, F, F, E], [E, T, F, E, T, F, E, T, E, T, F, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3191 (And.intro z_2754 trivial))
    (And.intro n_81 trivial)

theorem n_121 : UpperZero (tf [E, T, F, E, T, F, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, F, T, E, F, E] [E, T, F, E, T, F, E, E, T, F, T, F, E, E] (by decide +kernel) n_26) [[E, E, F, T, T, F, E, E, T, F, T, E, F, E], [E, T, F, E, E, F, T, E, T, F, T, E, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2722 (And.intro z_3157 (And.intro z_2507 trivial)))
    trivial

theorem n_122 : UpperZero (tf [E, T, F, E, T, F, E, E, T, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, E, E, T, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, E, E, T, T, E, F, F, E] [E, T, F, E, T, F, E, E, T, T, F, E, F, E] (by decide +kernel) n_83) [[E, E, F, T, T, F, E, E, T, T, E, F, F, E], [E, T, F, E, E, F, T, E, T, T, E, F, F, E]] [([E, T, F, E, T, F, E, E, T, E, T, F, F, E], [E, T, F, E, T, F, E, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3179 (And.intro z_3300 trivial))
    (And.intro n_121 trivial)

theorem n_123 : UpperZero (tf [E, T, F, E, E, T, F, E, T, T, F, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, T, F, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2668)) [[E, E, F, T, E, T, F, E, T, T, F, F, E, E], [E, T, F, E, E, E, F, T, T, T, F, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3304 (And.intro z_3305 trivial))
    trivial

theorem n_124 : UpperZero (tf [E, T, F, E, E, T, F, E, T, T, F, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, T, F, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, F, E, T, T, F, E, F, E] [E, T, F, E, E, T, F, E, T, T, F, F, E, E] (by decide +kernel) n_123) [[E, E, F, T, E, T, F, E, T, T, F, E, F, E], [E, T, F, E, E, E, F, T, T, T, F, E, F, E], [E, T, F, E, E, T, F, E, T, E, F, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3256 (And.intro z_3306 (And.intro z_2630 trivial)))
    trivial

theorem n_125 : UpperZero (tf [E, T, F, E, E, T, F, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, F, E, T, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2483)) [[E, E, F, T, E, T, F, E, T, F, T, F, E, E], [E, T, F, E, E, E, F, T, T, F, T, F, E, E], [E, T, F, E, E, T, F, E, T, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3260 (And.intro z_3307 (And.intro z_3288 trivial)))
    trivial

theorem n_126 : UpperZero (tf [E, T, F, E, T, E, F, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, E, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, E, F, E, T, F, T, E, F, E] [E, T, F, E, T, F, E, E, T, F, T, E, F, E] (by decide +kernel) n_121) [[E, E, F, T, T, E, F, E, T, F, T, E, F, E]] [([E, T, F, E, E, T, F, E, T, F, T, E, F, E], [E, T, F, E, E, T, F, E, T, F, T, F, E, E]), ([E, T, F, E, T, E, F, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3261 trivial)
    (And.intro n_125 (And.intro n_44 trivial))

theorem n_127 : UpperZero (tf [E, T, F, E, T, E, F, E, T, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, F, E, T, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, E, F, E, T, T, E, F, F, E] [E, T, F, E, T, F, E, E, T, T, E, F, F, E] (by decide +kernel) n_122) [[E, E, F, T, T, E, F, E, T, T, E, F, F, E]] [([E, T, F, E, E, T, F, E, T, T, E, F, F, E], [E, T, F, E, E, T, F, E, T, T, F, E, F, E]), ([E, T, F, E, T, E, F, E, T, E, T, F, F, E], [E, T, F, E, T, E, F, E, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3262 trivial)
    (And.intro n_124 (And.intro n_126 trivial))

theorem n_128 : UpperZero (tf [E, T, F, E, T, F, T, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, F, T, E, F, E] [E, T, F, E, T, F, T, E, E, F, T, F, E, E] (by decide +kernel) n_24) [[E, E, F, T, T, F, T, E, E, F, T, E, F, E], [E, T, F, E, T, F, T, E, E, F, E, T, F, E]] [([E, T, F, E, T, F, E, T, E, F, T, E, F, E], [E, T, F, E, T, F, E, T, F, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3308 (And.intro z_2491 trivial))
    (And.intro n_84 trivial)

theorem n_129 : UpperZero (tf [E, T, F, E, T, F, T, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, F, T, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, F, T, E, E, E, T, F, F, E] [E, T, F, E, T, F, T, E, E, F, T, E, F, E] (by decide +kernel) n_128) [[E, E, F, T, T, F, T, E, E, E, T, F, F, E]] [([E, T, F, E, T, F, E, T, E, E, T, F, F, E], [E, T, F, E, T, F, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3263 trivial)
    (And.intro n_85 trivial)

theorem n_130 : UpperZero (tf [E, T, F, E, T, E, T, F, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, T, F, E, T, E, F, F, E] (lfZero_of_reply [E, T, F, E, T, E, T, F, E, T, E, F, F, E] [E, T, F, E, T, F, T, E, E, T, E, F, F, E] (by decide +kernel) n_120) [[E, E, F, T, T, E, T, F, E, T, E, F, F, E], [E, T, F, E, E, T, T, F, E, T, E, F, F, E]] [([E, T, F, E, T, E, E, F, T, T, E, F, F, E], [E, T, F, E, T, E, F, E, T, T, E, F, F, E]), ([E, T, F, E, T, E, T, F, E, E, T, F, F, E], [E, T, F, E, T, F, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3264 (And.intro z_3293 trivial))
    (And.intro n_127 (And.intro n_129 trivial))

theorem n_131 : UpperZero (tf [E, T, T, F, E, F, E, E, T, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, T, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, F, E, E, T, T, E, F, F, E] [E, T, T, F, F, E, E, E, T, T, E, F, F, E] (by decide +kernel) n_104) [[E, T, T, F, E, F, E, E, T, E, T, F, F, E]] [([E, T, E, F, T, F, E, E, T, T, E, F, F, E], [E, T, F, E, T, F, E, E, T, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3183 trivial)
    (And.intro n_122 trivial)

theorem n_132 : UpperZero (tf [E, E, T, F, T, F, E, E, T, F, T, F, E, E]) :=
  upperZero_of_pairs [E, E, T, F, T, F, E, E, T, F, T, F, E, E] (lfZero_of_mirror_dec [E, E, T, F, T, F, E, E, T, F, T, F, E, E] (by decide +kernel)) [[E, E, T, F, E, F, T, E, T, F, T, F, E, E], [E, E, T, F, T, F, E, E, T, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3323 (And.intro z_3328 trivial))
    trivial

theorem n_133 : UpperZero (tf [E, T, E, F, T, F, E, E, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, E, F, T, F, E, E, T, F, T, E, F, E] (lfZero_of_mirror_dec [E, T, E, F, T, F, E, E, T, F, T, E, F, E] (by decide +kernel)) [[E, T, E, F, E, F, T, E, T, F, T, E, F, E]] [([E, E, T, F, T, F, E, E, T, F, T, E, F, E], [E, E, T, F, T, F, E, E, T, F, T, F, E, E]), ([E, T, E, F, T, F, E, E, T, F, E, T, F, E], [E, T, F, E, T, F, E, E, T, F, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3331 trivial)
    (And.intro n_132 (And.intro n_44 trivial))

theorem n_134 : UpperZero (tf [E, T, T, F, F, E, E, E, E, T, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, E, E, E, T, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, F, E, E, E, E, T, T, F, F, E] (by decide +kernel)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_135 : UpperZero (tf [E, T, T, F, E, F, E, E, T, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, E, E, T, E, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, E, F, E, E, T, E, T, F, F, E] (by decide +kernel)) [] [([E, T, E, F, T, F, E, E, T, E, T, F, F, E], [E, T, E, F, T, F, E, E, T, F, T, E, F, E]), ([E, T, T, F, E, F, E, E, E, T, T, F, F, E], [E, T, T, F, F, E, E, E, E, T, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_133 (And.intro n_134 trivial))

theorem n_136 : UpperZero (tf [E, T, T, F, E, E, F, E, T, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, F, E, T, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, F, E, T, T, E, F, F, E] [E, T, T, F, E, F, E, E, T, T, E, F, F, E] (by decide +kernel) n_131) [] [([E, T, E, F, T, E, F, E, T, T, E, F, F, E], [E, T, F, E, T, E, F, E, T, T, E, F, F, E]), ([E, T, T, F, E, E, F, E, T, E, T, F, F, E], [E, T, T, F, E, F, E, E, T, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_127 (And.intro n_135 trivial))

theorem n_137 : UpperZero (tf [E, T, T, F, F, E, T, E, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, F, E, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, F, E, T, E, F, E] [E, T, T, F, F, E, T, F, E, E, T, E, F, E] (by decide +kernel) n_110) [[E, T, T, F, F, E, T, E, F, E, E, T, F, E]] [([E, T, T, F, F, E, E, T, F, E, T, E, F, E], [E, T, T, F, F, E, E, T, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 trivial)
    (And.intro n_59 trivial)

theorem n_138 : UpperZero (tf [E, T, T, F, F, E, T, E, E, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, F, T, E, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, E, F, T, E, F, E] [E, T, T, F, F, E, T, E, F, E, T, E, F, E] (by decide +kernel) n_137) [[E, T, T, F, F, E, T, E, E, F, E, T, F, E]] [([E, T, T, F, F, E, E, T, E, F, T, E, F, E], [E, T, T, F, F, E, E, T, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3062 trivial)
    (And.intro n_60 trivial)

theorem n_139 : UpperZero (tf [E, T, T, F, F, E, T, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, F, E, T, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, F, E, T, E, E, E, T, F, F, E] [E, T, T, F, F, E, T, E, E, F, T, E, F, E] (by decide +kernel) n_138) [] [([E, T, T, F, F, E, E, T, E, E, T, F, F, E], [E, T, T, F, F, E, E, T, E, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_105 trivial)

theorem n_140 : UpperZero (tf [E, T, T, F, E, F, T, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, F, T, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, T, F, E, F, T, E, E, E, T, F, F, E] [E, T, T, F, F, E, T, E, E, E, T, F, F, E] (by decide +kernel) n_139) [] [([E, T, E, F, T, F, T, E, E, E, T, F, F, E], [E, T, F, E, T, F, T, E, E, E, T, F, F, E]), ([E, T, T, F, E, F, E, T, E, E, T, F, F, E], [E, T, T, F, F, E, E, T, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_129 (And.intro n_106 trivial))

theorem n_141 : UpperZero (tf [E, T, T, F, E, E, T, F, E, T, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, E, T, F, E, T, E, F, F, E] (lfZero_of_reply [E, T, T, F, E, E, T, F, E, T, E, F, F, E] [E, T, T, F, E, F, T, E, E, T, E, F, F, E] (by decide +kernel) n_119) [] [([E, T, E, F, T, E, T, F, E, T, E, F, F, E], [E, T, F, E, T, E, T, F, E, T, E, F, F, E]), ([E, T, T, F, E, E, E, F, T, T, E, F, F, E], [E, T, T, F, E, E, F, E, T, T, E, F, F, E]), ([E, T, T, F, E, E, T, F, E, E, T, F, F, E], [E, T, T, F, E, F, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_130 (And.intro n_136 (And.intro n_140 trivial)))

theorem n_142 : UpperZero (tf [E, T, T, E, F, E, T, F, T, E, E, F, F, E]) :=
  upperZero_of_pairs [E, T, T, E, F, E, T, F, T, E, E, F, F, E] (lfZero_of_reply [E, T, T, E, F, E, T, F, T, E, E, F, F, E] [E, T, T, F, E, E, T, F, T, E, E, F, F, E] (by decide +kernel) n_117) [] [([E, T, E, T, F, E, T, F, T, E, E, F, F, E], [E, T, E, T, F, E, T, F, T, E, F, E, F, E]), ([E, T, T, E, F, E, T, F, E, T, E, F, F, E], [E, T, T, F, E, E, T, F, E, T, E, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_48 (And.intro n_141 trivial))

theorem n_143 : UpperZero (tf [E, T, T, F, E, T, E, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, T, F, E, T, E, E, F, E, T, F, F, E] (lfZero_of_mirror_dec [E, T, T, F, E, T, E, E, F, E, T, F, F, E] (by decide +kernel)) [[E, T, E, F, T, T, E, E, F, E, T, F, F, E], [E, T, T, F, E, E, T, E, F, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3334 (And.intro z_3188 trivial))
    trivial

theorem n_144 : UpperZero (tf [E, T, F, E, T, T, F, E, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, F, E, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, F, E, E, E, T, F, F, E] [E, T, F, E, T, T, F, E, E, F, T, E, F, E] (by decide +kernel) n_88) [[E, E, F, T, T, T, F, E, E, E, T, F, F, E], [E, T, F, E, T, E, F, T, E, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3335 (And.intro z_3172 trivial))
    trivial

theorem n_145 : UpperZero (tf [E, T, F, E, T, T, E, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, F, E, E, T, F, F, E] [E, T, F, E, T, T, F, E, E, E, T, F, F, E] (by decide +kernel) n_144) [[E, E, F, T, T, T, E, F, E, E, T, F, F, E]] [([E, T, F, E, T, E, T, F, E, E, T, F, F, E], [E, T, F, E, T, F, T, E, E, E, T, F, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3336 trivial)
    (And.intro n_129 trivial)

theorem n_146 : UpperZero (tf [E, T, F, E, T, T, E, E, F, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, T, E, E, F, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, T, E, E, F, E, T, F, F, E] [E, T, F, E, T, T, E, F, E, E, T, F, F, E] (by decide +kernel) n_145) [[E, E, F, T, T, T, E, E, F, E, T, F, F, E], [E, T, F, E, T, E, T, E, F, E, T, F, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3156 (And.intro z_3173 trivial))
    trivial

theorem n_147 : UpperZero (tf [E, T, F, E, T, E, E, F, T, F, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, E, F, T, F, T, E, F, E] (lfZero_of_reply [E, T, F, E, T, E, E, F, T, F, T, E, F, E] [E, T, F, E, T, E, F, E, T, F, T, E, F, E] (by decide +kernel) n_126) [[E, E, F, T, T, E, E, F, T, F, T, E, F, E], [E, T, F, E, E, T, E, F, T, F, T, E, F, E], [E, T, F, E, T, E, E, F, T, F, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3381 (And.intro z_3158 (And.intro z_2737 trivial)))
    trivial

theorem n_148 : UpperZero (tf [E, T, F, E, T, E, T, F, E, E, T, F, F, E]) :=
  upperZero_of_pairs [E, T, F, E, T, E, T, F, E, E, T, F, F, E] (lfZero_of_reply [E, T, F, E, T, E, T, F, E, E, T, F, F, E] [E, T, F, E, T, F, T, E, E, E, T, F, F, E] (by decide +kernel) n_129) [[E, E, F, T, T, E, T, F, E, E, T, F, F, E], [E, T, F, E, E, T, T, F, E, E, T, F, F, E]] [([E, T, F, E, T, E, E, F, T, E, T, F, F, E], [E, T, F, E, T, E, E, F, T, F, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3155 (And.intro z_3159 trivial))
    (And.intro n_147 trivial)

theorem n_149 : UpperZero (tf [E, T, F, E, E, T, T, F, F, E, T, F, E, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, T, F, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3388)) [[E, E, F, T, E, T, T, F, F, E, T, F, E, E], [E, T, F, E, E, T, T, F, F, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 (And.intro z_2486 trivial))
    trivial

theorem n_150 : UpperZero (tf [E, T, F, E, E, T, T, F, F, E, T, E, F, E]) :=
  upperZero_of_pairs [E, T, F, E, E, T, T, F, F, E, T, E, F, E] (lfZero_of_reply [E, T, F, E, E, T, T, F, F, E, T, E, F, E] [E, T, F, E, E, T, T, F, F, E, T, F, E, E] (by decide +kernel) n_149) [[E, E, F, T, E, T, T, F, F, E, T, E, F, E], [E, T, F, E, E, T, T, F, F, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3389 (And.intro z_3291 trivial))
    trivial

end Cgt.Cert_4_6
