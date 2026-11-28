module

public import Cgt.Cert.Case_3_11.Part0

@[expose] public section

/-! Machine-generated certificate: `T^3 □^11 F^3` is infinitesimal (part 1 of 2). -/

namespace Cgt.Cert_3_11
open Cell Game

theorem z_1995 : le (tf [E, F, E, E, T, E, E, E, E, F, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, E, F, T, E, E, F, T, E, E] [([E, F, E, E, E, T, E, E, E, F, T, E, E, F, T, E, E], [F, E, E, E, E, T, E, E, E, F, T, E, E, F, T, E, E]), ([E, F, E, E, T, E, E, E, E, F, E, T, E, F, T, E, E], [F, E, E, E, T, E, E, E, E, F, E, T, E, F, T, E, E]), ([E, F, E, E, T, E, E, E, E, F, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, E, E, F, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1495 (And.intro z_1991 (And.intro z_1994 trivial)))

theorem z_1996 : le (tf [E, E, F, E, T, E, E, E, E, F, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, E, F, T, E, T, F, E, E, E] [([E, E, F, E, E, T, E, E, E, F, T, E, T, F, E, E, E], [E, F, E, E, E, T, E, E, E, F, T, E, T, F, E, E, E]), ([E, E, F, E, T, E, E, E, E, F, E, T, T, F, E, E, E], [E, F, E, E, T, E, E, E, E, F, E, T, T, F, E, E, E]), ([E, E, F, E, T, E, E, E, E, F, T, E, E, F, T, E, E], [E, F, E, E, T, E, E, E, E, F, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1496 (And.intro z_1992 (And.intro z_1995 trivial)))

theorem z_1997 : le (tf [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T] [([F, E, E, E, E, T, E, E, T, F, E, E, E, F, E, E, T], [F, E, E, E, E, T, E, F, T, E, E, E, E, F, E, E, T]), ([F, E, E, E, T, E, E, E, E, F, T, E, E, F, E, E, T], [F, E, E, E, T, E, E, E, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1497 (And.intro z_1993 trivial))

theorem z_1998 : le (tf [E, F, E, E, T, E, E, E, T, F, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, F, E, E, E, F, E, T, E] [([E, F, E, E, E, T, E, E, T, F, E, E, E, F, E, T, E], [F, E, E, E, E, T, E, E, T, F, E, E, E, F, E, T, E]), ([E, F, E, E, T, E, E, E, E, F, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, E, E, F, T, E, E, F, E, T, E]), ([E, F, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1498 (And.intro z_1994 (And.intro z_1997 trivial)))

theorem z_1999 : le (tf [E, E, F, E, T, E, E, E, T, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, F, E, E, E, F, T, E, E] [([E, E, F, E, E, T, E, E, T, F, E, E, E, F, T, E, E], [E, F, E, E, E, T, E, E, T, F, E, E, E, F, T, E, E]), ([E, E, F, E, T, E, E, E, E, F, T, E, E, F, T, E, E], [E, F, E, E, T, E, E, E, E, F, T, E, E, F, T, E, E]), ([E, E, F, E, T, E, E, E, T, F, E, E, E, F, E, T, E], [E, F, E, E, T, E, E, E, T, F, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1499 (And.intro z_1995 (And.intro z_1998 trivial)))

theorem z_2000 : le (tf [E, E, E, F, T, E, E, E, T, F, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, T, F, E, E, T, F, E, E, E] [([E, E, E, F, E, T, E, E, T, F, E, E, T, F, E, E, E], [E, E, F, E, E, T, E, E, T, F, E, E, T, F, E, E, E]), ([E, E, E, F, T, E, E, E, E, F, T, E, T, F, E, E, E], [E, E, F, E, T, E, E, E, E, F, T, E, T, F, E, E, E]), ([E, E, E, F, T, E, E, E, T, F, E, E, E, F, T, E, E], [E, E, F, E, T, E, E, E, T, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1500 (And.intro z_1996 (And.intro z_1999 trivial)))

theorem z_2001 : le (tf [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E] [([E, E, E, F, E, T, E, E, T, F, E, T, E, E, F, E, E], [E, E, F, E, E, T, E, E, T, F, E, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, E, E, F, T, T, E, E, F, E, E], [E, E, F, E, T, E, E, E, E, F, T, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, E, T, F, E, E, T, E, F, E, E], [E, E, E, F, T, E, E, E, T, F, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1501 (And.intro z_1988 (And.intro z_2000 trivial)))

theorem z_2002 : le (tf [E, E, F, E, T, E, E, E, F, T, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, T, E, E, T, E, E, F, E] [([E, E, F, E, E, T, E, E, F, T, E, E, T, E, E, F, E], [E, E, F, E, E, T, E, F, E, T, E, E, T, E, E, F, E]), ([E, E, F, E, T, E, E, E, F, E, T, E, T, E, E, F, E], [E, F, E, E, T, E, E, E, F, E, T, E, T, E, E, F, E]), ([E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, F, E], [E, F, E, E, T, E, E, E, F, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1465 (And.intro z_1310 (And.intro z_1311 trivial)))

theorem z_2003 : le (tf [F, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T] [([F, E, E, E, E, T, E, T, F, E, E, E, E, E, E, F, T], [F, E, E, E, E, T, F, T, E, E, E, E, E, E, E, F, T]), ([F, E, E, E, T, E, E, E, F, T, E, E, E, E, E, F, T], [F, E, E, E, T, E, E, F, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1341 (And.intro z_1043 trivial))

theorem z_2004 : le (tf [E, F, E, E, T, E, E, T, F, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, F, E, E, E, E, E, T, F, E] [([E, F, E, E, E, T, E, T, F, E, E, E, E, E, T, F, E], [F, E, E, E, E, T, E, T, F, E, E, E, E, E, T, F, E]), ([E, F, E, E, T, E, E, E, F, T, E, E, E, E, T, F, E], [F, E, E, E, T, E, E, E, F, T, E, E, E, E, T, F, E]), ([E, F, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T], [F, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1342 (And.intro z_1044 (And.intro z_2003 trivial)))

theorem z_2005 : le (tf [E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, F, E] [([E, E, F, E, E, T, E, T, F, E, E, E, E, T, E, F, E], [E, F, E, E, E, T, E, T, F, E, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, F, E], [E, F, E, E, T, E, E, E, F, T, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, T, F, E, E, E, E, E, T, F, E], [E, F, E, E, T, E, E, T, F, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1524 (And.intro z_1311 (And.intro z_2004 trivial)))

theorem z_2006 : le (tf [E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, F, E] [([E, E, E, F, E, T, E, T, F, E, E, E, T, E, E, F, E], [E, E, F, E, E, T, E, T, F, E, E, E, T, E, E, F, E]), ([E, E, E, F, T, E, E, E, F, T, E, E, T, E, E, F, E], [E, E, F, E, T, E, E, E, F, T, E, E, T, E, E, F, E]), ([E, E, E, F, T, E, E, T, F, E, E, E, E, T, E, F, E], [E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1525 (And.intro z_2002 (And.intro z_2005 trivial)))

theorem z_2007 : le (tf [E, E, E, F, T, E, E, T, E, F, E, T, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, F, E, T, E, E, E, F, E] [([E, E, E, F, E, T, E, T, E, F, E, T, E, E, E, F, E], [E, E, F, E, E, T, E, T, E, F, E, T, E, E, E, F, E]), ([E, E, E, F, T, E, E, E, T, F, E, T, E, E, E, F, E], [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, T, E, F, E, E, T, E, E, F, E], [E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1981 (And.intro z_2001 (And.intro z_2006 trivial)))

theorem z_2008 : le (tf [F, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, T] [([F, E, E, E, E, T, T, E, E, F, E, E, E, E, E, F, T], [F, E, E, E, E, T, T, E, F, E, E, E, E, E, E, F, T]), ([F, E, E, E, T, E, E, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1982 (And.intro z_2003 trivial))

theorem z_2009 : le (tf [E, F, E, E, T, E, T, E, E, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, F, E, E, E, E, T, F, E] [([E, F, E, E, E, T, T, E, E, F, E, E, E, E, T, F, E], [F, E, E, E, E, T, T, E, E, F, E, E, E, E, T, F, E]), ([E, F, E, E, T, E, E, T, E, F, E, E, E, E, T, F, E], [E, F, E, E, T, E, E, T, F, E, E, E, E, E, T, F, E]), ([E, F, E, E, T, E, T, E, E, F, E, E, E, E, E, F, T], [F, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1983 (And.intro z_2004 (And.intro z_2008 trivial)))

theorem z_2010 : le (tf [E, E, F, E, T, E, T, E, E, F, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, F, E, E, E, T, E, F, E] [([E, E, F, E, E, T, T, E, E, F, E, E, E, T, E, F, E], [E, F, E, E, E, T, T, E, E, F, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, T, E, F, E, E, E, T, E, F, E], [E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, T, E, E, F, E, E, E, E, T, F, E], [E, F, E, E, T, E, T, E, E, F, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1984 (And.intro z_2005 (And.intro z_2009 trivial)))

theorem z_2011 : le (tf [E, E, E, F, T, E, T, E, E, F, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, T, E, E, F, E, E, T, E, E, F, E] [([E, E, E, F, E, T, T, E, E, F, E, E, T, E, E, F, E], [E, E, F, E, E, T, T, E, E, F, E, E, T, E, E, F, E]), ([E, E, E, F, T, E, E, T, E, F, E, E, T, E, E, F, E], [E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, F, E]), ([E, E, E, F, T, E, T, E, E, F, E, E, E, T, E, F, E], [E, E, F, E, T, E, T, E, E, F, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1985 (And.intro z_2006 (And.intro z_2010 trivial)))

theorem z_2012 : le (tf [E, E, E, F, T, E, T, E, E, E, F, T, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, T, E, E, E, F, T, E, E, E, F, E] [([E, E, E, F, E, T, T, E, E, E, F, T, E, E, E, F, E], [E, E, F, E, E, T, T, E, E, E, F, T, E, E, E, F, E]), ([E, E, E, F, T, E, E, T, E, E, F, T, E, E, E, F, E], [E, E, E, F, T, E, E, T, E, F, E, T, E, E, E, F, E]), ([E, E, E, F, T, E, T, E, E, E, F, E, T, E, E, F, E], [E, E, E, F, T, E, T, E, E, F, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1986 (And.intro z_2007 (And.intro z_2011 trivial)))

theorem z_2013 : le (tf [E, F, E, E, E, E, T, T, E, F, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, E, F, E, E, T, E, F, E, E] [([E, F, E, E, E, E, T, E, T, F, E, E, T, E, F, E, E], [E, F, E, E, E, E, T, E, T, F, E, E, T, F, E, E, E]), ([E, F, E, E, E, E, T, T, E, F, E, E, E, T, F, E, E], [E, F, E, E, E, E, T, T, F, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_958 (And.intro z_1539 trivial))

theorem z_2014 : le (tf [E, F, E, E, E, E, T, T, E, E, F, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, E, E, F, T, E, E, F, E, E] [([E, F, E, E, E, E, T, E, T, E, F, T, E, E, F, E, E], [E, F, E, E, E, E, T, E, T, F, E, T, E, E, F, E, E]), ([E, F, E, E, E, E, T, T, E, E, F, E, T, E, F, E, E], [E, F, E, E, E, E, T, T, E, F, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_959 (And.intro z_2013 trivial))

theorem z_2015 : le (tf [E, E, F, E, E, T, E, T, E, F, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, T, E, F, E, E, T, E, F, E, E] [([E, E, F, E, E, E, T, T, E, F, E, E, T, E, F, E, E], [E, F, E, E, E, E, T, T, E, F, E, E, T, E, F, E, E]), ([E, E, F, E, E, T, E, E, T, F, E, E, T, E, F, E, E], [E, E, F, E, E, T, E, E, T, F, E, E, T, F, E, E, E]), ([E, E, F, E, E, T, E, T, E, F, E, E, E, T, F, E, E], [E, E, F, E, E, T, E, T, F, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2013 (And.intro z_1500 (And.intro z_1546 trivial)))

theorem z_2016 : le (tf [E, E, F, E, E, T, E, T, E, E, F, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, T, E, E, F, T, E, E, F, E, E] [([E, E, F, E, E, E, T, T, E, E, F, T, E, E, F, E, E], [E, F, E, E, E, E, T, T, E, E, F, T, E, E, F, E, E]), ([E, E, F, E, E, T, E, E, T, E, F, T, E, E, F, E, E], [E, E, F, E, E, T, E, E, T, F, E, T, E, E, F, E, E]), ([E, E, F, E, E, T, E, T, E, E, F, E, T, E, F, E, E], [E, E, F, E, E, T, E, T, E, F, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2014 (And.intro z_1501 (And.intro z_2015 trivial)))

theorem z_2017 : le (tf [E, F, E, E, T, E, E, T, F, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, F, E, E, E, E, E, F, E, T] [([E, F, E, E, E, T, E, T, F, E, E, E, E, E, F, E, T], [F, E, E, E, E, T, E, T, F, E, E, E, E, E, F, E, T]), ([E, F, E, E, T, E, E, E, F, T, E, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1544 (And.intro z_1808 trivial))

theorem z_2018 : le (tf [E, E, F, E, T, E, E, T, F, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, F, E, E, E, E, E, F, T, E] [([E, E, F, E, E, T, E, T, F, E, E, E, E, E, F, T, E], [E, F, E, E, E, T, E, T, F, E, E, E, E, E, F, T, E]), ([E, E, F, E, T, E, E, E, F, T, E, E, E, E, F, T, E], [E, F, E, E, T, E, E, E, F, T, E, E, E, E, F, T, E]), ([E, E, F, E, T, E, E, T, F, E, E, E, E, E, F, E, T], [E, F, E, E, T, E, E, T, F, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1545 (And.intro z_1832 (And.intro z_2017 trivial)))

theorem z_2019 : le (tf [E, E, E, F, T, E, E, T, F, E, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, F, E, E, E, E, T, F, E, E] [([E, E, E, F, E, T, E, T, F, E, E, E, E, T, F, E, E], [E, E, F, E, E, T, E, T, F, E, E, E, E, T, F, E, E]), ([E, E, E, F, T, E, E, E, F, T, E, E, E, T, F, E, E], [E, E, F, E, T, E, E, E, F, T, E, E, E, T, F, E, E]), ([E, E, E, F, T, E, E, T, F, E, E, E, E, E, F, T, E], [E, E, F, E, T, E, E, T, F, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1546 (And.intro z_1833 (And.intro z_2018 trivial)))

theorem z_2020 : le (tf [E, E, E, F, T, E, E, T, E, F, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, F, E, E, T, E, F, E, E] [([E, E, E, F, E, T, E, T, E, F, E, E, T, E, F, E, E], [E, E, F, E, E, T, E, T, E, F, E, E, T, E, F, E, E]), ([E, E, E, F, T, E, E, E, T, F, E, E, T, E, F, E, E], [E, E, E, F, T, E, E, E, T, F, E, E, T, F, E, E, E]), ([E, E, E, F, T, E, E, T, E, F, E, E, E, T, F, E, E], [E, E, E, F, T, E, E, T, F, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2015 (And.intro z_2000 (And.intro z_2019 trivial)))

theorem z_2021 : le (tf [E, E, E, F, T, E, E, T, E, E, F, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, E, F, T, E, E, F, E, E] [([E, E, E, F, E, T, E, T, E, E, F, T, E, E, F, E, E], [E, E, F, E, E, T, E, T, E, E, F, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, E, T, E, F, T, E, E, F, E, E], [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, T, E, E, F, E, T, E, F, E, E], [E, E, E, F, T, E, E, T, E, F, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2016 (And.intro z_2001 (And.intro z_2020 trivial)))

theorem z_2022 : le (tf [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E] [([F, E, E, E, E, F, E, E, E, T, E, T, T, F, E, E, E], [F, E, E, E, F, E, E, E, E, T, E, T, T, F, E, E, E]), ([F, E, E, E, E, F, E, E, E, T, T, E, E, F, T, E, E], [F, E, E, E, F, E, E, E, E, T, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_528 (And.intro z_533 trivial))

theorem z_2023 : le (tf [F, E, E, E, E, F, E, E, E, T, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, T, T, E, E, F, E, E] [([F, E, E, E, E, F, E, E, E, T, T, E, T, E, F, E, E], [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2022 trivial)

theorem z_2024 : le (tf [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E] [([F, E, E, E, E, E, F, E, E, T, T, E, T, F, E, E, E], [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E]), ([F, E, E, E, E, E, F, E, T, E, E, T, T, F, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, T, T, F, E, E, E]), ([F, E, E, E, E, E, F, E, T, E, T, E, E, F, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2022 (And.intro z_529 (And.intro z_536 trivial)))

theorem z_2025 : le (tf [F, E, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E] [([F, E, E, E, E, E, F, E, E, T, T, T, E, E, F, E, E], [F, E, E, E, E, F, E, E, E, T, T, T, E, E, F, E, E]), ([F, E, E, E, E, E, F, E, T, E, T, E, T, E, F, E, E], [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2023 (And.intro z_2024 trivial))

theorem z_2026 : le (tf [F, E, E, E, E, F, E, E, E, T, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, T, F, E, T, E, E, E] [([F, E, E, E, E, F, E, E, E, T, E, F, T, T, E, E, E], [F, E, E, E, F, E, E, E, E, T, E, F, T, T, E, E, E]), ([F, E, E, E, E, F, E, E, E, T, T, F, E, E, T, E, E], [F, E, E, E, F, E, E, E, E, T, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_559 (And.intro z_576 trivial))

theorem z_2027 : le (tf [F, E, E, E, E, E, F, E, T, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, T, F, E, T, E, E, E] [([F, E, E, E, E, E, F, E, E, T, T, F, E, T, E, E, E], [F, E, E, E, E, F, E, E, E, T, T, F, E, T, E, E, E]), ([F, E, E, E, E, E, F, E, T, E, E, F, T, T, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, F, T, T, E, E, E]), ([F, E, E, E, E, E, F, E, T, E, T, F, E, E, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 (And.intro z_565 (And.intro z_579 trivial)))

theorem z_2028 : le (tf [F, E, E, E, E, E, F, E, T, T, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, T, E, E, F, T, E, E, E] [([F, E, E, E, E, E, F, E, T, E, T, E, F, T, E, E, E], [F, E, E, E, E, E, F, E, T, E, T, F, E, T, E, E, E]), ([F, E, E, E, E, E, F, E, T, T, E, E, F, E, T, E, E], [F, E, E, E, E, F, E, E, T, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_586 trivial))

theorem z_2029 : le (tf [F, E, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E] [([F, E, E, E, E, E, F, E, T, E, T, E, T, E, F, E, E], [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E]), ([F, E, E, E, E, E, F, E, T, T, E, E, E, T, F, E, E], [F, E, E, E, E, E, F, E, T, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 (And.intro z_2028 trivial))

theorem z_2030 : le (tf [E, F, E, E, E, E, F, E, T, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, E, T, T, E, T, E, E, F, E, E] [([E, F, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E], [F, E, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E]), ([E, F, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E], [F, E, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2025 (And.intro z_2029 trivial))

theorem z_2031 : le (tf [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E] [([E, F, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E], [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E]), ([E, F, E, E, E, E, F, T, E, E, E, T, T, F, E, E, E], [F, E, E, E, E, E, F, T, E, E, E, T, T, F, E, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, E, E, F, T, E, E], [F, E, E, E, E, E, F, T, E, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 (And.intro z_530 (And.intro z_539 trivial)))

theorem z_2032 : le (tf [E, F, E, E, E, E, F, T, E, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, E, T, T, E, E, F, E, E] [([E, F, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E], [F, E, E, E, E, E, F, E, T, E, T, T, E, E, F, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, E, T, E, F, E, E], [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2025 (And.intro z_2031 trivial))

theorem z_2033 : le (tf [E, F, E, E, E, E, F, T, E, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, E, T, F, E, T, E, E, E] [([E, F, E, E, E, E, F, E, T, E, T, F, E, T, E, E, E], [F, E, E, E, E, E, F, E, T, E, T, F, E, T, E, E, E]), ([E, F, E, E, E, E, F, T, E, E, E, F, T, T, E, E, E], [F, E, E, E, E, E, F, T, E, E, E, F, T, T, E, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, F, E, E, T, E, E], [F, E, E, E, E, E, F, T, E, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_573 (And.intro z_582 trivial)))

theorem z_2034 : le (tf [E, F, E, E, E, E, F, T, E, T, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, T, E, E, F, T, E, E, E] [([E, F, E, E, E, E, F, E, T, T, E, E, F, T, E, E, E], [F, E, E, E, E, E, F, E, T, T, E, E, F, T, E, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, E, F, T, E, E, E], [E, F, E, E, E, E, F, T, E, E, T, F, E, T, E, E, E]), ([E, F, E, E, E, E, F, T, E, T, E, E, F, E, T, E, E], [F, E, E, E, E, E, F, T, E, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2028 (And.intro z_2033 (And.intro z_589 trivial)))

theorem z_2035 : le (tf [E, F, E, E, E, E, F, T, E, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, T, E, E, T, E, F, E, E] [([E, F, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E], [F, E, E, E, E, E, F, E, T, T, E, E, T, E, F, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, E, T, E, F, E, E], [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E]), ([E, F, E, E, E, E, F, T, E, T, E, E, E, T, F, E, E], [E, F, E, E, E, E, F, T, E, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2029 (And.intro z_2031 (And.intro z_2034 trivial)))

theorem z_2036 : le (tf [E, E, F, E, E, E, F, T, E, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, E, T, E, T, E, E, F, E, E] [([E, E, F, E, E, E, F, E, T, T, E, T, E, E, F, E, E], [E, F, E, E, E, E, F, E, T, T, E, T, E, E, F, E, E]), ([E, E, F, E, E, E, F, T, E, E, T, T, E, E, F, E, E], [E, F, E, E, E, E, F, T, E, E, T, T, E, E, F, E, E]), ([E, E, F, E, E, E, F, T, E, T, E, E, T, E, F, E, E], [E, F, E, E, E, E, F, T, E, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2030 (And.intro z_2032 (And.intro z_2035 trivial)))

theorem z_2037 : le (tf [E, F, E, E, E, T, F, E, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, F, E, E, E, E, T, T, F, E, E, E] [([E, F, E, E, E, E, F, T, E, E, E, T, T, F, E, E, E], [F, E, E, E, E, E, F, T, E, E, E, T, T, F, E, E, E]), ([E, F, E, E, E, T, F, E, E, E, E, T, E, F, T, E, E], [F, E, E, E, E, T, F, E, E, E, E, T, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_530 (And.intro z_833 trivial))

theorem z_2038 : le (tf [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E] [([E, E, F, E, E, E, F, T, E, E, T, E, T, F, E, E, E], [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E]), ([E, E, F, E, E, T, F, E, E, E, E, T, T, F, E, E, E], [E, F, E, E, E, T, F, E, E, E, E, T, T, F, E, E, E]), ([E, E, F, E, E, T, F, E, E, E, T, E, E, F, T, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2031 (And.intro z_2037 (And.intro z_1602 trivial)))

theorem z_2039 : le (tf [E, E, F, E, E, T, F, E, E, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, F, E, E, E, T, T, E, E, F, E, E] [([E, E, F, E, E, E, F, T, E, E, T, T, E, E, F, E, E], [E, F, E, E, E, E, F, T, E, E, T, T, E, E, F, E, E]), ([E, E, F, E, E, T, F, E, E, E, T, E, T, E, F, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2032 (And.intro z_2038 trivial))

theorem z_2040 : le (tf [E, F, E, E, E, E, F, E, T, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, E, T, T, E, E, T, F, E, E, E] [([E, F, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E], [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E]), ([E, F, E, E, E, E, F, E, T, T, E, E, E, F, T, E, E], [F, E, E, E, E, E, F, E, T, T, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 (And.intro z_702 trivial))

theorem z_2041 : le (tf [E, E, F, E, E, E, F, T, E, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, E, T, E, E, T, F, E, E, E] [([E, E, F, E, E, E, F, E, T, T, E, E, T, F, E, E, E], [E, F, E, E, E, E, F, E, T, T, E, E, T, F, E, E, E]), ([E, E, F, E, E, E, F, T, E, E, T, E, T, F, E, E, E], [E, F, E, E, E, E, F, T, E, E, T, E, T, F, E, E, E]), ([E, E, F, E, E, E, F, T, E, T, E, E, E, F, T, E, E], [E, E, F, E, E, E, F, T, E, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2040 (And.intro z_2031 (And.intro z_1611 trivial)))

theorem z_2042 : le (tf [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E] [([E, E, E, F, E, E, F, T, E, T, E, E, T, F, E, E, E], [E, E, F, E, E, E, F, T, E, T, E, E, T, F, E, E, E]), ([E, E, E, F, E, T, F, E, E, E, T, E, T, F, E, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E]), ([E, E, E, F, E, T, F, E, E, T, E, E, E, F, T, E, E], [E, E, E, F, E, T, F, E, E, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2041 (And.intro z_2038 (And.intro z_1614 trivial)))

theorem z_2043 : le (tf [E, E, E, F, E, T, F, E, E, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, E, T, E, T, E, E, F, E, E] [([E, E, E, F, E, E, F, T, E, T, E, T, E, E, F, E, E], [E, E, F, E, E, E, F, T, E, T, E, T, E, E, F, E, E]), ([E, E, E, F, E, T, F, E, E, E, T, T, E, E, F, E, E], [E, E, F, E, E, T, F, E, E, E, T, T, E, E, F, E, E]), ([E, E, E, F, E, T, F, E, E, T, E, E, T, E, F, E, E], [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2036 (And.intro z_2039 (And.intro z_2042 trivial)))

theorem z_2044 : le (tf [E, F, E, E, T, E, E, F, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, E, E, E, T, T, F, E, E, E] [([E, F, E, E, E, T, E, F, E, E, E, T, T, F, E, E, E], [E, F, E, E, E, T, F, E, E, E, E, T, T, F, E, E, E]), ([E, F, E, E, T, E, E, F, E, E, E, T, E, F, T, E, E], [E, F, E, E, T, E, E, F, E, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2037 (And.intro z_1834 trivial))

theorem z_2045 : le (tf [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E] [([F, E, E, E, E, T, E, F, E, E, T, E, E, F, E, T, E], [F, E, E, E, E, T, F, E, E, E, T, E, E, F, E, T, E]), ([F, E, E, E, T, E, E, F, E, E, E, T, E, F, E, T, E], [F, E, E, E, T, E, E, F, E, E, E, T, F, E, E, T, E]), ([F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, E, T], [F, E, E, E, T, E, F, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_868 (And.intro z_1011 (And.intro z_1351 trivial)))

theorem z_2046 : le (tf [E, F, E, E, T, E, E, F, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, E, E, T, E, E, F, T, E, E] [([E, F, E, E, E, T, E, F, E, E, T, E, E, F, T, E, E], [E, F, E, E, E, T, E, F, E, E, T, E, F, E, T, E, E]), ([E, F, E, E, T, E, E, F, E, E, E, T, E, F, T, E, E], [E, F, E, E, T, E, E, F, E, E, E, T, F, E, T, E, E]), ([E, F, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1592 (And.intro z_1834 (And.intro z_2045 trivial)))

theorem z_2047 : le (tf [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E] [([E, E, F, E, E, T, E, F, E, E, T, E, T, F, E, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E]), ([E, E, F, E, T, E, E, F, E, E, E, T, T, F, E, E, E], [E, F, E, E, T, E, E, F, E, E, E, T, T, F, E, E, E]), ([E, E, F, E, T, E, E, F, E, E, T, E, E, F, T, E, E], [E, F, E, E, T, E, E, F, E, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2038 (And.intro z_2044 (And.intro z_2046 trivial)))

theorem z_2048 : le (tf [E, E, F, E, T, E, E, F, E, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, T, T, E, E, F, E, E] [([E, E, F, E, E, T, E, F, E, E, T, T, E, E, F, E, E], [E, E, F, E, E, T, F, E, E, E, T, T, E, E, F, E, E]), ([E, E, F, E, T, E, E, F, E, E, T, E, T, E, F, E, E], [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2039 (And.intro z_2047 trivial))

theorem z_2049 : le (tf [E, F, E, E, E, F, E, E, T, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, T, E, T, E, T, F, E, E, E] [([E, F, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E], [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E]), ([E, F, E, E, E, F, E, E, T, E, E, T, T, F, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, T, T, F, E, E, E]), ([E, F, E, E, E, F, E, E, T, E, T, E, E, F, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2022 (And.intro z_529 (And.intro z_536 trivial)))

theorem z_2050 : le (tf [F, E, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E] [([F, E, E, E, E, F, E, E, T, E, E, T, E, F, T, E, E], [F, E, E, E, E, F, E, E, T, E, E, T, F, E, T, E, E]), ([F, E, E, E, E, F, E, T, E, E, E, E, T, F, T, E, E], [F, E, E, E, F, E, E, T, E, E, E, E, T, F, T, E, E]), ([F, E, E, E, E, F, E, T, E, E, E, T, E, F, E, T, E], [F, E, E, E, E, F, E, T, E, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_136 (And.intro z_411 (And.intro z_144 trivial)))

theorem z_2051 : le (tf [E, F, E, E, E, F, E, T, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, E, E, E, T, T, F, E, E, E] [([E, F, E, E, E, F, E, E, T, E, E, T, T, F, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, T, T, F, E, E, E]), ([E, F, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E], [F, E, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_529 (And.intro z_2050 trivial))

theorem z_2052 : le (tf [E, F, E, E, E, F, E, T, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, E, E, T, E, E, F, T, E, E] [([E, F, E, E, E, F, E, E, T, E, T, E, E, F, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, E, E, F, T, E, E]), ([E, F, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E], [F, E, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E]), ([E, F, E, E, E, F, E, T, E, E, T, E, E, F, E, T, E], [F, E, E, E, E, F, E, T, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_536 (And.intro z_2050 (And.intro z_538 trivial)))

theorem z_2053 : le (tf [E, E, F, E, E, F, E, T, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, E, E, T, E, T, F, E, E, E] [([E, E, F, E, E, F, E, E, T, E, T, E, T, F, E, E, E], [E, F, E, E, E, F, E, E, T, E, T, E, T, F, E, E, E]), ([E, E, F, E, E, F, E, T, E, E, E, T, T, F, E, E, E], [E, F, E, E, E, F, E, T, E, E, E, T, T, F, E, E, E]), ([E, E, F, E, E, F, E, T, E, E, T, E, E, F, T, E, E], [E, F, E, E, E, F, E, T, E, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2049 (And.intro z_2051 (And.intro z_2052 trivial)))

theorem z_2054 : le (tf [E, F, E, E, E, F, T, E, E, E, E, T, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, E, E, E, T, E, F, T, E, E] [([E, F, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E], [F, E, E, E, E, F, E, T, E, E, E, T, E, F, T, E, E]), ([E, F, E, E, E, F, T, E, E, E, E, E, T, F, T, E, E], [F, E, E, E, E, F, T, E, E, E, E, E, T, F, T, E, E]), ([E, F, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E], [F, E, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2050 (And.intro z_421 (And.intro z_948 trivial)))

theorem z_2055 : le (tf [E, E, F, E, E, F, T, E, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, E, E, E, T, T, F, E, E, E] [([E, E, F, E, E, F, E, T, E, E, E, T, T, F, E, E, E], [E, F, E, E, E, F, E, T, E, E, E, T, T, F, E, E, E]), ([E, E, F, E, E, F, T, E, E, E, E, T, E, F, T, E, E], [E, F, E, E, E, F, T, E, E, E, E, T, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2051 (And.intro z_2054 trivial))

theorem z_2056 : le (tf [E, F, E, E, E, F, T, E, E, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, E, E, T, E, E, F, E, T, E] [([E, F, E, E, E, F, E, T, E, E, T, E, E, F, E, T, E], [F, E, E, E, E, F, E, T, E, E, T, E, E, F, E, T, E]), ([E, F, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E], [F, E, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E]), ([E, F, E, E, E, F, T, E, E, E, T, E, E, F, E, E, T], [F, E, E, E, E, F, T, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_538 (And.intro z_948 (And.intro z_857 trivial)))

theorem z_2057 : le (tf [E, E, F, E, E, F, T, E, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, E, E, T, E, E, F, T, E, E] [([E, E, F, E, E, F, E, T, E, E, T, E, E, F, T, E, E], [E, F, E, E, E, F, E, T, E, E, T, E, E, F, T, E, E]), ([E, E, F, E, E, F, T, E, E, E, E, T, E, F, T, E, E], [E, F, E, E, E, F, T, E, E, E, E, T, E, F, T, E, E]), ([E, E, F, E, E, F, T, E, E, E, T, E, E, F, E, T, E], [E, F, E, E, E, F, T, E, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2052 (And.intro z_2054 (And.intro z_2056 trivial)))

theorem z_2058 : le (tf [E, E, E, F, E, F, T, E, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, E, E, T, E, T, F, E, E, E] [([E, E, E, F, E, F, E, T, E, E, T, E, T, F, E, E, E], [E, E, F, E, E, F, E, T, E, E, T, E, T, F, E, E, E]), ([E, E, E, F, E, F, T, E, E, E, E, T, T, F, E, E, E], [E, E, F, E, E, F, T, E, E, E, E, T, T, F, E, E, E]), ([E, E, E, F, E, F, T, E, E, E, T, E, E, F, T, E, E], [E, E, F, E, E, F, T, E, E, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2053 (And.intro z_2055 (And.intro z_2057 trivial)))

theorem z_2059 : le (tf [E, F, E, E, T, F, E, E, E, E, E, T, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, E, E, E, E, T, E, F, E, T, E] [([E, F, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E], [F, E, E, E, E, F, T, E, E, E, E, T, E, F, E, T, E]), ([E, F, E, E, T, F, E, E, E, E, E, E, T, F, E, T, E], [F, E, E, E, T, F, E, E, E, E, E, E, T, F, E, T, E]), ([E, F, E, E, T, F, E, E, E, E, E, T, E, F, E, E, T], [F, E, E, E, T, F, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_948 (And.intro z_1039 (And.intro z_1049 trivial)))

theorem z_2060 : le (tf [E, E, F, E, T, F, E, E, E, E, E, T, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, E, E, E, T, E, F, T, E, E] [([E, E, F, E, E, F, T, E, E, E, E, T, E, F, T, E, E], [E, F, E, E, E, F, T, E, E, E, E, T, E, F, T, E, E]), ([E, E, F, E, T, F, E, E, E, E, E, E, T, F, T, E, E], [E, F, E, E, T, F, E, E, E, E, E, E, T, F, T, E, E]), ([E, E, F, E, T, F, E, E, E, E, E, T, E, F, E, T, E], [E, F, E, E, T, F, E, E, E, E, E, T, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2054 (And.intro z_1923 (And.intro z_2059 trivial)))

theorem z_2061 : le (tf [E, E, E, F, T, F, E, E, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, E, E, T, T, F, E, E, E] [([E, E, E, F, E, F, T, E, E, E, E, T, T, F, E, E, E], [E, E, F, E, E, F, T, E, E, E, E, T, T, F, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, E, T, E, F, T, E, E], [E, E, F, E, T, F, E, E, E, E, E, T, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2055 (And.intro z_2060 trivial))

theorem z_2062 : le (tf [E, F, E, E, E, F, E, E, T, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, T, E, T, F, E, T, E, E, E] [([E, F, E, E, E, F, E, E, E, T, T, F, E, T, E, E, E], [F, E, E, E, E, F, E, E, E, T, T, F, E, T, E, E, E]), ([E, F, E, E, E, F, E, E, T, E, E, F, T, T, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, F, T, T, E, E, E]), ([E, F, E, E, E, F, E, E, T, E, T, F, E, E, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 (And.intro z_565 (And.intro z_579 trivial)))

theorem z_2063 : le (tf [E, F, E, E, E, F, E, T, E, E, E, F, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, E, E, E, F, T, T, E, E, E] [([E, F, E, E, E, F, E, E, T, E, E, F, T, T, E, E, E], [F, E, E, E, E, F, E, E, T, E, E, F, T, T, E, E, E]), ([E, F, E, E, E, F, E, T, E, E, E, F, T, E, T, E, E], [F, E, E, E, E, F, E, T, E, E, E, F, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_565 (And.intro z_572 trivial))

theorem z_2064 : le (tf [E, E, F, E, E, F, E, T, E, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, E, E, T, F, E, T, E, E, E] [([E, E, F, E, E, F, E, E, T, E, T, F, E, T, E, E, E], [E, F, E, E, E, F, E, E, T, E, T, F, E, T, E, E, E]), ([E, E, F, E, E, F, E, T, E, E, E, F, T, T, E, E, E], [E, F, E, E, E, F, E, T, E, E, E, F, T, T, E, E, E]), ([E, E, F, E, E, F, E, T, E, E, T, F, E, E, T, E, E], [E, F, E, E, E, F, E, T, E, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2062 (And.intro z_2063 (And.intro z_1253 trivial)))

theorem z_2065 : le (tf [E, E, F, E, E, F, T, E, E, E, E, F, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, E, E, E, F, T, T, E, E, E] [([E, E, F, E, E, F, E, T, E, E, E, F, T, T, E, E, E], [E, F, E, E, E, F, E, T, E, E, E, F, T, T, E, E, E]), ([E, E, F, E, E, F, T, E, E, E, E, F, T, E, T, E, E], [E, F, E, E, E, F, T, E, E, E, E, F, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2063 (And.intro z_1256 trivial))

theorem z_2066 : le (tf [E, E, E, F, E, F, T, E, E, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, E, E, T, F, E, T, E, E, E] [([E, E, E, F, E, F, E, T, E, E, T, F, E, T, E, E, E], [E, E, F, E, E, F, E, T, E, E, T, F, E, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, E, E, F, T, T, E, E, E], [E, E, F, E, E, F, T, E, E, E, E, F, T, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, E, T, F, E, E, T, E, E], [E, E, F, E, E, F, T, E, E, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2064 (And.intro z_2065 (And.intro z_1258 trivial)))

theorem z_2067 : le (tf [F, E, E, E, F, E, E, E, F, E, E, T, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, F, E, E, T, T, T, E, E, E] [([F, E, E, E, F, E, E, E, F, E, E, T, T, E, T, E, E], [F, E, E, F, E, E, E, E, F, E, E, T, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1197 trivial)

theorem z_2068 : le (tf [F, E, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E] [([F, E, E, E, E, F, E, E, F, E, E, T, T, T, E, E, E], [F, E, E, E, F, E, E, E, F, E, E, T, T, T, E, E, E]), ([F, E, E, E, E, F, E, E, F, E, T, E, T, E, T, E, E], [F, E, E, E, F, E, E, E, F, E, T, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2067 (And.intro z_1198 trivial))

theorem z_2069 : le (tf [E, F, E, E, E, F, E, E, F, E, T, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, F, E, T, T, E, T, E, E, E] [([E, F, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E], [F, E, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E]), ([E, F, E, E, E, F, E, E, F, E, T, T, E, E, T, E, E], [F, E, E, E, E, F, E, E, F, E, T, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2068 (And.intro z_1200 trivial))

theorem z_2070 : le (tf [E, F, E, E, E, F, E, E, F, T, E, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, F, T, E, E, T, T, E, E, E] [([E, F, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E], [F, E, E, E, E, F, E, E, F, E, T, E, T, T, E, E, E]), ([E, F, E, E, E, F, E, E, F, T, E, E, T, E, T, E, E], [F, E, E, E, E, F, E, E, F, T, E, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2068 (And.intro z_1201 trivial))

theorem z_2071 : le (tf [E, E, F, E, E, F, E, E, F, T, E, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, E, F, T, E, T, E, T, E, E, E] [([E, E, F, E, E, F, E, E, F, E, T, T, E, T, E, E, E], [E, F, E, E, E, F, E, E, F, E, T, T, E, T, E, E, E]), ([E, E, F, E, E, F, E, E, F, T, E, E, T, T, E, E, E], [E, F, E, E, E, F, E, E, F, T, E, E, T, T, E, E, E]), ([E, E, F, E, E, F, E, E, F, T, E, T, E, E, T, E, E], [E, F, E, E, E, F, E, E, F, T, E, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2069 (And.intro z_2070 (And.intro z_1203 trivial)))

theorem z_2072 : le (tf [E, E, F, E, E, F, E, T, F, E, E, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, F, E, E, E, T, T, E, E, E] [([E, E, F, E, E, F, E, E, F, T, E, E, T, T, E, E, E], [E, F, E, E, E, F, E, E, F, T, E, E, T, T, E, E, E]), ([E, E, F, E, E, F, E, T, F, E, E, E, T, E, T, E, E], [E, F, E, E, E, F, E, T, F, E, E, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2070 (And.intro z_1204 trivial))

theorem z_2073 : le (tf [E, E, E, F, E, F, E, T, F, E, E, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, E, T, F, E, E, T, E, T, E, E, E] [([E, E, E, F, E, F, E, E, F, T, E, T, E, T, E, E, E], [E, E, F, E, E, F, E, E, F, T, E, T, E, T, E, E, E]), ([E, E, E, F, E, F, E, T, F, E, E, E, T, T, E, E, E], [E, E, F, E, E, F, E, T, F, E, E, E, T, T, E, E, E]), ([E, E, E, F, E, F, E, T, F, E, E, T, E, E, T, E, E], [E, E, F, E, E, F, E, T, F, E, E, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2071 (And.intro z_2072 (And.intro z_1206 trivial)))

theorem z_2074 : le (tf [E, E, F, E, E, F, T, E, E, F, E, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, E, F, E, E, T, T, E, E, E] [([E, E, F, E, E, F, E, T, E, F, E, E, T, T, E, E, E], [E, E, F, E, E, F, E, T, F, E, E, E, T, T, E, E, E]), ([E, E, F, E, E, F, T, E, E, F, E, E, T, E, T, E, E], [E, F, E, E, E, F, T, E, E, F, E, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2072 (And.intro z_1207 trivial))

theorem z_2075 : le (tf [E, E, E, F, E, F, T, E, E, F, E, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, E, F, E, T, E, T, E, E, E] [([E, E, E, F, E, F, E, T, E, F, E, T, E, T, E, E, E], [E, E, E, F, E, F, E, T, F, E, E, T, E, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, F, E, E, T, T, E, E, E], [E, E, F, E, E, F, T, E, E, F, E, E, T, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, F, E, T, E, E, T, E, E], [E, E, F, E, E, F, T, E, E, F, E, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2073 (And.intro z_2074 (And.intro z_1209 trivial)))

theorem z_2076 : le (tf [E, E, F, E, T, F, E, E, E, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, E, E, F, E, T, T, E, E, E] [([E, E, F, E, E, F, T, E, E, E, F, E, T, T, E, E, E], [E, E, F, E, E, F, T, E, E, F, E, E, T, T, E, E, E]), ([E, E, F, E, T, F, E, E, E, E, F, E, T, E, T, E, E], [E, F, E, E, T, F, E, E, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2074 (And.intro z_1227 trivial))

theorem z_2077 : le (tf [E, E, E, F, T, F, E, E, E, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, E, F, T, E, T, E, E, E] [([E, E, E, F, E, F, T, E, E, E, F, T, E, T, E, E, E], [E, E, E, F, E, F, T, E, E, F, E, T, E, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, F, E, T, T, E, E, E], [E, E, F, E, T, F, E, E, E, E, F, E, T, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, F, T, E, E, T, E, E], [E, E, F, E, T, F, E, E, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2075 (And.intro z_2076 (And.intro z_1230 trivial)))

theorem z_2078 : le (tf [E, E, E, F, T, F, E, E, E, E, T, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, E, T, E, F, T, E, E, E] [([E, E, E, F, E, F, T, E, E, E, T, E, F, T, E, E, E], [E, E, E, F, E, F, T, E, E, E, T, F, E, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, E, T, F, T, E, E, E], [E, E, E, F, T, F, E, E, E, E, F, T, E, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, T, E, F, E, T, E, E], [E, E, F, E, T, F, E, E, E, E, T, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2066 (And.intro z_2077 (And.intro z_1263 trivial)))

theorem z_2079 : le (tf [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E] [([E, E, E, F, E, F, T, E, E, E, T, E, T, E, F, E, E], [E, E, E, F, E, F, T, E, E, E, T, E, T, F, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, E, T, T, E, F, E, E], [E, E, E, F, T, F, E, E, E, E, E, T, T, F, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, T, E, E, T, F, E, E], [E, E, E, F, T, F, E, E, E, E, T, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2058 (And.intro z_2061 (And.intro z_2078 trivial)))

theorem z_2080 : le (tf [E, F, E, E, E, F, E, E, T, T, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, T, T, E, E, F, T, E, E, E] [([E, F, E, E, E, F, E, E, T, E, T, E, F, T, E, E, E], [E, F, E, E, E, F, E, E, T, E, T, F, E, T, E, E, E]), ([E, F, E, E, E, F, E, E, T, T, E, E, F, E, T, E, E], [F, E, E, E, E, F, E, E, T, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2062 (And.intro z_586 trivial))

theorem z_2081 : le (tf [E, E, F, E, E, F, E, T, E, T, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, E, T, E, E, F, T, E, E, E] [([E, E, F, E, E, F, E, E, T, T, E, E, F, T, E, E, E], [E, F, E, E, E, F, E, E, T, T, E, E, F, T, E, E, E]), ([E, E, F, E, E, F, E, T, E, E, T, E, F, T, E, E, E], [E, E, F, E, E, F, E, T, E, E, T, F, E, T, E, E, E]), ([E, E, F, E, E, F, E, T, E, T, E, E, F, E, T, E, E], [E, F, E, E, E, F, E, T, E, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2080 (And.intro z_2064 (And.intro z_1254 trivial)))

theorem z_2082 : le (tf [E, E, E, F, E, F, T, E, E, T, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, E, T, E, E, F, T, E, E, E] [([E, E, E, F, E, F, E, T, E, T, E, E, F, T, E, E, E], [E, E, F, E, E, F, E, T, E, T, E, E, F, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, E, T, E, F, T, E, E, E], [E, E, E, F, E, F, T, E, E, E, T, F, E, T, E, E, E]), ([E, E, E, F, E, F, T, E, E, T, E, E, F, E, T, E, E], [E, E, F, E, E, F, T, E, E, T, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2066 (And.intro z_1260 trivial)))

theorem z_2083 : le (tf [E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, T, E] [([E, F, E, E, E, F, E, T, E, T, E, E, E, E, F, T, E], [F, E, E, E, E, F, E, T, E, T, E, E, E, E, F, T, E]), ([E, F, E, E, E, F, T, E, E, E, T, E, E, E, F, T, E], [F, E, E, E, E, F, T, E, E, E, T, E, E, E, F, T, E]), ([E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_865 (And.intro z_694 (And.intro z_853 trivial)))

theorem z_2084 : le (tf [E, F, E, E, T, F, E, E, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, E, E, T, E, E, E, E, F, E, T] [([E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T]), ([E, F, E, E, T, F, E, E, E, E, T, E, E, E, F, E, T], [F, E, E, E, T, F, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_853 (And.intro z_1243 trivial))

theorem z_2085 : le (tf [E, E, F, E, T, F, E, E, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, E, T, E, E, E, E, F, T, E] [([E, E, F, E, E, F, T, E, E, T, E, E, E, E, F, T, E], [E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, T, E]), ([E, E, F, E, T, F, E, E, E, E, T, E, E, E, F, T, E], [E, F, E, E, T, F, E, E, E, E, T, E, E, E, F, T, E]), ([E, E, F, E, T, F, E, E, E, T, E, E, E, E, F, E, T], [E, F, E, E, T, F, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2083 (And.intro z_1244 (And.intro z_2084 trivial)))

theorem z_2086 : le (tf [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E] [([E, E, E, F, E, F, T, E, E, T, E, E, E, T, F, E, E], [E, E, E, F, E, F, T, E, E, T, E, E, F, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, E, T, E, E, T, F, E, E], [E, E, E, F, T, F, E, E, E, E, T, E, F, T, E, E, E]), ([E, E, E, F, T, F, E, E, E, T, E, E, E, E, F, T, E], [E, E, F, E, T, F, E, E, E, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2082 (And.intro z_2078 (And.intro z_2085 trivial)))

theorem z_2087 : le (tf [E, E, E, F, T, E, F, E, E, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, F, E, E, T, E, E, T, E, F, E, E] [([E, E, E, F, E, T, F, E, E, T, E, E, T, E, F, E, E], [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E]), ([E, E, E, F, T, E, F, E, E, E, T, E, T, E, F, E, E], [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E]), ([E, E, E, F, T, E, F, E, E, T, E, E, E, T, F, E, E], [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2042 (And.intro z_2079 (And.intro z_2086 trivial)))

theorem z_2088 : le (tf [E, E, E, F, T, E, E, F, E, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, F, E, T, E, T, E, E, F, E, E] [([E, E, E, F, E, T, E, F, E, T, E, T, E, E, F, E, E], [E, E, E, F, E, T, F, E, E, T, E, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, F, E, E, T, T, E, E, F, E, E], [E, E, F, E, T, E, E, F, E, E, T, T, E, E, F, E, E]), ([E, E, E, F, T, E, E, F, E, T, E, E, T, E, F, E, E], [E, E, E, F, T, E, F, E, E, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2043 (And.intro z_2048 (And.intro z_2087 trivial)))

theorem z_2089 : le (tf [E, F, E, E, F, E, E, T, F, E, E, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, T, F, E, E, E, E, T, T, E, E] [([E, F, E, E, F, E, E, E, F, T, E, E, E, T, T, E, E], [F, E, E, E, F, E, E, E, F, T, E, E, E, T, T, E, E]), ([E, F, E, E, F, E, E, T, F, E, E, E, E, T, E, T, E], [F, E, E, E, F, E, E, T, F, E, E, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_652 (And.intro z_657 trivial))

theorem z_2090 : le (tf [E, F, E, E, F, E, T, E, E, F, E, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, T, E, E, F, E, E, E, T, T, E, E] [([E, F, E, E, F, E, E, T, E, F, E, E, E, T, T, E, E], [E, F, E, E, F, E, E, T, F, E, E, E, E, T, T, E, E]), ([E, F, E, E, F, E, T, E, E, F, E, E, E, T, E, T, E], [F, E, E, E, F, E, T, E, E, F, E, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2089 (And.intro z_663 trivial))

theorem z_2091 : le (tf [E, F, E, E, F, T, E, E, E, E, F, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, E, E, E, E, F, E, E, T, T, E, E] [([E, F, E, E, F, E, T, E, E, E, F, E, E, T, T, E, E], [E, F, E, E, F, E, T, E, E, F, E, E, E, T, T, E, E]), ([E, F, E, E, F, T, E, E, E, E, F, E, E, T, E, T, E], [F, E, E, E, F, T, E, E, E, E, F, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2090 (And.intro z_828 trivial))

theorem z_2092 : le (tf [E, F, E, T, F, E, E, E, E, E, E, F, E, T, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, E, E, F, E, T, T, E, E] [([E, F, E, E, F, T, E, E, E, E, E, F, E, T, T, E, E], [E, F, E, E, F, T, E, E, E, E, F, E, E, T, T, E, E]), ([E, F, E, T, F, E, E, E, E, E, E, F, E, T, E, T, E], [F, E, E, T, F, E, E, E, E, E, E, F, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2091 (And.intro z_1938 trivial))

theorem z_2093 : le (tf [F, E, T, F, E, E, E, E, E, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, E, F, E, E, E, E, T, T] [([F, E, E, F, T, E, E, E, E, E, F, E, E, E, E, T, T], [F, E, F, E, T, E, E, E, E, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1712 trivial)

theorem z_2094 : le (tf [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T] [([F, E, E, F, T, E, E, E, E, E, E, F, E, E, T, E, T], [F, E, F, E, T, E, E, E, E, E, E, F, E, E, T, E, T]), ([F, E, T, F, E, E, E, E, E, E, E, F, E, E, E, T, T], [F, E, T, F, E, E, E, E, E, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1036 (And.intro z_2093 trivial))

theorem z_2095 : le (tf [F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T, E] [([F, E, E, F, T, E, E, E, E, E, E, E, F, E, T, T, E], [F, E, E, F, T, E, E, E, E, E, E, F, E, E, T, T, E]), ([F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1232 (And.intro z_2094 trivial))

theorem z_2096 : le (tf [F, E, T, F, E, E, E, E, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, E, E, E, F, T, E, E, T] [([F, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, T], [F, E, E, F, T, E, E, E, E, E, E, F, E, T, E, E, T]), ([F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1037 (And.intro z_2094 trivial))

theorem z_2097 : le (tf [F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E] [([F, E, E, T, F, E, E, E, E, E, E, E, F, T, E, T, E], [F, E, E, T, F, E, E, E, E, E, E, F, E, T, E, T, E]), ([F, E, T, E, F, E, E, E, E, E, E, E, F, E, T, T, E], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T, E]), ([F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, E, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1938 (And.intro z_2095 (And.intro z_2096 trivial)))

theorem z_2098 : le (tf [E, F, T, E, F, E, E, E, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, E, E, E, E, E, F, T, T, E, E] [([E, F, E, T, F, E, E, E, E, E, E, E, F, T, T, E, E], [E, F, E, T, F, E, E, E, E, E, E, F, E, T, T, E, E]), ([E, F, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E], [F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2092 (And.intro z_2097 trivial))

theorem z_2099 : le (tf [E, F, E, T, F, F, E, E, E, E, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, F, E, E, E, E, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2100 : le (tf [E, F, T, E, F, E, F, E, E, E, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, F, E, E, E, E, E, E, E, E, T, T] [([E, F, E, T, F, E, F, E, E, E, E, E, E, E, E, T, T], [E, F, E, T, F, F, E, E, E, E, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2099 trivial)

theorem z_2101 : le (tf [E, E, T, F, F, E, F, E, E, E, E, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, F, E, E, E, E, E, E, E, T, E, T] [([E, E, T, F, F, E, F, E, E, E, E, E, E, E, E, T, T], [E, F, T, E, F, E, F, E, E, E, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2100 trivial)

theorem z_2102 : le (tf [E, E, T, F, F, E, E, F, E, E, E, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, F, E, E, E, E, E, E, T, T, E] [([E, E, T, F, F, E, E, F, E, E, E, E, E, E, T, E, T], [E, E, T, F, F, E, F, E, E, E, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2101 trivial)

theorem z_2103 : le (tf [E, E, T, F, F, E, E, F, E, E, E, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, F, E, E, E, E, E, T, E, E, T] [([E, E, T, F, F, E, E, F, E, E, E, E, E, E, T, E, T], [E, E, T, F, F, E, F, E, E, E, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2101 trivial)

theorem z_2104 : le (tf [E, E, T, F, F, E, E, E, F, E, E, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, F, E, E, E, E, T, E, T, E] [([E, E, T, F, F, E, E, E, F, E, E, E, E, E, T, T, E], [E, E, T, F, F, E, E, F, E, E, E, E, E, E, T, T, E]), ([E, E, T, F, F, E, E, E, F, E, E, E, E, T, E, E, T], [E, E, T, F, F, E, E, F, E, E, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2102 (And.intro z_2103 trivial))

theorem z_2105 : le (tf [E, E, T, F, F, E, E, E, F, E, E, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, F, E, E, E, T, E, E, E, T] [([E, E, T, F, F, E, E, E, F, E, E, E, E, T, E, E, T], [E, E, T, F, F, E, E, F, E, E, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2103 trivial)

theorem z_2106 : le (tf [E, E, T, F, F, E, E, E, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, F, E, E, T, E, E, T, E] [([E, E, T, F, F, E, E, E, E, F, E, E, E, T, E, T, E], [E, E, T, F, F, E, E, E, F, E, E, E, E, T, E, T, E]), ([E, E, T, F, F, E, E, E, E, F, E, E, T, E, E, E, T], [E, E, T, F, F, E, E, E, F, E, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2104 (And.intro z_2105 trivial))

theorem z_2107 : le (tf [E, E, T, F, F, E, E, E, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, F, E, T, E, E, E, E, T] [([E, E, T, F, F, E, E, E, E, F, E, E, T, E, E, E, T], [E, E, T, F, F, E, E, E, F, E, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2105 trivial)

theorem z_2108 : le (tf [E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, T, E] [([E, E, T, F, F, E, E, E, E, E, F, E, T, E, E, T, E], [E, E, T, F, F, E, E, E, E, F, E, E, T, E, E, T, E]), ([E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, E, T], [E, E, T, F, F, E, E, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2106 (And.intro z_2107 trivial))

theorem z_2109 : le (tf [E, E, T, F, F, E, E, E, E, E, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, E, E, T, F, E, T, E, E] [([E, E, T, F, F, E, E, E, E, E, E, E, F, T, T, E, E], [E, F, T, E, F, E, E, E, E, E, E, E, F, T, T, E, E]), ([E, E, T, F, F, E, E, E, E, E, E, T, F, E, E, T, E], [E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2098 (And.intro z_2108 trivial))

theorem z_2110 : le (tf [E, E, T, F, E, F, E, E, E, E, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, E, E, T, F, T, E, E, E] [([E, E, E, F, T, F, E, E, E, E, E, T, F, T, E, E, E], [E, E, E, F, T, F, E, E, E, E, F, T, E, T, E, E, E]), ([E, E, T, F, E, F, E, E, E, E, E, T, F, E, T, E, E], [E, E, T, F, F, E, E, E, E, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2077 (And.intro z_2109 trivial))

theorem z_2111 : le (tf [E, E, T, F, E, F, E, E, E, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, E, E, T, T, E, F, E, E] [([E, E, E, F, T, F, E, E, E, E, E, T, T, E, F, E, E], [E, E, E, F, T, F, E, E, E, E, E, T, T, F, E, E, E]), ([E, E, T, F, E, F, E, E, E, E, E, T, E, T, F, E, E], [E, E, T, F, E, F, E, E, E, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2061 (And.intro z_2110 trivial))

theorem z_2112 : le (tf [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T] [([F, E, E, T, E, F, E, E, E, E, E, T, E, F, E, E, T], [F, E, E, T, E, F, E, E, E, E, E, T, F, E, E, E, T]), ([F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1238 (And.intro z_1942 trivial))

theorem z_2113 : le (tf [E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, T, E] [([E, F, E, T, E, F, E, E, E, E, E, T, E, F, E, T, E], [E, F, E, T, E, F, E, E, E, E, E, T, F, E, E, T, E]), ([E, F, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E], [E, F, T, E, F, E, E, E, E, E, E, E, T, F, E, T, E]), ([E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T], [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1239 (And.intro z_1943 (And.intro z_2112 trivial)))

theorem z_2114 : le (tf [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T] [([F, E, E, T, E, F, E, E, E, E, T, E, E, E, F, E, T], [F, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, T]), ([F, E, T, E, E, F, E, E, E, E, E, T, E, E, F, E, T], [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1267 (And.intro z_2112 trivial))

theorem z_2115 : le (tf [E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, T, E] [([E, F, E, T, E, F, E, E, E, E, T, E, E, E, F, T, E], [E, F, E, T, E, F, E, E, E, E, T, E, E, F, E, T, E]), ([E, F, T, E, E, F, E, E, E, E, E, T, E, E, F, T, E], [E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, T, E]), ([E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T], [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1268 (And.intro z_2113 (And.intro z_2114 trivial)))

theorem z_2116 : le (tf [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E] [([E, E, E, F, T, F, E, E, E, E, T, E, E, T, F, E, E], [E, E, E, F, T, F, E, E, E, E, T, E, F, T, E, E, E]), ([E, E, T, F, E, F, E, E, E, E, E, T, E, T, F, E, E], [E, E, T, F, E, F, E, E, E, E, E, T, F, T, E, E, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, E, E, F, T, E], [E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2078 (And.intro z_2110 (And.intro z_2115 trivial)))

theorem z_2117 : le (tf [E, E, T, F, E, E, F, E, E, E, T, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, E, E, T, E, T, E, F, E, E] [([E, E, E, F, T, E, F, E, E, E, T, E, T, E, F, E, E], [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E]), ([E, E, T, F, E, E, F, E, E, E, E, T, T, E, F, E, E], [E, E, T, F, E, F, E, E, E, E, E, T, T, E, F, E, E]), ([E, E, T, F, E, E, F, E, E, E, T, E, E, T, F, E, E], [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2079 (And.intro z_2111 (And.intro z_2116 trivial)))

theorem z_2118 : le (tf [E, E, T, F, E, E, E, F, E, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, E, T, T, E, E, F, E, E] [([E, E, E, F, T, E, E, F, E, E, T, T, E, E, F, E, E], [E, E, F, E, T, E, E, F, E, E, T, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, T, E, F, E, E], [E, E, T, F, E, E, F, E, E, E, T, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2048 (And.intro z_2117 trivial))

theorem z_2119 : le (tf [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T] [([F, E, E, T, E, E, F, E, E, T, E, E, E, E, F, E, T], [F, E, E, T, E, F, E, E, E, T, E, E, E, E, F, E, T]), ([F, E, T, E, E, E, F, E, E, E, T, E, E, E, F, E, T], [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1290 (And.intro z_2114 trivial))

theorem z_2120 : le (tf [E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, T, E] [([E, F, E, T, E, E, F, E, E, T, E, E, E, E, F, T, E], [E, F, E, T, E, F, E, E, E, T, E, E, E, E, F, T, E]), ([E, F, T, E, E, E, F, E, E, E, T, E, E, E, F, T, E], [E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, T, E]), ([E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T], [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1291 (And.intro z_2115 (And.intro z_2119 trivial)))

theorem z_2121 : le (tf [E, E, T, F, E, E, F, E, E, T, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, E, T, E, E, E, T, F, E, E] [([E, E, E, F, T, E, F, E, E, T, E, E, E, T, F, E, E], [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E]), ([E, E, T, F, E, E, F, E, E, E, T, E, E, T, F, E, E], [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E]), ([E, E, T, F, E, E, F, E, E, T, E, E, E, E, F, T, E], [E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2086 (And.intro z_2116 (And.intro z_2120 trivial)))

theorem z_2122 : le (tf [E, E, T, F, E, E, E, F, E, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, T, E, E, T, E, F, E, E] [([E, E, E, F, T, E, E, F, E, T, E, E, T, E, F, E, E], [E, E, E, F, T, E, F, E, E, T, E, E, T, E, F, E, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, T, E, F, E, E], [E, E, T, F, E, E, F, E, E, E, T, E, T, E, F, E, E]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, T, F, E, E], [E, E, T, F, E, E, F, E, E, T, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2087 (And.intro z_2117 (And.intro z_2121 trivial)))

theorem z_2123 : le (tf [E, E, T, F, E, E, E, E, F, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, F, T, E, T, E, E, F, E, E] [([E, E, E, F, T, E, E, E, F, T, E, T, E, E, F, E, E], [E, E, E, F, T, E, E, F, E, T, E, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, E, F, E, T, T, E, E, F, E, E], [E, E, T, F, E, E, E, F, E, E, T, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, E, F, T, E, E, T, E, F, E, E], [E, E, T, F, E, E, E, F, E, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2088 (And.intro z_2118 (And.intro z_2122 trivial)))

theorem z_2124 : le (tf [E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, T, E] [([E, F, E, E, E, T, E, F, E, T, E, E, E, F, E, T, E], [F, E, E, E, E, T, E, F, E, T, E, E, E, F, E, T, E]), ([E, F, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E]), ([E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, E, T], [F, E, E, E, T, E, E, F, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1344 (And.intro z_2045 (And.intro z_1352 trivial)))

theorem z_2125 : le (tf [E, E, F, E, T, E, E, F, E, T, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, T, E, E, E, F, T, E, E] [([E, E, F, E, E, T, E, F, E, T, E, E, E, F, T, E, E], [E, E, F, E, E, T, E, F, E, T, E, E, F, E, T, E, E]), ([E, E, F, E, T, E, E, F, E, E, T, E, E, F, T, E, E], [E, F, E, E, T, E, E, F, E, E, T, E, E, F, T, E, E]), ([E, E, F, E, T, E, E, F, E, T, E, E, E, F, E, T, E], [E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1595 (And.intro z_2046 (And.intro z_2124 trivial)))

theorem z_2126 : le (tf [E, E, E, F, T, E, E, F, E, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, F, E, T, E, E, T, F, E, E, E] [([E, E, E, F, E, T, E, F, E, T, E, E, T, F, E, E, E], [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E]), ([E, E, E, F, T, E, E, F, E, E, T, E, T, F, E, E, E], [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E]), ([E, E, E, F, T, E, E, F, E, T, E, E, E, F, T, E, E], [E, E, F, E, T, E, E, F, E, T, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2042 (And.intro z_2047 (And.intro z_2125 trivial)))

theorem z_2127 : le (tf [E, E, T, F, E, E, F, E, E, E, E, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, E, E, E, T, T, F, E, E, E] [([E, E, E, F, T, E, F, E, E, E, E, T, T, F, E, E, E], [E, E, E, F, T, F, E, E, E, E, E, T, T, F, E, E, E]), ([E, E, T, F, E, E, F, E, E, E, E, T, E, F, T, E, E], [E, E, T, F, E, E, F, E, E, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2061 (And.intro z_1849 trivial))

theorem z_2128 : le (tf [E, F, E, E, T, E, F, E, E, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, F, E, E, E, T, E, E, F, E, T, E] [([E, F, E, E, E, T, F, E, E, E, T, E, E, F, E, T, E], [F, E, E, E, E, T, F, E, E, E, T, E, E, F, E, T, E]), ([E, F, E, E, T, E, F, E, E, E, E, T, E, F, E, T, E], [E, F, E, E, T, F, E, E, E, E, E, T, E, F, E, T, E]), ([E, F, E, E, T, E, F, E, E, E, T, E, E, F, E, E, T], [F, E, E, E, T, E, F, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_868 (And.intro z_2059 (And.intro z_1351 trivial)))

theorem z_2129 : le (tf [E, E, F, E, T, E, F, E, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, F, E, E, E, T, E, E, F, T, E, E] [([E, E, F, E, E, T, F, E, E, E, T, E, E, F, T, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, F, E, T, E, E]), ([E, E, F, E, T, E, F, E, E, E, E, T, E, F, T, E, E], [E, E, F, E, T, F, E, E, E, E, E, T, E, F, T, E, E]), ([E, E, F, E, T, E, F, E, E, E, T, E, E, F, E, T, E], [E, F, E, E, T, E, F, E, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1602 (And.intro z_2060 (And.intro z_2128 trivial)))

theorem z_2130 : le (tf [F, E, T, E, E, E, F, E, E, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, T, E, E, F, E, E, T] [([F, E, E, T, E, E, F, E, E, E, T, E, E, F, E, E, T], [F, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, T]), ([F, E, T, E, E, E, F, E, E, E, E, T, E, F, E, E, T], [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1267 (And.intro z_2112 trivial))

theorem z_2131 : le (tf [E, F, T, E, E, E, F, E, E, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, F, E, E, E, T, E, E, F, E, T, E] [([E, F, E, T, E, E, F, E, E, E, T, E, E, F, E, T, E], [E, F, E, T, E, F, E, E, E, E, T, E, E, F, E, T, E]), ([E, F, T, E, E, E, F, E, E, E, E, T, E, F, E, T, E], [E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, T, E]), ([E, F, T, E, E, E, F, E, E, E, T, E, E, F, E, E, T], [F, E, T, E, E, E, F, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1268 (And.intro z_2113 (And.intro z_2130 trivial)))

theorem z_2132 : le (tf [E, E, T, F, E, E, F, E, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, E, E, T, E, E, F, T, E, E] [([E, E, E, F, T, E, F, E, E, E, T, E, E, F, T, E, E], [E, E, F, E, T, E, F, E, E, E, T, E, E, F, T, E, E]), ([E, E, T, F, E, E, F, E, E, E, E, T, E, F, T, E, E], [E, E, T, F, E, E, F, E, E, E, E, T, F, E, T, E, E]), ([E, E, T, F, E, E, F, E, E, E, T, E, E, F, E, T, E], [E, F, T, E, E, E, F, E, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2129 (And.intro z_1849 (And.intro z_2131 trivial)))

theorem z_2133 : le (tf [E, E, T, F, E, E, E, F, E, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, E, T, E, T, F, E, E, E] [([E, E, E, F, T, E, E, F, E, E, T, E, T, F, E, E, E], [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E]), ([E, E, T, F, E, E, E, F, E, E, E, T, T, F, E, E, E], [E, E, T, F, E, E, F, E, E, E, E, T, T, F, E, E, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, E, F, T, E, E], [E, E, T, F, E, E, F, E, E, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2047 (And.intro z_2127 (And.intro z_2132 trivial)))

theorem z_2134 : le (tf [E, F, E, T, E, E, F, E, E, T, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, E, E, T, E, E, E, F, E, T, E] [([E, F, E, E, T, E, F, E, E, T, E, E, E, F, E, T, E], [E, F, E, E, T, F, E, E, E, T, E, E, E, F, E, T, E]), ([E, F, E, T, E, E, F, E, E, E, T, E, E, F, E, T, E], [E, F, E, T, E, F, E, E, E, E, T, E, E, F, E, T, E]), ([E, F, E, T, E, E, F, E, E, T, E, E, E, F, E, E, T], [E, F, E, T, E, E, F, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1265 (And.intro z_1268 (And.intro z_1617 trivial)))

theorem z_2135 : le (tf [F, E, E, T, E, E, F, E, E, T, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, E, T, E, E, E, F, E, E, T] [([F, E, E, E, T, E, F, E, E, T, E, E, E, F, E, E, T], [F, E, E, E, T, F, E, E, E, T, E, E, E, F, E, E, T]), ([F, E, E, T, E, E, F, E, E, E, T, E, E, F, E, E, T], [F, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_1267 trivial))

theorem z_2136 : le (tf [F, E, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T] [([F, E, E, T, E, E, E, F, E, T, E, E, E, F, E, E, T], [F, E, E, T, E, E, F, E, E, T, E, E, E, F, E, E, T]), ([F, E, T, E, E, E, E, F, E, E, T, E, E, F, E, E, T], [F, E, T, E, E, E, F, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2135 (And.intro z_2130 trivial))

theorem z_2137 : le (tf [E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, T, E] [([E, F, E, T, E, E, E, F, E, T, E, E, E, F, E, T, E], [E, F, E, T, E, E, F, E, E, T, E, E, E, F, E, T, E]), ([E, F, T, E, E, E, E, F, E, E, T, E, E, F, E, T, E], [E, F, T, E, E, E, F, E, E, E, T, E, E, F, E, T, E]), ([E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T], [F, E, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2134 (And.intro z_2131 (And.intro z_2136 trivial)))

theorem z_2138 : le (tf [E, E, T, F, E, E, E, F, E, T, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, T, E, E, E, F, T, E, E] [([E, E, E, F, T, E, E, F, E, T, E, E, E, F, T, E, E], [E, E, F, E, T, E, E, F, E, T, E, E, E, F, T, E, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, E, F, T, E, E], [E, E, T, F, E, E, F, E, E, E, T, E, E, F, T, E, E]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, F, E, T, E], [E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2125 (And.intro z_2132 (And.intro z_2137 trivial)))

theorem z_2139 : le (tf [E, E, T, F, E, E, E, E, F, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, F, T, E, E, T, F, E, E, E] [([E, E, E, F, T, E, E, E, F, T, E, E, T, F, E, E, E], [E, E, E, F, T, E, E, F, E, T, E, E, T, F, E, E, E]), ([E, E, T, F, E, E, E, E, F, E, T, E, T, F, E, E, E], [E, E, T, F, E, E, E, F, E, E, T, E, T, F, E, E, E]), ([E, E, T, F, E, E, E, E, F, T, E, E, E, F, T, E, E], [E, E, T, F, E, E, E, F, E, T, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2126 (And.intro z_2133 (And.intro z_2138 trivial)))

theorem z_2140 : le (tf [F, E, E, E, T, E, E, E, F, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, F, E, T, E, E, F, T, E, E] [([F, E, E, E, E, T, E, E, F, E, T, E, E, F, T, E, E], [F, E, E, E, E, T, E, E, F, E, T, E, F, E, T, E, E]), ([F, E, E, E, T, E, E, E, F, E, E, T, E, F, T, E, E], [F, E, E, E, T, E, E, E, F, E, E, T, F, E, T, E, E]), ([F, E, E, E, T, E, E, E, F, E, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1579 (And.intro z_1012 (And.intro z_2045 trivial)))

theorem z_2141 : le (tf [F, E, E, T, E, E, E, F, E, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, F, E, E, T, E, E, F, E, E, T] [([F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, E, T], [F, E, E, E, T, E, F, E, E, E, T, E, E, F, E, E, T]), ([F, E, E, T, E, E, E, F, E, E, E, T, E, F, E, E, T], [F, E, E, T, E, E, E, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1351 (And.intro z_1320 trivial))

theorem z_2142 : le (tf [F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, T, E] [([F, E, E, E, T, E, E, E, F, E, T, E, E, F, E, T, E], [F, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T, E]), ([F, E, E, T, E, E, E, E, F, E, E, T, E, F, E, T, E], [F, E, E, T, E, E, E, E, F, E, E, T, F, E, E, T, E]), ([F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, E, T], [F, E, E, T, E, E, E, F, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2045 (And.intro z_1321 (And.intro z_2141 trivial)))

theorem z_2143 : le (tf [F, E, E, T, E, E, E, E, E, F, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, T, E, E, F, T, E, E] [([F, E, E, E, T, E, E, E, E, F, T, E, E, F, T, E, E], [F, E, E, E, T, E, E, E, F, E, T, E, E, F, T, E, E]), ([F, E, E, T, E, E, E, E, E, F, E, T, E, F, T, E, E], [F, E, E, T, E, E, E, E, E, F, E, T, F, E, T, E, E]), ([F, E, E, T, E, E, E, E, E, F, T, E, E, F, E, T, E], [F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2140 (And.intro z_1818 (And.intro z_2142 trivial)))

theorem z_2144 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E] [([F, E, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E], [F, E, E, T, E, E, E, F, E, E, E, E, T, F, T, E, E]), ([F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1098 (And.intro z_1905 trivial))

theorem z_2145 : le (tf [F, E, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E] [([F, E, E, T, E, E, E, E, E, F, E, T, E, F, T, E, E], [F, E, E, T, E, E, E, E, E, F, E, T, F, E, T, E, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1818 (And.intro z_2144 (And.intro z_1828 trivial)))

theorem z_2146 : le (tf [F, E, T, E, E, E, E, E, F, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, T, E, E, F, E, E, T] [([F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, E, T], [F, E, E, T, E, E, E, F, E, E, T, E, E, F, E, E, T]), ([F, E, T, E, E, E, E, E, F, E, E, T, E, F, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2141 (And.intro z_1827 trivial))

theorem z_2147 : le (tf [F, E, T, E, E, E, E, E, E, F, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, T, E, E, F, E, T, E] [([F, E, E, T, E, E, E, E, E, F, T, E, E, F, E, T, E], [F, E, E, T, E, E, E, E, F, E, T, E, E, F, E, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, T, F, E, E, T, E]), ([F, E, T, E, E, E, E, E, E, F, T, E, E, F, E, E, T], [F, E, T, E, E, E, E, E, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2142 (And.intro z_1828 (And.intro z_2146 trivial)))

theorem z_2148 : le (tf [E, F, T, E, E, E, E, E, E, F, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, F, T, E, E, F, T, E, E] [([E, F, E, T, E, E, E, E, E, F, T, E, E, F, T, E, E], [F, E, E, T, E, E, E, E, E, F, T, E, E, F, T, E, E]), ([E, F, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E]), ([E, F, T, E, E, E, E, E, E, F, T, E, E, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2143 (And.intro z_2145 (And.intro z_2147 trivial)))

theorem z_2149 : le (tf [E, F, E, E, T, E, E, F, T, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, T, E, E, E, E, F, E, E, T] [([E, F, E, E, E, T, E, F, T, E, E, E, E, F, E, E, T], [F, E, E, E, E, T, E, F, T, E, E, E, E, F, E, E, T]), ([E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, E, T], [F, E, E, E, T, E, E, F, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1497 (And.intro z_1352 trivial))

theorem z_2150 : le (tf [E, E, F, E, T, E, E, F, T, E, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, T, E, E, E, E, F, E, T, E] [([E, E, F, E, E, T, E, F, T, E, E, E, E, F, E, T, E], [E, F, E, E, E, T, E, F, T, E, E, E, E, F, E, T, E]), ([E, E, F, E, T, E, E, F, E, T, E, E, E, F, E, T, E], [E, F, E, E, T, E, E, F, E, T, E, E, E, F, E, T, E]), ([E, E, F, E, T, E, E, F, T, E, E, E, E, F, E, E, T], [E, F, E, E, T, E, E, F, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1742 (And.intro z_2124 (And.intro z_2149 trivial)))

theorem z_2151 : le (tf [E, F, T, E, E, E, E, F, T, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, F, T, E, E, E, E, F, E, E, T] [([E, F, E, T, E, E, E, F, T, E, E, E, E, F, E, E, T], [E, F, E, T, E, E, F, E, T, E, E, E, E, F, E, E, T]), ([E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T], [F, E, T, E, E, E, E, F, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1755 (And.intro z_2136 trivial))

theorem z_2152 : le (tf [E, E, T, F, E, E, E, F, T, E, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, T, E, E, E, E, F, E, T, E] [([E, E, E, F, T, E, E, F, T, E, E, E, E, F, E, T, E], [E, E, F, E, T, E, E, F, T, E, E, E, E, F, E, T, E]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, F, E, T, E], [E, F, T, E, E, E, E, F, E, T, E, E, E, F, E, T, E]), ([E, E, T, F, E, E, E, F, T, E, E, E, E, F, E, E, T], [E, F, T, E, E, E, E, F, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2150 (And.intro z_2137 (And.intro z_2151 trivial)))

theorem z_2153 : le (tf [E, E, T, F, E, E, E, E, T, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, F, E, E, E, F, T, E, E] [([E, E, E, F, T, E, E, E, T, F, E, E, E, F, T, E, E], [E, E, F, E, T, E, E, E, T, F, E, E, E, F, T, E, E]), ([E, E, T, F, E, E, E, E, E, F, T, E, E, F, T, E, E], [E, F, T, E, E, E, E, E, E, F, T, E, E, F, T, E, E]), ([E, E, T, F, E, E, E, E, T, F, E, E, E, F, E, T, E], [E, E, T, F, E, E, E, F, T, E, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1999 (And.intro z_2148 (And.intro z_2152 trivial)))

theorem z_2154 : le (tf [E, E, T, F, E, E, E, E, T, E, F, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, E, F, E, T, F, E, E, E] [([E, E, E, F, T, E, E, E, T, E, F, E, T, F, E, E, E], [E, E, E, F, T, E, E, E, T, F, E, E, T, F, E, E, E]), ([E, E, T, F, E, E, E, E, E, T, F, E, T, F, E, E, E], [E, E, T, F, E, E, E, E, F, T, E, E, T, F, E, E, E]), ([E, E, T, F, E, E, E, E, T, E, F, E, E, F, T, E, E], [E, E, T, F, E, E, E, E, T, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2000 (And.intro z_2139 (And.intro z_2153 trivial)))

theorem z_2155 : le (tf [E, E, T, F, E, E, E, E, T, E, F, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, E, F, T, E, E, F, E, E] [([E, E, E, F, T, E, E, E, T, E, F, T, E, E, F, E, E], [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, E, E, T, F, T, E, E, F, E, E], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, E, T, E, F, E, T, E, F, E, E], [E, E, T, F, E, E, E, E, T, E, F, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2001 (And.intro z_2123 (And.intro z_2154 trivial)))

theorem z_2156 : le (tf [F, E, E, E, E, E, F, E, T, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, T, E, E, E, F, E, T] [([F, E, E, E, E, E, F, E, E, T, T, E, E, E, F, E, T], [F, E, E, E, E, F, E, E, E, T, T, E, E, E, F, E, T]), ([F, E, E, E, E, E, F, E, T, E, E, T, E, E, F, E, T], [F, E, E, E, E, E, F, E, T, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_148 (And.intro z_273 trivial))

theorem z_2157 : le (tf [F, E, E, E, E, E, T, F, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, E, E, T, E, E, E, F, E, T] [([F, E, E, E, E, E, E, F, T, E, T, E, E, E, F, E, T], [F, E, E, E, E, E, F, E, T, E, T, E, E, E, F, E, T]), ([F, E, E, E, E, E, T, F, E, E, E, T, E, E, F, E, T], [F, E, E, E, E, E, T, F, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2156 (And.intro z_968 trivial))

theorem z_2158 : le (tf [F, E, E, E, E, E, T, E, F, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, E, T, E, E, E, F, T, E] [([F, E, E, E, E, E, E, T, F, E, T, E, E, E, F, T, E], [F, E, E, E, E, E, F, T, E, E, T, E, E, E, F, T, E]), ([F, E, E, E, E, E, T, E, F, E, E, T, E, E, F, T, E], [F, E, E, E, E, E, T, E, F, E, E, T, E, F, E, T, E]), ([F, E, E, E, E, E, T, E, F, E, T, E, E, E, F, E, T], [F, E, E, E, E, E, T, F, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_164 (And.intro z_969 (And.intro z_2157 trivial)))

theorem z_2159 : le (tf [F, E, E, E, E, E, T, F, T, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, T, E, E, E, E, E, F, E, T] [([F, E, E, E, E, E, T, F, E, T, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_853 trivial)

theorem z_2160 : le (tf [F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, T, E] [([F, E, E, E, E, E, E, T, T, F, E, E, E, E, F, T, E], [F, E, E, E, E, E, E, T, T, F, E, E, E, F, E, T, E]), ([F, E, E, E, E, E, T, E, E, F, T, E, E, E, F, T, E], [F, E, E, E, E, E, T, E, F, E, T, E, E, E, F, T, E]), ([F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, E, E, T, F, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_229 (And.intro z_2158 (And.intro z_2159 trivial)))

theorem z_2161 : le (tf [F, E, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E] [([F, E, E, E, E, E, E, T, T, E, F, E, E, T, F, E, E], [F, E, E, E, E, E, E, T, T, F, E, E, E, T, F, E, E]), ([F, E, E, E, E, E, T, E, E, T, F, E, E, T, F, E, E], [F, E, E, E, E, E, T, E, F, T, E, E, E, T, F, E, E]), ([F, E, E, E, E, E, T, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_230 (And.intro z_976 (And.intro z_2160 trivial)))

theorem z_2162 : le (tf [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T] [([F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, E, E, T, F, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2159 trivial)

theorem z_2163 : le (tf [F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, T, E] [([F, E, E, E, E, E, T, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, T, E]), ([F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, E, T], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2160 (And.intro z_2162 trivial))

theorem z_2164 : le (tf [F, E, E, E, E, E, T, T, E, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, T, E, E, E, F, E, T, F, E, E] [([F, E, E, E, E, E, T, E, T, E, E, F, E, T, F, E, E], [F, E, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E]), ([F, E, E, E, E, E, T, T, E, E, E, F, E, E, F, T, E], [F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2161 (And.intro z_2163 trivial))

theorem z_2165 : le (tf [F, E, E, E, E, T, E, E, F, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, F, E, T, E, E, E, F, E, T] [([F, E, E, E, E, E, T, E, F, E, T, E, E, E, F, E, T], [F, E, E, E, E, E, T, F, E, E, T, E, E, E, F, E, T]), ([F, E, E, E, E, T, E, E, F, E, E, T, E, E, F, E, T], [F, E, E, E, E, T, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2157 (And.intro z_981 trivial))

theorem z_2166 : le (tf [F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, E, T] [([F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, E, E, T, F, T, E, E, E, E, E, F, E, T]), ([F, E, E, E, E, T, E, E, E, F, T, E, E, E, F, E, T], [F, E, E, E, E, T, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2159 (And.intro z_2165 trivial))

theorem z_2167 : le (tf [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E] [([F, E, E, E, E, E, T, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, E, E, T, E, T, F, E, E, E, E, F, T, E]), ([F, E, E, E, E, T, E, E, E, T, F, E, E, E, F, T, E], [F, E, E, E, E, T, E, E, F, T, E, E, E, E, F, T, E]), ([F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2160 (And.intro z_985 (And.intro z_2166 trivial)))

theorem z_2168 : le (tf [F, E, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E] [([F, E, E, E, E, E, T, E, T, E, E, F, E, T, F, E, E], [F, E, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E]), ([F, E, E, E, E, T, E, E, E, T, E, F, E, T, F, E, E], [F, E, E, E, E, T, E, E, E, T, F, E, E, T, F, E, E]), ([F, E, E, E, E, T, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2161 (And.intro z_986 (And.intro z_2167 trivial)))

theorem z_2169 : le (tf [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T] [([F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, E, T], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T]), ([F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2162 (And.intro z_2166 trivial))

theorem z_2170 : le (tf [F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E] [([F, E, E, E, E, E, T, T, E, E, E, F, E, E, F, T, E], [F, E, E, E, E, E, T, T, E, E, F, E, E, E, F, T, E]), ([F, E, E, E, E, T, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E]), ([F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, E, T], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2163 (And.intro z_2167 (And.intro z_2169 trivial)))

theorem z_2171 : le (tf [E, F, E, E, E, T, E, T, E, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, T, E, E, E, F, E, T, F, E, E] [([E, F, E, E, E, E, T, T, E, E, E, F, E, T, F, E, E], [F, E, E, E, E, E, T, T, E, E, E, F, E, T, F, E, E]), ([E, F, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E], [F, E, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E]), ([E, F, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E], [F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_2168 (And.intro z_2170 trivial)))

theorem z_2172 : le (tf [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T] [([F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, E, T]), ([F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2166 (And.intro z_1808 trivial))

theorem z_2173 : le (tf [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E] [([F, E, E, E, E, T, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E]), ([F, E, E, E, T, E, E, E, E, T, E, F, E, E, F, T, E], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E]), ([F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2167 (And.intro z_1809 (And.intro z_2172 trivial)))

theorem z_2174 : le (tf [E, F, E, E, T, E, E, E, T, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, E, E, F, E, T, F, E, E] [([E, F, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E], [F, E, E, E, E, T, E, E, T, E, E, F, E, T, F, E, E]), ([E, F, E, E, T, E, E, E, E, T, E, F, E, T, F, E, E], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, F, E, E]), ([E, F, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2168 (And.intro z_1810 (And.intro z_2173 trivial)))

theorem z_2175 : le (tf [F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T] [([F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, E, T], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T]), ([F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2169 (And.intro z_2172 trivial))

theorem z_2176 : le (tf [E, F, E, E, T, E, E, T, E, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, E, E, F, E, E, F, T, E] [([E, F, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E], [F, E, E, E, E, T, E, T, E, E, E, F, E, E, F, T, E]), ([E, F, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E]), ([E, F, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2170 (And.intro z_2173 (And.intro z_2175 trivial)))

theorem z_2177 : le (tf [E, E, F, E, T, E, E, T, E, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, E, E, E, F, E, T, F, E, E] [([E, E, F, E, E, T, E, T, E, E, E, F, E, T, F, E, E], [E, F, E, E, E, T, E, T, E, E, E, F, E, T, F, E, E]), ([E, E, F, E, T, E, E, E, T, E, E, F, E, T, F, E, E], [E, F, E, E, T, E, E, E, T, E, E, F, E, T, F, E, E]), ([E, E, F, E, T, E, E, T, E, E, E, F, E, E, F, T, E], [E, F, E, E, T, E, E, T, E, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2171 (And.intro z_2174 (And.intro z_2176 trivial)))

theorem z_2178 : le (tf [E, F, E, E, E, T, E, E, T, E, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, E, T, E, F, E, E, T, F, E, E] [([E, F, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E], [F, E, E, E, E, E, T, E, T, E, F, E, E, T, F, E, E]), ([E, F, E, E, E, T, E, E, E, T, F, E, E, T, F, E, E], [F, E, E, E, E, T, E, E, E, T, F, E, E, T, F, E, E]), ([E, F, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2161 (And.intro z_986 (And.intro z_2167 trivial)))

theorem z_2179 : le (tf [E, F, E, E, T, E, E, E, T, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, E, F, E, E, E, F, T, E] [([E, F, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, F, T, E]), ([E, F, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E]), ([E, F, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2167 (And.intro z_1809 (And.intro z_2172 trivial)))

theorem z_2180 : le (tf [E, E, F, E, T, E, E, E, T, E, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, E, F, E, E, T, F, E, E] [([E, E, F, E, E, T, E, E, T, E, F, E, E, T, F, E, E], [E, F, E, E, E, T, E, E, T, E, F, E, E, T, F, E, E]), ([E, E, F, E, T, E, E, E, E, T, F, E, E, T, F, E, E], [E, F, E, E, T, E, E, E, E, T, F, E, E, T, F, E, E]), ([E, E, F, E, T, E, E, E, T, E, F, E, E, E, F, T, E], [E, F, E, E, T, E, E, E, T, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2178 (And.intro z_1816 (And.intro z_2179 trivial)))

theorem z_2181 : le (tf [F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, T, E] [([F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, F, E, E, E, F, E, T, E]), ([F, E, E, E, T, E, E, E, E, F, T, E, E, E, F, T, E], [F, E, E, E, T, E, E, E, F, E, T, E, E, E, F, T, E]), ([F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1498 (And.intro z_1020 (And.intro z_1997 trivial)))

theorem z_2182 : le (tf [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T] [([F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T]), ([F, E, E, T, E, E, E, E, E, F, T, E, E, E, F, E, T], [F, E, E, T, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1997 (And.intro z_1079 trivial))

theorem z_2183 : le (tf [F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E] [([F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, T, E], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2181 (And.intro z_1862 (And.intro z_2182 trivial)))

theorem z_2184 : le (tf [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T] [([F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T]), ([F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2182 (And.intro z_1863 trivial))

theorem z_2185 : le (tf [E, F, T, E, E, E, E, E, T, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, T, E, F, E, E, E, F, T, E] [([E, F, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E]), ([E, F, T, E, E, E, E, E, E, T, F, E, E, E, F, T, E], [E, F, T, E, E, E, E, E, F, T, E, E, E, E, F, T, E]), ([E, F, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2183 (And.intro z_1864 (And.intro z_2184 trivial)))

theorem z_2186 : le (tf [E, E, T, F, E, E, E, E, T, E, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, E, F, E, E, T, F, E, E] [([E, E, E, F, T, E, E, E, T, E, F, E, E, T, F, E, E], [E, E, F, E, T, E, E, E, T, E, F, E, E, T, F, E, E]), ([E, E, T, F, E, E, E, E, E, T, F, E, E, T, F, E, E], [E, E, T, F, E, E, E, E, F, T, E, E, E, T, F, E, E]), ([E, E, T, F, E, E, E, E, T, E, F, E, E, E, F, T, E], [E, F, T, E, E, E, E, E, T, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2180 (And.intro z_1865 (And.intro z_2185 trivial)))

theorem z_2187 : le (tf [F, E, E, E, E, T, E, T, E, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, F, E, E, E, E, F, T, E] [([F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, T, E], [F, E, E, E, E, E, T, T, F, E, E, E, E, E, F, T, E]), ([F, E, E, E, E, T, E, E, T, F, E, E, E, E, F, T, E], [F, E, E, E, E, T, E, E, T, F, E, E, E, F, E, T, E]), ([F, E, E, E, E, T, E, T, E, F, E, E, E, E, F, E, T], [F, E, E, E, E, T, E, T, F, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_860 (And.intro z_1498 (And.intro z_1544 trivial)))

theorem z_2188 : le (tf [F, E, E, E, T, E, E, T, E, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, F, E, E, E, E, F, E, T] [([F, E, E, E, E, T, E, T, E, F, E, E, E, E, F, E, T], [F, E, E, E, E, T, E, T, F, E, E, E, E, E, F, E, T]), ([F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1544 (And.intro z_1997 trivial))

theorem z_2189 : le (tf [F, E, E, E, T, E, E, T, E, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, F, E, E, E, F, T, E] [([F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, T, E], [F, E, E, E, E, T, E, T, E, F, E, E, E, E, F, T, E]), ([F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, T, E], [F, E, E, E, T, E, E, E, T, F, E, E, E, E, F, T, E]), ([F, E, E, E, T, E, E, T, E, E, F, E, E, E, F, E, T], [F, E, E, E, T, E, E, T, E, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2187 (And.intro z_2181 (And.intro z_2188 trivial)))

theorem z_2190 : le (tf [F, E, E, T, E, E, E, T, E, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, F, E, E, E, F, E, T] [([F, E, E, E, T, E, E, T, E, E, F, E, E, E, F, E, T], [F, E, E, E, T, E, E, T, E, F, E, E, E, E, F, E, T]), ([F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, E, T], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2188 (And.intro z_2182 trivial))

theorem z_2191 : le (tf [F, E, E, T, E, E, E, T, E, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, F, E, E, F, T, E] [([F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, T, E], [F, E, E, E, T, E, E, T, E, E, F, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, T, E, E, E, F, E, E, F, E, T], [F, E, E, T, E, E, E, T, E, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2189 (And.intro z_2183 (And.intro z_2190 trivial)))

theorem z_2192 : le (tf [F, E, T, E, E, E, E, T, E, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, F, E, E, F, E, T] [([F, E, E, T, E, E, E, T, E, E, E, F, E, E, F, E, T], [F, E, E, T, E, E, E, T, E, E, F, E, E, E, F, E, T]), ([F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2190 (And.intro z_2184 trivial))

theorem z_2193 : le (tf [E, F, T, E, E, E, E, T, E, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, T, E, E, E, F, E, E, F, T, E] [([E, F, E, T, E, E, E, T, E, E, E, F, E, E, F, T, E], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, F, T, E]), ([E, F, T, E, E, E, E, E, T, E, E, F, E, E, F, T, E], [E, F, T, E, E, E, E, E, T, E, F, E, E, E, F, T, E]), ([E, F, T, E, E, E, E, T, E, E, E, F, E, E, F, E, T], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2191 (And.intro z_2185 (And.intro z_2192 trivial)))

theorem z_2194 : le (tf [E, E, T, F, E, E, E, T, E, E, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, E, E, F, E, T, F, E, E] [([E, E, E, F, T, E, E, T, E, E, E, F, E, T, F, E, E], [E, E, F, E, T, E, E, T, E, E, E, F, E, T, F, E, E]), ([E, E, T, F, E, E, E, E, T, E, E, F, E, T, F, E, E], [E, E, T, F, E, E, E, E, T, E, F, E, E, T, F, E, E]), ([E, E, T, F, E, E, E, T, E, E, E, F, E, E, F, T, E], [E, F, T, E, E, E, E, T, E, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2177 (And.intro z_2186 (And.intro z_2193 trivial)))

theorem z_2195 : le (tf [E, E, T, F, E, E, E, T, E, E, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, E, E, T, F, E, F, E, E] [([E, E, E, F, T, E, E, T, E, E, E, T, F, E, F, E, E], [E, E, E, F, T, E, E, T, E, E, F, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, E, T, E, E, T, F, E, F, E, E], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, F, E, E]), ([E, E, T, F, E, E, E, T, E, E, E, E, F, T, F, E, E], [E, E, T, F, E, E, E, T, E, E, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2021 (And.intro z_2155 (And.intro z_2194 trivial)))

theorem z_2196 : le (tf [F, E, E, E, E, E, T, T, E, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, T, E, F, E, E, E, E, T, F, E] [([F, E, E, E, E, E, T, E, T, F, E, E, E, E, T, F, E], [F, E, E, E, E, E, T, F, T, E, E, E, E, E, T, F, E]), ([F, E, E, E, E, E, T, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_747 (And.intro z_2162 trivial))

theorem z_2197 : le (tf [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E] [([F, E, E, E, E, E, T, T, E, E, F, E, E, E, T, F, E], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, T, F, E]), ([F, E, E, E, E, T, E, E, T, E, F, E, E, E, T, F, E], [F, E, E, E, E, T, E, E, T, F, E, E, E, E, T, F, E]), ([F, E, E, E, E, T, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2196 (And.intro z_995 (And.intro z_2169 trivial)))

theorem z_2198 : le (tf [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T] [([F, E, E, E, E, T, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2169 trivial)

theorem z_2199 : le (tf [F, E, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E] [([F, E, E, E, E, T, E, T, E, E, E, F, E, E, T, F, E], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E]), ([F, E, E, E, E, T, T, E, E, E, E, F, E, E, E, F, T], [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2197 (And.intro z_2198 trivial))

theorem z_2200 : le (tf [E, F, E, E, E, T, T, E, E, E, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, T, E, E, E, E, F, E, T, E, F, E] [([E, F, E, E, E, T, E, T, E, E, E, F, E, T, E, F, E], [E, F, E, E, E, T, E, T, E, E, E, F, E, T, F, E, E]), ([E, F, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E], [F, E, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2171 (And.intro z_2199 trivial))

theorem z_2201 : le (tf [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E] [([F, E, E, E, E, T, E, T, E, E, E, F, E, E, T, F, E], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E]), ([F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, F, E], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E]), ([F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, F, T], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2197 (And.intro z_1801 (And.intro z_2175 trivial)))

theorem z_2202 : le (tf [F, E, E, E, T, E, T, E, E, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, E, E, F, E, E, E, F, T] [([F, E, E, E, E, T, T, E, E, E, E, F, E, E, E, F, T], [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T]), ([F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, F, T], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2198 (And.intro z_2175 trivial))

theorem z_2203 : le (tf [E, F, E, E, T, E, T, E, E, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, E, F, E, E, T, F, E] [([E, F, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E], [F, E, E, E, E, T, T, E, E, E, E, F, E, E, T, F, E]), ([E, F, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E]), ([E, F, E, E, T, E, T, E, E, E, E, F, E, E, E, F, T], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2199 (And.intro z_2201 (And.intro z_2202 trivial)))

theorem z_2204 : le (tf [E, E, F, E, T, E, T, E, E, E, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, E, E, F, E, T, E, F, E] [([E, E, F, E, E, T, T, E, E, E, E, F, E, T, E, F, E], [E, F, E, E, E, T, T, E, E, E, E, F, E, T, E, F, E]), ([E, E, F, E, T, E, E, T, E, E, E, F, E, T, E, F, E], [E, E, F, E, T, E, E, T, E, E, E, F, E, T, F, E, E]), ([E, E, F, E, T, E, T, E, E, E, E, F, E, E, T, F, E], [E, F, E, E, T, E, T, E, E, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2200 (And.intro z_2177 (And.intro z_2203 trivial)))

theorem z_2205 : le (tf [E, F, E, E, E, T, T, E, E, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, T, E, E, E, F, E, E, E, T, F, E] [([E, F, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E]), ([E, F, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T], [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2197 (And.intro z_2198 trivial))

theorem z_2206 : le (tf [F, E, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T] [([F, E, E, E, E, T, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, F, E, T]), ([F, E, E, E, T, E, E, E, T, E, F, E, E, E, E, F, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2169 (And.intro z_1800 trivial))

theorem z_2207 : le (tf [E, F, E, E, T, E, E, T, E, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, E, F, E, E, E, T, F, E] [([E, F, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E]), ([E, F, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E]), ([E, F, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2197 (And.intro z_1801 (And.intro z_2206 trivial)))

theorem z_2208 : le (tf [E, F, E, E, T, E, T, E, E, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, F, E, E, E, E, F, T] [([E, F, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T], [F, E, E, E, E, T, T, E, E, E, F, E, E, E, E, F, T]), ([E, F, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2198 (And.intro z_2206 trivial))

theorem z_2209 : le (tf [E, E, F, E, T, E, T, E, E, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, E, F, E, E, E, T, F, E] [([E, E, F, E, E, T, T, E, E, E, F, E, E, E, T, F, E], [E, F, E, E, E, T, T, E, E, E, F, E, E, E, T, F, E]), ([E, E, F, E, T, E, E, T, E, E, F, E, E, E, T, F, E], [E, F, E, E, T, E, E, T, E, E, F, E, E, E, T, F, E]), ([E, E, F, E, T, E, T, E, E, E, F, E, E, E, E, F, T], [E, F, E, E, T, E, T, E, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2205 (And.intro z_2207 (And.intro z_2208 trivial)))

theorem z_2210 : le (tf [F, E, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T] [([F, E, E, E, E, E, T, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, F, E, T]), ([F, E, E, E, E, T, E, E, T, F, E, E, E, E, E, F, T], [F, E, E, E, E, T, E, F, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2162 (And.intro z_994 trivial))

theorem z_2211 : le (tf [E, F, E, E, E, T, E, T, E, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, T, E, F, E, E, E, E, T, F, E] [([E, F, E, E, E, E, T, T, E, F, E, E, E, E, T, F, E], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, T, F, E]), ([E, F, E, E, E, T, E, E, T, F, E, E, E, E, T, F, E], [F, E, E, E, E, T, E, E, T, F, E, E, E, E, T, F, E]), ([E, F, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2196 (And.intro z_995 (And.intro z_2210 trivial)))

theorem z_2212 : le (tf [E, F, E, E, T, E, E, T, E, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, F, E, E, E, E, E, F, T] [([E, F, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, E, T, E, T, E, F, E, E, E, E, E, F, T]), ([E, F, E, E, T, E, E, E, T, F, E, E, E, E, E, F, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2210 (And.intro z_1800 trivial))

theorem z_2213 : le (tf [E, E, F, E, T, E, E, T, E, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, E, F, E, E, E, E, T, F, E] [([E, E, F, E, E, T, E, T, E, F, E, E, E, E, T, F, E], [E, F, E, E, E, T, E, T, E, F, E, E, E, E, T, F, E]), ([E, E, F, E, T, E, E, E, T, F, E, E, E, E, T, F, E], [E, F, E, E, T, E, E, E, T, F, E, E, E, E, T, F, E]), ([E, E, F, E, T, E, E, T, E, F, E, E, E, E, E, F, T], [E, F, E, E, T, E, E, T, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2211 (And.intro z_1872 (And.intro z_2212 trivial)))

theorem z_2214 : le (tf [F, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, T] [([F, E, E, E, T, E, E, T, E, F, E, E, E, E, E, F, T], [F, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, E, T, F, E, E, E, E, E, F, T], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2003 (And.intro z_2182 trivial))

theorem z_2215 : le (tf [E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, F, T] [([E, F, E, T, E, E, E, T, E, F, E, E, E, E, E, F, T], [F, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, T]), ([E, F, T, E, E, E, E, E, T, F, E, E, E, E, E, F, T], [E, F, T, E, E, E, E, F, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2214 (And.intro z_1960 trivial))

theorem z_2216 : le (tf [E, E, T, F, E, E, E, T, E, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, F, E, E, E, E, T, F, E] [([E, E, E, F, T, E, E, T, E, F, E, E, E, E, T, F, E], [E, E, F, E, T, E, E, T, E, F, E, E, E, E, T, F, E]), ([E, E, T, F, E, E, E, E, T, F, E, E, E, E, T, F, E], [E, E, T, F, E, E, E, F, T, E, E, E, E, E, T, F, E]), ([E, E, T, F, E, E, E, T, E, F, E, E, E, E, E, F, T], [E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2213 (And.intro z_1961 (And.intro z_2215 trivial)))

theorem z_2217 : le (tf [F, E, E, T, E, E, T, E, E, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, E, E, E, F, E, E, E, E, F, T] [([F, E, E, E, T, E, T, E, E, E, F, E, E, E, E, F, T], [F, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, T, E, E, F, E, E, E, E, F, T], [F, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2008 (And.intro z_2214 trivial))

theorem z_2218 : le (tf [E, F, T, E, E, E, T, E, E, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, T, E, E, E, F, E, E, E, E, F, T] [([E, F, E, T, E, E, T, E, E, E, F, E, E, E, E, F, T], [F, E, E, T, E, E, T, E, E, E, F, E, E, E, E, F, T]), ([E, F, T, E, E, E, E, T, E, E, F, E, E, E, E, F, T], [E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2217 (And.intro z_2215 trivial))

theorem z_2219 : le (tf [E, E, T, F, E, E, T, E, E, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, F, E, E, E, T, F, E] [([E, E, E, F, T, E, T, E, E, E, F, E, E, E, T, F, E], [E, E, F, E, T, E, T, E, E, E, F, E, E, E, T, F, E]), ([E, E, T, F, E, E, E, T, E, E, F, E, E, E, T, F, E], [E, E, T, F, E, E, E, T, E, F, E, E, E, E, T, F, E]), ([E, E, T, F, E, E, T, E, E, E, F, E, E, E, E, F, T], [E, F, T, E, E, E, T, E, E, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2209 (And.intro z_2216 (And.intro z_2218 trivial)))

theorem z_2220 : le (tf [E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, F, E] [([E, E, E, F, T, E, T, E, E, E, E, F, E, T, E, F, E], [E, E, F, E, T, E, T, E, E, E, E, F, E, T, E, F, E]), ([E, E, T, F, E, E, E, T, E, E, E, F, E, T, E, F, E], [E, E, T, F, E, E, E, T, E, E, E, F, E, T, F, E, E]), ([E, E, T, F, E, E, T, E, E, E, E, F, E, E, T, F, E], [E, E, T, F, E, E, T, E, E, E, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2204 (And.intro z_2194 (And.intro z_2219 trivial)))

theorem z_2221 : le (tf [E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, F, E] [([E, E, E, F, T, E, T, E, E, E, E, T, F, E, E, F, E], [E, E, E, F, T, E, T, E, E, E, F, T, E, E, E, F, E]), ([E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, F, E], [E, E, T, F, E, E, E, T, E, E, E, T, F, E, F, E, E]), ([E, E, T, F, E, E, T, E, E, E, E, E, F, T, E, F, E], [E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2012 (And.intro z_2195 (And.intro z_2220 trivial)))

theorem z_2222 : le (tf [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F] [([E, E, E, F, T, E, T, E, E, E, T, E, F, E, E, E, F], [E, E, E, F, T, E, T, E, E, E, T, F, E, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, T, E, F, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, F, E, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1795 (And.intro z_1978 (And.intro z_2221 trivial)))

theorem z_2223 : le (tf [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F] [([E, E, E, F, T, E, T, E, E, T, E, E, E, F, E, E, F], [E, E, E, F, T, E, T, E, E, T, E, E, F, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, T, E, E, F, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1796 (And.intro z_1979 (And.intro z_2222 trivial)))

theorem z_2224 : le (tf [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F] [([E, E, E, F, T, E, T, E, T, E, E, E, E, E, F, E, F], [E, E, E, F, T, E, T, E, T, E, E, E, E, F, E, E, F]), ([E, E, T, F, E, E, E, T, T, E, E, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, T, E, E, E, E, F, E, E, F]), ([E, E, T, F, E, E, T, E, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1797 (And.intro z_1980 (And.intro z_2223 trivial)))

theorem z_2225 : le (tf [E, E, T, E, F, E, T, T, E, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, T, E, E, E, E, E, E, F, E, F] [([E, E, E, T, F, E, T, T, E, E, E, E, E, E, F, E, F], [E, E, E, T, F, E, T, T, E, E, E, E, E, F, E, E, F]), ([E, E, T, E, F, E, T, E, T, E, E, E, E, E, F, E, F], [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1777 (And.intro z_2224 trivial))

theorem z_2226 : le (tf [E, E, T, E, F, E, T, E, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, T, E, E, E, E, F, E, E, F] [([E, E, E, T, F, E, T, E, T, E, E, E, E, F, E, E, F], [E, E, E, T, F, E, T, E, T, E, E, E, F, E, E, E, F]), ([E, E, T, E, F, E, E, T, T, E, E, E, E, F, E, E, F], [E, E, T, F, E, E, E, T, T, E, E, E, E, F, E, E, F]), ([E, E, T, E, F, E, T, E, E, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1776 (And.intro z_1980 (And.intro z_2223 trivial)))

theorem z_2227 : le (tf [E, E, T, E, F, E, T, E, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, E, T, E, E, F, E, E, E, F] [([E, E, E, T, F, E, T, E, E, T, E, E, F, E, E, E, F], [E, E, E, T, F, E, T, E, E, T, E, F, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, E, T, E, E, F, E, E, E, F], [E, E, T, F, E, E, E, T, E, T, E, E, F, E, E, E, F]), ([E, E, T, E, F, E, T, E, E, E, T, E, F, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1775 (And.intro z_1979 (And.intro z_2222 trivial)))

theorem z_2228 : le (tf [E, E, T, F, E, E, T, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, E, F, T, E, E, E, F] [([E, E, E, F, T, E, T, E, E, E, E, F, T, E, E, E, F], [E, E, F, E, T, E, T, E, E, E, E, F, T, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, E, F, T, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, F, E, T, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1794 (And.intro z_1977 (And.intro z_2220 trivial)))

theorem z_2229 : le (tf [E, E, T, E, F, E, T, E, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, E, E, T, F, E, E, E, E, F] [([E, E, E, T, F, E, T, E, E, E, T, F, E, E, E, E, F], [E, E, E, T, F, E, T, E, E, F, T, E, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, E, E, T, F, E, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, F, E, E, E, E, F]), ([E, E, T, E, F, E, T, E, E, E, E, F, T, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1774 (And.intro z_1978 (And.intro z_2228 trivial)))

theorem z_2230 : le (tf [E, E, F, E, T, E, E, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, F, E, E, E, T, E, E, E, F] [([E, E, F, E, E, T, E, T, F, E, E, E, T, E, E, E, F], [E, F, E, E, E, T, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, E, F, T, E, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, F, T, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, E, F], [E, F, E, E, T, E, E, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1503 (And.intro z_1312 (And.intro z_1356 trivial)))

theorem z_2231 : le (tf [E, E, F, E, T, E, T, E, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, F, E, E, T, E, E, E, F] [([E, E, F, E, E, T, T, E, E, F, E, E, T, E, E, E, F], [E, F, E, E, E, T, T, E, E, F, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, T, E, F, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, T, E, E, F, E, E, E, T, E, E, F], [E, F, E, E, T, E, T, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1506 (And.intro z_2230 (And.intro z_1370 trivial)))

theorem z_2232 : le (tf [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F] [([F, E, E, E, T, E, T, E, E, F, E, E, E, E, E, T, F], [F, E, E, E, T, E, T, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1368 trivial)

theorem z_2233 : le (tf [F, E, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F] [([F, E, E, E, T, E, T, E, E, E, F, E, E, E, T, E, F], [F, E, E, E, T, E, T, E, E, F, E, E, E, E, T, E, F]), ([F, E, E, E, T, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1369 (And.intro z_2232 trivial))

theorem z_2234 : le (tf [E, F, E, E, T, T, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, F, E, E, T, E, E, F] [([E, F, E, E, T, E, T, E, E, E, F, E, E, T, E, E, F], [E, F, E, E, T, E, T, E, E, F, E, E, E, T, E, E, F]), ([E, F, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F], [F, E, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1370 (And.intro z_2233 trivial))

theorem z_2235 : le (tf [E, E, F, E, T, T, E, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, F, E, T, E, E, E, F] [([E, E, F, E, T, E, T, E, E, E, F, E, T, E, E, E, F], [E, E, F, E, T, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, E, F, E, T, T, E, E, E, E, F, E, E, T, E, E, F], [E, F, E, E, T, T, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2231 (And.intro z_2234 trivial))

theorem z_2236 : le (tf [E, E, F, E, T, E, E, F, E, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, E, T, T, E, F, E, E] [([E, E, F, E, E, T, E, F, E, E, E, T, T, E, F, E, E], [E, F, E, E, E, T, E, F, E, E, E, T, T, E, F, E, E]), ([E, E, F, E, T, E, E, F, E, E, E, T, E, T, F, E, E], [E, E, F, E, T, E, E, F, E, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1167 (And.intro z_1835 trivial))

theorem z_2237 : le (tf [E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, F, E] [([E, E, F, E, E, T, E, F, E, E, T, E, T, E, E, F, E], [E, F, E, E, E, T, E, F, E, E, T, E, T, E, E, F, E]), ([E, E, F, E, T, E, E, F, E, E, E, T, T, E, E, F, E], [E, E, F, E, T, E, E, F, E, E, E, T, T, E, F, E, E]), ([E, E, F, E, T, E, E, F, E, E, T, E, E, T, E, F, E], [E, E, F, E, T, E, E, F, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1169 (And.intro z_2236 (And.intro z_1837 trivial)))

theorem z_2238 : le (tf [E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, F, E] [([E, E, F, E, E, T, E, F, E, T, E, E, E, T, E, F, E], [E, F, E, E, E, T, E, F, E, T, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, F, E, E, T, E, E, T, E, F, E], [E, E, F, E, T, E, E, F, E, E, T, E, E, T, F, E, E]), ([E, E, F, E, T, E, E, F, E, T, E, E, E, E, T, F, E], [E, F, E, E, T, E, E, F, E, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1171 (And.intro z_1837 (And.intro z_1915 trivial)))

theorem z_2239 : le (tf [E, E, F, E, T, E, E, F, E, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, T, E, E, T, E, E, E, F] [([E, E, F, E, E, T, E, F, E, T, E, E, T, E, E, E, F], [E, F, E, E, E, T, E, F, E, T, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, E, F], [E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, F, E]), ([E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1172 (And.intro z_2237 (And.intro z_2238 trivial)))

theorem z_2240 : le (tf [E, E, T, F, E, E, E, F, E, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, E, E, T, T, E, F, E, E] [([E, E, E, F, T, E, E, F, E, E, E, T, T, E, F, E, E], [E, E, F, E, T, E, E, F, E, E, E, T, T, E, F, E, E]), ([E, E, T, F, E, E, E, F, E, E, E, T, E, T, F, E, E], [E, E, T, F, E, E, E, F, E, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2236 (And.intro z_1850 trivial))

theorem z_2241 : le (tf [E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, F, E] [([E, E, E, F, T, E, E, F, E, E, T, E, T, E, E, F, E], [E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, F, E]), ([E, E, T, F, E, E, E, F, E, E, E, T, T, E, E, F, E], [E, E, T, F, E, E, E, F, E, E, E, T, T, E, F, E, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, E, T, E, F, E], [E, E, T, F, E, E, E, F, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2237 (And.intro z_2240 (And.intro z_1860 trivial)))

theorem z_2242 : le (tf [E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, F, E] [([E, E, E, F, T, E, E, F, E, T, E, E, E, T, E, F, E], [E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, F, E]), ([E, E, T, F, E, E, E, F, E, E, T, E, E, T, E, F, E], [E, E, T, F, E, E, E, F, E, E, T, E, E, T, F, E, E]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, E, T, F, E], [E, E, T, F, E, E, F, E, E, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2238 (And.intro z_1860 (And.intro z_1959 trivial)))

theorem z_2243 : le (tf [E, E, T, F, E, E, E, F, E, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, T, E, E, T, E, E, E, F] [([E, E, E, F, T, E, E, F, E, T, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, F, E, T, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, E, F], [E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, F, E]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, E, F], [E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2239 (And.intro z_2241 (And.intro z_2242 trivial)))

theorem z_2244 : le (tf [E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, T, E] [([E, F, E, E, E, F, E, T, E, T, E, E, E, E, F, T, E], [F, E, E, E, E, F, E, T, E, T, E, E, E, E, F, T, E]), ([E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, E, T], [F, E, E, E, E, F, E, T, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_865 (And.intro z_1339 trivial))

theorem z_2245 : le (tf [E, E, F, E, E, F, E, T, T, E, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, T, E, E, E, E, T, F, E, E] [([E, E, F, E, E, F, E, T, E, T, E, E, E, T, F, E, E], [E, E, F, E, E, F, E, T, E, T, E, E, F, T, E, E, E]), ([E, E, F, E, E, F, E, T, T, E, E, E, E, E, F, T, E], [E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2244 trivial))

theorem z_2246 : le (tf [E, F, E, E, E, F, T, E, T, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, T, E, E, E, E, E, F, E, T] [([E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, E, T], [F, E, E, E, E, F, E, T, T, E, E, E, E, E, F, E, T]), ([E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1339 (And.intro z_853 trivial))

theorem z_2247 : le (tf [E, E, F, E, E, F, T, E, T, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, T, E, E, E, E, E, F, T, E] [([E, E, F, E, E, F, E, T, T, E, E, E, E, E, F, T, E], [E, F, E, E, E, F, E, T, T, E, E, E, E, E, F, T, E]), ([E, E, F, E, E, F, T, E, E, T, E, E, E, E, F, T, E], [E, F, E, E, E, F, T, E, E, T, E, E, E, E, F, T, E]), ([E, E, F, E, E, F, T, E, T, E, E, E, E, E, F, E, T], [E, F, E, E, E, F, T, E, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2244 (And.intro z_2083 (And.intro z_2246 trivial)))

theorem z_2248 : le (tf [E, E, E, F, E, F, T, E, T, E, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, T, E, E, E, E, T, F, E, E] [([E, E, E, F, E, F, E, T, T, E, E, E, E, T, F, E, E], [E, E, F, E, E, F, E, T, T, E, E, E, E, T, F, E, E]), ([E, E, E, F, E, F, T, E, E, T, E, E, E, T, F, E, E], [E, E, E, F, E, F, T, E, E, T, E, E, F, T, E, E, E]), ([E, E, E, F, E, F, T, E, T, E, E, E, E, E, F, T, E], [E, E, F, E, E, F, T, E, T, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2245 (And.intro z_2082 (And.intro z_2247 trivial)))

theorem z_2249 : le (tf [E, F, E, E, E, F, T, T, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, T, E, E, E, E, E, E, E, F, T] [([E, F, E, E, E, F, T, E, T, E, E, E, E, E, E, F, T], [F, E, E, E, E, F, T, E, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_746 trivial)

theorem z_2250 : le (tf [E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, F, E] [([E, E, F, E, E, F, T, E, T, E, E, E, E, E, T, F, E], [E, E, F, E, E, F, T, E, T, E, E, E, E, F, T, E, E]), ([E, E, F, E, E, F, T, T, E, E, E, E, E, E, E, F, T], [E, F, E, E, E, F, T, T, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1285 (And.intro z_2249 trivial))

theorem z_2251 : le (tf [E, E, E, F, E, F, T, T, E, E, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, T, E, E, E, E, E, T, E, F, E] [([E, E, E, F, E, F, T, E, T, E, E, E, E, T, E, F, E], [E, E, E, F, E, F, T, E, T, E, E, E, E, T, F, E, E]), ([E, E, E, F, E, F, T, T, E, E, E, E, E, E, T, F, E], [E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2248 (And.intro z_2250 trivial))

theorem z_2252 : le (tf [E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, F, E] [([E, E, E, F, E, F, T, E, T, E, E, E, E, T, E, F, E], [E, E, E, F, E, F, T, E, T, E, E, E, E, T, F, E, E]), ([E, E, E, F, T, F, E, E, E, T, E, E, E, T, E, F, E], [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E]), ([E, E, E, F, T, F, E, E, T, E, E, E, E, E, T, F, E], [E, E, F, E, T, F, E, E, T, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2248 (And.intro z_2086 (And.intro z_1287 trivial)))

theorem z_2253 : le (tf [F, E, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T] [([F, E, E, E, E, F, T, E, T, E, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, E, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_955 trivial)

theorem z_2254 : le (tf [E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, T, E] [([E, F, E, E, E, F, T, E, T, E, E, E, E, E, F, T, E], [E, F, E, E, E, F, T, E, T, E, E, E, E, F, E, T, E]), ([E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1284 (And.intro z_2253 trivial))

theorem z_2255 : le (tf [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F] [([E, F, E, E, E, F, T, T, E, E, E, E, E, E, E, T, F], [E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, T, E]), ([E, F, E, E, T, F, E, E, T, E, E, E, E, E, E, T, F], [E, F, E, E, T, F, E, E, T, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2254 (And.intro z_1289 trivial))

theorem z_2256 : le (tf [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F] [([E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, E, F], [E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, F, E]), ([E, E, F, E, T, F, E, E, T, E, E, E, E, E, T, E, F], [E, E, F, E, T, F, E, E, T, E, E, E, E, E, T, F, E]), ([E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2250 (And.intro z_1287 (And.intro z_2255 trivial)))

theorem z_2257 : le (tf [E, E, E, F, T, F, E, T, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, T, E, E, E, E, E, T, E, E, F] [([E, E, E, F, E, F, T, T, E, E, E, E, E, T, E, E, F], [E, E, E, F, E, F, T, T, E, E, E, E, E, T, E, F, E]), ([E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, E, F], [E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, F, E]), ([E, E, E, F, T, F, E, T, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2251 (And.intro z_2252 (And.intro z_2256 trivial)))

theorem z_2258 : le (tf [F, E, T, E, F, E, E, E, E, E, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, E, E, F, E, T, E, E, T] [([F, E, E, T, F, E, E, E, E, E, E, F, E, T, E, E, T], [F, E, E, T, F, E, E, E, E, E, F, E, E, T, E, E, T]), ([F, E, T, E, F, E, E, E, E, E, E, F, E, E, T, E, T], [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1937 (And.intro z_2094 trivial))

theorem z_2259 : le (tf [E, F, T, E, F, E, E, E, E, E, E, F, T, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, E, E, E, E, F, T, E, E, E, T] [([E, F, E, T, F, E, E, E, E, E, E, F, T, E, E, E, T], [F, E, E, T, F, E, E, E, E, E, E, F, T, E, E, E, T]), ([E, F, T, E, F, E, E, E, E, E, E, F, E, T, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1939 (And.intro z_2258 trivial))

theorem z_2260 : le (tf [E, E, T, F, F, E, E, E, E, E, T, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, E, T, F, E, E, E, E, T] [([E, E, T, F, F, E, E, E, E, E, E, F, T, E, E, E, T], [E, F, T, E, F, E, E, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2259 trivial)

theorem z_2261 : le (tf [E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, T, E] [([E, E, T, F, F, E, E, E, E, E, E, T, F, E, E, T, E], [E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, T, E]), ([E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, E, T], [E, E, T, F, F, E, E, E, E, E, T, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2108 (And.intro z_2260 trivial))

theorem z_2262 : le (tf [E, E, T, F, F, E, E, E, E, E, T, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, E, T, E, E, F, T, E, E] [([E, E, T, F, F, E, E, E, E, E, E, T, E, F, T, E, E], [E, E, T, F, F, E, E, E, E, E, E, T, F, E, T, E, E]), ([E, E, T, F, F, E, E, E, E, E, T, E, E, F, E, T, E], [E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2109 (And.intro z_2261 trivial))

theorem z_2263 : le (tf [E, F, E, E, F, E, T, E, E, E, T, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, T, E, E, E, T, F, E, E, E, E, T] [([E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, E, T], [F, E, E, E, F, E, E, T, E, E, T, F, E, E, E, E, T]), ([E, F, E, E, F, E, T, E, E, E, E, F, T, E, E, E, T], [F, E, E, E, F, E, T, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_580 (And.intro z_719 trivial))

theorem z_2264 : le (tf [E, F, E, E, F, E, T, E, E, T, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, T, E, E, T, E, E, F, E, E, E, T] [([E, F, E, E, F, E, E, T, E, T, E, E, F, E, E, E, T], [F, E, E, E, F, E, E, T, E, T, E, E, F, E, E, E, T]), ([E, F, E, E, F, E, T, E, E, E, T, E, F, E, E, E, T], [E, F, E, E, F, E, T, E, E, E, T, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_587 (And.intro z_2263 trivial))

theorem z_2265 : le (tf [E, F, E, E, F, E, E, T, F, E, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, T, F, E, E, T, E, E, E, E, T] [([E, F, E, E, F, E, E, E, F, T, E, T, E, E, E, E, T], [F, E, E, E, F, E, E, E, F, T, E, T, E, E, E, E, T]), ([E, F, E, E, F, E, E, T, F, E, E, E, T, E, E, E, T], [F, E, E, E, F, E, E, T, F, E, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_680 (And.intro z_670 trivial))

theorem z_2266 : le (tf [E, F, E, E, F, E, T, E, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, T, E, E, F, E, T, E, E, E, E, T] [([E, F, E, E, F, E, E, T, E, F, E, T, E, E, E, E, T], [E, F, E, E, F, E, E, T, F, E, E, T, E, E, E, E, T]), ([E, F, E, E, F, E, T, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, F, E, T, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2265 (And.intro z_672 trivial))

theorem z_2267 : le (tf [E, F, E, E, F, T, E, E, E, E, F, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, E, E, E, E, F, T, E, E, E, E, T] [([E, F, E, E, F, E, T, E, E, E, F, T, E, E, E, E, T], [E, F, E, E, F, E, T, E, E, F, E, T, E, E, E, E, T]), ([E, F, E, E, F, T, E, E, E, E, F, E, T, E, E, E, T], [F, E, E, E, F, T, E, E, E, E, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2266 (And.intro z_812 trivial))

theorem z_2268 : le (tf [E, F, E, E, F, T, E, E, E, E, T, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, E, E, E, E, T, E, F, E, E, E, T] [([E, F, E, E, F, E, T, E, E, E, T, E, F, E, E, E, T], [E, F, E, E, F, E, T, E, E, E, T, F, E, E, E, E, T]), ([E, F, E, E, F, T, E, E, E, E, E, T, F, E, E, E, T], [E, F, E, E, F, T, E, E, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2263 (And.intro z_2267 trivial))

theorem z_2269 : le (tf [E, F, E, E, F, T, E, E, E, T, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, F, T, E, E, E, T, E, E, E, F, E, E, T] [([E, F, E, E, F, E, T, E, E, T, E, E, E, F, E, E, T], [E, F, E, E, F, E, T, E, E, T, E, E, F, E, E, E, T]), ([E, F, E, E, F, T, E, E, E, E, T, E, E, F, E, E, T], [E, F, E, E, F, T, E, E, E, E, T, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2264 (And.intro z_2268 trivial))

theorem z_2270 : le (tf [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T] [([E, F, E, E, F, T, E, E, E, E, E, T, F, E, E, E, T], [E, F, E, E, F, T, E, E, E, E, F, T, E, E, E, E, T]), ([E, F, E, T, F, E, E, E, E, E, E, E, F, T, E, E, T], [F, E, E, T, F, E, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2267 (And.intro z_1102 trivial))

theorem z_2271 : le (tf [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T] [([E, F, E, E, F, T, E, E, E, E, T, E, E, F, E, E, T], [E, F, E, E, F, T, E, E, E, E, T, E, F, E, E, E, T]), ([E, F, E, T, F, E, E, E, E, E, E, T, E, F, E, E, T], [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2268 (And.intro z_2270 trivial))

theorem z_2272 : le (tf [E, F, E, T, F, E, E, E, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, T, E, E, E, E, F, E, T] [([E, F, E, E, F, T, E, E, E, T, E, E, E, E, F, E, T], [E, F, E, E, F, T, E, E, E, T, E, E, E, F, E, E, T]), ([E, F, E, T, F, E, E, E, E, E, T, E, E, E, F, E, T], [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2269 (And.intro z_2271 trivial))

theorem z_2273 : le (tf [E, F, T, E, F, E, E, E, E, E, E, T, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, E, E, E, E, T, E, F, E, E, T] [([E, F, E, T, F, E, E, E, E, E, E, T, E, F, E, E, T], [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T]), ([E, F, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2270 (And.intro z_1942 trivial))

theorem z_2274 : le (tf [E, F, T, E, F, E, E, E, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, E, E, E, T, E, E, E, F, E, T] [([E, F, E, T, F, E, E, E, E, E, T, E, E, E, F, E, T], [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T]), ([E, F, T, E, F, E, E, E, E, E, E, T, E, E, F, E, T], [E, F, T, E, F, E, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2271 (And.intro z_2273 trivial))

theorem z_2275 : le (tf [E, F, T, E, F, E, E, E, E, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, E, E, E, T, E, E, E, E, E, F, T] [([E, F, E, T, F, E, E, E, E, T, E, E, E, E, E, F, T], [E, F, E, T, F, E, E, E, E, T, E, E, E, E, F, E, T]), ([E, F, T, E, F, E, E, E, E, E, T, E, E, E, E, F, T], [E, F, T, E, F, E, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2272 (And.intro z_2274 trivial))

theorem z_2276 : le (tf [E, E, T, F, F, E, E, E, E, T, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, T, E, E, E, E, T, F, E] [([E, E, T, F, F, E, E, E, E, E, T, E, E, E, T, F, E], [E, E, T, F, F, E, E, E, E, E, T, E, E, F, T, E, E]), ([E, E, T, F, F, E, E, E, E, T, E, E, E, E, E, F, T], [E, F, T, E, F, E, E, E, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2262 (And.intro z_2275 trivial))

theorem z_2277 : le (tf [E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, F, E] [([E, E, E, F, T, F, E, E, E, T, E, E, E, T, E, F, E], [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, E, T, E, F, E], [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, E, E, T, F, E], [E, E, T, F, F, E, E, E, E, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2086 (And.intro z_2116 (And.intro z_2276 trivial)))

theorem z_2278 : le (tf [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T] [([E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, E, T], [E, E, T, F, F, E, E, E, E, E, T, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2260 trivial)

theorem z_2279 : le (tf [E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, T, E] [([E, E, T, F, F, E, E, E, E, E, T, E, E, F, E, T, E], [E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, T, E]), ([E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, E, T], [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2261 (And.intro z_2278 trivial))

theorem z_2280 : le (tf [E, E, T, F, F, E, E, E, T, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, T, E, E, E, E, F, E, E, T] [([E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, E, T], [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2278 trivial)

theorem z_2281 : le (tf [E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, T, E] [([E, E, T, F, F, E, E, E, E, T, E, E, E, E, F, T, E], [E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, T, E]), ([E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, E, T], [E, E, T, F, F, E, E, E, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2279 (And.intro z_2280 trivial))

theorem z_2282 : le (tf [E, E, T, F, F, E, E, E, T, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, T, E, E, E, E, E, T, E, F] [([E, E, T, F, F, E, E, E, E, T, E, E, E, E, T, E, F], [E, E, T, F, F, E, E, E, E, T, E, E, E, E, T, F, E]), ([E, E, T, F, F, E, E, E, T, E, E, E, E, E, E, T, F], [E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2276 (And.intro z_2281 trivial))

theorem z_2283 : le (tf [E, E, T, F, E, F, E, E, T, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, T, E, E, E, E, T, E, E, F] [([E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, E, F], [E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, F, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, E, F], [E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, F, E]), ([E, E, T, F, E, F, E, E, T, E, E, E, E, E, T, E, F], [E, E, T, F, F, E, E, E, T, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2252 (And.intro z_2277 (And.intro z_2282 trivial)))

theorem z_2284 : le (tf [E, E, T, F, F, E, E, T, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, T, E, E, E, E, E, E, E, T, F] [([E, E, T, F, F, E, E, E, T, E, E, E, E, E, E, T, F], [E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2281 trivial)

theorem z_2285 : le (tf [E, E, T, F, E, F, E, T, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, T, E, E, E, E, E, E, T, E, F] [([E, E, E, F, T, F, E, T, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, F, E, E, T, E, E, E, E, E, T, E, F], [E, E, T, F, F, E, E, E, T, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, F, E, T, E, E, E, E, E, E, E, T, F], [E, E, T, F, F, E, E, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2256 (And.intro z_2282 (And.intro z_2284 trivial)))

theorem z_2286 : le (tf [E, E, T, F, E, E, F, T, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, T, E, E, E, E, E, T, E, E, F] [([E, E, E, F, T, E, F, T, E, E, E, E, E, T, E, E, F], [E, E, E, F, T, F, E, T, E, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, F, E, T, E, E, E, E, T, E, E, F], [E, E, T, F, E, F, E, E, T, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, F, T, E, E, E, E, E, E, T, E, F], [E, E, T, F, E, F, E, T, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2257 (And.intro z_2283 (And.intro z_2285 trivial)))

theorem z_2287 : le (tf [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F] [([E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, E, E, F, T, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, F, E, T, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, E, T, F, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, F, T, E, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2230 (And.intro z_2243 (And.intro z_2286 trivial)))

theorem z_2288 : le (tf [E, E, F, E, T, E, T, E, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, F, E, E, E, E, T, E, E, F] [([E, E, F, E, E, T, T, E, F, E, E, E, E, T, E, E, F], [E, F, E, E, E, T, T, E, F, E, E, E, E, T, E, E, F]), ([E, E, F, E, T, E, E, T, F, E, E, E, E, T, E, E, F], [E, F, E, E, T, E, E, T, F, E, E, E, E, T, E, E, F]), ([E, E, F, E, T, E, T, E, F, E, E, E, E, E, T, E, F], [E, F, E, E, T, E, T, E, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1733 (And.intro z_1356 (And.intro z_1383 trivial)))

theorem z_2289 : le (tf [E, E, F, E, T, E, T, F, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, F, E, E, E, E, E, E, T, E, F] [([E, E, F, E, E, T, T, F, E, E, E, E, E, E, T, E, F], [E, F, E, E, E, T, T, F, E, E, E, E, E, E, T, E, F]), ([E, E, F, E, T, E, E, F, T, E, E, E, E, E, T, E, F], [E, F, E, E, T, E, E, F, T, E, E, E, E, E, T, E, F]), ([E, E, F, E, T, E, T, F, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, E, T, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1736 (And.intro z_1396 (And.intro z_1400 trivial)))

theorem z_2290 : le (tf [E, E, F, E, T, F, T, E, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, T, E, E, E, E, E, E, E, E, T, F] [([E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2255 trivial)

theorem z_2291 : le (tf [E, E, T, F, E, F, T, E, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, T, E, E, E, E, E, E, E, E, T, F] [([E, E, E, F, T, F, T, E, E, E, E, E, E, E, E, T, F], [E, E, F, E, T, F, T, E, E, E, E, E, E, E, E, T, F]), ([E, E, T, F, E, F, E, T, E, E, E, E, E, E, E, T, F], [E, E, T, F, F, E, E, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2290 (And.intro z_2284 trivial))

theorem z_2292 : le (tf [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F] [([E, E, E, F, T, E, T, F, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, E, T, F, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, E, E, F, T, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, E, F, T, E, E, E, E, E, T, F, E]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, E, E, T, F], [E, E, T, F, E, F, T, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2289 (And.intro z_1961 (And.intro z_2291 trivial)))

theorem z_2293 : le (tf [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F] [([E, E, E, F, T, E, T, E, F, E, E, E, E, T, E, E, F], [E, E, F, E, T, E, T, E, F, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, E, T, F, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, F, T, E, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, T, E, F, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2288 (And.intro z_2286 (And.intro z_2292 trivial)))

theorem z_2294 : le (tf [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F] [([E, E, E, F, T, E, T, E, E, F, E, E, T, E, E, E, F], [E, E, F, E, T, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, F, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, F, E, E, E, T, E, E, F], [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2231 (And.intro z_2287 (And.intro z_2293 trivial)))

theorem z_2295 : le (tf [E, F, E, E, T, T, E, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, F, E, E, E, E, T, E, F] [([E, F, E, E, T, E, T, E, E, F, E, E, E, E, T, E, F], [F, E, E, E, T, E, T, E, E, F, E, E, E, E, T, E, F]), ([E, F, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1369 (And.intro z_2232 trivial))

theorem z_2296 : le (tf [E, E, F, E, T, T, E, E, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, F, E, E, E, T, E, E, F] [([E, E, F, E, T, E, T, E, E, F, E, E, E, T, E, E, F], [E, F, E, E, T, E, T, E, E, F, E, E, E, T, E, E, F]), ([E, E, F, E, T, T, E, E, E, F, E, E, E, E, T, E, F], [E, F, E, E, T, T, E, E, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1370 (And.intro z_2295 trivial))

theorem z_2297 : le (tf [E, F, E, E, T, T, E, E, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, F, E, E, E, E, E, E, T, F] [([E, F, E, E, T, E, T, E, F, E, E, E, E, E, E, T, F], [F, E, E, E, T, E, T, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1368 trivial)

theorem z_2298 : le (tf [E, E, F, E, T, T, E, E, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, F, E, E, E, E, E, T, E, F] [([E, E, F, E, T, E, T, E, F, E, E, E, E, E, T, E, F], [E, F, E, E, T, E, T, E, F, E, E, E, E, E, T, E, F]), ([E, E, F, E, T, T, E, E, F, E, E, E, E, E, E, T, F], [E, F, E, E, T, T, E, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1383 (And.intro z_2297 trivial))

theorem z_2299 : le (tf [E, E, F, E, T, T, E, F, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, F, E, E, E, E, E, E, E, T, F] [([E, E, F, E, T, E, T, F, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, E, T, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1400 trivial)

theorem z_2300 : le (tf [E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, T, F] [([E, E, E, F, T, T, E, F, E, E, E, E, E, E, E, T, F], [E, E, F, E, T, T, E, F, E, E, E, E, E, E, E, T, F]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, E, E, T, F], [E, E, T, F, E, F, T, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2299 (And.intro z_2291 trivial))

theorem z_2301 : le (tf [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F] [([E, E, E, F, T, T, E, E, F, E, E, E, E, E, T, E, F], [E, E, F, E, T, T, E, E, F, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, E, T, E, F, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, T, E, E, F, E, E, E, E, E, E, T, F], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2298 (And.intro z_2292 (And.intro z_2300 trivial)))

theorem z_2302 : le (tf [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F] [([E, E, E, F, T, T, E, E, E, F, E, E, E, T, E, E, F], [E, E, F, E, T, T, E, E, E, F, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, T, E, E, F, E, E, E, T, E, E, F], [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, T, E, E, E, F, E, E, E, E, T, E, F], [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2296 (And.intro z_2293 (And.intro z_2301 trivial)))

theorem z_2303 : le (tf [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F] [([E, E, E, F, T, T, E, E, E, E, F, E, T, E, E, E, F], [E, E, F, E, T, T, E, E, E, E, F, E, T, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, F, E, T, E, E, E, F], [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, E, T, F, E, T, E, E, E, E, F, E, E, T, E, E, F], [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2235 (And.intro z_2294 (And.intro z_2302 trivial)))

theorem z_2304 : le (tf [E, E, T, F, T, E, E, E, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, F, E, E, E, E, E, E, T, F] [([E, E, T, F, E, T, E, E, F, E, E, E, E, E, E, T, F], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2300 trivial)

theorem z_2305 : le (tf [E, E, T, F, T, E, E, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, F, E, E, E, E, T, E, F] [([E, E, T, F, E, T, E, E, E, F, E, E, E, E, T, E, F], [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F]), ([E, E, T, F, T, E, E, E, E, F, E, E, E, E, E, T, F], [E, E, T, F, T, E, E, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2301 (And.intro z_2304 trivial))

theorem z_2306 : le (tf [E, E, T, F, T, E, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, E, F, E, E, T, E, E, F] [([E, E, T, F, E, T, E, E, E, E, F, E, E, T, E, E, F], [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F]), ([E, E, T, F, T, E, E, E, E, E, F, E, E, E, T, E, F], [E, E, T, F, T, E, E, E, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2302 (And.intro z_2305 trivial))

theorem z_2307 : le (tf [E, E, T, F, T, E, E, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, E, E, F, T, E, E, E, F] [([E, E, T, F, E, T, E, E, E, E, E, F, T, E, E, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F]), ([E, E, T, F, T, E, E, E, E, E, E, F, E, T, E, E, F], [E, E, T, F, T, E, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2303 (And.intro z_2306 trivial))

theorem z_2308 : le (tf [E, E, T, E, T, F, E, E, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, E, E, T, F, E, E, E, E, F] [([E, E, E, T, T, F, E, E, E, E, T, F, E, E, E, E, F], [E, E, E, T, T, F, E, E, E, F, T, E, E, E, E, E, F]), ([E, E, T, E, E, F, T, E, E, E, T, F, E, E, E, E, F], [E, E, T, E, F, E, T, E, E, E, T, F, E, E, E, E, F]), ([E, E, T, E, T, F, E, E, E, E, E, F, T, E, E, E, F], [E, E, T, F, T, E, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1783 (And.intro z_2229 (And.intro z_2307 trivial)))

theorem z_2309 : le (tf [E, E, T, E, T, F, E, E, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, E, T, E, E, F, E, E, E, F] [([E, E, E, T, T, F, E, E, E, T, E, E, F, E, E, E, F], [E, E, E, T, T, F, E, E, E, T, E, F, E, E, E, E, F]), ([E, E, T, E, E, F, T, E, E, T, E, E, F, E, E, E, F], [E, E, T, E, F, E, T, E, E, T, E, E, F, E, E, E, F]), ([E, E, T, E, T, F, E, E, E, E, T, E, F, E, E, E, F], [E, E, T, E, T, F, E, E, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1784 (And.intro z_2227 (And.intro z_2308 trivial)))

theorem z_2310 : le (tf [E, E, T, E, T, F, E, E, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, T, E, E, E, E, F, E, E, F] [([E, E, E, T, T, F, E, E, T, E, E, E, E, F, E, E, F], [E, E, E, T, T, F, E, E, T, E, E, E, F, E, E, E, F]), ([E, E, T, E, E, F, T, E, T, E, E, E, E, F, E, E, F], [E, E, T, E, F, E, T, E, T, E, E, E, E, F, E, E, F]), ([E, E, T, E, T, F, E, E, E, T, E, E, E, F, E, E, F], [E, E, T, E, T, F, E, E, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1785 (And.intro z_2226 (And.intro z_2309 trivial)))

theorem z_2311 : le (tf [E, E, T, E, T, F, E, T, E, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, T, E, E, E, E, E, E, F, E, F] [([E, E, E, T, T, F, E, T, E, E, E, E, E, E, F, E, F], [E, E, E, T, T, F, E, T, E, E, E, E, E, F, E, E, F]), ([E, E, T, E, E, F, T, T, E, E, E, E, E, E, F, E, F], [E, E, T, E, F, E, T, T, E, E, E, E, E, E, F, E, F]), ([E, E, T, E, T, F, E, E, T, E, E, E, E, E, F, E, F], [E, E, T, E, T, F, E, E, T, E, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1786 (And.intro z_2225 (And.intro z_2310 trivial)))

theorem z_2312 : le (tf [E, E, T, E, T, F, T, E, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, T, E, E, E, E, E, E, E, E, F, F] [([E, E, E, T, T, F, T, E, E, E, E, E, E, E, E, F, F], [E, E, E, T, T, F, T, E, E, E, E, E, E, E, F, E, F]), ([E, E, T, E, T, F, E, T, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, E, T, E, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1787 (And.intro z_2311 trivial))

theorem z_2313 : le (tf [E, E, T, E, T, T, E, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, T, E, F, E, E, E, E, E, E, E, F, F] [([E, E, E, T, T, T, E, F, E, E, E, E, E, E, E, F, F], [E, E, E, T, T, T, F, E, E, E, E, E, E, E, E, F, F]), ([E, E, T, E, T, E, T, F, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, T, E, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1412 (And.intro z_2312 trivial))

theorem z_2314 : le (tf [E, F, E, E, T, E, E, E, E, T, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, E, T, F, T, E, E, E, E, F] [([E, F, E, E, E, T, E, E, E, T, F, T, E, E, E, E, F], [F, E, E, E, E, T, E, E, E, T, F, T, E, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, T, F, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_839 (And.intro z_1312 trivial))

theorem z_2315 : le (tf [E, F, E, E, T, E, E, E, E, T, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, E, T, T, E, F, E, E, E, F] [([E, F, E, E, E, T, E, E, E, T, T, E, F, E, E, E, F], [E, F, E, E, E, T, E, E, E, T, T, F, E, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, T, E, T, F, E, E, E, F], [E, F, E, E, T, E, E, E, E, T, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_798 (And.intro z_2314 trivial))

theorem z_2316 : le (tf [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F] [([F, E, E, E, E, T, E, E, E, F, T, E, E, T, E, E, F], [F, E, E, E, E, T, E, E, F, E, T, E, E, T, E, E, F]), ([F, E, E, E, T, E, E, E, E, F, E, T, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, E, T, E, T, E, F, E]), ([F, E, E, E, T, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, E, E, T, E, E, E, F, E, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_777 (And.intro z_1034 (And.intro z_1048 trivial)))

theorem z_2317 : le (tf [F, E, E, E, T, E, F, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, E, E, E, E, E, E, F, E, T, T] [([F, E, E, E, E, T, F, E, E, E, E, E, E, F, E, T, T], [F, E, E, E, F, T, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_781 trivial)

theorem z_2318 : le (tf [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T] [([F, E, E, E, E, T, E, F, E, E, E, E, E, F, T, E, T], [F, E, E, E, E, T, F, E, E, E, E, E, E, F, T, E, T]), ([F, E, E, E, T, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, E, E, T, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_782 (And.intro z_2317 trivial))

theorem z_2319 : le (tf [F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, T, E] [([F, E, E, E, E, T, E, E, F, E, E, E, E, F, T, T, E], [F, E, E, E, E, T, E, F, E, E, E, E, E, F, T, T, E]), ([F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_783 (And.intro z_2318 trivial))

theorem z_2320 : le (tf [F, E, E, E, T, E, E, E, F, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, F, E, E, E, T, F, E, E, T] [([F, E, E, E, E, T, E, E, F, E, E, E, T, F, E, E, T], [F, E, E, E, E, T, E, F, E, E, E, E, T, F, E, E, T]), ([F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_784 (And.intro z_2318 trivial))

theorem z_2321 : le (tf [F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, T, E] [([F, E, E, E, E, T, E, E, E, F, E, E, T, F, E, T, E], [F, E, E, E, E, T, E, E, F, E, E, E, T, F, E, T, E]), ([F, E, E, E, T, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, T, E]), ([F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, E, E, T, E, E, E, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_785 (And.intro z_2319 (And.intro z_2320 trivial)))

theorem z_2322 : le (tf [F, E, E, E, T, E, E, E, E, E, F, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, E, F, E, T, F, T, E, E] [([F, E, E, E, E, T, E, E, E, E, F, E, T, F, T, E, E], [F, E, E, E, E, T, E, E, E, F, E, E, T, F, T, E, E]), ([F, E, E, E, T, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_786 (And.intro z_2321 trivial))

theorem z_2323 : le (tf [F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, F, T] [([F, E, E, E, E, T, E, F, E, E, E, E, E, T, E, F, T], [F, E, E, E, E, T, F, E, E, E, E, E, E, T, E, F, T]), ([F, E, E, E, T, E, E, F, E, E, E, E, E, E, T, F, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_789 (And.intro z_2318 trivial))

theorem z_2324 : le (tf [F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, F, T] [([F, E, E, E, E, T, E, E, F, E, E, E, T, E, E, F, T], [F, E, E, E, E, T, E, F, E, E, E, E, T, E, E, F, T]), ([F, E, E, E, T, E, E, E, F, E, E, E, E, T, E, F, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_790 (And.intro z_2323 trivial))

theorem z_2325 : le (tf [F, E, E, E, T, E, E, E, E, F, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, F, E, T, E, E, E, F, T] [([F, E, E, E, E, T, E, E, E, F, E, T, E, E, E, F, T], [F, E, E, E, E, T, E, E, F, E, E, T, E, E, E, F, T]), ([F, E, E, E, T, E, E, E, E, F, E, E, T, E, E, F, T], [F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_791 (And.intro z_2324 trivial))

theorem z_2326 : le (tf [F, E, E, E, T, E, E, E, E, E, F, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, E, F, T, E, E, T, F, E] [([F, E, E, E, E, T, E, E, E, E, F, T, E, E, T, F, E], [F, E, E, E, E, T, E, E, E, F, E, T, E, E, T, F, E]), ([F, E, E, E, T, E, E, E, E, E, F, E, T, E, T, F, E], [F, E, E, E, T, E, E, E, E, E, F, E, T, F, T, E, E]), ([F, E, E, E, T, E, E, E, E, E, F, T, E, E, E, F, T], [F, E, E, E, T, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_792 (And.intro z_2322 (And.intro z_2325 trivial)))

theorem z_2327 : le (tf [F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, E, F] [([F, E, E, E, E, T, E, E, E, T, F, E, E, E, T, E, F], [F, E, E, E, E, T, E, E, F, T, E, E, E, E, T, E, F]), ([F, E, E, E, T, E, E, E, E, E, F, T, E, E, T, E, F], [F, E, E, E, T, E, E, E, E, E, F, T, E, E, T, F, E]), ([F, E, E, E, T, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_795 (And.intro z_2326 (And.intro z_1809 trivial)))

theorem z_2328 : le (tf [F, E, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F] [([F, E, E, E, E, T, E, E, E, T, E, F, E, T, E, E, F], [F, E, E, E, E, T, E, E, E, T, F, E, E, T, E, E, F]), ([F, E, E, E, T, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F]), ([F, E, E, E, T, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_796 (And.intro z_2316 (And.intro z_2327 trivial)))

theorem z_2329 : le (tf [F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, E, F] [([F, E, E, E, E, T, E, E, T, E, E, F, E, E, T, E, F], [F, E, E, E, E, T, E, E, T, E, F, E, E, E, T, E, F]), ([F, E, E, E, T, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, E, F]), ([F, E, E, E, T, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_846 (And.intro z_2327 (And.intro z_2173 trivial)))

theorem z_2330 : le (tf [F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F] [([F, E, E, E, E, T, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, E, E, T, E, E, T, E, E, F, E, T, E, E, F]), ([F, E, E, E, T, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F]), ([F, E, E, E, T, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_847 (And.intro z_2328 (And.intro z_2329 trivial)))

theorem z_2331 : le (tf [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F] [([E, F, E, E, E, T, E, E, T, E, E, T, F, E, E, E, F], [F, E, E, E, E, T, E, E, T, E, E, T, F, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, T, E, T, F, E, E, E, F], [E, F, E, E, T, E, E, E, E, T, F, T, E, E, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_848 (And.intro z_2314 (And.intro z_2330 trivial)))

theorem z_2332 : le (tf [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F] [([E, F, E, E, E, T, E, E, T, E, T, E, E, F, E, E, F], [E, F, E, E, E, T, E, E, T, E, T, E, F, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, T, T, E, E, F, E, E, F], [E, F, E, E, T, E, E, E, E, T, T, E, F, E, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, E, T, E, F, E, E, F], [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_849 (And.intro z_2315 (And.intro z_2331 trivial)))

theorem z_2333 : le (tf [E, F, E, E, T, E, E, E, T, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, T, T, E, E, E, E, F, E, F] [([E, F, E, E, E, T, E, E, T, T, E, E, E, E, F, E, F], [E, F, E, E, E, T, E, E, T, T, E, E, E, F, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, T, E, E, E, F, E, F], [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_850 (And.intro z_2332 trivial))

theorem z_2334 : le (tf [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F] [([E, F, E, E, E, T, E, T, E, E, E, T, E, F, E, E, F], [F, E, E, E, E, T, E, T, E, E, E, T, E, F, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, E, T, E, F, E, E, F], [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F]), ([E, F, E, E, T, E, E, T, E, E, E, E, T, F, E, E, F], [E, F, E, E, T, E, E, T, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_880 (And.intro z_2331 (And.intro z_1129 trivial)))

theorem z_2335 : le (tf [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F] [([E, F, E, E, E, T, E, T, E, E, T, E, E, E, F, E, F], [E, F, E, E, E, T, E, T, E, E, T, E, E, F, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, T, E, E, E, F, E, F], [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F]), ([E, F, E, E, T, E, E, T, E, E, E, T, E, E, F, E, F], [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_881 (And.intro z_2332 (And.intro z_2334 trivial)))

theorem z_2336 : le (tf [E, F, E, E, T, E, E, T, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, T, E, E, E, E, E, F, F] [([E, F, E, E, E, T, E, T, E, T, E, E, E, E, E, F, F], [E, F, E, E, E, T, E, T, E, T, E, E, E, E, F, E, F]), ([E, F, E, E, T, E, E, E, T, T, E, E, E, E, E, F, F], [E, F, E, E, T, E, E, E, T, T, E, E, E, E, F, E, F]), ([E, F, E, E, T, E, E, T, E, E, T, E, E, E, E, F, F], [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_882 (And.intro z_2333 (And.intro z_2335 trivial)))

theorem z_2337 : le (tf [E, E, F, E, T, E, E, T, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, T, E, E, E, E, E, E, F, F] [([E, E, F, E, E, T, E, T, T, E, E, E, E, E, E, F, F], [E, F, E, E, E, T, E, T, T, E, E, E, E, E, E, F, F]), ([E, E, F, E, T, E, E, T, E, T, E, E, E, E, E, F, F], [E, F, E, E, T, E, E, T, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_883 (And.intro z_2336 trivial))

theorem z_2338 : le (tf [E, E, F, E, T, E, E, T, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, E, T, E, E, E, E, F, E, F] [([E, E, F, E, E, T, E, T, E, T, E, E, E, E, F, E, F], [E, F, E, E, E, T, E, T, E, T, E, E, E, E, F, E, F]), ([E, E, F, E, T, E, E, E, T, T, E, E, E, E, F, E, F], [E, F, E, E, T, E, E, E, T, T, E, E, E, E, F, E, F]), ([E, E, F, E, T, E, E, T, E, E, T, E, E, E, F, E, F], [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_882 (And.intro z_2333 (And.intro z_2335 trivial)))

theorem z_2339 : le (tf [E, E, F, E, T, E, E, E, T, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, T, E, E, E, F, E, E, F] [([E, E, F, E, E, T, E, E, T, T, E, E, E, F, E, E, F], [E, F, E, E, E, T, E, E, T, T, E, E, E, F, E, E, F]), ([E, E, F, E, T, E, E, E, T, E, T, E, E, F, E, E, F], [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_850 (And.intro z_2332 trivial))

theorem z_2340 : le (tf [E, E, F, E, T, E, E, E, T, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, E, T, E, F, E, E, E, F] [([E, E, F, E, E, T, E, E, T, E, T, E, F, E, E, E, F], [E, F, E, E, E, T, E, E, T, E, T, E, F, E, E, E, F]), ([E, E, F, E, T, E, E, E, E, T, T, E, F, E, E, E, F], [E, F, E, E, T, E, E, E, E, T, T, E, F, E, E, E, F]), ([E, E, F, E, T, E, E, E, T, E, E, T, F, E, E, E, F], [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_849 (And.intro z_2315 (And.intro z_2331 trivial)))

theorem z_2341 : le (tf [F, E, E, E, T, E, E, E, E, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, E, T, F, T, E, E, E, F] [([F, E, E, E, E, T, E, E, E, E, T, F, T, E, E, E, F], [F, E, E, E, E, T, E, E, E, F, T, E, T, E, E, E, F]), ([F, E, E, E, T, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_778 (And.intro z_2316 trivial))

theorem z_2342 : le (tf [E, F, E, E, T, E, E, E, E, T, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, E, T, E, F, T, E, E, E, F] [([E, F, E, E, E, T, E, E, E, T, E, F, T, E, E, E, F], [F, E, E, E, E, T, E, E, E, T, E, F, T, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, E, T, F, T, E, E, E, F], [F, E, E, E, T, E, E, E, E, E, T, F, T, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_797 (And.intro z_2341 (And.intro z_2328 trivial)))

theorem z_2343 : le (tf [E, E, F, E, T, E, E, E, E, T, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, E, T, T, F, E, E, E, E, F] [([E, E, F, E, E, T, E, E, E, T, T, F, E, E, E, E, F], [E, F, E, E, E, T, E, E, E, T, T, F, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, E, T, E, F, T, E, E, E, F], [E, F, E, E, T, E, E, E, E, T, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_798 (And.intro z_2342 trivial))

theorem z_2344 : le (tf [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T] [([F, E, E, T, E, E, F, E, E, E, E, E, E, F, E, T, T], [F, E, E, T, E, F, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1083 trivial)

theorem z_2345 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T] [([F, E, E, T, E, E, E, F, E, E, E, E, E, F, T, E, T], [F, E, E, T, E, E, F, E, E, E, E, E, E, F, T, E, T]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1084 (And.intro z_2344 trivial))

theorem z_2346 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E] [([F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, T, E], [F, E, E, T, E, E, E, F, E, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1085 (And.intro z_2345 trivial))

theorem z_2347 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T] [([F, E, E, T, E, E, E, E, F, E, E, E, T, F, E, E, T], [F, E, E, T, E, E, E, F, E, E, E, E, T, F, E, E, T]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1086 (And.intro z_2345 trivial))

theorem z_2348 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E] [([F, E, E, T, E, E, E, E, E, F, E, E, T, F, E, T, E], [F, E, E, T, E, E, E, E, F, E, E, E, T, F, E, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1087 (And.intro z_2346 (And.intro z_2347 trivial)))

theorem z_2349 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E] [([F, E, E, T, E, E, E, E, E, E, F, E, T, F, T, E, E], [F, E, E, T, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([F, E, T, E, E, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1088 (And.intro z_2348 trivial))

theorem z_2350 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E] [([F, E, E, T, E, E, E, E, E, E, F, E, T, T, E, F, E], [F, E, E, T, E, E, E, E, E, F, E, E, T, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, F, E, T, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1089 (And.intro z_2349 trivial))

theorem z_2351 : le (tf [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E] [([F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, F, E], [F, E, E, T, E, E, E, E, F, E, T, E, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E]), ([F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, F, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1328 (And.intro z_2145 (And.intro z_1912 trivial)))

theorem z_2352 : le (tf [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E] [([F, E, E, T, E, E, E, E, E, E, T, F, E, T, E, F, E], [F, E, E, T, E, E, E, E, E, E, T, F, E, T, F, E, E]), ([F, E, T, E, E, E, E, E, E, E, E, F, T, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1081 (And.intro z_2350 (And.intro z_2351 trivial)))

theorem z_2353 : le (tf [F, E, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F] [([F, E, E, T, E, E, E, E, E, E, T, F, T, E, E, E, F], [F, E, E, T, E, E, E, E, E, E, T, F, T, E, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1082 (And.intro z_2352 trivial))

theorem z_2354 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, F, T] [([F, E, E, T, E, E, E, F, E, E, E, E, E, T, E, F, T], [F, E, E, T, E, E, E, F, E, E, E, E, E, T, F, E, T]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1067 (And.intro z_2345 trivial))

theorem z_2355 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, F, T] [([F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, E, T, E, F, E, T]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, T, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1069 (And.intro z_2354 trivial))

theorem z_2356 : le (tf [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T] [([F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, T, E, E, E, F, T]), ([F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1090 (And.intro z_2355 trivial))

theorem z_2357 : le (tf [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E] [([F, E, E, T, E, E, E, E, E, E, F, T, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, E, F, E, T, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1091 (And.intro z_2349 (And.intro z_2356 trivial)))

theorem z_2358 : le (tf [F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F] [([F, E, E, T, E, E, E, F, E, E, T, E, E, E, E, T, F], [F, E, E, T, E, E, F, E, E, E, T, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, F, E, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1106 (And.intro z_1857 trivial))

theorem z_2359 : le (tf [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F] [([F, E, E, T, E, E, E, E, F, T, E, E, E, E, E, T, F], [F, E, E, T, E, E, E, F, E, T, E, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, F, E, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1108 (And.intro z_2358 trivial))

theorem z_2360 : le (tf [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F] [([F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, E, F], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1109 (And.intro z_2357 (And.intro z_2359 trivial)))

theorem z_2361 : le (tf [F, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F] [([F, E, E, T, E, E, E, E, E, T, E, F, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1110 (And.intro z_2352 (And.intro z_2360 trivial)))

theorem z_2362 : le (tf [E, F, T, E, E, E, E, E, E, T, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, T, E, F, T, E, E, E, F] [([E, F, E, T, E, E, E, E, E, T, E, F, T, E, E, E, F], [F, E, E, T, E, E, E, E, E, T, E, F, T, E, E, E, F]), ([E, F, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F]), ([E, F, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1111 (And.intro z_2353 (And.intro z_2361 trivial)))

theorem z_2363 : le (tf [E, E, T, F, E, E, E, E, E, T, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, E, T, T, F, E, E, E, E, F] [([E, E, E, F, T, E, E, E, E, T, T, F, E, E, E, E, F], [E, E, F, E, T, E, E, E, E, T, T, F, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, E, T, E, F, T, E, E, E, F], [E, F, T, E, E, E, E, E, E, T, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2343 (And.intro z_2362 trivial))

theorem z_2364 : le (tf [E, E, F, E, T, E, E, E, T, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, E, F, T, E, E, E, E, F] [([E, E, F, E, E, T, E, E, T, E, F, T, E, E, E, E, F], [E, F, E, E, E, T, E, E, T, E, F, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, E, T, F, T, E, E, E, E, F], [E, F, E, E, T, E, E, E, E, T, F, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, T, E, F, E, T, E, E, E, F], [E, E, F, E, T, E, E, E, T, E, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1144 (And.intro z_2314 (And.intro z_1869 trivial)))

theorem z_2365 : le (tf [E, F, E, E, T, E, E, E, F, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, F, E, T, T, E, E, E, E, F] [([E, F, E, E, E, T, E, E, F, E, T, T, E, E, E, E, F], [E, F, E, E, E, T, E, F, E, E, T, T, E, E, E, E, F]), ([E, F, E, E, T, E, E, E, F, E, T, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, F, E, T, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1170 (And.intro z_1310 trivial))

theorem z_2366 : le (tf [E, E, F, E, T, E, E, E, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, T, E, T, E, E, E, E, F] [([E, E, F, E, E, T, E, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, E, T, E, F, E, T, E, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, F, E, T, T, E, E, E, E, F], [E, F, E, E, T, E, E, E, F, E, T, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, F, T, E, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1173 (And.intro z_2365 (And.intro z_1312 trivial)))

theorem z_2367 : le (tf [E, E, F, E, T, E, E, F, E, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, T, T, E, E, E, E, F] [([E, E, F, E, E, T, E, F, E, E, T, T, E, E, E, E, F], [E, F, E, E, E, T, E, F, E, E, T, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, E, F], [E, E, F, E, T, E, E, F, E, E, T, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1170 (And.intro z_2237 trivial))

theorem z_2368 : le (tf [E, E, T, F, E, E, E, F, E, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, E, E, T, T, E, E, E, E, F] [([E, E, E, F, T, E, E, F, E, E, T, T, E, E, E, E, F], [E, E, F, E, T, E, E, F, E, E, T, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, E, F], [E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2367 (And.intro z_2241 trivial))

theorem z_2369 : le (tf [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F] [([E, E, E, F, T, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, F, E, T, T, E, E, E, E, F], [E, E, T, F, E, E, E, F, E, E, T, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, F, T, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, F, E, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2366 (And.intro z_2368 (And.intro z_2243 trivial)))

theorem z_2370 : le (tf [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F] [([E, E, E, F, T, E, E, E, T, E, F, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, T, E, F, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, E, T, F, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, T, E, F, E, T, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2364 (And.intro z_2369 (And.intro z_1963 trivial)))

theorem z_2371 : le (tf [E, E, T, F, E, E, E, E, T, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, E, T, E, F, E, E, E, F] [([E, E, E, F, T, E, E, E, T, E, T, E, F, E, E, E, F], [E, E, F, E, T, E, E, E, T, E, T, E, F, E, E, E, F]), ([E, E, T, F, E, E, E, E, E, T, T, E, F, E, E, E, F], [E, E, T, F, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([E, E, T, F, E, E, E, E, T, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2340 (And.intro z_2363 (And.intro z_2370 trivial)))

theorem z_2372 : le (tf [E, E, T, F, E, E, E, E, T, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, E, T, T, E, E, E, F, E, E, F] [([E, E, E, F, T, E, E, E, T, T, E, E, E, F, E, E, F], [E, E, F, E, T, E, E, E, T, T, E, E, E, F, E, E, F]), ([E, E, T, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, E, E, T, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2339 (And.intro z_2371 trivial))

theorem z_2373 : le (tf [E, E, F, E, T, E, E, T, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, E, E, T, E, E, F, E, E, F] [([E, E, F, E, E, T, E, T, E, E, T, E, E, F, E, E, F], [E, F, E, E, E, T, E, T, E, E, T, E, E, F, E, E, F]), ([E, E, F, E, T, E, E, E, T, E, T, E, E, F, E, E, F], [E, F, E, E, T, E, E, E, T, E, T, E, E, F, E, E, F]), ([E, E, F, E, T, E, E, T, E, E, E, T, E, F, E, E, F], [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_881 (And.intro z_2332 (And.intro z_2334 trivial)))

theorem z_2374 : le (tf [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F] [([F, E, E, E, E, T, E, T, E, E, E, F, E, E, E, T, F], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, E, T, F]), ([F, E, E, E, T, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_884 (And.intro z_2173 trivial))

theorem z_2375 : le (tf [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F] [([F, E, E, E, E, T, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, E, E, T, E, T, E, E, E, F, E, E, T, E, F]), ([F, E, E, E, T, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, E, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_885 (And.intro z_2329 (And.intro z_2374 trivial)))

theorem z_2376 : le (tf [E, F, E, E, T, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, T, E, E, E, E, F, T, E, E, F] [([E, F, E, E, E, T, E, T, E, E, E, E, F, T, E, E, F], [F, E, E, E, E, T, E, T, E, E, E, E, F, T, E, E, F]), ([E, F, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F]), ([E, F, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_902 (And.intro z_2330 (And.intro z_2375 trivial)))

theorem z_2377 : le (tf [E, E, F, E, T, E, E, T, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, T, E, E, E, T, F, E, E, E, F] [([E, E, F, E, E, T, E, T, E, E, E, T, F, E, E, E, F], [E, F, E, E, E, T, E, T, E, E, E, T, F, E, E, E, F]), ([E, E, F, E, T, E, E, E, T, E, E, T, F, E, E, E, F], [E, F, E, E, T, E, E, E, T, E, E, T, F, E, E, E, F]), ([E, E, F, E, T, E, E, T, E, E, E, E, F, T, E, E, F], [E, F, E, E, T, E, E, T, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_903 (And.intro z_2331 (And.intro z_2376 trivial)))

theorem z_2378 : le (tf [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F] [([F, E, E, T, E, E, E, E, T, E, F, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1113 (And.intro z_2359 trivial))

theorem z_2379 : le (tf [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F] [([F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, E, F], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1114 (And.intro z_2360 (And.intro z_2378 trivial)))

theorem z_2380 : le (tf [F, E, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F] [([F, E, E, T, E, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, T, E, E, F, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1115 (And.intro z_2361 (And.intro z_2379 trivial)))

theorem z_2381 : le (tf [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F] [([F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, T, E, E, F, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1130 (And.intro z_2378 trivial))

theorem z_2382 : le (tf [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F] [([F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1131 (And.intro z_2379 (And.intro z_2381 trivial)))

theorem z_2383 : le (tf [E, F, T, E, E, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, T, E, E, E, E, F, T, E, E, F] [([E, F, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, F, E, T, E, E, E, T, E, E, E, F, E, T, E, E, F]), ([E, F, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([E, F, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1132 (And.intro z_2380 (And.intro z_2382 trivial)))

theorem z_2384 : le (tf [E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, E, F] [([E, E, E, F, T, E, E, T, E, E, E, T, F, E, E, E, F], [E, E, F, E, T, E, E, T, E, E, E, T, F, E, E, E, F]), ([E, E, T, F, E, E, E, E, T, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, F, T, E, E, E, E, T, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2377 (And.intro z_2370 (And.intro z_2383 trivial)))

theorem z_2385 : le (tf [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F] [([E, E, E, F, T, E, E, T, E, E, T, E, E, F, E, E, F], [E, E, F, E, T, E, E, T, E, E, T, E, E, F, E, E, F]), ([E, E, T, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, E, E, T, E, T, E, F, E, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 (And.intro z_2371 (And.intro z_2384 trivial)))

theorem z_2386 : le (tf [E, E, T, F, E, E, E, T, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, E, T, E, E, E, E, F, E, F] [([E, E, E, F, T, E, E, T, E, T, E, E, E, E, F, E, F], [E, E, F, E, T, E, E, T, E, T, E, E, E, E, F, E, F]), ([E, E, T, F, E, E, E, E, T, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, E, E, T, T, E, E, E, F, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2338 (And.intro z_2372 (And.intro z_2385 trivial)))

theorem z_2387 : le (tf [E, E, T, F, E, E, E, T, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, T, T, E, E, E, E, E, E, F, F] [([E, E, E, F, T, E, E, T, T, E, E, E, E, E, E, F, F], [E, E, F, E, T, E, E, T, T, E, E, E, E, E, E, F, F]), ([E, E, T, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, E, E, T, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2337 (And.intro z_2386 trivial))

theorem z_2388 : le (tf [F, E, E, E, T, E, E, T, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, E, T, F, E, E, F] [([F, E, E, E, E, T, E, T, E, E, E, E, T, F, E, E, F], [F, E, E, E, E, T, E, T, E, E, E, F, T, E, E, E, F]), ([F, E, E, E, T, E, E, E, T, E, E, E, T, F, E, E, F], [F, E, E, E, T, E, E, E, T, E, E, F, T, E, E, E, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_879 (And.intro z_1056 (And.intro z_2375 trivial)))

theorem z_2389 : le (tf [F, E, E, E, E, T, T, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, T, E, E, E, E, F, E, T, E, E, F] [([F, E, E, E, E, T, E, T, E, E, E, F, E, T, E, E, F], [F, E, E, E, E, T, E, T, E, E, F, E, E, T, E, E, F]), ([F, E, E, E, E, T, T, E, E, E, E, F, E, E, T, E, F], [F, E, E, E, E, T, T, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_878 (And.intro z_1148 trivial))

theorem z_2390 : le (tf [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F] [([F, E, E, E, E, T, T, E, E, E, E, E, F, T, E, E, F], [F, E, E, E, E, T, T, E, E, E, E, F, E, T, E, E, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, T, E, E, F]), ([F, E, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2389 (And.intro z_1128 (And.intro z_1792 trivial)))

theorem z_2391 : le (tf [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F] [([F, E, E, E, E, T, T, E, E, E, E, E, T, E, F, E, F], [F, E, E, E, E, T, T, E, E, E, E, E, T, F, E, E, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, T, E, F, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, T, F, E, E, F]), ([F, E, E, E, T, E, T, E, E, E, E, E, E, T, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_888 (And.intro z_2388 (And.intro z_2390 trivial)))

theorem z_2392 : le (tf [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F] [([E, F, E, E, E, T, T, E, E, E, E, T, E, E, F, E, F], [F, E, E, E, E, T, T, E, E, E, E, T, E, E, F, E, F]), ([E, F, E, E, T, E, E, T, E, E, E, T, E, E, F, E, F], [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F]), ([E, F, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_889 (And.intro z_2334 (And.intro z_2391 trivial)))

theorem z_2393 : le (tf [E, F, E, E, T, E, T, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, T, E, E, E, E, F, F] [([E, F, E, E, E, T, T, E, E, E, T, E, E, E, E, F, F], [E, F, E, E, E, T, T, E, E, E, T, E, E, E, F, E, F]), ([E, F, E, E, T, E, E, T, E, E, T, E, E, E, E, F, F], [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F]), ([E, F, E, E, T, E, T, E, E, E, E, T, E, E, E, F, F], [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_890 (And.intro z_2335 (And.intro z_2392 trivial)))

theorem z_2394 : le (tf [E, E, F, E, T, E, T, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, T, E, E, E, E, E, F, F] [([E, E, F, E, E, T, T, E, E, T, E, E, E, E, E, F, F], [E, F, E, E, E, T, T, E, E, T, E, E, E, E, E, F, F]), ([E, E, F, E, T, E, E, T, E, T, E, E, E, E, E, F, F], [E, F, E, E, T, E, E, T, E, T, E, E, E, E, E, F, F]), ([E, E, F, E, T, E, T, E, E, E, T, E, E, E, E, F, F], [E, F, E, E, T, E, T, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_891 (And.intro z_2336 (And.intro z_2393 trivial)))

theorem z_2395 : le (tf [E, E, F, E, T, E, T, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, E, T, E, E, E, F, E, F] [([E, E, F, E, E, T, T, E, E, E, T, E, E, E, F, E, F], [E, F, E, E, E, T, T, E, E, E, T, E, E, E, F, E, F]), ([E, E, F, E, T, E, E, T, E, E, T, E, E, E, F, E, F], [E, F, E, E, T, E, E, T, E, E, T, E, E, E, F, E, F]), ([E, E, F, E, T, E, T, E, E, E, E, T, E, E, F, E, F], [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_890 (And.intro z_2335 (And.intro z_2392 trivial)))

theorem z_2396 : le (tf [E, E, F, E, T, E, T, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, E, E, E, E, T, E, F, E, E, F] [([E, E, F, E, E, T, T, E, E, E, E, T, E, F, E, E, F], [E, F, E, E, E, T, T, E, E, E, E, T, E, F, E, E, F]), ([E, E, F, E, T, E, E, T, E, E, E, T, E, F, E, E, F], [E, F, E, E, T, E, E, T, E, E, E, T, E, F, E, E, F]), ([E, E, F, E, T, E, T, E, E, E, E, E, T, F, E, E, F], [E, E, F, E, T, E, T, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1137 (And.intro z_2334 (And.intro z_1794 trivial)))

theorem z_2397 : le (tf [E, E, T, F, E, E, T, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, E, T, E, F, E, E, F] [([E, E, E, F, T, E, T, E, E, E, E, T, E, F, E, E, F], [E, E, F, E, T, E, T, E, E, E, E, T, E, F, E, E, F]), ([E, E, T, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2396 (And.intro z_2384 (And.intro z_2228 trivial)))

theorem z_2398 : le (tf [E, E, T, F, E, E, T, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, E, T, E, E, E, F, E, F] [([E, E, E, F, T, E, T, E, E, E, T, E, E, E, F, E, F], [E, E, F, E, T, E, T, E, E, E, T, E, E, E, F, E, F]), ([E, E, T, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2395 (And.intro z_2385 (And.intro z_2397 trivial)))

theorem z_2399 : le (tf [E, E, T, F, E, E, T, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, E, E, T, E, E, E, E, E, F, F] [([E, E, E, F, T, E, T, E, E, T, E, E, E, E, E, F, F], [E, E, F, E, T, E, T, E, E, T, E, E, E, E, E, F, F]), ([E, E, T, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([E, E, T, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2394 (And.intro z_2386 (And.intro z_2398 trivial)))

theorem z_2400 : le (tf [E, E, T, E, F, E, T, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, T, E, E, E, E, E, E, F, F] [([E, E, E, T, F, E, T, E, T, E, E, E, E, E, E, F, F], [E, E, E, T, F, E, T, E, T, E, E, E, E, E, F, E, F]), ([E, E, T, E, F, E, E, T, T, E, E, E, E, E, E, F, F], [E, E, T, F, E, E, E, T, T, E, E, E, E, E, E, F, F]), ([E, E, T, E, F, E, T, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1378 (And.intro z_2387 (And.intro z_2399 trivial)))

theorem z_2401 : le (tf [E, E, E, F, T, T, E, E, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, T, E, E, E, E, F, T, E, E, E, E, F] [([E, E, E, F, T, E, T, E, E, E, F, T, E, E, E, E, F], [E, E, E, F, T, E, T, E, E, E, F, T, E, E, E, F, E]), ([E, E, E, F, T, T, E, E, E, E, F, E, T, E, E, E, F], [E, E, F, E, T, T, E, E, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2012 (And.intro z_2235 trivial))

theorem z_2402 : le (tf [E, E, E, F, T, T, E, E, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, T, E, E, E, E, T, E, F, E, E, E, F] [([E, E, E, F, T, E, T, E, E, E, T, E, F, E, E, E, F], [E, E, E, F, T, E, T, E, E, E, T, F, E, E, E, E, F]), ([E, E, E, F, T, T, E, E, E, E, E, T, F, E, E, E, F], [E, E, E, F, T, T, E, E, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1795 (And.intro z_2401 trivial))

theorem z_2403 : le (tf [E, E, E, F, T, T, E, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, T, E, E, E, T, E, E, E, F, E, E, F] [([E, E, E, F, T, E, T, E, E, T, E, E, E, F, E, E, F], [E, E, E, F, T, E, T, E, E, T, E, E, F, E, E, E, F]), ([E, E, E, F, T, T, E, E, E, E, T, E, E, F, E, E, F], [E, E, E, F, T, T, E, E, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1796 (And.intro z_2402 trivial))

theorem z_2404 : le (tf [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F] [([F, E, E, E, T, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1791 trivial)

theorem z_2405 : le (tf [E, F, E, E, T, T, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, E, F, E, E, T, E, F] [([E, F, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F]), ([E, F, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1792 (And.intro z_2404 trivial))

theorem z_2406 : le (tf [E, E, F, E, T, T, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, E, F, E, T, E, E, F] [([E, E, F, E, T, E, T, E, E, E, E, F, E, T, E, E, F], [E, F, E, E, T, E, T, E, E, E, E, F, E, T, E, E, F]), ([E, E, F, E, T, T, E, E, E, E, E, F, E, E, T, E, F], [E, F, E, E, T, T, E, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1793 (And.intro z_2405 trivial))

theorem z_2407 : le (tf [E, F, E, E, T, T, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, F, E, E, E, E, T, F] [([E, F, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1791 trivial)

theorem z_2408 : le (tf [E, E, F, E, T, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, F, E, E, E, T, E, F] [([E, E, F, E, T, E, T, E, E, E, F, E, E, E, T, E, F], [E, E, F, E, T, E, T, E, E, E, F, E, E, E, T, F, E]), ([E, E, F, E, T, T, E, E, E, E, F, E, E, E, E, T, F], [E, F, E, E, T, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2209 (And.intro z_2407 trivial))

theorem z_2409 : le (tf [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F] [([F, E, E, E, T, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F]), ([F, E, E, T, E, E, T, E, E, E, F, E, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2232 (And.intro z_1371 trivial))

theorem z_2410 : le (tf [E, F, T, E, E, E, T, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, T, E, E, F, E, E, E, E, E, T, F] [([E, F, E, T, E, E, T, E, E, F, E, E, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, F, E, E, E, E, E, T, F]), ([E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, T, F], [E, F, T, E, E, E, E, T, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1371 (And.intro z_1974 trivial))

theorem z_2411 : le (tf [E, F, T, E, E, T, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, E, E, E, E, F, E, E, E, E, T, F] [([E, F, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F]), ([E, F, T, E, E, E, T, E, E, E, F, E, E, E, E, T, F], [E, F, T, E, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2409 (And.intro z_2410 trivial))

theorem z_2412 : le (tf [E, E, T, F, E, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, F, E, E, E, T, E, F] [([E, E, E, F, T, T, E, E, E, E, F, E, E, E, T, E, F], [E, E, F, E, T, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, E, T, F, E, E, T, E, E, E, F, E, E, E, T, E, F], [E, E, T, F, E, E, T, E, E, E, F, E, E, E, T, F, E]), ([E, E, T, F, E, T, E, E, E, E, F, E, E, E, E, T, F], [E, F, T, E, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2408 (And.intro z_2219 (And.intro z_2411 trivial)))

theorem z_2413 : le (tf [E, E, T, F, E, T, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, F, E, T, E, E, F] [([E, E, E, F, T, T, E, E, E, E, E, F, E, T, E, E, F], [E, E, F, E, T, T, E, E, E, E, E, F, E, T, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, F, E, T, E, F, E]), ([E, E, T, F, E, T, E, E, E, E, E, F, E, E, T, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2406 (And.intro z_2220 (And.intro z_2412 trivial)))

theorem z_2414 : le (tf [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F] [([E, E, E, F, T, T, E, E, E, E, E, T, F, E, E, E, F], [E, E, E, F, T, T, E, E, E, E, F, T, E, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, F, E]), ([E, E, T, F, E, T, E, E, E, E, E, E, F, T, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2401 (And.intro z_2221 (And.intro z_2413 trivial)))

theorem z_2415 : le (tf [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F] [([E, E, E, F, T, T, E, E, E, E, T, E, E, F, E, E, F], [E, E, E, F, T, T, E, E, E, E, T, E, F, E, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F]), ([E, E, T, F, E, T, E, E, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2402 (And.intro z_2222 (And.intro z_2414 trivial)))

theorem z_2416 : le (tf [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F] [([E, E, E, F, T, T, E, E, E, T, E, E, E, E, F, E, F], [E, E, E, F, T, T, E, E, E, T, E, E, E, F, E, E, F]), ([E, E, T, F, E, E, T, E, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F]), ([E, E, T, F, E, T, E, E, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2403 (And.intro z_2223 (And.intro z_2415 trivial)))

theorem z_2417 : le (tf [E, E, T, F, T, E, E, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, E, E, T, E, F, E, E, F] [([E, E, T, F, E, T, E, E, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F]), ([E, E, T, F, T, E, E, E, E, E, E, E, T, F, E, E, F], [E, E, T, F, T, E, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2414 (And.intro z_2307 trivial))

theorem z_2418 : le (tf [E, E, T, F, T, E, E, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, E, T, E, E, E, F, E, F] [([E, E, T, F, E, T, E, E, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F]), ([E, E, T, F, T, E, E, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, T, E, E, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2415 (And.intro z_2417 trivial))

theorem z_2419 : le (tf [E, E, T, F, T, E, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, E, E, T, E, E, E, E, E, F, F] [([E, E, T, F, E, T, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F]), ([E, E, T, F, T, E, E, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, T, E, E, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2416 (And.intro z_2418 trivial))

theorem z_2420 : le (tf [E, E, T, E, T, F, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, T, E, E, E, E, E, E, F, F] [([E, E, E, T, T, F, E, E, T, E, E, E, E, E, E, F, F], [E, E, E, T, T, F, E, E, T, E, E, E, E, E, F, E, F]), ([E, E, T, E, E, F, T, E, T, E, E, E, E, E, E, F, F], [E, E, T, E, F, E, T, E, T, E, E, E, E, E, E, F, F]), ([E, E, T, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, T, E, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1410 (And.intro z_2400 (And.intro z_2419 trivial)))

theorem z_2421 : le (tf [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F] [([F, E, E, E, E, T, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, E, E, T, T, E, E, E, E, F, E, E, E, T, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_886 (And.intro z_2374 trivial))

theorem z_2422 : le (tf [F, E, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F] [([F, E, E, E, T, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2421 trivial)

theorem z_2423 : le (tf [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F] [([F, E, E, E, T, E, T, E, E, E, E, E, E, T, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F]), ([F, E, E, E, T, T, E, E, E, E, E, E, E, E, F, T, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2390 (And.intro z_2422 trivial))

theorem z_2424 : le (tf [F, E, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F] [([F, E, E, E, T, E, T, E, E, E, E, E, T, E, E, F, F], [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F]), ([F, E, E, E, T, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2391 (And.intro z_2423 trivial))

theorem z_2425 : le (tf [E, F, E, E, T, T, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, E, T, E, E, E, F, F] [([E, F, E, E, T, E, T, E, E, E, E, T, E, E, E, F, F], [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F]), ([E, F, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F], [F, E, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2392 (And.intro z_2424 trivial))

theorem z_2426 : le (tf [E, E, F, E, T, T, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, T, E, E, E, E, F, F] [([E, E, F, E, T, E, T, E, E, E, T, E, E, E, E, F, F], [E, F, E, E, T, E, T, E, E, E, T, E, E, E, E, F, F]), ([E, E, F, E, T, T, E, E, E, E, E, T, E, E, E, F, F], [E, F, E, E, T, T, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2393 (And.intro z_2425 trivial))

theorem z_2427 : le (tf [E, F, E, E, T, T, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, E, E, T, E, F, E, F] [([E, F, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, F, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2391 (And.intro z_2423 trivial))

theorem z_2428 : le (tf [E, E, F, E, T, T, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, E, T, E, E, F, E, F] [([E, E, F, E, T, E, T, E, E, E, E, T, E, E, F, E, F], [E, F, E, E, T, E, T, E, E, E, E, T, E, E, F, E, F]), ([E, E, F, E, T, T, E, E, E, E, E, E, T, E, F, E, F], [E, F, E, E, T, T, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2392 (And.intro z_2427 trivial))

theorem z_2429 : le (tf [F, E, E, E, T, E, T, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, E, E, E, E, E, E, F, T, E, F] [([F, E, E, E, E, T, T, E, E, E, E, E, E, F, T, E, F], [F, E, E, E, E, T, T, E, E, E, E, E, F, E, T, E, F]), ([F, E, E, E, T, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F]), ([F, E, E, E, T, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_887 (And.intro z_2375 (And.intro z_2421 trivial)))

theorem z_2430 : le (tf [E, F, E, E, T, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, E, E, E, F, T, E, F] [([E, F, E, E, T, E, T, E, E, E, E, E, E, F, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, E, F, T, E, F]), ([E, F, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2429 (And.intro z_2422 trivial))

theorem z_2431 : le (tf [E, E, F, E, T, T, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, E, E, T, F, E, E, F] [([E, E, F, E, T, E, T, E, E, E, E, E, T, F, E, E, F], [E, E, F, E, T, E, T, E, E, E, E, F, T, E, E, E, F]), ([E, E, F, E, T, T, E, E, E, E, E, E, E, F, T, E, F], [E, F, E, E, T, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1794 (And.intro z_2430 trivial))

theorem z_2432 : le (tf [F, E, E, E, T, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, E, E, E, E, E, E, F, E, T, E, F] [([F, E, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F]), ([F, E, E, E, T, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1792 (And.intro z_2404 trivial))

theorem z_2433 : le (tf [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F] [([F, E, E, E, T, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F]), ([F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1791 (And.intro z_1130 trivial))

theorem z_2434 : le (tf [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F] [([F, E, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F]), ([F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, T, E, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1792 (And.intro z_1131 (And.intro z_2433 trivial)))

theorem z_2435 : le (tf [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F] [([F, E, E, E, T, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_2433 trivial))

theorem z_2436 : le (tf [F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F] [([F, E, E, E, T, T, E, E, E, E, E, E, E, F, T, E, F], [F, E, E, E, T, T, E, E, E, E, E, E, F, E, T, E, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([F, E, E, T, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2432 (And.intro z_2434 (And.intro z_2435 trivial)))

theorem z_2437 : le (tf [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F] [([F, E, E, T, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2433 (And.intro z_2381 trivial))

theorem z_2438 : le (tf [F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F] [([F, E, E, T, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([F, E, T, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 (And.intro z_2382 (And.intro z_2437 trivial)))

theorem z_2439 : le (tf [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F] [([F, E, E, T, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F]), ([F, E, T, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 (And.intro z_2437 trivial))

theorem z_2440 : le (tf [E, F, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, F, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([E, F, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([E, F, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_2438 (And.intro z_2439 trivial)))

theorem z_2441 : le (tf [E, E, T, F, E, T, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, E, T, F, E, E, F] [([E, E, E, F, T, T, E, E, E, E, E, E, T, F, E, E, F], [E, E, F, E, T, T, E, E, E, E, E, E, T, F, E, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, F, T, E, E, E, F]), ([E, E, T, F, E, T, E, E, E, E, E, E, E, F, T, E, F], [E, F, T, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2431 (And.intro z_2228 (And.intro z_2440 trivial)))

theorem z_2442 : le (tf [E, E, T, F, E, T, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, T, E, E, F, E, F] [([E, E, E, F, T, T, E, E, E, E, E, T, E, E, F, E, F], [E, E, F, E, T, T, E, E, E, E, E, T, E, E, F, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, E, F, E, E, F]), ([E, E, T, F, E, T, E, E, E, E, E, E, T, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2428 (And.intro z_2397 (And.intro z_2441 trivial)))

theorem z_2443 : le (tf [E, E, T, F, E, T, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, T, E, E, E, E, F, F] [([E, E, E, F, T, T, E, E, E, E, T, E, E, E, E, F, F], [E, E, F, E, T, T, E, E, E, E, T, E, E, E, E, F, F]), ([E, E, T, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, E, E, T, E, E, E, F, E, F]), ([E, E, T, F, E, T, E, E, E, E, E, T, E, E, E, F, F], [E, E, T, F, E, T, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2426 (And.intro z_2398 (And.intro z_2442 trivial)))

theorem z_2444 : le (tf [E, F, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F] [([E, F, E, E, E, T, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, E, E, T, T, E, E, E, E, E, F, E, T, E, F]), ([E, F, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, E, F]), ([E, F, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_887 (And.intro z_2375 (And.intro z_2421 trivial)))

theorem z_2445 : le (tf [E, F, E, E, T, T, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, E, E, E, E, E, E, F, E, E, T, F] [([E, F, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2421 trivial)

theorem z_2446 : le (tf [E, E, F, E, T, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, E, E, F, E, T, E, F] [([E, E, F, E, T, E, T, E, E, E, E, E, F, E, T, E, F], [E, F, E, E, T, E, T, E, E, E, E, E, F, E, T, E, F]), ([E, E, F, E, T, T, E, E, E, E, E, E, F, E, E, T, F], [E, F, E, E, T, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2444 (And.intro z_2445 trivial))

theorem z_2447 : le (tf [E, F, T, E, E, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, T, E, E, E, E, E, F, E, T, E, F] [([E, F, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([E, F, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([E, F, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 (And.intro z_2382 (And.intro z_2437 trivial)))

theorem z_2448 : le (tf [E, F, T, E, E, T, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, T, E, E, E, E, E, E, F, E, E, T, F] [([E, F, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F]), ([E, F, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 (And.intro z_2437 trivial))

theorem z_2449 : le (tf [E, E, T, F, E, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, E, F, E, T, E, F] [([E, E, E, F, T, T, E, E, E, E, E, E, F, E, T, E, F], [E, E, F, E, T, T, E, E, E, E, E, E, F, E, T, E, F]), ([E, E, T, F, E, E, T, E, E, E, E, E, F, E, T, E, F], [E, F, T, E, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([E, E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, F], [E, F, T, E, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2446 (And.intro z_2447 (And.intro z_2448 trivial)))

theorem z_2450 : le (tf [E, F, E, E, T, E, T, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, E, E, F, E, E, E, T, F] [([E, F, E, E, E, T, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, E, E, T, T, E, E, E, E, F, E, E, E, T, F]), ([E, F, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_886 (And.intro z_2374 trivial))

theorem z_2451 : le (tf [E, E, F, E, T, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, E, E, F, E, E, E, T, F] [([E, E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, F], [E, F, E, E, T, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2450 trivial)

theorem z_2452 : le (tf [E, F, T, E, E, E, T, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, T, E, E, E, E, F, E, E, E, T, F] [([E, F, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F]), ([E, F, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2433 (And.intro z_2381 trivial))

theorem z_2453 : le (tf [E, E, T, F, E, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, E, E, F, E, E, E, T, F] [([E, E, E, F, T, T, E, E, E, E, E, F, E, E, E, T, F], [E, E, F, E, T, T, E, E, E, E, E, F, E, E, E, T, F]), ([E, E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, F], [E, F, T, E, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2451 (And.intro z_2452 trivial))

theorem z_2454 : le (tf [E, E, T, T, F, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, F, E, E, E, T, F] [([E, E, T, E, F, T, E, E, E, E, E, F, E, E, E, T, F], [E, E, T, F, E, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2453 trivial)

theorem z_2455 : le (tf [E, E, T, T, F, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, E, F, E, T, E, F] [([E, E, T, E, F, T, E, E, E, E, E, E, F, E, T, E, F], [E, E, T, F, E, T, E, E, E, E, E, E, F, E, T, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, E, F, E, E, T, F], [E, E, T, T, F, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_2454 trivial))

theorem z_2456 : le (tf [E, E, T, T, F, E, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, E, T, F, E, E, F] [([E, E, T, E, F, T, E, E, E, E, E, E, T, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, E, T, F, E, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, E, E, F, T, E, F], [E, E, T, T, F, E, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2441 (And.intro z_2455 trivial))

theorem z_2457 : le (tf [E, E, T, T, F, E, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, T, E, E, F, E, F] [([E, E, T, E, F, T, E, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, E, T, E, F, E, F], [E, E, T, T, F, E, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2442 (And.intro z_2456 trivial))

theorem z_2458 : le (tf [E, E, T, T, F, E, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, T, E, E, E, E, F, F] [([E, E, T, E, F, T, E, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, E, E, F, F]), ([E, E, T, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2443 (And.intro z_2457 trivial))

theorem z_2459 : le (tf [E, E, T, T, E, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, E, F, E, E, E, T, E, E, E, E, E, F, F] [([E, E, T, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, T, E, E, E, E, T, E, E, E, E, E, F, F]), ([E, E, T, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2419 (And.intro z_2458 trivial))

theorem z_2460 : le (tf [E, E, T, T, E, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, E, E, F, E, T, E, E, E, E, E, E, F, F] [([E, E, T, E, T, E, F, E, T, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, E, E, T, E, E, E, E, E, E, F, F]), ([E, E, T, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, E, T, T, E, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2420 (And.intro z_2459 trivial))

theorem z_2461 : le (tf [E, E, T, T, E, E, T, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, E, E, T, F, E, E, E, E, E, E, E, F, F] [([E, E, T, E, T, E, T, F, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, T, E, E, E, E, E, E, E, E, F, F]), ([E, E, T, T, E, E, E, F, T, E, E, E, E, E, E, F, F], [E, E, T, T, E, E, F, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2312 (And.intro z_2460 trivial))

theorem z_2462 : le (tf [E, E, T, T, E, T, E, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, E, T, E, E, F, E, E, E, E, E, E, F, F] [([E, E, T, E, T, T, E, E, F, E, E, E, E, E, E, F, F], [E, E, T, E, T, T, E, F, E, E, E, E, E, E, E, F, F]), ([E, E, T, T, E, E, T, E, F, E, E, E, E, E, E, F, F], [E, E, T, T, E, E, T, F, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2313 (And.intro z_2461 trivial))

theorem z_2463 : le (tf [E, E, T, T, T, E, E, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, T, E, E, E, E, F, E, E, E, E, E, F, F] [([E, E, T, T, E, T, E, E, E, F, E, E, E, E, E, F, F], [E, E, T, T, E, T, E, E, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2462 trivial)

theorem z_2464 : le (tf [E, E, F, E, E, E, T, E, T, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, T, T, E, F, E, E, E, E, F] [([E, E, F, E, E, E, E, T, T, T, E, F, E, E, E, E, F], [E, F, E, E, E, E, E, T, T, T, E, F, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, T, E, T, F, E, E, E, E, F], [E, F, E, E, E, E, T, E, T, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_234 (And.intro z_519 trivial))

theorem z_2465 : le (tf [E, E, E, F, E, E, T, T, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, E, T, E, F, E, E, E, E, F] [([E, E, E, F, E, E, T, E, T, T, E, F, E, E, E, E, F], [E, E, F, E, E, E, T, E, T, T, E, F, E, E, E, E, F]), ([E, E, E, F, E, E, T, T, E, E, T, F, E, E, E, E, F], [E, E, F, E, E, E, T, T, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2464 (And.intro z_1120 trivial))

theorem z_2466 : le (tf [E, E, E, E, F, E, T, T, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, T, E, E, F, E, E, E, E, F] [([E, E, E, E, F, E, T, T, E, T, E, F, E, E, E, E, F], [E, E, E, F, E, E, T, T, E, T, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2465 trivial)

theorem z_2467 : le (tf [E, E, E, F, T, E, E, T, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, T, E, F, E, E, E, E, F] [([E, E, E, F, E, T, E, T, E, T, E, F, E, E, E, E, F], [E, E, F, E, E, T, E, T, E, T, E, F, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, T, E, F, E, E, E, E, F], [E, E, F, E, T, E, E, E, T, T, E, F, E, E, E, E, F]), ([E, E, E, F, T, E, E, T, E, E, T, F, E, E, E, E, F], [E, E, F, E, T, E, E, T, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1428 (And.intro z_1798 (And.intro z_1788 trivial)))

theorem z_2468 : le (tf [E, E, E, E, T, F, E, T, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, T, E, E, F, E, E, E, E, F] [([E, E, E, E, E, F, T, T, T, E, E, F, E, E, E, E, F], [E, E, E, E, F, E, T, T, T, E, E, F, E, E, E, E, F]), ([E, E, E, E, T, F, E, T, E, T, E, F, E, E, E, E, F], [E, E, E, F, T, E, E, T, E, T, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2466 (And.intro z_2467 trivial))

theorem z_2469 : le (tf [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F] [([E, F, E, E, E, E, E, T, F, E, T, T, E, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, T, E, E, E, E, F]), ([E, F, E, E, E, E, E, T, F, T, E, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_167 (And.intro z_440 trivial))

theorem z_2470 : le (tf [E, F, E, E, E, E, E, T, T, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, T, E, F, T, E, E, E, E, F] [([E, F, E, E, E, E, E, T, E, T, F, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F]), ([E, F, E, E, E, E, E, T, T, E, F, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, T, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 (And.intro z_474 trivial))

theorem z_2471 : le (tf [E, E, F, E, E, E, E, T, T, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, T, T, F, E, E, E, E, E, F] [([E, E, F, E, E, E, E, T, T, E, F, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2470 trivial)

theorem z_2472 : le (tf [E, F, E, E, E, E, T, E, E, T, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, E, T, F, T, E, E, E, E, F] [([E, F, E, E, E, E, E, T, E, T, F, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F]), ([E, F, E, E, E, E, T, E, E, T, F, E, T, E, E, E, F], [F, E, E, E, E, E, T, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 (And.intro z_475 trivial))

theorem z_2473 : le (tf [E, F, E, E, E, E, T, E, T, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, T, E, F, E, T, E, E, E, F] [([E, F, E, E, E, E, E, T, T, E, F, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, T, E, F, E, T, E, E, E, F]), ([E, F, E, E, E, E, T, E, E, T, F, E, T, E, E, E, F], [F, E, E, E, E, E, T, E, E, T, F, E, T, E, E, E, F]), ([E, F, E, E, E, E, T, E, T, E, F, E, E, T, E, E, F], [F, E, E, E, E, E, T, E, T, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_474 (And.intro z_475 (And.intro z_517 trivial)))

theorem z_2474 : le (tf [E, E, F, E, E, E, T, E, T, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, T, E, F, T, E, E, E, E, F] [([E, E, F, E, E, E, E, T, T, E, F, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, T, E, F, T, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, E, T, F, T, E, E, E, E, F], [E, F, E, E, E, E, T, E, E, T, F, T, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, T, E, F, E, T, E, E, E, F], [E, F, E, E, E, E, T, E, T, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2470 (And.intro z_2472 (And.intro z_2473 trivial)))

theorem z_2475 : le (tf [E, E, E, F, E, E, T, E, T, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, T, T, F, E, E, E, E, E, F] [([E, E, E, F, E, E, E, T, T, T, F, E, E, E, E, E, F], [E, E, F, E, E, E, E, T, T, T, F, E, E, E, E, E, F]), ([E, E, E, F, E, E, T, E, T, E, F, T, E, E, E, E, F], [E, E, F, E, E, E, T, E, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2471 (And.intro z_2474 trivial))

theorem z_2476 : le (tf [E, F, E, E, E, E, T, T, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, E, E, F, E, E, T, E, E, F] [([E, F, E, E, E, E, T, E, T, E, F, E, E, T, E, E, F], [F, E, E, E, E, E, T, E, T, E, F, E, E, T, E, E, F]), ([E, F, E, E, E, E, T, T, E, E, F, E, E, E, T, E, F], [F, E, E, E, E, E, T, T, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_517 (And.intro z_752 trivial))

theorem z_2477 : le (tf [E, E, F, E, E, E, T, T, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, E, E, F, E, T, E, E, E, F] [([E, E, F, E, E, E, T, E, T, E, F, E, T, E, E, E, F], [E, F, E, E, E, E, T, E, T, E, F, E, T, E, E, E, F]), ([E, E, F, E, E, E, T, T, E, E, F, E, E, T, E, E, F], [E, F, E, E, E, E, T, T, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2473 (And.intro z_2476 trivial))

theorem z_2478 : le (tf [E, E, E, F, E, E, T, T, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, E, E, F, T, E, E, E, E, F] [([E, E, E, F, E, E, T, E, T, E, F, T, E, E, E, E, F], [E, E, F, E, E, E, T, E, T, E, F, T, E, E, E, E, F]), ([E, E, E, F, E, E, T, T, E, E, F, E, T, E, E, E, F], [E, E, F, E, E, E, T, T, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2474 (And.intro z_2477 trivial))

theorem z_2479 : le (tf [E, E, E, E, F, E, T, T, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, E, T, F, E, E, E, E, E, F] [([E, E, E, E, F, E, T, E, T, T, F, E, E, E, E, E, F], [E, E, E, F, E, E, T, E, T, T, F, E, E, E, E, E, F]), ([E, E, E, E, F, E, T, T, E, E, F, T, E, E, E, E, F], [E, E, E, F, E, E, T, T, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2475 (And.intro z_2478 trivial))

theorem z_2480 : le (tf [E, E, E, F, T, E, E, E, T, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, T, T, F, E, E, E, E, E, F] [([E, E, E, F, E, T, E, E, T, T, F, E, E, E, E, E, F], [E, E, F, E, E, T, E, E, T, T, F, E, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, E, F, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1431 (And.intro z_2364 trivial))

theorem z_2481 : le (tf [E, E, E, F, T, E, E, T, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, E, F, T, E, E, E, E, F] [([E, E, E, F, E, T, E, T, E, E, F, T, E, E, E, E, F], [E, E, F, E, E, T, E, T, E, E, F, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, E, F, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, T, E, F, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, T, E, E, F, E, T, E, E, E, F], [E, E, F, E, T, E, E, T, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1146 (And.intro z_2364 (And.intro z_1967 trivial)))

theorem z_2482 : le (tf [E, E, E, E, T, F, E, T, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, E, T, F, E, E, E, E, E, F] [([E, E, E, E, E, F, T, T, E, T, F, E, E, E, E, E, F], [E, E, E, E, F, E, T, T, E, T, F, E, E, E, E, E, F]), ([E, E, E, E, T, F, E, E, T, T, F, E, E, E, E, E, F], [E, E, E, F, T, E, E, E, T, T, F, E, E, E, E, E, F]), ([E, E, E, E, T, F, E, T, E, E, F, T, E, E, E, E, F], [E, E, E, F, T, E, E, T, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2479 (And.intro z_2480 (And.intro z_2481 trivial)))

theorem z_2483 : le (tf [F, E, E, E, E, E, E, F, T, E, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, E, T, E, T, E, E, E, F] [([F, E, E, E, E, E, E, F, E, T, T, E, T, E, E, E, F], [F, E, E, E, E, E, F, E, E, T, T, E, T, E, E, E, F]), ([F, E, E, E, E, E, E, F, T, E, E, T, T, E, E, E, F], [F, E, E, E, E, E, F, E, T, E, E, T, T, E, E, E, F]), ([F, E, E, E, E, E, E, F, T, E, T, E, E, T, E, E, F], [F, E, E, E, E, E, F, E, T, E, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_75 (And.intro z_732 (And.intro z_736 trivial)))

theorem z_2484 : le (tf [F, E, E, E, E, E, E, E, T, F, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, E, T, F, T, T, E, E, E, E, F] [([F, E, E, E, E, E, E, E, T, F, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, F, T, E, T, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2483 trivial)

theorem z_2485 : le (tf [F, E, E, E, E, E, F, E, E, E, T, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, E, T, T, T, E, E, E, F] [([F, E, E, E, E, E, F, E, E, E, T, T, E, T, E, E, F], [F, E, E, E, E, F, E, E, E, E, T, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_449 trivial)

theorem z_2486 : le (tf [F, E, E, E, E, E, E, F, E, T, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, E, T, E, T, T, E, E, E, F] [([F, E, E, E, E, E, E, F, E, E, T, T, T, E, E, E, F], [F, E, E, E, E, E, F, E, E, E, T, T, T, E, E, E, F]), ([F, E, E, E, E, E, E, F, E, T, E, T, E, T, E, E, F], [F, E, E, E, E, E, F, E, E, T, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2485 (And.intro z_454 trivial))

theorem z_2487 : le (tf [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F] [([F, E, E, E, E, E, E, E, F, T, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, F, E, T, E, T, T, E, E, E, F]), ([F, E, E, E, E, E, E, T, F, E, E, T, E, T, E, E, F], [F, E, E, E, E, E, F, T, E, E, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2486 (And.intro z_461 trivial))

theorem z_2488 : le (tf [F, E, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F] [([F, E, E, E, E, E, E, E, T, F, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, F, T, E, T, E, T, E, E, E, F]), ([F, E, E, E, E, E, E, T, E, F, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F]), ([F, E, E, E, E, E, E, T, E, F, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2483 (And.intro z_2487 (And.intro z_464 trivial)))

theorem z_2489 : le (tf [E, F, E, E, E, E, E, T, E, F, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, E, F, T, T, E, E, E, E, F] [([E, F, E, E, E, E, E, E, T, F, T, T, E, E, E, E, F], [F, E, E, E, E, E, E, E, T, F, T, T, E, E, E, E, F]), ([E, F, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2484 (And.intro z_2488 trivial))

theorem z_2490 : le (tf [E, F, E, E, E, E, E, T, T, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, T, F, E, E, T, E, E, E, F] [([E, F, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F]), ([E, F, E, E, E, E, E, T, T, F, E, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, T, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2488 (And.intro z_473 trivial))

theorem z_2491 : le (tf [E, E, F, E, E, E, E, T, T, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, T, F, E, T, E, E, E, E, F] [([E, E, F, E, E, E, E, T, E, F, T, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, E, F, T, T, E, E, E, E, F]), ([E, E, F, E, E, E, E, T, T, F, E, E, T, E, E, E, F], [E, F, E, E, E, E, E, T, T, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2489 (And.intro z_2490 trivial))

theorem z_2492 : le (tf [F, E, E, E, E, E, T, E, E, F, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, E, F, E, T, T, E, E, E, F] [([F, E, E, E, E, E, E, T, E, F, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F]), ([F, E, E, E, E, E, T, E, E, F, E, T, E, T, E, E, F], [F, E, E, E, E, E, T, E, E, F, E, T, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2487 (And.intro z_362 trivial))

theorem z_2493 : le (tf [F, E, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F] [([F, E, E, E, E, E, E, T, E, F, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F]), ([F, E, E, E, E, E, T, E, E, F, E, T, E, T, E, E, F], [F, E, E, E, E, E, T, E, E, F, E, T, E, T, E, F, E]), ([F, E, E, E, E, E, T, E, E, F, T, E, E, E, T, E, F], [F, E, E, E, E, E, T, E, F, E, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_464 (And.intro z_362 (And.intro z_484 trivial)))

theorem z_2494 : le (tf [E, F, E, E, E, E, T, E, E, F, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, E, F, T, E, T, E, E, E, F] [([E, F, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, T, E, F, T, E, T, E, E, E, F]), ([E, F, E, E, E, E, T, E, E, F, E, T, T, E, E, E, F], [F, E, E, E, E, E, T, E, E, F, E, T, T, E, E, E, F]), ([E, F, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F], [F, E, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2488 (And.intro z_2492 (And.intro z_2493 trivial)))

theorem z_2495 : le (tf [E, E, F, E, E, E, T, E, E, F, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, E, F, T, T, E, E, E, E, F] [([E, E, F, E, E, E, E, T, E, F, T, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, E, F, T, T, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, E, F, T, E, T, E, E, E, F], [E, F, E, E, E, E, T, E, E, F, T, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2489 (And.intro z_2494 trivial))

theorem z_2496 : le (tf [E, F, E, E, E, E, T, E, T, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, T, F, E, E, E, T, E, E, F] [([E, F, E, E, E, E, E, T, T, F, E, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, T, F, E, E, E, T, E, E, F]), ([E, F, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F], [F, E, E, E, E, E, T, E, E, F, T, E, E, T, E, E, F]), ([E, F, E, E, E, E, T, E, T, F, E, E, E, E, T, E, F], [F, E, E, E, E, E, T, E, T, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_473 (And.intro z_2493 (And.intro z_516 trivial)))

theorem z_2497 : le (tf [E, E, F, E, E, E, T, E, T, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, T, F, E, E, T, E, E, E, F] [([E, E, F, E, E, E, E, T, T, F, E, E, T, E, E, E, F], [E, F, E, E, E, E, E, T, T, F, E, E, T, E, E, E, F]), ([E, E, F, E, E, E, T, E, E, F, T, E, T, E, E, E, F], [E, F, E, E, E, E, T, E, E, F, T, E, T, E, E, E, F]), ([E, E, F, E, E, E, T, E, T, F, E, E, E, T, E, E, F], [E, F, E, E, E, E, T, E, T, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2490 (And.intro z_2494 (And.intro z_2496 trivial)))

theorem z_2498 : le (tf [E, E, E, F, E, E, T, E, T, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, T, F, E, T, E, E, E, E, F] [([E, E, E, F, E, E, E, T, T, F, E, T, E, E, E, E, F], [E, E, F, E, E, E, E, T, T, F, E, T, E, E, E, E, F]), ([E, E, E, F, E, E, T, E, E, F, T, T, E, E, E, E, F], [E, E, F, E, E, E, T, E, E, F, T, T, E, E, E, E, F]), ([E, E, E, F, E, E, T, E, T, F, E, E, T, E, E, E, F], [E, E, F, E, E, E, T, E, T, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2491 (And.intro z_2495 (And.intro z_2497 trivial)))

theorem z_2499 : le (tf [E, F, E, E, E, E, T, T, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, E, F, E, E, E, E, T, E, F] [([E, F, E, E, E, E, T, E, T, F, E, E, E, E, T, E, F], [F, E, E, E, E, E, T, E, T, F, E, E, E, E, T, E, F]), ([E, F, E, E, E, E, T, T, E, F, E, E, E, E, E, T, F], [F, E, E, E, E, E, T, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_516 (And.intro z_751 trivial))

theorem z_2500 : le (tf [E, E, F, E, E, E, T, T, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, E, F, E, E, E, T, E, E, F] [([E, E, F, E, E, E, T, E, T, F, E, E, E, T, E, E, F], [E, F, E, E, E, E, T, E, T, F, E, E, E, T, E, E, F]), ([E, E, F, E, E, E, T, T, E, F, E, E, E, E, T, E, F], [E, F, E, E, E, E, T, T, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2496 (And.intro z_2499 trivial))

theorem z_2501 : le (tf [E, E, E, F, E, E, T, T, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, E, F, E, E, T, E, E, E, F] [([E, E, E, F, E, E, T, E, T, F, E, E, T, E, E, E, F], [E, E, F, E, E, E, T, E, T, F, E, E, T, E, E, E, F]), ([E, E, E, F, E, E, T, T, E, F, E, E, E, T, E, E, F], [E, E, F, E, E, E, T, T, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2497 (And.intro z_2500 trivial))

theorem z_2502 : le (tf [E, E, E, E, F, E, T, T, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, E, F, E, T, E, E, E, E, F] [([E, E, E, E, F, E, T, E, T, F, E, T, E, E, E, E, F], [E, E, E, F, E, E, T, E, T, F, E, T, E, E, E, E, F]), ([E, E, E, E, F, E, T, T, E, F, E, E, T, E, E, E, F], [E, E, E, F, E, E, T, T, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2498 (And.intro z_2501 trivial))

theorem z_2503 : le (tf [F, E, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F] [([F, E, E, E, E, T, E, E, E, F, E, T, T, E, E, E, F], [F, E, E, E, E, T, E, E, F, E, E, T, T, E, E, E, F]), ([F, E, E, E, T, E, E, E, E, F, E, T, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, E, T, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_770 (And.intro z_1034 trivial))

theorem z_2504 : le (tf [E, F, E, E, T, E, E, E, E, F, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, E, F, T, E, T, E, E, E, F] [([E, F, E, E, E, T, E, E, E, F, T, E, T, E, E, E, F], [F, E, E, E, E, T, E, E, E, F, T, E, T, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F], [F, E, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F]), ([E, F, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_778 (And.intro z_2503 (And.intro z_2316 trivial)))

theorem z_2505 : le (tf [E, E, F, E, T, E, E, E, E, F, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, E, F, T, T, E, E, E, E, F] [([E, E, F, E, E, T, E, E, E, F, T, T, E, E, E, E, F], [E, F, E, E, E, T, E, E, E, F, T, T, E, E, E, E, F]), ([E, E, F, E, T, E, E, E, E, F, T, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, E, F, T, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1156 (And.intro z_2504 trivial))

theorem z_2506 : le (tf [E, E, F, E, T, E, E, E, T, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, T, F, E, E, T, E, E, E, F] [([E, E, F, E, E, T, E, E, T, F, E, E, T, E, E, E, F], [E, F, E, E, E, T, E, E, T, F, E, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, E, E, F, T, E, T, E, E, E, F], [E, F, E, E, T, E, E, E, E, F, T, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, E, T, F, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, E, T, F, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1157 (And.intro z_2504 (And.intro z_1873 trivial)))

theorem z_2507 : le (tf [E, E, E, F, T, E, E, E, T, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, T, F, E, T, E, E, E, E, F] [([E, E, E, F, E, T, E, E, T, F, E, T, E, E, E, E, F], [E, E, F, E, E, T, E, E, T, F, E, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, E, F, T, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, E, F, T, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, F, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, E, T, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1158 (And.intro z_2505 (And.intro z_2506 trivial)))

theorem z_2508 : le (tf [E, E, E, F, T, E, E, T, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, F, E, E, T, E, E, E, F] [([E, E, E, F, E, T, E, T, E, F, E, E, T, E, E, E, F], [E, E, F, E, E, T, E, T, E, F, E, E, T, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, F, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, E, T, F, E, E, T, E, E, E, F]), ([E, E, E, F, T, E, E, T, E, F, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, T, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1160 (And.intro z_2506 (And.intro z_1969 trivial)))

theorem z_2509 : le (tf [E, E, E, E, T, F, E, T, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, E, F, E, T, E, E, E, E, F] [([E, E, E, E, E, F, T, T, E, F, E, T, E, E, E, E, F], [E, E, E, E, F, E, T, T, E, F, E, T, E, E, E, E, F]), ([E, E, E, E, T, F, E, E, T, F, E, T, E, E, E, E, F], [E, E, E, F, T, E, E, E, T, F, E, T, E, E, E, E, F]), ([E, E, E, E, T, F, E, T, E, F, E, E, T, E, E, E, F], [E, E, E, F, T, E, E, T, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2502 (And.intro z_2507 (And.intro z_2508 trivial)))

theorem z_2510 : le (tf [F, E, E, E, E, E, E, E, F, T, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, E, F, T, T, E, T, E, E, E, F] [([F, E, E, E, E, E, E, E, F, T, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, F, E, T, E, T, T, E, E, E, F]), ([F, E, E, E, E, E, E, E, F, T, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, F, E, T, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2486 (And.intro z_456 trivial))

theorem z_2511 : le (tf [E, F, E, E, E, E, E, T, F, E, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, E, T, E, T, E, E, E, F] [([E, F, E, E, E, E, E, E, F, T, T, E, T, E, E, E, F], [F, E, E, E, E, E, E, E, F, T, T, E, T, E, E, E, F]), ([E, F, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F]), ([E, F, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2510 (And.intro z_2487 (And.intro z_464 trivial)))

theorem z_2512 : le (tf [F, E, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F] [([F, E, E, E, E, E, E, T, F, E, T, E, E, E, T, E, F], [F, E, E, E, E, E, F, T, E, E, T, E, E, E, T, E, F]), ([F, E, E, E, E, E, E, T, F, T, E, E, E, E, E, T, F], [F, E, E, E, E, E, E, T, F, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_463 (And.intro z_336 trivial))

theorem z_2513 : le (tf [E, F, E, E, E, E, E, T, F, T, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, T, E, E, E, T, E, E, F] [([E, F, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F]), ([E, F, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F], [F, E, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_464 (And.intro z_2512 trivial))

theorem z_2514 : le (tf [E, E, F, E, E, E, E, T, F, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, E, E, T, E, E, E, F] [([E, E, F, E, E, E, E, T, F, E, T, E, T, E, E, E, F], [E, F, E, E, E, E, E, T, F, E, T, E, T, E, E, E, F]), ([E, E, F, E, E, E, E, T, F, T, E, E, E, T, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2511 (And.intro z_2513 trivial))

theorem z_2515 : le (tf [F, E, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F] [([F, E, E, E, E, E, E, T, F, E, E, T, E, T, E, E, F], [F, E, E, E, E, E, F, T, E, E, E, T, E, T, E, E, F]), ([F, E, E, E, E, E, T, E, F, E, E, E, T, T, E, E, F], [F, E, E, E, E, E, T, E, F, E, E, E, T, T, E, F, E]), ([F, E, E, E, E, E, T, E, F, E, E, T, E, E, T, E, F], [F, E, E, E, E, E, T, E, F, E, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_461 (And.intro z_347 (And.intro z_361 trivial)))

theorem z_2516 : le (tf [E, F, E, E, E, E, T, E, F, E, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, E, T, T, E, E, E, F] [([E, F, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, E, T, T, E, E, E, F]), ([E, F, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F], [F, E, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2487 (And.intro z_2515 trivial))

theorem z_2517 : le (tf [E, F, E, E, E, E, T, E, F, E, T, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, T, E, E, T, E, E, F] [([E, F, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, E, E, T, E, E, F]), ([E, F, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F], [F, E, E, E, E, E, T, E, F, E, E, T, E, T, E, E, F]), ([E, F, E, E, E, E, T, E, F, E, T, E, E, E, T, E, F], [F, E, E, E, E, E, T, E, F, E, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_464 (And.intro z_2515 (And.intro z_484 trivial)))

theorem z_2518 : le (tf [E, E, F, E, E, E, T, E, F, E, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, E, T, E, T, E, E, E, F] [([E, E, F, E, E, E, E, T, F, E, T, E, T, E, E, E, F], [E, F, E, E, E, E, E, T, F, E, T, E, T, E, E, E, F]), ([E, E, F, E, E, E, T, E, F, E, E, T, T, E, E, E, F], [E, F, E, E, E, E, T, E, F, E, E, T, T, E, E, E, F]), ([E, E, F, E, E, E, T, E, F, E, T, E, E, T, E, E, F], [E, F, E, E, E, E, T, E, F, E, T, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2511 (And.intro z_2516 (And.intro z_2517 trivial)))

theorem z_2519 : le (tf [F, E, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F] [([F, E, E, E, E, E, E, T, F, T, E, E, E, E, E, T, F], [F, E, E, E, E, E, E, T, F, T, E, E, E, E, F, T, E]), ([F, E, E, E, E, E, T, E, F, E, T, E, E, E, E, T, F], [F, E, E, E, E, E, T, F, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_336 (And.intro z_483 trivial))

theorem z_2520 : le (tf [E, F, E, E, E, E, T, E, F, T, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, T, E, E, E, E, T, E, F] [([E, F, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F], [F, E, E, E, E, E, E, T, F, T, E, E, E, E, T, E, F]), ([E, F, E, E, E, E, T, E, F, E, T, E, E, E, T, E, F], [F, E, E, E, E, E, T, E, F, E, T, E, E, E, T, E, F]), ([E, F, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F], [F, E, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2512 (And.intro z_484 (And.intro z_2519 trivial)))

theorem z_2521 : le (tf [E, E, F, E, E, E, T, E, F, T, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, E, E, E, T, E, E, F] [([E, E, F, E, E, E, E, T, F, T, E, E, E, T, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, E, E, T, E, E, F]), ([E, E, F, E, E, E, T, E, F, E, T, E, E, T, E, E, F], [E, F, E, E, E, E, T, E, F, E, T, E, E, T, E, E, F]), ([E, E, F, E, E, E, T, E, F, T, E, E, E, E, T, E, F], [E, F, E, E, E, E, T, E, F, T, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2513 (And.intro z_2517 (And.intro z_2520 trivial)))

theorem z_2522 : le (tf [E, E, E, F, E, E, T, E, F, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, E, E, T, E, E, E, F] [([E, E, E, F, E, E, E, T, F, T, E, E, T, E, E, E, F], [E, E, F, E, E, E, E, T, F, T, E, E, T, E, E, E, F]), ([E, E, E, F, E, E, T, E, F, E, T, E, T, E, E, E, F], [E, E, F, E, E, E, T, E, F, E, T, E, T, E, E, E, F]), ([E, E, E, F, E, E, T, E, F, T, E, E, E, T, E, E, F], [E, E, F, E, E, E, T, E, F, T, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2514 (And.intro z_2518 (And.intro z_2521 trivial)))

theorem z_2523 : le (tf [E, F, E, E, E, E, T, T, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, F, E, E, E, E, E, E, T, F] [([E, F, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F], [F, E, E, E, E, E, T, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2519 trivial)

theorem z_2524 : le (tf [E, E, F, E, E, E, T, T, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, F, E, E, E, E, E, T, E, F] [([E, E, F, E, E, E, T, E, F, T, E, E, E, E, T, E, F], [E, F, E, E, E, E, T, E, F, T, E, E, E, E, T, E, F]), ([E, E, F, E, E, E, T, T, F, E, E, E, E, E, E, T, F], [E, F, E, E, E, E, T, T, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2520 (And.intro z_2523 trivial))

theorem z_2525 : le (tf [E, E, E, F, E, E, T, T, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, E, E, E, T, E, E, F] [([E, E, E, F, E, E, T, E, F, T, E, E, E, T, E, E, F], [E, E, F, E, E, E, T, E, F, T, E, E, E, T, E, E, F]), ([E, E, E, F, E, E, T, T, F, E, E, E, E, E, T, E, F], [E, E, F, E, E, E, T, T, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2521 (And.intro z_2524 trivial))

theorem z_2526 : le (tf [E, E, E, E, F, E, T, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, E, E, T, E, E, E, F] [([E, E, E, E, F, E, T, E, F, T, E, E, T, E, E, E, F], [E, E, E, F, E, E, T, E, F, T, E, E, T, E, E, E, F]), ([E, E, E, E, F, E, T, T, F, E, E, E, E, T, E, E, F], [E, E, E, F, E, E, T, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2522 (And.intro z_2525 trivial))

theorem z_2527 : le (tf [E, F, E, E, T, E, E, E, F, E, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, F, E, E, T, T, E, E, E, F] [([E, F, E, E, E, T, E, E, F, E, E, T, T, E, E, E, F], [F, E, E, E, E, T, E, E, F, E, E, T, T, E, E, E, F]), ([E, F, E, E, T, E, E, E, F, E, E, T, E, T, E, E, F], [E, F, E, E, T, E, E, E, F, E, E, T, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_770 (And.intro z_1876 trivial))

theorem z_2528 : le (tf [E, E, F, E, T, E, E, E, F, E, T, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, E, T, E, T, E, E, E, F] [([E, E, F, E, E, T, E, E, F, E, T, E, T, E, E, E, F], [E, F, E, E, E, T, E, E, F, E, T, E, T, E, E, E, F]), ([E, E, F, E, T, E, E, E, F, E, E, T, T, E, E, E, F], [E, F, E, E, T, E, E, E, F, E, E, T, T, E, E, E, F]), ([E, E, F, E, T, E, E, E, F, E, T, E, E, T, E, E, F], [E, E, F, E, T, E, E, E, F, E, T, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1301 (And.intro z_2527 (And.intro z_1878 trivial)))

theorem z_2529 : le (tf [E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, E, F] [([E, E, F, E, E, T, E, E, F, T, E, E, E, T, E, E, F], [E, F, E, E, E, T, E, E, F, T, E, E, E, T, E, E, F]), ([E, E, F, E, T, E, E, E, F, E, T, E, E, T, E, E, F], [E, E, F, E, T, E, E, E, F, E, T, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, E, F, T, E, E, E, E, T, E, F], [E, F, E, E, T, E, E, E, F, T, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1302 (And.intro z_1878 (And.intro z_1970 trivial)))

theorem z_2530 : le (tf [E, E, E, F, T, E, E, E, F, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, F, T, E, E, T, E, E, E, F] [([E, E, E, F, E, T, E, E, F, T, E, E, T, E, E, E, F], [E, E, F, E, E, T, E, E, F, T, E, E, T, E, E, E, F]), ([E, E, E, F, T, E, E, E, F, E, T, E, T, E, E, E, F], [E, E, F, E, T, E, E, E, F, E, T, E, T, E, E, E, F]), ([E, E, E, F, T, E, E, E, F, T, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1303 (And.intro z_2528 (And.intro z_2529 trivial)))

theorem z_2531 : le (tf [E, E, E, F, T, E, E, T, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, F, E, E, E, E, T, E, E, F] [([E, E, E, F, E, T, E, T, F, E, E, E, E, T, E, E, F], [E, E, F, E, E, T, E, T, F, E, E, E, E, T, E, E, F]), ([E, E, E, F, T, E, E, E, F, T, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, E, F, T, E, E, E, T, E, E, F]), ([E, E, E, F, T, E, E, T, F, E, E, E, E, E, T, E, F], [E, E, F, E, T, E, E, T, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1305 (And.intro z_2529 (And.intro z_1972 trivial)))

theorem z_2532 : le (tf [E, E, E, E, T, F, E, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, E, E, T, E, E, E, F] [([E, E, E, E, E, F, T, T, F, E, E, E, T, E, E, E, F], [E, E, E, E, F, E, T, T, F, E, E, E, T, E, E, E, F]), ([E, E, E, E, T, F, E, E, F, T, E, E, T, E, E, E, F], [E, E, E, F, T, E, E, E, F, T, E, E, T, E, E, E, F]), ([E, E, E, E, T, F, E, T, F, E, E, E, E, T, E, E, F], [E, E, E, F, T, E, E, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2526 (And.intro z_2530 (And.intro z_2531 trivial)))

theorem z_2533 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2534 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, E, E, T, F, E] [([E, E, E, E, T, T, F, F, E, E, E, E, E, E, E, F, T], [E, E, E, E, T, T, F, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2533 trivial)

theorem z_2535 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, E, T, E, E, F] [([E, E, E, E, T, T, F, F, E, E, E, E, E, E, T, E, F], [E, E, E, E, T, T, F, F, E, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2534 trivial)

theorem z_2536 : le (tf [E, E, E, E, T, T, F, E, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, F, E, E, E, T, E, E, E, F] [([E, E, E, E, T, E, F, T, F, E, E, E, T, E, E, E, F], [E, E, E, E, T, F, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, E, E, T, T, F, E, F, E, E, E, E, T, E, E, F], [E, E, E, E, T, T, F, F, E, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2532 (And.intro z_2535 trivial))

theorem z_2537 : le (tf [E, E, E, E, T, T, F, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, E, F, E, T, E, E, E, E, F] [([E, E, E, E, T, E, F, T, E, F, E, T, E, E, E, E, F], [E, E, E, E, T, F, E, T, E, F, E, T, E, E, E, E, F]), ([E, E, E, E, T, T, F, E, E, F, E, E, T, E, E, E, F], [E, E, E, E, T, T, F, E, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2509 (And.intro z_2536 trivial))

theorem z_2538 : le (tf [E, E, E, E, T, T, F, E, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, E, T, F, E, E, E, E, E, F] [([E, E, E, E, T, E, F, T, E, T, F, E, E, E, E, E, F], [E, E, E, E, T, F, E, T, E, T, F, E, E, E, E, E, F]), ([E, E, E, E, T, T, F, E, E, E, F, T, E, E, E, E, F], [E, E, E, E, T, T, F, E, E, F, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2482 (And.intro z_2537 trivial))

theorem z_2539 : le (tf [E, E, E, E, T, T, F, E, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, T, E, E, F, E, E, E, E, F] [([E, E, E, E, T, E, F, T, T, E, E, F, E, E, E, E, F], [E, E, E, E, T, F, E, T, T, E, E, F, E, E, E, E, F]), ([E, E, E, E, T, T, F, E, E, T, E, F, E, E, E, E, F], [E, E, E, E, T, T, F, E, E, T, F, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2468 (And.intro z_2538 trivial))

theorem z_2540 : le (tf [E, E, E, E, T, T, T, F, E, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, T, F, E, E, E, F, E, E, E, E, F] [([E, E, E, E, T, T, E, F, T, E, E, F, E, E, E, E, F], [E, E, E, E, T, T, F, E, T, E, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2539 trivial)

theorem z_2541 : le (tf [E, E, E, T, E, F, E, T, T, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, F, E, T, T, E, E, E, F, E, E, E, F] [([E, E, E, E, T, F, E, T, T, E, E, E, F, E, E, E, F], [E, E, E, E, T, F, E, T, T, E, E, F, E, E, E, E, F]), ([E, E, E, T, E, F, E, T, E, T, E, E, F, E, E, E, F], [E, E, E, T, F, E, E, T, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2468 (And.intro z_1135 trivial))

theorem z_2542 : le (tf [E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, E, F] [([E, F, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F], [F, E, E, E, T, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, F, E, T, E, E, T, E, E, E, F, E, E, E, T, E, F], [E, F, E, T, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([E, F, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2233 (And.intro z_1372 (And.intro z_2409 trivial)))

theorem z_2543 : le (tf [E, E, F, T, E, T, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, E, E, E, E, F, E, E, T, E, E, F] [([E, E, F, E, T, T, E, E, E, E, F, E, E, T, E, E, F], [E, F, E, E, T, T, E, E, E, E, F, E, E, T, E, E, F]), ([E, E, F, T, E, E, T, E, E, E, F, E, E, T, E, E, F], [E, E, F, T, E, E, T, E, E, F, E, E, E, T, E, E, F]), ([E, E, F, T, E, T, E, E, E, E, F, E, E, E, T, E, F], [E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2234 (And.intro z_1373 (And.intro z_2542 trivial)))

theorem z_2544 : le (tf [E, E, E, T, F, T, E, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, E, E, E, F, E, T, E, E, E, F] [([E, E, E, T, F, E, T, E, E, E, F, E, T, E, E, E, F], [E, E, E, T, F, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, E, E, T, F, T, E, E, E, E, F, E, E, T, E, E, F], [E, E, F, T, E, T, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1374 (And.intro z_2543 trivial))

theorem z_2545 : le (tf [E, E, E, T, F, T, E, E, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, E, E, E, T, F, E, E, E, E, F] [([E, E, E, T, F, E, T, E, E, E, T, F, E, E, E, E, F], [E, E, E, T, F, E, T, E, E, F, T, E, E, E, E, E, F]), ([E, E, E, T, F, T, E, E, E, E, E, F, T, E, E, E, F], [E, E, E, T, F, T, E, E, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1774 (And.intro z_2544 trivial))

theorem z_2546 : le (tf [E, E, E, T, F, T, E, E, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, E, E, T, E, E, F, E, E, E, F] [([E, E, E, T, F, E, T, E, E, T, E, E, F, E, E, E, F], [E, E, E, T, F, E, T, E, E, T, E, F, E, E, E, E, F]), ([E, E, E, T, F, T, E, E, E, E, T, E, F, E, E, E, F], [E, E, E, T, F, T, E, E, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1775 (And.intro z_2545 trivial))

theorem z_2547 : le (tf [E, E, E, T, E, T, F, E, T, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, E, T, E, E, E, F, E, E, E, F] [([E, E, E, E, T, T, F, E, T, E, E, E, F, E, E, E, F], [E, E, E, E, T, T, F, E, T, E, E, F, E, E, E, E, F]), ([E, E, E, T, E, E, F, T, T, E, E, E, F, E, E, E, F], [E, E, E, T, E, F, E, T, T, E, E, E, F, E, E, E, F]), ([E, E, E, T, E, T, F, E, E, T, E, E, F, E, E, E, F], [E, E, E, T, F, T, E, E, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2539 (And.intro z_2541 (And.intro z_2546 trivial)))

theorem z_2548 : le (tf [E, E, E, T, E, T, T, F, E, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, T, F, E, E, E, E, F, E, E, E, F] [([E, E, E, E, T, T, T, F, E, E, E, E, F, E, E, E, F], [E, E, E, E, T, T, T, F, E, E, E, F, E, E, E, E, F]), ([E, E, E, T, E, T, E, F, T, E, E, E, F, E, E, E, F], [E, E, E, T, E, T, F, E, T, E, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2540 (And.intro z_2547 trivial))

theorem z_2549 : le (tf [E, E, T, E, F, E, E, T, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, T, E, T, E, E, E, F, E, E, F] [([E, E, E, T, F, E, E, T, E, T, E, E, E, F, E, E, F], [E, E, E, T, F, E, E, T, E, T, E, E, F, E, E, E, F]), ([E, E, T, E, F, E, E, E, T, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, E, E, T, T, E, E, E, F, E, E, F]), ([E, E, T, E, F, E, E, T, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1135 (And.intro z_2372 (And.intro z_2385 trivial)))

theorem z_2550 : le (tf [E, E, T, E, E, F, E, T, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, F, E, T, T, E, E, E, E, F, E, E, F] [([E, E, E, T, E, F, E, T, T, E, E, E, E, F, E, E, F], [E, E, E, T, F, E, E, T, T, E, E, E, E, F, E, E, F]), ([E, E, T, E, E, F, E, T, E, T, E, E, E, F, E, E, F], [E, E, T, E, F, E, E, T, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1136 (And.intro z_2549 trivial))

theorem z_2551 : le (tf [E, E, T, E, F, T, E, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, T, E, E, E, T, E, E, E, F, E, E, F] [([E, E, E, T, F, T, E, E, E, T, E, E, E, F, E, E, F], [E, E, E, T, F, T, E, E, E, T, E, E, F, E, E, E, F]), ([E, E, T, E, F, E, T, E, E, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F]), ([E, E, T, E, F, T, E, E, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2546 (And.intro z_2223 (And.intro z_2415 trivial)))

theorem z_2552 : le (tf [E, E, T, E, E, T, F, E, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, E, T, E, E, E, E, F, E, E, F] [([E, E, E, T, E, T, F, E, T, E, E, E, E, F, E, E, F], [E, E, E, T, E, T, F, E, T, E, E, E, F, E, E, E, F]), ([E, E, T, E, E, E, F, T, T, E, E, E, E, F, E, E, F], [E, E, T, E, E, F, E, T, T, E, E, E, E, F, E, E, F]), ([E, E, T, E, E, T, F, E, E, T, E, E, E, F, E, E, F], [E, E, T, E, F, T, E, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2547 (And.intro z_2550 (And.intro z_2551 trivial)))

theorem z_2553 : le (tf [E, E, T, E, E, T, T, F, E, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, T, F, E, E, E, E, E, F, E, E, F] [([E, E, E, T, E, T, T, F, E, E, E, E, E, F, E, E, F], [E, E, E, T, E, T, T, F, E, E, E, E, F, E, E, E, F]), ([E, E, T, E, E, T, E, F, T, E, E, E, E, F, E, E, F], [E, E, T, E, E, T, F, E, T, E, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2548 (And.intro z_2552 trivial))

theorem z_2554 : le (tf [E, F, E, T, E, E, E, E, E, F, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, E, F, E, T, T, E, E, E, F] [([E, F, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F], [F, E, E, E, T, E, E, E, E, F, E, T, T, E, E, E, F]), ([E, F, E, T, E, E, E, E, E, F, E, T, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2503 (And.intro z_1092 trivial))

theorem z_2555 : le (tf [E, F, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E] [([E, F, E, E, T, E, E, E, F, E, E, E, T, F, T, E, E], [F, E, E, E, T, E, E, E, F, E, E, E, T, F, T, E, E]), ([E, F, E, T, E, E, E, E, F, E, E, E, T, F, E, T, E], [F, E, E, T, E, E, E, E, F, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1028 (And.intro z_1087 trivial))

theorem z_2556 : le (tf [E, F, E, T, E, E, E, E, F, E, E, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, F, E, E, E, T, T, E, F, E] [([E, F, E, E, T, E, E, E, F, E, E, E, T, T, E, F, E], [F, E, E, E, T, E, E, E, F, E, E, E, T, T, E, F, E]), ([E, F, E, T, E, E, E, E, F, E, E, E, T, E, T, F, E], [E, F, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1029 (And.intro z_2555 trivial))

theorem z_2557 : le (tf [E, F, E, T, E, E, E, E, F, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, F, E, E, T, E, E, T, F, E] [([E, F, E, E, T, E, E, E, F, E, E, T, E, E, T, F, E], [F, E, E, E, T, E, E, E, F, E, E, T, E, E, T, F, E]), ([E, F, E, T, E, E, E, E, F, E, E, E, T, E, T, F, E], [E, F, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([E, F, E, T, E, E, E, E, F, E, E, T, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1033 (And.intro z_2555 (And.intro z_1090 trivial)))

theorem z_2558 : le (tf [E, F, E, T, E, E, E, E, F, E, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, F, E, E, T, E, T, E, E, F] [([E, F, E, E, T, E, E, E, F, E, E, T, E, T, E, E, F], [E, F, E, E, T, E, E, E, F, E, E, T, E, T, E, F, E]), ([E, F, E, T, E, E, E, E, F, E, E, E, T, T, E, E, F], [E, F, E, T, E, E, E, E, F, E, E, E, T, T, E, F, E]), ([E, F, E, T, E, E, E, E, F, E, E, T, E, E, T, E, F], [E, F, E, T, E, E, E, E, F, E, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1876 (And.intro z_2556 (And.intro z_2557 trivial)))

theorem z_2559 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T] [([F, E, T, E, E, F, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1821 trivial)

theorem z_2560 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T] [([F, E, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, F, E, T, E, T]), ([F, T, E, E, E, E, F, E, E, E, E, E, E, F, E, T, T], [F, T, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1822 (And.intro z_2559 trivial))

theorem z_2561 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, E, F, T, T, E] [([F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, F, E, T, T, E]), ([F, T, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T], [F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1823 (And.intro z_2560 trivial))

theorem z_2562 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T] [([F, E, T, E, E, E, E, F, E, E, E, E, T, F, E, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, T, F, E, E, T]), ([F, T, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T], [F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1904 (And.intro z_2560 trivial))

theorem z_2563 : le (tf [F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E] [([F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, T, F, E, T, E]), ([F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, T, E], [F, T, E, E, E, E, E, F, E, E, E, E, E, F, T, T, E]), ([F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T], [F, T, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1905 (And.intro z_2561 (And.intro z_2562 trivial)))

theorem z_2564 : le (tf [E, T, F, E, E, E, E, E, F, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, E, E, T, F, T, E, E] [([E, E, F, T, E, E, E, E, F, E, E, E, T, F, T, E, E], [E, F, E, T, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([E, T, F, E, E, E, E, E, F, E, E, E, T, F, E, T, E], [F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2555 (And.intro z_2563 trivial))

theorem z_2565 : le (tf [E, T, F, E, E, E, E, E, F, E, E, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, E, E, T, T, E, F, E] [([E, E, F, T, E, E, E, E, F, E, E, E, T, T, E, F, E], [E, F, E, T, E, E, E, E, F, E, E, E, T, T, E, F, E]), ([E, T, F, E, E, E, E, E, F, E, E, E, T, E, T, F, E], [E, T, F, E, E, E, E, E, F, E, E, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2556 (And.intro z_2564 trivial))

theorem z_2566 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T] [([F, E, T, E, E, E, F, E, E, E, E, E, E, T, E, F, T], [F, E, T, E, E, F, E, E, E, E, E, E, E, T, E, F, T]), ([F, T, E, E, E, E, F, E, E, E, E, E, E, E, T, F, T], [F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1907 (And.intro z_2560 trivial))

theorem z_2567 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T] [([F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, F, T], [F, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, T]), ([F, T, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T], [F, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1908 (And.intro z_2566 trivial))

theorem z_2568 : le (tf [F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T] [([F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, E, F, T]), ([F, T, E, E, E, E, E, E, F, E, E, E, T, E, E, F, T], [F, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1909 (And.intro z_2567 trivial))

theorem z_2569 : le (tf [E, T, F, E, E, E, E, E, F, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, E, T, E, E, T, F, E] [([E, E, F, T, E, E, E, E, F, E, E, T, E, E, T, F, E], [E, F, E, T, E, E, E, E, F, E, E, T, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, F, E, E, E, T, E, T, F, E], [E, T, F, E, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([E, T, F, E, E, E, E, E, F, E, E, T, E, E, E, F, T], [F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2557 (And.intro z_2564 (And.intro z_2568 trivial)))

theorem z_2570 : le (tf [E, T, F, E, E, E, E, E, F, E, E, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, E, T, E, T, E, E, F] [([E, E, F, T, E, E, E, E, F, E, E, T, E, T, E, E, F], [E, F, E, T, E, E, E, E, F, E, E, T, E, T, E, E, F]), ([E, T, F, E, E, E, E, E, F, E, E, E, T, T, E, E, F], [E, T, F, E, E, E, E, E, F, E, E, E, T, T, E, F, E]), ([E, T, F, E, E, E, E, E, F, E, E, T, E, E, T, E, F], [E, T, F, E, E, E, E, E, F, E, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2558 (And.intro z_2565 (And.intro z_2569 trivial)))

theorem z_2571 : le (tf [E, T, F, E, E, E, E, E, E, F, E, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, F, E, T, T, E, E, E, F] [([E, E, F, T, E, E, E, E, E, F, E, T, T, E, E, E, F], [E, F, E, T, E, E, E, E, E, F, E, T, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, E, F, E, T, E, T, E, E, F], [E, T, F, E, E, E, E, E, F, E, E, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2554 (And.intro z_2570 trivial))

theorem z_2572 : le (tf [E, F, E, T, E, E, E, E, E, F, E, T, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, E, F, E, T, E, T, E, F, E] [([E, F, E, E, T, E, E, E, E, F, E, T, E, T, E, F, E], [F, E, E, E, T, E, E, E, E, F, E, T, E, T, E, F, E]), ([E, F, E, T, E, E, E, E, E, F, E, E, T, T, E, F, E], [F, E, E, T, E, E, E, E, E, F, E, E, T, T, E, F, E]), ([E, F, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1034 (And.intro z_1089 (And.intro z_1091 trivial)))

theorem z_2573 : le (tf [E, T, F, E, E, E, E, E, E, F, E, T, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, F, E, T, E, T, E, F, E] [([E, E, F, T, E, E, E, E, E, F, E, T, E, T, E, F, E], [E, F, E, T, E, E, E, E, E, F, E, T, E, T, E, F, E]), ([E, T, F, E, E, E, E, E, E, F, E, E, T, T, E, F, E], [E, T, F, E, E, E, E, E, F, E, E, E, T, T, E, F, E]), ([E, T, F, E, E, E, E, E, E, F, E, T, E, E, T, F, E], [E, T, F, E, E, E, E, E, F, E, E, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2572 (And.intro z_2565 (And.intro z_2569 trivial)))

theorem z_2574 : le (tf [F, E, E, T, E, E, E, F, E, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, F, E, E, T, E, E, E, E, F, T] [([F, E, E, E, T, E, E, F, E, E, T, E, E, E, E, F, T], [F, E, E, E, T, E, F, E, E, E, T, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, F, E, E, E, T, E, E, E, F, T], [F, E, E, T, E, E, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1918 (And.intro z_1077 trivial))

theorem z_2575 : le (tf [E, F, E, T, E, E, E, F, E, E, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, F, E, E, T, E, E, E, T, F, E] [([E, F, E, E, T, E, E, F, E, E, T, E, E, E, T, F, E], [F, E, E, E, T, E, E, F, E, E, T, E, E, E, T, F, E]), ([E, F, E, T, E, E, E, F, E, E, E, T, E, E, T, F, E], [F, E, E, T, E, E, E, F, E, E, E, T, E, E, T, F, E]), ([E, F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, T], [F, E, E, T, E, E, E, F, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1042 (And.intro z_1099 (And.intro z_2574 trivial)))

theorem z_2576 : le (tf [E, F, E, T, E, E, F, E, E, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, E, E, E, E, E, T, F, T, E, E] [([E, F, E, E, T, E, F, E, E, E, E, E, T, F, T, E, E], [F, E, E, E, T, E, F, E, E, E, E, E, T, F, T, E, E]), ([E, F, E, T, E, E, F, E, E, E, E, E, T, F, E, T, E], [F, E, E, T, E, E, F, E, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1040 (And.intro z_1097 trivial))

theorem z_2577 : le (tf [F, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, T] [([F, E, E, E, T, E, F, E, E, E, E, T, E, E, E, F, T], [F, E, E, E, T, F, E, E, E, E, E, T, E, E, E, F, T]), ([F, E, E, T, E, E, F, E, E, E, E, E, T, E, E, F, T], [F, E, E, T, E, F, E, E, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1924 (And.intro z_1900 trivial))

theorem z_2578 : le (tf [E, F, E, T, E, E, F, E, E, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, E, E, E, E, T, E, E, T, F, E] [([E, F, E, E, T, E, F, E, E, E, E, T, E, E, T, F, E], [F, E, E, E, T, E, F, E, E, E, E, T, E, E, T, F, E]), ([E, F, E, T, E, E, F, E, E, E, E, E, T, E, T, F, E], [E, F, E, T, E, E, F, E, E, E, E, E, T, F, T, E, E]), ([E, F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, T], [F, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1041 (And.intro z_2576 (And.intro z_2577 trivial)))

theorem z_2579 : le (tf [F, E, E, T, E, F, E, E, E, E, E, F, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, E, E, E, F, T, E, E, T, E] [([F, E, E, E, T, F, E, E, E, E, E, F, T, E, E, T, E], [F, E, E, E, T, F, E, E, E, E, F, E, T, E, E, T, E]), ([F, E, E, T, E, F, E, E, E, E, E, F, E, T, E, T, E], [F, E, E, T, F, E, E, E, E, E, E, F, E, T, E, T, E]), ([F, E, E, T, E, F, E, E, E, E, E, F, T, E, E, E, T], [F, E, E, T, F, E, E, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1226 (And.intro z_1938 (And.intro z_1939 trivial)))

theorem z_2580 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E] [([F, E, E, T, E, F, E, E, E, E, E, E, T, F, E, T, E], [F, E, E, T, E, F, E, E, E, E, E, F, T, E, E, T, E]), ([F, E, T, E, E, F, E, E, E, E, E, E, E, F, T, T, E], [F, E, T, E, F, E, E, E, E, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2579 (And.intro z_1941 (And.intro z_1942 trivial)))

theorem z_2581 : le (tf [F, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T] [([F, E, T, F, E, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1841 trivial)

theorem z_2582 : le (tf [F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T] [([F, E, T, E, F, E, E, E, E, E, E, E, E, F, T, E, T], [F, E, T, F, E, E, E, E, E, E, E, E, E, F, T, E, T]), ([F, T, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T], [F, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1951 (And.intro z_2581 trivial))

theorem z_2583 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E] [([F, E, T, E, E, F, E, E, E, E, E, E, E, F, T, T, E], [F, E, T, E, F, E, E, E, E, E, E, E, E, F, T, T, E]), ([F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1941 (And.intro z_2582 trivial))

theorem z_2584 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T] [([F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T]), ([F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1942 (And.intro z_2582 trivial))

theorem z_2585 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E] [([F, E, T, E, E, E, F, E, E, E, E, E, T, F, E, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T, E], [F, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2580 (And.intro z_2583 (And.intro z_2584 trivial)))

theorem z_2586 : le (tf [E, T, F, E, E, E, F, E, E, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, E, E, E, T, F, T, E, E] [([E, E, F, T, E, E, F, E, E, E, E, E, T, F, T, E, E], [E, F, E, T, E, E, F, E, E, E, E, E, T, F, T, E, E]), ([E, T, F, E, E, E, F, E, E, E, E, E, T, F, E, T, E], [F, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2576 (And.intro z_2585 trivial))

theorem z_2587 : le (tf [F, T, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T] [([F, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, T], [F, E, T, F, E, E, E, E, E, E, E, E, E, T, E, F, T]), ([F, T, E, E, F, E, E, E, E, E, E, E, E, E, T, F, T], [F, T, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1952 (And.intro z_2582 trivial))

theorem z_2588 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T] [([F, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, E, E, F, T]), ([F, T, E, E, E, F, E, E, E, E, E, E, E, T, E, F, T], [F, T, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1953 (And.intro z_2587 trivial))

theorem z_2589 : le (tf [F, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T] [([F, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, T], [F, E, T, E, E, E, F, E, E, E, E, T, E, E, F, E, T]), ([F, T, E, E, E, E, F, E, E, E, E, E, T, E, E, F, T], [F, T, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1856 (And.intro z_2588 trivial))

theorem z_2590 : le (tf [E, T, F, E, E, E, F, E, E, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, E, E, T, E, E, T, F, E] [([E, E, F, T, E, E, F, E, E, E, E, T, E, E, T, F, E], [E, F, E, T, E, E, F, E, E, E, E, T, E, E, T, F, E]), ([E, T, F, E, E, E, F, E, E, E, E, E, T, E, T, F, E], [E, T, F, E, E, E, F, E, E, E, E, E, T, F, T, E, E]), ([E, T, F, E, E, E, F, E, E, E, E, T, E, E, E, F, T], [F, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2578 (And.intro z_2586 (And.intro z_2589 trivial)))

theorem z_2591 : le (tf [F, T, E, E, E, E, E, F, E, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, T, E, E, E, E, F, T] [([F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, F, T], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T], [F, T, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1858 (And.intro z_2589 trivial))

theorem z_2592 : le (tf [E, T, F, E, E, E, E, F, E, E, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, F, E, E, T, E, E, E, T, F, E] [([E, E, F, T, E, E, E, F, E, E, T, E, E, E, T, F, E], [E, F, E, T, E, E, E, F, E, E, T, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, F, E, E, E, T, E, E, T, F, E], [E, T, F, E, E, E, F, E, E, E, E, T, E, E, T, F, E]), ([E, T, F, E, E, E, E, F, E, E, T, E, E, E, E, F, T], [F, T, E, E, E, E, E, F, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 (And.intro z_2590 (And.intro z_2591 trivial)))

theorem z_2593 : le (tf [F, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T] [([F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T], [F, T, E, E, E, E, E, F, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1863 (And.intro z_2591 trivial))

theorem z_2594 : le (tf [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E] [([E, E, F, T, E, E, E, E, F, T, E, E, E, E, T, F, E], [E, F, E, T, E, E, E, E, F, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, F, E, T, E, E, E, T, F, E], [E, T, F, E, E, E, E, F, E, E, T, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, F, T, E, E, E, E, E, F, T], [F, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1330 (And.intro z_2592 (And.intro z_2593 trivial)))

theorem z_2595 : le (tf [E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, F, E] [([E, E, F, T, E, E, E, E, E, T, F, E, E, T, E, F, E], [E, E, F, T, E, E, E, E, F, T, E, E, E, T, E, F, E]), ([E, T, F, E, E, E, E, E, E, E, F, T, E, T, E, F, E], [E, T, F, E, E, E, E, E, E, F, E, T, E, T, E, F, E]), ([E, T, F, E, E, E, E, E, E, T, F, E, E, E, T, F, E], [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1331 (And.intro z_2573 (And.intro z_2594 trivial)))

theorem z_2596 : le (tf [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F] [([E, E, F, T, E, E, E, E, E, T, F, E, T, E, E, E, F], [E, E, F, T, E, E, E, E, F, T, E, E, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, E, E, F, T, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, F, E, T, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1332 (And.intro z_2571 (And.intro z_2595 trivial)))

theorem z_2597 : le (tf [E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F] [([E, E, T, F, E, E, E, E, E, T, F, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2369 (And.intro z_2596 trivial))

theorem z_2598 : le (tf [E, T, E, F, E, E, E, E, E, T, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, E, T, T, E, F, E, E, E, F] [([E, E, T, F, E, E, E, E, E, T, T, E, F, E, E, E, F], [E, E, T, F, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, E, T, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2363 (And.intro z_2597 trivial))

theorem z_2599 : le (tf [F, E, E, E, T, E, E, E, E, E, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, E, E, F, E, T, T, E, F, E] [([F, E, E, E, E, T, E, E, E, E, F, E, T, T, E, F, E], [F, E, E, E, E, T, E, E, E, F, E, E, T, T, E, F, E]), ([F, E, E, E, T, E, E, E, E, E, F, E, T, E, T, F, E], [F, E, E, E, T, E, E, E, E, E, F, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_787 (And.intro z_2322 trivial))

theorem z_2600 : le (tf [F, E, E, T, E, E, E, F, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, F, E, E, E, E, E, F, E, T, T] [([F, E, E, E, T, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, E, E, T, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2317 trivial)

theorem z_2601 : le (tf [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T] [([F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T]), ([F, E, E, T, E, E, E, E, F, E, E, E, E, F, E, T, T], [F, E, E, T, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2318 (And.intro z_2600 trivial))

theorem z_2602 : le (tf [F, E, E, T, E, E, E, E, E, F, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, E, E, F, T, T, E] [([F, E, E, E, T, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, E, E, T, E, E, E, F, E, E, E, E, F, T, T, E]), ([F, E, E, T, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2319 (And.intro z_2601 trivial))

theorem z_2603 : le (tf [F, E, E, T, E, E, E, E, E, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, E, T, F, E, E, T] [([F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, E, E, T, E, E, E, F, E, E, E, T, F, E, E, T]), ([F, E, E, T, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2320 (And.intro z_2601 trivial))

theorem z_2604 : le (tf [F, E, E, T, E, E, E, E, E, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, F, E, T, F, E, T, E] [([F, E, E, E, T, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, E, E, T, E, E, E, E, F, E, E, T, F, E, T, E]), ([F, E, E, T, E, E, E, E, E, E, F, E, E, F, T, T, E], [F, E, E, T, E, E, E, E, E, F, E, E, E, F, T, T, E]), ([F, E, E, T, E, E, E, E, E, E, F, E, T, F, E, E, T], [F, E, E, T, E, E, E, E, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 (And.intro z_2602 (And.intro z_2603 trivial)))

theorem z_2605 : le (tf [F, E, E, T, E, E, E, E, E, E, E, F, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, E, F, T, F, T, E, E] [([F, E, E, E, T, E, E, E, E, E, E, F, T, F, T, E, E], [F, E, E, E, T, E, E, E, E, E, F, E, T, F, T, E, E]), ([F, E, E, T, E, E, E, E, E, E, E, F, T, F, E, T, E], [F, E, E, T, E, E, E, E, E, E, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2322 (And.intro z_2604 trivial))

theorem z_2606 : le (tf [F, E, E, T, E, E, E, E, E, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, E, F, T, T, E, F, E] [([F, E, E, E, T, E, E, E, E, E, E, F, T, T, E, F, E], [F, E, E, E, T, E, E, E, E, E, F, E, T, T, E, F, E]), ([F, E, E, T, E, E, E, E, E, E, E, F, T, E, T, F, E], [F, E, E, T, E, E, E, E, E, E, E, F, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2599 (And.intro z_2605 trivial))

theorem z_2607 : le (tf [F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F] [([F, E, E, E, T, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, E, E, T, E, E, E, F, E, T, E, E, E, T, E, F]), ([F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1048 (And.intro z_1091 (And.intro z_1080 trivial)))

theorem z_2608 : le (tf [F, E, E, T, E, E, E, E, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, T, F, E, T, E, E, F] [([F, E, E, E, T, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, E, E, T, E, E, E, E, F, T, E, E, T, E, E, F]), ([F, E, E, T, E, E, E, E, E, E, E, F, T, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, E, F, T, T, E, F, E]), ([F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2316 (And.intro z_2606 (And.intro z_2607 trivial)))

theorem z_2609 : le (tf [F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, T, F] [([F, E, E, E, T, E, E, E, E, F, E, T, E, E, E, T, F], [F, E, E, E, T, E, E, E, E, F, E, T, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1807 (And.intro z_1070 trivial))

theorem z_2610 : le (tf [F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, T, F] [([F, E, E, E, T, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1809 (And.intro z_2609 trivial))

theorem z_2611 : le (tf [F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, E, F] [([F, E, E, E, T, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, E, F]), ([F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([F, E, E, T, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2327 (And.intro z_2607 (And.intro z_2610 trivial)))

theorem z_2612 : le (tf [F, E, E, T, E, E, E, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, E, E, F, T, E, E, F] [([F, E, E, E, T, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, E, E, F]), ([F, E, E, T, E, E, E, E, E, E, T, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([F, E, E, T, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2328 (And.intro z_2608 (And.intro z_2611 trivial)))

theorem z_2613 : le (tf [F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, T, F] [([F, E, E, E, T, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2173 (And.intro z_2610 trivial))

theorem z_2614 : le (tf [F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, E, F] [([F, E, E, E, T, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, E, F]), ([F, E, E, T, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([F, E, E, T, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2329 (And.intro z_2611 (And.intro z_2613 trivial)))

theorem z_2615 : le (tf [E, F, E, T, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, T, E, E, E, F, T, E, E, F] [([E, F, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, E, F]), ([E, F, E, T, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([E, F, E, T, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2330 (And.intro z_2612 (And.intro z_2614 trivial)))

theorem z_2616 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T] [([F, E, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2344 trivial)

theorem z_2617 : le (tf [F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T] [([F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T]), ([F, T, E, E, E, E, E, E, F, E, E, E, E, F, E, T, T], [F, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2345 (And.intro z_2616 trivial))

theorem z_2618 : le (tf [F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E] [([F, E, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E], [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E]), ([F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 (And.intro z_2617 trivial))

theorem z_2619 : le (tf [F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T] [([F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T]), ([F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, E, T], [F, T, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 (And.intro z_2617 trivial))

theorem z_2620 : le (tf [F, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E] [([F, E, T, E, E, E, E, E, E, E, F, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E]), ([F, T, E, E, E, E, E, E, E, E, F, E, E, F, T, T, E], [F, T, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E]), ([F, T, E, E, E, E, E, E, E, E, F, E, T, F, E, E, T], [F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 (And.intro z_2618 (And.intro z_2619 trivial)))

theorem z_2621 : le (tf [F, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E] [([F, E, T, E, E, E, E, E, E, E, E, F, T, F, T, E, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E]), ([F, T, E, E, E, E, E, E, E, E, E, F, T, F, E, T, E], [F, T, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 (And.intro z_2620 trivial))

theorem z_2622 : le (tf [F, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E] [([F, E, T, E, E, E, E, E, E, E, E, F, T, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([F, T, E, E, E, E, E, E, E, E, E, F, T, E, T, F, E], [F, T, E, E, E, E, E, E, E, E, E, F, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2350 (And.intro z_2621 trivial))

theorem z_2623 : le (tf [F, T, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E] [([F, E, T, E, E, E, E, E, E, F, E, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E], [F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2144 (And.intro z_2563 trivial))

theorem z_2624 : le (tf [F, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E] [([F, E, T, E, E, E, E, E, E, F, E, T, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, F, T, E, E]), ([F, T, E, E, E, E, E, E, E, F, E, E, T, E, T, F, E], [F, T, E, E, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T], [F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2145 (And.intro z_2623 (And.intro z_2568 trivial)))

theorem z_2625 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T] [([F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, E, T]), ([F, T, E, E, E, F, E, E, E, E, E, E, E, E, F, T, T], [F, T, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1844 (And.intro z_2559 trivial))

theorem z_2626 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E] [([F, E, T, E, E, E, F, E, E, E, E, E, E, T, F, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, F, T, E, T, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1845 (And.intro z_2625 trivial))

theorem z_2627 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F] [([F, E, T, E, E, E, F, E, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, F, E, E, E, E, E, T, E, F, T, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, E, T, E, T, F], [F, T, E, E, E, E, F, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1855 (And.intro z_2626 trivial))

theorem z_2628 : le (tf [F, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F] [([F, E, T, E, E, E, E, F, E, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E]), ([F, T, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F], [F, T, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1857 (And.intro z_2627 trivial))

theorem z_2629 : le (tf [F, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F] [([F, E, T, E, E, E, E, E, F, E, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F]), ([F, T, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F], [F, T, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2358 (And.intro z_2628 trivial))

theorem z_2630 : le (tf [F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F] [([F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E]), ([F, T, E, E, E, E, E, E, E, F, E, T, E, E, T, E, F], [F, T, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([F, T, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, T, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2351 (And.intro z_2624 (And.intro z_2629 trivial)))

theorem z_2631 : le (tf [F, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F] [([F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E]), ([F, T, E, E, E, E, E, E, E, E, E, F, T, T, E, E, F], [F, T, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E]), ([F, T, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2352 (And.intro z_2622 (And.intro z_2630 trivial)))

theorem z_2632 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E] [([F, E, E, T, E, E, E, F, E, E, E, E, E, T, F, T, E], [F, E, E, T, E, E, F, E, E, E, E, E, E, T, F, T, E]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1074 (And.intro z_1824 trivial))

theorem z_2633 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F] [([F, E, E, T, E, E, E, F, E, E, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, F, E, E, E, E, T, E, F, T, E]), ([F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1076 (And.intro z_2632 trivial))

theorem z_2634 : le (tf [F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F] [([F, E, E, T, E, E, E, E, F, E, E, T, E, E, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1078 (And.intro z_2633 trivial))

theorem z_2635 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T] [([F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, F, T, E, E, T]), ([F, T, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T], [F, T, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1824 (And.intro z_2616 trivial))

theorem z_2636 : le (tf [F, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E] [([F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E]), ([F, T, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T], [F, T, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2632 (And.intro z_2635 trivial))

theorem z_2637 : le (tf [F, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F] [([F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F]), ([F, T, E, E, E, E, E, E, F, E, E, E, E, T, E, T, F], [F, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2633 (And.intro z_2636 trivial))

theorem z_2638 : le (tf [F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F] [([F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F]), ([F, T, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, T, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2634 (And.intro z_2637 trivial))

theorem z_2639 : le (tf [F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F] [([F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F]), ([F, T, E, E, E, E, E, E, E, E, F, T, E, E, E, T, F], [F, T, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2359 (And.intro z_2638 trivial))

theorem z_2640 : le (tf [F, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F] [([F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F]), ([F, T, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([F, T, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2360 (And.intro z_2630 (And.intro z_2639 trivial)))

theorem z_2641 : le (tf [F, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F] [([F, E, T, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, T, E, E, F]), ([F, T, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F], [F, T, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([F, T, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2361 (And.intro z_2631 (And.intro z_2640 trivial)))

theorem z_2642 : le (tf [F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F] [([F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F]), ([F, T, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2378 (And.intro z_2639 trivial))

theorem z_2643 : le (tf [F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F] [([F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F]), ([F, T, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, T, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([F, T, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2379 (And.intro z_2640 (And.intro z_2642 trivial)))

theorem z_2644 : le (tf [E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F] [([E, E, F, T, E, E, E, E, T, E, E, E, F, T, E, E, F], [E, F, E, T, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([E, T, F, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([E, T, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2615 (And.intro z_2641 (And.intro z_2643 trivial)))

theorem z_2645 : le (tf [E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F] [([E, E, T, F, E, E, E, E, T, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, E, T, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2370 (And.intro z_2597 (And.intro z_2644 trivial)))

theorem z_2646 : le (tf [E, T, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F] [([E, E, T, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, E, E, T, E, T, E, F, E, E, E, F]), ([E, T, E, F, E, E, E, E, E, T, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, E, E, T, T, E, F, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2371 (And.intro z_2598 (And.intro z_2645 trivial)))

theorem z_2647 : le (tf [E, T, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F] [([E, E, T, F, E, E, E, E, T, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, E, E, T, T, E, E, E, F, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2372 (And.intro z_2646 trivial))

theorem z_2648 : le (tf [E, F, E, T, E, E, E, E, T, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, T, E, F, E, E, T, E, E, F] [([E, F, E, E, T, E, E, E, T, E, F, E, E, T, E, E, F], [F, E, E, E, T, E, E, E, T, E, F, E, E, T, E, E, F]), ([E, F, E, T, E, E, E, E, E, T, F, E, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([E, F, E, T, E, E, E, E, T, E, F, E, E, E, T, E, F], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1055 (And.intro z_1110 (And.intro z_1114 trivial)))

theorem z_2649 : le (tf [E, F, E, T, F, E, E, E, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, E, E, T, E, E, E, T, F] [([E, F, E, E, F, T, E, E, E, E, E, T, E, E, E, T, F], [F, E, E, E, F, T, E, E, E, E, E, T, E, E, E, T, F]), ([E, F, E, T, F, E, E, E, E, E, E, E, T, E, E, T, F], [F, E, E, T, F, E, E, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_774 (And.intro z_1104 trivial))

theorem z_2650 : le (tf [F, T, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T] [([F, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, T, E, E, T]), ([F, T, E, F, E, E, E, E, E, E, E, E, E, E, F, T, T], [F, T, E, F, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2096 (And.intro z_2581 trivial))

theorem z_2651 : le (tf [E, T, F, F, E, E, E, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, E, E, T, F, T, E] [([E, T, F, F, E, E, E, E, E, E, E, E, E, T, F, E, T], [F, T, E, F, E, E, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2650 trivial)

theorem z_2652 : le (tf [E, T, F, F, E, E, E, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, E, T, E, E, T, F] [([E, T, F, F, E, E, E, E, E, E, E, E, E, T, E, T, F], [E, T, F, F, E, E, E, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2651 trivial)

theorem z_2653 : le (tf [E, T, F, E, F, E, E, E, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, E, E, T, E, E, E, T, F] [([E, E, F, T, F, E, E, E, E, E, E, T, E, E, E, T, F], [E, F, E, T, F, E, E, E, E, E, E, T, E, E, E, T, F]), ([E, T, F, E, F, E, E, E, E, E, E, E, T, E, E, T, F], [E, T, F, F, E, E, E, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2649 (And.intro z_2652 trivial))

theorem z_2654 : le (tf [E, T, F, E, E, F, E, E, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, E, T, E, E, E, E, T, F] [([E, E, F, T, E, F, E, E, E, E, T, E, E, E, E, T, F], [E, E, F, T, E, F, E, E, E, E, T, E, E, E, F, T, E]), ([E, T, F, E, E, F, E, E, E, E, E, T, E, E, E, T, F], [E, T, F, E, F, E, E, E, E, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1249 (And.intro z_2653 trivial))

theorem z_2655 : le (tf [E, T, F, E, E, E, F, E, E, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, T, E, E, E, E, E, T, F] [([E, E, F, T, E, E, F, E, E, T, E, E, E, E, E, T, F], [E, E, F, T, E, E, F, E, E, T, E, E, E, E, F, T, E]), ([E, T, F, E, E, E, F, E, E, E, T, E, E, E, E, T, F], [E, T, F, E, E, F, E, E, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1570 (And.intro z_2654 trivial))

theorem z_2656 : le (tf [E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, T, F] [([E, E, F, T, E, E, E, F, T, E, E, E, E, E, E, T, F], [E, F, E, T, E, E, E, F, T, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, E, F, E, T, E, E, E, E, E, T, F], [E, T, F, E, E, E, F, E, E, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1398 (And.intro z_2655 trivial))

theorem z_2657 : le (tf [E, T, F, E, E, E, E, E, T, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, F, E, E, E, E, T, E, F] [([E, E, F, T, E, E, E, E, T, F, E, E, E, E, T, E, F], [E, E, F, T, E, E, E, F, T, E, E, E, E, E, T, E, F]), ([E, T, F, E, E, E, E, E, E, F, T, E, E, E, T, E, F], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([E, T, F, E, E, E, E, E, T, F, E, E, E, E, E, T, F], [E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1399 (And.intro z_2630 (And.intro z_2656 trivial)))

theorem z_2658 : le (tf [E, T, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F] [([E, E, F, T, E, E, E, E, T, E, F, E, E, T, E, E, F], [E, F, E, T, E, E, E, E, T, E, F, E, E, T, E, E, F]), ([E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, F, E]), ([E, T, F, E, E, E, E, E, T, E, F, E, E, E, T, E, F], [E, T, F, E, E, E, E, E, T, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2648 (And.intro z_2595 (And.intro z_2657 trivial)))

theorem z_2659 : le (tf [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F] [([E, E, F, T, E, E, E, E, T, E, E, F, T, E, E, E, F], [E, F, E, T, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, E, T, E, F, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1116 (And.intro z_2596 (And.intro z_2658 trivial)))

theorem z_2660 : le (tf [F, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F] [([F, E, T, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F]), ([F, T, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2381 (And.intro z_2642 trivial))

theorem z_2661 : le (tf [F, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F] [([F, E, T, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([F, T, E, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([F, T, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 (And.intro z_2643 (And.intro z_2660 trivial)))

theorem z_2662 : le (tf [E, T, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F] [([E, E, F, T, E, E, E, T, E, E, E, E, T, F, E, E, F], [E, E, F, T, E, E, E, T, E, E, E, F, T, E, E, E, F]), ([E, T, F, E, E, E, E, E, T, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1133 (And.intro z_2659 (And.intro z_2661 trivial)))

theorem z_2663 : le (tf [E, T, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F] [([E, E, T, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2384 (And.intro z_2645 (And.intro z_2662 trivial)))

theorem z_2664 : le (tf [E, T, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F] [([E, E, T, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2385 (And.intro z_2646 (And.intro z_2663 trivial)))

theorem z_2665 : le (tf [E, T, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F] [([E, E, T, E, F, E, E, T, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, E, E, T, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2386 (And.intro z_2647 (And.intro z_2664 trivial)))

theorem z_2666 : le (tf [E, T, E, E, E, F, E, T, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, E, T, T, E, E, E, E, E, F, E, F] [([E, E, T, E, E, F, E, T, T, E, E, E, E, E, F, E, F], [E, E, T, E, E, F, E, T, T, E, E, E, E, F, E, E, F]), ([E, T, E, E, E, F, E, T, E, T, E, E, E, E, F, E, F], [E, T, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2550 (And.intro z_2665 trivial))

theorem z_2667 : le (tf [E, T, F, E, E, E, E, E, E, T, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, T, T, F, E, E, E, E, F] [([E, E, F, T, E, E, E, E, E, T, T, F, E, E, E, E, F], [E, F, E, T, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([E, T, F, E, E, E, E, E, E, T, E, F, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1112 (And.intro z_2596 trivial))

theorem z_2668 : le (tf [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F] [([E, E, T, F, E, E, E, E, T, E, T, F, E, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, T, F, E, E, E, F, E]), ([E, T, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1964 (And.intro z_2667 (And.intro z_2659 trivial)))

theorem z_2669 : le (tf [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F] [([E, E, T, F, E, E, E, E, T, T, E, E, F, E, E, E, F], [E, E, T, F, E, E, E, E, T, T, E, F, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1965 (And.intro z_2668 trivial))

theorem z_2670 : le (tf [F, E, E, T, E, F, E, E, E, E, E, F, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, E, E, E, F, E, T, T, E, E] [([F, E, E, E, T, F, E, E, E, E, E, F, E, T, T, E, E], [F, E, E, E, T, F, E, E, E, E, F, E, E, T, T, E, E]), ([F, E, E, T, E, F, E, E, E, E, E, F, E, T, E, T, E], [F, E, E, T, F, E, E, E, E, E, E, F, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1224 (And.intro z_1938 trivial))

theorem z_2671 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, F, T, T, E, E] [([F, E, E, T, E, F, E, E, E, E, E, E, F, T, T, E, E], [F, E, E, T, E, F, E, E, E, E, E, F, E, T, T, E, E]), ([F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, T, E], [F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2670 (And.intro z_2097 trivial))

theorem z_2672 : le (tf [F, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, T] [([F, E, F, T, E, E, E, E, E, E, E, E, F, E, E, T, T], [F, F, E, T, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1100 trivial)

theorem z_2673 : le (tf [F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, E, T] [([F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, F, E, E, E, E, E, E, E, F, E, E, T, E, T]), ([F, T, E, F, E, E, E, E, E, E, E, E, F, E, E, T, T], [F, T, F, E, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2094 (And.intro z_2672 trivial))

theorem z_2674 : le (tf [F, T, E, E, F, E, E, E, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, E, E, E, F, E, T, T, E] [([F, E, T, E, F, E, E, E, E, E, E, E, F, E, T, T, E], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T, E]), ([F, T, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T], [F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2095 (And.intro z_2673 trivial))

theorem z_2675 : le (tf [F, T, E, E, F, E, E, E, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, E, E, E, F, T, E, E, T] [([F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, E, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, T, E, E, T]), ([F, T, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T], [F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2096 (And.intro z_2673 trivial))

theorem z_2676 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T, E] [([F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, T, E], [F, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T, E]), ([F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T, E], [F, T, E, E, F, E, E, E, E, E, E, E, F, E, T, T, E]), ([F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, E, T], [F, T, E, E, F, E, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2097 (And.intro z_2674 (And.intro z_2675 trivial)))

theorem z_2677 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, F, T, T, E, E] [([F, E, T, E, E, E, F, E, E, E, E, E, F, T, T, E, E], [F, E, T, E, E, F, E, E, E, E, E, E, F, T, T, E, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T, E], [F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2671 (And.intro z_2676 trivial))

theorem z_2678 : le (tf [E, T, F, E, F, E, E, E, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, E, E, T, F, E, E, E, T] [([E, E, F, T, F, E, E, E, E, E, E, T, F, E, E, E, T], [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T]), ([E, T, F, E, F, E, E, E, E, E, E, E, F, T, E, E, T], [F, T, E, E, F, E, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2270 (And.intro z_2675 trivial))

theorem z_2679 : le (tf [E, T, F, E, E, F, E, E, E, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, E, E, T, F, E, E, T, E] [([E, E, F, T, E, F, E, E, E, E, E, T, F, E, E, T, E], [E, F, E, T, E, F, E, E, E, E, E, T, F, E, E, T, E]), ([E, T, F, E, E, F, E, E, E, E, E, E, F, T, E, T, E], [F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T, E]), ([E, T, F, E, E, F, E, E, E, E, E, T, F, E, E, E, T], [E, T, F, E, F, E, E, E, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1239 (And.intro z_2676 (And.intro z_2678 trivial)))

theorem z_2680 : le (tf [E, T, F, E, E, E, F, E, E, E, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, E, E, T, F, E, T, E, E] [([E, E, F, T, E, E, F, E, E, E, E, T, F, E, T, E, E], [E, E, F, T, E, F, E, E, E, E, E, T, F, E, T, E, E]), ([E, T, F, E, E, E, F, E, E, E, E, E, F, T, T, E, E], [F, T, E, E, E, E, F, E, E, E, E, E, F, T, T, E, E]), ([E, T, F, E, E, E, F, E, E, E, E, T, F, E, E, T, E], [E, T, F, E, E, F, E, E, E, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1240 (And.intro z_2677 (And.intro z_2679 trivial)))

theorem z_2681 : le (tf [E, T, E, F, E, E, F, E, E, E, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, E, E, T, F, T, E, E, E] [([E, E, T, F, E, E, F, E, E, E, E, T, F, T, E, E, E], [E, E, T, F, E, F, E, E, E, E, E, T, F, T, E, E, E]), ([E, T, E, F, E, E, F, E, E, E, E, T, F, E, T, E, E], [E, T, F, E, E, E, F, E, E, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2110 (And.intro z_2680 trivial))

theorem z_2682 : le (tf [E, T, E, F, E, E, F, E, E, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, E, E, T, T, E, F, E, E] [([E, E, T, F, E, E, F, E, E, E, E, T, T, E, F, E, E], [E, E, T, F, E, F, E, E, E, E, E, T, T, E, F, E, E]), ([E, T, E, F, E, E, F, E, E, E, E, T, E, T, F, E, E], [E, T, E, F, E, E, F, E, E, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2111 (And.intro z_2681 trivial))

theorem z_2683 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, T, E, F, T, E] [([F, E, T, E, E, F, E, E, E, E, E, E, T, E, F, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E]), ([F, T, E, E, E, F, E, E, E, E, E, E, E, T, F, T, E], [F, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T, E]), ([F, T, E, E, E, F, E, E, E, E, E, E, T, E, F, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2580 (And.intro z_2676 (And.intro z_2584 trivial)))

theorem z_2684 : le (tf [F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T] [([F, E, T, E, E, F, E, E, E, E, E, T, E, E, F, E, T], [F, E, T, E, E, F, E, E, E, E, E, T, E, F, E, E, T]), ([F, T, E, E, E, F, E, E, E, E, E, E, T, E, F, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2112 (And.intro z_2584 trivial))

theorem z_2685 : le (tf [E, T, F, E, E, F, E, E, E, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, E, E, T, E, E, F, T, E] [([E, E, F, T, E, F, E, E, E, E, E, T, E, E, F, T, E], [E, F, E, T, E, F, E, E, E, E, E, T, E, E, F, T, E]), ([E, T, F, E, E, F, E, E, E, E, E, E, T, E, F, T, E], [F, T, E, E, E, F, E, E, E, E, E, E, T, E, F, T, E]), ([E, T, F, E, E, F, E, E, E, E, E, T, E, E, F, E, T], [F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1247 (And.intro z_2683 (And.intro z_2684 trivial)))

theorem z_2686 : le (tf [F, T, E, E, E, E, F, E, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, T, E, E, E, F, E, T] [([F, E, T, E, E, E, F, E, E, E, T, E, E, E, F, E, T], [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T]), ([F, T, E, E, E, E, F, E, E, E, E, T, E, E, F, E, T], [F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2114 (And.intro z_2684 trivial))

theorem z_2687 : le (tf [E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, T, E] [([E, E, F, T, E, E, F, E, E, E, T, E, E, E, F, T, E], [E, E, F, T, E, F, E, E, E, E, T, E, E, E, F, T, E]), ([E, T, F, E, E, E, F, E, E, E, E, T, E, E, F, T, E], [E, T, F, E, E, F, E, E, E, E, E, T, E, E, F, T, E]), ([E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, E, T], [F, T, E, E, E, E, F, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1249 (And.intro z_2685 (And.intro z_2686 trivial)))

theorem z_2688 : le (tf [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E] [([E, E, T, F, E, E, F, E, E, E, T, E, E, T, F, E, E], [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E]), ([E, T, E, F, E, E, F, E, E, E, E, T, E, T, F, E, E], [E, T, E, F, E, E, F, E, E, E, E, T, F, T, E, E, E]), ([E, T, E, F, E, E, F, E, E, E, T, E, E, E, F, T, E], [E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2116 (And.intro z_2681 (And.intro z_2687 trivial)))

theorem z_2689 : le (tf [E, T, E, F, E, E, E, F, E, E, T, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, F, E, E, T, E, T, E, F, E, E] [([E, E, T, F, E, E, E, F, E, E, T, E, T, E, F, E, E], [E, E, T, F, E, E, F, E, E, E, T, E, T, E, F, E, E]), ([E, T, E, F, E, E, E, F, E, E, E, T, T, E, F, E, E], [E, T, E, F, E, E, F, E, E, E, E, T, T, E, F, E, E]), ([E, T, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E], [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2117 (And.intro z_2682 (And.intro z_2688 trivial)))

theorem z_2690 : le (tf [F, T, E, E, E, E, E, F, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, T, E, E, E, E, F, E, T] [([F, E, T, E, E, E, E, F, E, T, E, E, E, E, F, E, T], [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, F, E, E, T, E, E, E, F, E, T], [F, T, E, E, E, E, F, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2119 (And.intro z_2686 trivial))

theorem z_2691 : le (tf [E, T, F, E, E, E, E, F, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, F, E, T, E, E, E, E, F, T, E] [([E, E, F, T, E, E, E, F, E, T, E, E, E, E, F, T, E], [E, E, F, T, E, E, F, E, E, T, E, E, E, E, F, T, E]), ([E, T, F, E, E, E, E, F, E, E, T, E, E, E, F, T, E], [E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, T, E]), ([E, T, F, E, E, E, E, F, E, T, E, E, E, E, F, E, T], [F, T, E, E, E, E, E, F, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1570 (And.intro z_2687 (And.intro z_2690 trivial)))

theorem z_2692 : le (tf [E, T, E, F, E, E, E, F, E, T, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, F, E, T, E, E, E, T, F, E, E] [([E, E, T, F, E, E, E, F, E, T, E, E, E, T, F, E, E], [E, E, T, F, E, E, F, E, E, T, E, E, E, T, F, E, E]), ([E, T, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E], [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E]), ([E, T, E, F, E, E, E, F, E, T, E, E, E, E, F, T, E], [E, T, F, E, E, E, E, F, E, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2121 (And.intro z_2688 (And.intro z_2691 trivial)))

theorem z_2693 : le (tf [E, T, E, F, E, E, E, E, F, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, T, E, E, T, E, F, E, E] [([E, E, T, F, E, E, E, E, F, T, E, E, T, E, F, E, E], [E, E, T, F, E, E, E, F, E, T, E, E, T, E, F, E, E]), ([E, T, E, F, E, E, E, E, F, E, T, E, T, E, F, E, E], [E, T, E, F, E, E, E, F, E, E, T, E, T, E, F, E, E]), ([E, T, E, F, E, E, E, E, F, T, E, E, E, T, F, E, E], [E, T, E, F, E, E, E, F, E, T, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2122 (And.intro z_2689 (And.intro z_2692 trivial)))

theorem z_2694 : le (tf [E, T, E, F, E, E, E, E, E, T, F, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, E, T, F, T, E, E, F, E, E] [([E, E, T, F, E, E, E, E, E, T, F, T, E, E, F, E, E], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, F, E, E]), ([E, T, E, F, E, E, E, E, E, T, F, E, T, E, F, E, E], [E, T, E, F, E, E, E, E, F, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2123 (And.intro z_2693 trivial))

theorem z_2695 : le (tf [F, E, E, T, E, E, E, E, E, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, T, E, E, F, E, T] [([F, E, E, E, T, E, E, E, E, F, E, T, E, E, F, E, T], [F, E, E, E, T, E, E, E, F, E, E, T, E, E, F, E, T]), ([F, E, E, T, E, E, E, E, E, F, E, E, T, E, F, E, T], [F, E, E, T, E, E, E, E, F, E, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1806 (And.intro z_1069 trivial))

theorem z_2696 : le (tf [F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, E, T] [([F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, E, T], [F, E, E, E, T, E, E, E, F, T, E, E, E, E, F, E, T]), ([F, E, E, T, E, E, E, E, E, E, F, T, E, E, F, E, T], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1808 (And.intro z_2695 trivial))

theorem z_2697 : le (tf [F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E] [([F, E, E, E, T, E, E, E, E, T, E, F, E, E, F, T, E], [F, E, E, E, T, E, E, E, E, T, F, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, E, T, F, E, E, F, T, E], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, E, T], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1809 (And.intro z_1080 (And.intro z_2696 trivial)))

theorem z_2698 : le (tf [F, E, E, T, E, E, E, E, E, T, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, E, E, F, T, F, E, E] [([F, E, E, E, T, E, E, E, E, T, E, E, F, T, F, E, E], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, F, E, E]), ([F, E, E, T, E, E, E, E, E, E, T, E, F, T, F, E, E], [F, E, E, T, E, E, E, E, E, E, T, F, E, T, F, E, E]), ([F, E, E, T, E, E, E, E, E, T, E, E, F, E, F, T, E], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1810 (And.intro z_1081 (And.intro z_2697 trivial)))

theorem z_2699 : le (tf [F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, E, T] [([F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, F, E, T]), ([F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, E, T], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2172 (And.intro z_2696 trivial))

theorem z_2700 : le (tf [F, E, E, T, E, E, E, E, T, E, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, E, F, E, F, T, E] [([F, E, E, E, T, E, E, E, T, E, E, E, F, E, F, T, E], [F, E, E, E, T, E, E, E, T, E, E, F, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, E, T, E, E, F, E, F, T, E], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E]), ([F, E, E, T, E, E, E, E, T, E, E, E, F, E, F, E, T], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2173 (And.intro z_2697 (And.intro z_2699 trivial)))

theorem z_2701 : le (tf [E, F, E, T, E, E, E, E, T, E, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, T, E, E, E, F, T, F, E, E] [([E, F, E, E, T, E, E, E, T, E, E, E, F, T, F, E, E], [E, F, E, E, T, E, E, E, T, E, E, F, E, T, F, E, E]), ([E, F, E, T, E, E, E, E, E, T, E, E, F, T, F, E, E], [F, E, E, T, E, E, E, E, E, T, E, E, F, T, F, E, E]), ([E, F, E, T, E, E, E, E, T, E, E, E, F, E, F, T, E], [F, E, E, T, E, E, E, E, T, E, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2174 (And.intro z_2698 (And.intro z_2700 trivial)))

theorem z_2702 : le (tf [E, F, E, T, E, E, E, E, E, T, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, E, T, E, F, E, T, F, E, E] [([E, F, E, E, T, E, E, E, E, T, E, F, E, T, F, E, E], [F, E, E, E, T, E, E, E, E, T, E, F, E, T, F, E, E]), ([E, F, E, T, E, E, E, E, E, E, T, F, E, T, F, E, E], [F, E, E, T, E, E, E, E, E, E, T, F, E, T, F, E, E]), ([E, F, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1810 (And.intro z_1081 (And.intro z_2697 trivial)))

theorem z_2703 : le (tf [F, E, E, T, E, E, F, E, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, E, E, E, E, F, T, T, E, E] [([F, E, E, E, T, E, F, E, E, E, E, E, F, T, T, E, E], [F, E, E, E, T, F, E, E, E, E, E, E, F, T, T, E, E]), ([F, E, E, T, E, E, F, E, E, E, E, E, F, T, E, T, E], [F, E, E, T, E, F, E, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1234 (And.intro z_1236 trivial))

theorem z_2704 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, F, T, T, E, E] [([F, E, E, T, E, E, E, F, E, E, E, E, F, T, T, E, E], [F, E, E, T, E, E, F, E, E, E, E, E, F, T, T, E, E]), ([F, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2703 (And.intro z_1845 trivial))

theorem z_2705 : le (tf [F, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T] [([F, E, T, E, F, E, E, E, E, E, E, E, F, E, E, T, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1841 trivial)

theorem z_2706 : le (tf [F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T] [([F, E, T, E, E, F, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, F, E, T, E, T]), ([F, T, E, E, E, F, E, E, E, E, E, E, F, E, E, T, T], [F, T, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1842 (And.intro z_2705 trivial))

theorem z_2707 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E] [([F, E, T, E, E, E, F, E, E, E, E, E, F, E, T, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, F, E, T, T, E]), ([F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1843 (And.intro z_2706 trivial))

theorem z_2708 : le (tf [F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T] [([F, E, T, E, E, E, F, E, E, E, E, E, F, T, E, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, E, T]), ([F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T], [F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1844 (And.intro z_2706 trivial))

theorem z_2709 : le (tf [F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E] [([F, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, F, T, E, T, E]), ([F, T, E, E, E, E, E, F, E, E, E, E, F, E, T, T, E], [F, T, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E]), ([F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T], [F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1845 (And.intro z_2707 (And.intro z_2708 trivial)))

theorem z_2710 : le (tf [F, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E] [([F, E, T, E, E, E, E, E, F, E, E, E, F, T, T, E, E], [F, E, T, E, E, E, E, F, E, E, E, E, F, T, T, E, E]), ([F, T, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E], [F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2704 (And.intro z_2709 trivial))

theorem z_2711 : le (tf [E, F, E, T, E, E, E, F, E, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, F, E, E, E, T, F, E, E, T, E] [([E, F, E, E, T, E, E, F, E, E, E, T, F, E, E, T, E], [F, E, E, E, T, E, E, F, E, E, E, T, F, E, E, T, E]), ([E, F, E, T, E, E, E, F, E, E, E, E, F, T, E, T, E], [F, E, E, T, E, E, E, F, E, E, E, E, F, T, E, T, E]), ([E, F, E, T, E, E, E, F, E, E, E, T, F, E, E, E, T], [F, E, E, T, E, E, E, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1011 (And.intro z_1318 (And.intro z_1320 trivial)))

theorem z_2712 : le (tf [F, T, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T] [([F, E, T, E, E, E, E, F, E, E, E, T, F, E, E, E, T], [F, E, T, E, E, E, F, E, E, E, E, T, F, E, E, E, T]), ([F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T], [F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1847 (And.intro z_2708 trivial))

theorem z_2713 : le (tf [E, T, F, E, E, E, E, F, E, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, F, E, E, E, T, F, E, E, T, E] [([E, E, F, T, E, E, E, F, E, E, E, T, F, E, E, T, E], [E, F, E, T, E, E, E, F, E, E, E, T, F, E, E, T, E]), ([E, T, F, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [F, T, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E]), ([E, T, F, E, E, E, E, F, E, E, E, T, F, E, E, E, T], [F, T, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2711 (And.intro z_2709 (And.intro z_2712 trivial)))

theorem z_2714 : le (tf [E, T, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E] [([E, E, F, T, E, E, E, E, F, E, E, T, F, E, T, E, E], [E, F, E, T, E, E, E, E, F, E, E, T, F, E, T, E, E]), ([E, T, F, E, E, E, E, E, F, E, E, E, F, T, T, E, E], [F, T, E, E, E, E, E, E, F, E, E, E, F, T, T, E, E]), ([E, T, F, E, E, E, E, E, F, E, E, T, F, E, E, T, E], [E, T, F, E, E, E, E, F, E, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1322 (And.intro z_2710 (And.intro z_2713 trivial)))

theorem z_2715 : le (tf [E, T, F, E, E, E, E, E, E, F, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, F, E, T, F, T, E, E, E] [([E, E, F, T, E, E, E, E, E, F, E, T, F, T, E, E, E], [E, E, F, T, E, E, E, E, F, E, E, T, F, T, E, E, E]), ([E, T, F, E, E, E, E, E, E, F, E, T, F, E, T, E, E], [E, T, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1323 (And.intro z_2714 trivial))

theorem z_2716 : le (tf [F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T] [([F, E, T, E, E, E, E, F, E, E, E, T, E, E, F, E, T], [F, E, T, E, E, E, F, E, E, E, E, T, E, E, F, E, T]), ([F, T, E, E, E, E, E, F, E, E, E, E, T, E, F, E, T], [F, T, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1856 (And.intro z_2562 trivial))

theorem z_2717 : le (tf [F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E] [([F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, T, E], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, F, E, E, E, T, E, F, T, E], [F, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E]), ([F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T], [F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1857 (And.intro z_2563 (And.intro z_2716 trivial)))

theorem z_2718 : le (tf [F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T] [([F, E, T, E, E, E, E, E, F, E, T, E, E, E, F, E, T], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T], [F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1858 (And.intro z_2716 trivial))

theorem z_2719 : le (tf [F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E] [([F, E, T, E, E, E, E, E, E, F, T, E, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, F, T, E, E, F, E, T, E]), ([F, T, E, E, E, E, E, E, E, F, E, T, E, E, F, T, E], [F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, E, T], [F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2147 (And.intro z_2717 (And.intro z_2718 trivial)))

theorem z_2720 : le (tf [E, T, F, E, E, E, E, E, E, F, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, F, T, E, E, T, F, E, E] [([E, E, F, T, E, E, E, E, E, F, T, E, E, T, F, E, E], [E, E, F, T, E, E, E, E, F, E, T, E, E, T, F, E, E]), ([E, T, F, E, E, E, E, E, E, F, E, T, E, T, F, E, E], [E, T, F, E, E, E, E, E, E, F, E, T, F, T, E, E, E]), ([E, T, F, E, E, E, E, E, E, F, T, E, E, E, F, T, E], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1326 (And.intro z_2715 (And.intro z_2719 trivial)))

theorem z_2721 : le (tf [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T] [([F, E, E, T, E, E, E, E, F, E, E, T, E, E, F, E, T], [F, E, E, T, E, E, E, F, E, E, E, T, E, E, F, E, T]), ([F, E, T, E, E, E, E, E, F, E, E, E, T, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1077 (And.intro z_2347 trivial))

theorem z_2722 : le (tf [F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, T, E] [([F, E, E, T, E, E, E, E, E, F, E, T, E, E, F, T, E], [F, E, E, T, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, T, E, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1078 (And.intro z_2348 (And.intro z_2721 trivial)))

theorem z_2723 : le (tf [F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T, E] [([F, E, E, T, E, E, E, E, E, T, F, E, E, E, F, T, E], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1862 (And.intro z_2722 (And.intro z_1863 trivial)))

theorem z_2724 : le (tf [F, T, E, E, E, E, E, E, E, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, F, E, T, E, E, F, E, T] [([F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, E, F, E, E, T, E, F, E, T], [F, T, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2721 (And.intro z_2619 trivial))

theorem z_2725 : le (tf [F, T, E, E, E, E, E, E, E, T, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, T, F, E, E, E, F, E, T] [([F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, E, E, F, T, E, E, F, E, T], [F, T, E, E, E, E, E, E, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1863 (And.intro z_2724 trivial))

theorem z_2726 : le (tf [F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, T, E] [([F, E, T, E, E, E, E, E, E, T, E, F, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, E, E, T, F, E, E, F, T, E], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, E, T], [F, T, E, E, E, E, E, E, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2723 (And.intro z_2719 (And.intro z_2725 trivial)))

theorem z_2727 : le (tf [E, T, F, E, E, E, E, E, E, T, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, E, T, E, F, E, T, F, E, E] [([E, E, F, T, E, E, E, E, E, T, E, F, E, T, F, E, E], [E, F, E, T, E, E, E, E, E, T, E, F, E, T, F, E, E]), ([E, T, F, E, E, E, E, E, E, E, T, F, E, T, F, E, E], [E, T, F, E, E, E, E, E, E, F, T, E, E, T, F, E, E]), ([E, T, F, E, E, E, E, E, E, T, E, F, E, E, F, T, E], [F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2702 (And.intro z_2720 (And.intro z_2726 trivial)))

theorem z_2728 : le (tf [F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, T, E] [([F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, T, E], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, T, E, F, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2183 (And.intro z_2723 (And.intro z_2184 trivial)))

theorem z_2729 : le (tf [F, T, E, E, E, E, E, E, T, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, T, E, E, F, E, E, F, E, T] [([F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, E, T], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, E, T], [F, T, E, E, E, E, E, E, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2184 (And.intro z_2725 trivial))

theorem z_2730 : le (tf [F, T, E, E, E, E, E, E, T, E, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, T, E, E, E, F, E, F, T, E] [([F, E, T, E, E, E, E, E, T, E, E, E, F, E, F, T, E], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, E, T, E, E, F, E, F, T, E], [F, T, E, E, E, E, E, E, E, T, E, F, E, E, F, T, E]), ([F, T, E, E, E, E, E, E, T, E, E, E, F, E, F, E, T], [F, T, E, E, E, E, E, E, T, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2728 (And.intro z_2726 (And.intro z_2729 trivial)))

theorem z_2731 : le (tf [E, T, F, E, E, E, E, E, T, E, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, E, E, E, F, T, F, E, E] [([E, E, F, T, E, E, E, E, T, E, E, E, F, T, F, E, E], [E, F, E, T, E, E, E, E, T, E, E, E, F, T, F, E, E]), ([E, T, F, E, E, E, E, E, E, T, E, E, F, T, F, E, E], [E, T, F, E, E, E, E, E, E, T, E, F, E, T, F, E, E]), ([E, T, F, E, E, E, E, E, T, E, E, E, F, E, F, T, E], [F, T, E, E, E, E, E, E, T, E, E, E, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2701 (And.intro z_2727 (And.intro z_2730 trivial)))

theorem z_2732 : le (tf [E, T, E, F, E, E, E, E, T, E, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, T, E, E, T, F, E, F, E, E] [([E, E, T, F, E, E, E, E, T, E, E, T, F, E, F, E, E], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, F, E, E]), ([E, T, E, F, E, E, E, E, E, T, E, T, F, E, F, E, E], [E, T, E, F, E, E, E, E, E, T, F, T, E, E, F, E, E]), ([E, T, E, F, E, E, E, E, T, E, E, E, F, T, F, E, E], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2155 (And.intro z_2694 (And.intro z_2731 trivial)))

theorem z_2733 : le (tf [F, E, E, E, E, T, E, T, E, E, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, T, E, E, E, F, E, T, E, F, E] [([F, E, E, E, E, E, T, T, E, E, E, F, E, T, E, F, E], [F, E, E, E, E, E, T, T, E, E, E, F, E, T, F, E, E]), ([F, E, E, E, E, T, E, E, T, E, E, F, E, T, E, F, E], [F, E, E, E, E, T, E, E, T, E, F, E, E, T, E, F, E]), ([F, E, E, E, E, T, E, T, E, E, E, F, E, E, T, F, E], [F, E, E, E, E, T, E, T, E, E, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_996 (And.intro z_2197 trivial)))

theorem z_2734 : le (tf [F, E, E, E, T, E, E, T, E, E, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, T, E, E, E, E, F, T, E, F, E] [([F, E, E, E, E, T, E, T, E, E, E, E, F, T, E, F, E], [F, E, E, E, E, T, E, T, E, E, E, F, E, T, E, F, E]), ([F, E, E, E, T, E, E, E, T, E, E, E, F, T, E, F, E], [F, E, E, E, T, E, E, E, T, E, E, F, E, T, E, F, E]), ([F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, F, E], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2733 (And.intro z_1802 (And.intro z_2201 trivial)))

theorem z_2735 : le (tf [F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E] [([F, E, E, E, T, E, E, E, E, T, F, E, E, E, T, F, E], [F, E, E, E, T, E, E, E, F, T, E, E, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, E, E, F, T, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1044 (And.intro z_1091 (And.intro z_1329 trivial)))

theorem z_2736 : le (tf [F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E] [([F, E, E, E, T, E, E, E, T, E, E, F, E, E, T, F, E], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, F, T], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1801 (And.intro z_2735 (And.intro z_2699 trivial)))

theorem z_2737 : le (tf [F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, F, T] [([F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, F, T], [F, E, E, E, T, E, E, T, E, E, F, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, F, T], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2206 (And.intro z_2699 trivial))

theorem z_2738 : le (tf [F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, F, E] [([F, E, E, E, T, E, E, T, E, E, E, E, F, E, T, F, E], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, F, E], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E]), ([F, E, E, T, E, E, E, T, E, E, E, E, F, E, E, F, T], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2201 (And.intro z_2736 (And.intro z_2737 trivial)))

theorem z_2739 : le (tf [E, F, E, T, E, E, E, T, E, E, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, T, E, E, E, E, F, T, E, F, E] [([E, F, E, E, T, E, E, T, E, E, E, E, F, T, E, F, E], [F, E, E, E, T, E, E, T, E, E, E, E, F, T, E, F, E]), ([E, F, E, T, E, E, E, E, T, E, E, E, F, T, E, F, E], [E, F, E, T, E, E, E, E, T, E, E, E, F, T, F, E, E]), ([E, F, E, T, E, E, E, T, E, E, E, E, F, E, T, F, E], [F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2734 (And.intro z_2701 (And.intro z_2738 trivial)))

theorem z_2740 : le (tf [E, F, E, T, E, E, E, T, E, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, T, E, E, E, F, E, E, T, F, E] [([E, F, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, T, F, E]), ([E, F, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E]), ([E, F, E, T, E, E, E, T, E, E, E, F, E, E, E, F, T], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2201 (And.intro z_2736 (And.intro z_2737 trivial)))

theorem z_2741 : le (tf [F, E, E, T, E, E, E, E, T, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, F, E, E, E, E, F, T] [([F, E, E, E, T, E, E, E, T, E, F, E, E, E, E, F, T], [F, E, E, E, T, E, E, E, T, F, E, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1800 (And.intro z_1329 trivial))

theorem z_2742 : le (tf [E, F, E, T, E, E, E, E, T, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, T, E, F, E, E, E, T, F, E] [([E, F, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E], [F, E, E, E, T, E, E, E, T, E, F, E, E, E, T, F, E]), ([E, F, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E]), ([E, F, E, T, E, E, E, E, T, E, F, E, E, E, E, F, T], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1801 (And.intro z_2735 (And.intro z_2741 trivial)))

theorem z_2743 : le (tf [F, T, E, E, E, E, E, E, T, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, E, T, E, F, E, E, E, E, F, T] [([F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, E, T, F, E, E, E, E, F, T], [F, T, E, E, E, E, E, E, F, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2184 (And.intro z_2593 trivial))

theorem z_2744 : le (tf [E, T, F, E, E, E, E, E, T, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, T, E, F, E, E, E, T, F, E] [([E, E, F, T, E, E, E, E, T, E, F, E, E, E, T, F, E], [E, F, E, T, E, E, E, E, T, E, F, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, E, T, F, E, E, E, T, F, E], [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, T, E, F, E, E, E, E, F, T], [F, T, E, E, E, E, E, E, T, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2742 (And.intro z_2594 (And.intro z_2743 trivial)))

theorem z_2745 : le (tf [F, T, E, E, E, E, E, T, E, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, T, E, E, E, F, E, E, E, F, T] [([F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, F, T], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, F, E, T]), ([F, T, E, E, E, E, E, E, T, E, E, F, E, E, E, F, T], [F, T, E, E, E, E, E, E, T, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2192 (And.intro z_2743 trivial))

theorem z_2746 : le (tf [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E] [([E, E, F, T, E, E, E, T, E, E, E, F, E, E, T, F, E], [E, F, E, T, E, E, E, T, E, E, E, F, E, E, T, F, E]), ([E, T, F, E, E, E, E, E, T, E, E, F, E, E, T, F, E], [E, T, F, E, E, E, E, E, T, E, F, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, T, E, E, E, F, E, E, E, F, T], [F, T, E, E, E, E, E, T, E, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2740 (And.intro z_2744 (And.intro z_2745 trivial)))

theorem z_2747 : le (tf [E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, F, E] [([E, E, F, T, E, E, E, T, E, E, E, E, F, T, E, F, E], [E, F, E, T, E, E, E, T, E, E, E, E, F, T, E, F, E]), ([E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, F, E, E]), ([E, T, F, E, E, E, E, T, E, E, E, E, F, E, T, F, E], [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2739 (And.intro z_2731 (And.intro z_2746 trivial)))

theorem z_2748 : le (tf [E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, F, E] [([E, E, T, F, E, E, E, T, E, E, E, T, F, E, E, F, E], [E, E, T, F, E, E, E, T, E, E, E, T, F, E, F, E, E]), ([E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E], [E, T, E, F, E, E, E, E, T, E, E, T, F, E, F, E, E]), ([E, T, E, F, E, E, E, T, E, E, E, E, F, T, E, F, E], [E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2195 (And.intro z_2732 (And.intro z_2747 trivial)))

theorem z_2749 : le (tf [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F] [([E, E, T, F, E, E, E, T, E, E, T, E, F, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, F, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1978 (And.intro z_2668 (And.intro z_2748 trivial)))

theorem z_2750 : le (tf [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F] [([E, E, T, F, E, E, E, T, E, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, E, T, E, T, E, E, F, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1979 (And.intro z_2669 (And.intro z_2749 trivial)))

theorem z_2751 : le (tf [E, F, E, T, E, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, E, E, E, E, E, F, T, E, E, F] [([E, F, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F]), ([E, F, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, F, E, T, E, E, E, T, E, E, E, F, E, T, E, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2390 (And.intro z_1132 (And.intro z_2434 trivial)))

theorem z_2752 : le (tf [E, F, E, T, E, E, T, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, E, E, E, E, F, E, E, T, E, F] [([E, F, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F], [F, E, E, E, T, E, T, E, E, E, E, F, E, E, T, E, F]), ([E, F, E, T, E, E, E, T, E, E, E, F, E, E, T, E, F], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, T, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1792 (And.intro z_1131 (And.intro z_2433 trivial)))

theorem z_2753 : le (tf [E, F, E, T, E, E, T, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, E, E, E, F, E, E, E, E, T, F] [([E, F, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F], [F, E, E, E, T, E, T, E, E, E, F, E, E, E, E, T, F]), ([E, F, E, T, E, E, E, T, E, E, F, E, E, E, E, T, F], [F, E, E, T, E, E, E, T, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1791 (And.intro z_1130 trivial))

theorem z_2754 : le (tf [E, F, E, T, E, E, E, T, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, T, E, F, E, E, E, E, E, T, F] [([E, F, E, E, T, E, E, T, E, F, E, E, E, E, E, T, F], [F, E, E, E, T, E, E, T, E, F, E, E, E, E, E, T, F]), ([E, F, E, T, E, E, E, E, T, F, E, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, T, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1126 (And.intro z_1113 trivial))

theorem z_2755 : le (tf [E, T, F, E, E, E, E, T, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, E, F, E, E, E, E, E, T, F] [([E, E, F, T, E, E, E, T, E, F, E, E, E, E, E, T, F], [E, F, E, T, E, E, E, T, E, F, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, E, E, T, F, E, E, E, E, E, T, F], [E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2754 (And.intro z_2656 trivial))

theorem z_2756 : le (tf [E, T, F, E, E, E, T, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, E, F, E, E, E, E, T, F] [([E, E, F, T, E, E, T, E, E, E, F, E, E, E, E, T, F], [E, F, E, T, E, E, T, E, E, E, F, E, E, E, E, T, F]), ([E, T, F, E, E, E, E, T, E, E, F, E, E, E, E, T, F], [E, T, F, E, E, E, E, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2753 (And.intro z_2755 trivial))

theorem z_2757 : le (tf [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F] [([E, E, F, T, E, E, T, E, E, E, E, F, E, E, T, E, F], [E, F, E, T, E, E, T, E, E, E, E, F, E, E, T, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E]), ([E, T, F, E, E, E, T, E, E, E, E, F, E, E, E, T, F], [E, T, F, E, E, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2752 (And.intro z_2746 (And.intro z_2756 trivial)))

theorem z_2758 : le (tf [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F] [([E, E, F, T, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, F, E, T, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, F, E]), ([E, T, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2751 (And.intro z_2747 (And.intro z_2757 trivial)))

theorem z_2759 : le (tf [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F] [([E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, F, E, E, F, E]), ([E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, F, E]), ([E, T, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2221 (And.intro z_2748 (And.intro z_2758 trivial)))

theorem z_2760 : le (tf [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F] [([E, E, T, F, E, E, T, E, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2222 (And.intro z_2749 (And.intro z_2759 trivial)))

theorem z_2761 : le (tf [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F] [([E, E, T, F, E, E, T, E, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F]), ([E, T, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2223 (And.intro z_2750 (And.intro z_2760 trivial)))

theorem z_2762 : le (tf [E, F, E, E, E, F, E, E, T, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, E, T, T, E, E, T, E, F, E, E] [([E, F, E, E, E, F, E, E, T, E, T, E, T, E, F, E, E], [E, F, E, E, E, F, E, E, T, E, T, E, T, F, E, E, E]), ([E, F, E, E, E, F, E, E, T, T, E, E, E, T, F, E, E], [E, F, E, E, E, F, E, E, T, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2049 (And.intro z_2080 trivial))

theorem z_2763 : le (tf [E, E, F, E, E, F, E, T, E, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, E, T, E, E, T, E, F, E, E] [([E, E, F, E, E, F, E, E, T, T, E, E, T, E, F, E, E], [E, F, E, E, E, F, E, E, T, T, E, E, T, E, F, E, E]), ([E, E, F, E, E, F, E, T, E, E, T, E, T, E, F, E, E], [E, E, F, E, E, F, E, T, E, E, T, E, T, F, E, E, E]), ([E, E, F, E, E, F, E, T, E, T, E, E, E, T, F, E, E], [E, E, F, E, E, F, E, T, E, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2762 (And.intro z_2053 (And.intro z_2081 trivial)))

theorem z_2764 : le (tf [E, E, F, E, E, F, E, T, T, E, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, E, T, T, E, E, E, T, E, E, F, E] [([E, E, F, E, E, F, E, T, E, T, E, E, T, E, E, F, E], [E, E, F, E, E, F, E, T, E, T, E, E, T, E, F, E, E]), ([E, E, F, E, E, F, E, T, T, E, E, E, E, T, E, F, E], [E, E, F, E, E, F, E, T, T, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2763 (And.intro z_2245 trivial))

theorem z_2765 : le (tf [E, E, E, F, E, F, T, E, E, T, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, E, T, E, E, T, E, F, E, E] [([E, E, E, F, E, F, E, T, E, T, E, E, T, E, F, E, E], [E, E, F, E, E, F, E, T, E, T, E, E, T, E, F, E, E]), ([E, E, E, F, E, F, T, E, E, E, T, E, T, E, F, E, E], [E, E, E, F, E, F, T, E, E, E, T, E, T, F, E, E, E]), ([E, E, E, F, E, F, T, E, E, T, E, E, E, T, F, E, E], [E, E, E, F, E, F, T, E, E, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2763 (And.intro z_2058 (And.intro z_2082 trivial)))

theorem z_2766 : le (tf [E, E, E, F, E, F, T, E, T, E, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, F, T, E, T, E, E, E, T, E, E, F, E] [([E, E, E, F, E, F, E, T, T, E, E, E, T, E, E, F, E], [E, E, F, E, E, F, E, T, T, E, E, E, T, E, E, F, E]), ([E, E, E, F, E, F, T, E, E, T, E, E, T, E, E, F, E], [E, E, E, F, E, F, T, E, E, T, E, E, T, E, F, E, E]), ([E, E, E, F, E, F, T, E, T, E, E, E, E, T, E, F, E], [E, E, E, F, E, F, T, E, T, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2764 (And.intro z_2765 (And.intro z_2248 trivial)))

theorem z_2767 : le (tf [E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, F, E] [([E, E, E, F, E, F, T, E, E, T, E, E, T, E, E, F, E], [E, E, E, F, E, F, T, E, E, T, E, E, T, E, F, E, E]), ([E, E, E, F, T, F, E, E, E, E, T, E, T, E, E, F, E], [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E]), ([E, E, E, F, T, F, E, E, E, T, E, E, E, T, E, F, E], [E, E, E, F, T, F, E, E, E, T, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2765 (And.intro z_2079 (And.intro z_2086 trivial)))

theorem z_2768 : le (tf [E, E, E, F, T, F, E, E, T, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, T, E, E, E, T, E, E, E, F] [([E, E, E, F, E, F, T, E, T, E, E, E, T, E, E, E, F], [E, E, E, F, E, F, T, E, T, E, E, E, T, E, E, F, E]), ([E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, E, F], [E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, F, E]), ([E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, E, F], [E, E, E, F, T, F, E, E, T, E, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2766 (And.intro z_2767 (And.intro z_2252 trivial)))

theorem z_2769 : le (tf [E, E, T, F, E, F, E, E, E, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, E, T, E, T, E, E, F, E] [([E, E, E, F, T, F, E, E, E, E, T, E, T, E, E, F, E], [E, E, E, F, T, F, E, E, E, E, T, E, T, E, F, E, E]), ([E, E, T, F, E, F, E, E, E, E, E, T, T, E, E, F, E], [E, E, T, F, E, F, E, E, E, E, E, T, T, E, F, E, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, E, T, E, F, E], [E, E, T, F, E, F, E, E, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2079 (And.intro z_2111 (And.intro z_2116 trivial)))

theorem z_2770 : le (tf [E, E, T, F, E, F, E, E, E, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, T, E, E, T, E, E, E, F] [([E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, E, F], [E, E, E, F, T, F, E, E, E, T, E, E, T, E, E, F, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, T, E, E, E, F], [E, E, T, F, E, F, E, E, E, E, T, E, T, E, E, F, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, E, F], [E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2767 (And.intro z_2769 (And.intro z_2277 trivial)))

theorem z_2771 : le (tf [E, E, T, F, E, E, F, E, T, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, T, E, E, E, T, E, E, E, F] [([E, E, E, F, T, E, F, E, T, E, E, E, T, E, E, E, F], [E, E, E, F, T, F, E, E, T, E, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, F, E, E, T, E, E, T, E, E, E, F], [E, E, T, F, E, F, E, E, E, T, E, E, T, E, E, E, F]), ([E, E, T, F, E, E, F, E, T, E, E, E, E, T, E, E, F], [E, E, T, F, E, F, E, E, T, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2768 (And.intro z_2770 (And.intro z_2283 trivial)))

theorem z_2772 : le (tf [E, T, E, F, E, E, F, E, E, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, E, T, E, T, E, E, F, E] [([E, E, T, F, E, E, F, E, E, E, T, E, T, E, E, F, E], [E, E, T, F, E, F, E, E, E, E, T, E, T, E, E, F, E]), ([E, T, E, F, E, E, F, E, E, E, E, T, T, E, E, F, E], [E, T, E, F, E, E, F, E, E, E, E, T, T, E, F, E, E]), ([E, T, E, F, E, E, F, E, E, E, T, E, E, T, E, F, E], [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2769 (And.intro z_2682 (And.intro z_2688 trivial)))

theorem z_2773 : le (tf [E, F, E, E, F, E, E, E, F, T, E, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, E, F, T, E, E, T, E, T, E, E] [([E, F, E, E, F, E, E, E, F, E, T, E, T, E, T, E, E], [F, E, E, E, F, E, E, E, F, E, T, E, T, E, T, E, E]), ([E, F, E, E, F, E, E, E, F, T, E, E, E, T, T, E, E], [F, E, E, E, F, E, E, E, F, T, E, E, E, T, T, E, E]), ([E, F, E, E, F, E, E, E, F, T, E, E, T, E, E, T, E], [F, E, E, E, F, E, E, E, F, T, E, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1198 (And.intro z_652 (And.intro z_669 trivial)))

theorem z_2774 : le (tf [E, E, F, E, F, E, E, T, F, E, E, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, E, T, F, E, E, E, T, E, T, E, E] [([E, E, F, E, F, E, E, E, F, T, E, E, T, E, T, E, E], [E, F, E, E, F, E, E, E, F, T, E, E, T, E, T, E, E]), ([E, E, F, E, F, E, E, T, F, E, E, E, E, T, T, E, E], [E, F, E, E, F, E, E, T, F, E, E, E, E, T, T, E, E]), ([E, E, F, E, F, E, E, T, F, E, E, E, T, E, E, T, E], [E, F, E, E, F, E, E, T, F, E, E, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2773 (And.intro z_2089 (And.intro z_1928 trivial)))

theorem z_2775 : le (tf [E, E, F, E, F, E, T, E, E, F, E, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, T, E, E, F, E, E, T, E, T, E, E] [([E, E, F, E, F, E, E, T, E, F, E, E, T, E, T, E, E], [E, E, F, E, F, E, E, T, F, E, E, E, T, E, T, E, E]), ([E, E, F, E, F, E, T, E, E, F, E, E, E, T, T, E, E], [E, F, E, E, F, E, T, E, E, F, E, E, E, T, T, E, E]), ([E, E, F, E, F, E, T, E, E, F, E, E, T, E, E, T, E], [E, F, E, E, F, E, T, E, E, F, E, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2774 (And.intro z_2090 (And.intro z_1929 trivial)))

theorem z_2776 : le (tf [E, E, F, E, F, T, E, E, E, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, T, E, E, E, E, F, E, T, E, T, E, E] [([E, E, F, E, F, E, T, E, E, E, F, E, T, E, T, E, E], [E, E, F, E, F, E, T, E, E, F, E, E, T, E, T, E, E]), ([E, E, F, E, F, T, E, E, E, E, F, E, E, T, T, E, E], [E, F, E, E, F, T, E, E, E, E, F, E, E, T, T, E, E]), ([E, E, F, E, F, T, E, E, E, E, F, E, T, E, E, T, E], [E, F, E, E, F, T, E, E, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2775 (And.intro z_2091 (And.intro z_1930 trivial)))

theorem z_2777 : le (tf [E, E, F, T, F, E, E, E, E, E, E, F, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, E, E, E, E, E, F, T, E, T, E, E] [([E, E, F, E, F, T, E, E, E, E, E, F, T, E, T, E, E], [E, E, F, E, F, T, E, E, E, E, F, E, T, E, T, E, E]), ([E, E, F, T, F, E, E, E, E, E, E, F, E, T, T, E, E], [E, F, E, T, F, E, E, E, E, E, E, F, E, T, T, E, E]), ([E, E, F, T, F, E, E, E, E, E, E, F, T, E, E, T, E], [E, F, E, T, F, E, E, E, E, E, E, F, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2776 (And.intro z_2092 (And.intro z_1940 trivial)))

theorem z_2778 : le (tf [F, T, E, F, E, E, E, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, E, E, E, E, E, F, T, T, E] [([F, E, T, F, E, E, E, E, E, E, E, E, E, F, T, T, E], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T, E]), ([F, T, E, F, E, E, E, E, E, E, E, E, E, F, T, E, T], [F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2095 (And.intro z_2673 trivial))

theorem z_2779 : le (tf [E, T, F, F, E, E, E, E, F, E, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, F, E, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2780 : le (tf [E, T, F, F, E, E, E, E, E, F, E, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, F, E, E, E, E, T, E, T] [([E, T, F, F, E, E, E, E, E, F, E, E, E, E, E, T, T], [E, T, F, F, E, E, E, E, F, E, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2779 trivial)

theorem z_2781 : le (tf [E, T, F, F, E, E, E, E, E, E, F, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, F, E, E, T, E, E, T] [([E, T, F, F, E, E, E, E, E, E, F, E, E, E, T, E, T], [E, T, F, F, E, E, E, E, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2780 trivial)

theorem z_2782 : le (tf [E, T, F, F, E, E, E, E, E, E, E, F, T, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, F, T, E, E, E, T] [([E, T, F, F, E, E, E, E, E, E, E, F, E, T, E, E, T], [E, T, F, F, E, E, E, E, E, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2781 trivial)

theorem z_2783 : le (tf [E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, T, E] [([E, T, F, F, E, E, E, E, E, E, E, E, E, F, T, T, E], [F, T, E, F, E, E, E, E, E, E, E, E, E, F, T, T, E]), ([E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, E, T], [E, T, F, F, E, E, E, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2778 (And.intro z_2782 trivial))

theorem z_2784 : le (tf [E, T, F, E, F, E, E, E, E, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, E, E, E, T, F, T, E, E] [([E, E, F, T, F, E, E, E, E, E, E, E, T, F, T, E, E], [E, E, F, T, F, E, E, E, E, E, E, F, T, E, T, E, E]), ([E, T, F, E, F, E, E, E, E, E, E, E, T, F, E, T, E], [E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2777 (And.intro z_2783 trivial))

theorem z_2785 : le (tf [E, T, F, E, E, F, E, E, E, E, E, T, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, E, E, T, E, F, T, E, E] [([E, E, F, T, E, F, E, E, E, E, E, T, E, F, T, E, E], [E, E, F, T, E, F, E, E, E, E, E, T, F, E, T, E, E]), ([E, T, F, E, E, F, E, E, E, E, E, E, T, F, T, E, E], [E, T, F, E, F, E, E, E, E, E, E, E, T, F, T, E, E]), ([E, T, F, E, E, F, E, E, E, E, E, T, E, F, E, T, E], [E, T, F, E, E, F, E, E, E, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1240 (And.intro z_2784 (And.intro z_2679 trivial)))

theorem z_2786 : le (tf [F, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, T] [([F, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, T], [F, E, T, E, E, F, E, E, E, E, T, E, E, E, F, E, T]), ([F, T, E, E, E, F, E, E, E, E, E, T, E, E, E, F, T], [F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2114 (And.intro z_2684 trivial))

theorem z_2787 : le (tf [E, T, F, E, E, F, E, E, E, E, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, E, T, E, E, E, T, F, E] [([E, E, F, T, E, F, E, E, E, E, T, E, E, E, T, F, E], [E, E, F, T, E, F, E, E, E, E, T, E, E, F, T, E, E]), ([E, T, F, E, E, F, E, E, E, E, E, T, E, E, T, F, E], [E, T, F, E, E, F, E, E, E, E, E, T, E, F, T, E, E]), ([E, T, F, E, E, F, E, E, E, E, T, E, E, E, E, F, T], [F, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1269 (And.intro z_2785 (And.intro z_2786 trivial)))

theorem z_2788 : le (tf [F, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, T] [([F, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, T], [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T]), ([F, T, E, E, E, E, F, E, E, E, T, E, E, E, E, F, T], [F, T, E, E, E, F, E, E, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2119 (And.intro z_2786 trivial))

theorem z_2789 : le (tf [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E] [([E, E, F, T, E, E, F, E, E, T, E, E, E, E, T, F, E], [E, E, F, T, E, F, E, E, E, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, F, E, E, E, T, E, E, E, T, F, E], [E, T, F, E, E, F, E, E, E, E, T, E, E, E, T, F, E]), ([E, T, F, E, E, E, F, E, E, T, E, E, E, E, E, F, T], [F, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1272 (And.intro z_2787 (And.intro z_2788 trivial)))

theorem z_2790 : le (tf [E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, F, E] [([E, E, T, F, E, E, F, E, E, T, E, E, E, T, E, F, E], [E, E, T, F, E, F, E, E, E, T, E, E, E, T, E, F, E]), ([E, T, E, F, E, E, F, E, E, E, T, E, E, T, E, F, E], [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E]), ([E, T, E, F, E, E, F, E, E, T, E, E, E, E, T, F, E], [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2277 (And.intro z_2688 (And.intro z_2789 trivial)))

theorem z_2791 : le (tf [E, T, E, F, E, E, F, E, E, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, E, T, E, E, T, E, E, E, F] [([E, E, T, F, E, E, F, E, E, T, E, E, T, E, E, E, F], [E, E, T, F, E, F, E, E, E, T, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, F, E, E, E, T, E, T, E, E, E, F], [E, T, E, F, E, E, F, E, E, E, T, E, T, E, E, F, E]), ([E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, E, F], [E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2770 (And.intro z_2772 (And.intro z_2790 trivial)))

theorem z_2792 : le (tf [E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, T, E] [([E, F, E, E, F, E, E, E, T, E, T, F, E, E, E, T, E], [F, E, E, E, F, E, E, E, T, E, T, F, E, E, E, T, E]), ([E, F, E, E, F, E, E, T, E, E, E, F, T, E, E, T, E], [F, E, E, E, F, E, E, T, E, E, E, F, T, E, E, T, E]), ([E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, E, T], [F, E, E, E, F, E, E, T, E, E, T, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_578 (And.intro z_571 (And.intro z_580 trivial)))

theorem z_2793 : le (tf [E, F, E, E, F, E, E, T, E, T, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, T, E, T, E, E, F, E, E, T, E] [([E, F, E, E, F, E, E, E, T, T, E, E, F, E, E, T, E], [F, E, E, E, F, E, E, E, T, T, E, E, F, E, E, T, E]), ([E, F, E, E, F, E, E, T, E, E, T, E, F, E, E, T, E], [E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, T, E]), ([E, F, E, E, F, E, E, T, E, T, E, E, F, E, E, E, T], [F, E, E, E, F, E, E, T, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_585 (And.intro z_2792 (And.intro z_587 trivial)))

theorem z_2794 : le (tf [E, F, E, E, F, E, T, E, E, E, E, F, T, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, T, E, E, E, E, F, T, E, E, T, E] [([E, F, E, E, F, E, E, T, E, E, E, F, T, E, E, T, E], [F, E, E, E, F, E, E, T, E, E, E, F, T, E, E, T, E]), ([E, F, E, E, F, E, T, E, E, E, E, F, E, T, E, T, E], [F, E, E, E, F, E, T, E, E, E, E, F, E, T, E, T, E]), ([E, F, E, E, F, E, T, E, E, E, E, F, T, E, E, E, T], [F, E, E, E, F, E, T, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_571 (And.intro z_718 (And.intro z_719 trivial)))

theorem z_2795 : le (tf [E, E, F, E, F, E, T, E, E, E, T, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, T, E, E, E, T, F, E, E, E, T, E] [([E, E, F, E, F, E, E, T, E, E, T, F, E, E, E, T, E], [E, F, E, E, F, E, E, T, E, E, T, F, E, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, E, E, F, T, E, E, T, E], [E, F, E, E, F, E, T, E, E, E, E, F, T, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, E, T, F, E, E, E, E, T], [E, F, E, E, F, E, T, E, E, E, T, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2792 (And.intro z_2794 (And.intro z_2263 trivial)))

theorem z_2796 : le (tf [E, E, F, E, F, E, T, E, E, T, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, T, E, E, T, E, E, F, E, E, T, E] [([E, E, F, E, F, E, E, T, E, T, E, E, F, E, E, T, E], [E, F, E, E, F, E, E, T, E, T, E, E, F, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, E, T, E, F, E, E, T, E], [E, E, F, E, F, E, T, E, E, E, T, F, E, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, T, E, E, F, E, E, E, T], [E, F, E, E, F, E, T, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2793 (And.intro z_2795 (And.intro z_2264 trivial)))

theorem z_2797 : le (tf [E, F, E, E, F, E, E, E, F, T, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, F, E, E, E, F, T, E, T, E, E, E, T, E] [([E, F, E, E, F, E, E, E, F, E, T, T, E, E, E, T, E], [F, E, E, E, F, E, E, E, F, E, T, T, E, E, E, T, E]), ([E, F, E, E, F, E, E, E, F, T, E, E, T, E, E, T, E], [F, E, E, E, F, E, E, E, F, T, E, E, T, E, E, T, E]), ([E, F, E, E, F, E, E, E, F, T, E, T, E, E, E, E, T], [F, E, E, E, F, E, E, E, F, T, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1199 (And.intro z_669 (And.intro z_680 trivial)))

theorem z_2798 : le (tf [E, E, F, E, F, E, E, T, F, E, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, E, T, F, E, E, T, E, E, E, T, E] [([E, E, F, E, F, E, E, E, F, T, E, T, E, E, E, T, E], [E, F, E, E, F, E, E, E, F, T, E, T, E, E, E, T, E]), ([E, E, F, E, F, E, E, T, F, E, E, E, T, E, E, T, E], [E, F, E, E, F, E, E, T, F, E, E, E, T, E, E, T, E]), ([E, E, F, E, F, E, E, T, F, E, E, T, E, E, E, E, T], [E, F, E, E, F, E, E, T, F, E, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2797 (And.intro z_1928 (And.intro z_2265 trivial)))

theorem z_2799 : le (tf [E, E, F, E, F, E, T, E, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, E, T, E, E, F, E, T, E, E, E, T, E] [([E, E, F, E, F, E, E, T, E, F, E, T, E, E, E, T, E], [E, E, F, E, F, E, E, T, F, E, E, T, E, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, F, E, E, T, E, E, T, E], [E, F, E, E, F, E, T, E, E, F, E, E, T, E, E, T, E]), ([E, E, F, E, F, E, T, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, F, E, T, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2798 (And.intro z_1929 (And.intro z_2266 trivial)))

theorem z_2800 : le (tf [E, E, F, E, F, T, E, E, E, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, T, E, E, E, E, F, T, E, E, E, T, E] [([E, E, F, E, F, E, T, E, E, E, F, T, E, E, E, T, E], [E, E, F, E, F, E, T, E, E, F, E, T, E, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, E, F, E, T, E, E, T, E], [E, F, E, E, F, T, E, E, E, E, F, E, T, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, E, F, T, E, E, E, E, T], [E, F, E, E, F, T, E, E, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2799 (And.intro z_1930 (And.intro z_2267 trivial)))

theorem z_2801 : le (tf [E, E, F, E, F, T, E, E, E, E, T, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, T, E, E, E, E, T, E, F, E, E, T, E] [([E, E, F, E, F, E, T, E, E, E, T, E, F, E, E, T, E], [E, E, F, E, F, E, T, E, E, E, T, F, E, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, E, E, T, F, E, E, T, E], [E, E, F, E, F, T, E, E, E, E, F, T, E, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, E, T, E, F, E, E, E, T], [E, F, E, E, F, T, E, E, E, E, T, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2795 (And.intro z_2800 (And.intro z_2268 trivial)))

theorem z_2802 : le (tf [E, E, F, E, F, T, E, E, E, T, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, F, T, E, E, E, T, E, E, E, F, E, T, E] [([E, E, F, E, F, E, T, E, E, T, E, E, E, F, E, T, E], [E, E, F, E, F, E, T, E, E, T, E, E, F, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, E, T, E, E, F, E, T, E], [E, E, F, E, F, T, E, E, E, E, T, E, F, E, E, T, E]), ([E, E, F, E, F, T, E, E, E, T, E, E, E, F, E, E, T], [E, F, E, E, F, T, E, E, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2796 (And.intro z_2801 (And.intro z_2269 trivial)))

theorem z_2803 : le (tf [E, F, E, T, F, E, E, E, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, E, E, E, E, E, E, F, T, E, T, E] [([E, F, E, E, F, T, E, E, E, E, E, E, F, T, E, T, E], [F, E, E, E, F, T, E, E, E, E, E, E, F, T, E, T, E]), ([E, F, E, T, F, E, E, E, E, E, E, E, F, E, T, T, E], [F, E, E, T, F, E, E, E, E, E, E, E, F, E, T, T, E]), ([E, F, E, T, F, E, E, E, E, E, E, E, F, T, E, E, T], [F, E, E, T, F, E, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_803 (And.intro z_1235 (And.intro z_1102 trivial)))

theorem z_2804 : le (tf [E, E, F, T, F, E, E, E, E, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, E, E, E, E, E, T, F, E, E, T, E] [([E, E, F, E, F, T, E, E, E, E, E, T, F, E, E, T, E], [E, E, F, E, F, T, E, E, E, E, F, T, E, E, E, T, E]), ([E, E, F, T, F, E, E, E, E, E, E, E, F, T, E, T, E], [E, F, E, T, F, E, E, E, E, E, E, E, F, T, E, T, E]), ([E, E, F, T, F, E, E, E, E, E, E, T, F, E, E, E, T], [E, F, E, T, F, E, E, E, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2800 (And.intro z_2803 (And.intro z_2270 trivial)))

theorem z_2805 : le (tf [E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, T, E] [([E, E, F, E, F, T, E, E, E, E, T, E, E, F, E, T, E], [E, E, F, E, F, T, E, E, E, E, T, E, F, E, E, T, E]), ([E, E, F, T, F, E, E, E, E, E, E, T, E, F, E, T, E], [E, E, F, T, F, E, E, E, E, E, E, T, F, E, E, T, E]), ([E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, E, T], [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2801 (And.intro z_2804 (And.intro z_2271 trivial)))

theorem z_2806 : le (tf [E, E, F, T, F, E, E, E, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, F, E, E, E, E, T, E, E, E, E, F, T, E] [([E, E, F, E, F, T, E, E, E, T, E, E, E, E, F, T, E], [E, E, F, E, F, T, E, E, E, T, E, E, E, F, E, T, E]), ([E, E, F, T, F, E, E, E, E, E, T, E, E, E, F, T, E], [E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, T, E]), ([E, E, F, T, F, E, E, E, E, T, E, E, E, E, F, E, T], [E, F, E, T, F, E, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2802 (And.intro z_2805 (And.intro z_2272 trivial)))

theorem z_2807 : le (tf [E, T, F, F, E, E, E, E, E, E, E, T, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, T, E, F, E, E, T] [([E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, E, T], [E, T, F, F, E, E, E, E, E, E, E, F, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2782 trivial)

theorem z_2808 : le (tf [E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, T, E] [([E, T, F, F, E, E, E, E, E, E, E, E, T, E, F, T, E], [E, T, F, F, E, E, E, E, E, E, E, E, T, F, E, T, E]), ([E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, E, T], [E, T, F, F, E, E, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2783 (And.intro z_2807 trivial))

theorem z_2809 : le (tf [E, T, F, F, E, E, E, E, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, T, E, E, E, E, T, F] [([E, T, F, F, E, E, E, E, E, E, E, T, E, E, E, T, F], [E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2808 trivial)

theorem z_2810 : le (tf [E, T, F, E, F, E, E, E, E, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, T, E, E, E, E, E, T, F] [([E, E, F, T, F, E, E, E, E, T, E, E, E, E, E, T, F], [E, E, F, T, F, E, E, E, E, T, E, E, E, E, F, T, E]), ([E, T, F, E, F, E, E, E, E, E, T, E, E, E, E, T, F], [E, T, F, F, E, E, E, E, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2806 (And.intro z_2809 trivial))

theorem z_2811 : le (tf [E, T, F, E, E, F, E, E, T, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, T, E, E, E, E, E, E, T, F] [([E, E, F, T, E, F, E, E, T, E, E, E, E, E, E, T, F], [E, F, E, T, E, F, E, E, T, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, F, E, E, E, T, E, E, E, E, E, T, F], [E, T, F, E, F, E, E, E, E, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1292 (And.intro z_2810 trivial))

theorem z_2812 : le (tf [E, T, F, E, E, E, F, E, T, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, T, E, E, E, E, E, T, E, F] [([E, E, F, T, E, E, F, E, T, E, E, E, E, E, T, E, F], [E, E, F, T, E, F, E, E, T, E, E, E, E, E, T, E, F]), ([E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, E, F], [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, F, E, T, E, E, E, E, E, E, T, F], [E, T, F, E, E, F, E, E, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1293 (And.intro z_2789 (And.intro z_2811 trivial)))

theorem z_2813 : le (tf [E, T, E, F, E, E, F, E, T, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, F, E, T, E, E, E, E, T, E, E, F] [([E, E, T, F, E, E, F, E, T, E, E, E, E, T, E, E, F], [E, E, T, F, E, F, E, E, T, E, E, E, E, T, E, E, F]), ([E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, E, F], [E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, F, E]), ([E, T, E, F, E, E, F, E, T, E, E, E, E, E, T, E, F], [E, T, F, E, E, E, F, E, T, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2283 (And.intro z_2790 (And.intro z_2812 trivial)))

theorem z_2814 : le (tf [E, T, E, F, E, E, E, F, T, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, F, T, E, E, E, T, E, E, E, F] [([E, E, T, F, E, E, E, F, T, E, E, E, T, E, E, E, F], [E, E, T, F, E, E, F, E, T, E, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, F, E, T, E, E, T, E, E, E, F], [E, T, E, F, E, E, F, E, E, T, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F], [E, T, E, F, E, E, F, E, T, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2771 (And.intro z_2791 (And.intro z_2813 trivial)))

theorem z_2815 : le (tf [E, T, E, F, E, E, E, E, F, E, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, E, E, T, F, T, E, E, E] [([E, E, T, F, E, E, E, E, F, E, E, T, F, T, E, E, E], [E, E, T, F, E, E, E, F, E, E, E, T, F, T, E, E, E]), ([E, T, E, F, E, E, E, E, F, E, E, T, F, E, T, E, E], [E, T, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1850 (And.intro z_2714 trivial))

theorem z_2816 : le (tf [E, T, F, E, E, E, E, E, F, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, E, F, E, T, E, E, E, F, T, E] [([E, E, F, T, E, E, E, E, F, E, T, E, E, E, F, T, E], [E, F, E, T, E, E, E, E, F, E, T, E, E, E, F, T, E]), ([E, T, F, E, E, E, E, E, F, E, E, T, E, E, F, T, E], [F, T, E, E, E, E, E, E, F, E, E, T, E, E, F, T, E]), ([E, T, F, E, E, E, E, E, F, E, T, E, E, E, F, E, T], [F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1325 (And.intro z_2717 (And.intro z_2718 trivial)))

theorem z_2817 : le (tf [E, T, E, F, E, E, E, E, F, E, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, E, T, E, E, T, F, E, E] [([E, E, T, F, E, E, E, E, F, E, T, E, E, T, F, E, E], [E, E, T, F, E, E, E, F, E, E, T, E, E, T, F, E, E]), ([E, T, E, F, E, E, E, E, F, E, E, T, E, T, F, E, E], [E, T, E, F, E, E, E, E, F, E, E, T, F, T, E, E, E]), ([E, T, E, F, E, E, E, E, F, E, T, E, E, E, F, T, E], [E, T, F, E, E, E, E, E, F, E, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1860 (And.intro z_2815 (And.intro z_2816 trivial)))

theorem z_2818 : le (tf [E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, F, E] [([E, E, T, F, E, E, E, E, F, T, E, E, E, T, E, F, E], [E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, F, E]), ([E, T, E, F, E, E, E, E, F, E, T, E, E, T, E, F, E], [E, T, E, F, E, E, E, E, F, E, T, E, E, T, F, E, E]), ([E, T, E, F, E, E, E, E, F, T, E, E, E, E, T, F, E], [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2242 (And.intro z_2817 (And.intro z_2594 trivial)))

theorem z_2819 : le (tf [E, F, E, T, E, E, F, T, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, T, E, E, E, E, E, E, E, T, F] [([E, F, E, E, T, E, F, T, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F]), ([E, F, E, T, E, E, F, E, T, E, E, E, E, E, E, T, F], [E, F, E, T, E, F, E, E, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2255 (And.intro z_1292 trivial))

theorem z_2820 : le (tf [E, T, F, E, E, E, F, T, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, T, E, E, E, E, E, E, E, T, F] [([E, E, F, T, E, E, F, T, E, E, E, E, E, E, E, T, F], [E, F, E, T, E, E, F, T, E, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, F, E, T, E, E, E, E, E, E, T, F], [E, T, F, E, E, F, E, E, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2819 (And.intro z_2811 trivial))

theorem z_2821 : le (tf [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F] [([E, E, F, T, E, E, E, T, F, E, E, E, E, E, T, E, F], [E, F, E, T, E, E, E, T, F, E, E, E, E, E, T, E, F]), ([E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, E, F, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, T, F, E, E, E, E, E, E, T, F], [E, T, F, E, E, E, F, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1358 (And.intro z_2594 (And.intro z_2820 trivial)))

theorem z_2822 : le (tf [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F] [([E, E, T, F, E, E, E, T, F, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, F, T, E, E, E, E, E, T, E, E, F]), ([E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, F, E]), ([E, T, E, F, E, E, E, T, F, E, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2286 (And.intro z_2818 (And.intro z_2821 trivial)))

theorem z_2823 : le (tf [E, T, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F] [([E, E, T, F, E, E, E, T, E, F, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, F, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, F, T, E, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2287 (And.intro z_2814 (And.intro z_2822 trivial)))

theorem z_2824 : le (tf [E, T, F, E, E, E, T, E, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, F, E, E, E, E, E, E, T, F] [([E, E, F, T, E, E, T, E, F, E, E, E, E, E, E, T, F], [E, F, E, T, E, E, T, E, F, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, E, T, F, E, E, E, E, E, E, T, F], [E, T, F, E, E, E, F, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1384 (And.intro z_2820 trivial))

theorem z_2825 : le (tf [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F] [([E, E, F, T, E, E, T, E, E, F, E, E, E, E, T, E, F], [E, F, E, T, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([E, T, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F]), ([E, T, F, E, E, E, T, E, E, F, E, E, E, E, E, T, F], [E, T, F, E, E, E, T, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1372 (And.intro z_2821 (And.intro z_2824 trivial)))

theorem z_2826 : le (tf [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F] [([E, E, T, F, E, E, T, E, E, F, E, E, E, T, E, E, F], [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F]), ([E, T, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F]), ([E, T, E, F, E, E, T, E, E, F, E, E, E, E, T, E, F], [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2293 (And.intro z_2822 (And.intro z_2825 trivial)))

theorem z_2827 : le (tf [E, T, E, F, E, E, T, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, E, F, E, T, E, E, E, F] [([E, E, T, F, E, E, T, E, E, E, F, E, T, E, E, E, F], [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F], [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2294 (And.intro z_2823 (And.intro z_2826 trivial)))

theorem z_2828 : le (tf [E, F, E, T, E, T, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, F, E, E, E, E, E, T, F] [([E, F, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, F, E, E, E, E, E, T, F]), ([E, F, E, T, E, E, T, E, E, F, E, E, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2232 (And.intro z_1371 trivial))

theorem z_2829 : le (tf [E, T, F, E, E, T, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, F, E, E, E, E, E, T, F] [([E, E, F, T, E, T, E, E, E, F, E, E, E, E, E, T, F], [E, F, E, T, E, T, E, E, E, F, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, T, E, E, F, E, E, E, E, E, T, F], [E, T, F, E, E, E, T, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2828 (And.intro z_2824 trivial))

theorem z_2830 : le (tf [E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F] [([E, E, F, T, E, T, E, E, E, E, F, E, E, E, T, E, F], [E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, T, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F], [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([E, T, F, E, E, T, E, E, E, E, F, E, E, E, E, T, F], [E, T, F, E, E, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2542 (And.intro z_2825 (And.intro z_2829 trivial)))

theorem z_2831 : le (tf [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F] [([E, E, T, F, E, T, E, E, E, E, F, E, E, T, E, E, F], [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F], [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, F, E, E, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2302 (And.intro z_2826 (And.intro z_2830 trivial)))

theorem z_2832 : le (tf [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F] [([E, E, T, F, E, T, E, E, E, E, E, F, T, E, E, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, E, T, E, E, E, F, E, T, E, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2303 (And.intro z_2827 (And.intro z_2831 trivial)))

theorem z_2833 : le (tf [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F] [([E, E, T, F, E, T, E, E, E, E, E, T, E, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2414 (And.intro z_2759 (And.intro z_2832 trivial)))

theorem z_2834 : le (tf [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F] [([E, E, T, F, E, T, E, E, E, E, T, E, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2415 (And.intro z_2760 (And.intro z_2833 trivial)))

theorem z_2835 : le (tf [E, T, E, E, F, T, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, T, E, E, E, T, E, E, E, E, F, E, F] [([E, E, T, E, F, T, E, E, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, T, E, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2416 (And.intro z_2761 (And.intro z_2834 trivial)))

theorem z_2836 : le (tf [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F] [([E, E, T, E, E, T, F, E, T, E, E, E, E, E, F, E, F], [E, E, T, E, E, T, F, E, T, E, E, E, E, F, E, E, F]), ([E, T, E, E, E, E, F, T, T, E, E, E, E, E, F, E, F], [E, T, E, E, E, F, E, T, T, E, E, E, E, E, F, E, F]), ([E, T, E, E, E, T, F, E, E, T, E, E, E, E, F, E, F], [E, T, E, E, F, T, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2552 (And.intro z_2666 (And.intro z_2835 trivial)))

theorem z_2837 : le (tf [E, T, E, E, E, T, T, F, E, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, T, F, E, E, E, E, E, E, F, E, F] [([E, E, T, E, E, T, T, F, E, E, E, E, E, E, F, E, F], [E, E, T, E, E, T, T, F, E, E, E, E, E, F, E, E, F]), ([E, T, E, E, E, T, E, F, T, E, E, E, E, E, F, E, F], [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2553 (And.intro z_2836 trivial))

theorem z_2838 : le (tf [F, E, E, T, E, E, E, E, T, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, T, E, E, E, T, F, E, E, F] [([F, E, E, E, T, E, E, E, T, E, E, E, T, F, E, E, F], [F, E, E, E, T, E, E, E, T, E, E, F, T, E, E, E, F]), ([F, E, E, T, E, E, E, E, E, T, E, E, T, F, E, E, F], [F, E, E, T, E, E, E, E, E, T, E, F, T, E, E, E, F]), ([F, E, E, T, E, E, E, E, T, E, E, E, E, F, T, E, F], [F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1056 (And.intro z_1111 (And.intro z_2614 trivial)))

theorem z_2839 : le (tf [F, E, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F] [([F, E, E, E, T, E, E, T, E, E, E, E, F, T, E, E, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, T, E, E, F]), ([F, E, E, T, E, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, T, E, E, F, E, T, E, E, F]), ([F, E, E, T, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, T, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1128 (And.intro z_1115 (And.intro z_1131 trivial)))

theorem z_2840 : le (tf [F, E, E, T, E, E, E, T, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, E, T, E, F, E, F] [([F, E, E, E, T, E, E, T, E, E, E, E, T, E, F, E, F], [F, E, E, E, T, E, E, T, E, E, E, E, T, F, E, E, F]), ([F, E, E, T, E, E, E, E, T, E, E, E, T, E, F, E, F], [F, E, E, T, E, E, E, E, T, E, E, E, T, F, E, E, F]), ([F, E, E, T, E, E, E, T, E, E, E, E, E, T, F, E, F], [F, E, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2388 (And.intro z_2838 (And.intro z_2839 trivial)))

theorem z_2841 : le (tf [E, F, E, T, E, E, T, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, E, E, E, E, E, T, E, F, E, F] [([E, F, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, F, E, T, E, E, E, T, E, E, E, E, T, E, F, E, F], [F, E, E, T, E, E, E, T, E, E, E, E, T, E, F, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F], [E, F, E, T, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2391 (And.intro z_2840 (And.intro z_2751 trivial)))

theorem z_2842 : le (tf [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F] [([E, E, F, T, E, E, T, E, E, E, E, E, T, E, F, E, F], [E, F, E, T, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F]), ([E, T, F, E, E, E, T, E, E, E, E, E, E, T, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2841 (And.intro z_2662 (And.intro z_2758 trivial)))

theorem z_2843 : le (tf [E, T, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F] [([E, E, T, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, E, E, T, E, E, E, E, T, E, F, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2397 (And.intro z_2663 (And.intro z_2842 trivial)))

theorem z_2844 : le (tf [E, T, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F] [([E, E, T, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, E, E, T, E, E, E, F, E, F]), ([E, T, E, F, E, E, E, T, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2398 (And.intro z_2664 (And.intro z_2843 trivial)))

theorem z_2845 : le (tf [E, T, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F] [([E, E, T, E, F, E, T, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, E, E, F, F]), ([E, T, E, E, F, E, E, T, E, T, E, E, E, E, E, F, F], [E, T, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, T, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2399 (And.intro z_2665 (And.intro z_2844 trivial)))

theorem z_2846 : le (tf [F, E, E, T, T, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, E, E, E, E, E, E, F, E, T, F] [([F, E, E, T, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 trivial)

theorem z_2847 : le (tf [E, F, E, T, T, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, E, E, E, F, T, E, F] [([E, F, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F]), ([E, F, E, T, T, E, E, E, E, E, E, E, E, F, E, T, F], [F, E, E, T, T, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_2846 trivial))

theorem z_2848 : le (tf [E, F, E, T, E, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, E, E, E, F, E, T, E, F] [([E, F, E, E, T, T, E, E, E, E, E, E, F, E, T, E, F], [F, E, E, E, T, T, E, E, E, E, E, E, F, E, T, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, F, E, T, E, F]), ([E, F, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2432 (And.intro z_2434 (And.intro z_2435 trivial)))

theorem z_2849 : le (tf [E, F, E, T, E, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, E, E, F, E, E, E, T, F] [([E, F, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F], [F, E, E, E, T, T, E, E, E, E, E, F, E, E, E, T, F]), ([E, F, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, E, T, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_2433 trivial))

theorem z_2850 : le (tf [E, T, F, E, E, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, E, E, F, E, E, E, T, F] [([E, E, F, T, E, T, E, E, E, E, E, F, E, E, E, T, F], [E, F, E, T, E, T, E, E, E, E, E, F, E, E, E, T, F]), ([E, T, F, E, E, E, T, E, E, E, E, F, E, E, E, T, F], [E, T, F, E, E, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 (And.intro z_2756 trivial))

theorem z_2851 : le (tf [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F] [([E, E, F, T, E, T, E, E, E, E, E, E, F, E, T, E, F], [E, F, E, T, E, T, E, E, E, E, E, E, F, E, T, E, F]), ([E, T, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, E, E, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2848 (And.intro z_2757 (And.intro z_2850 trivial)))

theorem z_2852 : le (tf [E, F, E, T, T, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, E, E, F, E, E, T, F] [([E, F, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 trivial)

theorem z_2853 : le (tf [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F] [([E, E, F, T, T, E, E, E, E, E, E, E, F, E, E, T, F], [E, F, E, T, T, E, E, E, E, E, E, E, F, E, E, T, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, E, E, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2852 (And.intro z_2850 trivial))

theorem z_2854 : le (tf [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F] [([E, E, F, T, T, E, E, E, E, E, E, E, E, F, T, E, F], [E, F, E, T, T, E, E, E, E, E, E, E, E, F, T, E, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F]), ([E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2847 (And.intro z_2851 (And.intro z_2853 trivial)))

theorem z_2855 : le (tf [E, T, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F] [([E, E, T, F, T, E, E, E, E, E, E, E, T, F, E, E, F], [E, E, T, F, T, E, E, E, E, E, E, F, T, E, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]), ([E, T, E, F, T, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2307 (And.intro z_2832 (And.intro z_2854 trivial)))

theorem z_2856 : le (tf [E, T, E, F, T, E, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, E, E, E, E, E, T, E, E, F, E, F] [([E, E, T, F, T, E, E, E, E, E, E, T, E, E, F, E, F], [E, E, T, F, T, E, E, E, E, E, E, T, E, F, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F]), ([E, T, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F], [E, T, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2417 (And.intro z_2833 (And.intro z_2855 trivial)))

theorem z_2857 : le (tf [E, T, E, F, T, E, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, E, E, E, E, T, E, E, E, E, F, F] [([E, E, T, F, T, E, E, E, E, E, T, E, E, E, E, F, F], [E, E, T, F, T, E, E, E, E, E, T, E, E, E, F, E, F]), ([E, T, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F]), ([E, T, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2418 (And.intro z_2834 (And.intro z_2856 trivial)))

theorem z_2858 : le (tf [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F] [([E, E, T, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, T, E, E, E, E, T, E, E, E, E, E, F, F]), ([E, T, E, E, E, F, T, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F]), ([E, T, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2419 (And.intro z_2845 (And.intro z_2857 trivial)))

theorem z_2859 : le (tf [E, T, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F] [([E, E, T, E, T, E, F, E, T, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, E, E, T, E, E, E, E, E, E, F, F]), ([E, T, E, E, E, T, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F]), ([E, T, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2420 (And.intro z_2836 (And.intro z_2858 trivial)))

theorem z_2860 : le (tf [E, T, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F] [([E, E, T, E, T, E, T, F, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, T, E, E, E, E, E, E, E, E, F, F]), ([E, T, E, E, E, T, T, F, E, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, T, F, E, E, E, E, E, E, F, E, F]), ([E, T, E, E, T, E, E, F, T, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2312 (And.intro z_2837 (And.intro z_2859 trivial)))

theorem z_2861 : le (tf [E, T, E, E, T, T, E, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, T, E, E, F, E, E, E, E, E, E, F, F] [([E, E, T, E, T, T, E, E, F, E, E, E, E, E, E, F, F], [E, E, T, E, T, T, E, F, E, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2313 (And.intro z_2860 trivial))

theorem z_2862 : le (tf [E, E, E, F, T, T, E, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, T, E, E, T, E, E, E, E, E, F, E, F] [([E, E, E, F, T, E, T, E, T, E, E, E, E, E, F, E, F], [E, E, E, F, T, E, T, E, T, E, E, E, E, F, E, E, F]), ([E, E, E, F, T, T, E, E, E, T, E, E, E, E, F, E, F], [E, E, E, F, T, T, E, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1797 (And.intro z_2403 trivial))

theorem z_2863 : le (tf [E, E, T, F, E, T, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, T, E, E, E, E, E, E, F, F] [([E, E, E, F, T, T, E, E, T, E, E, E, E, E, E, F, F], [E, E, E, F, T, T, E, E, T, E, E, E, E, E, F, E, F]), ([E, E, T, F, E, E, T, E, T, E, E, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F]), ([E, E, T, F, E, T, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2862 (And.intro z_2224 (And.intro z_2416 trivial)))

theorem z_2864 : le (tf [E, F, E, E, T, E, T, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, E, E, F, E, E, E, E, E, T, F] [([E, F, E, E, E, T, T, E, E, F, E, E, E, E, E, T, F], [F, E, E, E, E, T, T, E, E, F, E, E, E, E, E, T, F]), ([E, F, E, E, T, E, E, T, E, F, E, E, E, E, E, T, F], [F, E, E, E, T, E, E, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1147 (And.intro z_1126 trivial))

theorem z_2865 : le (tf [E, E, F, E, T, T, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, E, E, F, E, E, E, E, E, T, F] [([E, E, F, E, T, E, T, E, E, F, E, E, E, E, E, T, F], [E, F, E, E, T, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2864 trivial)

theorem z_2866 : le (tf [E, E, T, F, E, T, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, E, E, F, E, E, E, E, E, T, F] [([E, E, E, F, T, T, E, E, E, F, E, E, E, E, E, T, F], [E, E, F, E, T, T, E, E, E, F, E, E, E, E, E, T, F]), ([E, E, T, F, E, E, T, E, E, F, E, E, E, E, E, T, F], [E, F, T, E, E, E, T, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2865 (And.intro z_2410 trivial))

theorem z_2867 : le (tf [E, E, T, T, F, E, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, F, E, E, E, E, E, T, F] [([E, E, T, E, F, T, E, E, E, F, E, E, E, E, E, T, F], [E, E, T, F, E, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2866 trivial)

theorem z_2868 : le (tf [E, E, T, T, F, E, E, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, F, E, E, E, T, E, F] [([E, E, T, E, F, T, E, E, E, E, F, E, E, E, T, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, E, T, T, F, E, E, E, E, E, F, E, E, E, E, T, F], [E, E, T, T, F, E, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2412 (And.intro z_2867 trivial))

theorem z_2869 : le (tf [E, E, T, T, F, E, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, F, E, T, E, E, F] [([E, E, T, E, F, T, E, E, E, E, E, F, E, T, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, F, E, T, E, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, F, E, E, T, E, F], [E, E, T, T, F, E, E, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2413 (And.intro z_2868 trivial))

theorem z_2870 : le (tf [E, E, T, T, F, E, E, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, E, T, F, E, E, E, F] [([E, E, T, E, F, T, E, E, E, E, E, T, F, E, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, T, F, E, E, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, E, F, T, E, E, F], [E, E, T, T, F, E, E, E, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2414 (And.intro z_2869 trivial))

theorem z_2871 : le (tf [E, E, T, T, F, E, E, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, T, E, E, F, E, E, F] [([E, E, T, E, F, T, E, E, E, E, T, E, E, F, E, E, F], [E, E, T, F, E, T, E, E, E, E, T, E, E, F, E, E, F]), ([E, E, T, T, F, E, E, E, E, E, E, T, E, F, E, E, F], [E, E, T, T, F, E, E, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2415 (And.intro z_2870 trivial))

theorem z_2872 : le (tf [E, E, T, T, F, E, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, T, E, E, E, E, F, E, F] [([E, E, T, E, F, T, E, E, E, T, E, E, E, E, F, E, F], [E, E, T, F, E, T, E, E, E, T, E, E, E, E, F, E, F]), ([E, E, T, T, F, E, E, E, E, E, T, E, E, E, F, E, F], [E, E, T, T, F, E, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2416 (And.intro z_2871 trivial))

theorem z_2873 : le (tf [E, E, T, T, F, E, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, T, E, E, E, E, E, E, F, F] [([E, E, T, E, F, T, E, E, T, E, E, E, E, E, E, F, F], [E, E, T, F, E, T, E, E, T, E, E, E, E, E, E, F, F]), ([E, E, T, T, F, E, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2863 (And.intro z_2872 trivial))

theorem z_2874 : le (tf [E, E, T, T, E, F, E, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, E, T, T, E, F, E, T, E, E, E, E, E, E, E, F, F] [([E, E, T, E, T, F, E, T, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, E, T, E, E, E, E, E, E, F, E, F]), ([E, E, T, T, E, F, E, E, T, E, E, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2311 (And.intro z_2873 trivial))

theorem z_2875 : le (tf [E, T, E, F, E, E, E, T, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, T, E, E, E, E, E, F, E, F] [([E, E, T, F, E, E, E, T, T, E, E, E, E, E, F, E, F], [E, E, T, F, E, E, E, T, T, E, E, E, E, F, E, E, F]), ([E, T, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1980 (And.intro z_2750 trivial))

theorem z_2876 : le (tf [E, T, E, F, E, E, T, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, T, E, E, E, E, E, E, F, F] [([E, E, T, F, E, E, T, E, T, E, E, E, E, E, E, F, F], [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F]), ([E, T, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F], [E, T, E, F, E, E, E, T, T, E, E, E, E, E, F, E, F]), ([E, T, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2224 (And.intro z_2875 (And.intro z_2761 trivial)))

theorem z_2877 : le (tf [E, T, E, E, F, E, T, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, T, E, E, E, E, E, E, E, F, F] [([E, E, T, E, F, E, T, T, E, E, E, E, E, E, E, F, F], [E, E, T, E, F, E, T, T, E, E, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2225 (And.intro z_2876 trivial))

theorem z_2878 : le (tf [E, T, E, E, F, E, T, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, T, E, E, E, E, E, F, E, F] [([E, E, T, E, F, E, T, E, T, E, E, E, E, E, F, E, F], [E, E, T, F, E, E, T, E, T, E, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, E, T, T, E, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, T, E, E, E, E, E, F, E, F]), ([E, T, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2224 (And.intro z_2875 (And.intro z_2761 trivial)))

theorem z_2879 : le (tf [E, T, E, E, F, E, T, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, E, T, E, E, E, F, E, E, F] [([E, E, T, E, F, E, T, E, E, T, E, E, E, F, E, E, F], [E, E, T, F, E, E, T, E, E, T, E, E, E, F, E, E, F]), ([E, T, E, E, F, E, E, T, E, T, E, E, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F]), ([E, T, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2223 (And.intro z_2750 (And.intro z_2760 trivial)))

theorem z_2880 : le (tf [E, T, E, E, F, E, T, E, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, E, E, T, E, F, E, E, E, F] [([E, E, T, E, F, E, T, E, E, E, T, E, F, E, E, E, F], [E, E, T, F, E, E, T, E, E, E, T, E, F, E, E, E, F]), ([E, T, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F]), ([E, T, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2222 (And.intro z_2749 (And.intro z_2759 trivial)))

theorem z_2881 : le (tf [E, E, T, E, F, E, E, T, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, T, F, E, E, T, E, E, E, E, F] [([E, E, E, T, F, E, E, T, F, E, E, T, E, E, E, E, F], [E, E, E, T, F, E, E, T, F, E, E, T, E, E, E, F, E]), ([E, E, T, E, F, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, F, E, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1731 (And.intro z_2369 (And.intro z_2287 trivial)))

theorem z_2882 : le (tf [E, E, T, E, F, E, T, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, E, F, E, T, E, E, E, E, F] [([E, E, E, T, F, E, T, E, E, F, E, T, E, E, E, E, F], [E, E, E, T, F, E, T, E, F, E, E, T, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, E, F, E, T, E, E, E, E, F], [E, E, T, E, F, E, E, T, F, E, E, T, E, E, E, E, F]), ([E, E, T, E, F, E, T, E, E, F, E, E, T, E, E, E, F], [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1773 (And.intro z_2881 (And.intro z_2294 trivial)))

theorem z_2883 : le (tf [E, E, T, E, F, E, T, E, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, E, F, E, E, E, T, E, E, E, F] [([E, E, E, T, F, E, T, E, F, E, E, E, T, E, E, E, F], [E, E, E, T, F, E, T, F, E, E, E, E, T, E, E, E, F]), ([E, E, T, E, F, E, E, T, F, E, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, E, T, E, F, E, T, E, F, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1772 (And.intro z_2287 (And.intro z_2293 trivial)))

theorem z_2884 : le (tf [E, E, F, E, T, E, E, F, T, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, T, E, E, E, E, T, E, E, F] [([E, E, F, E, E, T, E, F, T, E, E, E, E, T, E, E, F], [E, F, E, E, E, T, E, F, T, E, E, E, E, T, E, E, F]), ([E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, F, E, T, E, E, E, T, E, F, E]), ([E, E, F, E, T, E, E, F, T, E, E, E, E, E, T, E, F], [E, F, E, E, T, E, E, F, T, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1174 (And.intro z_2238 (And.intro z_1396 trivial)))

theorem z_2885 : le (tf [E, E, T, F, E, E, E, F, T, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, E, F, T, E, E, E, E, T, E, E, F] [([E, E, E, F, T, E, E, F, T, E, E, E, E, T, E, E, F], [E, E, F, E, T, E, E, F, T, E, E, E, E, T, E, E, F]), ([E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, E, F], [E, E, T, F, E, E, E, F, E, T, E, E, E, T, E, F, E]), ([E, E, T, F, E, E, E, F, T, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, E, F, T, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2884 (And.intro z_2242 (And.intro z_1961 trivial)))

theorem z_2886 : le (tf [E, E, T, E, F, E, T, F, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, T, F, E, E, E, E, E, T, E, E, F] [([E, E, E, T, F, E, T, F, E, E, E, E, E, T, E, E, F], [E, E, E, T, F, E, T, F, E, E, E, E, E, T, E, F, E]), ([E, E, T, E, F, E, E, F, T, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, E, F, T, E, E, E, E, T, E, E, F]), ([E, E, T, E, F, E, T, F, E, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1771 (And.intro z_2885 (And.intro z_2292 trivial)))

theorem z_2887 : le (tf [E, F, E, E, T, T, F, E, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, E, E, E, E, E, E, E, E, T, F] [([E, F, E, E, T, E, F, T, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2255 trivial)

theorem z_2888 : le (tf [E, E, F, E, T, T, F, E, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, E, E, E, E, E, E, E, T, E, F] [([E, E, F, E, T, E, F, T, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F]), ([E, E, F, E, T, T, F, E, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, T, F, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2256 (And.intro z_2887 trivial))

theorem z_2889 : le (tf [E, F, E, E, T, F, E, T, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, T, E, E, E, E, E, E, F, E, T] [([E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T], [F, E, E, E, E, F, T, T, E, E, E, E, E, E, F, E, T]), ([E, F, E, E, T, F, E, E, T, E, E, E, E, E, F, E, T], [F, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2253 (And.intro z_1288 trivial))

theorem z_2890 : le (tf [E, E, F, E, T, F, E, T, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, T, E, E, E, E, E, E, F, T, E] [([E, E, F, E, E, F, T, T, E, E, E, E, E, E, F, T, E], [E, F, E, E, E, F, T, T, E, E, E, E, E, E, F, T, E]), ([E, E, F, E, T, F, E, E, T, E, E, E, E, E, F, T, E], [E, F, E, E, T, F, E, E, T, E, E, E, E, E, F, T, E]), ([E, E, F, E, T, F, E, T, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2254 (And.intro z_1289 (And.intro z_2889 trivial)))

theorem z_2891 : le (tf [E, F, E, E, T, T, F, E, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, T, F, E, E, E, E, E, E, E, F, E, T] [([E, F, E, E, T, E, F, T, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, F, E, T, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2889 trivial)

theorem z_2892 : le (tf [E, E, F, E, T, T, F, E, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, E, E, E, E, E, E, E, F, T, E] [([E, E, F, E, T, E, F, T, E, E, E, E, E, E, F, T, E], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, F, T, E]), ([E, E, F, E, T, T, F, E, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, T, F, E, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2890 (And.intro z_2891 trivial))

theorem z_2893 : le (tf [E, E, T, F, F, E, E, T, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, T, E, E, E, E, E, E, F, E, T] [([E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, E, T], [E, E, T, F, F, E, E, E, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2280 trivial)

theorem z_2894 : le (tf [E, E, T, F, E, F, E, T, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, T, E, E, E, E, E, E, F, T, E] [([E, E, E, F, T, F, E, T, E, E, E, E, E, E, F, T, E], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, F, T, E]), ([E, E, T, F, E, F, E, E, T, E, E, E, E, E, F, T, E], [E, E, T, F, F, E, E, E, T, E, E, E, E, E, F, T, E]), ([E, E, T, F, E, F, E, T, E, E, E, E, E, E, F, E, T], [E, E, T, F, F, E, E, T, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2890 (And.intro z_2281 (And.intro z_2893 trivial)))

theorem z_2895 : le (tf [E, E, T, F, F, E, E, E, E, T, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, E, T, F, E, E, E, E, E, T] [([E, E, T, F, F, E, E, E, E, E, F, T, E, E, E, E, T], [E, E, T, F, F, E, E, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2107 trivial)

theorem z_2896 : le (tf [E, E, T, F, F, E, E, E, T, E, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, E, T, E, E, F, E, E, E, E, T] [([E, E, T, F, F, E, E, E, E, T, E, F, E, E, E, E, T], [E, E, T, F, F, E, E, E, E, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2895 trivial)

theorem z_2897 : le (tf [E, E, T, F, F, E, E, T, E, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, E, T, E, E, E, E, F, E, E, E, T] [([E, E, T, F, F, E, E, E, T, E, E, E, F, E, E, E, T], [E, E, T, F, F, E, E, E, T, E, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2896 trivial)

theorem z_2898 : le (tf [E, E, T, F, F, E, T, E, E, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, E, T, E, E, E, E, E, E, F, E, E, T] [([E, E, T, F, F, E, E, T, E, E, E, E, E, F, E, E, T], [E, E, T, F, F, E, E, T, E, E, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2897 trivial)

theorem z_2899 : le (tf [E, E, T, F, F, T, E, E, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, F, T, E, E, E, E, E, E, E, E, F, E, T] [([E, E, T, F, F, E, T, E, E, E, E, E, E, E, F, E, T], [E, E, T, F, F, E, T, E, E, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2898 trivial)

theorem z_2900 : le (tf [E, E, T, F, E, T, F, E, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, E, E, E, E, E, E, E, F, T, E] [([E, E, E, F, T, T, F, E, E, E, E, E, E, E, F, T, E], [E, E, F, E, T, T, F, E, E, E, E, E, E, E, F, T, E]), ([E, E, T, F, E, E, F, T, E, E, E, E, E, E, F, T, E], [E, E, T, F, E, F, E, T, E, E, E, E, E, E, F, T, E]), ([E, E, T, F, E, T, F, E, E, E, E, E, E, E, F, E, T], [E, E, T, F, F, T, E, E, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2892 (And.intro z_2894 (And.intro z_2899 trivial)))

theorem z_2901 : le (tf [E, E, T, F, E, T, F, E, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, F, E, E, E, E, E, E, E, T, E, F] [([E, E, E, F, T, T, F, E, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, T, F, E, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, E, F, T, E, E, E, E, E, E, T, E, F], [E, E, T, F, E, F, E, T, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, E, T, F, E, E, E, E, E, E, E, E, T, F], [E, E, T, F, E, T, F, E, E, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2888 (And.intro z_2285 (And.intro z_2900 trivial)))

theorem z_2902 : le (tf [E, E, T, F, T, E, F, E, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, F, E, E, E, E, E, E, E, E, T, F] [([E, E, T, F, E, T, F, E, E, E, E, E, E, E, E, T, F], [E, E, T, F, E, T, F, E, E, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2900 trivial)

theorem z_2903 : le (tf [E, E, T, F, T, E, E, F, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, F, T, E, E, F, E, E, E, E, E, E, T, E, F] [([E, E, T, F, E, T, E, F, E, E, E, E, E, E, T, E, F], [E, E, T, F, E, T, F, E, E, E, E, E, E, E, T, E, F]), ([E, E, T, F, T, E, E, F, E, E, E, E, E, E, E, T, F], [E, E, T, F, T, E, F, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2901 (And.intro z_2902 trivial))

theorem z_2904 : le (tf [E, E, T, E, T, F, E, F, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, F, E, E, E, E, E, T, E, E, F] [([E, E, E, T, T, F, E, F, E, E, E, E, E, T, E, E, F], [E, E, E, T, T, F, F, E, E, E, E, E, E, T, E, E, F]), ([E, E, T, E, E, F, T, F, E, E, E, E, E, T, E, E, F], [E, E, T, E, F, E, T, F, E, E, E, E, E, T, E, E, F]), ([E, E, T, E, T, F, E, F, E, E, E, E, E, E, T, E, F], [E, E, T, F, T, E, E, F, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1780 (And.intro z_2886 (And.intro z_2903 trivial)))

theorem z_2905 : le (tf [E, E, T, E, T, F, E, E, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, F, E, E, E, T, E, E, E, F] [([E, E, E, T, T, F, E, E, F, E, E, E, T, E, E, E, F], [E, E, E, T, T, F, E, F, E, E, E, E, T, E, E, E, F]), ([E, E, T, E, E, F, T, E, F, E, E, E, T, E, E, E, F], [E, E, T, E, F, E, T, E, F, E, E, E, T, E, E, E, F]), ([E, E, T, E, T, F, E, E, F, E, E, E, E, T, E, E, F], [E, E, T, E, T, F, E, F, E, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1781 (And.intro z_2883 (And.intro z_2904 trivial)))

theorem z_2906 : le (tf [E, E, T, E, T, F, E, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, T, F, E, E, E, F, E, T, E, E, E, E, F] [([E, E, E, T, T, F, E, E, E, F, E, T, E, E, E, E, F], [E, E, E, T, T, F, E, E, F, E, E, T, E, E, E, E, F]), ([E, E, T, E, E, F, T, E, E, F, E, T, E, E, E, E, F], [E, E, T, E, F, E, T, E, E, F, E, T, E, E, E, E, F]), ([E, E, T, E, T, F, E, E, E, F, E, E, T, E, E, E, F], [E, E, T, E, T, F, E, E, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1782 (And.intro z_2882 (And.intro z_2905 trivial)))

theorem z_2907 : le (tf [E, T, E, F, E, E, E, E, F, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, E, E, T, T, E, F, E, E] [([E, E, T, F, E, E, E, E, F, E, E, T, T, E, F, E, E], [E, E, T, F, E, E, E, F, E, E, E, T, T, E, F, E, E]), ([E, T, E, F, E, E, E, E, F, E, E, T, E, T, F, E, E], [E, T, E, F, E, E, E, E, F, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2240 (And.intro z_2815 trivial))

theorem z_2908 : le (tf [E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E] [([E, E, T, F, E, E, E, E, F, E, T, E, T, E, E, F, E], [E, E, T, F, E, E, E, F, E, E, T, E, T, E, E, F, E]), ([E, T, E, F, E, E, E, E, F, E, E, T, T, E, E, F, E], [E, T, E, F, E, E, E, E, F, E, E, T, T, E, F, E, E]), ([E, T, E, F, E, E, E, E, F, E, T, E, E, T, E, F, E], [E, T, E, F, E, E, E, E, F, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2241 (And.intro z_2907 (And.intro z_2817 trivial)))

theorem z_2909 : le (tf [E, T, E, F, E, E, E, E, F, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, E, T, T, E, E, E, E, F] [([E, E, T, F, E, E, E, E, F, E, T, T, E, E, E, E, F], [E, E, T, F, E, E, E, F, E, E, T, T, E, E, E, E, F]), ([E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2368 (And.intro z_2908 trivial))

theorem z_2910 : le (tf [E, T, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F] [([E, E, T, F, E, E, E, E, F, T, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, F, E, T, E, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E]), ([E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, E, F, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2243 (And.intro z_2908 (And.intro z_2818 trivial)))

theorem z_2911 : le (tf [E, T, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F] [([E, E, T, E, F, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, T, E, E, F, E, E, E, F, E, T, T, E, E, E, E, F], [E, T, E, F, E, E, E, E, F, E, T, T, E, E, E, E, F]), ([E, T, E, E, F, E, E, E, F, T, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2369 (And.intro z_2909 (And.intro z_2910 trivial)))

theorem z_2912 : le (tf [E, T, E, E, F, E, E, T, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, T, F, E, E, E, T, E, E, E, F] [([E, E, T, E, F, E, E, T, F, E, E, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, F, E, E, E, T, E, E, E, F]), ([E, T, E, E, F, E, E, E, F, T, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, E, F, T, E, E, T, E, E, E, F]), ([E, T, E, E, F, E, E, T, F, E, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2287 (And.intro z_2910 (And.intro z_2822 trivial)))

theorem z_2913 : le (tf [E, T, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F] [([E, E, T, E, E, F, E, T, F, E, E, T, E, E, E, E, F], [E, E, T, E, F, E, E, T, F, E, E, T, E, E, E, E, F]), ([E, T, E, E, E, F, E, E, F, T, E, T, E, E, E, E, F], [E, T, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, T, E, E, E, F, E, T, F, E, E, E, T, E, E, E, F], [E, T, E, E, F, E, E, T, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2881 (And.intro z_2911 (And.intro z_2912 trivial)))

theorem z_2914 : le (tf [E, T, E, E, F, E, T, E, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, E, F, E, E, T, E, E, E, F] [([E, E, T, E, F, E, T, E, E, F, E, E, T, E, E, E, F], [E, E, T, F, E, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, T, E, E, F, E, E, T, E, F, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F]), ([E, T, E, E, F, E, T, E, E, F, E, E, E, T, E, E, F], [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2294 (And.intro z_2823 (And.intro z_2826 trivial)))

theorem z_2915 : le (tf [E, T, E, E, E, F, T, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, T, E, E, F, E, T, E, E, E, E, F] [([E, E, T, E, E, F, T, E, E, F, E, T, E, E, E, E, F], [E, E, T, E, F, E, T, E, E, F, E, T, E, E, E, E, F]), ([E, T, E, E, E, F, E, T, E, F, E, T, E, E, E, E, F], [E, T, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F]), ([E, T, E, E, E, F, T, E, E, F, E, E, T, E, E, E, F], [E, T, E, E, F, E, T, E, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2882 (And.intro z_2913 (And.intro z_2914 trivial)))

theorem z_2916 : le (tf [E, T, E, F, E, E, T, E, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, E, F, E, E, E, E, E, T, E, F] [([E, E, T, F, E, E, T, E, F, E, E, E, E, E, T, E, F], [E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, E, F]), ([E, T, E, F, E, E, E, T, F, E, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F]), ([E, T, E, F, E, E, T, E, F, E, E, E, E, E, E, T, F], [E, T, F, E, E, E, T, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2292 (And.intro z_2821 (And.intro z_2824 trivial)))

theorem z_2917 : le (tf [E, T, E, E, F, E, T, E, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, T, E, F, E, E, E, E, T, E, E, F] [([E, E, T, E, F, E, T, E, F, E, E, E, E, T, E, E, F], [E, E, T, F, E, E, T, E, F, E, E, E, E, T, E, E, F]), ([E, T, E, E, F, E, E, T, F, E, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F]), ([E, T, E, E, F, E, T, E, F, E, E, E, E, E, T, E, F], [E, T, E, F, E, E, T, E, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2293 (And.intro z_2822 (And.intro z_2916 trivial)))

theorem z_2918 : le (tf [F, E, E, E, E, E, F, E, T, T, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, T, E, F, E, E, T, E, E] [([F, E, E, E, E, E, F, E, T, E, T, F, E, E, T, E, E], [F, E, E, E, E, F, E, E, T, E, T, F, E, E, T, E, E]), ([F, E, E, E, E, E, F, E, T, T, E, F, E, E, E, T, E], [F, E, E, E, E, F, E, E, T, T, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_579 (And.intro z_1622 trivial))

theorem z_2919 : le (tf [E, F, E, E, E, E, F, T, E, T, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, T, E, F, E, E, T, E, E] [([E, F, E, E, E, E, F, E, T, T, E, F, E, E, T, E, E], [F, E, E, E, E, E, F, E, T, T, E, F, E, E, T, E, E]), ([E, F, E, E, E, E, F, T, E, E, T, F, E, E, T, E, E], [F, E, E, E, E, E, F, T, E, E, T, F, E, E, T, E, E]), ([E, F, E, E, E, E, F, T, E, T, E, F, E, E, E, T, E], [F, E, E, E, E, E, F, T, E, T, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2918 (And.intro z_582 (And.intro z_1624 trivial)))

theorem z_2920 : le (tf [E, E, F, E, E, E, F, T, T, E, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, T, E, E, F, E, E, T, E, E] [([E, E, F, E, E, E, F, T, E, T, E, F, E, E, T, E, E], [E, F, E, E, E, E, F, T, E, T, E, F, E, E, T, E, E]), ([E, E, F, E, E, E, F, T, T, E, E, F, E, E, E, T, E], [E, F, E, E, E, E, F, T, T, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2919 (And.intro z_1759 trivial))

theorem z_2921 : le (tf [E, F, E, E, E, E, F, E, T, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, E, T, T, F, E, E, E, T, E, E] [([E, F, E, E, E, E, F, E, T, E, F, T, E, E, T, E, E], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, T, E, E]), ([E, F, E, E, E, E, F, E, T, T, F, E, E, E, E, T, E], [F, E, E, E, E, E, F, E, T, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_623 (And.intro z_1693 trivial))

theorem z_2922 : le (tf [F, E, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E] [([F, E, E, E, E, E, F, E, T, E, F, E, T, E, T, E, E], [F, E, E, E, E, F, E, E, T, E, F, E, T, E, T, E, E]), ([F, E, E, E, E, E, F, T, E, E, F, E, E, T, T, E, E], [F, E, E, E, E, F, E, T, E, E, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, F, T, E, E, F, E, T, E, E, T, E], [F, E, E, E, E, F, E, T, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_620 (And.intro z_826 (And.intro z_830 trivial)))

theorem z_2923 : le (tf [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E] [([E, F, E, E, E, E, F, E, T, E, F, T, E, E, T, E, E], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, T, E, E]), ([E, F, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E]), ([E, F, E, E, E, E, F, T, E, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, F, T, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_623 (And.intro z_2922 (And.intro z_1694 trivial)))

theorem z_2924 : le (tf [E, E, F, E, E, E, F, T, E, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, E, T, F, E, E, E, T, E, E] [([E, E, F, E, E, E, F, E, T, T, F, E, E, E, T, E, E], [E, F, E, E, E, E, F, E, T, T, F, E, E, E, T, E, E]), ([E, E, F, E, E, E, F, T, E, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E]), ([E, E, F, E, E, E, F, T, E, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, F, T, E, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2921 (And.intro z_2923 (And.intro z_1696 trivial)))

theorem z_2925 : le (tf [E, E, F, E, E, T, F, E, E, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, F, E, E, E, F, T, E, E, T, E, E] [([E, E, F, E, E, E, F, T, E, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E]), ([E, E, F, E, E, T, F, E, E, E, F, E, T, E, T, E, E], [E, E, F, E, F, T, E, E, E, E, F, E, T, E, T, E, E]), ([E, E, F, E, E, T, F, E, E, E, F, T, E, E, E, T, E], [E, F, E, E, E, T, F, E, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2923 (And.intro z_2776 (And.intro z_1697 trivial)))

theorem z_2926 : le (tf [E, E, E, F, E, T, F, E, E, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, E, T, F, E, E, E, T, E, E] [([E, E, E, F, E, E, F, T, E, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, F, T, E, T, F, E, E, E, T, E, E]), ([E, E, E, F, E, T, F, E, E, E, F, T, E, E, T, E, E], [E, E, F, E, E, T, F, E, E, E, F, T, E, E, T, E, E]), ([E, E, E, F, E, T, F, E, E, T, F, E, E, E, E, T, E], [E, E, F, E, E, T, F, E, E, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2924 (And.intro z_2925 (And.intro z_1699 trivial)))

theorem z_2927 : le (tf [E, E, E, F, E, T, F, E, T, E, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, T, E, E, F, E, E, T, E, E] [([E, E, E, F, E, E, F, T, T, E, E, F, E, E, T, E, E], [E, E, F, E, E, E, F, T, T, E, E, F, E, E, T, E, E]), ([E, E, E, F, E, T, F, E, E, T, E, F, E, E, T, E, E], [E, E, E, F, E, T, F, E, E, T, F, E, E, E, T, E, E]), ([E, E, E, F, E, T, F, E, T, E, E, F, E, E, E, T, E], [E, E, F, E, E, T, F, E, T, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2920 (And.intro z_2926 (And.intro z_1761 trivial)))

theorem z_2928 : le (tf [E, E, E, F, E, T, T, F, E, E, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, T, F, E, E, E, F, E, E, T, E, E] [([E, E, E, F, E, T, E, F, T, E, E, F, E, E, T, E, E], [E, E, E, F, E, T, F, E, T, E, E, F, E, E, T, E, E]), ([E, E, E, F, E, T, T, F, E, E, E, F, E, E, E, T, E], [E, E, F, E, E, T, T, F, E, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2927 (And.intro z_1763 trivial))

theorem z_2929 : le (tf [E, E, E, F, T, F, E, E, E, T, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, E, T, E, E, F, E, T, E, E] [([E, E, E, F, E, F, T, E, E, T, E, E, F, E, T, E, E], [E, E, F, E, E, F, T, E, E, T, E, E, F, E, T, E, E]), ([E, E, E, F, T, F, E, E, E, E, T, E, F, E, T, E, E], [E, E, F, E, T, F, E, E, E, E, T, E, F, E, T, E, E]), ([E, E, E, F, T, F, E, E, E, T, E, E, F, E, E, T, E], [E, E, F, E, T, F, E, E, E, T, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1260 (And.intro z_1263 (And.intro z_1616 trivial)))

theorem z_2930 : le (tf [E, E, E, F, T, E, F, E, T, E, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, F, E, T, E, E, E, F, E, T, E, E] [([E, E, E, F, E, T, F, E, T, E, E, E, F, E, T, E, E], [E, E, E, F, E, T, F, E, T, E, E, F, E, E, T, E, E]), ([E, E, E, F, T, E, F, E, E, T, E, E, F, E, T, E, E], [E, E, E, F, T, F, E, E, E, T, E, E, F, E, T, E, E]), ([E, E, E, F, T, E, F, E, T, E, E, E, F, E, E, T, E], [E, E, F, E, T, E, F, E, T, E, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2927 (And.intro z_2929 (And.intro z_1765 trivial)))

theorem z_2931 : le (tf [E, E, E, F, T, E, T, F, E, E, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, T, F, E, E, E, E, F, E, T, E, E] [([E, E, E, F, E, T, T, F, E, E, E, E, F, E, T, E, E], [E, E, E, F, E, T, T, F, E, E, E, F, E, E, T, E, E]), ([E, E, E, F, T, E, E, F, T, E, E, E, F, E, T, E, E], [E, E, E, F, T, E, F, E, T, E, E, E, F, E, T, E, E]), ([E, E, E, F, T, E, T, F, E, E, E, E, F, E, E, T, E], [E, E, F, E, T, E, T, F, E, E, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2928 (And.intro z_2930 (And.intro z_1767 trivial)))

theorem z_2932 : le (tf [E, E, T, F, E, F, E, E, E, T, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, T, E, E, E, F, T, E, E] [([E, E, E, F, T, F, E, E, E, T, E, E, E, F, T, E, E], [E, E, F, E, T, F, E, E, E, T, E, E, E, F, T, E, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, E, F, T, E, E], [E, E, T, F, F, E, E, E, E, E, T, E, E, F, T, E, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, E, F, E, T, E], [E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1266 (And.intro z_2262 (And.intro z_2279 trivial)))

theorem z_2933 : le (tf [E, E, T, F, E, F, E, E, T, E, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, T, E, E, E, E, F, E, T, E] [([E, E, E, F, T, F, E, E, T, E, E, E, E, F, E, T, E], [E, E, F, E, T, F, E, E, T, E, E, E, E, F, E, T, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, E, F, E, T, E], [E, E, T, F, F, E, E, E, E, T, E, E, E, F, E, T, E]), ([E, E, T, F, E, F, E, E, T, E, E, E, E, F, E, E, T], [E, E, T, F, F, E, E, E, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1754 (And.intro z_2279 (And.intro z_2280 trivial)))

theorem z_2934 : le (tf [E, E, T, F, E, E, F, E, T, E, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, T, E, E, E, E, F, T, E, E] [([E, E, E, F, T, E, F, E, T, E, E, E, E, F, T, E, E], [E, E, E, F, T, E, F, E, T, E, E, E, F, E, T, E, E]), ([E, E, T, F, E, E, F, E, E, T, E, E, E, F, T, E, E], [E, E, T, F, E, F, E, E, E, T, E, E, E, F, T, E, E]), ([E, E, T, F, E, E, F, E, T, E, E, E, E, F, E, T, E], [E, E, T, F, E, F, E, E, T, E, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2930 (And.intro z_2932 (And.intro z_2933 trivial)))

theorem z_2935 : le (tf [E, E, T, F, E, F, E, E, E, T, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, E, T, E, E, F, E, E, T, E] [([E, E, E, F, T, F, E, E, E, T, E, E, F, E, E, T, E], [E, E, F, E, T, F, E, E, E, T, E, E, F, E, E, T, E]), ([E, E, T, F, E, F, E, E, E, E, T, E, F, E, E, T, E], [E, E, T, F, F, E, E, E, E, E, T, E, F, E, E, T, E]), ([E, E, T, F, E, F, E, E, E, T, E, E, F, E, E, E, T], [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1616 (And.intro z_2261 (And.intro z_2278 trivial)))

theorem z_2936 : le (tf [F, E, E, E, E, F, E, T, T, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, T, T, E, E, E, F, E, E, E, T] [([F, E, E, E, E, F, E, T, E, T, E, E, F, E, E, E, T], [F, E, E, E, F, E, E, T, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_587 trivial)

theorem z_2937 : le (tf [E, F, E, E, E, F, T, E, T, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, T, E, E, E, F, E, E, E, T] [([E, F, E, E, E, F, E, T, T, E, E, E, F, E, E, E, T], [F, E, E, E, E, F, E, T, T, E, E, E, F, E, E, E, T]), ([E, F, E, E, E, F, T, E, E, T, E, E, F, E, E, E, T], [F, E, E, E, E, F, T, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2936 (And.intro z_726 trivial))

theorem z_2938 : le (tf [E, E, F, E, T, F, E, E, T, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, T, E, E, E, F, E, E, E, T] [([E, E, F, E, E, F, T, E, T, E, E, E, F, E, E, E, T], [E, F, E, E, E, F, T, E, T, E, E, E, F, E, E, E, T]), ([E, E, F, E, T, F, E, E, E, T, E, E, F, E, E, E, T], [E, F, E, E, T, F, E, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2937 (And.intro z_1615 trivial))

theorem z_2939 : le (tf [E, E, T, F, E, F, E, E, T, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, E, E, T, E, E, E, F, E, E, E, T] [([E, E, E, F, T, F, E, E, T, E, E, E, F, E, E, E, T], [E, E, F, E, T, F, E, E, T, E, E, E, F, E, E, E, T]), ([E, E, T, F, E, F, E, E, E, T, E, E, F, E, E, E, T], [E, E, T, F, F, E, E, E, E, T, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2938 (And.intro z_2278 trivial))

theorem z_2940 : le (tf [E, E, T, F, E, E, F, E, T, E, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, F, E, T, E, E, E, F, E, E, T, E] [([E, E, E, F, T, E, F, E, T, E, E, E, F, E, E, T, E], [E, E, F, E, T, E, F, E, T, E, E, E, F, E, E, T, E]), ([E, E, T, F, E, E, F, E, E, T, E, E, F, E, E, T, E], [E, E, T, F, E, F, E, E, E, T, E, E, F, E, E, T, E]), ([E, E, T, F, E, E, F, E, T, E, E, E, F, E, E, E, T], [E, E, T, F, E, F, E, E, T, E, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1765 (And.intro z_2935 (And.intro z_2939 trivial)))

theorem z_2941 : le (tf [F, E, E, E, E, F, E, E, F, T, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, F, T, T, E, E, E, E, E, T] [([F, E, E, E, E, F, E, E, F, T, E, T, E, E, E, E, T], [F, E, E, E, F, E, E, E, F, T, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_680 trivial)

theorem z_2942 : le (tf [E, F, E, E, E, F, E, T, F, E, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, F, E, T, E, E, E, E, E, T] [([E, F, E, E, E, F, E, E, F, T, T, E, E, E, E, E, T], [F, E, E, E, E, F, E, E, F, T, T, E, E, E, E, E, T]), ([E, F, E, E, E, F, E, T, F, E, E, T, E, E, E, E, T], [F, E, E, E, E, F, E, T, F, E, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2941 (And.intro z_681 trivial))

theorem z_2943 : le (tf [E, F, E, E, E, F, E, T, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, E, T, T, F, E, E, E, E, E, E, T] [([E, F, E, E, E, F, E, T, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, E, T, F, E, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2942 trivial)

theorem z_2944 : le (tf [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T] [([E, F, E, E, E, F, E, T, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, E, T, F, E, T, E, E, E, E, E, T]), ([E, F, E, E, E, F, T, E, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, F, T, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2942 (And.intro z_682 trivial))

theorem z_2945 : le (tf [E, E, F, E, E, F, T, E, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, E, T, F, E, E, E, E, E, E, T] [([E, E, F, E, E, F, E, T, T, F, E, E, E, E, E, E, T], [E, F, E, E, E, F, E, T, T, F, E, E, E, E, E, E, T]), ([E, E, F, E, E, F, T, E, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2943 (And.intro z_2944 trivial))

theorem z_2946 : le (tf [E, E, F, E, E, F, T, T, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, F, T, T, E, E, F, E, E, E, E, E, T] [([E, E, F, E, E, F, T, E, T, E, F, E, E, E, E, E, T], [E, E, F, E, E, F, T, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2945 trivial)

theorem z_2947 : le (tf [E, F, E, E, T, F, E, E, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, E, E, F, E, T, E, E, E, E, T] [([E, F, E, E, E, F, T, E, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, F, T, E, E, F, E, T, E, E, E, E, T]), ([E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, T, F, E, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_682 (And.intro z_1225 trivial))

theorem z_2948 : le (tf [E, E, F, E, T, F, E, E, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, E, F, T, E, E, E, E, E, T] [([E, E, F, E, E, F, T, E, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T]), ([E, E, F, E, T, F, E, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, T, F, E, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 (And.intro z_2947 trivial))

theorem z_2949 : le (tf [E, E, E, F, T, F, E, E, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, E, T, F, E, E, E, E, E, E, T] [([E, E, E, F, E, F, T, E, T, F, E, E, E, E, E, E, T], [E, E, F, E, E, F, T, E, T, F, E, E, E, E, E, E, T]), ([E, E, E, F, T, F, E, E, E, F, T, E, E, E, E, E, T], [E, E, F, E, T, F, E, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2945 (And.intro z_2948 trivial))

theorem z_2950 : le (tf [E, E, E, F, T, F, E, T, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, T, E, E, F, E, E, E, E, E, T] [([E, E, E, F, E, F, T, T, E, E, F, E, E, E, E, E, T], [E, E, F, E, E, F, T, T, E, E, F, E, E, E, E, E, T]), ([E, E, E, F, T, F, E, E, T, E, F, E, E, E, E, E, T], [E, E, E, F, T, F, E, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2946 (And.intro z_2949 trivial))

theorem z_2951 : le (tf [E, E, E, F, T, F, T, E, E, E, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, T, E, E, E, E, F, E, E, E, E, T] [([E, E, E, F, T, F, E, T, E, E, E, F, E, E, E, E, T], [E, E, E, F, T, F, E, T, E, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2950 trivial)

theorem z_2952 : le (tf [E, E, T, F, E, F, T, E, E, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, E, F, T, E, E, E, E, E, F, E, E, E, T] [([E, E, E, F, T, F, T, E, E, E, E, E, F, E, E, E, T], [E, E, E, F, T, F, T, E, E, E, E, F, E, E, E, E, T]), ([E, E, T, F, E, F, E, T, E, E, E, E, F, E, E, E, T], [E, E, T, F, F, E, E, T, E, E, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2951 (And.intro z_2897 trivial))

theorem z_2953 : le (tf [E, E, T, F, E, E, T, F, E, E, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, F, E, E, E, E, F, E, E, T, E] [([E, E, E, F, T, E, T, F, E, E, E, E, F, E, E, T, E], [E, E, F, E, T, E, T, F, E, E, E, E, F, E, E, T, E]), ([E, E, T, F, E, E, E, F, T, E, E, E, F, E, E, T, E], [E, E, T, F, E, E, F, E, T, E, E, E, F, E, E, T, E]), ([E, E, T, F, E, E, T, F, E, E, E, E, F, E, E, E, T], [E, E, T, F, E, F, T, E, E, E, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1767 (And.intro z_2940 (And.intro z_2952 trivial)))

theorem z_2954 : le (tf [E, E, T, F, E, E, T, F, E, E, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, F, E, E, E, E, E, F, T, E, E] [([E, E, E, F, T, E, T, F, E, E, E, E, E, F, T, E, E], [E, E, E, F, T, E, T, F, E, E, E, E, F, E, T, E, E]), ([E, E, T, F, E, E, E, F, T, E, E, E, E, F, T, E, E], [E, E, T, F, E, E, F, E, T, E, E, E, E, F, T, E, E]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, F, E, T, E], [E, E, T, F, E, E, T, F, E, E, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2931 (And.intro z_2934 (And.intro z_2953 trivial)))

theorem z_2955 : le (tf [F, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, T] [([F, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, T], [F, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, T]), ([F, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, T], [F, E, E, T, E, F, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1288 (And.intro z_1290 trivial))

theorem z_2956 : le (tf [F, E, T, E, E, E, F, E, T, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, T, E, E, E, E, E, E, F, T] [([F, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, T], [F, E, E, T, E, F, E, E, T, E, E, E, E, E, E, F, T]), ([F, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, T], [F, E, T, E, E, E, F, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2955 (And.intro z_2119 trivial))

theorem z_2957 : le (tf [F, T, E, E, E, E, E, F, T, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, E, F, T, E, E, E, E, E, E, F, T] [([F, E, T, E, E, E, E, F, T, E, E, E, E, E, E, F, T], [F, E, T, E, E, E, F, E, T, E, E, E, E, E, E, F, T]), ([F, T, E, E, E, E, E, F, E, T, E, E, E, E, E, F, T], [F, T, E, E, E, E, F, E, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2956 (And.intro z_2788 trivial))

theorem z_2958 : le (tf [E, T, F, E, E, E, E, F, T, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, F, T, E, E, E, E, E, T, F, E] [([E, E, F, T, E, E, E, F, T, E, E, E, E, E, T, F, E], [E, E, F, T, E, E, F, E, T, E, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E], [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E]), ([E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, F, T], [F, T, E, E, E, E, E, F, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1480 (And.intro z_2789 (And.intro z_2957 trivial)))

theorem z_2959 : le (tf [F, E, E, E, E, T, T, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, T, F, E, E, E, E, E, E, F, E, T] [([F, E, E, E, E, T, E, F, T, E, E, E, E, E, F, E, T], [F, E, E, E, E, T, F, E, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1340 trivial)

theorem z_2960 : le (tf [F, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, T] [([F, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, T], [F, E, E, E, E, T, F, E, T, E, E, E, E, E, F, E, T]), ([F, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, T], [F, E, E, E, T, F, E, E, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1340 (And.intro z_1270 trivial))

theorem z_2961 : le (tf [F, E, E, E, T, E, T, F, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, T, F, E, E, E, E, E, E, E, F, T] [([F, E, E, E, E, T, T, F, E, E, E, E, E, E, E, F, T], [F, E, E, E, E, T, T, F, E, E, E, E, E, E, F, E, T]), ([F, E, E, E, T, E, E, F, T, E, E, E, E, E, E, F, T], [F, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2959 (And.intro z_2960 trivial))

theorem z_2962 : le (tf [E, F, E, T, E, E, T, F, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, T, F, E, E, E, E, E, E, E, F, T] [([E, F, E, E, T, E, T, F, E, E, E, E, E, E, E, F, T], [F, E, E, E, T, E, T, F, E, E, E, E, E, E, E, F, T]), ([E, F, E, T, E, E, E, F, T, E, E, E, E, E, E, F, T], [E, F, E, T, E, E, F, E, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2961 (And.intro z_1479 trivial))

theorem z_2963 : le (tf [E, T, F, E, E, E, T, F, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, F, E, E, E, E, E, E, E, F, T] [([E, E, F, T, E, E, T, F, E, E, E, E, E, E, E, F, T], [E, F, E, T, E, E, T, F, E, E, E, E, E, E, E, F, T]), ([E, T, F, E, E, E, E, F, T, E, E, E, E, E, E, F, T], [F, T, E, E, E, E, E, F, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2962 (And.intro z_2957 trivial))

theorem z_2964 : le (tf [E, T, E, F, E, E, T, F, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, T, F, E, E, E, E, E, E, T, F, E] [([E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, F, E], [E, E, T, F, E, E, T, F, E, E, E, E, E, F, T, E, E]), ([E, T, E, F, E, E, E, F, T, E, E, E, E, E, T, F, E], [E, T, F, E, E, E, E, F, T, E, E, E, E, E, T, F, E]), ([E, T, E, F, E, E, T, F, E, E, E, E, E, E, E, F, T], [E, T, F, E, E, E, T, F, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2954 (And.intro z_2958 (And.intro z_2963 trivial)))

theorem z_2965 : le (tf [E, E, F, T, E, T, F, E, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, F, E, E, E, E, E, E, E, E, T, F] [([E, E, F, E, T, T, F, E, E, E, E, E, E, E, E, T, F], [E, F, E, E, T, T, F, E, E, E, E, E, E, E, E, T, F]), ([E, E, F, T, E, E, F, T, E, E, E, E, E, E, E, T, F], [E, F, E, T, E, E, F, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2887 (And.intro z_2819 trivial))

theorem z_2966 : le (tf [E, T, F, F, E, E, E, E, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, E, E, E, T, E, E, E, F, E, T] [([E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, E, T], [E, T, F, F, E, E, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2807 trivial)

theorem z_2967 : le (tf [E, T, F, E, F, E, E, E, E, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, E, T, E, E, E, F, T, E] [([E, E, F, T, F, E, E, E, E, E, T, E, E, E, F, T, E], [E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, T, E]), ([E, T, F, E, F, E, E, E, E, E, E, T, E, E, F, T, E], [E, T, F, F, E, E, E, E, E, E, E, T, E, E, F, T, E]), ([E, T, F, E, F, E, E, E, E, E, T, E, E, E, F, E, T], [E, T, F, F, E, E, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2805 (And.intro z_2808 (And.intro z_2966 trivial)))

theorem z_2968 : le (tf [E, T, F, E, F, E, E, E, E, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, T, E, E, E, E, F, E, T] [([E, E, F, T, F, E, E, E, E, T, E, E, E, E, F, E, T], [E, F, E, T, F, E, E, E, E, T, E, E, E, E, F, E, T]), ([E, T, F, E, F, E, E, E, E, E, T, E, E, E, F, E, T], [E, T, F, F, E, E, E, E, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2272 (And.intro z_2966 trivial))

theorem z_2969 : le (tf [E, T, F, E, E, F, E, E, E, T, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, T, E, E, E, E, F, T, E] [([E, E, F, T, E, F, E, E, E, T, E, E, E, E, F, T, E], [E, F, E, T, E, F, E, E, E, T, E, E, E, E, F, T, E]), ([E, T, F, E, E, F, E, E, E, E, T, E, E, E, F, T, E], [E, T, F, E, F, E, E, E, E, E, T, E, E, E, F, T, E]), ([E, T, F, E, E, F, E, E, E, T, E, E, E, E, F, E, T], [E, T, F, E, F, E, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1291 (And.intro z_2967 (And.intro z_2968 trivial)))

theorem z_2970 : le (tf [E, F, E, T, E, F, E, E, T, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, E, E, T, E, E, E, E, E, F, E, T] [([E, F, E, E, T, F, E, E, T, E, E, E, E, E, F, E, T], [F, E, E, E, T, F, E, E, T, E, E, E, E, E, F, E, T]), ([E, F, E, T, E, F, E, E, E, T, E, E, E, E, F, E, T], [F, E, E, T, E, F, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1288 (And.intro z_1290 trivial))

theorem z_2971 : le (tf [E, T, F, E, E, F, E, E, T, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, T, E, E, E, E, E, F, E, T] [([E, E, F, T, E, F, E, E, T, E, E, E, E, E, F, E, T], [E, F, E, T, E, F, E, E, T, E, E, E, E, E, F, E, T]), ([E, T, F, E, E, F, E, E, E, T, E, E, E, E, F, E, T], [E, T, F, E, F, E, E, E, E, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2970 (And.intro z_2968 trivial))

theorem z_2972 : le (tf [E, T, F, E, E, E, F, E, T, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, T, E, E, E, E, E, F, T, E] [([E, E, F, T, E, E, F, E, T, E, E, E, E, E, F, T, E], [E, E, F, T, E, E, F, E, T, E, E, E, E, F, E, T, E]), ([E, T, F, E, E, E, F, E, E, T, E, E, E, E, F, T, E], [E, T, F, E, E, F, E, E, E, T, E, E, E, E, F, T, E]), ([E, T, F, E, E, E, F, E, T, E, E, E, E, E, F, E, T], [E, T, F, E, E, F, E, E, T, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1756 (And.intro z_2969 (And.intro z_2971 trivial)))

theorem z_2973 : le (tf [E, F, E, T, E, F, E, E, E, T, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, F, E, E, E, T, E, E, E, F, E, E, T] [([E, F, E, E, T, F, E, E, E, T, E, E, E, F, E, E, T], [F, E, E, E, T, F, E, E, E, T, E, E, E, F, E, E, T]), ([E, F, E, T, E, F, E, E, E, E, T, E, E, F, E, E, T], [F, E, E, T, E, F, E, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_1267 trivial))

theorem z_2974 : le (tf [E, T, F, E, F, E, E, E, E, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, E, E, E, E, T, E, E, F, E, E, T] [([E, E, F, T, F, E, E, E, E, E, T, E, E, F, E, E, T], [E, F, E, T, F, E, E, E, E, E, T, E, E, F, E, E, T]), ([E, T, F, E, F, E, E, E, E, E, E, T, E, F, E, E, T], [E, T, F, F, E, E, E, E, E, E, E, T, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2271 (And.intro z_2807 trivial))

theorem z_2975 : le (tf [E, T, F, E, E, F, E, E, E, T, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, F, E, E, E, T, E, E, E, F, E, E, T] [([E, E, F, T, E, F, E, E, E, T, E, E, E, F, E, E, T], [E, F, E, T, E, F, E, E, E, T, E, E, E, F, E, E, T]), ([E, T, F, E, E, F, E, E, E, E, T, E, E, F, E, E, T], [E, T, F, E, F, E, E, E, E, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2973 (And.intro z_2974 trivial))

theorem z_2976 : le (tf [E, T, F, E, E, E, F, E, T, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, F, E, T, E, E, E, E, F, E, E, T] [([E, E, F, T, E, E, F, E, T, E, E, E, E, F, E, E, T], [E, F, E, T, E, E, F, E, T, E, E, E, E, F, E, E, T]), ([E, T, F, E, E, E, F, E, E, T, E, E, E, F, E, E, T], [E, T, F, E, E, F, E, E, E, T, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1755 (And.intro z_2975 trivial))

theorem z_2977 : le (tf [E, T, F, E, E, E, T, F, E, E, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, F, E, E, E, E, E, F, E, E, T] [([E, E, F, T, E, E, T, F, E, E, E, E, E, F, E, E, T], [E, F, E, T, E, E, T, F, E, E, E, E, E, F, E, E, T]), ([E, T, F, E, E, E, E, F, T, E, E, E, E, F, E, E, T], [E, T, F, E, E, E, F, E, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1768 (And.intro z_2976 trivial))

theorem z_2978 : le (tf [E, T, F, E, E, E, T, F, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, T, F, E, E, E, E, E, E, F, T, E] [([E, E, F, T, E, E, T, F, E, E, E, E, E, E, F, T, E], [E, E, F, T, E, E, T, F, E, E, E, E, E, F, E, T, E]), ([E, T, F, E, E, E, E, F, T, E, E, E, E, E, F, T, E], [E, T, F, E, E, E, F, E, T, E, E, E, E, E, F, T, E]), ([E, T, F, E, E, E, T, F, E, E, E, E, E, E, F, E, T], [E, T, F, E, E, E, T, F, E, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1769 (And.intro z_2972 (And.intro z_2977 trivial)))

theorem z_2979 : le (tf [E, T, F, E, E, T, E, F, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, F, E, E, E, E, E, E, E, T, F] [([E, E, F, T, E, T, E, F, E, E, E, E, E, E, E, T, F], [E, E, F, T, E, T, F, E, E, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, E, T, F, E, E, E, E, E, E, E, T, F], [E, T, F, E, E, E, T, F, E, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2965 (And.intro z_2978 trivial))

theorem z_2980 : le (tf [E, T, E, F, E, T, E, F, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, F, E, E, E, E, E, E, T, E, F] [([E, E, T, F, E, T, E, F, E, E, E, E, E, E, T, E, F], [E, E, T, F, E, T, F, E, E, E, E, E, E, E, T, E, F]), ([E, T, E, F, E, E, T, F, E, E, E, E, E, E, T, E, F], [E, T, E, F, E, E, T, F, E, E, E, E, E, E, T, F, E]), ([E, T, E, F, E, T, E, F, E, E, E, E, E, E, E, T, F], [E, T, F, E, E, T, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2901 (And.intro z_2964 (And.intro z_2979 trivial)))

theorem z_2981 : le (tf [E, E, F, T, T, E, E, F, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, F, T, T, E, E, F, E, E, E, E, E, E, E, T, F] [([E, E, F, T, E, T, E, F, E, E, E, E, E, E, E, T, F], [E, E, F, T, E, T, F, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2965 trivial)

theorem z_2982 : le (tf [E, T, F, E, T, E, E, E, F, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, F, E, E, E, E, E, E, T, F] [([E, E, F, T, T, E, E, E, F, E, E, E, E, E, E, T, F], [E, E, F, T, T, E, E, F, E, E, E, E, E, E, E, T, F]), ([E, T, F, E, E, T, E, E, F, E, E, E, E, E, E, T, F], [E, T, F, E, E, T, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2981 (And.intro z_2979 trivial))

theorem z_2983 : le (tf [E, T, E, F, T, E, E, E, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, E, E, F, E, E, E, E, E, T, E, F] [([E, E, T, F, T, E, E, E, F, E, E, E, E, E, T, E, F], [E, E, T, F, T, E, E, F, E, E, E, E, E, E, T, E, F]), ([E, T, E, F, E, T, E, E, F, E, E, E, E, E, T, E, F], [E, T, E, F, E, T, E, F, E, E, E, E, E, E, T, E, F]), ([E, T, E, F, T, E, E, E, F, E, E, E, E, E, E, T, F], [E, T, F, E, T, E, E, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2903 (And.intro z_2980 (And.intro z_2982 trivial)))

theorem z_2984 : le (tf [E, T, E, E, T, F, E, E, F, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, F, E, E, E, E, T, E, E, F] [([E, E, T, E, T, F, E, E, F, E, E, E, E, T, E, E, F], [E, E, T, E, T, F, E, F, E, E, E, E, E, T, E, E, F]), ([E, T, E, E, E, F, T, E, F, E, E, E, E, T, E, E, F], [E, T, E, E, F, E, T, E, F, E, E, E, E, T, E, E, F]), ([E, T, E, E, T, F, E, E, F, E, E, E, E, E, T, E, F], [E, T, E, F, T, E, E, E, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2904 (And.intro z_2917 (And.intro z_2983 trivial)))

theorem z_2985 : le (tf [E, T, E, E, T, F, E, E, E, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, E, F, E, E, T, E, E, E, F] [([E, E, T, E, T, F, E, E, E, F, E, E, T, E, E, E, F], [E, E, T, E, T, F, E, E, F, E, E, E, T, E, E, E, F]), ([E, T, E, E, E, F, T, E, E, F, E, E, T, E, E, E, F], [E, T, E, E, F, E, T, E, E, F, E, E, T, E, E, E, F]), ([E, T, E, E, T, F, E, E, E, F, E, E, E, T, E, E, F], [E, T, E, E, T, F, E, E, F, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2905 (And.intro z_2914 (And.intro z_2984 trivial)))

theorem z_2986 : le (tf [E, T, E, E, T, F, E, E, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, E, E, F, T, E, E, E, E, F] [([E, E, T, E, T, F, E, E, E, E, F, T, E, E, E, E, F], [E, E, T, E, T, F, E, E, E, F, E, T, E, E, E, E, F]), ([E, T, E, E, E, F, T, E, E, E, F, T, E, E, E, E, F], [E, T, E, E, E, F, T, E, E, F, E, T, E, E, E, E, F]), ([E, T, E, E, T, F, E, E, E, E, F, E, T, E, E, E, F], [E, T, E, E, T, F, E, E, E, F, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2906 (And.intro z_2915 (And.intro z_2985 trivial)))

theorem z_2987 : le (tf [E, T, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F] [([E, E, T, E, T, F, E, E, E, E, T, E, F, E, E, E, F], [E, E, T, E, T, F, E, E, E, E, T, F, E, E, E, E, F]), ([E, T, E, E, E, F, T, E, E, E, T, E, F, E, E, E, F], [E, T, E, E, F, E, T, E, E, E, T, E, F, E, E, E, F]), ([E, T, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F], [E, T, E, E, T, F, E, E, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2308 (And.intro z_2880 (And.intro z_2986 trivial)))

theorem z_2988 : le (tf [E, T, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F] [([E, E, T, E, T, F, E, E, E, T, E, E, E, F, E, E, F], [E, E, T, E, T, F, E, E, E, T, E, E, F, E, E, E, F]), ([E, T, E, E, E, F, T, E, E, T, E, E, E, F, E, E, F], [E, T, E, E, F, E, T, E, E, T, E, E, E, F, E, E, F]), ([E, T, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F], [E, T, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2309 (And.intro z_2879 (And.intro z_2987 trivial)))

theorem z_2989 : le (tf [E, T, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F] [([E, E, T, E, T, F, E, E, T, E, E, E, E, E, F, E, F], [E, E, T, E, T, F, E, E, T, E, E, E, E, F, E, E, F]), ([E, T, E, E, E, F, T, E, T, E, E, E, E, E, F, E, F], [E, T, E, E, F, E, T, E, T, E, E, E, E, E, F, E, F]), ([E, T, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2310 (And.intro z_2878 (And.intro z_2988 trivial)))

theorem z_2990 : le (tf [E, T, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F] [([E, E, T, E, T, F, E, T, E, E, E, E, E, E, E, F, F], [E, E, T, E, T, F, E, T, E, E, E, E, E, E, F, E, F]), ([E, T, E, E, E, F, T, T, E, E, E, E, E, E, E, F, F], [E, T, E, E, F, E, T, T, E, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2311 (And.intro z_2877 (And.intro z_2989 trivial)))

theorem z_2991 : le (tf [E, E, T, T, F, E, E, F, E, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, F, E, E, E, E, E, E, E, T, F] [([E, E, T, E, F, T, E, F, E, E, E, E, E, E, E, T, F], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2300 trivial)

theorem z_2992 : le (tf [E, E, T, T, F, E, E, E, F, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, F, E, E, E, E, E, T, E, F] [([E, E, T, E, F, T, E, E, F, E, E, E, E, E, T, E, F], [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F]), ([E, E, T, T, F, E, E, E, F, E, E, E, E, E, E, T, F], [E, E, T, T, F, E, E, F, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2301 (And.intro z_2991 trivial))

theorem z_2993 : le (tf [E, E, T, T, F, E, E, E, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, F, E, E, E, T, E, E, F] [([E, E, T, E, F, T, E, E, E, F, E, E, E, T, E, E, F], [E, E, T, F, E, T, E, E, E, F, E, E, E, T, E, E, F]), ([E, E, T, T, F, E, E, E, E, F, E, E, E, E, T, E, F], [E, E, T, T, F, E, E, E, F, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2302 (And.intro z_2992 trivial))

theorem z_2994 : le (tf [E, E, T, T, F, E, E, E, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, F, E, E, E, E, E, F, E, T, E, E, E, F] [([E, E, T, E, F, T, E, E, E, E, F, E, T, E, E, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F]), ([E, E, T, T, F, E, E, E, E, E, F, E, E, T, E, E, F], [E, E, T, T, F, E, E, E, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2303 (And.intro z_2993 trivial))

theorem z_2995 : le (tf [E, T, E, F, E, T, E, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, F, E, E, E, E, T, E, F] [([E, E, T, F, E, T, E, E, E, F, E, E, E, E, T, E, F], [E, E, T, F, E, T, E, E, F, E, E, E, E, E, T, E, F]), ([E, T, E, F, E, E, T, E, E, F, E, E, E, E, T, E, F], [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([E, T, E, F, E, T, E, E, E, F, E, E, E, E, E, T, F], [E, T, F, E, E, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2301 (And.intro z_2825 (And.intro z_2829 trivial)))

theorem z_2996 : le (tf [E, T, F, T, E, E, E, E, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, F, E, E, E, E, E, T, F] [([E, T, F, E, T, E, E, E, E, F, E, E, E, E, E, T, F], [E, T, F, E, T, E, E, E, F, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2982 trivial)

theorem z_2997 : le (tf [E, T, E, T, F, E, E, E, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, F, E, E, E, E, T, E, F] [([E, E, T, T, F, E, E, E, E, F, E, E, E, E, T, E, F], [E, E, T, T, F, E, E, E, F, E, E, E, E, E, T, E, F]), ([E, T, E, E, F, T, E, E, E, F, E, E, E, E, T, E, F], [E, T, E, F, E, T, E, E, E, F, E, E, E, E, T, E, F]), ([E, T, E, T, F, E, E, E, E, F, E, E, E, E, E, T, F], [E, T, F, T, E, E, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2992 (And.intro z_2995 (And.intro z_2996 trivial)))

theorem z_2998 : le (tf [E, T, E, T, F, E, E, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, F, E, E, T, E, E, F] [([E, E, T, T, F, E, E, E, E, E, F, E, E, T, E, E, F], [E, E, T, T, F, E, E, E, E, F, E, E, E, T, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, F, E, E, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F]), ([E, T, E, T, F, E, E, E, E, E, F, E, E, E, T, E, F], [E, T, E, T, F, E, E, E, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2993 (And.intro z_2831 (And.intro z_2997 trivial)))

theorem z_2999 : le (tf [E, T, E, T, F, E, E, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, E, F, T, E, E, E, F] [([E, E, T, T, F, E, E, E, E, E, E, F, T, E, E, E, F], [E, E, T, T, F, E, E, E, E, E, F, E, T, E, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]), ([E, T, E, T, F, E, E, E, E, E, E, F, E, T, E, E, F], [E, T, E, T, F, E, E, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2994 (And.intro z_2832 (And.intro z_2998 trivial)))

theorem z_3000 : le (tf [E, T, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F] [([E, E, T, T, F, E, E, E, E, E, E, T, E, F, E, E, F], [E, E, T, T, F, E, E, E, E, E, E, T, F, E, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F]), ([E, T, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, T, F, E, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2870 (And.intro z_2833 (And.intro z_2999 trivial)))

theorem z_3001 : le (tf [E, T, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F] [([E, E, T, T, F, E, E, E, E, E, T, E, E, E, F, E, F], [E, E, T, T, F, E, E, E, E, E, T, E, E, F, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F]), ([E, T, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2871 (And.intro z_2834 (And.intro z_3000 trivial)))

theorem z_3002 : le (tf [E, T, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F] [([E, E, T, T, F, E, E, E, E, T, E, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, T, E, E, E, E, F, E, F]), ([E, T, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, F, T, E, E, E, T, E, E, E, E, F, E, F]), ([E, T, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2872 (And.intro z_2835 (And.intro z_3001 trivial)))

theorem z_3003 : le (tf [E, T, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F] [([E, E, T, T, E, F, E, E, T, E, E, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, T, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F]), ([E, T, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2873 (And.intro z_2989 (And.intro z_3002 trivial)))

theorem z_3004 : le (tf [E, T, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F] [([E, E, T, T, E, E, F, T, E, E, E, E, E, E, E, F, F], [E, E, T, T, E, F, E, T, E, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F]), ([E, T, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2874 (And.intro z_2990 (And.intro z_3003 trivial)))

theorem z_3005 : le (tf [E, T, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F] [([E, E, T, T, E, E, T, E, F, E, E, E, E, E, E, F, F], [E, E, T, T, E, E, T, F, E, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F]), ([E, T, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2461 (And.intro z_2860 (And.intro z_3004 trivial)))

theorem z_3006 : le (tf [E, T, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F] [([E, E, T, T, E, T, E, E, E, F, E, E, E, E, E, F, F], [E, E, T, T, E, T, E, E, F, E, E, E, E, E, E, F, F]), ([E, T, E, E, T, T, E, E, E, F, E, E, E, E, E, F, F], [E, T, E, E, T, T, E, E, F, E, E, E, E, E, E, F, F]), ([E, T, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F], [E, T, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2462 (And.intro z_2861 (And.intro z_3005 trivial)))

theorem z_3007 : le (tf [E, T, E, T, T, E, E, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, E, E, E, E, E, F, E, E, E, E, F, F] [([E, E, T, T, T, E, E, E, E, E, F, E, E, E, E, F, F], [E, E, T, T, T, E, E, E, E, F, E, E, E, E, E, F, F]), ([E, T, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F], [E, T, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2463 (And.intro z_3006 trivial))

theorem z_3008 : le (tf [F, E, E, T, E, E, E, T, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, T, E, E, E, E, F, E, E, T, F] [([F, E, E, E, T, E, E, T, E, E, E, E, F, E, E, T, F], [F, E, E, E, T, E, E, T, E, E, E, F, E, E, E, T, F]), ([F, E, E, T, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2374 (And.intro z_2613 trivial))

theorem z_3009 : le (tf [F, E, E, T, E, E, T, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, E, E, E, E, E, E, F, E, T, F] [([F, E, E, E, T, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, E, E, T, F]), ([F, E, E, T, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2421 (And.intro z_3008 trivial))

theorem z_3010 : le (tf [F, E, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F] [([F, E, E, E, T, E, T, E, E, E, E, E, E, T, F, E, F], [F, E, E, E, T, E, T, E, E, E, E, E, F, T, E, E, F]), ([F, E, E, T, E, E, E, T, E, E, E, E, E, T, F, E, F], [F, E, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2390 (And.intro z_2839 (And.intro z_3009 trivial)))

theorem z_3011 : le (tf [F, E, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F] [([F, E, E, E, T, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F]), ([F, E, E, T, E, T, E, E, E, E, E, E, E, E, T, F, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2423 (And.intro z_3010 (And.intro z_2436 trivial)))

theorem z_3012 : le (tf [E, F, E, T, E, T, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, E, E, E, T, E, E, F, F] [([E, F, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F], [F, E, E, E, T, T, E, E, E, E, E, E, T, E, E, F, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, T, E, E, F, F], [E, F, E, T, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, F, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2424 (And.intro z_2841 (And.intro z_3011 trivial)))

theorem z_3013 : le (tf [F, E, E, T, E, T, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, E, E, E, E, E, E, E, F, T, F] [([F, E, E, E, T, T, E, E, E, E, E, E, E, E, F, T, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, F, E, T, F]), ([F, E, E, T, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2422 (And.intro z_3009 trivial))

theorem z_3014 : le (tf [E, F, E, T, E, T, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, E, E, E, E, E, E, T, F, E, F] [([E, F, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F], [F, E, E, E, T, T, E, E, E, E, E, E, E, T, F, E, F]), ([E, F, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F]), ([E, F, E, T, E, T, E, E, E, E, E, E, E, E, F, T, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2423 (And.intro z_3010 (And.intro z_3013 trivial)))

theorem z_3015 : le (tf [F, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F] [([F, E, T, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F]), ([F, T, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, T, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2437 (And.intro z_2660 trivial))

theorem z_3016 : le (tf [F, T, E, E, E, T, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, E, T, E, E, E, E, E, E, E, E, F, T, F] [([F, E, T, E, E, T, E, E, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F]), ([F, T, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, T, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 (And.intro z_3015 trivial))

theorem z_3017 : le (tf [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F] [([E, E, F, T, E, T, E, E, E, E, E, E, E, T, F, E, F], [E, F, E, T, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([E, T, F, E, E, E, T, E, E, E, E, E, E, T, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, E, E, F, T, F], [F, T, E, E, E, T, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3014 (And.intro z_2758 (And.intro z_3016 trivial)))

theorem z_3018 : le (tf [E, T, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F] [([E, E, F, T, E, T, E, E, E, E, E, E, T, E, E, F, F], [E, F, E, T, E, T, E, E, E, E, E, E, T, E, E, F, F]), ([E, T, F, E, E, E, T, E, E, E, E, E, T, E, E, F, F], [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3012 (And.intro z_2842 (And.intro z_3017 trivial)))

theorem z_3019 : le (tf [E, T, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F] [([E, E, T, F, E, T, E, E, E, E, E, T, E, E, E, F, F], [E, E, T, F, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, E, T, E, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2442 (And.intro z_2843 (And.intro z_3018 trivial)))

theorem z_3020 : le (tf [E, T, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F] [([E, E, T, F, E, T, E, E, E, E, E, E, T, E, F, E, F], [E, E, T, F, E, T, E, E, E, E, E, E, T, F, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, E, E, T, F, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2441 (And.intro z_2842 (And.intro z_3017 trivial)))

theorem z_3021 : le (tf [E, T, E, F, E, T, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, E, E, E, E, E, F, T, E, E, F] [([E, E, T, F, E, T, E, E, E, E, E, E, F, T, E, E, F], [E, E, T, F, E, T, E, E, E, E, E, F, E, T, E, E, F]), ([E, T, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2413 (And.intro z_2758 (And.intro z_2851 trivial)))

theorem z_3022 : le (tf [F, E, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F] [([F, E, E, T, E, T, E, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2409 trivial)

theorem z_3023 : le (tf [E, F, E, T, T, E, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, E, F, E, E, T, E, F] [([E, F, E, T, E, T, E, E, E, E, E, F, E, E, T, E, F], [E, F, E, T, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, F, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2542 (And.intro z_3022 trivial))

theorem z_3024 : le (tf [E, F, E, T, T, E, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, F, E, E, E, E, T, F] [([E, F, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F], [F, E, E, T, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2409 trivial)

theorem z_3025 : le (tf [E, T, F, E, T, E, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, F, E, E, E, E, T, F] [([E, E, F, T, T, E, E, E, E, E, F, E, E, E, E, T, F], [E, F, E, T, T, E, E, E, E, E, F, E, E, E, E, T, F]), ([E, T, F, E, E, T, E, E, E, E, F, E, E, E, E, T, F], [E, T, F, E, E, T, E, E, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 (And.intro z_2829 trivial))

theorem z_3026 : le (tf [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F] [([E, E, F, T, T, E, E, E, E, E, E, F, E, E, T, E, F], [E, F, E, T, T, E, E, E, E, E, E, F, E, E, T, E, F]), ([E, T, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([E, T, F, E, T, E, E, E, E, E, E, F, E, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3023 (And.intro z_2830 (And.intro z_3025 trivial)))

theorem z_3027 : le (tf [E, T, F, T, E, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, E, E, F, E, E, E, T, F] [([E, T, F, E, T, E, E, E, E, E, E, F, E, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3025 trivial)

theorem z_3028 : le (tf [E, T, F, T, E, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F]), ([E, T, F, T, E, E, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, T, E, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3026 (And.intro z_3027 trivial))

theorem z_3029 : le (tf [E, T, E, T, F, E, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, E, E, F, T, E, E, F] [([E, E, T, T, F, E, E, E, E, E, E, E, F, T, E, E, F], [E, E, T, T, F, E, E, E, E, E, E, F, E, T, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, E, E, F, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, E, F, T, E, E, F]), ([E, T, E, T, F, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, T, E, E, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2869 (And.intro z_3021 (And.intro z_3028 trivial)))

theorem z_3030 : le (tf [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F] [([E, E, T, T, F, E, E, E, E, E, E, E, T, E, F, E, F], [E, E, T, T, F, E, E, E, E, E, E, E, T, F, E, E, F]), ([E, T, E, E, F, T, E, E, E, E, E, E, T, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F]), ([E, T, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, E, T, F, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2456 (And.intro z_3020 (And.intro z_3029 trivial)))

theorem z_3031 : le (tf [E, T, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F] [([E, E, T, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, E, E, T, E, E, F, E, F]), ([E, T, E, E, F, T, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F]), ([E, T, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2457 (And.intro z_3019 (And.intro z_3030 trivial)))

theorem z_3032 : le (tf [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F] [([E, E, T, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, E, T, T, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([E, T, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, T, E, E, E, E, F, F]), ([E, T, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2458 (And.intro z_2857 (And.intro z_3031 trivial)))

theorem z_3033 : le (tf [E, T, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F] [([E, E, T, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, E, T, T, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([E, T, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F]), ([E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2459 (And.intro z_2858 (And.intro z_3032 trivial)))

theorem z_3034 : le (tf [E, F, E, T, T, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, E, E, E, E, E, E, E, T, E, F, F] [([E, F, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, T, E, E, E, E, E, E, E, T, E, F, F]), ([E, F, E, T, T, E, E, E, E, E, E, E, E, E, T, F, F], [E, F, E, T, T, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3011 (And.intro z_2847 trivial))

theorem z_3035 : le (tf [E, T, F, E, T, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, E, E, E, E, E, E, E, T, E, F, F] [([E, E, F, T, T, E, E, E, E, E, E, E, E, T, E, F, F], [E, F, E, T, T, E, E, E, E, E, E, E, E, T, E, F, F]), ([E, T, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([E, T, F, E, T, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3034 (And.intro z_3017 (And.intro z_2854 trivial)))

theorem z_3036 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, F, E, E, T, F] [([E, T, E, F, T, E, E, E, E, E, E, E, F, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2853 trivial)

theorem z_3037 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, E, F, T, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, E, F, E, T, F], [E, T, T, F, E, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2854 (And.intro z_3036 trivial))

theorem z_3038 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F] [([E, T, E, F, T, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, T, E, F, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3035 (And.intro z_3037 trivial))

theorem z_3039 : le (tf [E, T, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F]), ([E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3030 (And.intro z_3038 trivial))

theorem z_3040 : le (tf [E, T, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F]), ([E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3031 (And.intro z_3039 trivial))

theorem z_3041 : le (tf [E, T, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F]), ([E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3032 (And.intro z_3040 trivial))

theorem z_3042 : le (tf [E, T, T, E, E, E, E, F, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, E, F, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, F, E, T, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, E, F, E, E, T, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3033 (And.intro z_3041 trivial))

theorem z_3043 : le (tf [E, T, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, E, E, F, T, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, F, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3004 (And.intro z_3042 trivial))

theorem z_3044 : le (tf [E, T, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F] [([E, T, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F], [E, T, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3005 (And.intro z_3043 trivial))

theorem z_3045 : le (tf [E, T, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F] [([E, T, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F], [E, T, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F], [E, T, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3006 (And.intro z_3044 trivial))

theorem z_3046 : le (tf [E, T, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F] [([E, T, E, T, T, E, E, E, E, E, E, F, E, E, E, F, F], [E, T, E, T, T, E, E, E, E, E, F, E, E, E, E, F, F]), ([E, T, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F], [E, T, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3007 (And.intro z_3045 trivial))

theorem z_3047 : le (tf [E, T, T, T, E, E, E, E, E, E, E, E, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, E, E, E, E, E, E, E, E, F, E, E, F, F] [([E, T, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F], [E, T, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3046 trivial)

theorem z_3048 : le (tf [F, E, T, E, E, E, E, E, E, E, F, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, T, E, T, E, E, F] [([F, E, E, T, E, E, E, E, E, E, F, T, E, T, E, E, F], [F, E, E, T, E, E, E, E, E, F, E, T, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1092 (And.intro z_2350 (And.intro z_2357 trivial)))

theorem z_3049 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2344 trivial)

theorem z_3050 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T] [([E, F, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, F, T, E, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, F, E, T, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2345 (And.intro z_3049 trivial))

theorem z_3051 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, T, E] [([E, F, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E], [F, E, T, E, E, E, E, E, F, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 (And.intro z_3050 trivial))

theorem z_3052 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T] [([E, F, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, E, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 (And.intro z_3050 trivial))

theorem z_3053 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, F, T, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 (And.intro z_3051 (And.intro z_3052 trivial)))

theorem z_3054 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, F, T, E, E] [([E, F, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, F, E, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 (And.intro z_3053 trivial))

theorem z_3055 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, T, E, F, E] [([E, F, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, E, E, F, E, T, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2350 (And.intro z_3054 trivial))

theorem z_3056 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T] [([E, F, T, E, E, E, E, F, E, E, E, E, E, T, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, E, F, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, E, T, F, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2354 (And.intro z_3050 trivial))

theorem z_3057 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, T] [([E, F, T, E, E, E, E, E, F, E, E, E, T, E, E, F, T], [F, E, T, E, E, E, E, E, F, E, E, E, T, E, E, F, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, T, E, F, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2355 (And.intro z_3056 trivial))

theorem z_3058 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T] [([E, F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, F, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2356 (And.intro z_3057 trivial))

theorem z_3059 : le (tf [T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, F, E] [([E, F, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, E, E, F, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2357 (And.intro z_3054 (And.intro z_3058 trivial)))

theorem z_3060 : le (tf [T, F, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3048 (And.intro z_3055 (And.intro z_3059 trivial)))

theorem z_3061 : le (tf [T, E, F, E, E, E, E, E, E, E, F, T, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, E, F, T, T, E, E, E, F] [([E, T, F, E, E, E, E, E, E, E, F, T, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, F, E, T, T, E, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2571 (And.intro z_3060 trivial))

theorem z_3062 : le (tf [F, E, T, E, E, E, F, E, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, T, E, E, E, T, F] [([F, E, E, T, E, E, F, E, E, E, E, T, E, E, E, T, F], [F, E, E, T, E, F, E, E, E, E, E, T, E, E, E, T, F]), ([F, E, T, E, E, E, F, E, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, F, E, E, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1105 (And.intro z_1855 trivial))

theorem z_3063 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, T, E] [([F, E, E, T, E, F, E, E, E, E, E, E, E, T, F, T, E], [F, E, E, T, F, E, E, E, E, E, E, E, E, T, F, T, E]), ([F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1103 (And.intro z_1844 trivial))

theorem z_3064 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, T, E, E, T, F] [([F, E, E, T, E, F, E, E, E, E, E, E, T, E, E, T, F], [F, E, E, T, F, E, E, E, E, E, E, E, T, E, E, T, F]), ([F, E, T, E, E, F, E, E, E, E, E, E, E, T, E, T, F], [F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1104 (And.intro z_3063 trivial))

theorem z_3065 : le (tf [F, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, T] [([F, E, E, F, T, E, E, E, E, E, E, E, E, E, F, T, T], [F, E, E, F, T, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1023 trivial)

theorem z_3066 : le (tf [F, E, T, E, F, E, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, E, E, E, E, T, F, E, T] [([F, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, T], [F, E, E, T, F, E, E, E, E, E, E, E, F, T, E, E, T]), ([F, E, T, E, F, E, E, E, E, E, E, E, E, E, F, T, T], [F, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1102 (And.intro z_3065 trivial))

theorem z_3067 : le (tf [T, F, E, F, E, E, E, E, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, E, E, E, E, E, E, F, T, T] [([E, F, T, F, E, E, E, E, E, E, E, E, E, E, F, T, T], [F, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3065 trivial)

theorem z_3068 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, E, T, F, E, T] [([E, F, T, E, F, E, E, E, E, E, E, E, E, T, F, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, E, T, F, E, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, E, E, F, T, T], [T, F, E, F, E, E, E, E, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 (And.intro z_3067 trivial))

theorem z_3069 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, T, F, T, E] [([E, F, T, E, E, F, E, E, E, E, E, E, E, T, F, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, E, T, F, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, T, F, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3063 (And.intro z_3068 trivial))

theorem z_3070 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, T, E, E, T, F] [([E, F, T, E, E, F, E, E, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, F, E, E, E, E, E, E, T, E, E, T, F]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, T, E, T, F], [T, F, E, E, E, F, E, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3064 (And.intro z_3069 trivial))

theorem z_3071 : le (tf [T, F, E, E, E, E, F, E, E, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, T, E, E, E, T, F] [([E, F, T, E, E, E, F, E, E, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, F, E, E, E, E, T, E, E, E, T, F]), ([T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, T, F], [T, F, E, E, E, F, E, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3062 (And.intro z_3070 trivial))

theorem z_3072 : le (tf [T, F, E, E, E, E, E, F, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, T, E, E, E, E, T, F] [([E, F, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, T, F], [T, F, E, E, E, E, F, E, E, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2358 (And.intro z_3071 trivial))

theorem z_3073 : le (tf [T, F, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, T, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, T, F], [T, F, E, E, E, E, E, F, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2359 (And.intro z_3072 trivial))

theorem z_3074 : le (tf [T, F, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2360 (And.intro z_3059 (And.intro z_3073 trivial)))

theorem z_3075 : le (tf [T, E, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F] [([E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, E, T, E, F, E]), ([T, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2595 (And.intro z_3060 (And.intro z_3074 trivial)))

theorem z_3076 : le (tf [T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F] [([E, T, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, E, F, T, T, E, E, E, F], [T, E, F, E, E, E, E, E, E, E, F, T, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2596 (And.intro z_3061 (And.intro z_3075 trivial)))

theorem z_3077 : le (tf [T, E, E, E, F, E, E, E, E, T, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, E, T, F, T, E, E, E, E, F] [([E, T, E, E, F, E, E, E, E, T, F, T, E, E, E, E, F], [E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2597 (And.intro z_3076 trivial))

theorem z_3078 : le (tf [T, E, E, E, F, E, E, E, E, T, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, E, T, T, E, F, E, E, E, F] [([E, T, E, E, F, E, E, E, E, T, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, E, T, T, E, F, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, E, T, F, E, E, E, F], [T, E, E, E, F, E, E, E, E, T, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2598 (And.intro z_3077 trivial))

theorem z_3079 : le (tf [F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, F, T] [([F, E, E, E, T, E, E, E, E, F, T, E, E, E, E, F, T], [F, E, E, E, T, E, E, E, F, E, T, E, E, E, E, F, T]), ([F, E, E, T, E, E, E, E, E, F, E, T, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1799 (And.intro z_1090 trivial))

theorem z_3080 : le (tf [F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, F, E] [([F, E, E, E, T, E, E, E, E, E, T, F, E, E, T, F, E], [F, E, E, E, T, E, E, E, E, F, T, E, E, E, T, F, E]), ([F, E, E, T, E, E, E, E, E, E, E, F, T, E, T, F, E], [F, E, E, T, E, E, E, E, E, E, E, F, T, F, T, E, E]), ([F, E, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1870 (And.intro z_2605 (And.intro z_3079 trivial)))

theorem z_3081 : le (tf [F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, F, T] [([F, E, E, E, T, E, E, E, F, E, E, E, E, T, E, F, T], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, F, T]), ([F, E, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2323 (And.intro z_2601 trivial))

theorem z_3082 : le (tf [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, F, T] [([F, E, E, E, T, E, E, E, E, F, E, E, T, E, E, F, T], [F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, F, T]), ([F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2324 (And.intro z_3081 trivial))

theorem z_3083 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, F, T] [([F, E, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2601 trivial)

theorem z_3084 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, F, T] [([F, E, E, T, E, E, E, E, E, F, E, E, E, T, E, F, T], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, F, T]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, E, T, F, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3081 (And.intro z_3083 trivial))

theorem z_3085 : le (tf [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, F, T] [([F, E, E, T, E, E, E, E, E, E, F, E, T, E, E, F, T], [F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, F, T]), ([F, E, T, E, E, E, E, E, E, E, F, E, E, T, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3082 (And.intro z_3084 trivial))

theorem z_3086 : le (tf [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, F, T] [([F, E, E, T, E, E, E, E, E, E, T, F, E, E, E, F, T], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, F, T]), ([F, E, T, E, E, E, E, E, E, E, E, F, T, E, E, F, T], [F, E, T, E, E, E, E, E, E, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3079 (And.intro z_3085 trivial))

theorem z_3087 : le (tf [F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, F, E] [([F, E, E, T, E, E, E, E, E, E, T, E, F, E, T, F, E], [F, E, E, T, E, E, E, E, E, E, T, F, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, E, E, T, F, E, T, F, E], [F, E, T, E, E, E, E, E, E, E, F, T, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, E, E, F, T], [F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3080 (And.intro z_2357 (And.intro z_3086 trivial)))

theorem z_3088 : le (tf [F, E, T, E, E, E, E, E, E, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, E, T, E, F, T, E, E, F] [([F, E, E, T, E, E, E, E, E, E, T, E, F, T, E, E, F], [F, E, E, T, E, E, E, E, E, E, T, F, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, E, T, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, F, T, E, T, E, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2608 (And.intro z_3048 (And.intro z_3087 trivial)))

theorem z_3089 : le (tf [E, F, T, E, E, E, E, E, E, F, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, F, E, E, T, F, T, E, E] [([E, F, E, T, E, E, E, E, E, F, E, E, T, F, T, E, E], [F, E, E, T, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([E, F, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1088 (And.intro z_2348 trivial))

theorem z_3090 : le (tf [E, F, T, E, E, E, E, E, E, F, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, F, E, T, E, E, T, F, E] [([E, F, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([E, F, T, E, E, E, E, E, E, F, E, E, T, E, T, F, E], [E, F, T, E, E, E, E, E, E, F, E, E, T, F, T, E, E]), ([E, F, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1091 (And.intro z_3089 (And.intro z_2356 trivial)))

theorem z_3091 : le (tf [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, F, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1080 (And.intro z_2634 trivial))

theorem z_3092 : le (tf [E, F, T, E, E, E, E, E, E, F, T, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, F, T, E, E, E, T, E, F] [([E, F, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F], [F, E, E, T, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([E, F, T, E, E, E, E, E, E, F, E, T, E, E, T, E, F], [E, F, T, E, E, E, E, E, E, F, E, T, E, E, T, F, E]), ([E, F, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2607 (And.intro z_3090 (And.intro z_3091 trivial)))

theorem z_3093 : le (tf [F, E, E, E, F, E, E, E, T, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, T, E, E, E, E, T, T, E, F] [([F, E, E, E, F, E, E, E, E, T, E, E, E, T, T, E, F], [F, E, E, F, E, E, E, E, E, T, E, E, E, T, T, E, F]), ([F, E, E, E, F, E, E, E, T, E, E, E, E, T, E, T, F], [F, E, E, E, F, E, E, E, T, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_450 (And.intro z_323 trivial))

theorem z_3094 : le (tf [F, E, E, E, E, F, E, E, T, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, T, E, E, E, T, E, T, E, F] [([F, E, E, E, E, F, E, E, E, T, E, E, T, E, T, E, F], [F, E, E, E, F, E, E, E, E, T, E, E, T, E, T, E, F]), ([F, E, E, E, E, F, E, E, T, E, E, E, E, T, T, E, F], [F, E, E, E, F, E, E, E, T, E, E, E, E, T, T, E, F]), ([F, E, E, E, E, F, E, E, T, E, E, E, T, E, E, T, F], [F, E, E, E, F, E, E, E, T, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_451 (And.intro z_3093 (And.intro z_476 trivial)))

theorem z_3095 : le (tf [F, E, E, E, E, F, E, T, E, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, T, E, E, E, E, E, T, T, E, F] [([F, E, E, E, E, F, E, E, T, E, E, E, E, T, T, E, F], [F, E, E, E, F, E, E, E, T, E, E, E, E, T, T, E, F]), ([F, E, E, E, E, F, E, T, E, E, E, E, E, T, E, T, F], [F, E, E, E, E, F, E, T, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3093 (And.intro z_324 trivial))

theorem z_3096 : le (tf [F, E, E, E, E, E, F, T, E, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, T, E, E, E, E, T, E, T, E, F] [([F, E, E, E, E, E, F, E, T, E, E, E, T, E, T, E, F], [F, E, E, E, E, F, E, E, T, E, E, E, T, E, T, E, F]), ([F, E, E, E, E, E, F, T, E, E, E, E, E, T, T, E, F], [F, E, E, E, E, F, E, T, E, E, E, E, E, T, T, E, F]), ([F, E, E, E, E, E, F, T, E, E, E, E, T, E, E, T, F], [F, E, E, E, E, E, F, T, E, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3094 (And.intro z_3095 (And.intro z_326 trivial)))

theorem z_3097 : le (tf [F, E, E, E, E, T, F, E, E, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, F, E, E, E, E, E, E, T, T, E, F] [([F, E, E, E, E, E, F, T, E, E, E, E, E, T, T, E, F], [F, E, E, E, E, F, E, T, E, E, E, E, E, T, T, E, F]), ([F, E, E, E, E, T, F, E, E, E, E, E, E, T, E, T, F], [F, E, E, E, E, T, F, E, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3095 (And.intro z_841 trivial))

theorem z_3098 : le (tf [E, F, E, E, E, T, F, E, E, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, F, E, E, E, E, E, T, E, T, E, F] [([E, F, E, E, E, E, F, T, E, E, E, E, T, E, T, E, F], [F, E, E, E, E, E, F, T, E, E, E, E, T, E, T, E, F]), ([E, F, E, E, E, T, F, E, E, E, E, E, E, T, T, E, F], [F, E, E, E, E, T, F, E, E, E, E, E, E, T, T, E, F]), ([E, F, E, E, E, T, F, E, E, E, E, E, T, E, E, T, F], [F, E, E, E, E, T, F, E, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3096 (And.intro z_3097 (And.intro z_842 trivial)))

theorem z_3099 : le (tf [F, E, E, E, T, E, E, F, E, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, E, E, E, T, T, E, F] [([F, E, E, E, E, T, E, F, E, E, E, E, E, T, T, E, F], [F, E, E, E, E, T, F, E, E, E, E, E, E, T, T, E, F]), ([F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, T, F], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3097 (And.intro z_1062 trivial))

theorem z_3100 : le (tf [F, E, E, E, T, E, E, F, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, E, E, T, E, E, T, F] [([F, E, E, E, E, T, E, F, E, E, E, E, T, E, E, T, F], [F, E, E, E, E, T, F, E, E, E, E, E, T, E, E, T, F]), ([F, E, E, E, T, E, E, F, E, E, E, E, E, T, E, T, F], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_842 (And.intro z_1062 trivial))

theorem z_3101 : le (tf [E, F, E, E, T, E, E, F, E, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, E, E, E, E, T, E, T, E, F] [([E, F, E, E, E, T, E, F, E, E, E, E, T, E, T, E, F], [E, F, E, E, E, T, F, E, E, E, E, E, T, E, T, E, F]), ([E, F, E, E, T, E, E, F, E, E, E, E, E, T, T, E, F], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, T, E, F]), ([E, F, E, E, T, E, E, F, E, E, E, E, T, E, E, T, F], [F, E, E, E, T, E, E, F, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3098 (And.intro z_3099 (And.intro z_3100 trivial)))

theorem z_3102 : le (tf [F, E, E, T, E, E, E, E, F, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, F, E, E, E, E, T, T, E, F] [([F, E, E, E, T, E, E, E, F, E, E, E, E, T, T, E, F], [F, E, E, E, T, E, E, F, E, E, E, E, E, T, T, E, F]), ([F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3099 (And.intro z_1068 trivial))

theorem z_3103 : le (tf [F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, T, F] [([F, E, E, E, T, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, E, E, T, E, E, F, E, E, E, E, T, E, E, T, F]), ([F, E, E, T, E, E, E, E, F, E, E, E, E, T, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3100 (And.intro z_1068 trivial))

theorem z_3104 : le (tf [E, F, E, T, E, E, E, E, F, E, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, E, E, F, E, E, E, T, E, T, E, F] [([E, F, E, E, T, E, E, E, F, E, E, E, T, E, T, E, F], [E, F, E, E, T, E, E, F, E, E, E, E, T, E, T, E, F]), ([E, F, E, T, E, E, E, E, F, E, E, E, E, T, T, E, F], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, T, E, F]), ([E, F, E, T, E, E, E, E, F, E, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3101 (And.intro z_3102 (And.intro z_3103 trivial)))

theorem z_3105 : le (tf [F, E, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T] [([F, E, E, T, E, E, E, F, E, E, E, E, E, E, F, T, T], [F, E, E, T, E, E, F, E, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1066 trivial)

theorem z_3106 : le (tf [F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, E, T] [([F, E, E, T, E, E, E, E, F, E, E, E, E, T, F, E, T], [F, E, E, T, E, E, E, F, E, E, E, E, E, T, F, E, T]), ([F, E, T, E, E, E, E, E, F, E, E, E, E, E, F, T, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1067 (And.intro z_3105 trivial))

theorem z_3107 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E] [([F, E, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, F, T, E]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1068 (And.intro z_3106 trivial))

theorem z_3108 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F] [([F, E, E, T, E, E, E, E, E, F, E, E, E, T, T, E, F], [F, E, E, T, E, E, E, E, F, E, E, E, E, T, T, E, F]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3102 (And.intro z_3107 trivial))

theorem z_3109 : le (tf [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F] [([F, E, E, T, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, E, E, T, E, E, E, E, F, E, E, E, T, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, F, E, E, E, T, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3103 (And.intro z_3107 trivial))

theorem z_3110 : le (tf [E, F, T, E, E, E, E, E, E, F, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, E, E, E, F, E, E, T, E, T, E, F] [([E, F, E, T, E, E, E, E, E, F, E, E, T, E, T, E, F], [E, F, E, T, E, E, E, E, F, E, E, E, T, E, T, E, F]), ([E, F, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F]), ([E, F, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3104 (And.intro z_3108 (And.intro z_3109 trivial)))

theorem z_3111 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T] [([E, F, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T], [F, E, T, E, E, E, E, F, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3105 trivial)

theorem z_3112 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T] [([E, F, T, E, E, E, E, E, F, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, E, E, T, F, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, E, E, F, T, T], [T, F, E, E, E, E, E, F, E, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3106 (And.intro z_3111 trivial))

theorem z_3113 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, T, E] [([E, F, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, F, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3107 (And.intro z_3112 trivial))

theorem z_3114 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, E, T, T, E, F] [([E, F, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F], [F, E, T, E, E, E, E, E, E, F, E, E, E, T, T, E, F]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3108 (And.intro z_3113 trivial))

theorem z_3115 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F] [([E, F, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, E, E, T, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, F, E, E, E, T, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3109 (And.intro z_3113 trivial))

theorem z_3116 : le (tf [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, F] [([E, F, T, E, E, E, E, E, E, E, F, E, T, E, T, E, F], [E, F, T, E, E, E, E, E, E, F, E, E, T, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, E, T, T, E, F], [T, F, E, E, E, E, E, E, E, F, E, E, E, T, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, F, E, T, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3110 (And.intro z_3114 (And.intro z_3115 trivial)))

theorem z_3117 : le (tf [F, E, T, E, E, E, F, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, E, E, T, F, E, T] [([F, E, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T], [F, E, E, T, E, F, E, E, E, E, E, E, E, T, F, E, T]), ([F, E, T, E, E, E, F, E, E, E, E, E, E, E, F, T, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1073 (And.intro z_2344 trivial))

theorem z_3118 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, E, T, F, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, E, T, F, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, E, F, T, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3117 (And.intro z_3049 trivial))

theorem z_3119 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, E, T, F, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2632 (And.intro z_3118 trivial))

theorem z_3120 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F] [([E, F, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F], [F, E, T, E, E, E, E, F, E, E, E, E, T, E, E, T, F]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, T, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2633 (And.intro z_3119 trivial))

theorem z_3121 : le (tf [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F] [([E, F, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, E, E, T, F], [T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2634 (And.intro z_3120 trivial))

theorem z_3122 : le (tf [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3091 (And.intro z_3121 trivial))

theorem z_3123 : le (tf [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F] [([E, F, T, E, E, E, E, E, E, E, T, F, E, E, T, E, F], [E, F, T, E, E, E, E, E, E, F, T, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, F, T, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, F, E, T, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3092 (And.intro z_3116 (And.intro z_3122 trivial)))

theorem z_3124 : le (tf [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F] [([E, F, T, E, E, E, E, E, E, E, T, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, E, T, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, F, T, E, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3088 (And.intro z_3060 (And.intro z_3123 trivial)))

theorem z_3125 : le (tf [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F] [([F, E, E, T, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2610 (And.intro z_3091 trivial))

theorem z_3126 : le (tf [F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, E, F] [([F, E, E, T, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, E, F]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, E, T, E, F, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2611 (And.intro z_3087 (And.intro z_3125 trivial)))

theorem z_3127 : le (tf [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F] [([E, F, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3125 (And.intro z_3122 trivial))

theorem z_3128 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F] [([E, F, T, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3126 (And.intro z_3123 (And.intro z_3127 trivial)))

theorem z_3129 : le (tf [T, E, F, E, E, E, E, E, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, T, E, E, F, T, E, E, F] [([E, T, F, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [F, T, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, E, T, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2641 (And.intro z_3124 (And.intro z_3128 trivial)))

theorem z_3130 : le (tf [F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, T, F] [([F, E, E, T, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, T, F]), ([F, E, T, E, E, E, E, E, E, T, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2613 (And.intro z_3125 trivial))

theorem z_3131 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F] [([E, F, T, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3130 (And.intro z_3127 trivial))

theorem z_3132 : le (tf [T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F] [([E, T, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [F, T, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2643 (And.intro z_3128 (And.intro z_3131 trivial)))

theorem z_3133 : le (tf [T, E, E, F, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, E, F, T, E, E, F] [([E, T, E, F, E, E, E, E, T, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2644 (And.intro z_3129 (And.intro z_3132 trivial)))

theorem z_3134 : le (tf [T, E, E, E, F, E, E, E, T, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, E, T, F, E, E, E, F] [([E, T, E, E, F, E, E, E, T, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, E, T, F, E, E, E, F], [T, E, E, E, F, E, E, E, E, T, F, T, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, E, F, T, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2645 (And.intro z_3077 (And.intro z_3133 trivial)))

theorem z_3135 : le (tf [T, E, E, E, F, E, E, E, T, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, T, E, E, F, E, E, F] [([E, T, E, E, F, E, E, E, T, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, T, E, E, F, E, E, F], [T, E, E, E, F, E, E, E, E, T, T, E, F, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, T, E, F, E, E, F], [T, E, E, E, F, E, E, E, T, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2646 (And.intro z_3078 (And.intro z_3134 trivial)))

theorem z_3136 : le (tf [T, E, E, E, F, E, E, E, T, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, T, E, E, E, E, F, E, F] [([E, T, E, E, F, E, E, E, T, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, E, E, F, E, F], [T, E, E, E, F, E, E, E, T, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2647 (And.intro z_3135 trivial))

theorem z_3137 : le (tf [F, E, T, E, E, E, F, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, E, E, E, E, E, E, F, T, T, E] [([F, E, E, T, E, E, F, E, E, E, E, E, E, F, T, T, E], [F, E, E, T, E, F, E, E, E, E, E, E, E, F, T, T, E]), ([F, E, T, E, E, E, F, E, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1095 (And.intro z_1822 trivial))

theorem z_3138 : le (tf [F, E, T, E, E, F, E, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, E, E, E, E, E, E, F, T, E, T] [([F, E, E, T, E, F, E, E, E, E, E, E, E, F, T, E, T], [F, E, E, T, F, E, E, E, E, E, E, E, E, F, T, E, T]), ([F, E, T, E, E, F, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1094 (And.intro z_1821 trivial))

theorem z_3139 : le (tf [F, E, T, E, F, E, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, E, E, E, E, E, F, E, T, T] [([F, E, E, T, F, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, F, T, E, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1093 trivial)

theorem z_3140 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T] [([E, F, T, E, F, E, E, E, E, E, E, E, E, F, E, T, T], [F, E, T, E, F, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3139 trivial)

theorem z_3141 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T] [([E, F, T, E, E, F, E, E, E, E, E, E, E, F, T, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, E, F, T, E, T]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, F, E, T, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3138 (And.intro z_3140 trivial))

theorem z_3142 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, E, F, T, T, E] [([E, F, T, E, E, E, F, E, E, E, E, E, E, F, T, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3137 (And.intro z_3141 trivial))

theorem z_3143 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, T, F, E, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, F, T, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1904 (And.intro z_3141 trivial))

theorem z_3144 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, T, F, E, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, T, F, E, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, E, F, T, T, E], [T, F, E, E, E, E, F, E, E, E, E, E, E, F, T, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, T, F, E, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1905 (And.intro z_3142 (And.intro z_3143 trivial)))

theorem z_3145 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, T, F, T, E, E] [([E, F, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E], [F, E, T, E, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, T, E], [T, F, E, E, E, E, E, F, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2144 (And.intro z_3144 trivial))

theorem z_3146 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, F, T] [([E, F, T, E, E, E, F, E, E, E, E, E, T, E, E, F, T], [F, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, E, T, E, F, T], [T, F, E, E, E, E, F, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1908 (And.intro z_3118 trivial))

theorem z_3147 : le (tf [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T] [([E, F, T, E, E, E, E, F, E, E, E, T, E, E, E, F, T], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, E, F, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, T, E, E, F, T], [T, F, E, E, E, E, F, E, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1909 (And.intro z_3146 trivial))

theorem z_3148 : le (tf [T, F, E, E, E, E, E, E, F, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, T, E, E, T, F, E] [([E, F, T, E, E, E, E, E, F, E, E, T, E, E, T, F, E], [E, F, T, E, E, E, E, F, E, E, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, E, T, F, E], [T, F, E, E, E, E, E, E, F, E, E, E, T, F, T, E, E]), ([T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T], [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1910 (And.intro z_3145 (And.intro z_3147 trivial)))

theorem z_3149 : le (tf [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T] [([E, F, T, E, E, E, E, E, F, E, T, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, F, E, T, E, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, F, E, E, T, E, E, E, F, T], [T, F, E, E, E, E, E, F, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1912 (And.intro z_3147 trivial))

theorem z_3150 : le (tf [T, F, E, E, E, E, E, E, E, F, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, T, E, E, E, T, F, E] [([E, F, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, T, F, E], [T, F, E, E, E, E, E, E, F, E, E, T, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, F, T, E, E, E, E, F, T], [T, F, E, E, E, E, E, E, F, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2351 (And.intro z_3148 (And.intro z_3149 trivial)))

theorem z_3151 : le (tf [T, F, E, E, E, E, E, E, E, E, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, F, E, T, E, F, E] [([E, F, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, E, F, T, T, E, F, E], [T, F, E, E, E, E, E, E, E, E, F, E, T, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, F, E], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2352 (And.intro z_3055 (And.intro z_3150 trivial)))

theorem z_3152 : le (tf [T, F, E, E, E, E, E, E, E, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, E, T, F, T, E, E, E, F] [([E, F, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F], [F, E, T, E, E, E, E, E, E, E, T, F, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, T, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2353 (And.intro z_3151 trivial))

theorem z_3153 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, T, F, E, E, F] [([E, F, T, E, E, E, E, E, E, T, E, E, T, F, E, E, F], [E, F, T, E, E, E, E, E, E, T, E, F, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, E, T, E, T, F, E, E, F], [T, F, E, E, E, E, E, E, E, E, T, F, T, E, E, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2362 (And.intro z_3152 (And.intro z_3128 trivial)))

theorem z_3154 : le (tf [T, E, F, E, E, E, E, E, T, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, E, T, F, E, E, F] [([E, T, F, E, E, E, E, E, T, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, E, T, F, E, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, T, F, E, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2659 (And.intro z_3153 (And.intro z_3132 trivial)))

theorem z_3155 : le (tf [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F] [([F, E, E, T, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, E, E, T, E, E, E, T, E, E, E, E, F, E, E, T, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3008 (And.intro z_3130 trivial))

theorem z_3156 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F] [([E, F, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3155 (And.intro z_3131 trivial))

theorem z_3157 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, F] [([E, T, F, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [F, T, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, E, E, F, T, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2661 (And.intro z_3132 (And.intro z_3156 trivial)))

theorem z_3158 : le (tf [T, E, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F] [([E, T, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, E, T, F, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, E, F, T, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2662 (And.intro z_3154 (And.intro z_3157 trivial)))

theorem z_3159 : le (tf [T, E, E, E, F, E, E, T, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, E, T, E, F, E, E, F] [([E, T, E, E, F, E, E, T, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, T, E, F, E, E, F], [T, E, E, E, F, E, E, E, T, E, E, T, F, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2663 (And.intro z_3134 (And.intro z_3158 trivial)))

theorem z_3160 : le (tf [T, E, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F] [([E, T, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, E, E, F, E, F], [T, E, E, E, F, E, E, E, T, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, E, E, F, E, F], [T, E, E, E, F, E, E, T, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2664 (And.intro z_3135 (And.intro z_3159 trivial)))

theorem z_3161 : le (tf [T, E, E, E, F, E, E, T, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, T, E, E, E, E, E, F, F] [([E, T, E, E, F, E, E, T, E, T, E, E, E, E, E, F, F], [E, T, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, E, T, T, E, E, E, E, E, F, F], [T, E, E, E, F, E, E, E, T, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, T, E, E, T, E, E, E, E, F, F], [T, E, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2665 (And.intro z_3136 (And.intro z_3160 trivial)))

theorem z_3162 : le (tf [T, E, E, E, E, F, E, T, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, T, E, E, E, E, E, E, F, F] [([E, T, E, E, E, F, E, T, T, E, E, E, E, E, E, F, F], [E, T, E, E, E, F, E, T, T, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, F, E, T, E, T, E, E, E, E, E, F, F], [T, E, E, E, F, E, E, T, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2666 (And.intro z_3161 trivial))

theorem z_3163 : le (tf [T, E, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F] [([E, T, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F], [E, T, F, E, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, F, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2667 (And.intro z_3076 trivial))

theorem z_3164 : le (tf [T, F, E, F, E, E, E, E, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, E, E, E, E, F, E, E, T, T] [([E, F, T, F, E, E, E, E, E, E, E, E, F, E, E, T, T], [F, E, T, F, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1841 trivial)

theorem z_3165 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T] [([E, F, T, E, F, E, E, E, E, E, E, E, F, E, T, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, F, E, T, E, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, F, E, E, T, T], [T, F, E, F, E, E, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1842 (And.intro z_3164 trivial))

theorem z_3166 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, T, E] [([E, F, T, E, E, F, E, E, E, E, E, E, F, E, T, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1843 (And.intro z_3165 trivial))

theorem z_3167 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, F, T, E, E, T] [([E, F, T, E, E, F, E, E, E, E, E, E, F, T, E, E, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, T, E, E, T]), ([T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1844 (And.intro z_3165 trivial))

theorem z_3168 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, T, E] [([E, F, T, E, E, E, F, E, E, E, E, E, F, T, E, T, E], [F, E, T, E, E, E, F, E, E, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, F, E, E, E, E, E, F, E, T, T, E], [T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1845 (And.intro z_3166 (And.intro z_3167 trivial)))

theorem z_3169 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, F, T, T, E, E] [([E, F, T, E, E, E, E, F, E, E, E, E, F, T, T, E, E], [F, E, T, E, E, E, E, F, E, E, E, E, F, T, T, E, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2704 (And.intro z_3168 trivial))

theorem z_3170 : le (tf [T, F, E, E, E, E, F, E, E, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, T, F, E, E, E, T] [([E, F, T, E, E, E, F, E, E, E, E, T, F, E, E, E, T], [F, E, T, E, E, E, F, E, E, E, E, T, F, E, E, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, E, T], [T, F, E, E, E, F, E, E, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1847 (And.intro z_3167 trivial))

theorem z_3171 : le (tf [T, F, E, E, E, E, E, F, E, E, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, T, F, E, E, T, E] [([E, F, T, E, E, E, E, F, E, E, E, T, F, E, E, T, E], [E, F, T, E, E, E, F, E, E, E, E, T, F, E, E, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, T, E], [T, F, E, E, E, E, F, E, E, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, T, F, E, E, E, T], [T, F, E, E, E, E, F, E, E, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1848 (And.intro z_3168 (And.intro z_3170 trivial)))

theorem z_3172 : le (tf [T, E, F, E, E, E, E, F, E, E, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, F, E, E, E, T, F, E, T, E, E] [([E, T, F, E, E, E, E, F, E, E, E, T, F, E, T, E, E], [E, T, F, E, E, E, F, E, E, E, E, T, F, E, T, E, E]), ([T, E, F, E, E, E, E, F, E, E, E, E, F, T, T, E, E], [T, F, E, E, E, E, E, F, E, E, E, E, F, T, T, E, E]), ([T, E, F, E, E, E, E, F, E, E, E, T, F, E, E, T, E], [T, F, E, E, E, E, E, F, E, E, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2680 (And.intro z_3169 (And.intro z_3171 trivial)))

theorem z_3173 : le (tf [T, E, E, F, E, E, E, F, E, E, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, E, E, E, T, F, T, E, E, E] [([E, T, E, F, E, E, E, F, E, E, E, T, F, T, E, E, E], [E, T, E, F, E, E, F, E, E, E, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, F, E, E, E, T, F, E, T, E, E], [T, E, F, E, E, E, E, F, E, E, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2681 (And.intro z_3172 trivial))

theorem z_3174 : le (tf [T, E, E, F, E, E, E, F, E, E, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, E, E, E, T, T, E, F, E, E] [([E, T, E, F, E, E, E, F, E, E, E, T, T, E, F, E, E], [E, T, E, F, E, E, F, E, E, E, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, F, E, E, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, F, E, E, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2682 (And.intro z_3173 trivial))

theorem z_3175 : le (tf [T, F, E, E, E, E, F, E, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, T, E, E, F, E, T] [([E, F, T, E, E, E, F, E, E, E, E, T, E, E, F, E, T], [F, E, T, E, E, E, F, E, E, E, E, T, E, E, F, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, T, E, F, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1856 (And.intro z_3143 trivial))

theorem z_3176 : le (tf [T, F, E, E, E, E, E, F, E, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, T, E, E, F, T, E] [([E, F, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E], [F, E, T, E, E, E, E, F, E, E, E, T, E, E, F, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, T, E, F, T, E], [T, F, E, E, E, E, E, F, E, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T], [T, F, E, E, E, E, F, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1857 (And.intro z_3144 (And.intro z_3175 trivial)))

theorem z_3177 : le (tf [T, F, E, E, E, E, E, F, E, E, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, T, E, E, E, F, E, T] [([E, F, T, E, E, E, E, F, E, E, T, E, E, E, F, E, T], [F, E, T, E, E, E, E, F, E, E, T, E, E, E, F, E, T]), ([T, F, E, E, E, E, E, F, E, E, E, T, E, E, F, E, T], [T, F, E, E, E, E, F, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1858 (And.intro z_3175 trivial))

theorem z_3178 : le (tf [T, E, F, E, E, E, E, F, E, E, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, F, E, E, T, E, E, E, F, T, E] [([E, T, F, E, E, E, E, F, E, E, T, E, E, E, F, T, E], [E, T, F, E, E, E, F, E, E, E, T, E, E, E, F, T, E]), ([T, E, F, E, E, E, E, F, E, E, E, T, E, E, F, T, E], [T, F, E, E, E, E, E, F, E, E, E, T, E, E, F, T, E]), ([T, E, F, E, E, E, E, F, E, E, T, E, E, E, F, E, T], [T, F, E, E, E, E, E, F, E, E, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2687 (And.intro z_3176 (And.intro z_3177 trivial)))

theorem z_3179 : le (tf [T, E, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E] [([E, T, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E], [E, T, E, F, E, E, F, E, E, E, T, E, E, T, F, E, E]), ([T, E, E, F, E, E, E, F, E, E, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, F, E, E, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, F, E, E, T, E, E, E, F, T, E], [T, E, F, E, E, E, E, F, E, E, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2688 (And.intro z_3173 (And.intro z_3178 trivial)))

theorem z_3180 : le (tf [T, E, E, F, E, E, E, F, E, E, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, E, E, T, E, T, E, E, F, E] [([E, T, E, F, E, E, E, F, E, E, T, E, T, E, E, F, E], [E, T, E, F, E, E, F, E, E, E, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, F, E, E, E, T, T, E, E, F, E], [T, E, E, F, E, E, E, F, E, E, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, F, E, E, T, E, E, T, E, F, E], [T, E, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2772 (And.intro z_3174 (And.intro z_3179 trivial)))

theorem z_3181 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, T, F, E, E, T] [([E, F, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, F, E, E, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, E, F, T, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1942 (And.intro z_3165 trivial))

theorem z_3182 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, T, F, E, T, E] [([E, F, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E], [F, E, T, E, E, F, E, E, E, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, E, F, T, T, E], [T, F, E, E, E, F, E, E, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, T, F, E, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2580 (And.intro z_3166 (And.intro z_3181 trivial)))

theorem z_3183 : le (tf [T, E, F, E, E, F, E, E, E, E, E, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, E, E, E, E, E, T, F, T, E, E] [([E, T, F, E, E, F, E, E, E, E, E, E, T, F, T, E, E], [E, T, F, E, F, E, E, E, E, E, E, E, T, F, T, E, E]), ([T, E, F, E, E, F, E, E, E, E, E, E, T, F, E, T, E], [T, F, E, E, E, F, E, E, E, E, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2784 (And.intro z_3182 trivial))

theorem z_3184 : le (tf [T, F, E, E, F, E, E, E, E, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, E, T, E, E, F, T] [([E, F, T, E, F, E, E, E, E, E, E, E, T, E, E, F, T], [F, E, T, E, F, E, E, E, E, E, E, E, T, E, E, F, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, E, T, E, F, T], [T, F, E, E, F, E, E, E, E, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1953 (And.intro z_3068 trivial))

theorem z_3185 : le (tf [T, F, E, E, E, F, E, E, E, E, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, T, E, E, E, F, T] [([E, F, T, E, E, F, E, E, E, E, E, T, E, E, E, F, T], [E, F, T, E, F, E, E, E, E, E, E, T, E, E, E, F, T]), ([T, F, E, E, E, F, E, E, E, E, E, E, T, E, E, F, T], [T, F, E, E, F, E, E, E, E, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1954 (And.intro z_3184 trivial))

theorem z_3186 : le (tf [T, E, F, E, E, F, E, E, E, E, E, T, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, E, E, E, E, E, T, E, E, T, F, E] [([E, T, F, E, E, F, E, E, E, E, E, T, E, E, T, F, E], [E, T, F, E, E, F, E, E, E, E, E, T, E, F, T, E, E]), ([T, E, F, E, E, F, E, E, E, E, E, E, T, E, T, F, E], [T, E, F, E, E, F, E, E, E, E, E, E, T, F, T, E, E]), ([T, E, F, E, E, F, E, E, E, E, E, T, E, E, E, F, T], [T, F, E, E, E, F, E, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2785 (And.intro z_3183 (And.intro z_3185 trivial)))

theorem z_3187 : le (tf [T, F, E, E, E, E, F, E, E, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, T, E, E, E, E, F, T] [([E, F, T, E, E, E, F, E, E, E, T, E, E, E, E, F, T], [E, F, T, E, E, F, E, E, E, E, T, E, E, E, E, F, T]), ([T, F, E, E, E, E, F, E, E, E, E, T, E, E, E, F, T], [T, F, E, E, E, F, E, E, E, E, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1956 (And.intro z_3185 trivial))

theorem z_3188 : le (tf [T, E, F, E, E, E, F, E, E, E, T, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, E, E, E, T, E, E, E, T, F, E] [([E, T, F, E, E, E, F, E, E, E, T, E, E, E, T, F, E], [E, T, F, E, E, F, E, E, E, E, T, E, E, E, T, F, E]), ([T, E, F, E, E, E, F, E, E, E, E, T, E, E, T, F, E], [T, E, F, E, E, F, E, E, E, E, E, T, E, E, T, F, E]), ([T, E, F, E, E, E, F, E, E, E, T, E, E, E, E, F, T], [T, F, E, E, E, E, F, E, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_3186 (And.intro z_3187 trivial)))

theorem z_3189 : le (tf [T, F, E, E, E, E, E, F, E, T, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, T, E, E, E, E, E, F, T] [([E, F, T, E, E, E, E, F, E, T, E, E, E, E, E, F, T], [E, F, T, E, E, E, F, E, E, T, E, E, E, E, E, F, T]), ([T, F, E, E, E, E, E, F, E, E, T, E, E, E, E, F, T], [T, F, E, E, E, E, F, E, E, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1958 (And.intro z_3187 trivial))

theorem z_3190 : le (tf [T, E, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E] [([E, T, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E], [E, T, F, E, E, E, F, E, E, T, E, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, F, E, E, T, E, E, E, T, F, E], [T, E, F, E, E, E, F, E, E, E, T, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, F, E, T, E, E, E, E, E, F, T], [T, F, E, E, E, E, E, F, E, T, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2789 (And.intro z_3188 (And.intro z_3189 trivial)))

theorem z_3191 : le (tf [T, E, E, F, E, E, E, F, E, T, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, E, T, E, E, E, T, E, F, E] [([E, T, E, F, E, E, E, F, E, T, E, E, E, T, E, F, E], [E, T, E, F, E, E, F, E, E, T, E, E, E, T, E, F, E]), ([T, E, E, F, E, E, E, F, E, E, T, E, E, T, E, F, E], [T, E, E, F, E, E, E, F, E, E, T, E, E, T, F, E, E]), ([T, E, E, F, E, E, E, F, E, T, E, E, E, E, T, F, E], [T, E, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2790 (And.intro z_3179 (And.intro z_3190 trivial)))

theorem z_3192 : le (tf [T, E, E, F, E, E, E, E, F, T, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, F, T, E, E, T, E, E, F, E] [([E, T, E, F, E, E, E, E, F, T, E, E, T, E, E, F, E], [E, T, E, F, E, E, E, E, F, T, E, E, T, E, F, E, E]), ([T, E, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E], [T, E, E, F, E, E, E, F, E, E, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, E, F, T, E, E, E, T, E, F, E], [T, E, E, F, E, E, E, F, E, T, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2693 (And.intro z_3180 (And.intro z_3191 trivial)))

theorem z_3193 : le (tf [T, E, E, F, E, E, E, E, E, T, F, T, E, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, T, F, T, E, E, E, F, E] [([E, T, E, F, E, E, E, E, E, T, F, T, E, E, E, F, E], [E, T, E, F, E, E, E, E, E, T, F, T, E, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, F, E], [T, E, E, F, E, E, E, E, F, T, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2694 (And.intro z_3192 trivial))

theorem z_3194 : le (tf [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T] [([F, E, E, T, E, E, E, E, E, T, F, E, E, E, E, F, T], [F, E, E, T, E, E, E, E, F, T, E, E, E, E, E, F, T]), ([F, E, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1329 (And.intro z_2356 trivial))

theorem z_3195 : le (tf [F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E] [([F, E, E, T, E, E, E, E, E, T, E, F, E, E, T, F, E], [F, E, E, T, E, E, E, E, E, T, F, E, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, E, T, F, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2735 (And.intro z_2351 (And.intro z_3194 trivial)))

theorem z_3196 : le (tf [F, E, T, E, E, E, E, E, E, T, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, T, E, E, F, T, E, F, E] [([F, E, E, T, E, E, E, E, E, T, E, E, F, T, E, F, E], [F, E, E, T, E, E, E, E, E, T, E, E, F, T, F, E, E]), ([F, E, T, E, E, E, E, E, E, E, T, E, F, T, E, F, E], [F, E, T, E, E, E, E, E, E, E, T, F, E, T, E, F, E]), ([F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, F, E], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2698 (And.intro z_2352 (And.intro z_3195 trivial)))

theorem z_3197 : le (tf [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, F, T] [([E, F, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, E, E, F, T, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3194 (And.intro z_3058 trivial))

theorem z_3198 : le (tf [T, F, E, E, E, E, E, E, E, T, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, F, E, E, T, F, E] [([E, F, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, E, T, F, E, E, T, F, E], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3195 (And.intro z_3150 (And.intro z_3197 trivial)))

theorem z_3199 : le (tf [T, F, E, E, E, E, E, E, E, T, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, T, E, E, F, T, E, F, E] [([E, F, T, E, E, E, E, E, E, T, E, E, F, T, E, F, E], [F, E, T, E, E, E, E, E, E, T, E, E, F, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, E, T, E, F, T, E, F, E], [T, F, E, E, E, E, E, E, E, E, T, F, E, T, E, F, E]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, F, E], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3196 (And.intro z_3151 (And.intro z_3198 trivial)))

theorem z_3200 : le (tf [F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, F, T] [([F, E, E, T, E, E, E, E, T, E, E, F, E, E, E, F, T], [F, E, E, T, E, E, E, E, T, E, F, E, E, E, E, F, T]), ([F, E, T, E, E, E, E, E, E, T, E, F, E, E, E, F, T], [F, E, T, E, E, E, E, E, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2741 (And.intro z_3194 trivial))

theorem z_3201 : le (tf [F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, F, E] [([F, E, E, T, E, E, E, E, T, E, E, E, F, E, T, F, E], [F, E, E, T, E, E, E, E, T, E, E, F, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, E, T, E, E, F, E, T, F, E], [F, E, T, E, E, E, E, E, E, T, E, F, E, E, T, F, E]), ([F, E, T, E, E, E, E, E, T, E, E, E, F, E, E, F, T], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2736 (And.intro z_3195 (And.intro z_3200 trivial)))

theorem z_3202 : le (tf [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, F, T] [([E, F, T, E, E, E, E, E, T, E, E, F, E, E, E, F, T], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, E, F, T]), ([T, F, E, E, E, E, E, E, E, T, E, F, E, E, E, F, T], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3200 (And.intro z_3197 trivial))

theorem z_3203 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, F, E] [([E, F, T, E, E, E, E, E, T, E, E, E, F, E, T, F, E], [F, E, T, E, E, E, E, E, T, E, E, E, F, E, T, F, E]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, E, T, F, E], [T, F, E, E, E, E, E, E, E, T, E, F, E, E, T, F, E]), ([T, F, E, E, E, E, E, E, T, E, E, E, F, E, E, F, T], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3201 (And.intro z_3198 (And.intro z_3202 trivial)))

theorem z_3204 : le (tf [T, E, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E] [([E, T, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E], [E, T, F, E, E, E, E, E, T, E, E, E, F, T, F, E, E]), ([T, E, F, E, E, E, E, E, E, T, E, E, F, T, E, F, E], [T, F, E, E, E, E, E, E, E, T, E, E, F, T, E, F, E]), ([T, E, F, E, E, E, E, E, T, E, E, E, F, E, T, F, E], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2731 (And.intro z_3199 (And.intro z_3203 trivial)))

theorem z_3205 : le (tf [T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E] [([E, T, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E], [E, T, E, F, E, E, E, E, T, E, E, T, F, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, T, E, T, F, E, E, F, E], [T, E, E, F, E, E, E, E, E, T, F, T, E, E, E, F, E]), ([T, E, E, F, E, E, E, E, T, E, E, E, F, T, E, F, E], [T, E, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2732 (And.intro z_3193 (And.intro z_3204 trivial)))

theorem z_3206 : le (tf [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F] [([E, T, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, T, E, F, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2668 (And.intro z_3163 (And.intro z_3205 trivial)))

theorem z_3207 : le (tf [T, E, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F] [([E, T, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2669 (And.intro z_3206 trivial))

theorem z_3208 : le (tf [T, F, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F] [([E, F, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F], [F, E, T, E, E, E, E, E, T, E, F, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, E, T, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, E, F, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2378 (And.intro z_3073 trivial))

theorem z_3209 : le (tf [T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F] [([E, F, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F], [F, E, T, E, E, E, E, T, E, E, E, F, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2381 (And.intro z_3208 trivial))

theorem z_3210 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F] [([E, F, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, F, E]), ([T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 (And.intro z_3203 (And.intro z_3209 trivial)))

theorem z_3211 : le (tf [T, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F] [([E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, E, F, T, E, F, E]), ([T, E, F, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, E, F, T, E, F, E]), ([T, E, F, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2747 (And.intro z_3204 (And.intro z_3210 trivial)))

theorem z_3212 : le (tf [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F] [([E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, T, F, E, E, F, E]), ([T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, T, F, E, E, F, E]), ([T, E, E, F, E, E, E, T, E, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2748 (And.intro z_3205 (And.intro z_3211 trivial)))

theorem z_3213 : le (tf [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F] [([E, T, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2749 (And.intro z_3206 (And.intro z_3212 trivial)))

theorem z_3214 : le (tf [T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F] [([E, T, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F]), ([T, E, E, F, E, E, E, E, T, T, E, E, E, E, F, E, F], [T, E, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2750 (And.intro z_3207 (And.intro z_3213 trivial)))

theorem z_3215 : le (tf [T, F, E, E, E, F, E, E, E, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, E, F, E, E, T, T] [([E, F, T, E, E, F, E, E, E, E, E, E, F, E, E, T, T], [F, E, T, E, E, F, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1821 trivial)

theorem z_3216 : le (tf [T, F, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T] [([E, F, T, E, E, E, F, E, E, E, E, E, F, E, T, E, T], [F, E, T, E, E, E, F, E, E, E, E, E, F, E, T, E, T]), ([T, F, E, E, E, E, F, E, E, E, E, E, F, E, E, T, T], [T, F, E, E, E, F, E, E, E, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1822 (And.intro z_3215 trivial))

theorem z_3217 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, F, E, T, T, E] [([E, F, T, E, E, E, E, F, E, E, E, E, F, E, T, T, E], [F, E, T, E, E, E, E, F, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, E, E, F, E, E, E, E, F, E, T, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1823 (And.intro z_3216 trivial))

theorem z_3218 : le (tf [T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T] [([E, F, T, E, E, E, E, F, E, E, E, E, F, T, E, E, T], [F, E, T, E, E, E, E, F, E, E, E, E, F, T, E, E, T]), ([T, F, E, E, E, E, E, F, E, E, E, E, F, E, T, E, T], [T, F, E, E, E, E, F, E, E, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1824 (And.intro z_3216 trivial))

theorem z_3219 : le (tf [T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E] [([E, F, T, E, E, E, E, E, F, E, E, E, F, T, E, T, E], [F, E, T, E, E, E, E, E, F, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, F, E, T, T, E], [T, F, E, E, E, E, E, F, E, E, E, E, F, E, T, T, E]), ([T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1825 (And.intro z_3217 (And.intro z_3218 trivial)))

theorem z_3220 : le (tf [T, F, E, E, E, E, E, E, E, F, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, E, F, T, T, E, E] [([E, F, T, E, E, E, E, E, E, F, E, E, F, T, T, E, E], [F, E, T, E, E, E, E, E, E, F, E, E, F, T, T, E, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, F, T, E, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1826 (And.intro z_3219 trivial))

theorem z_3221 : le (tf [T, F, E, E, E, E, E, E, F, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, T, F, E, E, E, T] [([E, F, T, E, E, E, E, E, F, E, E, T, F, E, E, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, F, E, E, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, E, T], [T, F, E, E, E, E, E, F, E, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1827 (And.intro z_3218 trivial))

theorem z_3222 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, F, E, E, T, E] [([E, F, T, E, E, E, E, E, E, F, E, T, F, E, E, T, E], [F, E, T, E, E, E, E, E, E, F, E, T, F, E, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, F, T, E, T, E], [T, F, E, E, E, E, E, E, F, E, E, E, F, T, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, T, F, E, E, E, T], [T, F, E, E, E, E, E, E, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1828 (And.intro z_3219 (And.intro z_3221 trivial)))

theorem z_3223 : le (tf [T, E, F, E, E, E, E, E, E, F, E, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, F, E, T, F, E, T, E, E] [([E, T, F, E, E, E, E, E, E, F, E, T, F, E, T, E, E], [E, T, F, E, E, E, E, E, F, E, E, T, F, E, T, E, E]), ([T, E, F, E, E, E, E, E, E, F, E, E, F, T, T, E, E], [T, F, E, E, E, E, E, E, E, F, E, E, F, T, T, E, E]), ([T, E, F, E, E, E, E, E, E, F, E, T, F, E, E, T, E], [T, F, E, E, E, E, E, E, E, F, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2714 (And.intro z_3220 (And.intro z_3222 trivial)))

theorem z_3224 : le (tf [T, E, E, F, E, E, E, E, E, F, E, T, F, T, E, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, T, F, T, E, E, E] [([E, T, E, F, E, E, E, E, E, F, E, T, F, T, E, E, E], [E, T, F, E, E, E, E, E, E, F, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, F, E, T, E, E], [T, E, F, E, E, E, E, E, E, F, E, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2715 (And.intro z_3223 trivial))

theorem z_3225 : le (tf [T, E, E, F, E, E, E, E, E, F, E, T, T, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, E, T, T, E, F, E, E] [([E, T, E, F, E, E, E, E, E, F, E, T, T, E, F, E, E], [E, T, E, F, E, E, E, E, F, E, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, E, E, F, E, T, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2907 (And.intro z_3224 trivial))

theorem z_3226 : le (tf [T, F, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T] [([E, F, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T]), ([T, F, E, E, E, E, E, E, F, E, E, E, T, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2721 (And.intro z_3052 trivial))

theorem z_3227 : le (tf [T, F, E, E, E, E, E, E, E, F, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, E, T, E, E, F, T, E] [([E, F, T, E, E, E, E, E, E, F, E, T, E, E, F, T, E], [F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, E, T, E, F, T, E], [T, F, E, E, E, E, E, E, E, F, E, E, T, F, E, T, E]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2722 (And.intro z_3053 (And.intro z_3226 trivial)))

theorem z_3228 : le (tf [F, E, T, E, E, E, E, E, E, F, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, E, E, F, T, E, E, E, F, E, T] [([F, E, E, T, E, E, E, E, E, F, T, E, E, E, F, E, T], [F, E, E, T, E, E, E, E, F, E, T, E, E, E, F, E, T]), ([F, E, T, E, E, E, E, E, E, F, E, T, E, E, F, E, T], [F, E, T, E, E, E, E, E, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1079 (And.intro z_2721 trivial))

theorem z_3229 : le (tf [T, F, E, E, E, E, E, E, E, F, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, E, F, T, E, E, E, F, E, T] [([E, F, T, E, E, E, E, E, E, F, T, E, E, E, F, E, T], [F, E, T, E, E, E, E, E, E, F, T, E, E, E, F, E, T]), ([T, F, E, E, E, E, E, E, E, F, E, T, E, E, F, E, T], [T, F, E, E, E, E, E, E, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3228 (And.intro z_3226 trivial))

theorem z_3230 : le (tf [T, E, F, E, E, E, E, E, E, F, T, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, E, F, T, E, E, E, F, T, E] [([E, T, F, E, E, E, E, E, E, F, T, E, E, E, F, T, E], [F, T, E, E, E, E, E, E, E, F, T, E, E, E, F, T, E]), ([T, E, F, E, E, E, E, E, E, F, E, T, E, E, F, T, E], [T, F, E, E, E, E, E, E, E, F, E, T, E, E, F, T, E]), ([T, E, F, E, E, E, E, E, E, F, T, E, E, E, F, E, T], [T, F, E, E, E, E, E, E, E, F, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2719 (And.intro z_3227 (And.intro z_3229 trivial)))

theorem z_3231 : le (tf [T, E, E, F, E, E, E, E, E, F, T, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, T, E, E, T, F, E, E] [([E, T, E, F, E, E, E, E, E, F, T, E, E, T, F, E, E], [E, T, F, E, E, E, E, E, E, F, T, E, E, T, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, E, T, F, E, E], [T, E, E, F, E, E, E, E, E, F, E, T, F, T, E, E, E]), ([T, E, E, F, E, E, E, E, E, F, T, E, E, E, F, T, E], [T, E, F, E, E, E, E, E, E, F, T, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2720 (And.intro z_3224 (And.intro z_3230 trivial)))

theorem z_3232 : le (tf [T, E, E, F, E, E, E, E, E, F, T, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, E, F, T, E, T, E, E, F, E] [([E, T, E, F, E, E, E, E, E, F, T, E, T, E, E, F, E], [E, T, E, F, E, E, E, E, F, E, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, E, E, F, E, T, T, E, E, F, E], [T, E, E, F, E, E, E, E, E, F, E, T, T, E, F, E, E]), ([T, E, E, F, E, E, E, E, E, F, T, E, E, T, E, F, E], [T, E, E, F, E, E, E, E, E, F, T, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2908 (And.intro z_3225 (And.intro z_3231 trivial)))

theorem z_3233 : le (tf [E, F, T, E, E, E, F, E, T, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, F, E, T, E, E, E, E, E, E, T, F] [([E, F, E, T, E, E, F, E, T, E, E, E, E, E, E, T, F], [E, F, E, T, E, F, E, E, T, E, E, E, E, E, E, T, F]), ([E, F, T, E, E, E, F, E, E, T, E, E, E, E, E, T, F], [E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1292 (And.intro z_2120 trivial))

theorem z_3234 : le (tf [T, F, E, E, F, E, E, E, E, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, E, E, E, T, E, E, F, E, T] [([E, F, T, E, F, E, E, E, E, E, E, T, E, E, F, E, T], [E, F, T, E, F, E, E, E, E, E, E, T, E, F, E, E, T]), ([T, F, E, E, F, E, E, E, E, E, E, E, T, E, F, E, T], [T, F, E, E, F, E, E, E, E, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2273 (And.intro z_3181 trivial))

theorem z_3235 : le (tf [T, F, E, E, E, F, E, E, E, E, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, E, T, E, E, F, T, E] [([E, F, T, E, E, F, E, E, E, E, E, T, E, E, F, T, E], [E, F, T, E, E, F, E, E, E, E, E, T, E, F, E, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, E, T, E, F, T, E], [T, F, E, E, E, F, E, E, E, E, E, E, T, F, E, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, T, E, E, F, E, T], [T, F, E, E, F, E, E, E, E, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2113 (And.intro z_3182 (And.intro z_3234 trivial)))

theorem z_3236 : le (tf [T, F, E, E, E, F, E, E, E, E, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, E, E, E, T, E, E, E, E, T, F] [([E, F, T, E, E, F, E, E, E, E, T, E, E, E, E, T, F], [E, F, T, E, E, F, E, E, E, E, T, E, E, E, F, T, E]), ([T, F, E, E, E, F, E, E, E, E, E, T, E, E, E, T, F], [T, F, E, E, E, F, E, E, E, E, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2115 (And.intro z_3235 trivial))

theorem z_3237 : le (tf [T, F, E, E, E, E, F, E, E, T, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, E, E, T, E, E, E, E, E, T, F] [([E, F, T, E, E, E, F, E, E, T, E, E, E, E, E, T, F], [E, F, T, E, E, E, F, E, E, T, E, E, E, E, F, T, E]), ([T, F, E, E, E, E, F, E, E, E, T, E, E, E, E, T, F], [T, F, E, E, E, F, E, E, E, E, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2120 (And.intro z_3236 trivial))

theorem z_3238 : le (tf [T, F, E, E, E, E, E, F, T, E, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, F, T, E, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, F, T, E, E, E, E, E, E, T, F], [E, F, T, E, E, E, F, E, T, E, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, F, E, T, E, E, E, E, E, T, F], [T, F, E, E, E, E, F, E, E, T, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3233 (And.intro z_3237 trivial))

theorem z_3239 : le (tf [T, E, F, E, E, E, E, F, T, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, F, T, E, E, E, E, E, T, E, F] [([E, T, F, E, E, E, E, F, T, E, E, E, E, E, T, E, F], [E, T, F, E, E, E, F, E, T, E, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, F, E, T, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, F, E, T, E, E, E, E, T, F, E]), ([T, E, F, E, E, E, E, F, T, E, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, F, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2812 (And.intro z_3190 (And.intro z_3238 trivial)))

theorem z_3240 : le (tf [T, E, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F] [([E, T, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F], [E, T, E, F, E, E, F, E, T, E, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, F, E, T, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, F, E, T, E, E, E, T, E, F, E]), ([T, E, E, F, E, E, E, F, T, E, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, F, T, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2813 (And.intro z_3191 (And.intro z_3239 trivial)))

theorem z_3241 : le (tf [T, E, E, F, E, E, E, E, T, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, F, E, E, T, E, E, E, F] [([E, T, E, F, E, E, E, E, T, F, E, E, T, E, E, E, F], [E, T, E, F, E, E, E, F, T, E, E, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, F, T, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, F, T, E, T, E, E, F, E]), ([T, E, E, F, E, E, E, E, T, F, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2814 (And.intro z_3232 (And.intro z_3240 trivial)))

theorem z_3242 : le (tf [T, F, E, E, E, E, E, T, E, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, F, E, E, E, E, E, T, F] [([E, F, T, E, E, E, E, T, E, F, E, E, E, E, E, T, F], [E, F, T, E, E, E, E, T, F, E, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, E, T, F, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, F, T, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1974 (And.intro z_3238 trivial))

theorem z_3243 : le (tf [T, E, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F] [([E, T, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F], [E, T, F, E, E, E, E, T, F, E, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, E, T, F, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, F, T, E, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, F, E, E, E, E, E, T, F], [T, F, E, E, E, E, E, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2821 (And.intro z_3239 (And.intro z_3242 trivial)))

theorem z_3244 : le (tf [T, E, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F] [([E, T, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F], [E, T, E, F, E, E, E, T, F, E, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, F, E, E, E, T, E, E, F], [T, E, E, F, E, E, E, F, T, E, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, F, E, E, E, E, T, E, F], [T, E, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2822 (And.intro z_3240 (And.intro z_3243 trivial)))

theorem z_3245 : le (tf [T, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F] [([E, T, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, F, E, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, F, E, T, E, E, E, F], [T, E, E, F, E, E, E, E, T, F, E, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, F, E, E, T, E, E, F], [T, E, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2823 (And.intro z_3241 (And.intro z_3244 trivial)))

theorem z_3246 : le (tf [T, F, E, E, E, E, T, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, F, E, E, E, E, T, F] [([E, F, T, E, E, E, T, E, E, E, F, E, E, E, E, T, F], [E, F, T, E, E, E, T, E, E, F, E, E, E, E, E, T, F]), ([T, F, E, E, E, E, E, T, E, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, E, T, E, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2410 (And.intro z_3242 trivial))

theorem z_3247 : le (tf [T, E, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F] [([E, T, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F], [E, T, F, E, E, E, T, E, E, F, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, F, E, E, E, T, E, F], [T, E, F, E, E, E, E, T, E, F, E, E, E, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, F, E, E, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2825 (And.intro z_3243 (And.intro z_3246 trivial)))

theorem z_3248 : le (tf [T, E, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F] [([E, T, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F], [E, T, E, F, E, E, T, E, E, F, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, F, E, E, T, E, E, F], [T, E, E, F, E, E, E, T, E, F, E, E, E, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, F, E, E, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2826 (And.intro z_3244 (And.intro z_3247 trivial)))

theorem z_3249 : le (tf [T, E, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F] [([E, T, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, E, T, E, E, E, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, F, T, E, E, E, F], [T, E, E, F, E, E, E, T, E, E, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2827 (And.intro z_3245 (And.intro z_3248 trivial)))

theorem z_3250 : le (tf [T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F] [([E, T, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2759 (And.intro z_3212 (And.intro z_3249 trivial)))

theorem z_3251 : le (tf [T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F] [([E, T, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 (And.intro z_3213 (And.intro z_3250 trivial)))

theorem z_3252 : le (tf [T, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F] [([E, T, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([T, E, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2761 (And.intro z_3214 (And.intro z_3251 trivial)))

theorem z_3253 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F] [([E, F, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, F, E, E, T, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2437 (And.intro z_3209 trivial))

theorem z_3254 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2438 (And.intro z_3210 (And.intro z_3253 trivial)))

theorem z_3255 : le (tf [T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F] [([E, F, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 (And.intro z_3253 trivial))

theorem z_3256 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F] [([E, T, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, F, T, E, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2851 (And.intro z_3254 (And.intro z_3255 trivial)))

theorem z_3257 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F] [([E, T, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, F, T, E, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2832 (And.intro z_3249 (And.intro z_3256 trivial)))

theorem z_3258 : le (tf [T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F] [([E, T, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, T, E, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2833 (And.intro z_3250 (And.intro z_3257 trivial)))

theorem z_3259 : le (tf [T, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, T, E, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2834 (And.intro z_3251 (And.intro z_3258 trivial)))

theorem z_3260 : le (tf [T, E, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F] [([E, T, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, F, T, E, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, F, T, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2835 (And.intro z_3252 (And.intro z_3259 trivial)))

theorem z_3261 : le (tf [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, E, T, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, E, F, T, T, E, E, E, E, E, E, F, F], [T, E, E, E, E, F, E, T, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2836 (And.intro z_3162 (And.intro z_3260 trivial)))

theorem z_3262 : le (tf [T, E, E, E, E, T, T, F, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, T, F, E, E, E, E, E, E, E, F, F] [([E, T, E, E, E, T, T, F, E, E, E, E, E, E, E, F, F], [E, T, E, E, E, T, T, F, E, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, T, E, F, T, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2837 (And.intro z_3261 trivial))

theorem z_3263 : le (tf [E, E, F, E, E, E, T, E, T, F, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, T, F, T, E, E, E, E, E, F] [([E, E, F, E, E, E, E, T, T, F, T, E, E, E, E, E, F], [E, F, E, E, E, E, E, T, T, F, T, E, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, T, F, E, T, E, E, E, E, F], [E, F, E, E, E, E, T, E, T, F, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_233 (And.intro z_1153 trivial))

theorem z_3264 : le (tf [E, E, E, F, E, E, T, T, E, F, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, E, F, T, E, E, E, E, E, F] [([E, E, E, F, E, E, T, E, T, F, T, E, E, E, E, E, F], [E, E, F, E, E, E, T, E, T, F, T, E, E, E, E, E, F]), ([E, E, E, F, E, E, T, T, E, F, E, T, E, E, E, E, F], [E, E, F, E, E, E, T, T, E, F, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3263 (And.intro z_1155 trivial))

theorem z_3265 : le (tf [E, E, E, E, F, E, T, T, T, F, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, T, F, E, E, E, E, E, E, F] [([E, E, E, E, F, E, T, T, E, F, T, E, E, E, E, E, F], [E, E, E, F, E, E, T, T, E, F, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3264 trivial)

theorem z_3266 : le (tf [E, E, E, F, T, E, E, E, T, F, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, T, F, T, E, E, E, E, F, E] [([E, E, E, F, E, T, E, E, T, F, T, E, E, E, E, F, E], [E, E, F, E, E, T, E, E, T, F, T, E, E, E, E, F, E]), ([E, E, E, F, T, E, E, E, T, F, E, T, E, E, E, F, E], [E, E, E, F, T, E, E, E, T, F, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1502 (And.intro z_2001 trivial))

theorem z_3267 : le (tf [E, E, E, F, T, E, E, T, E, F, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, E, F, T, E, E, E, E, E, F] [([E, E, E, F, E, T, E, T, E, F, T, E, E, E, E, E, F], [E, E, F, E, E, T, E, T, E, F, T, E, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, T, F, T, E, E, E, E, E, F], [E, E, E, F, T, E, E, E, T, F, T, E, E, E, E, F, E]), ([E, E, E, F, T, E, E, T, E, F, E, T, E, E, E, E, F], [E, E, E, F, T, E, E, T, E, F, E, T, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1505 (And.intro z_3266 (And.intro z_2007 trivial)))

theorem z_3268 : le (tf [E, E, E, E, T, F, E, T, T, F, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, T, F, E, E, E, E, E, E, F] [([E, E, E, E, E, F, T, T, T, F, E, E, E, E, E, E, F], [E, E, E, E, F, E, T, T, T, F, E, E, E, E, E, E, F]), ([E, E, E, E, T, F, E, T, E, F, T, E, E, E, E, E, F], [E, E, E, F, T, E, E, T, E, F, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3265 (And.intro z_3267 trivial))

theorem z_3269 : le (tf [E, E, F, E, E, E, E, T, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, T, E, E, E, E, E, F] [([E, E, F, E, E, E, E, T, F, T, E, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 trivial)

theorem z_3270 : le (tf [E, F, E, E, E, E, T, E, F, E, T, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, T, T, E, E, E, E, F] [([E, F, E, E, E, E, E, T, F, E, T, T, E, E, E, E, F], [F, E, E, E, E, E, E, T, F, E, T, T, E, E, E, E, F]), ([E, F, E, E, E, E, T, E, F, E, T, E, T, E, E, E, F], [F, E, E, E, E, E, T, E, F, E, T, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_167 (And.intro z_738 trivial))

theorem z_3271 : le (tf [E, E, F, E, E, E, T, E, F, T, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, E, T, E, E, E, E, F] [([E, E, F, E, E, E, E, T, F, T, E, T, E, E, E, E, F], [E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, F, E, T, T, E, E, E, E, F], [E, F, E, E, E, E, T, E, F, E, T, T, E, E, E, E, F]), ([E, E, F, E, E, E, T, E, F, T, E, E, T, E, E, E, F], [E, F, E, E, E, E, T, E, F, T, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2469 (And.intro z_3270 (And.intro z_1298 trivial)))

theorem z_3272 : le (tf [E, E, E, F, E, E, T, E, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, T, E, E, E, E, E, F] [([E, E, E, F, E, E, E, T, F, T, T, E, E, E, E, E, F], [E, E, F, E, E, E, E, T, F, T, T, E, E, E, E, E, F]), ([E, E, E, F, E, E, T, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, E, E, T, E, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3269 (And.intro z_3271 trivial))

theorem z_3273 : le (tf [E, E, E, F, E, E, T, T, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, E, T, E, E, E, E, F] [([E, E, E, F, E, E, T, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, E, E, T, E, F, T, E, T, E, E, E, E, F]), ([E, E, E, F, E, E, T, T, F, E, E, E, T, E, E, E, F], [E, E, F, E, E, E, T, T, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3271 (And.intro z_1300 trivial))

theorem z_3274 : le (tf [E, E, E, E, F, E, T, T, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, T, E, E, E, E, E, F] [([E, E, E, E, F, E, T, E, F, T, T, E, E, E, E, E, F], [E, E, E, F, E, E, T, E, F, T, T, E, E, E, E, E, F]), ([E, E, E, E, F, E, T, T, F, E, E, T, E, E, E, E, F], [E, E, E, F, E, E, T, T, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3272 (And.intro z_3273 trivial))

theorem z_3275 : le (tf [E, E, E, F, T, E, E, E, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, F, T, T, E, E, E, E, E, F] [([E, E, E, F, E, T, E, E, F, T, T, E, E, E, E, E, F], [E, E, F, E, E, T, E, E, F, T, T, E, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1512 (And.intro z_2366 trivial))

theorem z_3276 : le (tf [E, E, E, F, T, E, E, T, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, F, E, E, T, E, E, E, E, F] [([E, E, E, F, E, T, E, T, F, E, E, T, E, E, E, E, F], [E, E, F, E, E, T, E, T, F, E, E, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, F, E, T, E, E, E, F, T, E, T, E, E, E, E, F]), ([E, E, E, F, T, E, E, T, F, E, E, E, T, E, E, E, F], [E, E, F, E, T, E, E, T, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1504 (And.intro z_2366 (And.intro z_2230 trivial)))

theorem z_3277 : le (tf [E, E, E, E, T, F, E, T, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, T, E, E, E, E, E, F] [([E, E, E, E, E, F, T, T, F, E, T, E, E, E, E, E, F], [E, E, E, E, F, E, T, T, F, E, T, E, E, E, E, E, F]), ([E, E, E, E, T, F, E, E, F, T, T, E, E, E, E, E, F], [E, E, E, F, T, E, E, E, F, T, T, E, E, E, E, E, F]), ([E, E, E, E, T, F, E, T, F, E, E, T, E, E, E, E, F], [E, E, E, F, T, E, E, T, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3274 (And.intro z_3275 (And.intro z_3276 trivial)))

theorem z_3278 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3279 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, E, F, E, T, E] [([E, E, E, E, T, T, F, F, E, E, E, E, E, F, E, E, T], [E, E, E, E, T, T, F, F, E, E, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3278 trivial)

theorem z_3280 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, E, T, F, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, E, E, F, T, E], [E, E, E, E, T, T, F, F, E, E, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3279 trivial)

theorem z_3281 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, T, E, E, F, E] [([E, E, E, E, T, T, F, F, E, E, E, E, E, T, E, F, E], [E, E, E, E, T, T, F, F, E, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3280 trivial)

theorem z_3282 : le (tf [E, E, E, E, T, T, F, F, E, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, T, E, E, E, E, F] [([E, E, E, E, T, T, F, F, E, E, E, E, T, E, E, E, F], [E, E, E, E, T, T, F, F, E, E, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3281 trivial)

theorem z_3283 : le (tf [E, E, E, E, T, T, F, E, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, F, E, T, E, E, E, E, E, F] [([E, E, E, E, T, E, F, T, F, E, T, E, E, E, E, E, F], [E, E, E, E, T, F, E, T, F, E, T, E, E, E, E, E, F]), ([E, E, E, E, T, T, F, E, F, E, E, T, E, E, E, E, F], [E, E, E, E, T, T, F, F, E, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3277 (And.intro z_3282 trivial))

theorem z_3284 : le (tf [E, E, E, E, T, T, F, E, T, F, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, E, T, F, E, E, E, E, E, E, F] [([E, E, E, E, T, E, F, T, T, F, E, E, E, E, E, E, F], [E, E, E, E, T, F, E, T, T, F, E, E, E, E, E, E, F]), ([E, E, E, E, T, T, F, E, E, F, T, E, E, E, E, E, F], [E, E, E, E, T, T, F, E, F, E, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3268 (And.intro z_3283 trivial))

theorem z_3285 : le (tf [E, E, E, E, T, T, F, T, E, E, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, T, E, E, F, E, E, E, E, E, F] [([E, E, E, E, T, T, F, E, T, E, F, E, E, E, E, E, F], [E, E, E, E, T, T, F, E, T, F, E, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3284 trivial)

theorem z_3286 : le (tf [E, E, E, T, E, F, E, T, T, E, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, F, E, T, T, E, F, E, E, E, E, E, F] [([E, E, E, E, T, F, E, T, T, E, F, E, E, E, E, E, F], [E, E, E, E, T, F, E, T, T, F, E, E, E, E, E, E, F]), ([E, E, E, T, E, F, E, T, E, T, F, E, E, E, E, E, F], [E, E, E, T, F, E, E, T, E, T, F, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3268 (And.intro z_1485 trivial))

theorem z_3287 : le (tf [E, E, E, E, T, T, F, F, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, F, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3288 : le (tf [E, E, E, E, T, T, F, F, E, E, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, F, E, E, E, T, E] [([E, E, E, E, T, T, F, F, E, E, E, F, E, E, E, E, T], [E, E, E, E, T, T, F, F, E, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3287 trivial)

theorem z_3289 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, F, E, T, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, F, E, E, T, E], [E, E, E, E, T, T, F, F, E, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3288 trivial)

theorem z_3290 : le (tf [E, E, E, E, T, T, F, F, E, E, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, E, T, F, E, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, E, F, T, E, E], [E, E, E, E, T, T, F, F, E, E, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3289 trivial)

theorem z_3291 : le (tf [E, E, E, E, T, T, F, F, E, E, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, T, E, E, F, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, T, E, F, E, E], [E, E, E, E, T, T, F, F, E, E, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3290 trivial)

theorem z_3292 : le (tf [E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, F, E] [([E, E, E, E, T, T, F, F, E, E, E, T, E, E, E, F, E], [E, E, E, E, T, T, F, F, E, E, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3291 trivial)

theorem z_3293 : le (tf [E, E, E, E, T, T, F, F, E, T, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, T, E, E, E, E, E, E, F] [([E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, E, F], [E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3292 trivial)

theorem z_3294 : le (tf [E, F, E, E, E, E, E, T, F, T, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, T, T, E, E, E, E, F, E] [([E, F, E, E, E, E, E, T, F, T, E, T, E, E, E, F, E], [F, E, E, E, E, E, E, T, F, T, E, T, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_592 trivial)

theorem z_3295 : le (tf [E, E, F, E, E, E, T, E, F, T, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, T, E, E, E, E, F, E] [([E, E, F, E, E, E, E, T, F, T, T, E, E, E, E, F, E], [E, F, E, E, E, E, E, T, F, T, T, E, E, E, E, F, E]), ([E, E, F, E, E, E, T, E, F, T, E, T, E, E, E, F, E], [E, F, E, E, E, E, T, E, F, T, E, T, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3294 (And.intro z_1519 trivial))

theorem z_3296 : le (tf [E, E, E, F, E, E, T, T, F, E, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, T, E, E, E, E, F, E] [([E, E, E, F, E, E, T, E, F, T, T, E, E, E, E, F, E], [E, E, F, E, E, E, T, E, F, T, T, E, E, E, E, F, E]), ([E, E, E, F, E, E, T, T, F, E, E, T, E, E, E, F, E], [E, E, F, E, E, E, T, T, F, E, E, T, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3295 (And.intro z_1521 trivial))

theorem z_3297 : le (tf [E, E, E, E, F, E, T, T, F, T, E, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, T, E, E, E, E, E, F, E] [([E, E, E, E, F, E, T, T, F, E, T, E, E, E, E, F, E], [E, E, E, F, E, E, T, T, F, E, T, E, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3296 trivial)

theorem z_3298 : le (tf [E, E, F, E, E, E, E, T, F, T, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, T, E, E, E, F, E, E] [([E, E, F, E, E, E, E, T, F, T, E, T, E, E, F, E, E], [E, E, F, E, E, E, F, T, E, T, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2036 trivial)

theorem z_3299 : le (tf [E, F, E, E, E, E, T, E, F, E, T, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, T, T, E, E, F, E, E] [([E, F, E, E, E, E, E, T, F, E, T, T, E, E, F, E, E], [F, E, E, E, E, E, E, T, F, E, T, T, E, E, F, E, E]), ([E, F, E, E, E, E, T, E, F, E, T, E, T, E, F, E, E], [F, E, E, E, E, E, T, E, F, E, T, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_541 (And.intro z_946 trivial))

theorem z_3300 : le (tf [E, E, F, E, E, E, T, E, F, T, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, E, T, E, E, F, E, E] [([E, E, F, E, E, E, E, T, F, T, E, T, E, E, F, E, E], [E, E, F, E, E, E, F, T, E, T, E, T, E, E, F, E, E]), ([E, E, F, E, E, E, T, E, F, E, T, T, E, E, F, E, E], [E, F, E, E, E, E, T, E, F, E, T, T, E, E, F, E, E]), ([E, E, F, E, E, E, T, E, F, T, E, E, T, E, F, E, E], [E, F, E, E, E, E, T, E, F, T, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2036 (And.intro z_3299 (And.intro z_1538 trivial)))

theorem z_3301 : le (tf [E, E, E, F, E, E, T, E, F, T, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, T, E, E, E, F, E, E] [([E, E, E, F, E, E, E, T, F, T, T, E, E, E, F, E, E], [E, E, F, E, E, E, E, T, F, T, T, E, E, E, F, E, E]), ([E, E, E, F, E, E, T, E, F, T, E, T, E, E, F, E, E], [E, E, F, E, E, E, T, E, F, T, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3298 (And.intro z_3300 trivial))

theorem z_3302 : le (tf [E, E, E, F, E, E, T, T, F, E, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, E, T, E, E, F, E, E] [([E, E, E, F, E, E, T, E, F, T, E, T, E, E, F, E, E], [E, E, F, E, E, E, T, E, F, T, E, T, E, E, F, E, E]), ([E, E, E, F, E, E, T, T, F, E, E, E, T, E, F, E, E], [E, E, F, E, E, E, T, T, F, E, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3300 (And.intro z_1540 trivial))

theorem z_3303 : le (tf [E, E, E, E, F, E, T, T, F, E, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, T, E, E, E, F, E, E] [([E, E, E, E, F, E, T, E, F, T, T, E, E, E, F, E, E], [E, E, E, F, E, E, T, E, F, T, T, E, E, E, F, E, E]), ([E, E, E, E, F, E, T, T, F, E, E, T, E, E, F, E, E], [E, E, E, F, E, E, T, T, F, E, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3301 (And.intro z_3302 trivial))

theorem z_3304 : le (tf [F, E, E, E, E, E, F, E, E, T, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, T, T, T, E, F, E, E, E] [([F, E, E, E, E, E, F, E, E, T, T, E, T, F, E, E, E], [F, E, E, E, E, F, E, E, E, T, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2022 trivial)

theorem z_3305 : le (tf [F, E, E, E, E, E, E, F, T, E, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, E, T, T, E, F, E, E, E] [([F, E, E, E, E, E, E, F, E, T, T, T, E, F, E, E, E], [F, E, E, E, E, E, F, E, E, T, T, T, E, F, E, E, E]), ([F, E, E, E, E, E, E, F, T, E, T, E, T, F, E, E, E], [F, E, E, E, E, E, F, E, T, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3304 (And.intro z_2024 trivial))

theorem z_3306 : le (tf [E, F, E, E, E, E, E, F, T, T, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, T, E, T, E, F, E, E, E] [([E, F, E, E, E, E, E, F, T, E, T, T, E, F, E, E, E], [F, E, E, E, E, E, E, F, T, E, T, T, E, F, E, E, E]), ([E, F, E, E, E, E, E, F, T, T, E, E, T, F, E, E, E], [E, F, E, E, E, E, F, E, T, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3305 (And.intro z_2040 trivial))

theorem z_3307 : le (tf [E, E, F, E, E, E, E, F, T, T, T, E, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, F, T, T, T, E, E, F, E, E, E] [([E, E, F, E, E, E, E, F, T, T, E, T, E, F, E, E, E], [E, F, E, E, E, E, E, F, T, T, E, T, E, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3306 trivial)

theorem z_3308 : le (tf [F, E, E, E, E, E, E, F, E, T, T, T, F, E, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, E, T, T, T, F, E, E, E, E] [([F, E, E, E, E, E, E, F, E, T, T, E, F, T, E, E, E], [F, E, E, E, E, E, F, E, E, T, T, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1597 trivial)

theorem z_3309 : le (tf [E, F, E, E, E, E, E, F, T, E, T, T, F, E, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, E, T, T, F, E, E, E, E] [([E, F, E, E, E, E, E, F, E, T, T, T, F, E, E, E, E], [F, E, E, E, E, E, E, F, E, T, T, T, F, E, E, E, E]), ([E, F, E, E, E, E, E, F, T, E, T, E, F, T, E, E, E], [F, E, E, E, E, E, E, F, T, E, T, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3308 (And.intro z_1587 trivial))

theorem z_3310 : le (tf [E, E, F, E, E, E, E, F, T, T, E, T, F, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, F, T, T, E, T, F, E, E, E, E] [([E, E, F, E, E, E, E, F, T, E, T, T, F, E, E, E, E], [E, F, E, E, E, E, E, F, T, E, T, T, F, E, E, E, E]), ([E, E, F, E, E, E, E, F, T, T, E, E, F, T, E, E, E], [E, F, E, E, E, E, E, F, T, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3309 (And.intro z_1589 trivial))

theorem z_3311 : le (tf [E, E, F, E, E, E, T, F, E, E, T, T, F, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, E, E, T, T, F, E, E, E, E] [([E, E, F, E, E, E, E, F, T, E, T, T, F, E, E, E, E], [E, F, E, E, E, E, E, F, T, E, T, T, F, E, E, E, E]), ([E, E, F, E, E, E, T, F, E, E, T, E, F, T, E, E, E], [E, F, E, E, E, E, T, F, E, E, T, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3309 (And.intro z_1590 trivial))

theorem z_3312 : le (tf [E, E, E, F, E, E, T, F, E, T, E, T, F, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, F, E, T, E, T, F, E, E, E, E] [([E, E, E, F, E, E, E, F, T, T, E, T, F, E, E, E, E], [E, E, F, E, E, E, E, F, T, T, E, T, F, E, E, E, E]), ([E, E, E, F, E, E, T, F, E, E, T, T, F, E, E, E, E], [E, E, F, E, E, E, T, F, E, E, T, T, F, E, E, E, E]), ([E, E, E, F, E, E, T, F, E, T, E, E, F, T, E, E, E], [E, E, F, E, E, E, T, F, E, T, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3310 (And.intro z_3311 (And.intro z_1591 trivial)))

theorem z_3313 : le (tf [E, E, E, F, E, E, T, F, E, T, T, E, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, F, E, T, T, E, E, F, E, E, E] [([E, E, E, F, E, E, E, F, T, T, T, E, E, F, E, E, E], [E, E, F, E, E, E, E, F, T, T, T, E, E, F, E, E, E]), ([E, E, E, F, E, E, T, F, E, T, E, T, E, F, E, E, E], [E, E, E, F, E, E, T, F, E, T, E, T, F, E, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3307 (And.intro z_3312 trivial))

theorem z_3314 : le (tf [E, E, E, F, E, T, E, F, E, T, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, E, F, E, T, T, E, E, E, F, E, E] [([E, E, E, F, E, E, T, F, E, T, T, E, E, E, F, E, E], [E, E, E, F, E, E, T, F, E, T, T, E, E, F, E, E, E]), ([E, E, E, F, E, T, E, F, E, T, E, T, E, E, F, E, E], [E, E, E, F, E, T, F, E, E, T, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3313 (And.intro z_2043 trivial))

theorem z_3315 : le (tf [E, E, E, F, T, E, E, E, F, T, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, F, T, T, E, E, E, F, E, E] [([E, E, E, F, E, T, E, E, F, T, T, E, E, E, F, E, E], [E, E, E, F, E, T, E, F, E, T, T, E, E, E, F, E, E]), ([E, E, E, F, T, E, E, E, F, T, E, T, E, E, F, E, E], [E, E, E, F, T, E, E, F, E, T, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3314 (And.intro z_2088 trivial))

theorem z_3316 : le (tf [F, E, E, E, E, E, E, E, F, T, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, E, F, T, T, T, E, F, E, E, E] [([F, E, E, E, E, E, E, E, F, T, T, E, T, F, E, E, E], [F, E, E, E, E, E, E, F, E, T, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_526 trivial)

theorem z_3317 : le (tf [E, F, E, E, E, E, E, T, F, E, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, E, T, T, E, F, E, E, E] [([E, F, E, E, E, E, E, E, F, T, T, T, E, F, E, E, E], [F, E, E, E, E, E, E, E, F, T, T, T, E, F, E, E, E]), ([E, F, E, E, E, E, E, T, F, E, T, E, T, F, E, E, E], [F, E, E, E, E, E, E, T, F, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3316 (And.intro z_540 trivial))

theorem z_3318 : le (tf [E, E, F, E, E, E, E, T, F, T, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, E, T, E, F, E, E, E] [([E, E, F, E, E, E, E, T, F, E, T, T, E, F, E, E, E], [E, F, E, E, E, E, E, T, F, E, T, T, E, F, E, E, E]), ([E, E, F, E, E, E, E, T, F, T, E, E, T, F, E, E, E], [E, F, E, E, E, E, E, T, F, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3317 (And.intro z_965 trivial))

theorem z_3319 : le (tf [E, F, E, E, E, E, T, E, F, E, T, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, T, E, T, F, E, E, E] [([E, F, E, E, E, E, E, T, F, E, T, E, T, F, E, E, E], [F, E, E, E, E, E, E, T, F, E, T, E, T, F, E, E, E]), ([E, F, E, E, E, E, T, E, F, E, E, T, T, F, E, E, E], [F, E, E, E, E, E, T, E, F, E, E, T, T, F, E, E, E]), ([E, F, E, E, E, E, T, E, F, E, T, E, E, F, T, E, E], [F, E, E, E, E, E, T, E, F, E, T, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_540 (And.intro z_950 (And.intro z_952 trivial)))

theorem z_3320 : le (tf [E, E, F, E, E, E, T, E, F, E, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, E, T, T, E, F, E, E, E] [([E, E, F, E, E, E, E, T, F, E, T, T, E, F, E, E, E], [E, F, E, E, E, E, E, T, F, E, T, T, E, F, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, T, E, T, F, E, E, E], [E, F, E, E, E, E, T, E, F, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3317 (And.intro z_3319 trivial))

theorem z_3321 : le (tf [E, F, E, E, E, E, T, E, F, T, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, T, E, E, E, F, T, E, E] [([E, F, E, E, E, E, E, T, F, T, E, E, E, F, T, E, E], [F, E, E, E, E, E, E, T, F, T, E, E, E, F, T, E, E]), ([E, F, E, E, E, E, T, E, F, E, T, E, E, F, T, E, E], [F, E, E, E, E, E, T, E, F, E, T, E, E, F, T, E, E]), ([E, F, E, E, E, E, T, E, F, T, E, E, E, F, E, T, E], [F, E, E, E, E, E, T, E, F, T, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_964 (And.intro z_952 (And.intro z_972 trivial)))

theorem z_3322 : le (tf [E, E, F, E, E, E, T, E, F, T, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, E, E, T, F, E, E, E] [([E, E, F, E, E, E, E, T, F, T, E, E, T, F, E, E, E], [E, F, E, E, E, E, E, T, F, T, E, E, T, F, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, T, E, T, F, E, E, E], [E, F, E, E, E, E, T, E, F, E, T, E, T, F, E, E, E]), ([E, E, F, E, E, E, T, E, F, T, E, E, E, F, T, E, E], [E, F, E, E, E, E, T, E, F, T, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_965 (And.intro z_3319 (And.intro z_3321 trivial)))

theorem z_3323 : le (tf [E, E, E, F, E, E, T, E, F, T, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, E, T, E, F, E, E, E] [([E, E, E, F, E, E, E, T, F, T, E, T, E, F, E, E, E], [E, E, F, E, E, E, E, T, F, T, E, T, E, F, E, E, E]), ([E, E, E, F, E, E, T, E, F, E, T, T, E, F, E, E, E], [E, E, F, E, E, E, T, E, F, E, T, T, E, F, E, E, E]), ([E, E, E, F, E, E, T, E, F, T, E, E, T, F, E, E, E], [E, E, F, E, E, E, T, E, F, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3318 (And.intro z_3320 (And.intro z_3322 trivial)))

theorem z_3324 : le (tf [E, F, E, E, E, E, T, T, F, E, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, F, E, E, E, E, F, E, T, E] [([E, F, E, E, E, E, T, E, F, T, E, E, E, F, E, T, E], [F, E, E, E, E, E, T, E, F, T, E, E, E, F, E, T, E]), ([E, F, E, E, E, E, T, T, F, E, E, E, E, F, E, E, T], [F, E, E, E, E, E, T, T, F, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_972 (And.intro z_859 trivial))

theorem z_3325 : le (tf [E, E, F, E, E, E, T, T, F, E, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, F, E, E, E, E, F, T, E, E] [([E, E, F, E, E, E, T, E, F, T, E, E, E, F, T, E, E], [E, F, E, E, E, E, T, E, F, T, E, E, E, F, T, E, E]), ([E, E, F, E, E, E, T, T, F, E, E, E, E, F, E, T, E], [E, F, E, E, E, E, T, T, F, E, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3321 (And.intro z_3324 trivial))

theorem z_3326 : le (tf [E, E, E, F, E, E, T, T, F, E, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, E, E, T, F, E, E, E] [([E, E, E, F, E, E, T, E, F, T, E, E, T, F, E, E, E], [E, E, F, E, E, E, T, E, F, T, E, E, T, F, E, E, E]), ([E, E, E, F, E, E, T, T, F, E, E, E, E, F, T, E, E], [E, E, F, E, E, E, T, T, F, E, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3322 (And.intro z_3325 trivial))

theorem z_3327 : le (tf [E, E, E, E, F, E, T, T, F, E, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, E, T, E, F, E, E, E] [([E, E, E, E, F, E, T, E, F, T, E, T, E, F, E, E, E], [E, E, E, F, E, E, T, E, F, T, E, T, E, F, E, E, E]), ([E, E, E, E, F, E, T, T, F, E, E, E, T, F, E, E, E], [E, E, E, F, E, E, T, T, F, E, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3323 (And.intro z_3326 trivial))

theorem z_3328 : le (tf [E, E, F, E, E, T, E, F, E, E, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, F, E, E, T, T, E, F, E, E, E] [([E, E, F, E, E, E, T, F, E, E, T, T, E, F, E, E, E], [E, E, F, E, E, E, T, F, E, E, T, T, F, E, E, E, E]), ([E, E, F, E, E, T, E, F, E, E, T, E, T, F, E, E, E], [E, E, F, E, E, T, F, E, E, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3311 (And.intro z_2038 trivial))

theorem z_3329 : le (tf [E, E, E, F, E, T, E, F, E, T, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, E, F, E, T, E, T, E, F, E, E, E] [([E, E, E, F, E, E, T, F, E, T, E, T, E, F, E, E, E], [E, E, E, F, E, E, T, F, E, T, E, T, F, E, E, E, E]), ([E, E, E, F, E, T, E, F, E, E, T, T, E, F, E, E, E], [E, E, F, E, E, T, E, F, E, E, T, T, E, F, E, E, E]), ([E, E, E, F, E, T, E, F, E, T, E, E, T, F, E, E, E], [E, E, E, F, E, T, F, E, E, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3312 (And.intro z_3328 (And.intro z_2042 trivial)))

theorem z_3330 : le (tf [E, E, F, E, T, E, E, E, F, E, T, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, E, T, T, E, F, E, E, E] [([E, E, F, E, E, T, E, E, F, E, T, T, E, F, E, E, E], [E, E, F, E, E, T, E, F, E, E, T, T, E, F, E, E, E]), ([E, E, F, E, T, E, E, E, F, E, T, E, T, F, E, E, E], [E, E, F, E, T, E, E, F, E, E, T, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3328 (And.intro z_2047 trivial))

theorem z_3331 : le (tf [E, E, E, F, T, E, E, E, F, T, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, F, T, E, T, E, F, E, E, E] [([E, E, E, F, E, T, E, E, F, T, E, T, E, F, E, E, E], [E, E, E, F, E, T, E, F, E, T, E, T, E, F, E, E, E]), ([E, E, E, F, T, E, E, E, F, E, T, T, E, F, E, E, E], [E, E, F, E, T, E, E, E, F, E, T, T, E, F, E, E, E]), ([E, E, E, F, T, E, E, E, F, T, E, E, T, F, E, E, E], [E, E, E, F, T, E, E, F, E, T, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3329 (And.intro z_3330 (And.intro z_2126 trivial)))

theorem z_3332 : le (tf [F, E, E, E, E, E, E, E, F, T, T, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, E, F, T, T, F, T, E, E, E, E] [([F, E, E, E, E, E, E, E, F, T, T, F, E, T, E, E, E], [F, E, E, E, E, E, E, F, E, T, T, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_554 trivial)

theorem z_3333 : le (tf [E, F, E, E, E, E, E, T, F, E, T, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, E, T, F, T, E, E, E, E] [([E, F, E, E, E, E, E, E, F, T, T, F, T, E, E, E, E], [F, E, E, E, E, E, E, E, F, T, T, F, T, E, E, E, E]), ([E, F, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E], [F, E, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3332 (And.intro z_583 trivial))

theorem z_3334 : le (tf [E, F, E, E, E, E, E, T, F, T, E, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, T, E, F, E, T, E, E, E] [([E, F, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E], [F, E, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E]), ([E, F, E, E, E, E, E, T, F, T, E, F, E, E, T, E, E], [F, E, E, E, E, E, E, T, F, T, E, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_583 (And.intro z_1625 trivial))

theorem z_3335 : le (tf [E, E, F, E, E, E, E, T, F, T, E, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, E, F, T, E, E, E, E] [([E, E, F, E, E, E, E, T, F, E, T, F, T, E, E, E, E], [E, F, E, E, E, E, E, T, F, E, T, F, T, E, E, E, E]), ([E, E, F, E, E, E, E, T, F, T, E, F, E, T, E, E, E], [E, F, E, E, E, E, E, T, F, T, E, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3333 (And.intro z_3334 trivial))

theorem z_3336 : le (tf [F, E, E, E, E, E, T, E, F, E, E, F, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, E, E, F, T, T, E, E, E] [([F, E, E, E, E, E, E, T, F, E, E, F, T, T, E, E, E], [F, E, E, E, E, E, F, T, E, E, E, F, T, T, E, E, E]), ([F, E, E, E, E, E, T, E, F, E, E, F, T, E, T, E, E], [F, E, E, E, E, E, T, F, E, E, E, F, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_573 (And.intro z_1628 trivial))

theorem z_3337 : le (tf [E, F, E, E, E, E, T, E, F, E, T, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, T, F, E, T, E, E, E] [([E, F, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E], [F, E, E, E, E, E, E, T, F, E, T, F, E, T, E, E, E]), ([E, F, E, E, E, E, T, E, F, E, E, F, T, T, E, E, E], [F, E, E, E, E, E, T, E, F, E, E, F, T, T, E, E, E]), ([E, F, E, E, E, E, T, E, F, E, T, F, E, E, T, E, E], [F, E, E, E, E, E, T, E, F, E, T, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_583 (And.intro z_3336 (And.intro z_1629 trivial)))

theorem z_3338 : le (tf [E, E, F, E, E, E, T, E, F, E, T, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, E, T, F, T, E, E, E, E] [([E, E, F, E, E, E, E, T, F, E, T, F, T, E, E, E, E], [E, F, E, E, E, E, E, T, F, E, T, F, T, E, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, T, F, E, T, E, E, E], [E, F, E, E, E, E, T, E, F, E, T, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3333 (And.intro z_3337 trivial))

theorem z_3339 : le (tf [E, E, F, E, E, E, T, E, F, T, E, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, E, F, E, T, E, E, E] [([E, E, F, E, E, E, E, T, F, T, E, F, E, T, E, E, E], [E, F, E, E, E, E, E, T, F, T, E, F, E, T, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, T, F, E, T, E, E, E], [E, F, E, E, E, E, T, E, F, E, T, F, E, T, E, E, E]), ([E, E, F, E, E, E, T, E, F, T, E, F, E, E, T, E, E], [E, F, E, E, E, E, T, E, F, T, E, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3334 (And.intro z_3337 (And.intro z_1631 trivial)))

theorem z_3340 : le (tf [E, E, E, F, E, E, T, E, F, T, E, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, E, F, T, E, E, E, E] [([E, E, E, F, E, E, E, T, F, T, E, F, T, E, E, E, E], [E, E, F, E, E, E, E, T, F, T, E, F, T, E, E, E, E]), ([E, E, E, F, E, E, T, E, F, E, T, F, T, E, E, E, E], [E, E, F, E, E, E, T, E, F, E, T, F, T, E, E, E, E]), ([E, E, E, F, E, E, T, E, F, T, E, F, E, T, E, E, E], [E, E, F, E, E, E, T, E, F, T, E, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3335 (And.intro z_3338 (And.intro z_3339 trivial)))

theorem z_3341 : le (tf [E, E, E, F, E, E, T, T, F, E, E, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, E, F, E, T, E, E, E] [([E, E, E, F, E, E, T, E, F, T, E, F, E, T, E, E, E], [E, E, F, E, E, E, T, E, F, T, E, F, E, T, E, E, E]), ([E, E, E, F, E, E, T, T, F, E, E, F, E, E, T, E, E], [E, E, F, E, E, E, T, T, F, E, E, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3339 (And.intro z_1633 trivial))

theorem z_3342 : le (tf [E, E, E, E, F, E, T, T, F, E, E, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, E, F, T, E, E, E, E] [([E, E, E, E, F, E, T, E, F, T, E, F, T, E, E, E, E], [E, E, E, F, E, E, T, E, F, T, E, F, T, E, E, E, E]), ([E, E, E, E, F, E, T, T, F, E, E, F, E, T, E, E, E], [E, E, E, F, E, E, T, T, F, E, E, F, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3340 (And.intro z_3341 trivial))

theorem z_3343 : le (tf [F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, T, E] [([F, E, F, E, E, E, E, E, E, E, F, E, T, E, T, T, E], [F, F, E, E, E, E, E, E, E, E, F, E, T, E, T, T, E]), ([F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, E, T], [F, F, E, E, E, E, E, E, E, E, F, E, T, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_27 (And.intro z_28 trivial))

theorem z_3344 : le (tf [F, E, E, F, E, E, E, E, E, E, F, E, T, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, E, E, F, E, T, T, T, E, E] [([F, E, E, F, E, E, E, E, E, E, F, E, T, T, E, T, E], [F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3343 trivial)

theorem z_3345 : le (tf [F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, T, E] [([F, E, F, E, E, E, E, E, E, E, F, E, T, E, T, T, E], [F, F, E, E, E, E, E, E, E, E, F, E, T, E, T, T, E]), ([F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, E, T], [F, F, E, E, E, E, E, E, E, E, F, T, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_27 (And.intro z_10 trivial))

theorem z_3346 : le (tf [F, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, T] [([F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, E, T], [F, F, E, E, E, E, E, E, E, E, F, E, T, T, E, E, T]), ([F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, E, T], [F, F, E, E, E, E, E, E, E, E, F, T, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_28 (And.intro z_10 trivial))

theorem z_3347 : le (tf [F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, T, E] [([F, E, E, F, E, E, E, E, E, E, F, E, T, T, E, T, E], [F, E, F, E, E, E, E, E, E, E, F, E, T, T, E, T, E]), ([F, E, E, F, E, E, E, E, E, E, F, T, E, E, T, T, E], [F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, T, E]), ([F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, E, T], [F, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3343 (And.intro z_3345 (And.intro z_3346 trivial)))

theorem z_3348 : le (tf [F, E, E, E, F, E, E, E, E, E, F, T, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, E, E, F, T, E, T, T, E, E] [([F, E, E, E, F, E, E, E, E, E, F, E, T, T, T, E, E], [F, E, E, F, E, E, E, E, E, E, F, E, T, T, T, E, E]), ([F, E, E, E, F, E, E, E, E, E, F, T, E, T, E, T, E], [F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3344 (And.intro z_3347 trivial))

theorem z_3349 : le (tf [F, E, E, F, E, E, E, E, E, E, F, T, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, E, E, F, T, T, E, E, E, T] [([F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, E, T], [F, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3346 trivial)

theorem z_3350 : le (tf [F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, T, E] [([F, E, E, E, F, E, E, E, E, E, F, T, E, T, E, T, E], [F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, T, E]), ([F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, E, T], [F, E, E, F, E, E, E, E, E, E, F, T, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3347 (And.intro z_3349 trivial))

theorem z_3351 : le (tf [F, E, E, E, E, F, E, E, E, E, F, T, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, E, F, T, T, E, T, E, E] [([F, E, E, E, E, F, E, E, E, E, F, T, E, T, T, E, E], [F, E, E, E, F, E, E, E, E, E, F, T, E, T, T, E, E]), ([F, E, E, E, E, F, E, E, E, E, F, T, T, E, E, T, E], [F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3348 (And.intro z_3350 trivial))

theorem z_3352 : le (tf [F, E, E, E, E, E, F, E, E, E, F, T, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, E, F, T, T, T, E, E, E] [([F, E, E, E, E, E, F, E, E, E, F, T, T, E, T, E, E], [F, E, E, E, E, F, E, E, E, E, F, T, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3351 trivial)

theorem z_3353 : le (tf [F, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, T] [([F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, E, T], [F, F, E, E, E, E, E, E, E, E, F, T, E, E, T, E, T]), ([F, E, F, E, E, E, E, E, E, T, F, E, E, E, E, T, T], [F, F, E, E, E, E, E, E, E, T, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_10 (And.intro z_119 trivial))

theorem z_3354 : le (tf [F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, T, E] [([F, E, E, F, E, E, E, E, E, E, F, T, E, E, T, T, E], [F, E, F, E, E, E, E, E, E, E, F, T, E, E, T, T, E]), ([F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, E, T], [F, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3345 (And.intro z_3353 trivial))

theorem z_3355 : le (tf [F, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, T] [([F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, E, T], [F, E, F, E, E, E, E, E, E, E, F, T, E, T, E, E, T]), ([F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, E, T], [F, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3346 (And.intro z_3353 trivial))

theorem z_3356 : le (tf [F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, T, E] [([F, E, E, E, F, E, E, E, E, E, F, T, E, T, E, T, E], [F, E, E, F, E, E, E, E, E, E, F, T, E, T, E, T, E]), ([F, E, E, E, F, E, E, E, E, T, F, E, E, E, T, T, E], [F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, T, E]), ([F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, E, T], [F, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3347 (And.intro z_3354 (And.intro z_3355 trivial)))

theorem z_3357 : le (tf [F, E, E, E, E, F, E, E, E, T, F, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, F, E, E, T, T, E, E] [([F, E, E, E, E, F, E, E, E, E, F, T, E, T, T, E, E], [F, E, E, E, F, E, E, E, E, E, F, T, E, T, T, E, E]), ([F, E, E, E, E, F, E, E, E, T, F, E, E, T, E, T, E], [F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3348 (And.intro z_3356 trivial))

theorem z_3358 : le (tf [F, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, T] [([F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, E, T], [F, E, E, F, E, E, E, E, E, E, F, T, T, E, E, E, T]), ([F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, E, T], [F, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3349 (And.intro z_3355 trivial))

theorem z_3359 : le (tf [F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, T, E] [([F, E, E, E, E, F, E, E, E, E, F, T, T, E, E, T, E], [F, E, E, E, F, E, E, E, E, E, F, T, T, E, E, T, E]), ([F, E, E, E, E, F, E, E, E, T, F, E, E, T, E, T, E], [F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, T, E]), ([F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, E, T], [F, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3350 (And.intro z_3356 (And.intro z_3358 trivial)))

theorem z_3360 : le (tf [F, E, E, E, E, E, F, E, E, T, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, T, F, E, T, E, T, E, E] [([F, E, E, E, E, E, F, E, E, E, F, T, T, E, T, E, E], [F, E, E, E, E, F, E, E, E, E, F, T, T, E, T, E, E]), ([F, E, E, E, E, E, F, E, E, T, F, E, E, T, T, E, E], [F, E, E, E, E, F, E, E, E, T, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, F, E, E, T, F, E, T, E, E, T, E], [F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3351 (And.intro z_3357 (And.intro z_3359 trivial)))

theorem z_3361 : le (tf [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E] [([F, E, E, E, E, E, E, F, E, E, F, T, T, T, E, E, E], [F, E, E, E, E, E, F, E, E, E, F, T, T, T, E, E, E]), ([F, E, E, E, E, E, E, F, E, T, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, E, E, T, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3352 (And.intro z_3360 trivial))

theorem z_3362 : le (tf [F, E, E, E, E, F, E, E, E, T, F, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, F, T, E, E, E, E, T] [([F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, E, T], [F, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3358 trivial)

theorem z_3363 : le (tf [F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, T, E] [([F, E, E, E, E, E, F, E, E, T, F, E, T, E, E, T, E], [F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, T, E]), ([F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, E, T], [F, E, E, E, E, F, E, E, E, T, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 (And.intro z_3362 trivial))

theorem z_3364 : le (tf [F, E, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E] [([F, E, E, E, E, E, E, F, E, T, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, E, E, T, F, E, T, E, T, E, E]), ([F, E, E, E, E, E, E, F, E, T, F, T, E, E, E, T, E], [F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3360 (And.intro z_3363 trivial))

theorem z_3365 : le (tf [F, E, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E] [([F, E, E, E, E, E, E, E, F, T, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, E, E, F, T, F, T, E, E, T, E, E], [F, E, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3361 (And.intro z_3364 trivial))

theorem z_3366 : le (tf [E, F, E, E, E, E, E, E, F, T, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, E, F, T, F, T, T, E, E, E, E] [([E, F, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E], [F, E, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3365 trivial)

theorem z_3367 : le (tf [F, E, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E] [([F, E, E, E, E, E, E, E, F, T, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, E, T, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3361 (And.intro z_2922 trivial))

theorem z_3368 : le (tf [E, F, E, E, E, E, E, T, F, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, T, F, E, F, T, E, T, E, E, E] [([E, F, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E], [F, E, E, E, E, E, E, E, F, T, F, T, E, T, E, E, E]), ([E, F, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E]), ([E, F, E, E, E, E, E, T, F, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3365 (And.intro z_3367 (And.intro z_2923 trivial)))

theorem z_3369 : le (tf [E, E, F, E, E, E, E, T, F, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, E, F, T, T, E, E, E, E] [([E, E, F, E, E, E, E, E, F, T, F, T, T, E, E, E, E], [E, F, E, E, E, E, E, E, F, T, F, T, T, E, E, E, E]), ([E, E, F, E, E, E, E, T, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, E, T, F, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3366 (And.intro z_3368 trivial))

theorem z_3370 : le (tf [E, E, F, E, E, E, E, T, F, T, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, T, F, T, F, E, E, T, E, E, E] [([E, E, F, E, E, E, E, T, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, E, T, F, E, F, T, E, T, E, E, E]), ([E, E, F, E, E, E, E, T, F, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, F, T, E, T, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3368 (And.intro z_2924 trivial))

theorem z_3371 : le (tf [E, E, E, F, E, E, E, T, F, T, F, E, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, E, T, F, T, F, E, T, E, E, E, E] [([E, E, E, F, E, E, E, T, F, E, F, T, T, E, E, E, E], [E, E, F, E, E, E, E, T, F, E, F, T, T, E, E, E, E]), ([E, E, E, F, E, E, E, T, F, T, F, E, E, T, E, E, E], [E, E, F, E, E, E, E, T, F, T, F, E, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3369 (And.intro z_3370 trivial))

theorem z_3372 : le (tf [F, E, F, E, E, E, E, E, T, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, E, T, E, F, E, E, E, E, T, T] [([F, E, F, E, E, E, E, E, E, T, F, E, E, E, E, T, T], [F, F, E, E, E, E, E, E, E, T, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_119 trivial)

theorem z_3373 : le (tf [F, E, E, F, E, E, E, E, T, E, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, E, T, E, F, E, E, E, T, E, T] [([F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, E, T], [F, E, F, E, E, E, E, E, E, T, F, E, E, E, T, E, T]), ([F, E, E, F, E, E, E, E, T, E, F, E, E, E, E, T, T], [F, E, F, E, E, E, E, E, T, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3353 (And.intro z_3372 trivial))

theorem z_3374 : le (tf [F, E, E, E, F, E, E, E, T, E, F, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, T, E, F, E, E, E, T, T, E] [([F, E, E, E, F, E, E, E, E, T, F, E, E, E, T, T, E], [F, E, E, F, E, E, E, E, E, T, F, E, E, E, T, T, E]), ([F, E, E, E, F, E, E, E, T, E, F, E, E, E, T, E, T], [F, E, E, F, E, E, E, E, T, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3354 (And.intro z_3373 trivial))

theorem z_3375 : le (tf [F, E, E, E, F, E, E, E, T, E, F, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, T, E, F, E, E, T, E, E, T] [([F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, E, T], [F, E, E, F, E, E, E, E, E, T, F, E, E, T, E, E, T]), ([F, E, E, E, F, E, E, E, T, E, F, E, E, E, T, E, T], [F, E, E, F, E, E, E, E, T, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3355 (And.intro z_3373 trivial))

theorem z_3376 : le (tf [F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, T, E] [([F, E, E, E, E, F, E, E, E, T, F, E, E, T, E, T, E], [F, E, E, E, F, E, E, E, E, T, F, E, E, T, E, T, E]), ([F, E, E, E, E, F, E, E, T, E, F, E, E, E, T, T, E], [F, E, E, E, F, E, E, E, T, E, F, E, E, E, T, T, E]), ([F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, E, T], [F, E, E, E, F, E, E, E, T, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3356 (And.intro z_3374 (And.intro z_3375 trivial)))

theorem z_3377 : le (tf [F, E, E, E, E, E, F, E, T, E, F, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, F, E, E, T, T, E, E] [([F, E, E, E, E, E, F, E, E, T, F, E, E, T, T, E, E], [F, E, E, E, E, F, E, E, E, T, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, F, E, T, E, F, E, E, T, E, T, E], [F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3357 (And.intro z_3376 trivial))

theorem z_3378 : le (tf [F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, T, E] [([F, E, E, E, E, F, E, T, E, E, F, E, E, T, E, T, E], [F, E, E, E, F, E, E, T, E, E, F, E, E, T, E, T, E]), ([F, E, E, E, E, F, T, E, E, E, F, E, E, E, T, T, E], [F, E, E, E, F, E, T, E, E, E, F, E, E, E, T, T, E]), ([F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, E, T], [F, E, E, E, F, E, T, E, E, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_825 (And.intro z_1711 (And.intro z_1715 trivial)))

theorem z_3379 : le (tf [F, E, E, E, E, E, T, F, E, E, F, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, E, E, F, E, E, T, T, E, E] [([F, E, E, E, E, E, E, F, T, E, F, E, E, T, T, E, E], [F, E, E, E, E, E, F, E, T, E, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, T, F, E, E, F, E, E, T, E, T, E], [F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3377 (And.intro z_3378 trivial))

theorem z_3380 : le (tf [F, E, E, E, E, F, E, E, T, E, F, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, T, E, F, E, T, E, E, E, T] [([F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, E, T], [F, E, E, E, F, E, E, E, E, T, F, E, T, E, E, E, T]), ([F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, E, T], [F, E, E, E, F, E, E, E, T, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3358 (And.intro z_3375 trivial))

theorem z_3381 : le (tf [F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, T, E] [([F, E, E, E, E, E, F, E, E, T, F, E, T, E, E, T, E], [F, E, E, E, E, F, E, E, E, T, F, E, T, E, E, T, E]), ([F, E, E, E, E, E, F, E, T, E, F, E, E, T, E, T, E], [F, E, E, E, E, F, E, E, T, E, F, E, E, T, E, T, E]), ([F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, E, T], [F, E, E, E, E, F, E, E, T, E, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 (And.intro z_3376 (And.intro z_3380 trivial)))

theorem z_3382 : le (tf [F, E, E, E, E, F, T, E, E, E, F, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, T, E, E, E, F, E, T, E, E, E, T] [([F, E, E, E, E, F, E, T, E, E, F, E, T, E, E, E, T], [F, E, E, E, F, E, E, T, E, E, F, E, T, E, E, E, T]), ([F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, E, T], [F, E, E, E, F, E, T, E, E, E, F, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_807 (And.intro z_1715 trivial))

theorem z_3383 : le (tf [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E] [([F, E, E, E, E, E, E, F, T, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, T, E]), ([F, E, E, E, E, E, T, F, E, E, F, E, E, T, E, T, E], [F, E, E, E, E, F, T, E, E, E, F, E, E, T, E, T, E]), ([F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, E, T], [F, E, E, E, E, F, T, E, E, E, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3381 (And.intro z_3378 (And.intro z_3382 trivial)))

theorem z_3384 : le (tf [F, E, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E] [([F, E, E, E, E, E, E, T, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, T, E, E, F, E, T, E, T, E, E]), ([F, E, E, E, E, E, T, E, F, E, F, E, E, T, T, E, E], [F, E, E, E, E, E, T, F, E, E, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, T, E, F, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2922 (And.intro z_3379 (And.intro z_3383 trivial)))

theorem z_3385 : le (tf [E, F, E, E, E, E, T, E, F, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, F, E, T, T, E, E, E] [([E, F, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, T, F, E, F, E, T, T, E, E, E]), ([E, F, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3367 (And.intro z_3384 trivial))

theorem z_3386 : le (tf [F, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, T] [([F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, E, T], [F, E, E, E, E, F, E, E, E, T, F, T, E, E, E, E, T]), ([F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, E, T], [F, E, E, E, E, F, E, E, T, E, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3362 (And.intro z_3380 trivial))

theorem z_3387 : le (tf [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T] [([F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, T]), ([F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, E, T], [F, E, E, E, E, F, T, E, E, E, F, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3386 (And.intro z_3382 trivial))

theorem z_3388 : le (tf [F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E] [([F, E, E, E, E, E, E, T, F, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, F, T, E, E, F, T, E, E, E, T, E]), ([F, E, E, E, E, E, T, E, F, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E]), ([F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1694 (And.intro z_3383 (And.intro z_3387 trivial)))

theorem z_3389 : le (tf [E, F, E, E, E, E, T, E, F, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, E, F, T, E, E, T, E, E] [([E, F, E, E, E, E, E, T, F, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, F, T, E, E, F, T, E, E, T, E, E]), ([E, F, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, T, E, F, E, F, E, T, E, T, E, E]), ([E, F, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2923 (And.intro z_3384 (And.intro z_3388 trivial)))

theorem z_3390 : le (tf [E, E, F, E, E, E, T, E, F, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, E, F, T, E, T, E, E, E] [([E, E, F, E, E, E, E, T, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, E, T, F, E, F, T, E, T, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, F, E, T, T, E, E, E], [E, F, E, E, E, E, T, E, F, E, F, E, T, T, E, E, E]), ([E, E, F, E, E, E, T, E, F, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, T, E, F, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3368 (And.intro z_3385 (And.intro z_3389 trivial)))

theorem z_3391 : le (tf [E, E, E, F, E, E, T, E, F, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, E, F, T, T, E, E, E, E] [([E, E, E, F, E, E, E, T, F, E, F, T, T, E, E, E, E], [E, E, F, E, E, E, E, T, F, E, F, T, T, E, E, E, E]), ([E, E, E, F, E, E, T, E, F, E, F, T, E, T, E, E, E], [E, E, F, E, E, E, T, E, F, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3369 (And.intro z_3390 trivial))

theorem z_3392 : le (tf [F, E, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T] [([F, E, E, E, E, E, E, T, F, T, F, E, E, E, E, E, T], [F, E, E, E, E, E, F, T, E, T, F, E, E, E, E, E, T]), ([F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1695 (And.intro z_3387 trivial))

theorem z_3393 : le (tf [E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, T, E] [([E, F, E, E, E, E, E, T, F, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, F, T, E, T, F, E, E, E, E, T, E]), ([E, F, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, T, E, F, E, F, T, E, E, E, T, E]), ([E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T], [F, E, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1696 (And.intro z_3388 (And.intro z_3392 trivial)))

theorem z_3394 : le (tf [E, E, F, E, E, E, T, E, F, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, E, F, T, F, E, E, E, T, E, E] [([E, E, F, E, E, E, E, T, F, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, F, T, E, T, F, E, E, E, T, E, E]), ([E, E, F, E, E, E, T, E, F, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, T, E, F, E, F, T, E, E, T, E, E]), ([E, E, F, E, E, E, T, E, F, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2924 (And.intro z_3389 (And.intro z_3393 trivial)))

theorem z_3395 : le (tf [E, E, E, F, E, E, T, E, F, T, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, E, F, T, F, E, E, T, E, E, E] [([E, E, E, F, E, E, E, T, F, T, F, E, E, T, E, E, E], [E, E, F, E, E, E, E, T, F, T, F, E, E, T, E, E, E]), ([E, E, E, F, E, E, T, E, F, E, F, T, E, T, E, E, E], [E, E, F, E, E, E, T, E, F, E, F, T, E, T, E, E, E]), ([E, E, E, F, E, E, T, E, F, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, T, E, F, T, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3370 (And.intro z_3390 (And.intro z_3394 trivial)))

theorem z_3396 : le (tf [E, E, E, E, F, E, T, E, F, T, F, E, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, E, F, T, F, E, T, E, E, E, E] [([E, E, E, E, F, E, E, T, F, T, F, E, T, E, E, E, E], [E, E, E, F, E, E, E, T, F, T, F, E, T, E, E, E, E]), ([E, E, E, E, F, E, T, E, F, E, F, T, T, E, E, E, E], [E, E, E, F, E, E, T, E, F, E, F, T, T, E, E, E, E]), ([E, E, E, E, F, E, T, E, F, T, F, E, E, T, E, E, E], [E, E, E, F, E, E, T, E, F, T, F, E, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3371 (And.intro z_3391 (And.intro z_3395 trivial)))

theorem z_3397 : le (tf [F, E, E, E, F, E, E, E, E, E, F, T, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, E, E, E, F, T, T, T, E, E, E] [([F, E, E, E, F, E, E, E, E, E, F, T, T, E, T, E, E], [F, E, E, F, E, E, E, E, E, E, F, T, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_605 trivial)

theorem z_3398 : le (tf [F, E, E, E, E, F, E, E, E, T, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, E, E, T, F, E, T, T, E, E, E] [([F, E, E, E, E, F, E, E, E, E, F, T, T, T, E, E, E], [F, E, E, E, F, E, E, E, E, E, F, T, T, T, E, E, E]), ([F, E, E, E, E, F, E, E, E, T, F, E, T, E, T, E, E], [F, E, E, E, F, E, E, E, E, T, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3397 (And.intro z_610 trivial))

theorem z_3399 : le (tf [F, E, E, E, E, E, F, E, E, T, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, E, T, F, T, E, T, E, E, E] [([F, E, E, E, E, E, F, E, E, T, F, E, T, T, E, E, E], [F, E, E, E, E, F, E, E, E, T, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, F, E, E, T, F, T, E, E, T, E, E], [F, E, E, E, E, F, E, E, E, T, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3398 (And.intro z_613 trivial))

theorem z_3400 : le (tf [F, E, E, E, E, E, E, F, E, T, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, E, T, F, T, T, E, E, E, E] [([F, E, E, E, E, E, E, F, E, T, F, T, E, T, E, E, E], [F, E, E, E, E, E, F, E, E, T, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3399 trivial)

theorem z_3401 : le (tf [F, E, E, E, E, E, F, E, T, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, E, F, E, T, T, E, E, E] [([F, E, E, E, E, E, F, E, E, T, F, E, T, T, E, E, E], [F, E, E, E, E, F, E, E, E, T, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, F, E, T, E, F, E, T, E, T, E, E], [F, E, E, E, E, F, E, E, T, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3398 (And.intro z_620 trivial))

theorem z_3402 : le (tf [F, E, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E] [([F, E, E, E, E, E, E, F, E, T, F, T, E, T, E, E, E], [F, E, E, E, E, E, F, E, E, T, F, T, E, T, E, E, E]), ([F, E, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, F, E, T, E, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3399 (And.intro z_3401 (And.intro z_623 trivial)))

theorem z_3403 : le (tf [E, F, E, E, E, E, E, F, T, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, E, F, T, T, E, E, E, E] [([E, F, E, E, E, E, E, F, E, T, F, T, T, E, E, E, E], [F, E, E, E, E, E, E, F, E, T, F, T, T, E, E, E, E]), ([E, F, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E], [F, E, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3400 (And.intro z_3402 trivial))

theorem z_3404 : le (tf [F, E, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E] [([F, E, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, F, E, T, E, F, E, T, T, E, E, E]), ([F, E, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, T, F, E, F, E, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3401 (And.intro z_674 trivial))

theorem z_3405 : le (tf [E, F, E, E, E, E, T, F, E, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, E, E, F, T, E, T, E, E, E] [([E, F, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E], [F, E, E, E, E, E, E, F, T, E, F, T, E, T, E, E, E]), ([E, F, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E]), ([E, F, E, E, E, E, T, F, E, E, F, T, E, E, T, E, E], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3402 (And.intro z_3404 (And.intro z_684 trivial)))

theorem z_3406 : le (tf [E, E, F, E, E, E, T, F, E, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, E, E, F, T, T, E, E, E, E] [([E, E, F, E, E, E, E, F, T, E, F, T, T, E, E, E, E], [E, F, E, E, E, E, E, F, T, E, F, T, T, E, E, E, E]), ([E, E, F, E, E, E, T, F, E, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, T, F, E, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3403 (And.intro z_3405 trivial))

theorem z_3407 : le (tf [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E] [([F, E, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, T, F, E, F, E, E, T, E, T, E, E]), ([F, E, E, E, E, T, E, F, E, E, F, E, E, T, T, E, E], [F, E, E, E, E, T, F, E, E, E, F, E, E, T, T, E, E]), ([F, E, E, E, E, T, E, F, E, E, F, E, T, E, E, T, E], [F, E, E, E, E, T, F, E, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_674 (And.intro z_829 (And.intro z_831 trivial)))

theorem z_3408 : le (tf [F, E, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E] [([F, E, E, E, E, E, T, E, F, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E]), ([F, E, E, E, E, T, E, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3404 (And.intro z_3407 trivial))

theorem z_3409 : le (tf [F, E, E, E, E, T, E, F, E, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, F, E, E, F, T, E, E, E, T, E] [([F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, T, F, E, F, E, T, E, E, E, T, E]), ([F, E, E, E, E, T, E, F, E, E, F, E, T, E, E, T, E], [F, E, E, E, E, T, F, E, E, E, F, E, T, E, E, T, E]), ([F, E, E, E, E, T, E, F, E, E, F, T, E, E, E, E, T], [F, E, E, E, E, T, F, E, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_683 (And.intro z_831 (And.intro z_813 trivial)))

theorem z_3410 : le (tf [F, E, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E] [([F, E, E, E, E, E, T, E, F, E, F, T, E, E, T, E, E], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, T, E, E]), ([F, E, E, E, E, T, E, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E]), ([F, E, E, E, E, T, E, E, F, E, F, T, E, E, E, T, E], [F, E, E, E, E, T, E, F, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_684 (And.intro z_3407 (And.intro z_3409 trivial)))

theorem z_3411 : le (tf [E, F, E, E, E, T, E, E, F, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, E, F, E, F, T, E, T, E, E, E] [([E, F, E, E, E, E, T, E, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, T, F, E, E, F, T, E, T, E, E, E]), ([E, F, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E], [F, E, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E]), ([E, F, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E], [F, E, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3405 (And.intro z_3408 (And.intro z_3410 trivial)))

theorem z_3412 : le (tf [E, E, F, E, E, T, E, E, F, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, E, F, E, F, T, T, E, E, E, E] [([E, E, F, E, E, E, T, E, F, E, F, T, T, E, E, E, E], [E, E, F, E, E, E, T, F, E, E, F, T, T, E, E, E, E]), ([E, E, F, E, E, T, E, E, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, T, E, E, F, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3406 (And.intro z_3411 trivial))

theorem z_3413 : le (tf [F, E, E, E, T, E, E, F, E, E, F, E, E, T, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, F, E, E, F, E, E, T, T, E, E] [([F, E, E, E, E, T, E, F, E, E, F, E, E, T, T, E, E], [F, E, E, E, E, T, F, E, E, E, F, E, E, T, T, E, E]), ([F, E, E, E, T, E, E, F, E, E, F, E, E, T, E, T, E], [F, E, E, E, T, E, F, E, E, E, F, E, E, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_829 (And.intro z_1717 trivial))

theorem z_3414 : le (tf [F, E, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E] [([F, E, E, E, E, T, E, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E]), ([F, E, E, E, T, E, E, E, F, E, F, E, E, T, T, E, E], [F, E, E, E, T, E, E, F, E, E, F, E, E, T, T, E, E]), ([F, E, E, E, T, E, E, E, F, E, F, E, T, E, E, T, E], [F, E, E, E, T, E, E, F, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3407 (And.intro z_3413 (And.intro z_1719 trivial)))

theorem z_3415 : le (tf [E, F, E, E, T, E, E, E, F, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, F, E, F, E, T, T, E, E, E] [([E, F, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E], [F, E, E, E, E, T, E, E, F, E, F, E, T, T, E, E, E]), ([E, F, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3408 (And.intro z_3414 trivial))

theorem z_3416 : le (tf [E, F, E, E, T, E, E, E, F, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, E, F, E, F, T, E, E, T, E, E] [([E, F, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E], [F, E, E, E, E, T, E, E, F, E, F, T, E, E, T, E, E]), ([E, F, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E], [F, E, E, E, T, E, E, E, F, E, F, E, T, E, T, E, E]), ([E, F, E, E, T, E, E, E, F, E, F, T, E, E, E, T, E], [E, F, E, E, T, E, E, F, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3410 (And.intro z_3414 (And.intro z_1721 trivial)))

theorem z_3417 : le (tf [E, E, F, E, T, E, E, E, F, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, E, F, E, F, T, E, T, E, E, E] [([E, E, F, E, E, T, E, E, F, E, F, T, E, T, E, E, E], [E, F, E, E, E, T, E, E, F, E, F, T, E, T, E, E, E]), ([E, E, F, E, T, E, E, E, F, E, F, E, T, T, E, E, E], [E, F, E, E, T, E, E, E, F, E, F, E, T, T, E, E, E]), ([E, E, F, E, T, E, E, E, F, E, F, T, E, E, T, E, E], [E, F, E, E, T, E, E, E, F, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3411 (And.intro z_3415 (And.intro z_3416 trivial)))

theorem z_3418 : le (tf [E, E, E, F, T, E, E, E, F, E, F, T, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, E, F, E, F, T, T, E, E, E, E] [([E, E, E, F, E, T, E, E, F, E, F, T, T, E, E, E, E], [E, E, F, E, E, T, E, E, F, E, F, T, T, E, E, E, E]), ([E, E, E, F, T, E, E, E, F, E, F, T, E, T, E, E, E], [E, E, F, E, T, E, E, E, F, E, F, T, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3412 (And.intro z_3417 trivial))

theorem z_3419 : le (tf [E, F, E, E, E, E, E, F, E, T, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, E, T, F, T, E, T, E, E, E] [([E, F, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E]), ([E, F, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E], [F, E, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3361 (And.intro z_3364 trivial))

theorem z_3420 : le (tf [F, E, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E] [([F, E, E, E, E, E, E, F, E, T, F, E, T, E, T, E, E], [F, E, E, E, E, E, F, E, E, T, F, E, T, E, T, E, E]), ([F, E, E, E, E, E, E, F, T, E, F, E, E, T, T, E, E], [F, E, E, E, E, E, F, E, T, E, F, E, E, T, T, E, E]), ([F, E, E, E, E, E, E, F, T, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3360 (And.intro z_3377 (And.intro z_3381 trivial)))

theorem z_3421 : le (tf [E, F, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E] [([E, F, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E], [F, E, E, E, E, E, E, F, E, T, F, E, T, T, E, E, E]), ([E, F, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3361 (And.intro z_3420 trivial))

theorem z_3422 : le (tf [F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E] [([F, E, E, E, E, E, E, F, E, T, F, T, E, E, E, T, E], [F, E, E, E, E, E, F, E, E, T, F, T, E, E, E, T, E]), ([F, E, E, E, E, E, E, F, T, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, F, E, T, E, F, E, T, E, E, T, E]), ([F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3363 (And.intro z_3381 (And.intro z_3386 trivial)))

theorem z_3423 : le (tf [E, F, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E] [([E, F, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E], [F, E, E, E, E, E, E, F, E, T, F, T, E, E, T, E, E]), ([E, F, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E]), ([E, F, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3364 (And.intro z_3420 (And.intro z_3422 trivial)))

theorem z_3424 : le (tf [E, E, F, E, E, E, E, F, T, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, F, T, E, F, T, E, T, E, E, E] [([E, E, F, E, E, E, E, F, E, T, F, T, E, T, E, E, E], [E, F, E, E, E, E, E, F, E, T, F, T, E, T, E, E, E]), ([E, E, F, E, E, E, E, F, T, E, F, E, T, T, E, E, E], [E, F, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E]), ([E, E, F, E, E, E, E, F, T, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3419 (And.intro z_3421 (And.intro z_3423 trivial)))

theorem z_3425 : le (tf [F, E, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T] [([F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3386 trivial)

theorem z_3426 : le (tf [E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, T, E] [([E, F, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E]), ([E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T], [F, E, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3422 (And.intro z_3425 trivial))

theorem z_3427 : le (tf [E, E, F, E, E, E, E, F, T, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, E, F, T, T, F, E, E, E, T, E, E] [([E, E, F, E, E, E, E, F, T, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E]), ([E, E, F, E, E, E, E, F, T, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3423 (And.intro z_3426 trivial))

theorem z_3428 : le (tf [E, E, E, F, E, E, E, F, T, T, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, E, F, T, T, F, E, E, T, E, E, E] [([E, E, E, F, E, E, E, F, T, E, F, T, E, T, E, E, E], [E, E, F, E, E, E, E, F, T, E, F, T, E, T, E, E, E]), ([E, E, E, F, E, E, E, F, T, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, E, F, T, T, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3424 (And.intro z_3427 trivial))

theorem z_3429 : le (tf [E, F, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E] [([E, F, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E], [F, E, E, E, E, E, E, F, T, E, F, E, T, E, T, E, E]), ([E, F, E, E, E, E, T, F, E, E, F, E, E, T, T, E, E], [F, E, E, E, E, E, T, F, E, E, F, E, E, T, T, E, E]), ([E, F, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3420 (And.intro z_3379 (And.intro z_3383 trivial)))

theorem z_3430 : le (tf [E, E, F, E, E, E, T, F, E, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, E, E, F, E, T, T, E, E, E] [([E, E, F, E, E, E, E, F, T, E, F, E, T, T, E, E, E], [E, F, E, E, E, E, E, F, T, E, F, E, T, T, E, E, E]), ([E, E, F, E, E, E, T, F, E, E, F, E, T, E, T, E, E], [E, F, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3421 (And.intro z_3429 trivial))

theorem z_3431 : le (tf [E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, T, E] [([E, F, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E], [F, E, E, E, E, E, E, F, T, E, F, T, E, E, E, T, E]), ([E, F, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, E, E, T, E]), ([E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3422 (And.intro z_3383 (And.intro z_3387 trivial)))

theorem z_3432 : le (tf [E, E, F, E, E, E, T, F, E, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, E, E, F, T, E, E, T, E, E] [([E, E, F, E, E, E, E, F, T, E, F, T, E, E, T, E, E], [E, F, E, E, E, E, E, F, T, E, F, T, E, E, T, E, E]), ([E, E, F, E, E, E, T, F, E, E, F, E, T, E, T, E, E], [E, F, E, E, E, E, T, F, E, E, F, E, T, E, T, E, E]), ([E, E, F, E, E, E, T, F, E, E, F, T, E, E, E, T, E], [E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3423 (And.intro z_3429 (And.intro z_3431 trivial)))

theorem z_3433 : le (tf [E, E, E, F, E, E, T, F, E, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, F, E, E, F, T, E, T, E, E, E] [([E, E, E, F, E, E, E, F, T, E, F, T, E, T, E, E, E], [E, E, F, E, E, E, E, F, T, E, F, T, E, T, E, E, E]), ([E, E, E, F, E, E, T, F, E, E, F, E, T, T, E, E, E], [E, E, F, E, E, E, T, F, E, E, F, E, T, T, E, E, E]), ([E, E, E, F, E, E, T, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, E, E, T, F, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3424 (And.intro z_3430 (And.intro z_3432 trivial)))

theorem z_3434 : le (tf [E, F, E, E, E, E, T, F, E, T, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, E, T, F, E, E, E, E, E, T] [([E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T], [F, E, E, E, E, E, E, F, T, T, F, E, E, E, E, E, T]), ([E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T], [F, E, E, E, E, E, T, F, E, E, F, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3425 (And.intro z_3387 trivial))

theorem z_3435 : le (tf [E, E, F, E, E, E, T, F, E, T, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, E, T, F, E, E, E, E, T, E] [([E, E, F, E, E, E, E, F, T, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, E, F, T, T, F, E, E, E, E, T, E]), ([E, E, F, E, E, E, T, F, E, E, F, T, E, E, E, T, E], [E, F, E, E, E, E, T, F, E, E, F, T, E, E, E, T, E]), ([E, E, F, E, E, E, T, F, E, T, F, E, E, E, E, E, T], [E, F, E, E, E, E, T, F, E, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3426 (And.intro z_3431 (And.intro z_3434 trivial)))

theorem z_3436 : le (tf [E, E, E, F, E, E, T, F, E, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, F, E, T, F, E, E, E, T, E, E] [([E, E, E, F, E, E, E, F, T, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, E, F, T, T, F, E, E, E, T, E, E]), ([E, E, E, F, E, E, T, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, E, E, T, F, E, E, F, T, E, E, T, E, E]), ([E, E, E, F, E, E, T, F, E, T, F, E, E, E, E, T, E], [E, E, F, E, E, E, T, F, E, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3427 (And.intro z_3432 (And.intro z_3435 trivial)))

theorem z_3437 : le (tf [E, E, E, E, F, E, T, F, E, T, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, F, E, T, F, E, E, T, E, E, E] [([E, E, E, E, F, E, E, F, T, T, F, E, E, T, E, E, E], [E, E, E, F, E, E, E, F, T, T, F, E, E, T, E, E, E]), ([E, E, E, E, F, E, T, F, E, E, F, T, E, T, E, E, E], [E, E, E, F, E, E, T, F, E, E, F, T, E, T, E, E, E]), ([E, E, E, E, F, E, T, F, E, T, F, E, E, E, T, E, E], [E, E, E, F, E, E, T, F, E, T, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3428 (And.intro z_3433 (And.intro z_3436 trivial)))

theorem z_3438 : le (tf [E, F, E, E, E, T, E, F, E, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, F, E, E, F, E, T, T, E, E, E] [([E, F, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E], [F, E, E, E, E, E, T, F, E, E, F, E, T, T, E, E, E]), ([E, F, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E], [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3404 (And.intro z_3407 trivial))

theorem z_3439 : le (tf [E, E, F, E, E, T, E, F, E, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, F, E, E, F, T, E, T, E, E, E] [([E, E, F, E, E, E, T, F, E, E, F, T, E, T, E, E, E], [E, F, E, E, E, E, T, F, E, E, F, T, E, T, E, E, E]), ([E, E, F, E, E, T, E, F, E, E, F, E, T, T, E, E, E], [E, F, E, E, E, T, E, F, E, E, F, E, T, T, E, E, E]), ([E, E, F, E, E, T, E, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, E, T, F, E, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3405 (And.intro z_3438 (And.intro z_2925 trivial)))

theorem z_3440 : le (tf [E, F, E, E, T, E, E, F, E, E, F, E, T, E, T, E, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, E, F, E, E, F, E, T, E, T, E, E] [([E, F, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E], [F, E, E, E, E, T, E, F, E, E, F, E, T, E, T, E, E]), ([E, F, E, E, T, E, E, F, E, E, F, E, E, T, T, E, E], [F, E, E, E, T, E, E, F, E, E, F, E, E, T, T, E, E]), ([E, F, E, E, T, E, E, F, E, E, F, E, T, E, E, T, E], [F, E, E, E, T, E, E, F, E, E, F, E, T, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3407 (And.intro z_3413 (And.intro z_1719 trivial)))

theorem z_3441 : le (tf [E, E, F, E, T, E, E, F, E, E, F, E, T, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, F, E, T, T, E, E, E] [([E, E, F, E, E, T, E, F, E, E, F, E, T, T, E, E, E], [E, F, E, E, E, T, E, F, E, E, F, E, T, T, E, E, E]), ([E, E, F, E, T, E, E, F, E, E, F, E, T, E, T, E, E], [E, F, E, E, T, E, E, F, E, E, F, E, T, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3438 (And.intro z_3440 trivial))

theorem z_3442 : le (tf [E, E, F, E, T, E, E, F, E, E, F, T, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, E, F, E, E, F, T, E, E, T, E, E] [([E, E, F, E, E, T, E, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, E, T, F, E, E, E, F, T, E, E, T, E, E]), ([E, E, F, E, T, E, E, F, E, E, F, E, T, E, T, E, E], [E, F, E, E, T, E, E, F, E, E, F, E, T, E, T, E, E]), ([E, E, F, E, T, E, E, F, E, E, F, T, E, E, E, T, E], [E, F, E, E, T, E, E, F, E, E, F, T, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2925 (And.intro z_3440 (And.intro z_1721 trivial)))

theorem z_3443 : le (tf [E, E, E, F, T, E, E, F, E, E, F, T, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, F, E, E, F, T, E, T, E, E, E] [([E, E, E, F, E, T, E, F, E, E, F, T, E, T, E, E, E], [E, E, F, E, E, T, E, F, E, E, F, T, E, T, E, E, E]), ([E, E, E, F, T, E, E, F, E, E, F, E, T, T, E, E, E], [E, E, F, E, T, E, E, F, E, E, F, E, T, T, E, E, E]), ([E, E, E, F, T, E, E, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, T, E, E, F, E, E, F, T, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3439 (And.intro z_3441 (And.intro z_3442 trivial)))

theorem z_3444 : le (tf [E, E, E, F, T, E, E, F, E, T, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, F, E, T, F, E, E, E, T, E, E] [([E, E, E, F, E, T, E, F, E, T, F, E, E, E, T, E, E], [E, E, E, F, E, T, F, E, E, T, F, E, E, E, T, E, E]), ([E, E, E, F, T, E, E, F, E, E, F, T, E, E, T, E, E], [E, E, F, E, T, E, E, F, E, E, F, T, E, E, T, E, E]), ([E, E, E, F, T, E, E, F, E, T, F, E, E, E, E, T, E], [E, E, F, E, T, E, E, F, E, T, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2926 (And.intro z_3442 (And.intro z_1723 trivial)))

theorem z_3445 : le (tf [E, E, E, E, T, F, E, F, E, T, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, F, E, T, F, E, E, T, E, E, E] [([E, E, E, E, E, F, T, F, E, T, F, E, E, T, E, E, E], [E, E, E, E, F, E, T, F, E, T, F, E, E, T, E, E, E]), ([E, E, E, E, T, F, E, F, E, E, F, T, E, T, E, E, E], [E, E, E, F, T, E, E, F, E, E, F, T, E, T, E, E, E]), ([E, E, E, E, T, F, E, F, E, T, F, E, E, E, T, E, E], [E, E, E, F, T, E, E, F, E, T, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3437 (And.intro z_3443 (And.intro z_3444 trivial)))

theorem z_3446 : le (tf [E, E, E, E, T, F, E, E, F, T, F, E, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, E, F, T, F, E, T, E, E, E, E] [([E, E, E, E, E, F, T, E, F, T, F, E, T, E, E, E, E], [E, E, E, E, F, E, T, E, F, T, F, E, T, E, E, E, E]), ([E, E, E, E, T, F, E, E, F, E, F, T, T, E, E, E, E], [E, E, E, F, T, E, E, E, F, E, F, T, T, E, E, E, E]), ([E, E, E, E, T, F, E, E, F, T, F, E, E, T, E, E, E], [E, E, E, E, T, F, E, F, E, T, F, E, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3396 (And.intro z_3418 (And.intro z_3445 trivial)))

theorem z_3447 : le (tf [E, F, E, E, E, E, T, T, F, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, T, F, E, F, E, E, E, E, E, T] [([E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T], [F, E, E, E, E, E, T, E, F, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3392 trivial)

theorem z_3448 : le (tf [E, E, F, E, E, E, T, T, F, E, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, F, E, F, E, E, E, E, T, E] [([E, E, F, E, E, E, T, E, F, T, F, E, E, E, E, T, E], [E, F, E, E, E, E, T, E, F, T, F, E, E, E, E, T, E]), ([E, E, F, E, E, E, T, T, F, E, F, E, E, E, E, E, T], [E, F, E, E, E, E, T, T, F, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3393 (And.intro z_3447 trivial))

theorem z_3449 : le (tf [E, E, E, F, E, E, T, T, F, E, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, E, T, T, F, E, F, E, E, E, T, E, E] [([E, E, E, F, E, E, T, E, F, T, F, E, E, E, T, E, E], [E, E, F, E, E, E, T, E, F, T, F, E, E, E, T, E, E]), ([E, E, E, F, E, E, T, T, F, E, F, E, E, E, E, T, E], [E, E, F, E, E, E, T, T, F, E, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3394 (And.intro z_3448 trivial))

theorem z_3450 : le (tf [E, E, E, E, F, E, T, T, F, E, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, F, E, T, T, F, E, F, E, E, T, E, E, E] [([E, E, E, E, F, E, T, E, F, T, F, E, E, T, E, E, E], [E, E, E, F, E, E, T, E, F, T, F, E, E, T, E, E, E]), ([E, E, E, E, F, E, T, T, F, E, F, E, E, E, T, E, E], [E, E, E, F, E, E, T, T, F, E, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3395 (And.intro z_3449 trivial))

theorem z_3451 : le (tf [E, E, F, E, E, E, T, T, F, F, E, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, T, F, F, E, E, E, E, T, E, E] [([E, E, F, E, E, E, T, T, F, F, E, E, E, E, E, T, E], [E, F, E, E, E, E, T, T, F, F, E, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1706 trivial)

theorem z_3452 : le (tf [E, E, E, F, E, T, E, T, F, F, E, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, E, T, F, F, E, E, E, E, T, E, E] [([E, E, E, F, E, E, T, T, F, F, E, E, E, E, T, E, E], [E, E, F, E, E, E, T, T, F, F, E, E, E, E, T, E, E]), ([E, E, E, F, E, T, E, T, F, F, E, E, E, E, E, T, E], [E, E, F, E, E, T, E, T, F, F, E, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3451 (And.intro z_1708 trivial))

theorem z_3453 : le (tf [E, E, E, F, T, E, E, T, F, E, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, E, E, T, F, E, F, E, E, E, T, E, E] [([E, E, E, F, E, T, E, T, F, E, F, E, E, E, T, E, E], [E, E, E, F, E, T, E, T, F, F, E, E, E, E, T, E, E]), ([E, E, E, F, T, E, E, E, F, T, F, E, E, E, T, E, E], [E, E, E, F, T, E, E, F, E, T, F, E, E, E, T, E, E]), ([E, E, E, F, T, E, E, T, F, E, F, E, E, E, E, T, E], [E, E, F, E, T, E, E, T, F, E, F, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3452 (And.intro z_3444 (And.intro z_1725 trivial)))

theorem z_3454 : le (tf [E, E, E, E, T, F, E, T, F, E, F, E, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, F, E, E, T, E, E, E] [([E, E, E, E, E, F, T, T, F, E, F, E, E, T, E, E, E], [E, E, E, E, F, E, T, T, F, E, F, E, E, T, E, E, E]), ([E, E, E, E, T, F, E, E, F, T, F, E, E, T, E, E, E], [E, E, E, E, T, F, E, F, E, T, F, E, E, T, E, E, E]), ([E, E, E, E, T, F, E, T, F, E, F, E, E, E, T, E, E], [E, E, E, F, T, E, E, T, F, E, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3450 (And.intro z_3445 (And.intro z_3453 trivial)))

theorem z_3455 : le (tf [E, E, E, E, T, F, E, T, F, E, E, F, T, E, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, E, F, T, E, E, E, E] [([E, E, E, E, E, F, T, T, F, E, E, F, T, E, E, E, E], [E, E, E, E, F, E, T, T, F, E, E, F, T, E, E, E, E]), ([E, E, E, E, T, F, E, E, F, T, E, F, T, E, E, E, E], [E, E, E, E, T, F, E, E, F, T, F, E, T, E, E, E, E]), ([E, E, E, E, T, F, E, T, F, E, E, F, E, T, E, E, E], [E, E, E, E, T, F, E, T, F, E, F, E, E, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3342 (And.intro z_3446 (And.intro z_3454 trivial)))

theorem z_3456 : le (tf [E, E, E, E, T, F, E, T, F, E, E, T, E, F, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, E, T, E, F, E, E, E] [([E, E, E, E, E, F, T, T, F, E, E, T, E, F, E, E, E], [E, E, E, E, F, E, T, T, F, E, E, T, E, F, E, E, E]), ([E, E, E, E, T, F, E, E, F, T, E, T, E, F, E, E, E], [E, E, E, F, T, E, E, E, F, T, E, T, E, F, E, E, E]), ([E, E, E, E, T, F, E, T, F, E, E, E, T, F, E, E, E], [E, E, E, E, T, F, E, T, F, E, E, F, T, E, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3327 (And.intro z_3331 (And.intro z_3455 trivial)))

theorem z_3457 : le (tf [E, E, E, E, T, F, E, T, F, E, T, E, E, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, E, T, E, E, E, F, E, E] [([E, E, E, E, E, F, T, T, F, E, T, E, E, E, F, E, E], [E, E, E, E, F, E, T, T, F, E, T, E, E, E, F, E, E]), ([E, E, E, E, T, F, E, E, F, T, T, E, E, E, F, E, E], [E, E, E, F, T, E, E, E, F, T, T, E, E, E, F, E, E]), ([E, E, E, E, T, F, E, T, F, E, E, T, E, E, F, E, E], [E, E, E, E, T, F, E, T, F, E, E, T, E, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3303 (And.intro z_3315 (And.intro z_3456 trivial)))

theorem z_3458 : le (tf [E, E, E, E, T, F, E, T, F, T, E, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, F, E, T, F, T, E, E, E, E, E, F, E] [([E, E, E, E, E, F, T, T, F, T, E, E, E, E, E, F, E], [E, E, E, E, F, E, T, T, F, T, E, E, E, E, E, F, E]), ([E, E, E, E, T, F, E, T, F, E, T, E, E, E, E, F, E], [E, E, E, E, T, F, E, T, F, E, T, E, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3297 (And.intro z_3457 trivial))

theorem z_3459 : le (tf [E, E, E, T, E, F, E, T, F, T, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, F, E, T, F, T, E, E, E, E, E, E, F] [([E, E, E, E, T, F, E, T, F, T, E, E, E, E, E, E, F], [E, E, E, E, T, F, E, T, F, T, E, E, E, E, E, F, E]), ([E, E, E, T, E, F, E, T, F, E, T, E, E, E, E, E, F], [E, E, E, T, F, E, E, T, F, E, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3458 (And.intro z_1732 trivial))

theorem z_3460 : le (tf [E, E, E, E, T, T, F, F, F, E, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, F, E, E, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3461 : le (tf [E, E, E, E, T, T, F, F, E, F, E, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, F, E, E, E, E, E, T, E] [([E, E, E, E, T, T, F, F, E, F, E, E, E, E, E, E, T], [E, E, E, E, T, T, F, F, F, E, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3460 trivial)

theorem z_3462 : le (tf [E, E, E, E, T, T, F, F, E, E, F, E, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, F, E, E, E, T, E, E] [([E, E, E, E, T, T, F, F, E, E, F, E, E, E, E, T, E], [E, E, E, E, T, T, F, F, E, F, E, E, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3461 trivial)

theorem z_3463 : le (tf [E, E, E, E, T, T, F, F, E, E, E, F, E, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, E, T, T, F, F, E, E, E, F, E, T, E, E, E] [([E, E, E, E, T, T, F, F, E, E, E, F, E, E, T, E, E], [E, E, E, E, T, T, F, F, E, E, F, E, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3462 trivial)

theorem z_3464 : le (tf [F, E, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T] [([F, E, E, E, E, E, F, E, T, F, E, T, E, E, E, E, T], [F, E, E, E, E, F, E, E, T, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_677 trivial)

theorem z_3465 : le (tf [F, E, E, E, E, E, E, F, T, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, E, F, T, F, T, E, E, E, E, T, E] [([F, E, E, E, E, E, E, F, T, F, E, T, E, E, E, T, E], [F, E, E, E, E, E, F, E, T, F, E, T, E, E, E, T, E]), ([F, E, E, E, E, E, E, F, T, F, T, E, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_678 (And.intro z_3464 trivial))

theorem z_3466 : le (tf [E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, T, E] [([E, F, E, E, E, E, E, F, T, F, T, E, E, E, E, T, E], [F, E, E, E, E, E, E, F, T, F, T, E, E, E, E, T, E]), ([E, F, E, E, E, E, T, F, E, F, E, T, E, E, E, T, E], [F, E, E, E, E, E, T, F, E, F, E, T, E, E, E, T, E]), ([E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3465 (And.intro z_683 (And.intro z_2944 trivial)))

theorem z_3467 : le (tf [E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, T, E] [([E, E, F, E, E, E, T, F, E, F, T, E, E, E, E, T, E], [E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, T, E]), ([E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, E, T], [E, E, F, E, E, F, T, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3466 (And.intro z_2945 trivial))

theorem z_3468 : le (tf [E, F, E, E, E, E, T, F, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, T, F, T, F, E, E, E, E, E, E, T] [([E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 trivial)

theorem z_3469 : le (tf [E, F, E, E, E, T, E, F, T, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, F, T, E, F, E, E, E, E, E, T] [([E, F, E, E, E, E, T, F, T, E, F, E, E, E, E, E, T], [E, F, E, E, E, E, T, F, T, F, E, E, E, E, E, E, T]), ([E, F, E, E, E, T, E, F, E, T, F, E, E, E, E, E, T], [E, F, E, E, E, T, F, E, E, T, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3468 (And.intro z_1698 trivial))

theorem z_3470 : le (tf [E, E, F, E, E, T, E, F, T, E, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, F, T, E, F, E, E, E, E, T, E] [([E, E, F, E, E, E, T, F, T, E, F, E, E, E, E, T, E], [E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, T, E]), ([E, E, F, E, E, T, E, F, E, T, F, E, E, E, E, T, E], [E, E, F, E, E, T, F, E, E, T, F, E, E, E, E, T, E]), ([E, E, F, E, E, T, E, F, T, E, F, E, E, E, E, E, T], [E, F, E, E, E, T, E, F, T, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3467 (And.intro z_1699 (And.intro z_3469 trivial)))

theorem z_3471 : le (tf [E, E, F, E, E, T, T, F, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, T, F, E, E, F, E, E, E, E, E, T] [([E, E, F, E, E, T, E, F, T, E, F, E, E, E, E, E, T], [E, F, E, E, E, T, E, F, T, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3469 trivial)

theorem z_3472 : le (tf [E, E, E, F, E, T, T, F, E, E, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, T, F, E, E, F, E, E, E, E, T, E] [([E, E, E, F, E, T, E, F, T, E, F, E, E, E, E, T, E], [E, E, F, E, E, T, E, F, T, E, F, E, E, E, E, T, E]), ([E, E, E, F, E, T, T, F, E, E, F, E, E, E, E, E, T], [E, E, F, E, E, T, T, F, E, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3470 (And.intro z_3471 trivial))

theorem z_3473 : le (tf [F, E, F, E, E, E, E, T, E, F, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, E, T, E, F, E, E, E, E, E, T, T] [([F, E, F, E, E, E, E, E, T, F, E, E, E, E, E, T, T], [F, F, E, E, E, E, E, E, T, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_492 trivial)

theorem z_3474 : le (tf [F, E, E, F, E, E, E, T, E, F, E, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, E, T, E, F, E, E, E, E, T, E, T] [([F, E, E, F, E, E, E, E, T, F, E, E, E, E, T, E, T], [F, E, F, E, E, E, E, E, T, F, E, E, E, E, T, E, T]), ([F, E, E, F, E, E, E, T, E, F, E, E, E, E, E, T, T], [F, E, F, E, E, E, E, T, E, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_637 (And.intro z_3473 trivial))

theorem z_3475 : le (tf [F, E, E, E, F, E, E, T, E, F, E, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, T, E, F, E, E, E, E, T, T, E] [([F, E, E, E, F, E, E, E, T, F, E, E, E, E, T, T, E], [F, E, E, F, E, E, E, E, T, F, E, E, E, E, T, T, E]), ([F, E, E, E, F, E, E, T, E, F, E, E, E, E, T, E, T], [F, E, E, F, E, E, E, T, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_638 (And.intro z_3474 trivial))

theorem z_3476 : le (tf [F, E, E, E, F, E, E, T, E, F, E, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, E, T, E, F, E, E, E, T, E, E, T] [([F, E, E, E, F, E, E, E, T, F, E, E, E, T, E, E, T], [F, E, E, F, E, E, E, E, T, F, E, E, E, T, E, E, T]), ([F, E, E, E, F, E, E, T, E, F, E, E, E, E, T, E, T], [F, E, E, F, E, E, E, T, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_639 (And.intro z_3474 trivial))

theorem z_3477 : le (tf [F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, T, E] [([F, E, E, E, E, F, E, E, T, F, E, E, E, T, E, T, E], [F, E, E, E, F, E, E, E, T, F, E, E, E, T, E, T, E]), ([F, E, E, E, E, F, E, T, E, F, E, E, E, E, T, T, E], [F, E, E, E, F, E, E, T, E, F, E, E, E, E, T, T, E]), ([F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, E, T], [F, E, E, E, F, E, E, T, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_640 (And.intro z_3475 (And.intro z_3476 trivial)))

theorem z_3478 : le (tf [F, E, E, E, F, T, E, E, E, F, E, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, E, E, F, E, E, E, E, T, T, E] [([F, E, E, E, F, E, T, E, E, F, E, E, E, E, T, T, E], [F, E, E, F, E, E, T, E, E, F, E, E, E, E, T, T, E]), ([F, E, E, E, F, T, E, E, E, F, E, E, E, E, T, E, T], [F, E, E, F, E, T, E, E, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_661 (And.intro z_1932 trivial))

theorem z_3479 : le (tf [F, E, E, E, F, T, E, E, E, F, E, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, E, E, E, F, E, E, E, T, E, E, T] [([F, E, E, E, F, E, T, E, E, F, E, E, E, T, E, E, T], [F, E, E, F, E, E, T, E, E, F, E, E, E, T, E, E, T]), ([F, E, E, E, F, T, E, E, E, F, E, E, E, E, T, E, T], [F, E, E, F, E, T, E, E, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_662 (And.intro z_1932 trivial))

theorem z_3480 : le (tf [F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, T, E] [([F, E, E, E, E, E, F, T, E, F, E, E, E, T, E, T, E], [F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, T, E]), ([F, E, E, E, E, T, F, E, E, F, E, E, E, E, T, T, E], [F, E, E, E, F, T, E, E, E, F, E, E, E, E, T, T, E]), ([F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, E, T], [F, E, E, E, F, T, E, E, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3477 (And.intro z_3478 (And.intro z_3479 trivial)))

theorem z_3481 : le (tf [F, E, E, E, E, F, E, T, E, F, E, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, F, E, T, E, F, E, E, T, E, E, E, T] [([F, E, E, E, E, F, E, E, T, F, E, E, T, E, E, E, T], [F, E, E, E, F, E, E, E, T, F, E, E, T, E, E, E, T]), ([F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, E, T], [F, E, E, E, F, E, E, T, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_642 (And.intro z_3476 trivial))

theorem z_3482 : le (tf [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T] [([F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, F, E, T, E, F, E, E, T, E, E, E, T]), ([F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, E, T], [F, E, E, E, F, T, E, E, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3481 (And.intro z_3479 trivial))

theorem z_3483 : le (tf [F, E, E, E, E, T, E, F, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, F, E, F, E, E, T, E, E, T, E] [([F, E, E, E, E, E, T, F, E, F, E, E, T, E, E, T, E], [F, E, E, E, E, F, T, E, E, F, E, E, T, E, E, T, E]), ([F, E, E, E, E, T, E, F, E, F, E, E, E, T, E, T, E], [F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, T, E]), ([F, E, E, E, E, T, E, F, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_673 (And.intro z_3480 (And.intro z_3482 trivial)))

theorem z_3484 : le (tf [F, E, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T] [([F, E, E, E, E, E, T, F, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, F, T, E, E, F, E, T, E, E, E, E, T]), ([F, E, E, E, E, T, E, F, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_682 (And.intro z_3482 trivial))

theorem z_3485 : le (tf [E, F, E, E, E, T, E, F, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, F, E, F, E, T, E, E, E, T, E] [([E, F, E, E, E, E, T, F, E, F, E, T, E, E, E, T, E], [F, E, E, E, E, E, T, F, E, F, E, T, E, E, E, T, E]), ([E, F, E, E, E, T, E, F, E, F, E, E, T, E, E, T, E], [F, E, E, E, E, T, E, F, E, F, E, E, T, E, E, T, E]), ([E, F, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_683 (And.intro z_3483 (And.intro z_3484 trivial)))

theorem z_3486 : le (tf [E, F, E, E, E, T, E, F, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, E, F, E, F, T, E, E, E, E, E, T] [([E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, F, T, E, E, F, T, E, E, E, E, E, T]), ([E, F, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, T, E, F, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2944 (And.intro z_3484 trivial))

theorem z_3487 : le (tf [E, E, F, E, E, T, E, F, E, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, F, E, F, T, E, E, E, E, T, E] [([E, E, F, E, E, E, T, F, E, F, T, E, E, E, E, T, E], [E, F, E, E, E, E, T, F, E, F, T, E, E, E, E, T, E]), ([E, E, F, E, E, T, E, F, E, F, E, T, E, E, E, T, E], [E, F, E, E, E, T, E, F, E, F, E, T, E, E, E, T, E]), ([E, E, F, E, E, T, E, F, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, T, E, F, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3466 (And.intro z_3485 (And.intro z_3486 trivial)))

theorem z_3488 : le (tf [E, E, F, E, E, T, E, F, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, E, F, T, F, E, E, E, E, E, E, T] [([E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, E, T], [E, F, E, E, E, E, T, F, T, F, E, E, E, E, E, E, T]), ([E, E, F, E, E, T, E, F, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, T, E, F, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3468 (And.intro z_3486 trivial))

theorem z_3489 : le (tf [E, E, E, F, E, T, E, F, T, F, E, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, E, F, T, F, E, E, E, E, E, T, E] [([E, E, E, F, E, E, T, F, T, F, E, E, E, E, E, T, E], [E, E, F, E, E, E, T, F, T, F, E, E, E, E, E, T, E]), ([E, E, E, F, E, T, E, F, E, F, T, E, E, E, E, T, E], [E, E, F, E, E, T, E, F, E, F, T, E, E, E, E, T, E]), ([E, E, E, F, E, T, E, F, T, F, E, E, E, E, E, E, T], [E, E, F, E, E, T, E, F, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3467 (And.intro z_3487 (And.intro z_3488 trivial)))

theorem z_3490 : le (tf [E, F, E, E, E, E, F, E, T, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, E, T, F, T, E, E, E, E, T, E] [([E, F, E, E, E, E, F, E, T, F, E, T, E, E, E, T, E], [F, E, E, E, E, E, F, E, T, F, E, T, E, E, E, T, E]), ([E, F, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_678 (And.intro z_3464 trivial))

theorem z_3491 : le (tf [F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E] [([F, E, E, E, E, E, F, E, T, F, E, E, T, E, E, T, E], [F, E, E, E, E, F, E, E, T, F, E, E, T, E, E, T, E]), ([F, E, E, E, E, E, F, T, E, F, E, E, E, T, E, T, E], [F, E, E, E, E, F, E, T, E, F, E, E, E, T, E, T, E]), ([F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, F, E, T, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_643 (And.intro z_3477 (And.intro z_3481 trivial)))

theorem z_3492 : le (tf [F, E, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T] [([F, E, E, E, E, E, F, E, T, F, E, T, E, E, E, E, T], [F, E, E, E, E, F, E, E, T, F, E, T, E, E, E, E, T]), ([F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, F, E, T, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_677 (And.intro z_3481 trivial))

theorem z_3493 : le (tf [E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, T, E] [([E, F, E, E, E, E, F, E, T, F, E, T, E, E, E, T, E], [F, E, E, E, E, E, F, E, T, F, E, T, E, E, E, T, E]), ([E, F, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E], [F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E]), ([E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_678 (And.intro z_3491 (And.intro z_3492 trivial)))

theorem z_3494 : le (tf [E, F, E, E, E, E, F, T, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, E, F, T, E, F, T, E, E, E, E, E, T] [([E, F, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T], [F, E, E, E, E, E, F, E, T, F, T, E, E, E, E, E, T]), ([E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3464 (And.intro z_3492 trivial))

theorem z_3495 : le (tf [E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, T, E] [([E, E, F, E, E, E, F, E, T, F, T, E, E, E, E, T, E], [E, F, E, E, E, E, F, E, T, F, T, E, E, E, E, T, E]), ([E, E, F, E, E, E, F, T, E, F, E, T, E, E, E, T, E], [E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, T, E]), ([E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, E, F, T, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3490 (And.intro z_3493 (And.intro z_3494 trivial)))

theorem z_3496 : le (tf [E, F, E, E, E, T, F, E, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, F, E, E, F, E, E, T, E, E, T, E] [([E, F, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E], [F, E, E, E, E, E, F, T, E, F, E, E, T, E, E, T, E]), ([E, F, E, E, E, T, F, E, E, F, E, E, E, T, E, T, E], [F, E, E, E, E, T, F, E, E, F, E, E, E, T, E, T, E]), ([E, F, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3491 (And.intro z_3480 (And.intro z_3482 trivial)))

theorem z_3497 : le (tf [E, F, E, E, E, T, F, E, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, E, T, F, E, E, F, E, T, E, E, E, E, T] [([E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T], [F, E, E, E, E, E, F, T, E, F, E, T, E, E, E, E, T]), ([E, F, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, E, T, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3492 (And.intro z_3482 trivial))

theorem z_3498 : le (tf [E, E, F, E, E, T, F, E, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, F, E, E, F, E, T, E, E, E, T, E] [([E, E, F, E, E, E, F, T, E, F, E, T, E, E, E, T, E], [E, F, E, E, E, E, F, T, E, F, E, T, E, E, E, T, E]), ([E, E, F, E, E, T, F, E, E, F, E, E, T, E, E, T, E], [E, F, E, E, E, T, F, E, E, F, E, E, T, E, E, T, E]), ([E, E, F, E, E, T, F, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, E, T, F, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3493 (And.intro z_3496 (And.intro z_3497 trivial)))

theorem z_3499 : le (tf [E, E, F, E, E, T, F, E, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, T, F, E, E, F, T, E, E, E, E, E, T] [([E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, E, F, T, E, F, T, E, E, E, E, E, T]), ([E, E, F, E, E, T, F, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, E, T, F, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3494 (And.intro z_3497 trivial))

theorem z_3500 : le (tf [E, E, E, F, E, T, F, E, E, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, E, F, T, E, E, E, E, T, E] [([E, E, E, F, E, E, F, T, E, F, T, E, E, E, E, T, E], [E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, T, E]), ([E, E, E, F, E, T, F, E, E, F, E, T, E, E, E, T, E], [E, E, F, E, E, T, F, E, E, F, E, T, E, E, E, T, E]), ([E, E, E, F, E, T, F, E, E, F, T, E, E, E, E, E, T], [E, E, F, E, E, T, F, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3495 (And.intro z_3498 (And.intro z_3499 trivial)))

theorem z_3501 : le (tf [E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, T, E] [([E, F, E, E, E, F, T, E, E, F, E, E, T, E, E, T, E], [F, E, E, E, E, F, T, E, E, F, E, E, T, E, E, T, E]), ([E, F, E, E, T, F, E, E, E, F, E, E, E, T, E, T, E], [F, E, E, E, T, F, E, E, E, F, E, E, E, T, E, T, E]), ([E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, T, F, E, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_673 (And.intro z_1223 (And.intro z_1225 trivial)))

theorem z_3502 : le (tf [E, E, F, E, T, F, E, E, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, E, E, F, E, T, E, E, E, T, E] [([E, E, F, E, E, F, T, E, E, F, E, T, E, E, E, T, E], [E, F, E, E, E, F, T, E, E, F, E, T, E, E, E, T, E]), ([E, E, F, E, T, F, E, E, E, F, E, E, T, E, E, T, E], [E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, T, E]), ([E, E, F, E, T, F, E, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, T, F, E, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1208 (And.intro z_3501 (And.intro z_2947 trivial)))

theorem z_3503 : le (tf [F, E, E, T, E, F, E, E, E, F, E, E, E, E, T, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, E, F, E, E, E, E, T, T, E] [([F, E, E, E, T, F, E, E, E, F, E, E, E, E, T, T, E], [F, E, E, E, T, F, E, E, F, E, E, E, E, E, T, T, E]), ([F, E, E, T, E, F, E, E, E, F, E, E, E, E, T, E, T], [F, E, E, T, F, E, E, E, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1220 (And.intro z_1935 trivial))

theorem z_3504 : le (tf [F, E, E, T, E, F, E, E, E, F, E, E, E, T, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, E, E, F, E, E, E, T, E, E, T] [([F, E, E, E, T, F, E, E, E, F, E, E, E, T, E, E, T], [F, E, E, E, T, F, E, E, F, E, E, E, E, T, E, E, T]), ([F, E, E, T, E, F, E, E, E, F, E, E, E, E, T, E, T], [F, E, E, T, F, E, E, E, E, F, E, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1222 (And.intro z_1935 trivial))

theorem z_3505 : le (tf [F, E, E, T, E, E, F, E, E, F, E, E, E, T, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, E, F, E, E, E, T, E, T, E] [([F, E, E, E, T, E, F, E, E, F, E, E, E, T, E, T, E], [F, E, E, E, T, F, E, E, E, F, E, E, E, T, E, T, E]), ([F, E, E, T, E, E, F, E, E, F, E, E, E, E, T, T, E], [F, E, E, T, E, F, E, E, E, F, E, E, E, E, T, T, E]), ([F, E, E, T, E, E, F, E, E, F, E, E, E, T, E, E, T], [F, E, E, T, E, F, E, E, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1223 (And.intro z_3503 (And.intro z_3504 trivial)))

theorem z_3506 : le (tf [F, E, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T] [([F, E, E, E, T, E, F, E, E, F, E, E, T, E, E, E, T], [F, E, E, E, T, F, E, E, E, F, E, E, T, E, E, E, T]), ([F, E, E, T, E, E, F, E, E, F, E, E, E, T, E, E, T], [F, E, E, T, E, F, E, E, E, F, E, E, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1225 (And.intro z_3504 trivial))

theorem z_3507 : le (tf [E, F, E, T, E, E, F, E, E, F, E, E, T, E, E, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, E, E, F, E, E, T, E, E, T, E] [([E, F, E, E, T, E, F, E, E, F, E, E, T, E, E, T, E], [E, F, E, E, T, F, E, E, E, F, E, E, T, E, E, T, E]), ([E, F, E, T, E, E, F, E, E, F, E, E, E, T, E, T, E], [F, E, E, T, E, E, F, E, E, F, E, E, E, T, E, T, E]), ([E, F, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T], [F, E, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3501 (And.intro z_3505 (And.intro z_3506 trivial)))

theorem z_3508 : le (tf [E, F, E, T, E, E, F, E, E, F, E, T, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, E, F, E, E, F, E, T, E, E, E, E, T] [([E, F, E, E, T, E, F, E, E, F, E, T, E, E, E, E, T], [E, F, E, E, T, F, E, E, E, F, E, T, E, E, E, E, T]), ([E, F, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T], [F, E, E, T, E, E, F, E, E, F, E, E, T, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2947 (And.intro z_3506 trivial))

theorem z_3509 : le (tf [E, E, F, T, E, E, F, E, E, F, E, T, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, E, F, E, E, F, E, T, E, E, E, T, E] [([E, E, F, E, T, E, F, E, E, F, E, T, E, E, E, T, E], [E, E, F, E, T, F, E, E, E, F, E, T, E, E, E, T, E]), ([E, E, F, T, E, E, F, E, E, F, E, E, T, E, E, T, E], [E, F, E, T, E, E, F, E, E, F, E, E, T, E, E, T, E]), ([E, E, F, T, E, E, F, E, E, F, E, T, E, E, E, E, T], [E, F, E, T, E, E, F, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3502 (And.intro z_3507 (And.intro z_3508 trivial)))

theorem z_3510 : le (tf [E, E, F, T, E, E, F, E, E, F, T, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, T, E, E, F, E, E, F, T, E, E, E, E, E, T] [([E, E, F, E, T, E, F, E, E, F, T, E, E, E, E, E, T], [E, E, F, E, T, F, E, E, E, F, T, E, E, E, E, E, T]), ([E, E, F, T, E, E, F, E, E, F, E, T, E, E, E, E, T], [E, F, E, T, E, E, F, E, E, F, E, T, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2948 (And.intro z_3508 trivial))

theorem z_3511 : le (tf [E, E, E, T, F, E, F, E, E, F, T, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, F, E, E, F, T, E, E, E, E, T, E] [([E, E, E, E, F, T, F, E, E, F, T, E, E, E, E, T, E], [E, E, E, F, E, T, F, E, E, F, T, E, E, E, E, T, E]), ([E, E, E, T, F, E, F, E, E, F, E, T, E, E, E, T, E], [E, E, F, T, E, E, F, E, E, F, E, T, E, E, E, T, E]), ([E, E, E, T, F, E, F, E, E, F, T, E, E, E, E, E, T], [E, E, F, T, E, E, F, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3500 (And.intro z_3509 (And.intro z_3510 trivial)))

theorem z_3512 : le (tf [E, E, F, E, E, E, F, T, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, E, E, F, T, T, F, E, E, E, E, E, E, T] [([E, E, F, E, E, E, F, T, E, F, T, E, E, E, E, E, T], [E, F, E, E, E, E, F, T, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3494 trivial)

theorem z_3513 : le (tf [E, E, E, F, E, T, F, E, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, E, T, F, E, E, E, E, E, E, T] [([E, E, E, F, E, E, F, T, T, F, E, E, E, E, E, E, T], [E, E, F, E, E, E, F, T, T, F, E, E, E, E, E, E, T]), ([E, E, E, F, E, T, F, E, E, F, T, E, E, E, E, E, T], [E, E, F, E, E, T, F, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3512 (And.intro z_3499 trivial))

theorem z_3514 : le (tf [E, E, E, T, F, E, F, E, T, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, F, E, T, F, E, E, E, E, E, E, T] [([E, E, E, E, F, T, F, E, T, F, E, E, E, E, E, E, T], [E, E, E, F, E, T, F, E, T, F, E, E, E, E, E, E, T]), ([E, E, E, T, F, E, F, E, E, F, T, E, E, E, E, E, T], [E, E, F, T, E, E, F, E, E, F, T, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3513 (And.intro z_3510 trivial))

theorem z_3515 : le (tf [E, E, E, T, F, E, E, F, T, F, E, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, E, F, T, F, E, E, E, E, E, T, E] [([E, E, E, E, F, T, E, F, T, F, E, E, E, E, E, T, E], [E, E, E, F, E, T, E, F, T, F, E, E, E, E, E, T, E]), ([E, E, E, T, F, E, E, F, E, F, T, E, E, E, E, T, E], [E, E, E, T, F, E, F, E, E, F, T, E, E, E, E, T, E]), ([E, E, E, T, F, E, E, F, T, F, E, E, E, E, E, E, T], [E, E, E, T, F, E, F, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3489 (And.intro z_3511 (And.intro z_3514 trivial)))

theorem z_3516 : le (tf [E, E, E, F, E, T, T, F, E, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, T, F, E, F, E, E, E, E, E, E, T] [([E, E, E, F, E, T, E, F, T, F, E, E, E, E, E, E, T], [E, E, F, E, E, T, E, F, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3488 trivial)

theorem z_3517 : le (tf [E, E, E, T, F, E, T, F, E, F, E, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, T, F, E, F, E, E, E, E, E, E, T] [([E, E, E, E, F, T, T, F, E, F, E, E, E, E, E, E, T], [E, E, E, F, E, T, T, F, E, F, E, E, E, E, E, E, T]), ([E, E, E, T, F, E, E, F, T, F, E, E, E, E, E, E, T], [E, E, E, T, F, E, F, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3516 (And.intro z_3514 trivial))

theorem z_3518 : le (tf [E, E, E, T, F, E, T, F, E, E, F, E, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, T, F, E, E, F, E, E, E, E, T, E] [([E, E, E, E, F, T, T, F, E, E, F, E, E, E, E, T, E], [E, E, E, F, E, T, T, F, E, E, F, E, E, E, E, T, E]), ([E, E, E, T, F, E, E, F, T, E, F, E, E, E, E, T, E], [E, E, E, T, F, E, E, F, T, F, E, E, E, E, E, T, E]), ([E, E, E, T, F, E, T, F, E, E, F, E, E, E, E, E, T], [E, E, E, T, F, E, T, F, E, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3472 (And.intro z_3515 (And.intro z_3517 trivial)))

theorem z_3519 : le (tf [E, E, E, F, E, T, F, T, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, F, E, T, F, T, E, E, F, E, E, E, E, E, T] [([E, E, E, F, E, T, F, E, T, E, F, E, E, E, E, E, T], [E, E, E, F, E, T, F, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3513 trivial)

theorem z_3520 : le (tf [E, E, E, T, F, E, F, T, E, E, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, T, F, E, F, T, E, E, F, E, E, E, E, E, T] [([E, E, E, E, F, T, F, T, E, E, F, E, E, E, E, E, T], [E, E, E, F, E, T, F, T, E, E, F, E, E, E, E, E, T]), ([E, E, E, T, F, E, F, E, T, E, F, E, E, E, E, E, T], [E, E, E, T, F, E, F, E, T, F, E, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3519 (And.intro z_3514 trivial))

theorem z_3521 : le (tf [E, E, E, T, F, T, F, E, E, E, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, F, E, E, E, E, F, E, E, E, E, T] [([E, E, E, T, F, E, F, T, E, E, E, F, E, E, E, E, T], [E, E, E, T, F, E, F, T, E, E, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3520 trivial)

theorem z_3522 : le (tf [E, E, E, T, F, T, E, F, E, E, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, F, E, E, E, F, E, E, E, T, E] [([E, E, E, T, F, E, T, F, E, E, E, F, E, E, E, T, E], [E, E, E, T, F, E, T, F, E, E, F, E, E, E, E, T, E]), ([E, E, E, T, F, T, E, F, E, E, E, F, E, E, E, E, T], [E, E, E, T, F, T, F, E, E, E, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3518 (And.intro z_3521 trivial))

theorem z_3523 : le (tf [E, E, E, T, E, T, F, F, E, E, E, F, E, E, T, E, E]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, F, E, E, E, F, E, E, T, E, E] [([E, E, E, E, T, T, F, F, E, E, E, F, E, E, T, E, E], [E, E, E, E, T, T, F, F, E, E, F, E, E, E, T, E, E]), ([E, E, E, T, E, T, F, F, E, E, E, F, E, E, E, T, E], [E, E, E, T, F, T, E, F, E, E, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3462 (And.intro z_3522 trivial))

theorem z_3524 : le (tf [E, E, E, T, E, T, F, F, E, E, E, E, F, T, E, E, E]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, F, E, E, E, E, F, T, E, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, F, T, E, E, E], [E, E, E, E, T, T, F, F, E, E, E, F, E, T, E, E, E]), ([E, E, E, T, E, T, F, F, E, E, E, E, F, E, T, E, E], [E, E, E, T, E, T, F, F, E, E, E, F, E, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3463 (And.intro z_3523 trivial))

theorem z_3525 : le (tf [E, E, E, T, E, T, F, F, E, E, E, E, T, E, F, E, E]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, F, E, E, E, E, T, E, F, E, E] [([E, E, E, E, T, T, F, F, E, E, E, E, T, E, F, E, E], [E, E, E, E, T, T, F, F, E, E, E, E, T, F, E, E, E]), ([E, E, E, T, E, T, F, F, E, E, E, E, E, T, F, E, E], [E, E, E, T, E, T, F, F, E, E, E, E, F, T, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3290 (And.intro z_3524 trivial))

theorem z_3526 : le (tf [E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, F, E] [([E, E, E, E, T, T, F, F, E, E, E, T, E, E, E, F, E], [E, E, E, E, T, T, F, F, E, E, E, T, E, E, F, E, E]), ([E, E, E, T, E, T, F, F, E, E, E, E, T, E, E, F, E], [E, E, E, T, E, T, F, F, E, E, E, E, T, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3291 (And.intro z_3525 trivial))

theorem z_3527 : le (tf [E, E, E, T, E, T, F, F, E, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, F, E, E, T, E, E, E, E, E, F] [([E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, E, F], [E, E, E, E, T, T, F, F, E, E, T, E, E, E, E, F, E]), ([E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, E, F], [E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3292 (And.intro z_3526 trivial))

theorem z_3528 : le (tf [E, E, E, T, E, T, F, E, F, T, E, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, E, F, T, E, E, E, E, E, E, F] [([E, E, E, E, T, T, F, E, F, T, E, E, E, E, E, E, F], [E, E, E, E, T, T, F, F, E, T, E, E, E, E, E, E, F]), ([E, E, E, T, E, E, F, T, F, T, E, E, E, E, E, E, F], [E, E, E, T, E, F, E, T, F, T, E, E, E, E, E, E, F]), ([E, E, E, T, E, T, F, E, F, E, T, E, E, E, E, E, F], [E, E, E, T, E, T, F, F, E, E, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3293 (And.intro z_3459 (And.intro z_3527 trivial)))

theorem z_3529 : le (tf [E, E, E, T, E, T, F, E, T, E, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, E, T, E, F, E, E, E, E, E, F] [([E, E, E, E, T, T, F, E, T, E, F, E, E, E, E, E, F], [E, E, E, E, T, T, F, E, T, F, E, E, E, E, E, E, F]), ([E, E, E, T, E, E, F, T, T, E, F, E, E, E, E, E, F], [E, E, E, T, E, F, E, T, T, E, F, E, E, E, E, E, F]), ([E, E, E, T, E, T, F, E, E, T, F, E, E, E, E, E, F], [E, E, E, T, E, T, F, E, F, T, E, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3284 (And.intro z_3286 (And.intro z_3528 trivial)))

theorem z_3530 : le (tf [E, E, E, T, E, T, F, T, E, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, E, T, F, T, E, E, E, F, E, E, E, E, F] [([E, E, E, E, T, T, F, T, E, E, E, F, E, E, E, E, F], [E, E, E, E, T, T, F, T, E, E, F, E, E, E, E, E, F]), ([E, E, E, T, E, T, F, E, T, E, E, F, E, E, E, E, F], [E, E, E, T, E, T, F, E, T, E, F, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3285 (And.intro z_3529 trivial))

theorem z_3531 : le (tf [E, E, T, E, F, E, E, T, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, T, E, T, E, F, E, E, E, E, F] [([E, E, E, T, F, E, E, T, E, T, E, F, E, E, E, E, F], [E, E, E, T, F, E, E, T, E, T, F, E, E, E, E, E, F]), ([E, E, T, E, F, E, E, E, T, T, E, F, E, E, E, E, F], [E, E, T, F, E, E, E, E, T, T, E, F, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, E, E, T, F, E, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1485 (And.intro z_1965 (And.intro z_1978 trivial)))

theorem z_3532 : le (tf [E, E, T, E, E, F, E, T, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, F, E, T, T, E, E, F, E, E, E, E, F] [([E, E, E, T, E, F, E, T, T, E, E, F, E, E, E, E, F], [E, E, E, T, F, E, E, T, T, E, E, F, E, E, E, E, F]), ([E, E, T, E, E, F, E, T, E, T, E, F, E, E, E, E, F], [E, E, T, E, F, E, E, T, E, T, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1486 (And.intro z_3531 trivial))

theorem z_3533 : le (tf [E, E, T, E, F, E, E, E, T, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, E, T, T, F, E, E, E, E, E, F] [([E, E, E, T, F, E, E, E, T, T, F, E, E, E, E, E, F], [E, E, E, T, F, E, E, E, T, T, F, E, E, E, E, F, E]), ([E, E, T, E, F, E, E, E, T, E, F, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1484 (And.intro z_2370 trivial))

theorem z_3534 : le (tf [E, E, T, E, F, E, E, T, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, T, E, E, F, T, E, E, E, E, F] [([E, E, E, T, F, E, E, T, E, E, F, T, E, E, E, E, F], [E, E, E, T, F, E, E, T, E, F, E, T, E, E, E, E, F]), ([E, E, T, E, F, E, E, E, T, E, F, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, T, E, F, T, E, E, E, E, F]), ([E, E, T, E, F, E, E, T, E, E, F, E, T, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1361 (And.intro z_2370 (And.intro z_1977 trivial)))

theorem z_3535 : le (tf [E, E, T, E, E, F, E, T, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, F, E, T, E, T, F, E, E, E, E, E, F] [([E, E, E, T, E, F, E, T, E, T, F, E, E, E, E, E, F], [E, E, E, T, F, E, E, T, E, T, F, E, E, E, E, E, F]), ([E, E, T, E, E, F, E, E, T, T, F, E, E, E, E, E, F], [E, E, T, E, F, E, E, E, T, T, F, E, E, E, E, E, F]), ([E, E, T, E, E, F, E, T, E, E, F, T, E, E, E, E, F], [E, E, T, E, F, E, E, T, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1485 (And.intro z_3533 (And.intro z_3534 trivial)))

theorem z_3536 : le (tf [E, E, F, T, E, E, F, T, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, F, T, E, E, F, T, E, E, E, E, E, E, T, E, F] [([E, E, F, E, T, E, F, T, E, E, E, E, E, E, T, E, F], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, T, E, F]), ([E, E, F, T, E, E, F, E, T, E, E, E, E, E, T, E, F], [E, E, F, T, E, F, E, E, T, E, E, E, E, E, T, E, F]), ([E, E, F, T, E, E, F, T, E, E, E, E, E, E, E, T, F], [E, F, E, T, E, E, F, T, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2256 (And.intro z_1293 (And.intro z_2819 trivial)))

theorem z_3537 : le (tf [E, E, E, T, F, T, F, E, E, E, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, F, E, E, E, E, E, E, E, T, E, F] [([E, E, E, T, F, E, F, T, E, E, E, E, E, E, T, E, F], [E, E, F, T, E, E, F, T, E, E, E, E, E, E, T, E, F]), ([E, E, E, T, F, T, F, E, E, E, E, E, E, E, E, T, F], [E, E, F, T, E, T, F, E, E, E, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3536 (And.intro z_2965 trivial))

theorem z_3538 : le (tf [E, E, E, T, F, T, E, F, E, E, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, F, E, E, E, E, E, T, E, E, F] [([E, E, E, T, F, E, T, F, E, E, E, E, E, T, E, E, F], [E, E, E, T, F, E, T, F, E, E, E, E, E, T, E, F, E]), ([E, E, E, T, F, T, E, F, E, E, E, E, E, E, T, E, F], [E, E, E, T, F, T, F, E, E, E, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1771 (And.intro z_3537 trivial))

theorem z_3539 : le (tf [E, E, E, T, F, T, E, E, F, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, E, F, E, E, E, T, E, E, E, F] [([E, E, E, T, F, E, T, E, F, E, E, E, T, E, E, E, F], [E, E, E, T, F, E, T, F, E, E, E, E, T, E, E, E, F]), ([E, E, E, T, F, T, E, E, F, E, E, E, E, T, E, E, F], [E, E, E, T, F, T, E, F, E, E, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1772 (And.intro z_3538 trivial))

theorem z_3540 : le (tf [E, E, E, T, F, T, E, E, E, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, E, T, F, T, E, E, E, F, E, T, E, E, E, E, F] [([E, E, E, T, F, E, T, E, E, F, E, T, E, E, E, E, F], [E, E, E, T, F, E, T, E, F, E, E, T, E, E, E, E, F]), ([E, E, E, T, F, T, E, E, E, F, E, E, T, E, E, E, F], [E, E, E, T, F, T, E, E, F, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1773 (And.intro z_3539 trivial))

theorem z_3541 : le (tf [E, E, T, E, F, T, E, E, E, E, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, T, E, E, E, E, F, T, E, E, E, E, F] [([E, E, E, T, F, T, E, E, E, E, F, T, E, E, E, E, F], [E, E, E, T, F, T, E, E, E, F, E, T, E, E, E, E, F]), ([E, E, T, E, F, E, T, E, E, E, F, T, E, E, E, E, F], [E, E, T, E, F, E, T, E, E, F, E, T, E, E, E, E, F]), ([E, E, T, E, F, T, E, E, E, E, F, E, T, E, E, E, F], [E, E, T, F, E, T, E, E, E, E, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3540 (And.intro z_2882 (And.intro z_2303 trivial)))

theorem z_3542 : le (tf [E, E, T, E, E, T, F, E, E, T, F, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, E, E, T, F, E, E, E, E, E, F] [([E, E, E, T, E, T, F, E, E, T, F, E, E, E, E, E, F], [E, E, E, T, E, T, F, E, F, T, E, E, E, E, E, E, F]), ([E, E, T, E, E, E, F, T, E, T, F, E, E, E, E, E, F], [E, E, T, E, E, F, E, T, E, T, F, E, E, E, E, E, F]), ([E, E, T, E, E, T, F, E, E, E, F, T, E, E, E, E, F], [E, E, T, E, F, T, E, E, E, E, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3528 (And.intro z_3535 (And.intro z_3541 trivial)))

theorem z_3543 : le (tf [E, E, T, E, E, T, F, E, T, E, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, E, T, E, E, F, E, E, E, E, F] [([E, E, E, T, E, T, F, E, T, E, E, F, E, E, E, E, F], [E, E, E, T, E, T, F, E, T, E, F, E, E, E, E, E, F]), ([E, E, T, E, E, E, F, T, T, E, E, F, E, E, E, E, F], [E, E, T, E, E, F, E, T, T, E, E, F, E, E, E, E, F]), ([E, E, T, E, E, T, F, E, E, T, E, F, E, E, E, E, F], [E, E, T, E, E, T, F, E, E, T, F, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3529 (And.intro z_3532 (And.intro z_3542 trivial)))

theorem z_3544 : le (tf [E, E, T, E, E, T, F, T, E, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, T, E, E, E, E, F, E, E, E, F] [([E, E, E, T, E, T, F, T, E, E, E, E, F, E, E, E, F], [E, E, E, T, E, T, F, T, E, E, E, F, E, E, E, E, F]), ([E, E, T, E, E, T, F, E, T, E, E, E, F, E, E, E, F], [E, E, T, E, E, T, F, E, T, E, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3530 (And.intro z_3543 trivial))

theorem z_3545 : le (tf [E, T, E, E, F, E, E, T, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, T, E, T, E, E, F, E, E, E, F] [([E, E, T, E, F, E, E, T, E, T, E, E, F, E, E, E, F], [E, E, T, F, E, E, E, T, E, T, E, E, F, E, E, E, F]), ([E, T, E, E, F, E, E, E, T, T, E, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F]), ([E, T, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1979 (And.intro z_2669 (And.intro z_2749 trivial)))

theorem z_3546 : le (tf [E, T, E, E, E, F, E, T, T, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, E, T, T, E, E, E, F, E, E, E, F] [([E, E, T, E, E, F, E, T, T, E, E, E, F, E, E, E, F], [E, E, T, E, E, F, E, T, T, E, E, F, E, E, E, E, F]), ([E, T, E, E, E, F, E, T, E, T, E, E, F, E, E, E, F], [E, T, E, E, F, E, E, T, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3532 (And.intro z_3545 trivial))

theorem z_3547 : le (tf [E, T, E, E, F, E, E, E, T, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, E, T, T, E, F, E, E, E, E, F] [([E, E, T, E, F, E, E, E, T, T, E, F, E, E, E, E, F], [E, E, T, F, E, E, E, E, T, T, E, F, E, E, E, E, F]), ([E, T, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1965 (And.intro z_2668 trivial))

theorem z_3548 : le (tf [E, T, F, E, E, E, E, T, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, E, E, T, E, E, E, F, E, T, E, E, F] [([E, E, F, T, E, E, E, T, E, E, E, F, E, T, E, E, F], [E, F, E, T, E, E, E, T, E, E, E, F, E, T, E, E, F]), ([E, T, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F]), ([E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1132 (And.intro z_2658 (And.intro z_2746 trivial)))

theorem z_3549 : le (tf [E, T, E, F, E, E, E, T, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, E, E, E, T, E, E, E, F, T, E, E, E, F] [([E, E, T, F, E, E, E, T, E, E, E, F, T, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, F, E, T, E, E, E, F]), ([E, T, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([E, T, E, F, E, E, E, T, E, E, E, F, E, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1977 (And.intro z_2659 (And.intro z_3548 trivial)))

theorem z_3550 : le (tf [E, T, E, E, F, E, E, T, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, F, E, E, T, E, E, T, F, E, E, E, E, F] [([E, E, T, E, F, E, E, T, E, E, T, F, E, E, E, E, F], [E, E, T, F, E, E, E, T, E, E, T, F, E, E, E, E, F]), ([E, T, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F]), ([E, T, E, E, F, E, E, T, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1978 (And.intro z_2668 (And.intro z_3549 trivial)))

theorem z_3551 : le (tf [E, T, E, E, E, F, E, T, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, E, T, E, T, E, F, E, E, E, E, F] [([E, E, T, E, E, F, E, T, E, T, E, F, E, E, E, E, F], [E, E, T, E, F, E, E, T, E, T, E, F, E, E, E, E, F]), ([E, T, E, E, E, F, E, E, T, T, E, F, E, E, E, E, F], [E, T, E, E, F, E, E, E, T, T, E, F, E, E, E, E, F]), ([E, T, E, E, E, F, E, T, E, E, T, F, E, E, E, E, F], [E, T, E, E, F, E, E, T, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3531 (And.intro z_3547 (And.intro z_3550 trivial)))

theorem z_3552 : le (tf [E, E, T, E, F, E, E, E, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, F, E, E, E, F, T, T, E, E, E, E, E, F] [([E, E, E, T, F, E, E, E, F, T, T, E, E, E, E, E, F], [E, E, E, T, F, E, E, F, E, T, T, E, E, E, E, E, F]), ([E, E, T, E, F, E, E, E, F, T, E, T, E, E, E, E, F], [E, E, T, F, E, E, E, E, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1517 (And.intro z_2369 trivial))

theorem z_3553 : le (tf [E, E, T, E, E, F, E, T, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, F, E, T, F, E, T, E, E, E, E, E, F] [([E, E, E, T, E, F, E, T, F, E, T, E, E, E, E, E, F], [E, E, E, T, F, E, E, T, F, E, T, E, E, E, E, E, F]), ([E, E, T, E, E, F, E, E, F, T, T, E, E, E, E, E, F], [E, E, T, E, F, E, E, E, F, T, T, E, E, E, E, E, F]), ([E, E, T, E, E, F, E, T, F, E, E, T, E, E, E, E, F], [E, E, T, E, F, E, E, T, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1732 (And.intro z_3552 (And.intro z_2881 trivial)))

theorem z_3554 : le (tf [E, F, E, T, E, T, E, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, E, F, E, E, E, E, E, E, F, E, T] [([E, F, E, E, T, T, E, F, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, T, F, E, E, E, E, E, E, E, F, E, T]), ([E, F, E, T, E, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, E, T, E, E, T, F, E, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2891 (And.intro z_1768 trivial))

theorem z_3555 : le (tf [E, E, F, T, E, T, E, F, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, T, E, T, E, F, E, E, E, E, E, E, F, T, E] [([E, E, F, E, T, T, E, F, E, E, E, E, E, E, F, T, E], [E, E, F, E, T, T, F, E, E, E, E, E, E, E, F, T, E]), ([E, E, F, T, E, E, T, F, E, E, E, E, E, E, F, T, E], [E, E, F, T, E, E, T, F, E, E, E, E, E, F, E, T, E]), ([E, E, F, T, E, T, E, F, E, E, E, E, E, E, F, E, T], [E, F, E, T, E, T, E, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2892 (And.intro z_1769 (And.intro z_3554 trivial)))

theorem z_3556 : le (tf [E, F, E, E, T, E, T, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, E, E, T, E, T, F, E, E, E, E, E, E, F, E, T] [([E, F, E, E, E, T, T, F, E, E, E, E, E, E, F, E, T], [F, E, E, E, E, T, T, F, E, E, E, E, E, E, F, E, T]), ([E, F, E, E, T, E, E, F, T, E, E, E, E, E, F, E, T], [E, F, E, E, T, E, E, F, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2959 (And.intro z_2149 trivial))

theorem z_3557 : le (tf [E, E, F, E, T, E, T, F, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, F, E, T, E, T, F, E, E, E, E, E, E, F, T, E] [([E, E, F, E, E, T, T, F, E, E, E, E, E, E, F, T, E], [E, E, F, E, E, T, T, F, E, E, E, E, E, F, E, T, E]), ([E, E, F, E, T, E, E, F, T, E, E, E, E, E, F, T, E], [E, E, F, E, T, E, E, F, T, E, E, E, E, F, E, T, E]), ([E, E, F, E, T, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, E, T, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1745 (And.intro z_2150 (And.intro z_3556 trivial)))

theorem z_3558 : le (tf [E, F, T, E, E, E, T, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, E, E, E, T, F, E, E, E, E, E, E, F, E, T] [([E, F, E, T, E, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, E, T, E, E, T, F, E, E, E, E, E, F, E, E, T]), ([E, F, T, E, E, E, E, F, T, E, E, E, E, E, F, E, T], [E, F, T, E, E, E, E, F, T, E, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1768 (And.intro z_2151 trivial))

theorem z_3559 : le (tf [E, E, T, F, E, E, T, F, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, E, T, F, E, E, E, E, E, E, F, T, E] [([E, E, E, F, T, E, T, F, E, E, E, E, E, E, F, T, E], [E, E, F, E, T, E, T, F, E, E, E, E, E, E, F, T, E]), ([E, E, T, F, E, E, E, F, T, E, E, E, E, E, F, T, E], [E, E, T, F, E, E, E, F, T, E, E, E, E, F, E, T, E]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, T, E, E, E, T, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3557 (And.intro z_2152 (And.intro z_3558 trivial)))

theorem z_3560 : le (tf [E, E, F, E, T, T, E, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, E, F, E, E, E, E, E, E, F, E, T] [([E, E, F, E, T, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, E, E, T, E, T, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3556 trivial)

theorem z_3561 : le (tf [E, E, T, F, E, T, E, F, E, E, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, F, E, E, E, E, E, E, F, E, T] [([E, E, E, F, T, T, E, F, E, E, E, E, E, E, F, E, T], [E, E, F, E, T, T, E, F, E, E, E, E, E, E, F, E, T]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, E, F, E, T], [E, F, T, E, E, E, T, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3560 (And.intro z_3558 trivial))

theorem z_3562 : le (tf [E, E, T, E, F, T, E, F, E, E, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, E, F, T, E, F, E, E, E, E, E, E, F, T, E] [([E, E, E, T, F, T, E, F, E, E, E, E, E, E, F, T, E], [E, E, F, T, E, T, E, F, E, E, E, E, E, E, F, T, E]), ([E, E, T, E, F, E, T, F, E, E, E, E, E, E, F, T, E], [E, E, T, F, E, E, T, F, E, E, E, E, E, E, F, T, E]), ([E, E, T, E, F, T, E, F, E, E, E, E, E, E, F, E, T], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3555 (And.intro z_3559 (And.intro z_3561 trivial)))

theorem z_3563 : le (tf [E, E, T, E, E, T, F, F, E, E, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, F, E, E, E, E, E, T, F, E, E] [([E, E, E, T, E, T, F, F, E, E, E, E, E, T, F, E, E], [E, E, E, T, E, T, F, F, E, E, E, E, F, T, E, E, E]), ([E, E, T, E, E, T, F, F, E, E, E, E, E, E, F, T, E], [E, E, T, E, F, T, E, F, E, E, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3524 (And.intro z_3562 trivial))

theorem z_3564 : le (tf [E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, F, E] [([E, E, E, T, E, T, F, F, E, E, E, E, T, E, E, F, E], [E, E, E, T, E, T, F, F, E, E, E, E, T, E, F, E, E]), ([E, E, T, E, E, T, F, F, E, E, E, E, E, T, E, F, E], [E, E, T, E, E, T, F, F, E, E, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3525 (And.intro z_3563 trivial))

theorem z_3565 : le (tf [E, E, T, E, E, T, F, F, E, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, F, E, E, E, T, E, E, E, E, F] [([E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, E, F], [E, E, E, T, E, T, F, F, E, E, E, T, E, E, E, F, E]), ([E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, E, F], [E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3526 (And.intro z_3564 trivial))

theorem z_3566 : le (tf [E, E, T, E, E, T, F, E, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, E, E, T, F, E, F, E, T, E, E, E, E, E, F] [([E, E, E, T, E, T, F, E, F, E, T, E, E, E, E, E, F], [E, E, E, T, E, T, F, F, E, E, T, E, E, E, E, E, F]), ([E, E, T, E, E, E, F, T, F, E, T, E, E, E, E, E, F], [E, E, T, E, E, F, E, T, F, E, T, E, E, E, E, E, F]), ([E, E, T, E, E, T, F, E, F, E, E, T, E, E, E, E, F], [E, E, T, E, E, T, F, F, E, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3527 (And.intro z_3553 (And.intro z_3565 trivial)))

theorem z_3567 : le (tf [E, T, E, E, E, F, E, E, F, T, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, F, E, E, F, T, T, E, E, E, E, E, F] [([E, E, T, E, E, F, E, E, F, T, T, E, E, E, E, E, F], [E, E, T, E, F, E, E, E, F, T, T, E, E, E, E, E, F]), ([E, T, E, E, E, F, E, E, F, T, E, T, E, E, E, E, F], [E, T, E, E, F, E, E, E, F, T, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3552 (And.intro z_2911 trivial))

theorem z_3568 : le (tf [E, T, E, E, E, E, F, T, F, E, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, E, F, T, F, E, T, E, E, E, E, E, F] [([E, E, T, E, E, E, F, T, F, E, T, E, E, E, E, E, F], [E, E, T, E, E, F, E, T, F, E, T, E, E, E, E, E, F]), ([E, T, E, E, E, E, F, E, F, T, T, E, E, E, E, E, F], [E, T, E, E, E, F, E, E, F, T, T, E, E, E, E, E, F]), ([E, T, E, E, E, E, F, T, F, E, E, T, E, E, E, E, F], [E, T, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3553 (And.intro z_3567 (And.intro z_2913 trivial)))

theorem z_3569 : le (tf [E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, F, T] [([E, E, F, E, E, F, T, T, E, E, E, E, E, E, E, F, T], [E, F, E, E, E, F, T, T, E, E, E, E, E, E, E, F, T]), ([E, E, F, E, T, F, E, E, T, E, E, E, E, E, E, F, T], [E, F, E, E, T, F, E, E, T, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2249 (And.intro z_1286 trivial))

theorem z_3570 : le (tf [E, E, E, F, T, F, E, T, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, F, E, T, E, E, E, E, E, E, T, F, E] [([E, E, E, F, E, F, T, T, E, E, E, E, E, E, T, F, E], [E, E, F, E, E, F, T, T, E, E, E, E, E, E, T, F, E]), ([E, E, E, F, T, F, E, E, T, E, E, E, E, E, T, F, E], [E, E, F, E, T, F, E, E, T, E, E, E, E, E, T, F, E]), ([E, E, E, F, T, F, E, T, E, E, E, E, E, E, E, F, T], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2250 (And.intro z_1287 (And.intro z_3569 trivial)))

theorem z_3571 : le (tf [E, E, F, E, T, T, F, E, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, E, F, E, T, T, F, E, E, E, E, E, E, E, E, F, T] [([E, E, F, E, T, E, F, T, E, E, E, E, E, E, E, F, T], [E, E, F, E, T, F, E, T, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3569 trivial)

theorem z_3572 : le (tf [E, E, E, F, T, T, F, E, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, E, F, T, T, F, E, E, E, E, E, E, E, T, F, E] [([E, E, E, F, T, E, F, T, E, E, E, E, E, E, T, F, E], [E, E, E, F, T, F, E, T, E, E, E, E, E, E, T, F, E]), ([E, E, E, F, T, T, F, E, E, E, E, E, E, E, E, F, T], [E, E, F, E, T, T, F, E, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3570 (And.intro z_3571 trivial))

theorem z_3573 : le (tf [E, E, T, F, E, T, E, F, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, F, E, T, E, F, E, E, E, E, E, E, T, F, E] [([E, E, E, F, T, T, E, F, E, E, E, E, E, E, T, F, E], [E, E, E, F, T, T, F, E, E, E, E, E, E, E, T, F, E]), ([E, E, T, F, E, E, T, F, E, E, E, E, E, E, T, F, E], [E, E, T, F, E, E, T, F, E, E, E, E, E, F, T, E, E]), ([E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, F, T], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3572 (And.intro z_2954 (And.intro z_3561 trivial)))

theorem z_3574 : le (tf [E, T, E, F, E, T, E, F, E, E, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, E, F, E, T, E, F, E, E, E, E, E, E, E, F, T] [([E, E, T, F, E, T, E, F, E, E, E, E, E, E, E, F, T], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, F, E, T]), ([E, T, E, F, E, E, T, F, E, E, E, E, E, E, E, F, T], [E, T, F, E, E, E, T, F, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3561 (And.intro z_2963 trivial))

theorem z_3575 : le (tf [E, T, E, E, F, T, E, F, E, E, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, T, E, E, F, T, E, F, E, E, E, E, E, E, T, F, E] [([E, E, T, E, F, T, E, F, E, E, E, E, E, E, T, F, E], [E, E, T, F, E, T, E, F, E, E, E, E, E, E, T, F, E]), ([E, T, E, E, F, E, T, F, E, E, E, E, E, E, T, F, E], [E, T, E, F, E, E, T, F, E, E, E, E, E, E, T, F, E]), ([E, T, E, E, F, T, E, F, E, E, E, E, E, E, E, F, T], [E, T, E, F, E, T, E, F, E, E, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3573 (And.intro z_2964 (And.intro z_3574 trivial)))

theorem z_3576 : le (tf [E, T, E, E, E, T, F, F, E, E, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, F, E, E, E, E, E, T, E, F, E] [([E, E, T, E, E, T, F, F, E, E, E, E, E, T, E, F, E], [E, E, T, E, E, T, F, F, E, E, E, E, E, T, F, E, E]), ([E, T, E, E, E, T, F, F, E, E, E, E, E, E, T, F, E], [E, T, E, E, F, T, E, F, E, E, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3563 (And.intro z_3575 trivial))

theorem z_3577 : le (tf [E, T, E, E, E, T, F, F, E, E, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, F, E, E, E, E, T, E, E, E, F] [([E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, E, F], [E, E, T, E, E, T, F, F, E, E, E, E, T, E, E, F, E]), ([E, T, E, E, E, T, F, F, E, E, E, E, E, T, E, E, F], [E, T, E, E, E, T, F, F, E, E, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3564 (And.intro z_3576 trivial))

theorem z_3578 : le (tf [E, T, E, E, E, T, F, E, F, E, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, E, F, E, E, T, E, E, E, E, F] [([E, E, T, E, E, T, F, E, F, E, E, T, E, E, E, E, F], [E, E, T, E, E, T, F, F, E, E, E, T, E, E, E, E, F]), ([E, T, E, E, E, E, F, T, F, E, E, T, E, E, E, E, F], [E, T, E, E, E, F, E, T, F, E, E, T, E, E, E, E, F]), ([E, T, E, E, E, T, F, E, F, E, E, E, T, E, E, E, F], [E, T, E, E, E, T, F, F, E, E, E, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3565 (And.intro z_2913 (And.intro z_3577 trivial)))

theorem z_3579 : le (tf [E, T, E, E, E, T, F, E, E, F, T, E, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, E, E, F, T, E, E, E, E, E, F] [([E, E, T, E, E, T, F, E, E, F, T, E, E, E, E, E, F], [E, E, T, E, E, T, F, E, F, E, T, E, E, E, E, E, F]), ([E, T, E, E, E, E, F, T, E, F, T, E, E, E, E, E, F], [E, T, E, E, E, E, F, T, F, E, T, E, E, E, E, E, F]), ([E, T, E, E, E, T, F, E, E, F, E, T, E, E, E, E, F], [E, T, E, E, E, T, F, E, F, E, E, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3566 (And.intro z_3568 (And.intro z_3578 trivial)))

theorem z_3580 : le (tf [E, T, E, E, E, T, F, E, E, T, E, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, E, E, T, E, F, E, E, E, E, F] [([E, E, T, E, E, T, F, E, E, T, E, F, E, E, E, E, F], [E, E, T, E, E, T, F, E, E, T, F, E, E, E, E, E, F]), ([E, T, E, E, E, E, F, T, E, T, E, F, E, E, E, E, F], [E, T, E, E, E, F, E, T, E, T, E, F, E, E, E, E, F]), ([E, T, E, E, E, T, F, E, E, E, T, F, E, E, E, E, F], [E, T, E, E, E, T, F, E, E, F, T, E, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3542 (And.intro z_3551 (And.intro z_3579 trivial)))

theorem z_3581 : le (tf [E, T, E, E, E, T, F, E, T, E, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, E, T, E, E, E, F, E, E, E, F] [([E, E, T, E, E, T, F, E, T, E, E, E, F, E, E, E, F], [E, E, T, E, E, T, F, E, T, E, E, F, E, E, E, E, F]), ([E, T, E, E, E, E, F, T, T, E, E, E, F, E, E, E, F], [E, T, E, E, E, F, E, T, T, E, E, E, F, E, E, E, F]), ([E, T, E, E, E, T, F, E, E, T, E, E, F, E, E, E, F], [E, T, E, E, E, T, F, E, E, T, E, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3543 (And.intro z_3546 (And.intro z_3580 trivial)))

theorem z_3582 : le (tf [E, T, E, E, E, T, F, T, E, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, E, E, T, F, T, E, E, E, E, E, F, E, E, F] [([E, E, T, E, E, T, F, T, E, E, E, E, E, F, E, E, F], [E, E, T, E, E, T, F, T, E, E, E, E, F, E, E, E, F]), ([E, T, E, E, E, T, F, E, T, E, E, E, E, F, E, E, F], [E, T, E, E, E, T, F, E, T, E, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3544 (And.intro z_3581 trivial))

theorem z_3583 : le (tf [T, E, E, E, F, E, E, T, E, T, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, T, E, E, E, F, E, E, F] [([E, T, E, E, F, E, E, T, E, T, E, E, E, F, E, E, F], [E, T, E, F, E, E, E, T, E, T, E, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, E, T, T, E, E, E, F, E, E, F], [T, E, E, F, E, E, E, E, T, T, E, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2750 (And.intro z_3207 (And.intro z_3213 trivial)))

theorem z_3584 : le (tf [T, E, E, E, E, F, E, T, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, T, E, E, E, E, F, E, E, F] [([E, T, E, E, E, F, E, T, T, E, E, E, E, F, E, E, F], [E, T, E, E, E, F, E, T, T, E, E, E, F, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, T, E, E, E, F, E, E, F], [T, E, E, E, F, E, E, T, E, T, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3546 (And.intro z_3583 trivial))

theorem z_3585 : le (tf [T, E, E, E, F, E, E, E, T, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, T, E, E, F, E, E, E, F] [([E, T, E, E, F, E, E, E, T, T, E, E, F, E, E, E, F], [E, T, E, F, E, E, E, E, T, T, E, E, F, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, F, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2669 (And.intro z_3206 trivial))

theorem z_3586 : le (tf [T, E, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F] [([E, T, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, T, E, F, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, T, E, F, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, T, E, F, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2749 (And.intro z_3206 (And.intro z_3212 trivial)))

theorem z_3587 : le (tf [T, E, E, E, E, F, E, T, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, T, E, E, F, E, E, E, F] [([E, T, E, E, E, F, E, T, E, T, E, E, F, E, E, E, F], [E, T, E, E, F, E, E, T, E, T, E, E, F, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, T, E, E, F, E, E, E, F], [T, E, E, E, F, E, E, E, T, T, E, E, F, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, T, E, F, E, E, E, F], [T, E, E, E, F, E, E, T, E, E, T, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3545 (And.intro z_3585 (And.intro z_3586 trivial)))

theorem z_3588 : le (tf [T, F, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F] [([E, F, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F], [F, E, T, E, E, E, E, E, T, E, E, F, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, E, T, F, E, E, E, T, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, E, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2379 (And.intro z_3074 (And.intro z_3208 trivial)))

theorem z_3589 : le (tf [T, E, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F] [([E, T, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F], [E, T, F, E, E, E, E, E, T, E, F, E, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, E, T, E, F, E, T, E, E, F], [T, E, F, E, E, E, E, E, E, T, F, E, E, T, E, E, F]), ([T, E, F, E, E, E, E, E, T, E, E, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2658 (And.intro z_3075 (And.intro z_3588 trivial)))

theorem z_3590 : le (tf [T, E, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F] [([E, T, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F], [E, T, F, E, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, E, T, E, F, T, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, F, E, T, E, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, F, E, T, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2659 (And.intro z_3076 (And.intro z_3589 trivial)))

theorem z_3591 : le (tf [T, E, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F] [([E, T, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F], [E, T, E, F, E, E, E, E, T, E, T, F, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, E, T, T, F, E, E, E, E, F], [T, E, E, F, E, E, E, E, E, T, T, F, E, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, F, T, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2668 (And.intro z_3163 (And.intro z_3590 trivial)))

theorem z_3592 : le (tf [T, E, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F] [([E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, E, E, T, E, E, E, F, E, E, T, F, E]), ([T, E, F, E, E, E, E, E, T, E, E, F, E, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, E, T, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2746 (And.intro z_3588 (And.intro z_3209 trivial)))

theorem z_3593 : le (tf [T, E, E, F, E, E, E, T, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, E, E, E, F, E, T, E, E, F] [([E, T, E, F, E, E, E, T, E, E, E, F, E, T, E, E, F], [E, T, F, E, E, E, E, T, E, E, E, F, E, T, E, E, F]), ([T, E, E, F, E, E, E, E, T, E, E, F, E, T, E, E, F], [T, E, F, E, E, E, E, E, T, E, E, F, E, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, F, E, E, T, E, F], [T, E, F, E, E, E, E, T, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3548 (And.intro z_3589 (And.intro z_3592 trivial)))

theorem z_3594 : le (tf [T, E, E, E, F, E, E, T, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, E, T, E, E, E, F, T, E, E, E, F] [([E, T, E, E, F, E, E, T, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, E, E, T, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, E, E, E, T, E, E, F, T, E, E, E, F], [T, E, E, F, E, E, E, E, T, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3549 (And.intro z_3590 (And.intro z_3593 trivial)))

theorem z_3595 : le (tf [T, E, E, E, E, F, E, T, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, F, E, T, E, E, T, F, E, E, E, E, F] [([E, T, E, E, E, F, E, T, E, E, T, F, E, E, E, E, F], [E, T, E, E, F, E, E, T, E, E, T, F, E, E, E, E, F]), ([T, E, E, E, E, F, E, E, T, E, T, F, E, E, E, E, F], [T, E, E, E, F, E, E, E, T, E, T, F, E, E, E, E, F]), ([T, E, E, E, E, F, E, T, E, E, E, F, T, E, E, E, F], [T, E, E, E, F, E, E, T, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3550 (And.intro z_3591 (And.intro z_3594 trivial)))

theorem z_3596 : le (tf [T, F, E, E, E, T, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, E, E, E, E, F, E, E, E, T, F] [([E, F, T, E, E, T, E, E, E, E, E, F, E, E, E, T, F], [E, F, T, E, E, T, E, E, E, E, F, E, E, E, E, T, F]), ([T, F, E, E, E, E, T, E, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2411 (And.intro z_3246 trivial))

theorem z_3597 : le (tf [T, E, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F] [([E, T, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F], [E, T, F, E, E, T, E, E, E, E, F, E, E, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, F, E, E, E, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, F, E, E, E, T, F], [T, F, E, E, E, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2830 (And.intro z_3247 (And.intro z_3596 trivial)))

theorem z_3598 : le (tf [T, E, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F] [([E, T, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, F, E, E, T, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, F, E, E, T, E, F], [T, E, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2831 (And.intro z_3248 (And.intro z_3597 trivial)))

theorem z_3599 : le (tf [T, E, E, E, F, T, E, E, E, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, T, E, E, E, E, E, F, T, E, E, E, F] [([E, T, E, E, F, T, E, E, E, E, E, F, T, E, E, E, F], [E, T, E, F, E, T, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, F, T, E, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, F, E, T, E, E, F], [T, E, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2832 (And.intro z_3249 (And.intro z_3598 trivial)))

theorem z_3600 : le (tf [T, E, E, E, E, T, F, E, E, E, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, E, T, F, E, E, E, E, F] [([E, T, E, E, E, T, F, E, E, E, T, F, E, E, E, E, F], [E, T, E, E, E, T, F, E, E, F, T, E, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, E, T, F, E, E, E, E, F], [T, E, E, E, E, F, E, T, E, E, T, F, E, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, E, F, T, E, E, E, F], [T, E, E, E, F, T, E, E, E, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3579 (And.intro z_3595 (And.intro z_3599 trivial)))

theorem z_3601 : le (tf [T, E, E, E, E, T, F, E, E, T, E, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, E, T, E, E, F, E, E, E, F] [([E, T, E, E, E, T, F, E, E, T, E, E, F, E, E, E, F], [E, T, E, E, E, T, F, E, E, T, E, F, E, E, E, E, F]), ([T, E, E, E, E, E, F, T, E, T, E, E, F, E, E, E, F], [T, E, E, E, E, F, E, T, E, T, E, E, F, E, E, E, F]), ([T, E, E, E, E, T, F, E, E, E, T, E, F, E, E, E, F], [T, E, E, E, E, T, F, E, E, E, T, F, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3580 (And.intro z_3587 (And.intro z_3600 trivial)))

theorem z_3602 : le (tf [T, E, E, E, E, T, F, E, T, E, E, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, E, T, E, E, E, E, F, E, E, F] [([E, T, E, E, E, T, F, E, T, E, E, E, E, F, E, E, F], [E, T, E, E, E, T, F, E, T, E, E, E, F, E, E, E, F]), ([T, E, E, E, E, E, F, T, T, E, E, E, E, F, E, E, F], [T, E, E, E, E, F, E, T, T, E, E, E, E, F, E, E, F]), ([T, E, E, E, E, T, F, E, E, T, E, E, E, F, E, E, F], [T, E, E, E, E, T, F, E, E, T, E, E, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3581 (And.intro z_3584 (And.intro z_3601 trivial)))

theorem z_3603 : le (tf [T, E, E, E, E, T, F, T, E, E, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, E, T, F, T, E, E, E, E, E, E, F, E, F] [([E, T, E, E, E, T, F, T, E, E, E, E, E, E, F, E, F], [E, T, E, E, E, T, F, T, E, E, E, E, E, F, E, E, F]), ([T, E, E, E, E, T, F, E, T, E, E, E, E, E, F, E, F], [T, E, E, E, E, T, F, E, T, E, E, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3582 (And.intro z_3602 trivial))

theorem z_3604 : le (tf [T, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F] [([E, T, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F], [E, T, E, F, E, E, E, T, T, E, E, E, E, E, F, E, F]), ([T, E, E, F, E, E, E, T, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2875 (And.intro z_3214 trivial))

theorem z_3605 : le (tf [T, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, T, T, E, E, E, E, E, E, F, F], [T, E, E, F, E, E, E, T, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, F, E, T, E, E, T, E, E, E, E, E, F, F], [T, E, E, F, E, E, T, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2876 (And.intro z_3604 (And.intro z_3252 trivial)))

theorem z_3606 : le (tf [T, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F] [([E, T, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, E, T, E, T, E, E, E, E, F, E, F], [T, E, E, F, E, E, E, T, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, F, E, T, E, E, E, T, E, E, E, F, E, F], [T, E, E, F, E, E, T, E, E, E, T, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2761 (And.intro z_3214 (And.intro z_3251 trivial)))

theorem z_3607 : le (tf [T, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F] [([E, T, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, T, E, E, F, E, E, F], [T, E, E, F, E, E, E, T, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, T, E, F, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 (And.intro z_3213 (And.intro z_3250 trivial)))

theorem z_3608 : le (tf [T, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, E, E, T, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, E, E, E, T, E, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, T, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2757 (And.intro z_3210 (And.intro z_3253 trivial)))

theorem z_3609 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F] [([E, T, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, F, T, E, E, F], [T, E, F, E, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, E, T, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2758 (And.intro z_3211 (And.intro z_3608 trivial)))

theorem z_3610 : le (tf [T, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F] [([E, T, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, F, E, E, E, F], [T, E, E, F, E, E, E, T, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2759 (And.intro z_3212 (And.intro z_3609 trivial)))

theorem z_3611 : le (tf [E, T, E, F, T, E, E, E, E, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, F, T, E, E, E, E, E, E, F, E, T, E, E, F] [([E, E, T, F, T, E, E, E, E, E, E, F, E, T, E, E, F], [E, E, T, F, T, E, E, E, E, E, F, E, E, T, E, E, F]), ([E, T, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F], [E, T, E, F, E, T, E, E, E, E, F, E, E, T, E, E, F]), ([E, T, E, F, T, E, E, E, E, E, E, F, E, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2306 (And.intro z_2831 (And.intro z_3026 trivial)))

theorem z_3612 : le (tf [E, F, T, E, T, E, E, E, E, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, E, E, E, E, E, F, E, E, E, T, F] [([E, F, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F], [F, E, E, T, T, E, E, E, E, E, E, F, E, E, E, T, F]), ([E, F, T, E, E, T, E, E, E, E, E, F, E, E, E, T, F], [E, F, T, E, E, T, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3022 (And.intro z_2411 trivial))

theorem z_3613 : le (tf [T, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F] [([E, F, T, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [E, F, T, E, T, E, E, E, E, E, E, F, E, E, E, T, F]), ([T, F, E, E, E, T, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, E, T, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3612 (And.intro z_3596 trivial))

theorem z_3614 : le (tf [T, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F] [([E, T, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, E, T, E, E, E, E, E, F, E, E, T, E, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [T, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3026 (And.intro z_3597 (And.intro z_3613 trivial)))

theorem z_3615 : le (tf [T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F], [E, T, E, F, T, E, E, E, E, E, E, F, E, T, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, E, T, E, E, E, E, E, F, E, T, E, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, F, E, T, E, F], [T, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3611 (And.intro z_3598 (And.intro z_3614 trivial)))

theorem z_3616 : le (tf [T, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F] [([E, T, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F], [E, T, E, E, T, F, E, E, E, E, F, T, E, E, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, E, T, F, E, E, E, F], [T, E, E, E, F, E, T, E, E, E, E, T, F, E, E, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, E, F, T, E, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2986 (And.intro z_3610 (And.intro z_3615 trivial)))

theorem z_3617 : le (tf [T, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F] [([E, T, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F], [E, T, E, E, T, F, E, E, E, E, T, E, F, E, E, E, F]), ([T, E, E, E, E, F, T, E, E, E, T, E, E, F, E, E, F], [T, E, E, E, F, E, T, E, E, E, T, E, E, F, E, E, F]), ([T, E, E, E, T, F, E, E, E, E, E, T, E, F, E, E, F], [T, E, E, E, T, F, E, E, E, E, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2987 (And.intro z_3607 (And.intro z_3616 trivial)))

theorem z_3618 : le (tf [T, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F] [([E, T, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, F, E, E, F]), ([T, E, E, E, E, F, T, E, E, T, E, E, E, E, F, E, F], [T, E, E, E, F, E, T, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, E, T, F, E, E, E, E, T, E, E, E, F, E, F], [T, E, E, E, T, F, E, E, E, E, T, E, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2988 (And.intro z_3606 (And.intro z_3617 trivial)))

theorem z_3619 : le (tf [T, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F] [([E, T, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, T, E, E, E, E, E, F, E, F]), ([T, E, E, E, E, F, T, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, F, E, T, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2989 (And.intro z_3605 (And.intro z_3618 trivial)))

theorem z_3620 : le (tf [T, E, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, T, E, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, F, T, E, E, E, E, E, E, F, E, F]), ([T, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2990 (And.intro z_3603 (And.intro z_3619 trivial)))

theorem z_3621 : le (tf [T, E, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F] [([E, T, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F], [E, T, E, E, T, E, T, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, T, E, F, E, E, E, E, E, E, F, F], [T, E, E, E, E, T, T, F, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2860 (And.intro z_3262 (And.intro z_3620 trivial)))

theorem z_3622 : le (tf [T, E, E, E, T, T, E, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, T, E, E, E, F, E, E, E, E, E, F, F] [([E, T, E, E, T, T, E, E, E, F, E, E, E, E, E, F, F], [E, T, E, E, T, T, E, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, F], [T, E, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2861 (And.intro z_3621 trivial))

theorem z_3623 : le (tf [T, E, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F] [([E, T, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F], [E, T, F, E, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, F, E, E, E, T, E, E, E, E, T, E, F, E, F], [T, E, E, F, E, E, E, T, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2842 (And.intro z_3158 (And.intro z_3609 trivial)))

theorem z_3624 : le (tf [T, E, E, E, F, E, T, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, E, T, E, E, F, E, F] [([E, T, E, E, F, E, T, E, E, E, E, T, E, E, F, E, F], [E, T, E, F, E, E, T, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, E, F, E, E, T, E, E, E, T, E, E, F, E, F], [T, E, E, E, F, E, E, T, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, E, T, E, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2843 (And.intro z_3159 (And.intro z_3623 trivial)))

theorem z_3625 : le (tf [T, E, E, E, F, E, T, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, F, E, T, E, E, E, T, E, E, E, E, F, F] [([E, T, E, E, F, E, T, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, E, E, T, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, F, E, E, T, E, E, T, E, E, E, E, F, F], [T, E, E, E, F, E, E, T, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, F, E, T, E, E, E, E, T, E, E, E, F, F], [T, E, E, E, F, E, T, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2844 (And.intro z_3160 (And.intro z_3624 trivial)))

theorem z_3626 : le (tf [T, E, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F], [E, T, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2855 (And.intro z_3257 (And.intro z_3615 trivial)))

theorem z_3627 : le (tf [T, E, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2856 (And.intro z_3258 (And.intro z_3626 trivial)))

theorem z_3628 : le (tf [T, E, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, E, F, T, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, F, E, T, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 (And.intro z_3625 (And.intro z_3627 trivial)))

theorem z_3629 : le (tf [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F] [([E, T, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, E, T, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, F, T, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2858 (And.intro z_3260 (And.intro z_3628 trivial)))

theorem z_3630 : le (tf [F, E, T, E, E, E, E, T, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, E, T, E, E, E, E, E, T, F, E, F] [([F, E, E, T, E, E, E, T, E, E, E, E, E, T, F, E, F], [F, E, E, T, E, E, E, T, E, E, E, E, F, T, E, E, F]), ([F, E, T, E, E, E, E, E, T, E, E, E, E, T, F, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2839 (And.intro z_2380 (And.intro z_3155 trivial)))

theorem z_3631 : le (tf [F, E, T, E, E, E, T, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, E, E, E, E, E, E, T, E, F, F] [([F, E, E, T, E, E, T, E, E, E, E, E, E, T, E, F, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, T, F, E, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, T, E, F, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, T, F, E, F]), ([F, E, T, E, E, E, T, E, E, E, E, E, E, E, T, F, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3010 (And.intro z_3630 (And.intro z_2438 trivial)))

theorem z_3632 : le (tf [T, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F] [([E, F, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F], [F, E, T, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, E, E, T, E, E, F, T, E, E, F], [T, F, E, E, E, E, E, E, E, T, E, E, F, T, E, F, E]), ([T, F, E, E, E, E, E, E, T, E, E, E, F, E, T, E, F], [T, F, E, E, E, E, E, E, T, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2380 (And.intro z_3199 (And.intro z_3588 trivial)))

theorem z_3633 : le (tf [T, F, E, E, E, E, E, T, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, E, T, E, E, E, E, E, T, F, E, F] [([E, F, T, E, E, E, E, T, E, E, E, E, E, T, F, E, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, T, F, E, F]), ([T, F, E, E, E, E, E, E, T, E, E, E, E, T, F, E, F], [T, F, E, E, E, E, E, E, T, E, E, E, F, T, E, E, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3630 (And.intro z_3632 (And.intro z_3156 trivial)))

theorem z_3634 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, T, E, F, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, T, E, F, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, T, E, F, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, T, E, F, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, T, F, E, F]), ([T, F, E, E, E, E, T, E, E, E, E, E, E, E, T, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3631 (And.intro z_3633 (And.intro z_3254 trivial)))

theorem z_3635 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F] [([E, T, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, T, E, F, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, T, E, F, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, E, T, F, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3017 (And.intro z_3634 (And.intro z_3256 trivial)))

theorem z_3636 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, F, E, T, E, E, E, E, E, E, T, E, E, F, F], [E, T, F, E, E, T, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, T, E, E, F, F], [T, E, E, F, E, E, T, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, T, E, F, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3018 (And.intro z_3623 (And.intro z_3635 trivial)))

theorem z_3637 : le (tf [F, E, T, E, E, E, T, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, T, E, E, E, E, E, E, E, F, T, F] [([F, E, E, T, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, E, E, T, E, E, T, E, E, E, E, E, E, F, E, T, F]), ([F, E, T, E, E, E, E, T, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, E, E, T, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3009 (And.intro z_3155 trivial))

theorem z_3638 : le (tf [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F] [([E, F, T, E, E, E, T, E, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, E, T, E, E, E, E, E, E, E, F, T, F]), ([T, F, E, E, E, E, E, T, E, E, E, E, E, E, F, T, F], [T, F, E, E, E, E, E, T, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3637 (And.intro z_3156 trivial))

theorem z_3639 : le (tf [T, E, F, E, E, T, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, E, E, E, E, E, E, E, F, T, F] [([E, T, F, E, E, T, E, E, E, E, E, E, E, E, F, T, F], [F, T, E, E, E, T, E, E, E, E, E, E, E, E, F, T, F]), ([T, E, F, E, E, E, T, E, E, E, E, E, E, E, F, T, F], [T, F, E, E, E, E, T, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3016 (And.intro z_3638 trivial))

theorem z_3640 : le (tf [T, E, E, F, E, T, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, E, E, E, E, E, E, E, T, F, E, F] [([E, T, E, F, E, T, E, E, E, E, E, E, E, T, F, E, F], [E, T, F, E, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, E, F, E, E, T, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, E, E, T, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, E, T, E, E, E, E, E, E, E, E, F, T, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3017 (And.intro z_3609 (And.intro z_3639 trivial)))

theorem z_3641 : le (tf [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, F] [([E, T, F, E, T, E, E, E, E, E, E, E, E, F, E, T, F], [E, T, F, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2853 trivial)

theorem z_3642 : le (tf [F, E, T, E, T, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, E, E, E, E, E, E, E, E, E, F, T, F] [([F, E, E, T, T, E, E, E, E, E, E, E, E, E, F, T, F], [F, E, E, T, T, E, E, E, E, E, E, E, E, F, E, T, F]), ([F, E, T, E, E, T, E, E, E, E, E, E, E, E, F, T, F], [F, E, T, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2846 (And.intro z_2439 trivial))

theorem z_3643 : le (tf [T, F, E, E, T, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, E, E, E, E, E, E, E, F, T, F] [([E, F, T, E, T, E, E, E, E, E, E, E, E, E, F, T, F], [F, E, T, E, T, E, E, E, E, E, E, E, E, E, F, T, F]), ([T, F, E, E, E, T, E, E, E, E, E, E, E, E, F, T, F], [T, F, E, E, E, T, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3642 (And.intro z_3255 trivial))

theorem z_3644 : le (tf [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, F] [([E, T, F, T, E, E, E, E, E, E, E, E, E, E, F, T, F], [E, T, F, T, E, E, E, E, E, E, E, E, E, F, E, T, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, E, E, F, T, F], [T, F, E, E, T, E, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3641 (And.intro z_3643 trivial))

theorem z_3645 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F] [([E, T, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, E, T, F, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, E, F, T, F], [T, E, F, T, E, E, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3029 (And.intro z_3640 (And.intro z_3644 trivial)))

theorem z_3646 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3030 (And.intro z_3636 (And.intro z_3645 trivial)))

theorem z_3647 : le (tf [T, E, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3031 (And.intro z_3627 (And.intro z_3646 trivial)))

theorem z_3648 : le (tf [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, E, T, E, F, E, E, E, T, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3032 (And.intro z_3628 (And.intro z_3647 trivial)))

theorem z_3649 : le (tf [T, E, E, T, E, E, E, F, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, E, F, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, F, E, T, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, F, E, T, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, E, T, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3033 (And.intro z_3629 (And.intro z_3648 trivial)))

theorem z_3650 : le (tf [T, E, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F], [E, T, E, T, E, E, F, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, E, T, F, E, E, E, E, E, E, F, F], [T, E, E, E, T, E, F, T, E, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, E, F, T, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, F, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3004 (And.intro z_3620 (And.intro z_3649 trivial)))

theorem z_3651 : le (tf [T, E, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F] [([E, T, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F], [E, T, E, T, E, E, T, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, T, E, E, F, E, E, E, E, E, F, F], [T, E, E, E, T, E, T, E, F, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3005 (And.intro z_3621 (And.intro z_3650 trivial)))

theorem z_3652 : le (tf [T, E, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F] [([E, T, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F], [E, T, E, T, E, T, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, E, T, T, E, E, E, E, F, E, E, E, E, F, F], [T, E, E, E, T, T, E, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, F, F], [T, E, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3006 (And.intro z_3622 (And.intro z_3651 trivial)))

theorem z_3653 : le (tf [T, E, E, T, T, E, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, E, E, E, E, E, E, F, E, E, E, F, F] [([E, T, E, T, T, E, E, E, E, E, E, F, E, E, E, F, F], [E, T, E, T, T, E, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, F, F], [T, E, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3007 (And.intro z_3652 trivial))

theorem z_3654 : le (tf [E, T, T, F, E, E, E, E, E, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, F, E, E, E, E, T, F] [([E, T, E, F, T, E, E, E, E, E, F, E, E, E, E, T, F], [E, T, F, E, T, E, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3025 trivial)

theorem z_3655 : le (tf [E, T, T, F, E, E, E, E, E, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, F, E, E, T, E, F] [([E, T, E, F, T, E, E, E, E, E, E, F, E, E, T, E, F], [E, T, F, E, T, E, E, E, E, E, E, F, E, E, T, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, F, E, E, E, T, F], [E, T, T, F, E, E, E, E, E, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3026 (And.intro z_3654 trivial))

theorem z_3656 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, F, T, E, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F], [E, T, E, F, T, E, E, E, E, E, E, F, E, T, E, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, F, E, T, E, F], [E, T, T, F, E, E, E, E, E, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3611 (And.intro z_3655 trivial))

theorem z_3657 : le (tf [E, T, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F] [([E, T, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F], [E, T, E, F, T, E, E, E, E, E, E, E, T, F, E, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, T, F, E, E, E, E, E, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2855 (And.intro z_3656 trivial))

theorem z_3658 : le (tf [E, T, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F] [([E, T, E, F, T, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, E, F, T, E, E, E, E, E, E, T, E, E, F, E, F]), ([E, T, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2856 (And.intro z_3657 trivial))

theorem z_3659 : le (tf [E, T, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F]), ([E, T, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3001 (And.intro z_3658 trivial))

theorem z_3660 : le (tf [E, T, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F]), ([E, T, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3002 (And.intro z_3659 trivial))

theorem z_3661 : le (tf [E, T, T, E, E, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, E, E, E, F, E, T, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F]), ([E, T, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3003 (And.intro z_3660 trivial))

theorem z_3662 : le (tf [E, F, T, T, E, E, E, E, E, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, E, E, E, E, E, E, F, E, E, T, F] [([E, F, T, E, T, E, E, E, E, E, E, E, F, E, E, T, F], [E, F, T, E, T, E, E, E, E, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3612 trivial)

theorem z_3663 : le (tf [T, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F] [([E, F, T, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [E, F, T, T, E, E, E, E, E, E, E, E, F, E, E, T, F]), ([T, F, E, E, T, E, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, E, T, E, E, E, E, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3662 (And.intro z_3613 trivial))

theorem z_3664 : le (tf [T, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F] [([E, T, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F], [E, T, F, T, E, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, F, E, T, E, E, E, E, E, E, E, F, E, T, E, F]), ([T, E, F, T, E, E, E, E, E, E, E, E, E, F, E, T, F], [T, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3028 (And.intro z_3614 (And.intro z_3663 trivial)))

theorem z_3665 : le (tf [T, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F] [([E, T, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F], [E, T, E, T, F, E, E, E, E, E, E, F, T, E, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, E, T, F, E, E, F], [T, E, E, F, E, T, E, E, E, E, E, E, T, F, E, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, F, T, E, F], [T, E, F, T, E, E, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2999 (And.intro z_3257 (And.intro z_3664 trivial)))

theorem z_3666 : le (tf [T, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F] [([E, T, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F], [E, T, E, T, F, E, E, E, E, E, E, T, E, F, E, E, F]), ([T, E, E, E, F, T, E, E, E, E, E, T, E, E, F, E, F], [T, E, E, F, E, T, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, T, E, F, E, F], [T, E, E, T, F, E, E, E, E, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3000 (And.intro z_3258 (And.intro z_3665 trivial)))

theorem z_3667 : le (tf [T, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F] [([E, T, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, E, T, E, E, E, F, E, F]), ([T, E, E, E, F, T, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, F, E, T, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3001 (And.intro z_3259 (And.intro z_3666 trivial)))

theorem z_3668 : le (tf [T, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F] [([E, T, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F], [E, T, E, T, F, E, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, E, T, F, E, E, E, T, E, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, E, T, E, E, E, E, F, E, F]), ([T, E, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3002 (And.intro z_3618 (And.intro z_3667 trivial)))

theorem z_3669 : le (tf [T, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F] [([E, T, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F], [E, T, E, T, E, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, E, T, E, F, E, T, E, E, E, E, E, E, F, F], [T, E, E, E, T, F, E, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3003 (And.intro z_3619 (And.intro z_3668 trivial)))

theorem z_3670 : le (tf [T, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F] [([T, F, E, T, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, F, E, T, E, E, E, E, E, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3663 trivial)

theorem z_3671 : le (tf [T, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F] [([E, T, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F], [E, T, T, F, E, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, T, F, E, F], [T, E, E, F, T, E, E, E, E, E, E, E, F, T, E, E, F]), ([T, E, T, F, E, E, E, E, E, E, E, E, E, E, F, T, F], [T, F, T, E, E, E, E, E, E, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3656 (And.intro z_3615 (And.intro z_3670 trivial)))

theorem z_3672 : le (tf [T, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F] [([E, T, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, F, T, E, E, E, E, E, E, E, T, E, F, E, F]), ([T, E, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3657 (And.intro z_3626 (And.intro z_3671 trivial)))

theorem z_3673 : le (tf [T, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F] [([E, T, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, T, E, E, F, E, F]), ([T, E, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3658 (And.intro z_3666 (And.intro z_3672 trivial)))

theorem z_3674 : le (tf [T, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F] [([E, T, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, E, F, E, E, E, E, T, E, E, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, T, E, E, E, E, F, F]), ([T, E, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F], [T, E, T, E, F, E, E, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3659 (And.intro z_3667 (And.intro z_3673 trivial)))

theorem z_3675 : le (tf [T, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F] [([E, T, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, T, E, E, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, T, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F], [T, E, T, E, E, F, E, E, E, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3660 (And.intro z_3668 (And.intro z_3674 trivial)))

theorem z_3676 : le (tf [T, E, T, E, E, E, E, F, T, E, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, F, T, E, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, F, T, E, E, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, T, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, T, E, E, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, T, E, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, F, E, T, E, E, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, T, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3661 (And.intro z_3669 (And.intro z_3675 trivial)))

theorem z_3677 : le (tf [T, E, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F] [([E, T, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F], [E, T, T, E, E, E, E, T, F, E, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, T, E, F, E, E, E, E, E, F, F], [T, E, E, T, E, E, E, T, F, E, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, F, T, E, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3043 (And.intro z_3650 (And.intro z_3676 trivial)))

theorem z_3678 : le (tf [T, E, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F] [([E, T, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F], [E, T, T, E, E, E, T, E, E, F, E, E, E, E, E, F, F]), ([T, E, E, T, E, E, T, E, E, E, F, E, E, E, E, F, F], [T, E, E, T, E, E, T, E, E, F, E, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, F, F], [T, E, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3044 (And.intro z_3651 (And.intro z_3677 trivial)))

theorem z_3679 : le (tf [T, E, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F] [([E, T, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F], [E, T, T, E, E, T, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, E, T, E, T, E, E, E, E, E, F, E, E, E, F, F], [T, E, E, T, E, T, E, E, E, E, F, E, E, E, E, F, F]), ([T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, F, F], [T, E, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3045 (And.intro z_3652 (And.intro z_3678 trivial)))

theorem z_3680 : le (tf [T, E, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F] [([E, T, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F], [E, T, T, E, T, E, E, E, E, E, E, F, E, E, E, F, F]), ([T, E, E, T, T, E, E, E, E, E, E, E, F, E, E, F, F], [T, E, E, T, T, E, E, E, E, E, E, F, E, E, E, F, F]), ([T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, F, F], [T, E, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3046 (And.intro z_3653 (And.intro z_3679 trivial)))

theorem z_3681 : le (tf [T, E, T, T, E, E, E, E, E, E, E, E, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, E, E, E, E, E, E, E, E, E, F, E, F, F] [([E, T, T, T, E, E, E, E, E, E, E, E, E, F, E, F, F], [E, T, T, T, E, E, E, E, E, E, E, E, F, E, E, F, F]), ([T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, F, F], [T, E, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3047 (And.intro z_3680 trivial))

theorem z_3682 : le (tf [T, E, F, E, T, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, E, E, E, E, E, E, E, T, F, F] [([E, T, F, E, T, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, F, E, T, E, E, E, E, E, E, E, E, F, T, E, F]), ([T, E, F, E, E, T, E, E, E, E, E, E, E, E, T, F, F], [T, E, F, E, E, T, E, E, E, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2854 (And.intro z_3256 trivial))

theorem z_3683 : le (tf [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F] [([E, T, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, F, T, E, F]), ([T, E, E, F, T, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, F, E, T, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3037 (And.intro z_3682 trivial))

theorem z_3684 : le (tf [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F] [([E, T, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F], [E, T, T, F, E, E, E, E, E, E, E, E, E, T, E, F, F]), ([T, E, E, T, F, E, E, E, E, E, E, E, E, T, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, E, T, F, E, F]), ([T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3038 (And.intro z_3645 (And.intro z_3683 trivial)))

theorem z_3685 : le (tf [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F] [([E, T, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F], [E, T, T, E, F, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, E, T, E, F, E, E, E, E, E, E, T, E, E, F, F], [T, E, E, T, F, E, E, E, E, E, E, E, T, E, E, F, F]), ([T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, F, F], [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3039 (And.intro z_3646 (And.intro z_3684 trivial)))

theorem z_3686 : le (tf [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F] [([E, T, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F], [E, T, T, E, E, F, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, E, T, E, E, F, E, E, E, E, T, E, E, E, F, F], [T, E, E, T, E, F, E, E, E, E, E, T, E, E, E, F, F]), ([T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, F], [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3040 (And.intro z_3647 (And.intro z_3685 trivial)))

theorem z_3687 : le (tf [T, E, T, E, E, E, E, F, E, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, E, E, E, F, E, E, T, E, E, E, E, F, F] [([E, T, T, E, E, E, E, F, E, E, T, E, E, E, E, F, F], [E, T, T, E, E, E, F, E, E, E, T, E, E, E, E, F, F]), ([T, E, E, T, E, E, E, F, E, E, T, E, E, E, E, F, F], [T, E, E, T, E, E, F, E, E, E, T, E, E, E, E, F, F]), ([T, E, T, E, E, E, E, F, E, E, E, T, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3041 (And.intro z_3648 (And.intro z_3686 trivial)))

theorem z_3688 : le (tf [T, T, E, E, F, E, E, E, E, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, E, E, E, E, E, E, E, E, T, F, F] [([T, E, T, E, F, E, E, E, E, E, E, E, E, E, T, F, F], [T, E, T, F, E, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3683 trivial)

theorem z_3689 : le (tf [T, T, E, E, E, F, E, E, E, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, F, E, E, E, E, E, E, E, T, E, F, F] [([T, E, T, E, E, F, E, E, E, E, E, E, E, T, E, F, F], [T, E, T, E, F, E, E, E, E, E, E, E, E, T, E, F, F]), ([T, T, E, E, E, F, E, E, E, E, E, E, E, E, T, F, F], [T, T, E, E, F, E, E, E, E, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3684 (And.intro z_3688 trivial))

theorem z_3690 : le (tf [T, T, E, E, E, E, F, E, E, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, F, E, E, E, E, E, T, E, E, F, F] [([T, E, T, E, E, E, F, E, E, E, E, E, T, E, E, F, F], [T, E, T, E, E, F, E, E, E, E, E, E, T, E, E, F, F]), ([T, T, E, E, E, E, F, E, E, E, E, E, E, T, E, F, F], [T, T, E, E, E, F, E, E, E, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3685 (And.intro z_3689 trivial))

theorem z_3691 : le (tf [T, T, E, E, E, E, E, F, E, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, F, E, E, E, T, E, E, E, F, F] [([T, E, T, E, E, E, E, F, E, E, E, T, E, E, E, F, F], [T, E, T, E, E, E, F, E, E, E, E, T, E, E, E, F, F]), ([T, T, E, E, E, E, E, F, E, E, E, E, T, E, E, F, F], [T, T, E, E, E, E, F, E, E, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3686 (And.intro z_3690 trivial))

theorem z_3692 : le (tf [T, T, E, E, E, E, E, E, F, E, T, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, E, F, E, T, E, E, E, E, F, F] [([T, E, T, E, E, E, E, E, F, E, T, E, E, E, E, F, F], [T, E, T, E, E, E, E, F, E, E, T, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, F, E, E, T, E, E, E, F, F], [T, T, E, E, E, E, E, F, E, E, E, T, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3687 (And.intro z_3691 trivial))

theorem z_3693 : le (tf [T, T, E, E, E, E, E, E, T, F, E, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, E, T, F, E, E, E, E, E, F, F] [([T, E, T, E, E, E, E, E, T, F, E, E, E, E, E, F, F], [T, E, T, E, E, E, E, F, T, E, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, E, F, T, E, E, E, E, F, F], [T, T, E, E, E, E, E, E, F, E, T, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3676 (And.intro z_3692 trivial))

theorem z_3694 : le (tf [T, T, E, E, E, E, E, T, E, E, F, E, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, E, T, E, E, F, E, E, E, E, F, F] [([T, E, T, E, E, E, E, T, E, E, F, E, E, E, E, F, F], [T, E, T, E, E, E, E, T, E, F, E, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, E, T, E, F, E, E, E, E, F, F], [T, T, E, E, E, E, E, E, T, F, E, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3677 (And.intro z_3693 trivial))

theorem z_3695 : le (tf [T, T, E, E, E, E, T, E, E, E, E, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, E, T, E, E, E, E, F, E, E, E, F, F] [([T, E, T, E, E, E, T, E, E, E, E, F, E, E, E, F, F], [T, E, T, E, E, E, T, E, E, E, F, E, E, E, E, F, F]), ([T, T, E, E, E, E, E, T, E, E, E, F, E, E, E, F, F], [T, T, E, E, E, E, E, T, E, E, F, E, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3678 (And.intro z_3694 trivial))

theorem z_3696 : le (tf [T, T, E, E, E, T, E, E, E, E, E, E, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, T, E, E, E, E, E, E, F, E, E, F, F] [([T, E, T, E, E, T, E, E, E, E, E, E, F, E, E, F, F], [T, E, T, E, E, T, E, E, E, E, E, F, E, E, E, F, F]), ([T, T, E, E, E, E, T, E, E, E, E, E, F, E, E, F, F], [T, T, E, E, E, E, T, E, E, E, E, F, E, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3679 (And.intro z_3695 trivial))

theorem z_3697 : le (tf [T, T, E, E, T, E, E, E, E, E, E, E, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, E, E, E, E, E, E, E, E, F, E, F, F] [([T, E, T, E, T, E, E, E, E, E, E, E, E, F, E, F, F], [T, E, T, E, T, E, E, E, E, E, E, E, F, E, E, F, F]), ([T, T, E, E, E, T, E, E, E, E, E, E, E, F, E, F, F], [T, T, E, E, E, T, E, E, E, E, E, E, F, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3680 (And.intro z_3696 trivial))

theorem z_3698 : le (tf [T, T, E, T, E, E, E, E, E, E, E, E, E, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, E, E, E, E, E, E, E, E, E, E, F, F, F] [([T, E, T, T, E, E, E, E, E, E, E, E, E, E, F, F, F], [T, E, T, T, E, E, E, E, E, E, E, E, E, F, E, F, F]), ([T, T, E, E, T, E, E, E, E, E, E, E, E, E, F, F, F], [T, T, E, E, T, E, E, E, E, E, E, E, E, F, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3681 (And.intro z_3697 trivial))

theorem n_0 : UpperZero (tf [T, T, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F] (by decide +kernel)) [[T, T, E, T, E, E, E, E, E, E, E, E, E, E, F, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3698 trivial)
    trivial

end Cgt.Cert_3_11
