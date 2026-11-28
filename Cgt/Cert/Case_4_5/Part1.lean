module

public import Cgt.Cert.Case_4_5.Part0

@[expose] public section

/-! Machine-generated certificate: `T^4 □^5 F^4` is infinitesimal (part 1 of 2). -/

namespace Cgt.Cert_4_5
open Cell Game

theorem z_1995 : le (tf [E, T, T, F, E, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, T, F, E, E, F] [([E, T, E, F, T, F, T, E, T, F, E, E, F], [E, T, F, E, T, F, T, E, T, F, E, E, F]), ([E, T, T, F, E, F, E, T, T, F, E, E, F], [E, T, T, F, E, F, E, T, T, F, E, F, E]), ([E, T, T, F, E, F, T, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1994 (And.intro z_1330 (And.intro z_1344 trivial)))

theorem z_1996 : le (tf [T, E, F, E, T, F, T, E, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, F, T] [([E, T, F, E, T, F, T, E, E, F, E, F, T], [E, T, F, E, T, F, T, E, F, E, E, F, T]), ([T, E, F, E, T, F, E, T, E, F, E, F, T], [T, E, F, E, T, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1992 (And.intro z_1383 trivial))

theorem z_1997 : le (tf [T, E, E, F, T, F, T, E, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, T, F, E] [([E, T, E, F, T, F, T, E, E, F, T, F, E], [E, T, F, E, T, F, T, E, E, F, T, F, E]), ([T, E, E, F, T, F, E, T, E, F, T, F, E], [T, E, E, F, T, F, E, T, F, E, T, F, E]), ([T, E, E, F, T, F, T, E, E, F, E, F, T], [T, E, F, E, T, F, T, E, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1993 (And.intro z_1384 (And.intro z_1996 trivial)))

theorem z_1998 : le (tf [T, E, E, F, T, F, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, T, F, E, E, F] [([E, T, E, F, T, F, T, E, T, F, E, E, F], [E, T, F, E, T, F, T, E, T, F, E, E, F]), ([T, E, E, F, T, F, E, T, T, F, E, E, F], [T, E, E, F, T, F, E, T, T, F, E, F, E]), ([T, E, E, F, T, F, T, E, E, F, T, E, F], [T, E, E, F, T, F, T, E, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1994 (And.intro z_1385 (And.intro z_1997 trivial)))

theorem z_1999 : le (tf [T, E, T, F, E, F, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, F, T, E, F] [([E, T, T, F, E, F, T, E, E, F, T, E, F], [E, T, T, F, F, E, T, E, E, F, T, E, F]), ([T, E, E, F, T, F, T, E, E, F, T, E, F], [T, E, E, F, T, F, T, E, E, F, T, F, E]), ([T, E, T, F, E, F, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F]), ([T, E, T, F, E, F, T, E, E, F, E, T, F], [T, E, T, F, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1344 (And.intro z_1997 (And.intro z_1412 (And.intro z_1427 trivial))))

theorem z_2000 : le (tf [T, E, T, F, E, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, T, F, E, E, F] [([E, T, T, F, E, E, T, F, T, F, E, E, F], [E, T, T, F, E, F, T, E, T, F, E, E, F]), ([T, E, E, F, T, E, T, F, T, F, E, E, F], [T, E, E, F, T, F, T, E, T, F, E, E, F]), ([T, E, T, F, E, E, T, F, E, F, T, E, F], [T, E, T, F, E, F, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1995 (And.intro z_1998 (And.intro z_1999 trivial)))

theorem z_2001 : le (tf [T, E, T, F, E, T, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, F, T, E, F, E, F] [([E, T, T, F, E, T, E, F, T, E, F, E, F], [E, T, T, F, E, T, F, E, T, E, F, E, F]), ([T, E, E, F, T, T, E, F, T, E, F, E, F], [T, E, E, F, T, T, F, E, T, E, F, E, F]), ([T, E, T, F, E, E, T, F, T, E, F, E, F], [T, E, T, F, E, E, T, F, T, F, E, E, F]), ([T, E, T, F, E, T, E, F, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1683 (And.intro z_1695 (And.intro z_2000 (And.intro z_1711 trivial))))

theorem z_2002 : le (tf [T, E, T, E, F, T, T, F, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, T, F, E, E, F, E, F] [([E, T, T, E, F, T, T, F, E, E, F, E, F], [E, T, T, F, E, T, T, F, E, E, F, E, F]), ([T, E, E, T, F, T, T, F, E, E, F, E, F], [T, E, E, T, F, T, T, F, E, F, E, E, F]), ([T, E, T, E, F, T, E, F, T, E, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1684 (And.intro z_1981 (And.intro z_2001 trivial)))

theorem z_2003 : le (tf [T, E, T, T, F, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, F, T, F] [([E, T, T, T, F, F, E, E, E, E, F, T, F], [E, T, T, T, F, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1898 trivial)

theorem z_2004 : le (tf [T, E, T, T, F, E, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, T, F, E, F] [([E, T, T, T, F, E, F, E, E, T, F, E, F], [E, T, T, T, F, F, E, E, E, T, F, E, F]), ([T, E, T, E, F, T, F, E, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F]), ([T, E, T, T, F, E, F, E, E, E, F, T, F], [T, E, T, T, F, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1899 (And.intro z_1711 (And.intro z_2003 trivial)))

theorem z_2005 : le (tf [T, E, T, T, F, E, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, F, T, E, F, E, F] [([E, T, T, T, F, E, E, F, T, E, F, E, F], [E, T, T, T, F, E, F, E, T, E, F, E, F]), ([T, E, T, E, F, T, E, F, T, E, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F]), ([T, E, T, T, F, E, E, F, E, T, F, E, F], [T, E, T, T, F, E, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1900 (And.intro z_2001 (And.intro z_2004 trivial)))

theorem z_2006 : le (tf [E, T, T, T, F, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, T, E, E, F] [([E, T, T, T, F, F, E, E, F, E, T, E, F], [E, T, T, T, F, F, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1893 trivial)

theorem z_2007 : le (tf [E, T, T, T, F, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, T, E, F, E, F] [([E, T, T, T, F, F, E, E, E, T, F, E, F], [E, T, T, T, F, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2006 trivial)

theorem z_2008 : le (tf [E, T, T, T, F, E, F, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, F, T, E, E, F, E, F] [([E, T, T, E, F, T, F, T, E, E, F, E, F], [E, T, T, F, E, T, F, T, E, E, F, E, F]), ([E, T, T, T, F, E, F, E, T, E, F, E, F], [E, T, T, T, F, F, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_893 (And.intro z_2007 trivial))

theorem z_2009 : le (tf [E, T, T, T, F, E, T, E, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, T, E, F, E, F, E, F] [([E, T, T, E, F, T, T, E, F, E, F, E, F], [E, T, T, F, E, T, T, E, F, E, F, E, F]), ([E, T, T, T, F, E, E, T, F, E, F, E, F], [E, T, T, T, F, E, F, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_894 (And.intro z_2008 trivial))

theorem z_2010 : le (tf [T, E, E, F, T, T, T, E, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, T, E, F, E, F, E, F] [([E, T, E, F, T, T, T, E, F, E, F, E, F], [E, T, F, E, T, T, T, E, F, E, F, E, F]), ([T, E, E, F, T, T, E, T, F, E, F, E, F], [T, E, E, F, T, T, F, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_873 (And.intro z_1715 trivial))

theorem z_2011 : le (tf [E, T, T, T, F, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2012 : le (tf [T, E, T, T, F, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, T, F, E, F, E, E] [([E, T, T, T, F, F, E, T, F, E, F, E, E], [E, T, T, T, F, F, E, T, F, F, E, E, E]), ([T, E, T, T, F, F, E, E, F, T, F, E, E], [T, E, T, T, F, F, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2011 (And.intro z_1861 trivial))

theorem z_2013 : le (tf [E, T, T, T, F, F, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, T, F, E, E] [([E, T, T, T, F, F, E, F, E, E, F, T, E], [E, T, T, T, F, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1883 trivial)

theorem z_2014 : le (tf [E, T, T, T, F, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, T, F, E, F, E, E] [([E, T, T, T, F, F, E, E, F, T, F, E, E], [E, T, T, T, F, F, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2013 trivial)

theorem z_2015 : le (tf [T, E, T, T, F, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, E, F, T, E] [([E, T, T, T, F, F, E, F, E, E, F, T, E], [E, T, T, T, F, F, F, E, E, E, F, T, E]), ([T, E, T, T, F, F, E, F, E, E, F, E, T], [T, E, T, T, F, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1883 (And.intro z_1871 trivial))

theorem z_2016 : le (tf [T, E, T, T, F, F, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, T, F, E, E] [([E, T, T, T, F, F, E, E, F, T, F, E, E], [E, T, T, T, F, F, E, F, E, T, F, E, E]), ([T, E, T, T, F, F, E, E, F, E, F, T, E], [T, E, T, T, F, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2013 (And.intro z_2015 trivial))

theorem z_2017 : le (tf [E, T, T, T, F, F, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, T, E, F, E] [([E, T, T, T, F, F, E, F, E, E, T, F, E], [E, T, T, T, F, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1878 trivial)

theorem z_2018 : le (tf [E, T, T, T, F, F, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, T, F, E, E, F, E] [([E, T, T, T, F, F, E, E, F, T, E, F, E], [E, T, T, T, F, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2017 trivial)

theorem z_2019 : le (tf [T, E, T, T, F, F, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, F, E, E, E, E, F, T] [([E, T, T, T, F, F, F, E, E, E, E, F, T], [E, T, T, T, F, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1877 trivial)

theorem z_2020 : le (tf [T, E, T, T, F, F, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, E, T, F, E] [([E, T, T, T, F, F, E, F, E, E, T, F, E], [E, T, T, T, F, F, F, E, E, E, T, F, E]), ([T, E, T, T, F, F, E, F, E, E, E, F, T], [T, E, T, T, F, F, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1878 (And.intro z_2019 trivial))

theorem z_2021 : le (tf [T, E, T, T, F, F, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, T, E, F, E] [([E, T, T, T, F, F, E, E, F, T, E, F, E], [E, T, T, T, F, F, E, F, E, T, E, F, E]), ([T, E, T, T, F, F, E, E, F, E, T, F, E], [T, E, T, T, F, F, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2017 (And.intro z_2020 trivial))

theorem z_2022 : le (tf [T, E, T, T, F, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, E, T, E, F] [([E, T, T, T, F, F, E, F, E, E, T, E, F], [E, T, T, T, F, F, F, E, E, E, T, E, F]), ([T, E, T, T, F, F, E, F, E, E, E, T, F], [T, E, T, T, F, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1884 (And.intro z_2015 trivial))

theorem z_2023 : le (tf [T, E, T, T, F, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, T, E, E, F] [([E, T, T, T, F, F, E, E, F, T, E, E, F], [E, T, T, T, F, F, E, F, E, T, E, E, F]), ([T, E, T, T, F, F, E, E, F, E, T, E, F], [T, E, T, T, F, F, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1885 (And.intro z_2022 trivial))

theorem z_2024 : le (tf [E, T, T, T, F, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2025 : le (tf [E, T, T, T, F, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, E, T, E, F] [([E, T, T, T, F, F, E, E, F, E, E, T, F], [E, T, T, T, F, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 trivial)

theorem z_2026 : le (tf [E, T, T, T, F, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, T, F, E, E, F] [([E, T, T, T, F, F, E, E, E, F, T, E, F], [E, T, T, T, F, F, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2025 trivial)

theorem z_2027 : le (tf [E, T, T, T, F, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, T, E, E, F, E, F] [([E, T, T, T, F, F, E, E, T, E, F, E, F], [E, T, T, T, F, F, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 trivial)

theorem z_2028 : le (tf [T, E, T, T, F, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, T, E, F, E, F] [([E, T, T, T, F, F, E, E, T, E, F, E, F], [E, T, T, T, F, F, E, E, T, F, E, E, F]), ([T, E, T, T, F, F, E, E, E, T, F, E, F], [T, E, T, T, F, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 (And.intro z_2023 trivial))

theorem z_2029 : le (tf [E, T, T, T, F, F, E, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, F, T, E, E, F, E] [([E, T, T, T, F, F, E, F, E, T, E, F, E], [E, T, T, T, F, F, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1867 trivial)

theorem z_2030 : le (tf [T, E, T, T, F, F, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, F, E, T, E, F, E] [([E, T, T, T, F, F, E, F, E, T, E, F, E], [E, T, T, T, F, F, F, E, E, T, E, F, E]), ([T, E, T, T, F, F, E, F, E, E, T, F, E], [T, E, T, T, F, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1867 (And.intro z_1872 trivial))

theorem z_2031 : le (tf [T, E, T, T, F, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, F, E, E, T, F] [([E, T, T, T, F, F, E, E, F, E, E, T, F], [E, T, T, T, F, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2024 trivial)

theorem z_2032 : le (tf [T, E, T, T, F, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, F, T, E, F] [([E, T, T, T, F, F, E, E, E, F, T, E, F], [E, T, T, T, F, F, E, E, F, E, T, E, F]), ([T, E, T, T, F, F, E, E, E, F, E, T, F], [T, E, T, T, F, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2025 (And.intro z_2031 trivial))

theorem z_2033 : le (tf [E, T, T, T, F, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, F, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2034 : le (tf [T, E, T, T, F, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, F, E, T, F] [([E, T, T, T, F, F, E, E, E, F, E, T, F], [E, T, T, T, F, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2033 trivial)

theorem z_2035 : le (tf [T, E, T, T, F, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, T, F, E, F] [([E, T, T, T, F, F, E, E, E, T, F, E, F], [E, T, T, T, F, F, E, E, F, T, E, E, F]), ([T, E, T, T, F, F, E, E, E, E, F, T, F], [T, E, T, T, F, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2006 (And.intro z_2034 trivial))

theorem z_2036 : le (tf [F, E, E, E, T, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, T, F, F, E, F, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2037 : le (tf [F, E, E, T, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, T, F, F, E, E, F] [([F, E, E, E, T, T, T, T, F, F, E, E, F], [F, E, E, E, T, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2036 trivial)

theorem z_2038 : le (tf [E, F, E, T, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, T, F, F, E, E, F] [([E, F, E, T, E, T, T, T, F, F, E, E, F], [F, E, E, T, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2037 trivial)

theorem z_2039 : le (tf [F, F, E, E, E, F, E, T, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, T, T, F, T, E] [([F, F, E, E, E, F, E, T, T, T, F, E, T], [F, F, E, E, F, E, E, T, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1265 trivial)

theorem z_2040 : le (tf [F, F, E, E, E, T, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, F, E, T, T, F, T, E] [([F, F, E, E, E, E, F, T, T, T, F, T, E], [F, F, E, E, E, F, E, T, T, T, F, T, E]), ([F, F, E, E, E, T, F, E, T, T, F, E, T], [F, F, E, E, F, T, E, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2039 (And.intro z_992 trivial))

theorem z_2041 : le (tf [F, E, F, E, E, T, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, T, E, T, F, T, E] [([F, E, F, E, E, T, F, E, T, T, F, T, E], [F, F, E, E, E, T, F, E, T, T, F, T, E]), ([F, E, F, E, E, T, F, T, E, T, F, E, T], [F, F, E, E, E, T, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2040 (And.intro z_996 trivial))

theorem z_2042 : le (tf [F, E, F, E, E, T, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, E, F, T, F, T, E] [([F, E, F, E, E, T, E, T, F, T, F, T, E], [F, E, F, E, E, T, F, T, E, T, F, T, E]), ([F, E, F, E, E, T, T, E, F, T, F, E, T], [F, F, E, E, E, T, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2041 (And.intro z_1230 trivial))

theorem z_2043 : le (tf [F, E, F, E, E, T, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, T, F, E, E, T, F] [([F, E, F, E, E, T, T, E, F, T, E, T, F], [F, E, F, E, E, T, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2042 trivial)

theorem z_2044 : le (tf [F, E, F, E, T, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, T, F, T, F, T, E] [([F, E, F, E, E, T, E, T, F, T, F, T, E], [F, E, F, E, E, T, F, T, E, T, F, T, E]), ([F, E, F, E, T, E, E, T, F, T, F, E, T], [F, F, E, E, T, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2041 (And.intro z_1235 trivial))

theorem z_2045 : le (tf [F, E, E, F, T, E, T, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, F, T, F, T, E] [([F, E, E, F, E, T, T, E, F, T, F, T, E], [F, E, F, E, E, T, T, E, F, T, F, T, E]), ([F, E, E, F, T, E, E, T, F, T, F, T, E], [F, E, F, E, T, E, E, T, F, T, F, T, E]), ([F, E, E, F, T, E, T, E, F, T, F, E, T], [F, E, F, E, T, E, T, E, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2042 (And.intro z_2044 (And.intro z_1237 trivial)))

theorem z_2046 : le (tf [F, E, E, F, T, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, T, F, E, E, T, F] [([F, E, E, F, E, T, T, T, F, E, E, T, F], [F, E, F, E, E, T, T, T, F, E, E, T, F]), ([F, E, E, F, T, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2043 (And.intro z_2045 trivial))

theorem z_2047 : le (tf [F, E, F, E, E, E, T, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, F, T, F, T, E] [([F, E, F, E, E, E, T, T, F, T, F, E, T], [F, F, E, E, E, E, T, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1047 trivial)

theorem z_2048 : le (tf [F, E, E, F, E, T, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, T, F, T, E] [([F, E, E, F, E, E, T, T, F, T, F, T, E], [F, E, F, E, E, E, T, T, F, T, F, T, E]), ([F, E, E, F, E, T, E, T, F, T, F, E, T], [F, E, F, E, E, T, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2047 (And.intro z_1242 trivial))

theorem z_2049 : le (tf [F, F, E, F, E, E, E, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, F, E, E, E, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2050 : le (tf [F, F, E, E, F, E, E, T, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, F, E, E, T, E, T, T, T, F] [([F, F, E, E, F, E, E, E, T, T, T, T, F], [F, F, E, F, E, E, E, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2049 trivial)

theorem z_2051 : le (tf [F, F, E, E, E, F, T, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, T, E, E, T, T, T, F] [([F, F, E, E, E, F, E, T, E, T, T, T, F], [F, F, E, E, F, E, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2050 trivial)

theorem z_2052 : le (tf [F, F, E, E, E, E, T, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, F, T, E, T, T, F] [([F, F, E, E, E, E, T, F, E, T, T, T, F], [F, F, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2051 trivial)

theorem z_2053 : le (tf [F, F, E, E, E, T, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, E, F, E, T, T, T, F] [([F, F, E, E, E, E, T, F, E, T, T, T, F], [F, F, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2051 trivial)

theorem z_2054 : le (tf [F, E, F, E, E, T, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, F, T, E, T, T, F] [([F, E, F, E, E, E, T, F, T, E, T, T, F], [F, F, E, E, E, E, T, F, T, E, T, T, F]), ([F, E, F, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2052 (And.intro z_2053 trivial))

theorem z_2055 : le (tf [F, E, E, F, E, T, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, F, E, E, T, T, F] [([F, E, E, F, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2054 trivial)

theorem z_2056 : le (tf [F, E, E, F, E, T, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, T, E, T, F] [([F, E, E, F, E, T, E, T, F, T, E, T, F], [F, E, E, F, E, T, E, T, F, T, F, T, E]), ([F, E, E, F, E, T, T, E, F, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2048 (And.intro z_2055 trivial))

theorem z_2057 : le (tf [F, E, E, T, F, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, T, F, T, E] [([F, E, E, E, F, T, E, T, F, T, F, T, E], [F, E, E, F, E, T, E, T, F, T, F, T, E]), ([F, E, E, T, F, E, E, T, F, T, F, E, T], [F, E, F, T, E, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2048 (And.intro z_1248 trivial))

theorem z_2058 : le (tf [F, F, E, E, E, F, E, E, T, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, E, T, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2059 : le (tf [F, F, E, E, E, E, F, T, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, T, E, T, T, T, F] [([F, F, E, E, E, E, F, E, T, T, T, T, F], [F, F, E, E, E, F, E, E, T, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2058 trivial)

theorem z_2060 : le (tf [F, E, F, E, E, E, F, T, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, T, E, T, T, F] [([F, E, F, E, E, E, F, T, E, T, T, T, F], [F, F, E, E, E, E, F, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2059 trivial)

theorem z_2061 : le (tf [F, E, F, E, E, T, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, E, E, T, T, T, F] [([F, E, F, E, E, E, F, T, E, T, T, T, F], [F, F, E, E, E, E, F, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2059 trivial)

theorem z_2062 : le (tf [F, E, E, F, E, T, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, T, E, T, T, F] [([F, E, E, F, E, E, F, T, T, E, T, T, F], [F, E, F, E, E, E, F, T, T, E, T, T, F]), ([F, E, E, F, E, T, F, E, E, T, T, T, F], [F, E, F, E, E, T, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2060 (And.intro z_2061 trivial))

theorem z_2063 : le (tf [F, E, F, E, T, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, F, E, E, E, T, T, T, F] [([F, E, F, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2051 trivial)

theorem z_2064 : le (tf [F, E, F, T, E, E, F, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, F, E, E, T, T, T, F] [([F, E, F, E, T, E, F, E, E, T, T, T, F], [F, E, F, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2063 trivial)

theorem z_2065 : le (tf [F, E, E, T, F, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, F, E, T, E, T, T, F] [([F, E, E, E, F, T, F, E, T, E, T, T, F], [F, E, E, F, E, T, F, E, T, E, T, T, F]), ([F, E, E, T, F, E, F, E, E, T, T, T, F], [F, E, F, T, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2062 (And.intro z_2064 trivial))

theorem z_2066 : le (tf [F, E, E, T, F, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, F, E, E, T, T, F] [([F, E, E, E, F, T, T, F, E, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, T, T, F]), ([F, E, E, T, F, E, E, F, T, E, T, T, F], [F, E, E, T, F, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2055 (And.intro z_2065 trivial))

theorem z_2067 : le (tf [F, E, E, T, F, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, F, T, E, T, F] [([F, E, E, E, F, T, T, E, F, T, E, T, F], [F, E, E, F, E, T, T, E, F, T, E, T, F]), ([F, E, E, T, F, E, E, T, F, T, E, T, F], [F, E, E, T, F, E, E, T, F, T, F, T, E]), ([F, E, E, T, F, E, T, E, F, E, T, T, F], [F, E, E, T, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2056 (And.intro z_2057 (And.intro z_2066 trivial)))

theorem z_2068 : le (tf [F, E, E, T, E, F, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, F, E, E, T, F] [([F, E, E, E, T, F, T, T, F, E, E, T, F], [F, E, E, F, T, E, T, T, F, E, E, T, F]), ([F, E, E, T, E, F, T, E, F, T, E, T, F], [F, E, E, T, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2046 (And.intro z_2067 trivial))

theorem z_2069 : le (tf [F, E, E, T, T, F, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, F, E, E, T, T, F] [([F, E, E, T, E, F, T, F, E, E, T, T, F], [F, E, E, T, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2066 trivial)

theorem z_2070 : le (tf [F, E, E, T, T, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, F, T, E, T, F] [([F, E, E, T, E, F, T, E, F, T, E, T, F], [F, E, E, T, F, E, T, E, F, T, E, T, F]), ([F, E, E, T, T, F, E, E, F, E, T, T, F], [F, E, E, T, T, F, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2067 (And.intro z_2069 trivial))

theorem z_2071 : le (tf [E, F, E, T, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, F, E, E, T, F] [([E, F, E, T, E, F, T, T, F, E, E, T, F], [F, E, E, T, E, F, T, T, F, E, E, T, F]), ([E, F, E, T, T, F, E, E, F, T, E, T, F], [F, E, E, T, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2068 (And.intro z_2070 trivial))

theorem z_2072 : le (tf [E, F, E, T, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, F, E, T, F] [([E, F, E, T, T, F, E, T, E, F, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2071 trivial)

theorem z_2073 : le (tf [E, F, E, T, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, E, T, F, E, F] [([E, F, E, T, T, F, E, T, E, T, F, E, F], [E, F, E, T, T, F, E, T, F, T, E, E, F]), ([E, F, E, T, T, F, T, E, E, E, F, T, F], [E, F, E, T, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1651 (And.intro z_2072 trivial))

theorem z_2074 : le (tf [F, E, E, F, T, E, E, F, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, T, F, T, E] [([F, E, E, F, E, T, E, F, T, T, F, T, E], [F, E, F, E, E, T, E, F, T, T, F, T, E]), ([F, E, E, F, T, E, E, F, T, T, F, E, T], [F, E, F, E, T, E, E, F, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1660 (And.intro z_1288 trivial))

theorem z_2075 : le (tf [F, E, E, E, T, F, T, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, E, T, F, T, E] [([F, E, E, E, T, F, E, F, T, T, F, T, E], [F, E, E, F, T, E, E, F, T, T, F, T, E]), ([F, E, E, E, T, F, T, F, E, T, F, E, T], [F, E, E, F, T, E, T, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2074 (And.intro z_1290 trivial))

theorem z_2076 : le (tf [F, E, E, E, T, F, T, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, T, E, E, T, F] [([F, E, E, E, T, F, T, F, E, T, E, T, F], [F, E, E, E, T, F, T, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2075 trivial)

theorem z_2077 : le (tf [F, E, E, E, T, F, T, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, E, F, E, T, F] [([F, E, E, E, T, F, T, E, T, F, E, T, F], [F, E, E, E, T, F, T, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2076 trivial)

theorem z_2078 : le (tf [F, F, E, E, E, E, T, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, T, E, F, T, T, F] [([F, F, E, E, E, E, T, E, T, F, T, T, F], [F, F, E, E, E, E, T, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2052 trivial)

theorem z_2079 : le (tf [F, E, F, E, E, E, T, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, F, E, T, F] [([F, E, F, E, E, E, T, T, E, F, T, T, F], [F, F, E, E, E, E, T, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2078 trivial)

theorem z_2080 : le (tf [F, E, F, E, E, T, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, T, E, F, T, T, F] [([F, E, F, E, E, E, T, T, E, F, T, T, F], [F, F, E, E, E, E, T, T, E, F, T, T, F]), ([F, E, F, E, E, T, E, E, T, F, T, T, F], [F, E, F, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2078 (And.intro z_2054 trivial))

theorem z_2081 : le (tf [F, E, E, F, E, T, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, F, E, T, F] [([F, E, E, F, E, E, T, T, T, F, E, T, F], [F, E, F, E, E, E, T, T, T, F, E, T, F]), ([F, E, E, F, E, T, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2079 (And.intro z_2080 trivial))

theorem z_2082 : le (tf [F, E, E, F, E, T, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, E, F, T, F] [([F, E, E, F, E, T, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, T, T, F, E, T, F]), ([F, E, E, F, E, T, T, E, E, T, F, T, F], [F, E, E, F, E, T, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2056 trivial))

theorem z_2083 : le (tf [F, F, E, E, E, E, T, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, E, F, T, T, T, F] [([F, F, E, E, E, E, E, T, F, T, T, T, F], [F, F, E, E, E, E, F, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2059 trivial)

theorem z_2084 : le (tf [F, E, F, E, E, E, T, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, F, E, T, T, F] [([F, E, F, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, T, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2083 trivial)

theorem z_2085 : le (tf [F, E, F, E, E, T, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, F, T, T, T, F] [([F, E, F, E, E, E, T, E, F, T, T, T, F], [F, F, E, E, E, E, T, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2083 trivial)

theorem z_2086 : le (tf [F, E, E, F, E, T, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, F, E, T, T, F] [([F, E, E, F, E, E, T, T, F, E, T, T, F], [F, E, F, E, E, E, T, T, F, E, T, T, F]), ([F, E, E, F, E, T, E, E, F, T, T, T, F], [F, E, F, E, E, T, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2084 (And.intro z_2085 trivial))

theorem z_2087 : le (tf [F, F, E, E, T, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, E, F, T, T, T, F] [([F, F, E, E, E, T, E, E, F, T, T, T, F], [F, F, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2053 trivial)

theorem z_2088 : le (tf [F, E, F, T, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, F, T, T, T, F] [([F, E, F, E, T, E, E, E, F, T, T, T, F], [F, F, E, E, T, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2087 trivial)

theorem z_2089 : le (tf [F, E, E, T, F, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, F, E, T, T, F] [([F, E, E, E, F, T, E, T, F, E, T, T, F], [F, E, E, F, E, T, E, T, F, E, T, T, F]), ([F, E, E, T, F, E, E, E, F, T, T, T, F], [F, E, F, T, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2086 (And.intro z_2088 trivial))

theorem z_2090 : le (tf [F, E, E, T, F, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, F, E, T, F] [([F, E, E, E, F, T, E, T, T, F, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, T, F]), ([F, E, E, T, F, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2089 trivial))

theorem z_2091 : le (tf [F, E, E, T, F, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, T, E, F, T, F] [([F, E, E, E, F, T, T, E, T, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, F, T, F]), ([F, E, E, T, F, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, T, T, F, E, T, F]), ([F, E, E, T, F, E, T, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2082 (And.intro z_2090 (And.intro z_2067 trivial)))

theorem z_2092 : le (tf [F, E, E, T, E, F, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, F, T, F] [([F, E, E, E, T, F, T, T, E, E, F, T, F], [F, E, E, E, T, F, T, T, E, F, E, T, F]), ([F, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2077 (And.intro z_2091 trivial))

theorem z_2093 : le (tf [F, E, E, T, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, T, E, F, T, F] [([F, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F]), ([F, E, E, T, T, F, E, E, E, T, F, T, F], [F, E, E, T, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2091 (And.intro z_2070 trivial))

theorem z_2094 : le (tf [E, F, E, T, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, F, T, F] [([E, F, E, T, E, F, T, T, E, E, F, T, F], [F, E, E, T, E, F, T, T, E, E, F, T, F]), ([E, F, E, T, T, F, E, E, T, E, F, T, F], [F, E, E, T, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2092 (And.intro z_2093 trivial))

theorem z_2095 : le (tf [E, F, E, T, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, F, T, F] [([E, F, E, T, T, E, F, T, E, E, F, T, F], [E, F, E, T, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2094 trivial)

theorem z_2096 : le (tf [E, F, E, T, T, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, T, F, E, F] [([E, F, E, T, T, E, T, F, E, T, F, E, F], [E, F, E, T, T, F, T, E, E, T, F, E, F]), ([E, F, E, T, T, T, E, F, E, E, F, T, F], [E, F, E, T, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2073 (And.intro z_2095 trivial))

theorem z_2097 : le (tf [E, F, E, T, T, T, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, T, F, E, F, E, F] [([E, F, E, T, T, E, T, T, F, E, F, E, F], [E, F, E, T, T, E, T, T, F, F, E, E, F]), ([E, F, E, T, T, T, E, E, F, T, F, E, F], [E, F, E, T, T, T, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2038 (And.intro z_2096 trivial))

theorem z_2098 : le (tf [E, F, E, T, T, T, T, E, E, F, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, T, E, E, F, F, E, F] [([E, F, E, T, T, T, E, T, E, F, F, E, F], [E, F, E, T, T, T, E, T, F, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2097 trivial)

theorem z_2099 : le (tf [E, F, E, T, E, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, T, F, F, E, F, E] [([E, F, E, E, T, T, T, T, F, F, E, F, E], [F, E, E, E, T, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2036 trivial)

theorem z_2100 : le (tf [E, T, F, E, E, T, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, T, F, F, E, F, E] [([E, E, F, T, E, T, T, T, F, F, E, F, E], [E, F, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2099 trivial)

theorem z_2101 : le (tf [E, T, F, E, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, T, F, F, E, E, F] [([E, E, F, T, T, E, T, T, F, F, E, E, F], [E, F, E, T, T, E, T, T, F, F, E, E, F]), ([E, T, F, E, E, T, T, T, F, F, E, E, F], [E, T, F, E, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2038 (And.intro z_2100 trivial))

theorem z_2102 : le (tf [F, E, E, E, F, T, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, F, E, E, T, F] [([F, E, E, E, F, T, T, E, F, T, E, T, F], [F, E, E, F, E, T, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2056 trivial)

theorem z_2103 : le (tf [E, F, E, T, F, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, F, E, E, T, F] [([E, F, E, E, F, T, T, T, F, E, E, T, F], [F, E, E, E, F, T, T, T, F, E, E, T, F]), ([E, F, E, T, F, E, T, E, F, T, E, T, F], [F, E, E, T, F, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2102 (And.intro z_2067 trivial))

theorem z_2104 : le (tf [E, T, F, F, E, E, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, F, T, F, T, E] [([E, T, F, F, E, E, E, T, F, T, F, E, T], [F, T, E, F, E, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1282 trivial)

theorem z_2105 : le (tf [F, F, E, E, E, F, E, T, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, F, E, E, E, F, E, T, T, E, T, T, F] [([F, F, E, E, E, F, E, T, E, T, T, T, F], [F, F, E, E, F, E, E, T, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2050 trivial)

theorem z_2106 : le (tf [F, E, F, E, E, F, T, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, F, T, E, T, E, T, T, F] [([F, E, F, E, E, F, E, T, T, E, T, T, F], [F, F, E, E, E, F, E, T, T, E, T, T, F]), ([F, E, F, E, E, F, T, E, E, T, T, T, F], [F, F, E, E, E, F, T, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2105 (And.intro z_2051 trivial))

theorem z_2107 : le (tf [F, E, E, F, T, F, E, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, F, E, E, T, E, T, T, F] [([F, E, E, F, E, F, T, E, T, E, T, T, F], [F, E, F, E, E, F, T, E, T, E, T, T, F]), ([F, E, E, F, T, F, E, E, E, T, T, T, F], [F, E, F, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2106 (And.intro z_2063 trivial))

theorem z_2108 : le (tf [F, E, T, F, E, F, E, E, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, F, E, E, E, T, T, T, F] [([F, E, E, F, T, F, E, E, E, T, T, T, F], [F, E, F, E, T, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2063 trivial)

theorem z_2109 : le (tf [F, E, T, F, E, E, F, E, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, E, T, E, T, T, F] [([F, E, E, F, T, E, F, E, T, E, T, T, F], [F, E, E, F, T, F, E, E, T, E, T, T, F]), ([F, E, T, F, E, E, F, E, E, T, T, T, F], [F, E, T, F, E, F, E, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2107 (And.intro z_2108 trivial))

theorem z_2110 : le (tf [F, T, F, E, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, F, E, T, T, T, F] [([F, E, F, T, E, E, E, F, E, T, T, T, F], [F, E, F, T, E, E, F, E, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2064 trivial)

theorem z_2111 : le (tf [F, T, E, F, E, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, F, T, E, T, T, F] [([F, E, T, F, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, F, E, T, E, T, T, F]), ([F, T, E, F, E, E, E, F, E, T, T, T, F], [F, T, F, E, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2109 (And.intro z_2110 trivial))

theorem z_2112 : le (tf [E, T, F, F, E, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, F, E, E, T, T, F] [([E, T, F, F, E, E, E, F, T, E, T, T, F], [F, T, E, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2111 trivial)

theorem z_2113 : le (tf [E, T, F, F, E, E, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, F, T, E, T, F] [([E, T, F, F, E, E, E, T, F, T, E, T, F], [E, T, F, F, E, E, E, T, F, T, F, T, E]), ([E, T, F, F, E, E, T, E, F, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2104 (And.intro z_2112 trivial))

theorem z_2114 : le (tf [E, T, F, E, F, E, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, F, E, E, T, F] [([E, E, F, T, F, E, T, T, F, E, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, T, F]), ([E, T, F, E, F, E, T, E, F, T, E, T, F], [E, T, F, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2103 (And.intro z_2113 trivial))

theorem z_2115 : le (tf [F, E, F, E, E, E, T, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, F, T, T, E, T, F] [([F, E, F, E, E, E, T, F, T, E, T, T, F], [F, F, E, E, E, E, T, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2052 trivial)

theorem z_2116 : le (tf [F, E, E, F, E, T, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, F, T, T, E, T, F] [([F, E, E, F, E, E, T, F, T, T, E, T, F], [F, E, F, E, E, E, T, F, T, T, E, T, F]), ([F, E, E, F, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, T, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2115 (And.intro z_2054 trivial))

theorem z_2117 : le (tf [F, E, E, T, F, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, F, T, T, E, T, F] [([F, E, E, E, F, T, E, F, T, T, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, T, F]), ([F, E, E, T, F, E, E, F, T, E, T, T, F], [F, E, E, T, F, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2116 (And.intro z_2065 trivial))

theorem z_2118 : le (tf [F, E, E, T, E, F, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, F, E, T, E, T, F] [([F, E, E, E, T, F, T, F, E, T, E, T, F], [F, E, E, E, T, F, T, F, E, T, F, T, E]), ([F, E, E, T, E, F, E, F, T, T, E, T, F], [F, E, E, T, F, E, E, F, T, T, E, T, F]), ([F, E, E, T, E, F, T, F, E, E, T, T, F], [F, E, E, T, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2075 (And.intro z_2117 (And.intro z_2066 trivial)))

theorem z_2119 : le (tf [E, F, E, T, T, F, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, E, T, E, T, F] [([E, F, E, T, E, F, T, F, E, T, E, T, F], [F, E, E, T, E, F, T, F, E, T, E, T, F]), ([E, F, E, T, T, F, E, F, E, E, T, T, F], [F, E, E, T, T, F, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2118 (And.intro z_2069 trivial))

theorem z_2120 : le (tf [F, E, E, E, F, T, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, F, E, T, E, T, F] [([F, E, E, E, F, T, E, F, T, T, E, T, F], [F, E, E, F, E, T, E, F, T, T, E, T, F]), ([F, E, E, E, F, T, T, F, E, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2116 (And.intro z_2055 trivial))

theorem z_2121 : le (tf [E, F, E, T, F, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, F, E, T, E, T, F] [([E, F, E, E, F, T, T, F, E, T, E, T, F], [F, E, E, E, F, T, T, F, E, T, E, T, F]), ([E, F, E, T, F, E, E, F, T, T, E, T, F], [F, E, E, T, F, E, E, F, T, T, E, T, F]), ([E, F, E, T, F, E, T, F, E, E, T, T, F], [F, E, E, T, F, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2120 (And.intro z_2117 (And.intro z_2066 trivial)))

theorem z_2122 : le (tf [F, E, T, F, E, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, T, T, E, T, F] [([F, E, E, F, T, E, E, F, T, T, E, T, F], [F, E, E, F, T, E, E, F, T, T, F, T, E]), ([F, E, T, F, E, E, E, F, T, E, T, T, F], [F, E, T, F, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2074 (And.intro z_2109 trivial))

theorem z_2123 : le (tf [F, T, E, E, F, E, E, F, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, F, T, T, E, T, F] [([F, E, T, E, F, E, E, F, T, T, E, T, F], [F, E, T, F, E, E, E, F, T, T, E, T, F]), ([F, T, E, E, F, E, E, F, T, E, T, T, F], [F, T, E, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2122 (And.intro z_2111 trivial))

theorem z_2124 : le (tf [E, T, F, E, F, E, T, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, F, E, T, E, T, F] [([E, E, F, T, F, E, T, F, E, T, E, T, F], [E, F, E, T, F, E, T, F, E, T, E, T, F]), ([E, T, F, E, F, E, E, F, T, T, E, T, F], [F, T, E, E, F, E, E, F, T, T, E, T, F]), ([E, T, F, E, F, E, T, F, E, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2121 (And.intro z_2123 (And.intro z_2112 trivial)))

theorem z_2125 : le (tf [E, F, E, T, T, F, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2126 : le (tf [E, T, F, E, T, F, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, F, E, E, E, T, T, F] [([E, E, F, T, T, F, F, E, E, E, T, T, F], [E, F, E, T, T, F, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2125 trivial)

theorem z_2127 : le (tf [E, T, F, E, T, F, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, E, T, E, T, F] [([E, E, F, T, T, F, E, F, E, T, E, T, F], [E, F, E, T, T, F, E, F, E, T, E, T, F]), ([E, T, F, E, E, F, T, F, E, T, E, T, F], [E, T, F, E, F, E, T, F, E, T, E, T, F]), ([E, T, F, E, T, F, E, F, E, E, T, T, F], [E, T, F, E, T, F, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2119 (And.intro z_2124 (And.intro z_2126 trivial)))

theorem z_2128 : le (tf [E, T, F, E, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, F, E, E, T, F] [([E, E, F, T, T, F, E, T, F, E, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, T, F]), ([E, T, F, E, E, F, T, T, F, E, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, T, F]), ([E, T, F, E, T, F, E, E, F, T, E, T, F], [E, T, F, E, T, F, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2071 (And.intro z_2114 (And.intro z_2127 trivial)))

theorem z_2129 : le (tf [E, T, F, E, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, F, E, T, F] [([E, E, F, T, T, F, T, E, E, F, E, T, F], [E, F, E, T, T, F, T, E, E, F, E, T, F]), ([E, T, F, E, T, F, E, T, E, F, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2072 (And.intro z_2128 trivial))

theorem z_2130 : le (tf [E, T, F, E, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, E, T, F, E, F] [([E, E, F, T, T, F, T, E, E, T, F, E, F], [E, F, E, T, T, F, T, E, E, T, F, E, F]), ([E, T, F, E, T, F, E, T, E, T, F, E, F], [E, T, F, E, T, F, E, T, F, T, E, E, F]), ([E, T, F, E, T, F, T, E, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2073 (And.intro z_1671 (And.intro z_2129 trivial)))

theorem z_2131 : le (tf [F, E, E, E, F, T, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, F, T, F] [([F, E, E, E, F, T, T, E, T, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2082 trivial)

theorem z_2132 : le (tf [E, F, E, T, F, E, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, F, T, F] [([E, F, E, E, F, T, T, T, E, E, F, T, F], [F, E, E, E, F, T, T, T, E, E, F, T, F]), ([E, F, E, T, F, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2131 (And.intro z_2091 trivial))

theorem z_2133 : le (tf [F, E, F, E, T, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, F, E, T, T, T, F] [([F, E, F, E, E, T, E, F, E, T, T, T, F], [F, F, E, E, E, T, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2053 trivial)

theorem z_2134 : le (tf [F, E, T, F, E, E, E, F, E, T, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, F, E, T, T, T, F] [([F, E, E, F, T, E, E, F, E, T, T, T, F], [F, E, F, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2133 trivial)

theorem z_2135 : le (tf [F, T, E, F, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, F, T, T, T, F] [([F, E, T, F, E, E, E, E, F, T, T, T, F], [F, E, T, F, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2134 trivial)

theorem z_2136 : le (tf [E, T, F, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, F, E, T, T, F] [([E, T, F, F, E, E, E, E, F, T, T, T, F], [F, T, E, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2135 trivial)

theorem z_2137 : le (tf [E, T, F, F, E, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, F, E, T, F] [([E, T, F, F, E, E, E, T, E, F, T, T, F], [E, T, F, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2136 trivial)

theorem z_2138 : le (tf [E, T, F, F, E, E, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, T, E, F, T, F] [([E, T, F, F, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, T, T, F, E, T, F]), ([E, T, F, F, E, E, T, E, E, T, F, T, F], [E, T, F, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2137 (And.intro z_2113 trivial))

theorem z_2139 : le (tf [E, T, F, E, F, E, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, F, T, F] [([E, E, F, T, F, E, T, T, E, E, F, T, F], [E, F, E, T, F, E, T, T, E, E, F, T, F]), ([E, T, F, E, F, E, T, E, T, E, F, T, F], [E, T, F, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2132 (And.intro z_2138 trivial))

theorem z_2140 : le (tf [F, E, E, F, E, T, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, E, F, T, T, F] [([F, E, E, F, E, T, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2080 trivial)

theorem z_2141 : le (tf [F, E, E, T, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, E, F, T, T, F] [([F, E, E, E, F, T, T, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, F, T, T, F]), ([F, E, E, T, F, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2140 (And.intro z_2089 trivial))

theorem z_2142 : le (tf [F, E, E, T, E, F, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, F, E, T, F] [([F, E, E, E, T, F, T, E, T, F, E, T, F], [F, E, E, E, T, F, T, F, T, E, E, T, F]), ([F, E, E, T, E, F, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, T, T, F, E, T, F]), ([F, E, E, T, E, F, T, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2076 (And.intro z_2090 (And.intro z_2141 trivial)))

theorem z_2143 : le (tf [F, E, E, T, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, E, F, T, T, F] [([F, E, E, T, E, F, T, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2141 trivial)

theorem z_2144 : le (tf [E, F, E, T, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, F, E, T, F] [([E, F, E, T, E, F, T, E, T, F, E, T, F], [F, E, E, T, E, F, T, E, T, F, E, T, F]), ([E, F, E, T, T, F, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2142 (And.intro z_2143 trivial))

theorem z_2145 : le (tf [F, E, E, E, F, T, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, F, E, T, F] [([F, E, E, E, F, T, E, T, T, F, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, T, F]), ([F, E, E, E, F, T, T, E, E, F, T, T, F], [F, E, E, F, E, T, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2140 trivial))

theorem z_2146 : le (tf [E, F, E, T, F, E, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, F, E, T, F] [([E, F, E, E, F, T, T, E, T, F, E, T, F], [F, E, E, E, F, T, T, E, T, F, E, T, F]), ([E, F, E, T, F, E, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, T, T, F, E, T, F]), ([E, F, E, T, F, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2145 (And.intro z_2090 (And.intro z_2141 trivial)))

theorem z_2147 : le (tf [E, T, F, F, E, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, E, F, T, T, F] [([E, T, F, F, E, E, E, T, E, F, T, T, F], [E, T, F, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2136 trivial)

theorem z_2148 : le (tf [E, T, F, E, F, E, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, F, E, T, F] [([E, E, F, T, F, E, T, E, T, F, E, T, F], [E, F, E, T, F, E, T, E, T, F, E, T, F]), ([E, T, F, E, F, E, E, T, T, F, E, T, F], [E, T, F, F, E, E, E, T, T, F, E, T, F]), ([E, T, F, E, F, E, T, E, E, F, T, T, F], [E, T, F, F, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2146 (And.intro z_2137 (And.intro z_2147 trivial)))

theorem z_2149 : le (tf [E, T, F, F, E, T, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, F, E, T, T, F] [([E, T, F, F, E, E, T, E, F, E, T, T, F], [E, T, F, F, E, E, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2112 trivial)

theorem z_2150 : le (tf [E, T, F, F, T, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, T, E, E, E, E, F, T, T, F] [([E, T, F, F, E, T, E, E, E, F, T, T, F], [E, T, F, F, E, T, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2149 trivial)

theorem z_2151 : le (tf [E, T, F, E, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, F, E, T, F] [([E, E, F, T, T, F, E, E, T, F, E, T, F], [E, F, E, T, T, F, E, E, T, F, E, T, F]), ([E, T, F, E, E, F, T, E, T, F, E, T, F], [E, T, F, E, F, E, T, E, T, F, E, T, F]), ([E, T, F, E, T, F, E, E, E, F, T, T, F], [E, T, F, F, T, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2144 (And.intro z_2148 (And.intro z_2150 trivial)))

theorem z_2152 : le (tf [E, T, F, E, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, F, T, F] [([E, E, F, T, T, F, E, T, E, E, F, T, F], [E, F, E, T, T, F, E, T, E, E, F, T, F]), ([E, T, F, E, E, F, T, T, E, E, F, T, F], [E, T, F, E, F, E, T, T, E, E, F, T, F]), ([E, T, F, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2094 (And.intro z_2139 (And.intro z_2151 trivial)))

theorem z_2153 : le (tf [E, T, F, E, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, F, T, F] [([E, E, F, T, T, T, F, E, E, E, F, T, F], [E, F, E, T, T, T, F, E, E, E, F, T, F]), ([E, T, F, E, T, E, F, T, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2095 (And.intro z_2152 trivial))

theorem z_2154 : le (tf [E, T, F, E, T, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, T, F, E, F] [([E, E, F, T, T, T, E, F, E, T, F, E, F], [E, F, E, T, T, T, E, F, E, T, F, E, F]), ([E, T, F, E, T, E, T, F, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, T, F, E, F]), ([E, T, F, E, T, T, E, F, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2096 (And.intro z_2130 (And.intro z_2153 trivial)))

theorem z_2155 : le (tf [E, T, F, E, T, T, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, T, F, E, F, E, F] [([E, E, F, T, T, T, E, T, F, E, F, E, F], [E, F, E, T, T, T, E, T, F, E, F, E, F]), ([E, T, F, E, T, E, T, T, F, E, F, E, F], [E, T, F, E, T, E, T, T, F, F, E, E, F]), ([E, T, F, E, T, T, E, E, F, T, F, E, F], [E, T, F, E, T, T, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2097 (And.intro z_2101 (And.intro z_2154 trivial)))

theorem z_2156 : le (tf [E, T, F, E, T, T, T, E, E, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, T, E, E, F, F, E, F] [([E, E, F, T, T, T, T, E, E, F, F, E, F], [E, F, E, T, T, T, T, E, E, F, F, E, F]), ([E, T, F, E, T, T, E, T, E, F, F, E, F], [E, T, F, E, T, T, E, T, F, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2098 (And.intro z_2155 trivial))

theorem z_2157 : le (tf [E, T, T, F, E, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, T, F, F, E, E, F] [([E, T, E, F, T, E, T, T, F, F, E, E, F], [E, T, F, E, T, E, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2101 trivial)

theorem z_2158 : le (tf [E, T, T, F, E, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, E, T, F, E, F] [([E, T, E, F, T, F, T, E, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, T, F, E, F]), ([E, T, T, F, E, F, E, T, E, T, F, E, F], [E, T, T, F, F, E, E, T, E, T, F, E, F]), ([E, T, T, F, E, F, T, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2130 (And.intro z_1679 (And.intro z_1700 trivial)))

theorem z_2159 : le (tf [E, T, T, F, F, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, F, T, E, T, F] [([E, T, T, F, F, E, E, E, F, E, T, T, F], [E, T, T, F, F, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1703 trivial)

theorem z_2160 : le (tf [E, T, T, F, F, E, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, E, F, T, F] [([E, T, T, F, F, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2159 trivial)

theorem z_2161 : le (tf [E, T, T, F, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, E, E, F, T, F] [([E, T, E, F, T, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, T, F]), ([E, T, T, F, E, F, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2152 (And.intro z_2160 trivial))

theorem z_2162 : le (tf [E, T, T, F, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, E, E, F, T, F] [([E, T, E, F, T, T, F, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, T, F]), ([E, T, T, F, E, E, F, T, E, E, F, T, F], [E, T, T, F, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2153 (And.intro z_2161 trivial))

theorem z_2163 : le (tf [E, T, T, F, E, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, F, E, T, F, E, F] [([E, T, E, F, T, T, E, F, E, T, F, E, F], [E, T, F, E, T, T, E, F, E, T, F, E, F]), ([E, T, T, F, E, E, T, F, E, T, F, E, F], [E, T, T, F, E, F, T, E, E, T, F, E, F]), ([E, T, T, F, E, T, E, F, E, E, F, T, F], [E, T, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2154 (And.intro z_2158 (And.intro z_2162 trivial)))

theorem z_2164 : le (tf [E, T, T, F, E, T, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, T, F, E, F, E, F] [([E, T, E, F, T, T, E, T, F, E, F, E, F], [E, T, F, E, T, T, E, T, F, E, F, E, F]), ([E, T, T, F, E, E, T, T, F, E, F, E, F], [E, T, T, F, E, E, T, T, F, F, E, E, F]), ([E, T, T, F, E, T, E, E, F, T, F, E, F], [E, T, T, F, E, T, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2155 (And.intro z_2157 (And.intro z_2163 trivial)))

theorem z_2165 : le (tf [E, T, T, F, E, T, T, E, E, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, T, E, E, F, F, E, F] [([E, T, E, F, T, T, T, E, E, F, F, E, F], [E, T, F, E, T, T, T, E, E, F, F, E, F]), ([E, T, T, F, E, T, E, T, E, F, F, E, F], [E, T, T, F, E, T, E, T, F, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2156 (And.intro z_2164 trivial))

theorem z_2166 : le (tf [E, T, T, T, F, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, F, E, E, E, F, T, F] [([E, T, T, E, F, T, F, E, E, E, F, T, F], [E, T, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2162 trivial)

theorem z_2167 : le (tf [E, T, T, T, F, E, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, F, E, T, F, E, F] [([E, T, T, E, F, T, E, F, E, T, F, E, F], [E, T, T, F, E, T, E, F, E, T, F, E, F]), ([E, T, T, T, F, E, E, F, E, E, F, T, F], [E, T, T, T, F, E, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2163 (And.intro z_2166 trivial))

theorem z_2168 : le (tf [E, T, T, T, F, E, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, E, T, F, E, F, E, F] [([E, T, T, E, F, T, E, T, F, E, F, E, F], [E, T, T, F, E, T, E, T, F, E, F, E, F]), ([E, T, T, T, F, E, E, E, F, T, F, E, F], [E, T, T, T, F, E, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_2167 trivial))

theorem z_2169 : le (tf [E, T, T, T, F, E, T, E, E, F, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, E, T, E, E, F, F, E, F] [([E, T, T, E, F, T, T, E, E, F, F, E, F], [E, T, T, F, E, T, T, E, E, F, F, E, F]), ([E, T, T, T, F, E, E, T, E, F, F, E, F], [E, T, T, T, F, E, E, T, F, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2165 (And.intro z_2168 trivial))

theorem z_2170 : le (tf [E, T, F, T, E, T, F, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, F, T, E, E, F, E, F] [([E, T, F, E, T, T, F, T, E, E, F, E, F], [E, T, F, E, T, T, F, T, E, F, E, E, F]), ([E, T, F, T, E, T, F, E, T, E, F, E, F], [E, T, F, T, E, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1686 (And.intro z_1920 trivial))

theorem z_2171 : le (tf [E, T, F, T, E, T, T, E, F, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, T, E, F, E, F, E, F] [([E, T, F, E, T, T, T, E, F, E, F, E, F], [E, T, F, E, T, T, T, F, E, E, F, E, F]), ([E, T, F, T, E, T, E, T, F, E, F, E, F], [E, T, F, T, E, T, F, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1675 (And.intro z_2170 trivial))

theorem z_2172 : le (tf [T, E, E, T, F, T, F, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, F, T, E, E, F, E, F] [([E, T, E, T, F, T, F, T, E, E, F, E, F], [E, T, F, T, E, T, F, T, E, E, F, E, F]), ([T, E, E, T, F, T, F, E, T, E, F, E, F], [T, E, E, T, F, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2170 (And.intro z_1980 trivial))

theorem z_2173 : le (tf [T, E, E, T, F, T, T, E, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, T, T, E, F, E, F, E, F] [([E, T, E, T, F, T, T, E, F, E, F, E, F], [E, T, F, T, E, T, T, E, F, E, F, E, F]), ([T, E, E, T, F, T, E, T, F, E, F, E, F], [T, E, E, T, F, T, F, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2171 (And.intro z_2172 trivial))

theorem z_2174 : le (tf [T, E, F, E, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, T, F, F, E, E, F] [([E, T, F, E, E, T, T, T, F, F, E, E, F], [E, T, F, E, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2100 trivial)

theorem z_2175 : le (tf [T, E, E, F, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, T, F, F, E, E, F] [([E, T, E, F, T, E, T, T, F, F, E, E, F], [E, T, F, E, T, E, T, T, F, F, E, E, F]), ([T, E, E, F, E, T, T, T, F, F, E, E, F], [T, E, F, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2101 (And.intro z_2174 trivial))

theorem z_2176 : le (tf [F, F, E, E, T, E, E, E, F, T, F, T, T]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, E, F, T, F, T, T] [([F, F, E, E, E, T, E, E, F, T, F, T, T], [F, F, E, E, E, T, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1240 trivial)

theorem z_2177 : le (tf [F, E, F, E, T, E, E, T, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, T, F, E, F, T, T] [([F, E, F, E, E, T, E, T, F, E, F, T, T], [F, F, E, E, E, T, E, T, F, E, F, T, T]), ([F, E, F, E, T, E, E, E, F, T, F, T, T], [F, F, E, E, T, E, E, E, F, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1241 (And.intro z_2176 trivial))

theorem z_2178 : le (tf [F, F, T, E, E, E, E, E, F, T, F, T, T]) zero :=
  le_zero_of_pairs [F, F, T, E, E, E, E, E, F, T, F, T, T] [([F, F, E, T, E, E, E, E, F, T, F, T, T], [F, F, E, T, E, E, E, F, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1246 trivial)

theorem z_2179 : le (tf [F, E, T, F, E, E, E, T, F, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, T, F, E, F, T, T] [([F, E, E, F, T, E, E, T, F, E, F, T, T], [F, E, F, E, T, E, E, T, F, E, F, T, T]), ([F, E, T, F, E, E, E, E, F, T, F, T, T], [F, F, T, E, E, E, E, E, F, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2177 (And.intro z_2178 trivial))

theorem z_2180 : le (tf [F, E, T, E, F, E, E, T, F, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, F, T, F, E, T] [([F, E, E, T, F, E, E, T, F, T, F, E, T], [F, E, F, T, E, E, E, T, F, T, F, E, T]), ([F, E, T, E, F, E, E, T, F, E, F, T, T], [F, E, T, F, E, E, E, T, F, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1248 (And.intro z_2179 trivial))

theorem z_2181 : le (tf [F, E, T, E, E, F, E, T, F, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, F, T, F, T, E] [([F, E, E, T, E, F, E, T, F, T, F, T, E], [F, E, E, T, F, E, E, T, F, T, F, T, E]), ([F, E, T, E, E, F, E, T, F, T, F, E, T], [F, E, T, E, F, E, E, T, F, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2057 (And.intro z_2180 trivial))

theorem z_2182 : le (tf [F, E, T, E, F, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, F, T, E, T, T, F] [([F, E, E, T, F, E, E, F, T, E, T, T, F], [F, E, E, T, F, E, F, E, T, E, T, T, F]), ([F, E, T, E, F, E, E, F, E, T, T, T, F], [F, E, T, F, E, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2065 (And.intro z_2134 trivial))

theorem z_2183 : le (tf [F, E, T, E, E, F, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, F, E, E, T, T, F] [([F, E, E, T, E, F, T, F, E, E, T, T, F], [F, E, E, T, F, E, T, F, E, E, T, T, F]), ([F, E, T, E, E, F, E, F, T, E, T, T, F], [F, E, T, E, F, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2066 (And.intro z_2182 trivial))

theorem z_2184 : le (tf [F, E, T, E, E, F, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, F, T, E, T, F] [([F, E, E, T, E, F, T, E, F, T, E, T, F], [F, E, E, T, F, E, T, E, F, T, E, T, F]), ([F, E, T, E, E, F, E, T, F, T, E, T, F], [F, E, T, E, E, F, E, T, F, T, F, T, E]), ([F, E, T, E, E, F, T, E, F, E, T, T, F], [F, E, T, E, E, F, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2067 (And.intro z_2181 (And.intro z_2183 trivial)))

theorem z_2185 : le (tf [F, F, E, E, E, E, F, T, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, F, T, T, T, F, E, T] [([F, F, E, E, E, E, F, T, T, E, F, T, T], [F, F, E, E, E, F, E, T, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1226 trivial)

theorem z_2186 : le (tf [F, E, F, E, E, E, F, T, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, F, T, T, T, F, T, E] [([F, E, F, E, E, E, F, T, T, T, F, E, T], [F, F, E, E, E, E, F, T, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2185 trivial)

theorem z_2187 : le (tf [F, E, F, E, E, T, F, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, E, T, T, F, E, T] [([F, E, F, E, E, E, F, T, T, T, F, E, T], [F, F, E, E, E, E, F, T, T, T, F, E, T]), ([F, E, F, E, E, T, F, E, T, E, F, T, T], [F, F, E, E, E, T, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2185 (And.intro z_1228 trivial))

theorem z_2188 : le (tf [F, E, E, F, E, T, F, E, T, T, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, E, T, T, F, T, E] [([F, E, E, F, E, E, F, T, T, T, F, T, E], [F, E, F, E, E, E, F, T, T, T, F, T, E]), ([F, E, E, F, E, T, F, E, T, T, F, E, T], [F, E, F, E, E, T, F, E, T, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2186 (And.intro z_2187 trivial))

theorem z_2189 : le (tf [F, E, F, E, E, T, F, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, F, T, E, E, F, T, T] [([F, E, F, E, E, T, F, E, T, E, F, T, T], [F, F, E, E, E, T, F, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1228 trivial)

theorem z_2190 : le (tf [F, E, E, F, E, T, F, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, F, T, E, T, F, E, T] [([F, E, E, F, E, T, F, E, T, T, F, E, T], [F, E, F, E, E, T, F, E, T, T, F, E, T]), ([F, E, E, F, E, T, F, T, E, E, F, T, T], [F, E, F, E, E, T, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2187 (And.intro z_2189 trivial))

theorem z_2191 : le (tf [E, F, E, F, E, T, F, T, E, T, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, F, E, T, F, T, E, T, F, T, E] [([E, F, E, F, E, T, F, E, T, T, F, T, E], [F, E, E, F, E, T, F, E, T, T, F, T, E]), ([E, F, E, F, E, T, F, T, E, T, F, E, T], [F, E, E, F, E, T, F, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2188 (And.intro z_2190 trivial))

theorem z_2192 : le (tf [F, E, E, F, T, E, F, E, T, T, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, F, E, T, T, E, T, F] [([F, E, E, F, E, T, F, E, T, T, E, T, F], [F, E, E, F, E, T, F, E, T, T, F, T, E]), ([F, E, E, F, T, E, F, E, T, E, T, T, F], [F, E, E, F, T, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2188 (And.intro z_2107 trivial))

theorem z_2193 : le (tf [F, E, E, F, E, F, T, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, F, T, T, E, E, T, T, F] [([F, E, E, F, E, F, T, E, T, E, T, T, F], [F, E, F, E, E, F, T, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2106 trivial)

theorem z_2194 : le (tf [E, F, E, F, T, F, E, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, F, E, T, E, E, T, T, F] [([E, F, E, F, E, F, T, T, E, E, T, T, F], [F, E, E, F, E, F, T, T, E, E, T, T, F]), ([E, F, E, F, T, F, E, E, T, E, T, T, F], [F, E, E, F, T, F, E, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2193 (And.intro z_2107 trivial))

theorem z_2195 : le (tf [E, F, E, F, T, E, F, T, E, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, F, T, E, T, E, T, F] [([E, F, E, F, E, T, F, T, E, T, E, T, F], [E, F, E, F, E, T, F, T, E, T, F, T, E]), ([E, F, E, F, T, E, F, E, T, T, E, T, F], [F, E, E, F, T, E, F, E, T, T, E, T, F]), ([E, F, E, F, T, E, F, T, E, E, T, T, F], [E, F, E, F, T, F, E, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2191 (And.intro z_2192 (And.intro z_2194 trivial)))

theorem z_2196 : le (tf [E, F, T, F, E, E, F, T, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, F, T, E, E, T, T, F] [([E, F, E, F, T, E, F, T, E, E, T, T, F], [E, F, E, F, T, F, E, T, E, E, T, T, F]), ([E, F, T, F, E, E, F, E, T, E, T, T, F], [F, E, T, F, E, E, F, E, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2194 (And.intro z_2109 trivial))

theorem z_2197 : le (tf [E, F, T, F, E, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, F, T, E, T, F] [([E, F, E, F, T, E, E, T, F, T, E, T, F], [E, F, E, F, T, E, F, T, E, T, E, T, F]), ([E, F, T, F, E, E, E, T, F, E, T, T, F], [E, F, T, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2195 (And.intro z_2196 trivial))

theorem z_2198 : le (tf [T, F, F, E, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, E, F, T, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2199 : le (tf [T, F, E, F, E, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, F, E, T, T, F] [([E, F, T, F, E, E, E, T, F, E, T, T, F], [E, F, T, F, E, E, F, T, E, E, T, T, F]), ([T, F, E, F, E, E, E, E, F, T, T, T, F], [T, F, F, E, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2196 (And.intro z_2198 trivial))

theorem z_2200 : le (tf [T, F, E, E, F, E, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, T, E, T, F] [([E, F, T, E, F, E, E, T, F, T, E, T, F], [E, F, T, F, E, E, E, T, F, T, E, T, F]), ([T, F, E, E, F, E, E, T, F, E, T, T, F], [T, F, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2197 (And.intro z_2199 trivial))

theorem z_2201 : le (tf [F, E, E, F, T, E, E, F, T, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, F, T, E, T, T, F] [([F, E, E, F, E, T, E, F, T, E, T, T, F], [F, E, F, E, E, T, E, F, T, E, T, T, F]), ([F, E, E, F, T, E, E, F, E, T, T, T, F], [F, E, F, E, T, E, E, F, E, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2054 (And.intro z_2133 trivial))

theorem z_2202 : le (tf [E, F, E, F, T, E, T, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, T, F, E, E, T, T, F] [([E, F, E, F, E, T, T, F, E, E, T, T, F], [F, E, E, F, E, T, T, F, E, E, T, T, F]), ([E, F, E, F, T, E, E, F, T, E, T, T, F], [F, E, E, F, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2055 (And.intro z_2201 trivial))

theorem z_2203 : le (tf [E, F, T, F, E, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, T, E, F, E, T, T, F] [([E, F, E, F, T, E, T, E, F, E, T, T, F], [E, F, E, F, T, E, T, F, E, E, T, T, F]), ([E, F, T, F, E, E, E, T, F, E, T, T, F], [E, F, T, F, E, E, F, T, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2202 (And.intro z_2196 trivial))

theorem z_2204 : le (tf [T, F, E, E, F, E, T, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, F, E, T, T, F] [([E, F, T, E, F, E, T, E, F, E, T, T, F], [E, F, T, F, E, E, T, E, F, E, T, T, F]), ([T, F, E, E, F, E, E, T, F, E, T, T, F], [T, F, E, F, E, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2203 (And.intro z_2199 trivial))

theorem z_2205 : le (tf [T, F, E, E, E, F, T, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, F, T, E, T, F] [([E, F, T, E, E, F, T, E, F, T, E, T, F], [F, E, T, E, E, F, T, E, F, T, E, T, F]), ([T, F, E, E, E, F, E, T, F, T, E, T, F], [T, F, E, E, F, E, E, T, F, T, E, T, F]), ([T, F, E, E, E, F, T, E, F, E, T, T, F], [T, F, E, E, F, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2184 (And.intro z_2200 (And.intro z_2204 trivial)))

theorem z_2206 : le (tf [T, E, F, E, E, F, T, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, F, E, E, T, F] [([E, T, F, E, E, F, T, T, F, E, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, T, F]), ([T, E, F, E, E, F, T, E, F, T, E, T, F], [T, F, E, E, E, F, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2114 (And.intro z_2205 trivial))

theorem z_2207 : le (tf [F, E, T, E, T, F, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, F, E, T, T, F] [([F, E, E, T, T, F, E, E, F, E, T, T, F], [F, E, E, T, T, F, E, F, E, E, T, T, F]), ([F, E, T, E, E, F, T, E, F, E, T, T, F], [F, E, T, E, E, F, T, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2069 (And.intro z_2183 trivial))

theorem z_2208 : le (tf [T, F, E, E, T, F, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, F, E, T, T, F] [([E, F, T, E, T, F, E, E, F, E, T, T, F], [F, E, T, E, T, F, E, E, F, E, T, T, F]), ([T, F, E, E, E, F, T, E, F, E, T, T, F], [T, F, E, E, F, E, T, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2207 (And.intro z_2204 trivial))

theorem z_2209 : le (tf [T, E, F, E, T, F, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, F, T, E, T, F] [([E, T, F, E, T, F, E, E, F, T, E, T, F], [E, T, F, E, T, F, E, F, E, T, E, T, F]), ([T, E, F, E, E, F, T, E, F, T, E, T, F], [T, F, E, E, E, F, T, E, F, T, E, T, F]), ([T, E, F, E, T, F, E, E, F, E, T, T, F], [T, F, E, E, T, F, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2127 (And.intro z_2205 (And.intro z_2208 trivial)))

theorem z_2210 : le (tf [T, E, E, F, T, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, F, E, E, T, F] [([E, T, E, F, T, F, E, T, F, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, T, F]), ([T, E, E, F, E, F, T, T, F, E, E, T, F], [T, E, F, E, E, F, T, T, F, E, E, T, F]), ([T, E, E, F, T, F, E, E, F, T, E, T, F], [T, E, F, E, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2128 (And.intro z_2206 (And.intro z_2209 trivial)))

theorem z_2211 : le (tf [T, E, E, F, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, F, E, T, F] [([E, T, E, F, T, F, T, E, E, F, E, T, F], [E, T, F, E, T, F, T, E, E, F, E, T, F]), ([T, E, E, F, T, F, E, T, E, F, E, T, F], [T, E, E, F, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2129 (And.intro z_2210 trivial))

theorem z_2212 : le (tf [T, E, E, F, T, F, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, E, T, F, E, F] [([E, T, E, F, T, F, T, E, E, T, F, E, F], [E, T, F, E, T, F, T, E, E, T, F, E, F]), ([T, E, E, F, T, F, E, T, E, T, F, E, F], [T, E, E, F, T, F, E, T, F, T, E, E, F]), ([T, E, E, F, T, F, T, E, E, E, F, T, F], [T, E, E, F, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2130 (And.intro z_1692 (And.intro z_2211 trivial)))

theorem z_2213 : le (tf [F, E, T, E, F, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, E, F, T, T, F] [([F, E, E, T, F, E, E, T, E, F, T, T, F], [F, E, E, T, F, E, E, T, F, E, T, T, F]), ([F, E, T, E, F, E, E, E, T, F, T, T, F], [F, E, T, E, F, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2089 (And.intro z_2182 trivial))

theorem z_2214 : le (tf [F, E, T, E, E, F, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, F, E, T, F] [([F, E, E, T, E, F, E, T, T, F, E, T, F], [F, E, E, T, F, E, E, T, T, F, E, T, F]), ([F, E, T, E, E, F, E, T, E, F, T, T, F], [F, E, T, E, F, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2090 (And.intro z_2213 trivial))

theorem z_2215 : le (tf [F, E, T, E, E, F, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, E, F, T, F] [([F, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F]), ([F, E, T, E, E, F, E, T, T, E, F, T, F], [F, E, T, E, E, F, E, T, T, F, E, T, F]), ([F, E, T, E, E, F, T, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2091 (And.intro z_2214 (And.intro z_2184 trivial)))

theorem z_2216 : le (tf [F, E, E, F, T, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, E, F, T, T, F] [([F, E, E, F, E, T, E, T, E, F, T, T, F], [F, E, F, E, E, T, E, T, E, F, T, T, F]), ([F, E, E, F, T, E, E, E, T, F, T, T, F], [F, E, E, F, T, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2080 (And.intro z_2201 trivial))

theorem z_2217 : le (tf [E, F, E, F, T, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, F, T, E, E, T, T, F, E, T, F] [([E, F, E, F, E, T, E, T, T, F, E, T, F], [F, E, E, F, E, T, E, T, T, F, E, T, F]), ([E, F, E, F, T, E, E, T, E, F, T, T, F], [F, E, E, F, T, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2081 (And.intro z_2216 trivial))

theorem z_2218 : le (tf [E, F, T, F, E, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, T, E, F, T, F] [([E, F, E, F, T, E, E, T, T, E, F, T, F], [E, F, E, F, T, E, E, T, T, F, E, T, F]), ([E, F, T, F, E, E, E, T, E, T, F, T, F], [E, F, T, F, E, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2217 (And.intro z_2197 trivial))

theorem z_2219 : le (tf [T, F, E, E, F, E, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, E, F, T, F] [([E, F, T, E, F, E, E, T, T, E, F, T, F], [E, F, T, F, E, E, E, T, T, E, F, T, F]), ([T, F, E, E, F, E, E, T, E, T, F, T, F], [T, F, E, E, F, E, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2218 (And.intro z_2200 trivial))

theorem z_2220 : le (tf [T, F, E, E, E, F, T, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, E, F, T, F] [([E, F, T, E, E, F, T, E, T, E, F, T, F], [F, E, T, E, E, F, T, E, T, E, F, T, F]), ([T, F, E, E, E, F, E, T, T, E, F, T, F], [T, F, E, E, F, E, E, T, T, E, F, T, F]), ([T, F, E, E, E, F, T, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2215 (And.intro z_2219 (And.intro z_2205 trivial)))

theorem z_2221 : le (tf [T, E, F, E, E, F, T, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, E, E, F, T, F] [([E, T, F, E, E, F, T, T, E, E, F, T, F], [E, T, F, E, F, E, T, T, E, E, F, T, F]), ([T, E, F, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2139 (And.intro z_2220 trivial))

theorem z_2222 : le (tf [T, E, F, E, T, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, E, F, T, F] [([E, T, F, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, T, F, E, T, F]), ([T, E, F, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, F, T, F]), ([T, E, F, E, T, F, E, E, E, T, F, T, F], [T, E, F, E, T, F, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2151 (And.intro z_2220 (And.intro z_2209 trivial)))

theorem z_2223 : le (tf [T, E, E, F, T, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, E, F, T, F] [([E, T, E, F, T, F, E, T, E, E, F, T, F], [E, T, F, E, T, F, E, T, E, E, F, T, F]), ([T, E, E, F, E, F, T, T, E, E, F, T, F], [T, E, F, E, E, F, T, T, E, E, F, T, F]), ([T, E, E, F, T, F, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2152 (And.intro z_2221 (And.intro z_2222 trivial)))

theorem z_2224 : le (tf [T, E, E, F, T, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, E, F, T, F] [([E, T, E, F, T, T, F, E, E, E, F, T, F], [E, T, F, E, T, T, F, E, E, E, F, T, F]), ([T, E, E, F, T, E, F, T, E, E, F, T, F], [T, E, E, F, T, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2153 (And.intro z_2223 trivial))

theorem z_2225 : le (tf [T, E, E, F, T, T, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, F, E, T, F, E, F] [([E, T, E, F, T, T, E, F, E, T, F, E, F], [E, T, F, E, T, T, E, F, E, T, F, E, F]), ([T, E, E, F, T, E, T, F, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, T, F, E, F]), ([T, E, E, F, T, T, E, F, E, E, F, T, F], [T, E, E, F, T, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2154 (And.intro z_2212 (And.intro z_2224 trivial)))

theorem z_2226 : le (tf [T, E, E, F, T, T, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, T, F, E, F, E, F] [([E, T, E, F, T, T, E, T, F, E, F, E, F], [E, T, F, E, T, T, E, T, F, E, F, E, F]), ([T, E, E, F, T, E, T, T, F, E, F, E, F], [T, E, E, F, T, E, T, T, F, F, E, E, F]), ([T, E, E, F, T, T, E, E, F, T, F, E, F], [T, E, E, F, T, T, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2155 (And.intro z_2175 (And.intro z_2225 trivial)))

theorem z_2227 : le (tf [F, E, E, F, T, E, E, T, T, T, F, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, T, T, F, F, E] [([F, E, E, F, E, T, E, T, T, T, F, F, E], [F, E, F, E, E, T, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1657 trivial)

theorem z_2228 : le (tf [F, E, E, E, T, F, T, E, T, T, F, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, E, T, T, F, F, E] [([F, E, E, E, T, F, E, T, T, T, F, F, E], [F, E, E, F, T, E, E, T, T, T, F, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2227 trivial)

theorem z_2229 : le (tf [F, E, F, E, E, E, T, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, T, F, E, F] [([F, E, F, E, E, E, T, T, T, E, F, T, F], [F, E, F, E, E, E, T, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2079 trivial)

theorem z_2230 : le (tf [F, E, E, F, E, T, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, T, F, E, F] [([F, E, E, F, E, E, T, T, T, T, F, E, F], [F, E, F, E, E, E, T, T, T, T, F, E, F]), ([F, E, E, F, E, T, E, T, T, E, F, T, F], [F, E, E, F, E, T, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2229 (And.intro z_2081 trivial))

theorem z_2231 : le (tf [F, E, E, T, F, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, T, F, E, F] [([F, E, E, E, F, T, E, T, T, T, F, E, F], [F, E, E, F, E, T, E, T, T, T, F, E, F]), ([F, E, E, T, F, E, E, T, T, E, F, T, F], [F, E, E, T, F, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2230 (And.intro z_2090 trivial))

theorem z_2232 : le (tf [F, E, E, T, E, F, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, T, F, E, F] [([F, E, E, E, T, F, T, E, T, T, F, E, F], [F, E, E, E, T, F, T, E, T, T, F, F, E]), ([F, E, E, T, E, F, E, T, T, T, F, E, F], [F, E, E, T, F, E, E, T, T, T, F, E, F]), ([F, E, E, T, E, F, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2228 (And.intro z_2231 (And.intro z_2091 trivial)))

theorem z_2233 : le (tf [E, F, E, T, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, T, F, E, F] [([E, F, E, T, E, F, T, E, T, T, F, E, F], [F, E, E, T, E, F, T, E, T, T, F, E, F]), ([E, F, E, T, T, F, E, E, T, E, F, T, F], [F, E, E, T, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2232 (And.intro z_2093 trivial))

theorem z_2234 : le (tf [F, E, E, E, F, T, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, T, F, E, F] [([F, E, E, E, F, T, E, T, T, T, F, E, F], [F, E, E, F, E, T, E, T, T, T, F, E, F]), ([F, E, E, E, F, T, T, E, T, E, F, T, F], [F, E, E, F, E, T, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2230 (And.intro z_2082 trivial))

theorem z_2235 : le (tf [E, F, E, T, F, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, T, F, E, F] [([E, F, E, E, F, T, T, E, T, T, F, E, F], [F, E, E, E, F, T, T, E, T, T, F, E, F]), ([E, F, E, T, F, E, E, T, T, T, F, E, F], [F, E, E, T, F, E, E, T, T, T, F, E, F]), ([E, F, E, T, F, E, T, E, T, E, F, T, F], [F, E, E, T, F, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2234 (And.intro z_2231 (And.intro z_2091 trivial)))

theorem z_2236 : le (tf [E, T, F, F, E, E, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, T, F, E, F] [([E, T, F, F, E, E, E, T, T, E, F, T, F], [E, T, F, F, E, E, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2137 trivial)

theorem z_2237 : le (tf [E, T, F, E, F, E, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, T, F, E, F] [([E, E, F, T, F, E, T, E, T, T, F, E, F], [E, F, E, T, F, E, T, E, T, T, F, E, F]), ([E, T, F, E, F, E, E, T, T, T, F, E, F], [E, T, F, F, E, E, E, T, T, T, F, E, F]), ([E, T, F, E, F, E, T, E, T, E, F, T, F], [E, T, F, F, E, E, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2235 (And.intro z_2236 (And.intro z_2138 trivial)))

theorem z_2238 : le (tf [E, T, F, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, T, F, E, F] [([E, E, F, T, T, F, E, E, T, T, F, E, F], [E, F, E, T, T, F, E, E, T, T, F, E, F]), ([E, T, F, E, E, F, T, E, T, T, F, E, F], [E, T, F, E, F, E, T, E, T, T, F, E, F]), ([E, T, F, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2233 (And.intro z_2237 (And.intro z_2151 trivial)))

theorem z_2239 : le (tf [E, T, T, F, E, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, T, T, F, E, F] [([E, T, E, F, T, F, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F]), ([E, T, T, F, E, F, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2238 (And.intro z_2160 trivial))

theorem z_2240 : le (tf [F, E, T, E, E, F, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, T, F, E, F] [([F, E, E, T, E, F, E, T, T, T, F, E, F], [F, E, E, T, F, E, E, T, T, T, F, E, F]), ([F, E, T, E, E, F, E, T, T, E, F, T, F], [F, E, T, E, E, F, E, T, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2231 (And.intro z_2214 trivial))

theorem z_2241 : le (tf [T, F, E, E, E, F, E, T, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, T, F, E, F] [([E, F, T, E, E, F, E, T, T, T, F, E, F], [F, E, T, E, E, F, E, T, T, T, F, E, F]), ([T, F, E, E, E, F, E, T, T, E, F, T, F], [T, F, E, E, F, E, E, T, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2240 (And.intro z_2219 trivial))

theorem z_2242 : le (tf [T, E, F, E, E, F, T, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, T, F, E, F] [([E, T, F, E, E, F, T, E, T, T, F, E, F], [E, T, F, E, F, E, T, E, T, T, F, E, F]), ([T, E, F, E, E, F, E, T, T, T, F, E, F], [T, F, E, E, E, F, E, T, T, T, F, E, F]), ([T, E, F, E, E, F, T, E, T, E, F, T, F], [T, F, E, E, E, F, T, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2237 (And.intro z_2241 (And.intro z_2220 trivial)))

theorem z_2243 : le (tf [T, E, E, F, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, T, F, E, F] [([E, T, E, F, T, F, E, E, T, T, F, E, F], [E, T, F, E, T, F, E, E, T, T, F, E, F]), ([T, E, E, F, E, F, T, E, T, T, F, E, F], [T, E, F, E, E, F, T, E, T, T, F, E, F]), ([T, E, E, F, T, F, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2238 (And.intro z_2242 (And.intro z_2222 trivial)))

theorem z_2244 : le (tf [T, E, T, F, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, F, E, E, E, E, T, F, T, F] [([E, T, T, F, F, E, E, E, E, T, F, T, F], [E, T, T, F, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2159 trivial)

theorem z_2245 : le (tf [T, E, T, F, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, T, E, F, T, F] [([E, T, T, F, E, F, E, E, T, E, F, T, F], [E, T, T, F, F, E, E, E, T, E, F, T, F]), ([T, E, E, F, T, F, E, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, F, T, F]), ([T, E, T, F, E, F, E, E, E, T, F, T, F], [T, E, T, F, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2160 (And.intro z_2222 (And.intro z_2244 trivial)))

theorem z_2246 : le (tf [T, E, T, F, E, E, F, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, E, T, T, F, E, F] [([E, T, T, F, E, E, F, E, T, T, F, E, F], [E, T, T, F, E, F, E, E, T, T, F, E, F]), ([T, E, E, F, T, E, F, E, T, T, F, E, F], [T, E, E, F, T, F, E, E, T, T, F, E, F]), ([T, E, T, F, E, E, F, E, T, E, F, T, F], [T, E, T, F, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2239 (And.intro z_2243 (And.intro z_2245 trivial)))

theorem z_2247 : le (tf [T, E, T, F, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, T, E, E, E, F, T, F] [([E, T, T, F, E, F, T, E, E, E, F, T, F], [E, T, T, F, F, E, T, E, E, E, F, T, F]), ([T, E, E, F, T, F, T, E, E, E, F, T, F], [T, E, E, F, T, F, T, E, E, F, E, T, F]), ([T, E, T, F, E, F, E, T, E, E, F, T, F], [T, E, T, F, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1700 (And.intro z_2211 (And.intro z_1707 trivial)))

theorem z_2248 : le (tf [T, E, T, F, E, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, T, F, E, F] [([E, T, T, F, E, E, T, F, E, T, F, E, F], [E, T, T, F, E, F, T, E, E, T, F, E, F]), ([T, E, E, F, T, E, T, F, E, T, F, E, F], [T, E, E, F, T, F, T, E, E, T, F, E, F]), ([T, E, T, F, E, E, E, F, T, T, F, E, F], [T, E, T, F, E, E, F, E, T, T, F, E, F]), ([T, E, T, F, E, E, T, F, E, E, F, T, F], [T, E, T, F, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2158 (And.intro z_2212 (And.intro z_2246 (And.intro z_2247 trivial))))

theorem z_2249 : le (tf [T, E, T, F, E, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, T, F, E, F, E, F] [([E, T, T, F, E, E, T, T, F, E, F, E, F], [E, T, T, F, E, E, T, T, F, F, E, E, F]), ([T, E, E, F, T, E, T, T, F, E, F, E, F], [T, E, E, F, T, E, T, T, F, F, E, E, F]), ([T, E, T, F, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2157 (And.intro z_2175 (And.intro z_2248 trivial)))

theorem z_2250 : le (tf [T, E, T, F, E, T, E, T, E, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, T, E, F, F, E, F] [([E, T, T, F, E, T, E, T, E, F, F, E, F], [E, T, T, F, E, T, E, T, F, E, F, E, F]), ([T, E, E, F, T, T, E, T, E, F, F, E, F], [T, E, E, F, T, T, E, T, F, E, F, E, F]), ([T, E, T, F, E, E, T, T, E, F, F, E, F], [T, E, T, F, E, E, T, T, F, E, F, E, F]), ([T, E, T, F, E, T, E, E, T, F, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_2226 (And.intro z_2249 (And.intro z_2001 trivial))))

theorem z_2251 : le (tf [T, E, T, E, F, T, T, E, E, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, T, E, E, F, F, E, F] [([E, T, T, E, F, T, T, E, E, F, F, E, F], [E, T, T, F, E, T, T, E, E, F, F, E, F]), ([T, E, E, T, F, T, T, E, E, F, F, E, F], [T, E, E, T, F, T, T, E, F, E, F, E, F]), ([T, E, T, E, F, T, E, T, E, F, F, E, F], [T, E, T, F, E, T, E, T, E, F, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2165 (And.intro z_2173 (And.intro z_2250 trivial)))

theorem z_2252 : le (tf [T, E, T, T, F, E, E, T, E, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, T, E, F, F, E, F] [([E, T, T, T, F, E, E, T, E, F, F, E, F], [E, T, T, T, F, E, E, T, F, E, F, E, F]), ([T, E, T, E, F, T, E, T, E, F, F, E, F], [T, E, T, F, E, T, E, T, E, F, F, E, F]), ([T, E, T, T, F, E, E, E, T, F, F, E, F], [T, E, T, T, F, E, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2168 (And.intro z_2250 (And.intro z_2005 trivial)))

theorem z_2253 : le (tf [T, E, T, F, E, T, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, F, E, E, F, T, F] [([E, T, T, F, E, T, E, F, E, E, F, T, F], [E, T, T, F, E, T, F, E, E, E, F, T, F]), ([T, E, E, F, T, T, E, F, E, E, F, T, F], [T, E, E, F, T, T, F, E, E, E, F, T, F]), ([T, E, T, F, E, E, T, F, E, E, F, T, F], [T, E, T, F, E, F, T, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2162 (And.intro z_2224 (And.intro z_2247 trivial)))

theorem z_2254 : le (tf [T, E, T, F, E, T, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, T, F, E, F] [([E, T, T, F, E, T, E, E, F, T, F, E, F], [E, T, T, F, E, T, E, F, E, T, F, E, F]), ([T, E, E, F, T, T, E, E, F, T, F, E, F], [T, E, E, F, T, T, E, F, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, F, E, T, F, E, F]), ([T, E, T, F, E, T, E, E, F, E, F, T, F], [T, E, T, F, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2163 (And.intro z_2225 (And.intro z_2248 (And.intro z_2253 trivial))))

theorem z_2255 : le (tf [T, E, T, E, F, T, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, E, T, F, E, F, E, F] [([E, T, T, E, F, T, E, T, F, E, F, E, F], [E, T, T, F, E, T, E, T, F, E, F, E, F]), ([T, E, E, T, F, T, E, T, F, E, F, E, F], [T, E, E, T, F, T, F, T, E, E, F, E, F]), ([T, E, T, E, F, E, T, T, F, E, F, E, F], [T, E, T, F, E, E, T, T, F, E, F, E, F]), ([T, E, T, E, F, T, E, E, F, T, F, E, F], [T, E, T, F, E, T, E, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_2172 (And.intro z_2249 (And.intro z_2254 trivial))))

theorem z_2256 : le (tf [T, E, T, T, F, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, F, E, E, F, T, F] [([E, T, T, T, F, E, E, F, E, E, F, T, F], [E, T, T, T, F, E, F, E, E, E, F, T, F]), ([T, E, T, E, F, T, E, F, E, E, F, T, F], [T, E, T, F, E, T, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2166 (And.intro z_2253 trivial))

theorem z_2257 : le (tf [T, E, T, T, F, E, E, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, E, E, F, T, F, E, F] [([E, T, T, T, F, E, E, E, F, T, F, E, F], [E, T, T, T, F, E, E, F, E, T, F, E, F]), ([T, E, T, E, F, T, E, E, F, T, F, E, F], [T, E, T, F, E, T, E, E, F, T, F, E, F]), ([T, E, T, T, F, E, E, E, F, E, F, T, F], [T, E, T, T, F, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2167 (And.intro z_2254 (And.intro z_2256 trivial)))

theorem z_2258 : le (tf [T, F, E, F, E, E, E, E, F, T, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, F, T, T, T, F] [([E, F, T, F, E, E, E, E, F, T, T, T, F], [F, E, T, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_249 trivial)

theorem z_2259 : le (tf [T, F, E, E, F, E, E, T, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, F, E, T, T, F] [([E, F, T, E, F, E, E, T, F, E, T, T, F], [F, E, T, E, F, E, E, T, F, E, T, T, F]), ([T, F, E, E, F, E, E, E, F, T, T, T, F], [T, F, E, F, E, E, E, E, F, T, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_250 (And.intro z_2258 trivial))

theorem z_2260 : le (tf [T, F, E, E, E, F, E, T, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, F, T, E, T, F] [([E, F, T, E, E, F, E, T, F, T, E, T, F], [F, E, T, E, E, F, E, T, F, T, E, T, F]), ([T, F, E, E, E, F, E, T, F, E, T, T, F], [T, F, E, E, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_251 (And.intro z_2259 trivial))

theorem z_2261 : le (tf [T, F, E, E, E, F, E, T, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, E, F, T, F] [([E, F, T, E, E, F, E, T, T, E, F, T, F], [F, E, T, E, E, F, E, T, T, E, F, T, F]), ([T, F, E, E, E, F, E, T, E, T, F, T, F], [T, F, E, E, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_252 (And.intro z_2260 trivial))

theorem z_2262 : le (tf [T, F, E, E, F, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, T, F, T, F] [([E, F, T, E, F, T, E, E, E, T, F, T, F], [E, F, T, F, E, T, E, E, E, T, F, T, F]), ([T, F, E, E, F, E, T, E, E, T, F, T, F], [T, F, E, F, E, E, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_430 (And.intro z_1821 trivial))

theorem z_2263 : le (tf [T, F, E, E, E, T, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, E, F, T, F] [([E, F, T, E, E, T, F, E, T, E, F, T, F], [E, F, T, E, F, T, E, E, T, E, F, T, F]), ([T, F, E, E, E, E, F, T, T, E, F, T, F], [T, F, E, E, E, F, E, T, T, E, F, T, F]), ([T, F, E, E, E, T, F, E, E, T, F, T, F], [T, F, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_431 (And.intro z_2261 (And.intro z_2262 trivial)))

theorem z_2264 : le (tf [T, F, E, E, E, T, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, T, F, E, F] [([E, F, T, E, E, T, E, F, T, T, F, E, F], [E, F, T, E, E, T, F, E, T, T, F, E, F]), ([T, F, E, E, E, E, T, F, T, T, F, E, F], [T, F, E, E, E, F, T, E, T, T, F, E, F]), ([T, F, E, E, E, T, E, F, T, E, F, T, F], [T, F, E, E, E, T, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_432 (And.intro z_1823 (And.intro z_2263 trivial)))

theorem z_2265 : le (tf [T, F, E, E, E, T, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, E, F, T, F] [([E, F, T, E, E, T, T, F, E, E, F, T, F], [E, F, T, E, E, T, T, F, E, F, E, T, F]), ([T, F, E, E, E, T, E, F, T, E, F, T, F], [T, F, E, E, E, T, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_443 (And.intro z_2263 trivial))

theorem z_2266 : le (tf [T, E, F, E, E, T, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, T, F, E, F] [([E, T, F, E, E, T, T, F, E, T, F, E, F], [E, T, F, E, E, T, T, F, F, T, E, E, F]), ([T, E, F, E, E, T, E, F, T, T, F, E, F], [T, F, E, E, E, T, E, F, T, T, F, E, F]), ([T, E, F, E, E, T, T, F, E, E, F, T, F], [T, F, E, E, E, T, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_293 (And.intro z_2264 (And.intro z_2265 trivial)))

theorem z_2267 : le (tf [T, E, F, E, E, T, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, T, F, E, F, E, F] [([E, T, F, E, E, T, T, T, F, E, F, E, F], [E, T, F, E, E, T, T, T, F, F, E, E, F]), ([T, E, F, E, E, T, T, E, F, T, F, E, F], [T, E, F, E, E, T, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_903 (And.intro z_2266 trivial))

theorem z_2268 : le (tf [F, E, T, E, E, F, T, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, E, T, F, T, F] [([F, E, E, T, E, F, T, E, E, T, F, T, F], [F, E, E, T, F, E, T, E, E, T, F, T, F]), ([F, E, T, E, E, F, E, T, E, T, F, T, F], [F, E, T, E, E, F, E, T, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_178 (And.intro z_251 trivial))

theorem z_2269 : le (tf [E, F, T, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, E, T, F, T, F] [([E, F, E, T, T, F, E, E, E, T, F, T, F], [F, E, E, T, T, F, E, E, E, T, F, T, F]), ([E, F, T, E, E, F, T, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_273 (And.intro z_2268 trivial))

theorem z_2270 : le (tf [E, F, T, E, T, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, T, E, F, T, F] [([E, F, E, T, T, E, F, E, T, E, F, T, F], [E, F, E, T, T, F, E, E, T, E, F, T, F]), ([E, F, T, E, E, T, F, E, T, E, F, T, F], [E, F, T, E, F, T, E, E, T, E, F, T, F]), ([E, F, T, E, T, E, F, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_274 (And.intro z_431 (And.intro z_2269 trivial)))

theorem z_2271 : le (tf [E, F, T, E, T, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, T, F, E, E, F, T, F] [([E, F, E, T, T, E, T, F, E, E, F, T, F], [E, F, E, T, T, F, T, E, E, E, F, T, F]), ([E, F, T, E, E, T, T, F, E, E, F, T, F], [E, F, T, E, E, T, T, F, E, F, E, T, F]), ([E, F, T, E, T, E, E, F, T, E, F, T, F], [E, F, T, E, T, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_288 (And.intro z_443 (And.intro z_2270 trivial)))

theorem z_2272 : le (tf [T, F, E, E, T, E, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, T, E, F, E, F, T, F] [([E, F, T, E, T, E, T, E, F, E, F, T, F], [E, F, T, E, T, E, T, F, E, E, F, T, F]), ([T, F, E, E, E, T, T, E, F, E, F, T, F], [T, F, E, E, E, T, T, F, E, E, F, T, F]), ([T, F, E, E, T, E, E, T, F, E, F, T, F], [T, F, E, E, T, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2271 (And.intro z_2265 (And.intro z_1836 trivial)))

theorem z_2273 : le (tf [T, E, F, E, T, E, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, E, F, T, F, E, F] [([E, T, F, E, T, E, T, E, F, T, F, E, F], [E, T, F, E, T, E, T, F, E, T, F, E, F]), ([T, E, F, E, E, T, T, E, F, T, F, E, F], [T, E, F, E, E, T, T, F, E, T, F, E, F]), ([T, E, F, E, T, E, E, T, F, T, F, E, F], [T, E, F, E, T, E, F, T, E, T, F, E, F]), ([T, E, F, E, T, E, T, E, F, E, F, T, F], [T, F, E, E, T, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_384 (And.intro z_2266 (And.intro z_1837 (And.intro z_2272 trivial))))

theorem z_2274 : le (tf [T, E, E, F, T, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, T, F, E, F, E, F] [([E, T, E, F, T, E, T, T, F, E, F, E, F], [E, T, F, E, T, E, T, T, F, E, F, E, F]), ([T, E, E, F, E, T, T, T, F, E, F, E, F], [T, E, F, E, E, T, T, T, F, E, F, E, F]), ([T, E, E, F, T, E, T, E, F, T, F, E, F], [T, E, F, E, T, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_904 (And.intro z_2267 (And.intro z_2273 trivial)))

theorem z_2275 : le (tf [F, E, T, E, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, T, F, E, F, T] [([F, E, E, T, F, E, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, F, T, E, E, F, T]), ([F, E, T, E, F, E, E, T, T, F, E, F, T], [F, E, T, F, E, E, E, T, T, F, E, F, T]), ([F, E, T, E, F, E, T, E, E, F, T, F, T], [F, E, T, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_475 (And.intro z_683 (And.intro z_520 trivial)))

theorem z_2276 : le (tf [E, F, T, E, F, E, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, T, F, T, F, E] [([E, F, E, T, F, E, T, E, T, F, T, F, E], [E, F, E, T, F, E, T, F, T, E, T, F, E]), ([E, F, T, E, F, E, E, T, T, F, T, F, E], [E, F, T, F, E, E, E, T, T, F, T, F, E]), ([E, F, T, E, F, E, T, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_476 (And.intro z_1507 (And.intro z_2275 trivial)))

theorem z_2277 : le (tf [T, F, F, E, E, E, F, E, E, T, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, E, T, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2278 : le (tf [T, F, F, E, E, E, E, F, T, E, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, F, T, E, T, F, T] [([T, F, F, E, E, E, E, F, E, T, T, F, T], [T, F, F, E, E, E, F, E, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2277 trivial)

theorem z_2279 : le (tf [T, F, F, E, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, E, T, E, F, T, F, T] [([T, F, F, E, E, E, E, E, T, F, T, F, T], [T, F, F, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2278 trivial)

theorem z_2280 : le (tf [T, F, E, F, E, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, T, T, F, E, F, T] [([E, F, T, F, E, E, E, T, T, F, E, F, T], [F, E, T, F, E, E, E, T, T, F, E, F, T]), ([T, F, E, F, E, E, E, T, E, F, T, F, T], [T, F, F, E, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_683 (And.intro z_2279 trivial))

theorem z_2281 : le (tf [T, F, E, E, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, F, T, F, E] [([E, F, T, E, F, E, E, T, T, F, T, F, E], [E, F, T, F, E, E, E, T, T, F, T, F, E]), ([T, F, E, E, F, E, E, T, T, F, E, F, T], [T, F, E, F, E, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1507 (And.intro z_2280 trivial))

theorem z_2282 : le (tf [T, F, E, F, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, T, E, E, F, T, F, T] [([E, F, T, F, E, E, T, E, E, F, T, F, T], [F, E, T, F, E, E, T, E, E, F, T, F, T]), ([T, F, E, F, E, E, E, T, E, F, T, F, T], [T, F, F, E, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_520 (And.intro z_2279 trivial))

theorem z_2283 : le (tf [T, F, E, E, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, T, F, E, F, T] [([E, F, T, E, F, E, T, E, T, F, E, F, T], [F, E, T, E, F, E, T, E, T, F, E, F, T]), ([T, F, E, E, F, E, E, T, T, F, E, F, T], [T, F, E, F, E, E, E, T, T, F, E, F, T]), ([T, F, E, E, F, E, T, E, E, F, T, F, T], [T, F, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2275 (And.intro z_2280 (And.intro z_2282 trivial)))

theorem z_2284 : le (tf [T, F, E, E, E, F, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, T, F, E] [([E, F, T, E, E, F, T, E, T, F, T, F, E], [E, F, T, E, F, E, T, E, T, F, T, F, E]), ([T, F, E, E, E, F, E, T, T, F, T, F, E], [T, F, E, E, F, E, E, T, T, F, T, F, E]), ([T, F, E, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2276 (And.intro z_2281 (And.intro z_2283 trivial)))

theorem z_2285 : le (tf [T, F, E, F, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, E, E, E, T, F, T, F, T] [([E, F, T, F, E, E, E, E, T, F, T, F, T], [F, E, T, F, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_511 trivial)

theorem z_2286 : le (tf [T, F, E, E, F, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, E, F, T, F, T] [([E, F, T, E, F, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, T, E, F, T, F, T]), ([T, F, E, E, F, E, E, E, T, F, T, F, T], [T, F, E, F, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_512 (And.intro z_2285 trivial))

theorem z_2287 : le (tf [T, F, E, E, E, F, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, E, F, T] [([E, F, T, E, E, F, E, T, T, F, E, F, T], [F, E, T, E, E, F, E, T, T, F, E, F, T]), ([T, F, E, E, E, F, E, T, E, F, T, F, T], [T, F, E, E, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_513 (And.intro z_2286 trivial))

theorem z_2288 : le (tf [T, F, E, E, F, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, E, F, T, F, T] [([E, F, T, E, F, T, E, E, E, F, T, F, T], [F, E, T, E, F, T, E, E, E, F, T, F, T]), ([T, F, E, E, F, E, T, E, E, F, T, F, T], [T, F, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_521 (And.intro z_2282 trivial))

theorem z_2289 : le (tf [T, F, E, E, E, T, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, T, F, E, F, T] [([E, F, T, E, E, T, F, E, T, F, E, F, T], [F, E, T, E, E, T, F, E, T, F, E, F, T]), ([T, F, E, E, E, E, F, T, T, F, E, F, T], [T, F, E, E, E, F, E, T, T, F, E, F, T]), ([T, F, E, E, E, T, F, E, E, F, T, F, T], [T, F, E, E, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_522 (And.intro z_2287 (And.intro z_2288 trivial)))

theorem z_2290 : le (tf [T, F, E, E, E, T, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, F, T, F, E] [([E, F, T, E, E, T, E, F, T, F, T, F, E], [E, F, T, E, E, T, F, E, T, F, T, F, E]), ([T, F, E, E, E, E, T, F, T, F, T, F, E], [T, F, E, E, E, F, T, E, T, F, T, F, E]), ([T, F, E, E, E, T, E, F, T, F, E, F, T], [T, F, E, E, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_523 (And.intro z_2284 (And.intro z_2289 trivial)))

theorem z_2291 : le (tf [T, F, E, E, E, T, T, F, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, F, E, F, E, F, T] [([E, F, T, E, E, T, T, F, E, F, E, F, T], [F, E, T, E, E, T, T, F, E, F, E, F, T]), ([T, F, E, E, E, T, E, F, T, F, E, F, T], [T, F, E, E, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_524 (And.intro z_2289 trivial))

theorem z_2292 : le (tf [T, E, F, E, E, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, T, F, E] [([E, T, F, E, E, T, T, F, E, F, T, F, E], [E, T, F, E, E, T, T, F, F, E, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, T, F, E], [T, F, E, E, E, T, E, F, T, F, T, F, E]), ([T, E, F, E, E, T, T, F, E, F, E, F, T], [T, F, E, E, E, T, T, F, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_292 (And.intro z_2290 (And.intro z_2291 trivial)))

theorem z_2293 : le (tf [T, E, F, E, E, T, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, T, F, E, E, F] [([E, T, F, E, E, T, T, F, T, F, E, E, F], [E, T, F, E, E, T, T, F, T, F, E, F, E]), ([T, E, F, E, E, T, T, F, E, F, T, E, F], [T, E, F, E, E, T, T, F, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_744 (And.intro z_2292 trivial))

theorem z_2294 : le (tf [F, E, T, F, E, E, E, T, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, E, T, E, F, T, T, F] [([F, E, E, F, T, E, E, T, E, F, T, T, F], [F, E, F, E, T, E, E, T, E, F, T, T, F]), ([F, E, T, F, E, E, E, E, T, F, T, T, F], [F, E, T, F, E, E, E, F, T, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_26 (And.intro z_326 trivial))

theorem z_2295 : le (tf [E, F, T, F, E, E, E, T, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, E, E, T, T, F, E, T, F] [([E, F, E, F, T, E, E, T, T, F, E, T, F], [F, E, E, F, T, E, E, T, T, F, E, T, F]), ([E, F, T, F, E, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_27 (And.intro z_2294 trivial))

theorem z_2296 : le (tf [F, E, T, E, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, E, F, T, T, F] [([F, E, E, T, F, E, T, E, E, F, T, T, F], [F, E, E, T, F, E, T, E, F, E, T, T, F]), ([F, E, T, E, F, E, E, T, E, F, T, T, F], [F, E, T, F, E, E, E, T, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_163 (And.intro z_2294 trivial))

theorem z_2297 : le (tf [E, F, T, E, F, E, T, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, F, E, T, E, T, F, E, T, F] [([E, F, E, T, F, E, T, E, T, F, E, T, F], [E, F, E, T, F, E, T, F, T, E, E, T, F]), ([E, F, T, E, F, E, E, T, T, F, E, T, F], [E, F, T, F, E, E, E, T, T, F, E, T, F]), ([E, F, T, E, F, E, T, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_155 (And.intro z_2295 (And.intro z_2296 trivial)))

theorem z_2298 : le (tf [F, E, T, E, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, F, T, T, F] [([F, E, E, T, T, F, E, E, E, F, T, T, F], [F, E, E, T, T, F, E, E, F, E, T, T, F]), ([F, E, T, E, E, F, T, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_285 (And.intro z_2296 trivial))

theorem z_2299 : le (tf [E, F, T, E, T, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, T, F, E, T, F] [([E, F, E, T, T, F, E, E, T, F, E, T, F], [F, E, E, T, T, F, E, E, T, F, E, T, F]), ([E, F, T, E, E, F, T, E, T, F, E, T, F], [E, F, T, E, F, E, T, E, T, F, E, T, F]), ([E, F, T, E, T, F, E, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_286 (And.intro z_2297 (And.intro z_2298 trivial)))

theorem z_2300 : le (tf [E, F, T, E, T, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, E, F, E, T, F, T, E, F] [([E, F, E, T, T, E, F, E, T, F, T, E, F], [E, F, E, T, T, F, E, E, T, F, T, E, F]), ([E, F, T, E, E, T, F, E, T, F, T, E, F], [E, F, T, E, E, T, F, E, T, F, T, F, E]), ([E, F, T, E, T, E, F, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_679 (And.intro z_523 (And.intro z_2299 trivial)))

theorem z_2301 : le (tf [T, F, E, F, E, T, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, E, E, F, T, T, F] [([E, F, T, F, E, T, E, E, E, F, T, T, F], [F, E, T, F, E, T, E, E, E, F, T, T, F]), ([T, F, E, F, E, E, T, E, E, F, T, T, F], [T, F, F, E, E, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_236 (And.intro z_1520 trivial))

theorem z_2302 : le (tf [T, F, E, E, F, T, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, E, E, T, F, E, T, F] [([E, F, T, E, F, T, E, E, T, F, E, T, F], [E, F, T, F, E, T, E, E, T, F, E, T, F]), ([T, F, E, E, F, E, T, E, T, F, E, T, F], [T, F, E, F, E, E, T, E, T, F, E, T, F]), ([T, F, E, E, F, T, E, E, E, F, T, T, F], [T, F, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1825 (And.intro z_1521 (And.intro z_2301 trivial)))

theorem z_2303 : le (tf [T, F, E, E, F, E, T, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, T, T, F] [([E, F, T, E, F, E, T, E, E, F, T, T, F], [F, E, T, E, F, E, T, E, E, F, T, T, F]), ([T, F, E, E, F, E, E, T, E, F, T, T, F], [T, F, E, E, F, E, E, T, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2296 (And.intro z_2259 trivial))

theorem z_2304 : le (tf [T, F, E, E, T, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, T, F] [([E, F, T, E, T, F, E, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, E, F, T, T, F]), ([T, F, E, E, E, F, T, E, E, F, T, T, F], [T, F, E, E, F, E, T, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2298 (And.intro z_2303 trivial))

theorem z_2305 : le (tf [T, F, E, E, T, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, T, F, E, T, F] [([E, F, T, E, T, E, F, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, T, F, E, T, F]), ([T, F, E, E, E, T, F, E, T, F, E, T, F], [T, F, E, E, F, T, E, E, T, F, E, T, F]), ([T, F, E, E, T, E, F, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2299 (And.intro z_2302 (And.intro z_2304 trivial)))

theorem z_2306 : le (tf [T, F, E, E, T, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, T, F, T, E, F] [([E, F, T, E, T, E, E, F, T, F, T, E, F], [E, F, T, E, T, E, F, E, T, F, T, E, F]), ([T, F, E, E, E, T, E, F, T, F, T, E, F], [T, F, E, E, E, T, E, F, T, F, T, F, E]), ([T, F, E, E, T, E, E, F, T, F, E, T, F], [T, F, E, E, T, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2300 (And.intro z_2290 (And.intro z_2305 trivial)))

theorem z_2307 : le (tf [T, E, F, E, T, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, T, E, E, F, E, T, F] [([E, T, F, E, T, F, T, E, E, F, E, T, F], [E, T, F, E, T, F, T, E, F, E, E, T, F]), ([T, E, F, E, T, F, E, T, E, F, E, T, F], [T, F, E, E, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_676 (And.intro z_1527 trivial))

theorem z_2308 : le (tf [T, E, F, E, T, E, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, F, T, E, F] [([E, T, F, E, T, E, T, F, E, F, T, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, F]), ([T, E, F, E, E, T, T, F, E, F, T, E, F], [T, E, F, E, E, T, T, F, E, F, T, F, E]), ([T, E, F, E, T, E, E, F, T, F, T, E, F], [T, F, E, E, T, E, E, F, T, F, T, E, F]), ([T, E, F, E, T, E, T, F, E, F, E, T, F], [T, E, F, E, T, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_677 (And.intro z_2292 (And.intro z_2306 (And.intro z_2307 trivial))))

theorem z_2309 : le (tf [T, E, E, F, T, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, T, F, E, E, F] [([E, T, E, F, T, E, T, F, T, F, E, E, F], [E, T, F, E, T, E, T, F, T, F, E, E, F]), ([T, E, E, F, E, T, T, F, T, F, E, E, F], [T, E, F, E, E, T, T, F, T, F, E, E, F]), ([T, E, E, F, T, E, T, F, E, F, T, E, F], [T, E, F, E, T, E, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_745 (And.intro z_2293 (And.intro z_2308 trivial)))

theorem z_2310 : le (tf [T, E, E, F, T, T, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, F, T, E, F, E, F] [([E, T, E, F, T, T, E, F, T, E, F, E, F], [E, T, F, E, T, T, E, F, T, E, F, E, F]), ([T, E, E, F, T, E, T, F, T, E, F, E, F], [T, E, E, F, T, E, T, F, T, F, E, E, F]), ([T, E, E, F, T, T, E, F, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_750 (And.intro z_2309 (And.intro z_1839 trivial)))

theorem z_2311 : le (tf [T, E, E, F, T, T, E, T, E, F, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, T, E, F, F, E, F] [([E, T, E, F, T, T, E, T, E, F, F, E, F], [E, T, F, E, T, T, E, T, E, F, F, E, F]), ([T, E, E, F, T, E, T, T, E, F, F, E, F], [T, E, E, F, T, E, T, T, F, E, F, E, F]), ([T, E, E, F, T, T, E, E, T, F, F, E, F], [T, E, E, F, T, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_905 (And.intro z_2274 (And.intro z_2310 trivial)))

theorem z_2312 : le (tf [E, F, E, T, T, E, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, T, E, T, T, F, F, E, F, E] [([E, F, E, T, E, T, T, T, F, F, E, F, E], [F, E, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_854 trivial)

theorem z_2313 : le (tf [E, F, E, T, E, T, T, T, F, F, F, E, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, T, F, F, F, E, E] [([E, F, E, E, T, T, T, T, F, F, F, E, E], [F, E, E, E, T, T, T, T, F, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_853 trivial)

theorem z_2314 : le (tf [E, T, F, E, E, T, T, T, F, F, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, T, F, F, F, E, E] [([E, E, F, T, E, T, T, T, F, F, F, E, E], [E, F, E, T, E, T, T, T, F, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2313 trivial)

theorem z_2315 : le (tf [E, T, F, E, T, E, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, T, E, T, T, F, F, E, F, E] [([E, E, F, T, T, E, T, T, F, F, E, F, E], [E, F, E, T, T, E, T, T, F, F, E, F, E]), ([E, T, F, E, E, T, T, T, F, F, E, F, E], [E, T, F, E, E, T, T, T, F, F, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2312 (And.intro z_2314 trivial))

theorem z_2316 : le (tf [E, T, T, F, E, E, T, T, F, F, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, T, F, F, E, F, E] [([E, T, E, F, T, E, T, T, F, F, E, F, E], [E, T, F, E, T, E, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2315 trivial)

theorem z_2317 : le (tf [F, E, T, E, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, T, T, F, F, E, E, F] [([F, E, E, T, E, T, T, T, F, F, E, E, F], [F, E, E, T, E, T, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_854 trivial)

theorem z_2318 : le (tf [T, F, E, E, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, T, T, F, F, E, E, F] [([E, F, T, E, E, T, T, T, F, F, E, E, F], [F, E, T, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2317 trivial)

theorem z_2319 : le (tf [T, E, F, E, T, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, T, F, F, E, E, F] [([E, T, F, E, T, E, T, T, F, F, E, E, F], [E, T, F, E, T, E, T, T, F, F, E, F, E]), ([T, E, F, E, E, T, T, T, F, F, E, E, F], [T, F, E, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2315 (And.intro z_2318 trivial))

theorem z_2320 : le (tf [T, E, T, F, E, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, T, F, F, E, E, F] [([E, T, T, F, E, E, T, T, F, F, E, E, F], [E, T, T, F, E, E, T, T, F, F, E, F, E]), ([T, E, E, F, T, E, T, T, F, F, E, E, F], [T, E, F, E, T, E, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2316 (And.intro z_2319 trivial))

theorem z_2321 : le (tf [E, F, T, F, T, E, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, F, T, E, T, E, E, E, F, T, F] [([E, F, T, F, E, T, T, E, E, E, F, T, F], [E, F, T, F, E, T, T, E, E, F, E, T, F]), ([E, F, T, F, T, E, E, T, E, E, F, T, F], [E, F, T, F, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1639 (And.intro z_1514 trivial))

theorem z_2322 : le (tf [E, F, T, T, E, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, T, E, E, E, F, T, F] [([E, F, T, E, T, F, T, E, E, E, F, T, F], [E, F, T, F, T, E, T, E, E, E, F, T, F]), ([E, F, T, T, E, F, E, T, E, E, F, T, F], [E, F, T, T, F, E, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 (And.intro z_1848 trivial))

theorem z_2323 : le (tf [T, F, E, E, T, F, T, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, T, E, E, E, F, T, F] [([E, F, T, E, T, F, T, E, E, E, F, T, F], [E, F, T, F, T, E, T, E, E, E, F, T, F]), ([T, F, E, E, T, F, E, T, E, E, F, T, F], [T, F, E, E, T, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2321 (And.intro z_1527 trivial))

theorem z_2324 : le (tf [E, F, T, T, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, E, E, E, T, F, T, F] [([E, F, T, E, F, T, E, E, E, T, F, T, F], [E, F, T, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_430 trivial)

theorem z_2325 : le (tf [E, F, T, T, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, T, E, F, T, F] [([E, F, T, E, T, F, E, E, T, E, F, T, F], [E, F, T, F, T, E, E, E, T, E, F, T, F]), ([E, F, T, T, E, F, E, E, E, T, F, T, F], [E, F, T, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1826 (And.intro z_2324 trivial))

theorem z_2326 : le (tf [T, F, E, T, E, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, T, F, T, F] [([E, F, T, T, E, F, E, E, E, T, F, T, F], [E, F, T, T, F, E, E, E, E, T, F, T, F]), ([T, F, E, E, T, F, E, E, E, T, F, T, F], [T, F, E, F, T, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2324 (And.intro z_1827 trivial))

theorem z_2327 : le (tf [T, F, E, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, E, F, T, F] [([E, F, T, T, E, E, F, E, T, E, F, T, F], [E, F, T, T, E, F, E, E, T, E, F, T, F]), ([T, F, E, E, T, E, F, E, T, E, F, T, F], [T, F, E, E, T, F, E, E, T, E, F, T, F]), ([T, F, E, T, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2325 (And.intro z_1828 (And.intro z_2326 trivial)))

theorem z_2328 : le (tf [T, F, E, T, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, T, F, E, E, F, T, F] [([E, F, T, T, E, E, T, F, E, E, F, T, F], [E, F, T, T, E, F, T, E, E, E, F, T, F]), ([T, F, E, E, T, E, T, F, E, E, F, T, F], [T, F, E, E, T, F, T, E, E, E, F, T, F]), ([T, F, E, T, E, E, E, F, T, E, F, T, F], [T, F, E, T, E, E, F, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2322 (And.intro z_2323 (And.intro z_2327 trivial)))

theorem z_2329 : le (tf [T, F, T, E, E, E, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, T, E, F, E, F, T, F] [([T, F, E, T, E, E, T, E, F, E, F, T, F], [T, F, E, T, E, E, T, F, E, E, F, T, F]), ([T, F, T, E, E, E, E, T, F, E, F, T, F], [T, F, T, E, E, E, F, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2328 (And.intro z_1850 trivial))

theorem z_2330 : le (tf [T, E, T, F, E, E, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, E, F, T, F, E, F] [([E, T, T, F, E, E, T, E, F, T, F, E, F], [E, T, T, F, E, E, T, F, E, T, F, E, F]), ([T, E, E, F, T, E, T, E, F, T, F, E, F], [T, E, F, E, T, E, T, E, F, T, F, E, F]), ([T, E, T, F, E, E, E, T, F, T, F, E, F], [T, E, T, F, E, E, F, T, E, T, F, E, F]), ([T, E, T, F, E, E, T, E, F, E, F, T, F], [T, F, T, E, E, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_727 (And.intro z_2273 (And.intro z_1851 (And.intro z_2329 trivial))))

theorem z_2331 : le (tf [T, E, T, F, E, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, T, E, F, E, F] [([E, T, T, F, E, E, F, T, T, E, F, E, F], [E, T, T, F, E, F, E, T, T, E, F, E, F]), ([T, E, E, F, T, E, F, T, T, E, F, E, F], [T, E, E, F, T, F, E, T, T, E, F, E, F]), ([T, E, T, F, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1680 (And.intro z_1693 (And.intro z_1708 trivial)))

theorem z_2332 : le (tf [E, T, T, F, E, F, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, E, F, T, E, F] [([E, T, E, F, T, F, T, E, E, F, T, E, F], [E, T, F, E, T, F, T, E, E, F, T, E, F]), ([E, T, T, F, E, F, E, T, E, F, T, E, F], [E, T, T, F, F, E, E, T, E, F, T, E, F]), ([E, T, T, F, E, F, T, E, E, F, E, T, F], [E, T, T, F, F, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_677 (And.intro z_1434 (And.intro z_842 trivial)))

theorem z_2333 : le (tf [E, T, T, F, E, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, E, T, F, T, F, E, E, F] [([E, T, E, F, T, E, T, F, T, F, E, E, F], [E, T, F, E, T, E, T, F, T, F, E, E, F]), ([E, T, T, F, E, E, T, F, E, F, T, E, F], [E, T, T, F, E, F, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_745 (And.intro z_2332 trivial))

theorem z_2334 : le (tf [E, F, T, T, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, T, F, T, E, F] [([E, F, T, E, T, F, E, E, T, F, T, E, F], [E, F, T, F, T, E, E, E, T, F, T, E, F]), ([E, F, T, T, E, F, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1513 (And.intro z_1841 trivial))

theorem z_2335 : le (tf [T, F, E, T, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, E, E, F, T, T, F] [([E, F, T, T, F, E, E, E, E, F, T, T, F], [F, E, T, T, F, E, E, E, E, F, T, T, F]), ([T, F, E, E, F, T, E, E, E, F, T, T, F], [T, F, E, F, E, T, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1840 (And.intro z_2301 trivial))

theorem z_2336 : le (tf [T, F, E, T, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, T, F, E, T, F] [([E, F, T, T, E, F, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, T, F, E, T, F]), ([T, F, E, E, T, F, E, E, T, F, E, T, F], [T, F, E, F, T, E, E, E, T, F, E, T, F]), ([T, F, E, T, E, F, E, E, E, F, T, T, F], [T, F, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1841 (And.intro z_1524 (And.intro z_2335 trivial)))

theorem z_2337 : le (tf [T, F, E, T, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, F, T, E, F] [([E, F, T, T, E, E, F, E, T, F, T, E, F], [E, F, T, T, E, F, E, E, T, F, T, E, F]), ([T, F, E, E, T, E, F, E, T, F, T, E, F], [T, F, E, E, T, F, E, E, T, F, T, E, F]), ([T, F, E, T, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2334 (And.intro z_1525 (And.intro z_2336 trivial)))

theorem z_2338 : le (tf [T, F, T, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, F, E, E, E, F, T, T, F] [([T, F, E, T, E, F, E, E, E, F, T, T, F], [T, F, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2335 trivial)

theorem z_2339 : le (tf [T, F, T, E, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, E, T, F, E, T, F] [([T, F, E, T, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, F, E, E, T, F, E, T, F]), ([T, F, T, E, E, E, F, E, E, F, T, T, F], [T, F, T, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2336 (And.intro z_2338 trivial))

theorem z_2340 : le (tf [T, F, T, E, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, T, F, T, E, F] [([T, F, E, T, E, E, E, F, T, F, T, E, F], [T, F, E, T, E, E, F, E, T, F, T, E, F]), ([T, F, T, E, E, E, E, F, T, F, E, T, F], [T, F, T, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2337 (And.intro z_2339 trivial))

theorem z_2341 : le (tf [T, F, E, F, T, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, T, E, E, F, E, T, F] [([E, F, T, F, T, E, T, E, E, F, E, T, F], [E, F, T, F, T, E, T, E, F, E, E, T, F]), ([T, F, E, F, E, T, T, E, E, F, E, T, F], [T, F, E, F, E, T, T, E, F, E, E, T, F]), ([T, F, E, F, T, E, E, T, E, F, E, T, F], [T, F, F, E, T, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_814 (And.intro z_1612 (And.intro z_1596 trivial)))

theorem z_2342 : le (tf [T, F, E, T, E, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, T, E, E, F, E, T, F] [([E, F, T, T, E, F, T, E, E, F, E, T, F], [E, F, T, T, F, E, T, E, E, F, E, T, F]), ([T, F, E, E, T, F, T, E, E, F, E, T, F], [T, F, E, F, T, E, T, E, E, F, E, T, F]), ([T, F, E, T, E, F, E, T, E, F, E, T, F], [T, F, E, T, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1640 (And.intro z_2341 (And.intro z_1602 trivial)))

theorem z_2343 : le (tf [T, F, T, E, E, E, T, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, T, F, E, F, E, T, F] [([T, F, E, T, E, E, T, F, E, F, E, T, F], [T, F, E, T, E, F, T, E, E, F, E, T, F]), ([T, F, T, E, E, E, E, F, T, F, E, T, F], [T, F, T, E, E, E, F, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2342 (And.intro z_2339 trivial))

theorem z_2344 : le (tf [T, E, T, F, E, E, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, F, T, E, F] [([E, T, T, F, E, E, T, F, E, F, T, E, F], [E, T, T, F, E, F, T, E, E, F, T, E, F]), ([T, E, E, F, T, E, T, F, E, F, T, E, F], [T, E, F, E, T, E, T, F, E, F, T, E, F]), ([T, E, T, F, E, E, E, F, T, F, T, E, F], [T, F, T, E, E, E, E, F, T, F, T, E, F]), ([T, E, T, F, E, E, T, F, E, F, E, T, F], [T, F, T, E, E, E, T, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2332 (And.intro z_2308 (And.intro z_2340 (And.intro z_2343 trivial))))

theorem z_2345 : le (tf [T, E, T, T, F, E, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, E, F, T, F] [([E, T, T, T, F, E, F, E, E, E, F, T, F], [E, T, T, T, F, F, E, E, E, E, F, T, F]), ([T, E, T, E, F, T, F, E, E, E, F, T, F], [T, E, T, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_908 (And.intro z_1852 trivial))

theorem z_2346 : le (tf [F, E, T, T, T, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2347 : le (tf [F, E, T, T, T, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, F, E, T, E] [([F, E, T, T, T, F, F, E, E, F, E, E, T], [F, E, T, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 trivial)

theorem z_2348 : le (tf [F, E, T, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, T, F, E, E] [([F, E, T, T, T, F, F, E, E, E, F, T, E], [F, E, T, T, T, F, F, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 trivial)

theorem z_2349 : le (tf [F, E, T, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, T, E, E, F, E] [([F, E, T, T, T, F, F, E, E, T, E, F, E], [F, E, T, T, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 trivial)

theorem z_2350 : le (tf [F, E, T, T, T, F, T, F, E, E, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, T, F, E, E, E, F, E] [([F, E, T, T, T, F, E, F, T, E, E, F, E], [F, E, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 trivial)

theorem z_2351 : le (tf [T, F, E, T, T, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, F, E, E, E, T] [([E, F, T, T, T, F, F, E, F, E, E, E, T], [F, E, T, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 trivial)

theorem z_2352 : le (tf [T, F, E, T, T, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, F, E, T, E] [([E, F, T, T, T, F, F, E, E, F, E, T, E], [F, E, T, T, T, F, F, E, E, F, E, T, E]), ([T, F, E, T, T, F, F, E, E, F, E, E, T], [T, F, E, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 (And.intro z_2351 trivial))

theorem z_2353 : le (tf [T, F, E, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, T, F, E, E] [([E, F, T, T, T, F, F, E, E, T, F, E, E], [F, E, T, T, T, F, F, E, E, T, F, E, E]), ([T, F, E, T, T, F, F, E, E, E, F, T, E], [T, F, E, T, T, F, F, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2348 (And.intro z_2352 trivial))

theorem z_2354 : le (tf [T, F, E, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, T, E, E, F, E] [([E, F, T, T, T, F, F, E, T, E, E, F, E], [F, E, T, T, T, F, F, E, T, E, E, F, E]), ([T, F, E, T, T, F, F, E, E, T, E, F, E], [T, F, E, T, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 (And.intro z_2353 trivial))

theorem z_2355 : le (tf [T, F, E, T, T, F, T, F, E, E, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, T, F, E, E, E, F, E] [([E, F, T, T, T, F, T, F, E, E, E, F, E], [F, E, T, T, T, F, T, F, E, E, E, F, E]), ([T, F, E, T, T, F, E, F, T, E, E, F, E], [T, F, E, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2350 (And.intro z_2354 trivial))

theorem z_2356 : le (tf [T, T, F, F, F, E, F, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, F, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2357 : le (tf [T, T, F, F, F, E, E, F, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, T, E, T] [([T, T, F, F, F, E, E, F, E, E, E, T, T], [T, T, F, F, F, E, F, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2356 trivial)

theorem z_2358 : le (tf [T, T, F, F, F, E, E, E, F, E, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, T, T, E] [([T, T, F, F, F, E, E, E, F, E, T, E, T], [T, T, F, F, F, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2357 trivial)

theorem z_2359 : le (tf [T, T, F, F, F, E, E, E, F, T, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, T, E, E, T] [([T, T, F, F, F, E, E, E, F, E, T, E, T], [T, T, F, F, F, E, E, F, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2357 trivial)

theorem z_2360 : le (tf [T, T, F, F, E, F, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, F, T, E, T, E] [([T, T, F, F, E, F, E, E, F, E, T, T, E], [T, T, F, F, F, E, E, E, F, E, T, T, E]), ([T, T, F, F, E, F, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2358 (And.intro z_2359 trivial))

theorem z_2361 : le (tf [T, T, F, F, E, F, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, F, E, E, E, T] [([T, T, F, F, E, F, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2359 trivial)

theorem z_2362 : le (tf [T, T, F, F, E, E, F, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, F, E, E, T, E] [([T, T, F, F, E, E, F, E, F, T, E, T, E], [T, T, F, F, E, F, E, E, F, T, E, T, E]), ([T, T, F, F, E, E, F, T, F, E, E, E, T], [T, T, F, F, E, F, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2360 (And.intro z_2361 trivial))

theorem z_2363 : le (tf [T, T, F, F, E, T, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, F, E, E, E, T] [([T, T, F, F, E, E, F, T, F, E, E, E, T], [T, T, F, F, E, F, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2361 trivial)

theorem z_2364 : le (tf [T, T, F, F, E, T, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, F, E, T, E] [([T, T, F, F, E, E, F, T, E, F, E, T, E], [T, T, F, F, E, E, F, T, F, E, E, T, E]), ([T, T, F, F, E, T, F, E, E, F, E, E, T], [T, T, F, F, E, T, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2362 (And.intro z_2363 trivial))

theorem z_2365 : le (tf [T, T, F, F, E, F, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, F, E, E, T] [([T, T, F, F, E, F, E, T, E, F, E, E, T], [T, T, F, F, E, F, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2361 trivial)

theorem z_2366 : le (tf [T, T, F, F, T, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, E, E, E, F, E, T] [([T, T, F, F, E, F, T, E, E, E, F, E, T], [T, T, F, F, E, F, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2365 trivial)

theorem z_2367 : le (tf [T, T, F, F, T, E, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, F, T, E] [([T, T, F, F, E, T, F, E, E, E, F, T, E], [T, T, F, F, E, T, F, E, E, F, E, T, E]), ([T, T, F, F, T, E, F, E, E, E, F, E, T], [T, T, F, F, T, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2364 (And.intro z_2366 trivial))

theorem z_2368 : le (tf [T, T, F, E, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, T, F, E, E] [([T, E, F, T, T, F, F, E, E, T, F, E, E], [T, F, E, T, T, F, F, E, E, T, F, E, E]), ([T, T, F, E, T, F, F, E, E, E, F, T, E], [T, T, F, F, T, E, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2353 (And.intro z_2367 trivial))

theorem z_2369 : le (tf [T, T, F, E, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, T, E, E, F, E] [([T, E, F, T, T, F, F, E, T, E, E, F, E], [T, F, E, T, T, F, F, E, T, E, E, F, E]), ([T, T, F, E, T, F, F, E, E, T, E, F, E], [T, T, F, E, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2354 (And.intro z_2368 trivial))

theorem z_2370 : le (tf [T, T, F, E, T, F, T, F, E, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, T, F, E, E, E, F, E] [([T, E, F, T, T, F, T, F, E, E, E, F, E], [T, F, E, T, T, F, T, F, E, E, E, F, E]), ([T, T, F, E, T, F, E, F, T, E, E, F, E], [T, T, F, E, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2355 (And.intro z_2369 trivial))

theorem z_2371 : le (tf [F, E, T, T, T, F, F, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2372 : le (tf [F, E, T, T, T, F, F, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, F, E, E, T, E] [([F, E, T, T, T, F, F, E, F, E, E, E, T], [F, E, T, T, T, F, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2371 trivial)

theorem z_2373 : le (tf [F, E, T, T, T, F, F, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, F, T, E, E] [([F, E, T, T, T, F, F, E, E, F, E, T, E], [F, E, T, T, T, F, F, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2372 trivial)

theorem z_2374 : le (tf [F, E, T, T, T, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, T, E, F, E] [([F, E, T, T, T, F, F, E, E, E, T, F, E], [F, E, T, T, T, F, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 trivial)

theorem z_2375 : le (tf [E, F, T, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, T, E, E, F, E] [([E, F, T, T, T, F, F, E, E, T, E, F, E], [F, E, T, T, T, F, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2374 trivial)

theorem z_2376 : le (tf [E, F, T, T, T, F, T, F, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, T, F, E, E, E, F, E] [([E, F, T, T, T, F, E, F, T, E, E, F, E], [E, F, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2375 trivial)

theorem z_2377 : le (tf [T, F, E, T, T, F, F, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, F, E, E, E, E, T] [([E, F, T, T, T, F, F, F, E, E, E, E, T], [F, E, T, T, T, F, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2371 trivial)

theorem z_2378 : le (tf [T, F, E, T, T, F, F, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, F, E, E, T, E] [([E, F, T, T, T, F, F, E, F, E, E, T, E], [F, E, T, T, T, F, F, E, F, E, E, T, E]), ([T, F, E, T, T, F, F, E, F, E, E, E, T], [T, F, E, T, T, F, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2372 (And.intro z_2377 trivial))

theorem z_2379 : le (tf [T, F, E, T, T, F, F, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, F, T, E, E] [([E, F, T, T, T, F, F, E, E, F, T, E, E], [F, E, T, T, T, F, F, E, E, F, T, E, E]), ([T, F, E, T, T, F, F, E, E, F, E, T, E], [T, F, E, T, T, F, F, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2373 (And.intro z_2378 trivial))

theorem z_2380 : le (tf [T, F, E, T, T, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, T, E, F, E] [([E, F, T, T, T, F, F, E, E, T, E, F, E], [F, E, T, T, T, F, F, E, E, T, E, F, E]), ([T, F, E, T, T, F, F, E, E, E, T, F, E], [T, F, E, T, T, F, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2374 (And.intro z_2379 trivial))

theorem z_2381 : le (tf [T, T, F, F, F, F, E, E, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, F, E, E, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2382 : le (tf [T, T, F, F, F, E, F, E, E, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, F, E, E, E, T, E, T] [([T, T, F, F, F, E, F, E, E, E, E, T, T], [T, T, F, F, F, F, E, E, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2381 trivial)

theorem z_2383 : le (tf [T, T, F, F, F, E, E, F, E, E, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, T, T, E] [([T, T, F, F, F, E, E, F, E, E, T, E, T], [T, T, F, F, F, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 trivial)

theorem z_2384 : le (tf [T, T, F, F, F, E, E, F, E, T, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, T, E, E, T] [([T, T, F, F, F, E, E, F, E, E, T, E, T], [T, T, F, F, F, E, F, E, E, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2382 trivial)

theorem z_2385 : le (tf [T, T, F, F, F, E, E, E, F, T, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, T, E, T, E] [([T, T, F, F, F, E, E, E, F, E, T, T, E], [T, T, F, F, F, E, E, F, E, E, T, T, E]), ([T, T, F, F, F, E, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2383 (And.intro z_2384 trivial))

theorem z_2386 : le (tf [T, T, F, F, E, F, E, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, F, T, T, E, E] [([T, T, F, F, E, F, E, E, F, T, E, T, E], [T, T, F, F, F, E, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2385 trivial)

theorem z_2387 : le (tf [T, T, F, F, F, E, E, T, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, F, E, E, E, T] [([T, T, F, F, F, E, E, E, F, T, E, E, T], [T, T, F, F, F, E, E, F, E, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2384 trivial)

theorem z_2388 : le (tf [T, T, F, F, E, F, E, T, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, F, E, E, T, E] [([T, T, F, F, E, F, E, E, F, T, E, T, E], [T, T, F, F, F, E, E, E, F, T, E, T, E]), ([T, T, F, F, E, F, E, T, F, E, E, E, T], [T, T, F, F, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2385 (And.intro z_2387 trivial))

theorem z_2389 : le (tf [T, T, F, F, E, E, F, T, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, F, E, T, E, E] [([T, T, F, F, E, E, F, E, F, T, T, E, E], [T, T, F, F, E, F, E, E, F, T, T, E, E]), ([T, T, F, F, E, E, F, T, F, E, E, T, E], [T, T, F, F, E, F, E, T, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2386 (And.intro z_2388 trivial))

theorem z_2390 : le (tf [T, T, F, F, E, T, F, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2391 : le (tf [T, T, F, F, E, T, F, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, F, E, E, T, E] [([T, T, F, F, E, E, F, T, F, E, E, T, E], [T, T, F, F, E, F, E, T, F, E, E, T, E]), ([T, T, F, F, E, T, F, E, F, E, E, E, T], [T, T, F, F, E, T, F, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2388 (And.intro z_2390 trivial))

theorem z_2392 : le (tf [T, T, F, F, E, T, F, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, F, T, E, E] [([T, T, F, F, E, E, F, T, E, F, T, E, E], [T, T, F, F, E, E, F, T, F, E, T, E, E]), ([T, T, F, F, E, T, F, E, E, F, E, T, E], [T, T, F, F, E, T, F, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2389 (And.intro z_2391 trivial))

theorem z_2393 : le (tf [T, T, F, F, F, E, E, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, F, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2394 : le (tf [T, T, F, F, F, E, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, T, E, T] [([T, T, F, F, F, E, E, E, F, E, E, T, T], [T, T, F, F, F, E, E, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2393 trivial)

theorem z_2395 : le (tf [T, T, F, F, F, E, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, F, E, E, T] [([T, T, F, F, F, E, E, E, E, F, T, E, T], [T, T, F, F, F, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2394 trivial)

theorem z_2396 : le (tf [T, T, F, F, F, E, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, T, E, E, F, E, T] [([T, T, F, F, F, E, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2395 trivial)

theorem z_2397 : le (tf [T, T, F, F, F, E, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, T, E, E, E, E, F, T] [([T, T, F, F, F, E, E, T, E, E, E, F, T], [T, T, F, F, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2396 trivial)

theorem z_2398 : le (tf [T, T, F, F, T, F, E, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, F, E, E, E, E, E, F, T] [([T, T, F, F, E, F, T, E, E, E, E, F, T], [T, T, F, F, F, E, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2397 trivial)

theorem z_2399 : le (tf [T, T, F, F, T, E, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, T, F, E] [([T, T, F, F, E, T, F, E, E, E, T, F, E], [T, T, F, F, E, T, F, E, E, F, T, E, E]), ([T, T, F, F, T, E, F, E, E, E, E, F, T], [T, T, F, F, T, F, E, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2392 (And.intro z_2398 trivial))

theorem z_2400 : le (tf [T, T, F, E, T, F, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, T, E, F, E] [([T, E, F, T, T, F, F, E, E, T, E, F, E], [T, F, E, T, T, F, F, E, E, T, E, F, E]), ([T, T, F, E, T, F, F, E, E, E, T, F, E], [T, T, F, F, T, E, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2380 (And.intro z_2399 trivial))

theorem z_2401 : le (tf [F, T, E, T, T, F, F, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, T, E, T, T, F, F, E, E, F, E, E, T] [([F, E, T, T, T, F, F, E, E, F, E, E, T], [F, E, T, T, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2346 trivial)

theorem z_2402 : le (tf [F, T, E, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, T, E, T, T, F, F, E, E, E, F, T, E] [([F, E, T, T, T, F, F, E, E, E, F, T, E], [F, E, T, T, T, F, F, E, E, F, E, T, E]), ([F, T, E, T, T, F, F, E, E, E, F, E, T], [F, T, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2347 (And.intro z_2401 trivial))

theorem z_2403 : le (tf [E, T, F, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, F, F, E, E, T, F, E, E] [([E, T, F, T, T, F, F, E, E, E, F, T, E], [F, T, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2402 trivial)

theorem z_2404 : le (tf [E, T, F, T, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, F, F, E, T, E, E, F, E] [([E, T, F, T, T, F, F, E, E, T, E, F, E], [E, T, F, T, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2403 trivial)

theorem z_2405 : le (tf [E, T, F, T, T, F, T, F, E, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, T, F, T, F, E, E, E, F, E] [([E, T, F, T, T, F, E, F, T, E, E, F, E], [E, T, F, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 trivial)

theorem z_2406 : le (tf [F, E, T, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2407 : le (tf [F, E, T, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, E, T, F, E] [([F, E, T, T, T, F, F, E, E, E, E, F, T], [F, E, T, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2406 trivial)

theorem z_2408 : le (tf [F, E, T, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, T, E, E, F] [([F, E, T, T, T, F, F, E, E, E, T, E, F], [F, E, T, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2407 trivial)

theorem z_2409 : le (tf [T, F, E, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, E, F, E, T] [([E, F, T, T, T, F, F, E, E, E, F, E, T], [F, E, T, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2406 trivial)

theorem z_2410 : le (tf [T, F, E, T, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, E, T, F, E] [([E, F, T, T, T, F, F, E, E, E, T, F, E], [F, E, T, T, T, F, F, E, E, E, T, F, E]), ([T, F, E, T, T, F, F, E, E, E, E, F, T], [T, F, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2407 (And.intro z_2409 trivial))

theorem z_2411 : le (tf [T, F, E, T, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, T, E, E, F] [([E, F, T, T, T, F, F, E, E, T, E, E, F], [F, E, T, T, T, F, F, E, E, T, E, E, F]), ([T, F, E, T, T, F, F, E, E, E, T, E, F], [T, F, E, T, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2408 (And.intro z_2410 trivial))

theorem z_2412 : le (tf [T, E, F, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, F, F, E, T, E, E, E, F] [([E, T, F, T, T, F, F, E, T, E, E, E, F], [E, T, F, T, T, F, F, E, T, E, E, F, E]), ([T, E, F, T, T, F, F, E, E, T, E, E, F], [T, F, E, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 (And.intro z_2411 trivial))

theorem z_2413 : le (tf [T, E, F, T, T, F, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, F, T, F, E, E, E, E, F] [([E, T, F, T, T, F, T, F, E, E, E, E, F], [E, T, F, T, T, F, T, F, E, E, E, F, E]), ([T, E, F, T, T, F, E, F, T, E, E, E, F], [T, E, F, T, T, F, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2405 (And.intro z_2412 trivial))

theorem z_2414 : le (tf [T, T, F, F, F, E, E, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, F, T, E] [([T, T, F, F, F, E, E, E, E, T, F, T, E], [T, T, F, F, F, E, E, E, F, T, E, T, E]), ([T, T, F, F, F, E, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2385 (And.intro z_2395 trivial))

theorem z_2415 : le (tf [T, T, F, F, E, F, E, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, T, F, E, E] [([T, T, F, F, E, F, E, E, T, E, F, T, E], [T, T, F, F, F, E, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2414 trivial)

theorem z_2416 : le (tf [T, T, F, F, E, F, E, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, F, T, E] [([T, T, F, F, E, F, E, E, T, E, F, T, E], [T, T, F, F, F, E, E, E, T, E, F, T, E]), ([T, T, F, F, E, F, E, T, E, E, F, E, T], [T, T, F, F, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2414 (And.intro z_2396 trivial))

theorem z_2417 : le (tf [T, T, F, F, E, E, F, T, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, T, F, E, E] [([T, T, F, F, E, E, F, E, T, T, F, E, E], [T, T, F, F, E, F, E, E, T, T, F, E, E]), ([T, T, F, F, E, E, F, T, E, E, F, T, E], [T, T, F, F, E, F, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2415 (And.intro z_2416 trivial))

theorem z_2418 : le (tf [T, T, F, F, E, E, F, T, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, T, E, E, F, E] [([T, T, F, F, E, E, F, T, E, T, E, F, E], [T, T, F, F, E, E, F, T, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2417 trivial)

theorem z_2419 : le (tf [T, T, F, F, E, T, F, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, T, E, F, E] [([T, T, F, F, E, E, F, T, E, T, E, F, E], [T, T, F, F, E, E, F, T, E, T, F, E, E]), ([T, T, F, F, E, T, F, E, E, E, T, F, E], [T, T, F, F, E, T, F, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2417 (And.intro z_2392 trivial))

theorem z_2420 : le (tf [T, T, F, F, E, T, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, T, E, E, E, F] [([T, T, F, F, E, E, F, T, T, E, E, E, F], [T, T, F, F, E, E, F, T, T, E, E, F, E]), ([T, T, F, F, E, T, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2418 (And.intro z_2419 trivial))

theorem z_2421 : le (tf [T, T, F, F, T, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, T, E, E, F] [([T, T, F, F, E, T, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, T, E, F, E]), ([T, T, F, F, T, E, F, E, E, E, T, E, F], [T, T, F, F, T, E, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2419 (And.intro z_2399 trivial))

theorem z_2422 : le (tf [T, T, F, F, T, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, T, E, E, E, F] [([T, T, F, F, E, T, E, F, T, E, E, E, F], [T, T, F, F, E, T, F, E, T, E, E, E, F]), ([T, T, F, F, T, E, E, F, E, T, E, E, F], [T, T, F, F, T, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2420 (And.intro z_2421 trivial))

theorem z_2423 : le (tf [T, T, F, F, E, E, F, T, T, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, T, F, E, E, E] [([T, T, F, F, E, E, F, T, E, F, T, E, E], [T, T, F, F, E, E, F, T, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2389 trivial)

theorem z_2424 : le (tf [T, T, F, F, E, E, F, E, F, T, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, F, T, T, E, E] [([T, T, F, F, E, E, F, E, F, T, E, T, E], [T, T, F, F, E, F, E, E, F, T, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2360 trivial)

theorem z_2425 : le (tf [T, T, F, F, F, E, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, F, E, T] [([T, T, F, F, F, E, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2359 trivial)

theorem z_2426 : le (tf [T, T, F, F, E, F, E, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, F, T, E] [([T, T, F, F, E, F, E, E, E, T, F, T, E], [T, T, F, F, E, F, E, E, F, T, E, T, E]), ([T, T, F, F, E, F, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2360 (And.intro z_2425 trivial))

theorem z_2427 : le (tf [T, T, F, F, E, E, F, E, T, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, T, F, E, E] [([T, T, F, F, E, E, F, E, T, E, F, T, E], [T, T, F, F, E, F, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2426 trivial)

theorem z_2428 : le (tf [T, T, F, F, E, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, F, E, T] [([T, T, F, F, E, F, E, E, T, E, F, E, T], [T, T, F, F, F, E, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2425 trivial)

theorem z_2429 : le (tf [T, T, F, F, E, E, F, T, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, F, T, E] [([T, T, F, F, E, E, F, E, T, E, F, T, E], [T, T, F, F, E, F, E, E, T, E, F, T, E]), ([T, T, F, F, E, E, F, T, E, E, F, E, T], [T, T, F, F, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2426 (And.intro z_2428 trivial))

theorem z_2430 : le (tf [T, T, F, F, E, T, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, F, E, T] [([T, T, F, F, E, E, F, T, E, E, F, E, T], [T, T, F, F, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2428 trivial)

theorem z_2431 : le (tf [T, T, F, F, T, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, E, F, T] [([T, T, F, F, E, T, F, E, E, E, E, F, T], [T, T, F, F, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2430 trivial)

theorem z_2432 : le (tf [E, F, T, T, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, T, E, E, E, F] [([E, F, T, T, T, F, F, E, E, T, E, E, F], [F, E, T, T, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2408 trivial)

theorem z_2433 : le (tf [E, F, T, T, T, F, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, T, F, E, E, E, E, F] [([E, F, T, T, T, F, E, F, T, E, E, E, F], [E, F, T, T, T, F, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2432 trivial)

theorem z_2434 : le (tf [E, F, T, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, T, E, E, E, E, F] [([E, F, T, T, T, F, F, E, T, E, E, E, F], [E, F, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2375 trivial)

theorem z_2435 : le (tf [E, F, T, T, T, F, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, T, E, F, E, E, E, F] [([E, F, T, T, T, F, E, T, F, E, E, E, F], [E, F, T, T, T, F, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 trivial)

theorem z_2436 : le (tf [F, E, T, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, T, E, E, E, E, F] [([F, E, T, T, T, F, F, E, T, E, E, E, F], [F, E, T, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2349 trivial)

theorem z_2437 : le (tf [T, F, E, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, T, E, E, E, E, F] [([E, F, T, T, T, F, F, T, E, E, E, E, F], [F, E, T, T, T, F, F, T, E, E, E, E, F]), ([T, F, E, T, T, F, F, E, T, E, E, E, F], [T, F, E, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2436 (And.intro z_2354 trivial))

theorem z_2438 : le (tf [T, T, F, E, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, T, E, E, E, E, F] [([T, E, F, T, T, F, F, T, E, E, E, E, F], [T, F, E, T, T, F, F, T, E, E, E, E, F]), ([T, T, F, E, T, F, F, E, T, E, E, E, F], [T, T, F, E, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2437 (And.intro z_2369 trivial))

theorem z_2439 : le (tf [E, T, F, T, T, F, F, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, F, F, T, E, E, E, E, F] [([E, T, F, T, T, F, F, E, T, E, E, E, F], [E, T, F, T, T, F, F, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2404 trivial)

theorem z_2440 : le (tf [E, T, F, T, T, F, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, T, F, T, E, F, E, E, E, F] [([E, T, F, T, T, F, E, T, F, E, E, E, F], [E, T, F, T, T, F, F, T, E, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 trivial)

theorem z_2441 : le (tf [T, E, F, T, T, E, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, T, E, T, F, F, E, E, E, F] [([E, T, F, T, T, E, T, F, F, E, E, E, F], [E, T, F, T, T, F, T, E, F, E, E, E, F]), ([T, E, F, T, E, T, T, F, F, E, E, E, F], [T, F, E, T, E, T, T, F, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2440 (And.intro z_1454 trivial))

theorem z_2442 : le (tf [T, T, F, E, E, T, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, T, F, F, E, E, E, F] [([T, E, F, T, E, T, T, F, F, E, E, E, F], [T, F, E, T, E, T, T, F, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1454 trivial)

theorem z_2443 : le (tf [T, T, E, F, E, T, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, T, F, F, E, E, E, F] [([T, E, T, F, E, T, T, F, F, E, E, E, F], [T, F, T, E, E, T, T, F, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1449 trivial)

theorem z_2444 : le (tf [E, T, T, F, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, E, T, F, T, E, F] [([E, T, T, F, F, E, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1677 trivial)

theorem z_2445 : le (tf [F, E, E, F, T, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, F, T, E, E, F, T] [([F, E, E, F, E, T, T, F, T, E, E, F, T], [F, E, F, E, E, T, T, F, T, E, E, F, T]), ([F, E, E, F, T, E, T, F, E, T, E, F, T], [F, E, F, E, T, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1096 (And.intro z_1123 trivial))

theorem z_2446 : le (tf [F, E, E, E, T, F, T, F, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, F, T, E, T, F, E] [([F, E, E, E, T, F, T, F, E, T, T, F, E], [F, E, E, F, T, E, T, F, E, T, T, F, E]), ([F, E, E, E, T, F, T, F, T, E, E, F, T], [F, E, E, F, T, E, T, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1147 (And.intro z_2445 trivial))

theorem z_2447 : le (tf [F, F, E, E, E, E, T, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, E, T, T, T, F, E, F, T] [([F, F, E, E, E, E, T, T, E, F, T, F, T], [F, F, E, E, E, E, T, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1931 trivial)

theorem z_2448 : le (tf [F, E, F, E, E, E, T, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, F, T, F, E] [([F, E, F, E, E, E, T, T, T, F, E, F, T], [F, F, E, E, E, E, T, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2447 trivial)

theorem z_2449 : le (tf [F, E, F, E, E, T, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, T, T, F, E, F, T] [([F, E, F, E, E, E, T, T, T, F, E, F, T], [F, F, E, E, E, E, T, T, T, F, E, F, T]), ([F, E, F, E, E, T, E, T, E, F, T, F, T], [F, E, F, E, E, T, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2447 (And.intro z_1934 trivial))

theorem z_2450 : le (tf [F, E, E, F, E, T, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, F, T, F, E] [([F, E, E, F, E, E, T, T, T, F, T, F, E], [F, E, F, E, E, E, T, T, T, F, T, F, E]), ([F, E, E, F, E, T, E, T, T, F, E, F, T], [F, E, F, E, E, T, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2448 (And.intro z_2449 trivial))

theorem z_2451 : le (tf [F, E, F, E, E, E, T, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, T, F, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2452 : le (tf [F, E, E, F, E, T, E, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, T, F, F, E, T] [([F, E, E, F, E, E, T, T, T, F, F, E, T], [F, E, F, E, E, E, T, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2451 trivial)

theorem z_2453 : le (tf [F, E, E, T, F, E, E, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, F, F, E, T] [([F, E, E, E, F, T, E, T, T, F, F, E, T], [F, E, E, F, E, T, E, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2452 trivial)

theorem z_2454 : le (tf [F, E, E, T, F, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, T, F, T, F, E] [([F, E, E, E, F, T, E, T, T, F, T, F, E], [F, E, E, F, E, T, E, T, T, F, T, F, E]), ([F, E, E, T, F, E, E, T, T, F, E, F, T], [F, E, E, T, F, E, E, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2450 (And.intro z_2453 trivial))

theorem z_2455 : le (tf [F, E, F, E, E, T, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, E, E, F, T, F, T] [([F, E, F, E, E, T, E, T, E, F, T, F, T], [F, E, F, E, E, T, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1934 trivial)

theorem z_2456 : le (tf [F, E, E, F, E, T, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, T, F, E, F, T] [([F, E, E, F, E, T, E, T, T, F, E, F, T], [F, E, F, E, E, T, E, T, T, F, E, F, T]), ([F, E, E, F, E, T, T, E, E, F, T, F, T], [F, E, F, E, E, T, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_2455 trivial))

theorem z_2457 : le (tf [F, E, F, T, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, T, E, E, F, T, F, T] [([F, E, F, E, T, E, T, E, E, F, T, F, T], [F, E, F, E, T, E, T, E, F, E, T, F, T]), ([F, E, F, T, E, E, E, T, E, F, T, F, T], [F, E, F, T, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1357 (And.intro z_1937 trivial))

theorem z_2458 : le (tf [F, E, E, T, F, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, T, F, E, F, T] [([F, E, E, E, F, T, T, E, T, F, E, F, T], [F, E, E, F, E, T, T, E, T, F, E, F, T]), ([F, E, E, T, F, E, E, T, T, F, E, F, T], [F, E, E, T, F, E, E, T, T, F, F, E, T]), ([F, E, E, T, F, E, T, E, E, F, T, F, T], [F, E, F, T, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2456 (And.intro z_2453 (And.intro z_2457 trivial)))

theorem z_2459 : le (tf [F, E, E, T, E, F, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, E, T, F, T, F, E] [([F, E, E, E, T, F, T, E, T, F, T, F, E], [F, E, E, E, T, F, T, F, T, E, T, F, E]), ([F, E, E, T, E, F, E, T, T, F, T, F, E], [F, E, E, T, F, E, E, T, T, F, T, F, E]), ([F, E, E, T, E, F, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2446 (And.intro z_2454 (And.intro z_2458 trivial)))

theorem z_2460 : le (tf [F, E, E, F, E, T, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, T, E, F, E, T, F, T] [([F, E, E, F, E, T, E, T, F, E, T, F, T], [F, E, F, E, E, T, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1934 trivial)

theorem z_2461 : le (tf [F, E, E, T, F, E, T, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, T, E, F, E, T, F, T] [([F, E, E, E, F, T, T, E, F, E, T, F, T], [F, E, E, F, E, T, T, E, F, E, T, F, T]), ([F, E, E, T, F, E, E, T, F, E, T, F, T], [F, E, F, T, E, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2460 (And.intro z_1937 trivial))

theorem z_2462 : le (tf [F, E, E, T, T, F, E, E, F, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, F, E, T, F, T] [([F, E, E, T, E, F, T, E, F, E, T, F, T], [F, E, E, T, F, E, T, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2461 trivial)

theorem z_2463 : le (tf [F, E, E, T, T, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, E, E, T, F, E, F, T] [([F, E, E, T, E, F, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, T, F, E, F, T]), ([F, E, E, T, T, F, E, E, E, F, T, F, T], [F, E, E, T, T, F, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2458 (And.intro z_2462 trivial))

theorem z_2464 : le (tf [E, F, E, T, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, E, T, F, T, F, E] [([E, F, E, T, E, F, T, E, T, F, T, F, E], [F, E, E, T, E, F, T, E, T, F, T, F, E]), ([E, F, E, T, T, F, E, E, T, F, E, F, T], [F, E, E, T, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2459 (And.intro z_2463 trivial))

theorem z_2465 : le (tf [F, E, E, E, F, T, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, E, T, F, T, F, E] [([F, E, E, E, F, T, E, T, T, F, T, F, E], [F, E, E, F, E, T, E, T, T, F, T, F, E]), ([F, E, E, E, F, T, T, E, T, F, E, F, T], [F, E, E, F, E, T, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2450 (And.intro z_2456 trivial))

theorem z_2466 : le (tf [E, F, E, T, F, E, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, E, T, F, T, F, E] [([E, F, E, E, F, T, T, E, T, F, T, F, E], [F, E, E, E, F, T, T, E, T, F, T, F, E]), ([E, F, E, T, F, E, E, T, T, F, T, F, E], [F, E, E, T, F, E, E, T, T, F, T, F, E]), ([E, F, E, T, F, E, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2465 (And.intro z_2454 (And.intro z_2458 trivial)))

theorem z_2467 : le (tf [E, T, F, F, E, E, E, T, T, F, F, E, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, F, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2468 : le (tf [E, T, F, F, E, E, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, E, T, T, F, T, F, E] [([E, T, F, F, E, E, E, T, T, F, E, F, T], [E, T, F, F, E, E, E, T, T, F, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2467 trivial)

theorem z_2469 : le (tf [F, T, F, E, E, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, F, E, E, E, E, T, E, F, T, F, T] [([F, E, F, T, E, E, E, T, E, F, T, F, T], [F, E, F, T, E, E, E, T, F, E, T, F, T]), ([F, T, F, E, E, E, E, E, T, F, T, F, T], [F, T, F, E, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1937 (And.intro z_1157 trivial))

theorem z_2470 : le (tf [F, T, E, F, E, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, T, E, E, F, T, F, T] [([F, E, T, F, E, E, T, E, E, F, T, F, T], [F, E, T, F, E, E, T, E, F, E, T, F, T]), ([F, T, E, F, E, E, E, T, E, F, T, F, T], [F, T, F, E, E, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1358 (And.intro z_2469 trivial))

theorem z_2471 : le (tf [E, T, F, F, E, E, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, F, E, E, T, E, T, F, E, F, T] [([E, T, F, F, E, E, E, T, T, F, E, F, T], [E, T, F, F, E, E, E, T, T, F, F, E, T]), ([E, T, F, F, E, E, T, E, E, F, T, F, T], [F, T, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2467 (And.intro z_2470 trivial))

theorem z_2472 : le (tf [E, T, F, E, F, E, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, E, T, F, T, F, E] [([E, E, F, T, F, E, T, E, T, F, T, F, E], [E, F, E, T, F, E, T, E, T, F, T, F, E]), ([E, T, F, E, F, E, E, T, T, F, T, F, E], [E, T, F, F, E, E, E, T, T, F, T, F, E]), ([E, T, F, E, F, E, T, E, T, F, E, F, T], [E, T, F, F, E, E, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2466 (And.intro z_2468 (And.intro z_2471 trivial)))

theorem z_2473 : le (tf [F, E, E, T, E, F, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, F, T, E, E, F, T] [([F, E, E, E, T, F, T, F, T, E, E, F, T], [F, E, E, F, T, E, T, F, T, E, E, F, T]), ([F, E, E, T, E, F, T, F, E, T, E, F, T], [F, E, E, T, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2445 (And.intro z_1082 trivial))

theorem z_2474 : le (tf [E, F, E, T, T, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, F, T, E, E, F, T] [([E, F, E, T, E, F, T, F, T, E, E, F, T], [F, E, E, T, E, F, T, F, T, E, E, F, T]), ([E, F, E, T, T, F, E, F, E, T, E, F, T], [F, E, E, T, T, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2473 (And.intro z_1084 trivial))

theorem z_2475 : le (tf [F, E, E, E, F, T, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, F, T, E, E, F, T] [([F, E, E, E, F, T, T, F, E, T, E, F, T], [F, E, E, F, E, T, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1076 trivial)

theorem z_2476 : le (tf [E, F, E, T, F, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, F, T, E, E, F, T] [([E, F, E, E, F, T, T, F, T, E, E, F, T], [F, E, E, E, F, T, T, F, T, E, E, F, T]), ([E, F, E, T, F, E, T, F, E, T, E, F, T], [F, E, E, T, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2475 (And.intro z_1082 trivial))

theorem z_2477 : le (tf [E, T, F, E, F, E, T, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, F, T, E, E, F, T] [([E, E, F, T, F, E, T, F, T, E, E, F, T], [E, F, E, T, F, E, T, F, T, E, E, F, T]), ([E, T, F, E, F, E, T, F, E, T, E, F, T], [F, T, E, E, F, E, T, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2476 (And.intro z_1161 trivial))

theorem z_2478 : le (tf [E, T, F, E, T, F, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, F, T, E, E, F, T] [([E, E, F, T, T, F, E, F, T, E, E, F, T], [E, F, E, T, T, F, E, F, T, E, E, F, T]), ([E, T, F, E, E, F, T, F, T, E, E, F, T], [E, T, F, E, F, E, T, F, T, E, E, F, T]), ([E, T, F, E, T, F, E, F, E, T, E, F, T], [F, T, E, E, T, F, E, F, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2474 (And.intro z_2477 (And.intro z_1222 trivial)))

theorem z_2479 : le (tf [E, T, F, E, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, E, T, F, T, F, E] [([E, E, F, T, T, F, E, E, T, F, T, F, E], [E, F, E, T, T, F, E, E, T, F, T, F, E]), ([E, T, F, E, E, F, T, E, T, F, T, F, E], [E, T, F, E, F, E, T, E, T, F, T, F, E]), ([E, T, F, E, T, F, E, E, T, F, E, F, T], [E, T, F, E, T, F, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2464 (And.intro z_2472 (And.intro z_2478 trivial)))

theorem z_2480 : le (tf [F, E, T, E, F, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, T, T, F, E, F, T] [([F, E, E, T, F, E, E, T, T, F, E, F, T], [F, E, E, T, F, E, E, T, T, F, F, E, T]), ([F, E, T, E, F, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2453 (And.intro z_1955 trivial))

theorem z_2481 : le (tf [F, E, T, E, E, F, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, T, F, T, F, E] [([F, E, E, T, E, F, E, T, T, F, T, F, E], [F, E, E, T, F, E, E, T, T, F, T, F, E]), ([F, E, T, E, E, F, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2454 (And.intro z_2480 trivial))

theorem z_2482 : le (tf [T, F, E, E, F, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, T, T, F, E, F, T] [([E, F, T, E, F, E, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, T, T, F, E, F, T]), ([T, F, E, E, F, E, E, T, E, F, T, F, T], [T, F, E, E, F, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2480 (And.intro z_1959 trivial))

theorem z_2483 : le (tf [T, F, E, E, E, F, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, T, F, T, F, E] [([E, F, T, E, E, F, E, T, T, F, T, F, E], [F, E, T, E, E, F, E, T, T, F, T, F, E]), ([T, F, E, E, E, F, E, T, T, F, E, F, T], [T, F, E, E, F, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2481 (And.intro z_2482 trivial))

theorem z_2484 : le (tf [F, E, T, E, F, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, T, E, E, F, T, F, T] [([F, E, E, T, F, E, T, E, E, F, T, F, T], [F, E, F, T, E, E, T, E, E, F, T, F, T]), ([F, E, T, E, F, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2457 (And.intro z_1955 trivial))

theorem z_2485 : le (tf [F, E, T, E, E, F, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, T, E, T, F, E, F, T] [([F, E, E, T, E, F, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, T, F, E, F, T]), ([F, E, T, E, E, F, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, T, T, F, E, F, T]), ([F, E, T, E, E, F, T, E, E, F, T, F, T], [F, E, T, E, F, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2458 (And.intro z_2480 (And.intro z_2484 trivial)))

theorem z_2486 : le (tf [T, F, E, E, F, E, T, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, T, E, E, F, T, F, T] [([E, F, T, E, F, E, T, E, E, F, T, F, T], [F, E, T, E, F, E, T, E, E, F, T, F, T]), ([T, F, E, E, F, E, E, T, E, F, T, F, T], [T, F, E, E, F, E, E, T, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2484 (And.intro z_1959 trivial))

theorem z_2487 : le (tf [T, F, E, E, E, F, T, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, T, E, T, F, E, F, T] [([E, F, T, E, E, F, T, E, T, F, E, F, T], [F, E, T, E, E, F, T, E, T, F, E, F, T]), ([T, F, E, E, E, F, E, T, T, F, E, F, T], [T, F, E, E, F, E, E, T, T, F, E, F, T]), ([T, F, E, E, E, F, T, E, E, F, T, F, T], [T, F, E, E, F, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2485 (And.intro z_2482 (And.intro z_2486 trivial)))

theorem z_2488 : le (tf [T, E, F, E, E, F, T, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, E, T, F, T, F, E] [([E, T, F, E, E, F, T, E, T, F, T, F, E], [E, T, F, E, F, E, T, E, T, F, T, F, E]), ([T, E, F, E, E, F, E, T, T, F, T, F, E], [T, F, E, E, E, F, E, T, T, F, T, F, E]), ([T, E, F, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, E, F, T, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2472 (And.intro z_2483 (And.intro z_2487 trivial)))

theorem z_2489 : le (tf [F, E, T, E, T, F, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, F, T, F, T] [([F, E, E, T, T, F, E, E, E, F, T, F, T], [F, E, E, T, T, F, E, E, F, E, T, F, T]), ([F, E, T, E, E, F, T, E, E, F, T, F, T], [F, E, T, E, F, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2462 (And.intro z_2484 trivial))

theorem z_2490 : le (tf [T, F, E, E, T, F, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, F, T, F, T] [([E, F, T, E, T, F, E, E, E, F, T, F, T], [F, E, T, E, T, F, E, E, E, F, T, F, T]), ([T, F, E, E, E, F, T, E, E, F, T, F, T], [T, F, E, E, F, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2489 (And.intro z_2486 trivial))

theorem z_2491 : le (tf [T, E, F, E, T, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, T, F, E, E, T, F, E, F, T] [([E, T, F, E, T, F, E, E, T, F, E, F, T], [E, T, F, E, T, F, E, F, T, E, E, F, T]), ([T, E, F, E, E, F, T, E, T, F, E, F, T], [T, F, E, E, E, F, T, E, T, F, E, F, T]), ([T, E, F, E, T, F, E, E, E, F, T, F, T], [T, F, E, E, T, F, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2478 (And.intro z_2487 (And.intro z_2490 trivial)))

theorem z_2492 : le (tf [T, E, E, F, T, F, E, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, E, T, F, T, F, E] [([E, T, E, F, T, F, E, E, T, F, T, F, E], [E, T, F, E, T, F, E, E, T, F, T, F, E]), ([T, E, E, F, E, F, T, E, T, F, T, F, E], [T, E, F, E, E, F, T, E, T, F, T, F, E]), ([T, E, E, F, T, F, E, E, T, F, E, F, T], [T, E, F, E, T, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2479 (And.intro z_2488 (And.intro z_2491 trivial)))

theorem z_2493 : le (tf [T, E, T, F, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, E, T, F, T, E, F] [([E, T, T, F, E, F, E, E, T, F, T, E, F], [E, T, T, F, F, E, E, E, T, F, T, E, F]), ([T, E, E, F, T, F, E, E, T, F, T, E, F], [T, E, E, F, T, F, E, E, T, F, T, F, E]), ([T, E, T, F, E, F, E, E, T, F, E, T, F], [T, E, T, F, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2444 (And.intro z_2492 (And.intro z_1705 trivial)))

theorem z_2494 : le (tf [F, E, T, T, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, F, E, E, E, F, T, T, F] [([F, E, T, E, T, F, E, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2207 trivial)

theorem z_2495 : le (tf [T, F, E, T, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, E, E, E, F, T, T, F] [([E, F, T, T, E, F, E, E, E, F, T, T, F], [F, E, T, T, E, F, E, E, E, F, T, T, F]), ([T, F, E, E, T, F, E, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2494 (And.intro z_2208 trivial))

theorem z_2496 : le (tf [T, T, F, E, E, F, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, E, F, T, T, F] [([T, E, F, T, E, F, E, E, E, F, T, T, F], [T, F, E, T, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2495 trivial)

theorem z_2497 : le (tf [T, T, E, F, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, F, E, T, F] [([T, E, T, F, E, F, E, E, T, F, E, T, F], [T, E, T, F, F, E, E, E, T, F, E, T, F]), ([T, T, E, F, E, F, E, E, E, F, T, T, F], [T, T, F, E, E, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1705 (And.intro z_2496 trivial))

theorem z_2498 : le (tf [T, T, E, F, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, T, F, T, E, F] [([T, E, T, F, E, E, F, E, T, F, T, E, F], [T, E, T, F, E, F, E, E, T, F, T, E, F]), ([T, T, E, F, E, E, F, E, T, F, E, T, F], [T, T, E, F, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2493 (And.intro z_2497 trivial))

theorem z_2499 : le (tf [F, E, F, E, T, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, F, E, E, E, F, T, T] [([F, E, F, E, T, E, F, T, E, E, F, T, T], [F, F, E, E, T, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1234 trivial)

theorem z_2500 : le (tf [F, E, E, F, T, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, E, T, F, E, T] [([F, E, E, F, T, E, F, T, E, T, F, E, T], [F, E, F, E, T, E, F, T, E, T, F, E, T]), ([F, E, E, F, T, T, F, E, E, E, F, T, T], [F, E, F, E, T, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1264 (And.intro z_2499 trivial))

theorem z_2501 : le (tf [F, E, T, F, E, T, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, F, E, E, E, F, T, T] [([F, E, E, F, T, T, F, E, E, E, F, T, T], [F, E, F, E, T, T, F, E, E, E, F, T, T]), ([F, E, T, F, E, E, F, T, E, E, F, T, T], [F, F, T, E, E, E, F, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2499 (And.intro z_1271 trivial))

theorem z_2502 : le (tf [E, F, T, F, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, E, T, F, E, T] [([E, F, E, F, T, T, F, E, E, T, F, E, T], [F, E, E, F, T, T, F, E, E, T, F, E, T]), ([E, F, T, F, E, E, F, T, E, T, F, E, T], [F, E, T, F, E, E, F, T, E, T, F, E, T]), ([E, F, T, F, E, T, F, E, E, E, F, T, T], [F, E, T, F, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2500 (And.intro z_1272 (And.intro z_2501 trivial)))

theorem z_2503 : le (tf [F, E, T, T, F, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, F, E, E, E, F, T, T] [([F, E, T, E, F, T, F, E, E, E, F, T, T], [F, E, T, F, E, T, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2501 trivial)

theorem z_2504 : le (tf [E, F, T, T, F, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, F, E, E, T, F, E, T] [([E, F, T, E, F, T, F, E, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, T, F, E, T]), ([E, F, T, T, F, E, F, E, E, E, F, T, T], [F, E, T, T, F, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2502 (And.intro z_2503 trivial))

theorem z_2505 : le (tf [T, F, F, E, F, E, E, E, E, T, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, E, T, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2506 : le (tf [T, F, F, E, E, F, E, E, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, E, T, E, F, T, T] [([T, F, F, E, E, F, E, E, E, T, F, T, T], [T, F, F, E, F, E, E, E, E, T, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2505 trivial)

theorem z_2507 : le (tf [T, F, F, E, E, E, F, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, E, T, T, F, E, T] [([T, F, F, E, E, E, F, E, T, E, F, T, T], [T, F, F, E, E, F, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2506 trivial)

theorem z_2508 : le (tf [T, F, F, F, E, E, E, F, E, E, T, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, F, E, E, T, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2509 : le (tf [T, F, F, F, E, E, E, E, F, T, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, F, T, E, T, T] [([T, F, F, F, E, E, E, E, F, E, T, T, T], [T, F, F, F, E, E, E, F, E, E, T, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2508 trivial)

theorem z_2510 : le (tf [T, F, F, F, E, E, E, E, T, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, E, F, T, T] [([T, F, F, F, E, E, E, E, E, T, F, T, T], [T, F, F, F, E, E, E, E, F, T, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2509 trivial)

theorem z_2511 : le (tf [T, F, F, E, F, E, E, T, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, E, F, T, T] [([T, F, F, E, F, E, E, E, T, E, F, T, T], [T, F, F, F, E, E, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2510 trivial)

theorem z_2512 : le (tf [T, F, F, E, E, F, T, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, E, F, T, T] [([T, F, F, E, E, F, E, T, E, E, F, T, T], [T, F, F, E, F, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2511 trivial)

theorem z_2513 : le (tf [T, F, F, E, E, E, T, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, E, T, F, E, T] [([T, F, F, E, E, E, E, F, T, T, F, E, T], [T, F, F, E, E, E, F, E, T, T, F, E, T]), ([T, F, F, E, E, E, T, F, E, E, F, T, T], [T, F, F, E, E, F, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2507 (And.intro z_2512 trivial))

theorem z_2514 : le (tf [T, F, F, E, E, T, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, E, E, F, T, T] [([T, F, F, E, E, E, T, F, E, E, F, T, T], [T, F, F, E, E, F, T, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2512 trivial)

theorem z_2515 : le (tf [T, F, E, F, E, T, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, F, E, T, F, E, T] [([E, F, T, F, E, T, E, F, E, T, F, E, T], [E, F, T, F, E, T, F, E, E, T, F, E, T]), ([T, F, E, F, E, E, T, F, E, T, F, E, T], [T, F, F, E, E, E, T, F, E, T, F, E, T]), ([T, F, E, F, E, T, E, F, E, E, F, T, T], [T, F, F, E, E, T, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2502 (And.intro z_2513 (And.intro z_2514 trivial)))

theorem z_2516 : le (tf [T, F, F, T, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, E, F, T, T] [([T, F, F, E, T, E, E, F, E, E, F, T, T], [T, F, F, E, T, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1400 trivial)

theorem z_2517 : le (tf [T, F, E, T, F, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, F, E, T, F, E, T] [([E, F, T, T, F, E, E, F, E, T, F, E, T], [E, F, T, T, F, E, F, E, E, T, F, E, T]), ([T, F, E, E, F, T, E, F, E, T, F, E, T], [T, F, E, F, E, T, E, F, E, T, F, E, T]), ([T, F, E, T, F, E, E, F, E, E, F, T, T], [T, F, F, T, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2504 (And.intro z_2515 (And.intro z_2516 trivial)))

theorem z_2518 : le (tf [T, T, F, F, E, E, E, F, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2519 : le (tf [T, T, F, E, F, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, F, E, T, F, E, T] [([T, E, F, T, F, E, E, F, E, T, F, E, T], [T, F, E, T, F, E, E, F, E, T, F, E, T]), ([T, T, F, E, F, E, E, F, E, E, F, T, T], [T, T, F, F, E, E, E, F, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2517 (And.intro z_2518 trivial))

theorem z_2520 : le (tf [T, T, E, F, F, E, E, F, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, E, T, F, T, E] [([T, E, T, F, F, E, E, F, E, T, F, T, E], [T, E, T, F, F, E, F, E, E, T, F, T, E]), ([T, T, E, F, F, E, E, F, E, T, F, E, T], [T, T, F, E, F, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1403 (And.intro z_2519 trivial))

theorem z_2521 : le (tf [T, T, E, F, F, E, E, F, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, T, E, E, T, F] [([T, E, T, F, F, E, E, F, T, E, E, T, F], [T, E, T, F, F, E, F, E, T, E, E, T, F]), ([T, T, E, F, F, E, E, F, E, T, E, T, F], [T, T, E, F, F, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1405 (And.intro z_2520 trivial))

theorem z_2522 : le (tf [T, T, E, F, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, T, E, F, E, T, F] [([T, E, T, F, F, E, E, T, E, F, E, T, F], [T, E, T, F, F, E, E, T, F, E, E, T, F]), ([T, T, E, F, F, E, E, E, T, F, E, T, F], [T, T, E, F, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1411 (And.intro z_2521 trivial))

theorem z_2523 : le (tf [T, T, E, F, E, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, E, E, F, E, T, F] [([T, E, T, F, E, F, T, E, E, F, E, T, F], [T, E, T, F, F, E, T, E, E, F, E, T, F]), ([T, T, E, F, E, F, E, T, E, F, E, T, F], [T, T, E, F, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1427 (And.intro z_2522 trivial))

theorem z_2524 : le (tf [T, T, E, F, E, E, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, F, T, E, F] [([T, E, T, F, E, E, T, F, E, F, T, E, F], [T, E, T, F, E, F, T, E, E, F, T, E, F]), ([T, T, E, F, E, E, E, F, T, F, T, E, F], [T, T, E, F, E, E, F, E, T, F, T, E, F]), ([T, T, E, F, E, E, T, F, E, F, E, T, F], [T, T, E, F, E, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1999 (And.intro z_2498 (And.intro z_2523 trivial)))

theorem z_2525 : le (tf [T, T, E, E, F, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, F, T, F, E, E, F] [([T, E, T, E, F, E, T, F, T, F, E, E, F], [T, E, T, F, E, E, T, F, T, F, E, E, F]), ([T, T, E, E, F, E, T, F, E, F, T, E, F], [T, T, E, F, E, E, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2000 (And.intro z_2524 trivial))

theorem z_2526 : le (tf [T, T, E, F, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, F, T, E, F] [([T, E, T, F, F, E, E, E, T, F, T, E, F], [T, E, T, F, F, E, E, F, T, E, T, E, F]), ([T, T, E, F, F, E, E, E, T, F, E, T, F], [T, T, E, F, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1406 (And.intro z_2521 trivial))

theorem z_2527 : le (tf [T, T, E, F, E, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, F, T, E, F] [([T, E, T, F, E, F, E, T, E, F, T, E, F], [T, E, T, F, F, E, E, T, E, F, T, E, F]), ([T, T, E, F, E, F, E, E, T, F, T, E, F], [T, T, E, F, F, E, E, E, T, F, T, E, F]), ([T, T, E, F, E, F, E, T, E, F, E, T, F], [T, T, E, F, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1412 (And.intro z_2526 (And.intro z_2522 trivial)))

theorem z_2528 : le (tf [T, T, E, F, F, E, E, F, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, F, E, E, T, T, F] [([T, E, T, F, F, E, E, F, E, E, T, T, F], [T, E, T, F, F, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1409 trivial)

theorem z_2529 : le (tf [T, T, E, F, F, E, E, E, F, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, F, T, E, T, F] [([T, E, T, F, F, E, E, E, F, T, E, T, F], [T, E, T, F, F, E, E, F, E, T, E, T, F]), ([T, T, E, F, F, E, E, E, F, E, T, T, F], [T, T, E, F, F, E, E, F, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1410 (And.intro z_2528 trivial))

theorem z_2530 : le (tf [T, T, E, F, E, F, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, F, E, E, T, F] [([T, E, T, F, E, F, E, T, F, E, E, T, F], [T, E, T, F, F, E, E, T, F, E, E, T, F]), ([T, T, E, F, E, F, E, E, F, T, E, T, F], [T, T, E, F, F, E, E, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1411 (And.intro z_2529 trivial))

theorem z_2531 : le (tf [T, T, E, F, E, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, F, E, E, T, F] [([T, E, T, F, E, T, F, E, F, E, E, T, F], [T, E, T, F, F, T, E, E, F, E, E, T, F]), ([T, T, E, F, E, E, F, T, F, E, E, T, F], [T, T, E, F, E, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1423 (And.intro z_2530 trivial))

theorem z_2532 : le (tf [T, T, E, F, E, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, F, T, E, F] [([T, E, T, F, E, T, F, E, E, F, T, E, F], [T, E, T, F, E, T, F, E, F, E, T, E, F]), ([T, T, E, F, E, E, F, T, E, F, T, E, F], [T, T, E, F, E, F, E, T, E, F, T, E, F]), ([T, T, E, F, E, T, F, E, E, F, E, T, F], [T, T, E, F, E, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1424 (And.intro z_2527 (And.intro z_2531 trivial)))

theorem z_2533 : le (tf [T, T, E, F, T, E, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, F, E, E, F, E, T, F] [([T, E, T, F, T, E, F, E, E, F, E, T, F], [T, E, T, F, T, F, E, E, E, F, E, T, F]), ([T, T, E, F, E, T, F, E, E, F, E, T, F], [T, T, E, F, E, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1428 (And.intro z_2531 trivial))

theorem z_2534 : le (tf [T, T, E, F, T, E, E, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, F, E, F, T, E, F] [([T, E, T, F, T, E, E, F, E, F, T, E, F], [T, E, T, F, T, E, F, E, E, F, T, E, F]), ([T, T, E, F, E, T, E, F, E, F, T, E, F], [T, T, E, F, E, T, F, E, E, F, T, E, F]), ([T, T, E, F, T, E, E, F, E, F, E, T, F], [T, T, E, F, T, E, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1429 (And.intro z_2532 (And.intro z_2533 trivial)))

theorem z_2535 : le (tf [T, T, E, E, T, F, E, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, F, T, F, E, E, F] [([T, E, T, E, T, F, E, F, T, F, E, E, F], [T, E, T, F, T, E, E, F, T, F, E, E, F]), ([T, T, E, E, E, F, T, F, T, F, E, E, F], [T, T, E, E, F, E, T, F, T, F, E, E, F]), ([T, T, E, E, T, F, E, F, E, F, T, E, F], [T, T, E, F, T, E, E, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1430 (And.intro z_2525 (And.intro z_2534 trivial)))

theorem z_2536 : le (tf [F, E, T, T, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, F, T, T, F] [([F, E, T, E, T, E, F, E, E, F, T, T, F], [F, E, T, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2298 trivial)

theorem z_2537 : le (tf [E, F, T, T, E, E, F, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, T, F, E, T, F] [([E, F, T, E, T, E, F, E, T, F, E, T, F], [E, F, T, E, T, F, E, E, T, F, E, T, F]), ([E, F, T, T, E, E, F, E, E, F, T, T, F], [F, E, T, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2299 (And.intro z_2536 trivial))

theorem z_2538 : le (tf [T, F, E, T, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, T, T, F] [([E, F, T, T, E, E, F, E, E, F, T, T, F], [F, E, T, T, E, E, F, E, E, F, T, T, F]), ([T, F, E, E, T, E, F, E, E, F, T, T, F], [T, F, E, E, T, F, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2536 (And.intro z_2304 trivial))

theorem z_2539 : le (tf [T, F, E, T, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, T, F, E, T, F] [([E, F, T, T, E, E, E, F, T, F, E, T, F], [E, F, T, T, E, E, F, E, T, F, E, T, F]), ([T, F, E, E, T, E, E, F, T, F, E, T, F], [T, F, E, E, T, E, F, E, T, F, E, T, F]), ([T, F, E, T, E, E, E, F, E, F, T, T, F], [T, F, E, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2537 (And.intro z_2305 (And.intro z_2538 trivial)))

theorem z_2540 : le (tf [T, T, F, E, E, E, F, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, E, F, T, T, F] [([T, E, F, T, E, E, F, E, E, F, T, T, F], [T, F, E, T, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2538 trivial)

theorem z_2541 : le (tf [T, T, F, E, E, E, E, F, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, T, F, E, T, F] [([T, E, F, T, E, E, E, F, T, F, E, T, F], [T, F, E, T, E, E, E, F, T, F, E, T, F]), ([T, T, F, E, E, E, E, F, E, F, T, T, F], [T, T, F, E, E, E, F, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2539 (And.intro z_2540 trivial))

theorem z_2542 : le (tf [T, T, E, F, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, T, F, T, E, F] [([T, E, T, F, E, E, E, F, T, F, T, E, F], [T, F, T, E, E, E, E, F, T, F, T, E, F]), ([T, T, E, F, E, E, E, F, T, F, E, T, F], [T, T, F, E, E, E, E, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2340 (And.intro z_2541 trivial))

theorem z_2543 : le (tf [T, T, E, F, E, E, T, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, F, E, T, F] [([T, E, T, F, E, E, T, F, E, F, E, T, F], [T, F, T, E, E, E, T, F, E, F, E, T, F]), ([T, T, E, F, E, E, E, F, T, F, E, T, F], [T, T, F, E, E, E, E, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2343 (And.intro z_2541 trivial))

theorem z_2544 : le (tf [T, T, E, E, F, E, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, F, E, F, T, E, F] [([T, E, T, E, F, E, T, F, E, F, T, E, F], [T, E, T, F, E, E, T, F, E, F, T, E, F]), ([T, T, E, E, F, E, E, F, T, F, T, E, F], [T, T, E, F, E, E, E, F, T, F, T, E, F]), ([T, T, E, E, F, E, T, F, E, F, E, T, F], [T, T, E, F, E, E, T, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2344 (And.intro z_2542 (And.intro z_2543 trivial)))

theorem z_2545 : le (tf [E, F, T, T, E, F, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, T, E, F, E, T, F] [([E, F, T, E, T, F, E, T, E, F, E, T, F], [E, F, T, F, T, E, E, T, E, F, E, T, F]), ([E, F, T, T, E, F, E, E, T, F, E, T, F], [E, F, T, T, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1514 (And.intro z_1841 trivial))

theorem z_2546 : le (tf [E, F, T, T, E, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, T, F, E, E, F, E, T, F] [([E, F, T, E, T, T, F, E, E, F, E, T, F], [E, F, T, E, T, T, F, E, F, E, E, T, F]), ([E, F, T, T, E, E, F, T, E, F, E, T, F], [E, F, T, T, E, F, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1534 (And.intro z_2545 trivial))

theorem z_2547 : le (tf [T, F, E, T, E, T, E, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, E, F, E, F, E, T, F] [([E, F, T, T, E, T, E, F, E, F, E, T, F], [E, F, T, T, E, T, F, E, E, F, E, T, F]), ([T, F, E, E, T, T, E, F, E, F, E, T, F], [T, F, E, E, T, T, F, E, E, F, E, T, F]), ([T, F, E, T, E, E, T, F, E, F, E, T, F], [T, F, E, T, E, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2546 (And.intro z_1535 (And.intro z_2342 trivial)))

theorem z_2548 : le (tf [T, T, F, F, E, E, E, E, F, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, F, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2549 : le (tf [T, T, F, F, E, E, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, E, T, F, E, T, F] [([T, T, F, F, E, E, E, E, E, F, T, T, F], [T, T, F, F, E, E, E, E, F, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2548 trivial)

theorem z_2550 : le (tf [T, T, F, E, F, E, E, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, T, E, F, E, T, F] [([T, E, F, T, F, E, E, T, E, F, E, T, F], [T, F, E, T, F, E, E, T, E, F, E, T, F]), ([T, T, F, E, F, E, E, E, T, F, E, T, F], [T, T, F, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1602 (And.intro z_2549 trivial))

theorem z_2551 : le (tf [T, T, F, E, E, F, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, T, E, E, F, E, T, F] [([T, E, F, T, E, F, T, E, E, F, E, T, F], [T, F, E, T, E, F, T, E, E, F, E, T, F]), ([T, T, F, E, E, F, E, T, E, F, E, T, F], [T, T, F, E, F, E, E, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2342 (And.intro z_2550 trivial))

theorem z_2552 : le (tf [T, T, F, E, E, T, E, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, E, F, E, F, E, T, F] [([T, E, F, T, E, T, E, F, E, F, E, T, F], [T, F, E, T, E, T, E, F, E, F, E, T, F]), ([T, T, F, E, E, E, T, F, E, F, E, T, F], [T, T, F, E, E, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2547 (And.intro z_2551 trivial))

theorem z_2553 : le (tf [T, T, E, F, T, E, E, F, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, F, E, F, E, T, F] [([T, E, T, F, T, E, E, F, E, F, E, T, F], [T, F, T, E, T, E, E, F, E, F, E, T, F]), ([T, T, E, F, E, T, E, F, E, F, E, T, F], [T, T, F, E, E, T, E, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1643 (And.intro z_2552 trivial))

theorem z_2554 : le (tf [T, T, E, E, T, F, E, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, F, E, F, T, E, F] [([T, E, T, E, T, F, E, F, E, F, T, E, F], [T, E, T, F, T, E, E, F, E, F, T, E, F]), ([T, T, E, E, E, F, T, F, E, F, T, E, F], [T, T, E, E, F, E, T, F, E, F, T, E, F]), ([T, T, E, E, T, F, E, F, E, F, E, T, F], [T, T, E, F, T, E, E, F, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1644 (And.intro z_2544 (And.intro z_2553 trivial)))

theorem z_2555 : le (tf [E, T, T, F, T, E, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, F, E, T, E, E, F, F] [([E, T, T, F, E, T, F, E, T, E, E, F, F], [E, T, T, F, E, T, F, E, T, E, F, E, F]), ([E, T, T, F, T, E, F, E, E, T, E, F, F], [E, T, T, F, T, E, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1683 (And.intro z_1702 trivial))

theorem z_2556 : le (tf [E, T, T, F, T, E, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, T, F, E, E, E, F, F] [([E, T, T, F, E, T, T, F, E, E, E, F, F], [E, T, T, F, E, T, T, F, E, E, F, E, F]), ([E, T, T, F, T, E, E, F, T, E, E, F, F], [E, T, T, F, T, E, F, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1684 (And.intro z_2555 trivial))

theorem z_2557 : le (tf [E, E, T, T, T, F, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, T, F, F, E, E, E, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2558 : le (tf [E, E, T, T, T, F, F, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2559 : le (tf [E, E, T, T, T, F, F, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, E, F, E, T, F, E] [([E, E, T, T, T, F, F, E, F, E, E, F, T], [E, E, T, T, T, F, F, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2558 trivial)

theorem z_2560 : le (tf [E, E, T, T, T, F, F, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, E, T, F, E, F, E] [([E, E, T, T, T, F, F, E, E, F, T, F, E], [E, E, T, T, T, F, F, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2559 trivial)

theorem z_2561 : le (tf [E, E, T, T, T, F, F, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2562 : le (tf [E, E, T, T, T, F, F, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, E, T, T, T, F, F, F, E, E, F, T, E] [([E, E, T, T, T, F, F, F, E, E, F, E, T], [E, E, T, T, T, F, F, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2561 trivial)

theorem z_2563 : le (tf [E, T, E, T, T, F, F, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, F, E, E, E, T, F] [([E, E, T, T, T, F, F, F, E, E, E, T, F], [E, E, T, T, T, F, F, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2562 trivial)

theorem z_2564 : le (tf [E, T, E, T, T, F, F, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, E, F, E, T, E, F] [([E, E, T, T, T, F, F, E, F, E, T, E, F], [E, E, T, T, T, F, F, E, F, E, T, F, E]), ([E, T, E, T, T, F, F, E, F, E, E, T, F], [E, T, E, T, T, F, F, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2559 (And.intro z_2563 trivial))

theorem z_2565 : le (tf [E, T, E, T, T, F, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, F, E, T, F, E, E, F] [([E, E, T, T, T, F, F, E, T, F, E, E, F], [E, E, T, T, T, F, F, E, T, F, E, F, E]), ([E, T, E, T, T, F, F, E, E, F, T, E, F], [E, T, E, T, T, F, F, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2560 (And.intro z_2564 trivial))

theorem z_2566 : le (tf [E, T, E, T, T, F, T, F, E, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, E, T, T, F, T, F, E, F, E, E, F] [([E, E, T, T, T, F, T, F, E, F, E, E, F], [E, E, T, T, T, F, T, F, F, E, E, E, F]), ([E, T, E, T, T, F, E, F, T, F, E, E, F], [E, T, E, T, T, F, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2557 (And.intro z_2565 trivial))

theorem z_2567 : le (tf [F, T, E, F, T, E, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, T, E, E, E, E, F, T, F, T] [([F, E, T, F, T, E, E, E, E, F, T, F, T], [F, E, T, F, T, E, E, E, F, E, T, F, T]), ([F, T, E, F, E, T, E, E, E, F, T, F, T], [F, T, E, F, E, T, E, E, F, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1374 (And.intro z_1906 trivial))

theorem z_2568 : le (tf [F, T, E, T, E, F, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, T, E, F, E, E, E, F, T, F, T] [([F, E, T, T, E, F, E, E, E, F, T, F, T], [F, E, T, T, E, F, E, E, F, E, T, F, T]), ([F, T, E, E, T, F, E, E, E, F, T, F, T], [F, T, E, F, T, E, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1970 (And.intro z_2567 trivial))

theorem z_2569 : le (tf [E, T, F, T, E, F, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, T, F, E, F, T] [([E, T, F, E, T, F, E, E, T, F, E, F, T], [E, T, F, E, T, F, E, F, T, E, E, F, T]), ([E, T, F, T, E, F, E, E, E, F, T, F, T], [F, T, E, T, E, F, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2478 (And.intro z_2568 trivial))

theorem z_2570 : le (tf [E, T, F, T, E, E, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, F, E, T, F, T, F, E] [([E, T, F, E, T, E, F, E, T, F, T, F, E], [E, T, F, E, T, F, E, E, T, F, T, F, E]), ([E, T, F, T, E, E, F, E, T, F, E, F, T], [E, T, F, T, E, F, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2479 (And.intro z_2569 trivial))

theorem z_2571 : le (tf [E, T, F, T, E, F, T, E, E, F, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, T, E, E, F, E, F, T] [([E, T, F, E, T, F, T, E, E, F, E, F, T], [E, T, F, E, T, F, T, E, F, E, E, F, T]), ([E, T, F, T, E, F, E, T, E, F, E, F, T], [E, T, F, T, E, F, E, T, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1992 (And.intro z_1910 trivial))

theorem z_2572 : le (tf [E, T, F, T, E, E, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, E, F, T, F, E] [([E, T, F, E, T, E, T, F, E, F, T, F, E], [E, T, F, E, T, F, T, E, E, F, T, F, E]), ([E, T, F, T, E, E, E, F, T, F, T, F, E], [E, T, F, T, E, E, F, E, T, F, T, F, E]), ([E, T, F, T, E, E, T, F, E, F, E, F, T], [E, T, F, T, E, F, T, E, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1993 (And.intro z_2570 (And.intro z_2571 trivial)))

theorem z_2573 : le (tf [E, T, F, T, E, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, F, T, F, E, E, F] [([E, T, F, E, T, E, T, F, T, F, E, E, F], [E, T, F, E, T, F, T, E, T, F, E, E, F]), ([E, T, F, T, E, E, T, F, E, F, T, E, F], [E, T, F, T, E, E, T, F, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1994 (And.intro z_2572 trivial))

theorem z_2574 : le (tf [F, E, E, E, T, T, T, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, F, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2575 : le (tf [F, E, E, E, T, T, T, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, F, E, F, T, E] [([F, E, E, E, T, T, T, F, F, E, F, E, T], [F, E, E, E, T, T, T, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2574 trivial)

theorem z_2576 : le (tf [F, E, E, E, T, T, T, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, F, E, T, E, F] [([F, E, E, E, T, T, T, F, F, E, E, T, F], [F, E, E, E, T, T, T, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 trivial)

theorem z_2577 : le (tf [F, E, E, E, T, T, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, T, F, E, E, F] [([F, E, E, E, T, T, T, F, E, F, T, E, F], [F, E, E, E, T, T, T, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2576 trivial)

theorem z_2578 : le (tf [F, E, F, E, E, E, T, F, T, E, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, F, T, E, T, F, T] [([F, E, F, E, E, E, T, F, E, T, T, F, T], [F, F, E, E, E, E, T, F, E, T, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1930 trivial)

theorem z_2579 : le (tf [F, E, F, E, E, E, T, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, E, T, T, E, F, T, F, T] [([F, E, F, E, E, E, T, E, T, F, T, F, T], [F, E, F, E, E, E, T, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2578 trivial)

theorem z_2580 : le (tf [F, E, E, F, E, E, T, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, E, T, T, T, F, E, F, T] [([F, E, E, F, E, E, T, T, E, F, T, F, T], [F, E, F, E, E, E, T, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2579 trivial)

theorem z_2581 : le (tf [F, E, E, E, F, E, T, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, F, E, T, T, T, F, T, F, E] [([F, E, E, E, F, E, T, T, T, F, E, F, T], [F, E, E, F, E, E, T, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2580 trivial)

theorem z_2582 : le (tf [F, F, E, E, T, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, F, E, E, T, E, E, E, T, F, T, F, T] [([F, F, E, E, E, T, E, E, T, F, T, F, T], [F, F, E, E, E, T, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1073 trivial)

theorem z_2583 : le (tf [F, E, F, E, T, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, E, T, E, F, T, F, T] [([F, E, F, E, E, T, E, T, E, F, T, F, T], [F, E, F, E, E, T, E, T, F, E, T, F, T]), ([F, E, F, E, T, E, E, E, T, F, T, F, T], [F, F, E, E, T, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1934 (And.intro z_2582 trivial))

theorem z_2584 : le (tf [F, E, E, F, T, E, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, E, T, T, F, E, F, T] [([F, E, E, F, E, T, E, T, T, F, E, F, T], [F, E, F, E, E, T, E, T, T, F, E, F, T]), ([F, E, E, F, T, E, E, T, E, F, T, F, T], [F, E, F, E, T, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2449 (And.intro z_2583 trivial))

theorem z_2585 : le (tf [F, E, E, E, T, F, E, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, E, T, T, F, T, F, E] [([F, E, E, E, E, F, T, T, T, F, T, F, E], [F, E, E, E, F, E, T, T, T, F, T, F, E]), ([F, E, E, E, T, F, E, T, T, F, E, F, T], [F, E, E, F, T, E, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2581 (And.intro z_2584 trivial))

theorem z_2586 : le (tf [F, E, E, E, T, T, F, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, F, T, E, E, F, T] [([F, E, E, E, T, T, F, F, E, T, E, F, T], [F, E, E, E, T, T, F, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1923 trivial)

theorem z_2587 : le (tf [F, E, E, E, T, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, F, E, T, F, T, F, E] [([F, E, E, E, T, E, F, T, T, F, T, F, E], [F, E, E, E, T, F, E, T, T, F, T, F, E]), ([F, E, E, E, T, T, F, E, T, F, E, F, T], [F, E, E, E, T, T, F, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2585 (And.intro z_2586 trivial))

theorem z_2588 : le (tf [F, E, F, E, E, T, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, E, E, T, F, T, F, T] [([F, E, F, E, E, E, T, E, T, F, T, F, T], [F, E, F, E, E, E, T, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2578 trivial)

theorem z_2589 : le (tf [F, E, E, F, E, T, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, F, E, T, E, T, E, F, T, F, T] [([F, E, E, F, E, E, T, T, E, F, T, F, T], [F, E, F, E, E, E, T, T, E, F, T, F, T]), ([F, E, E, F, E, T, E, E, T, F, T, F, T], [F, E, F, E, E, T, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2579 (And.intro z_2588 trivial))

theorem z_2590 : le (tf [F, E, F, T, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, F, T, E, E, E, E, T, F, T, F, T] [([F, E, F, E, T, E, E, E, T, F, T, F, T], [F, F, E, E, T, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2582 trivial)

theorem z_2591 : le (tf [F, E, E, T, F, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, E, E, T, E, F, T, F, T] [([F, E, E, E, F, T, E, T, E, F, T, F, T], [F, E, E, F, E, T, E, T, E, F, T, F, T]), ([F, E, E, T, F, E, E, E, T, F, T, F, T], [F, E, F, T, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2589 (And.intro z_2590 trivial))

theorem z_2592 : le (tf [F, E, E, T, E, F, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, E, T, T, F, E, F, T] [([F, E, E, E, T, F, E, T, T, F, E, F, T], [F, E, E, F, T, E, E, T, T, F, E, F, T]), ([F, E, E, T, E, F, E, T, E, F, T, F, T], [F, E, E, T, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2584 (And.intro z_2591 trivial))

theorem z_2593 : le (tf [F, E, E, T, F, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, F, T, E, E, E, F, T, F, T] [([F, E, E, T, F, E, T, E, E, F, T, F, T], [F, E, F, T, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2457 trivial)

theorem z_2594 : le (tf [F, E, E, T, E, T, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, F, E, T, F, E, F, T] [([F, E, E, E, T, T, F, E, T, F, E, F, T], [F, E, E, E, T, T, F, F, T, E, E, F, T]), ([F, E, E, T, E, E, F, T, T, F, E, F, T], [F, E, E, T, E, F, E, T, T, F, E, F, T]), ([F, E, E, T, E, T, F, E, E, F, T, F, T], [F, E, E, T, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2586 (And.intro z_2592 (And.intro z_2593 trivial)))

theorem z_2595 : le (tf [F, E, E, T, E, T, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, E, F, T, F, T, F, E] [([F, E, E, E, T, T, E, F, T, F, T, F, E], [F, E, E, E, T, T, F, E, T, F, T, F, E]), ([F, E, E, T, E, E, T, F, T, F, T, F, E], [F, E, E, T, E, F, T, E, T, F, T, F, E]), ([F, E, E, T, E, T, E, F, T, F, E, F, T], [F, E, E, T, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2587 (And.intro z_2459 (And.intro z_2594 trivial)))

theorem z_2596 : le (tf [F, E, E, T, E, T, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, F, E, E, T, F] [([F, E, E, E, T, T, T, F, F, E, E, T, F], [F, E, E, E, T, T, T, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 trivial)

theorem z_2597 : le (tf [F, E, E, T, E, T, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, F, T, E, F] [([F, E, E, E, T, T, T, F, E, F, T, E, F], [F, E, E, E, T, T, T, F, F, E, T, E, F]), ([F, E, E, T, E, T, E, F, T, F, T, E, F], [F, E, E, T, E, T, E, F, T, F, T, F, E]), ([F, E, E, T, E, T, T, F, E, F, E, T, F], [F, E, E, T, E, T, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2576 (And.intro z_2595 (And.intro z_2596 trivial)))

theorem z_2598 : le (tf [E, F, E, T, E, T, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, T, F, E, E, F] [([E, F, E, E, T, T, T, F, T, F, E, E, F], [F, E, E, E, T, T, T, F, T, F, E, E, F]), ([E, F, E, T, E, T, T, F, E, F, T, E, F], [F, E, E, T, E, T, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2577 (And.intro z_2597 trivial))

theorem z_2599 : le (tf [E, F, E, T, E, T, T, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, F, E, T, E, F] [([E, F, E, E, T, T, T, F, F, E, T, E, F], [F, E, E, E, T, T, T, F, F, E, T, E, F]), ([E, F, E, T, E, T, T, F, F, E, E, T, F], [F, E, E, T, E, T, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2576 (And.intro z_2596 trivial))

theorem z_2600 : le (tf [F, E, E, T, E, T, T, F, F, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, F, E, F, E, T] [([F, E, E, E, T, T, T, F, F, E, F, E, T], [F, E, E, E, T, T, T, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2574 trivial)

theorem z_2601 : le (tf [E, F, E, T, E, T, T, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, F, E, F, T, E] [([E, F, E, E, T, T, T, F, F, E, F, T, E], [F, E, E, E, T, T, T, F, F, E, F, T, E]), ([E, F, E, T, E, T, T, F, F, E, F, E, T], [F, E, E, T, E, T, T, F, F, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2575 (And.intro z_2600 trivial))

theorem z_2602 : le (tf [E, F, E, T, E, T, T, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, F, F, E, E, T] [([E, F, E, E, T, T, T, F, F, F, E, E, T], [F, E, E, E, T, T, T, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2574 trivial)

theorem z_2603 : le (tf [E, T, F, E, E, T, T, F, F, F, E, E, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, F, F, E, E, T] [([E, E, F, T, E, T, T, F, F, F, E, E, T], [E, F, E, T, E, T, T, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2602 trivial)

theorem z_2604 : le (tf [E, T, F, E, E, T, T, F, F, E, F, T, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, F, E, F, T, E] [([E, E, F, T, E, T, T, F, F, E, F, T, E], [E, F, E, T, E, T, T, F, F, E, F, T, E]), ([E, T, F, E, E, T, T, F, F, E, F, E, T], [E, T, F, E, E, T, T, F, F, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2601 (And.intro z_2603 trivial))

theorem z_2605 : le (tf [E, T, F, E, E, T, T, F, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, F, E, T, E, F] [([E, E, F, T, E, T, T, F, F, E, T, E, F], [E, F, E, T, E, T, T, F, F, E, T, E, F]), ([E, T, F, E, E, T, T, F, F, E, E, T, F], [E, T, F, E, E, T, T, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2599 (And.intro z_2604 trivial))

theorem z_2606 : le (tf [E, T, F, E, E, T, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, T, F, E, E, F] [([E, E, F, T, E, T, T, F, T, F, E, E, F], [E, F, E, T, E, T, T, F, T, F, E, E, F]), ([E, T, F, E, E, T, T, F, E, F, T, E, F], [E, T, F, E, E, T, T, F, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2598 (And.intro z_2605 trivial))

theorem z_2607 : le (tf [F, E, E, T, E, E, F, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, T, E, E, F, T, T, F, T, F, E] [([F, E, E, E, T, E, F, T, T, F, T, F, E], [F, E, E, E, T, F, E, T, T, F, T, F, E]), ([F, E, E, T, E, E, F, T, T, F, E, F, T], [F, E, E, T, E, F, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2585 (And.intro z_2592 trivial))

theorem z_2608 : le (tf [E, F, E, T, E, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, F, E, T, F, T, F, E] [([E, F, E, E, T, T, F, E, T, F, T, F, E], [F, E, E, E, T, T, F, E, T, F, T, F, E]), ([E, F, E, T, E, E, F, T, T, F, T, F, E], [F, E, E, T, E, E, F, T, T, F, T, F, E]), ([E, F, E, T, E, T, F, E, T, F, E, F, T], [F, E, E, T, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2587 (And.intro z_2607 (And.intro z_2594 trivial)))

theorem z_2609 : le (tf [F, F, T, E, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, F, T, E, E, E, E, E, T, F, T, F, T] [([F, F, E, T, E, E, E, E, T, F, T, F, T], [F, F, E, T, E, E, E, F, T, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1079 trivial)

theorem z_2610 : le (tf [F, T, E, F, E, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, F, E, E, E, E, T, F, T, F, T] [([F, E, T, F, E, E, E, E, T, F, T, F, T], [F, F, T, E, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2609 trivial)

theorem z_2611 : le (tf [F, T, E, E, F, E, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, E, T, E, F, T, F, T] [([F, E, T, E, F, E, E, T, E, F, T, F, T], [F, E, T, E, F, E, E, T, F, E, T, F, T]), ([F, T, E, E, F, E, E, E, T, F, T, F, T], [F, T, E, F, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1955 (And.intro z_2610 trivial))

theorem z_2612 : le (tf [F, T, E, E, E, F, E, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, E, F, E, T, T, F, E, F, T] [([F, E, T, E, E, F, E, T, T, F, E, F, T], [F, E, T, E, F, E, E, T, T, F, E, F, T]), ([F, T, E, E, E, F, E, T, E, F, T, F, T], [F, T, E, E, F, E, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2480 (And.intro z_2611 trivial))

theorem z_2613 : le (tf [F, T, E, E, E, E, F, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, E, E, F, T, T, F, T, F, E] [([F, E, T, E, E, E, F, T, T, F, T, F, E], [F, E, T, E, E, F, E, T, T, F, T, F, E]), ([F, T, E, E, E, E, F, T, T, F, E, F, T], [F, T, E, E, E, F, E, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2481 (And.intro z_2612 trivial))

theorem z_2614 : le (tf [E, F, E, T, F, T, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, E, T, F, E, F, T] [([E, F, E, T, F, E, T, E, T, F, E, F, T], [F, E, E, T, F, E, T, E, T, F, E, F, T]), ([E, F, E, T, F, T, E, E, E, F, T, F, T], [F, E, E, T, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2458 (And.intro z_2593 trivial))

theorem z_2615 : le (tf [F, T, E, E, F, T, E, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, T, E, E, F, T, E, E, E, F, T, F, T] [([F, E, T, E, F, T, E, E, E, F, T, F, T], [F, E, T, E, F, T, E, E, F, E, T, F, T]), ([F, T, E, E, F, E, T, E, E, F, T, F, T], [F, T, E, F, E, E, T, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1962 (And.intro z_2470 trivial))

theorem z_2616 : le (tf [E, T, F, E, F, T, E, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, E, T, F, E, F, T] [([E, E, F, T, F, T, E, E, T, F, E, F, T], [E, F, E, T, F, T, E, E, T, F, E, F, T]), ([E, T, F, E, F, E, T, E, T, F, E, F, T], [E, T, F, F, E, E, T, E, T, F, E, F, T]), ([E, T, F, E, F, T, E, E, E, F, T, F, T], [F, T, E, E, F, T, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2614 (And.intro z_2471 (And.intro z_2615 trivial)))

theorem z_2617 : le (tf [E, T, F, E, E, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, F, E, T, F, T, F, E] [([E, E, F, T, E, T, F, E, T, F, T, F, E], [E, F, E, T, E, T, F, E, T, F, T, F, E]), ([E, T, F, E, E, E, F, T, T, F, T, F, E], [F, T, E, E, E, E, F, T, T, F, T, F, E]), ([E, T, F, E, E, T, F, E, T, F, E, F, T], [E, T, F, E, F, T, E, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2608 (And.intro z_2613 (And.intro z_2616 trivial)))

theorem z_2618 : le (tf [F, E, T, E, F, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, F, E, E, E, T, F, T, F, T] [([F, E, E, T, F, E, E, E, T, F, T, F, T], [F, E, F, T, E, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2590 trivial)

theorem z_2619 : le (tf [F, E, T, E, E, F, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, F, E, T, E, F, T, F, T] [([F, E, E, T, E, F, E, T, E, F, T, F, T], [F, E, E, T, F, E, E, T, E, F, T, F, T]), ([F, E, T, E, E, F, E, E, T, F, T, F, T], [F, E, T, E, F, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2591 (And.intro z_2618 trivial))

theorem z_2620 : le (tf [F, E, T, E, E, T, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, F, E, E, F, T, F, T] [([F, E, E, T, E, T, F, E, E, F, T, F, T], [F, E, E, T, F, T, E, E, E, F, T, F, T]), ([F, E, T, E, E, E, F, T, E, F, T, F, T], [F, E, T, E, E, F, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2593 (And.intro z_2619 trivial))

theorem z_2621 : le (tf [F, E, T, E, E, T, E, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, T, E, F, T, F, E, F, T] [([F, E, E, T, E, T, E, F, T, F, E, F, T], [F, E, E, T, E, T, F, E, T, F, E, F, T]), ([F, E, T, E, E, E, T, F, T, F, E, F, T], [F, E, T, E, E, F, T, E, T, F, E, F, T]), ([F, E, T, E, E, T, E, F, E, F, T, F, T], [F, E, T, E, E, T, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2594 (And.intro z_2485 (And.intro z_2620 trivial)))

theorem z_2622 : le (tf [T, F, E, E, F, E, E, E, T, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, F, E, E, E, T, F, T, F, T] [([E, F, T, E, F, E, E, E, T, F, T, F, T], [F, E, T, E, F, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2618 trivial)

theorem z_2623 : le (tf [T, F, E, E, E, F, E, T, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, F, E, T, E, F, T, F, T] [([E, F, T, E, E, F, E, T, E, F, T, F, T], [F, E, T, E, E, F, E, T, E, F, T, F, T]), ([T, F, E, E, E, F, E, E, T, F, T, F, T], [T, F, E, E, F, E, E, E, T, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2619 (And.intro z_2622 trivial))

theorem z_2624 : le (tf [T, F, E, E, E, T, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, F, E, E, F, T, F, T] [([E, F, T, E, E, T, F, E, E, F, T, F, T], [F, E, T, E, E, T, F, E, E, F, T, F, T]), ([T, F, E, E, E, E, F, T, E, F, T, F, T], [T, F, E, E, E, F, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2620 (And.intro z_2623 trivial))

theorem z_2625 : le (tf [T, F, E, E, E, T, E, F, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, T, E, F, T, F, E, F, T] [([E, F, T, E, E, T, E, F, T, F, E, F, T], [F, E, T, E, E, T, E, F, T, F, E, F, T]), ([T, F, E, E, E, E, T, F, T, F, E, F, T], [T, F, E, E, E, F, T, E, T, F, E, F, T]), ([T, F, E, E, E, T, E, F, E, F, T, F, T], [T, F, E, E, E, T, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2621 (And.intro z_2487 (And.intro z_2624 trivial)))

theorem z_2626 : le (tf [T, E, F, E, E, T, E, F, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, E, F, T, F, T, F, E] [([E, T, F, E, E, T, E, F, T, F, T, F, E], [E, T, F, E, E, T, F, E, T, F, T, F, E]), ([T, E, F, E, E, E, T, F, T, F, T, F, E], [T, E, F, E, E, F, T, E, T, F, T, F, E]), ([T, E, F, E, E, T, E, F, T, F, E, F, T], [T, F, E, E, E, T, E, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2617 (And.intro z_2488 (And.intro z_2625 trivial)))

theorem z_2627 : le (tf [T, E, F, E, E, T, T, F, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, F, E, E, T, F] [([E, T, F, E, E, T, T, F, F, E, E, T, F], [E, T, F, E, E, T, T, F, F, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2604 trivial)

theorem z_2628 : le (tf [T, E, F, E, E, T, T, F, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, T, E, F] [([E, T, F, E, E, T, T, F, E, F, T, E, F], [E, T, F, E, E, T, T, F, F, E, T, E, F]), ([T, E, F, E, E, T, E, F, T, F, T, E, F], [T, E, F, E, E, T, E, F, T, F, T, F, E]), ([T, E, F, E, E, T, T, F, E, F, E, T, F], [T, E, F, E, E, T, T, F, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2605 (And.intro z_2626 (And.intro z_2627 trivial)))

theorem z_2629 : le (tf [T, E, E, F, E, T, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, T, F, E, E, F] [([E, T, E, F, E, T, T, F, T, F, E, E, F], [E, T, F, E, E, T, T, F, T, F, E, E, F]), ([T, E, E, F, E, T, T, F, E, F, T, E, F], [T, E, F, E, E, T, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2606 (And.intro z_2628 trivial))

theorem z_2630 : le (tf [F, E, E, E, T, T, T, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, F, E, E, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2631 : le (tf [F, E, E, E, T, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, E, T, T, T, F, E, F, T, F, E] [([F, E, E, E, T, T, E, F, T, F, T, F, E], [F, E, E, E, T, T, F, E, T, F, T, F, E]), ([F, E, E, E, T, T, T, F, E, F, E, F, T], [F, E, E, E, T, T, T, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2587 (And.intro z_2630 trivial))

theorem z_2632 : le (tf [F, E, E, T, E, T, T, F, E, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, E, T, E, T, T, F, E, F, E, F, T] [([F, E, E, E, T, T, T, F, E, F, E, F, T], [F, E, E, E, T, T, T, F, F, E, E, F, T]), ([F, E, E, T, E, T, E, F, T, F, E, F, T], [F, E, E, T, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2630 (And.intro z_2594 trivial))

theorem z_2633 : le (tf [E, F, E, T, E, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, E, F, T, F, E] [([E, F, E, E, T, T, T, F, E, F, T, F, E], [F, E, E, E, T, T, T, F, E, F, T, F, E]), ([E, F, E, T, E, T, E, F, T, F, T, F, E], [F, E, E, T, E, T, E, F, T, F, T, F, E]), ([E, F, E, T, E, T, T, F, E, F, E, F, T], [F, E, E, T, E, T, T, F, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2631 (And.intro z_2595 (And.intro z_2632 trivial)))

theorem z_2634 : le (tf [E, F, E, T, E, T, T, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, F, E, T, E, T, T, F, F, E, E, F, T] [([E, F, E, E, T, T, T, F, F, E, E, F, T], [F, E, E, E, T, T, T, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2630 trivial)

theorem z_2635 : le (tf [E, T, F, E, E, T, T, F, F, E, E, F, T]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, F, E, E, F, T] [([E, E, F, T, E, T, T, F, F, E, E, F, T], [E, F, E, T, E, T, T, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2634 trivial)

theorem z_2636 : le (tf [E, T, F, E, E, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [E, T, F, E, E, T, T, F, E, F, T, F, E] [([E, E, F, T, E, T, T, F, E, F, T, F, E], [E, F, E, T, E, T, T, F, E, F, T, F, E]), ([E, T, F, E, E, T, E, F, T, F, T, F, E], [E, T, F, E, E, T, F, E, T, F, T, F, E]), ([E, T, F, E, E, T, T, F, E, F, E, F, T], [E, T, F, E, E, T, T, F, F, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2633 (And.intro z_2617 (And.intro z_2635 trivial)))

theorem z_2637 : le (tf [T, E, F, E, E, T, T, F, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, T, F, E, F, E, F, T] [([E, T, F, E, E, T, T, F, E, F, E, F, T], [E, T, F, E, E, T, T, F, F, E, E, F, T]), ([T, E, F, E, E, T, E, F, T, F, E, F, T], [T, F, E, E, E, T, E, F, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2635 (And.intro z_2625 trivial))

theorem z_2638 : le (tf [T, E, E, F, E, T, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, F, E, F, T, F, E] [([E, T, E, F, E, T, T, F, E, F, T, F, E], [E, T, F, E, E, T, T, F, E, F, T, F, E]), ([T, E, E, F, E, T, E, F, T, F, T, F, E], [T, E, F, E, E, T, E, F, T, F, T, F, E]), ([T, E, E, F, E, T, T, F, E, F, E, F, T], [T, E, F, E, E, T, T, F, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2636 (And.intro z_2626 (And.intro z_2637 trivial)))

theorem z_2639 : le (tf [F, E, T, E, E, E, F, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, E, E, E, F, T, T, F, E, F, T] [([F, E, E, T, E, E, F, T, T, F, E, F, T], [F, E, E, T, E, F, E, T, T, F, E, F, T]), ([F, E, T, E, E, E, F, T, E, F, T, F, T], [F, E, T, E, E, F, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2592 (And.intro z_2619 trivial))

theorem z_2640 : le (tf [T, F, E, E, E, E, F, T, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, E, E, E, F, T, T, F, E, F, T] [([E, F, T, E, E, E, F, T, T, F, E, F, T], [F, E, T, E, E, E, F, T, T, F, E, F, T]), ([T, F, E, E, E, E, F, T, E, F, T, F, T], [T, F, E, E, E, F, E, T, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2639 (And.intro z_2623 trivial))

theorem z_2641 : le (tf [T, E, F, E, E, E, F, T, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, F, E, E, E, F, T, T, F, T, F, E] [([E, T, F, E, E, E, F, T, T, F, T, F, E], [F, T, E, E, E, E, F, T, T, F, T, F, E]), ([T, E, F, E, E, E, F, T, T, F, E, F, T], [T, F, E, E, E, E, F, T, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2613 (And.intro z_2640 trivial))

theorem z_2642 : le (tf [T, E, F, E, E, T, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, E, T, F, E, F, T] [([E, T, F, E, E, T, F, E, T, F, E, F, T], [E, T, F, E, F, T, E, E, T, F, E, F, T]), ([T, E, F, E, E, E, F, T, T, F, E, F, T], [T, F, E, E, E, E, F, T, T, F, E, F, T]), ([T, E, F, E, E, T, F, E, E, F, T, F, T], [T, F, E, E, E, T, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2616 (And.intro z_2640 (And.intro z_2624 trivial)))

theorem z_2643 : le (tf [T, E, E, F, E, T, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, F, E, T, F, T, F, E] [([E, T, E, F, E, T, F, E, T, F, T, F, E], [E, T, F, E, E, T, F, E, T, F, T, F, E]), ([T, E, E, F, E, E, F, T, T, F, T, F, E], [T, E, F, E, E, E, F, T, T, F, T, F, E]), ([T, E, E, F, E, T, F, E, T, F, E, F, T], [T, E, F, E, E, T, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2617 (And.intro z_2641 (And.intro z_2642 trivial)))

theorem z_2644 : le (tf [F, E, T, T, E, E, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, F, T, F, T] [([F, E, T, E, T, E, F, E, E, F, T, F, T], [F, E, T, E, T, F, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2489 trivial)

theorem z_2645 : le (tf [T, F, E, T, E, E, F, E, E, F, T, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, F, T, F, T] [([E, F, T, T, E, E, F, E, E, F, T, F, T], [F, E, T, T, E, E, F, E, E, F, T, F, T]), ([T, F, E, E, T, E, F, E, E, F, T, F, T], [T, F, E, E, T, F, E, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2644 (And.intro z_2490 trivial))

theorem z_2646 : le (tf [T, E, F, T, E, E, F, E, T, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, F, E, F, T] [([E, T, F, T, E, E, F, E, T, F, E, F, T], [E, T, F, T, E, F, E, E, T, F, E, F, T]), ([T, E, F, E, T, E, F, E, T, F, E, F, T], [T, E, F, E, T, F, E, E, T, F, E, F, T]), ([T, E, F, T, E, E, F, E, E, F, T, F, T], [T, F, E, T, E, E, F, E, E, F, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2569 (And.intro z_2491 (And.intro z_2645 trivial)))

theorem z_2647 : le (tf [T, E, E, T, F, E, F, E, T, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, F, E, T, F, T, F, E] [([E, T, E, T, F, E, F, E, T, F, T, F, E], [E, T, F, T, E, E, F, E, T, F, T, F, E]), ([T, E, E, E, F, T, F, E, T, F, T, F, E], [T, E, E, F, E, T, F, E, T, F, T, F, E]), ([T, E, E, T, F, E, F, E, T, F, E, F, T], [T, E, F, T, E, E, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2570 (And.intro z_2643 (And.intro z_2646 trivial)))

theorem z_2648 : le (tf [T, E, F, T, E, E, T, F, E, F, E, F, T]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, F, E, F, T] [([E, T, F, T, E, E, T, F, E, F, E, F, T], [E, T, F, T, E, F, T, E, E, F, E, F, T]), ([T, E, F, E, T, E, T, F, E, F, E, F, T], [T, E, F, E, T, F, T, E, E, F, E, F, T]), ([T, E, F, T, E, E, E, F, T, F, E, F, T], [T, E, F, T, E, E, F, E, T, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2571 (And.intro z_1996 (And.intro z_2646 trivial)))

theorem z_2649 : le (tf [T, E, E, T, F, E, T, F, E, F, T, F, E]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, E, F, T, F, E] [([E, T, E, T, F, E, T, F, E, F, T, F, E], [E, T, F, T, E, E, T, F, E, F, T, F, E]), ([T, E, E, E, F, T, T, F, E, F, T, F, E], [T, E, E, F, E, T, T, F, E, F, T, F, E]), ([T, E, E, T, F, E, E, F, T, F, T, F, E], [T, E, E, T, F, E, F, E, T, F, T, F, E]), ([T, E, E, T, F, E, T, F, E, F, E, F, T], [T, E, F, T, E, E, T, F, E, F, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2572 (And.intro z_2638 (And.intro z_2647 (And.intro z_2648 trivial))))

theorem z_2650 : le (tf [T, E, E, T, F, E, T, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, F, T, F, E, E, F] [([E, T, E, T, F, E, T, F, T, F, E, E, F], [E, T, F, T, E, E, T, F, T, F, E, E, F]), ([T, E, E, E, F, T, T, F, T, F, E, E, F], [T, E, E, F, E, T, T, F, T, F, E, E, F]), ([T, E, E, T, F, E, T, F, E, F, T, E, F], [T, E, E, T, F, E, T, F, E, F, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2573 (And.intro z_2629 (And.intro z_2649 trivial)))

theorem z_2651 : le (tf [T, E, E, T, T, F, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, F, E, E, T, F] [([E, T, E, T, T, F, F, E, F, E, E, T, F], [E, T, E, T, T, F, F, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2563 trivial)

theorem z_2652 : le (tf [T, E, E, T, T, F, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, F, E, E, F, T, E, F] [([E, T, E, T, T, F, F, E, E, F, T, E, F], [E, T, E, T, T, F, F, E, F, E, T, E, F]), ([T, E, E, T, T, F, F, E, E, F, E, T, F], [T, E, E, T, T, F, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2564 (And.intro z_2651 trivial))

theorem z_2653 : le (tf [T, E, E, T, T, F, E, F, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, E, F, T, F, E, E, F] [([E, T, E, T, T, F, E, F, T, F, E, E, F], [E, T, E, T, T, F, F, E, T, F, E, E, F]), ([T, E, E, T, E, F, T, F, T, F, E, E, F], [T, E, E, T, F, E, T, F, T, F, E, E, F]), ([T, E, E, T, T, F, E, F, E, F, T, E, F], [T, E, E, T, T, F, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2565 (And.intro z_2650 (And.intro z_2652 trivial)))

theorem z_2654 : le (tf [T, E, E, T, T, F, T, F, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, T, F, T, F, E, E, F, E, F] [([E, T, E, T, T, F, T, F, E, E, F, E, F], [E, T, E, T, T, F, T, F, E, F, E, E, F]), ([T, E, E, T, T, F, E, F, T, E, F, E, F], [T, E, E, T, T, F, E, F, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2566 (And.intro z_2653 trivial))

theorem z_2655 : le (tf [T, E, T, F, T, E, E, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, F, T, E, E, F, F] [([E, T, T, F, T, E, E, F, T, E, E, F, F], [E, T, T, F, T, E, F, E, T, E, E, F, F]), ([T, E, T, F, E, T, E, F, T, E, E, F, F], [T, E, T, F, E, T, E, F, T, E, F, E, F]), ([T, E, T, F, T, E, E, F, E, T, E, F, F], [T, E, T, F, T, E, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2555 (And.intro z_2001 (And.intro z_1713 trivial)))

theorem z_2656 : le (tf [T, E, T, E, T, F, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, T, F, T, F, E, E, E, F, F] [([E, T, T, E, T, F, T, F, E, E, E, F, F], [E, T, T, F, T, E, T, F, E, E, E, F, F]), ([T, E, E, T, T, F, T, F, E, E, E, F, F], [T, E, E, T, T, F, T, F, E, E, F, E, F]), ([T, E, T, E, T, F, E, F, T, E, E, F, F], [T, E, T, F, T, E, E, F, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2556 (And.intro z_2654 (And.intro z_2655 trivial)))

theorem z_2657 : le (tf [E, F, E, T, T, F, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, T, E, T, E, E, F, F] [([E, F, E, T, T, F, E, T, T, E, E, F, F], [E, F, E, T, T, F, E, T, T, E, F, E, F]), ([E, F, E, T, T, F, T, E, E, T, E, F, F], [E, F, E, T, T, F, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1652 (And.intro z_2073 trivial))

theorem z_2658 : le (tf [E, T, F, E, T, F, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, T, E, T, E, E, F, F] [([E, E, F, T, T, F, T, E, T, E, E, F, F], [E, F, E, T, T, F, T, E, T, E, E, F, F]), ([E, T, F, E, T, F, E, T, T, E, E, F, F], [E, T, F, E, T, F, E, T, T, E, F, E, F]), ([E, T, F, E, T, F, T, E, E, T, E, F, F], [E, T, F, E, T, F, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2657 (And.intro z_1672 (And.intro z_2130 trivial)))

theorem z_2659 : le (tf [E, T, T, F, E, F, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, T, E, T, E, E, F, F] [([E, T, E, F, T, F, T, E, T, E, E, F, F], [E, T, F, E, T, F, T, E, T, E, E, F, F]), ([E, T, T, F, E, F, E, T, T, E, E, F, F], [E, T, T, F, E, F, E, T, T, E, F, E, F]), ([E, T, T, F, E, F, T, E, E, T, E, F, F], [E, T, T, F, E, F, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2658 (And.intro z_1680 (And.intro z_2158 trivial)))

theorem z_2660 : le (tf [T, E, E, F, T, F, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, T, E, T, E, E, F, F] [([E, T, E, F, T, F, T, E, T, E, E, F, F], [E, T, F, E, T, F, T, E, T, E, E, F, F]), ([T, E, E, F, T, F, E, T, T, E, E, F, F], [T, E, E, F, T, F, E, T, T, E, F, E, F]), ([T, E, E, F, T, F, T, E, E, T, E, F, F], [T, E, E, F, T, F, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2658 (And.intro z_1693 (And.intro z_2212 trivial)))

theorem z_2661 : le (tf [T, E, T, F, E, E, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, T, E, E, F, F] [([E, T, T, F, E, E, T, F, T, E, E, F, F], [E, T, T, F, E, F, T, E, T, E, E, F, F]), ([T, E, E, F, T, E, T, F, T, E, E, F, F], [T, E, E, F, T, F, T, E, T, E, E, F, F]), ([T, E, T, F, E, E, T, F, E, T, E, F, F], [T, E, T, F, E, E, T, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2659 (And.intro z_2660 (And.intro z_2248 trivial)))

theorem z_2662 : le (tf [T, T, E, F, E, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, E, T, T, E, F, F] [([T, E, T, F, E, E, F, E, T, T, E, F, F], [T, E, T, F, E, E, F, E, T, T, F, E, F]), ([T, T, E, F, E, E, F, E, T, E, T, F, F], [T, T, E, F, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2246 (And.intro z_2498 trivial))

theorem z_2663 : le (tf [T, T, E, F, E, E, T, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, T, E, F, F] [([T, E, T, F, E, E, T, F, E, T, E, F, F], [T, E, T, F, E, E, T, F, E, T, F, E, F]), ([T, T, E, F, E, E, E, F, T, T, E, F, F], [T, T, E, F, E, E, F, E, T, T, E, F, F]), ([T, T, E, F, E, E, T, F, E, E, T, F, F], [T, T, E, F, E, E, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2248 (And.intro z_2662 (And.intro z_2524 trivial)))

theorem z_2664 : le (tf [T, T, E, E, F, E, T, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, F, T, E, E, F, F] [([T, E, T, E, F, E, T, F, T, E, E, F, F], [T, E, T, F, E, E, T, F, T, E, E, F, F]), ([T, T, E, E, F, E, T, F, E, T, E, F, F], [T, T, E, F, E, E, T, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2661 (And.intro z_2663 trivial))

theorem z_2665 : le (tf [T, T, E, F, F, E, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, F, E, E, E, T, T, E, F, F] [([T, E, T, F, F, E, E, E, T, T, E, F, F], [T, E, T, F, F, E, E, E, T, T, F, E, F]), ([T, T, E, F, F, E, E, E, T, E, T, F, F], [T, T, E, F, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1706 (And.intro z_2526 trivial))

theorem z_2666 : le (tf [T, T, E, F, E, F, E, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, T, E, F, F] [([T, E, T, F, E, F, E, T, E, T, E, F, F], [T, E, T, F, E, F, E, T, E, T, F, E, F]), ([T, T, E, F, E, F, E, E, T, T, E, F, F], [T, T, E, F, F, E, E, E, T, T, E, F, F]), ([T, T, E, F, E, F, E, T, E, E, T, F, F], [T, T, E, F, E, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1708 (And.intro z_2665 (And.intro z_2527 trivial)))

theorem z_2667 : le (tf [T, T, E, F, E, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, T, E, F, F] [([T, E, T, F, E, T, F, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, T, F, E, F]), ([T, T, E, F, E, E, F, T, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, F, F]), ([T, T, E, F, E, T, F, E, E, E, T, F, F], [T, T, E, F, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1711 (And.intro z_2666 (And.intro z_2532 trivial)))

theorem z_2668 : le (tf [T, T, E, F, T, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, F, E, T, E, F, F] [([T, E, T, F, T, E, E, F, E, T, E, F, F], [T, E, T, F, T, E, E, F, E, T, F, E, F]), ([T, T, E, F, E, T, E, F, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, F, F]), ([T, T, E, F, T, E, E, F, E, E, T, F, F], [T, T, E, F, T, E, E, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1713 (And.intro z_2667 (And.intro z_2534 trivial)))

theorem z_2669 : le (tf [T, T, E, E, T, F, E, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, F, T, E, E, F, F] [([T, E, T, E, T, F, E, F, T, E, E, F, F], [T, E, T, F, T, E, E, F, T, E, E, F, F]), ([T, T, E, E, E, F, T, F, T, E, E, F, F], [T, T, E, E, F, E, T, F, T, E, E, F, F]), ([T, T, E, E, T, F, E, F, E, T, E, F, F], [T, T, E, F, T, E, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2655 (And.intro z_2664 (And.intro z_2668 trivial)))

theorem z_2670 : le (tf [T, T, E, F, E, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, E, T, T, F, E, F] [([T, E, T, F, E, F, E, E, T, T, F, E, F], [T, E, T, F, F, E, E, E, T, T, F, E, F]), ([T, T, E, F, E, F, E, E, T, E, F, T, F], [T, T, E, F, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1706 (And.intro z_2497 trivial))

theorem z_2671 : le (tf [T, T, E, F, E, F, E, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, E, T, E, E, F, T, F] [([T, E, T, F, E, F, E, T, E, E, F, T, F], [T, E, T, F, F, E, E, T, E, E, F, T, F]), ([T, T, E, F, E, F, E, E, T, E, F, T, F], [T, T, E, F, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1707 (And.intro z_2497 trivial))

theorem z_2672 : le (tf [T, T, E, F, E, E, F, T, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, T, F, E, F] [([T, E, T, F, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, F, E, T, E, T, F, E, F]), ([T, T, E, F, E, E, F, E, T, T, F, E, F], [T, T, E, F, E, F, E, E, T, T, F, E, F]), ([T, T, E, F, E, E, F, T, E, E, F, T, F], [T, T, E, F, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1708 (And.intro z_2670 (And.intro z_2671 trivial)))

theorem z_2673 : le (tf [E, T, F, F, E, T, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, F, E, T, E, E, E, T, F, T, F] [([E, T, F, F, E, E, T, E, E, T, F, T, F], [E, T, F, F, E, E, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2113 trivial)

theorem z_2674 : le (tf [E, T, F, T, F, E, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, F, E, E, E, E, T, F, T, F] [([E, T, F, E, F, T, E, E, E, T, F, T, F], [E, T, F, F, E, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2673 trivial)

theorem z_2675 : le (tf [E, T, F, T, E, F, E, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, F, E, E, T, E, F, T, F] [([E, T, F, E, T, F, E, E, T, E, F, T, F], [E, T, F, E, T, F, E, E, T, F, E, T, F]), ([E, T, F, T, E, F, E, E, E, T, F, T, F], [E, T, F, T, F, E, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2151 (And.intro z_2674 trivial))

theorem z_2676 : le (tf [F, E, T, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, E, T, F, E, E, E, T, F, T, F] [([F, E, E, T, T, F, E, E, E, T, F, T, F], [F, E, E, T, T, F, E, E, F, T, E, T, F]), ([F, E, T, E, E, F, T, E, E, T, F, T, F], [F, E, T, E, E, F, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2070 (And.intro z_2184 trivial))

theorem z_2677 : le (tf [F, E, T, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, E, E, F, E, E, T, F, T, F] [([F, E, T, E, T, E, F, E, E, T, F, T, F], [F, E, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2676 trivial)

theorem z_2678 : le (tf [T, F, E, E, T, F, E, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, E, T, F, T, F] [([E, F, T, E, T, F, E, E, E, T, F, T, F], [F, E, T, E, T, F, E, E, E, T, F, T, F]), ([T, F, E, E, E, F, T, E, E, T, F, T, F], [T, F, E, E, E, F, T, E, F, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2676 (And.intro z_2205 trivial))

theorem z_2679 : le (tf [T, F, E, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, E, T, F, T, F] [([E, F, T, T, E, E, F, E, E, T, F, T, F], [F, E, T, T, E, E, F, E, E, T, F, T, F]), ([T, F, E, E, T, E, F, E, E, T, F, T, F], [T, F, E, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2677 (And.intro z_2678 trivial))

theorem z_2680 : le (tf [T, E, F, T, E, E, F, E, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, F, E, T, E, F, T, F] [([E, T, F, T, E, E, F, E, T, E, F, T, F], [E, T, F, T, E, F, E, E, T, E, F, T, F]), ([T, E, F, E, T, E, F, E, T, E, F, T, F], [T, E, F, E, T, F, E, E, T, E, F, T, F]), ([T, E, F, T, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2675 (And.intro z_2222 (And.intro z_2679 trivial)))

theorem z_2681 : le (tf [T, T, F, E, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, E, T, F, T, F] [([T, E, F, T, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2679 trivial)

theorem z_2682 : le (tf [T, T, F, E, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, T, E, F, T, F] [([T, E, F, T, E, E, E, F, T, E, F, T, F], [T, E, F, T, E, E, F, E, T, E, F, T, F]), ([T, T, F, E, E, E, E, F, E, T, F, T, F], [T, T, F, E, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2680 (And.intro z_2681 trivial))

theorem z_2683 : le (tf [T, T, E, F, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, F, E, E, F, T, F] [([T, E, T, F, E, E, T, F, E, E, F, T, F], [T, E, T, F, E, F, T, E, E, E, F, T, F]), ([T, T, E, F, E, E, E, F, T, E, F, T, F], [T, T, F, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2247 (And.intro z_2682 trivial))

theorem z_2684 : le (tf [T, T, E, F, E, E, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, F, T, F, E, F] [([T, E, T, F, E, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, F, E, T, F, E, F]), ([T, T, E, F, E, E, E, T, F, T, F, E, F], [T, T, E, F, E, E, F, T, E, T, F, E, F]), ([T, T, E, F, E, E, T, E, F, E, F, T, F], [T, T, E, F, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2248 (And.intro z_2672 (And.intro z_2683 trivial)))

theorem z_2685 : le (tf [T, T, E, E, F, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, T, F, E, F, E, F] [([T, E, T, E, F, E, T, T, F, E, F, E, F], [T, E, T, F, E, E, T, T, F, E, F, E, F]), ([T, T, E, E, F, E, T, E, F, T, F, E, F], [T, T, E, F, E, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2249 (And.intro z_2684 trivial))

theorem z_2686 : le (tf [T, T, E, F, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, T, T, F, E, F] [([T, E, T, F, E, E, E, F, T, T, F, E, F], [T, E, T, F, E, E, F, E, T, T, F, E, F]), ([T, T, E, F, E, E, E, F, T, E, F, T, F], [T, T, F, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2246 (And.intro z_2682 trivial))

theorem z_2687 : le (tf [T, T, E, E, F, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, F, E, T, F, E, F] [([T, E, T, E, F, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, T, F, E, T, F, E, F]), ([T, T, E, E, F, E, E, F, T, T, F, E, F], [T, T, E, F, E, E, E, F, T, T, F, E, F]), ([T, T, E, E, F, E, T, F, E, E, F, T, F], [T, T, E, F, E, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2248 (And.intro z_2686 (And.intro z_2683 trivial)))

theorem z_2688 : le (tf [T, T, E, F, E, T, F, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, E, F, T, F] [([T, E, T, F, E, T, F, E, E, E, F, T, F], [T, E, T, F, F, T, E, E, E, E, F, T, F]), ([T, T, E, F, E, E, F, T, E, E, F, T, F], [T, T, E, F, E, F, E, T, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1710 (And.intro z_2671 trivial))

theorem z_2689 : le (tf [T, T, E, F, T, E, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, F, E, E, F, T, F] [([T, E, T, F, T, E, E, F, E, E, F, T, F], [T, E, T, F, T, E, F, E, E, E, F, T, F]), ([T, T, E, F, E, T, E, F, E, E, F, T, F], [T, T, E, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1712 (And.intro z_2688 trivial))

theorem z_2690 : le (tf [T, T, E, E, T, F, E, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, F, E, T, F, E, F] [([T, E, T, E, T, F, E, F, E, T, F, E, F], [T, E, T, F, T, E, E, F, E, T, F, E, F]), ([T, T, E, E, E, F, T, F, E, T, F, E, F], [T, T, E, E, F, E, T, F, E, T, F, E, F]), ([T, T, E, E, T, F, E, F, E, E, F, T, F], [T, T, E, F, T, E, E, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1713 (And.intro z_2687 (And.intro z_2689 trivial)))

theorem z_2691 : le (tf [T, T, E, E, T, F, E, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, T, F, E, F, E, F] [([T, E, T, E, T, F, E, T, F, E, F, E, F], [T, E, T, F, T, E, E, T, F, E, F, E, F]), ([T, T, E, E, E, F, T, T, F, E, F, E, F], [T, T, E, E, F, E, T, T, F, E, F, E, F]), ([T, T, E, E, T, F, E, E, F, T, F, E, F], [T, T, E, E, T, F, E, F, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1714 (And.intro z_2685 (And.intro z_2690 trivial)))

theorem z_2692 : le (tf [E, T, F, T, E, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [E, T, F, T, E, E, T, T, F, F, E, E, F] [([E, T, F, E, T, E, T, T, F, F, E, E, F], [E, T, F, E, T, E, T, T, F, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2315 trivial)

theorem z_2693 : le (tf [T, E, E, F, E, T, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, E, T, T, T, F, F, E, E, F] [([E, T, E, F, E, T, T, T, F, F, E, E, F], [E, T, F, E, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_903 trivial)

theorem z_2694 : le (tf [T, E, E, T, F, E, T, T, F, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, E, T, F, E, T, T, F, F, E, E, F] [([E, T, E, T, F, E, T, T, F, F, E, E, F], [E, T, F, T, E, E, T, T, F, F, E, E, F]), ([T, E, E, E, F, T, T, T, F, F, E, E, F], [T, E, E, F, E, T, T, T, F, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2692 (And.intro z_2693 trivial))

theorem z_2695 : le (tf [T, E, T, E, F, E, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, E, T, T, F, E, F, E, F] [([E, T, T, E, F, E, T, T, F, E, F, E, F], [E, T, T, F, E, E, T, T, F, E, F, E, F]), ([T, E, E, T, F, E, T, T, F, E, F, E, F], [T, E, E, T, F, E, T, T, F, F, E, E, F]), ([T, E, T, E, F, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_906 (And.intro z_2694 (And.intro z_2330 trivial)))

theorem z_2696 : le (tf [E, F, T, T, E, E, F, T, E, E, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, T, E, E, F, T, F] [([E, F, T, E, T, E, F, T, E, E, F, T, F], [E, F, T, E, T, F, E, T, E, E, F, T, F]), ([E, F, T, T, E, E, F, E, T, E, F, T, F], [E, F, T, T, E, F, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1831 (And.intro z_2325 trivial))

theorem z_2697 : le (tf [E, F, T, T, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, E, F, E, E, T, F, T, F] [([E, F, T, E, T, E, F, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2269 trivial)

theorem z_2698 : le (tf [T, F, E, E, T, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, F, E, E, T, F, T, F] [([E, F, T, E, T, E, F, E, E, T, F, T, F], [E, F, T, E, T, F, E, E, E, T, F, T, F]), ([T, F, E, E, E, T, F, E, E, T, F, T, F], [T, F, E, E, F, T, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2269 (And.intro z_2262 trivial))

theorem z_2699 : le (tf [T, F, E, T, E, E, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, F, E, T, F, T, F] [([E, F, T, T, E, E, E, F, E, T, F, T, F], [E, F, T, T, E, E, F, E, E, T, F, T, F]), ([T, F, E, E, T, E, E, F, E, T, F, T, F], [T, F, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2697 (And.intro z_2698 trivial))

theorem z_2700 : le (tf [T, F, E, T, E, E, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, E, T, F, E, F, T, F] [([E, F, T, T, E, E, E, T, F, E, F, T, F], [E, F, T, T, E, E, F, T, E, E, F, T, F]), ([T, F, E, E, T, E, E, T, F, E, F, T, F], [T, F, E, E, T, E, F, T, E, E, F, T, F]), ([T, F, E, T, E, E, E, E, F, T, F, T, F], [T, F, E, T, E, E, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2696 (And.intro z_1836 (And.intro z_2699 trivial)))

theorem z_2701 : le (tf [T, T, F, E, E, E, E, F, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, F, E, T, F, T, F] [([T, E, F, T, E, E, E, F, E, T, F, T, F], [T, F, E, T, E, E, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2699 trivial)

theorem z_2702 : le (tf [T, T, F, E, E, E, E, T, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, E, T, F, E, F, T, F] [([T, E, F, T, E, E, E, T, F, E, F, T, F], [T, F, E, T, E, E, E, T, F, E, F, T, F]), ([T, T, F, E, E, E, E, E, F, T, F, T, F], [T, T, F, E, E, E, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2700 (And.intro z_2701 trivial))

theorem z_2703 : le (tf [T, T, E, F, E, E, E, T, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, T, F, T, F, E, F] [([T, E, T, F, E, E, E, T, F, T, F, E, F], [T, E, T, F, E, E, F, T, E, T, F, E, F]), ([T, T, E, F, E, E, E, T, F, E, F, T, F], [T, T, F, E, E, E, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1851 (And.intro z_2702 trivial))

theorem z_2704 : le (tf [T, T, E, F, E, E, T, E, F, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, T, E, F, E, F, T, F] [([T, E, T, F, E, E, T, E, F, E, F, T, F], [T, F, T, E, E, E, T, E, F, E, F, T, F]), ([T, T, E, F, E, E, E, T, F, E, F, T, F], [T, T, F, E, E, E, E, T, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2329 (And.intro z_2702 trivial))

theorem z_2705 : le (tf [T, T, E, E, F, E, T, E, F, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, E, F, T, F, E, F] [([T, E, T, E, F, E, T, E, F, T, F, E, F], [T, E, T, F, E, E, T, E, F, T, F, E, F]), ([T, T, E, E, F, E, E, T, F, T, F, E, F], [T, T, E, F, E, E, E, T, F, T, F, E, F]), ([T, T, E, E, F, E, T, E, F, E, F, T, F], [T, T, E, F, E, E, T, E, F, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2330 (And.intro z_2703 (And.intro z_2704 trivial)))

theorem z_2706 : le (tf [T, T, E, E, E, F, T, T, F, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, E, F, T, T, F, E, F, E, F] [([T, E, T, E, E, F, T, T, F, E, F, E, F], [T, E, T, E, F, E, T, T, F, E, F, E, F]), ([T, T, E, E, E, F, T, E, F, T, F, E, F], [T, T, E, E, F, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2695 (And.intro z_2705 trivial))

theorem z_2707 : le (tf [T, F, E, E, T, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, E, E, F, T, E, F, T, F] [([E, F, T, E, T, E, E, F, T, E, F, T, F], [E, F, T, E, T, E, F, E, T, E, F, T, F]), ([T, F, E, E, E, T, E, F, T, E, F, T, F], [T, F, E, E, E, T, F, E, T, E, F, T, F]), ([T, F, E, E, T, E, E, F, E, T, F, T, F], [T, F, E, E, T, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2270 (And.intro z_2263 (And.intro z_2698 trivial)))

theorem z_2708 : le (tf [T, E, F, E, T, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, E, F, T, T, F, E, F] [([E, T, F, E, T, E, E, F, T, T, F, E, F], [E, T, F, E, T, E, F, E, T, T, F, E, F]), ([T, E, F, E, E, T, E, F, T, T, F, E, F], [T, F, E, E, E, T, E, F, T, T, F, E, F]), ([T, E, F, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_333 (And.intro z_2264 (And.intro z_2707 trivial)))

theorem z_2709 : le (tf [T, E, F, E, T, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, T, F, E, E, F, T, F] [([E, T, F, E, T, E, T, F, E, E, F, T, F], [E, T, F, E, T, F, T, E, E, E, F, T, F]), ([T, E, F, E, E, T, T, F, E, E, F, T, F], [T, F, E, E, E, T, T, F, E, E, F, T, F]), ([T, E, F, E, T, E, E, F, T, E, F, T, F], [T, F, E, E, T, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_383 (And.intro z_2265 (And.intro z_2707 trivial)))

theorem z_2710 : le (tf [T, E, E, F, T, E, T, F, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, E, T, F, E, T, F, E, F] [([E, T, E, F, T, E, T, F, E, T, F, E, F], [E, T, F, E, T, E, T, F, E, T, F, E, F]), ([T, E, E, F, E, T, T, F, E, T, F, E, F], [T, E, F, E, E, T, T, F, E, T, F, E, F]), ([T, E, E, F, T, E, E, F, T, T, F, E, F], [T, E, F, E, T, E, E, F, T, T, F, E, F]), ([T, E, E, F, T, E, T, F, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_384 (And.intro z_2266 (And.intro z_2708 (And.intro z_2709 trivial))))

theorem z_2711 : le (tf [T, F, T, E, E, E, F, E, E, T, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, F, E, E, T, F, T, F] [([T, F, E, T, E, E, F, E, E, T, F, T, F], [T, F, E, T, E, F, E, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2326 trivial)

theorem z_2712 : le (tf [T, F, T, E, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, E, F, T, E, F, T, F] [([T, F, E, T, E, E, E, F, T, E, F, T, F], [T, F, E, T, E, E, F, E, T, E, F, T, F]), ([T, F, T, E, E, E, E, F, E, T, F, T, F], [T, F, T, E, E, E, F, E, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2327 (And.intro z_2711 trivial))

theorem z_2713 : le (tf [T, E, T, F, E, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, E, F, T, T, F, E, F] [([E, T, T, F, E, E, E, F, T, T, F, E, F], [E, T, T, F, E, E, F, E, T, T, F, E, F]), ([T, E, E, F, T, E, E, F, T, T, F, E, F], [T, E, F, E, T, E, E, F, T, T, F, E, F]), ([T, E, T, F, E, E, E, F, T, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_722 (And.intro z_2708 (And.intro z_2712 trivial)))

theorem z_2714 : le (tf [T, E, T, F, E, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, T, F, E, E, F, T, F] [([E, T, T, F, E, E, T, F, E, E, F, T, F], [E, T, T, F, E, F, T, E, E, E, F, T, F]), ([T, E, E, F, T, E, T, F, E, E, F, T, F], [T, E, F, E, T, E, T, F, E, E, F, T, F]), ([T, E, T, F, E, E, E, F, T, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_726 (And.intro z_2709 (And.intro z_2712 trivial)))

theorem z_2715 : le (tf [T, T, E, F, E, E, E, F, T, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, E, F, T, E, F, T, F] [([T, E, T, F, E, E, E, F, T, E, F, T, F], [T, F, T, E, E, E, E, F, T, E, F, T, F]), ([T, T, E, F, E, E, E, F, E, T, F, T, F], [T, T, F, E, E, E, E, F, E, T, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2712 (And.intro z_2701 trivial))

theorem z_2716 : le (tf [T, T, E, E, F, E, E, F, T, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, E, F, T, T, F, E, F] [([T, E, T, E, F, E, E, F, T, T, F, E, F], [T, E, T, F, E, E, E, F, T, T, F, E, F]), ([T, T, E, E, F, E, E, F, T, E, F, T, F], [T, T, E, F, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2713 (And.intro z_2715 trivial))

theorem z_2717 : le (tf [T, T, E, E, F, E, T, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, F, E, E, F, T, F] [([T, E, T, E, F, E, T, F, E, E, F, T, F], [T, E, T, F, E, E, T, F, E, E, F, T, F]), ([T, T, E, E, F, E, E, F, T, E, F, T, F], [T, T, E, F, E, E, E, F, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2714 (And.intro z_2715 trivial))

theorem z_2718 : le (tf [T, T, E, E, T, F, E, F, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, E, E, T, F, E, F, E, E, F, T, F] [([T, E, T, E, T, F, E, F, E, E, F, T, F], [T, E, T, F, T, E, E, F, E, E, F, T, F]), ([T, T, E, E, E, F, T, F, E, E, F, T, F], [T, T, E, E, F, E, T, F, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1853 (And.intro z_2717 trivial))

theorem z_2719 : le (tf [T, T, F, T, F, F, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, F, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2720 : le (tf [T, T, F, T, F, F, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, E, E, T, E] [([T, T, F, T, F, F, E, F, E, E, E, E, T], [T, T, F, T, F, F, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2719 trivial)

theorem z_2721 : le (tf [T, T, F, T, F, F, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, T, E, E] [([T, T, F, T, F, F, E, E, F, E, E, T, E], [T, T, F, T, F, F, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2720 trivial)

theorem z_2722 : le (tf [T, T, F, T, F, F, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, F, E, E, E] [([T, T, F, T, F, F, E, E, E, F, T, E, E], [T, T, F, T, F, F, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2721 trivial)

theorem z_2723 : le (tf [T, T, F, T, F, F, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, E, F, E, E] [([T, T, F, T, F, F, E, E, T, E, F, E, E], [T, T, F, T, F, F, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2722 trivial)

theorem z_2724 : le (tf [T, T, F, T, F, F, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, T, E, E, E, E, F, E] [([T, T, F, T, F, F, E, T, E, E, E, F, E], [T, T, F, T, F, F, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2723 trivial)

theorem z_2725 : le (tf [T, T, F, T, F, F, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2726 : le (tf [T, T, F, T, F, F, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, E, T, E] [([T, T, F, T, F, F, E, E, F, E, E, E, T], [T, T, F, T, F, F, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2725 trivial)

theorem z_2727 : le (tf [T, T, F, T, F, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, F, T, E, E] [([T, T, F, T, F, F, E, E, E, F, E, T, E], [T, T, F, T, F, F, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2726 trivial)

theorem z_2728 : le (tf [T, T, F, T, F, F, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2729 : le (tf [T, T, F, T, F, F, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, F, E, T, E] [([T, T, F, T, F, F, E, E, E, F, E, E, T], [T, T, F, T, F, F, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2728 trivial)

theorem z_2730 : le (tf [T, T, F, T, F, F, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, T, F, E, E] [([T, T, F, T, F, F, E, E, E, E, F, T, E], [T, T, F, T, F, F, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2729 trivial)

theorem z_2731 : le (tf [T, T, F, T, F, F, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, T, E, E, F, E] [([T, T, F, T, F, F, E, E, E, T, E, F, E], [T, T, F, T, F, F, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2730 trivial)

theorem z_2732 : le (tf [T, T, F, T, F, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, T, E, E, E, E, F] [([T, T, F, T, F, F, E, E, T, E, E, E, F], [T, T, F, T, F, F, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2731 trivial)

theorem z_2733 : le (tf [T, T, F, F, E, T, T, F, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, F, E, E, E, E, F] [([T, T, F, F, E, T, E, F, T, E, E, E, F], [T, T, F, F, E, T, F, E, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2420 trivial)

theorem z_2734 : le (tf [T, T, F, T, F, F, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, T, E, F, E] [([T, T, F, T, F, F, E, E, E, E, T, F, E], [T, T, F, T, F, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2727 trivial)

theorem z_2735 : le (tf [T, T, F, T, F, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2736 : le (tf [T, T, F, T, F, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, T, F, E] [([T, T, F, T, F, F, E, E, E, E, E, F, T], [T, T, F, T, F, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2735 trivial)

theorem z_2737 : le (tf [T, T, F, T, F, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, T, E, E, F] [([T, T, F, T, F, F, E, E, E, E, T, E, F], [T, T, F, T, F, F, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2736 trivial)

theorem z_2738 : le (tf [T, T, F, T, F, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2739 : le (tf [T, T, F, T, F, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, F, T, E] [([T, T, F, T, F, F, E, E, E, E, F, E, T], [T, T, F, T, F, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2738 trivial)

theorem z_2740 : le (tf [T, T, F, T, F, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, T, E, F] [([T, T, F, T, F, F, E, E, E, E, E, T, F], [T, T, F, T, F, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2739 trivial)

theorem z_2741 : le (tf [T, T, F, F, F, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2742 : le (tf [T, T, F, F, F, E, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, F, E, T] [([T, T, F, F, F, E, E, E, E, E, F, T, T], [T, T, F, F, F, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2741 trivial)

theorem z_2743 : le (tf [T, T, F, F, F, E, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, T, F, E] [([T, T, F, F, F, E, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2742 trivial)

theorem z_2744 : le (tf [T, T, F, F, F, E, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, T, E, E, F, T] [([T, T, F, F, F, E, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2742 trivial)

theorem z_2745 : le (tf [T, T, F, F, E, F, E, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, T, F, E] [([T, T, F, F, E, F, E, E, E, T, T, F, E], [T, T, F, F, F, E, E, E, E, T, T, F, E]), ([T, T, F, F, E, F, E, E, T, E, E, F, T], [T, T, F, F, F, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2743 (And.intro z_2744 trivial))

theorem z_2746 : le (tf [T, T, F, F, E, E, F, E, T, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, T, E, F, E] [([T, T, F, F, E, E, F, E, T, E, T, F, E], [T, T, F, F, E, F, E, E, T, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2745 trivial)

theorem z_2747 : le (tf [T, T, F, F, F, E, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, T, T, E] [([T, T, F, F, F, E, E, E, E, F, T, E, T], [T, T, F, F, F, E, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2394 trivial)

theorem z_2748 : le (tf [T, T, F, F, E, F, E, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, F, E, T, E] [([T, T, F, F, E, F, E, E, E, F, T, T, E], [T, T, F, F, F, E, E, E, E, F, T, T, E]), ([T, T, F, F, E, F, E, E, T, F, E, E, T], [T, T, F, F, F, E, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2747 (And.intro z_2395 trivial))

theorem z_2749 : le (tf [T, T, F, F, E, E, F, E, T, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, F, T, E, E] [([T, T, F, F, E, E, F, E, T, F, E, T, E], [T, T, F, F, E, F, E, E, T, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2748 trivial)

theorem z_2750 : le (tf [T, T, F, F, F, E, T, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, T, E, E, F, E, E, T] [([T, T, F, F, F, E, E, T, E, F, E, E, T], [T, T, F, F, F, E, E, T, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2387 trivial)

theorem z_2751 : le (tf [T, T, F, F, E, F, T, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, F, E, T, E] [([T, T, F, F, E, F, E, T, E, F, E, T, E], [T, T, F, F, E, F, E, T, F, E, E, T, E]), ([T, T, F, F, E, F, T, E, E, F, E, E, T], [T, T, F, F, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2388 (And.intro z_2750 trivial))

theorem z_2752 : le (tf [T, T, F, F, E, E, T, F, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, F, T, E, E] [([T, T, F, F, E, E, E, F, T, F, T, E, E], [T, T, F, F, E, E, F, E, T, F, T, E, E]), ([T, T, F, F, E, E, T, F, E, F, E, T, E], [T, T, F, F, E, F, T, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2749 (And.intro z_2751 trivial))

theorem z_2753 : le (tf [T, T, F, F, E, E, T, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, T, E, F, E] [([T, T, F, F, E, E, E, F, T, T, E, F, E], [T, T, F, F, E, E, F, E, T, T, E, F, E]), ([T, T, F, F, E, E, T, F, E, E, T, F, E], [T, T, F, F, E, E, T, F, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2746 (And.intro z_2752 trivial))

theorem z_2754 : le (tf [T, T, F, F, E, E, T, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, F, E, E, F, E] [([T, T, F, F, E, E, T, E, F, T, E, F, E], [T, T, F, F, E, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2753 trivial)

theorem z_2755 : le (tf [T, T, F, F, E, F, E, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, T, E, F] [([T, T, F, F, E, F, E, E, T, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, T, F, E]), ([T, T, F, F, E, F, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2745 (And.intro z_2416 trivial))

theorem z_2756 : le (tf [T, T, F, F, F, T, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, T, E, E, E, E, F, E, T] [([T, T, F, F, F, E, T, E, E, E, F, E, T], [T, T, F, F, F, E, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2750 trivial)

theorem z_2757 : le (tf [T, T, F, F, E, T, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, F, T, E] [([T, T, F, F, E, E, F, T, E, E, F, T, E], [T, T, F, F, E, F, E, T, E, E, F, T, E]), ([T, T, F, F, E, T, F, E, E, E, F, E, T], [T, T, F, F, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2416 (And.intro z_2756 trivial))

theorem z_2758 : le (tf [T, T, F, F, E, T, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, T, E, F] [([T, T, F, F, E, E, F, T, E, E, T, E, F], [T, T, F, F, E, F, E, T, E, E, T, E, F]), ([T, T, F, F, E, T, F, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2755 (And.intro z_2757 trivial))

theorem z_2759 : le (tf [T, T, F, F, E, T, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, T, E, E, F] [([T, T, F, F, E, E, T, F, E, T, E, E, F], [T, T, F, F, E, E, T, F, E, T, E, F, E]), ([T, T, F, F, E, T, E, F, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2753 (And.intro z_2758 trivial))

theorem z_2760 : le (tf [T, T, F, F, E, T, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, F, E, E, E, F] [([T, T, F, F, E, E, T, T, F, E, E, E, F], [T, T, F, F, E, E, T, T, F, E, E, F, E]), ([T, T, F, F, E, T, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2754 (And.intro z_2759 trivial))

theorem z_2761 : le (tf [T, T, F, T, F, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, F, E, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2762 : le (tf [T, T, F, T, F, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, E, E, T, E, F] [([T, T, F, E, F, T, F, E, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, F]), ([T, T, F, T, F, E, F, E, E, E, E, T, F], [T, T, F, T, F, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2758 (And.intro z_2761 trivial))

theorem z_2763 : le (tf [T, T, F, T, F, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, T, E, E, F] [([T, T, F, E, F, T, E, F, E, T, E, E, F], [T, T, F, F, E, T, E, F, E, T, E, E, F]), ([T, T, F, T, F, E, E, F, E, E, T, E, F], [T, T, F, T, F, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2759 (And.intro z_2762 trivial))

theorem z_2764 : le (tf [T, T, F, T, F, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, T, F, E, E, E, F] [([T, T, F, E, F, T, E, T, F, E, E, E, F], [T, T, F, F, E, T, E, T, F, E, E, E, F]), ([T, T, F, T, F, E, E, E, F, T, E, E, F], [T, T, F, T, F, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 (And.intro z_2763 trivial))

theorem z_2765 : le (tf [T, T, F, F, F, E, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, F, T, E] [([T, T, F, F, F, E, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2359 trivial)

theorem z_2766 : le (tf [T, T, F, F, F, E, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, T, E, F] [([T, T, F, F, F, E, E, E, E, T, E, T, F], [T, T, F, F, F, E, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2765 trivial)

theorem z_2767 : le (tf [T, T, F, F, E, F, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, T, E, F] [([T, T, F, F, E, F, E, E, E, T, T, E, F], [T, T, F, F, F, E, E, E, E, T, T, E, F]), ([T, T, F, F, E, F, E, E, T, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2766 (And.intro z_2426 trivial))

theorem z_2768 : le (tf [T, T, F, F, E, E, F, E, T, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, T, E, E, F] [([T, T, F, F, E, E, F, E, T, E, T, E, F], [T, T, F, F, E, F, E, E, T, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2767 trivial)

theorem z_2769 : le (tf [T, T, F, F, F, E, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, F, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2770 : le (tf [T, T, F, F, F, E, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, F, T, E, T] [([T, T, F, F, F, E, E, E, E, F, E, T, T], [T, T, F, F, F, E, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2769 trivial)

theorem z_2771 : le (tf [T, T, F, F, F, E, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, T, E, F, T] [([T, T, F, F, F, E, E, E, E, E, T, F, T], [T, T, F, F, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2770 trivial)

theorem z_2772 : le (tf [T, T, F, F, E, F, E, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, T, F, E] [([T, T, F, F, E, F, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2771 trivial)

theorem z_2773 : le (tf [T, T, F, F, E, F, E, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, F, T] [([T, T, F, F, E, F, E, E, E, T, E, F, T], [T, T, F, F, F, E, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2771 trivial)

theorem z_2774 : le (tf [T, T, F, F, E, E, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, T, F, E] [([T, T, F, F, E, E, F, E, E, T, T, F, E], [T, T, F, F, E, F, E, E, E, T, T, F, E]), ([T, T, F, F, E, E, F, E, T, E, E, F, T], [T, T, F, F, E, F, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2772 (And.intro z_2773 trivial))

theorem z_2775 : le (tf [T, T, F, F, E, F, T, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, E, F, T] [([T, T, F, F, E, F, E, T, E, E, E, F, T], [T, T, F, F, E, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2428 trivial)

theorem z_2776 : le (tf [T, T, F, F, E, E, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, T, F, E] [([T, T, F, F, E, E, E, F, T, E, T, F, E], [T, T, F, F, E, E, F, E, T, E, T, F, E]), ([T, T, F, F, E, E, T, F, E, E, E, F, T], [T, T, F, F, E, F, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2774 (And.intro z_2775 trivial))

theorem z_2777 : le (tf [T, T, F, F, E, E, T, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, T, E, E, F] [([T, T, F, F, E, E, E, F, T, T, E, E, F], [T, T, F, F, E, E, F, E, T, T, E, E, F]), ([T, T, F, F, E, E, T, F, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2768 (And.intro z_2776 trivial))

theorem z_2778 : le (tf [T, T, F, F, E, E, T, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, F, E, E, E, F] [([T, T, F, F, E, E, T, E, F, T, E, E, F], [T, T, F, F, E, E, T, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2777 trivial)

theorem z_2779 : le (tf [T, T, F, F, E, F, E, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, F, T, T, E] [([T, T, F, F, E, F, E, E, E, F, T, E, T], [T, T, F, F, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2770 trivial)

theorem z_2780 : le (tf [T, T, F, F, E, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, F, E, E, T] [([T, T, F, F, E, F, E, E, E, F, T, E, T], [T, T, F, F, F, E, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2770 trivial)

theorem z_2781 : le (tf [T, T, F, F, E, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, F, E, T, E] [([T, T, F, F, E, E, F, E, E, F, T, T, E], [T, T, F, F, E, F, E, E, E, F, T, T, E]), ([T, T, F, F, E, E, F, E, T, F, E, E, T], [T, T, F, F, E, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2779 (And.intro z_2780 trivial))

theorem z_2782 : le (tf [T, T, F, F, E, E, T, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, F, E, T, E] [([T, T, F, F, E, E, E, F, T, F, E, T, E], [T, T, F, F, E, E, F, E, T, F, E, T, E]), ([T, T, F, F, E, E, T, F, E, F, E, E, T], [T, T, F, F, E, F, T, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2781 (And.intro z_2365 trivial))

theorem z_2783 : le (tf [T, T, F, F, E, E, T, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, T, F, E, E] [([T, T, F, F, E, E, E, F, T, T, F, E, E], [T, T, F, F, E, E, F, E, T, T, F, E, E]), ([T, T, F, F, E, E, T, F, E, E, F, T, E], [T, T, F, F, E, E, T, F, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2427 (And.intro z_2782 trivial))

theorem z_2784 : le (tf [T, T, F, F, E, E, T, F, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, T, E, E, F, E] [([T, T, F, F, E, E, T, F, E, T, E, F, E], [T, T, F, F, E, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2783 trivial)

theorem z_2785 : le (tf [T, T, F, F, E, T, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, E, F, T] [([T, T, F, F, E, E, T, F, E, E, E, F, T], [T, T, F, F, E, F, T, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2775 trivial)

theorem z_2786 : le (tf [T, T, F, F, E, T, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, T, F, E] [([T, T, F, F, E, E, T, E, F, E, T, F, E], [T, T, F, F, E, E, T, F, E, E, T, F, E]), ([T, T, F, F, E, T, E, E, F, E, E, F, T], [T, T, F, F, E, T, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2776 (And.intro z_2785 trivial))

theorem z_2787 : le (tf [T, T, F, F, E, T, E, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, T, F, E, F, E] [([T, T, F, F, E, E, T, E, T, F, E, F, E], [T, T, F, F, E, E, T, F, T, E, E, F, E]), ([T, T, F, F, E, T, E, E, E, F, T, F, E], [T, T, F, F, E, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2784 (And.intro z_2786 trivial))

theorem z_2788 : le (tf [T, T, F, F, E, T, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, E, F, E, E, F] [([T, T, F, F, E, E, T, T, E, F, E, E, F], [T, T, F, F, E, E, T, T, F, E, E, E, F]), ([T, T, F, F, E, T, E, E, T, F, E, E, F], [T, T, F, F, E, T, E, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2778 (And.intro z_2787 trivial))

theorem z_2789 : le (tf [T, T, F, T, F, E, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, E, F, T] [([T, T, F, E, F, T, E, F, E, E, E, F, T], [T, T, F, F, E, T, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2785 trivial)

theorem z_2790 : le (tf [T, T, F, T, F, E, E, E, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, T, F, E] [([T, T, F, E, F, T, E, E, F, E, T, F, E], [T, T, F, F, E, T, E, E, F, E, T, F, E]), ([T, T, F, T, F, E, E, E, F, E, E, F, T], [T, T, F, T, F, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2786 (And.intro z_2789 trivial))

theorem z_2791 : le (tf [T, T, F, T, F, E, E, E, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, T, F, E, F, E] [([T, T, F, E, F, T, E, E, T, F, E, F, E], [T, T, F, F, E, T, E, E, T, F, E, F, E]), ([T, T, F, T, F, E, E, E, E, F, T, F, E], [T, T, F, T, F, E, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_2790 trivial))

theorem z_2792 : le (tf [T, T, F, T, F, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, T, E, F, E, E, F] [([T, T, F, E, F, T, E, T, E, F, E, E, F], [T, T, F, F, E, T, E, T, E, F, E, E, F]), ([T, T, F, T, F, E, E, E, T, F, E, E, F], [T, T, F, T, F, E, E, E, T, F, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2788 (And.intro z_2791 trivial))

theorem z_2793 : le (tf [T, T, F, F, E, E, T, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, T, E, E, E, F] [([T, T, F, F, E, E, T, F, E, T, E, E, F], [T, T, F, F, E, E, T, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2753 trivial)

theorem z_2794 : le (tf [T, T, F, F, E, E, T, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, E, F, E, E, F] [([T, T, F, F, E, E, T, E, T, F, E, E, F], [T, T, F, F, E, E, T, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2793 trivial)

theorem z_2795 : le (tf [T, T, F, F, E, F, E, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, F, T, E] [([T, T, F, F, E, F, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2742 trivial)

theorem z_2796 : le (tf [T, T, F, F, E, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, T, E, F] [([T, T, F, F, E, F, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2795 trivial)

theorem z_2797 : le (tf [T, T, F, F, E, F, E, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, E, T, F] [([T, T, F, F, E, F, E, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2795 trivial)

theorem z_2798 : le (tf [T, T, F, F, E, E, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, T, E, F] [([T, T, F, F, E, E, F, E, E, T, T, E, F], [T, T, F, F, E, F, E, E, E, T, T, E, F]), ([T, T, F, F, E, E, F, E, T, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2796 (And.intro z_2797 trivial))

theorem z_2799 : le (tf [T, T, F, F, E, F, T, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, E, T, F] [([T, T, F, F, E, F, E, T, E, E, E, T, F], [T, T, F, F, E, F, E, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2416 trivial)

theorem z_2800 : le (tf [T, T, F, F, E, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, T, E, F] [([T, T, F, F, E, E, E, F, T, E, T, E, F], [T, T, F, F, E, E, F, E, T, E, T, E, F]), ([T, T, F, F, E, E, T, F, E, E, E, T, F], [T, T, F, F, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2798 (And.intro z_2799 trivial))

theorem z_2801 : le (tf [T, T, F, F, E, T, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, E, T, F] [([T, T, F, F, E, E, T, F, E, E, E, T, F], [T, T, F, F, E, F, T, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2799 trivial)

theorem z_2802 : le (tf [T, T, F, F, E, T, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, T, E, F] [([T, T, F, F, E, E, T, E, F, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, T, E, F]), ([T, T, F, F, E, T, E, E, F, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2800 (And.intro z_2801 trivial))

theorem z_2803 : le (tf [T, T, F, F, E, T, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, T, F, E, E, F] [([T, T, F, F, E, E, T, E, T, F, E, E, F], [T, T, F, F, E, E, T, F, T, E, E, E, F]), ([T, T, F, F, E, T, E, E, E, F, T, E, F], [T, T, F, F, E, T, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2793 (And.intro z_2802 trivial))

theorem z_2804 : le (tf [T, T, F, F, E, T, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, E, E, F, E, F] [([T, T, F, F, E, E, T, T, E, E, F, E, F], [T, T, F, F, E, E, T, T, E, F, E, E, F]), ([T, T, F, F, E, T, E, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2794 (And.intro z_2803 trivial))

theorem z_2805 : le (tf [T, T, F, T, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, E, T, F] [([T, T, F, E, F, T, E, F, E, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2801 trivial)

theorem z_2806 : le (tf [T, T, F, T, F, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, T, E, F] [([T, T, F, E, F, T, E, E, F, E, T, E, F], [T, T, F, F, E, T, E, E, F, E, T, E, F]), ([T, T, F, T, F, E, E, E, F, E, E, T, F], [T, T, F, T, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2802 (And.intro z_2805 trivial))

theorem z_2807 : le (tf [T, T, F, T, F, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, T, F, E, E, F] [([T, T, F, E, F, T, E, E, T, F, E, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F]), ([T, T, F, T, F, E, E, E, E, F, T, E, F], [T, T, F, T, F, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2803 (And.intro z_2806 trivial))

theorem z_2808 : le (tf [T, T, F, T, F, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, T, E, E, F, E, F] [([T, T, F, E, F, T, E, T, E, E, F, E, F], [T, T, F, F, E, T, E, T, E, E, F, E, F]), ([T, T, F, T, F, E, E, E, T, E, F, E, F], [T, T, F, T, F, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2804 (And.intro z_2807 trivial))

theorem z_2809 : le (tf [T, T, F, F, E, F, E, E, E, E, T, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, T, F, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2810 : le (tf [T, T, F, F, E, E, F, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, E, F, T] [([T, T, F, F, E, E, F, E, E, E, T, F, T], [T, T, F, F, E, F, E, E, E, E, T, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2809 trivial)

theorem z_2811 : le (tf [T, T, F, F, E, E, E, F, E, T, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, T, F, E] [([T, T, F, F, E, E, E, F, E, T, E, F, T], [T, T, F, F, E, E, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2810 trivial)

theorem z_2812 : le (tf [T, T, F, F, E, E, F, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, E, F, T] [([T, T, F, F, E, E, F, E, T, E, E, F, T], [T, T, F, F, E, F, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2773 trivial)

theorem z_2813 : le (tf [T, T, F, F, E, E, E, T, F, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, T, F, E] [([T, T, F, F, E, E, E, E, F, T, T, F, E], [T, T, F, F, E, E, E, F, E, T, T, F, E]), ([T, T, F, F, E, E, E, T, F, E, E, F, T], [T, T, F, F, E, E, F, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2811 (And.intro z_2812 trivial))

theorem z_2814 : le (tf [T, T, F, F, E, E, E, T, T, F, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, T, F, E, F, E] [([T, T, F, F, E, E, E, T, E, F, T, F, E], [T, T, F, F, E, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2813 trivial)

theorem z_2815 : le (tf [T, T, F, F, F, E, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2816 : le (tf [T, T, F, F, E, F, E, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, E, T, F] [([T, T, F, F, E, F, E, E, E, E, T, T, F], [T, T, F, F, F, E, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2815 trivial)

theorem z_2817 : le (tf [T, T, F, F, E, E, F, E, T, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, E, T, F] [([T, T, F, F, E, E, F, E, E, T, E, T, F], [T, T, F, F, E, F, E, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2816 trivial)

theorem z_2818 : le (tf [T, T, F, F, E, E, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, E, T, F] [([T, T, F, F, E, E, E, F, T, E, E, T, F], [T, T, F, F, E, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2817 trivial)

theorem z_2819 : le (tf [T, T, F, F, E, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, E, T, E, F] [([T, T, F, F, E, E, E, T, F, E, T, E, F], [T, T, F, F, E, E, E, T, F, E, T, F, E]), ([T, T, F, F, E, E, T, E, F, E, E, T, F], [T, T, F, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2813 (And.intro z_2818 trivial))

theorem z_2820 : le (tf [T, T, F, F, E, E, T, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, T, F, E, E, F] [([T, T, F, F, E, E, E, T, T, F, E, E, F], [T, T, F, F, E, E, E, T, T, F, E, F, E]), ([T, T, F, F, E, E, T, E, E, F, T, E, F], [T, T, F, F, E, E, T, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2814 (And.intro z_2819 trivial))

theorem z_2821 : le (tf [T, T, F, F, E, E, T, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, E, E, F, E, F] [([T, T, F, F, E, E, T, E, T, E, F, E, F], [T, T, F, F, E, E, T, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2820 trivial)

theorem z_2822 : le (tf [T, T, F, F, E, T, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, T, E, E, F] [([T, T, F, F, E, E, T, E, F, T, E, E, F], [T, T, F, F, E, E, T, F, E, T, E, E, F]), ([T, T, F, F, E, T, E, E, F, E, T, E, F], [T, T, F, F, E, T, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2777 (And.intro z_2786 trivial))

theorem z_2823 : le (tf [T, T, F, F, E, T, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, T, E, F, E, F] [([T, T, F, F, E, E, T, E, T, E, F, E, F], [T, T, F, F, E, E, T, E, T, F, E, E, F]), ([T, T, F, F, E, T, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2820 (And.intro z_2822 trivial))

theorem z_2824 : le (tf [T, T, F, F, E, T, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, E, E, E, F, F] [([T, T, F, F, E, E, T, T, E, E, E, F, F], [T, T, F, F, E, E, T, T, E, E, F, E, F]), ([T, T, F, F, E, T, E, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2821 (And.intro z_2823 trivial))

theorem z_2825 : le (tf [T, T, F, T, F, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, T, E, E, F] [([T, T, F, E, F, T, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, T, F, T, F, E, E, E, F, E, T, E, F], [T, T, F, T, F, E, E, E, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2822 (And.intro z_2790 trivial))

theorem z_2826 : le (tf [T, T, F, T, F, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, T, E, F, E, F] [([T, T, F, E, F, T, E, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, T, F, T, F, E, E, E, E, T, F, E, F], [T, T, F, T, F, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2823 (And.intro z_2825 trivial))

theorem z_2827 : le (tf [T, T, F, T, F, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, T, E, E, E, F, F] [([T, T, F, E, F, T, E, T, E, E, E, F, F], [T, T, F, F, E, T, E, T, E, E, E, F, F]), ([T, T, F, T, F, E, E, E, T, E, E, F, F], [T, T, F, T, F, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2824 (And.intro z_2826 trivial))

theorem z_2828 : le (tf [T, T, F, F, E, T, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, T, E, E, F, E, E, F] [([T, T, F, F, E, T, E, T, E, F, E, E, F], [T, T, F, F, E, T, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 trivial)

theorem z_2829 : le (tf [T, T, F, F, T, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, T, E, F, E, E, F] [([T, T, F, F, E, T, E, T, E, F, E, E, F], [T, T, F, F, E, T, E, T, F, E, E, E, F]), ([T, T, F, F, T, E, E, E, T, F, E, E, F], [T, T, F, F, T, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 (And.intro z_2422 trivial))

theorem z_2830 : le (tf [T, T, F, F, T, E, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, T, E, E, E, F, E, F] [([T, T, F, F, E, T, T, E, E, E, F, E, F], [T, T, F, F, E, T, T, E, E, F, E, E, F]), ([T, T, F, F, T, E, E, T, E, E, F, E, F], [T, T, F, F, T, E, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2828 (And.intro z_2829 trivial))

theorem z_2831 : le (tf [T, T, F, F, E, T, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, T, F] [([T, T, F, F, E, E, F, T, E, E, E, T, F], [T, T, F, F, E, E, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2429 trivial)

theorem z_2832 : le (tf [T, T, F, F, T, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, E, T, F] [([T, T, F, F, E, T, E, F, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2831 trivial)

theorem z_2833 : le (tf [T, T, F, F, T, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, F, E, T, E, F] [([T, T, F, F, E, T, E, E, F, E, T, E, F], [T, T, F, F, E, T, E, E, F, E, T, F, E]), ([T, T, F, F, T, E, E, E, F, E, E, T, F], [T, T, F, F, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2786 (And.intro z_2832 trivial))

theorem z_2834 : le (tf [T, T, F, F, T, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, T, F, E, E, F] [([T, T, F, F, E, T, E, E, T, F, E, E, F], [T, T, F, F, E, T, E, E, T, F, E, F, E]), ([T, T, F, F, T, E, E, E, E, F, T, E, F], [T, T, F, F, T, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2787 (And.intro z_2833 trivial))

theorem z_2835 : le (tf [T, T, F, F, T, E, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, T, E, E, F, E, F] [([T, T, F, F, E, T, E, T, E, E, F, E, F], [T, T, F, F, E, T, E, T, E, F, E, E, F]), ([T, T, F, F, T, E, E, E, T, E, F, E, F], [T, T, F, F, T, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2788 (And.intro z_2834 trivial))

theorem z_2836 : le (tf [T, T, F, F, T, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, E, T, F] [([T, T, F, F, E, T, F, E, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2757 trivial)

theorem z_2837 : le (tf [T, T, F, F, T, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, T, E, F] [([T, T, F, F, E, T, E, F, E, E, T, E, F], [T, T, F, F, E, T, F, E, E, E, T, E, F]), ([T, T, F, F, T, E, E, F, E, E, E, T, F], [T, T, F, F, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2758 (And.intro z_2836 trivial))

theorem z_2838 : le (tf [T, T, F, F, T, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, F, T, E, E, F] [([T, T, F, F, E, T, E, E, F, T, E, E, F], [T, T, F, F, E, T, E, F, E, T, E, E, F]), ([T, T, F, F, T, E, E, E, F, E, T, E, F], [T, T, F, F, T, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2759 (And.intro z_2837 trivial))

theorem z_2839 : le (tf [T, T, F, F, T, E, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, T, E, F, E, F] [([T, T, F, F, E, T, E, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F]), ([T, T, F, F, T, E, E, E, E, T, F, E, F], [T, T, F, F, T, E, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2803 (And.intro z_2838 trivial))

theorem z_2840 : le (tf [T, T, F, F, T, E, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, T, E, E, E, F, F] [([T, T, F, F, E, T, E, T, E, E, E, F, F], [T, T, F, F, E, T, E, T, E, E, F, E, F]), ([T, T, F, F, T, E, E, E, T, E, E, F, F], [T, T, F, F, T, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2804 (And.intro z_2839 trivial))

theorem z_2841 : le (tf [T, T, F, F, E, F, E, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2842 : le (tf [T, T, F, F, E, E, F, E, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, E, T, F] [([T, T, F, F, E, E, F, E, E, E, T, T, F], [T, T, F, F, E, F, E, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2841 trivial)

theorem z_2843 : le (tf [T, T, F, F, E, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, T, E, F] [([T, T, F, F, E, E, E, F, E, T, E, T, F], [T, T, F, F, E, E, F, E, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2842 trivial)

theorem z_2844 : le (tf [T, T, F, F, E, E, F, T, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, E, E, T, F] [([T, T, F, F, E, E, F, E, T, E, E, T, F], [T, T, F, F, E, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2797 trivial)

theorem z_2845 : le (tf [T, T, F, F, E, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, T, E, F] [([T, T, F, F, E, E, E, E, F, T, T, E, F], [T, T, F, F, E, E, E, F, E, T, T, E, F]), ([T, T, F, F, E, E, E, T, F, E, E, T, F], [T, T, F, F, E, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2843 (And.intro z_2844 trivial))

theorem z_2846 : le (tf [T, T, F, F, E, E, E, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, T, F, E, E, F] [([T, T, F, F, E, E, E, T, E, F, T, E, F], [T, T, F, F, E, E, E, T, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2845 trivial)

theorem z_2847 : le (tf [T, T, F, F, E, E, F, T, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, T, E, T, E, E, F] [([T, T, F, F, E, E, F, E, T, T, E, E, F], [T, T, F, F, E, E, F, E, T, T, E, F, E]), ([T, T, F, F, E, E, F, T, E, E, T, E, F], [T, T, F, F, E, F, E, T, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2746 (And.intro z_2755 trivial))

theorem z_2848 : le (tf [T, T, F, F, E, E, T, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, T, E, E, F] [([T, T, F, F, E, E, E, T, F, T, E, E, F], [T, T, F, F, E, E, F, T, E, T, E, E, F]), ([T, T, F, F, E, E, T, E, F, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2847 (And.intro z_2800 trivial))

theorem z_2849 : le (tf [T, T, F, F, E, E, T, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, T, E, F, E, F] [([T, T, F, F, E, E, E, T, T, E, F, E, F], [T, T, F, F, E, E, E, T, T, F, E, E, F]), ([T, T, F, F, E, E, T, E, E, T, F, E, F], [T, T, F, F, E, E, T, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2846 (And.intro z_2848 trivial))

theorem z_2850 : le (tf [T, T, F, F, E, E, T, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, E, E, T, F] [([T, T, F, F, E, E, E, T, F, E, E, T, F], [T, T, F, F, E, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2844 trivial)

theorem z_2851 : le (tf [T, T, F, F, E, T, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, F, E, T, F] [([T, T, F, F, E, E, T, E, E, F, E, T, F], [T, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2850 trivial)

theorem z_2852 : le (tf [T, T, F, F, E, T, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, T, F, E, F] [([T, T, F, F, E, E, T, E, E, T, F, E, F], [T, T, F, F, E, E, T, E, F, T, E, E, F]), ([T, T, F, F, E, T, E, E, E, E, F, T, F], [T, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2848 (And.intro z_2851 trivial))

theorem z_2853 : le (tf [T, T, F, F, E, T, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, T, E, E, F, F] [([T, T, F, F, E, E, T, E, T, E, E, F, F], [T, T, F, F, E, E, T, E, T, E, F, E, F]), ([T, T, F, F, E, T, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 (And.intro z_2852 trivial))

theorem z_2854 : le (tf [T, T, F, T, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, F, E, T, F] [([T, T, F, E, F, T, E, E, E, F, E, T, F], [T, T, F, F, E, T, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2851 trivial)

theorem z_2855 : le (tf [T, T, F, T, F, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, T, F, E, F] [([T, T, F, E, F, T, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, E, T, F, E, F]), ([T, T, F, T, F, E, E, E, E, E, F, T, F], [T, T, F, T, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2852 (And.intro z_2854 trivial))

theorem z_2856 : le (tf [T, T, F, T, F, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, T, E, E, F, F] [([T, T, F, E, F, T, E, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, E, F, F]), ([T, T, F, T, F, E, E, E, E, T, E, F, F], [T, T, F, T, F, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2853 (And.intro z_2855 trivial))

theorem z_2857 : le (tf [T, T, F, T, E, F, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, T, E, E, E, F, F] [([T, T, F, E, T, F, E, T, E, E, E, F, F], [T, T, F, F, T, E, E, T, E, E, E, F, F]), ([T, T, F, T, E, F, E, E, T, E, E, F, F], [T, T, F, T, F, E, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2840 (And.intro z_2856 trivial))

theorem z_2858 : le (tf [T, T, F, F, E, T, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, E, T, F] [([T, T, F, F, E, E, T, E, F, E, E, T, F], [T, T, F, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2818 trivial)

theorem z_2859 : le (tf [T, T, F, F, T, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, F, E, T, F] [([T, T, F, F, E, T, E, E, E, F, E, T, F], [T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2858 trivial)

theorem z_2860 : le (tf [T, T, F, F, T, E, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, T, F, E, F] [([T, T, F, F, E, T, E, E, E, T, F, E, F], [T, T, F, F, E, T, E, E, F, T, E, E, F]), ([T, T, F, F, T, E, E, E, E, E, F, T, F], [T, T, F, F, T, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2822 (And.intro z_2859 trivial))

theorem z_2861 : le (tf [T, T, F, F, T, E, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, T, E, E, F, F] [([T, T, F, F, E, T, E, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, F, E, F]), ([T, T, F, F, T, E, E, E, E, T, E, F, F], [T, T, F, F, T, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2823 (And.intro z_2860 trivial))

theorem z_2862 : le (tf [T, T, F, F, E, E, E, T, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, T, E, E, F] [([T, T, F, F, E, E, E, T, F, E, T, E, F], [T, T, F, F, E, E, E, T, F, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2813 trivial)

theorem z_2863 : le (tf [T, T, F, F, E, E, F, E, E, E, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, E, T, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2864 : le (tf [T, T, F, F, E, E, E, F, E, T, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, E, T, E, T, F] [([T, T, F, F, E, E, E, F, E, E, T, T, F], [T, T, F, F, E, E, F, E, E, E, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2863 trivial)

theorem z_2865 : le (tf [T, T, F, F, E, E, E, T, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, F, E, E, T, F] [([T, T, F, F, E, E, E, E, F, T, E, T, F], [T, T, F, F, E, E, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2864 trivial)

theorem z_2866 : le (tf [T, T, F, F, E, E, T, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, F, E, T, F] [([T, T, F, F, E, E, E, T, E, F, E, T, F], [T, T, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2865 trivial)

theorem z_2867 : le (tf [T, T, F, F, E, E, T, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, T, F, E, F] [([T, T, F, F, E, E, E, T, E, T, F, E, F], [T, T, F, F, E, E, E, T, F, T, E, E, F]), ([T, T, F, F, E, E, T, E, E, E, F, T, F], [T, T, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2862 (And.intro z_2866 trivial))

theorem z_2868 : le (tf [T, T, F, F, E, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, F, T, E, F] [([T, T, F, F, E, E, T, E, E, F, T, E, F], [T, T, F, F, E, E, T, E, F, E, T, E, F]), ([T, T, F, F, E, T, E, E, E, F, E, T, F], [T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2819 (And.intro z_2858 trivial))

theorem z_2869 : le (tf [T, T, F, F, E, T, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, T, E, F, F] [([T, T, F, F, E, E, T, E, E, T, E, F, F], [T, T, F, F, E, E, T, E, E, T, F, E, F]), ([T, T, F, F, E, T, E, E, E, E, T, F, F], [T, T, F, F, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2867 (And.intro z_2868 trivial))

theorem z_2870 : le (tf [T, T, F, T, F, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, E, T, F] [([T, T, F, E, F, T, E, E, F, E, E, T, F], [T, T, F, F, E, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2858 trivial)

theorem z_2871 : le (tf [T, T, F, T, F, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, F, T, E, F] [([T, T, F, E, F, T, E, E, E, F, T, E, F], [T, T, F, F, E, T, E, E, E, F, T, E, F]), ([T, T, F, T, F, E, E, E, E, F, E, T, F], [T, T, F, T, F, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2868 (And.intro z_2870 trivial))

theorem z_2872 : le (tf [T, T, F, T, F, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, T, E, F, F] [([T, T, F, E, F, T, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, T, E, F, F]), ([T, T, F, T, F, E, E, E, E, E, T, F, F], [T, T, F, T, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2869 (And.intro z_2871 trivial))

theorem z_2873 : le (tf [T, T, F, T, E, F, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, T, E, E, F, F] [([T, T, F, E, T, F, E, E, T, E, E, F, F], [T, T, F, F, T, E, E, E, T, E, E, F, F]), ([T, T, F, T, E, F, E, E, E, T, E, F, F], [T, T, F, T, F, E, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2861 (And.intro z_2872 trivial))

theorem z_2874 : le (tf [T, T, E, T, F, F, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, T, E, E, E, F, F] [([T, E, T, T, F, F, E, T, E, E, E, F, F], [T, E, T, T, F, F, E, T, E, E, F, E, F]), ([T, T, E, T, F, F, E, E, T, E, E, F, F], [T, T, F, T, E, F, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1897 (And.intro z_2873 trivial))

theorem z_2875 : le (tf [T, E, T, F, E, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, T, E, E, F, F] [([E, T, T, F, E, T, F, E, T, E, E, F, F], [E, T, T, F, E, T, F, E, T, E, F, E, F]), ([T, E, E, F, T, T, F, E, T, E, E, F, F], [T, E, E, F, T, T, F, E, T, E, F, E, F]), ([T, E, T, F, E, E, F, T, T, E, E, F, F], [T, E, T, F, E, E, F, T, T, E, F, E, F]), ([T, E, T, F, E, T, F, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1683 (And.intro z_1695 (And.intro z_2331 (And.intro z_1711 trivial))))

theorem z_2876 : le (tf [T, T, E, F, E, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, T, E, E, F, F] [([T, E, T, F, E, E, F, T, T, E, E, F, F], [T, E, T, F, E, E, F, T, T, E, F, E, F]), ([T, T, E, F, E, E, F, T, E, T, E, F, F], [T, T, E, F, E, F, E, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2331 (And.intro z_2666 trivial))

theorem z_2877 : le (tf [T, T, E, E, F, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, E, T, E, E, F, F] [([T, E, T, E, F, T, F, E, T, E, E, F, F], [T, E, T, F, E, T, F, E, T, E, E, F, F]), ([T, T, E, E, F, E, F, T, T, E, E, F, F], [T, T, E, F, E, E, F, T, T, E, E, F, F]), ([T, T, E, E, F, T, F, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2875 (And.intro z_2876 (And.intro z_2667 trivial)))

theorem z_2878 : le (tf [T, T, E, E, F, T, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, T, F, E, E, E, F, F] [([T, E, T, E, F, T, T, F, E, E, E, F, F], [T, E, T, E, F, T, T, F, E, E, F, E, F]), ([T, T, E, E, F, T, E, F, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2002 (And.intro z_2877 trivial))

theorem z_2879 : le (tf [T, T, E, T, F, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, E, E, T, F, F] [([T, E, T, T, F, F, E, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2032 trivial)

theorem z_2880 : le (tf [T, T, E, T, F, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, F, E, E, T, E, F, F] [([T, E, T, T, F, E, F, E, E, T, E, F, F], [T, E, T, T, F, E, F, E, E, T, F, E, F]), ([T, T, E, E, F, T, F, E, E, T, E, F, F], [T, T, E, F, E, T, F, E, E, T, E, F, F]), ([T, T, E, T, F, E, F, E, E, E, T, F, F], [T, T, E, T, F, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2004 (And.intro z_2667 (And.intro z_2879 trivial)))

theorem z_2881 : le (tf [T, T, E, T, F, E, E, F, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, F, T, E, E, F, F] [([T, E, T, T, F, E, E, F, T, E, E, F, F], [T, E, T, T, F, E, E, F, T, E, F, E, F]), ([T, T, E, E, F, T, E, F, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, E, F, F]), ([T, T, E, T, F, E, E, F, E, T, E, F, F], [T, T, E, T, F, E, F, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2005 (And.intro z_2877 (And.intro z_2880 trivial)))

theorem z_2882 : le (tf [T, T, F, E, E, T, T, F, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, T, F, F, E, E, F, E] [([T, E, F, T, E, T, T, F, F, E, E, F, E], [T, F, E, T, E, T, T, F, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1448 trivial)

theorem z_2883 : le (tf [E, T, F, T, E, T, T, F, F, E, F, E, E]) zero :=
  le_zero_of_pairs [E, T, F, T, E, T, T, F, F, E, F, E, E] [([E, T, F, E, T, T, T, F, F, E, F, E, E], [E, T, F, E, T, T, T, F, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_953 trivial)

theorem z_2884 : le (tf [T, E, F, T, E, T, T, F, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, T, F, F, E, E, F, E] [([E, T, F, T, E, T, T, F, F, E, E, F, E], [E, T, F, T, E, T, T, F, F, E, F, E, E]), ([T, E, F, E, T, T, T, F, F, E, E, F, E], [T, F, E, E, T, T, T, F, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2883 (And.intro z_1453 trivial))

theorem z_2885 : le (tf [F, T, E, E, T, T, T, F, F, E, E, F, E]) zero :=
  le_zero_of_pairs [F, T, E, E, T, T, T, F, F, E, E, F, E] [([F, E, T, E, T, T, T, F, F, E, E, F, E], [F, E, T, E, T, T, T, F, F, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1445 trivial)

theorem z_2886 : le (tf [F, T, E, T, E, T, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [F, T, E, T, E, T, T, F, F, E, E, E, F] [([F, E, T, T, E, T, T, F, F, E, E, E, F], [F, E, T, T, E, T, T, F, F, E, E, F, E]), ([F, T, E, E, T, T, T, F, F, E, E, E, F], [F, T, E, E, T, T, T, F, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1446 (And.intro z_2885 trivial))

theorem z_2887 : le (tf [T, E, F, T, E, T, T, F, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, T, T, F, F, E, E, E, F] [([E, T, F, T, E, T, T, F, F, E, E, E, F], [F, T, E, T, E, T, T, F, F, E, E, E, F]), ([T, E, F, E, T, T, T, F, F, E, E, E, F], [T, E, F, E, T, T, T, F, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2886 (And.intro z_962 trivial))

theorem z_2888 : le (tf [T, T, E, F, E, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, T, F, E, E, F] [([T, E, T, F, E, E, F, T, T, F, E, E, F], [T, E, T, F, E, F, E, T, T, F, E, E, F]), ([T, T, E, F, E, E, F, T, E, F, T, E, F], [T, T, E, F, E, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1413 (And.intro z_2527 trivial))

theorem z_2889 : le (tf [T, T, E, E, F, T, F, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, E, T, F, E, E, F] [([T, E, T, E, F, T, F, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F]), ([T, T, E, E, F, E, F, T, T, F, E, E, F], [T, T, E, F, E, E, F, T, T, F, E, E, F]), ([T, T, E, E, F, T, F, E, E, F, T, E, F], [T, T, E, F, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1425 (And.intro z_2888 (And.intro z_2532 trivial)))

theorem z_2890 : le (tf [T, T, F, E, F, E, E, E, E, F, T, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, E, F, T, T, F] [([T, E, F, T, F, E, E, E, E, F, T, T, F], [T, F, E, T, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2335 trivial)

theorem z_2891 : le (tf [T, T, F, E, E, F, E, E, T, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, E, E, T, F, E, T, F] [([T, E, F, T, E, F, E, E, T, F, E, T, F], [T, F, E, T, E, F, E, E, T, F, E, T, F]), ([T, T, F, E, E, F, E, E, E, F, T, T, F], [T, T, F, E, F, E, E, E, E, F, T, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2336 (And.intro z_2890 trivial))

theorem z_2892 : le (tf [T, T, F, E, E, E, F, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, T, F, T, E, F] [([T, E, F, T, E, E, F, E, T, F, T, E, F], [T, F, E, T, E, E, F, E, T, F, T, E, F]), ([T, T, F, E, E, E, F, E, T, F, E, T, F], [T, T, F, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2337 (And.intro z_2891 trivial))

theorem z_2893 : le (tf [T, F, E, T, E, E, F, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, T, E, F, E, T, F] [([E, F, T, T, E, E, F, T, E, F, E, T, F], [E, F, T, T, E, F, E, T, E, F, E, T, F]), ([T, F, E, E, T, E, F, T, E, F, E, T, F], [T, F, E, E, T, F, E, T, E, F, E, T, F]), ([T, F, E, T, E, E, F, E, T, F, E, T, F], [T, F, E, T, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2545 (And.intro z_1527 (And.intro z_2336 trivial)))

theorem z_2894 : le (tf [T, T, F, E, E, E, F, T, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, T, E, F, E, T, F] [([T, E, F, T, E, E, F, T, E, F, E, T, F], [T, F, E, T, E, E, F, T, E, F, E, T, F]), ([T, T, F, E, E, E, F, E, T, F, E, T, F], [T, T, F, E, E, F, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2893 (And.intro z_2891 trivial))

theorem z_2895 : le (tf [T, T, E, F, E, E, F, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, F, T, E, F] [([T, E, T, F, E, E, F, T, E, F, T, E, F], [T, F, T, E, E, E, F, T, E, F, T, E, F]), ([T, T, E, F, E, E, F, E, T, F, T, E, F], [T, T, F, E, E, E, F, E, T, F, T, E, F]), ([T, T, E, F, E, E, F, T, E, F, E, T, F], [T, T, F, E, E, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1608 (And.intro z_2892 (And.intro z_2894 trivial)))

theorem z_2896 : le (tf [T, T, E, E, F, E, F, T, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, F, T, T, F, E, E, F] [([T, E, T, E, F, E, F, T, T, F, E, E, F], [T, E, T, F, E, E, F, T, T, F, E, E, F]), ([T, T, E, E, F, E, F, T, E, F, T, E, F], [T, T, E, F, E, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1609 (And.intro z_2895 trivial))

theorem z_2897 : le (tf [T, T, E, F, E, T, F, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, F, E, E, F, E, T, F] [([T, E, T, F, E, T, F, E, E, F, E, T, F], [T, F, T, E, E, T, F, E, E, F, E, T, F]), ([T, T, E, F, E, E, F, T, E, F, E, T, F], [T, T, F, E, E, E, F, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1634 (And.intro z_2894 trivial))

theorem z_2898 : le (tf [T, T, E, E, F, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, E, E, F, T, E, F] [([T, E, T, E, F, T, F, E, E, F, T, E, F], [T, E, T, F, E, T, F, E, E, F, T, E, F]), ([T, T, E, E, F, E, F, T, E, F, T, E, F], [T, T, E, F, E, E, F, T, E, F, T, E, F]), ([T, T, E, E, F, T, F, E, E, F, E, T, F], [T, T, E, F, E, T, F, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1635 (And.intro z_2895 (And.intro z_2897 trivial)))

theorem z_2899 : le (tf [T, T, E, E, F, T, F, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, E, E, T, F, E, F] [([T, E, T, E, F, T, F, E, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F]), ([T, T, E, E, F, E, F, T, E, T, F, E, F], [T, T, E, F, E, E, F, T, E, T, F, E, F]), ([T, T, E, E, F, T, F, E, E, E, F, T, F], [T, T, E, F, E, T, F, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1711 (And.intro z_2672 (And.intro z_2688 trivial)))

theorem z_2900 : le (tf [T, T, E, E, F, T, E, F, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, E, F, T, E, F, E, F] [([T, E, T, E, F, T, E, F, T, E, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F]), ([T, T, E, E, F, E, T, F, T, E, F, E, F], [T, T, E, E, F, E, T, F, T, F, E, E, F]), ([T, T, E, E, F, T, E, F, E, T, F, E, F], [T, T, E, E, F, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2001 (And.intro z_2525 (And.intro z_2899 trivial)))

theorem z_2901 : le (tf [E, F, E, T, T, T, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, T, F, E, E, E, F, F] [([E, F, E, T, T, T, E, F, T, E, E, F, F], [E, F, E, T, T, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_742 trivial)

theorem z_2902 : le (tf [E, T, F, E, T, T, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, T, F, E, E, E, F, F] [([E, E, F, T, T, T, T, F, E, E, E, F, F], [E, F, E, T, T, T, T, F, E, E, E, F, F]), ([E, T, F, E, T, T, E, F, T, E, E, F, F], [E, T, F, E, T, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2901 (And.intro z_750 trivial))

theorem z_2903 : le (tf [E, T, T, F, E, T, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, T, F, E, E, E, F, F] [([E, T, E, F, T, T, T, F, E, E, E, F, F], [E, T, F, E, T, T, T, F, E, E, E, F, F]), ([E, T, T, F, E, T, E, F, T, E, E, F, F], [E, T, T, F, E, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2902 (And.intro z_849 trivial))

theorem z_2904 : le (tf [T, E, E, F, T, T, T, F, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, T, F, E, E, E, F, F] [([E, T, E, F, T, T, T, F, E, E, E, F, F], [E, T, F, E, T, T, T, F, E, E, E, F, F]), ([T, E, E, F, T, T, E, F, T, E, E, F, F], [T, E, E, F, T, T, E, F, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2902 (And.intro z_2310 trivial))

theorem z_2905 : le (tf [T, T, E, E, F, E, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, F, T, T, E, F, E, F] [([T, E, T, E, F, E, F, T, T, E, F, E, F], [T, E, T, F, E, E, F, T, T, E, F, E, F]), ([T, T, E, E, F, E, F, T, E, T, F, E, F], [T, T, E, F, E, E, F, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2331 (And.intro z_2672 trivial))

theorem z_2906 : le (tf [F, E, E, E, F, T, T, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, T, E, E, F, F] [([F, E, E, E, F, T, T, T, E, T, E, F, F], [F, E, E, E, F, T, T, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_385 trivial)

theorem z_2907 : le (tf [E, F, E, T, F, E, T, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, T, E, E, F, F] [([E, F, E, E, F, T, T, T, T, E, E, F, F], [F, E, E, E, F, T, T, T, T, E, E, F, F]), ([E, F, E, T, F, E, T, T, E, T, E, F, F], [E, F, E, T, F, E, T, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2906 (And.intro z_386 trivial))

theorem z_2908 : le (tf [E, F, E, T, T, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, T, E, E, F, F] [([E, F, E, T, E, F, T, T, T, E, E, F, F], [E, F, E, T, F, E, T, T, T, E, E, F, F]), ([E, F, E, T, T, F, E, T, E, T, E, F, F], [E, F, E, T, T, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2907 (And.intro z_388 trivial))

theorem z_2909 : le (tf [E, F, E, T, T, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, T, E, E, F, F] [([E, F, E, T, T, E, F, T, T, E, E, F, F], [E, F, E, T, T, F, E, T, T, E, E, F, F]), ([E, F, E, T, T, T, F, E, E, T, E, F, F], [E, F, E, T, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2908 (And.intro z_746 trivial))

theorem z_2910 : le (tf [E, T, F, E, F, E, T, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, T, E, E, F, F] [([E, E, F, T, F, E, T, T, T, E, E, F, F], [E, F, E, T, F, E, T, T, T, E, E, F, F]), ([E, T, F, E, F, E, T, T, E, T, E, F, F], [E, T, F, E, F, E, T, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2907 (And.intro z_389 trivial))

theorem z_2911 : le (tf [E, T, F, E, T, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, T, E, E, F, F] [([E, E, F, T, T, F, E, T, T, E, E, F, F], [E, F, E, T, T, F, E, T, T, E, E, F, F]), ([E, T, F, E, E, F, T, T, T, E, E, F, F], [E, T, F, E, F, E, T, T, T, E, E, F, F]), ([E, T, F, E, T, F, E, T, E, T, E, F, F], [E, T, F, E, T, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2908 (And.intro z_2910 (And.intro z_391 trivial)))

theorem z_2912 : le (tf [E, T, F, E, T, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, T, E, E, F, F] [([E, E, F, T, T, T, F, E, T, E, E, F, F], [E, F, E, T, T, T, F, E, T, E, E, F, F]), ([E, T, F, E, T, E, F, T, T, E, E, F, F], [E, T, F, E, T, F, E, T, T, E, E, F, F]), ([E, T, F, E, T, T, F, E, E, T, E, F, F], [E, T, F, E, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2909 (And.intro z_2911 (And.intro z_749 trivial)))

theorem z_2913 : le (tf [E, T, T, F, E, F, E, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, T, E, E, F, F] [([E, T, E, F, T, F, E, T, T, E, E, F, F], [E, T, F, E, T, F, E, T, T, E, E, F, F]), ([E, T, T, F, E, F, E, T, E, T, E, F, F], [E, T, T, F, E, F, E, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2911 (And.intro z_846 trivial))

theorem z_2914 : le (tf [E, T, T, F, E, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, T, E, E, F, F] [([E, T, E, F, T, T, F, E, T, E, E, F, F], [E, T, F, E, T, T, F, E, T, E, E, F, F]), ([E, T, T, F, E, E, F, T, T, E, E, F, F], [E, T, T, F, E, F, E, T, T, E, E, F, F]), ([E, T, T, F, E, T, F, E, E, T, E, F, F], [E, T, T, F, E, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2912 (And.intro z_2913 (And.intro z_848 trivial)))

theorem z_2915 : le (tf [E, F, E, T, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, T, E, T, T, E, F, E, F] [([E, F, E, T, F, E, T, T, T, E, F, E, F], [F, E, E, T, F, E, T, T, T, E, F, E, F]), ([E, F, E, T, F, T, E, T, E, T, F, E, F], [E, F, E, T, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_733 (And.intro z_1716 trivial))

theorem z_2916 : le (tf [F, T, E, E, F, E, T, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [F, T, E, E, F, E, T, T, T, E, F, E, F] [([F, E, T, E, F, E, T, T, T, E, F, E, F], [F, E, T, E, F, E, T, T, T, F, E, E, F]), ([F, T, E, E, F, E, T, T, E, T, F, E, F], [F, T, E, E, F, E, T, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_820 (And.intro z_1731 trivial))

theorem z_2917 : le (tf [E, T, F, E, F, T, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, T, E, T, T, E, F, E, F] [([E, E, F, T, F, T, E, T, T, E, F, E, F], [E, F, E, T, F, T, E, T, T, E, F, E, F]), ([E, T, F, E, F, E, T, T, T, E, F, E, F], [F, T, E, E, F, E, T, T, T, E, F, E, F]), ([E, T, F, E, F, T, E, T, E, T, F, E, F], [E, T, F, E, F, T, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2915 (And.intro z_2916 (And.intro z_1803 trivial)))

theorem z_2918 : le (tf [T, E, F, E, E, T, F, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, T, F, T, T, E, F, E, F] [([E, T, F, E, E, T, F, T, T, E, F, E, F], [E, T, F, E, F, T, E, T, T, E, F, E, F]), ([T, E, F, E, E, T, F, T, E, T, F, E, F], [T, E, F, E, E, T, F, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2917 (And.intro z_1816 trivial))

theorem z_2919 : le (tf [T, E, F, E, T, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, E, F, T, T, E, E, F, F] [([E, T, F, E, T, E, F, T, T, E, E, F, F], [E, T, F, E, T, F, E, T, T, E, E, F, F]), ([T, E, F, E, E, T, F, T, T, E, E, F, F], [T, E, F, E, E, T, F, T, T, E, F, E, F]), ([T, E, F, E, T, E, F, T, E, T, E, F, F], [T, E, F, E, T, E, F, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2911 (And.intro z_2918 (And.intro z_1837 trivial)))

theorem z_2920 : le (tf [T, E, E, F, T, T, F, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, T, E, E, F, F] [([E, T, E, F, T, T, F, E, T, E, E, F, F], [E, T, F, E, T, T, F, E, T, E, E, F, F]), ([T, E, E, F, T, E, F, T, T, E, E, F, F], [T, E, F, E, T, E, F, T, T, E, E, F, F]), ([T, E, E, F, T, T, F, E, E, T, E, F, F], [T, E, E, F, T, T, F, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2912 (And.intro z_2919 (And.intro z_1839 trivial)))

theorem z_2921 : le (tf [T, E, T, F, E, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, E, F, T, T, E, E, F, F] [([E, T, T, F, E, E, F, T, T, E, E, F, F], [E, T, T, F, E, F, E, T, T, E, E, F, F]), ([T, E, E, F, T, E, F, T, T, E, E, F, F], [T, E, F, E, T, E, F, T, T, E, E, F, F]), ([T, E, T, F, E, E, F, T, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2913 (And.intro z_2919 (And.intro z_1851 trivial)))

theorem z_2922 : le (tf [E, F, T, E, T, F, E, E, T, T, F, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, F, E, E, T, T, F, E, F] [([E, F, E, T, T, F, E, E, T, T, F, E, F], [E, F, E, T, T, F, E, E, T, T, F, F, E]), ([E, F, T, E, E, F, T, E, T, T, F, E, F], [E, F, T, E, F, E, T, E, T, T, F, E, F]), ([E, F, T, E, T, F, E, E, T, E, F, T, F], [E, F, T, F, T, E, E, E, T, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_387 (And.intro z_1817 (And.intro z_1826 trivial)))

theorem z_2923 : le (tf [E, F, T, T, E, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, E, T, T, E, F, F] [([E, F, T, E, T, F, E, E, T, T, E, F, F], [E, F, T, E, T, F, E, E, T, T, F, E, F]), ([E, F, T, T, E, F, E, E, T, E, T, F, F], [E, F, T, T, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2922 (And.intro z_2334 trivial))

theorem z_2924 : le (tf [T, F, E, E, T, F, E, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, F, E, E, T, T, E, F, F] [([E, F, T, E, T, F, E, E, T, T, E, F, F], [E, F, T, E, T, F, E, E, T, T, F, E, F]), ([T, F, E, E, E, F, T, E, T, T, E, F, F], [T, F, E, E, E, F, T, E, T, T, F, E, F]), ([T, F, E, E, T, F, E, E, T, E, T, F, F], [T, F, E, E, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2922 (And.intro z_1823 (And.intro z_1525 trivial)))

theorem z_2925 : le (tf [T, F, E, T, E, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, E, T, T, E, F, F] [([E, F, T, T, E, E, F, E, T, T, E, F, F], [E, F, T, T, E, F, E, E, T, T, E, F, F]), ([T, F, E, E, T, E, F, E, T, T, E, F, F], [T, F, E, E, T, F, E, E, T, T, E, F, F]), ([T, F, E, T, E, E, F, E, T, E, T, F, F], [T, F, E, T, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2923 (And.intro z_2924 (And.intro z_2337 trivial)))

theorem z_2926 : le (tf [T, T, F, E, E, E, F, E, T, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, E, T, T, E, F, F] [([T, E, F, T, E, E, F, E, T, T, E, F, F], [T, F, E, T, E, E, F, E, T, T, E, F, F]), ([T, T, F, E, E, E, F, E, T, E, T, F, F], [T, T, F, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2925 (And.intro z_2892 trivial))

theorem z_2927 : le (tf [T, T, E, F, E, E, F, T, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, E, F, T, E, T, E, F, F] [([T, E, T, F, E, E, F, T, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, T, F, E, F]), ([T, T, E, F, E, E, F, E, T, T, E, F, F], [T, T, F, E, E, E, F, E, T, T, E, F, F]), ([T, T, E, F, E, E, F, T, E, E, T, F, F], [T, T, E, F, E, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1851 (And.intro z_2926 (And.intro z_2895 trivial)))

theorem z_2928 : le (tf [T, T, E, E, F, E, F, T, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, F, T, T, E, E, F, F] [([T, E, T, E, F, E, F, T, T, E, E, F, F], [T, E, T, F, E, E, F, T, T, E, E, F, F]), ([T, T, E, E, F, E, F, T, E, T, E, F, F], [T, T, E, F, E, E, F, T, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2921 (And.intro z_2927 trivial))

theorem z_2929 : le (tf [T, E, T, F, E, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, T, E, F, F] [([E, T, T, F, E, T, F, E, E, T, E, F, F], [E, T, T, F, E, T, F, E, E, T, F, E, F]), ([T, E, E, F, T, T, F, E, E, T, E, F, F], [T, E, E, F, T, T, F, E, E, T, F, E, F]), ([T, E, T, F, E, E, F, T, E, T, E, F, F], [T, E, T, F, E, E, F, T, E, T, F, E, F]), ([T, E, T, F, E, T, F, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_848 (And.intro z_1839 (And.intro z_1851 (And.intro z_1635 trivial))))

theorem z_2930 : le (tf [T, T, E, E, F, T, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, E, E, T, E, F, F] [([T, E, T, E, F, T, F, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, T, E, F, F]), ([T, T, E, E, F, E, F, T, E, T, E, F, F], [T, T, E, F, E, E, F, T, E, T, E, F, F]), ([T, T, E, E, F, T, F, E, E, E, T, F, F], [T, T, E, E, F, T, F, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2929 (And.intro z_2927 (And.intro z_2898 trivial)))

theorem z_2931 : le (tf [T, T, F, F, E, E, T, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, F, E, F, E, E] [([T, T, F, F, E, E, T, E, F, T, F, E, E], [T, T, F, F, E, E, T, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2783 trivial)

theorem z_2932 : le (tf [T, T, F, F, E, T, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, F, T, E] [([T, T, F, F, E, E, T, F, E, E, F, T, E], [T, T, F, F, E, E, T, F, E, F, E, T, E]), ([T, T, F, F, E, T, E, F, E, E, F, E, T], [T, T, F, F, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2782 (And.intro z_2430 trivial))

theorem z_2933 : le (tf [T, T, F, F, E, T, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, T, F, E, E] [([T, T, F, F, E, E, T, E, F, T, F, E, E], [T, T, F, F, E, E, T, F, E, T, F, E, E]), ([T, T, F, F, E, T, E, E, F, E, F, T, E], [T, T, F, F, E, T, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2783 (And.intro z_2932 trivial))

theorem z_2934 : le (tf [T, T, F, F, E, T, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, T, F, E, E, F, E] [([T, T, F, F, E, E, T, T, F, E, E, F, E], [T, T, F, F, E, E, T, T, F, E, F, E, E]), ([T, T, F, F, E, T, E, E, F, T, E, F, E], [T, T, F, F, E, T, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2931 (And.intro z_2933 trivial))

theorem z_2935 : le (tf [T, T, F, T, F, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, E, E, F, E, T] [([T, T, F, E, F, T, F, E, E, E, F, E, T], [T, T, F, F, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2430 trivial)

theorem z_2936 : le (tf [T, T, F, T, F, E, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, F, T, E] [([T, T, F, E, F, T, E, F, E, E, F, T, E], [T, T, F, F, E, T, E, F, E, E, F, T, E]), ([T, T, F, T, F, E, E, F, E, E, F, E, T], [T, T, F, T, F, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2932 (And.intro z_2935 trivial))

theorem z_2937 : le (tf [T, T, F, T, F, E, E, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, T, F, E, E] [([T, T, F, E, F, T, E, E, F, T, F, E, E], [T, T, F, F, E, T, E, E, F, T, F, E, E]), ([T, T, F, T, F, E, E, E, F, E, F, T, E], [T, T, F, T, F, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2933 (And.intro z_2936 trivial))

theorem z_2938 : le (tf [T, T, F, T, F, E, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, T, F, E, E, F, E] [([T, T, F, E, F, T, E, T, F, E, E, F, E], [T, T, F, F, E, T, E, T, F, E, E, F, E]), ([T, T, F, T, F, E, E, E, F, T, E, F, E], [T, T, F, T, F, E, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2934 (And.intro z_2937 trivial))

theorem z_2939 : le (tf [T, T, F, F, E, F, E, T, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, T, E, E, E, F, T] [([T, T, F, F, E, F, E, E, T, E, E, F, T], [T, T, F, F, F, E, E, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2744 trivial)

theorem z_2940 : le (tf [T, T, F, F, E, T, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, F, E, E, E, E, F, T] [([T, T, F, F, E, E, F, T, E, E, E, F, T], [T, T, F, F, E, F, E, T, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2939 trivial)

theorem z_2941 : le (tf [T, T, F, F, E, T, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, T, F, E] [([T, T, F, F, E, E, T, F, E, E, T, F, E], [T, T, F, F, E, E, T, F, E, F, T, E, E]), ([T, T, F, F, E, T, E, F, E, E, E, F, T], [T, T, F, F, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2752 (And.intro z_2940 trivial))

theorem z_2942 : le (tf [T, T, F, F, E, T, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, T, E, F, E] [([T, T, F, F, E, E, T, E, F, T, E, F, E], [T, T, F, F, E, E, T, F, E, T, E, F, E]), ([T, T, F, F, E, T, E, E, F, E, T, F, E], [T, T, F, F, E, T, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2753 (And.intro z_2941 trivial))

theorem z_2943 : le (tf [T, T, F, T, F, E, F, E, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, F, E, E, E, E, F, T] [([T, T, F, E, F, T, F, E, E, E, E, F, T], [T, T, F, F, E, T, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2940 trivial)

theorem z_2944 : le (tf [T, T, F, T, F, E, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, T, F, E] [([T, T, F, E, F, T, E, F, E, E, T, F, E], [T, T, F, F, E, T, E, F, E, E, T, F, E]), ([T, T, F, T, F, E, E, F, E, E, E, F, T], [T, T, F, T, F, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2941 (And.intro z_2943 trivial))

theorem z_2945 : le (tf [T, T, F, T, F, E, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, T, E, F, E] [([T, T, F, E, F, T, E, E, F, T, E, F, E], [T, T, F, F, E, T, E, E, F, T, E, F, E]), ([T, T, F, T, F, E, E, E, F, E, T, F, E], [T, T, F, T, F, E, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2942 (And.intro z_2944 trivial))

theorem z_2946 : le (tf [T, T, F, F, E, E, T, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, E, E, E, F, F] [([T, T, F, F, E, E, T, E, T, E, E, F, F], [T, T, F, F, E, E, T, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 trivial)

theorem z_2947 : le (tf [T, T, F, F, T, E, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, F, E, E, T, F] [([T, T, F, F, E, T, E, E, F, E, E, T, F], [T, T, F, F, E, T, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2801 trivial)

theorem z_2948 : le (tf [T, T, F, F, T, E, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, F, T, E, F] [([T, T, F, F, E, T, E, E, E, F, T, E, F], [T, T, F, F, E, T, E, E, F, E, T, E, F]), ([T, T, F, F, T, E, E, E, E, F, E, T, F], [T, T, F, F, T, E, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2802 (And.intro z_2947 trivial))

theorem z_2949 : le (tf [T, T, F, F, T, E, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, T, E, F, F] [([T, T, F, F, E, T, E, E, E, T, E, F, F], [T, T, F, F, E, T, E, E, E, T, F, E, F]), ([T, T, F, F, T, E, E, E, E, E, T, F, F], [T, T, F, F, T, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2852 (And.intro z_2948 trivial))

theorem z_2950 : le (tf [T, T, F, F, E, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, F, T, E, F] [([T, T, F, F, E, E, E, T, E, F, T, E, F], [T, T, F, F, E, E, E, T, F, E, T, E, F]), ([T, T, F, F, E, E, T, E, E, F, E, T, F], [T, T, F, F, E, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2845 (And.intro z_2850 trivial))

theorem z_2951 : le (tf [T, T, F, F, E, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, T, F, F] [([T, T, F, F, E, E, T, E, E, E, T, F, F], [T, T, F, F, E, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2950 trivial)

theorem z_2952 : le (tf [T, T, F, T, F, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, E, T, F, F] [([T, T, F, E, F, T, E, E, E, E, T, F, F], [T, T, F, F, E, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2951 trivial)

theorem z_2953 : le (tf [T, T, F, T, E, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, E, T, E, F, F] [([T, T, F, E, T, F, E, E, E, T, E, F, F], [T, T, F, F, T, E, E, E, E, T, E, F, F]), ([T, T, F, T, E, F, E, E, E, E, T, F, F], [T, T, F, T, F, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2949 (And.intro z_2952 trivial))

theorem z_2954 : le (tf [T, T, E, T, F, F, E, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, T, E, E, F, F] [([T, E, T, T, F, F, E, E, T, E, E, F, F], [T, E, T, T, F, F, E, E, T, E, F, E, F]), ([T, T, E, T, F, F, E, E, E, T, E, F, F], [T, T, F, T, E, F, E, E, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2028 (And.intro z_2953 trivial))

theorem z_2955 : le (tf [T, T, E, E, F, T, F, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, F, T, E, E, F, E, F] [([T, E, T, E, F, T, F, T, E, E, F, E, F], [T, E, T, F, E, T, F, T, E, E, F, E, F]), ([T, T, E, E, F, T, F, E, T, E, F, E, F], [T, T, E, E, F, T, F, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1698 (And.intro z_2889 trivial))

theorem z_2956 : le (tf [T, T, F, F, E, E, E, T, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, T, E, F, E, F] [([T, T, F, F, E, E, E, T, E, T, F, E, F], [T, T, F, F, E, E, E, T, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2862 trivial)

theorem z_2957 : le (tf [T, T, F, F, E, E, T, E, T, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, T, E, E, F, F] [([T, T, F, F, E, E, E, T, T, E, E, F, F], [T, T, F, F, E, E, E, T, T, E, F, E, F]), ([T, T, F, F, E, E, T, E, E, T, E, F, F], [T, T, F, F, E, E, T, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2956 (And.intro z_2867 trivial))

theorem z_2958 : le (tf [T, T, F, F, T, E, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, E, E, E, T, F, F] [([T, T, F, F, E, T, E, E, E, E, T, F, F], [T, T, F, F, E, T, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2868 trivial)

theorem z_2959 : le (tf [T, T, F, T, E, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, E, E, T, F, F] [([T, T, F, E, T, F, E, E, E, E, T, F, F], [T, T, F, F, T, E, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2958 trivial)

theorem z_2960 : le (tf [T, T, E, T, F, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, E, T, E, F, F] [([T, E, T, T, F, F, E, E, E, T, E, F, F], [T, E, T, T, F, F, E, E, E, T, F, E, F]), ([T, T, E, T, F, F, E, E, E, E, T, F, F], [T, T, F, T, E, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2035 (And.intro z_2959 trivial))

theorem z_2961 : le (tf [E, T, T, F, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, T, E, E, E, E, T, F, F] [([E, T, T, F, F, E, T, E, E, E, T, F, F], [E, T, T, F, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1344 trivial)

theorem z_2962 : le (tf [F, E, E, F, T, E, T, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, E, F, T, T, E, F] [([F, E, E, F, E, T, T, E, F, T, T, E, F], [F, E, E, F, E, T, T, E, F, T, T, F, E]), ([F, E, E, F, T, E, E, T, F, T, T, E, F], [F, E, E, F, T, E, E, T, F, T, T, F, E]), ([F, E, E, F, T, E, T, E, F, T, E, T, F], [F, E, E, F, T, E, T, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1054 (And.intro z_1928 (And.intro z_2045 trivial)))

theorem z_2963 : le (tf [F, E, E, E, T, F, T, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, T, F, T, T, F, E, T, E, F] [([F, E, E, E, T, F, T, E, F, T, T, E, F], [F, E, E, F, T, E, T, E, F, T, T, E, F]), ([F, E, E, E, T, F, T, T, F, E, E, T, F], [F, E, E, F, T, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2962 (And.intro z_2046 trivial))

theorem z_2964 : le (tf [F, E, E, T, E, F, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, F, T, E, F] [([F, E, E, E, T, F, T, T, E, F, T, E, F], [F, E, E, E, T, F, T, T, F, E, T, E, F]), ([F, E, E, T, E, F, T, E, T, F, T, E, F], [F, E, E, T, E, F, T, E, T, F, T, F, E]), ([F, E, E, T, E, F, T, T, E, F, E, T, F], [F, E, E, T, E, F, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2963 (And.intro z_2459 (And.intro z_2068 trivial)))

theorem z_2965 : le (tf [E, F, E, T, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, F, T, E, F] [([E, F, E, T, E, F, T, T, E, F, T, E, F], [F, E, E, T, E, F, T, T, E, F, T, E, F]), ([E, F, E, T, T, F, E, E, T, F, T, E, F], [E, F, E, T, T, F, E, E, T, F, T, F, E]), ([E, F, E, T, T, F, E, T, E, F, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2964 (And.intro z_2464 (And.intro z_2071 trivial)))

theorem z_2966 : le (tf [E, F, E, T, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, F, E, E, T, F] [([E, F, E, T, T, E, F, T, F, E, E, T, F], [E, F, E, T, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2071 trivial)

theorem z_2967 : le (tf [E, F, E, T, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, F, T, E, F] [([E, F, E, T, T, E, F, T, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, F, T, E, F]), ([E, F, E, T, T, T, F, E, E, F, E, T, F], [E, F, E, T, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2965 (And.intro z_2966 trivial))

theorem z_2968 : le (tf [F, E, E, E, F, T, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, F, T, E, F] [([F, E, E, E, F, T, T, E, T, F, T, E, F], [F, E, E, E, F, T, T, E, T, F, T, F, E]), ([F, E, E, E, F, T, T, T, E, F, E, T, F], [F, E, E, F, E, T, T, T, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2465 (And.intro z_1663 trivial))

theorem z_2969 : le (tf [E, F, E, T, F, E, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, F, T, E, F] [([E, F, E, E, F, T, T, T, E, F, T, E, F], [F, E, E, E, F, T, T, T, E, F, T, E, F]), ([E, F, E, T, F, E, T, E, T, F, T, E, F], [E, F, E, T, F, E, T, E, T, F, T, F, E]), ([E, F, E, T, F, E, T, T, E, F, E, T, F], [E, F, E, T, F, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2968 (And.intro z_2466 (And.intro z_2103 trivial)))

theorem z_2970 : le (tf [E, T, F, E, F, E, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, F, T, E, F] [([E, E, F, T, F, E, T, T, E, F, T, E, F], [E, F, E, T, F, E, T, T, E, F, T, E, F]), ([E, T, F, E, F, E, T, E, T, F, T, E, F], [E, T, F, E, F, E, T, E, T, F, T, F, E]), ([E, T, F, E, F, E, T, T, E, F, E, T, F], [E, T, F, E, F, E, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2969 (And.intro z_2472 (And.intro z_2114 trivial)))

theorem z_2971 : le (tf [E, T, F, E, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, F, T, E, F] [([E, E, F, T, T, F, E, T, E, F, T, E, F], [E, F, E, T, T, F, E, T, E, F, T, E, F]), ([E, T, F, E, E, F, T, T, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, F, T, E, F]), ([E, T, F, E, T, F, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, T, F, T, F, E]), ([E, T, F, E, T, F, E, T, E, F, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2965 (And.intro z_2970 (And.intro z_2479 (And.intro z_2128 trivial))))

theorem z_2972 : le (tf [E, T, F, E, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, F, E, E, T, F] [([E, E, F, T, T, T, F, E, F, E, E, T, F], [E, F, E, T, T, T, F, E, F, E, E, T, F]), ([E, T, F, E, T, E, F, T, F, E, E, T, F], [E, T, F, E, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2966 (And.intro z_2128 trivial))

theorem z_2973 : le (tf [E, T, F, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, F, T, E, F] [([E, E, F, T, T, T, F, E, E, F, T, E, F], [E, F, E, T, T, T, F, E, E, F, T, E, F]), ([E, T, F, E, T, E, F, T, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, F, T, E, F]), ([E, T, F, E, T, T, F, E, E, F, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2967 (And.intro z_2971 (And.intro z_2972 trivial)))

theorem z_2974 : le (tf [T, E, F, E, E, F, T, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, E, E, F, T, T, E, F, T, E, F] [([E, T, F, E, E, F, T, T, E, F, T, E, F], [E, T, F, E, F, E, T, T, E, F, T, E, F]), ([T, E, F, E, E, F, T, E, T, F, T, E, F], [T, E, F, E, E, F, T, E, T, F, T, F, E]), ([T, E, F, E, E, F, T, T, E, F, E, T, F], [T, E, F, E, E, F, T, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2970 (And.intro z_2488 (And.intro z_2206 trivial)))

theorem z_2975 : le (tf [T, E, E, F, T, F, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, F, E, T, E, F, T, E, F] [([E, T, E, F, T, F, E, T, E, F, T, E, F], [E, T, F, E, T, F, E, T, E, F, T, E, F]), ([T, E, E, F, E, F, T, T, E, F, T, E, F], [T, E, F, E, E, F, T, T, E, F, T, E, F]), ([T, E, E, F, T, F, E, E, T, F, T, E, F], [T, E, E, F, T, F, E, E, T, F, T, F, E]), ([T, E, E, F, T, F, E, T, E, F, E, T, F], [T, E, E, F, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2971 (And.intro z_2974 (And.intro z_2492 (And.intro z_2210 trivial))))

theorem z_2976 : le (tf [T, E, E, F, T, T, F, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, F, E, E, T, F] [([E, T, E, F, T, T, F, E, F, E, E, T, F], [E, T, F, E, T, T, F, E, F, E, E, T, F]), ([T, E, E, F, T, E, F, T, F, E, E, T, F], [T, E, E, F, T, F, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2972 (And.intro z_2210 trivial))

theorem z_2977 : le (tf [T, E, E, F, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, F, E, E, F, T, E, F] [([E, T, E, F, T, T, F, E, E, F, T, E, F], [E, T, F, E, T, T, F, E, E, F, T, E, F]), ([T, E, E, F, T, E, F, T, E, F, T, E, F], [T, E, E, F, T, F, E, T, E, F, T, E, F]), ([T, E, E, F, T, T, F, E, E, F, E, T, F], [T, E, E, F, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2973 (And.intro z_2975 (And.intro z_2976 trivial)))

theorem z_2978 : le (tf [E, T, T, F, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, F, E, E, T, E, E, T, F, F] [([E, T, T, F, F, E, E, E, T, E, T, F, F], [E, T, T, F, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2444 trivial)

theorem z_2979 : le (tf [T, E, T, F, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, F, E, T, E, E, T, F, F] [([E, T, T, F, E, F, E, T, E, E, T, F, F], [E, T, T, F, F, E, E, T, E, E, T, F, F]), ([T, E, E, F, T, F, E, T, E, E, T, F, F], [T, E, E, F, T, F, E, T, E, F, T, E, F]), ([T, E, T, F, E, F, E, E, T, E, T, F, F], [T, E, T, F, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2978 (And.intro z_2975 (And.intro z_2493 trivial)))

theorem z_2980 : le (tf [T, E, T, F, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, F, E, E, E, T, F, F] [([E, T, T, F, E, T, F, E, E, E, T, F, F], [E, T, T, F, F, T, E, E, E, E, T, F, F]), ([T, E, E, F, T, T, F, E, E, E, T, F, F], [T, E, E, F, T, T, F, E, E, F, T, E, F]), ([T, E, T, F, E, E, F, T, E, E, T, F, F], [T, E, T, F, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2961 (And.intro z_2977 (And.intro z_2979 trivial)))

theorem z_2981 : le (tf [T, T, E, F, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, F, E, E, T, F, F] [([T, E, T, F, E, T, E, F, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, T, F, F]), ([T, T, E, F, E, E, T, F, E, E, T, F, F], [T, T, E, F, E, E, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2980 (And.intro z_2524 trivial))

theorem z_2982 : le (tf [T, T, E, F, E, T, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, F, T, E, F, F] [([T, E, T, F, E, T, E, E, F, T, E, F, F], [T, E, T, F, E, T, E, E, F, T, F, E, F]), ([T, T, E, F, E, E, T, E, F, T, E, F, F], [T, T, E, F, E, E, T, F, E, T, E, F, F]), ([T, T, E, F, E, T, E, E, F, E, T, F, F], [T, T, E, F, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2254 (And.intro z_2663 (And.intro z_2981 trivial)))

theorem z_2983 : le (tf [T, T, E, E, F, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, E, T, F, E, E, F, F] [([T, E, T, E, F, T, E, T, F, E, E, F, F], [T, E, T, E, F, T, E, T, F, E, F, E, F]), ([T, T, E, E, F, E, T, T, F, E, E, F, F], [T, T, E, E, F, E, T, T, F, E, F, E, F]), ([T, T, E, E, F, T, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2255 (And.intro z_2685 (And.intro z_2982 trivial)))

theorem z_2984 : le (tf [T, T, E, E, F, T, T, E, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, T, E, E, F, E, F, F] [([T, E, T, E, F, T, T, E, E, F, E, F, F], [T, E, T, E, F, T, T, E, E, F, F, E, F]), ([T, T, E, E, F, T, E, T, E, F, E, F, F], [T, T, E, E, F, T, E, T, F, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2251 (And.intro z_2983 trivial))

theorem z_2985 : le (tf [T, T, E, T, F, E, E, T, E, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, T, E, F, E, F, F] [([T, E, T, T, F, E, E, T, E, F, E, F, F], [T, E, T, T, F, E, E, T, E, F, F, E, F]), ([T, T, E, E, F, T, E, T, E, F, E, F, F], [T, T, E, E, F, T, E, T, F, E, E, F, F]), ([T, T, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, T, F, E, E, F, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2252 (And.intro z_2983 (And.intro z_2881 trivial)))

theorem z_2986 : le (tf [E, T, T, T, F, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, E, T, F, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_2987 : le (tf [T, E, T, T, F, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, E, T, F, F] [([E, T, T, T, F, E, F, E, E, E, T, F, F], [E, T, T, T, F, F, E, E, E, E, T, F, F]), ([T, E, T, E, F, T, F, E, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2986 (And.intro z_2980 trivial))

theorem z_2988 : le (tf [T, T, E, T, F, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, F, E, E, T, F, F] [([T, E, T, T, F, E, E, F, E, E, T, F, F], [T, E, T, T, F, E, F, E, E, E, T, F, F]), ([T, T, E, E, F, T, E, F, E, E, T, F, F], [T, T, E, F, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2987 (And.intro z_2981 trivial))

theorem z_2989 : le (tf [T, T, E, T, F, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, E, F, T, E, F, F] [([T, E, T, T, F, E, E, E, F, T, E, F, F], [T, E, T, T, F, E, E, E, F, T, F, E, F]), ([T, T, E, E, F, T, E, E, F, T, E, F, F], [T, T, E, F, E, T, E, E, F, T, E, F, F]), ([T, T, E, T, F, E, E, E, F, E, T, F, F], [T, T, E, T, F, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2257 (And.intro z_2982 (And.intro z_2988 trivial)))

theorem z_2990 : le (tf [E, F, E, T, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, T, E, E, E, F, F] [([E, F, E, T, T, T, F, E, T, E, E, F, F], [E, F, E, T, T, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1654 trivial)

theorem z_2991 : le (tf [E, T, F, E, T, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, T, E, E, E, F, F] [([E, E, F, T, T, T, F, T, E, E, E, F, F], [E, F, E, T, T, T, F, T, E, E, E, F, F]), ([E, T, F, E, T, T, F, E, T, E, E, F, F], [E, T, F, E, T, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2990 (And.intro z_1674 trivial))

theorem z_2992 : le (tf [E, T, T, F, E, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, T, E, E, E, F, F] [([E, T, E, F, T, T, F, T, E, E, E, F, F], [E, T, F, E, T, T, F, T, E, E, E, F, F]), ([E, T, T, F, E, T, F, E, T, E, E, F, F], [E, T, T, F, E, T, F, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2991 (And.intro z_1683 trivial))

theorem z_2993 : le (tf [T, E, T, E, F, T, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, E, F, T, F, T, E, E, E, F, F] [([E, T, T, E, F, T, F, T, E, E, E, F, F], [E, T, T, F, E, T, F, T, E, E, E, F, F]), ([T, E, E, T, F, T, F, T, E, E, E, F, F], [T, E, E, T, F, T, F, T, E, E, F, E, F]), ([T, E, T, E, F, T, F, E, T, E, E, F, F], [T, E, T, F, E, T, F, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2992 (And.intro z_2172 (And.intro z_2875 trivial)))

theorem z_2994 : le (tf [F, E, E, T, T, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, F, T, E, E, E, T, F, F] [([F, E, E, T, T, F, E, T, E, E, T, F, F], [F, E, E, T, T, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_596 trivial)

theorem z_2995 : le (tf [F, E, E, T, T, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, T, T, E, F, E, E, T, F, F] [([F, E, E, T, T, E, T, F, E, E, T, F, F], [F, E, E, T, T, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2994 trivial)

theorem z_2996 : le (tf [E, F, E, T, T, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, F, E, T, E, F, F] [([E, F, E, T, T, E, T, F, E, T, E, F, F], [E, F, E, T, T, E, T, F, E, T, F, E, F]), ([E, F, E, T, T, T, E, F, E, E, T, F, F], [F, E, E, T, T, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_289 (And.intro z_2995 trivial))

theorem z_2997 : le (tf [E, F, E, T, T, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, E, T, F, E, E, F, F] [([E, F, E, T, T, E, T, T, F, E, E, F, F], [E, F, E, T, T, E, T, T, F, E, F, E, F]), ([E, F, E, T, T, T, E, E, F, T, E, F, F], [E, F, E, T, T, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_901 (And.intro z_2996 trivial))

theorem z_2998 : le (tf [F, E, F, E, E, T, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, F, E, E, T, T, T, E, E, T, F, F] [([F, E, F, E, E, T, T, E, T, E, T, F, F], [F, E, F, E, E, T, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1505 trivial)

theorem z_2999 : le (tf [F, E, E, F, T, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, E, T, T, E, E, T, F, F] [([F, E, E, F, E, T, T, T, E, E, T, F, F], [F, E, F, E, E, T, T, T, E, E, T, F, F]), ([F, E, E, F, T, E, T, E, T, E, T, F, F], [F, E, E, F, T, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2998 (And.intro z_1506 trivial))

theorem z_3000 : le (tf [F, E, E, T, E, F, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, T, E, F, T, T, E, E, T, F, F] [([F, E, E, E, T, F, T, T, E, E, T, F, F], [F, E, E, F, T, E, T, T, E, E, T, F, F]), ([F, E, E, T, E, F, T, E, T, E, T, F, F], [F, E, E, T, E, F, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2999 (And.intro z_678 trivial))

theorem z_3001 : le (tf [E, F, E, T, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, F, E, T, E, E, T, F, F] [([E, F, E, T, E, F, T, T, E, E, T, F, F], [F, E, E, T, E, F, T, T, E, E, T, F, F]), ([E, F, E, T, T, F, E, E, T, E, T, F, F], [E, F, E, T, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3000 (And.intro z_679 trivial))

theorem z_3002 : le (tf [E, F, E, T, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, T, T, F, E, E, E, T, F, F] [([E, F, E, T, T, E, F, T, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3001 trivial)

theorem z_3003 : le (tf [F, E, E, E, F, T, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, E, F, T, T, T, E, E, T, F, F] [([F, E, E, E, F, T, T, E, T, E, T, F, F], [F, E, E, E, F, T, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_680 trivial)

theorem z_3004 : le (tf [E, F, E, T, F, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, E, T, F, E, T, T, E, E, T, F, F] [([E, F, E, E, F, T, T, T, E, E, T, F, F], [F, E, E, E, F, T, T, T, E, E, T, F, F]), ([E, F, E, T, F, E, T, E, T, E, T, F, F], [E, F, E, T, F, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3003 (And.intro z_682 trivial))

theorem z_3005 : le (tf [E, T, F, E, F, E, T, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, F, E, T, T, E, E, T, F, F] [([E, E, F, T, F, E, T, T, E, E, T, F, F], [E, F, E, T, F, E, T, T, E, E, T, F, F]), ([E, T, F, E, F, E, T, E, T, E, T, F, F], [E, T, F, E, F, E, T, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3004 (And.intro z_688 trivial))

theorem z_3006 : le (tf [E, T, F, E, T, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, F, E, T, E, E, T, F, F] [([E, E, F, T, T, F, E, T, E, E, T, F, F], [E, F, E, T, T, F, E, T, E, E, T, F, F]), ([E, T, F, E, E, F, T, T, E, E, T, F, F], [E, T, F, E, F, E, T, T, E, E, T, F, F]), ([E, T, F, E, T, F, E, E, T, E, T, F, F], [E, T, F, E, T, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3001 (And.intro z_3005 (And.intro z_689 trivial)))

theorem z_3007 : le (tf [E, T, F, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, F, E, E, E, T, F, F] [([E, E, F, T, T, T, F, E, E, E, T, F, F], [E, F, E, T, T, T, F, E, E, E, T, F, F]), ([E, T, F, E, T, E, F, T, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3002 (And.intro z_3006 trivial))

theorem z_3008 : le (tf [E, T, F, E, T, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, F, E, T, E, F, F] [([E, E, F, T, T, T, E, F, E, T, E, F, F], [E, F, E, T, T, T, E, F, E, T, E, F, F]), ([E, T, F, E, T, E, T, F, E, T, E, F, F], [E, T, F, E, T, E, T, F, E, T, F, E, F]), ([E, T, F, E, T, T, E, F, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2996 (And.intro z_384 (And.intro z_3007 trivial)))

theorem z_3009 : le (tf [E, T, F, E, T, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, F, E, T, T, E, T, F, E, E, F, F] [([E, E, F, T, T, T, E, T, F, E, E, F, F], [E, F, E, T, T, T, E, T, F, E, E, F, F]), ([E, T, F, E, T, E, T, T, F, E, E, F, F], [E, T, F, E, T, E, T, T, F, E, F, E, F]), ([E, T, F, E, T, T, E, E, F, T, E, F, F], [E, T, F, E, T, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2997 (And.intro z_904 (And.intro z_3008 trivial)))

theorem z_3010 : le (tf [E, T, T, F, E, F, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, E, T, F, T, E, F] [([E, T, E, F, T, F, E, E, T, F, T, E, F], [E, T, F, E, T, F, E, E, T, F, T, E, F]), ([E, T, T, F, E, F, E, E, T, F, E, T, F], [E, T, T, F, F, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_689 (And.intro z_724 trivial))

theorem z_3011 : le (tf [E, T, T, F, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, F, E, T, E, E, T, F, F] [([E, T, E, F, T, F, E, T, E, E, T, F, F], [E, T, F, E, T, F, E, T, E, E, T, F, F]), ([E, T, T, F, E, F, E, E, T, E, T, F, F], [E, T, T, F, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3006 (And.intro z_3010 trivial))

theorem z_3012 : le (tf [E, T, T, F, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, F, E, E, E, T, F, F] [([E, T, E, F, T, T, F, E, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, T, F, F]), ([E, T, T, F, E, E, F, T, E, E, T, F, F], [E, T, T, F, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3007 (And.intro z_3011 trivial))

theorem z_3013 : le (tf [E, T, T, F, E, T, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, F, E, T, E, F, F] [([E, T, E, F, T, T, E, F, E, T, E, F, F], [E, T, F, E, T, T, E, F, E, T, E, F, F]), ([E, T, T, F, E, E, T, F, E, T, E, F, F], [E, T, T, F, E, E, T, F, E, T, F, E, F]), ([E, T, T, F, E, T, E, F, E, E, T, F, F], [E, T, T, F, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3008 (And.intro z_727 (And.intro z_3012 trivial)))

theorem z_3014 : le (tf [E, T, T, F, E, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, E, T, E, T, F, E, E, F, F] [([E, T, E, F, T, T, E, T, F, E, E, F, F], [E, T, F, E, T, T, E, T, F, E, E, F, F]), ([E, T, T, F, E, E, T, T, F, E, E, F, F], [E, T, T, F, E, E, T, T, F, E, F, E, F]), ([E, T, T, F, E, T, E, E, F, T, E, F, F], [E, T, T, F, E, T, E, F, E, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3009 (And.intro z_906 (And.intro z_3013 trivial)))

theorem z_3015 : le (tf [T, E, F, E, T, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, F, E, E, T, F, F] [([E, T, F, E, T, T, E, F, E, E, T, F, F], [E, T, F, E, T, T, F, E, E, E, T, F, F]), ([T, E, F, E, T, E, T, F, E, E, T, F, F], [T, E, F, E, T, E, T, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3007 (And.intro z_2308 trivial))

theorem z_3016 : le (tf [T, E, F, E, T, T, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, F, E, T, T, E, E, F, T, E, F, F] [([E, T, F, E, T, T, E, E, F, T, E, F, F], [E, T, F, E, T, T, E, F, E, T, E, F, F]), ([T, E, F, E, T, E, T, E, F, T, E, F, F], [T, E, F, E, T, E, T, E, F, T, F, E, F]), ([T, E, F, E, T, T, E, E, F, E, T, F, F], [T, E, F, E, T, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3008 (And.intro z_2273 (And.intro z_3015 trivial)))

theorem z_3017 : le (tf [T, E, E, F, T, T, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, E, F, T, T, E, T, F, E, E, F, F] [([E, T, E, F, T, T, E, T, F, E, E, F, F], [E, T, F, E, T, T, E, T, F, E, E, F, F]), ([T, E, E, F, T, E, T, T, F, E, E, F, F], [T, E, E, F, T, E, T, T, F, E, F, E, F]), ([T, E, E, F, T, T, E, E, F, T, E, F, F], [T, E, F, E, T, T, E, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3009 (And.intro z_2274 (And.intro z_3016 trivial)))

theorem z_3018 : le (tf [E, F, T, E, T, T, F, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, E, T, T, F, E, E, F, T, E, F] [([E, F, E, T, T, T, F, E, E, F, T, E, F], [F, E, E, T, T, T, F, E, E, F, T, E, F]), ([E, F, T, E, T, E, F, T, E, F, T, E, F], [E, F, T, E, T, F, E, T, E, F, T, E, F]), ([E, F, T, E, T, T, F, E, E, F, E, T, F], [E, F, T, E, T, T, F, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_865 (And.intro z_1515 (And.intro z_1534 trivial)))

theorem z_3019 : le (tf [E, F, T, T, E, F, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, F, E, T, E, E, T, F, F] [([E, F, T, E, T, F, E, T, E, E, T, F, F], [E, F, T, E, T, F, E, T, E, F, T, E, F]), ([E, F, T, T, E, F, E, E, T, E, T, F, F], [E, F, T, T, E, F, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1515 (And.intro z_2334 trivial))

theorem z_3020 : le (tf [E, F, T, T, E, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, E, T, F, E, E, E, T, F, F] [([E, F, T, E, T, T, F, E, E, E, T, F, F], [E, F, T, E, T, T, F, E, E, F, T, E, F]), ([E, F, T, T, E, E, F, T, E, E, T, F, F], [E, F, T, T, E, F, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3018 (And.intro z_3019 trivial))

theorem z_3021 : le (tf [T, F, E, E, T, T, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, E, T, T, F, E, E, E, T, F, F] [([E, F, T, E, T, T, F, E, E, E, T, F, F], [E, F, T, E, T, T, F, E, E, F, T, E, F]), ([T, F, E, E, T, E, F, T, E, E, T, F, F], [T, F, E, E, T, E, F, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3018 (And.intro z_1528 trivial))

theorem z_3022 : le (tf [F, E, E, F, T, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, E, E, E, T, F, F] [([F, E, E, F, T, T, E, T, E, E, T, F, F], [F, E, E, F, T, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1465 trivial)

theorem z_3023 : le (tf [E, F, T, F, E, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, E, E, E, T, F, F] [([E, F, E, F, T, T, T, E, E, E, T, F, F], [F, E, E, F, T, T, T, E, E, E, T, F, F]), ([E, F, T, F, E, T, E, T, E, E, T, F, F], [E, F, T, F, E, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3022 (And.intro z_1474 trivial))

theorem z_3024 : le (tf [E, F, T, T, F, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, E, E, E, T, F, F] [([E, F, T, E, F, T, T, E, E, E, T, F, F], [E, F, T, F, E, T, T, E, E, E, T, F, F]), ([E, F, T, T, F, E, E, T, E, E, T, F, F], [E, F, T, T, F, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3023 (And.intro z_1547 trivial))

theorem z_3025 : le (tf [T, F, F, E, E, T, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, T, E, E, E, T, F, F] [([T, F, F, E, E, T, E, T, E, E, T, F, F], [T, F, F, E, E, T, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1590 trivial)

theorem z_3026 : le (tf [T, F, E, F, T, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, F, T, E, T, E, E, E, T, F, F] [([E, F, T, F, T, E, T, E, E, E, T, F, F], [E, F, T, F, T, E, T, E, E, F, T, E, F]), ([T, F, E, F, E, T, T, E, E, E, T, F, F], [T, F, F, E, E, T, T, E, E, E, T, F, F]), ([T, F, E, F, T, E, E, T, E, E, T, F, F], [T, F, E, F, T, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_815 (And.intro z_3025 (And.intro z_1597 trivial)))

theorem z_3027 : le (tf [T, F, E, T, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, F, T, E, E, E, T, F, F] [([E, F, T, T, E, F, T, E, E, E, T, F, F], [E, F, T, T, F, E, T, E, E, E, T, F, F]), ([T, F, E, E, T, F, T, E, E, E, T, F, F], [T, F, E, F, T, E, T, E, E, E, T, F, F]), ([T, F, E, T, E, F, E, T, E, E, T, F, F], [T, F, E, T, E, F, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 (And.intro z_3026 (And.intro z_1603 trivial)))

theorem z_3028 : le (tf [T, F, E, T, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, T, E, F, E, E, T, F, F] [([E, F, T, T, E, T, E, F, E, E, T, F, F], [E, F, T, T, E, T, F, E, E, E, T, F, F]), ([T, F, E, E, T, T, E, F, E, E, T, F, F], [T, F, E, E, T, T, F, E, E, E, T, F, F]), ([T, F, E, T, E, E, T, F, E, E, T, F, F], [T, F, E, T, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3020 (And.intro z_3021 (And.intro z_3027 trivial)))

theorem z_3029 : le (tf [T, F, T, E, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, E, T, F, E, E, T, F, F] [([T, F, E, T, E, E, T, F, E, E, T, F, F], [T, F, E, T, E, F, T, E, E, E, T, F, F]), ([T, F, T, E, E, E, E, F, T, E, T, F, F], [T, F, T, E, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3027 (And.intro z_2340 trivial))

theorem z_3030 : le (tf [T, F, T, E, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, T, E, E, T, E, E, F, E, T, F, F] [([T, F, E, T, E, T, E, E, F, E, T, F, F], [T, F, E, T, E, T, E, F, E, E, T, F, F]), ([T, F, T, E, E, E, T, E, F, E, T, F, F], [T, F, T, E, E, E, T, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3028 (And.intro z_3029 trivial))

theorem z_3031 : le (tf [T, E, T, F, E, T, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, E, T, E, E, F, T, E, F, F] [([E, T, T, F, E, T, E, E, F, T, E, F, F], [E, T, T, F, E, T, E, F, E, T, E, F, F]), ([T, E, E, F, T, T, E, E, F, T, E, F, F], [T, E, F, E, T, T, E, E, F, T, E, F, F]), ([T, E, T, F, E, E, T, E, F, T, E, F, F], [T, E, T, F, E, E, T, E, F, T, F, E, F]), ([T, E, T, F, E, T, E, E, F, E, T, F, F], [T, F, T, E, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3013 (And.intro z_3016 (And.intro z_2330 (And.intro z_3030 trivial))))

theorem z_3032 : le (tf [T, T, E, E, F, E, T, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, E, T, T, F, E, E, F, F] [([T, E, T, E, F, E, T, T, F, E, E, F, F], [T, E, T, E, F, E, T, T, F, E, F, E, F]), ([T, T, E, E, F, E, T, E, F, T, E, F, F], [T, T, E, E, F, E, T, E, F, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2695 (And.intro z_2705 trivial))

theorem z_3033 : le (tf [T, E, F, T, E, E, E, F, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, E, F, T, F, T, E, F] [([E, T, F, T, E, E, E, F, T, F, T, E, F], [E, T, F, T, E, E, F, E, T, F, T, E, F]), ([T, E, F, E, T, E, E, F, T, F, T, E, F], [T, F, E, E, T, E, E, F, T, F, T, E, F]), ([T, E, F, T, E, E, E, F, T, F, E, T, F], [T, F, E, T, E, E, E, F, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_692 (And.intro z_2306 (And.intro z_2539 trivial)))

theorem z_3034 : le (tf [T, E, F, T, E, E, T, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, F, T, E, E, T, F, E, E, T, F, F] [([E, T, F, T, E, E, T, F, E, E, T, F, F], [E, T, F, T, E, E, T, F, E, F, T, E, F]), ([T, E, F, E, T, E, T, F, E, E, T, F, F], [T, E, F, E, T, E, T, F, E, F, T, E, F]), ([T, E, F, T, E, E, E, F, T, E, T, F, F], [T, E, F, T, E, E, E, F, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_718 (And.intro z_2308 (And.intro z_3033 trivial)))

theorem z_3035 : le (tf [T, F, E, T, E, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, E, E, F, T, E, E, T, F, F] [([E, F, T, T, E, E, F, T, E, E, T, F, F], [E, F, T, T, E, F, E, T, E, E, T, F, F]), ([T, F, E, E, T, E, F, T, E, E, T, F, F], [T, F, E, E, T, E, F, T, E, F, T, E, F]), ([T, F, E, T, E, E, F, E, T, E, T, F, F], [T, F, E, T, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3019 (And.intro z_1528 (And.intro z_2337 trivial)))

theorem z_3036 : le (tf [T, T, F, E, E, E, F, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, F, T, E, E, T, F, F] [([T, E, F, T, E, E, F, T, E, E, T, F, F], [T, F, E, T, E, E, F, T, E, E, T, F, F]), ([T, T, F, E, E, E, F, E, T, E, T, F, F], [T, T, F, E, E, E, F, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3035 (And.intro z_2892 trivial))

theorem z_3037 : le (tf [T, T, F, E, E, E, T, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, E, T, E, F, E, T, F, F] [([T, E, F, T, E, E, T, E, F, E, T, F, F], [T, E, F, T, E, E, T, F, E, E, T, F, F]), ([T, T, F, E, E, E, E, T, F, E, T, F, F], [T, T, F, E, E, E, F, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3034 (And.intro z_3036 trivial))

theorem z_3038 : le (tf [T, T, E, F, E, T, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, T, E, E, F, E, T, F, F] [([T, E, T, F, E, T, E, E, F, E, T, F, F], [T, F, T, E, E, T, E, E, F, E, T, F, F]), ([T, T, E, F, E, E, T, E, F, E, T, F, F], [T, T, F, E, E, E, T, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3030 (And.intro z_3037 trivial))

theorem z_3039 : le (tf [T, T, E, E, F, T, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, E, F, T, E, E, F, T, E, F, F] [([T, E, T, E, F, T, E, E, F, T, E, F, F], [T, E, T, F, E, T, E, E, F, T, E, F, F]), ([T, T, E, E, F, E, T, E, F, T, E, F, F], [T, T, E, E, F, E, T, E, F, T, F, E, F]), ([T, T, E, E, F, T, E, E, F, E, T, F, F], [T, T, E, F, E, T, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3031 (And.intro z_2705 (And.intro z_3038 trivial)))

theorem z_3040 : le (tf [E, T, T, T, F, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, T, T, T, F, F, E, E, E, F, T, E, F] [([E, T, T, T, F, F, E, E, E, F, E, T, F], [E, T, T, T, F, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2033 trivial)

theorem z_3041 : le (tf [T, E, T, T, F, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, E, E, E, T, F, F] [([E, T, T, T, F, F, E, E, E, E, T, F, F], [E, T, T, T, F, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3040 trivial)

theorem z_3042 : le (tf [T, E, T, T, F, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, E, F, E, E, T, E, F, F] [([E, T, T, T, F, E, F, E, E, T, E, F, F], [E, T, T, T, F, E, F, E, E, T, F, E, F]), ([T, E, T, E, F, T, F, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, T, E, F, F]), ([T, E, T, T, F, E, F, E, E, E, T, F, F], [T, E, T, T, F, F, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_909 (And.intro z_2929 (And.intro z_3041 trivial)))

theorem z_3043 : le (tf [E, F, T, T, T, F, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, E, E, E, T, F, F] [([E, F, T, T, E, F, T, E, E, E, T, F, F], [E, F, T, T, F, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3024 trivial)

theorem z_3044 : le (tf [F, E, E, F, T, T, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, T, E, T, F, E] [([F, E, E, F, T, E, F, T, T, E, T, F, E], [F, E, E, F, T, F, E, T, T, E, T, F, E]), ([F, E, E, F, T, T, F, E, E, T, T, F, E], [F, E, F, E, T, T, F, E, E, T, T, F, E]), ([F, E, E, F, T, T, F, E, T, E, E, F, T], [F, E, F, E, T, T, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1770 (And.intro z_1779 (And.intro z_1782 trivial)))

theorem z_3045 : le (tf [F, E, E, F, T, T, F, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, T, E, E, T, E, F] [([F, E, E, F, T, T, F, E, T, E, T, E, F], [F, E, E, F, T, T, F, E, T, E, T, F, E]), ([F, E, E, F, T, T, F, T, E, E, E, T, F], [F, E, E, F, T, T, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3044 (And.intro z_798 trivial))

theorem z_3046 : le (tf [E, F, T, F, E, T, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, T, E, T, F, E] [([E, F, E, F, T, T, F, E, T, E, T, F, E], [F, E, E, F, T, T, F, E, T, E, T, F, E]), ([E, F, T, F, E, E, F, T, T, E, T, F, E], [F, E, T, F, E, E, F, T, T, E, T, F, E]), ([E, F, T, F, E, T, F, E, E, T, T, F, E], [F, E, T, F, E, T, F, E, E, T, T, F, E]), ([E, F, T, F, E, T, F, E, T, E, E, F, T], [F, E, T, F, E, T, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3044 (And.intro z_1774 (And.intro z_1780 (And.intro z_1783 trivial))))

theorem z_3047 : le (tf [E, F, T, F, E, T, F, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, T, E, E, T, E, F] [([E, F, E, F, T, T, F, T, E, E, T, E, F], [F, E, E, F, T, T, F, T, E, E, T, E, F]), ([E, F, T, F, E, T, F, E, T, E, T, E, F], [E, F, T, F, E, T, F, E, T, E, T, F, E]), ([E, F, T, F, E, T, F, T, E, E, E, T, F], [E, F, T, F, E, T, F, T, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3045 (And.intro z_3046 (And.intro z_804 trivial)))

theorem z_3048 : le (tf [F, E, T, T, F, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, T, T, E, F] [([F, E, T, T, F, F, E, E, E, T, E, T, F], [F, E, T, T, F, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1616 trivial)

theorem z_3049 : le (tf [E, F, T, T, F, F, E, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, F, E, E, T, E, T, E, F] [([E, F, T, T, F, F, E, E, E, T, T, E, F], [F, E, T, T, F, F, E, E, E, T, T, E, F]), ([E, F, T, T, F, F, E, E, T, E, E, T, F], [F, E, T, T, F, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3048 (And.intro z_1617 trivial))

theorem z_3050 : le (tf [E, F, T, T, F, E, F, T, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, F, T, E, E, T, E, F] [([E, F, T, E, F, T, F, T, E, E, T, E, F], [E, F, T, F, E, T, F, T, E, E, T, E, F]), ([E, F, T, T, F, E, F, E, T, E, T, E, F], [E, F, T, T, F, F, E, E, T, E, T, E, F]), ([E, F, T, T, F, E, F, T, E, E, E, T, F], [E, F, T, T, F, F, E, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3047 (And.intro z_3049 (And.intro z_1618 trivial)))

theorem z_3051 : le (tf [E, F, T, T, F, E, T, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, E, F, E, T, E, F] [([E, F, T, E, F, T, T, E, F, E, T, E, F], [E, F, T, F, E, T, T, E, F, E, T, E, F]), ([E, F, T, T, F, E, E, T, F, E, T, E, F], [E, F, T, T, F, E, F, T, E, E, T, E, F]), ([E, F, T, T, F, E, T, E, F, E, E, T, F], [E, F, T, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_813 (And.intro z_3050 (And.intro z_1610 trivial)))

theorem z_3052 : le (tf [E, F, T, T, F, T, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, F, T, E, E, E, F, T, E, F] [([E, F, T, T, F, E, T, E, E, F, T, E, F], [E, F, T, T, F, E, T, E, F, E, T, E, F]), ([E, F, T, T, F, T, E, E, E, F, E, T, F], [E, F, T, T, F, T, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 (And.intro z_1611 trivial))

theorem z_3053 : le (tf [T, F, E, F, E, T, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, E, E, F, T, E, F] [([E, F, T, F, E, T, T, E, E, F, T, E, F], [E, F, T, F, E, T, T, E, F, E, T, E, F]), ([T, F, E, F, E, T, E, T, E, F, T, E, F], [T, F, F, E, E, T, E, T, E, F, T, E, F]), ([T, F, E, F, E, T, T, E, E, F, E, T, F], [T, F, E, F, E, T, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_813 (And.intro z_1590 (And.intro z_1612 trivial)))

theorem z_3054 : le (tf [T, F, F, E, E, T, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, E, F, T, T, E, F] [([T, F, F, E, E, E, T, E, F, T, T, E, F], [T, F, F, E, E, E, T, F, E, T, T, E, F]), ([T, F, F, E, E, T, E, E, F, T, E, T, F], [T, F, F, E, E, T, E, F, E, T, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1549 (And.intro z_1588 trivial))

theorem z_3055 : le (tf [T, F, E, F, E, T, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, E, T, F, E, T, E, F] [([E, F, T, F, E, T, E, T, F, E, T, E, F], [E, F, T, F, E, T, F, T, E, E, T, E, F]), ([T, F, E, F, E, E, T, T, F, E, T, E, F], [T, F, F, E, E, E, T, T, F, E, T, E, F]), ([T, F, E, F, E, T, E, E, F, T, T, E, F], [T, F, F, E, E, T, E, E, F, T, T, E, F]), ([T, F, E, F, E, T, E, T, F, E, E, T, F], [T, F, F, E, E, T, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3047 (And.intro z_1552 (And.intro z_3054 (And.intro z_1589 trivial))))

theorem z_3056 : le (tf [T, F, F, E, T, E, E, F, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, E, F, E, T, T, E, F] [([T, F, F, E, E, T, E, F, E, T, T, E, F], [T, F, F, E, E, T, F, E, E, T, T, E, F]), ([T, F, F, E, T, E, E, F, E, T, E, T, F], [T, F, F, E, T, E, E, F, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1580 (And.intro z_1593 trivial))

theorem z_3057 : le (tf [T, F, F, T, E, E, F, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, E, F, T, T] [([T, F, F, E, T, E, F, E, E, E, F, T, T], [T, F, F, E, T, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1591 trivial)

theorem z_3058 : le (tf [T, F, F, T, E, E, E, F, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, E, T, F, E, T] [([T, F, F, E, T, E, E, F, E, T, F, E, T], [T, F, F, E, T, E, F, E, E, T, F, E, T]), ([T, F, F, T, E, E, E, F, E, E, F, T, T], [T, F, F, T, E, E, F, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1592 (And.intro z_3057 trivial))

theorem z_3059 : le (tf [T, F, F, T, E, E, E, E, F, T, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, T, F, T, E] [([T, F, F, E, T, E, E, E, F, T, F, T, E], [T, F, F, E, T, E, E, F, E, T, F, T, E]), ([T, F, F, T, E, E, E, E, F, T, F, E, T], [T, F, F, T, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1593 (And.intro z_3058 trivial))

theorem z_3060 : le (tf [T, F, F, T, E, E, E, E, F, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, E, F, T, T, E, F] [([T, F, F, E, T, E, E, E, F, T, T, E, F], [T, F, F, E, T, E, E, F, E, T, T, E, F]), ([T, F, F, T, E, E, E, E, F, T, E, T, F], [T, F, F, T, E, E, E, E, F, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3056 (And.intro z_3059 trivial))

theorem z_3061 : le (tf [T, F, E, T, F, E, E, T, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, T, F, E, T, E, F] [([E, F, T, T, F, E, E, T, F, E, T, E, F], [E, F, T, T, F, E, F, T, E, E, T, E, F]), ([T, F, E, E, F, T, E, T, F, E, T, E, F], [T, F, E, F, E, T, E, T, F, E, T, E, F]), ([T, F, E, T, F, E, E, E, F, T, T, E, F], [T, F, F, T, E, E, E, E, F, T, T, E, F]), ([T, F, E, T, F, E, E, T, F, E, E, T, F], [T, F, E, T, F, E, F, T, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3050 (And.intro z_3055 (And.intro z_3060 (And.intro z_1631 trivial))))

theorem z_3062 : le (tf [T, F, E, T, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, E, E, F, T, E, F] [([E, F, T, T, F, E, T, E, E, F, T, E, F], [E, F, T, T, F, E, T, E, F, E, T, E, F]), ([T, F, E, E, F, T, T, E, E, F, T, E, F], [T, F, E, F, E, T, T, E, E, F, T, E, F]), ([T, F, E, T, F, E, E, T, E, F, T, E, F], [T, F, E, T, F, E, E, T, F, E, T, E, F]), ([T, F, E, T, F, E, T, E, E, F, E, T, F], [T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 (And.intro z_3053 (And.intro z_3061 (And.intro z_1632 trivial))))

theorem z_3063 : le (tf [T, F, E, T, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, T, E, E, E, E, T, F, F] [([E, F, T, T, F, T, E, E, E, E, T, F, F], [E, F, T, T, F, T, E, E, E, F, T, E, F]), ([T, F, E, T, F, E, T, E, E, E, T, F, F], [T, F, E, T, F, E, T, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3052 (And.intro z_3062 trivial))

theorem z_3064 : le (tf [T, F, E, T, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, E, F, E, E, E, T, F, F] [([E, F, T, T, T, E, F, E, E, E, T, F, F], [E, F, T, T, T, F, E, E, E, E, T, F, F]), ([T, F, E, T, E, T, F, E, E, E, T, F, F], [T, F, E, T, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3043 (And.intro z_3063 trivial))

theorem z_3065 : le (tf [T, T, F, F, E, E, E, F, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, T, E, F] [([T, T, F, F, E, E, E, F, E, T, T, E, F], [T, T, F, F, E, E, E, F, E, T, T, F, E]), ([T, T, F, F, E, E, E, F, T, E, E, T, F], [T, T, F, F, E, E, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2811 (And.intro z_2817 trivial))

theorem z_3066 : le (tf [T, T, F, F, E, E, E, T, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, T, E, F, T, E, F] [([T, T, F, F, E, E, E, E, T, F, T, E, F], [T, T, F, F, E, E, E, F, T, E, T, E, F]), ([T, T, F, F, E, E, E, T, E, F, E, T, F], [T, T, F, F, E, E, E, T, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3065 (And.intro z_2865 trivial))

theorem z_3067 : le (tf [T, T, F, F, E, E, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, E, E, T, F, F] [([T, T, F, F, E, E, E, T, E, E, T, F, F], [T, T, F, F, E, E, E, T, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3066 trivial)

theorem z_3068 : le (tf [T, T, F, E, F, T, E, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, T, E, E, E, E, T, F, F] [([T, E, F, T, F, T, E, E, E, E, T, F, F], [T, F, E, T, F, T, E, E, E, E, T, F, F]), ([T, T, F, E, F, E, T, E, E, E, T, F, F], [T, T, F, F, E, E, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3063 (And.intro z_3067 trivial))

theorem z_3069 : le (tf [T, T, F, E, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, E, F, E, E, E, T, F, F] [([T, E, F, T, T, E, F, E, E, E, T, F, F], [T, F, E, T, T, E, F, E, E, E, T, F, F]), ([T, T, F, E, E, T, F, E, E, E, T, F, F], [T, T, F, E, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3064 (And.intro z_3068 trivial))

theorem z_3070 : le (tf [T, T, F, T, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, E, E, F, E, E, T, F, F] [([T, T, F, E, T, E, E, F, E, E, T, F, F], [T, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3069 trivial)

theorem z_3071 : le (tf [T, T, E, T, F, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, E, F, E, T, E, F, F] [([T, E, T, T, F, E, E, F, E, T, E, F, F], [T, E, T, T, F, E, F, E, E, T, E, F, F]), ([T, T, E, E, F, T, E, F, E, T, E, F, F], [T, T, E, E, F, T, F, E, E, T, E, F, F]), ([T, T, E, T, F, E, E, F, E, E, T, F, F], [T, T, F, T, E, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3042 (And.intro z_2930 (And.intro z_3070 trivial)))

theorem z_3072 : le (tf [T, T, T, F, F, F, F, E, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, F, E, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3073 : le (tf [T, T, T, F, F, F, E, F, E, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, F, E, E, E, T, E] [([T, T, T, F, F, F, E, F, E, E, E, E, T], [T, T, T, F, F, F, F, E, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3072 trivial)

theorem z_3074 : le (tf [T, T, T, F, F, F, E, E, F, E, T, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, F, E, T, E, E] [([T, T, T, F, F, F, E, E, F, E, E, T, E], [T, T, T, F, F, F, E, F, E, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3073 trivial)

theorem z_3075 : le (tf [T, T, T, F, F, F, E, E, T, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, F, E, E, E] [([T, T, T, F, F, F, E, E, E, F, T, E, E], [T, T, T, F, F, F, E, E, F, E, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3074 trivial)

theorem z_3076 : le (tf [T, T, T, F, F, F, E, T, E, E, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, T, E, E, F, E, E] [([T, T, T, F, F, F, E, E, T, E, F, E, E], [T, T, T, F, F, F, E, E, T, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3075 trivial)

theorem z_3077 : le (tf [T, T, T, F, F, F, T, E, E, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, T, E, E, E, E, F, E] [([T, T, T, F, F, F, E, T, E, E, E, F, E], [T, T, T, F, F, F, E, T, E, E, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3076 trivial)

theorem z_3078 : le (tf [T, T, T, F, F, F, E, F, E, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, F, E, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3079 : le (tf [T, T, T, F, F, F, E, E, F, E, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, F, E, E, T, E] [([T, T, T, F, F, F, E, E, F, E, E, E, T], [T, T, T, F, F, F, E, F, E, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3078 trivial)

theorem z_3080 : le (tf [T, T, T, F, F, F, E, E, E, F, T, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, F, T, E, E] [([T, T, T, F, F, F, E, E, E, F, E, T, E], [T, T, T, F, F, F, E, E, F, E, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3079 trivial)

theorem z_3081 : le (tf [T, T, T, F, F, F, E, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3082 : le (tf [T, T, T, F, F, F, E, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, F, E, T, E] [([T, T, T, F, F, F, E, E, E, F, E, E, T], [T, T, T, F, F, F, E, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3081 trivial)

theorem z_3083 : le (tf [T, T, T, F, F, F, E, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, T, F, E, E] [([T, T, T, F, F, F, E, E, E, E, F, T, E], [T, T, T, F, F, F, E, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3082 trivial)

theorem z_3084 : le (tf [T, T, T, F, F, F, E, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, E, E, F, E] [([T, T, T, F, F, F, E, E, E, T, E, F, E], [T, T, T, F, F, F, E, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3083 trivial)

theorem z_3085 : le (tf [T, T, T, F, F, F, E, T, E, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, T, E, E, E, E, F] [([T, T, T, F, F, F, E, E, T, E, E, E, F], [T, T, T, F, F, F, E, E, T, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3084 trivial)

theorem z_3086 : le (tf [T, T, T, F, F, F, E, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3087 : le (tf [T, T, T, F, F, F, E, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, E, F, T, E] [([T, T, T, F, F, F, E, E, E, E, F, E, T], [T, T, T, F, F, F, E, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3086 trivial)

theorem z_3088 : le (tf [T, T, T, F, F, F, E, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, E, T, E, F] [([T, T, T, F, F, F, E, E, E, E, E, T, F], [T, T, T, F, F, F, E, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3087 trivial)

theorem z_3089 : le (tf [T, T, T, F, F, E, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, E, T, E, E, F] [([T, T, T, F, F, E, F, E, E, E, T, E, F], [T, T, T, F, F, F, E, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3088 trivial)

theorem z_3090 : le (tf [T, T, T, F, F, E, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, F, T, E, E, E, F] [([T, T, T, F, F, E, E, F, E, T, E, E, F], [T, T, T, F, F, E, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3089 trivial)

theorem z_3091 : le (tf [T, T, T, F, F, F, E, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3092 : le (tf [T, T, T, F, F, E, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, E, E, T, E, F] [([T, T, T, F, F, E, F, E, E, E, E, T, F], [T, T, T, F, F, F, E, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3091 trivial)

theorem z_3093 : le (tf [T, T, T, F, F, E, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, F, E, T, E, E, F] [([T, T, T, F, F, E, E, F, E, E, T, E, F], [T, T, T, F, F, E, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3092 trivial)

theorem z_3094 : le (tf [T, T, T, F, F, E, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, T, F, E, E, E, F] [([T, T, T, F, F, E, E, E, F, T, E, E, F], [T, T, T, F, F, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3093 trivial)

theorem z_3095 : le (tf [T, T, T, F, F, E, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, T, E, F, E, E, F] [([T, T, T, F, F, E, E, E, T, F, E, E, F], [T, T, T, F, F, E, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3090 trivial)

theorem z_3096 : le (tf [T, T, T, F, F, F, E, E, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, T, E, F, E] [([T, T, T, F, F, F, E, E, E, E, T, F, E], [T, T, T, F, F, F, E, E, E, F, T, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3080 trivial)

theorem z_3097 : le (tf [T, T, T, F, F, F, E, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, T, E, E, E, F] [([T, T, T, F, F, F, E, E, E, T, E, E, F], [T, T, T, F, F, F, E, E, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3096 trivial)

theorem z_3098 : le (tf [T, T, T, F, F, F, E, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3099 : le (tf [T, T, T, F, F, F, E, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, E, T, F, E] [([T, T, T, F, F, F, E, E, E, E, E, F, T], [T, T, T, F, F, F, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3098 trivial)

theorem z_3100 : le (tf [T, T, T, F, F, F, E, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, F, E, E, E, T, E, E, F] [([T, T, T, F, F, F, E, E, E, E, T, E, F], [T, T, T, F, F, F, E, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3099 trivial)

theorem z_3101 : le (tf [T, T, T, F, F, E, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, T, E, E, E, F] [([T, T, T, F, F, E, F, E, E, T, E, E, F], [T, T, T, F, F, F, E, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3100 trivial)

theorem z_3102 : le (tf [T, T, T, F, F, E, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, F, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3103 : le (tf [T, T, T, F, F, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, F, E, E, T, E, F] [([T, T, T, F, F, E, E, F, E, E, E, T, F], [T, T, T, F, F, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3102 trivial)

theorem z_3104 : le (tf [T, T, T, F, F, E, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, E, F, T, E, E, F] [([T, T, T, F, F, E, E, E, F, E, T, E, F], [T, T, T, F, F, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3103 trivial)

theorem z_3105 : le (tf [T, T, T, F, F, E, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, F, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3106 : le (tf [T, T, T, F, F, E, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, E, F, E, T, E, F] [([T, T, T, F, F, E, E, E, F, E, E, T, F], [T, T, T, F, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3105 trivial)

theorem z_3107 : le (tf [T, T, T, F, F, E, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, E, T, F, E, E, F] [([T, T, T, F, F, E, E, E, E, F, T, E, F], [T, T, T, F, F, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3106 trivial)

theorem z_3108 : le (tf [T, E, T, T, F, F, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, T, F, E, E, F, E] [([E, T, T, T, F, F, E, T, F, E, E, F, E], [E, T, T, T, F, F, E, T, F, E, F, E, E]), ([T, E, T, T, F, F, E, E, F, T, E, F, E], [T, E, T, T, F, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2014 (And.intro z_2030 trivial))

theorem z_3109 : le (tf [T, E, T, T, F, F, T, E, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, T, E, F, E, E, E, F] [([E, T, T, T, F, F, T, E, F, E, E, E, F], [E, T, T, T, F, F, T, F, E, E, E, E, F]), ([T, E, T, T, F, F, E, T, F, E, E, E, F], [T, E, T, T, F, F, E, T, F, E, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1869 (And.intro z_3108 trivial))

theorem z_3110 : le (tf [T, T, F, T, E, F, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, T, E, F, E, E, F] [([T, T, F, E, T, F, E, T, E, F, E, E, F], [T, T, F, F, T, E, E, T, E, F, E, E, F]), ([T, T, F, T, E, F, E, E, T, F, E, E, F], [T, T, F, T, F, E, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2829 (And.intro z_2807 trivial))

theorem z_3111 : le (tf [T, T, E, T, F, F, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, T, E, E, F, E, E, F] [([T, E, T, T, F, F, T, E, E, F, E, E, F], [T, E, T, T, F, F, T, E, F, E, E, E, F]), ([T, T, E, T, F, F, E, T, E, F, E, E, F], [T, T, F, T, E, F, E, T, E, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3109 (And.intro z_3110 trivial))

theorem z_3112 : le (tf [T, T, F, T, E, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, T, E, E, E, F] [([T, T, F, E, T, F, E, F, T, E, E, E, F], [T, T, F, F, T, E, E, F, T, E, E, E, F]), ([T, T, F, T, E, F, E, F, E, T, E, E, F], [T, T, F, T, F, E, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2422 (And.intro z_2763 trivial))

theorem z_3113 : le (tf [F, E, T, T, T, F, F, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, F, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3114 : le (tf [T, F, E, T, T, F, F, E, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, F, E, E, T] [([E, F, T, T, T, F, F, E, E, F, E, E, T], [F, E, T, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3113 trivial)

theorem z_3115 : le (tf [T, F, T, E, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, F, E, E, E, F, E, T] [([T, F, E, T, T, F, F, E, E, E, F, E, T], [T, F, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3114 trivial)

theorem z_3116 : le (tf [T, F, T, E, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, F, E, E, E, T, F, E] [([T, F, E, T, T, F, F, E, E, E, T, F, E], [T, F, E, T, T, F, F, E, E, F, T, E, E]), ([T, F, T, E, T, F, F, E, E, E, E, F, T], [T, F, T, E, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2379 (And.intro z_3115 trivial))

theorem z_3117 : le (tf [T, F, T, E, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, F, E, E, T, E, E, F] [([T, F, E, T, T, F, F, E, E, T, E, E, F], [T, F, E, T, T, F, F, E, E, T, E, F, E]), ([T, F, T, E, T, F, F, E, E, E, T, E, F], [T, F, T, E, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2380 (And.intro z_3116 trivial))

theorem z_3118 : le (tf [F, E, T, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, E, F, T, E] [([F, E, T, T, T, F, F, E, E, E, F, E, T], [F, E, T, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3113 trivial)

theorem z_3119 : le (tf [F, E, T, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, E, T, E, F] [([F, E, T, T, T, F, F, E, E, E, E, T, F], [F, E, T, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3118 trivial)

theorem z_3120 : le (tf [T, F, E, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, E, F, T, E] [([E, F, T, T, T, F, F, E, E, E, F, T, E], [F, E, T, T, T, F, F, E, E, E, F, T, E]), ([T, F, E, T, T, F, F, E, E, E, F, E, T], [T, F, E, T, T, F, F, E, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3118 (And.intro z_3114 trivial))

theorem z_3121 : le (tf [T, F, E, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, E, T, E, F] [([E, F, T, T, T, F, F, E, E, E, T, E, F], [F, E, T, T, T, F, F, E, E, E, T, E, F]), ([T, F, E, T, T, F, F, E, E, E, E, T, F], [T, F, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3119 (And.intro z_3120 trivial))

theorem z_3122 : le (tf [T, T, F, E, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, E, T, E, F] [([T, E, F, T, T, F, F, E, E, E, T, E, F], [T, F, E, T, T, F, F, E, E, E, T, E, F]), ([T, T, F, E, T, F, F, E, E, E, E, T, F], [T, T, F, F, T, E, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3121 (And.intro z_2836 trivial))

theorem z_3123 : le (tf [T, T, E, F, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, F, E, E, T, E, E, F] [([T, E, T, F, T, F, F, E, E, T, E, E, F], [T, F, T, E, T, F, F, E, E, T, E, E, F]), ([T, T, E, F, T, F, F, E, E, E, T, E, F], [T, T, F, E, T, F, F, E, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3117 (And.intro z_3122 trivial))

theorem z_3124 : le (tf [T, T, T, F, E, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, T, E, E, F] [([T, T, E, F, T, F, E, F, E, T, E, E, F], [T, T, E, F, T, F, F, E, E, T, E, E, F]), ([T, T, T, F, E, F, E, F, E, E, T, E, F], [T, T, T, F, F, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3123 (And.intro z_3103 trivial))

theorem z_3125 : le (tf [T, T, T, E, F, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, T, E, E, E, F] [([T, T, E, T, F, F, E, F, T, E, E, E, F], [T, T, F, T, E, F, E, F, T, E, E, E, F]), ([T, T, T, E, F, F, E, F, E, T, E, E, F], [T, T, T, F, E, F, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3112 (And.intro z_3124 trivial))

theorem z_3126 : le (tf [T, T, T, E, F, F, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, T, E, F, E, E, F] [([T, T, E, T, F, F, E, T, E, F, E, E, F], [T, T, F, T, E, F, E, T, E, F, E, E, F]), ([T, T, T, E, F, F, E, E, T, F, E, E, F], [T, T, T, E, F, F, E, F, T, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3110 (And.intro z_3125 trivial))

theorem z_3127 : le (tf [T, E, T, T, F, F, T, E, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, T, E, E, F, E, E, F] [([E, T, T, T, F, F, T, E, E, F, E, E, F], [E, T, T, T, F, F, T, E, F, E, E, E, F]), ([T, E, T, T, F, F, E, T, E, F, E, E, F], [T, E, T, T, F, F, E, T, F, E, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1876 (And.intro z_1882 trivial))

theorem z_3128 : le (tf [T, T, F, T, E, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, T, E, E, F, E, F] [([T, T, F, E, T, F, E, T, E, E, F, E, F], [T, T, F, F, T, E, E, T, E, E, F, E, F]), ([T, T, F, T, E, F, E, E, T, E, F, E, F], [T, T, F, T, F, E, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2835 (And.intro z_2826 trivial))

theorem z_3129 : le (tf [T, T, E, T, F, F, T, E, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, T, E, E, E, F, E, F] [([T, E, T, T, F, F, T, E, E, E, F, E, F], [T, E, T, T, F, F, T, E, E, F, E, E, F]), ([T, T, E, T, F, F, E, T, E, E, F, E, F], [T, T, F, T, E, F, E, T, E, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3127 (And.intro z_3128 trivial))

theorem z_3130 : le (tf [T, T, F, T, E, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, T, F, E, E, F] [([T, T, F, E, T, F, E, E, T, F, E, E, F], [T, T, F, F, T, E, E, E, T, F, E, E, F]), ([T, T, F, T, E, F, E, E, E, F, T, E, F], [T, T, F, T, F, E, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2834 (And.intro z_2871 trivial))

theorem z_3131 : le (tf [E, F, T, T, T, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, F, E, E, E, T, F] [([E, F, T, T, E, F, T, F, E, E, E, T, F], [E, F, T, T, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1610 trivial)

theorem z_3132 : le (tf [E, F, T, T, T, F, E, E, F, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, E, F, E, T, E, F] [([E, F, T, T, E, F, T, E, F, E, T, E, F], [E, F, T, T, F, E, T, E, F, E, T, E, F]), ([E, F, T, T, T, F, E, E, F, E, E, T, F], [E, F, T, T, T, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3051 (And.intro z_3131 trivial))

theorem z_3133 : le (tf [T, F, E, T, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, E, F, E, E, T, F] [([E, F, T, T, T, F, E, E, F, E, E, T, F], [E, F, T, T, T, F, E, F, E, E, E, T, F]), ([T, F, E, T, E, F, T, E, F, E, E, T, F], [T, F, E, T, F, E, T, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3131 (And.intro z_1632 trivial))

theorem z_3134 : le (tf [T, F, E, T, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, E, E, F, T, E, F] [([E, F, T, T, T, F, E, E, E, F, T, E, F], [E, F, T, T, T, F, E, E, F, E, T, E, F]), ([T, F, E, T, E, F, T, E, E, F, T, E, F], [T, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, F, E, T, T, F, E, E, E, F, E, T, F], [T, F, E, T, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3132 (And.intro z_3062 (And.intro z_3133 trivial)))

theorem z_3135 : le (tf [T, T, F, E, F, E, T, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, E, E, F, T, E, F] [([T, E, F, T, F, E, T, E, E, F, T, E, F], [T, F, E, T, F, E, T, E, E, F, T, E, F]), ([T, T, F, E, F, E, E, T, E, F, T, E, F], [T, T, F, F, E, E, E, T, E, F, T, E, F]), ([T, T, F, E, F, E, T, E, E, F, E, T, F], [T, T, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3062 (And.intro z_3066 (And.intro z_2866 trivial)))

theorem z_3136 : le (tf [T, T, F, E, T, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, E, E, F, T, E, F] [([T, E, F, T, T, F, E, E, E, F, T, E, F], [T, F, E, T, T, F, E, E, E, F, T, E, F]), ([T, T, F, E, E, F, T, E, E, F, T, E, F], [T, T, F, E, F, E, T, E, E, F, T, E, F]), ([T, T, F, E, T, F, E, E, E, F, E, T, F], [T, T, F, F, T, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3134 (And.intro z_3135 (And.intro z_2859 trivial)))

theorem z_3137 : le (tf [T, T, T, F, F, E, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, E, E, F, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3138 : le (tf [T, T, T, F, E, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, E, E, F, T, E, F] [([T, T, E, F, T, F, E, E, E, F, T, E, F], [T, T, F, E, T, F, E, E, E, F, T, E, F]), ([T, T, T, F, E, F, E, E, E, F, E, T, F], [T, T, T, F, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3136 (And.intro z_3137 trivial))

theorem z_3139 : le (tf [T, T, T, E, F, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, T, F, E, E, F] [([T, T, E, T, F, F, E, E, T, F, E, E, F], [T, T, F, T, E, F, E, E, T, F, E, E, F]), ([T, T, T, E, F, F, E, E, E, F, T, E, F], [T, T, T, F, E, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3130 (And.intro z_3138 trivial))

theorem z_3140 : le (tf [T, T, T, E, F, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, T, E, E, F, E, F] [([T, T, E, T, F, F, E, T, E, E, F, E, F], [T, T, F, T, E, F, E, T, E, E, F, E, F]), ([T, T, T, E, F, F, E, E, T, E, F, E, F], [T, T, T, E, F, F, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3128 (And.intro z_3139 trivial))

theorem z_3141 : le (tf [T, T, F, T, E, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, T, E, F, E, F] [([T, T, F, E, T, F, E, E, T, E, F, E, F], [T, T, F, F, T, E, E, E, T, E, F, E, F]), ([T, T, F, T, E, F, E, E, E, T, F, E, F], [T, T, F, T, F, E, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2839 (And.intro z_2855 trivial))

theorem z_3142 : le (tf [T, T, F, T, E, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, F, T, E, E, F] [([T, T, F, E, T, F, E, E, F, T, E, E, F], [T, T, F, F, T, E, E, E, F, T, E, E, F]), ([T, T, F, T, E, F, E, E, F, E, T, E, F], [T, T, F, T, F, E, E, E, F, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2838 (And.intro z_2806 trivial))

theorem z_3143 : le (tf [T, T, F, T, E, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, E, E, T, E, F] [([T, T, F, E, T, F, E, F, E, E, T, E, F], [T, T, F, F, T, E, E, F, E, E, T, E, F]), ([T, T, F, T, E, F, E, F, E, E, E, T, F], [T, T, F, T, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2837 (And.intro z_2805 trivial))

theorem z_3144 : le (tf [T, F, T, E, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, T, E, T, F, F, E, E, E, E, T, F] [([T, F, E, T, T, F, F, E, E, E, E, T, F], [T, F, E, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3120 trivial)

theorem z_3145 : le (tf [T, T, E, F, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, F, E, E, E, E, T, F] [([T, E, T, F, T, F, F, E, E, E, E, T, F], [T, F, T, E, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3144 trivial)

theorem z_3146 : le (tf [T, T, T, F, E, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, E, E, T, F] [([T, T, E, F, T, F, E, F, E, E, E, T, F], [T, T, E, F, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3145 trivial)

theorem z_3147 : le (tf [T, T, T, E, F, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, E, E, T, E, F] [([T, T, E, T, F, F, E, F, E, E, T, E, F], [T, T, F, T, E, F, E, F, E, E, T, E, F]), ([T, T, T, E, F, F, E, F, E, E, E, T, F], [T, T, T, F, E, F, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3143 (And.intro z_3146 trivial))

theorem z_3148 : le (tf [T, T, T, E, F, F, E, E, F, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, F, T, E, E, F] [([T, T, E, T, F, F, E, E, F, T, E, E, F], [T, T, F, T, E, F, E, E, F, T, E, E, F]), ([T, T, T, E, F, F, E, E, F, E, T, E, F], [T, T, T, E, F, F, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3142 (And.intro z_3147 trivial))

theorem z_3149 : le (tf [T, T, T, E, F, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, T, E, F, E, F] [([T, T, E, T, F, F, E, E, T, E, F, E, F], [T, T, F, T, E, F, E, E, T, E, F, E, F]), ([T, T, T, E, F, F, E, E, E, T, F, E, F], [T, T, T, E, F, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3141 (And.intro z_3148 trivial))

theorem z_3150 : le (tf [T, T, T, E, F, F, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, T, E, E, E, F, F] [([T, T, E, T, F, F, E, T, E, E, E, F, F], [T, T, F, T, E, F, E, T, E, E, E, F, F]), ([T, T, T, E, F, F, E, E, T, E, E, F, F], [T, T, T, E, F, F, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 (And.intro z_3149 trivial))

theorem z_3151 : le (tf [E, T, T, F, T, F, F, E, F, E, E, E, T]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, F, E, E, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3152 : le (tf [E, T, T, F, T, F, F, E, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, E, F, E, T, E] [([E, T, T, F, T, F, F, E, E, F, E, E, T], [E, T, T, F, T, F, F, E, F, E, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3151 trivial)

theorem z_3153 : le (tf [E, T, T, F, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, E, T, F, E, E] [([E, T, T, F, T, F, F, E, E, E, F, T, E], [E, T, T, F, T, F, F, E, E, F, E, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3152 trivial)

theorem z_3154 : le (tf [E, T, T, F, T, F, F, E, T, E, E, F, E]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, T, E, E, F, E] [([E, T, T, F, T, F, F, E, E, T, E, F, E], [E, T, T, F, T, F, F, E, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3153 trivial)

theorem z_3155 : le (tf [T, E, T, F, T, F, F, E, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, F, E, T, E, E, E, F] [([E, T, T, F, T, F, F, E, T, E, E, E, F], [E, T, T, F, T, F, F, E, T, E, E, F, E]), ([T, E, T, F, T, F, F, E, E, T, E, E, F], [T, F, T, E, T, F, F, E, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3154 (And.intro z_3117 trivial))

theorem z_3156 : le (tf [T, T, F, E, T, F, F, E, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, E, T, F, E] [([T, E, F, T, T, F, F, E, E, E, T, F, E], [T, F, E, T, T, F, F, E, E, E, T, F, E]), ([T, T, F, E, T, F, F, E, E, E, E, F, T], [T, T, F, F, T, E, F, E, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2410 (And.intro z_2431 trivial))

theorem z_3157 : le (tf [T, T, F, E, T, F, F, E, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, T, E, E, F] [([T, E, F, T, T, F, F, E, E, T, E, E, F], [T, F, E, T, T, F, F, E, E, T, E, E, F]), ([T, T, F, E, T, F, F, E, E, E, T, E, F], [T, T, F, E, T, F, F, E, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2411 (And.intro z_3156 trivial))

theorem z_3158 : le (tf [T, T, F, F, E, T, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, T, E, F] [([T, T, F, F, E, E, T, F, E, E, T, E, F], [T, T, F, F, E, E, T, F, E, E, T, F, E]), ([T, T, F, F, E, T, E, F, E, E, E, T, F], [T, T, F, F, E, T, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2776 (And.intro z_2831 trivial))

theorem z_3159 : le (tf [T, T, F, T, F, E, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, T, E, F] [([T, T, F, E, F, T, E, F, E, E, T, E, F], [T, T, F, F, E, T, E, F, E, E, T, E, F]), ([T, T, F, T, F, E, E, F, E, E, E, T, F], [T, T, F, T, F, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3158 (And.intro z_2936 trivial))

theorem z_3160 : le (tf [T, T, F, T, E, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, E, T, E, E, F] [([T, T, F, E, T, F, E, F, E, T, E, E, F], [T, T, F, E, T, F, F, E, E, T, E, E, F]), ([T, T, F, T, E, F, E, F, E, E, T, E, F], [T, T, F, T, F, E, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3157 (And.intro z_3159 trivial))

theorem z_3161 : le (tf [T, T, E, T, F, F, E, F, T, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, F, T, E, E, E, F] [([T, E, T, T, F, F, E, F, T, E, E, E, F], [T, E, T, T, F, F, E, F, T, E, E, F, E]), ([T, T, E, T, F, F, E, F, E, T, E, E, F], [T, T, F, T, E, F, E, F, E, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1862 (And.intro z_3160 trivial))

theorem z_3162 : le (tf [F, E, T, T, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, F, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3163 : le (tf [E, F, T, T, T, F, F, E, E, E, T, E, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, E, E, T, E, F] [([E, F, T, T, T, F, F, E, E, E, E, T, F], [F, E, T, T, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3162 trivial)

theorem z_3164 : le (tf [F, E, F, E, T, T, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, T, F, E, E, E, F, T] [([F, E, F, E, T, T, E, F, T, E, E, F, T], [F, E, F, E, T, T, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1782 trivial)

theorem z_3165 : le (tf [F, E, E, F, T, T, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, F, E, E, T, F, E] [([F, E, E, F, T, T, E, F, T, E, T, F, E], [F, E, E, F, T, T, F, E, T, E, T, F, E]), ([F, E, E, F, T, T, T, F, E, E, E, F, T], [F, E, F, E, T, T, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3044 (And.intro z_3164 trivial))

theorem z_3166 : le (tf [F, E, T, F, E, T, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, T, F, E, E, E, F, T] [([F, E, E, F, T, T, T, F, E, E, E, F, T], [F, E, F, E, T, T, T, F, E, E, E, F, T]), ([F, E, T, F, E, T, E, F, T, E, E, F, T], [F, E, T, F, E, T, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3164 (And.intro z_1783 trivial))

theorem z_3167 : le (tf [E, F, T, F, E, T, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, F, E, E, T, F, E] [([E, F, E, F, T, T, T, F, E, E, T, F, E], [F, E, E, F, T, T, T, F, E, E, T, F, E]), ([E, F, T, F, E, T, E, F, T, E, T, F, E], [E, F, T, F, E, T, F, E, T, E, T, F, E]), ([E, F, T, F, E, T, T, F, E, E, E, F, T], [F, E, T, F, E, T, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3165 (And.intro z_3046 (And.intro z_3166 trivial)))

theorem z_3168 : le (tf [F, E, T, T, F, F, E, E, F, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, F, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3169 : le (tf [F, E, T, T, F, F, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, F, T, E, T] [([F, E, T, T, F, F, E, E, E, F, E, T, T], [F, E, T, T, F, F, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3168 trivial)

theorem z_3170 : le (tf [F, E, T, T, F, F, E, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, E, T, E, F, T] [([F, E, T, T, F, F, E, E, E, E, T, F, T], [F, E, T, T, F, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3169 trivial)

theorem z_3171 : le (tf [F, E, T, T, F, E, F, E, E, T, T, F, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, F, E, E, T, T, F, E] [([F, E, T, E, F, T, F, E, E, T, T, F, E], [F, E, T, F, E, T, F, E, E, T, T, F, E]), ([F, E, T, T, F, E, F, E, E, T, E, F, T], [F, E, T, T, F, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1780 (And.intro z_3170 trivial))

theorem z_3172 : le (tf [F, E, T, T, F, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, F, E, T, E, E, F, T] [([F, E, T, E, F, T, F, E, T, E, E, F, T], [F, E, T, F, E, T, F, E, T, E, E, F, T]), ([F, E, T, T, F, E, F, E, E, T, E, F, T], [F, E, T, T, F, F, E, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1783 (And.intro z_3170 trivial))

theorem z_3173 : le (tf [E, F, T, T, F, E, F, E, T, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, F, E, T, E, T, F, E] [([E, F, T, E, F, T, F, E, T, E, T, F, E], [E, F, T, F, E, T, F, E, T, E, T, F, E]), ([E, F, T, T, F, E, F, E, E, T, T, F, E], [F, E, T, T, F, E, F, E, E, T, T, F, E]), ([E, F, T, T, F, E, F, E, T, E, E, F, T], [F, E, T, T, F, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3046 (And.intro z_3171 (And.intro z_3172 trivial)))

theorem z_3174 : le (tf [F, E, T, T, F, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, F, E, E, E, F, T] [([F, E, T, E, F, T, T, F, E, E, E, F, T], [F, E, T, F, E, T, T, F, E, E, E, F, T]), ([F, E, T, T, F, E, E, F, T, E, E, F, T], [F, E, T, T, F, E, F, E, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3166 (And.intro z_3172 trivial))

theorem z_3175 : le (tf [E, F, T, T, F, E, T, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, F, E, E, T, F, E] [([E, F, T, E, F, T, T, F, E, E, T, F, E], [E, F, T, F, E, T, T, F, E, E, T, F, E]), ([E, F, T, T, F, E, E, F, T, E, T, F, E], [E, F, T, T, F, E, F, E, T, E, T, F, E]), ([E, F, T, T, F, E, T, F, E, E, E, F, T], [F, E, T, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3167 (And.intro z_3173 (And.intro z_3174 trivial)))

theorem z_3176 : le (tf [T, F, F, E, E, T, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, T, F, E, E, E, T, F] [([T, F, F, E, E, T, E, F, T, E, E, T, F], [T, F, F, E, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1582 trivial)

theorem z_3177 : le (tf [T, F, E, F, E, T, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, F, E, E, T, E, F] [([E, F, T, F, E, T, T, F, E, E, T, E, F], [E, F, T, F, E, T, T, F, E, E, T, F, E]), ([T, F, E, F, E, T, E, F, T, E, T, E, F], [T, F, F, E, E, T, E, F, T, E, T, E, F]), ([T, F, E, F, E, T, T, F, E, E, E, T, F], [T, F, F, E, E, T, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3167 (And.intro z_1583 (And.intro z_3176 trivial)))

theorem z_3178 : le (tf [T, F, F, E, E, E, F, T, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, T, E, T, E, F] [([T, F, F, E, E, E, F, T, E, T, T, E, F], [T, F, F, E, E, F, E, T, E, T, T, E, F]), ([T, F, F, E, E, E, F, T, T, E, E, T, F], [T, F, F, E, E, F, E, T, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1562 (And.intro z_1581 trivial))

theorem z_3179 : le (tf [T, F, E, F, E, T, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, F, E, T, E, T, E, F] [([E, F, T, F, E, T, F, E, T, E, T, E, F], [E, F, T, F, E, T, F, E, T, E, T, F, E]), ([T, F, E, F, E, E, F, T, T, E, T, E, F], [T, F, F, E, E, E, F, T, T, E, T, E, F]), ([T, F, E, F, E, T, F, E, E, T, T, E, F], [T, F, F, E, E, T, F, E, E, T, T, E, F]), ([T, F, E, F, E, T, F, E, T, E, E, T, F], [T, F, F, E, E, T, F, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3046 (And.intro z_3178 (And.intro z_1580 (And.intro z_1582 trivial))))

theorem z_3180 : le (tf [T, F, E, T, F, F, E, E, E, T, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, F, E, E, E, T, T, E, F] [([E, F, T, T, F, F, E, E, E, T, T, E, F], [F, E, T, T, F, F, E, E, E, T, T, E, F]), ([T, F, E, T, F, F, E, E, E, T, E, T, F], [T, F, E, T, F, F, E, E, E, T, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3048 (And.intro z_1629 trivial))

theorem z_3181 : le (tf [T, F, E, T, F, E, F, E, T, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, F, E, T, E, T, E, F] [([E, F, T, T, F, E, F, E, T, E, T, E, F], [E, F, T, T, F, F, E, E, T, E, T, E, F]), ([T, F, E, E, F, T, F, E, T, E, T, E, F], [T, F, E, F, E, T, F, E, T, E, T, E, F]), ([T, F, E, T, F, E, F, E, E, T, T, E, F], [T, F, E, T, F, F, E, E, E, T, T, E, F]), ([T, F, E, T, F, E, F, E, T, E, E, T, F], [T, F, E, T, F, F, E, E, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3049 (And.intro z_3179 (And.intro z_3180 (And.intro z_1630 trivial))))

theorem z_3182 : le (tf [F, E, F, E, T, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, T, F, E, F, E, E, T] [([F, E, F, E, T, T, E, F, T, F, E, E, T], [F, E, F, E, T, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_661 trivial)

theorem z_3183 : le (tf [F, E, E, F, T, T, T, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, F, E, F, E, T, E] [([F, E, E, F, T, T, E, F, T, F, E, T, E], [F, E, E, F, T, T, F, E, T, F, E, T, E]), ([F, E, E, F, T, T, T, F, E, F, E, E, T], [F, E, F, E, T, T, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_797 (And.intro z_3182 trivial))

theorem z_3184 : le (tf [F, E, T, F, E, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, T, F, E, F, E, E, T] [([F, E, E, F, T, T, T, F, E, F, E, E, T], [F, E, F, E, T, T, T, F, E, F, E, E, T]), ([F, E, T, F, E, T, E, F, T, F, E, E, T], [F, E, T, F, E, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3182 (And.intro z_669 trivial))

theorem z_3185 : le (tf [E, F, T, F, E, T, T, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, F, E, F, E, T, E] [([E, F, E, F, T, T, T, F, E, F, E, T, E], [F, E, E, F, T, T, T, F, E, F, E, T, E]), ([E, F, T, F, E, T, E, F, T, F, E, T, E], [E, F, T, F, E, T, F, E, T, F, E, T, E]), ([E, F, T, F, E, T, T, F, E, F, E, E, T], [F, E, T, F, E, T, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3183 (And.intro z_803 (And.intro z_3184 trivial)))

theorem z_3186 : le (tf [F, E, T, T, F, E, F, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, F, E, E, F, T, T, E] [([F, E, T, E, F, T, F, E, E, F, T, T, E], [F, E, T, F, E, T, F, E, E, F, T, T, E]), ([F, E, T, T, F, E, F, E, E, F, T, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_802 (And.intro z_3169 trivial))

theorem z_3187 : le (tf [F, E, T, T, F, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, F, E, T, F, E, E, T] [([F, E, T, E, F, T, F, E, T, F, E, E, T], [F, E, T, F, E, T, F, E, T, F, E, E, T]), ([F, E, T, T, F, E, F, E, E, F, T, E, T], [F, E, T, T, F, F, E, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_669 (And.intro z_3169 trivial))

theorem z_3188 : le (tf [E, F, T, T, F, E, F, E, T, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, F, E, T, F, E, T, E] [([E, F, T, E, F, T, F, E, T, F, E, T, E], [E, F, T, F, E, T, F, E, T, F, E, T, E]), ([E, F, T, T, F, E, F, E, E, F, T, T, E], [F, E, T, T, F, E, F, E, E, F, T, T, E]), ([E, F, T, T, F, E, F, E, T, F, E, E, T], [F, E, T, T, F, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_803 (And.intro z_3186 (And.intro z_3187 trivial)))

theorem z_3189 : le (tf [F, E, T, T, F, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, F, E, F, E, E, T] [([F, E, T, E, F, T, T, F, E, F, E, E, T], [F, E, T, F, E, T, T, F, E, F, E, E, T]), ([F, E, T, T, F, E, E, F, T, F, E, E, T], [F, E, T, T, F, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3184 (And.intro z_3187 trivial))

theorem z_3190 : le (tf [E, F, T, T, F, E, T, F, E, F, E, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, F, E, F, E, T, E] [([E, F, T, E, F, T, T, F, E, F, E, T, E], [E, F, T, F, E, T, T, F, E, F, E, T, E]), ([E, F, T, T, F, E, E, F, T, F, E, T, E], [E, F, T, T, F, E, F, E, T, F, E, T, E]), ([E, F, T, T, F, E, T, F, E, F, E, E, T], [F, E, T, T, F, E, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3185 (And.intro z_3188 (And.intro z_3189 trivial)))

theorem z_3191 : le (tf [T, F, F, F, E, E, E, E, T, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, F, T, T, E] [([T, F, F, F, E, E, E, E, T, F, T, E, T], [T, F, F, F, E, E, E, F, T, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1573 trivial)

theorem z_3192 : le (tf [T, F, F, E, F, E, E, T, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, F, T, T, E] [([T, F, F, E, F, E, E, E, T, F, T, T, E], [T, F, F, F, E, E, E, E, T, F, T, T, E]), ([T, F, F, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3191 (And.intro z_1567 trivial))

theorem z_3193 : le (tf [T, F, F, E, F, E, T, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, T, E, E, F, T, E, T] [([T, F, F, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, T, F, E, T, E, T]), ([T, F, F, E, F, E, T, E, E, F, E, T, T], [T, F, F, F, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1567 (And.intro z_1625 trivial))

theorem z_3194 : le (tf [T, F, F, E, E, F, T, E, E, F, T, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, F, T, T, E] [([T, F, F, E, E, F, E, T, E, F, T, T, E], [T, F, F, E, F, E, E, T, E, F, T, T, E]), ([T, F, F, E, E, F, T, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3192 (And.intro z_3193 trivial))

theorem z_3195 : le (tf [T, F, F, E, F, E, E, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, T, F, E, E, T] [([T, F, F, E, F, E, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1567 trivial)

theorem z_3196 : le (tf [T, F, F, E, E, F, T, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, T, F, E, E, T] [([T, F, F, E, E, F, E, T, T, F, E, E, T], [T, F, F, E, F, E, E, T, T, F, E, E, T]), ([T, F, F, E, E, F, T, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3195 (And.intro z_3193 trivial))

theorem z_3197 : le (tf [T, F, F, E, E, E, T, F, T, F, E, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, T, F, E, T, E] [([T, F, F, E, E, E, T, F, E, F, T, T, E], [T, F, F, E, E, F, T, E, E, F, T, T, E]), ([T, F, F, E, E, E, T, F, T, F, E, E, T], [T, F, F, E, E, F, T, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3194 (And.intro z_3196 trivial))

theorem z_3198 : le (tf [T, F, F, E, E, F, E, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, T, E, F, E, T] [([T, F, F, E, E, F, E, T, E, T, F, E, T], [T, F, F, E, F, E, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1486 trivial)

theorem z_3199 : le (tf [T, F, F, E, E, T, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, T, E, F, E, T] [([T, F, F, E, E, E, F, T, T, E, F, E, T], [T, F, F, E, E, F, E, T, T, E, F, E, T]), ([T, F, F, E, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3198 (And.intro z_1578 trivial))

theorem z_3200 : le (tf [T, F, F, E, E, T, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, E, F, T, E] [([T, F, F, E, E, E, T, F, T, E, F, T, E], [T, F, F, E, E, E, T, F, T, F, E, T, E]), ([T, F, F, E, E, T, E, F, E, T, F, T, E], [T, F, F, E, E, T, F, E, E, T, F, T, E]), ([T, F, F, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3197 (And.intro z_1579 (And.intro z_3199 trivial)))

theorem z_3201 : le (tf [T, F, F, E, E, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, T, F, E, E, F, E, T] [([T, F, F, E, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3199 trivial)

theorem z_3202 : le (tf [T, F, E, F, E, T, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, F, E, E, F, T, E] [([E, F, T, F, E, T, T, F, E, E, F, T, E], [E, F, T, F, E, T, T, F, E, F, E, T, E]), ([T, F, E, F, E, T, E, F, T, E, F, T, E], [T, F, F, E, E, T, E, F, T, E, F, T, E]), ([T, F, E, F, E, T, T, F, E, E, F, E, T], [T, F, F, E, E, T, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3185 (And.intro z_3200 (And.intro z_3201 trivial)))

theorem z_3203 : le (tf [T, F, F, E, E, E, F, T, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, T, E, F, T, E] [([T, F, F, E, E, E, F, T, E, T, F, T, E], [T, F, F, E, E, F, E, T, E, T, F, T, E]), ([T, F, F, E, E, E, F, T, T, E, F, E, T], [T, F, F, E, E, F, E, T, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1561 (And.intro z_3198 trivial))

theorem z_3204 : le (tf [T, F, E, F, E, T, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, F, E, T, E, F, T, E] [([E, F, T, F, E, T, F, E, T, E, F, T, E], [E, F, T, F, E, T, F, E, T, F, E, T, E]), ([T, F, E, F, E, E, F, T, T, E, F, T, E], [T, F, F, E, E, E, F, T, T, E, F, T, E]), ([T, F, E, F, E, T, F, E, E, T, F, T, E], [T, F, F, E, E, T, F, E, E, T, F, T, E]), ([T, F, E, F, E, T, F, E, T, E, F, E, T], [T, F, F, E, E, T, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_803 (And.intro z_3203 (And.intro z_1579 (And.intro z_3199 trivial))))

theorem z_3205 : le (tf [T, F, F, E, T, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, T, E, F, E, T] [([T, F, F, E, E, F, T, E, T, E, F, E, T], [T, F, F, E, E, F, T, E, T, F, E, E, T]), ([T, F, F, E, T, F, E, E, E, T, F, E, T], [T, F, F, E, T, F, E, E, F, T, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3196 (And.intro z_1624 trivial))

theorem z_3206 : le (tf [T, F, F, T, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, T, E, F, E, T] [([T, F, F, E, T, E, F, E, T, E, F, E, T], [T, F, F, E, T, F, E, E, T, E, F, E, T]), ([T, F, F, T, E, E, F, E, E, T, F, E, T], [T, F, F, T, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3205 (And.intro z_1628 trivial))

theorem z_3207 : le (tf [T, F, E, T, F, E, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, F, E, T, E, F, T, E] [([E, F, T, T, F, E, F, E, T, E, F, T, E], [E, F, T, T, F, E, F, E, T, F, E, T, E]), ([T, F, E, E, F, T, F, E, T, E, F, T, E], [T, F, E, F, E, T, F, E, T, E, F, T, E]), ([T, F, E, T, F, E, F, E, E, T, F, T, E], [T, F, E, T, F, F, E, E, E, T, F, T, E]), ([T, F, E, T, F, E, F, E, T, E, F, E, T], [T, F, F, T, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3188 (And.intro z_3204 (And.intro z_1629 (And.intro z_3206 trivial))))

theorem z_3208 : le (tf [T, F, F, E, F, E, E, E, T, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, F, T, E, T] [([T, F, F, E, F, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1483 trivial)

theorem z_3209 : le (tf [T, F, F, E, F, E, E, T, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, F, E, T, T] [([T, F, F, E, F, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, E, T, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1483 trivial)

theorem z_3210 : le (tf [T, F, F, E, E, F, E, T, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, F, T, E, T] [([T, F, F, E, E, F, E, E, T, F, T, E, T], [T, F, F, E, F, E, E, E, T, F, T, E, T]), ([T, F, F, E, E, F, E, T, E, F, E, T, T], [T, F, F, E, F, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3208 (And.intro z_3209 trivial))

theorem z_3211 : le (tf [T, F, F, E, F, T, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, T, E, E, E, F, E, T, T] [([T, F, F, E, F, E, T, E, E, F, E, T, T], [T, F, F, F, E, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1625 trivial)

theorem z_3212 : le (tf [T, F, F, E, E, T, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, F, T, E, T] [([T, F, F, E, E, E, F, T, E, F, T, E, T], [T, F, F, E, E, F, E, T, E, F, T, E, T]), ([T, F, F, E, E, T, F, E, E, F, E, T, T], [T, F, F, E, F, T, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3210 (And.intro z_3211 trivial))

theorem z_3213 : le (tf [T, F, F, E, E, T, E, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, F, E, E, T] [([T, F, F, E, E, E, T, F, T, F, E, E, T], [T, F, F, E, E, F, T, E, T, F, E, E, T]), ([T, F, F, E, E, T, E, F, E, F, T, E, T], [T, F, F, E, E, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3196 (And.intro z_3212 trivial))

theorem z_3214 : le (tf [T, F, E, F, E, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, F, E, F, E, E, T] [([E, F, T, F, E, T, T, F, E, F, E, E, T], [F, E, T, F, E, T, T, F, E, F, E, E, T]), ([T, F, E, F, E, T, E, F, T, F, E, E, T], [T, F, F, E, E, T, E, F, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3184 (And.intro z_3213 trivial))

theorem z_3215 : le (tf [T, F, F, E, E, E, F, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, T, F, E, E, T] [([T, F, F, E, E, E, F, T, E, F, T, E, T], [T, F, F, E, E, F, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3210 trivial)

theorem z_3216 : le (tf [T, F, E, F, E, T, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, F, E, T, F, E, E, T] [([E, F, T, F, E, T, F, E, T, F, E, E, T], [F, E, T, F, E, T, F, E, T, F, E, E, T]), ([T, F, E, F, E, E, F, T, T, F, E, E, T], [T, F, F, E, E, E, F, T, T, F, E, E, T]), ([T, F, E, F, E, T, F, E, E, F, T, E, T], [T, F, F, E, E, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_669 (And.intro z_3215 (And.intro z_3212 trivial)))

theorem z_3217 : le (tf [T, F, F, F, T, E, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, F, T, E, E, E, E, F, E, T, T] [([T, F, F, F, E, T, E, E, E, F, E, T, T], [T, F, F, F, E, T, E, E, F, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1576 trivial)

theorem z_3218 : le (tf [T, F, F, E, T, F, E, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, F, E, E, E, F, T, E, T] [([T, F, F, E, E, F, T, E, E, F, T, E, T], [T, F, F, E, F, E, T, E, E, F, T, E, T]), ([T, F, F, E, T, F, E, E, E, F, E, T, T], [T, F, F, F, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3193 (And.intro z_3217 trivial))

theorem z_3219 : le (tf [T, F, F, T, E, F, E, E, E, F, E, T, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, F, E, E, E, F, E, T, T] [([T, F, F, E, T, F, E, E, E, F, E, T, T], [T, F, F, F, T, E, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3217 trivial)

theorem z_3220 : le (tf [T, F, F, T, E, E, F, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, F, E, E, F, T, E, T] [([T, F, F, E, T, E, F, E, E, F, T, E, T], [T, F, F, E, T, F, E, E, E, F, T, E, T]), ([T, F, F, T, E, E, F, E, E, F, E, T, T], [T, F, F, T, E, F, E, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3218 (And.intro z_3219 trivial))

theorem z_3221 : le (tf [T, F, E, T, F, E, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, F, E, T, F, E, E, T] [([E, F, T, T, F, E, F, E, T, F, E, E, T], [F, E, T, T, F, E, F, E, T, F, E, E, T]), ([T, F, E, E, F, T, F, E, T, F, E, E, T], [T, F, E, F, E, T, F, E, T, F, E, E, T]), ([T, F, E, T, F, E, F, E, E, F, T, E, T], [T, F, F, T, E, E, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3187 (And.intro z_3216 (And.intro z_3220 trivial)))

theorem z_3222 : le (tf [T, F, E, T, F, E, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, F, E, F, E, E, T] [([E, F, T, T, F, E, T, F, E, F, E, E, T], [F, E, T, T, F, E, T, F, E, F, E, E, T]), ([T, F, E, E, F, T, T, F, E, F, E, E, T], [T, F, E, F, E, T, T, F, E, F, E, E, T]), ([T, F, E, T, F, E, E, F, T, F, E, E, T], [T, F, E, T, F, E, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3189 (And.intro z_3214 (And.intro z_3221 trivial)))

theorem z_3223 : le (tf [T, F, E, T, F, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, F, E, E, F, T, E] [([E, F, T, T, F, E, T, F, E, E, F, T, E], [E, F, T, T, F, E, T, F, E, F, E, T, E]), ([T, F, E, E, F, T, T, F, E, E, F, T, E], [T, F, E, F, E, T, T, F, E, E, F, T, E]), ([T, F, E, T, F, E, E, F, T, E, F, T, E], [T, F, E, T, F, E, F, E, T, E, F, T, E]), ([T, F, E, T, F, E, T, F, E, E, F, E, T], [T, F, E, T, F, E, T, F, E, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3190 (And.intro z_3202 (And.intro z_3207 (And.intro z_3222 trivial))))

theorem z_3224 : le (tf [T, F, E, T, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, F, E, E, T, E, F] [([E, F, T, T, F, E, T, F, E, E, T, E, F], [E, F, T, T, F, E, T, F, E, E, T, F, E]), ([T, F, E, E, F, T, T, F, E, E, T, E, F], [T, F, E, F, E, T, T, F, E, E, T, E, F]), ([T, F, E, T, F, E, E, F, T, E, T, E, F], [T, F, E, T, F, E, F, E, T, E, T, E, F]), ([T, F, E, T, F, E, T, F, E, E, E, T, F], [T, F, E, T, F, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3175 (And.intro z_3177 (And.intro z_3181 (And.intro z_3223 trivial))))

theorem z_3225 : le (tf [T, F, E, T, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, F, E, E, E, E, T, F] [([E, F, T, T, T, F, F, E, E, E, E, T, F], [F, E, T, T, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3162 trivial)

theorem z_3226 : le (tf [T, F, E, T, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, F, E, E, T, E, F] [([E, F, T, T, T, F, E, F, E, E, T, E, F], [E, F, T, T, T, F, F, E, E, E, T, E, F]), ([T, F, E, T, E, F, T, F, E, E, T, E, F], [T, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, F, E, T, T, F, E, F, E, E, E, T, F], [T, F, E, T, T, F, F, E, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3163 (And.intro z_3224 (And.intro z_3225 trivial)))

theorem z_3227 : le (tf [T, T, F, E, F, E, T, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, F, E, E, T, E, F] [([T, E, F, T, F, E, T, F, E, E, T, E, F], [T, F, E, T, F, E, T, F, E, E, T, E, F]), ([T, T, F, E, F, E, E, F, T, E, T, E, F], [T, T, F, F, E, E, E, F, T, E, T, E, F]), ([T, T, F, E, F, E, T, F, E, E, E, T, F], [T, T, F, F, E, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3224 (And.intro z_3065 (And.intro z_2818 trivial)))

theorem z_3228 : le (tf [T, T, F, E, T, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, F, E, E, T, E, F] [([T, E, F, T, T, F, E, F, E, E, T, E, F], [T, F, E, T, T, F, E, F, E, E, T, E, F]), ([T, T, F, E, E, F, T, F, E, E, T, E, F], [T, T, F, E, F, E, T, F, E, E, T, E, F]), ([T, T, F, E, T, F, E, F, E, E, E, T, F], [T, T, F, F, T, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3226 (And.intro z_3227 (And.intro z_2832 trivial)))

theorem z_3229 : le (tf [T, T, T, F, E, F, E, F, E, E, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, E, T, E, F] [([T, T, E, F, T, F, E, F, E, E, T, E, F], [T, T, F, E, T, F, E, F, E, E, T, E, F]), ([T, T, T, F, E, F, E, F, E, E, E, T, F], [T, T, T, F, F, E, E, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3228 (And.intro z_3105 trivial))

theorem z_3230 : le (tf [T, T, T, E, F, F, E, F, E, T, E, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, E, T, E, E, F] [([T, T, E, T, F, F, E, F, E, T, E, E, F], [T, T, F, T, E, F, E, F, E, T, E, E, F]), ([T, T, T, E, F, F, E, F, E, E, T, E, F], [T, T, T, F, E, F, E, F, E, E, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3160 (And.intro z_3229 trivial))

theorem z_3231 : le (tf [T, T, F, T, E, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, E, F, T, E, F] [([T, T, F, E, T, F, E, E, E, F, T, E, F], [T, T, F, F, T, E, E, E, E, F, T, E, F]), ([T, T, F, T, E, F, E, E, E, F, E, T, F], [T, T, F, T, F, E, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2948 (And.intro z_2854 trivial))

theorem z_3232 : le (tf [T, T, E, T, F, F, E, E, T, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, T, F, E, E, F] [([T, E, T, T, F, F, E, E, T, F, E, E, F], [T, E, T, T, F, F, E, F, T, E, E, E, F]), ([T, T, E, T, F, F, E, E, E, F, T, E, F], [T, T, F, T, E, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1874 (And.intro z_3231 trivial))

theorem z_3233 : le (tf [E, T, T, F, T, F, F, E, E, E, E, T, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, F, F, E, E, E, E, T, F] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3234 : le (tf [T, E, T, F, T, F, E, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, F, E, F, E, E, E, T, F] [([E, T, T, F, T, F, E, F, E, E, E, T, F], [E, T, T, F, T, F, F, E, E, E, E, T, F]), ([T, E, T, F, E, F, T, F, E, E, E, T, F], [T, E, T, F, F, E, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3233 (And.intro z_1422 trivial))

theorem z_3235 : le (tf [T, T, E, F, E, F, T, F, E, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, E, F, T, F, E, E, E, T, F] [([T, E, T, F, E, F, T, F, E, E, E, T, F], [T, E, T, F, F, E, T, F, E, E, E, T, F]), ([T, T, E, F, E, F, E, F, T, E, E, T, F], [T, T, E, F, F, E, E, F, T, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1422 (And.intro z_2521 trivial))

theorem z_3236 : le (tf [T, T, E, F, T, F, E, E, F, E, E, T, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, F, E, E, F, E, E, T, F] [([T, E, T, F, T, F, E, E, F, E, E, T, F], [T, E, T, F, T, F, E, F, E, E, E, T, F]), ([T, T, E, F, E, F, T, E, F, E, E, T, F], [T, T, E, F, E, F, T, F, E, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3234 (And.intro z_3235 trivial))

theorem z_3237 : le (tf [T, T, T, F, E, F, E, E, E, F, E, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, E, E, F, E, T, F] [([T, T, E, F, T, F, E, E, E, F, E, T, F], [T, T, E, F, T, F, E, E, F, E, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3236 trivial)

theorem z_3238 : le (tf [T, T, T, E, F, F, E, E, E, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, E, F, T, E, F] [([T, T, E, T, F, F, E, E, E, F, T, E, F], [T, T, F, T, E, F, E, E, E, F, T, E, F]), ([T, T, T, E, F, F, E, E, E, F, E, T, F], [T, T, T, F, E, F, E, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3231 (And.intro z_3237 trivial))

theorem z_3239 : le (tf [T, T, F, F, E, T, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, E, E, F, T, F] [([T, T, F, F, E, E, T, E, E, E, F, T, F], [T, T, F, F, E, E, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2866 trivial)

theorem z_3240 : le (tf [T, T, F, T, F, E, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, E, E, F, T, F] [([T, T, F, E, F, T, E, E, E, E, F, T, F], [T, T, F, F, E, T, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3239 trivial)

theorem z_3241 : le (tf [T, T, F, T, E, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, E, E, T, F, E, F] [([T, T, F, E, T, F, E, E, E, T, F, E, F], [T, T, F, F, T, E, E, E, E, T, F, E, F]), ([T, T, F, T, E, F, E, E, E, E, F, T, F], [T, T, F, T, F, E, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2860 (And.intro z_3240 trivial))

theorem z_3242 : le (tf [T, T, E, T, F, F, E, E, T, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, E, T, E, F, E, F] [([T, E, T, T, F, F, E, E, T, E, F, E, F], [T, E, T, T, F, F, E, E, T, F, E, E, F]), ([T, T, E, T, F, F, E, E, E, T, F, E, F], [T, T, F, T, E, F, E, E, E, T, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1896 (And.intro z_3241 trivial))

theorem z_3243 : le (tf [T, F, E, T, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, E, E, E, F, T, F] [([E, F, T, T, T, F, E, E, E, E, F, T, F], [E, F, T, T, T, F, E, E, E, F, E, T, F]), ([T, F, E, T, E, F, T, E, E, E, F, T, F], [T, F, E, T, E, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1641 (And.intro z_2342 trivial))

theorem z_3244 : le (tf [T, T, F, E, T, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, E, E, E, F, T, F] [([T, E, F, T, T, F, E, E, E, E, F, T, F], [T, F, E, T, T, F, E, E, E, E, F, T, F]), ([T, T, F, E, E, F, T, E, E, E, F, T, F], [T, T, F, E, E, F, T, E, E, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3243 (And.intro z_2551 trivial))

theorem z_3245 : le (tf [T, T, T, F, E, F, E, E, E, E, F, T, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, E, E, E, F, T, F] [([T, T, E, F, T, F, E, E, E, E, F, T, F], [T, T, F, E, T, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3244 trivial)

theorem z_3246 : le (tf [T, T, T, E, F, F, E, E, E, T, F, E, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, E, T, F, E, F] [([T, T, E, T, F, F, E, E, E, T, F, E, F], [T, T, F, T, E, F, E, E, E, T, F, E, F]), ([T, T, T, E, F, F, E, E, E, E, F, T, F], [T, T, T, F, E, F, E, E, E, E, F, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3241 (And.intro z_3245 trivial))

theorem z_3247 : le (tf [T, T, T, E, F, F, E, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, E, T, E, F, F] [([T, T, E, T, F, F, E, E, E, T, E, F, F], [T, T, F, T, E, F, E, E, E, T, E, F, F]), ([T, T, T, E, F, F, E, E, E, E, T, F, F], [T, T, T, E, F, F, E, E, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2953 (And.intro z_3238 trivial))

theorem z_3248 : le (tf [T, T, T, F, E, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, E, F, E, E, E, T, F, F] [([T, T, E, F, T, E, F, E, E, E, T, F, F], [T, T, F, E, T, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3069 trivial)

theorem z_3249 : le (tf [T, T, T, E, F, E, F, E, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, F, E, E, T, E, F, F] [([T, T, E, T, F, E, F, E, E, T, E, F, F], [T, T, E, T, F, F, E, E, E, T, E, F, F]), ([T, T, T, E, F, E, F, E, E, E, T, F, F], [T, T, T, F, E, E, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2960 (And.intro z_3248 trivial))

theorem z_3250 : le (tf [T, E, T, T, F, F, E, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, E, T, T, F, F, E, T, E, E, E, F, F] [([E, T, T, T, F, F, E, T, E, E, E, F, F], [E, T, T, T, F, F, E, T, E, E, F, E, F]), ([T, E, T, T, F, F, E, E, T, E, E, F, F], [T, E, T, T, F, F, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_2028 trivial))

theorem z_3251 : le (tf [T, T, E, T, F, E, F, T, E, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, E, F, T, E, E, E, F, F] [([T, E, T, T, F, E, F, T, E, E, E, F, F], [T, E, T, T, F, F, E, T, E, E, E, F, F]), ([T, T, E, E, F, T, F, T, E, E, E, F, F], [T, T, E, E, F, T, F, T, E, E, F, E, F]), ([T, T, E, T, F, E, F, E, T, E, E, F, F], [T, T, E, T, F, F, E, E, T, E, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3250 (And.intro z_2955 (And.intro z_2954 trivial)))

theorem z_3252 : le (tf [T, T, T, F, E, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, E, E, F, E, E, T, F, F] [([T, T, E, F, T, E, E, F, E, E, T, F, F], [T, T, E, F, T, E, E, F, E, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2534 trivial)

theorem z_3253 : le (tf [T, T, T, F, E, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, E, E, E, F, T, E, F, F] [([T, T, E, F, T, E, E, E, F, T, E, F, F], [T, T, E, F, T, E, E, F, E, T, E, F, F]), ([T, T, T, F, E, E, E, E, F, E, T, F, F], [T, T, T, F, E, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2668 (And.intro z_3252 trivial))

theorem z_3254 : le (tf [T, T, T, E, F, E, E, T, F, E, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, T, F, E, E, F, F] [([T, T, E, T, F, E, E, T, F, E, E, F, F], [T, T, E, T, F, E, F, T, E, E, E, F, F]), ([T, T, T, E, F, E, E, E, F, T, E, F, F], [T, T, T, F, E, E, E, E, F, T, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3251 (And.intro z_3253 trivial))

theorem z_3255 : le (tf [F, E, F, E, T, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, F, E, T, T, T, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3256 : le (tf [F, E, T, F, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, T, F, E, T, T, T, F, F, E, E, E] [([F, E, E, F, T, T, T, T, F, F, E, E, E], [F, E, F, E, T, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3255 trivial)

theorem z_3257 : le (tf [F, E, T, T, F, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, T, T, F, E, T, T, F, F, E, E, E] [([F, E, T, E, F, T, T, T, F, F, E, E, E], [F, E, T, F, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3256 trivial)

theorem z_3258 : le (tf [F, E, T, T, T, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, E, T, F, F, E, E, E] [([F, E, T, T, E, F, T, T, F, F, E, E, E], [F, E, T, T, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3257 trivial)

theorem z_3259 : le (tf [T, F, E, F, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, T, F, F, E, E, E] [([E, F, T, F, E, T, T, T, F, F, E, E, E], [F, E, T, F, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3256 trivial)

theorem z_3260 : le (tf [T, F, E, T, F, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, T, F, F, E, E, E] [([E, F, T, T, F, E, T, T, F, F, E, E, E], [F, E, T, T, F, E, T, T, F, F, E, E, E]), ([T, F, E, E, F, T, T, T, F, F, E, E, E], [T, F, E, F, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3257 (And.intro z_3259 trivial))

theorem z_3261 : le (tf [T, F, E, T, T, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, T, F, F, E, E, E] [([E, F, T, T, T, F, E, T, F, F, E, E, E], [F, E, T, T, T, F, E, T, F, F, E, E, E]), ([T, F, E, T, E, F, T, T, F, F, E, E, E], [T, F, E, T, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3258 (And.intro z_3260 trivial))

theorem z_3262 : le (tf [T, T, F, E, F, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, T, F, F, E, E, E] [([T, E, F, T, F, E, T, T, F, F, E, E, E], [T, F, E, T, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3260 trivial)

theorem z_3263 : le (tf [T, T, F, E, T, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, T, F, F, E, E, E] [([T, E, F, T, T, F, E, T, F, F, E, E, E], [T, F, E, T, T, F, E, T, F, F, E, E, E]), ([T, T, F, E, E, F, T, T, F, F, E, E, E], [T, T, F, E, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3261 (And.intro z_3262 trivial))

theorem z_3264 : le (tf [T, T, F, T, E, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, T, F, E, F, E, E] [([T, T, F, E, T, F, E, T, F, E, F, E, E], [T, T, F, E, T, F, E, T, F, F, E, E, E]), ([T, T, F, T, E, F, E, E, F, T, F, E, E], [T, T, F, T, F, E, E, E, F, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3263 (And.intro z_2937 trivial))

theorem z_3265 : le (tf [T, T, F, T, E, F, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, E, T, F, E, E] [([T, T, F, E, T, F, E, F, E, T, F, E, E], [T, T, F, E, T, F, F, E, E, T, F, E, E]), ([T, T, F, T, E, F, E, F, E, E, F, T, E], [T, T, F, T, F, E, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2368 (And.intro z_2936 trivial))

theorem z_3266 : le (tf [E, F, T, T, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, E, E, F, T, E] [([E, F, T, T, T, F, F, E, E, E, F, E, T], [F, E, T, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2406 trivial)

theorem z_3267 : le (tf [T, F, E, T, T, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, F, E, E, F, T, E] [([E, F, T, T, T, F, E, F, E, E, F, T, E], [E, F, T, T, T, F, F, E, E, E, F, T, E]), ([T, F, E, T, E, F, T, F, E, E, F, T, E], [T, F, E, T, F, E, T, F, E, E, F, T, E]), ([T, F, E, T, T, F, E, F, E, E, F, E, T], [T, F, E, T, T, F, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3266 (And.intro z_3223 (And.intro z_2409 trivial)))

theorem z_3268 : le (tf [T, T, F, F, F, E, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, F, E, E, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3269 : le (tf [T, T, F, F, E, F, E, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, T, F, E, T] [([T, T, F, F, E, F, E, E, E, E, F, T, T], [T, T, F, F, F, E, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3268 trivial)

theorem z_3270 : le (tf [T, T, F, F, E, E, F, E, E, T, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, F, T, E] [([T, T, F, F, E, E, F, E, E, T, F, E, T], [T, T, F, F, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3269 trivial)

theorem z_3271 : le (tf [T, T, F, F, E, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, F, E, T] [([T, T, F, F, E, E, F, E, E, T, F, E, T], [T, T, F, F, E, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3269 trivial)

theorem z_3272 : le (tf [T, T, F, F, E, E, E, F, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, F, T, E] [([T, T, F, F, E, E, E, F, E, T, F, T, E], [T, T, F, F, E, E, F, E, E, T, F, T, E]), ([T, T, F, F, E, E, E, F, T, E, F, E, T], [T, T, F, F, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3270 (And.intro z_3271 trivial))

theorem z_3273 : le (tf [T, T, F, F, E, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, F, E, T] [([T, T, F, F, E, E, E, F, T, E, F, E, T], [T, T, F, F, E, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3271 trivial)

theorem z_3274 : le (tf [T, T, F, E, F, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, F, E, E, F, T, E] [([T, E, F, T, F, E, T, F, E, E, F, T, E], [T, F, E, T, F, E, T, F, E, E, F, T, E]), ([T, T, F, E, F, E, E, F, T, E, F, T, E], [T, T, F, F, E, E, E, F, T, E, F, T, E]), ([T, T, F, E, F, E, T, F, E, E, F, E, T], [T, T, F, F, E, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3223 (And.intro z_3272 (And.intro z_3273 trivial)))

theorem z_3275 : le (tf [T, T, F, F, T, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, E, F, E, E, F, E, T] [([T, T, F, F, E, T, E, F, E, E, F, E, T], [T, T, F, F, E, T, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2430 trivial)

theorem z_3276 : le (tf [T, T, F, E, T, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, F, E, E, F, T, E] [([T, E, F, T, T, F, E, F, E, E, F, T, E], [T, F, E, T, T, F, E, F, E, E, F, T, E]), ([T, T, F, E, E, F, T, F, E, E, F, T, E], [T, T, F, E, F, E, T, F, E, E, F, T, E]), ([T, T, F, E, T, F, E, F, E, E, F, E, T], [T, T, F, F, T, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3267 (And.intro z_3274 (And.intro z_3275 trivial)))

theorem z_3277 : le (tf [T, T, T, F, F, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, F, E, E, F, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3278 : le (tf [T, T, T, F, E, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, E, F, T, E] [([T, T, E, F, T, F, E, F, E, E, F, T, E], [T, T, F, E, T, F, E, F, E, E, F, T, E]), ([T, T, T, F, E, F, E, F, E, E, F, E, T], [T, T, T, F, F, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3276 (And.intro z_3277 trivial))

theorem z_3279 : le (tf [T, T, T, E, F, F, E, F, E, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, E, T, F, E, E] [([T, T, E, T, F, F, E, F, E, T, F, E, E], [T, T, F, T, E, F, E, F, E, T, F, E, E]), ([T, T, T, E, F, F, E, F, E, E, F, T, E], [T, T, T, F, E, F, E, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3265 (And.intro z_3278 trivial))

theorem z_3280 : le (tf [T, T, T, E, F, F, E, T, F, E, F, E, E]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, T, F, E, F, E, E] [([T, T, E, T, F, F, E, T, F, E, F, E, E], [T, T, F, T, E, F, E, T, F, E, F, E, E]), ([T, T, T, E, F, F, E, E, F, T, F, E, E], [T, T, T, E, F, F, E, F, E, T, F, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3264 (And.intro z_3279 trivial))

theorem z_3281 : le (tf [F, F, E, E, T, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, F, E, E, T, T, T, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3282 : le (tf [F, E, F, T, E, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, F, T, E, T, T, T, F, F, E, E, E] [([F, E, F, E, T, T, T, T, F, F, E, E, E], [F, F, E, E, T, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3281 trivial)

theorem z_3283 : le (tf [F, E, T, E, F, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [F, E, T, E, F, T, T, T, F, F, E, E, E] [([F, E, E, T, F, T, T, T, F, F, E, E, E], [F, E, F, T, E, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3282 trivial)

theorem z_3284 : le (tf [E, F, T, T, F, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, T, T, F, E, T, T, F, F, E, E, E] [([E, F, T, E, F, T, T, T, F, F, E, E, E], [F, E, T, E, F, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3283 trivial)

theorem z_3285 : le (tf [E, F, T, T, T, F, E, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, E, T, F, F, E, E, E] [([E, F, T, T, E, F, T, T, F, F, E, E, E], [E, F, T, T, F, E, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3284 trivial)

theorem z_3286 : le (tf [T, F, E, E, F, T, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, F, E, E, F, T, T, T, F, F, E, E, E] [([E, F, T, E, F, T, T, T, F, F, E, E, E], [F, E, T, E, F, T, T, T, F, F, E, E, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3283 trivial)

theorem z_3287 : le (tf [T, T, F, F, E, E, T, T, F, F, E, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, T, F, F, E, E, E] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3288 : le (tf [T, T, F, F, E, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, T, E, F, E, T] [([T, T, F, F, E, F, E, E, E, T, F, E, T], [T, T, F, F, F, E, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2742 trivial)

theorem z_3289 : le (tf [T, T, F, F, E, E, F, E, T, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, T, E, F, T, E] [([T, T, F, F, E, E, F, E, E, T, F, T, E], [T, T, F, F, E, F, E, E, E, T, F, T, E]), ([T, T, F, F, E, E, F, E, T, E, F, E, T], [T, T, F, F, E, F, E, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2795 (And.intro z_3288 trivial))

theorem z_3290 : le (tf [T, T, F, F, E, F, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, T, E, E, E, F, E, T] [([T, T, F, F, E, F, E, T, E, E, F, E, T], [T, T, F, F, F, E, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2396 trivial)

theorem z_3291 : le (tf [T, T, F, F, E, E, T, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, F, E, E, F, T, E] [([T, T, F, F, E, E, E, F, T, E, F, T, E], [T, T, F, F, E, E, F, E, T, E, F, T, E]), ([T, T, F, F, E, E, T, F, E, E, F, E, T], [T, T, F, F, E, F, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3289 (And.intro z_3290 trivial))

theorem z_3292 : le (tf [T, T, F, F, E, E, T, E, F, T, F, E, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, T, E, F, T, F, E, E] [([T, T, F, F, E, E, E, T, F, T, F, E, E], [T, T, F, F, E, E, F, T, E, T, F, E, E]), ([T, T, F, F, E, E, T, E, F, E, F, T, E], [T, T, F, F, E, E, T, F, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2417 (And.intro z_3291 trivial))

theorem z_3293 : le (tf [T, T, F, F, E, T, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, F, E, E, F, E, T] [([T, T, F, F, E, E, T, F, E, E, F, E, T], [T, T, F, F, E, F, T, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3290 trivial)

theorem z_3294 : le (tf [T, T, F, F, E, T, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, F, E, T, E, E, F, E, F, T, E] [([T, T, F, F, E, E, T, E, F, E, F, T, E], [T, T, F, F, E, E, T, F, E, E, F, T, E]), ([T, T, F, F, E, T, E, E, F, E, F, E, T], [T, T, F, F, E, T, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3291 (And.intro z_3293 trivial))

theorem z_3295 : le (tf [T, T, F, T, F, E, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, F, E, E, F, E, T] [([T, T, F, E, F, T, E, F, E, E, F, E, T], [T, T, F, F, E, T, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3293 trivial)

theorem z_3296 : le (tf [T, T, F, T, F, E, E, E, F, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, F, E, E, E, F, E, F, T, E] [([T, T, F, E, F, T, E, E, F, E, F, T, E], [T, T, F, F, E, T, E, E, F, E, F, T, E]), ([T, T, F, T, F, E, E, E, F, E, F, E, T], [T, T, F, T, F, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3294 (And.intro z_3295 trivial))

theorem z_3297 : le (tf [E, F, T, T, T, F, F, E, E, T, F, E, E]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, E, T, F, E, E] [([E, F, T, T, T, F, F, E, E, E, F, T, E], [F, E, T, T, T, F, F, E, E, E, F, T, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3118 trivial)

theorem z_3298 : le (tf [T, T, F, F, T, E, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, T, E, F, E, E, E, F, E, T] [([T, T, F, F, E, T, F, E, E, E, F, E, T], [T, T, F, F, F, T, E, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2756 trivial)

theorem z_3299 : le (tf [T, T, F, E, T, F, F, E, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, F, E, E, E, F, T, E] [([T, E, F, T, T, F, F, E, E, E, F, T, E], [T, F, E, T, T, F, F, E, E, E, F, T, E]), ([T, T, F, E, T, F, F, E, E, E, F, E, T], [T, T, F, F, T, E, F, E, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3120 (And.intro z_3298 trivial))

theorem z_3300 : le (tf [T, T, F, T, E, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, E, E, F, T, E] [([T, T, F, E, T, F, E, F, E, E, F, T, E], [T, T, F, E, T, F, F, E, E, E, F, T, E]), ([T, T, F, T, E, F, E, F, E, E, F, E, T], [T, T, F, T, F, E, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3299 (And.intro z_3295 trivial))

theorem z_3301 : le (tf [E, F, T, T, T, F, F, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, T, F, F, E, E, E, F, E, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3302 : le (tf [F, E, T, T, F, F, E, F, E, E, E, T, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, F, E, E, E, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3303 : le (tf [F, E, T, T, F, F, E, E, F, E, T, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, F, E, T, E, T] [([F, E, T, T, F, F, E, E, F, E, E, T, T], [F, E, T, T, F, F, E, F, E, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3302 trivial)

theorem z_3304 : le (tf [F, E, T, T, F, F, E, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, E, T, F, E, E, T] [([F, E, T, T, F, F, E, E, E, F, T, E, T], [F, E, T, T, F, F, E, E, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3303 trivial)

theorem z_3305 : le (tf [F, E, T, T, F, F, E, T, E, E, F, E, T]) zero :=
  le_zero_of_pairs [F, E, T, T, F, F, E, T, E, E, F, E, T] [([F, E, T, T, F, F, E, E, T, E, F, E, T], [F, E, T, T, F, F, E, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3304 trivial)

theorem z_3306 : le (tf [E, F, T, T, F, F, T, E, E, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, F, T, E, E, E, F, E, T] [([E, F, T, T, F, F, E, T, E, E, F, E, T], [F, E, T, T, F, F, E, T, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3305 trivial)

theorem z_3307 : le (tf [F, F, E, E, E, T, F, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, F, E, E, E, T, F, T, T, F, E, E, T] [([F, F, E, E, E, T, F, T, E, F, T, E, T], [F, F, E, E, E, T, F, T, F, E, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1171 trivial)

theorem z_3308 : le (tf [F, E, F, E, T, E, F, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, F, E, T, E, F, T, T, F, E, E, T] [([F, E, F, E, E, T, F, T, T, F, E, E, T], [F, F, E, E, E, T, F, T, T, F, E, E, T]), ([F, E, F, E, T, E, F, T, E, F, T, E, T], [F, F, E, E, T, E, F, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3307 (And.intro z_1174 trivial))

theorem z_3309 : le (tf [F, E, E, F, T, T, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, F, E, T, F, E, E, T] [([F, E, E, F, T, E, F, T, T, F, E, E, T], [F, E, F, E, T, E, F, T, T, F, E, E, T]), ([F, E, E, F, T, T, F, E, E, F, T, E, T], [F, E, F, E, T, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3308 (And.intro z_1176 trivial))

theorem z_3310 : le (tf [F, E, E, F, T, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, E, F, T, T, T, F, E, F, E, E, T] [([F, E, E, F, T, T, E, F, T, F, E, E, T], [F, E, E, F, T, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3309 trivial)

theorem z_3311 : le (tf [F, E, T, F, E, E, F, T, T, F, E, E, T]) zero :=
  le_zero_of_pairs [F, E, T, F, E, E, F, T, T, F, E, E, T] [([F, E, E, F, T, E, F, T, T, F, E, E, T], [F, E, F, E, T, E, F, T, T, F, E, E, T]), ([F, E, T, F, E, E, F, T, E, F, T, E, T], [F, E, T, F, E, F, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3308 (And.intro z_1181 trivial))

theorem z_3312 : le (tf [E, F, T, F, E, T, F, E, T, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, F, E, T, F, E, E, T] [([E, F, E, F, T, T, F, E, T, F, E, E, T], [F, E, E, F, T, T, F, E, T, F, E, E, T]), ([E, F, T, F, E, E, F, T, T, F, E, E, T], [F, E, T, F, E, E, F, T, T, F, E, E, T]), ([E, F, T, F, E, T, F, E, E, F, T, E, T], [F, E, T, F, E, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3309 (And.intro z_3311 (And.intro z_1197 trivial)))

theorem z_3313 : le (tf [E, F, T, F, E, T, T, F, E, F, E, E, T]) zero :=
  le_zero_of_pairs [E, F, T, F, E, T, T, F, E, F, E, E, T] [([E, F, E, F, T, T, T, F, E, F, E, E, T], [F, E, E, F, T, T, T, F, E, F, E, E, T]), ([E, F, T, F, E, T, E, F, T, F, E, E, T], [E, F, T, F, E, T, F, E, T, F, E, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3310 (And.intro z_3312 trivial))

theorem z_3314 : le (tf [T, F, F, F, E, E, E, E, T, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, F, E, E, E, E, T, F, T, E, T] [([T, F, F, F, E, E, E, E, T, F, E, T, T], [T, F, F, F, E, E, E, F, T, E, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1393 trivial)

theorem z_3315 : le (tf [T, F, F, E, F, E, E, T, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, T, E, F, T, E, T] [([T, F, F, E, F, E, E, E, T, F, T, E, T], [T, F, F, F, E, E, E, E, T, F, T, E, T]), ([T, F, F, E, F, E, E, T, E, F, E, T, T], [T, F, F, F, E, E, E, T, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3314 (And.intro z_1394 trivial))

theorem z_3316 : le (tf [T, F, F, E, E, F, T, E, E, F, T, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, T, E, E, F, T, E, T] [([T, F, F, E, E, F, E, T, E, F, T, E, T], [T, F, F, E, F, E, E, T, E, F, T, E, T]), ([T, F, F, E, E, F, T, E, E, F, E, T, T], [T, F, F, E, F, E, T, E, E, F, E, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3315 (And.intro z_1395 trivial))

theorem z_3317 : le (tf [T, F, F, E, E, E, T, F, T, F, E, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, T, F, T, F, E, E, T] [([T, F, F, E, E, E, T, F, E, F, T, E, T], [T, F, F, E, E, F, T, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3316 trivial)

theorem z_3318 : le (tf [T, F, F, E, F, E, E, E, T, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, F, E, E, E, T, T, F, E, T] [([T, F, F, E, F, E, E, E, T, E, F, T, T], [T, F, F, F, E, E, E, E, T, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2510 trivial)

theorem z_3319 : le (tf [T, F, F, E, E, F, E, T, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, T, F, E, T] [([T, F, F, E, E, F, E, E, T, T, F, E, T], [T, F, F, E, F, E, E, E, T, T, F, E, T]), ([T, F, F, E, E, F, E, T, E, E, F, T, T], [T, F, F, E, F, E, E, T, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3318 (And.intro z_2511 trivial))

theorem z_3320 : le (tf [T, F, F, E, E, T, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, F, E, T] [([T, F, F, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, F, E, T, E, T, F, E, T]), ([T, F, F, E, E, T, F, E, E, E, F, T, T], [T, F, F, E, F, T, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3319 (And.intro z_1399 trivial))

theorem z_3321 : le (tf [T, F, F, E, E, T, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, E, F, E, T] [([T, F, F, E, E, E, T, F, T, E, F, E, T], [T, F, F, E, E, E, T, F, T, F, E, E, T]), ([T, F, F, E, E, T, E, F, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3317 (And.intro z_3320 trivial))

theorem z_3322 : le (tf [T, F, E, F, E, T, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, F, E, E, F, E, T] [([E, F, T, F, E, T, T, F, E, E, F, E, T], [E, F, T, F, E, T, T, F, E, F, E, E, T]), ([T, F, E, F, E, T, E, F, T, E, F, E, T], [T, F, F, E, E, T, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3313 (And.intro z_3321 trivial))

theorem z_3323 : le (tf [E, F, T, T, F, F, E, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [E, F, T, T, F, F, E, E, T, E, F, E, T] [([E, F, T, T, F, F, E, E, E, T, F, E, T], [F, E, T, T, F, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1390 trivial)

theorem z_3324 : le (tf [T, F, F, E, E, E, F, T, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, E, F, T, T, E, F, E, T] [([T, F, F, E, E, E, F, T, E, T, F, E, T], [T, F, F, E, E, F, E, T, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3319 trivial)

theorem z_3325 : le (tf [T, F, E, F, E, T, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, F, E, T, E, F, E, T] [([E, F, T, F, E, T, F, E, T, E, F, E, T], [E, F, T, F, E, T, F, E, T, F, E, E, T]), ([T, F, E, F, E, E, F, T, T, E, F, E, T], [T, F, F, E, E, E, F, T, T, E, F, E, T]), ([T, F, E, F, E, T, F, E, E, T, F, E, T], [T, F, F, E, E, T, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3312 (And.intro z_3324 (And.intro z_3320 trivial)))

theorem z_3326 : le (tf [T, F, E, T, F, E, F, E, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, F, E, T, E, F, E, T] [([E, F, T, T, F, E, F, E, T, E, F, E, T], [E, F, T, T, F, F, E, E, T, E, F, E, T]), ([T, F, E, E, F, T, F, E, T, E, F, E, T], [T, F, E, F, E, T, F, E, T, E, F, E, T]), ([T, F, E, T, F, E, F, E, E, T, F, E, T], [T, F, E, T, F, F, E, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3323 (And.intro z_3325 (And.intro z_1398 trivial)))

theorem z_3327 : le (tf [T, F, E, T, F, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, F, E, E, F, E, T] [([E, F, T, T, F, E, T, F, E, E, F, E, T], [E, F, T, T, F, F, T, E, E, E, F, E, T]), ([T, F, E, E, F, T, T, F, E, E, F, E, T], [T, F, E, F, E, T, T, F, E, E, F, E, T]), ([T, F, E, T, F, E, E, F, T, E, F, E, T], [T, F, E, T, F, E, F, E, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3306 (And.intro z_3322 (And.intro z_3326 trivial)))

theorem z_3328 : le (tf [T, F, E, T, T, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, F, E, E, F, E, T] [([E, F, T, T, T, F, E, F, E, E, F, E, T], [E, F, T, T, T, F, F, E, E, E, F, E, T]), ([T, F, E, T, E, F, T, F, E, E, F, E, T], [T, F, E, T, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3301 (And.intro z_3327 trivial))

theorem z_3329 : le (tf [T, T, F, F, E, F, E, E, E, E, F, T, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, F, E, E, E, E, F, T, T] [] (by decide +kernel) (by decide +kernel)
    trivial

theorem z_3330 : le (tf [T, T, F, F, E, E, F, E, E, T, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, F, E, E, T, F, E, T] [([T, T, F, F, E, E, F, E, E, E, F, T, T], [T, T, F, F, E, F, E, E, E, E, F, T, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3329 trivial)

theorem z_3331 : le (tf [T, T, F, F, E, E, E, F, T, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, F, E, T] [([T, T, F, F, E, E, E, F, E, T, F, E, T], [T, T, F, F, E, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3330 trivial)

theorem z_3332 : le (tf [T, T, F, E, F, E, T, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, F, E, E, F, E, T] [([T, E, F, T, F, E, T, F, E, E, F, E, T], [T, F, E, T, F, E, T, F, E, E, F, E, T]), ([T, T, F, E, F, E, E, F, T, E, F, E, T], [T, T, F, F, E, E, E, F, T, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3327 (And.intro z_3331 trivial))

theorem z_3333 : le (tf [T, T, F, E, T, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, F, E, E, F, E, T] [([T, E, F, T, T, F, E, F, E, E, F, E, T], [T, F, E, T, T, F, E, F, E, E, F, E, T]), ([T, T, F, E, E, F, T, F, E, E, F, E, T], [T, T, F, E, F, E, T, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3328 (And.intro z_3332 trivial))

theorem z_3334 : le (tf [T, T, T, F, E, F, E, F, E, E, F, E, T]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, E, F, E, T] [([T, T, E, F, T, F, E, F, E, E, F, E, T], [T, T, F, E, T, F, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3333 trivial)

theorem z_3335 : le (tf [T, T, T, E, F, F, E, F, E, E, F, T, E]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, E, E, F, T, E] [([T, T, E, T, F, F, E, F, E, E, F, T, E], [T, T, F, T, E, F, E, F, E, E, F, T, E]), ([T, T, T, E, F, F, E, F, E, E, F, E, T], [T, T, T, F, E, F, E, F, E, E, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3300 (And.intro z_3334 trivial))

theorem z_3336 : le (tf [T, T, F, T, E, F, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, F, T, E, F, E, F, E, E, T, F, E] [([T, T, F, E, T, F, E, F, E, E, T, F, E], [T, T, F, E, T, F, F, E, E, E, T, F, E]), ([T, T, F, T, E, F, E, F, E, E, E, F, T], [T, T, F, T, F, E, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3156 (And.intro z_2789 trivial))

theorem z_3337 : le (tf [T, T, E, T, F, F, E, F, E, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, F, E, T, E, F, E] [([T, E, T, T, F, F, E, F, E, T, E, F, E], [T, E, T, T, F, F, E, F, E, T, F, E, E]), ([T, T, E, T, F, F, E, F, E, E, T, F, E], [T, T, F, T, E, F, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1861 (And.intro z_3336 trivial))

theorem z_3338 : le (tf [T, T, E, T, F, F, E, T, F, E, E, F, E]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, T, F, E, E, F, E] [([T, E, T, T, F, F, E, T, F, E, E, F, E], [T, E, T, T, F, F, E, T, F, E, F, E, E]), ([T, T, E, T, F, F, E, E, F, T, E, F, E], [T, T, E, T, F, F, E, F, E, T, E, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2012 (And.intro z_3337 trivial))

theorem z_3339 : le (tf [F, E, T, T, T, F, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [F, E, T, T, T, F, E, F, E, E, E, F, T] [([F, E, T, T, E, F, T, F, E, E, E, F, T], [F, E, T, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3174 trivial)

theorem z_3340 : le (tf [T, F, F, E, E, F, E, T, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, F, E, T, E, T, E, F, T] [([T, F, F, E, E, F, E, E, T, T, E, F, T], [T, F, F, E, E, F, E, E, T, T, F, E, T]), ([T, F, F, E, E, F, E, T, E, E, T, F, T], [T, F, F, E, E, F, E, T, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1480 (And.intro z_3210 trivial))

theorem z_3341 : le (tf [T, F, F, E, E, T, F, E, E, T, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, F, E, E, T, E, F, T] [([T, F, F, E, E, E, F, T, E, T, E, F, T], [T, F, F, E, E, F, E, T, E, T, E, F, T]), ([T, F, F, E, E, T, F, E, E, E, T, F, T], [T, F, F, E, E, T, F, E, E, F, T, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3340 (And.intro z_3212 trivial))

theorem z_3342 : le (tf [T, F, F, E, E, T, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, E, T, E, F, T, E, E, F, T] [([T, F, F, E, E, E, T, F, T, E, E, F, T], [T, F, F, E, E, F, T, E, T, E, E, F, T]), ([T, F, F, E, E, T, E, F, E, T, E, F, T], [T, F, F, E, E, T, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1557 (And.intro z_3341 trivial))

theorem z_3343 : le (tf [T, F, E, F, E, T, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, F, E, T, T, F, E, E, E, F, T] [([E, F, T, F, E, T, T, F, E, E, E, F, T], [F, E, T, F, E, T, T, F, E, E, E, F, T]), ([T, F, E, F, E, T, E, F, T, E, E, F, T], [T, F, F, E, E, T, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3166 (And.intro z_3342 trivial))

theorem z_3344 : le (tf [T, F, F, E, T, E, F, E, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, E, T, E, F, E, T, E, E, F, T] [([T, F, F, E, E, T, F, E, T, E, E, F, T], [T, F, F, E, E, T, F, E, T, E, F, E, T]), ([T, F, F, E, T, E, F, E, E, T, E, F, T], [T, F, F, E, T, E, F, E, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3199 (And.intro z_1592 trivial))

theorem z_3345 : le (tf [T, F, F, T, E, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, F, T, E, E, E, F, T, E, E, F, T] [([T, F, F, E, T, E, E, F, T, E, E, F, T], [T, F, F, E, T, E, F, E, T, E, E, F, T]), ([T, F, F, T, E, E, E, F, E, T, E, F, T], [T, F, F, T, E, E, E, F, E, T, F, E, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3344 (And.intro z_3058 trivial))

theorem z_3346 : le (tf [T, F, E, T, F, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, T, F, E, E, E, F, T] [([E, F, T, T, F, E, T, F, E, E, E, F, T], [F, E, T, T, F, E, T, F, E, E, E, F, T]), ([T, F, E, E, F, T, T, F, E, E, E, F, T], [T, F, E, F, E, T, T, F, E, E, E, F, T]), ([T, F, E, T, F, E, E, F, T, E, E, F, T], [T, F, F, T, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3174 (And.intro z_3343 (And.intro z_3345 trivial)))

theorem z_3347 : le (tf [T, F, E, T, T, F, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, F, E, T, T, F, E, F, E, E, E, F, T] [([E, F, T, T, T, F, E, F, E, E, E, F, T], [F, E, T, T, T, F, E, F, E, E, E, F, T]), ([T, F, E, T, E, F, T, F, E, E, E, F, T], [T, F, E, T, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3339 (And.intro z_3346 trivial))

theorem z_3348 : le (tf [T, T, F, F, E, E, E, F, T, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, F, E, E, E, F, T, E, E, F, T] [([T, T, F, F, E, E, E, F, E, T, E, F, T], [T, T, F, F, E, E, F, E, E, T, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2810 trivial)

theorem z_3349 : le (tf [T, T, F, E, F, E, T, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, T, F, E, E, E, F, T] [([T, E, F, T, F, E, T, F, E, E, E, F, T], [T, F, E, T, F, E, T, F, E, E, E, F, T]), ([T, T, F, E, F, E, E, F, T, E, E, F, T], [T, T, F, F, E, E, E, F, T, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3346 (And.intro z_3348 trivial))

theorem z_3350 : le (tf [T, T, F, E, T, F, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, F, E, T, F, E, F, E, E, E, F, T] [([T, E, F, T, T, F, E, F, E, E, E, F, T], [T, F, E, T, T, F, E, F, E, E, E, F, T]), ([T, T, F, E, E, F, T, F, E, E, E, F, T], [T, T, F, E, F, E, T, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3347 (And.intro z_3349 trivial))

theorem z_3351 : le (tf [T, T, T, F, E, F, E, F, E, E, E, F, T]) zero :=
  le_zero_of_pairs [T, T, T, F, E, F, E, F, E, E, E, F, T] [([T, T, E, F, T, F, E, F, E, E, E, F, T], [T, T, F, E, T, F, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3350 trivial)

theorem z_3352 : le (tf [T, T, T, E, F, F, E, F, E, E, T, F, E]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, F, E, E, T, F, E] [([T, T, E, T, F, F, E, F, E, E, T, F, E], [T, T, F, T, E, F, E, F, E, E, T, F, E]), ([T, T, T, E, F, F, E, F, E, E, E, F, T], [T, T, T, F, E, F, E, F, E, E, E, F, T])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3336 (And.intro z_3351 trivial))

theorem z_3353 : le (tf [T, T, T, E, F, F, E, E, F, T, E, F, E]) zero :=
  le_zero_of_pairs [T, T, T, E, F, F, E, E, F, T, E, F, E] [([T, T, E, T, F, F, E, E, F, T, E, F, E], [T, T, E, T, F, F, E, F, E, T, E, F, E]), ([T, T, T, E, F, F, E, E, F, E, T, F, E], [T, T, T, E, F, F, E, F, E, E, T, F, E])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3337 (And.intro z_3352 trivial))

theorem z_3354 : le (tf [T, T, E, T, F, F, E, T, F, E, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, T, F, E, E, E, F] [([T, E, T, T, F, F, E, T, F, E, E, E, F], [T, E, T, T, F, F, E, T, F, E, E, F, E]), ([T, T, E, T, F, F, E, E, F, T, E, E, F], [T, T, F, T, E, F, E, E, F, T, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3108 (And.intro z_3142 trivial))

theorem z_3355 : le (tf [T, T, E, T, F, F, E, T, E, F, E, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, T, E, F, E, E, F] [([T, E, T, T, F, F, E, T, E, F, E, E, F], [T, E, T, T, F, F, E, T, F, E, E, E, F]), ([T, T, E, T, F, F, E, E, T, F, E, E, F], [T, T, F, T, E, F, E, E, T, F, E, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1882 (And.intro z_3130 trivial))

theorem z_3356 : le (tf [T, T, E, T, F, F, E, T, E, E, F, E, F]) zero :=
  le_zero_of_pairs [T, T, E, T, F, F, E, T, E, E, F, E, F] [([T, E, T, T, F, F, E, T, E, E, F, E, F], [T, E, T, T, F, F, E, T, E, F, E, E, F]), ([T, T, E, T, F, F, E, E, T, E, F, E, F], [T, T, F, T, E, F, E, E, T, E, F, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1888 (And.intro z_3141 trivial))

theorem z_3357 : le (tf [E, F, T, T, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, F, T, T, T, E, E, F, E, E, T, F, F] [([E, F, T, T, E, T, E, F, E, E, T, F, F], [E, F, T, T, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3020 trivial)

theorem z_3358 : le (tf [T, F, E, T, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, T, E, E, E, F, E, T, F, F] [([E, F, T, T, T, E, E, E, F, E, T, F, F], [E, F, T, T, T, E, E, F, E, E, T, F, F]), ([T, F, E, T, E, T, E, E, F, E, T, F, F], [T, F, E, T, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3357 (And.intro z_3028 trivial))

theorem z_3359 : le (tf [T, F, E, T, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, F, E, T, F, E, E, T, E, E, T, F, F] [([E, F, T, T, F, E, E, T, E, E, T, F, F], [E, F, T, T, F, E, E, T, E, F, T, E, F]), ([T, F, E, E, F, T, E, T, E, E, T, F, F], [T, F, E, E, F, T, E, T, E, F, T, E, F]), ([T, F, E, T, F, E, E, E, T, E, T, F, F], [T, F, E, T, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1547 (And.intro z_1501 (And.intro z_1601 trivial)))

theorem z_3360 : le (tf [T, T, F, E, F, E, E, E, T, F, T, E, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, E, T, F, T, E, F] [([T, E, F, T, F, E, E, E, T, F, T, E, F], [T, F, E, T, F, E, E, E, T, F, T, E, F]), ([T, T, F, E, F, E, E, E, T, F, E, T, F], [T, T, F, F, E, E, E, E, T, F, E, T, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_1601 (And.intro z_2549 trivial))

theorem z_3361 : le (tf [T, T, F, E, F, E, E, T, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, F, E, E, T, E, E, T, F, F] [([T, E, F, T, F, E, E, T, E, E, T, F, F], [T, F, E, T, F, E, E, T, E, E, T, F, F]), ([T, T, F, E, F, E, E, E, T, E, T, F, F], [T, T, F, E, F, E, E, E, T, F, T, E, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3359 (And.intro z_3360 trivial))

theorem z_3362 : le (tf [T, T, F, E, E, F, T, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, F, T, E, E, E, T, F, F] [([T, E, F, T, E, F, T, E, E, E, T, F, F], [T, F, E, T, E, F, T, E, E, E, T, F, F]), ([T, T, F, E, E, F, E, T, E, E, T, F, F], [T, T, F, E, F, E, E, T, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3027 (And.intro z_3361 trivial))

theorem z_3363 : le (tf [T, T, F, E, E, T, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, E, T, E, F, E, E, T, F, F] [([T, E, F, T, E, T, E, F, E, E, T, F, F], [T, F, E, T, E, T, E, F, E, E, T, F, F]), ([T, T, F, E, E, E, T, F, E, E, T, F, F], [T, T, F, E, E, F, T, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3028 (And.intro z_3362 trivial))

theorem z_3364 : le (tf [T, T, F, E, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, E, T, E, E, E, F, E, T, F, F] [([T, E, F, T, T, E, E, E, F, E, T, F, F], [T, F, E, T, T, E, E, E, F, E, T, F, F]), ([T, T, F, E, E, T, E, E, F, E, T, F, F], [T, T, F, E, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3358 (And.intro z_3363 trivial))

theorem z_3365 : le (tf [T, T, T, F, E, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, E, E, E, F, E, T, F, F] [([T, T, E, F, T, E, E, E, F, E, T, F, F], [T, T, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3364 trivial)

theorem z_3366 : le (tf [T, T, T, E, F, E, E, E, F, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, E, F, T, E, F, F] [([T, T, E, T, F, E, E, E, F, T, E, F, F], [T, T, E, T, F, E, E, F, E, T, E, F, F]), ([T, T, T, E, F, E, E, E, F, E, T, F, F], [T, T, T, F, E, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3071 (And.intro z_3365 trivial))

theorem z_3367 : le (tf [E, T, T, F, T, E, F, E, E, E, T, F, F]) zero :=
  le_zero_of_pairs [E, T, T, F, T, E, F, E, E, E, T, F, F] [([E, T, T, F, E, T, F, E, E, E, T, F, F], [E, T, T, F, F, T, E, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2961 trivial)

theorem z_3368 : le (tf [T, E, T, F, T, E, E, F, E, E, T, F, F]) zero :=
  le_zero_of_pairs [T, E, T, F, T, E, E, F, E, E, T, F, F] [([E, T, T, F, T, E, E, F, E, E, T, F, F], [E, T, T, F, T, E, F, E, E, E, T, F, F]), ([T, E, T, F, E, T, E, F, E, E, T, F, F], [T, E, T, F, E, T, F, E, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3367 (And.intro z_2980 trivial))

theorem z_3369 : le (tf [T, T, E, F, T, E, E, E, F, E, T, F, F]) zero :=
  le_zero_of_pairs [T, T, E, F, T, E, E, E, F, E, T, F, F] [([T, E, T, F, T, E, E, E, F, E, T, F, F], [T, E, T, F, T, E, E, F, E, E, T, F, F]), ([T, T, E, F, E, T, E, E, F, E, T, F, F], [T, T, E, F, E, T, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3368 (And.intro z_2981 trivial))

theorem z_3370 : le (tf [T, T, T, F, E, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, F, E, E, E, E, E, F, T, F, F] [([T, T, E, F, T, E, E, E, E, F, T, F, F], [T, T, E, F, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3369 trivial)

theorem z_3371 : le (tf [T, T, T, E, F, E, E, E, T, F, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, E, T, F, E, F, F] [([T, T, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, T, F, E, E, F, T, E, E, F, F]), ([T, T, T, E, F, E, E, E, E, F, T, F, F], [T, T, T, F, E, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2881 (And.intro z_3370 trivial))

theorem z_3372 : le (tf [T, T, T, E, F, E, E, T, E, E, F, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, T, E, E, F, F, F] [([T, T, E, T, F, E, E, T, E, E, F, F, F], [T, T, E, T, F, E, E, T, E, F, E, F, F]), ([T, T, T, E, F, E, E, E, T, E, F, F, F], [T, T, T, E, F, E, E, E, T, F, E, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2985 (And.intro z_3371 trivial))

theorem z_3373 : le (tf [T, T, T, E, F, E, E, F, E, T, E, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, F, E, T, E, F, F] [([T, T, E, T, F, E, E, F, E, T, E, F, F], [T, T, E, T, F, E, F, E, E, T, E, F, F]), ([T, T, T, E, F, E, E, F, E, E, T, F, F], [T, T, T, F, E, E, E, F, E, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_2880 (And.intro z_3252 trivial))

theorem z_3374 : le (tf [T, T, F, T, E, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, F, T, E, E, E, E, E, F, T, F, F] [([T, T, F, E, T, E, E, E, E, F, T, F, F], [T, T, F, E, T, E, E, E, F, E, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3364 trivial)

theorem z_3375 : le (tf [T, T, T, E, F, E, E, E, E, F, T, F, F]) zero :=
  le_zero_of_pairs [T, T, T, E, F, E, E, E, E, F, T, F, F] [([T, T, E, T, F, E, E, E, E, F, T, F, F], [T, T, F, T, E, E, E, E, E, F, T, F, F])] (by decide +kernel) (by decide +kernel)
    (And.intro z_3374 trivial)

theorem n_0 : UpperZero (tf [T, E, T, F, T, E, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, T, F, T, E, T, F, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_957)) [[E, T, T, F, T, E, T, F, F, E, E, F, E], [T, E, T, F, E, T, T, F, F, E, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_961 (And.intro z_963 trivial))
    trivial

theorem n_1 : UpperZero (tf [T, E, T, F, T, E, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, T, F, F, E, E, E, F] (lfZero_of_reply [T, E, T, F, T, E, T, F, F, E, E, E, F] [T, E, T, F, T, E, T, F, F, E, E, F, E] (by decide +kernel) n_0) [[E, T, T, F, T, E, T, F, F, E, E, E, F], [T, E, T, F, E, T, T, F, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_967 (And.intro z_969 trivial))
    trivial

theorem n_2 : UpperZero (tf [T, E, T, F, T, E, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, T, F, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, T, E, T, F, E, F, E, E, F] [T, E, T, F, T, E, T, F, F, E, E, E, F] (by decide +kernel) n_1) [[E, T, T, F, T, E, T, F, E, F, E, E, F], [T, E, T, F, E, T, T, F, E, F, E, E, F], [T, E, T, F, T, E, E, F, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1348 (And.intro z_1426 (And.intro z_1430 trivial)))
    trivial

theorem n_3 : UpperZero (tf [T, F, T, E, E, T, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, F, T, E, E, T, T, F, F, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1449)) [[T, F, E, T, E, T, T, F, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1454 trivial)
    trivial

theorem n_4 : UpperZero (tf [T, E, T, F, E, T, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, T, F, F, E, E, E, F] (lfZero_of_reply [T, E, T, F, E, T, T, F, F, E, E, E, F] [T, F, T, E, E, T, T, F, F, E, E, E, F] (by decide +kernel) n_3) [[E, T, T, F, E, T, T, F, F, E, E, E, F], [T, E, E, F, T, T, T, F, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_972 (And.intro z_1349 trivial))
    trivial

theorem n_5 : UpperZero (tf [T, E, T, F, E, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1425)) [[E, T, T, F, E, T, F, E, T, F, E, E, F], [T, E, E, F, T, T, F, E, T, F, E, E, F], [T, E, T, F, E, E, F, T, T, F, E, E, F], [T, E, T, F, E, T, F, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1438 (And.intro z_1537 (And.intro z_1609 (And.intro z_1635 trivial))))
    trivial

theorem n_6 : UpperZero (tf [T, E, T, F, E, T, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, T, F, E, F, E, E, F] (lfZero_of_reply [T, E, T, F, E, T, T, F, E, F, E, E, F] [T, E, T, F, E, T, T, F, F, E, E, E, F] (by decide +kernel) n_4) [[E, T, T, F, E, T, T, F, E, F, E, E, F], [T, E, E, F, T, T, T, F, E, F, E, E, F]] [([T, E, T, F, E, T, E, F, T, F, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1439 (And.intro z_1538 trivial))
    (And.intro n_5 trivial)

theorem n_7 : UpperZero (tf [T, E, T, F, T, E, E, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, F, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1430)) [[E, T, T, F, T, E, E, F, T, F, E, E, F], [T, E, T, F, T, E, E, F, E, F, T, E, F]] [([T, E, T, F, E, T, E, F, T, F, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1637 (And.intro z_1644 trivial))
    (And.intro n_5 trivial)

theorem n_8 : UpperZero (tf [T, E, T, F, T, E, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, T, F, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, T, F, E, E, F, E, F] [T, E, T, F, T, E, T, F, E, F, E, E, F] (by decide +kernel) n_2) [[E, T, T, F, T, E, T, F, E, E, F, E, F]] [([T, E, T, F, E, T, T, F, E, E, F, E, F], [T, E, T, F, E, T, T, F, E, F, E, E, F]), ([T, E, T, F, T, E, E, F, T, E, F, E, F], [T, E, T, F, T, E, E, F, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1443 trivial)
    (And.intro n_6 (And.intro n_7 trivial))

theorem n_9 : UpperZero (tf [T, E, T, F, T, E, T, E, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, T, E, F, E, F, E, F] (lfZero_of_reply [T, E, T, F, T, E, T, E, F, E, F, E, F] [T, E, T, F, T, E, T, F, E, E, F, E, F] (by decide +kernel) n_8) [[E, T, T, F, T, E, T, E, F, E, F, E, F], [T, E, T, F, E, T, T, E, F, E, F, E, F], [T, E, T, F, T, E, E, T, F, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1689 (And.intro z_1699 (And.intro z_1714 trivial)))
    trivial

theorem n_10 : UpperZero (tf [T, E, T, F, E, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, T, E, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1698)) [[E, T, T, F, E, T, F, T, E, E, F, E, F], [T, E, E, F, T, T, F, T, E, E, F, E, F]] [([T, E, T, F, E, T, F, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_893 (And.intro z_1715 trivial))
    (And.intro n_5 trivial)

theorem n_11 : UpperZero (tf [T, E, T, F, E, T, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1711)) [[E, T, T, F, E, T, F, E, E, T, F, E, F], [T, E, E, F, T, T, F, E, E, T, F, E, F], [T, E, T, F, E, E, F, T, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_848 (And.intro z_1839 (And.intro z_1851 (And.intro z_1852 trivial))))
    trivial

theorem n_12 : UpperZero (tf [T, E, T, F, T, E, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1713)) [[E, T, T, F, T, E, E, F, E, T, F, E, F], [T, E, T, F, T, E, E, F, E, E, F, T, F]] [([T, E, T, F, E, T, E, F, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_896 (And.intro z_1853 trivial))
    (And.intro n_11 trivial)

theorem n_13 : UpperZero (tf [T, E, T, F, T, E, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, T, E, E, T, F, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1714)) [[E, T, T, F, T, E, E, T, F, E, F, E, F]] [([T, E, T, F, E, T, E, T, F, E, F, E, F], [T, E, T, F, E, T, F, T, E, E, F, E, F]), ([T, E, T, F, T, E, E, E, F, T, F, E, F], [T, E, T, F, T, E, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_897 trivial)
    (And.intro n_10 (And.intro n_12 trivial))

theorem n_14 : UpperZero (tf [T, E, T, E, T, F, T, E, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, F, T, E, F, E, F, E, F] (lfZero_of_reply [T, E, T, E, T, F, T, E, F, E, F, E, F] [T, E, T, F, T, E, T, E, F, E, F, E, F] (by decide +kernel) n_9) [[E, T, T, E, T, F, T, E, F, E, F, E, F], [T, E, E, T, T, F, T, E, F, E, F, E, F]] [([T, E, T, E, T, F, E, T, F, E, F, E, F], [T, E, T, F, T, E, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_927 (And.intro z_940 trivial))
    (And.intro n_13 trivial)

theorem n_15 : UpperZero (tf [T, E, T, E, T, T, E, F, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, E, T, T, E, F, F, E, F, E, F] (lfZero_of_mirror_dec [T, E, T, E, T, T, E, F, F, E, F, E, F] (by decide +kernel)) [[E, T, T, E, T, T, E, F, F, E, F, E, F], [T, E, E, T, T, T, E, F, F, E, F, E, F]] [([T, E, T, E, T, E, T, F, F, E, F, E, F], [T, E, T, E, T, F, T, E, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_928 (And.intro z_941 trivial))
    (And.intro n_14 trivial)

theorem n_16 : UpperZero (tf [T, E, T, T, F, F, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, T, F, E, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1863)) [[E, T, T, T, F, F, T, F, E, E, E, E, F], [T, E, T, T, F, F, E, F, T, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1869 (And.intro z_1874 trivial))
    trivial

theorem n_17 : UpperZero (tf [T, E, T, T, F, F, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, T, E, F, E, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, T, E, F, E, E, E, F] [T, E, T, T, F, F, T, F, E, E, E, E, F] (by decide +kernel) n_16) [[E, T, T, T, F, F, T, E, F, E, E, E, F], [T, E, T, T, F, F, E, T, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1876 (And.intro z_1882 trivial))
    trivial

theorem n_18 : UpperZero (tf [T, E, T, T, F, F, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, T, E, E, F, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, T, E, E, F, E, E, F] [T, E, T, T, F, F, T, E, F, E, E, E, F] (by decide +kernel) n_17) [[E, T, T, T, F, F, T, E, E, F, E, E, F], [T, E, T, T, F, F, E, T, E, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1887 (And.intro z_1888 trivial))
    trivial

theorem n_19 : UpperZero (tf [T, E, T, T, F, F, T, E, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, T, E, E, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, F, T, E, E, E, F, E, F] [T, E, T, T, F, F, T, E, E, F, E, E, F] (by decide +kernel) n_18) [[E, T, T, T, F, F, T, E, E, E, F, E, F], [T, E, T, T, F, F, E, T, E, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1891 (And.intro z_1897 trivial))
    trivial

theorem n_20 : UpperZero (tf [T, E, T, T, F, E, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, T, F, E, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, T, F, E, E, F, E, F] [T, E, T, T, F, F, T, E, E, E, F, E, F] (by decide +kernel) n_19) [[E, T, T, T, F, E, T, F, E, E, F, E, F], [T, E, T, E, F, T, T, F, E, E, F, E, F], [T, E, T, T, F, E, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1901 (And.intro z_2002 (And.intro z_2005 trivial)))
    trivial

theorem n_21 : UpperZero (tf [T, E, T, F, E, T, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, T, F, E, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, T, F, E, E, F, E, F] [T, E, T, F, E, T, T, F, E, F, E, E, F] (by decide +kernel) n_6) [[E, T, T, F, E, T, T, F, E, E, F, E, F], [T, E, E, F, T, T, T, F, E, E, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1684 (And.intro z_1696 (And.intro z_2001 trivial)))
    trivial

theorem n_22 : UpperZero (tf [T, E, T, F, E, T, T, E, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, T, E, F, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, T, E, F, E, F, E, F] [T, E, T, F, E, T, T, F, E, E, F, E, F] (by decide +kernel) n_21) [[E, T, T, F, E, T, T, E, F, E, F, E, F], [T, E, E, F, T, T, T, E, F, E, F, E, F]] [([T, E, T, F, E, T, E, T, F, E, F, E, F], [T, E, T, F, E, T, F, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_894 (And.intro z_2010 trivial))
    (And.intro n_10 trivial)

theorem n_23 : UpperZero (tf [T, E, T, T, F, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, F, E, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2012)) [[E, T, T, T, F, F, E, T, F, E, F, E, E], [T, E, T, T, F, F, E, E, F, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2014 (And.intro z_2016 trivial))
    trivial

theorem n_24 : UpperZero (tf [T, E, T, T, F, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, F, E, E, F, E] (lfZero_of_reply [T, E, T, T, F, F, E, T, F, E, E, F, E] [T, E, T, T, F, F, E, T, F, E, F, E, E] (by decide +kernel) n_23) [[E, T, T, T, F, F, E, T, F, E, E, F, E], [T, E, T, T, F, F, E, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2018 (And.intro z_2021 trivial))
    trivial

theorem n_25 : UpperZero (tf [T, E, T, T, F, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, F, E, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, T, F, E, E, E, F] [T, E, T, T, F, F, E, T, F, E, E, F, E] (by decide +kernel) n_24) [[E, T, T, T, F, F, E, T, F, E, E, E, F], [T, E, T, T, F, F, E, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1886 (And.intro z_2023 trivial))
    trivial

theorem n_26 : UpperZero (tf [T, E, T, T, F, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, T, E, F, E, E, F] [T, E, T, T, F, F, E, T, F, E, E, E, F] (by decide +kernel) n_25) [[E, T, T, T, F, F, E, T, E, F, E, E, F], [T, E, T, T, F, F, E, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1890 (And.intro z_1896 trivial))
    trivial

theorem n_27 : UpperZero (tf [T, E, T, T, F, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, T, E, E, F, E, F] [T, E, T, T, F, F, E, T, E, F, E, E, F] (by decide +kernel) n_26) [[E, T, T, T, F, F, E, T, E, E, F, E, F], [T, E, T, T, F, F, E, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2027 (And.intro z_2028 trivial))
    trivial

theorem n_28 : UpperZero (tf [T, E, T, T, F, F, E, F, T, E, E, F, E]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, F, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_1862)) [[E, T, T, T, F, F, E, F, T, E, E, F, E], [T, E, T, T, F, F, E, F, E, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2029 (And.intro z_2030 trivial))
    trivial

theorem n_29 : UpperZero (tf [T, E, T, T, F, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, F, T, E, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, F, T, E, E, E, F] [T, E, T, T, F, F, E, F, T, E, E, F, E] (by decide +kernel) n_28) [[E, T, T, T, F, F, E, F, T, E, E, E, F], [T, E, T, T, F, F, E, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1889 (And.intro z_1881 trivial))
    trivial

theorem n_30 : UpperZero (tf [T, E, T, T, F, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, T, F, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, T, F, E, E, F] [T, E, T, T, F, F, E, F, T, E, E, E, F] (by decide +kernel) n_29) [[E, T, T, T, F, F, E, E, T, F, E, E, F], [T, E, T, T, F, F, E, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2026 (And.intro z_2032 trivial))
    trivial

theorem n_31 : UpperZero (tf [T, E, T, T, F, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, T, E, F, E, F] [T, E, T, T, F, F, E, E, T, F, E, E, F] (by decide +kernel) n_30) [[E, T, T, T, F, F, E, E, T, E, F, E, F], [T, E, T, T, F, F, E, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2007 (And.intro z_2035 trivial))
    trivial

theorem n_32 : UpperZero (tf [T, E, T, T, F, E, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, F, T, E, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, F, T, E, E, F, E, F] [T, E, T, T, F, F, E, T, E, E, F, E, F] (by decide +kernel) n_27) [[E, T, T, T, F, E, F, T, E, E, F, E, F]] [([T, E, T, E, F, T, F, T, E, E, F, E, F], [T, E, T, F, E, T, F, T, E, E, F, E, F]), ([T, E, T, T, F, E, F, E, T, E, F, E, F], [T, E, T, T, F, F, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2008 trivial)
    (And.intro n_10 (And.intro n_31 trivial))

theorem n_33 : UpperZero (tf [T, E, T, T, F, E, T, E, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, T, E, F, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, T, E, F, E, F, E, F] [T, E, T, T, F, E, T, F, E, E, F, E, F] (by decide +kernel) n_20) [[E, T, T, T, F, E, T, E, F, E, F, E, F]] [([T, E, T, E, F, T, T, E, F, E, F, E, F], [T, E, T, F, E, T, T, E, F, E, F, E, F]), ([T, E, T, T, F, E, E, T, F, E, F, E, F], [T, E, T, T, F, E, F, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2009 trivial)
    (And.intro n_22 (And.intro n_32 trivial))

theorem n_34 : UpperZero (tf [T, E, T, T, F, E, T, E, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, T, E, E, F, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, T, E, E, F, F, E, F] [T, E, T, T, F, E, T, E, F, E, F, E, F] (by decide +kernel) n_33) [[E, T, T, T, F, E, T, E, E, F, F, E, F], [T, E, T, E, F, T, T, E, E, F, F, E, F], [T, E, T, T, F, E, E, T, E, F, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2169 (And.intro z_2251 (And.intro z_2252 trivial)))
    trivial

theorem n_35 : UpperZero (tf [T, E, T, T, F, E, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, E, T, F, E, F, E, F] [T, E, T, T, F, E, F, T, E, E, F, E, F] (by decide +kernel) n_32) [[E, T, T, T, F, E, E, T, F, E, F, E, F], [T, E, T, E, F, T, E, T, F, E, F, E, F], [T, E, T, T, F, E, E, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2168 (And.intro z_2255 (And.intro z_2257 trivial)))
    trivial

theorem n_36 : UpperZero (tf [T, E, T, F, E, T, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, T, F, E, F, E, F] [T, E, T, F, E, T, F, T, E, E, F, E, F] (by decide +kernel) n_10) [[E, T, T, F, E, T, E, T, F, E, F, E, F], [T, E, E, F, T, T, E, T, F, E, F, E, F], [T, E, T, F, E, E, T, T, F, E, F, E, F], [T, E, T, F, E, T, E, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2164 (And.intro z_2226 (And.intro z_2249 (And.intro z_2254 trivial))))
    trivial

theorem n_37 : UpperZero (tf [T, E, T, F, E, E, T, T, F, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, T, F, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2320)) [[E, T, T, F, E, E, T, T, F, F, E, E, F], [T, E, E, F, T, E, T, T, F, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2157 (And.intro z_2175 trivial))
    trivial

theorem n_38 : UpperZero (tf [T, E, T, F, E, E, T, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, T, F, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, E, T, T, F, E, F, E, F] [T, E, T, F, E, E, T, T, F, F, E, E, F] (by decide +kernel) n_37) [[E, T, T, F, E, E, T, T, F, E, F, E, F], [T, E, E, F, T, E, T, T, F, E, F, E, F], [T, E, T, F, E, E, T, E, F, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_906 (And.intro z_2274 (And.intro z_2330 trivial)))
    trivial

theorem n_39 : UpperZero (tf [T, E, T, F, E, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, T, E, F, E, F] [T, E, T, F, E, T, F, E, T, F, E, E, F] (by decide +kernel) n_5) [[E, T, T, F, E, T, F, E, T, E, F, E, F], [T, E, E, F, T, T, F, E, T, E, F, E, F], [T, E, T, F, E, E, F, T, T, E, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1683 (And.intro z_1695 (And.intro z_2331 (And.intro z_1711 trivial))))
    trivial

theorem n_40 : UpperZero (tf [T, E, T, F, E, E, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, F, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2000)) [[E, T, T, F, E, E, T, F, T, F, E, E, F], [T, E, E, F, T, E, T, F, T, F, E, E, F], [T, E, T, F, E, E, T, F, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2333 (And.intro z_2309 (And.intro z_2344 trivial)))
    trivial

theorem n_41 : UpperZero (tf [T, E, T, F, E, T, E, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, F, T, E, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, F, T, E, F, E, F] [T, E, T, F, E, T, F, E, T, E, F, E, F] (by decide +kernel) n_39) [[E, T, T, F, E, T, E, F, T, E, F, E, F], [T, E, E, F, T, T, E, F, T, E, F, E, F]] [([T, E, T, F, E, E, T, F, T, E, F, E, F], [T, E, T, F, E, E, T, F, T, F, E, E, F]), ([T, E, T, F, E, T, E, F, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_849 (And.intro z_2310 trivial))
    (And.intro n_40 (And.intro n_11 trivial))

theorem n_42 : UpperZero (tf [T, E, T, F, E, T, E, T, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, T, E, F, F, E, F] (lfZero_of_reply [T, E, T, F, E, T, E, T, E, F, F, E, F] [T, E, T, F, E, T, E, T, F, E, F, E, F] (by decide +kernel) n_36) [[E, T, T, F, E, T, E, T, E, F, F, E, F], [T, E, E, F, T, T, E, T, E, F, F, E, F]] [([T, E, T, F, E, E, T, T, E, F, F, E, F], [T, E, T, F, E, E, T, T, F, E, F, E, F]), ([T, E, T, F, E, T, E, E, T, F, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_907 (And.intro z_2311 trivial))
    (And.intro n_38 (And.intro n_41 trivial))

theorem n_43 : UpperZero (tf [T, E, T, T, F, E, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, F, E, T, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, F, E, T, E, F, E, F] [T, E, T, T, F, F, E, E, T, E, F, E, F] (by decide +kernel) n_31) [[E, T, T, T, F, E, F, E, T, E, F, E, F], [T, E, T, T, F, E, F, E, E, T, F, E, F]] [([T, E, T, E, F, T, F, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1900 (And.intro z_2004 trivial))
    (And.intro n_39 trivial)

theorem n_44 : UpperZero (tf [T, E, T, T, F, F, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, F, E, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_1873)) [[E, T, T, T, F, F, F, E, E, T, E, E, F], [T, E, T, T, F, F, F, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1879 (And.intro z_1880 trivial))
    trivial

theorem n_45 : UpperZero (tf [T, E, T, T, F, F, E, F, E, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, F, E, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, F, E, T, E, E, F] [T, E, T, T, F, F, F, E, E, T, E, E, F] (by decide +kernel) n_44) [[E, T, T, T, F, F, E, F, E, T, E, E, F], [T, E, T, T, F, F, E, F, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1885 (And.intro z_2022 trivial))
    trivial

theorem n_46 : UpperZero (tf [T, E, T, T, F, F, E, E, F, T, E, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, F, T, E, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, F, T, E, E, F] [T, E, T, T, F, F, E, F, E, T, E, E, F] (by decide +kernel) n_45) [[E, T, T, T, F, F, E, E, F, T, E, E, F], [T, E, T, T, F, F, E, E, F, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2006 (And.intro z_1895 trivial))
    trivial

theorem n_47 : UpperZero (tf [T, E, T, T, F, F, E, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, F, E, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, T, F, F, E, E, E, T, F, E, F] [T, E, T, T, F, F, E, E, F, T, E, E, F] (by decide +kernel) n_46) [[E, T, T, T, F, F, E, E, E, T, F, E, F], [T, E, T, T, F, F, E, E, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_1899 (And.intro z_2003 trivial))
    trivial

theorem n_48 : UpperZero (tf [T, E, T, T, F, E, F, E, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, F, E, E, T, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, F, E, E, T, F, E, F] [T, E, T, T, F, F, E, E, E, T, F, E, F] (by decide +kernel) n_47) [[E, T, T, T, F, E, F, E, E, T, F, E, F], [T, E, T, T, F, E, F, E, E, E, F, T, F]] [([T, E, T, E, F, T, F, E, E, T, F, E, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_909 (And.intro z_2345 trivial))
    (And.intro n_11 trivial)

theorem n_49 : UpperZero (tf [T, E, T, T, F, E, E, F, T, E, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, F, T, E, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, E, F, T, E, F, E, F] [T, E, T, T, F, E, F, E, T, E, F, E, F] (by decide +kernel) n_43) [[E, T, T, T, F, E, E, F, T, E, F, E, F]] [([T, E, T, E, F, T, E, F, T, E, F, E, F], [T, E, T, F, E, T, E, F, T, E, F, E, F]), ([T, E, T, T, F, E, E, F, E, T, F, E, F], [T, E, T, T, F, E, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_910 trivial)
    (And.intro n_41 (And.intro n_48 trivial))

theorem n_50 : UpperZero (tf [T, E, T, T, F, E, E, T, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, F, E, E, T, E, F, F, E, F] (lfZero_of_reply [T, E, T, T, F, E, E, T, E, F, F, E, F] [T, E, T, T, F, E, E, T, F, E, F, E, F] (by decide +kernel) n_35) [[E, T, T, T, F, E, E, T, E, F, F, E, F]] [([T, E, T, E, F, T, E, T, E, F, F, E, F], [T, E, T, F, E, T, E, T, E, F, F, E, F]), ([T, E, T, T, F, E, E, E, T, F, F, E, F], [T, E, T, T, F, E, E, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_911 trivial)
    (And.intro n_42 (And.intro n_49 trivial))

theorem n_51 : UpperZero (tf [T, E, T, T, E, F, T, E, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, F, T, E, E, F, F, E, F] (lfZero_of_reply [T, E, T, T, E, F, T, E, E, F, F, E, F] [T, E, T, T, F, E, T, E, E, F, F, E, F] (by decide +kernel) n_34) [[E, T, T, T, E, F, T, E, E, F, F, E, F]] [([T, E, T, E, T, F, T, E, E, F, F, E, F], [T, E, T, E, T, F, T, E, F, E, F, E, F]), ([T, E, T, T, E, F, E, T, E, F, F, E, F], [T, E, T, T, F, E, E, T, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_912 trivial)
    (And.intro n_14 (And.intro n_50 trivial))

theorem n_52 : UpperZero (tf [T, E, T, T, E, T, E, F, E, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, E, T, E, F, E, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, E, T, E, F, E, F, F, E, F] (by decide +kernel)) [[E, T, T, T, E, T, E, F, E, F, F, E, F]] [([T, E, T, E, T, T, E, F, E, F, F, E, F], [T, E, T, E, T, T, E, F, F, E, F, E, F]), ([T, E, T, T, E, E, T, F, E, F, F, E, F], [T, E, T, T, E, F, T, E, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_913 trivial)
    (And.intro n_15 (And.intro n_51 trivial))

theorem n_53 : UpperZero (tf [T, E, T, T, T, E, E, E, F, F, F, E, F]) :=
  upperZero_of_pairs [T, E, T, T, T, E, E, E, F, F, F, E, F] (lfZero_of_mirror_dec [T, E, T, T, T, E, E, E, F, F, F, E, F] (by decide +kernel)) [[E, T, T, T, T, E, E, E, F, F, F, E, F]] [([T, E, T, T, E, T, E, E, F, F, F, E, F], [T, E, T, T, E, T, E, F, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_914 trivial)
    (And.intro n_52 trivial)

theorem n_54 : UpperZero (tf [T, F, E, T, T, F, F, E, T, E, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2354)) [[E, F, T, T, T, F, F, E, T, E, E, F, E], [T, F, E, T, T, F, F, E, E, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2375 (And.intro z_2380 trivial))
    trivial

theorem n_55 : UpperZero (tf [T, F, E, T, T, F, T, F, E, E, E, F, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2355)) [[E, F, T, T, T, F, T, F, E, E, E, F, E]] [([T, F, E, T, T, F, E, F, T, E, E, F, E], [T, F, E, T, T, F, F, E, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2376 trivial)
    (And.intro n_54 trivial)

theorem n_56 : UpperZero (tf [T, T, F, E, T, F, F, E, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, F, E, T, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2369)) [[T, T, F, E, T, F, F, E, E, T, E, F, E]] [([T, E, F, T, T, F, F, E, T, E, E, F, E], [T, F, E, T, T, F, F, E, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2400 trivial)
    (And.intro n_54 trivial)

theorem n_57 : UpperZero (tf [T, T, F, E, T, F, T, F, E, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, E, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2370)) [] [([T, E, F, T, T, F, T, F, E, E, E, F, E], [T, F, E, T, T, F, T, F, E, E, E, F, E]), ([T, T, F, E, T, F, E, F, T, E, E, F, E], [T, T, F, E, T, F, F, E, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_55 (And.intro n_56 trivial))

theorem n_58 : UpperZero (tf [T, T, F, F, E, E, F, T, F, E, T, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, F, T, F, E, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2389)) [[T, T, F, F, E, E, F, E, F, T, T, E, E], [T, T, F, F, E, E, F, T, F, E, E, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2424 (And.intro z_2362 trivial))
    trivial

theorem n_59 : UpperZero (tf [T, T, F, F, E, E, F, T, T, F, E, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, F, T, T, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2423)) [] [([T, T, F, F, E, E, F, T, E, F, T, E, E], [T, T, F, F, E, E, F, T, F, E, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_58 trivial)

theorem n_60 : UpperZero (tf [T, T, F, F, E, E, F, T, T, E, F, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, F, T, T, E, F, E, E] (lfZero_of_reply [T, T, F, F, E, E, F, T, T, E, F, E, E] [T, T, F, F, E, E, F, T, T, F, E, E, E] (by decide +kernel) n_59) [[T, T, F, F, E, E, F, T, E, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2417 trivial)
    trivial

theorem n_61 : UpperZero (tf [T, T, F, F, E, E, F, T, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, F, T, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2417)) [[T, T, F, F, E, E, F, E, T, T, F, E, E], [T, T, F, F, E, E, F, T, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2427 (And.intro z_2429 trivial))
    trivial

theorem n_62 : UpperZero (tf [T, T, F, F, E, E, F, T, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, F, T, T, E, E, F, E] (lfZero_of_reply [T, T, F, F, E, E, F, T, T, E, E, F, E] [T, T, F, F, E, E, F, T, T, E, F, E, E] (by decide +kernel) n_60) [] [([T, T, F, F, E, E, F, T, E, T, E, F, E], [T, T, F, F, E, E, F, T, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_61 trivial)

theorem n_63 : UpperZero (tf [T, T, F, F, E, T, F, E, E, F, T, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, E, F, T, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2392)) [[T, T, F, F, E, T, F, E, E, F, E, T, E]] [([T, T, F, F, E, E, F, T, E, F, T, E, E], [T, T, F, F, E, E, F, T, F, E, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2364 trivial)
    (And.intro n_58 trivial)

theorem n_64 : UpperZero (tf [T, T, F, F, E, T, F, E, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, E, T, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2419)) [] [([T, T, F, F, E, E, F, T, E, T, E, F, E], [T, T, F, F, E, E, F, T, E, T, F, E, E]), ([T, T, F, F, E, T, F, E, E, E, T, F, E], [T, T, F, F, E, T, F, E, E, F, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_61 (And.intro n_63 trivial))

theorem n_65 : UpperZero (tf [T, T, F, F, E, T, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, F, E, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2420)) [] [([T, T, F, F, E, E, F, T, T, E, E, E, F], [T, T, F, F, E, E, F, T, T, E, E, F, E]), ([T, T, F, F, E, T, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, T, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_62 (And.intro n_64 trivial))

theorem n_66 : UpperZero (tf [T, T, F, F, T, E, F, E, E, E, T, F, E]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, E, E, E, T, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2399)) [[T, T, F, F, T, E, F, E, E, E, E, F, T]] [([T, T, F, F, E, T, F, E, E, E, T, F, E], [T, T, F, F, E, T, F, E, E, F, T, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2431 trivial)
    (And.intro n_63 trivial)

theorem n_67 : UpperZero (tf [T, T, F, F, T, E, F, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, F, E, E, T, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2421)) [] [([T, T, F, F, E, T, F, E, E, T, E, E, F], [T, T, F, F, E, T, F, E, E, T, E, F, E]), ([T, T, F, F, T, E, F, E, E, E, T, E, F], [T, T, F, F, T, E, F, E, E, E, T, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_64 (And.intro n_66 trivial))

theorem n_68 : UpperZero (tf [T, T, F, F, T, E, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, F, T, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2422)) [] [([T, T, F, F, E, T, E, F, T, E, E, E, F], [T, T, F, F, E, T, F, E, T, E, E, E, F]), ([T, T, F, F, T, E, E, F, E, T, E, E, F], [T, T, F, F, T, E, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_65 (And.intro n_67 trivial))

theorem n_69 : UpperZero (tf [T, T, F, E, T, F, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, F, E, E, E, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, F, E, E, E, E, F] [T, T, F, E, T, F, T, F, E, E, E, F, E] (by decide +kernel) n_57) [[T, E, F, T, T, F, T, F, E, E, E, E, F]] [([T, T, F, E, T, F, E, F, T, E, E, E, F], [T, T, F, F, T, E, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2413 trivial)
    (And.intro n_68 trivial)

theorem n_70 : UpperZero (tf [T, F, E, T, T, F, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, T, E, E, E, F] (lfZero_of_reply [T, F, E, T, T, F, F, E, T, E, E, E, F] [T, F, E, T, T, F, F, E, T, E, E, F, E] (by decide +kernel) n_54) [[E, F, T, T, T, F, F, E, T, E, E, E, F], [T, F, E, T, T, F, F, E, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2432 (And.intro z_2411 trivial))
    trivial

theorem n_71 : UpperZero (tf [T, F, E, T, T, F, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, F, E, E, E, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, F, E, E, E, E, F] [T, F, E, T, T, F, T, F, E, E, E, F, E] (by decide +kernel) n_55) [[E, F, T, T, T, F, T, F, E, E, E, E, F]] [([T, F, E, T, T, F, E, F, T, E, E, E, F], [T, F, E, T, T, F, F, E, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2433 trivial)
    (And.intro n_70 trivial)

theorem n_72 : UpperZero (tf [T, F, E, T, T, F, F, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, T, E, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2437)) [[E, F, T, T, T, F, F, T, E, E, E, E, F]] [([T, F, E, T, T, F, F, E, T, E, E, E, F], [T, F, E, T, T, F, F, E, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2434 trivial)
    (And.intro n_54 trivial)

theorem n_73 : UpperZero (tf [T, F, E, T, T, F, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, F, E, T, T, F, T, E, F, E, E, E, F] (lfZero_of_reply [T, F, E, T, T, F, T, E, F, E, E, E, F] [T, F, E, T, T, F, T, F, E, E, E, E, F] (by decide +kernel) n_71) [[E, F, T, T, T, F, T, E, F, E, E, E, F]] [([T, F, E, T, T, F, E, T, F, E, E, E, F], [T, F, E, T, T, F, F, T, E, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2435 trivial)
    (And.intro n_72 trivial)

theorem n_74 : UpperZero (tf [T, T, F, E, T, F, F, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, F, T, E, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2438)) [] [([T, E, F, T, T, F, F, T, E, E, E, E, F], [T, F, E, T, T, F, F, T, E, E, E, E, F]), ([T, T, F, E, T, F, F, E, T, E, E, E, F], [T, T, F, E, T, F, F, E, T, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_72 (And.intro n_56 trivial))

theorem n_75 : UpperZero (tf [T, T, F, E, T, F, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, E, F, E, E, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, E, F, E, E, E, F] [T, T, F, E, T, F, T, F, E, E, E, E, F] (by decide +kernel) n_69) [] [([T, E, F, T, T, F, T, E, F, E, E, E, F], [T, F, E, T, T, F, T, E, F, E, E, E, F]), ([T, T, F, E, T, F, E, T, F, E, E, E, F], [T, T, F, E, T, F, F, T, E, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_73 (And.intro n_74 trivial))

theorem n_76 : UpperZero (tf [T, T, F, E, T, E, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, E, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, F, E, T, E, T, F, F, E, E, E, F] [T, T, F, E, T, F, T, E, F, E, E, E, F] (by decide +kernel) n_75) [[T, E, F, T, T, E, T, F, F, E, E, E, F], [T, T, F, E, E, T, T, F, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2441 (And.intro z_2442 trivial))
    trivial

theorem n_77 : UpperZero (tf [T, T, E, F, T, E, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, T, E, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, E, F, T, E, T, F, F, E, E, E, F] [T, T, F, E, T, E, T, F, F, E, E, E, F] (by decide +kernel) n_76) [[T, T, E, F, E, T, T, F, F, E, E, E, F]] [([T, E, T, F, T, E, T, F, F, E, E, E, F], [T, E, T, F, T, E, T, F, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2443 trivial)
    (And.intro n_0 trivial)

theorem n_78 : UpperZero (tf [T, T, E, E, T, F, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, E, E, T, F, T, F, F, E, E, E, F] [T, T, E, F, T, E, T, F, F, E, E, E, F] (by decide +kernel) n_77) [] [([T, E, T, E, T, F, T, F, F, E, E, E, F], [T, E, T, F, T, E, T, F, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_1 trivial)

theorem n_79 : UpperZero (tf [T, T, E, E, T, F, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, E, E, T, F, T, F, E, F, E, E, F] [T, T, E, E, T, F, T, F, F, E, E, E, F] (by decide +kernel) n_78) [[T, T, E, E, T, F, E, F, T, F, E, E, F]] [([T, E, T, E, T, F, T, F, E, F, E, E, F], [T, E, T, F, T, E, T, F, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2535 trivial)
    (And.intro n_2 trivial)

theorem n_80 : UpperZero (tf [T, T, E, E, F, E, T, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, E, T, F, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2525)) [[T, T, E, E, F, E, T, F, E, F, T, E, F]] [([T, E, T, E, F, E, T, F, T, F, E, E, F], [T, E, T, F, E, E, T, F, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2544 trivial)
    (And.intro n_40 trivial)

theorem n_81 : UpperZero (tf [T, T, E, E, T, F, E, F, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, E, F, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2535)) [[T, T, E, E, T, F, E, F, E, F, T, E, F]] [([T, E, T, E, T, F, E, F, T, F, E, E, F], [T, E, T, F, T, E, E, F, T, F, E, E, F]), ([T, T, E, E, E, F, T, F, T, F, E, E, F], [T, T, E, E, F, E, T, F, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2554 trivial)
    (And.intro n_7 (And.intro n_80 trivial))

theorem n_82 : UpperZero (tf [T, T, E, E, T, F, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, E, E, T, F, T, F, E, E, F, E, F] [T, T, E, E, T, F, T, F, E, F, E, E, F] (by decide +kernel) n_79) [] [([T, E, T, E, T, F, T, F, E, E, F, E, F], [T, E, T, F, T, E, T, F, E, E, F, E, F]), ([T, T, E, E, T, F, E, F, T, E, F, E, F], [T, T, E, E, T, F, E, F, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_8 (And.intro n_81 trivial))

theorem n_83 : UpperZero (tf [T, T, E, E, T, F, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, E, E, T, F, T, F, E, E, E, F, F] [T, T, E, E, T, F, T, F, E, E, F, E, F] (by decide +kernel) n_82) [[T, E, T, E, T, F, T, F, E, E, E, F, F], [T, T, E, E, T, F, E, F, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2656 (And.intro z_2669 trivial))
    trivial

theorem n_84 : UpperZero (tf [T, E, T, F, E, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, E, T, F, E, E, T, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2248)) [[E, T, T, F, E, E, T, F, E, T, F, E, F], [T, E, E, F, T, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, E, F, T, T, F, E, F], [T, E, T, F, E, E, T, F, E, E, F, T, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_727 (And.intro z_2710 (And.intro z_2713 (And.intro z_2714 trivial))))
    trivial

theorem n_85 : UpperZero (tf [T, T, E, E, F, E, T, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, E, T, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2687)) [[T, T, E, E, F, E, E, F, T, T, F, E, F], [T, T, E, E, F, E, T, F, E, E, F, T, F]] [([T, E, T, E, F, E, T, F, E, T, F, E, F], [T, E, T, F, E, E, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2716 (And.intro z_2717 trivial))
    (And.intro n_84 trivial)

theorem n_86 : UpperZero (tf [T, T, E, E, T, F, E, F, E, T, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, E, F, E, T, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2690)) [[T, T, E, E, T, F, E, F, E, E, F, T, F]] [([T, E, T, E, T, F, E, F, E, T, F, E, F], [T, E, T, F, T, E, E, F, E, T, F, E, F]), ([T, T, E, E, E, F, T, F, E, T, F, E, F], [T, T, E, E, F, E, T, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2718 trivial)
    (And.intro n_12 (And.intro n_85 trivial))

theorem n_87 : UpperZero (tf [T, T, E, E, T, F, E, T, F, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, E, T, F, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2691)) [[T, T, E, E, E, F, T, T, F, E, F, E, F]] [([T, E, T, E, T, F, E, T, F, E, F, E, F], [T, E, T, F, T, E, E, T, F, E, F, E, F]), ([T, T, E, E, T, F, E, E, F, T, F, E, F], [T, T, E, E, T, F, E, F, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2706 trivial)
    (And.intro n_13 (And.intro n_86 trivial))

theorem n_88 : UpperZero (tf [T, T, E, E, T, F, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, F, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, E, E, T, F, T, E, F, E, E, F, F] [T, T, E, E, T, F, T, F, E, E, E, F, F] (by decide +kernel) n_83) [] [([T, E, T, E, T, F, T, E, F, E, E, F, F], [T, E, T, E, T, F, T, E, F, E, F, E, F]), ([T, T, E, E, T, F, E, T, F, E, E, F, F], [T, T, E, E, T, F, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_14 (And.intro n_87 trivial))

theorem n_89 : UpperZero (tf [T, T, E, E, T, T, E, F, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, T, T, E, F, F, E, E, F, F] (lfZero_of_mirror_dec [T, T, E, E, T, T, E, F, F, E, E, F, F] (by decide +kernel)) [] [([T, E, T, E, T, T, E, F, F, E, E, F, F], [T, E, T, E, T, T, E, F, F, E, F, E, F]), ([T, T, E, E, T, E, T, F, F, E, E, F, F], [T, T, E, E, T, F, T, E, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_15 (And.intro n_88 trivial))

theorem n_90 : UpperZero (tf [T, T, F, T, F, F, E, E, T, F, E, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2722)) [[T, T, F, T, F, F, E, E, E, F, T, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2727 trivial)
    trivial

theorem n_91 : UpperZero (tf [T, T, F, T, F, F, E, T, E, E, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, T, E, E, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2723)) [] [([T, T, F, T, F, F, E, E, T, E, F, E, E], [T, T, F, T, F, F, E, E, T, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_90 trivial)

theorem n_92 : UpperZero (tf [T, T, F, T, F, F, T, E, E, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2724)) [] [([T, T, F, T, F, F, E, T, E, E, E, F, E], [T, T, F, T, F, F, E, T, E, E, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_91 trivial)

theorem n_93 : UpperZero (tf [T, T, F, T, F, F, T, E, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, T, E, E, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, T, E, E, E, E, E, F] [T, T, F, T, F, F, T, E, E, E, E, F, E] (by decide +kernel) n_92) [[T, T, F, T, F, F, E, T, E, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2732 trivial)
    trivial

theorem n_94 : UpperZero (tf [T, T, F, F, E, T, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, F, E, E, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2733)) [] [([T, T, F, F, E, T, E, F, T, E, E, E, F], [T, T, F, F, E, T, F, E, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_65 trivial)

theorem n_95 : UpperZero (tf [T, T, F, T, F, F, E, E, T, E, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, E, F, E, E] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, E, F, E, E] [T, T, F, T, F, F, E, E, T, F, E, E, E] (by decide +kernel) n_90) [[T, T, F, T, F, F, E, E, E, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2730 trivial)
    trivial

theorem n_96 : UpperZero (tf [T, T, F, T, F, F, E, E, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, E, E, F, E] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, E, E, F, E] [T, T, F, T, F, F, E, E, T, E, F, E, E] (by decide +kernel) n_95) [[T, T, F, T, F, F, E, E, E, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2734 trivial)
    trivial

theorem n_97 : UpperZero (tf [T, T, F, T, F, F, E, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, T, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, T, E, E, E, F] [T, T, F, T, F, F, E, E, T, E, E, F, E] (by decide +kernel) n_96) [[T, T, F, T, F, F, E, E, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2737 trivial)
    trivial

theorem n_98 : UpperZero (tf [T, T, F, T, F, F, E, E, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2730)) [[T, T, F, T, F, F, E, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2739 trivial)
    trivial

theorem n_99 : UpperZero (tf [T, T, F, T, F, F, E, E, E, T, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, T, E, F, E] (lfZero_of_reply [T, T, F, T, F, F, E, E, E, T, E, F, E] [T, T, F, T, F, F, E, E, E, T, F, E, E] (by decide +kernel) n_98) [[T, T, F, T, F, F, E, E, E, E, T, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2736 trivial)
    trivial

theorem n_100 : UpperZero (tf [T, T, F, T, F, F, E, E, E, T, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, F, E, E, E, T, E, E, F] (lfZero_of_reply [T, T, F, T, F, F, E, E, E, T, E, E, F] [T, T, F, T, F, F, E, E, E, T, E, F, E] (by decide +kernel) n_99) [[T, T, F, T, F, F, E, E, E, E, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2740 trivial)
    trivial

theorem n_101 : UpperZero (tf [T, T, F, T, F, E, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, F, E, T, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, F, E, T, E, E, E, F] [T, T, F, T, F, F, E, E, T, E, E, E, F] (by decide +kernel) n_97) [] [([T, T, F, E, F, T, F, E, T, E, E, E, F], [T, T, F, F, E, T, F, E, T, E, E, E, F]), ([T, T, F, T, F, E, F, E, E, T, E, E, F], [T, T, F, T, F, F, E, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_65 (And.intro n_100 trivial))

theorem n_102 : UpperZero (tf [T, T, F, T, F, E, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, F, E, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, F, E, E, E, E, F] [T, T, F, T, F, F, T, E, E, E, E, E, F] (by decide +kernel) n_93) [] [([T, T, F, E, F, T, T, F, E, E, E, E, F], [T, T, F, F, E, T, T, F, E, E, E, E, F]), ([T, T, F, T, F, E, E, F, T, E, E, E, F], [T, T, F, T, F, E, F, E, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_94 (And.intro n_101 trivial))

theorem n_103 : UpperZero (tf [T, T, F, F, E, T, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, F, E, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, F, E, E, E, F] [T, T, F, F, E, T, T, F, E, E, E, E, F] (by decide +kernel) n_94) [[T, T, F, F, E, T, E, T, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2760 trivial)
    trivial

theorem n_104 : UpperZero (tf [T, T, F, T, F, E, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, F, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, F, E, E, E, F] [T, T, F, T, F, E, T, F, E, E, E, E, F] (by decide +kernel) n_102) [[T, T, F, T, F, E, E, T, F, E, E, E, F]] [([T, T, F, E, F, T, T, E, F, E, E, E, F], [T, T, F, F, E, T, T, E, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2764 trivial)
    (And.intro n_103 trivial)

theorem n_105 : UpperZero (tf [T, T, F, F, E, T, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, E, F, E, E, F] [T, T, F, F, E, T, T, E, F, E, E, E, F] (by decide +kernel) n_103) [[T, T, F, F, E, T, E, T, E, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2788 trivial)
    trivial

theorem n_106 : UpperZero (tf [T, T, F, T, F, E, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, E, F, E, E, F] [T, T, F, T, F, E, T, E, F, E, E, E, F] (by decide +kernel) n_104) [[T, T, F, T, F, E, E, T, E, F, E, E, F]] [([T, T, F, E, F, T, T, E, E, F, E, E, F], [T, T, F, F, E, T, T, E, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2792 trivial)
    (And.intro n_105 trivial)

theorem n_107 : UpperZero (tf [T, T, F, F, E, T, T, E, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, E, E, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, E, E, F, E, F] [T, T, F, F, E, T, T, E, E, F, E, E, F] (by decide +kernel) n_105) [[T, T, F, F, E, T, E, T, E, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2804 trivial)
    trivial

theorem n_108 : UpperZero (tf [T, T, F, T, F, E, T, E, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, E, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, E, E, F, E, F] [T, T, F, T, F, E, T, E, E, F, E, E, F] (by decide +kernel) n_106) [[T, T, F, T, F, E, E, T, E, E, F, E, F]] [([T, T, F, E, F, T, T, E, E, E, F, E, F], [T, T, F, F, E, T, T, E, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2808 trivial)
    (And.intro n_107 trivial)

theorem n_109 : UpperZero (tf [T, T, F, F, E, T, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, T, E, E, E, E, F, F] [T, T, F, F, E, T, T, E, E, E, F, E, F] (by decide +kernel) n_107) [[T, T, F, F, E, T, E, T, E, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2824 trivial)
    trivial

theorem n_110 : UpperZero (tf [T, T, F, T, F, E, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, T, E, E, E, E, F, F] [T, T, F, T, F, E, T, E, E, E, F, E, F] (by decide +kernel) n_108) [[T, T, F, T, F, E, E, T, E, E, E, F, F]] [([T, T, F, E, F, T, T, E, E, E, E, F, F], [T, T, F, F, E, T, T, E, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2827 trivial)
    (And.intro n_109 trivial)

theorem n_111 : UpperZero (tf [T, T, F, F, T, E, T, E, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, E, E, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2830)) [[T, T, F, F, T, E, E, T, E, E, F, E, F]] [([T, T, F, F, E, T, T, E, E, E, F, E, F], [T, T, F, F, E, T, T, E, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2835 trivial)
    (And.intro n_105 trivial)

theorem n_112 : UpperZero (tf [T, T, F, F, T, E, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, T, E, E, E, E, F, F] [T, T, F, F, T, E, T, E, E, E, F, E, F] (by decide +kernel) n_111) [[T, T, F, F, T, E, E, T, E, E, E, F, F]] [([T, T, F, F, E, T, T, E, E, E, E, F, F], [T, T, F, F, E, T, T, E, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2840 trivial)
    (And.intro n_107 trivial)

theorem n_113 : UpperZero (tf [T, T, F, T, E, F, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, T, E, E, E, E, F, F] [T, T, F, T, F, E, T, E, E, E, E, F, F] (by decide +kernel) n_110) [[T, T, F, T, E, F, E, T, E, E, E, F, F]] [([T, T, F, E, T, F, T, E, E, E, E, F, F], [T, T, F, F, T, E, T, E, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2857 trivial)
    (And.intro n_112 trivial)

theorem n_114 : UpperZero (tf [T, T, E, T, F, F, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, F, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, F, T, E, E, E, E, F, F] [T, T, F, T, E, F, T, E, E, E, E, F, F] (by decide +kernel) n_113) [[T, T, E, T, F, F, E, T, E, E, E, F, F]] [([T, E, T, T, F, F, T, E, E, E, E, F, F], [T, E, T, T, F, F, T, E, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2874 trivial)
    (And.intro n_19 trivial)

theorem n_115 : UpperZero (tf [T, T, E, T, F, E, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, T, F, E, E, E, F, F] [T, T, E, T, F, F, T, E, E, E, E, F, F] (by decide +kernel) n_114) [[T, T, E, E, F, T, T, F, E, E, E, F, F], [T, T, E, T, F, E, E, F, T, E, E, F, F]] [([T, E, T, T, F, E, T, F, E, E, E, F, F], [T, E, T, T, F, E, T, F, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2878 (And.intro z_2881 trivial))
    (And.intro n_20 trivial)

theorem n_116 : UpperZero (tf [T, T, F, E, E, T, T, F, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, E, E, T, T, F, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2882)) [[T, E, F, T, E, T, T, F, F, E, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2884 trivial)
    trivial

theorem n_117 : UpperZero (tf [T, T, F, E, E, T, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, E, T, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, F, E, E, T, T, F, F, E, E, E, F] [T, T, F, E, E, T, T, F, F, E, E, F, E] (by decide +kernel) n_116) [[T, E, F, T, E, T, T, F, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2887 trivial)
    trivial

theorem n_118 : UpperZero (tf [T, T, E, F, E, T, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, E, T, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, E, F, E, T, T, F, F, E, E, E, F] [T, T, F, E, E, T, T, F, F, E, E, E, F] (by decide +kernel) n_117) [] [([T, E, T, F, E, T, T, F, F, E, E, E, F], [T, F, T, E, E, T, T, F, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_3 trivial)

theorem n_119 : UpperZero (tf [T, T, E, E, F, T, T, F, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, T, F, F, E, E, E, F] (lfZero_of_reply [T, T, E, E, F, T, T, F, F, E, E, E, F] [T, T, E, F, E, T, T, F, F, E, E, E, F] (by decide +kernel) n_118) [] [([T, E, T, E, F, T, T, F, F, E, E, E, F], [T, E, T, F, E, T, T, F, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_4 trivial)

theorem n_120 : UpperZero (tf [T, T, E, E, F, T, F, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, F, E, T, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2889)) [[T, T, E, E, F, E, F, T, T, F, E, E, F], [T, T, E, E, F, T, F, E, E, F, T, E, F]] [([T, E, T, E, F, T, F, E, T, F, E, E, F], [T, E, T, F, E, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2896 (And.intro z_2898 trivial))
    (And.intro n_5 trivial)

theorem n_121 : UpperZero (tf [T, T, E, E, F, T, T, F, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, T, F, E, F, E, E, F] (lfZero_of_reply [T, T, E, E, F, T, T, F, E, F, E, E, F] [T, T, E, E, F, T, T, F, F, E, E, E, F] (by decide +kernel) n_119) [] [([T, E, T, E, F, T, T, F, E, F, E, E, F], [T, E, T, F, E, T, T, F, E, F, E, E, F]), ([T, T, E, E, F, T, E, F, T, F, E, E, F], [T, T, E, E, F, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_6 (And.intro n_120 trivial))

theorem n_122 : UpperZero (tf [T, T, E, E, F, T, T, F, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, T, F, E, E, F, E, F] (lfZero_of_reply [T, T, E, E, F, T, T, F, E, E, F, E, F] [T, T, E, E, F, T, T, F, E, F, E, E, F] (by decide +kernel) n_121) [[T, T, E, E, F, T, E, F, T, E, F, E, F]] [([T, E, T, E, F, T, T, F, E, E, F, E, F], [T, E, T, F, E, T, T, F, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2900 trivial)
    (And.intro n_21 trivial)

theorem n_123 : UpperZero (tf [T, E, T, F, E, T, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, T, F, E, E, E, F, F] (lfZero_of_reply [T, E, T, F, E, T, T, F, E, E, E, F, F] [T, E, T, F, E, T, T, F, E, E, F, E, F] (by decide +kernel) n_21) [[E, T, T, F, E, T, T, F, E, E, E, F, F], [T, E, E, F, T, T, T, F, E, E, E, F, F]] [([T, E, T, F, E, T, E, F, T, E, E, F, F], [T, E, T, F, E, T, E, F, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2903 (And.intro z_2904 trivial))
    (And.intro n_41 trivial)

theorem n_124 : UpperZero (tf [T, T, E, E, F, T, F, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, F, E, T, E, F, E, F] (lfZero_of_reply [T, T, E, E, F, T, F, E, T, E, F, E, F] [T, T, E, E, F, T, F, E, T, F, E, E, F] (by decide +kernel) n_120) [[T, T, E, E, F, E, F, T, T, E, F, E, F], [T, T, E, E, F, T, F, E, E, T, F, E, F]] [([T, E, T, E, F, T, F, E, T, E, F, E, F], [T, E, T, F, E, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2905 (And.intro z_2899 trivial))
    (And.intro n_39 trivial)

theorem n_125 : UpperZero (tf [T, E, T, F, E, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, E, T, F, E, T, F, E, T, E, E, F, F] [T, E, T, F, E, T, F, E, T, E, F, E, F] (by decide +kernel) n_39) [[E, T, T, F, E, T, F, E, T, E, E, F, F], [T, E, E, F, T, T, F, E, T, E, E, F, F], [T, E, T, F, E, E, F, T, T, E, E, F, F]] [([T, E, T, F, E, T, F, E, E, T, E, F, F], [T, E, T, F, E, T, F, E, E, T, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2914 (And.intro z_2920 (And.intro z_2921 trivial)))
    (And.intro n_11 trivial)

theorem n_126 : UpperZero (tf [T, T, E, E, F, T, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, T, F, E, T, E, E, F, F] [T, T, E, E, F, T, F, E, T, E, F, E, F] (by decide +kernel) n_124) [[T, T, E, E, F, E, F, T, T, E, E, F, F], [T, T, E, E, F, T, F, E, E, T, E, F, F]] [([T, E, T, E, F, T, F, E, T, E, E, F, F], [T, E, T, F, E, T, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2928 (And.intro z_2930 trivial))
    (And.intro n_125 trivial)

theorem n_127 : UpperZero (tf [T, T, E, E, F, T, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, T, T, F, E, E, E, F, F] [T, T, E, E, F, T, T, F, E, E, F, E, F] (by decide +kernel) n_122) [] [([T, E, T, E, F, T, T, F, E, E, E, F, F], [T, E, T, F, E, T, T, F, E, E, E, F, F]), ([T, T, E, E, F, T, E, F, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_123 (And.intro n_126 trivial))

theorem n_128 : UpperZero (tf [T, T, F, F, E, T, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2934)) [[T, T, F, F, E, E, T, T, F, E, E, F, E], [T, T, F, F, E, T, E, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2754 (And.intro z_2942 trivial))
    trivial

theorem n_129 : UpperZero (tf [T, T, F, T, F, E, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, F, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_2938)) [[T, T, F, T, F, E, E, E, F, T, E, F, E]] [([T, T, F, E, F, T, E, T, F, E, E, F, E], [T, T, F, F, E, T, E, T, F, E, E, F, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2945 trivial)
    (And.intro n_128 trivial)

theorem n_130 : UpperZero (tf [T, T, F, F, E, T, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, F, E, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, F, E, E, E, F] [T, T, F, F, E, T, E, T, F, E, E, F, E] (by decide +kernel) n_128) [[T, T, F, F, E, E, T, T, F, E, E, E, F], [T, T, F, F, E, T, E, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2778 (And.intro z_2822 trivial))
    trivial

theorem n_131 : UpperZero (tf [T, T, F, T, F, E, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, F, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, F, E, E, E, F] [T, T, F, T, F, E, E, T, F, E, E, F, E] (by decide +kernel) n_129) [[T, T, F, T, F, E, E, E, F, T, E, E, F]] [([T, T, F, E, F, T, E, T, F, E, E, E, F], [T, T, F, F, E, T, E, T, F, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2825 trivial)
    (And.intro n_130 trivial)

theorem n_132 : UpperZero (tf [T, T, F, F, E, T, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, E, F, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, E, F, E, E, F] [T, T, F, F, E, T, E, T, F, E, E, E, F] (by decide +kernel) n_130) [[T, T, F, F, E, E, T, T, E, F, E, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2794 (And.intro z_2803 trivial))
    trivial

theorem n_133 : UpperZero (tf [T, T, F, T, F, E, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, E, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, E, F, E, E, F] [T, T, F, T, F, E, E, T, F, E, E, E, F] (by decide +kernel) n_131) [[T, T, F, T, F, E, E, E, T, F, E, E, F]] [([T, T, F, E, F, T, E, T, E, F, E, E, F], [T, T, F, F, E, T, E, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2807 trivial)
    (And.intro n_132 trivial)

theorem n_134 : UpperZero (tf [T, T, F, F, E, T, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, E, E, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, E, E, F, E, F] [T, T, F, F, E, T, E, T, E, F, E, E, F] (by decide +kernel) n_132) [[T, T, F, F, E, E, T, T, E, E, F, E, F], [T, T, F, F, E, T, E, E, T, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2821 (And.intro z_2823 trivial))
    trivial

theorem n_135 : UpperZero (tf [T, T, F, T, F, E, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, E, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, E, E, F, E, F] [T, T, F, T, F, E, E, T, E, F, E, E, F] (by decide +kernel) n_133) [[T, T, F, T, F, E, E, E, T, E, F, E, F]] [([T, T, F, E, F, T, E, T, E, E, F, E, F], [T, T, F, F, E, T, E, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2826 trivial)
    (And.intro n_134 trivial)

theorem n_136 : UpperZero (tf [T, T, F, F, E, T, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, T, E, E, E, F, F] [T, T, F, F, E, T, E, T, E, E, F, E, F] (by decide +kernel) n_134) [[T, T, F, F, E, E, T, T, E, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2946 (And.intro z_2853 trivial))
    trivial

theorem n_137 : UpperZero (tf [T, T, F, T, F, E, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, T, E, E, E, F, F] [T, T, F, T, F, E, E, T, E, E, F, E, F] (by decide +kernel) n_135) [[T, T, F, T, F, E, E, E, T, E, E, F, F]] [([T, T, F, E, F, T, E, T, E, E, E, F, F], [T, T, F, F, E, T, E, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2856 trivial)
    (And.intro n_136 trivial)

theorem n_138 : UpperZero (tf [T, T, F, F, T, E, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, T, E, F, E, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2829)) [] [([T, T, F, F, E, T, E, T, E, F, E, E, F], [T, T, F, F, E, T, E, T, F, E, E, E, F]), ([T, T, F, F, T, E, E, E, T, F, E, E, F], [T, T, F, F, T, E, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_130 (And.intro n_68 trivial))

theorem n_139 : UpperZero (tf [T, T, F, F, T, E, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, T, E, E, F, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, T, E, E, F, E, F] [T, T, F, F, T, E, E, T, E, F, E, E, F] (by decide +kernel) n_138) [[T, T, F, F, T, E, E, E, T, E, F, E, F]] [([T, T, F, F, E, T, E, T, E, E, F, E, F], [T, T, F, F, E, T, E, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2839 trivial)
    (And.intro n_132 trivial)

theorem n_140 : UpperZero (tf [T, T, F, F, T, E, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, E, T, E, E, E, F, F] [T, T, F, F, T, E, E, T, E, E, F, E, F] (by decide +kernel) n_139) [[T, T, F, F, T, E, E, E, T, E, E, F, F]] [([T, T, F, F, E, T, E, T, E, E, E, F, F], [T, T, F, F, E, T, E, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2861 trivial)
    (And.intro n_134 trivial)

theorem n_141 : UpperZero (tf [T, T, F, T, E, F, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, E, T, E, E, E, F, F] [T, T, F, T, F, E, E, T, E, E, E, F, F] (by decide +kernel) n_137) [[T, T, F, T, E, F, E, E, T, E, E, F, F]] [([T, T, F, E, T, F, E, T, E, E, E, F, F], [T, T, F, F, T, E, E, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2873 trivial)
    (And.intro n_140 trivial)

theorem n_142 : UpperZero (tf [T, T, E, T, F, F, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, F, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, F, E, T, E, E, E, F, F] [T, T, F, T, E, F, E, T, E, E, E, F, F] (by decide +kernel) n_141) [[T, T, E, T, F, F, E, E, T, E, E, F, F]] [([T, E, T, T, F, F, E, T, E, E, E, F, F], [T, E, T, T, F, F, E, T, E, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2954 trivial)
    (And.intro n_27 trivial)

theorem n_143 : UpperZero (tf [T, T, E, E, F, T, F, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, F, T, E, E, F, E, F] ((lfZero_tf_iff _).2 (Or.inl z_2955)) [] [([T, E, T, E, F, T, F, T, E, E, F, E, F], [T, E, T, F, E, T, F, T, E, E, F, E, F]), ([T, T, E, E, F, T, F, E, T, E, F, E, F], [T, T, E, E, F, T, F, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_10 (And.intro n_120 trivial))

theorem n_144 : UpperZero (tf [T, T, F, F, E, T, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, F, T, E, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, F, T, E, E, E, F] [T, T, F, F, E, T, F, E, T, E, E, E, F] (by decide +kernel) n_65) [[T, T, F, F, E, E, T, F, T, E, E, E, F], [T, T, F, F, E, T, E, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2793 (And.intro z_2759 trivial))
    trivial

theorem n_145 : UpperZero (tf [T, T, F, T, F, E, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, F, T, E, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, F, T, E, E, E, F] [T, T, F, T, F, E, F, E, T, E, E, E, F] (by decide +kernel) n_101) [[T, T, F, T, F, E, E, F, E, T, E, E, F]] [([T, T, F, E, F, T, E, F, T, E, E, E, F], [T, T, F, F, E, T, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2763 trivial)
    (And.intro n_144 trivial)

theorem n_146 : UpperZero (tf [T, T, F, F, E, T, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, T, F, E, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, T, F, E, E, F] [T, T, F, F, E, T, E, F, T, E, E, E, F] (by decide +kernel) n_144) [[T, T, F, F, E, E, T, E, T, F, E, E, F], [T, T, F, F, E, T, E, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2820 (And.intro z_2868 trivial))
    trivial

theorem n_147 : UpperZero (tf [T, T, F, T, F, E, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, T, F, E, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, T, F, E, E, F] [T, T, F, T, F, E, E, F, T, E, E, E, F] (by decide +kernel) n_145) [[T, T, F, T, F, E, E, E, E, F, T, E, F]] [([T, T, F, E, F, T, E, E, T, F, E, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2871 trivial)
    (And.intro n_146 trivial)

theorem n_148 : UpperZero (tf [T, T, F, F, E, T, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, T, E, F, E, F] [T, T, F, F, E, T, E, E, T, F, E, E, F] (by decide +kernel) n_146) [[T, T, F, F, E, E, T, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2849 (And.intro z_2852 trivial))
    trivial

theorem n_149 : UpperZero (tf [T, T, F, T, F, E, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, T, E, F, E, F] [T, T, F, T, F, E, E, E, T, F, E, E, F] (by decide +kernel) n_147) [[T, T, F, T, F, E, E, E, E, T, F, E, F]] [([T, T, F, E, F, T, E, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2855 trivial)
    (And.intro n_148 trivial)

theorem n_150 : UpperZero (tf [T, T, F, F, E, T, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, F, E, T, E, E, T, E, E, F, F] [T, T, F, F, E, T, E, E, T, E, F, E, F] (by decide +kernel) n_148) [[T, T, F, F, E, E, T, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, E, T, E, F, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2957 (And.intro z_2869 trivial))
    trivial

theorem n_151 : UpperZero (tf [T, T, F, T, F, E, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, F, E, E, E, T, E, E, F, F] [T, T, F, T, F, E, E, E, T, E, F, E, F] (by decide +kernel) n_149) [[T, T, F, T, F, E, E, E, E, T, E, F, F]] [([T, T, F, E, F, T, E, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2872 trivial)
    (And.intro n_150 trivial)

theorem n_152 : UpperZero (tf [T, T, F, F, T, E, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, T, F, E, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, T, F, E, E, F] [T, T, F, F, T, E, E, F, T, E, E, E, F] (by decide +kernel) n_68) [[T, T, F, F, T, E, E, E, E, F, T, E, F]] [([T, T, F, F, E, T, E, E, T, F, E, E, F], [T, T, F, F, E, T, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2948 trivial)
    (And.intro n_144 trivial)

theorem n_153 : UpperZero (tf [T, T, F, F, T, E, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, T, E, F, E, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, T, E, F, E, F] [T, T, F, F, T, E, E, E, T, F, E, E, F] (by decide +kernel) n_152) [[T, T, F, F, T, E, E, E, E, T, F, E, F]] [([T, T, F, F, E, T, E, E, T, E, F, E, F], [T, T, F, F, E, T, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2860 trivial)
    (And.intro n_146 trivial)

theorem n_154 : UpperZero (tf [T, T, F, F, T, E, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, F, T, E, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, F, T, E, E, E, T, E, E, F, F] [T, T, F, F, T, E, E, E, T, E, F, E, F] (by decide +kernel) n_153) [[T, T, F, F, T, E, E, E, E, T, E, F, F]] [([T, T, F, F, E, T, E, E, T, E, E, F, F], [T, T, F, F, E, T, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2949 trivial)
    (And.intro n_148 trivial)

theorem n_155 : UpperZero (tf [T, T, F, T, E, F, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, F, T, E, F, E, E, T, E, E, F, F] [T, T, F, T, F, E, E, E, T, E, E, F, F] (by decide +kernel) n_151) [[T, T, F, T, E, F, E, E, E, T, E, F, F]] [([T, T, F, E, T, F, E, E, T, E, E, F, F], [T, T, F, F, T, E, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2953 trivial)
    (And.intro n_154 trivial)

theorem n_156 : UpperZero (tf [T, T, E, T, F, F, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, F, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, F, E, E, T, E, E, F, F] [T, T, F, T, E, F, E, E, T, E, E, F, F] (by decide +kernel) n_155) [[T, T, E, T, F, F, E, E, E, T, E, F, F]] [([T, E, T, T, F, F, E, E, T, E, E, F, F], [T, E, T, T, F, F, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2960 trivial)
    (And.intro n_31 trivial)

theorem n_157 : UpperZero (tf [T, T, E, T, F, E, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, F, T, E, E, E, F, F] [T, T, E, T, F, F, E, T, E, E, E, F, F] (by decide +kernel) n_142) [] [([T, E, T, T, F, E, F, T, E, E, E, F, F], [T, E, T, T, F, E, F, T, E, E, F, E, F]), ([T, T, E, E, F, T, F, T, E, E, E, F, F], [T, T, E, E, F, T, F, T, E, E, F, E, F]), ([T, T, E, T, F, E, F, E, T, E, E, F, F], [T, T, E, T, F, F, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_32 (And.intro n_143 (And.intro n_156 trivial)))

theorem n_158 : UpperZero (tf [T, T, E, T, F, E, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, T, E, F, E, E, F, F] [T, T, E, T, F, E, T, F, E, E, E, F, F] (by decide +kernel) n_115) [] [([T, E, T, T, F, E, T, E, F, E, E, F, F], [T, E, T, T, F, E, T, E, F, E, F, E, F]), ([T, T, E, E, F, T, T, E, F, E, E, F, F], [T, T, E, E, F, T, T, F, E, E, E, F, F]), ([T, T, E, T, F, E, E, T, F, E, E, F, F], [T, T, E, T, F, E, F, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_33 (And.intro n_127 (And.intro n_157 trivial)))

theorem n_159 : UpperZero (tf [T, T, E, T, F, E, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, T, E, E, F, E, F, F] [T, T, E, T, F, E, T, E, F, E, E, F, F] (by decide +kernel) n_158) [[T, T, E, E, F, T, T, E, E, F, E, F, F], [T, T, E, T, F, E, E, T, E, F, E, F, F]] [([T, E, T, T, F, E, T, E, E, F, E, F, F], [T, E, T, T, F, E, T, E, E, F, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2984 (And.intro z_2985 trivial))
    (And.intro n_34 trivial)

theorem n_160 : UpperZero (tf [T, T, E, T, F, E, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, T, F, E, E, F, F] [T, T, E, T, F, E, F, T, E, E, E, F, F] (by decide +kernel) n_157) [[T, T, E, E, F, T, E, T, F, E, E, F, F], [T, T, E, T, F, E, E, E, F, T, E, F, F]] [([T, E, T, T, F, E, E, T, F, E, E, F, F], [T, E, T, T, F, E, E, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2983 (And.intro z_2989 trivial))
    (And.intro n_35 trivial)

theorem n_161 : UpperZero (tf [T, T, E, E, F, T, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, T, F, T, E, E, E, F, F] [T, T, E, E, F, T, F, T, E, E, F, E, F] (by decide +kernel) n_143) [[T, E, T, E, F, T, F, T, E, E, E, F, F]] [([T, T, E, E, F, T, F, E, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2993 trivial)
    (And.intro n_124 trivial)

theorem n_162 : UpperZero (tf [T, E, T, F, E, T, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, E, T, F, E, T, E, T, F, E, E, F, F] (lfZero_of_reply [T, E, T, F, E, T, E, T, F, E, E, F, F] [T, E, T, F, E, T, E, T, F, E, F, E, F] (by decide +kernel) n_36) [[E, T, T, F, E, T, E, T, F, E, E, F, F], [T, E, E, F, T, T, E, T, F, E, E, F, F], [T, E, T, F, E, T, E, E, F, T, E, F, F]] [([T, E, T, F, E, E, T, T, F, E, E, F, F], [T, E, T, F, E, E, T, T, F, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3014 (And.intro z_3017 (And.intro z_3031 trivial)))
    (And.intro n_38 trivial)

theorem n_163 : UpperZero (tf [T, T, E, E, F, T, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, E, F, T, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, E, E, F, T, E, T, F, E, E, F, F] [T, T, E, E, F, T, F, T, E, E, E, F, F] (by decide +kernel) n_161) [[T, T, E, E, F, E, T, T, F, E, E, F, F], [T, T, E, E, F, T, E, E, F, T, E, F, F]] [([T, E, T, E, F, T, E, T, F, E, E, F, F], [T, E, T, F, E, T, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3032 (And.intro z_3039 trivial))
    (And.intro n_162 trivial)

theorem n_164 : UpperZero (tf [T, T, E, T, F, E, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, F, E, T, E, E, F, F] [T, T, E, T, F, F, E, E, T, E, E, F, F] (by decide +kernel) n_156) [[T, T, E, T, F, E, F, E, E, T, E, F, F]] [([T, E, T, T, F, E, F, E, T, E, E, F, F], [T, E, T, T, F, E, F, E, T, E, F, E, F]), ([T, T, E, E, F, T, F, E, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2880 trivial)
    (And.intro n_43 (And.intro n_124 trivial))

theorem n_165 : UpperZero (tf [T, T, E, T, F, E, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, F, T, E, E, F, F] [T, T, E, T, F, E, F, E, T, E, E, F, F] (by decide +kernel) n_164) [[T, T, E, T, F, E, E, F, E, T, E, F, F]] [([T, E, T, T, F, E, E, F, T, E, E, F, F], [T, E, T, T, F, E, E, F, T, E, F, E, F]), ([T, T, E, E, F, T, E, F, T, E, E, F, F], [T, T, E, E, F, T, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3071 trivial)
    (And.intro n_49 (And.intro n_126 trivial))

theorem n_166 : UpperZero (tf [T, T, E, T, F, E, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, F, E, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, E, T, F, E, E, T, E, F, E, F, F] [T, T, E, T, F, E, E, T, F, E, E, F, F] (by decide +kernel) n_160) [] [([T, E, T, T, F, E, E, T, E, F, E, F, F], [T, E, T, T, F, E, E, T, E, F, F, E, F]), ([T, T, E, E, F, T, E, T, E, F, E, F, F], [T, T, E, E, F, T, E, T, F, E, E, F, F]), ([T, T, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, T, F, E, E, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_50 (And.intro n_163 (And.intro n_165 trivial)))

theorem n_167 : UpperZero (tf [T, T, E, T, E, F, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, F, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, E, T, E, F, T, E, E, F, E, F, F] [T, T, E, T, F, E, T, E, E, F, E, F, F] (by decide +kernel) n_159) [] [([T, E, T, T, E, F, T, E, E, F, E, F, F], [T, E, T, T, E, F, T, E, E, F, F, E, F]), ([T, T, E, E, T, F, T, E, E, F, E, F, F], [T, T, E, E, T, F, T, E, F, E, E, F, F]), ([T, T, E, T, E, F, E, T, E, F, E, F, F], [T, T, E, T, F, E, E, T, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_51 (And.intro n_88 (And.intro n_166 trivial)))

theorem n_168 : UpperZero (tf [T, T, E, T, E, T, E, F, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, E, T, E, F, E, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, E, T, E, F, E, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, E, T, E, F, E, F, E, F, F], [T, E, T, T, E, T, E, F, E, F, F, E, F]), ([T, T, E, E, T, T, E, F, E, F, E, F, F], [T, T, E, E, T, T, E, F, F, E, E, F, F]), ([T, T, E, T, E, E, T, F, E, F, E, F, F], [T, T, E, T, E, F, T, E, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_52 (And.intro n_89 (And.intro n_167 trivial)))

theorem n_169 : UpperZero (tf [T, T, E, T, T, E, E, E, F, F, E, F, F]) :=
  upperZero_of_pairs [T, T, E, T, T, E, E, E, F, F, E, F, F] (lfZero_of_mirror_dec [T, T, E, T, T, E, E, E, F, F, E, F, F] (by decide +kernel)) [] [([T, E, T, T, T, E, E, E, F, F, E, F, F], [T, E, T, T, T, E, E, E, F, F, F, E, F]), ([T, T, E, T, E, T, E, E, F, F, E, F, F], [T, T, E, T, E, T, E, F, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_53 (And.intro n_168 trivial))

theorem n_170 : UpperZero (tf [T, T, T, F, F, F, E, E, T, F, E, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3075)) [[T, T, T, F, F, F, E, E, E, F, T, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3080 trivial)
    trivial

theorem n_171 : UpperZero (tf [T, T, T, F, F, F, E, T, E, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, E, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3076)) [] [([T, T, T, F, F, F, E, E, T, E, F, E, E], [T, T, T, F, F, F, E, E, T, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_170 trivial)

theorem n_172 : UpperZero (tf [T, T, T, F, F, F, T, E, E, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, E, E, E, F, E] ((lfZero_tf_iff _).2 (Or.inl z_3077)) [] [([T, T, T, F, F, F, E, T, E, E, E, F, E], [T, T, T, F, F, F, E, T, E, E, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_171 trivial)

theorem n_173 : UpperZero (tf [T, T, T, F, F, F, T, E, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, T, E, E, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, F, T, E, E, E, E, E, F] [T, T, T, F, F, F, T, E, E, E, E, F, E] (by decide +kernel) n_172) [[T, T, T, F, F, F, E, T, E, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3085 trivial)
    trivial

theorem n_174 : UpperZero (tf [T, T, T, F, F, E, T, F, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, F, E, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, F, E, E, E, E, F] [T, T, T, F, F, F, T, E, E, E, E, E, F] (by decide +kernel) n_173) [[T, T, T, F, F, E, E, F, T, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3090 trivial)
    trivial

theorem n_175 : UpperZero (tf [T, T, T, F, F, E, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, F, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, F, E, E, E, F] [T, T, T, F, F, E, T, F, E, E, E, E, F] (by decide +kernel) n_174) [[T, T, T, F, F, E, E, T, F, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3094 trivial)
    trivial

theorem n_176 : UpperZero (tf [T, T, T, F, F, E, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, T, E, E, F, E, E, F] [T, T, T, F, F, E, T, E, F, E, E, E, F] (by decide +kernel) n_175) [[T, T, T, F, F, E, E, T, E, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3095 trivial)
    trivial

theorem n_177 : UpperZero (tf [T, E, F, T, T, F, F, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, E, F, T, T, F, F, T, E, E, E, E, F] (lfZero_of_reply [T, E, F, T, T, F, F, T, E, E, E, E, F] [T, F, E, T, T, F, F, T, E, E, E, E, F] (by decide +kernel) n_72) [[E, T, F, T, T, F, F, T, E, E, E, E, F]] [([T, E, F, T, T, F, F, E, T, E, E, E, F], [T, F, E, T, T, F, F, E, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2439 trivial)
    (And.intro n_70 trivial)

theorem n_178 : UpperZero (tf [T, E, F, T, T, F, T, E, F, E, E, E, F]) :=
  upperZero_of_pairs [T, E, F, T, T, F, T, E, F, E, E, E, F] (lfZero_of_reply [T, E, F, T, T, F, T, E, F, E, E, E, F] [T, F, E, T, T, F, T, E, F, E, E, E, F] (by decide +kernel) n_73) [[E, T, F, T, T, F, T, E, F, E, E, E, F]] [([T, E, F, T, T, F, E, T, F, E, E, E, F], [T, E, F, T, T, F, F, T, E, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_2440 trivial)
    (And.intro n_177 trivial)

theorem n_179 : UpperZero (tf [T, T, F, E, T, F, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, F, E, T, F, T, E, E, F, E, E, F] [T, T, F, E, T, F, T, E, F, E, E, E, F] (by decide +kernel) n_75) [] [([T, E, F, T, T, F, T, E, E, F, E, E, F], [T, E, F, T, T, F, T, E, F, E, E, E, F]), ([T, T, F, E, T, F, E, T, E, F, E, E, F], [T, T, F, F, T, E, E, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_178 (And.intro n_138 trivial))

theorem n_180 : UpperZero (tf [T, T, T, F, F, F, E, T, E, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, E, E, F, E] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, E, E, F, E] [T, T, T, F, F, F, E, T, E, E, F, E, E] (by decide +kernel) n_171) [[T, T, T, F, F, F, E, E, T, E, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3084 trivial)
    trivial

theorem n_181 : UpperZero (tf [T, T, T, F, F, F, E, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, T, E, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, T, E, E, E, E, F] [T, T, T, F, F, F, E, T, E, E, E, F, E] (by decide +kernel) n_180) [[T, T, T, F, F, F, E, E, T, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3097 trivial)
    trivial

theorem n_182 : UpperZero (tf [T, T, T, F, F, E, F, T, E, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, F, T, E, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, F, T, E, E, E, E, F] [T, T, T, F, F, F, E, T, E, E, E, E, F] (by decide +kernel) n_181) [[T, T, T, F, F, E, F, E, T, E, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3101 trivial)
    trivial

theorem n_183 : UpperZero (tf [T, T, T, F, F, E, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, F, E, E, E, F] [T, T, T, F, F, E, F, T, E, E, E, E, F] (by decide +kernel) n_182) [[T, T, T, F, F, E, E, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3104 trivial)
    trivial

theorem n_184 : UpperZero (tf [T, T, T, F, F, E, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, T, E, F, E, E, F] [T, T, T, F, F, E, E, T, F, E, E, E, F] (by decide +kernel) n_183) [[T, T, T, F, F, E, E, E, T, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3107 trivial)
    trivial

theorem n_185 : UpperZero (tf [T, T, T, F, E, F, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, T, F, E, F, T, E, E, F, E, E, F] [T, T, T, F, F, E, T, E, E, F, E, E, F] (by decide +kernel) n_176) [] [([T, T, E, F, T, F, T, E, E, F, E, E, F], [T, T, F, E, T, F, T, E, E, F, E, E, F]), ([T, T, T, F, E, F, E, T, E, F, E, E, F], [T, T, T, F, F, E, E, T, E, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_179 (And.intro n_184 trivial))

theorem n_186 : UpperZero (tf [T, T, T, E, F, F, T, E, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, T, E, E, F, E, E, F] (lfZero_of_reply [T, T, T, E, F, F, T, E, E, F, E, E, F] [T, T, T, F, E, F, T, E, E, F, E, E, F] (by decide +kernel) n_185) [[T, T, E, T, F, F, T, E, E, F, E, E, F], [T, T, T, E, F, F, E, T, E, F, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3111 (And.intro z_3126 trivial))
    trivial

theorem n_187 : UpperZero (tf [T, T, T, E, F, F, T, E, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, T, E, E, E, F, E, F] (lfZero_of_reply [T, T, T, E, F, F, T, E, E, E, F, E, F] [T, T, T, E, F, F, T, E, E, F, E, E, F] (by decide +kernel) n_186) [[T, T, E, T, F, F, T, E, E, E, F, E, F], [T, T, T, E, F, F, E, T, E, E, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3129 (And.intro z_3140 trivial))
    trivial

theorem n_188 : UpperZero (tf [T, T, T, E, F, F, T, E, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, T, E, E, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, F, T, E, E, E, E, F, F] [T, T, T, E, F, F, T, E, E, E, F, E, F] (by decide +kernel) n_187) [[T, T, T, E, F, F, E, T, E, E, E, F, F]] [([T, T, E, T, F, F, T, E, E, E, E, F, F], [T, T, F, T, E, F, T, E, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3150 trivial)
    (And.intro n_113 trivial)

theorem n_189 : UpperZero (tf [T, T, T, F, F, F, E, E, T, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, E, F, E, E] (lfZero_of_reply [T, T, T, F, F, F, E, E, T, E, F, E, E] [T, T, T, F, F, F, E, E, T, F, E, E, E] (by decide +kernel) n_170) [[T, T, T, F, F, F, E, E, E, T, F, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3083 trivial)
    trivial

theorem n_190 : UpperZero (tf [T, T, T, F, F, F, E, E, T, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, E, E, F, E] (lfZero_of_reply [T, T, T, F, F, F, E, E, T, E, E, F, E] [T, T, T, F, F, F, E, E, T, E, F, E, E] (by decide +kernel) n_189) [[T, T, T, F, F, F, E, E, E, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3096 trivial)
    trivial

theorem n_191 : UpperZero (tf [T, T, T, F, F, F, E, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, F, E, E, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, F, E, E, T, E, E, E, F] [T, T, T, F, F, F, E, E, T, E, E, F, E] (by decide +kernel) n_190) [[T, T, T, F, F, F, E, E, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3100 trivial)
    trivial

theorem n_192 : UpperZero (tf [T, T, T, F, F, E, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, F, E, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, F, E, T, E, E, E, F] [T, T, T, F, F, F, E, E, T, E, E, E, F] (by decide +kernel) n_191) [[T, T, T, F, F, E, F, E, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3089 trivial)
    trivial

theorem n_193 : UpperZero (tf [T, T, T, F, F, E, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, F, E, E, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, F, E, E, F, T, E, E, E, F] [T, T, T, F, F, E, F, E, T, E, E, E, F] (by decide +kernel) n_192) [[T, T, T, F, F, E, E, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3093 trivial)
    trivial

theorem n_194 : UpperZero (tf [T, T, F, E, T, F, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, F, E, T, F, F, E, T, E, E, E, F] (lfZero_of_reply [T, T, F, E, T, F, F, E, T, E, E, E, F] [T, T, F, E, T, F, F, E, T, E, E, F, E] (by decide +kernel) n_56) [] [([T, E, F, T, T, F, F, E, T, E, E, E, F], [T, F, E, T, T, F, F, E, T, E, E, E, F]), ([T, T, F, E, T, F, F, E, E, T, E, E, F], [T, T, F, F, T, E, F, E, E, T, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_70 (And.intro n_67 trivial))

theorem n_195 : UpperZero (tf [T, T, E, F, T, F, F, E, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, E, F, T, F, F, E, T, E, E, E, F] (lfZero_of_reply [T, T, E, F, T, F, F, E, T, E, E, E, F] [T, T, F, E, T, F, F, E, T, E, E, E, F] (by decide +kernel) n_194) [[T, E, T, F, T, F, F, E, T, E, E, E, F], [T, T, E, F, T, F, F, E, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3155 (And.intro z_3123 trivial))
    trivial

theorem n_196 : UpperZero (tf [T, T, T, F, E, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, F, E, F, E, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, F, E, F, E, F, T, E, E, E, F] [T, T, T, F, F, E, E, F, T, E, E, E, F] (by decide +kernel) n_193) [[T, T, T, F, E, F, E, F, E, T, E, E, F]] [([T, T, E, F, T, F, E, F, T, E, E, E, F], [T, T, E, F, T, F, F, E, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3124 trivial)
    (And.intro n_195 trivial)

theorem n_197 : UpperZero (tf [T, T, T, E, F, F, E, F, T, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, F, T, E, E, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, F, T, E, E, E, F] [T, T, T, F, E, F, E, F, T, E, E, E, F] (by decide +kernel) n_196) [[T, T, E, T, F, F, E, F, T, E, E, E, F], [T, T, T, E, F, F, E, F, E, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3161 (And.intro z_3230 trivial))
    trivial

theorem n_198 : UpperZero (tf [T, T, T, E, F, F, E, E, T, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, E, T, F, E, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, E, T, F, E, E, F] [T, T, T, E, F, F, E, F, T, E, E, E, F] (by decide +kernel) n_197) [[T, T, E, T, F, F, E, E, T, F, E, E, F], [T, T, T, E, F, F, E, E, E, F, T, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3232 (And.intro z_3238 trivial))
    trivial

theorem n_199 : UpperZero (tf [T, T, T, E, F, F, E, E, T, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, E, T, E, F, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, E, T, E, F, E, F] [T, T, T, E, F, F, E, E, T, F, E, E, F] (by decide +kernel) n_198) [[T, T, E, T, F, F, E, E, T, E, F, E, F], [T, T, T, E, F, F, E, E, E, T, F, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3242 (And.intro z_3246 trivial))
    trivial

theorem n_200 : UpperZero (tf [T, T, T, E, F, F, E, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, F, E, E, T, E, E, F, F] [T, T, T, E, F, F, E, E, T, E, F, E, F] (by decide +kernel) n_199) [[T, T, T, E, F, F, E, E, E, T, E, F, F]] [([T, T, E, T, F, F, E, E, T, E, E, F, F], [T, T, F, T, E, F, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3247 trivial)
    (And.intro n_155 trivial)

theorem n_201 : UpperZero (tf [T, T, T, E, F, E, F, E, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, F, E, T, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, F, E, T, E, E, F, F] [T, T, T, E, F, F, E, E, T, E, E, F, F] (by decide +kernel) n_200) [[T, T, T, E, F, E, F, E, E, T, E, F, F]] [([T, T, E, T, F, E, F, E, T, E, E, F, F], [T, T, E, T, F, F, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3249 trivial)
    (And.intro n_156 trivial)

theorem n_202 : UpperZero (tf [T, T, T, E, F, E, T, F, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, T, F, E, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, T, F, E, E, E, F, F] [T, T, T, E, F, F, T, E, E, E, E, F, F] (by decide +kernel) n_188) [] [([T, T, E, T, F, E, T, F, E, E, E, F, F], [T, T, E, T, F, F, T, E, E, E, E, F, F]), ([T, T, T, E, F, E, E, F, T, E, E, F, F], [T, T, T, E, F, E, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_114 (And.intro n_201 trivial))

theorem n_203 : UpperZero (tf [T, T, T, E, F, E, T, E, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, T, E, F, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, T, E, F, E, E, F, F] [T, T, T, E, F, E, T, F, E, E, E, F, F] (by decide +kernel) n_202) [[T, T, T, E, F, E, E, T, F, E, E, F, F]] [([T, T, E, T, F, E, T, E, F, E, E, F, F], [T, T, E, T, F, E, T, F, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3254 trivial)
    (And.intro n_115 trivial)

theorem n_204 : UpperZero (tf [T, F, E, T, F, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, F, E, T, F, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3260)) [[E, F, T, T, F, E, T, T, F, F, E, E, E], [T, F, E, E, F, T, T, T, F, F, E, E, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3284 (And.intro z_3286 trivial))
    trivial

theorem n_205 : UpperZero (tf [T, F, E, T, T, F, E, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, E, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3261)) [[E, F, T, T, T, F, E, T, F, F, E, E, E]] [([T, F, E, T, E, F, T, T, F, F, E, E, E], [T, F, E, T, F, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3285 trivial)
    (And.intro n_204 trivial)

theorem n_206 : UpperZero (tf [T, T, F, F, E, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, E, T, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3287)) [] []
    (by decide +kernel) (by decide +kernel)
    trivial
    trivial

theorem n_207 : UpperZero (tf [T, T, F, E, F, E, T, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, F, E, F, E, T, T, F, F, E, E, E] (lfZero_of_reply [T, T, F, E, F, E, T, T, F, F, E, E, E] [T, T, F, F, E, E, T, T, F, F, E, E, E] (by decide +kernel) n_206) [] [([T, E, F, T, F, E, T, T, F, F, E, E, E], [T, F, E, T, F, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_204 trivial)

theorem n_208 : UpperZero (tf [T, T, F, E, T, F, E, T, F, F, E, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, E, T, F, F, E, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3263)) [] [([T, E, F, T, T, F, E, T, F, F, E, E, E], [T, F, E, T, T, F, E, T, F, F, E, E, E]), ([T, T, F, E, E, F, T, T, F, F, E, E, E], [T, T, F, E, F, E, T, T, F, F, E, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_205 (And.intro n_207 trivial))

theorem n_209 : UpperZero (tf [T, T, F, F, E, T, E, E, F, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, F, E, T, E, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2933)) [[T, T, F, F, E, E, T, E, F, T, F, E, E], [T, T, F, F, E, T, E, E, F, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3292 (And.intro z_3294 trivial))
    trivial

theorem n_210 : UpperZero (tf [T, T, F, T, F, E, E, E, F, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, F, E, E, E, F, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2937)) [[T, T, F, T, F, E, E, E, F, E, F, T, E]] [([T, T, F, E, F, T, E, E, F, T, F, E, E], [T, T, F, F, E, T, E, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3296 trivial)
    (And.intro n_209 trivial)

theorem n_211 : UpperZero (tf [T, T, F, T, E, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, T, F, E, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3264)) [] [([T, T, F, E, T, F, E, T, F, E, F, E, E], [T, T, F, E, T, F, E, T, F, F, E, E, E]), ([T, T, F, T, E, F, E, E, F, T, F, E, E], [T, T, F, T, F, E, E, E, F, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_208 (And.intro n_210 trivial))

theorem n_212 : UpperZero (tf [T, F, E, T, T, F, F, E, E, T, F, E, E]) :=
  upperZero_of_pairs [T, F, E, T, T, F, F, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2353)) [[E, F, T, T, T, F, F, E, E, T, F, E, E], [T, F, E, T, T, F, F, E, E, E, F, T, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3297 (And.intro z_3120 trivial))
    trivial

theorem n_213 : UpperZero (tf [T, T, F, E, T, F, F, E, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, E, T, F, F, E, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_2368)) [[T, T, F, E, T, F, F, E, E, E, F, T, E]] [([T, E, F, T, T, F, F, E, E, T, F, E, E], [T, F, E, T, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3299 trivial)
    (And.intro n_212 trivial)

theorem n_214 : UpperZero (tf [T, T, F, T, E, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, F, T, E, F, E, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3265)) [[T, T, F, T, E, F, E, F, E, E, F, T, E]] [([T, T, F, E, T, F, E, F, E, T, F, E, E], [T, T, F, E, T, F, F, E, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3300 trivial)
    (And.intro n_213 trivial)

theorem n_215 : UpperZero (tf [T, T, T, E, F, F, E, F, E, T, F, E, E]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, F, E, T, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3279)) [[T, T, T, E, F, F, E, F, E, E, F, T, E]] [([T, T, E, T, F, F, E, F, E, T, F, E, E], [T, T, F, T, E, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3335 trivial)
    (And.intro n_214 trivial)

theorem n_216 : UpperZero (tf [T, T, T, E, F, F, E, T, F, E, F, E, E]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, F, E, F, E, E] ((lfZero_tf_iff _).2 (Or.inl z_3280)) [] [([T, T, E, T, F, F, E, T, F, E, F, E, E], [T, T, F, T, E, F, E, T, F, E, F, E, E]), ([T, T, T, E, F, F, E, E, F, T, F, E, E], [T, T, T, E, F, F, E, F, E, T, F, E, E])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_211 (And.intro n_215 trivial))

theorem n_217 : UpperZero (tf [T, T, T, E, F, F, E, T, F, E, E, F, E]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, F, E, E, F, E] (lfZero_of_reply [T, T, T, E, F, F, E, T, F, E, E, F, E] [T, T, T, E, F, F, E, T, F, E, F, E, E] (by decide +kernel) n_216) [[T, T, E, T, F, F, E, T, F, E, E, F, E], [T, T, T, E, F, F, E, E, F, T, E, F, E]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3338 (And.intro z_3353 trivial))
    trivial

theorem n_218 : UpperZero (tf [T, T, T, E, F, F, E, T, F, E, E, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, F, E, E, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, T, F, E, E, E, F] [T, T, T, E, F, F, E, T, F, E, E, F, E] (by decide +kernel) n_217) [[T, T, E, T, F, F, E, T, F, E, E, E, F], [T, T, T, E, F, F, E, E, F, T, E, E, F]] []
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3354 (And.intro z_3148 trivial))
    trivial

theorem n_219 : UpperZero (tf [T, T, T, E, F, F, E, T, E, F, E, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, E, F, E, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, T, E, F, E, E, F] [T, T, T, E, F, F, E, T, F, E, E, E, F] (by decide +kernel) n_218) [[T, T, E, T, F, F, E, T, E, F, E, E, F]] [([T, T, T, E, F, F, E, E, T, F, E, E, F], [T, T, T, E, F, F, E, F, T, E, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3355 trivial)
    (And.intro n_197 trivial)

theorem n_220 : UpperZero (tf [T, T, T, E, F, F, E, T, E, E, F, E, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, E, E, F, E, F] (lfZero_of_reply [T, T, T, E, F, F, E, T, E, E, F, E, F] [T, T, T, E, F, F, E, T, E, F, E, E, F] (by decide +kernel) n_219) [[T, T, E, T, F, F, E, T, E, E, F, E, F]] [([T, T, T, E, F, F, E, E, T, E, F, E, F], [T, T, T, E, F, F, E, E, T, F, E, E, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3356 trivial)
    (And.intro n_198 trivial)

theorem n_221 : UpperZero (tf [T, T, T, E, F, F, E, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, F, E, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, F, E, T, E, E, E, F, F] [T, T, T, E, F, F, E, T, E, E, F, E, F] (by decide +kernel) n_220) [] [([T, T, E, T, F, F, E, T, E, E, E, F, F], [T, T, F, T, E, F, E, T, E, E, E, F, F]), ([T, T, T, E, F, F, E, E, T, E, E, F, F], [T, T, T, E, F, F, E, E, T, E, F, E, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_141 (And.intro n_199 trivial))

theorem n_222 : UpperZero (tf [T, T, T, E, F, E, F, T, E, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, F, T, E, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, F, T, E, E, E, F, F] [T, T, T, E, F, F, E, T, E, E, E, F, F] (by decide +kernel) n_221) [] [([T, T, E, T, F, E, F, T, E, E, E, F, F], [T, T, E, T, F, F, E, T, E, E, E, F, F]), ([T, T, T, E, F, E, F, E, T, E, E, F, F], [T, T, T, E, F, F, E, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_142 (And.intro n_200 trivial))

theorem n_223 : UpperZero (tf [T, T, T, E, F, E, E, T, F, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, T, F, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, T, F, E, E, F, F] [T, T, T, E, F, E, F, T, E, E, E, F, F] (by decide +kernel) n_222) [[T, T, T, E, F, E, E, E, F, T, E, F, F]] [([T, T, E, T, F, E, E, T, F, E, E, F, F], [T, T, E, T, F, E, F, T, E, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3366 trivial)
    (And.intro n_157 trivial)

theorem n_224 : UpperZero (tf [T, T, T, E, F, E, T, E, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, T, E, E, F, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, T, E, E, F, E, F, F] [T, T, T, E, F, E, T, E, F, E, E, F, F] (by decide +kernel) n_203) [] [([T, T, E, T, F, E, T, E, E, F, E, F, F], [T, T, E, T, F, E, T, E, F, E, E, F, F]), ([T, T, T, E, F, E, E, T, E, F, E, F, F], [T, T, T, E, F, E, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_158 (And.intro n_223 trivial))

theorem n_225 : UpperZero (tf [T, T, T, E, F, E, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, E, T, E, E, E, F, F, F] [T, T, T, E, F, E, T, E, E, F, E, F, F] (by decide +kernel) n_224) [[T, T, T, E, F, E, E, T, E, E, F, F, F]] [([T, T, E, T, F, E, T, E, E, E, F, F, F], [T, T, E, T, F, E, T, E, E, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3372 trivial)
    (And.intro n_159 trivial)

theorem n_226 : UpperZero (tf [T, T, T, E, F, E, E, T, E, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, T, E, F, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, T, E, F, E, F, F] [T, T, T, E, F, E, E, T, F, E, E, F, F] (by decide +kernel) n_223) [[T, T, T, E, F, E, E, E, T, F, E, F, F]] [([T, T, E, T, F, E, E, T, E, F, E, F, F], [T, T, E, T, F, E, E, T, F, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3371 trivial)
    (And.intro n_160 trivial)

theorem n_227 : UpperZero (tf [T, T, T, E, F, E, E, F, T, E, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, F, T, E, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, F, T, E, E, F, F] [T, T, T, E, F, E, F, E, T, E, E, F, F] (by decide +kernel) n_201) [[T, T, T, E, F, E, E, F, E, T, E, F, F]] [([T, T, E, T, F, E, E, F, T, E, E, F, F], [T, T, E, T, F, E, F, E, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3373 trivial)
    (And.intro n_164 trivial)

theorem n_228 : UpperZero (tf [T, T, T, E, F, E, E, E, T, F, E, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, E, T, F, E, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, E, T, F, E, F, F] [T, T, T, E, F, E, E, F, T, E, E, F, F] (by decide +kernel) n_227) [[T, T, T, E, F, E, E, E, E, F, T, F, F]] [([T, T, E, T, F, E, E, E, T, F, E, F, F], [T, T, E, T, F, E, E, F, T, E, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    (And.intro z_3375 trivial)
    (And.intro n_165 trivial)

theorem n_229 : UpperZero (tf [T, T, T, E, F, E, E, T, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, F, E, E, T, E, E, F, F, F] (lfZero_of_reply [T, T, T, E, F, E, E, T, E, E, F, F, F] [T, T, T, E, F, E, E, T, E, F, E, F, F] (by decide +kernel) n_226) [] [([T, T, E, T, F, E, E, T, E, E, F, F, F], [T, T, E, T, F, E, E, T, E, F, E, F, F]), ([T, T, T, E, F, E, E, E, T, E, F, F, F], [T, T, T, E, F, E, E, E, T, F, E, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_166 (And.intro n_228 trivial))

theorem n_230 : UpperZero (tf [T, T, T, E, E, F, T, E, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, F, T, E, E, E, F, F, F] (lfZero_of_reply [T, T, T, E, E, F, T, E, E, E, F, F, F] [T, T, T, E, F, E, T, E, E, E, F, F, F] (by decide +kernel) n_225) [] [([T, T, E, T, E, F, T, E, E, E, F, F, F], [T, T, E, T, E, F, T, E, E, F, E, F, F]), ([T, T, T, E, E, F, E, T, E, E, F, F, F], [T, T, T, E, F, E, E, T, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_167 (And.intro n_229 trivial))

theorem n_231 : UpperZero (tf [T, T, T, E, E, T, E, F, E, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, E, T, E, F, E, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, E, T, E, F, E, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, E, T, E, F, E, E, F, F, F], [T, T, E, T, E, T, E, F, E, F, E, F, F]), ([T, T, T, E, E, E, T, F, E, E, F, F, F], [T, T, T, E, E, F, T, E, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_168 (And.intro n_230 trivial))

theorem n_232 : UpperZero (tf [T, T, T, E, T, E, E, E, F, E, F, F, F]) :=
  upperZero_of_pairs [T, T, T, E, T, E, E, E, F, E, F, F, F] (lfZero_of_mirror_dec [T, T, T, E, T, E, E, E, F, E, F, F, F] (by decide +kernel)) [] [([T, T, E, T, T, E, E, E, F, E, F, F, F], [T, T, E, T, T, E, E, E, F, F, E, F, F]), ([T, T, T, E, E, T, E, E, F, E, F, F, F], [T, T, T, E, E, T, E, F, E, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_169 (And.intro n_231 trivial))

theorem n_233 : UpperZero (tf [T, T, T, T, E, E, E, E, E, F, F, F, F]) :=
  upperZero_of_pairs [T, T, T, T, E, E, E, E, E, F, F, F, F] (lfZero_of_mirror_dec [T, T, T, T, E, E, E, E, E, F, F, F, F] (by decide +kernel)) [] [([T, T, T, E, T, E, E, E, E, F, F, F, F], [T, T, T, E, T, E, E, E, F, E, F, F, F])]
    (by decide +kernel) (by decide +kernel)
    trivial
    (And.intro n_232 trivial)

end Cgt.Cert_4_5
