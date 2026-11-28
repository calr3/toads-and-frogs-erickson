module

public import Cgt.Cert.Case_3_11.Part1

@[expose] public section

/-! Machine-generated certificate: `T^3 □^11 F^3` is infinitesimal; the lemmas are in `Cgt/Cert/Case_3_11/`. -/

namespace Cgt.Cert_3_11
open Cell Game

theorem infinitesimal : Infinitesimal (tf (start 3 11)) := by
  rw [infinitesimal_start_iff, show start 3 11 = [T, T, T, E, E, E, E, E, E, E, E, E, E, E, F, F, F] from by decide]
  exact n_0

end Cgt.Cert_3_11
