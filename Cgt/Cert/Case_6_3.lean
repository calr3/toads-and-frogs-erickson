module

public import Cgt.Cert.Case_6_3.Part3

@[expose] public section

/-! Machine-generated certificate: `T^6 □^3 F^6` is infinitesimal; the lemmas are in `Cgt/Cert/Case_6_3/`. -/

namespace Cgt.Cert_6_3
open Cell Game

theorem infinitesimal : Infinitesimal (tf (start 6 3)) := by
  rw [infinitesimal_start_iff, show start 6 3 = [T, T, T, T, T, T, E, E, E, F, F, F, F, F, F] from by decide]
  exact n_1024

end Cgt.Cert_6_3
