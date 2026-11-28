module

public import Cgt.Cert.Case_4_6.Part4

@[expose] public section

/-! Machine-generated certificate: `T^4 □^6 F^4` is infinitesimal; the lemmas are in `Cgt/Cert/Case_4_6/`. -/

namespace Cgt.Cert_4_6
open Cell Game

theorem infinitesimal : Infinitesimal (tf (start 4 6)) := by
  rw [infinitesimal_start_iff, show start 4 6 = [T, T, T, T, E, E, E, E, E, E, F, F, F, F] from by decide]
  exact n_649

end Cgt.Cert_4_6
