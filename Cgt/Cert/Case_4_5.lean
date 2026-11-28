module

public import Cgt.Cert.Case_4_5.Part1

@[expose] public section

/-! Machine-generated certificate: `T^4 □^5 F^4` is infinitesimal; the lemmas are in `Cgt/Cert/Case_4_5/`. -/

namespace Cgt.Cert_4_5
open Cell Game

theorem infinitesimal : Infinitesimal (tf (start 4 5)) := by
  rw [infinitesimal_start_iff, show start 4 5 = [T, T, T, T, E, E, E, E, E, F, F, F, F] from by decide]
  exact n_233

end Cgt.Cert_4_5
