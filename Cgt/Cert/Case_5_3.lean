module

public import Cgt.Cert.Case_5_3.Part1

@[expose] public section

/-! Machine-generated certificate: `T^5 □^3 F^5` is infinitesimal; the lemmas are in `Cgt/Cert/Case_5_3/`. -/

namespace Cgt.Cert_5_3
open Cell Game

theorem infinitesimal : Infinitesimal (tf (start 5 3)) := by
  rw [infinitesimal_start_iff, show start 5 3 = [T, T, T, T, T, E, E, E, F, F, F, F, F] from by decide]
  exact n_440

end Cgt.Cert_5_3
