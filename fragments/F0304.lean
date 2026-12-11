-- Excerpt of grh-compact New/Lift/LongGap.lean:453 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.LongGap

open Algebra Finset IsDiscreteValuationRing LinearMap Module Polynomial Submodule Lift.Pairing
  Lift.KummerChart.JumpLattice
namespace Lift.KummerChart
variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L : JumpLattice O} {x :
  L.Ambient} {l A : ℕ} {i : Letter} {o : ℤ → ℤ} {S : PairingSide O} (hl : 0 < l) (l : ℕ)
open algebraMap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For l > 0, let x in φ^l M have form values in the field 𝒦₀ that are Γ'-invariant modulo t^A.
Then its projection to i lies in φ^{l*}N, with depth A at E and the standard exponents of
level l elsewhere. -/
theorem JumpLattice.excerpt_letterProj_mem_constantsModE {l : ℕ} (hl : 0 < l) i
    (H : x ∈ L.valueFieldPoints (frobKisinAinf l) ∧ ∀ μ ∈ L.forms, ∀ g : k.Γ', toGp g • μ x - μ x ∈
  hodgeFil A) : L.letterProj i x ∈ L.constantsModE l A i := (fun y ↦ ⟨y, fun ⟨_, γ, rfl⟩ ↦
  mem_withExponents_of_mem_hodgeFil (smul_sub_mem_withExponents y.2 _) (·.rec (fun _ _ _ _ m ↦ by
  simpa [shiftedStd, stdExponent, hl, ↓valueAt_smul_sub y.1.1 m.1] using!
    H.2 _ (comp_letterProj_mem_forms m.1) γ) (by simp))⟩) (letterProj_mem_of_valueFieldPoints H.1)

end Lift.KummerChart
