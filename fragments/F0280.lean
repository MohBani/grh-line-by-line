-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:176 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)
variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}
variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_letterProj_mem_withExponents (H : x ∈ frobKisinAinf l) : L.letterProj i x ∈ withExponents i
  (stdExponent l) := mem_withExponents_stdExponent_iff.2 ⟨by simp [letterProj, letterOp, smul_pow,
  End.pow_apply, sum_mem, smul_of_tower_mem, smul_of_tower_mem _ _ (MapsTo.iterate
  (fun _ ↦ mulZeta.wittMap_mem_frobKisinAinf) _ H)], letterProj_mem_letterPart⟩

end Lift.KummerChart.JumpLattice
end
