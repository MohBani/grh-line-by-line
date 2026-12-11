-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:41 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If x has exponents lo at the letter i (`Lift.KummerChart.JumpLattice.withExponents`) and gx − x
has exponents hi for all g in Γ', then x has exponents hi(a, u) where lo(a, u) > 0 and min(hi(a, u),
0) elsewhere. -/
theorem excerpt_mem_withExponents_of_deep {lo hi} (hx : x ∈ withExponents i lo) (H :
  x ∈ invariantsMod (withExponents i hi)) : x ∈ withExponents i (improvedExponent lo hi) :=
  ⟨hx.1, fun a u v μ e ↦ (BdR.exists_sub_mem_of_smul_sub_mem _ _ fun g ↦ valueAt_smul_sub hx.1.1
  e.1 ▸ (H ⟨_, g, rfl⟩).2 a u v μ e).rec fun _ E ↦ (sub_mem_iff_left _ (qpBar_mem_hodgeFil_iff.2
  (qpBar_mem_hodgeFil_iff.1 ((sub_mem_iff_right _ (hodgeFil_anti inf_le_left
  (hx.2 a u v μ e))).1 (hodgeFil_anti inf_le_right E)) ∘ by lia))).1 (hodgeFil_anti inf_le_left E)⟩

end Lift.KummerChart.JumpLattice
end
