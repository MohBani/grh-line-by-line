-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:170 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentLattices

noncomputable section
open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup
variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]
variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)
namespace Lift.KummerChart.JumpLattice
variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_smul_sub_mem_withExponents (hx : x ∈ withExponents i c) (g : k.galMonoid) : g • x - x ∈
  withExponents i c := show _ ∧ _ by simp_all [withExponents, formsOfType, gal_smul_mem_letterPart,
  ↓valueAt_smul_sub, sub_mem_iff_left, galMonoid_smul_mem_hodgeFil, gal_smul_mem_kisinLocAinf]

end Lift.KummerChart.JumpLattice
end
