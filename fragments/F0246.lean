-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:116 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_gal_smul_mem_kisinLocAinf (hx : x ∈ kisinLocAinf) :
  g • x ∈ kisinLocAinf := have ⟨_, _, rfl⟩ := g
  saturateBy_induction hx (fun _ ↦ le_saturateBy ∘ smul_mem_kisinAinf (by bound)) fun a _ ↦
    mem_saturateBy_of_smul (associated_smul_of_dvd _ (by simp [frobE_dvd_iff,
    (@frobE_dvd_iff p _ k.chart).1])).dvd (by bound) ∘ (frobGroup_smul_smul ..).subst

end Lift.KummerChart.JumpLattice
end
