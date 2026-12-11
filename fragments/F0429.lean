-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:243 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If x has exponents c at i and μ is a form of type u at the letter a steps before i, then
μ(φ^{−a}x) lies in every B_dR^+-submodule W containing t^{c_a(v)}B_dR^+ for all allowed
jumps v ≤ u; u itself need not be allowed. -/
theorem excerpt_valueAt_mem_of_hodgeFil_le W (hx : x ∈ withExponents i c) (hμ : μ ∈ formsOfType (i.stepBack a)
  u) (H : ∀ v ∈ L.U (i.stepBack a), v ≤ u → hodgeFil (c a v) ≤ W := by grind [hodgeFil_anti.imp]) :
  valueAt a μ x ∈ W := by_contra fun e ↦ have ⟨_, _, f⟩ := kisinLocAinf_le_fracSpan hx.1.1
  have F m := hodgeFil_anti (le_neg.1 (inf_le_right (b := -m)))
    (valueAt_mem_hodgeFil_of_mem_ainfLattice (Int.leInductionDown hμ (fun v l
    f ↦ formsOfType_subset_pred_of_notMem (fun w ↦ e (H v w l (hx.2 a v w μ f))) f) _ inf_le_left) f
    (smul_mem _ _ hx.1.2))
  have ⟨y, _⟩ := mem_hodgeFil.1 (F 0)
  by simp_all [show y = 0 from eq_zero_of_forall_pow_dvd fun _ ↦
    algebraMap_mem_hodgeFil_iff_xi_pow_dvd.1 (by simp_all)]

end Lift.KummerChart.JumpLattice
end
