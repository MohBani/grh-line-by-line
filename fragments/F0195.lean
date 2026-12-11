-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:216 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_exists_coordRetract : ∃ r : kisinLocAinf →ₗ[k.S] L.kisinLoc, ∀ a, ∀ x ∈ kisinLoc, ∀ m,
  (r ⟨a • x, m⟩).1 = k.coord₀ a • x :=
  span_kisinLoc ▸ (LinearMap.exists_range_eq_graph (f := .prod _ (TensorProduct.lift (.lsmul .. ∘ₗ
  k.coord₀))) (surjective_tensorToSpan _ _) (· - · |>.exists_sum_tmul_eq.rec fun _ ⟨_, v, E⟩ ↦ by
  simpa [eq_add_of_sub_eq E, Subtype.ext_iff] using frame_theorem.1.1 _ _ _ (v · |>.2.imp_left
    (kisinLocAinf_le_fracSpan ·)))).imp fun r e a x m _ ↦ congrArg _ (e.le ⟨a ⊗ₜ ⟨x, m⟩, rfl⟩).symm

end Lift.KummerChart.JumpLattice
end
