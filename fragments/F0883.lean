-- Excerpt of grh-compact New/Filling/Setup.lean:379 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.Setup

noncomputable section
open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Classical Valued
variable (E : Type) [Field E] [CMType E] (𝔰 : Shape)
variable {E 𝔰} (S : Filling E 𝔰) (R : Type) [CommRing R]
namespace Filling
variable [σ : Side] (T : Set (S.G E)) (c : S.Classes) (s : S.GRes) (c' γ v a i j)
  (y : InfinitePlace E → 𝔰.G₁)
omit σ
attribute [local simp] zero_lt_iff forall_fin_succ' splitGram middleGram pow_mul' fieldEq
  discr_ne_zero

lemma excerpt_det_submatrix_realFrameGram_ratToInf {n} [Fintype n] (e : n → _) :
  ((realFrameGram (S.ratToInf γ v)).submatrix e e).det = (∏ a, delta% S.frameScaleSq v (e a)) * Φ v
  ((S.frameProducts γ).submatrix e e).det := by simp [det_apply, sq,
  mul_sum, mul_smul_comm, prod_pow_eq_pow_sum, Equiv.sum_comp _ (𝔰.ϱ - e ·)]

end Filling
end
