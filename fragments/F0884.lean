-- Excerpt of grh-compact New/Filling/Setup.lean:375 at commit 72fead1, modified as described in REFERENCE.md.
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

@[simp] lemma excerpt_realFrameGram_ratToInf : ∀ a b, realFrameGram (S.ratToInf γ v) a b =
  ↑(S.kappa v ^ (𝔰.ϱ - a) * S.kappa v ^ (𝔰.ϱ - b) /
  S.N) * Φ v (S.frameProducts γ a b) := by simp [frameGram, mul_apply, basisScale, ← ofReal_pow]

end Filling
end
