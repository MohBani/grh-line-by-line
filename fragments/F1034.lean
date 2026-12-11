-- Excerpt of grh-compact New/Filling/Setup.lean:175 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.Setup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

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

@[simp] lemma excerpt_kappa_ne_zero : S.kappa v ≠ 0 := by simp [← ofReal_ne_zero, coe_kappa]

end Filling
end
