-- Excerpt of grh-compact New/Filling/Setup.lean:320 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_adelicToInf_apply : (S.adelicToInf γ v).1 i j = (γ.1 i j).1 v *
  (S.basisScale v j / S.basisScale v i) := by simp! [adelicToInf, basisScaleGL, U.map, diagGL]

end Filling
end
