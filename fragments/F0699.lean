-- Excerpt of grh-compact New/Filling/NearTerms.lean:285 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.NearTerms

namespace Filling
open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Classical Nat
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)
attribute [local simp] frameBox frameDisc funext_iff classBasis toBesselH forall_fin_succ'
  besselLatticeBasis Matrix.mul_apply mul_conj'
  Finset.sum_eq_zero_iff_of_nonneg frameImage_one_mulVec mulVec dotProduct Ne.pos splitGram
attribute [local simp ←] pow_add pow_mul mulVec_mulVec
variable (k : γ ∈ S.termsOver c r c') (l : Fin (𝔰.ϱ + 1 + 1))
  (w : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)) (b : Fin (𝔰.ϱ + 1))

lemma excerpt_tailScale_pow_four : S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E) := by
  erw [← rpow_mul_natCast, ← rpow_natCast] <;> grind [thousand_le_b]

end Filling
