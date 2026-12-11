-- Excerpt of grh-compact New/Filling/BoxPartition.lean:102 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.BoxPartition

noncomputable section
open Fin Module Set AddSubgroup Classical ComplexOrder ENNReal Fintype Function IsAdelic Matrix
  NumberField Pointwise QuotientGroup
namespace Filling
variable {E : Type} [Field E] [CMType E] {σ τ : Type} {𝔰 : Shape} {τ' : Type} [Fintype τ']
  (S : Filling E 𝔰) (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ' E) {R : Type _} [CommRing R]
  [StarRing R] {T : 𝔰.Form R} {S' : Filling E 𝔰}
section
attribute [local simp] finAdeleMat_conjTranspose besselLatticeBasis Matrix.mul_apply
  Matrix.mul_assoc linkMatrix toBesselH
variable {σ τ : Type} {S : Filling E 𝔰} (c : S.Classes)
  (t : Matrix 𝔰.BesselIndex σ E) (t' : Matrix 𝔰.BesselIndex τ E) {γ γ' : S.G E}
  {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} {c' : S.Classes}

lemma excerpt_classCoord_gram : (S.classCoord c * finAdeleMat t)ᴴ * (S.latMiddle (𝔸f E)).splitGram *
  (S.classCoord c * finAdeleMat t') = finAdeleMat (tᴴ * S.ratGram * t') := by
    simp [map_splitGram_ratMiddle, ← classCoord_conj_splitGram c]

end
end Filling
end
