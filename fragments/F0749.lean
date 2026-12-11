-- Excerpt of grh-compact New/Filling/BoxPartition.lean:110 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_gram_linkForm_eq_zero_of_le_link [Fintype σ] [Fintype τ]
    {u : Matrix _ σ E} (h : colSpan v ≤ link γ) (h' : colSpan u ≤
  link γ) : vᴴ * S.linkForm * u = 0 := by
  simp; ext; apply mem_link_iff_orthogonal.1 <;> solve_by_elim [Exists.intro, mulVec_single_one]

end
end Filling
end
