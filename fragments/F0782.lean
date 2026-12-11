-- Excerpt of grh-compact New/Filling/BoxPartition.lean:300 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.BoxPartition

noncomputable section
open Fin Module Set AddSubgroup Classical ComplexOrder ENNReal Fintype Function IsAdelic Matrix
  NumberField Pointwise QuotientGroup
namespace Filling
variable {E : Type} [Field E] [CMType E] {σ τ : Type} {𝔰 : Shape} {τ' : Type} [Fintype τ']
  (S : Filling E 𝔰) (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ' E) {R : Type _} [CommRing R]
  [StarRing R] {T : 𝔰.Form R} {S' : Filling E 𝔰}
variable {S : Filling E 𝔰} [StablyUnram E] {α ι E' : Type _} [Fintype ι] {A : Set α} [Field E']
  [NumberField E']
variable [IsCMField E'] [StablyUnram E'] {c : (𝔸f E')ˣ} (j : Fin (𝔰.ϱ + 2))

lemma excerpt_submoduleIndex_smul_ne_zero (hc : ↑c ∈ Ô E') :
  submoduleIndex (c • intVectors (Ô E') ι) (intVectors ..) ≠ 0 := mod_cast
  (submoduleIndex_smul_intVectors hc).trans_ne (pow_pos (genIndex_pos c) _).ne'

end Filling
end
