-- Excerpt of grh-compact New/Filling/NearTerms.lean:245 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.NearTerms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace Filling
open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Classical Nat
variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G} {E : Type}
  [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c : S.Classes} {c' : S.Classes} {r : S.GRes}
  {x : Fin (𝔰.ϱ + 1) → E} {y} (v)
attribute [local simp] frameBox frameDisc funext_iff classBasis toBesselH forall_fin_succ'
  besselLatticeBasis Matrix.mul_apply mul_conj'
  Finset.sum_eq_zero_iff_of_nonneg frameImage_one_mulVec mulVec dotProduct Ne.pos splitGram
attribute [local simp ←] pow_add pow_mul mulVec_mulVec

lemma _root_.IsNormalForm.excerpt_ratToInf {j} : IsNormalForm j γ → IsNormalForm j (S.ratToInf γ v)
  | ⟨_, hc, h⟩ => ⟨_, by simpa using congr(Φ v $hc), fun a ↦ (by
  choose x y e h using h a ·; let d := (S.basisScale v (𝔰.besselFrame a) / S.basisScale v ·)
  refine ⟨d ∘ 𝔰.besselFrame * Φ v ∘ x,
    d ∘ 𝔰.besselFrame * Φ v ∘ y, ?_, ?_⟩; convert congr(d * Φ v ∘ $e)
  all_goals simp [mulVec_eq_sum, mul_sum]; grind [basisScale_ne_zero])⟩

end Filling
