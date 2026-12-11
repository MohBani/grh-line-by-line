-- Excerpt of grh-compact New/Selmer/CrystallineRank.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.CrystallineRank

open Lift crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct
variable {ℓ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ n} [Group Γ] [Fintype n] [𝒥 : OverGp Γ
  ℓ] {R} [CommRing R] [Algebra ℤ_[ℓ] R] {L : GalLattice O Γ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let j identify Γ with the local Galois group of E at e, and L be potentially crystalline
with jumps J(ι⁻¹g⁻¹e) at each coefficient embedding g. Then rk Z_f(L) is rk L plus the
number of negative jumps, summed over the embeddings ι⁻¹g⁻¹e. -/
theorem excerpt_finrank_crysCocycles_eq_add_neg_jumps [TopologicalSpace Γ] {E} [Field E] [UnramCMField E] {e :
  E →+* _} [PadicIso ℓ] (hj : IsCompletionGroup e 𝒥.toGp) (h : IsPotCrys L.ρ) {J : _ → _} (hJ : ∀ g,
  HasJumps L.ρ (coeffEmb O g) (J (complexEmbOf e g))) : finrank O (crysCocycles L.ρ) =
  finrank O L + ∑ σ with ∃ g, complexEmbOf e g = σ, (J σ).countP (· < 0) := have := fg h
  Nat.mul_left_cancel (card_pos_iff.2 ⟨coeffEmb O 1⟩) (by
    choose s _ using @coeffEmb_surjective _ _ O
    choose K _ hK using h.exists_hasJumps
    simpa [(finrank_eq h (J := univ.sum K) (by simp [h.sum_jump_eq_jump_overZp, count_sum',
      ← hK _ ·])).2, hj.index_eq_card_range, mul_add, finrank_mul_finrank, ← coe_countPAddMonoidHom,
      sum_set_coe, ← filter_mem_univ_eq_toFinset, (Multiset.ext' fun u ↦ hK .. ▸ hJ · u), fun g ↦
      (by simp [Function.Injective, Subtype.ext_iff, ← apply_rangeSplitting,
      hj.complexEmbOf_eq_iff] : ((⟨_, ·, rfl⟩) <| rangeSplitting (complexEmbOf e) · *
      g).Injective).bijective_of_finite.sum_comp (J ·)] using congrArg (countP _)
      (congr(∑ y, $((by intro; simp_all [coeffEmb, ext_iff]; grind : (coeffEmb O <| rangeSplitting
      (complexEmbOf e) y * s ·).Injective).bijective_of_finite.sum_comp K)).symm.trans sum_comm))

