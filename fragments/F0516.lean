-- Excerpt of grh-compact New/Selmer/CrystallineRank.lean:47 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.CrystallineRank

open Lift crysCocycles Module Set Multiset Finset DFunLike Submodule Finite TensorProduct
variable {ℓ} [ThePrime ℓ] {O : CoeffRing ℓ} {Γ n} [Group Γ] [Fintype n] [𝒥 : OverGp Γ
  ℓ] {R} [CommRing R] [Algebra ℤ_[ℓ] R] {L : GalLattice O Γ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let L be potentially crystalline, ℓ^k Z_f(L) ⊆ S for a submodule S, and 2k·rank L ≤ y. Then
Z_f(L) modulo Z_f(L) ∩ S has normalised length at most y times the index of j(Γ) in the
absolute Galois group of ℚ_ℓ. -/
theorem excerpt_normLength_defect_le {k : ℕ} (hT : IsPotCrys L.ρ) {S} {y : NNReal} (hk :
  finrank O L * (2 * k) ≤ y) (h : ∀ c ∈ crysCocycles L.ρ, (ℓ : ↑O) ^ k • c ∈ S) :
  O.normLength (relLength (crysCocycles L.ρ) S) ≤ 𝒥.toGp.range.index * y := by
  obtain ⟨_, K, r, H⟩ := fg hT, hT.exists_hasJumps (ρ := overZp _) _
  grw [relLength, length_le_of_surjective _ (factor_surjective ((span_smul_eq {(ℓ : ↑O) ^ k}
    ⊤).trans_le ?_)), ← (quotTensorEquivQuotSMul ..).length_eq, (equivFinsuppOfBasisRight (finBasis
    ..)).length_eq, ← hk] <;> simp_all [set_smul_le_iff, submoduleOf]
  exact_mod_cast le_of_mul_le_mul_left (by grw [← mul_assoc, finrank_mul_finrank, (finrank_eq hT
    H).2, countP_le_card, r, ← one_add_mul, Nat.one_le_of_lt (toGp.range.quotient_finite_of_isOpen
    𝒥.2.1).card_pos, ← finrank_mul_finrank _ O]; linarith!) (finrank_pos : _ < finrank ℤ_[ℓ] O)

