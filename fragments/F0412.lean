-- Excerpt of grh-compact New/Rows/CartanIntegrality.lean:56 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.CartanIntegrality

namespace DividedSplitting
open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus
attribute [local simp ←] map_inv coe_units_inv
variable {E r n N m a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m]
  [Fintype a] [Fintype l] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) {p}
  [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M] (hM : ↑M ∈ (O.levelModulus 1 false).ideal)
include hM

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let L be glued for s and M ≠ 0 an integer in the ideal of the chosen places. The p-adic
gauge of y·η at (h₁, h₂)γ is at most |M|_p^(−loss) times the gauges of y at h₁ and of η̄ at
h₂, the latter for the conjugate embedding. -/
theorem excerpt_weylGauge_cartanProduct_le {s L} (H : V.IsGlued s L) h y η :
  weylGauge O.κ O.detExp (U.block V.ε h * L.γ) (cartanProduct V.ε 1 y η) ≤ ‖(M : ℂ_[p])‖⁻¹ ^
  V.loss * (weylGauge _ 0 h.1 y * weylGauge (ι := ⟨ιₚ.comp conj⟩) _ 0 h.2 (star η)) := by
  unfold loss weylGauge; grw (transparency := default) [sum_add_distrib, pow_add, mul_mul_mul_comm,
    map_cartanProduct, (by aesop : ιₚ ∘ η = ιₚ.comp conj ∘ star η), weylRep_cartanProduct,
    @norm_mulVec_le, one_mul]
  apply norm_mul_le_of_le <;> apply (pi_norm_comp_le (_ *ᵥ _) _).trans
  apply V.norm_schur_inv_cols_le_weylGauge hM L _ H.exists_cols_eq_zero
  any_goals
    convert! ← V.norm_schur_inv_cols_le_weylGauge (ι :=
      ⟨ιₚ.comp conj⟩) hM L ..; rw [U.inv_val_eq_conjTranspose]; ext
    apply (adeleExtension_star ..).trans congr(adeleExtension $(RingHom.ext _) _)
  all_goals simp [reindex_equiv V.ε, entrywise, inclMatrix, V.low, HasColumnsBelow,
    norm_intCast_le_one, @starRingEnd_apply E]

end DividedSplitting
