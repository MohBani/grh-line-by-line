-- Excerpt of grh-compact New/Lift/SparseThickLetters.lean:81 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.SparseThickLetters

namespace Lift
open KummerChart JumpLattice WittVector Submodule FrobGroup Module Finset Polynomial LinearMap
  PairingSide algebraMap
variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))
namespace TameChart
variable [Γ] {d : TameChart Γ} {O} {L : d.JumpLattice O} {n m : ℕ} {q : ℤ_[p][X]} {S :
  PairingSide O} (hK : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap _ O)))
include hK

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Tame chart; S a side with jumps ≤ n, and a monic q over Z_p kills (s, 0) on Y. If e ≤ p^m, m(deg
q + 1) ≤ κ and n + κ + 2 < p, then p^κ kills the cokernel
(`Lift.KummerChart.PairingSide.KillsCokernel`) at every letter. -/
lemma excerpt_killsCokernel_of_isKilledBy (hn : ∀ i, ∀ u ∈ S.U i, u ≤ n) (hq : q.Monic) (hm : d.e ≤
  p ^ m) {κ i} (hp : n + κ + 2 < p) (hc : m * (q.natDegree + 1) ≤ κ) : S.KillsCokernel i κ 0 := by
  obtain ⟨⟨ν, h₀, hν⟩, M⟩ := exists_z_pow_mem_liftIdeal hn κ.succ, hq.mul (monic_X_sub_C 1)
  replace hν : ν < d.e := by nlinarith [NeZero.pos d.e]
  set Q := q * _
  replace h₀ := smul_mem _
    (p.cast ^ (m * #{k ∈ Ico ν.succ d.e | (aeval (d.zetaE ^ k) Q).coeff 0 = 0})) (h₀ i)
  induction' ν with n ih
  · apply liftIdeal_le_of_p_pow_mem <;> simpa using mem_liftIdeal_zero_of_mem_one _ _ le_rfl
      (p_pow_mul_z_pow_mem_liftIdeal_iff.2 h₀) (by grw [← card_image_iff.2
      (d.primitive.injOn_pow.mono (by grind)), card_le_degree_of_subset_roots (p := Q.map _)
      (forall_mem_image.2 (by
      simp [aeval_def, hom_eval₂, eval_map, ← WittVector.constantCoeff_apply, map_monic_ne_zero M]
      tauto)), natDegree_map_le, natDegree_mul_le, natDegree_X_sub_C, hc])
  apply ih hν.le
  rw [card_filter, sum_eq_sum_Ico_succ_bot hν] at *
  split
  · exact mem_liftIdeal_zero_of_mem_one _ _ (by lia) (p_pow_mul_z_pow_mem_liftIdeal_iff.2 h₀)
      (by grind [padicValNat_factorial_mul, padicValNat.mul,
      Nat.log_lt_of_lt_pow (by omega) (hν.trans_le hm), Nat.factorial, padicValNat_le_nat_log])
  obtain ⟨u, K⟩ := S.exists_lift_of_mem_liftIdeal (f := p ^ _ * d.z ^ _) h₀
  obtain ⟨w, t, rfl⟩ := d.exists_z_dvd_sub_const u
  refine (smul_mem_iff_of_isUnit _ ((isUnit_of_coeff_zero_ne_zero _ ‹_›).map (algebraMap ..))).1
    (mem_liftIdeal_iff.2 ⟨Q.sum fun k a ↦ a • toGp (d.tameGen ^ k) • t.1 * d.zetaE ^ k, fun c ↦
    (K _ (constantAt_mem_locLetterPart c)).rec fun x ⟨m, f⟩ ↦
    have ⟨X, v, b⟩ := exists_z_smul_eq_sum_tameGen (q := Q) (aeval_linearFrob_extLattice_eq_zero hK)
      ⟨frobKisinAinf_zero.le (mem_withExponents_stdExponent_iff.1 m.2).1, m.1.2⟩
    ⟨_, letterProj_mem_withExponents (frobKisinAinf_zero.ge v),
      (isUnit_WittCFlat_of_not_p_dvd d.not_p_dvd_z).smul_left_cancel.1 ?_⟩⟩)
  linear_combination (norm := simp [f, -map_pow, tameGen_pow_smul_z, fixesLambda_tameGen_pow, smul,
    smul_letterProj (m := inr _) (fixesLambda_tameGen_pow ..),
    aeval_eq_sum_range, mem_letterPart_iff_letterProj.1 letterProj_mem_letterPart, sum_over_range,
    smul_sub, smul_sum, sum_mul, sub_smul, constantAt, ← sum_sub_distrib, sub_add_eq_sub_sub_swap,
    ← sum_add_distrib, frobGroup_smul_smul, sum_smul]) congr(letterProj i (S.projTriv.wittMap $b) -
    $(Q.eval_eq_sum_range 1 ▸ eval_mul_X_sub_C _) • p ^ κ.succ • (w : Ainf) • S.constantAt i c)
  exact sum_eq_zero fun _ _ ↦ by module

end TameChart
end Lift
