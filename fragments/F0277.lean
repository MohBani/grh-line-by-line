-- Excerpt of grh-compact New/Lift/SparseThickLetters.lean:178 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.SparseThickLetters

namespace Lift.KummerChart.PairingSide
open Finset
variable {p} [j : ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {S S' :
  PairingSide O} (h : S.SidePairing S') {cut T : Letter → Prop} [DecidablePred T] {ε :
  Letter → ℤˣ} {s β : Letter → ℕ} {η V W X κ b n J s₀ G e K : ℕ} (hW : V + 4 * η ≤ W) (hU : ∀ i,
  IsInJumpWindow η (-ε i) (β i) V (S.U i) ∧ IsInJumpWindow η (ε i) (β i) V (S'.U i)) (hX :
  (J + 1 + k.differentExp + p.log (2 * b)) * n + k.differentExp * G ≤ X) (hκ : 12 * (J + 1)
  * X < κ) (hδ : k.e * (2 * b) ≤ p ^ (J + 1) * X) (h₈ : 8 * k.e ≤ p ^ (J + 1)) (hη : 1 ≤ η) (hs : W
  ≤ n ∧ W ≤ G ∧ ∀ i, β i + s i + W ≤ 2 * b) (hy : G ≤ (p - 1) * n) (hK : ∀ i, cut i → s i = 0 ∧ (∀ t
  ∈ Icc 1 J, β ((k.letterFrob ^ t) i) + W ≤ G) ∨ s i < β i ∧ IsUnramified ∧ 5 ≤ p ∧ s₀ ≤
  κ + s i) (hz : 5 ≤ p → ∀ i, β i + W ≤ (p - 3) * s₀) (hβ : β = fun i ↦ ite (T i) b G)
include hs hz hy hδ h₈ hX hκ hK

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let the jump sets of S be bounded by β_i + W ≤ 2b − s_i. Under size inequalities, p^κE^{s_i}
kills (`Lift.KummerChart.PairingSide.KillsCokernel`) at each cut letter i, where either s_i = 0 and
β + W ≤ G at i^{p^t}, 1 ≤ t ≤ J, or the chart is unramified, p ≥ 5, s_i < β_i, s₀ ≤ κ + s_i. -/
theorem excerpt_killsCokernel_at_cut (w : ∀ i n, β i + W ≤ n → ∀ u ∈ S.U i, u ≤ n) i (c : cut i) :
  S.KillsCokernel i κ (s i) := by
  obtain ⟨⟨e, t⟩ | ⟨_, hk, q, e⟩, ⟨a, H, f⟩, hp⟩ :=
    hK i c, exists_z_pow_mem_liftIdeal (w · (2 * b) (by grind)) κ.succ, j.out.one_lt
  have K x (l : p * a ≤ p ^ (J + 1) * x) :
      p ^ (J * X) * k.z.1 ^ (x + n) ∈ S.liftIdeal (p ^ κ.succ) 0 i := by
    clear hδ h₈ hκ hK c e; induction' J with s ih generalizing i x
    exact Ideal.mem_of_dvd _ (by simp_all [pow_dvd_pow, hp.pos, le_add_right]) (H i)
    apply p_pow_mul_z_pow_mem_liftIdeal_iff.1 (mem_liftIdeal_of_mul_E_pow
      (mul_E_pow_mem_liftIdeal_one (ih (by lia) _ (t ·.succ ∘ by simp) _ (by rwa [← mul_assoc]))
      (by tauto)) ⟨?_, ?_⟩) <;> nlinarith [(@sub_one_mul_padicValNat_factorial
      p _ G).trans_le tsub_le_self, p.sub_add_cancel hp.le]
  apply liftIdeal_le_of_p_pow_mem <;> simpa [e] using mem_liftIdeal_zero_of_mem_one _ κ (a := 0)
    bot_le (p_pow_mul_z_pow_mem_liftIdeal_iff.2 (K (2 * X + κ /
    4).succ (by nlinarith [κ.lt_div_mul_add four_pos]))) (by grw [padicValNat_factorial_mul,
    Nat.le_sub_one_of_lt (padicValNat_factorial_lt_of_ne_zero ..)] <;> lia)
  exact killsCokernel_of_isUnramified _ _ (w · _ (by grw [hz q, e])) hk q

end Lift.KummerChart.PairingSide
