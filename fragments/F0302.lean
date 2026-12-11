-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:192 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.CokernelKillers

open Finset Int Ideal Submodule Lift.KummerChart.JumpLattice
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O} {S :
  Lift.KummerChart.PairingSide O} {r l : ℕ} {i : Lift.KummerChart.Letter} {a c n κ : ℕ} {f :
  k.S} {s : Ainf} {L : Lift.KummerChart.JumpLattice O}
namespace Lift.KummerChart.PairingSide
attribute [local simp] Chart.frobE p_pow_mem_liftIdeal_self stdExponent zTau mul_dvd_mul mul_pow
  pow_dvd_pow pow_mul

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Unramified chart, p ≥ 5: if all allowed jumps are ≤ (p − 3)(s + t), then p^s E^t times the part
of A_inf ⊗ C at the letter i lifts to the extension's module of standard exponents of level 0. -/
lemma excerpt_killsCokernel_of_isUnramified (s t : ℕ) (hn : ∀ i, ∀ u ∈ S.U i, u ≤
  ↑((p - 3) * (s + t))) (hk : IsUnramified) (hp : 5 ≤ p) :
  S.KillsCokernel i s t := (exists_z_pow_mem_liftIdeal hn (s + t).succ).rec fun b ⟨H, e⟩ ↦ by
  simp_all [IsUnramified, KillsCokernel, add_pow, Finset.mul_sum]
  have K m := mem_liftIdeal_zero_of_mem_one 0 (s + t - m) (mul_le_mul_right (b.le_max_right m) p)
    (p_pow_mul_z_pow_mem_liftIdeal_iff.2 (mem_of_dvd _ (by simp) (H i)))
    (by grind [padicValNat_factorial_mul,
    @Nat.lt_of_mul_lt_mul_left (p - 2) (b + padicValNat p b.factorial) (s + t).succ (by
    obtain ⟨⟨P, rfl⟩, _⟩ := hp.dest, @sub_one_mul_padicValNat_factorial p _ b; lia)])
  exact liftIdeal_le_of_p_pow_mem (by simpa using K 0)
    (sum_mem fun m _ ↦ mem_of_dvd _ (by grw [add_tsub_le_assoc]; ring_nf; simp) (K m))

end Lift.KummerChart.PairingSide
