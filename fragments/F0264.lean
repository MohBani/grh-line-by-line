-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:178 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If all allowed jumps are ≤ n, then for each κ some power z^a with (p − 1)a ≤ e(n + κ) lies,
at every letter, in the level-zero ideal `Lift.KummerChart.PairingSide.liftIdeal` of modulus p^κ. -/
lemma excerpt_exists_z_pow_mem_liftIdeal (hn : ∀ i, ∀ u ∈ S.U i, u ≤ n) κ : ∃ a, (∀ i, k.z.1 ^ a ∈
  S.liftIdeal (p ^ κ) 0 i) ∧ a * p ≤ k.e * (n + κ) + a := (exists_minimal_of_wellFoundedLT _
  (radical_le_radical_iff.2 (Ideal.span_le.2 (Set.pair_subset ⟨κ, by simp⟩ ⟨_, mem_iInf.2 fun _ ↦
  mem_liftIdeal_iff.2 ⟨0, fun c ↦ ⟨_, letterProj_mem_withExponents
  (frobKisinAinf_zero.ge (frame_theorem.2.2.1 _ (mk_one_mem_ainfLattice (0, c)))), by simp; rfl⟩⟩⟩))
  (Ainf.mem_radical_of_not_isUnit (by exact k.chart.4) not_p_dvd_tau))).imp fun a m ↦
  ⟨mem_iInf.1 m.1, p.mul_le_of_le_div _ _
  (m.le (by simpa using fun i ↦ (mem_liftIdeal_zero_of_mem_one 0 0 (Nat.mul_div_le ..) (by
  simpa [pow_add] using! (sup_pow_add_le_pow_sup_pow.trans (c := under _ (colon _ {_ ^ a})) (by simp
    [span_singleton_pow, mul_comm (_ ^ n), mul_mem_right, mul_E_pow_mem_liftIdeal_one (mem_iInf.1
    m.1 _) (hn _)]) (Ideal.pow_mem_pow ((Ideal.span_insert ..).le k.z_pow_mem_span) _))))))⟩

end Lift.KummerChart.PairingSide
