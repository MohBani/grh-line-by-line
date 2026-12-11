-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:162 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If p^c z^a E^n lies in the level-one ideal `Lift.KummerChart.PairingSide.liftIdeal` at the
letter i, then so does p^b z^κ whenever b ≥ c + dn + v_p(n!) and κ ≥ a + n, where
d = `Lift.KummerChart.differentExp`. -/
lemma excerpt_mem_liftIdeal_of_mul_E_pow {b} (H : ↑(p ^ c * k.z ^ a * k.E ^ n) ∈ S.liftIdeal r 1 i) (e :
  c + k.differentExp * n + padicValNat p
  n.factorial ≤ b ∧ a + n ≤ κ) : p ^ b * k.z.1 ^ κ ∈ S.liftIdeal r 1 i := by
  induction' n with n ih generalizing a c
  exact mem_of_dvd _ (by simp_all) H
  refine @ih a.succ (c + cost 0 n.succ) ?_
    (by clear H; grind [cost, padicValInt, Nat.factorial, padicValNat.mul])
  obtain ⟨g, ω, υ, _, _, -, ⟨b, R⟩, Q⟩ := exists_depth_step 0 n.cast_add_one_ne_zero
  have ⟨v, _⟩ := zTau_mul_E_dvd_smul_sub g k.z
  have ⟨t, _⟩ := sub_one_dvd_pow_sub_one (1 + tau * k.E * v) a
  refine mem_liftIdeal_of_derivation (k.z * υ) (k.z * b + υ * v * t * ω ^ n.succ) g H ?_
  simp_all [zpow_add, sub_eq_iff_eq_add', mul_assoc, ← mul_one_add, mul_comm tau]
  grobner

end Lift.KummerChart.PairingSide
