-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:149 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For the ideals J_l = `Lift.KummerChart.PairingSide.liftIdeal` with one modulus r: if p^c z^n
lies in J_1 at the letter i^p, pa ≤ n and c + v_p(n!) ≤ κ + v_p((pa)!), then p^κ z^a lies in J_0 at
i. -/
theorem excerpt_mem_liftIdeal_zero_of_mem_one c κ (hm : p * a ≤ n) (H :
  ↑(p ^ c * k.z ^ n) ∈ S.liftIdeal r 1 (k.letterFrob i)) (e : c + padicValNat p
  n.factorial ≤ κ + padicValNat p (p * a).factorial) : p ^ κ * k.z.1 ^ a ∈ S.liftIdeal r 0 i := by
  induction' hm with n _ ih generalizing c
  exact mem_of_dvd _ (by simp_all) (p_pow_mul_z_pow_mem_liftIdeal_iff.1 H)
  obtain ⟨⟨t, _⟩, α, β, E⟩ := exists_smul_z 1,
    k.exists_tau_mul_E_eq_mul_epsTilt_pow_sub n.succ_ne_zero
  erw [padicValNat.mul (by simp) (by positivity), ← add_assoc] at e
  exact ih _ (mem_liftIdeal_of_derivation α β ⟨_, t, rfl⟩ H (by simp_all; grobner)) e

end Lift.KummerChart.PairingSide
