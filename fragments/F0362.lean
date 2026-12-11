-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:113 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_p_pow_mul_z_pow_mem_liftIdeal_iff : p ^ c * k.z.1 ^ (p * a) ∈ S.liftIdeal r 1
  (k.letterFrob i) ↔ p ^ c * k.z.1 ^ a ∈ S.liftIdeal r 0 i := by
    simp [← phi_pow_mem_liftIdeal_iff 1, ↓phi_pow_smul_z, ↓smul_mul', ↓smul_pow']

end Lift.KummerChart.PairingSide
