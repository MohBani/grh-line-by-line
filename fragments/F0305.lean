-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:95 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Nakayama step: if p^c lies in the ideal J_l(i) taken modulo p^{c+1}
(`Lift.KummerChart.PairingSide.liftIdeal`), then this ideal is contained in the ideal taken modulo
0, of the multipliers that lift constants exactly. -/
theorem excerpt_liftIdeal_le_of_p_pow_mem (H : p.cast ^ c ∈ S.liftIdeal (p ^ (c + 1)) l i) :
  S.liftIdeal (p ^ (c + 1)) l i ≤ S.liftIdeal 0 l i := by
  have := smul_le_of_le_smul_of_le_jacobson_bot (N :=
    S.liftIdeal 0 l i) (fg_span_singleton (p.cast ^ c)) (IsAdicComplete.le_jacobson_bot (span {↑p}))
  simp_all [liftIdeal, span_mul_span', pow_succ', sup_comm]

end Lift.KummerChart.PairingSide
