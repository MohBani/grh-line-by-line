-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:106 at commit 72fead1, modified as described in REFERENCE.md.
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
lemma excerpt_phi_pow_mem_liftIdeal_iff l : FrobGroup.φ ^ l • s ∈ S.liftIdeal r l ((letterFrob ^ l) i) ↔
  s ∈ S.liftIdeal r 0 i := mem_liftIdeal_iff.trans (by
  simp_rw +singlePass [(MulAction.surjective (FrobGroup.φ ^ l)).exists]
  simp [smul_left_cancel_iff, mem_liftIdeal_iff, mem_withExponents_stdExponent_iff, frobKisinAinf,
    ← phi_pow_smul_constantAt, smul_comm r, ← smul_sub, ← frobGroup_smul_smul,
    phi_pow_smul_mem_letterPart_iff, -nsmul_eq_mul])

end Lift.KummerChart.PairingSide
