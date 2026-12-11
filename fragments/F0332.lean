-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:87 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_mul_E_pow_mem_liftIdeal_one (H : s ∈ S.liftIdeal r 0 i) (hn : ∀ u ∈ S.U i, u ≤ n) :
    s * k.E ^ n ∈ S.liftIdeal r 1 i := mem_liftIdeal_iff.2 ((mem_liftIdeal_iff.1 H).imp' (· * _ ^ n)
  fun _ ↦ forall_imp fun _ ⟨_, s, q⟩ ↦ ⟨_, frobEUnit_zpow_mem_withExponents 0 n s
  (by rintro ⟨⟩ <;> simp_all), by simp [*, frobEUnit_pow_smul]; module⟩)

end Lift.KummerChart.PairingSide
