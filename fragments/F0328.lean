-- Excerpt of grh-compact New/Lift/CokernelKillers.lean:132 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If f in S lies in the level-one ideal `Lift.KummerChart.PairingSide.liftIdeal` at the letter i
and zτE(s + βf) = α(gf − f) with g in Γ' and s, α, β in A_inf, then s lies in the same ideal
(τ = [ε^{1/p}] − 1; Γ' is the subgroup of the chart). -/
theorem excerpt_mem_liftIdeal_of_derivation α β (g : k.galMonoid) (H : ↑f ∈ S.liftIdeal r 1 i) (e : k.zTau *
  k.E * (s + β * f) = α * (g • f - f)) : s ∈ S.liftIdeal r 1 i := (exists_lift_of_mem_liftIdeal
  H).rec fun t K ↦ (zTau_mul_E_dvd_smul_sub g t).rec fun v hv ↦ mem_liftIdeal_iff.2 ⟨α * v - β * t,
  fun c ↦ (K _ (constantAt_mem_locLetterPart c)).rec fun x ⟨⟨m, o⟩, q⟩ ↦ ⟨_,
  sub_mem (smul_mem _ α (frobEUnit_zpow_mem_withExponents 0 (-1) (smul_sub_mem_zTauUnit_smul_of_deep
  (c := frobExponent 1 1 (stdExponent 0)) m (mem_withExponents_of_mem_hodgeFil
  (smul_sub_mem_withExponents o g) (·.rec (fun u v _ _ e ↦ by simpa [valueAt_smul_sub m.1 e.1] using
  (smul_sub_mem_hodgeFil_of_valueField g ![1] (valueAt_mem_valueField e.1 m) (o.2 0 u v _ e)
  (by simp [dvd_of_mul_left_dvd (zTau_mul_E_dvd_smul_sub ..)])))
  (by simp)))))) (smul_mem _ β o), smul_left_cancel (k.zTauUnit * k.frobEUnit 0) (by
  linear_combination (norm := (simp [k.galMonoid.smul_def, q, frobGroup_smul_smul, mul_smul,
    zTauUnit_smul, smul_comm _ α, smul_sub, constantAt, gal_smul_letterProj]; module)) congr(-($e +
    r * α * $hv) • S.constantAt i c))⟩⟩

end Lift.KummerChart.PairingSide
