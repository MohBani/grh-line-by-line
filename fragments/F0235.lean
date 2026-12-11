-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:54 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For all a, n there are t_1, …, t_m in Γ' and υ in A_inf such that, for x in 𝒩 and forms μ,
if μ(φ^{−a}x) is in K' modulo t^n, then μφ^{−a} of p^c x + υΣ(t_l − 1)x/(zτ) is in K' modulo
t^{n+1}, c = v_p(n) + d + 3a. -/
lemma excerpt_exists_reaches_depth_succ a n : ∃ m, ∃ t : Fin m → galMonoid, ∃ υ : Ainf, ∀ x ∈ kisinLoc,
  ∀ μ ∈ L.forms, (∃ c : localFieldOf Γ', valueAt a μ x - c ∈ hodgeFil n) → ∃ c : localFieldOf Γ',
  valueAt a μ (p ^ cost a n • x + ∑ l, υ • zTauUnit⁻¹ • (t l • x - x)) - c ∈ hodgeFil (n + 1) := by
  obtain hn | rfl := ne_or_eq n 0
  · let ⟨t, ω, υ, X, hω, hg, ht, hX⟩ := exists_depth_step a hn
    use 1, ![t], -υ, fun x hx μ hμ ⟨c, e⟩ ↦ ⟨p ^ cost a n • c,
      (add_mem_cancel_right (mul_mem_hodgeFil e (phiInvToBdR_mem_hodgeFil_one_iff.2 ht))).1
      ((mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_zTau a) 1).1 ?_)⟩
    have := congr((valueAt a μ $(smul_inv_smul k.zTauUnit (t • x - x)), phiInvToBdR a $hX))
    convert mul_mem_hodgeFil (x := phiInvToBdR a (-υ)) algebraMap_mem_hodgeFil_zero
      (mul_mem_hodgeFil (galMonoid_smul_mem_hodgeFil t (frobE_zpow_mem_hodgeFil a n))
      (smul_sub_mem_hodgeFil_of_valueField t ![1] (mul_mem (zpow_mem (phiInvToBdR_mem_valueField _)
      _) (sub_mem (valueAt_mem_valueField hμ hx) (by simp))) (neg_add_cancel n ▸
      mul_mem_hodgeFil (frobE_zpow_mem_hodgeFil _ _) e) (by simp [*]))) using 1 <;> cases
      n <;> simp [↓zTauUnit_smul, ↓valueAt_smul_sub hx.1 hμ, smul_sub, hω,
      mul_pow, ↓_root_.zpow_neg, galMonoid_smul_localFieldOf, field] at this ⊢ <;> grind
  exact ⟨_, (exists_depth_step_zero a).imp fun t b ↦
    ⟨k.zTau, fun x hx μ hμ ⟨_, e⟩ ↦ BdR.exists_sub_mem_of_smul_sub_mem _ _ fun g ↦ by
    simpa [← zTauUnit_smul, ← add_eq_of_eq_sub (valueAt_smul_sub hx.1 hμ)] using!
      smul_sub_mem_hodgeFil_of_valueField ⟨_, g, rfl⟩ t
      (valueAt_mem_valueField hμ hx) ((sub_mem_iff_left _ algebraMap_mem_hodgeFil_zero).1 e) (b _)⟩⟩

end Lift.KummerChart.JumpLattice
end
