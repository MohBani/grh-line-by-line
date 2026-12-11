-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:176 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentLattices

noncomputable section
open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup
variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]
variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)
namespace Lift.KummerChart.JumpLattice
variable {a : ℕ} {i : Letter} {c : ℕ → ℤ → ℤ} {l : ℕ} {n u : ℤ} {L' c' μ} {x : L.Ambient} {g :
  galMonoid} (F : L.Hom L')

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For x in 𝒩 and g in Γ', gx − x is divisible by zτ in A_inf·𝒩, i.e. (gx − x)/(zτ) lies in
A_inf·𝒩: the factor zτ can be split off. -/
theorem excerpt_smul_sub_mem_zTau_kisinLocAinf (g : k.galMonoid) (hx : x ∈ L.kisinLoc) : k.zTauUnit⁻¹ •
  (g • x - x) ∈ kisinLocAinf := saturateBy_induction hx.1 (fun x m b ↦ have ⟨_, γ, rfl⟩ := g
  frame_theorem.1.2.2.2.rec fun u v ↦ le_saturateBy (mem_smul_set_iff_inv_smul_mem.1 (v _ (pow_one
    k.z.1 ▸ k.chart.tau_mul_z_pow_dvd) _ (sub_mem (smul_mem_kisinAinf (by bound) m) m) fun μ e ↦
    map_sub μ .. ▸ form_gal_smul ⟨_, γ, rfl⟩ e.1 (kisinAinf_le_fracSpan
    m) ▸ pow_smul_gal_sub_mem_span_of_dvd (k.tau_mul_z_dvd_smul_sub (fixes _)) (u μ e x ⟨m, b.2⟩))))
  (fun a y H e ↦ (zTau_mul_E_dvd_smul_sub g (k.frobE a)).rec
  fun c f ↦ by simpa [smul_distrib_smul, eq_add_of_sub_eq' f, add_smul, mul_assoc, mul_smul k.zTau,
  ← zTauUnit_smul, add_sub_right_comm, ← smul_sub, smul_comm _ (k.frobE a).1,
  frobE_smul_mem_kisinLocAinf_iff, add_mem_cancel_right,
  smul_mem, gal_smul_mem_kisinLocAinf e.1] using H (smul_mem _ _ e)) hx

end Lift.KummerChart.JumpLattice
end
