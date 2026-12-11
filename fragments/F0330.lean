-- Excerpt of grh-compact New/Curve/ConjugatesOfJets.lean:121 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ConjugatesOfJets

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype
variable {P s n n'} [Fintype n] [Fintype n'] {κ e ea eb c K} {a b : AutChar (Parameters.E P s)} {ψ
  ψ'} {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'} {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ :
  IsLiftWeight n n' κ eb e} {S} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S) {ε :
  n → ℤˣ} (V : Space (Parameters.E P s) n ε)
namespace Parameters

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Theta kernel of scale c, Ψ in Std_δ, x, y integral above p, d equal to diag(u_τ) under
`adeleExtension` at each τ. If all jet entries of all f in Std_δ, weighted by the u_τ, have
p-adic norm ≤ B, then ω(1, xdy)Ψ multiplies gauges by at most max(B, 0). -/
theorem excerpt_mem_raises_of_jet_bound {Ψ δ} (hΦ : Ψ.1 ∈ standardData _ δ) {x d y} (hx :
  x ∈ integralAbove _ p) (hy : y ∈ integralAbove _ p) {u : _ → _} (hu : ∀ τ, d.1.1.map
  (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ)) {B} (h : ∀ f ∈ standardData _ δ, ∀ i' i,
  (∏ τ, (∏ b, ‖u τ b‖) ^ ea τ * ∏ h, ∏ j, ∏ t, ‖u τ ((i' τ).1 h j t)‖) * ‖ιₚ (schurJet κ
  (((stdSpace _ n).hom (stdSpace ..)).jetSeries c f) i' i)‖ ≤ B) : let k := thetaKernel hκ c ha hb K
  k.ω (1, x * d * y) Ψ ∈ k.raises 1 1 B := fun g g' ξ ↦ by
  obtain ⟨⟨γ, k, -⟩, ε, _, hd⟩ := exists_mul_mem_integralAbove p g 1,
    exists_mul_mem_integralAbove p (g' * x * d) d
  rw [← weylGauge_embFin, ← Kernel.equivariant _ γ ε, ← weylGauge_mul _ (div_mem hx hd),
    ← weylGauge_embFin _ γ, ← weylGauge_mul _ (inv_mem k)]
  simp_all (maxDischargeDepth := 4) [-smul_mulVec, thetaKernel, rep_apply_apply, ιₚ.map_mulVec,
    ← mul_assoc, weylGauge, comp_def, weylRep, norm_mulVec_le, Units.smul_def, mul_mem,
    schur_diagonal_eq_prod, pairWeil_mem_standardData ha hb]

end Parameters
