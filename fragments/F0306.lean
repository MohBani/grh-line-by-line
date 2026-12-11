-- Excerpt of grh-compact New/Curve/ConjugatesOfJets.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If d·f lies in `Parameters.standardData` N, c is p-adically integral, and d(N·P.d)^L divides M,
L = `boxes` κ |n′|, then the theta kernel of scale c·per with datum M·f does not increase
p-adic gauges (`Kernel.raises`). -/
theorem excerpt_mem_raises_of_dvd {N d M : ℕ} [NeZero N] f (hf :
  (d : ℂ) • f.1 ∈ standardData _ N) (hc : ‖ιₚ c‖ ≤ 1) (hM : d * (N * P.d) ^ boxes κ (card n') ∣ M) :
  (M : ℂ) • f ∈ (thetaKernel hκ (c * P.jetScale s) ha hb K).raises 1 1 1 := by
  rw [hM.choose_spec, mul_rotate, Nat.cast_mul, mul_smul]
  use Kernel.smul_mem_raises _ (mem_raises_of_standardData out hf)
    (by have := @ne ℕ _; grw [hc]; simp [IsUltrametricDist.norm_natCast_le_one, mul_pow, field, *])

end Parameters
