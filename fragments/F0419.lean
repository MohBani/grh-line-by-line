-- Excerpt of grh-compact New/Curve/ConjugatesOfJets.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If the finite adelic unitary element g is integral above p, then ω(1, g) maps the standard
data `Parameters.standardData` of V, for ι: ℂ → ℂ_p and δ, into itself. -/
theorem excerpt_omega_mem_standardData {ε} {V : Space (E P s) n ε} {p : ℕ} [q : Fact p.Prime] [PadicPlace p]
  {δ f g} (hg : g ∈ integralAbove n p) (hf : f ∈ standardData V δ) : V.ω (1,
  g) f ∈ standardData V δ := have m {x} (h : x ∈ integralAfter ..) :
    g.1.1 *ᵥ x ∈ integralAfter .. := fun i w e ↦ by simpa [Finset.mul_sum,
    mulVec, dotProduct, mul_left_comm] using! (mulVec_mem_intVectors_iff (hg w e)).2 (h · w e) i
  span_induction (by simp [intVacuum, omega_vacElem_sum,
    smul_comm (_ ^ _)]; exact fun _ h ↦ smul_mem _ (⟨_, show ‖_‖ ≤ 1 by simp_all
    [norm_finMultiplier_eq_one, ← Complex.mul_conj', ← finMultiplier_inv]⟩ : embValRing) (by
    simpa only [← map_smul, smul_finsum] using! finHeisOp_mem_standardData (m h) (finsum_induction _
      (by simp) (by bound) fun q ↦ subset_span ⟨_, m (integralAfter.of_integral q.out.2), rfl⟩)))
    (by simp) (by aesop) (by aesop) hf

end Parameters
