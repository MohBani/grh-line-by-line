-- Excerpt of grh-compact New/Lift/SparseThickLetters.lean:43 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.SparseThickLetters

namespace Lift
open KummerChart JumpLattice WittVector Submodule FrobGroup Module Finset Polynomial LinearMap
  PairingSide algebraMap
variable {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p))
namespace TameChart
variable [Γ] {d : TameChart Γ} {O} {L : d.JumpLattice O} {n m : ℕ} {q : ℤ_[p][X]} {S :
  PairingSide O} (hK : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap _ O)))

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a tame chart and q = ∑ a_k X^k in Z_p[X]: if q(β_{s,0}) = 0 on B ⊗ L (β = `linearFrob`,
s = `tameGen`), then ∑ a_k s^k
maps the Kisin module N into z·M, with M = `Lift.KummerChart.JumpLattice.kisinAinf`. -/
theorem excerpt_exists_z_smul_eq_sum_tameGen (r : aeval (linearFrob L.ρ d.tameGen 0) q = 0) {x} (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf, d.z.1 • y = ∑ k ∈ range (q.natDegree + 1), q.coeff k • inr (d.tameGen ^ k) • x :=
    have n g := (d.normal.1 · · g)
    frame_theorem.1.2.2.2.elim fun u v ↦ v _ d.z_dvd_of_dvd_E_pow_mul _ (by
    simp [↓sum_mem, ↓smul_of_tower_mem, ↓smul_mem_kisinAinf (n _) hx.1]) fun μ ⟨hl, l, E⟩ ↦ by
  let Λ g := (DistribSMul.toLinearMap _ _ (toGp g)⁻¹ ∘ₗ l ∘ₗ overZp L.ρ g).liftBaseChange Bcris
  have A g g' y : Λ g' (tensorAction _ (toGp g) (L.ρ g) y) = toGp g • Λ (g' * g) y := by
    clear * -; induction y <;> simp_all [Λ, tensorAction, mul_smul]
  have S : ∑ k ∈ _, q.coeff k • Λ _ = 0 := ext_on L.inClass.isPotCrys fun y b ↦ by
    simpa [← linearFrob_pow L.inClass.isPotCrys d.isWeilPair_tameGen, fun k ↦ linearFrob_apply (m := 0) L.inClass.isPotCrys (d.isWeilPair_tameGen.pow k) b ▸
      (A _ 1 _).trans ((d.isWeilPair_tameGen.pow k).smul_eq_of_fixed_nearOne (.mp b (d.nearOne_le fun g b ↦ .trans (by
      rw [A]; congr 2 with _
      simpa [Λ, E, mul_smul, eq_inv_smul_iff, -map_pow] using (conjForm_mem_forms (n _) hl _ g).symm)
      (congrArg _ b)))), aeval_eq_sum_range] using congr(Λ 1 ($r y))
  simpa [smul_sub, smul_comm (q.coeff _), ← smul_sum, by
    simpa using apply_eq_of_mem_fracSpan (∑ k ∈ _, q.coeff k • conjForm μ (d.tameGen ^ k)) 0 (by ext; simpa [basisValues, Λ, E, smul]
                                   using congr(($S (1 ⊗ₜ _) : BdR))) (kisinAinf_le_fracSpan hx.1)] using! sum_mem (t := range
    q.natDegree.succ) fun k _ ↦ smul_of_tower_mem _ (q.coeff k) (pow_smul_gal_sub_mem_span_of_dvd (d.z_dvd_sub (d.fixesLambda_tameGen_pow k))
    (u _ ⟨conjForm_mem_forms (n (d.tameGen ^ k)) hl, (liftBaseChangeEquiv _).2 (Λ (d.tameGen ^ k)), by simp [Λ, E]⟩ _ hx))

end TameChart
end Lift
