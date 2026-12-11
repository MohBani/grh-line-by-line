-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:102 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.HodgeExpansion

noncomputable section
namespace Lift.KummerChart.JumpLattice
open Submodule DistribSMul algebraMap Module Matrix Set FrobGroup
variable {p} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ} {O} {L :
  JumpLattice O} {a : ℕ} {i : Letter} {n : ℤ} {x : L.Ambient} (Q : Submodule Ainf L.Ambient)
variable {p : _} [ThePrime p] [Γ : GroupOverGp p] {k : Lift.KummerChart Γ} {O : _} {L A C :
  Lift.KummerChart.JumpLattice O} (b
  : A.Carrier →ₗ[O] L.Carrier →ₗ[O] C.Carrier) {x : L.Ambient} {y : A.Ambient}
variable {b} {i : Letter} {n : ℤ} {μ : L.Functional} {l : ℕ} {c : ℕ → ℤ → ℤ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
seal Finset.univ Finset.sum Finset.prod in
/-- For x in Frac(A_inf) ⊗ L: μ(x) ∈ tⁿB_dR^+ provided D(μ)ν(x) ∈ tⁿB_dR^+ for all κ, all ν of type
κ at i, and all Γ'-equivariant B_dR-linear maps D on functionals with D(μ') ∈ t^{m+κ}B_dR^+ whenever
μ'(1 ⊗ L) ⊂ t^mB_dR^+. -/
theorem excerpt_mem_hodgeFil_of_hodge_basis (hx : x ∈ fracSpan) (H : ∀ κ, ∀ ν ∈ L.formsOfType i κ, ∀ D :
  L.Functional →ₗ[BdR] _, (∀ μ n, (∀ t, μ (.mk 1 t) ∈ hodgeFil n) → D μ ∈ hodgeFil (n + κ)) →
  (∀ μ μ' (g : k.Γ'), (∀ t, μ' (.mk 1 (L.ρ g t))
  = toGp g • μ (.mk 1 t)) → D μ' = toGp g • D μ) → D μ * ν x ∈ hodgeFil n) : μ x ∈ hodgeFil n := by
  obtain ⟨κ, -, -, -, -, P, G⟩ := L.inClass.isPotCrys.exists_hodge_basis (finBasis ..)
  let A := P.map (algebraMap ..).mapMatrix.1 *
    (MulEquiv.piUnits.symm (tUnit ^ κ ·)).map (diagonalRingHom ..).1
  choose ν e using (exists_functional_extend <| (finBasis ..).constr ℕ <| A.2 ·)
  have hν m : basisValues (ν m) = A.2 m := funext (by simp [basisValues, e])
  simpa [apply_eq_of_mem_fracSpan μ (∑ m, (basisValues μ ᵥ* A) m • ν m) (by simp [hν,
    ← vecMul_eq_sum]) hx] using sum_mem fun m _ ↦ H (κ m) _ ⟨forall_comm.1 fun g ↦
    (equivariant_iff_basisValues A.isUnit (G g)).2 (by simp [funext_iff, hν,
    ← mul_apply_eq_vecMul]), fun t ↦ mem_span.1 (ainfLattice_eq_span_basis.le
    (letterProj_mk_mem_ainfLattice t)) (comap _ ((hodgeFil ..).restrictScalars
    _)) (by simp [e, A, mem_hodgeFil, mul_comm])⟩ (.proj m ∘ₗ vecMulLinear A ∘ₗ
    basisValues) (fun _ _ h ↦ sum_mem fun l _ ↦ mul_mem_hodgeFil (h _) (mem_hodgeFil.2 ⟨P.1 l m, by
    simp [A]⟩)) fun _ _ g h ↦ congrFun ((equivariant_iff_basisValues A.isUnit (G g)).1 h) m

end Lift.KummerChart.JumpLattice
end
