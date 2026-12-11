-- Excerpt of grh-compact New/Lift/HodgeExpansion.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- An element x of W(C^♭) ⊗ L lies in `kisinLocAinf` at the letter i with the standard exponents
(0 at φ^a E for a < l, −u for a ≥ l) if and only if x lies in `frobKisinAinf` l and in the part
at i. -/
lemma excerpt_mem_withExponents_stdExponent_iff : x ∈ withExponents i (stdExponent l) ↔
  x ∈ frobKisinAinf l ∧ x ∈ letterPart i := by
  obtain ⟨x, rfl⟩ := MulAction.surjective («φ» ^ l) x
  simp [frobKisinAinf, phi_pow_smul_mem_letterPart_iff]
  use fun H ↦ ⟨?_, phi_pow_smul_mem_letterPart_iff.1 H.1.2⟩, fun ⟨m@⟨⟨_, ⟨n, rfl⟩, e⟩, _⟩, hi⟩ ↦
    (phi_pow_mem_withExponents ⟨⟨le_saturateBy m, hi⟩, fun a u _ μ v ↦
    (mul_mem_hodgeFil_iff_of_not_frobE_dvd (not_frobE_dvd_zTau a <| ·.mul_right _) n).1
    (by simpa using valueAt_mem_hodgeFil_of_mem_ainfLattice v e (smul_mem _ _ hi))⟩ :)
  let ⟨_, ⟨n, rfl⟩, e⟩ := saturateBy_induction (C := (_ → · ∈ saturateBy (.powers («φ» ^ l • tau))
    _)) H.1.1 (fun x ⟨⟨_, ⟨n, rfl⟩, e⟩, _⟩ _ ↦ mem_saturateBy_of_smul (by simp [pow_dvd_pow_of_dvd,
    phi_pow_smul, tau, sub_one_dvd_pow_sub_one]) ⟨n, rfl⟩ (le_saturateBy e)) (fun a y e H ↦
    e (smul_mem _ _ H) |> if c : a < l
    then mem_saturateBy_of_smul (frobE_dvd_phi_pow_tau c) (by simp) else .imp fun r ↦ .imp_right (by
    simp [smul_comm r, ainfLattice_eq_span_basis, mem_span_range_iff_exists_fun]; intro b e
    choose μ hμ using (L.exists_functional_extend <| Algebra.linearMap .. ∘ₗ (finBasis ..).coord ·)
    choose w hw using fun s ↦ phiInvToBdR_mem_hodgeFil_one_iff.1 (mem_of_eq_of_mem
      (by simpa [valueAt, hμ, smul_smul, Finsupp.single_apply] using (congr(valueAt a (μ s) $e)))
      (mul_mem_hodgeFil (phiInvToBdR_mem_hodgeFil_one_iff.2 ⟨r, rfl⟩) (mem_hodgeFil_of_hodge_basis
     (smul_mem_fracSpan («φ» ^ a)⁻¹ (kisinLocAinf_le_fracSpan H.1.1)) fun κ _ e _ f _ ↦
      add_neg_cancel (_ + κ) ▸ mul_mem_hodgeFil (f _ _ (hμ
     _ · ▸ algebraMap_mem_hodgeFil_zero)) (valueAt_mem_of_hodgeFil_le _ H e)) :))
    use w, by simp_all [mul_smul, ← Finset.smul_sum])) H
  use ⟨_, ⟨n, rfl⟩, by simpa [frobGroup_smul_smul] using smul_mem_ainfLattice («φ» ^ l)⁻¹ e⟩, fun n
    μ f ↦ by simpa [smul_smul, pow_mul_comm] using (mem_hodgeFil_of_hodge_basis (smul_mem_fracSpan
    («φ» ^ l)⁻¹ (smul_mem_fracSpan _ (kisinLocAinf_le_fracSpan H.1.1))) fun _ _ e _ _ d ↦
    mul_mem_hodgeFil (mem_valueField_of_fixed (d _ _ · (f · _))).1 (valueAt_mem_of_hodgeFil_le _
    (phi_pow_mem_withExponents (i := (k.letterFrob ^ n.succ) i) (by simpa)) e))

end Lift.KummerChart.JumpLattice
end
