-- Excerpt of grh-compact New/Columns/ChainValuation.lean:55 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
open Fint in
/-- Let α have weight −c and tame part ψ trivial off 𝔪, and let 𝔪' have exactly one more prime
v. If X is the inverse of `AutChar.frobValue` α n v, then `detPeriod` for 𝔪' is ∏_{l<n}(1 −
q_v^l X) times that for 𝔪. -/
lemma excerpt_detPeriod_insert {𝔪' : Modulus E} [h : α.HasWeight (-c ·) ψ] (hψ : ∀ w ∉ 𝔪.places, ψ w = 1) v
  (hv : v ∉ 𝔪.places) (hS : 𝔪'.places = insert v 𝔪.places) : detPeriod n α c 𝔪' ψ = trivialHecke v.q
  (card n) (α.frobValue n v)⁻¹ * detPeriod n α c 𝔪 ψ := have d := hS ▸ 𝔪'.disjoint_places_star
  have hw := d.notMem_of_mem_left (by simp) ∘ .inl
  have u := h.charUnramifiedAt (hψ v hv) (by simp_all)
  have l 𝔪 := by simpa [← RingHom.mapMatrix_apply, ← RingHom.map_det] using
    (liftFn_eq_residueDatum (𝔪 := 𝔪) Subtype.range_coe.symm fun S ↦ ∏ᶠ w, ψ _ (det (n := n) (S w)))
  have H P := (sum_heckePolyCoeff_smul_pairWeil u u hw (f := modDatum (stdSpace ..) (stdSpace E n) 𝔪
    (𝔪.charOfTamePart ψ ·.det) P) (by grind [modDatum, projOn_integrated, projOn_name_vacElem])
    _).1.trans (c := modDatum _ _ _ (𝔪'.charOfTamePart ψ ·.det) P) (by
    simp [modDatum, integrated_name]
    erw [inv_mul_cancel₀ (by simp [AutChar.frobValue, HeckeChar.atUnif]),
      ← name_union (S := {v}) _ d (by simpa)
      (hΨ := Set.range_const (ι := Unit) ▸ isSchwartzBruhat_residueDatum _ (by simpa)), l, l]
    simp +unfoldPartialApp [residueDatum, hS, Pi.mul_def, ← ite_and, finprod_eq_prod_of_fintype,
      reindex_equiv ((Set.equivOfEq hS).trans (Set.subtypeInsertEquivOption hv)).symm]
    congr!; bound; show _ = ψ v (det (.map _ (residueOrZero ∘ evalAt v)))
    erw [hψ v hv, MulChar.trivial_apply]
    split <;> simp_all [rank_of_isUnit, card_sub_rank, prod_eq_zero (i := 0), zero_lt_iff,
      coe_mulVecLin, LinearMap.ker_eq_bot, mulVec_injective_iff_isUnit, ↓← isUnit_iff_isUnit_det])
  have s {𝔪} (u : ∀ w ∉ 𝔪.places, ψ w = 1) : Kf .. ≤ rightStab
    (detKernel n α c 𝔪 (𝔪.charOfTamePart ψ ·.det)) := Subtype.forall'.2 (by simp [detKernel,
    modKernel_mul_Kf_right, Pi.smul_def, h.apply_det_eq_charOfTamePart u, ←map_mul, ← det_mul])
  by rw [detPeriod, stdClassSum, ← classIntegral_eq_classSum (s (by simp_all)),
    classIntegral_sum univ (.mulLeft <| heckePolyCoeff (α.frobValue n v)⁻¹ ·)
    (atSplit hw <| transposeGL <| basicCosetRep ·) fun _ ↦ ⟨Set.forall_mem_range.2
    (detKernel_embFin_mul _), Subgroup.isOpen_mono (s hψ) isOpen_Kf⟩] <;> simp [detKernel,
    modKernel, ← H, pairTheta, rep_apply_apply, detPeriod, classIntegral_eq_classSum (s hψ),
    ← sum_mul, ← card_ResField, by simpa using q_binomial_submodule n (ResField v) ⊤]
