-- Excerpt of grh-compact New/Selmer/LabelledColumns.lean:130 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LabelledColumns

seal Finset.univ Finset.sum Finset.prod
open Matrix Polynomial Fintype Fact IsAlgClosed Fint NumberField
open Multiset hiding card
section
variable {ℓ} [hp : ThePrime ℓ] {P} {D : Data P} {r n} [Fintype r] [Fintype n]
attribute [local simp] Algebra.smul_def Units.ext_iff NeZero.pos eval_multiset_prod
  Data.TameChar.invAvatar
variable [PadicIso ℓ] {O : AuxPair D.E r n} {ϑ c} (m) [Fintype m]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For apt data with Q auxiliary, let R be attached to an eigenform of parahoric type (1,
ψ_w⁻¹) at each w in Q. Then u = Rχ₁⁻¹ satisfies (u − a)(u − 1) = 0 on inertia above Q ∪ Q̄,
a the avatar of ϑ⁻¹. -/
theorem excerpt_normalisedRep_quadratic_on_inertia [Nonempty n] (hc : IsApt O c ϑ) (hQ :
  IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace _ n).forms (O.κ, O.detExp)} {H R} (he :
  IsEigenform f.1 H) (h : Attached H R) (p : ∀ i, HasParahoricType f.1 (O.apart.2 _ (.inr i))
  (ρ := Empty) .ofIsEmpty (if · ∈ Set.range O.incl then 2 else 1) 1 ![1, (O.ψ _)⁻¹] fun _ ↦ f) :
  ∀ g ∈ inertiaAbove (.conjClosure ϑ.Q),
  ((normalisedRep O R g).1 - ϑ.invAvatar g • 1) * ((normalisedRep O R g).1 - 1) = 0 := by
  rintro s ⟨w, hv, A, hA, hs⟩
  have : ↑ℓ ∉ w.1 := by grind [placesDividing]
  suffices IsFiniteTypeAt R A ∧ PolyKillsAt R A s ((X - C (ϑ.invAvatar s)) * (X - 1)) by
    simp_all [Units.smul_def, chiOneInv_spec hA _ 0 (inv_mem hs), PolyKillsAt,
      hA.valuation_natCast_eq_one_iff]
  wlog hw : w ∈ ϑ.Q generalizing w A s
  refine (this (conjGal s⁻¹) _ ?_ _ hA.conjPlace_star ?_ ?_ ?_).elim fun a q ↦
    cast ?_ ((local_clauses_of_conjPlace (isConjSelfDual_of_attached he h) a).imp_right
    (·.2 _ ?_ _ q)) <;> simp_all [eq_inv_of_mul_eq_one_left (avatar_conjGal_mul _ 0 0 s)]
  obtain ⟨⟨i, rfl⟩ : ∃ i, O.twistPlace i = w, y, G, -⟩ := hc.1 ▸ ⟨⟨_, hw⟩, rfl⟩,
    (exists_isTameExponent (faithfulChar (ResField w)) hA _).2 s hs
  have := isLabelledAt_avatar ϑ.hasWeight.inv 0 0 (by simp_all [ϑ.1.5, ϑ.1.6]) (by grind) G
  refine (h.isLabelledAt f.2 he (HasParahoricType.hasProductLabel (χ := ![1, _⁻¹]) (σ := 1)
    (c := 1) 1 (by tauto) ?_ (by simpa [congrFun hc.tame_part_eq.choose_spec.2 _,
    D.omega_eq_one_of_not_isChosen (D.levelNorm_mem_and_notMem_of_mem_Q _ ‹_›).2.1] using! p i)
    ?_ ?_) hA).elim fun F b ↦ ⟨F, (F.aeval_eq_zero_of_roots · hs (b.2 G).1 _ ?_),
    absurd ?_ (‹PadicPlaceEmbedding ..›.inducesPlace.1.1 ▸
    valuation_comap_intQpBar_lt_one _).ne⟩ <;> open Calc in simp_all [or_imp,
    hA.valuation_natCast_eq_one_iff, PolyKillsAt, he.1, algebraMap_eq_diagonal, funext_iff,
    labelIdem, IsLabel, asAlgebraHom_eq_sum, Hall.evalGL, ϑ.psi_ne_one]

end
