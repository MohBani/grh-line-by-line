-- Excerpt of grh-compact New/Selmer/ValueFamilies.lean:97 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.ValueFamilies

open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix
variable {P} {D : Data P} {ℓ} [ThePrime ℓ]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_exists_tameChar_invAvatar_eq [PadicIso ℓ] {I} (hI : IsAuxiliary (badPlaces D ℓ) I) {ψ} (h :
  IsFromU1 (placesDividing _ ℓ) I ψ) : ∃ τ :
  D.TameChar, τ.Q = I ∧ ψ = τ.invAvatar := have ⟨_, φ, a, b, c⟩ := h
  (AutChar.exists_mem_tameChars (.comp ιℓ.symm (QuotientGroup.lift _ (φ.comp (.comp (Units.map
    (.snd ..)) Unitary.toUnits)) (sup_le (fun u h ↦ (exists_unitary_of_mem_rationalU1 h).elim fun y
    h ↦ congr(φ $(Units.ext (by simp [← h]))).trans (a (Unitary.toUnits y))) fun u ⟨h, k⟩ ↦
    b _ (idelesUnitOff_mono bot_le (coe_idelesUnitOff_empty.ge ⟨h, star_mem_Ô h⟩))
    (residue_eq_iff_valuation_sub_lt_one.1 <| k · ·.1))))).elim fun μ e ↦ ⟨tameCharOfAuxiliary _ hI
    μ⁻¹, rfl, MonoidHom.ext ((artinMap_surjective ..).elim fun x k ↦ invAvatar_eq_of_artinMap_eq k ▸
    c x · k ▸ congr(φ $(by bound)).trans (ιℓ.symm_apply_eq.1 ((inv_inv _).trans (e _)).symm))⟩

