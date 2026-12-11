-- Excerpt of grh-compact New/Columns/ChainValuation.lean:214 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}
variable {E n : Type} [Field E] [CMType E] [Fintype n] {κ} {e :
  InfinitePlace E → ℤ} {P} (D : Data P) {j : ℕ} (w :
  D.piPlaces) {K} [IsLevel (E := E) (n := n) K] (ϑ)
namespace Data

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_finrank_ker_one_sub_centralGen_le : finrank ℂ (1 - D.centralRep (D.centralGen w)).ker ≤
  (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.Column :=
  let K := D.columnLevel 0 ⊔ .zpowers (scalarFin _ (D.centralGen w))
  have a : K ≤ _ := sup_le inf_le_left (by simp [D.mem_chosenLevel_of_supportedOn _
    (scalarFin_centralGen_mem ..), D.isSplitLevel_piPlaces.natCast_mem])
  have :=
    IsLevel.mk (a.trans levelOf_le_Kf) (Subgroup.isOpen_mono le_sup_left D.isLevel_columnLevel.2)
  (Subgroup.exists_pow_mem_of_relIndex_ne_zero (this.isCompact.relIndex_ne_zero
    D.isLevel_columnLevel.2) (Subgroup.zpowers_le.1 le_sup_right)).elim fun i ⟨o, b, e, _⟩ ↦ by
  grw [le_inv_mul_iff₀ (by simp [Fact.out]), ← Nat.cast_pred Fin.pos', ← finrank_map_subtype_eq,
    finrank_mono (t := levelSpace (smoothFormRep ..) K)
    (map_le_iff_le_comap.2 fun v h k ↦ by ext; simp [sup_le (c := rightStab v.1) (fun _ k ↦
    (by simpa using levelSpace_smoothFormRep_apply v.2 1 · ⟨_, k⟩)) (Subgroup.zpowers_le.2
    (congr($(sub_eq_zero.1 h).1.1 ·).symm)) k.2 _]), Nat.le_of_dvd o
    ((exists_centralGen ..).choose_spec.2 i (by simpa [← map_pow] using!
    ((D.mem_columnLevel.1 e).2 _ w.2 (.inr ())).trans_lt (by decide))), b]
  rify [finrank_levelSpace_smoothFormRep, classAut_columnLevel_eq_bot, card_classes_eq_classSum,
    classSum_one_of_le (K := K) le_sup_left, implies_true,
    D.classAut_eq_bot_of_le_chosenLevel a (by grind [card_X, n]), mul_assoc, le_rfl]

end Data
