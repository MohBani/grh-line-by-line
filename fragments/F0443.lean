-- Excerpt of grh-compact New/Trace/GoodFormTransfer.lean:56 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodFormTransfer

namespace Data
open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')
include o o'

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For spaces V, V' satisfying `Data.HasRigidLabels`, with finite-dimensional spaces of forms of
principal level g (by `HasGap`), each p in `Data.heckeAlgebra` has the same trace on the good forms
of V and of V'.

Good forms on different unitary groups have equal traces. -/
theorem excerpt_trace_heckeOnGood_eq p : trace ℂ _ (D.heckeOnGood V p) = trace ℂ _ (D.heckeOnGood V' p) := by
  let F := ((D.finite_eigenPart V ⊤).union (D.finite_eigenPart V' ⊤)).toFinset
  choose π hb using (D.exists_hecke_proj_eigenPart · F)
  choose b e using (p * π · |>.2)
  choose Q l c using fun q w ↦ (exists_labelIdem_eq_off_irreducible (D.card_rowIndex.trans
    D.r_pow.choose_spec) (D.dvd_card_resField_sub_one w).1 · (o q w) (o' q w))
  have E {s} W [Module.Finite ℂ (@D.principalForms _ s W)] (m : D.occurringLabels W ≤
    D.occurringLabels V ⊔ D.occurringLabels V' ∧ ∀ d ∉ F,
    D.eigenPart W d = ⊥ := by simp +contextual [F, top_inf_eq]) : trace ℂ _ (D.heckeOnGood W p) =
    trace ℂ _ (∑ q ∈ F, (p * π q).1 W * (D.principalRep W).asAlgebraHom
    (D.e₀ - ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex fun w ↦ Q q w (c w))) :=
    ((trace_comp_comm' (rangeRestrict _) ((goodForms ..).subtype ∘ₗ _)).trans (congrArg
    _ (ext fun _ ↦ (D.isCentralProj_e₀.1.map _).isProj_range.codRestrict_apply_cod _))).symm.trans
    (congrArg _ (eqLocus_eq_top.1 (top_unique (D.iSup_eigenPart W ▸ iSup_le fun d v e ↦ by
    cases em' (d ∈ F); simp_all
    simp [-map_sub, hb _ d, principalRep_mem_eigenPart, *, apply_ite]
    simp; rw [← map_sum, sum_eq_zero fun c h ↦ ((mem_filter.1 (Fintype.mem_piFinset.1
      (mem_map_equiv.1 h) 0)).2.2.imp (l d ⟨0, ·⟩ _)).elim fun w a ↦ piTensorElem_apply_eq_zero _
      (by_contra (a.2 <| m.1 d _ ⟨a.1, v, e, ·⟩))]; simp; rfl))))
  simp [E V, E V', trace_eq_sum_inner _ (stdOrthonormalBasis ..), ← e, asAlgebraHom_eq_sum_support,
    inner_sum, inner_smul_right, univ.sum_comm, ← mul_sum, -MulMemClass.coe_mul]
  congr! 5 with q _ g h k
  let ⟨i, hi⟩ : ∃ i, Irreducible (g i).1.charpoly := by contrapose! h; simp [e₀, tupleIdem, ← c, h]
  refine (Space.exists_trace_eq (h := k.1 * _) (B := D.h₂) (by cases D.m_pow; simp [towerDeg,
    P.card_infinitePlace_E, parity_simps, *]) (finrank_eq_two_mul_card_infinitePlace D.E ▸
    D.nat_le_of_hasLogBound) ?_ _ D.h D.le_of_hasLogBound).elim fun _ Z ↦ by
    simp at Z; erw [Z, Z] <;> apply_rules [isCuspKernel_paramW]
  rintro _ ⟨_, ⟨b, hb, ⟨⟩⟩, ⟨⟩⟩
  obtain ⟨t : GL _ (LocInt _), ht⟩ := mem_Kf_iff.1 (liftResidue g * b).2 (D.chosen i)
  erw [← mul_one g, ← hb, ← reduceFamily_liftResidue g, ← map_mul, show reduceFamily _ _ i =
    _ from reduceAt_eq_of_atPlace ht.symm, charpoly_map] at hi
  constructor; erw [← ht.trans (c := Gf.atPlace _ _) (by simp [mem_trivialOn.1 k.2]), charpoly_map]
  exact t.1.charpoly_monic |> fun m ↦
    m.irreducible_iff_irreducible_map_fraction_map.1 (m.irreducible_of_irreducible_map _ _ hi)

end Data
