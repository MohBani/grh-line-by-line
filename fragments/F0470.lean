-- Excerpt of grh-compact New/Rows/NaturalFormNear.lean:39 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.NaturalFormNear

open Finset Fintype Matrix NumberField Sum WeilData
variable {E} [Field.{0} E] [CMType E] [WeilData E] {m : ℕ} [NeZero m]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For m > 0 the carrier `carrierForm`, the theta lift of the constant 1 from U(0, m) to U(2m,
m), is not identically zero. -/
theorem excerpt_carrierForm_ne_zero : carrierForm E m ≠ 0 := by
  have c a := (realInner_realPairWeil_eq_holMinorsPi (E := E) (-1) (1 ⊕ᵥ -1) (∏ τ,
    letterMinor τ (@inr (Fin a) (Fin m)) id ^ a) (by aesop (add safe [prod_mem,
    sum_mem], simp [letterMinor, det_apply', pairSign])) (ν := 0) · 0 fun _ ↦ by
    simpa [linSubst_letterMinor (κ := -1) (elim_inr _ _) Function.injective_id, smul_pow] using
      prod_smul ..)
  have : CompactSpace (@USign (Fin m) _ (-1)) := (by simp [U] : USign _ = U 1).substr inferInstance
  apply mt (integral_eq_zero_of_lift_eq_zero (isSharp_modDatum _ 1 ?_ 0 (by subsingleton) ..)
    _ ?_ ?o ?_ · 0 ?o) <;> simp [Space.IsAutomorphic.mem_rapidFunctions, prod_eq_zero_iff, c,
    Space.petersson, holMinorsPi, holMinors, Heisenberg.IsVacuum.eq_zero_of_modelInner_self.mt,
    inr_injective, MeasureTheory.measureReal_univ_ne_zero, Function.injective_id,
    Space.isAutomorphic_const, NeZero.pos]

