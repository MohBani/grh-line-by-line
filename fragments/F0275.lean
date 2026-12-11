-- Excerpt of grh-compact New/Rows/MemberKernels.lean:186 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberKernels

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space
variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)
attribute [local grind] HasGap hcParameter diagramWeight_apply
variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_inner_pointForm φ v : inner ℂ (pointForm h hY e v) φ =
  gramForm v (φ (h * (exists_reduceAt_mul_incl_eq hY e).choose)) := by
  simp_rw [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum]
  apply classSum_deltaForm (φ · |> gramForm.flip |>.toAddMonoidHom)
  simp [↓levelSpace_smoothFormRep_apply φ.2, gramForm_conjWeylRep, ← mul_assoc, Complex.conj_mul',
    -MonoidHom.coe_comp, weightRep_apply, (LevelPlaces.isOfFinOrder_level_char _).norm_eq_one]
