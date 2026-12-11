-- Excerpt of grh-compact New/Rows/MemberKernels.lean:111 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberKernels

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space
variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)
attribute [local grind] HasGap hcParameter diagramWeight_apply

lemma excerpt_exists_isHCParam_of_hasGap {s : L → ℤˣ} {c : ℝ} {l : N → L → ℤ} (hc : ∀ w,
  (toHCParam s (l w)).HasGap c) :
  ∃ κ e, IsHCParam κ e l := by grind [exists_isHCParam_of_le 0 hc fun _ ↦ Finite.ciInf_le _]
