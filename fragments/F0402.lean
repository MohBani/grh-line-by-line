-- Excerpt of grh-compact New/Rows/MemberKernels.lean:31 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberKernels

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space
variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If at every τ in Φ one has |n| ≤ |n'| and κ_τ(h) = 0 for |n| < h < |n'|, then ∑_τ
∑_{0≤i<|n|} ∑_{i<h<|n'|} κ_τ(h) equals the number of boxes ∑_τ ∑_{h<|n'|} h·κ_τ(h). -/
lemma FitsRanks.excerpt_sum_diagramWeight_eq_boxes {n n' Φ} [Fintype n] [Fintype n'] [Fintype Φ] {κ} (h :
  FitsRanks n n' κ) : ∑ x :
  Φ × Fin (card n), diagramWeight (rankAt n') κ (x.1, x.2) = boxes κ (card n') := by
  simp [sum_prod_type, diagramWeight_apply]; congr!; rw [sum_comm' (s' := ({i | ↑i < ·}))]
  congr!; simp [Fin.card_filter_val_lt]; repeat grind
