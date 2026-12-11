-- Excerpt of grh-compact New/Filling/FillingData.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.FillingData

open Matrix MvPolynomial Finset Filling MatrixOrder MeasureTheory Norms.L2Operator
attribute [local simp] ConjAct.units_smul_def
variable {P} (D : Data P)

lemma Data.excerpt_card_X0 : Fintype.card (D.X 0) = D.k := by grind [card_X, n]
