-- Excerpt of grh-compact New/Filling/RowDimension.lean:10 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.RowDimension

variable {P} (D : Data P)

lemma Data.excerpt_decrPosition_paramW v i : decrPosition (D.paramW v) i = D.basisNumber i :=
  D.card_filter_basisNumber 0 _ (by simp [paramW_lt_iff]) (by simp)
