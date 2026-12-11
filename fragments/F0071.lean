-- Excerpt of grh-compact New/Trace/GoodFormTransfer.lean:94 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodFormTransfer

namespace Data
open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')
include o o'

lemma excerpt_det p : (D.heckeOnGood V p).det = (D.heckeOnGood V' p).det := by
  simp [← det_toMatrix (finBasis ℂ (D.goodForms V)),
    ← det_toMatrix (finBasis ℂ (D.goodForms V')), det_eq_prod_roots_charpoly]
  congr 2; apply (charpoly_eq_mul_of_trace_pow_add _ ∅ id _).trans (by simp; rfl)
  simp [toMatrix_pow, ← trace_eq_matrix_trace, ← map_pow, D.trace_heckeOnGood_eq o o']

end Data
