-- Excerpt of grh-compact New/Trace/GoodFormTransfer.lean:103 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Let V, V' satisfy `Data.HasRigidLabels` and have finite-dimensional spaces of forms of principal
level g. If no nonzero good form on V' lies in the q-part (Hecke eigensystem q), then no
nonzero good form on V does. -/
theorem excerpt_goodForms_inf_eigenPart_eq_bot {q} (e : D.goodForms V' ⊓ D.eigenPart _ q = ⊥) :
  D.goodForms V ⊓ D.eigenPart V q = ⊥ := (D.exists_hecke_proj_eigenPart q
  (D.finite_eigenPart V' ⊤).toFinset).elim fun π h ↦ bot_unique fun y a ↦ congr($(ker_eq_bot'.1
  (equivOfDetNeZero _ (((D.det_heckeOnGood_eq o o' (1 - π)).trans (congrArg _ (a₂ := 1) (ext fun z ↦
  Subtype.ext (sub_eq_self.2 (e.le ⟨(D.heckeOnGood _ π z).2, mem_comap.1 (((iSup_ne_bot_subtype
  _).trans (iSup_eigenPart ..)).ge.trans (iSup_le fun d v a ↦ by
  simpa [h d, a, top_inf_eq, ite_mem] using (· ▸ a)) ⟨⟩)⟩))))).trans_ne (by simp))).ker ⟨y, a.1⟩
  (Subtype.ext (sub_eq_zero.2 (by simp [h q _ y a.2])))).1)

end Data
