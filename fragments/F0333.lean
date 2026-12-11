-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:90 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)
variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]
open algebraMap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma Parameters.excerpt_norm_dataInner_le {f M} (h : ∀ x, ‖f (finVec x)‖ ≤ M) : ‖V.dataInner f f‖ ≤
  M ^ 2 := V.dataInner_eq_quotMean .. ▸ norm_quotMean_le _ (isClosed_property (.piMap fun _ ↦
  denseRange_Φ.prodMap denseRange_id) (by apply isClosed_le <;> fun_prop) fun p ↦ by
  grw [← h (finCoord fun i ↦ (0, (-p i).1 + (p i).2)), ← V.apply_vecAtPoint_add _ (-p · |>.1)]
  simp [Space.vecAtPoint, Space.IsStd.point_eq_one, finVec.eq_unfold, Pi.add_def, Prod.add_def, sq,
    Pi.zero_def])
