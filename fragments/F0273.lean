-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:26 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_ideal_untwistedModulus_eq_span {P : Parameters} (D : Data P) {c} : (D.untwistedModulus
  c).ideal = span {D.piGBar ^ c} := by simp [levelModulus, ← span_singleton_pow, span_piGBar]; rfl

end Data
end
