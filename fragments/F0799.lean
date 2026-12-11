-- Excerpt of grh-compact New/Filling/ColumnCoords.lean:27 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.ColumnCoords

open Equiv Grading Matrix
namespace Filling.Fits
attribute [local simp] adelicEquiv adelicToFin inclHFin basisScale inclX Shape.besselIndexEquiv
  U.map U.reindex U.sum Units.ext_iff toBesselH
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} {ε l kw V Y η} [Frame 𝔰 ε]
  (h : S.Fits V l kw Y η)

lemma excerpt_finiteEquiv_inclX a : h.finiteEquiv (Y.inclX a).2 = S.inclHFin a.2 := by
  rw [finiteEquiv_eq_adelicToFin, adelicToFin_adelicEquiv_inclX, ((h.5 _).map _).inv_mul_cancel]

end Filling.Fits
