-- Excerpt of grh-compact New/Seesaw/EqualLinesOrbit.lean:24 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.EqualLinesOrbit

open Fintype Matrix Valued Space WithZero MatMul
variable {E X ι : Type} [Field E] [CMType E] [Fintype ι] {ε s N} {V : Space E ι ε}
  (e : X ⊕ Fin s ≃ ι) (Y : Grading V N X s) (y : Gf E ι)
attribute [local simp] blockTriangular_inv_of_blockTriangular ideleLogVal mul_assoc v_inv

lemma excerpt_mul_apply_string_of_blockTriangular {e : X ⊕ Fin s ≃ ι} {R} [CommRing R] {A B} (h :
  BlockTriangular (R := R) A (flagOrder
  e)) (h' : BlockTriangular B (flagOrder e)) a : letI i := e (.inr a); (A * B) i i =
    A i i * B i i := sum_eq_single _ ((reindex_equiv e).1.2 (by grind [flagOrder, BlockTriangular]))
