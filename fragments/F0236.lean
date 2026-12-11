-- Excerpt of grh-compact New/Rows/MemberKernels.lean:172 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberKernels

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space
variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)
attribute [local grind] HasGap hcParameter diagramWeight_apply
variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
include hY in
lemma excerpt_exists_reduceAt_mul_incl_eq : ∃ k, ↑k ∈ Gf.supportedOn n O.places ∧
  (∀ i, (Kf.reduceAt _ k).1 * inclMatrix _ O.incl = Y i) ∧ ∀ i,
  (Kf.reduceAt (O.placeAt (.inr i)) k).1ᵀ * inclMatrix _ e = inclMatrix _ O.incl := by
  choose A a using (exists_GL_mul_inclMatrix O.incl <| hY ·)
  choose B b using (exists_GL_mul_inclMatrix e <| inclMatrix_mulVecLin_injective O.incl <|
    ResField <| O.twistPlace ·)
  peel exists_reduceFamily_eq (Sum.rec A (transposeGL <| B ·))
  simp_all [_root_.funext_iff, Kf.reduceFamily]; tauto
