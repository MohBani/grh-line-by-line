-- Excerpt of grh-compact New/Rows/SparseThetaSum.lean:99 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.SparseThetaSum

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField
variable {E n} [Field E] [NumberField E] [Fintype n] [Nonempty n] {s m} {B : ℝ} (hn :
  numInfPlaces E * (2 * card n ^ 3) ≤ m) (hm : m ≤ B) (hB : 10 ^ 13 ≤ B) {o} {k w : InfinitePlace
  E → _} (ho : @IsPosFirstOrder n s o) (hu : ∀ τ, IsKDominant s o (w τ)) (hd : ∀ τ,
  IsKDominant s o (k τ)) (hw : ∀ τ,
  HasHolGap s (w τ) (300 * m)) (hk : ∀ τ, HasHolGap s (k τ) (300 * m)) (hk' : ∀ τ i, |↑(k τ i)| ≤ B)
attribute [local simp] maxOpNorm abs_of_pos Measure.real
include hn hm hB ho hu hd hw hk hk'
omit hn hm hB ho hu hd hw hk hk'
open BigOperators Circle ComplexConjugate Prod Space WeilData
attribute [local simp] EuclideanSpace.norm_eq Modulus.liftFn_apply Set.indicator firstMinimum_pos
  move_vecAtPoint vecToMat le_of_lt realCoord traceChar vacuumFn
variable {E n n' : Type} [Field E] [CMType E] [Fintype n] {s : _} [Fintype n'] {s'} [Nonempty n]
  [Nonempty n'] {S : Space E n s} (T : Space E n' s')

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a nonzero integer N in the different of E, the shortest vector length of the lattice of
Hom(S,T) is at least λ_S·λ_T/(6N(fn)²n′n), with n, n′ the ranks and f the number of infinite
places. -/
theorem excerpt_firstMinimum_mul_le_hom {N} [NeZero N] (hd : ↑N ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum / (shortBasisConst E n N * Fintype.card n' * Fintype.card n) ≤
  (S.hom T).firstMinimum := by
  rw [le_firstMinimum_iff]
  use by grw [firstMinimum_le_one, firstMinimum_le_one] <;> simp [Nat.cast_inv_le_one,
    ← Nat.cast_mul], fun z _ o ↦ ?_
  choose Y hY hY' using S.exists_short_basis hd
  choose a b using (T.mem_and_norm_le_of_vecAtPoint _ S · (vecToMat (vecAtPoint _ z)) 1 (fun w ↦
    l2_opNorm_le_of_apply ((archCoords _ z).norm_apply_le ⟨w, ·, ·⟩)) (by erw [one_smul,
    vecAtPoint_hom _ _ (vecToMat z), ratMap_mulVec_vecAtPoint]))
  have := S.firstMinimum_pos
  grw [firstMinimum_le (a _ (by simp_all [baseLattice]) (hY _)) (Function.ne_iff.1 fun H :
    (vecToMat z * Y.1)ᵀ = 0 ↦
    o (by simpa using! congr(matToVec ($Hᵀ * Y.2)))).choose_spec, b, hY']; simp [field]

