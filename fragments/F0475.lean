-- Excerpt of grh-compact New/Rows/SparseThetaSum.lean:118 at commit 72fead1, modified as described in REFERENCE.md.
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
omit [Nonempty n] [Nonempty n'] in
/-- For Ψ_t(y) = ψ(tr(yt)) modulo 𝔪 and an adelic vector z, ⟨v ⊗ Ψ_t ⊗ vac, ϱ(z)(w ⊗ Ψ_t ⊗ vac)⟩
is Ψ_t read at α⁻¹z_f (`Modulus.liftFn`) times ⟨v, ρ(z_∞)w⟩ times the vacuum at the finite
part z_f. -/
theorem excerpt_dataInner_traceChar [WeilData E] {𝔪} t v w z : dataInner _ (modDatum S T 𝔪 (traceChar t) v)
  (ϱ _ z (modDatum S T 𝔪 (traceChar t) w)) = 𝔪.liftFn (traceChar t ∘ vecToMat) (finCoord z) *
  (realInner v (realHeisOp (realCoord z) w) * vacuumFn (0, z · |>.2)) := by
  obtain ⟨u, rfl : of _ = _⟩ := 𝔪.reduction_surjective.comp_left.comp_left t
  erw [rho_integrated_realCoord, dataInner_integrated, (_ : _ ∘ vecToMat = _),
    𝔪.name_char_eq_translate_projOn _ (matToVec u ∘ swap), ϱ_swap,
    map_smul] <;> simp +contextual [-Heisenberg.Rep.mul, funext_iff, finVec, ↓← rho_integrated,
    matToVec, finCoord, trace, adelicHeis, Matrix.mul_apply, ← map_mul, ← map_sum, stdForm,
    stdAddChar, dotProduct, fst_sum, snd_sum, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, two_mul,
    ← add_mul, ← map_add, mul_mem] <;> simp [stdLattice.psi₀_apply, Finset.mul_sum, sum_prod_type,
    mul_assoc, mul_left_comm, mul_comm (u ..).1]

