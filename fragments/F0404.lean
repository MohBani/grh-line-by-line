-- Excerpt of grh-compact New/Rows/MemberKernels.lean:127 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberKernels

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space
variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)
attribute [local grind] HasGap hcParameter diagramWeight_apply

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_sum_mem_integralAbove γ g {p γ' g'} (h : (stdSpace E L).embFin γ * g ∈ integralAbove L p)
  (h' : stdEmbFin γ' * g' ∈ integralAbove N p) : stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne
  (g, g') ∈ integralAbove _ p := have := stdSpace_embFin (U.blockSumOne (γ, γ'))
  by simp_all [mem_localLevel, Gf.atPlace, mem_intGL, mul_apply, U.sum, ← map_inv]

