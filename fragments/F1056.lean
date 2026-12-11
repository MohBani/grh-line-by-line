-- Excerpt of grh-compact New/Rows/CartanIntegrality.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.CartanIntegrality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace DividedSplitting
open Matrix ComplexConjugate Finset Fintype IsUltrametricDist Ideal Modulus
attribute [local simp ←] map_inv coe_units_inv
variable {E r n N m a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m]
  [Fintype a] [Fintype l] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) {p}
  [Fact p.Prime] [ι : PadicPlace p] {M : ℕ} [NeZero M] (hM : ↑M ∈ (O.levelModulus 1 false).ideal)

/-- The exponent ∑_τ (|a|·∑_{h<|N|} k⁺(τ, h) + |m|·∑_{h<|m|} k⁻(τ, h)), for the index sets a, N,
m of the splitting and the weights k⁺, k⁻ of O. -/
noncomputable def excerpt_loss := ∑ τ, (#(univ.map V.dividedEmb) * (range (card N)).sum (O.colsPlus τ) +
  card m * (range (card m)).sum (O.colsMinus τ ·))

end DividedSplitting
