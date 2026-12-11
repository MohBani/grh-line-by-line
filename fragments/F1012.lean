-- Excerpt of grh-compact New/Data/Different.lean:346 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE

/-- The integer ϖ_E = c·P'(ζ)·√−d of E, for a chosen c with c̄c = 1 and c·P'(ζ) real: a purely
imaginary generator of the different of E. -/
def excerpt_ϖ P s :=
  (@exists_unit_mul_relDifferentGen_real P s).choose * (P.relDifferentGen s * P.sqrtNegDInE s)

end Parameters
end
