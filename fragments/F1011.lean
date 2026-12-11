-- Excerpt of grh-compact New/Data/Different.lean:276 at commit 72fead1, modified as described in REFERENCE.md.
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

@[simp] lemma excerpt_coe_sqrtNegDInE : (P.sqrtNegDInE s).val = algebraMap _ _ (sqrtNegD P.d) :=
  congr(algebraMap P.K _ $(by simp [two_mul]))

end Parameters
end
