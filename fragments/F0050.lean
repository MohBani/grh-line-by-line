-- Excerpt of grh-compact New/Data/Different.lean:358 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE

lemma excerpt_pv : ∏ v : P.Φ s, v (P.ϖ s).val =
  rootDiscr (P.E s) ^ numInfPlaces (P.E s) := by
  rcases congr(√$(prod_eq_abs_norm (P.ϖ s).val)), congr(√$(@different_eq_span_varpi P s).absNorm)
  simp_all [← coe_norm_int, absNorm_differentIdeal (P.E s), abs_discr_eq_rootDiscr_pow,
    (rootDiscr_pos _).le]

end Parameters
end
