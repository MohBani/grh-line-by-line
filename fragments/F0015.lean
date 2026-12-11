-- Excerpt of grh-compact New/Data/Different.lean:288 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE

lemma excerpt_cms P s : c₀InE P s * (1 - P.c₀InE s) = ↑((P.d + 1) / 4) := by
  simpa using congr(algebraMap _ (𝓞 _) $(c₀_mul_one_sub P.d))

end Parameters
end
