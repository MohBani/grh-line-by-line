-- Excerpt of grh-compact New/Data/Different.lean:364 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE

lemma excerpt_iav (v : P.Φ s) : v (P.ϖ s).val = v (P.relDifferentGen s) * √P.d :=
  mk_Φ v ▸ by simp [ϖ, -sqrtNegDInE, -mk_Φ, by
  simpa using congr(√‖Φ v $(exists_unit_mul_relDifferentGen_real.choose_spec.1).val‖)]

end Parameters
end
