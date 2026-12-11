-- Excerpt of grh-compact New/Exchange/TriangleLevelExponent.lean:137 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.TriangleLevelExponent

open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left

@[simp] lemma excerpt_intAlgPart_ne_zero : intAlgPart H ϑ ≠ 0 := by grind [ratio_eq_intAlgPart_div H ϑ,
  ratio_ne_zero_and_real]

end Data.Pair
