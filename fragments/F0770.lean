-- Excerpt of grh-compact New/Exchange/TriangleLevelExponent.lean:142 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.TriangleLevelExponent

open Circle Complex Finset Fintype LValueData Parameters LevelPlaces
variable {P D} (ϑ : D.TameChar) {p : @Data.Pair P D}
namespace Data.Pair
variable {n} [Fintype n] (H : p.HasLiftRank n) (ϑ : D.TameChar) (s : ℤˣ)
attribute [local simp] intAlgPart denomBound finite_isChosen twist_one_spec Finset.prod_eq_zero_iff
  NeZero.ne mul_div_mul_left

@[simp] lemma excerpt_trivialLift_ne_zero : trivialLift H ϑ ≠ 0 := by simpa using intAlgPart_ne_zero H ϑ

end Data.Pair
