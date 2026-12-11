-- Excerpt of grh-compact New/Data/Different.lean:60 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}

lemma excerpt_thi (hp : p.Prime) : chiK P.d p ≠ 1 → 13 ≤ p := Not.imp_symm fun _ ↦
  P.chiK_eq_one_of_dvd hp (.trans (by interval_cases p <;> trivial) (P.3.mul_right (towerDeg 0)))

end Parameters
end
end
