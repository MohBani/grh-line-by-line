-- Excerpt of grh-compact New/Data/Different.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}

@[simp] lemma excerpt_pam v x : Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end Parameters
end
end
