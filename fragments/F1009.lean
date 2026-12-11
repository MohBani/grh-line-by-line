-- Excerpt of grh-compact New/Data/Different.lean:142 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}

/-- A chosen primitive N₁-th root of unity ζ in E. -/
def excerpt_ζ := zeta (P.N₁ s) P.K (P.E s)

end Parameters
end
end
