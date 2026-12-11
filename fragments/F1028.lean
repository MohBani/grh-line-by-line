-- Excerpt of grh-compact New/Filling/LatticeChart.lean:14 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace Filling
section
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [σ : Side] {γ}

@[fun_prop] lemma excerpt_continuous_besselFn i : Continuous (S.besselFn · i) := by fun_prop [besselFn]

end
end Filling
