-- Excerpt of grh-compact New/Filling/LatticeChart.lean:16 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

namespace Filling
section
variable {E 𝔰} [Field E] [CMType E] {S : Filling E 𝔰} [σ : Side] {γ}

@[fun_prop] lemma excerpt_continuous_besselKernel :
  Continuous (S.besselKernel γ) := by fun_prop [besselKernel]

end
end Filling
