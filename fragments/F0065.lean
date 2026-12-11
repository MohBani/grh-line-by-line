-- Excerpt of grh-compact New/Heights/Heights.lean:47 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.Heights

open Filter Finset IntermediateField Module Real AdjoinSimple
variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

lemma HeightLe.excerpt_mul : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y') :=
  fun ⟨H, α, e, a⟩ ⟨K, β, f, b⟩ ↦
  ⟨H * K, α + β, e + f, by simp_all [exp_add, mul_le_mul, exp_nonneg, mul_mul_mul_comm H K]
                           use a.2.2.2.choose + b.2.2.2.choose; grind⟩
