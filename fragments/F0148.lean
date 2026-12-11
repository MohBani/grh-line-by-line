-- Excerpt of grh-compact New/Seesaw/IntegralAway.lean:26 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IntegralAway

variable {E} [Field E] [CMType E] {q l c d k : ℕ} {n} [Fintype n] [Fact l.Prime] {ι : ℂ →+* ℂ_[l]}
  {g : Gf E n}
omit [Fact l.Prime] in

lemma excerpt_localLevel_le_integralAbove_of_coprime (hl : l.Coprime q) : localLevel n {w : FinPlace E
  | ↑q ∉ w.1} ≤ integralAbove n l := fun _ h w ↦ h w ∘ w.2.notMem_of_isCoprime_of_mem hl.cast
