-- Excerpt of grh-compact New/Data/Different.lean:193 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}

lemma excerpt_tpd : 2 ^ (s + 1) ∣ P.N₁ s := by grind [Parameters, towerDeg,
  mul_dvd_mul, dvd_mul_left]

end
end
