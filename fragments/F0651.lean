-- Excerpt of grh-compact New/Data/Different.lean:183 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}

lemma Parameters.excerpt_phi_mul v v' x : Φ (v * v') x = Φ v (P.galOfPlace s v' x) := by simp [Φ]

end
end
