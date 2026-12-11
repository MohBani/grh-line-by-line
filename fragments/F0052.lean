-- Excerpt of grh-compact New/Data/Different.lean:229 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}

lemma Parameters.excerpt_pps {P s σ} v x : σ (Φ v x) = Φ (@placePerm P s σ v) x := by
  simpa [placePerm,
    Φ] using! congr($(@algHom_eq_of_mk_eq P s _ (.comp σ ⟨Φ 1, by simp⟩) (mk_Φ _)) _).symm

end
end
