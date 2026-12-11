-- Excerpt of grh-compact New/Data/Different.lean:217 at commit 72fead1, modified as described in REFERENCE.md.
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
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}

@[simp] lemma Parameters.excerpt_placeClass_placeOfInt_eq_neg_one d :
  @placeClass P s P.N₀ d (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.N₀) = -1 := Units.ext_iff.trans
  ⟨by simp [placeOfInt, apply_dite, placeClass, unitsMap_val]; grind [P.pow_d_ne_neg_one 0], by
    simp_all [placeClass_placeOfInt (.symm _), ← coe_int_isUnit_iff_isCoprime]⟩

end
end
