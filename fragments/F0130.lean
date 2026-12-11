-- Excerpt of grh-compact New/Patching/OnePrime.lean:72 at commit 72fead1, modified as described in REFERENCE.md.
import New.Patching.OnePrime

open Nat Valued Finset IsLocalRing Units Matrix Pi GeneralLinearGroup SpecialLinearGroup
open Subgroup IsComplement MulAction leftTransversals ZMod
variable {Γ R} [Group Γ] [Fintype Γ] [Ring R] {m} [NeZero m] (ρ : Γ →* R) {H : Subgroup Γ}
  (c : Γ →* Multiplicative (ZMod m)) {S} [Ring S] (σ : R →+* S) (hm : (m : S) = 0)
include hm
omit [NeZero m] in

lemma excerpt_map_eq_of_weights_modEq {ι} (B : _ →+ R) (f g : ι → ℤ) (h : ∀ x, (g x : ZMod m) = f x) :
    σ (B f) = σ (B g) := by simpa [hm, ↓map_nsmul] using congr(σ (B $((funext
    (h · |> (intCast_eq_intCast_iff ..).1 |>.dvd.choose_spec) : f - g = m • _))))
