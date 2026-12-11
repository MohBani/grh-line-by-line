# Known results from Lib/: statements

Lib/ is the part of grh-compact that holds known results and general lemmas; this work does not map it (REFERENCE.md, Scope). This file states precisely the Lib/ results that the Annex I arguments use most, and every Lib/ result whose Lib form is not the textbook one. Each entry gives the Lean name and its module, the result as premises => conclusion (read from the Lean declaration), the literature reference that grh-compact's docstrings give, and a note on how the Lib form differs from the textbook form, or on why the declaration is not a known result in the literature sense.

Entries 1 and 2 are the Chowla-Selberg formula and the p-adic absolute value of a Hecke character of U(1). Entries 3 to 27 are the Lib declarations from known-result modules that the most Annex I items name in their Lean proofs, from 11 items down to 5. Entries 28 to 53 are the other Lib declarations whose own docstring marks them as a known result; each states a restricted, non-classical form.

An Annex I item points here from its line "Known results used". Lean names, modules and line numbers refer to grh-compact at the commit given in REFERENCE.md.

Notation: conj denotes complex conjugation or the involution, x* the conjugate transpose, O-hat_E the integral finite adeles, K_0 = G_f intersected with GL_n(O-hat_E) for the finite adelic unitary group G_f of the identity form, AutChar E the continuous characters of U(1)(A_E) trivial on U(1)(E). Names in backticks are Lib definitions.

Many of entries 3 to 27 are not known results in the literature sense: they are membership lemmas, definitional unfoldings or structure fields that sit in a module whose docstring names a known result. Their Note says so.

## 1. `CMLattice.chowla_selberg`

- Lib name: `CMLattice.chowla_selberg`
- Module: Lib.CM.FormalGroup.FormalHeight
- Result: Chowla-Selberg formula, logarithmic form, prime discriminant with 2 split
- Statement: Premises: d is a prime with d = 7 (mod 8), so that K = Q(sqrt(-d)) has prime discriminant -d and 2 splits in K (`PrimeSevenModEight d`). C is a CM datum for d (`CMLattice d`): a lattice Lambda in C with O_K Lambda contained in Lambda, a point t with 2t in Lambda and t, omega t, conj(omega) t not in Lambda (omega = (1 + sqrt(-d))/2), normalised by g_2(Lambda) = 12 P(t)^2 - 4, and a number a_1 with a_1^2 = 12 P(t), P the Weierstrass function of Lambda. For sigma in Aut(C/K), C^sigma is the chosen CM datum for d with a_1(C^sigma) = sigma(a_1(C)) (`CMLattice.galConjugate`), and area(L) = |Im(conj(w_1) w_2)| for a basis w_1, w_2 of L. => Conclusion: there is a complex number u such that (i) |iota_p(u)|_p = 1 for every prime p and every ring homomorphism iota_p : C -> C_p (`PadicPlace p`), and (ii) for every sigma in Aut(C/K), area(Lambda_{C^sigma}) * |sigma(u)|^2 = pi * exp(gamma - Re L'(1, chi)/L(1, chi)) * 2 pi / sqrt(d), where gamma is Euler's constant and chi = (./d) is the Legendre symbol modulo d, the quadratic character of K (`chowlaSelbergConst d` is the exponent).
- Reference: S. Chowla, A. Selberg, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110; B. Gross, On the periods of abelian varieties, arXiv 2005.04194 (module docstring of Lib/CM/FormalGroup/FormalHeight.lean; Lean statement at Lib/CM/FormalGroup/FormalHeight.lean:82).
- Note: The textbook formula expresses the period of a CM curve (equivalently the product of the areas over the ideal classes) through the Gamma values Gamma(a/d)^{chi(a)}. The Lib form is restricted to d prime, d = 7 mod 8; the right side is written with L'/L(1, chi) instead of Gamma values (the two are related by Lerch's formula); and a single u, a p-adic unit at every prime, makes the normalised area the same for every Galois conjugate, so the right side does not depend on sigma (a mean-area form). The module also states the height of the formal group of a CM curve; Deuring (1941) and Silverman, The Arithmetic of Elliptic Curves, IV.7, are the references of that result, not of this one.

## 2. `AutChar.HasWeight.norm_padic_eq_prod`

- Lib name: `AutChar.HasWeight.norm_padic_eq_prod`
- Module: Lib.ClassField.HeckeCharacter.CharacterConjugates
- Result: p-adic absolute value of an algebraic Hecke character of U(1) from its weight
- Statement: Premises: E is a CM field with a CM type (a chosen complex embedding Phi_tau inducing each infinite place tau). mu is a continuous character of U(1)(A_E) trivial on U(1)(E) (`AutChar E`) with weight e : {infinite places} -> Z and tame part psi (`AutChar.HasWeight mu e psi`: psi_w trivial for all but finitely many w, and mu(u) = prod_v u_v^{e(v)} * prod_w psi_w(u mod w) whenever the finite part of u is integral). p is a prime, iota : C -> C_p a ring homomorphism, and u in U(1)(A_E) has archimedean component 1. => Conclusion: |iota(mu(u))|_p = prod_tau |iota_tau(u_f)|_p^{-e(tau)}, where iota_tau(u_f) is the component of the finite adele u_f at the prime of E induced by iota o Phi_tau, mapped to C_p by the continuous extension of iota o Phi_tau to the completion (`adeleExtension`).
- Reference: A. Weil, On a certain type of characters of the idele-class group of an algebraic number-field, Tokyo-Nikko symposium 1955 (1956); exposition A. Raghuram, Notes on the arithmetic of Hecke L-functions, arXiv:2207.03399, section 4 (module docstring of Lib/ClassField/HeckeCharacter/SplittingCharExists.lean; Lean statement at Lib/ClassField/HeckeCharacter/CharacterConjugates.lean:127).
- Note: Classically the p-adic avatar of a Hecke character of type A_0 has absolute value read from the infinity type. The Lib form is for characters of the norm-one torus U(1) of a CM field, gives only the p-adic absolute value of iota(mu(u)), and only for u trivial at infinity; it is a consequence of the definition of weight, not the existence theorem.

## 3. `mem_unitriGroup_of_mem_floorGroup`

- Lib name: `mem_unitriGroup_of_mem_floorGroup`
- Module: Lib.DiscreteSeries.Bruhat.FloorGroups
- Result: inclusion H_l in Q_l of flag subgroups of U(T)
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). Premises: l a natural number, g in U(T), g in H_l. => Conclusion: g in Q_l.
- Reference: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric Analysis, Ch. I section 5 (module docstring of Lib/DiscreteSeries/Bruhat/ComplexPlace.lean; Lean statement at Lib/DiscreteSeries/Bruhat/FloorGroups.lean:143).
- Note: Not a classical theorem: an inclusion between two flag subgroups that follows from their definitions. It is classed as a known result only because its module is part of the result on isotropic flags in unitary groups.

## 4. `mem_Ô`

- Lib name: `mem_Ô`
- Module: Lib.Adelic.Adeles.CoprimeValuation
- Result: integral finite adeles, membership criterion
- Statement: Premises: E a number field, x a finite adele of E. => Conclusion: x lies in O-hat_E (the finite adeles integral at every finite place) if and only if v_w(x_w) <= 1 for every finite place w, v_w the valuation of E_w.
- Reference: J. W. S. Cassels, Global Fields, in Cassels-Frohlich, Algebraic Number Theory (1967), ch. II sections 14-16; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/CoprimeValuation.lean:98).
- Note: Definitional: O-hat_E is defined as the intersection of the preimages of the local integer rings. The module's named result (base change, discreteness, compact quotient, modulus) is not what this lemma states.

## 5. `star_mem_Ô`

- Lib name: `star_mem_Ô`
- Module: Lib.Adelic.Adeles.AdeleTopology
- Result: integral finite adeles are stable under complex conjugation
- Statement: Premises: E a CM field, the finite adeles carrying the involution induced by complex conjugation of E (the component of conj(x) at w is the conjugate of the component of x at conj(w)); x in O-hat_E. => Conclusion: conj(x) lies in O-hat_E.
- Reference: J. W. S. Cassels, Global Fields, in Cassels-Frohlich (1967), ch. II sections 14-16; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/AdeleTopology.lean:161).
- Note: Elementary consequence of mem_Ô (conjugation permutes the finite places and preserves valuations); not the module's named result.

## 6. `Membership.mem.isIntMatrix`

- Lib name: `Membership.mem.isIntMatrix`
- Module: Lib.General.LinearAlgebra.ColumnLattices
- Result: elements of GL_n(R) have entries in R
- Statement: Premises: A a commutative ring, R a subring, k in GL_n(R), that is k in GL_n(A) with k and k^{-1} both having entries in R (`intGL n R`). => Conclusion: every entry of k lies in R.
- Reference: T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963) (module docstring of Lib/General/LinearAlgebra/ColumnLattices.lean; Lean statement at Lib/General/LinearAlgebra/ColumnLattices.lean:52).
- Note: A projection of the definition of GL_n(R). Its module also holds general lemmas (textbook or folklore); the attached result name (commutativity of the spherical Hecke algebra) does not describe this lemma.

## 7. `mem_unitriGroup_of_mem_besselU`

- Lib name: `mem_unitriGroup_of_mem_besselU`
- Module: Lib.DiscreteSeries.Bruhat.FloorGroups
- Result: inclusion U in Q_l of flag subgroups of U(T)
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). Premises: l a natural number, g in U(T), g in U. => Conclusion: g in Q_l.
- Reference: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric Analysis, Ch. I section 5 (module docstring of Lib/DiscreteSeries/Bruhat/ComplexPlace.lean; Lean statement at Lib/DiscreteSeries/Bruhat/FloorGroups.lean:118).
- Note: Definitional inclusion of flag subgroups, not a classical theorem.

## 8. `mem_besselU`

- Lib name: `mem_besselU`
- Module: Lib.General.LinearAlgebra.ColumnLattices
- Result: membership in the Bessel unipotent group
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). Premises: x in U(T). => Conclusion: x in U if and only if x_ij = delta_ij for all basis indices i, j with level(j) <= level(i).
- Reference: T. Tamagawa, Ann. Math. 77 (1963) (module docstring of Lib/General/LinearAlgebra/ColumnLattices.lean; Lean statement at Lib/General/LinearAlgebra/ColumnLattices.lean:70).
- Note: Unfolds the definition of U (block upper unitriangular for the levels, identity diagonal blocks); proved by rfl.

## 9. `reduceFamily_liftResidue`

- Lib name: `reduceFamily_liftResidue`
- Module: Lib.Weil.Unramified.SphericalHecke
- Result: reduction of the chosen lift of residues
- Statement: Premises: E a CM field; (w_i), i in a finite set, finite places of E that are pairwise distinct with conj(w_i) != w_j for all i, j (`IsConjApart w`); s = (s_i) in prod_i GL_n(k_{w_i}). K_0 = G_f intersected with GL_n(O-hat) for the finite adelic unitary group G_f of the identity form. liftResidue(s) is an element of K_0 supported above the w_i and their conjugates, chosen by `exists_reduceFamily_eq`. => Conclusion: the reduction of liftResidue(s) modulo w_i is s_i for every i.
- Reference: T. Tamagawa, Ann. Math. 77 (1963); S. Rallis, Amer. J. Math. 104 (1982) (module docstring of Lib/General/LinearAlgebra/ColumnLattices.lean; Lean statement at Lib/Weil/Unramified/SphericalHecke.lean:196).
- Note: The defining property of a choice. The content is the surjectivity of K_0 -> prod_i GL_n(k_{w_i}) at conjugation-apart places (`exists_reduceFamily_eq`, Lib/Adelic/Unitary/CongruenceLevel.lean:153), proved via the splitting U_n(E_w x E_{conj w}) = GL_n(E_w).

## 10. `places_levelModulus`

- Lib name: `places_levelModulus`
- Module: Lib.ClassField.HeckeCharacter.LevelModulus
- Result: prime divisors of the level modulus
- Statement: Premises: E a CM field; S a level datum (`LevelPlaces E`): finite families of chosen places M_i and twist places Q_j that together are pairwise distinct with no place conjugate to another or to itself; c >= 1. levelModulus(S, c) is the modulus M^c Q, M the product of the chosen primes and Q that of the twist primes. => Conclusion: the set of finite places dividing M^c Q is exactly {M_i} union {Q_j}.
- Reference: A. Weil, Tokyo-Nikko symposium 1955 (1956); A. Raghuram, arXiv:2207.03399, section 4 (module docstring of Lib/ClassField/HeckeCharacter/SplittingCharExists.lean; Lean statement at Lib/ClassField/HeckeCharacter/LevelModulus.lean:144).
- Note: Elementary fact about prime factorisation of the modulus; not a classical theorem.

## 11. `LevelPlaces.apart`

- Lib name: `LevelPlaces.apart`
- Module: Lib.Adelic.CuspForms.LevelForms
- Result: level places are conjugation-apart (structure field)
- Statement: Premises: S a level datum (`LevelPlaces E`) for a CM field E. => Conclusion: the combined family (chosen places, twist places) is injective and conj(w_i) != w_j for all indices i, j (`IsConjApart`).
- Reference: A. Borel, Automorphic forms on reductive groups (Park City lectures), 7.6-7.9 (module docstring of Lib/Adelic/CuspForms/Petersson.lean; declared as a field at Lib/Adelic/CuspForms/LevelForms.lean:27).
- Note: Not a theorem: a hypothesis that every level datum carries by construction (a structure field, which Lean exposes as a theorem). It is not a known result in the literature sense.

## 12. `levelOf_le_Kf`

- Lib name: `levelOf_le_Kf`
- Module: Lib.Adelic.Unitary.CongruenceLevel
- Result: congruence level is contained in K_0
- Statement: Premises: E a CM field, (w_i) finite places, H a subgroup of prod_i GL_n(k_{w_i}). levelOf(w, H) is the set of k in K_0 whose reductions (k mod w_i)_i lie in H. => Conclusion: levelOf(w, H) is a subgroup of K_0.
- Reference: V. Platonov, A. Rapinchuk, Algebraic Groups and Number Theory, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93 (module docstring of Lib/Adelic/Unitary/CongruenceLevel.lean; Lean statement at Lib/Adelic/Unitary/CongruenceLevel.lean:121).
- Note: Immediate from the definition.

## 13. `mem_Kf`

- Lib name: `mem_Kf`
- Module: Lib.Adelic.Unitary.SpaceDefs
- Result: membership in K_0 by integral entries
- Statement: Premises: E a CM field, g in G_f, the finite adelic unitary group of the identity form of rank n. => Conclusion: g lies in K_0 = G_f intersected with GL_n(O-hat_E) if and only if every entry g_ij lies in O-hat_E.
- Reference: V. Platonov, A. Rapinchuk, Algebraic Groups and Number Theory (1994), ch. 5 (module docstring of Lib/Adelic/Reduction/MinkowskiSecond.lean; Lean statement at Lib/Adelic/Unitary/SpaceDefs.lean:189).
- Note: Elementary: g^{-1} is the conjugate transpose of g, so integrality of g gives integrality of g^{-1} (via star_mem_Ô).

## 14. `IsIntMatrix.isInt_conjTranspose`

- Lib name: `IsIntMatrix.isInt_conjTranspose`
- Module: Lib.General.LinearAlgebra.ColumnLattices
- Result: conjugate transpose of an integral matrix is integral
- Statement: Premises: A a commutative ring with involution, R a subring stable under the involution (`IsStarStable R`), M a matrix with entries in R. => Conclusion: the conjugate transpose M* has entries in R.
- Reference: T. Tamagawa, Ann. Math. 77 (1963) (module docstring of Lib/General/LinearAlgebra/ColumnLattices.lean; Lean statement at Lib/General/LinearAlgebra/ColumnLattices.lean:62).
- Note: Elementary.

## 15. `card_ResField`

- Lib name: `card_ResField`
- Module: Lib.Adelic.Adeles.AdeleTopology
- Result: cardinality of the residue field is the absolute norm
- Statement: Premises: E a number field, w a finite place of E, k_w the residue field of the integers of the completion E_w. => Conclusion: #k_w = q_w, the absolute norm N(w) of the prime ideal w.
- Reference: J. W. S. Cassels, Global Fields, in Cassels-Frohlich (1967), ch. II; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/AdeleTopology.lean:37).
- Note: Standard (residue field of the completion equals O_E/w); not the module's named result.

## 16. `diagramWeight_apply`

- Lib name: `diagramWeight_apply`
- Module: Lib.GLn.SchurModule.Nabla
- Result: value of the diagram weight
- Statement: Premises: bounds N_tau and column multiplicities kappa_tau(h) for tau in a finite set. diagramWeight(N, kappa) is the finitely supported function sum_tau sum_{h < N_tau} kappa_tau(h) sum_{i < h} delta_{(tau, i)}. => Conclusion: its value at (tau, i) is sum over i < h < N_tau of kappa_tau(h).
- Reference: De Concini, Eisenbud, Procesi, Young diagrams and determinantal varieties, Invent. Math. 56 (1980); Akin, Buchsbaum, Weyman, Adv. Math. 44 (1982), II.2.16, II.4.11 (module docstring of Lib/GLn/SchurModule/MinorBasis.lean; Lean statement at Lib/GLn/SchurModule/Nabla.lean:75).
- Note: A computation with the definition; not a classical theorem.

## 17. `AutChar.HasWeight.mul`

- Lib name: `AutChar.HasWeight.mul`
- Module: Lib.ClassField.HeckeCharacter.CharacterConjugates
- Result: weights and tame parts multiply
- Statement: Premises: E a CM field with a CM type; mu has weight e and tame part psi, nu has weight e' and tame part psi' (`AutChar.HasWeight`). => Conclusion: mu nu has weight e + e' and tame part psi psi'.
- Reference: A. Weil, Tokyo-Nikko symposium 1955 (1956); A. Raghuram, arXiv:2207.03399, section 4 (module docstring of Lib/ClassField/HeckeCharacter/SplittingCharExists.lean; Lean statement at Lib/ClassField/HeckeCharacter/CharacterConjugates.lean:54).
- Note: Elementary from the definition of weight.

## 18. `besselS_le_normalizer_besselU`

- Lib name: `besselS_le_normalizer_besselU`
- Module: Lib.Adelic.Poincare.BesselSubgroup
- Result: the Bessel subgroup S normalises U
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). The Bessel subgroup S (`besselS`) is Q_n, the elements unitriangular on the frame e_1, ..., e_rho, z. Premises: s in S. => Conclusion: s U s^{-1} = U (S is contained in the normaliser of U).
- Reference: A. Borel, Introduction to automorphic forms, Proc. Sympos. Pure Math. 9 (1966); V. Platonov, A. Rapinchuk (1994) section 7.1; W. T. Gan, B. Gross, D. Prasad, Asterisque 346 (2012) (module docstring of Lib/Adelic/Poincare/BesselSubgroup.lean; Lean statement at Lib/Adelic/Poincare/BesselSubgroup.lean:43).
- Note: A structural fact about the parabolic set-up; the module's named result (Poincare series along a Bessel subgroup) is not this lemma.

## 19. `IntegralPlace.unitaryLevel_open_compact`

- Lib name: `IntegralPlace.unitaryLevel_open_compact`
- Module: Lib.Adelic.Adeles.FinitePlaceDensity
- Result: congruence subgroups of U(J) are open, U(J) cap GL_n(R) is compact
- Statement: Premises: A a semilocal field with involution carrying an integral place structure (`IntegralPlace A`: a compact open subring R of volume 1, self-dual for the additive character, compatible with the involution data); J a square matrix over A. unitaryLevel(R, g, J) = {k in U(J) : k in GL_n(R), k = 1 mod g}. => Conclusion: unitaryLevel(R, g, J) is open in U(J) for every unit g of A, and unitaryLevel(R, 1, J) = U(J) cap GL_n(R) is compact.
- Reference: J. W. S. Cassels, Global Fields (1967), ch. II sections 14-16; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/FinitePlaceDensity.lean:184).
- Note: Standard topology of p-adic groups, stated for an abstract integral place.

## 20. `isAdapted_homSource`

- Lib name: `isAdapted_homSource`
- Module: Lib.SiegelWeil.SingularForms.AdaptedHom
- Result: identity is adapted for the Hom splitting
- Statement: Premises: E a CM field with a CM type and Weil data; A a splitting (frames k, l, iota) of the hermitian space W' over W that is base adapted (`IsBaseAdapted A`: its adelic frame has orthonormal columns at every infinite place and integral finite entries); T a hermitian space with adelic frame x. homSource(A, T) is the induced splitting of Hom(W', T) over Hom(W, T). => Conclusion: the identity element is adapted to t = (x^{-1})* (Kronecker) 1_p for homSource(A, T), i.e. the frame matrix of the splitting at g = 1 and t has orthonormal columns at every infinite place and integral finite entries (`IsAdapted`, `IsOrthoIntegral`).
- Reference: U. A. First, Witt's extension theorem for quadratic spaces over semiperfect rings, J. Pure Appl. Algebra 219 (2015), Cor. 4.9, 4.11 (module docstring of Lib/SiegelWeil/SingularForms/AdaptedHom.lean; Lean statement at Lib/SiegelWeil/SingularForms/AdaptedHom.lean:181).
- Note: A bookkeeping lemma about Kronecker frames; it is not Witt's theorem, which the module's result name suggests.

## 21. `algebraMap_mem_Ô`

- Lib name: `algebraMap_mem_Ô`
- Module: Lib.Adelic.Adeles.AdeleTopology
- Result: a global element is an integral adele iff it is an algebraic integer
- Statement: Premises: E a number field, x in E. => Conclusion: the image of x in the finite adeles lies in O-hat_E if and only if x is integral over Z.
- Reference: J. W. S. Cassels, Global Fields (1967), ch. II sections 14-16; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/AdeleTopology.lean:78).
- Note: Standard: O_E is the intersection of the valuation rings of its finite places.

## 22. `v_algebraMap_eq_intValuation`

- Lib name: `v_algebraMap_eq_intValuation`
- Module: Lib.Adelic.Adeles.CoprimeValuation
- Result: valuation of an integer in the completion
- Statement: Premises: K a number field, w a finite place, x in O_K. => Conclusion: the valuation of the image of x in K_w equals the w-adic valuation of x computed in O_K (`intValuation`).
- Reference: J. W. S. Cassels, Global Fields (1967), ch. II; A. Weil, Basic Number Theory, ch. IV (module docstring of Lib/Adelic/Adeles/IdeleHilbert90.lean; Lean statement at Lib/Adelic/Adeles/CoprimeValuation.lean:125).
- Note: Compatibility of two normalisations of the same valuation.

## 23. `pairWeil_integrated_fin`

- Lib name: `pairWeil_integrated_fin`
- Module: Lib.Weil.DualPair.PairReal
- Result: finite-adelic action commutes with the Fock integration
- Statement: Premises: E a CM field; S, T hermitian spaces; a, b in AutChar E; omega_{a,b} the representation (g, h) -> a(det h) b(det g)^{-1} omega(x -> h x g^{-1}) of U_S(A) x U_T(A) on the data space of Hom(S, T); v in the Fock space, f a datum, and v (x) f = integral of v(y) rho(y) f dy (`integrated`). k, k' finite adelic elements of U_S and U_T. => Conclusion: omega_{a,b}((1, k), (1, k'))(v (x) f) = v (x) omega_{a,b}((1, k), (1, k')) f.
- Reference: S. Kudla, Seesaw dual reductive pairs, Progr. Math. 46 (1984); Harris, Kudla, Sweet, J. Amer. Math. Soc. 9 (1996), section 1 (module docstring of Lib/Weil/DualPair/KernelDecay.lean; Lean statement at Lib/Weil/DualPair/PairReal.lean:101).
- Note: A commutation identity of the construction (archimedean and finite components act on separate factors); not a classical theorem.

## 24. `Space.mem_levelSpace_formRep_iff`

- Lib name: `Space.mem_levelSpace_formRep_iff`
- Module: Lib.Adelic.CuspForms.RealConvolution
- Result: K-fixed forms are forms of level K
- Statement: Premises: E a CM field, V a hermitian space, alpha a type, y a form of type alpha, J a subgroup of G_f. => Conclusion: y is fixed by J under right translation (y in the level space of `formRep`) if and only if y(g (1, k)) = y(g) for all k in J and all g in G = G_infinity x G_f (`HasLevel y J`).
- Reference: A. Borel, Automorphic forms on reductive groups (Park City lectures), 7.6-7.9 and 8.3-8.4 (module docstring of Lib/Adelic/CuspForms/Petersson.lean; Lean statement at Lib/Adelic/CuspForms/RealConvolution.lean:96).
- Note: Definitional unfolding.

## 25. `Lift.KummerChart.JumpLattice.frobGroup_smul_smul`

- Lib name: `Lift.KummerChart.JumpLattice.frobGroup_smul_smul`
- Module: Lib.PadicHodge.WachGamma.KisinModuleDefs
- Result: semilinearity of the Frobenius-Galois action
- Statement: Premises: L a lattice datum for a Kummer chart, Gamma the Galois group, m in Z x Gamma acting on A_inf (as phi^n g) and on W(C^flat) (x) L, r in A_inf, x in W(C^flat) (x) L. => Conclusion: m (r x) = (m r)(m x).
- Reference: L. Herr, Sur la cohomologie galoisienne des corps p-adiques, Bull. SMF 126 (1998) 563-600 (module docstring of Lib/PadicHodge/WachGamma/KisinModuleDefs.lean; Lean statement at Lib/PadicHodge/WachGamma/KisinModuleDefs.lean:220).
- Note: Semilinearity of a diagonal action; not a classical theorem.

## 26. `map_classSum`

- Lib name: `map_classSum`
- Module: Lib.GLn.Dual.ClassSum
- Result: additive maps commute with class sums
- Statement: Premises: G a topological group, Gamma, K subgroups with finitely many double cosets Gamma\G/K, finite groups Gamma cap g K g^{-1}, K open and compact (`HasFiniteType`); W, W' rational vector spaces; L : W -> W' additive; f : G -> W. classSum(f) = sum over double cosets c of f(g_c)/#(Gamma cap g_c K g_c^{-1}). => Conclusion: L(classSum(f)) = classSum(L o f).
- Reference: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions (1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) (module docstring of Lib/Adelic/Hecke/ClassMean.lean; Lean statement at Lib/GLn/Dual/ClassSum.lean:95).
- Note: Linearity of a finite weighted sum. Its module is part of two known results; this lemma belongs to the one on weighted class sums.

## 27. `unipotentBelow_eq_besselU`

- Lib name: `unipotentBelow_eq_besselU`
- Module: Lib.DiscreteSeries.Bruhat.FloorGroups
- Result: N_{<l} equals U for l >= rho
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). N_{<l} (`unipotentBelow l`) is the subgroup of g that are block upper unitriangular, with identity diagonal blocks, for the levels of the basis vectors of floor < l (the others put at level rho). Premises: rho <= l. => Conclusion: N_{<l} = U.
- Reference: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric Analysis, Ch. I section 5 (module docstring of Lib/DiscreteSeries/Bruhat/ComplexPlace.lean; Lean statement at Lib/DiscreteSeries/Bruhat/FloorGroups.lean:122).
- Note: Definitional comparison of two subgroups.

## 28. `IsEdge.isArrow`

- Lib name: `IsEdge.isArrow`
- Module: Lib.Weil.Lift.Arrow
- Result: joint harmonics give theta lifts between discrete series types (arrow from an edge)
- Statement: Premises: E a CM field with a CM type and Weil data; S, T hermitian spaces; Phi an edge e -> e' for the real Weil representation Omega_{gamma, gamma'} (`IsEdge`: a half edge for Omega with kernels e, e', and also for Omega with its two groups exchanged with kernels conj(e'), conj(e)); a, b in AutChar E of weights gamma, gamma' (tame parts psi, psi'); f in the finite part of the data space of Hom(S, T). => Conclusion: Phi (x) f is an arrow e -> e' for the theta kernel of omega_{a,b} (every form of type e on S is rapidly decreasing and its lift by Phi (x) f is a form of type e' on T), and an arrow conj(e') -> conj(e) for the swapped kernel.
- Reference: J.-S. Li, Theta lifting for unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); R. Howe, J. Amer. Math. Soc. 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8 (module docstring of Lib/Weil/Lift/Edge.lean; Lean statement at Lib/Weil/Lift/Arrow.lean:41).
- Note: Non-classical form: parameters with large gaps, types given by integrable projector kernels, and the lift carries forms of one type to the other in both directions without Howe duality.

## 29. `Lift.KummerChart.JumpLattice.frame_theorem`

- Lib name: `Lift.KummerChart.JumpLattice.frame_theorem`
- Module: Lib.PadicHodge.WachKisin.FrameTheorem
- Result: Kisin lattice of a crystalline lattice (frame theorem)
- Statement: Premises: L a crystalline lattice datum for a Kummer chart (`Lift.KummerChart.JumpLattice`), h = `jumpBound` the least bound of the absolute values of its jumps, M = `kisinModule`, A_inf M = `kisinAinf`, E(u) the Eisenstein unit, tau the period element. => Conclusion: (a) every S-linear map A_inf -> S preserves the linear relations among points of `valueFieldPoints`; (b) if 3e <= p^l and eA <= p^l delta, then p^{4 delta} x lies in the S-span of the points of phi^l(M) that are Gamma'-invariant modulo Fil^A for all forms mu, for every such point x; (c) kisinAinf is the A_inf-span of M; (d) for crystalline forms mu and y in M, E^h mu(y) lies in the image of the bicommutant; (e) if d is cancellable against powers of E in B^+, then x in kisinAinf with E^{2h} mu(x) in B^+ d for all crystalline mu lies in d kisinAinf; (f) tau^h kisinAinf is contained in A_inf (x) L; (g) tau^h (A_inf (x) L) is contained in kisinAinf; (h) E^h phi(M) is contained in M.
- Reference: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006), 459-496; Bhatt-Morrow-Scholze, Publ. IHES 128 (2018), 4.26-4.34; Cais-Liu, Doc. Math. 21 (2016) (module docstring of Lib/PadicHodge/WachKisin/PeriodMatrixFrame.lean; Lean statement at Lib/PadicHodge/WachKisin/FrameTheorem.lean:52).
- Note: Non-classical form: only existence of a free finite-height lattice inside A_inf spanning the crystalline periods, no equivalence of categories, proved by linear retractions without slope theory or etale phi-modules.

## 30. `rallis_inner_product_euler`

- Lib name: `rallis_inner_product_euler`
- Module: Lib.Weil.CompactLift.RallisFormula
- Result: Rallis inner product formula by doubling (Weil range, coset-sum form)
- Statement: Premises: E a CM field with Weil data; S of rank n and T of rank m with m > 2n; v an edge e -> e' for Omega_{gamma, gamma'}. => Conclusion: there is A != 0 such that for all a, b in AutChar E of weights gamma, gamma', every finite datum F sharp for (b, S_0, J, c) (`IsSharp`), every form y of type e on S of level J, and the lift L by v (x) F (`formLift`): (i) L y = 0 implies y = 0; (ii) for every y', A c times the coset terms `cosetTerm`(m, b, complement of S_0, y', y) sum to the Petersson product <L y', L y>_T.
- Reference: S. Rallis, L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428 (1992); Y. Liu (2011) Prop 2.3; Eischen-Harris-Li-Skinner 4.1.4 (module docstring of Lib/SiegelWeil/RallisInner/SharpData.lean; Lean statement at Lib/Weil/CompactLift/RallisFormula.lean:250).
- Note: Non-classical form: only Weil's range m > 2n, rapidly decreasing (not cuspidal) forms, an unspecified constant A, boundary orbits removed by the test datum, and the unramified integrals left as a convergent coset sum; no L-function appears.

## 31. `relIndex_levelOf`

- Lib name: `relIndex_levelOf`
- Module: Lib.Adelic.Unitary.CongruenceLevel
- Result: index of a congruence level in K_0
- Statement: Premises: E a CM field; (w_i), i in a finite set, finite places that are conjugation-apart (`IsConjApart`); H a subgroup of prod_i GL_n(k_{w_i}). => Conclusion: [K_0 : levelOf(w, H)] = [prod_i GL_n(k_{w_i}) : H].
- Reference: V. Platonov, A. Rapinchuk, ch. 3 and 5; B. H. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93 (module docstring of Lib/Adelic/Unitary/CongruenceLevel.lean; Lean statement at Lib/Adelic/Unitary/CongruenceLevel.lean:159).
- Note: Non-classical form: levels in the unitary group of the identity form only, cut out by reductions at conjugation-apart (split) places, where reduction is onto.

## 32. `avatarCompatAt_of_stablyUnram`

- Lib name: `avatarCompatAt_of_stablyUnram`
- Module: Lib.GaloisRep.Main.AvatarCompatibility
- Result: local behaviour of the l-adic avatar of an algebraic Hecke character
- Statement: Premises: l a prime with a chosen isomorphism iota_l : C -> Qbar_l; E an embedded CM field that is stably unramified (`StablyUnram E`); w a finite place of E; theta an algebraic Hecke character of type n. => Conclusion: `AvatarCompatAt w theta`: at every place A of the algebraic closure above w, the avatar r of theta has finite type at A, has jumps -n(iota^{-1} tau), and for every s with s^{-1} a Frobenius of degree m <= 1 at A there is a local idele x at w of valuation exp(-m) whose local Artin image is s and such that X - iota(theta_w(x)) kills s.
- Reference: J.-P. Serre, Abelian l-adic representations and elliptic curves (1968), II-III; B. Conrad, Lifting global representations with local properties, App. B (module docstring of Lib/GaloisRep/Main/AvatarCompatibility.lean; Lean statement at Lib/GaloisRep/Main/AvatarCompatibility.lean:162).
- Note: Non-classical form: for stably unramified CM fields only, and the behaviour above l is read from the rank-one case of the Galois representations built in the file, not from Lubin-Tate theory.

## 33. `measurePreserving_orbitMeasure`

- Lib name: `measurePreserving_orbitMeasure`
- Module: Lib.Adelic.QuotientMeasure.Packing
- Result: unfolding: Weil's quotient integration formula in cutoff form
- Statement: Premises: H a group acting measurably on a measurable space X; nu an s-finite, inversion-invariant measure on H; mu an s-finite H-invariant measure on X; the action admits a cutoff (`HasCutoff`: a measurable beta : X -> [0, infinity] with integral over H of beta(h x) d nu(h) = 1 for all x), and beta mu is mu with density beta (`orbitMeasure`). => Conclusion: (x, h) -> h x is measure preserving from (beta mu) x nu to mu.
- Reference: O. Kallenberg, Probab. Theory Related Fields 139 (2007) 285-310, Lemma 2.1 and Theorem 2.4; classical form N. Bourbaki, Integration VII (1963) (module docstring of Lib/Adelic/QuotientMeasure/Unimodular.lean; Lean statement at Lib/Adelic/QuotientMeasure/Packing.lean:75).
- Note: Non-classical form: no quotient space or quotient measure; the quotient integral is replaced by integration against a cutoff weight of mass one on each orbit.

## 34. `linearIndependent_nablaBasis`

- Lib name: `linearIndependent_nablaBasis`
- Module: Lib.GLn.SchurModule.SchurMatrix
- Result: standard basis theorem for Schur modules (linear independence of minor products)
- Statement: Premises: R any commutative ring; finite families of blocks n_tau and column multiplicities kappa. => Conclusion: the polynomials b_i = prod_tau (minor product of the filling i_tau in the rows of block tau), i ranging over families of chosen standard fillings (`nablaBasis`), are linearly independent over R.
- Reference: De Concini, Eisenbud, Procesi, Invent. Math. 56 (1980); Akin, Buchsbaum, Weyman, Adv. Math. 44 (1982), II.2.16, II.4.11 (module docstring of Lib/GLn/SchurModule/MinorBasis.lean; Lean statement at Lib/GLn/SchurModule/SchurMatrix.lean:42).
- Note: Non-classical form: the basis is a set of products of minors built one row at a time, not semistandard bitableaux; this lemma is only the linear independence half.

## 35. `witt`

- Lib name: `witt`
- Module: Lib.Adelic.Witt.FrameAction
- Result: Witt's extension theorem for hermitian frames over a field
- Statement: Premises: R a field with involution having some z with z - conj(z) a unit; J an invertible n x n matrix with J* = J; X, Y n x k matrices with left inverses and X* J X = Y* J Y. => Conclusion: there is g in U(J) with g X = Y.
- Reference: Dieudonne, La geometrie des groupes classiques (1955); U. A. First, J. Pure Appl. Algebra 219 (2015), Cor. 4.9, 4.11 (module docstring of Lib/SiegelWeil/SingularForms/AdaptedHom.lean; Lean statement at Lib/Adelic/Witt/FrameAction.lean:140).
- Note: Close to the classical theorem, but stated for frames (matrices with a left inverse) and only for a non-trivial involution (the hermitian case).

## 36. `AutChar.exists_hasWeight_of_prod_eq_one`

- Lib name: `AutChar.exists_hasWeight_of_prod_eq_one`
- Module: Lib.ClassField.HeckeCharacter.CharacterConjugates
- Result: existence of an algebraic Hecke character of U(1) with given weight and tame part
- Statement: Premises: E a CM field with a CM type Phi; e : {infinite places} -> Z; residue characters psi_w trivial for w outside a finite set S; for every u in E with u conj(u) = 1 that is integral, prod_v Phi_v(u)^{e(v)} * prod_{w in S} psi_w(u mod w) = 1. => Conclusion: some continuous character mu of U(1)(A_E), trivial on U(1)(E), has weight e and tame part psi.
- Reference: A. Weil, Tokyo-Nikko symposium 1955 (1956); A. Raghuram, arXiv:2207.03399, section 4 (module docstring of Lib/ClassField/HeckeCharacter/SplittingCharExists.lean; Lean statement at Lib/ClassField/HeckeCharacter/CharacterConjugates.lean:82).
- Note: Non-classical form: for tamely ramified characters of the norm-one torus of a CM field rather than general Hecke characters of type A_0.

## 37. `Space.IsForm.mem_rapidFunctions`

- Lib name: `Space.IsForm.mem_rapidFunctions`
- Module: Lib.Adelic.CuspForms.ReproducingKernel
- Result: forms of cusp-kernel type decay rapidly
- Statement: Premises: E a CM field, V a hermitian space, e a cusp kernel of order B on G_infinity (`IsCuspKernel B e`: an idempotent kernel with integrable moments up to order B+1, bounded B-th moment and reproduced by a compactly supported bump), F a form of type e for V. => Conclusion: F is automorphic of rapid decay: |F| times any power of the height is bounded.
- Reference: A. Borel, Park City lectures, 7.6-7.9 and 8.3-8.4; S. Miller, W. Schmid, Adv. Math. 231 (2012) (module docstring of Lib/Adelic/CuspForms/Petersson.lean; Lean statement at Lib/Adelic/CuspForms/ReproducingKernel.lean:48).
- Note: Non-classical form: a form is a bounded function reproduced by an integrable idempotent kernel, with no differential equation, and cuspidality is a bound along unipotent orbits.

## 38. `IsMatch.exists_isJointHarmonic`

- Lib name: `IsMatch.exists_isJointHarmonic`
- Module: Lib.DiscreteSeries.Theta.JointHarmonicExists
- Result: existence of a joint harmonic for matching discrete series parameters
- Statement: Premises: T a Fock model of a real unitary dual pair; parameters l, l' that match (`IsMatch`: gaps at least 500(n+n')^3 and the row and column matching conditions); a layering of l (`IsLayering T l nu rho kappa`, a section hypothesis). => Conclusion: there is a joint harmonic Phi (`IsJointHarmonic`): a nonzero polynomial, highest of the lowest K-types of l and l' for the row and column actions, and harmonic along rows and along columns.
- Reference: J.-S. Li, Duke Math. J. 61 (1990) 913-937; R. Howe, J. Amer. Math. Soc. 2 (1989); A. Paul, J. Funct. Anal. 159 (1998) (module docstring of Lib/DiscreteSeries/Theta/LocalThetaCorrespondence.lean; Lean statement at Lib/DiscreteSeries/Theta/JointHarmonicExists.lean:91).
- Note: Non-classical form: only matched parameters with large gaps, on Fock space.

## 39. `IsMatch.unique`

- Lib name: `IsMatch.unique`
- Module: Lib.DiscreteSeries.Theta.JointHarmonicUnique
- Result: uniqueness of the joint harmonic up to scalar
- Statement: Premises: T a Fock model of a real unitary dual pair, l, l' matching parameters (`IsMatch`, a section hypothesis), P and Q pre-joint harmonic (`IsPreJointHarmonic`: nonzero, killed by the row and column Laplacians, K-highest of the lowest K-type of l, killed by the compact raising column operators for l'). => Conclusion: P = c Q for some complex c.
- Reference: J.-S. Li, Duke Math. J. 61 (1990); R. Howe, J. Amer. Math. Soc. 2 (1989); A. Paul, J. Funct. Anal. 159 (1998) (module docstring of Lib/DiscreteSeries/Theta/LocalThetaCorrespondence.lean; Lean statement at Lib/DiscreteSeries/Theta/JointHarmonicUnique.lean:107).
- Note: Non-classical form: only matched parameters with large gaps, on Fock space.

## 40. `isEdge_of_isJointHarmonic`

- Lib name: `isEdge_of_isJointHarmonic`
- Module: Lib.Weil.Lift.Edge
- Result: product of local joint harmonics is an edge
- Statement: Premises: positive ranks s, t; for each infinite place w, Phi_w is a joint harmonic for the standard Fock pair (t, s, gamma_w, -gamma'_w) with parameters l'_w, -l_w. => Conclusion: the Fock vector of prod_w Phi_w (separate variables per place) is an edge for Omega_{gamma, gamma'} with kernels typeKernel(l, s) and typeKernel(l', t).
- Reference: J.-S. Li, Duke Math. J. 61 (1990); R. Howe, J. Amer. Math. Soc. 2 (1989); A. Ichino, arXiv 2002.09148, Lemma 7.8 (module docstring of Lib/Weil/Lift/Edge.lean; Lean statement at Lib/Weil/Lift/Edge.lean:118).
- Note: Non-classical form: large-gap parameters and integrable projector kernels, without Howe duality.

## 41. `hecke_transfer_of_equivariant`

- Lib name: `hecke_transfer_of_equivariant`
- Module: Lib.Weil.Unramified.HeckeTransfer
- Result: unramified Hecke transfer for a theta-equivariant functional (Eichler commutation)
- Statement: Premises: E a CM field with Weil data; w a split finite place with norm q; S of rank n and T of rank m = n + k; a, b in AutChar E unramified at w; f a datum on Hom(S, T) that is the vacuum at w; Lambda linear from the data space to W, and representations pi, rho of the finite adelic groups of S and T on W with Lambda(omega_{a,b}((1, g), (1, h)) f) = pi(g) rho(h) Lambda(f) for all finite g, h. => Conclusion: Lambda(f) is spherical at w for pi and for rho, and for every complex X, P^rho_w(X) Lambda(f) = prod_{l < k}(1 - q^l a_w X) * P^pi_{conj w}(q^k a_w / b_w * X) Lambda(f), where P is the Hecke polynomial operator and a_w = frobValue(a, n, w), b_w = frobValue(b, m, w).
- Reference: T. Tamagawa, Ann. Math. 77 (1963); S. Rallis, Amer. J. Math. 104 (1982); R. Howe, Corvallis 1979 (module docstring of Lib/General/LinearAlgebra/ColumnLattices.lean; Lean statement at Lib/Weil/Unramified/HeckeTransfer.lean:86).
- Note: Non-classical form: split places only, and the relation is an identity of Hecke polynomials obtained by summing over subspaces of the residue space, without the Satake transform.

## 42. `measurePreserving_freeEntries_besselHaar`

- Lib name: `measurePreserving_freeEntries_besselHaar`
- Module: Lib.DiscreteSeries.Bessel.RealMeasures
- Result: Haar measure on the real Bessel unipotent group is Lebesgue in free entries
- Statement: Premises: a shape for the real unitary group. => Conclusion: the map sending u in U to its free entries (`freeEntries` at `IsFreeEntry`) carries the measure `besselHaar` on U to Lebesgue measure.
- Reference: H. Xue, Duke Math. J. 172 (2023) 995-1031; R. Beuzart-Plessis, Asterisque 418 (2020), for the setting (module docstring of Lib/DiscreteSeries/Bessel/RealMeasures.lean; Lean statement at Lib/DiscreteSeries/Bessel/RealMeasures.lean:197).
- Note: Non-classical form: no Bessel model is constructed; only coordinates and a normalisation of Haar measure on the unipotent radical.

## 43. `matrix_gauss_sum`

- Lib name: `matrix_gauss_sum`
- Module: Lib.Weil.GaussSum.LocalHomUnit
- Result: Gauss sums of a character of the determinant over a finite matrix ring
- Statement: Premises: R a finite commutative ring; psi a primitive additive character and chi a primitive multiplicative character of R; S : M_a(R) -> C with S(g d) = chi(det g) S(d) for g in GL_a(R) and all d; S-hat(y) = sum_d S(d) psi(tr(y d)) (`matrixFourier`). => Conclusion: S-hat(y) = chi^{-1}(det y) S-hat(1) for every y, and conj(G-hat(1)) * S-hat(1) = S(1) * #M_a(R), where G-hat is the Fourier transform of d -> chi(det d).
- Reference: T. Kondo, J. Math. Soc. Japan 15 (1963) 244-255; E. Lamprecht, Math. Nachr. 9 (1953); Tate's thesis, section 2.5 (module docstring of Lib/Weil/GaussSum/ShearInvariance.lean; Lean statement at Lib/Weil/GaussSum/LocalHomUnit.lean:73).
- Note: Non-classical form: the exact value is not computed; only the eigen-relation and the modulus are obtained.

## 44. `exists_avatar`

- Lib name: `exists_avatar`
- Module: Lib.ClassField.Global.Avatars
- Result: existence of l-adic avatars of algebraic Hecke characters (totally complex fields)
- Statement: Premises: K' a totally complex embedded number field; p a prime with iota : C = Qbar_p (`PadicIso p`). => Conclusion: there is a homomorphism av from algebraic Hecke characters of K' to continuous characters Gal(Omega/K') -> Qbar_p^x such that av(theta)(g) = iota(theta(x)) * prod_sigma (iota sigma)(x_p)^{n_sigma} whenever g maps to Art(x) in the abelianisation.
- Reference: J.-P. Serre, Abelian l-adic representations and elliptic curves (1968), II-III; J. S. Milne, Class Field Theory (2020), VII 4-9 (module docstrings of Lib/GaloisRep/Main/AvatarCompatibility.lean and Lib/ClassField/Global/AlbertBrauerHasseNoether.lean; Lean statement at Lib/ClassField/Global/Avatars.lean:242).
- Note: Non-classical form: existence only over totally complex fields, with the Lib's own class field theory.

## 45. `IsTraceNondeg.exists_conj_of_trace_eq`

- Lib name: `IsTraceNondeg.exists_conj_of_trace_eq`
- Module: Lib.GaloisRep.Pseudocharacter.SemisimpleReps
- Result: Brauer-Nesbitt theorem in characteristic 0
- Statement: Premises: k algebraically closed of characteristic 0; r : G -> GL_n(k) with non-degenerate trace form on the span of r(G) (`IsTraceNondeg`); B a finite-dimensional k-algebra and rho : G -> B with semiprime span (`HasSemiprimeSpan`); phi : B -> M_n(k) a k-algebra map; tr r(g) = tr phi(rho(g)) for all g. => Conclusion: there is P in GL_n(k) with r(g) P = P phi(rho(g)) for all g.
- Reference: R. Taylor, Duke Math. J. 63 (1991), Theorem 1; R. Rouquier, J. Algebra 180 (1996) (module docstring of Lib/GaloisRep/Pseudocharacter/FibreSum.lean; Lean statement at Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean:144).
- Note: Non-classical form: semisimplicity is encoded as a non-degenerate trace form and a semiprime span, in characteristic 0.

## 46. `Orbital.harish_chandra_degree_and_orbital`

- Lib name: `Orbital.harish_chandra_degree_and_orbital`
- Module: Lib.DiscreteSeries.Character.FormalDegree
- Result: Harish-Chandra's formal degree and elliptic orbital integrals for U(p,q)
- Statement: Premises: n >= 1, a signature epsilon of type (p, q), a Harish-Chandra parameter l with large gap (10 n^5). => Conclusion: the formal degree of l equals Weyl's dimension polynomial; and for every x in the compact torus with distinct entries, (-1)^{pq} sum over sigma in S_n of the integral over G of e_l(g^{-1} diag(x o sigma) g) dg equals #{sigma : epsilon o sigma = epsilon} (= p! q!) times the conjugate of the character of the lowest K-type of the compact form at x.
- Reference: Harish-Chandra, Acta Math. 116 (1966), Thm 16, with Acta Math. 113 (1965), Thm 3; Knapp, Representation Theory of Semisimple Groups (1986), Thm 12.7 (module docstring of Lib/DiscreteSeries/Character/FormalDegree.lean; Lean statement at Lib/DiscreteSeries/Character/FormalDegree.lean:265).
- Note: Non-classical form: only U(p,q), only parameters with large gaps, and only for the explicit coefficient e_l of the lowest K-type.

## 47. `IsAdmissible.of_pairing`

- Lib name: `IsAdmissible.of_pairing`
- Module: Lib.PadicHodge.Crystalline.RegularityFrobenius
- Result: admissibility passes to the twisted dual
- Statement: Premises: p a prime; a filter F on Gamma coarser than 'near 1'; T finite free over R with rho admissible for F (the F-almost invariant periods span B (x) T over B); T'' with sigma and an R-isomorphism b : T'' -> Hom_R(T, R) with b(sigma(g) x)(rho(g) y) = chi(g)^c b(x)(y). => Conclusion: sigma is admissible for F, and for each Weil pair (s, 0), every polynomial killing rho at (s, 0) kills sigma at (s^{-1}, 0).
- Reference: J.-M. Fontaine, Asterisque 223 (1994), Exp. III sections 1, 5 and Exp. VIII 2.3; O. Brinon, B. Conrad, CMI notes (2009), 2.3.1, 5.2.1, 6.3, 9.1-9.3 (module docstring of Lib/PadicHodge/Crystalline/RegularityFrobenius.lean; Lean statement at Lib/PadicHodge/Crystalline/RegularityFrobenius.lean:234).
- Note: Non-classical form: abstract modules over a p-adic coefficient ring, Colmez's B_max as period ring, and polynomials killing a linear Frobenius in place of the Weil-Deligne representation.

## 48. `sphericalCompat_std`

- Lib name: `sphericalCompat_std`
- Module: Lib.GaloisRep.Main.SphericalAllRanks
- Result: Galois representations attached to eigenforms on definite U(n), spherical compatibility
- Statement: Premises: l a prime with iota_l : C = Qbar_l; E an embedded CM field with a CM type and Weil data; n a nonempty finite index set; w a finite place. => Conclusion: `SphericalCompat E n (#n) w`: every eigenform f on the standard definite space has an attached l-adic representation r; if f is fixed by K_w, every attached r is unramified or crystalline at each place A above w, has the jumps of the weight of f, and iota(Q) kills geometric Frobenius when Q is the Hecke polynomial of f at w.
- Reference: Chenevier, Harris, Camb. J. Math. 1 (2013), Thm 3.2.3; Labesse (2011), Cor. 5.3; Barnet-Lamb, Gee, Geraghty, Taylor (2014), Thm 2.1.1 (module docstring of Lib/GaloisRep/Main/AvatarCompatibility.lean; Lean statement at Lib/GaloisRep/Main/SphericalAllRanks.lean:16).
- Note: Non-classical form: standard definite form over a CM field with enough roots of unity, proved by l-adic limits, one quadratic descent and theta lifts, with no eigenvariety or patching.

## 49. `Attached.isLabelledAt`

- Lib name: `Attached.isLabelledAt`
- Module: Lib.GaloisRep.LocalGlobal.LabelCompatibility
- Result: local-global compatibility at tame level at split places
- Statement: Premises: l, iota_l; E an embedded CM field with CM type and Weil data; f a form of weight kappa on the standard space, an eigenform with Hecke data P; r attached to P; f has a product label (d, c, chi, t) at a split place w for an injective character T of a field K; A a place above w. => Conclusion: r has finite type at A, has the jumps of kappa, and `IsLabelledAt` holds at A for T, d! and the polynomial c prod_l (X - x_{chi_l})^{t_l}, where the killing condition also asks det r(s) = product of the roots of Q when the residue characteristic of A is not l.
- Reference: Harris, Taylor (2001); Taylor, Yoshida, J. Amer. Math. Soc. 20 (2007); Barnet-Lamb, Gee, Geraghty, Taylor (2014), Thm 1.1 (module docstring of Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean; Lean statement at Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean:24).
- Note: Non-classical form: split places only, depth-zero types, stated as polynomials killing Weil or inertia elements without local Langlands.

## 50. `Space.exists_trace_eq`

- Lib name: `Space.exists_trace_eq`
- Module: Lib.LocalGL.TraceFormula.TraceComparison
- Result: comparison of simple trace formulas for unitary groups differing at real places
- Statement: Premises: E a CM field containing the 5040-th roots of unity (`StablyUnram E`) with an even number of infinite places; K a level; h in G_f such that every g in hK has irreducible characteristic polynomial at some finite place; B >= 16[E:Q](n+1)^3; H >= gapThreshold(n, 10 n^5); l a family of parameters. => Conclusion: there is t such that for every signature s, every space V of signature s and every orthonormal basis (b_i) of the K-fixed forms of type e_l = typeKernel(l, s): if e_l is a cusp kernel of order B and every l_w has gap H, then sum_i <b_i, R(h) b_i> = t.
- Reference: Labesse, Changement de base CM et series discretes (2011), Thm 5.4; Arthur, Clozel (1989), ch. 1, Lemmas 2.4-2.6 (module docstring of Lib/LocalGL/TraceFormula/TraceComparison.lean; Lean statement at Lib/LocalGL/TraceFormula/TraceComparison.lean:195).
- Note: Non-classical form: integrable idempotent kernels of very regular discrete series instead of pseudo-coefficients, convergence by packing, no truncation and no endoscopy. The bound on B and the hypothesis on hK are section variables of the file, in force for this theorem; the compact set of the file's unfolding lemma is omitted before it.

## 51. `exists_lift_ofAlgForm_eq_smul`

- Lib name: `exists_lift_ofAlgForm_eq_smul`
- Module: Lib.Weil.CompactLift.RallisFormula
- Result: definite theta lift as a class sum on algebraic modular forms
- Statement: Premises: E a CM field with CM type and Weil data; standard definite spaces of ranks n < n'; weights and parameters with IsHCParam(kappa, e_c, l), IsHCParam(kappa, e_a, l'), IsLiftWeight(n, n', kappa, e_b, e_c); c != 0. => Conclusion: there is beta in C such that for all a, b in AutChar E of weights e_a, e_b, every level K and theta kernel k = thetaKernel(c, K), every f and phi: the lift of the algebraic form F_phi by (joint harmonic) (x) f equals (beta / [K_0 : K]) F_{phi'}, where phi' = k.lift(f, phi) is the class-sum lift.
- Reference: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara-Vergne 1978; R. Howe, J. Amer. Math. Soc. 2 (1989) (module docstring of Lib/Weil/CompactLift/RallisFormula.lean; Lean statement at Lib/Weil/CompactLift/RallisFormula.lean:58).
- Note: Non-classical form: U(n) x U(n') over a CM field with n < n', kernel given by Taylor coefficients against Schur polynomials, constant beta left unspecified.

## 52. `Filling.exists_big_cell_decomp`

- Lib name: `Filling.exists_big_cell_decomp`
- Module: Lib.DiscreteSeries.Bruhat.BigCell
- Result: Bruhat's big cell decomposition in U(T)
- Statement: Setting for the flag groups: A is a commutative ring with involution, the shape fixes the basis e_1, ..., e_rho, z, (a basis of X_0), e*_1, ..., e*_rho of the whole space, T is a form and U(T) the unitary group of the split Gram matrix. Each basis index j has a floor (a for e_{a+1} and e*_{a+1}, rho for z, n = rho+1 for the vectors of X_0) and a level (a for the a-th index of the first block, rho on the middle block, 2rho - a for the a-th index of the last block, indices from 0). H_l (`GT l`) is the subgroup of g in U(T) whose columns of floor < l are the identity columns; Q_l (`unitriGroup l`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i) and (max(floor(j), level(j)) < l or n < l); the Bessel unipotent group U (`besselU`) is the subgroup of g with g_ij = delta_ij whenever level(j) <= level(i). Premises: A has an element of trace 1 (`TraceOne`) and the split Gram matrix is a hermitian unit; gamma in U(T) with every leading minor of its frame Gram matrix Z(gamma) nonzero; j < n (default j = rho). => Conclusion: there are u, u' in U, units p and sigma in H_j with gamma = u^{-1} w_p sigma u', w_p the Weyl element of length j.
- Reference: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric Analysis, Ch. I section 5 (module docstring of Lib/DiscreteSeries/Bruhat/ComplexPlace.lean; Lean statement at Lib/DiscreteSeries/Bruhat/BigCell.lean:517).
- Note: Non-classical form: for the unitary group of a frame over a ring with involution, the open cell given by nonzero leading minors.

## 53. `Grading.isGeneric_unfoldStep`

- Lib name: `Grading.isGeneric_unfoldStep`
- Module: Lib.Weil.Periods.UnfoldingStep
- Result: one unfolding step transferring Bessel and Fourier-Jacobi periods
- Statement: Premises: E a CM field with Weil data; gradings Y (of V, size s) and Y' (of V', size s - 1) with the same constant c; P : G -> C continuous, left invariant under the rational points of the Bessel group of Y, and transforming by the character on unipotents n with n - 1 raising grades by at least 2 (`Grading.IsGeneric Y P`). => Conclusion: the unfolded function `Y.unfoldStep Y' alpha f P x` satisfies `Grading.IsGeneric` for Y'.
- Reference: B. Wang Peng Jun, J. Number Theory 271 (2025) 122-149, Prop. 3.2 and Thm. 4.5; R. Gomez, C.-B. Zhu, GAFA 24 (2014) (module docstring of Lib/Weil/Periods/UnfoldingStep.lean; Lean statement at Lib/Weil/Periods/UnfoldingStep.lean:277).
- Note: Non-classical form: unitary pairs and hook orbits with a definite complement, Bessel and Fourier-Jacobi cases together.
