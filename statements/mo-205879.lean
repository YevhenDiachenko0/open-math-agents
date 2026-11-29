import Mathlib

/-!
# MathOverflow 205879: formally etale deformations of algebras

Source: https://mathoverflow.net/questions/205879
Credit: @YevhenDiachenko0

The visible text of the post ends ("So …") right after Question 1 and the lemma of Kato that
motivates it, so `main` is the conjunction of the two claims the post is about.

(a) Question 1: let `A` be a local artinian ring with residue field `k` and `S` a `k`-algebra.
Suppose there is a formally etale deformation `B` of `S` over `A`, i.e. a flat `A`-algebra `B`
with `S ≅ B ⊗_A k` such that `A → B` is formally etale. Does it follow that every flat
deformation `B'/A` of `S/k` is isomorphic to `B/A`?

(b) The uniqueness part of Kato's lemma quoted in the post, which the post says is not proven in
the paper: for `R = A / I` with `I` a nilpotent ideal of a commutative ring `A`, a flat formally
etale `A`-algebra `B` is characterized among flat `A`-algebras by its reduction `B ⊗_A R`, i.e.
every flat `A`-algebra `B'` with `B' ⊗_A R ≅ B ⊗_A R` is isomorphic to `B`. (Kato's lemma has
further hypotheses, characteristic `p` and a Frobenius condition on the reduction, which serve
the existence of `B`; they are not needed for uniqueness and are not assumed.)

Conventions: the reduction `B ⊗_A (A / I)` is written as the quotient `B / IB` (in (a), `I` is
the maximal ideal `𝔪` and `k = A / 𝔪`); the algebra `S` is not named, and the fact that `B` and
`B'` have the same reduction is the given `A`-algebra isomorphism `e : B / IB ≃ B' / IB'` (an
`A`-algebra isomorphism of these quotients is the same as an `A / I`-algebra isomorphism). The
conclusion is an isomorphism of `A`-algebras `B ≃ B'` that reduces to `e`.
-/

namespace OMA.S_mo_205879

theorem main :
    (∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
      (B B' : Type) [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'],
      Algebra.FormallyEtale A B → Module.Flat A B → Module.Flat A B' →
      ∀ e : (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) ≃ₐ[A]
          (B' ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B')),
        ∃ φ : B ≃ₐ[A] B', ∀ b : B,
          Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A B')) (φ b) =
            e (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A B)) b)) ∧
    (∀ (A : Type) [CommRing A] (I : Ideal A), IsNilpotent I →
      ∀ (B B' : Type) [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'],
      Algebra.FormallyEtale A B → Module.Flat A B → Module.Flat A B' →
      ∀ e : (B ⧸ I.map (algebraMap A B)) ≃ₐ[A] (B' ⧸ I.map (algebraMap A B')),
        ∃ φ : B ≃ₐ[A] B', ∀ b : B,
          Ideal.Quotient.mk (I.map (algebraMap A B')) (φ b) =
            e (Ideal.Quotient.mk (I.map (algebraMap A B)) b)) := by
  sorry

end OMA.S_mo_205879
