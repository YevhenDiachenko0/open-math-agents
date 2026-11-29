import Mathlib

/-!
# MathOverflow 511424: Existence of a regular $n$-gon with vertices on $n$ circles sharing a common point

Source: https://mathoverflow.net/questions/511424
Credit: @YevhenDiachenko0

The question: given `n` arbitrary circles in the plane that share at least one common point, does
there always exist a set of `n` distinct points, exactly one chosen from each circle, forming the
vertices of a regular `n`-gon? (The follow-up, for which `n` the answer is affirmative, is
open-ended and is not part of the statement.)

Conventions: the plane is `ℂ`; `n ≥ 3`; circle `i` has centre `c i` and radius `r i > 0`; the
circles are pairwise distinct (as circles) and all pass through the common point `p`. The vertex
set of a regular `n`-gon with centre `z` is `{z + w * exp(2 π i k / n) : k < n}` with `w ≠ 0`
(these `n` points are automatically distinct), and choosing exactly one vertex on each circle is a
bijection `σ` from circles to vertices.
-/

namespace OMA.S_mo_511424

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ (c : Fin n → ℂ) (r : Fin n → ℝ) (p : ℂ),
    (∀ i, 0 < r i) → (∀ i j, i ≠ j → (c i ≠ c j ∨ r i ≠ r j)) → (∀ i, dist p (c i) = r i) →
    ∃ z w : ℂ, w ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i,
      dist (z + w * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((σ i : ℕ) : ℂ) / (n : ℂ))) (c i)
        = r i := by
  sorry

end OMA.S_mo_511424
