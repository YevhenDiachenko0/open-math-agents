import Mathlib

/-!
# MathOverflow 338116: Newer versions of Mahler's Lemma

Source: https://mathoverflow.net/questions/338116
Credit: @YevhenDiachenko0

After quoting Mahler's root separation bound (1964) for separable integer polynomials, the asker
remarks that p need not be separable if the discriminant product is taken over different roots
only, and displays the claim: for any polynomial p(x) = ∏_{i=1}^n (x - α_i) in ℚ[x] and any
distinct roots α_k ≠ α_l,
|α_k - α_l| > √3 n^{-(n+2)/2} (∏_{1 ≤ i < j ≤ n, α_i ≠ α_j} |α_i - α_j|) (∏_i max{1,|α_i|})^{-(n-1)}.
We state exactly this displayed claim. Conventions: the roots are listed with multiplicity as
α : Fin n → ℂ, so n = deg p (n ≥ 2, as in Mahler's lemma); p lies in ℚ[x] means p is the image of
a rational polynomial; the pair product runs over index pairs i < j with α_i ≠ α_j, as displayed;
both negative powers are real powers (Real.rpow).
-/

namespace OMA.S_mo_338116

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (α : Fin n → ℂ),
    (∃ q : Polynomial ℚ, q.map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (α i))) →
    ∀ k l : Fin n, α k ≠ α l →
      ‖α k - α l‖ > Real.sqrt 3 * (n : ℝ) ^ (-(((n : ℝ) + 2) / 2)) *
        (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
            (fun p => p.1 < p.2 ∧ α p.1 ≠ α p.2), ‖α p.1 - α p.2‖) *
        (∏ i, max 1 ‖α i‖) ^ (-((n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_338116
