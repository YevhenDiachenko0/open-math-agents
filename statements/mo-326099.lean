import Mathlib

/-!
# MathOverflow 326099: Linear exponential sum with gcd

Source: https://mathoverflow.net/questions/326099
Credit: @YevhenDiachenko0

The question considers the sum
`S(q, D) = ∑_{d, d' ≤ D} ∑_{h, h' = 1}^{q} (h + h', q) e((d h + d' h') / q)`,
where `(a, b)` is the greatest common divisor and `e(x) = exp(2 π i x)`, and asks whether the bound
`S(q, D) ≪ q^{2 + ε} + D^2` (stated there for the analogous sum with `(h, q)`) holds for it.
Conventions: `d, d'` run over the positive integers up to `D`, `h, h'` over `1, ..., q`; `D` is a positive
integer (for real `D` only its integer part matters in the sum); the bound `≪` is read in the usual way:
for every `ε > 0` there is a constant `C` (depending on `ε` only) such that
`|S(q, D)| ≤ C (q^{2 + ε} + D^2)` for all integers `q, D ≥ 1`.
-/

namespace OMA.S_mo_326099

/-- The sum `∑_{d,d' ≤ D} ∑_{h,h'=1}^q (h+h', q) e((d h + d' h')/q)`, with `e(x) = exp(2πix)`. -/
noncomputable def S (q D : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, ∑ d' ∈ Finset.Icc 1 D, ∑ h ∈ Finset.Icc 1 q, ∑ h' ∈ Finset.Icc 1 q,
    (Nat.gcd (h + h') q : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((d * h + d' * h' : ℕ) : ℂ) / q)

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q D : ℕ, 1 ≤ q → 1 ≤ D →
    ‖S q D‖ ≤ C * ((q : ℝ) ^ (2 + ε) + (D : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_326099
