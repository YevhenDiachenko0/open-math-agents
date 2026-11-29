import Mathlib

/-!
# MathOverflow 254834: Is this simple oscillatory integral operator uniformly bounded on L^2?

Source: https://mathoverflow.net/questions/254834
Credit: @YevhenDiachenko0

The question: let `φ(t,s)` be real valued, smooth away from the diagonal, zero on the diagonal, with
`0 ≤ φ(t,s) ≤ |t-s|` for all real `t, s`, and let
`T_λ f(t) = ∫ sin(λ φ(t,s)) / |t-s| f(s) ds`. Is `‖T_λ‖_{L²[0,1] → L²[0,1]} ≤ C` with `C`
independent of `λ ≫ 1`?

Conventions: `smooth` is `C^∞` on the open set `{(t,s) | t ≠ s}`; `λ ≫ 1` is `λ ≥ λ₀` for some
`λ₀`; `L²[0,1]` consists of complex valued functions, `T_λ f(t)` is the integral over `s ∈ [0,1]`
(the kernel is bounded by `λ`, so it converges for every `f ∈ L²[0,1]`), and the norm bound
`‖T_λ f‖₂ ≤ C ‖f‖₂` is written with squared norms as lower Lebesgue integrals:
`∫ |T_λ f|² ≤ C² ∫ |f|²` over `[0,1]`.
-/

namespace OMA.S_mo_254834

open MeasureTheory Set

theorem main : ∀ φ : ℝ → ℝ → ℝ,
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => φ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ p.2} →
    (∀ t, φ t t = 0) →
    (∀ t s, 0 ≤ φ t s ∧ φ t s ≤ |t - s|) →
    ∃ C lam0 : ℝ, ∀ lam : ℝ, lam0 ≤ lam → ∀ f : ℝ → ℂ,
      MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) →
      ∫⁻ t in Icc (0 : ℝ) 1,
          ‖∫ s in Icc (0 : ℝ) 1, ((Real.sin (lam * φ t s) / |t - s| : ℝ) : ℂ) * f s‖ₑ ^ 2
        ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ s in Icc (0 : ℝ) 1, ‖f s‖ₑ ^ 2 := by
  sorry

end OMA.S_mo_254834
