import OMAReductions.R_oeis_a227036_R2

/-! The arithmetic half of the A227036 reduction (Verrill's Theorem 1): the weighted entries of
`M ^ (n + 1)` satisfy the order-four recurrence of A227036, because `M` is annihilated by
`x (x^4 - 2x^3 + x^2 - 2x + 2)` (checked by evaluation); the four initial values agree. -/

namespace OMA.P_oeis_a227036_R2_H1

open scoped Matrix BigOperators

/-- Verrill's boundary-counting matrix. -/
abbrev M : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 1, 1; 0, 1, 1, 0, 0]

/-- `M` satisfies `x (x^4 - 2x^3 + x^2 - 2x + 2)`. -/
theorem hM : M ^ 5 = 2 • M ^ 4 - M ^ 3 + 2 • M ^ 2 - 2 • M := by decide

theorem hMn (n : ℕ) :
    M ^ (n + 5) = 2 • M ^ (n + 4) - M ^ (n + 3) + 2 • M ^ (n + 2) - 2 • M ^ (n + 1) := by
  rw [pow_add, hM, mul_sub, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    ← pow_add, ← pow_add, ← pow_add, ← pow_succ]

/-- The weighted boundary count. -/
def f (n : ℕ) : ℤ := ∑ i : Fin 5, (![1, 1, 3, 3, 2] : Fin 5 → ℤ) i * (M ^ (n + 1)) i 0

theorem f_rec (n : ℕ) :
    f (n + 4) = 2 * f (n + 3) - f (n + 2) + 2 * f (n + 1) - 2 * f n := by
  simp only [f, show n + 4 + 1 = n + 5 by omega, hMn n, Fin.sum_univ_five, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply]
  ring

theorem f_base : f 0 = 2 ∧ f 1 = 4 ∧ f 2 = 8 ∧ f 3 = 16 := by decide

theorem key (n : ℕ) : f n = OMA.S_oeis_a227036.a227036 n ∧ f (n + 1) = OMA.S_oeis_a227036.a227036 (n + 1) ∧
    f (n + 2) = OMA.S_oeis_a227036.a227036 (n + 2) ∧ f (n + 3) = OMA.S_oeis_a227036.a227036 (n + 3) := by
  induction n with
  | zero => obtain ⟨h0, h1, h2, h3⟩ := f_base; exact ⟨h0, h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    rw [show k + 1 + 3 = k + 4 by omega, f_rec, OMA.S_oeis_a227036.a227036, h0, h1, h2, h3]

end OMA.P_oeis_a227036_R2_H1

theorem OMA.solution : OMA.R_oeis_a227036_R2.H1 := fun n => (OMA.P_oeis_a227036_R2_H1.key n).1
