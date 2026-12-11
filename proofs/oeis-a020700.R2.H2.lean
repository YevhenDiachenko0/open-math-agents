import OMAReductions.R_oeis_a020700_R2

/-! oeis-a020700.R2.H2: `[3, a] ++ primeFactorsList r` is a list of primes with product `3 a r`,
so it is a permutation of `primeFactorsList (3 a r)` and has the same sum. This is the argument
of the reduction's own `sopfr_two_mul` (by @Andolini001, reductions/oeis-a020700.R2.lean) with
`3` in place of `2`. -/

theorem OMA.solution : OMA.R_oeis_a020700_R2.H2 := by
  intro a r ha hr
  have hprod : ([3, a] ++ r.primeFactorsList).prod = 3 * a * r := by
    rw [List.prod_append]
    simp [Nat.prod_primeFactorsList (by omega : r ≠ 0), mul_assoc]
  have hmem : ∀ p ∈ ([3, a] ++ r.primeFactorsList), p.Prime := by
    intro p hp
    simp at hp
    rcases hp with hp | hp | hp
    · subst p
      norm_num
    · subst p
      exact ha
    · exact hp.1
  have hperm := Nat.primeFactorsList_unique hprod hmem
  have hsum := hperm.sum_eq.symm
  simpa [add_assoc] using hsum
