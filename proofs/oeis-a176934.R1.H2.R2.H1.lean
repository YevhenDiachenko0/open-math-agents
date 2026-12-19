import OMAReductions.R_oeis_a176934_R1_H2_R2

/-!
# Proof of `oeis-a176934.R1.H2.R2.H1`

`7 ^ (2 ^ a) + 10 ^ (2 ^ a)` is composite for `23 ≤ a ≤ 27`.

Credit: the prime divisors are the ones listed in reduction R1.H2.R2 by @MBimrose, taken there
from W. Keller's generalized Fermat factor tables (prothsearch.com). The check by repeated
squaring modulo the divisor follows the merged proof proofs/oeis-a176934.R1.H1.lean (a ≤ 22).
Each divisor `p` satisfies `1 < p < 10 ^ 24 ≤ 10 ^ (2 ^ a)`, so it is a proper divisor.
-/

namespace OMA.P_oeis_a176934_R1_H2_R2_H1

/-- `x ^ (2 ^ k) % p` by `k` squarings modulo `p`. -/
def sqMod (x p : ℕ) : ℕ → ℕ
  | 0 => x % p
  | k + 1 => sqMod x p k ^ 2 % p

theorem sqMod_eq (x p : ℕ) : ∀ k, sqMod x p k = x ^ (2 ^ k) % p
  | 0 => by simp [sqMod]
  | k + 1 => by
    rw [sqMod, sqMod_eq x p k, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

theorem not_prime_of (a p : ℕ) (h1 : 1 < p) (hp : p < 10 ^ 24) (ha : 5 ≤ a)
    (h : (sqMod 7 p a + sqMod 10 p a) % p = 0) : ¬ (7 ^ (2 ^ a) + 10 ^ (2 ^ a)).Prime := by
  intro hprime
  rw [sqMod_eq, sqMod_eq, ← Nat.add_mod] at h
  have hd : p ∣ 7 ^ (2 ^ a) + 10 ^ (2 ^ a) := Nat.dvd_of_mod_eq_zero h
  have h24 : 24 ≤ 2 ^ a := by
    have : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have hbig : 10 ^ 24 ≤ 10 ^ (2 ^ a) := Nat.pow_le_pow_right (by norm_num) h24
  have hlt : p < 7 ^ (2 ^ a) + 10 ^ (2 ^ a) :=
    lt_of_lt_of_le hp (le_trans hbig (Nat.le_add_left _ _))
  rcases hprime.eq_one_or_self_of_dvd p hd with h' | h'
  · omega
  · rw [h'] at hlt; exact lt_irrefl _ hlt

theorem main : OMA.R_oeis_a176934_R1_H2_R2.H1 := by
  intro a h1 h2
  obtain rfl | rfl | rfl | rfl | rfl : a = 23 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by omega
  · exact not_prime_of 23 21466407184093308518401 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact not_prime_of 24 42025057938835203162113 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact not_prime_of 25 207567716353 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact not_prime_of 26 2491872201028927489 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
  · exact not_prime_of 27 624688009950804597276673 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)

end OMA.P_oeis_a176934_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a176934_R1_H2_R2.H1 := OMA.P_oeis_a176934_R1_H2_R2_H1.main
