import OMAReductions.R_oeis_a086447_R1

namespace OMA.F1A086447
open OMA.S_oeis_a086447

/-- The first 88 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457]

/-- The least admissible `k` for `n = 1, …, 20`. -/
def Kt : List ℕ := [2, 2, 6, 6, 6, 6, 4, 8, 4, 30, 7, 31, 37, 67, 22, 60, 46, 38, 69, 13]

theorem L_prime : ∀ i < 88, Nat.Prime (L.getD i 0) := by
  decide +kernel

theorem L_gap : ∀ i < 87, L.getD i 0 ≤ L.getD (i + 1) 0 ∧
    Nat.count (fun k => Nat.Prime (L.getD i 0 + k)) (L.getD (i + 1) 0 - L.getD i 0) = 1 := by
  decide +kernel

theorem L_count : ∀ i < 88, Nat.count Nat.Prime (L.getD i 0) = i := by
  intro i hi
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hle, hg⟩ := L_gap i (by omega)
    have e : L.getD (i + 1) 0 = L.getD i 0 + (L.getD (i + 1) 0 - L.getD i 0) := by omega
    rw [e, Nat.count_add, ih (by omega), hg]

theorem nth_eq (i : ℕ) (hi : i < 88) : Nat.nth Nat.Prime i = L.getD i 0 := by
  have := Nat.nth_count (L_prime i hi)
  rwa [L_count i hi] at this

theorem check : ∀ n < 21, 1 ≤ n → 0 < Kt.getD (n - 1) 0 ∧ n + Kt.getD (n - 1) 0 ≤ 88 ∧
    L.getD (n - 1) 0 ∣ ∑ i ∈ Finset.Icc 1 (Kt.getD (n - 1) 0), L.getD (n + i - 1) 0 := by
  decide +kernel

theorem H1_holds : OMA.R_oeis_a086447_R1.H1 := by
  intro n hn1 hn20
  obtain ⟨hk, hb, hdvd⟩ := check n (by omega) hn1
  refine ⟨Kt.getD (n - 1) 0, hk, ?_⟩
  have e1 : prime n = L.getD (n - 1) 0 := nth_eq (n - 1) (by omega)
  have e2 : ∑ i ∈ Finset.Icc 1 (Kt.getD (n - 1) 0), prime (n + i) =
      ∑ i ∈ Finset.Icc 1 (Kt.getD (n - 1) 0), L.getD (n + i - 1) 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_Icc.1 hi
    exact nth_eq (n + i - 1) (by omega)
  rw [e1, e2]
  exact hdvd

end OMA.F1A086447

theorem OMA.solution : OMA.R_oeis_a086447_R1.H1 := OMA.F1A086447.H1_holds
