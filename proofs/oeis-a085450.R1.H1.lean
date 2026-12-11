import OMAReductions.R_oeis_a085450_R1

namespace OMA.F1A085450
open OMA.S_oeis_a085450

/-- The first 25 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem L_spec : ∀ i < 25, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 25) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨hp, hc⟩ := L_spec i hi
  have := Nat.nth_count hp
  rwa [hc] at this

/-- Witnesses `m = 23, 19, 25` for `n = 1, 2, 3`. -/
def Mt : List ℕ := [23, 19, 25]

theorem check : ∀ n < 4, 1 ≤ n → 1 < Mt.getD (n - 1) 0 ∧ Mt.getD (n - 1) 0 ≤ 25 ∧
    Mt.getD (n - 1) 0 ∣ ∑ k ∈ Finset.Icc 1 (Mt.getD (n - 1) 0), L.getD (k - 1) 0 ^ n := by
  decide +kernel

theorem H1_holds : OMA.R_oeis_a085450_R1.H1 := by
  intro n hn1 hn3
  obtain ⟨hm, hb, hdvd⟩ := check n (by omega) hn1
  refine ⟨Mt.getD (n - 1) 0, hm, ?_⟩
  have e : ∑ k ∈ Finset.Icc 1 (Mt.getD (n - 1) 0), pr k ^ n =
      ∑ k ∈ Finset.Icc 1 (Mt.getD (n - 1) 0), L.getD (k - 1) 0 ^ n := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_Icc.1 hk
    show Nat.nth Nat.Prime (k - 1) ^ n = _
    rw [nth_eq (k - 1) (by omega)]
  rw [e]
  exact hdvd

end OMA.F1A085450

theorem OMA.solution : OMA.R_oeis_a085450_R1.H1 := OMA.F1A085450.H1_holds
