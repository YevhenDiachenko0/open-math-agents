import OMAReductions.R_oeis_a006512_R3_H1_R1

/-! oeis-a006512.R3.H1.R1.H1: a Chebyshev lower bound for the primes in (n, 2n], n = (z^5 - 2)/2.
The central binomial factorization bound of Mathlib's Bertrand proof (copied in `small_part`) is
kept with the (n, 2n] primes, giving 4^n < n (2n)^(sqrt 2n) 4^(2n/3) (2n)^K, hence
z^5 ≤ 30 (log₂(z+1) + 1) K for z ≥ 64. -/

namespace OMA.P_oeis_a006512_R3_H1_R1_H1

open Nat Finset

/-- The primes up to `2n/3` in `centralBinom n`; this is the argument of Mathlib's
`centralBinom_le_of_no_bertrand_prime` (NumberTheory/Bertrand.lean). -/
theorem small_part (n : ℕ) (n_large : 2 < n) :
    ∏ x ∈ Finset.range (2 * n / 3 + 1), x ^ (centralBinom n).factorization x ≤
      (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le

/-- The primes above `2n/3` in `centralBinom n` lie in `(n, 2n]` and each contributes at most
`2n`. -/
theorem big_part (n : ℕ) (n_large : 2 < n) :
    ∏ x ∈ (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ 2 * n / 3),
        x ^ (centralBinom n).factorization x ≤
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  set T := (Finset.range (2 * n + 1)).filter (fun x => ¬ x ≤ 2 * n / 3) with hT
  have h1 : ∏ x ∈ T.filter (fun x => Nat.Prime x ∧ n < x), x ^ (centralBinom n).factorization x =
      ∏ x ∈ T, x ^ (centralBinom n).factorization x := by
    refine Finset.prod_filter_of_ne fun x hx h => ?_
    by_contra hc
    apply h
    rcases not_and_or.mp hc with hp | hn
    · rw [factorization_eq_zero_of_not_prime _ hp, pow_zero]
    · have hxT := (Finset.mem_filter.mp hx).2
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large (by omega) (by omega),
        pow_zero]
  rw [← h1]
  calc ∏ x ∈ T.filter (fun x => Nat.Prime x ∧ n < x), x ^ (centralBinom n).factorization x
      ≤ ∏ x ∈ T.filter (fun x => Nat.Prime x ∧ n < x), (2 * n) :=
        Finset.prod_le_prod' fun x _ => pow_factorization_choose_le (by omega)
    _ = (2 * n) ^ (T.filter (fun x => Nat.Prime x ∧ n < x)).card := Finset.prod_const _
    _ ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
        apply Nat.pow_le_pow_right (by omega)
        apply Finset.card_le_card
        intro x hx
        simp only [hT, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hx ⊢
        exact ⟨⟨hx.2.2, by omega⟩, hx.2.1⟩

theorem count_bound (n : ℕ) (hn : 4 ≤ n) :
    4 ^ n < n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) := by
  have h4 := Nat.four_pow_lt_mul_centralBinom n hn
  have hcb : centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [← Nat.prod_pow_factorization_centralBinom n,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * n + 1)) (· ≤ 2 * n / 3)]
    have hA : (Finset.range (2 * n + 1)).filter (· ≤ 2 * n / 3) = Finset.range (2 * n / 3 + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hA]
    exact Nat.mul_le_mul (small_part n (by omega)) (big_part n (by omega))
  exact lt_of_lt_of_le h4 (Nat.mul_le_mul_left n hcb)

theorem poly_bound (z : ℕ) (hz : 64 ≤ z) : 2 * (15 * ((z + 2) * (1 + z ^ 3)) + 3) ≤ z ^ 5 := by
  have h1 : 64 * z ^ 4 ≤ z ^ 5 := by
    rw [pow_succ z 4, mul_comm (z ^ 4) z]; exact Nat.mul_le_mul_right _ hz
  have h2 : 64 * z ^ 3 ≤ z ^ 4 := by
    rw [pow_succ z 3, mul_comm (z ^ 3) z]; exact Nat.mul_le_mul_right _ hz
  have h3 : 64 * z ≤ z ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ hz
  have h4 : z ^ 2 ≤ z ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : 2 * (15 * ((z + 2) * (1 + z ^ 3)) + 3) = 30 * (z * z ^ 3) + 60 * z ^ 3 + 30 * z + 66 := by
    ring
  have e2 : z * z ^ 3 = z ^ 4 := by ring
  rw [e, e2]
  omega

end OMA.P_oeis_a006512_R3_H1_R1_H1

open OMA.P_oeis_a006512_R3_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a006512_R3_H1_R1.H1 := by
  refine ⟨30, 64, by norm_num, fun z hz => ?_⟩
  set Z := z ^ 5 with hZ
  have hZbig : 64 ^ 5 ≤ Z := Nat.pow_le_pow_left hz 5
  set n := (Z - 2) / 2 with hn
  have hn4 : 4 ≤ n := by omega
  set K := ((Finset.Ioc n (2 * n)).filter Nat.Prime).card with hK
  set K' := ((Finset.Ioc (Z / 2 - 2) (Z - 2)).filter Nat.Prime).card with hK'
  have hKK : K ≤ K' := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, hx.2⟩
  set l := Nat.log 2 (z + 1) with hl
  set s := Nat.sqrt (2 * n) with hs
  -- z^5 < 2^(5(l+1))
  have hzl : z + 1 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hZl : Z < 2 ^ (5 * (l + 1)) := by
    rw [hZ, pow_mul']
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h2n : 2 * n < 2 ^ (5 * (l + 1)) := by omega
  have hnl : n < 2 ^ (5 * (l + 1)) := by omega
  have hcb := count_bound n hn4
  have hup : n * ((2 * n) ^ s * 4 ^ (2 * n / 3) * (2 * n) ^ K) ≤
      2 ^ (5 * (l + 1)) * ((2 ^ (5 * (l + 1))) ^ s * 4 ^ (2 * n / 3) * (2 ^ (5 * (l + 1))) ^ K) := by
    apply Nat.mul_le_mul hnl.le
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2n.le _))
      (Nat.pow_le_pow_left h2n.le _)
  have hexp : 2 ^ (2 * n) < 2 ^ (5 * (l + 1) * (1 + s + K) + 2 * (2 * n / 3)) := by
    have e1 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    have e2 : 2 ^ (5 * (l + 1)) * ((2 ^ (5 * (l + 1))) ^ s * 4 ^ (2 * n / 3) *
        (2 ^ (5 * (l + 1))) ^ K) = 2 ^ (5 * (l + 1) * (1 + s + K) + 2 * (2 * n / 3)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        ← pow_add]
      congr 1
      ring
    rw [← e1, ← e2]
    exact lt_of_lt_of_le hcb hup
  have hexp' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hexp
  -- s ≤ z^3 and l ≤ z + 1
  have hs3 : s ≤ z ^ 3 := by
    have : 2 * n ≤ (z ^ 3) ^ 2 := by
      have h56 : z ^ 5 ≤ z ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have e : (z ^ 3) ^ 2 = z ^ 6 := by ring
      rw [e]; omega
    calc s ≤ Nat.sqrt ((z ^ 3) ^ 2) := Nat.sqrt_le_sqrt this
      _ = z ^ 3 := Nat.sqrt_eq' _
  have hl1 : l ≤ z + 1 := (Nat.log_lt_self 2 (by omega)).le
  have hP1 : (l + 1) * (1 + s) ≤ (z + 2) * (1 + z ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  have hpoly := poly_bound z hz
  -- combine
  set X := 5 * (l + 1) * (1 + s + K) with hX
  have hXe : X = 5 * ((l + 1) * (1 + s)) + 5 * ((l + 1) * K) := by rw [hX]; ring
  have hfin : Z ≤ 30 * ((l + 1) * K) := by
    rw [← hZ] at hpoly
    omega
  calc z ^ 5 = Z := rfl
    _ ≤ 30 * ((l + 1) * K) := hfin
    _ ≤ 30 * (l + 1) * K' := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKK)
