import OMAReductions.R_oeis_a006512_R2

namespace OMA.F1A006512

open Finset

/-- A residue `3` or `5` modulo `17864` is excluded for `p^e` when some divisor `m ≥ 6` of
`17864` has no `e`-th power residue equal to `3` or `5`. -/
theorem excl (m e : ℕ) (hm : m ∣ 17864) (hm6 : 6 ≤ m)
    (hdec : ∀ r < m, r ^ e % m ≠ 3 ∧ r ^ e % m ≠ 5) (p : ℕ) :
    p ^ e % 17864 ≠ 3 ∧ p ^ e % 17864 ≠ 5 := by
  have h1 : p ^ e % 17864 % m = p ^ e % m := Nat.mod_mod_of_dvd _ hm
  have h2 : p ^ e % m = (p % m) ^ e % m := Nat.pow_mod p e m
  obtain ⟨ha, hb⟩ := hdec (p % m) (Nat.mod_lt _ (by omega))
  constructor
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega : 3 < m), h2] at h1
    exact ha h1.symm
  · intro h
    rw [h, Nat.mod_eq_of_lt (by omega : 5 < m), h2] at h1
    exact hb h1.symm

/-- Powers `p^e` with `2 ≤ e ≤ 10` never have residue `3` or `5` modulo `17864 = 8·7·11·29`. -/
theorem excl_small (p e : ℕ) (he2 : 2 ≤ e) (he10 : e ≤ 10) :
    p ^ e % 17864 ≠ 3 ∧ p ^ e % 17864 ≠ 5 := by
  interval_cases e
  · exact excl 8 2 (by norm_num) (by norm_num) (by decide) p
  · exact excl 7 3 (by norm_num) (by norm_num) (by decide) p
  · exact excl 8 4 (by norm_num) (by norm_num) (by decide) p
  · exact excl 11 5 (by norm_num) (by norm_num) (by decide) p
  · exact excl 8 6 (by norm_num) (by norm_num) (by decide) p
  · exact excl 29 7 (by norm_num) (by norm_num) (by decide) p
  · exact excl 8 8 (by norm_num) (by norm_num) (by decide) p
  · exact excl 7 9 (by norm_num) (by norm_num) (by decide) p
  · exact excl 8 10 (by norm_num) (by norm_num) (by decide) p

/-- A proper prime power `p^e ≤ 2^(11k)` with residue `3` or `5` has `e ≥ 11`, hence
`p ≤ 2^k` and `e ≤ 11k`; so it is `b^e` with `b ≤ 2^k`, `e ≤ 11k`. -/
theorem H2_holds : OMA.R_oeis_a006512_R2.H2 := by
  intro k
  have hsub : (range (2 ^ (11 * k) + 1)).filter (fun n =>
      (n % 17864 = 3 ∨ n % 17864 = 5) ∧ IsPrimePow n ∧ ¬n.Prime) ⊆
      ((range (2 ^ k + 1)) ×ˢ (range (11 * k + 1))).image (fun x => x.1 ^ x.2) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨hnX, hres, ⟨p, e, hp, he, rfl⟩, hnp⟩ := hn
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    have he2 : 2 ≤ e := by
      by_contra h
      obtain rfl : e = 1 := by omega
      exact hnp (by simpa using hp')
    have he11 : 11 ≤ e := by
      by_contra h
      have := excl_small p e he2 (by omega)
      omega
    have hle : p ^ e ≤ 2 ^ (11 * k) := by omega
    have hpk : p ≤ 2 ^ k := by
      have h11 : p ^ 11 ≤ (2 ^ k) ^ 11 :=
        calc p ^ 11 ≤ p ^ e := Nat.pow_le_pow_right hp'.pos he11
          _ ≤ 2 ^ (11 * k) := hle
          _ = (2 ^ k) ^ 11 := by rw [← pow_mul, mul_comm]
      exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h11
    have hek : e ≤ 11 * k := by
      have h2e : 2 ^ e ≤ 2 ^ (11 * k) :=
        (Nat.pow_le_pow_left hp'.two_le e).trans hle
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2e
    exact mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (by omega)⟩, rfl⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_image_le
    _ = (2 ^ k + 1) * (11 * k + 1) := by simp [card_product]

end OMA.F1A006512

theorem OMA.solution : OMA.R_oeis_a006512_R2.H2 := OMA.F1A006512.H2_holds
