import OMAReductions.R_oeis_a243901_R1

/-! oeis-a243901.R1.H3: -1 and 2 are squares mod q (q ≡ 1 mod 8); an odd prime p ∣ q - 1 is a square
mod q by quadratic reciprocity since q ≡ 1 mod p; induct over the factorization of |d|. -/

theorem OMA.solution : OMA.R_oeis_a243901_R1.H3 := by
  intro q d hq hq8 hd
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  have key : ∀ n : ℕ, (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∣ q - 1) → IsSquare (n : ZMod q) := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro _; exact ⟨0, by simp⟩
    | one => intro _; exact ⟨1, by simp⟩
    | prime p hp =>
      intro h
      have hpq : p ∣ q - 1 := h p hp dvd_rfl
      have := Fact.mk hp
      rcases hp.eq_two_or_odd' with rfl | hodd
      · push_cast
        exact (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
      · have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) even_two
        rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hp2]
        have hp3 : 2 ≤ p := hp.two_le
        have hq1 : q % p = 1 := by
          have hq0 : 1 ≤ q := hq.one_lt.le
          obtain ⟨c, hc⟩ := hpq
          have : q = p * c + 1 := by omega
          rw [this, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        rw [← ZMod.natCast_mod, hq1]
        exact ⟨1, by simp⟩
    | mul a b ha hb =>
      intro h
      push_cast
      exact (ha fun ℓ hℓ hdv => h ℓ hℓ (Dvd.dvd.mul_right hdv b)).mul
        (hb fun ℓ hℓ hdv => h ℓ hℓ (Dvd.dvd.mul_left hdv a))
  have hn := key d.natAbs (fun ℓ hℓ hdv => hd ℓ hℓ (Int.natCast_dvd.mpr hdv))
  have hneg : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  rcases Int.natAbs_eq d with h | h
  · rw [h, Int.cast_natCast]
    exact hn
  · rw [h, Int.cast_neg, Int.cast_natCast]
    have := hneg.mul hn
    simpa using this
