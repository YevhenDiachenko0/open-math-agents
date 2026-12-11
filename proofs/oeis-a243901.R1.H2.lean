import OMAReductions.R_oeis_a243901_R1

/-! oeis-a243901.R1.H2: if l divides 8·primorial k every x works; otherwise M = 8·primorial k is a unit
mod l and x = -M⁻¹ + 1 avoids the bad class, since l ∣ j + 1 would force l ≤ k and l ∣ primorial k
(the reduction's own `dvd_primorial_of_le`). -/

theorem OMA.solution : OMA.R_oeis_a243901_R1.H2 := by
  intro k ℓ hℓ
  by_cases hdiv : ℓ ∣ 8 * primorial k
  · refine ⟨0, fun j _ h => ?_⟩
    have h1 : ℓ ∣ 8 * primorial k * (0 + j) := Dvd.dvd.mul_right hdiv _
    have : ℓ ∣ 1 := (Nat.dvd_add_right h1).mp h
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp this)
  · have := Fact.mk hℓ
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    set M : ZMod ℓ := ((8 * primorial k : ℕ) : ZMod ℓ) with hM
    have hM0 : M ≠ 0 := by
      rw [hM, Ne, ZMod.natCast_eq_zero_iff]
      exact hdiv
    refine ⟨(-M⁻¹ + 1).val, fun j hj h => ?_⟩
    have h0 : ((8 * primorial k * ((-M⁻¹ + 1).val + j) + 1 : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hM' : M = 8 * (primorial k : ZMod ℓ) := by rw [hM]; push_cast; ring
    have h0' : M * (-M⁻¹ + 1 + (j : ZMod ℓ)) + 1 = 0 := by
      push_cast at h0
      rw [ZMod.natCast_zmod_val, ← hM'] at h0
      exact h0
    have hMinv : M * M⁻¹ = 1 := mul_inv_cancel₀ hM0
    have hj1 : ((j + 1 : ℕ) : ZMod ℓ) = 0 := by
      have h2 : M * (1 + (j : ZMod ℓ)) = 0 := by linear_combination h0' + hMinv
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hM0
      · push_cast
        linear_combination h3
    rw [ZMod.natCast_eq_zero_iff] at hj1
    have hle : ℓ ≤ k := le_trans (Nat.le_of_dvd (by omega) hj1) (by omega)
    exact hdiv (Dvd.dvd.mul_left (OMA.R_oeis_a243901_R1.dvd_primorial_of_le hℓ hle) 8)
