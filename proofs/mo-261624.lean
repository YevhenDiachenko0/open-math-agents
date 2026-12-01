import OMAStatements.S_mo_261624
import Mathlib

namespace OMA.MO261624

open OMA.S_mo_261624 PowerSeries TrivSqZeroExt

lemma mem_Ann {A : Type} [CommRing A] (a f : A) : f ∈ Ann a ↔ f * a = 0 := by
  unfold Ann
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]

lemma dual_local (R : Type) [CommRing R] [IsLocalRing R] : IsLocalRing (DualNumber R) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha hb ⊢
  rw [TrivSqZeroExt.fst_add]
  exact IsLocalRing.nonunits_add ha hb

lemma dual_noeth (R : Type) [CommRing R] [IsNoetherianRing R] : IsNoetherianRing (DualNumber R) := by
  have h : IsNoetherian R (DualNumber R) := inferInstanceAs (IsNoetherian R (R × R))
  exact isNoetherian_of_tower R h

/-- Inner coefficient ring `ℚ⟦w⟧`. -/
abbrev D : Type := PowerSeries ℚ
/-- Base ring `ℚ⟦w⟧⟦z⟧`. -/
abbrev B : Type := PowerSeries D
/-- `B[x]/(x²)`. -/
abbrev A1 : Type := DualNumber B
/-- `B[x, y]/(x², y²)`. -/
abbrev A0 : Type := DualNumber A1

lemma isUnit_iff (u : A0) :
    IsUnit u ↔ constantCoeff (constantCoeff u.fst.fst) ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

/-- `a_n = z^n x + w^n y`. -/
noncomputable def a (n : ℕ) : A0 :=
  inl (inr ((X : B) ^ n)) + inr (inl (C ((X : D) ^ n)))

/-- `g_n = z^n x - w^n y`. -/
noncomputable def g (n : ℕ) : A0 :=
  inl (inr ((X : B) ^ n)) - inr (inl (C ((X : D) ^ n)))

/-- The functional reading off the coefficient of `z^n w^0 x`. -/
noncomputable def lam (n : ℕ) (r : A0) : ℚ := constantCoeff (coeff n r.fst.snd)

lemma lam_add (n : ℕ) (r s : A0) : lam n (r + s) = lam n r + lam n s := by
  simp [lam]

lemma lam_g (n : ℕ) : lam n (g n) = 1 := by
  simp [lam, g, coeff_X_pow]

lemma g_mul_a (n : ℕ) : g n * a n = 0 := by
  have hP : (inl (inr ((X : B) ^ n)) : A0) * inl (inr ((X : B) ^ n)) = 0 := by
    rw [← TrivSqZeroExt.inl_mul, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inl_zero]
  have hQ : (inr (inl (C ((X : D) ^ n))) : A0) * inr (inl (C ((X : D) ^ n))) = 0 :=
    TrivSqZeroExt.inr_mul_inr _ _ _
  unfold g a
  linear_combination hP - hQ

lemma ann_struct (n : ℕ) (f : A0) (hf : f * a n = 0) :
    f.fst.fst = 0 ∧ ∀ k < n, coeff k f.fst.snd = 0 := by
  have h1 := congrArg (fun r : A0 => r.fst.snd) hf
  have h2 := congrArg (fun r : A0 => r.snd.snd) hf
  simp [a, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] at h1 h2
  refine ⟨h1, fun k hk => ?_⟩
  have h3 := congrArg (coeff k) h2
  rw [map_add, map_zero, ← map_pow, coeff_mul_C, mul_comm ((X : B) ^ n), coeff_mul_X_pow',
    if_neg (by omega), add_zero] at h3
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h (pow_ne_zero n X_ne_zero)

lemma lam_zero (n : ℕ) (u f : A0) (hu : ¬ IsUnit u) (hf : f * a n = 0) : lam n (u * f) = 0 := by
  obtain ⟨h0, hlow⟩ := ann_struct n f hf
  have hu0 : constantCoeff (constantCoeff u.fst.fst) = 0 := by
    by_contra hne
    exact hu ((isUnit_iff u).mpr hne)
  have h1 : (u * f).fst.snd = u.fst.fst * f.fst.snd := by
    simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h0]
  unfold lam
  rw [h1, coeff_mul, Finset.sum_eq_single (0, n)]
  · rw [map_mul, coeff_zero_eq_constantCoeff_apply, hu0, zero_mul]
  · rintro ⟨i, k⟩ hik hne
    have hsum : i + k = n := by simpa using hik
    have hk : k < n := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        exfalso
        apply hne
        simp at hsum
        rw [hsum]
      · omega
    rw [hlow k hk, mul_zero]
  · intro hnot
    exact absurd (by simp) hnot

end OMA.MO261624

open OMA.S_mo_261624 OMA.MO261624 PowerSeries TrivSqZeroExt in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261624.main) := by
  intro h
  have i1 : IsNoetherianRing A1 := dual_noeth B
  have i2 : IsLocalRing A1 := dual_local B
  have i3 : IsNoetherianRing A0 := dual_noeth A1
  have i4 : IsLocalRing A0 := dual_local A1
  obtain ⟨j, hj⟩ := h A0
  -- the four generators of the maximal ideal that we need
  have hmem : ∀ u : A0, constantCoeff (constantCoeff u.fst.fst) = 0 →
      u ∈ IsLocalRing.maximalIdeal A0 := by
    intro u hu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff]
    exact fun hne => hne hu
  have hZ : (inl (inl (X : B)) : A0) ∈ IsLocalRing.maximalIdeal A0 := hmem _ (by simp)
  have hW : (inl (inl (C (X : D))) : A0) ∈ IsLocalRing.maximalIdeal A0 := hmem _ (by simp)
  have hx : (inl (inr (1 : B)) : A0) ∈ IsLocalRing.maximalIdeal A0 := hmem _ (by simp)
  have hy : (inr (1 : A1) : A0) ∈ IsLocalRing.maximalIdeal A0 := hmem _ (by simp)
  have hg : g j = (inl (inl (X : B)) : A0) ^ j * inl (inr (1 : B)) -
      (inl (inl (C (X : D))) : A0) ^ j * inr (1 : A1) := by
    unfold g
    congr 1
    · rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_pow, ← TrivSqZeroExt.inl_mul,
        TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    · rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr,
        smul_eq_mul, mul_one, map_pow]
  have hpow : g j ∈ IsLocalRing.maximalIdeal A0 ^ (j + 1) := by
    rw [hg, pow_succ]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hZ j) hx)
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hW j) hy)
  have hann : g j ∈ Ann (a j) := (mem_Ann _ _).mpr (g_mul_a j)
  have hin := hj (a j) (j + 1) (Nat.le_succ j) ⟨hpow, hann⟩
  rw [Nat.add_sub_cancel_left, pow_one] at hin
  have hzero : lam j (g j) = 0 := by
    refine Submodule.mul_induction_on hin ?_ ?_
    · intro m hm f hf
      exact lam_zero j m f ((IsLocalRing.mem_maximalIdeal m).mp hm) ((mem_Ann _ _).mp hf)
    · intro r s hr hs
      rw [lam_add, hr, hs, add_zero]
  rw [lam_g] at hzero
  exact one_ne_zero hzero
