import OMAStatements.S_mo_154658
import Mathlib

namespace OMA.MO154658

open OMA.S_mo_154658 IntermediateField

/-- The polynomial `X_0^3 + X_1^3`. -/
noncomputable def F : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3

/-- The polynomial `(X_0 X_1)^3`. -/
noncomputable def Q : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 3

/-- `f = t_0^3 + t_1^3` in `K`. -/
noncomputable def f : K 2 := algebraMap (MvPolynomial (Fin 2) ℂ) (K 2) F

/-- `g0 = (t_0 t_1)^3` in `K`. -/
noncomputable def g0 : K 2 := algebraMap (MvPolynomial (Fin 2) ℂ) (K 2) Q

lemma inj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℂ) (K 2)) :=
  IsFractionRing.injective _ _

lemma f_eq : f = t 2 0 ^ 3 + t 2 1 ^ 3 := by
  simp [f, F, t]

lemma g0_eq : g0 = (t 2 0 * t 2 1) ^ 3 := by
  simp [g0, Q, t]

lemma Q_ne_zero : Q ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

lemma g0_notMem : g0 ∉ adjoin ℂ ({f} : Set (K 2)) := by
  intro h
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff ℂ g0).mp h
  have hr : Polynomial.aeval f r = algebraMap (MvPolynomial (Fin 2) ℂ) (K 2) (Polynomial.aeval F r) :=
    Polynomial.aeval_algebraMap_apply (K 2) F r
  have hs : Polynomial.aeval f s = algebraMap (MvPolynomial (Fin 2) ℂ) (K 2) (Polynomial.aeval F s) :=
    Polynomial.aeval_algebraMap_apply (K 2) F s
  by_cases hs0 : Polynomial.aeval F s = 0
  · rw [hs, hs0, map_zero, div_zero] at hrs
    have : Q = 0 := inj (by rw [map_zero]; exact hrs)
    exact Q_ne_zero this
  · have hsne : Polynomial.aeval f s ≠ 0 := by
      rw [hs]
      intro h0
      exact hs0 (inj (by rw [map_zero]; exact h0))
    have h1 : g0 * Polynomial.aeval f s = Polynomial.aeval f r := by
      rw [hrs, div_mul_cancel₀ _ hsne]
    rw [hr, hs, g0, ← map_mul] at h1
    have h2 : Q * Polynomial.aeval F s = Polynomial.aeval F r := inj h1
    let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X, 0]
    have hφQ : φ Q = 0 := by simp [φ, Q]
    have hφF : φ F = Polynomial.X ^ 3 := by simp [φ, F]
    have h3 := congrArg φ h2
    rw [map_mul, hφQ, zero_mul, ← Polynomial.aeval_algHom_apply, hφF,
      ← Polynomial.comp_eq_aeval] at h3
    have hr0 : r = 0 := by
      rcases Polynomial.comp_eq_zero_iff.mp h3.symm with h | ⟨_, h⟩
      · exact h
      · exfalso
        have := congrArg Polynomial.natDegree h
        simp at this
    rw [hr0, map_zero] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact Q_ne_zero h
    · exact hs0 h

lemma cube_alg (a b c d : ℂ) (h1 : a ^ 3 + b ^ 3 = 1) (h2 : c ^ 3 + d ^ 3 = 1)
    (hP : a ^ 2 * c + b ^ 2 * d = 0) (hQ : a * c ^ 2 + b * d ^ 2 = 0) :
    (b = 0 ∧ c = 0 ∧ a ^ 3 = 1 ∧ d ^ 3 = 1) ∨ (a = 0 ∧ d = 0 ∧ b ^ 3 = 1 ∧ c ^ 3 = 1) := by
  have hbd : b ^ 3 * d ^ 3 = 0 := by
    linear_combination (-(b ^ 3 * d ^ 3)) * h1 + (b ^ 4 * d ^ 2 - a ^ 2 * b ^ 2 * c * d) * hP +
      (a ^ 3 * b ^ 2 * d) * hQ
  rcases mul_eq_zero.mp hbd with hb | hd
  · have hb0 : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp hb
    subst hb0
    have ha3 : a ^ 3 = 1 := by simpa using h1
    have ha : a ≠ 0 := by
      rintro rfl
      simp at ha3
    have hc : c = 0 := by
      have : a ^ 2 * c = 0 := by simpa using hP
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ha
      · exact h
    subst hc
    left
    exact ⟨rfl, rfl, ha3, by simpa using h2⟩
  · have hd0 : d = 0 := pow_eq_zero_iff (by norm_num) |>.mp hd
    subst hd0
    have hc3 : c ^ 3 = 1 := by simpa using h2
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hc3
    have ha : a = 0 := by
      have : a * c ^ 2 = 0 := by simpa using hQ
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hc
    subst ha
    right
    exact ⟨rfl, rfl, by simpa using h1, hc3⟩

lemma fixes_g0 (σ : K 2 ≃ₐ[ℂ] K 2) (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : IsSubst 2 g σ)
    (hf : σ f = f) : σ g0 = g0 := by
  have h0 : σ (t 2 0) = algebraMap ℂ (K 2) (g 0 0) * t 2 0 + algebraMap ℂ (K 2) (g 1 0) * t 2 1 := by
    rw [hg 0, Fin.sum_univ_two]
  have h1 : σ (t 2 1) = algebraMap ℂ (K 2) (g 0 1) * t 2 0 + algebraMap ℂ (K 2) (g 1 1) * t 2 1 := by
    rw [hg 1, Fin.sum_univ_two]
  have hC : ∀ z : ℂ, algebraMap ℂ (K 2) z =
      algebraMap (MvPolynomial (Fin 2) ℂ) (K 2) (MvPolynomial.C z) := by
    intro z
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (K 2), MvPolynomial.algebraMap_eq]
  -- the polynomial identity
  have hpoly : (MvPolynomial.C (g 0 0) * MvPolynomial.X 0 + MvPolynomial.C (g 1 0) * MvPolynomial.X 1) ^ 3
      + (MvPolynomial.C (g 0 1) * MvPolynomial.X 0 + MvPolynomial.C (g 1 1) * MvPolynomial.X 1) ^ 3
      = (MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) := by
    apply inj
    have := hf
    rw [f_eq, map_add, map_pow, map_pow, h0, h1] at this
    simp only [hC, t] at this
    simpa using this
  have e1 := congrArg (MvPolynomial.eval ![(1:ℂ), 0]) hpoly
  have e2 := congrArg (MvPolynomial.eval ![(0:ℂ), 1]) hpoly
  have e3 := congrArg (MvPolynomial.eval ![(1:ℂ), 1]) hpoly
  have e4 := congrArg (MvPolynomial.eval ![(1:ℂ), -1]) hpoly
  simp at e1 e2 e3 e4
  have hP : (g 0 0) ^ 2 * (g 1 0) + (g 0 1) ^ 2 * (g 1 1) = 0 := by
    linear_combination (1 / 6 : ℂ) * e3 - (1 / 6 : ℂ) * e4 - (1 / 3 : ℂ) * e2
  have hQ : (g 0 0) * (g 1 0) ^ 2 + (g 0 1) * (g 1 1) ^ 2 = 0 := by
    linear_combination (1 / 6 : ℂ) * e3 + (1 / 6 : ℂ) * e4 - (1 / 3 : ℂ) * e1
  rw [g0_eq, map_pow, map_mul, h0, h1]
  rcases cube_alg (g 0 0) (g 0 1) (g 1 0) (g 1 1) e1 e2 hP hQ with ⟨hb, hc, ha, hd⟩ | ⟨ha, hd, hb, hc⟩
  · rw [hb, hc]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    have : (algebraMap ℂ (K 2) (g 0 0) * t 2 0 * (algebraMap ℂ (K 2) (g 1 1) * t 2 1)) ^ 3 =
        algebraMap ℂ (K 2) ((g 0 0) ^ 3) * algebraMap ℂ (K 2) ((g 1 1) ^ 3) * (t 2 0 * t 2 1) ^ 3 := by
      rw [map_pow, map_pow]; ring
    rw [this, ha, hd, map_one, one_mul, one_mul]
  · rw [ha, hd]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    have : (algebraMap ℂ (K 2) (g 1 0) * t 2 1 * (algebraMap ℂ (K 2) (g 0 1) * t 2 0)) ^ 3 =
        algebraMap ℂ (K 2) ((g 1 0) ^ 3) * algebraMap ℂ (K 2) ((g 0 1) ^ 3) * (t 2 0 * t 2 1) ^ 3 := by
      rw [map_pow, map_pow]; ring
    rw [this, hb, hc, map_one, one_mul, one_mul]

lemma scalar_inv (c : ℂ) (σ : K 2 ≃ₐ[ℂ] K 2) (hσ : IsSubst 2 (Matrix.scalar (Fin 2) c) σ)
    (y : K 2) (hy : y ∈ adjoin ℂ ({f} : Set (K 2))) : σ y ∈ adjoin ℂ ({f} : Set (K 2)) := by
  have h0 : σ (t 2 0) = algebraMap ℂ (K 2) c * t 2 0 := by
    rw [hσ 0, Fin.sum_univ_two]; simp
  have h1 : σ (t 2 1) = algebraMap ℂ (K 2) c * t 2 1 := by
    rw [hσ 1, Fin.sum_univ_two]; simp
  have hf : σ f = algebraMap ℂ (K 2) (c ^ 3) * f := by
    rw [f_eq, map_add, map_pow, map_pow, h0, h1, map_pow]; ring
  have hmap : (adjoin ℂ ({f} : Set (K 2))).map σ.toAlgHom ≤ adjoin ℂ ({f} : Set (K 2)) := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    show σ f ∈ adjoin ℂ ({f} : Set (K 2))
    rw [hf]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin ℂ _ (Set.mem_singleton _))
  exact hmap ⟨y, hy, rfl⟩

end OMA.MO154658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154658.main) := by
  intro hmain
  obtain ⟨H, hlin, hL⟩ := hmain 2 (by norm_num)
    (IntermediateField.adjoin ℂ ({OMA.MO154658.f} : Set (OMA.S_mo_154658.K 2)))
    (fun c σ hσ y hy => OMA.MO154658.scalar_inv c σ hσ y hy)
  have hfmem : OMA.MO154658.f ∈ IntermediateField.fixedField H := by
    rw [← hL]
    exact IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  have hg0 : OMA.MO154658.g0 ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨g, hg⟩ := hlin σ hσ
    exact OMA.MO154658.fixes_g0 σ g hg
      ((IntermediateField.mem_fixedField_iff H OMA.MO154658.f).mp hfmem σ hσ)
  rw [← hL] at hg0
  exact OMA.MO154658.g0_notMem hg0
