import OMAStatements.S_mo_479292
import Mathlib

open OMA.S_mo_479292 MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα0, hα1, φ, hpos, hlim, h⟩
  have hpor : DirPorous α ({0} : Set UnitAddCircle) := by
    refine ⟨(1 / 2 : ℝ) ^ (1 / α), by positivity, ?_⟩
    intro θ hθ ε hε hεlt
    have hθ0 : θ = 0 := hθ
    subst hθ0
    have h1 : ε ^ α ≤ 1 / 2 := by
      have := Real.rpow_le_rpow hε.le hεlt.le hα0.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one] at this
      exact this
    have h2 : ε < 1 :=
      lt_of_lt_of_le hεlt (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
    refine ⟨ε / 2, ε / 2 + 1 / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Set.disjoint_singleton_right]
      rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 ht
      have hn' : (n : ℝ) = t := by simpa using hn
      have h3 : (0 : ℝ) < n := by rw [hn']; linarith
      have h4 : (n : ℝ) < 1 := by rw [hn']; linarith
      have h5 : (0 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
    · have hmem : ((ε / 2 : ℝ) : UnitAddCircle) ∈ arc (ε / 2) (ε / 2 + 1 / 2) :=
        ⟨ε / 2, ⟨le_rfl, by linarith⟩, rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
      rw [dist_zero_left]
      refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  obtain ⟨C, hC⟩ := h (Measure.dirac 0) inferInstance {0} isClosed_singleton hpor
    (by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)
  have h1 : ∀ᶠ n : ℕ in atTop, C * φ n < 1 := by
    have := hlim.const_mul C
    rw [mul_zero] at this
    exact (tendsto_order.1 this).2 1 one_pos
  obtain ⟨n, hn1, hn2⟩ := (hC.and h1).exists
  rw [integral_dirac, fourier_eval_zero, norm_one] at hn1
  linarith
