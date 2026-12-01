import OMAStatements.S_mo_347538
import Mathlib

namespace OMA.MO347538
open MeasureTheory ProbabilityTheory

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma gauss_int {d : ℕ} (b : ℝ) (hb : 0 < b) (c : ℝ) (w : E d) :
    Integrable (fun v : E d => Real.exp (-b * ‖v‖ ^ 2 + c * inner ℝ w v)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb)
    (c : ℂ) w).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  show (Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + c * (inner ℝ w v : ℝ))).re
    = Real.exp (-b * ‖v‖ ^ 2 + c * inner ℝ w v)
  rw [← Complex.exp_ofReal_re]
  congr 2
  push_cast
  ring

lemma expand {d : ℕ} (q y : E d) :
    Real.exp (-‖y - q‖ ^ 2) = Real.exp (-‖q‖ ^ 2) * Real.exp (-1 * ‖y‖ ^ 2 + 2 * inner ℝ q y) := by
  rw [← Real.exp_add, norm_sub_sq_real, real_inner_comm]
  congr 1
  ring

lemma gauss_memLp {d : ℕ} (c : ℝ) (w : E d) :
    MemLp (fun y : E d => Real.exp (-1 * ‖y‖ ^ 2 + c * inner ℝ w y)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (gauss_int 2 (by norm_num) (2 * c) w).congr (Filter.Eventually.of_forall fun v => ?_)
  show Real.exp (-2 * ‖v‖ ^ 2 + 2 * c * inner ℝ w v)
    = (Real.exp (-1 * ‖v‖ ^ 2 + c * inner ℝ w v)) ^ 2
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma trans_memLp {d : ℕ} (q : E d) :
    MemLp (fun y : E d => ((Real.exp (-‖y - q‖ ^ 2) : ℝ) : ℂ)) 2 volume := by
  have h : MemLp (fun y : E d => Real.exp (-‖y - q‖ ^ 2)) 2 volume := by
    have := (gauss_memLp 2 q).const_mul (Real.exp (-‖q‖ ^ 2))
    refine this.congr_norm (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [expand]
  exact h.ofReal

lemma wint {d : ℕ} (g : E d → ℝ) (hg : MemLp g 2 volume) (c : ℝ) (v : E d) :
    Integrable (fun y : E d => Real.exp (c * inner ℝ v y) * (Real.exp (-‖y‖ ^ 2) * g y)) := by
  have h := (gauss_memLp c v).integrable_mul hg
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  show Real.exp (-1 * ‖y‖ ^ 2 + c * inner ℝ v y) * g y = _
  rw [Real.exp_add]
  ring_nf

lemma core {d : ℕ} (w : E d → ℝ) (hwm : Measurable w) (u : E d)
    (hint : ∀ c : ℝ, Integrable (fun y : E d => Real.exp (c * inner ℝ u y) * w y))
    (h0 : ∀ s : ℚ, ∫ y : E d, Real.exp ((s : ℝ) * inner ℝ u y) * w y = 0) :
    charFun (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) u =
    charFun (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) u := by
  have hw_int : Integrable w := by simpa using hint 0
  have i1 : IsFiniteMeasure (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) :=
    isFiniteMeasure_withDensity_ofReal hw_int.2
  have i2 : IsFiniteMeasure (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) :=
    isFiniteMeasure_withDensity_ofReal hw_int.neg.2
  have hm1 : Measurable (fun y : E d => ENNReal.ofReal (w y)) := hwm.ennreal_ofReal
  have hm2 : Measurable (fun y : E d => ENNReal.ofReal (-w y)) := hwm.neg.ennreal_ofReal
  have hX : Measurable (fun y : E d => inner ℝ u y) := by fun_prop
  have K1 : ∀ t : ℝ, Integrable (fun y : E d => max (w y) 0 * Real.exp (t * inner ℝ u y)) := by
    intro t
    refine (hint t).mono (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have K2 : ∀ t : ℝ, Integrable (fun y : E d => max (-w y) 0 * Real.exp (t * inner ℝ u y)) := by
    intro t
    refine (hint t).mono (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have J1 : ∀ t : ℝ, Integrable (fun y : E d => Real.exp (t * inner ℝ u y))
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) := by
    intro t
    rw [integrable_withDensity_iff_integrable_smul' hm1
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (K1 t).congr (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal']
  have J2 : ∀ t : ℝ, Integrable (fun y : E d => Real.exp (t * inner ℝ u y))
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) := by
    intro t
    rw [integrable_withDensity_iff_integrable_smul' hm2
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (K2 t).congr (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal']
  have M1 : ∀ t : ℝ, mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) t
      = ∫ y : E d, max (w y) 0 * Real.exp (t * inner ℝ u y) := by
    intro t
    rw [mgf, integral_withDensity_eq_integral_toReal_smul hm1
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal']
  have M2 : ∀ t : ℝ, mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) t
      = ∫ y : E d, max (-w y) 0 * Real.exp (t * inner ℝ u y) := by
    intro t
    rw [mgf, integral_withDensity_eq_integral_toReal_smul hm2
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal']
  have hdiff : ∀ t : ℝ, mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) t
      - mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) t
      = ∫ y : E d, Real.exp (t * inner ℝ u y) * w y := by
    intro t
    rw [M1, M2, ← integral_sub (K1 t) (K2 t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show max (w y) 0 * Real.exp (t * inner ℝ u y) - max (-w y) 0 * Real.exp (t * inner ℝ u y)
      = Real.exp (t * inner ℝ u y) * w y
    have := max_zero_sub_eq_self (w y)
    linear_combination Real.exp (t * inner ℝ u y) * this
  have hmgf : mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y)))
      = mgf (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) := by
    refine Continuous.ext_on Rat.denseRange_cast (continuous_mgf J1) (continuous_mgf J2) ?_
    rintro _ ⟨s, rfl⟩
    have := hdiff (s : ℝ)
    rw [h0 s] at this
    linarith
  have hzero : volume.withDensity (fun y : E d => ENNReal.ofReal (w y)) = 0 ↔
      volume.withDensity (fun y : E d => ENNReal.ofReal (-w y)) = 0 := by
    have e0 := congrFun hmgf 0
    simp only [mgf, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at e0
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, e0]
  have hs1 : integrableExpSet (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y))) = Set.univ :=
    Set.eq_univ_of_forall J1
  have hcm := eqOn_complexMGF_of_mgf' hmgf hzero
  have hcm' : complexMGF (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (w y)))
      = complexMGF (fun y : E d => inner ℝ u y)
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-w y))) := by
    funext z
    apply hcm
    simp [hs1]
  have hmap := Measure.ext_of_complexMGF_eq hX.aemeasurable hX.aemeasurable hcm'
  have key : ∀ μ : Measure (E d), charFun μ u
      = ∫ r : ℝ, Complex.exp (r * Complex.I) ∂(μ.map (fun y : E d => inner ℝ u y)) := by
    intro μ
    rw [charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  rw [key, key, hmap]

lemma final {d : ℕ} (g : E d → ℝ) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (u : ℕ → E d) (hu : DenseRange u)
    (h0 : ∀ (s : ℚ) (k : ℕ), ∫ y : E d, Real.exp (-‖y - (s : ℝ) • u k‖ ^ 2) * g y = 0) :
    g =ᵐ[volume] 0 := by
  have hwm : Measurable (fun y : E d => Real.exp (-‖y‖ ^ 2) * g y) := by fun_prop
  have h0' : ∀ (k : ℕ) (s : ℚ),
      ∫ y : E d, Real.exp ((s : ℝ) * inner ℝ (u k) y) * (Real.exp (-‖y‖ ^ 2) * g y) = 0 := by
    intro k s
    have h1 := h0 (s / 2) k
    have h2 : ∀ y : E d, Real.exp (-‖y - ((s / 2 : ℚ) : ℝ) • u k‖ ^ 2) * g y
        = Real.exp (-‖((s / 2 : ℚ) : ℝ) • u k‖ ^ 2)
          * (Real.exp ((s : ℝ) * inner ℝ (u k) y) * (Real.exp (-‖y‖ ^ 2) * g y)) := by
      intro y
      rw [expand, Real.exp_add, real_inner_smul_left]
      push_cast
      have e1 : (2 : ℝ) * ((s : ℝ) / 2 * inner ℝ (u k) y) = (s : ℝ) * inner ℝ (u k) y := by ring
      rw [e1]
      ring_nf
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  have hchar : ∀ k : ℕ,
      charFun (volume.withDensity (fun y : E d => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2) * g y))) (u k)
      = charFun (volume.withDensity
          (fun y : E d => ENNReal.ofReal (-(Real.exp (-‖y‖ ^ 2) * g y)))) (u k) :=
    fun k => core _ hwm (u k) (fun c => wint g hg c (u k)) (h0' k)
  have hw_int : Integrable (fun y : E d => Real.exp (-‖y‖ ^ 2) * g y) := by
    simpa using wint g hg 0 0
  have i1 : IsFiniteMeasure
      (volume.withDensity (fun y : E d => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2) * g y))) :=
    isFiniteMeasure_withDensity_ofReal hw_int.2
  have i2 : IsFiniteMeasure
      (volume.withDensity (fun y : E d => ENNReal.ofReal (-(Real.exp (-‖y‖ ^ 2) * g y)))) :=
    isFiniteMeasure_withDensity_ofReal hw_int.neg.2
  have hcf : charFun (volume.withDensity
        (fun y : E d => ENNReal.ofReal (Real.exp (-‖y‖ ^ 2) * g y)))
      = charFun (volume.withDensity
        (fun y : E d => ENNReal.ofReal (-(Real.exp (-‖y‖ ^ 2) * g y)))) := by
    refine Continuous.ext_on hu continuous_charFun continuous_charFun ?_
    rintro _ ⟨k, rfl⟩
    exact hchar k
  have hμ := Measure.ext_of_charFun hcf
  have hae := (withDensity_eq_iff_of_sigmaFinite hwm.ennreal_ofReal.aemeasurable
    hwm.neg.ennreal_ofReal.aemeasurable).mp hμ
  filter_upwards [hae] with y hy
  have hy' : ENNReal.ofReal (Real.exp (-‖y‖ ^ 2) * g y)
      = ENNReal.ofReal (-(Real.exp (-‖y‖ ^ 2) * g y)) := hy
  have hw0 : Real.exp (-‖y‖ ^ 2) * g y = 0 := by
    rcases lt_trichotomy (Real.exp (-‖y‖ ^ 2) * g y) 0 with h | h | h
    · have h1 : ENNReal.ofReal (Real.exp (-‖y‖ ^ 2) * g y) = 0 := ENNReal.ofReal_eq_zero.mpr h.le
      rw [h1] at hy'
      have h2 := ENNReal.ofReal_eq_zero.mp hy'.symm
      linarith
    · exact h
    · have h1 : ENNReal.ofReal (-(Real.exp (-‖y‖ ^ 2) * g y)) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (by linarith)
      rw [h1] at hy'
      have h2 := ENNReal.ofReal_eq_zero.mp hy'
      linarith
  rcases mul_eq_zero.mp hw0 with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · exact h

end OMA.MO347538

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_347538.main := by
  intro d
  let u : ℕ → OMA.MO347538.E d := TopologicalSpace.denseSeq (OMA.MO347538.E d)
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq (OMA.MO347538.E d)
  let x : ℕ → OMA.MO347538.E d := fun n =>
    (Encodable.decode (α := ℚ × ℕ) n).elim 0 (fun p => ((p.1 : ℚ) : ℝ) • u p.2)
  have hx : ∀ (s : ℚ) (k : ℕ), x (Encodable.encode (s, k)) = (s : ℝ) • u k := by
    intro s k
    show (Encodable.decode (α := ℚ × ℕ) (Encodable.encode (s, k))).elim 0
      (fun p => ((p.1 : ℚ) : ℝ) • u p.2) = (s : ℝ) • u k
    rw [Encodable.encodek]
    rfl
  refine ⟨x, fun n => OMA.MO347538.trans_memLp (x n), ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hint : ∀ n : ℕ, Integrable
      (fun y : OMA.MO347538.E d => ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ) * f y) :=
    fun n => (OMA.MO347538.trans_memLp (x n)).integrable_mul (Lp.memLp f)
  have hf' : ∀ n : ℕ,
      ∫ y : OMA.MO347538.E d, ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ) * f y = 0 := by
    intro n
    have h1 := hf _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [(OMA.MO347538.trans_memLp (x n)).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hre : ∀ n : ℕ,
      ∫ y : OMA.MO347538.E d, Real.exp (-‖y - x n‖ ^ 2) * (f y).re = 0 := by
    intro n
    have h1 := congrArg Complex.re (hf' n)
    have h2 := integral_re (hint n)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at h2
    rw [h2, h1]
    rfl
  have him : ∀ n : ℕ,
      ∫ y : OMA.MO347538.E d, Real.exp (-‖y - x n‖ ^ 2) * (f y).im = 0 := by
    intro n
    have h1 := congrArg Complex.im (hf' n)
    have h2 := integral_im (hint n)
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul] at h2
    rw [h2, h1]
    rfl
  have hfm : Measurable (fun y : OMA.MO347538.E d => f y) := (Lp.stronglyMeasurable f).measurable
  have gr := OMA.MO347538.final (fun y => (f y).re) (Complex.measurable_re.comp hfm)
    (Lp.memLp f).re u hu (fun s k => by rw [← hx s k]; exact hre _)
  have gi := OMA.MO347538.final (fun y => (f y).im) (Complex.measurable_im.comp hfm)
    (Lp.memLp f).im u hu (fun s k => by rw [← hx s k]; exact him _)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [gr, gi] with y h1 h2
  exact Complex.ext h1 h2
