import OMAStatements.S_mo_466095
import Mathlib

namespace OMA.MO466095
open OMA.S_mo_466095
open Filter Topology

/-- Identity theorem for ordered power series sums. -/
theorem ident (c : ℕ → ℂ) (V : Set ℂ) (hV : IsOpen V) (q : ℂ) (hq : q ∈ V) (hq0 : q ≠ 0)
    (h : ∀ z ∈ V, Tendsto (fun n => ∑ k ∈ Finset.range n, c k * z ^ k) atTop (𝓝 0)) : c = 0 := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c with hp
  -- boundedness of the terms at q
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, ‖∑ k ∈ Finset.range n, c k * q ^ k‖ ≤ B := by
    obtain ⟨B, hB⟩ := (h q hq).norm.bddAbove_range
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
  have hterm : ∀ n, ‖c n‖ * ‖q‖ ^ n ≤ 2 * B := by
    intro n
    have e : c n * q ^ n = (∑ k ∈ Finset.range (n + 1), c k * q ^ k)
        - ∑ k ∈ Finset.range n, c k * q ^ k := by
      rw [Finset.sum_range_succ]; ring
    have : ‖c n * q ^ n‖ ≤ B + B := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add (hB _) (hB _))
    rw [norm_mul, norm_pow] at this
    linarith
  have hqpos : 0 < ‖q‖₊ := by simpa using hq0
  have hrad : (‖q‖₊ : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound (2 * B)
    intro n
    rw [hp, FormalMultilinearSeries.ofScalars_norm]
    simpa using hterm n
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hqpos) hrad
  have hf : HasFPowerSeriesOnBall p.sum p 0 (‖q‖₊ : ENNReal) :=
    (p.hasFPowerSeriesOnBall hpos).mono (by exact_mod_cast hqpos) hrad
  have hball : Metric.eball (0 : ℂ) (‖q‖₊ : ENNReal) = Metric.ball 0 ‖q‖ := by
    rw [Metric.eball_coe]; rfl
  -- the sum vanishes on V ∩ ball
  have hzero : ∀ z ∈ V ∩ Metric.ball 0 ‖q‖, p.sum z = 0 := by
    rintro z ⟨hzV, hzb⟩
    have hs := hf.hasSum (y := z) (by rw [hball]; exact hzb)
    have ht := hs.tendsto_sum_nat
    rw [zero_add] at ht
    have ht' : Tendsto (fun n => ∑ k ∈ Finset.range n, c k * z ^ k) atTop (𝓝 (p.sum z)) := by
      refine ht.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
      rw [hp, FormalMultilinearSeries.ofScalars_apply_eq]; simp
    exact tendsto_nhds_unique ht' (h z hzV)
  -- a point of V strictly inside the ball
  have hcont : Continuous (fun s : ℝ => (s : ℂ) * q) := by fun_prop
  have hpre : IsOpen ((fun s : ℝ => (s : ℂ) * q) ⁻¹' V) := hV.preimage hcont
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hpre 1 (by simpa using hq)
  set s : ℝ := 1 - min ε 1 / 2 with hs
  have hs1 : s < 1 := by
    have : 0 < min ε 1 := lt_min hε one_pos
    rw [hs]; linarith
  have hs0 : 0 < s := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    rw [hs]; linarith
  have hsV : (s : ℂ) * q ∈ V := by
    apply hεs
    rw [Metric.mem_ball, Real.dist_eq, hs]
    have h1 : 0 < min ε 1 := lt_min hε one_pos
    have h2 : min ε 1 ≤ ε := min_le_left _ _
    rw [abs_lt]; constructor <;> linarith
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hsb : (s : ℂ) * q ∈ Metric.ball (0 : ℂ) ‖q‖ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0]
    nlinarith
  have hev : p.sum =ᶠ[𝓝 ((s : ℂ) * q)] 0 :=
    Filter.eventually_of_mem ((hV.inter Metric.isOpen_ball).mem_nhds ⟨hsV, hsb⟩) hzero
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball 0 ‖q‖) := by
    rw [← hball]; exact hf.analyticOnNhd
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) ‖q‖).isPreconnected hsb hev
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℂ)] 0 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hqn)) heq
  have hp0 : p = 0 := (hf.hasFPowerSeriesAt.congr hev0).eq_zero
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hp0

abbrev M0 : Type := Multiplicative ℕ

/-- The homomorphism `n ↦ z ^ n`. -/
def hq (z : ℂ) : M0 →* ℂ where
  toFun m := z ^ (Multiplicative.toAdd m)
  map_one' := by simp
  map_mul' a b := by simp [pow_add]

theorem hq_apply (z : ℂ) (m : M0) : hq z m = z ^ (Multiplicative.toAdd m) := rfl

theorem hom_eq (φ : M0 →* ℂ) : φ = hq (φ (Multiplicative.ofAdd 1)) := by
  ext
  rw [hq_apply]; simp

def Φ0 : Set (M0 →* ℂ) := {φ | 1 ≤ ‖φ (Multiplicative.ofAdd 1)‖}

theorem hq_mem (z : ℂ) (hz : 1 ≤ ‖z‖) : hq z ∈ Φ0 := by
  show 1 ≤ ‖hq z (Multiplicative.ofAdd 1)‖
  rw [hq_apply]; simpa using hz

theorem psum_eq (f : M0 → ℂ) (z : ℂ) (n : ℕ) :
    psum f (hq z) (Multiplicative.ofAdd n) =
      ∑ k ∈ Finset.range (n + 1), f (Multiplicative.ofAdd k) * z ^ k := by
  unfold psum
  show ∑ᶠ k ∈ (Set.Iic n : Set ℕ), f (Multiplicative.ofAdd k) * z ^ k = _
  have : (Set.Iic n : Set ℕ) = ↑(Finset.range (n + 1)) := by
    ext k; simp
  rw [this, finsum_mem_coe_finset]

theorem series_iff (f : M0 → ℂ) (z : ℂ) (s : ℂ) :
    SeriesTo f (hq z) s ↔
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, f (Multiplicative.ofAdd k) * z ^ k)
        atTop (𝓝 s) := by
  have e : SeriesTo f (hq z) s ↔ Tendsto (fun n : ℕ => psum f (hq z) (Multiplicative.ofAdd n))
      atTop (𝓝 s) := Iff.rfl
  rw [e]
  simp only [psum_eq]
  exact tendsto_add_atTop_iff_nat (f := fun n : ℕ =>
    ∑ k ∈ Finset.range n, f (Multiplicative.ofAdd k) * z ^ k) 1

/-- Open sets of `Φ0` pulled back to the complex plane. -/
theorem open_pull (U : Set ↥Φ0) (hU : @IsOpen _ (ptTop Φ0) U) (φ : ↥Φ0) (hφ : φ ∈ U) :
    ∃ z : ℂ, 1 < ‖z‖ ∧ ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V, ∀ hw : 1 ≤ ‖w‖, (⟨hq w, hq_mem w hw⟩ : ↥Φ0) ∈ U := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  set ι : ℂ → (M0 → ℂ) := fun z m => z ^ (Multiplicative.toAdd m) with hι
  have hιc : Continuous ι := continuous_pi (fun m => continuous_pow _)
  set q : ℂ := (φ : M0 →* ℂ) (Multiplicative.ofAdd 1) with hqd
  have hq1 : 1 ≤ ‖q‖ := φ.2
  have hqW : ι q ∈ W := by
    have : ι q = fun m : M0 => (φ : M0 →* ℂ) m := by
      funext m
      conv_rhs => rw [hom_eq (φ : M0 →* ℂ)]
      rfl
    rw [this]; exact hφ
  have hcont : Continuous (fun s : ℝ => (s : ℂ) * q) := by fun_prop
  have hpre : IsOpen ((fun s : ℝ => (s : ℂ) * q) ⁻¹' (ι ⁻¹' W)) :=
    (hW.preimage hιc).preimage hcont
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hpre 1 (by simpa using hqW)
  refine ⟨((1 + ε / 2 : ℝ) : ℂ) * q, ?_, ι ⁻¹' W, hW.preimage hιc, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  · apply hεs
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_lt]; constructor <;> linarith
  · intro w hw hw1
    exact hw

/-- The coefficient function of the counterexample: `f(n) = 1/(n+1)^2`. -/
noncomputable def f0 : M0 → ℂ := fun m => (((Multiplicative.toAdd m + 1 : ℕ) : ℂ) ^ 2)⁻¹

theorem gfs : IsGFS Φ0 := by
  refine ⟨?_, ?_, ⟨hq 1, hq_mem 1 (by simp)⟩, ?_⟩
  · exact (wellFounded_lt : WellFounded (fun a b : ℕ => a < b))
  · intro a b
    exact (Set.finite_Icc (Multiplicative.toAdd a) (Multiplicative.toAdd b) : (Set.Icc _ _ : Set ℕ).Finite)
  · intro f U hU ⟨φ, hφ⟩ hall
    obtain ⟨z, hz, V, hV, hzV, hVU⟩ := open_pull U hU φ hφ
    have hV' : IsOpen (V ∩ {w : ℂ | 1 < ‖w‖}) := hV.inter (isOpen_lt continuous_const continuous_norm)
    have hc : (fun k : ℕ => f (Multiplicative.ofAdd k)) = 0 := by
      apply ident _ _ hV' z ⟨hzV, hz⟩ (by
        intro h0; rw [h0, norm_zero] at hz; linarith)
      rintro w ⟨hwV, hw⟩
      have := hall _ (hVU w hwV (le_of_lt hw))
      exact (series_iff f w 0).1 this
    funext m
    exact congrFun hc (Multiplicative.toAdd m)

theorem conv_one : SeriesTo f0 (hq 1) (∑' k : ℕ, (((k + 1 : ℕ) : ℂ) ^ 2)⁻¹) := by
  rw [series_iff]
  have hr : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hcs : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℂ) ^ 2)⁻¹) := by
    have := Complex.summable_ofReal.2 hr
    refine this.congr (fun k => ?_)
    push_cast; rfl
  have := hcs.hasSum.tendsto_sum_nat
  refine this.congr (fun n => Finset.sum_congr rfl (fun k _ => ?_))
  simp [f0]

theorem no_conv (z : ℂ) (hz : 1 < ‖z‖) (s : ℂ) : ¬ SeriesTo f0 (hq z) s := by
  intro h
  rw [series_iff] at h
  -- the terms tend to zero
  have hsucc := h.comp (tendsto_add_atTop_nat 1)
  have hdiff := hsucc.sub h
  rw [sub_self] at hdiff
  have hterm : Tendsto (fun n : ℕ => f0 (Multiplicative.ofAdd n) * z ^ n) atTop (𝓝 0) := by
    refine hdiff.congr (fun n => ?_)
    simp [Finset.sum_range_succ]
  have hnorm := hterm.norm
  rw [norm_zero] at hnorm
  have hgrow := tendsto_pow_const_div_const_pow_of_one_lt 2 hz
  have hprod := hnorm.mul hgrow
  rw [mul_zero] at hprod
  have hev := (tendsto_order.1 hprod).2 (1 / 4) (by norm_num)
  have hev2 := hev.and (eventually_ge_atTop 1)
  obtain ⟨n, hn, hn1⟩ := hev2.exists
  have hzn : 0 < ‖z‖ ^ n := pow_pos (by linarith) n
  have e : ‖f0 (Multiplicative.ofAdd n) * z ^ n‖ * ((n : ℝ) ^ 2 / ‖z‖ ^ n)
      = ((n : ℝ) / (n + 1)) ^ 2 := by
    simp only [f0, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, toAdd_ofAdd]
    push_cast
    field_simp
  rw [e] at hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : (1 : ℝ) / 2 ≤ (n : ℝ) / (n + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h3 : (1 : ℝ) / 4 ≤ ((n : ℝ) / (n + 1)) ^ 2 := by nlinarith
  linarith

end OMA.MO466095

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466095.main) := by
  intro h
  have hint : @interior _ (OMA.S_mo_466095.ptTop OMA.MO466095.Φ0)
      (OMA.S_mo_466095.convSet OMA.MO466095.Φ0 OMA.MO466095.f0) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro φ hφ
    obtain ⟨z, hz, V, hV, hzV, hVU⟩ := OMA.MO466095.open_pull _
      (@isOpen_interior _ (OMA.S_mo_466095.ptTop OMA.MO466095.Φ0) _) φ hφ
    have hmem := @interior_subset _ (OMA.S_mo_466095.ptTop OMA.MO466095.Φ0) _ _
      (hVU z hzV (le_of_lt hz))
    obtain ⟨s, hs⟩ := hmem
    exact OMA.MO466095.no_conv z hz s hs
  have hone : (⟨OMA.MO466095.hq 1, OMA.MO466095.hq_mem 1 (by simp)⟩ : ↥OMA.MO466095.Φ0) ∈
      OMA.S_mo_466095.convSet OMA.MO466095.Φ0 OMA.MO466095.f0 := ⟨_, OMA.MO466095.conv_one⟩
  rcases h OMA.MO466095.M0 OMA.MO466095.Φ0 OMA.MO466095.gfs OMA.MO466095.f0 hint with h1 | ⟨φ₀, h0, -⟩
  · rw [h1] at hone; exact hone
  · have hφ : (1 : ℝ) ≤ ‖(φ₀ : OMA.MO466095.M0 →* ℂ) (Multiplicative.ofAdd 1)‖ := φ₀.2
    rw [h0 (Multiplicative.ofAdd 1) (by decide), norm_zero] at hφ
    linarith
