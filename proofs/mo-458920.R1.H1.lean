import OMAReductions.R_mo_458920_R1
import Mathlib

/-! Proof of `OMA.R_mo_458920_R1.H1` (reduction by @bigdegenenergy): the regular `n`-gon
inscribed in the unit circle, with vertices at the parameters `i / n`, is a billiard orbit of
least period `n` in the unit disk. -/

namespace OMA.P_mo_458920_R1_H1

open Set Metric OMA.S_mo_458920
open scoped RealInnerProductSpace

/-- The point of the unit circle at angle `a`. -/
noncomputable def pt (a : ℝ) : Plane := WithLp.toLp 2 ![Real.cos a, Real.sin a]

/-- The unit tangent of the unit circle at angle `a`. -/
noncomputable def T (a : ℝ) : Plane := WithLp.toLp 2 ![-Real.sin a, Real.cos a]

theorem norm_T (a : ℝ) : ‖T a‖ = 1 := by
  simp [EuclideanSpace.norm_eq, T, Fin.sum_univ_two]

theorem norm_pt (a : ℝ) : ‖pt a‖ = 1 := by
  simp [EuclideanSpace.norm_eq, pt, Fin.sum_univ_two]

theorem inner_T (a b : ℝ) : ⟪T a, T b⟫ = Real.cos (a - b) := by
  simp [T, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

theorem sub_pt (φ δ : ℝ) : pt (φ + δ) - pt (φ - δ) = (2 * Real.sin δ) • T φ := by
  ext i
  fin_cases i <;> simp [pt, T, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

theorem dir_pt (φ δ : ℝ) (h : 0 < Real.sin δ) :
    direction (pt (φ - δ)) (pt (φ + δ)) = T φ := by
  unfold direction
  rw [sub_pt, norm_smul, norm_T, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith), smul_smul,
    inv_mul_cancel₀ (by linarith), one_smul]

theorem reflect_T (c θ δ : ℝ) (hc : c ≠ 0) :
    reflect (c • T θ) (T (θ - δ)) = T (θ + δ) := by
  have hn : ‖c • T θ‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, norm_T, mul_one, Real.norm_eq_abs, sq_abs]
  have hi : ⟪T (θ - δ), c • T θ⟫ = c * Real.cos δ := by
    rw [real_inner_smul_right, inner_T, show θ - δ - θ = -δ by ring, Real.cos_neg]
  unfold reflect
  rw [hn, hi, smul_smul]
  ext i
  fin_cases i <;> simp [T, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] <;>
    field_simp <;> ring

theorem hasDerivAt_γ (t : ℝ) :
    HasDerivAt (fun t : ℝ =>
      (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Plane))
      ((2 * Real.pi) • T (2 * Real.pi * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * t))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
    simpa using this
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
    simpa using this
  have hv : HasDerivAt (fun t : ℝ => ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
      ![-Real.sin (2 * Real.pi * t) * (2 * Real.pi), Real.cos (2 * Real.pi * t) * (2 * Real.pi)] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hv
  have hval : ((2 * Real.pi) • T (2 * Real.pi * t) : Plane) = WithLp.toLp 2
      ![-Real.sin (2 * Real.pi * t) * (2 * Real.pi), Real.cos (2 * Real.pi * t) * (2 * Real.pi)] := by
    rw [T, ← WithLp.toLp_smul]
    congr 1
    funext i
    fin_cases i <;> simp <;> ring
  rw [hval]
  exact this

theorem h1 : OMA.R_mo_458920_R1.H1 := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.pi / n := ⟨_, rfl⟩
  have hδpos : 0 < δ := hδ ▸ div_pos Real.pi_pos hn0
  have hδlt : δ < Real.pi := hδ ▸ div_lt_self Real.pi_pos hn1
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos hδlt
  have e0 : ∀ i : ℕ, pt (2 * Real.pi * ((i : ℝ) / n)) =
      pt ((2 * Real.pi * ((i : ℝ) / n) + δ) - δ) := fun i => by congr 1; ring
  have e1 : ∀ i : ℕ, pt (2 * Real.pi * (((i + 1 : ℕ) : ℝ) / n)) =
      pt ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ) := fun i => by
    congr 1; rw [hδ]; push_cast; field_simp; ring
  have e1' : ∀ i : ℕ, pt (2 * Real.pi * (((i + 1 : ℕ) : ℝ) / n)) =
      pt ((2 * Real.pi * ((i : ℝ) / n) + δ + 2 * δ) - δ) := fun i => by
    rw [e1]; congr 1; ring
  have e2 : ∀ i : ℕ, pt (2 * Real.pi * (((i + 2 : ℕ) : ℝ) / n)) =
      pt ((2 * Real.pi * ((i : ℝ) / n) + δ + 2 * δ) + δ) := fun i => by
    congr 1; rw [hδ]; push_cast; field_simp; ring
  have ed : ∀ i : ℕ, deriv (fun t : ℝ =>
      (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Plane))
      (((i + 1 : ℕ) : ℝ) / n) = (2 * Real.pi) • T ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ) := by
    intro i
    rw [(hasDerivAt_γ _).deriv]
    congr 2
    rw [hδ]; push_cast; field_simp; ring
  have hne : ∀ φ : ℝ, pt (φ - δ) ≠ pt (φ + δ) := by
    intro φ h
    have := sub_pt φ δ
    rw [h, sub_self] at this
    have := congrArg norm this
    rw [norm_zero, norm_smul, norm_T, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    linarith
  refine ⟨fun i => pt (2 * Real.pi * ((i : ℝ) / n)), fun i => (i : ℝ) / n, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.cast_add]
    rw [show 2 * Real.pi * (((i : ℝ) + n) / n) = 2 * Real.pi * ((i : ℝ) / n) + 2 * Real.pi by
      rw [add_div, div_self hn0.ne']; ring]
    simp only [pt, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro i
    have h := hne (2 * Real.pi * ((i : ℝ) / n) + δ)
    rw [← e0, ← e1] at h
    refine ⟨rfl, h, ?_⟩
    apply openSegment_subset_ball_of_ne _ _ h
    · simp [norm_pt]
    · simp [norm_pt]
  · intro i
    dsimp only
    have dA : direction (pt (2 * Real.pi * ((i : ℝ) / n))) (pt (2 * Real.pi * (((i + 1 : ℕ) : ℝ) / n)))
        = T (2 * Real.pi * ((i : ℝ) / n) + δ) := by rw [e0 i, e1 i, dir_pt _ _ hsδ]
    have dB : direction (pt (2 * Real.pi * (((i + 1 : ℕ) : ℝ) / n)))
        (pt (2 * Real.pi * (((i + 2 : ℕ) : ℝ) / n)))
        = T (2 * Real.pi * ((i : ℝ) / n) + δ + 2 * δ) := by rw [e1' i, e2 i, dir_pt _ _ hsδ]
    rw [ed i, dA, dB]
    refine ⟨?_, ?_⟩
    · intro c h
      have h0 := congrArg (fun v : Plane => v 0) h
      have h1 := congrArg (fun v : Plane => v 1) h
      simp [T] at h0 h1
      have hs : Real.sin δ = Real.sin ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ) *
          Real.cos (2 * Real.pi * ((i : ℝ) / n) + δ) -
          Real.cos ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ) *
          Real.sin (2 * Real.pi * ((i : ℝ) / n) + δ) := by
        rw [← Real.sin_sub]; ring_nf
      have : Real.sin δ = 0 := by
        rw [hs]
        first
        | linear_combination (Real.sin ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ)) * h1 +
            (Real.cos ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ)) * h0
        | linear_combination (Real.sin ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ)) * h1 -
            (Real.cos ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ)) * h0
        | nlinarith
      linarith
    · have := reflect_T (2 * Real.pi) ((2 * Real.pi * ((i : ℝ) / n) + δ) + δ) δ
        (by positivity)
      rw [show (2 * Real.pi * ((i : ℝ) / n) + δ) + δ - δ = 2 * Real.pi * ((i : ℝ) / n) + δ by ring,
        show (2 * Real.pi * ((i : ℝ) / n) + δ) + δ + δ = 2 * Real.pi * ((i : ℝ) / n) + δ + 2 * δ by
          ring] at this
      exact this.symm
  · intro k hk0 hkn ⟨hx, _⟩
    have h0 := congrArg (fun v : Plane => v 0) hx
    simp [pt] at h0
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h0
    have h2 : (m : ℝ) = k / n := by
      have hp : (2 * Real.pi) ≠ 0 := by positivity
      apply mul_right_cancel₀ hp
      rw [hm]; ring
    have h3 : (0 : ℝ) < m := by
      rw [h2]; have : (0 : ℝ) < k := by exact_mod_cast hk0
      positivity
    have h4 : (m : ℝ) < 1 := by
      rw [h2, div_lt_one hn0]; exact_mod_cast hkn
    have h5 : (0 : ℤ) < m := by exact_mod_cast h3
    have h6 : (1 : ℝ) ≤ m := by exact_mod_cast h5
    linarith

end OMA.P_mo_458920_R1_H1

theorem OMA.solution : OMA.R_mo_458920_R1.H1 := OMA.P_mo_458920_R1_H1.h1
