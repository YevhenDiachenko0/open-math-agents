import OMAStatements.S_mo_153191
import Mathlib

namespace OMA.MO153191

open Filter Topology

abbrev L1 : Type := lp (fun _ : ℕ => ℝ) 1

/-- Partial sums, as continuous linear functionals on `ℓ¹`. -/
noncomputable def P (k : ℕ) : L1 →L[ℝ] ℝ :=
  ∑ i ∈ Finset.range (k + 1), lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i

lemma P_apply (k : ℕ) (f : L1) : P k f = ∑ i ∈ Finset.range (k + 1), f i := by
  rw [P, sum_apply]
  rfl

lemma coord_zero (f : L1) : f 0 = P 0 f := by
  simp [P_apply]

lemma coord_succ (f : L1) (k : ℕ) : f (k + 1) = P (k + 1) f - P k f := by
  rw [P_apply, P_apply, Finset.sum_range_succ _ (k + 1)]
  ring

lemma sum_abs_le (f : L1) (s : Finset ℕ) : ∑ i ∈ s, |f i| ≤ ‖f‖ := by
  have h := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) f s
  simpa using h

lemma abs_P_le (k : ℕ) (f : L1) : |P k f| ≤ ‖f‖ := by
  rw [P_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_le f _)

noncomputable def D (a : ℕ) : L1 := lp.single 1 a (1 : ℝ)

lemma P_D (k a : ℕ) : P k (D a) = if a ≤ k then 1 else 0 := by
  rw [P_apply]
  simp only [D, lp.single_apply, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

lemma norm_D (a : ℕ) : ‖D a‖ = 1 := by
  rw [D, lp.norm_single (by norm_num)]
  simp

def K : Set L1 := {f | ∀ k, 0 ≤ P k f}

noncomputable def c (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma c_pos (j : ℕ) : 0 < c j := by
  unfold c; positivity

lemma c_anti {j j' : ℕ} (h : j ≤ j') : c j' ≤ c j := by
  unfold c
  apply one_div_le_one_div_of_le (by positivity)
  have : (j : ℝ) ≤ j' := by exact_mod_cast h
  linarith

noncomputable def z (j i : ℕ) : L1 :=
  if i < j then c j • (D (2 * i) - D (2 * i + 1)) else c j • D (2 * j)

lemma P_z (k j i : ℕ) : P k (z j i) =
    if i < j then (if k = 2 * i then c j else 0) else (if 2 * j ≤ k then c j else 0) := by
  unfold z
  by_cases h : i < j
  · rw [if_pos h, if_pos h, map_smul, map_sub, P_D, P_D, smul_eq_mul]
    split_ifs <;> first | (exfalso; omega) | simp
  · rw [if_neg h, if_neg h, map_smul, P_D, smul_eq_mul]
    split_ifs <;> simp

noncomputable def s (j : ℕ) : L1 :=
  c j • (∑ i ∈ Finset.range j, (D (2 * i) - D (2 * i + 1)) + D (2 * j))

lemma P_aux (k j : ℕ) :
    P k (∑ i ∈ Finset.range j, (D (2 * i) - D (2 * i + 1)) + D (2 * j)) =
      if (2 * j ≤ k ∨ k % 2 = 0) then 1 else 0 := by
  induction j with
  | zero => simp [P_D]
  | succ j ih =>
    have e : ∑ i ∈ Finset.range (j + 1), (D (2 * i) - D (2 * i + 1)) + D (2 * (j + 1)) =
        (∑ i ∈ Finset.range j, (D (2 * i) - D (2 * i + 1)) + D (2 * j)) - D (2 * j + 1)
          + D (2 * (j + 1)) := by
      rw [Finset.sum_range_succ]; abel
    rw [e, map_add, map_sub, ih, P_D, P_D]
    split_ifs <;> first | (exfalso; omega) | norm_num

lemma P_s (k j : ℕ) : P k (s j) = if (2 * j ≤ k ∨ k % 2 = 0) then c j else 0 := by
  rw [s, map_smul, P_aux, smul_eq_mul]
  split_ifs <;> simp

lemma norm_s_ge (j : ℕ) : 1 ≤ ‖s j‖ := by
  have h := sum_abs_le (s j) (Finset.range (2 * j + 1))
  have hc := c_pos j
  have h1 : ∀ i ∈ Finset.range (2 * j + 1), |s j i| = c j := by
    intro i hi
    rw [Finset.mem_range] at hi
    cases i with
    | zero => rw [coord_zero, P_s, if_pos (Or.inr rfl), abs_of_pos hc]
    | succ m =>
      rw [coord_succ, P_s, P_s]
      split_ifs <;> first | (exfalso; omega) | simp [abs_of_pos hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have h2 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) * c j := by
    unfold c
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  linarith

lemma norm_z_le (j i : ℕ) : ‖z j i‖ ≤ 2 * c j := by
  have hc := c_pos j
  unfold z
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have : ‖D (2 * i) - D (2 * i + 1)‖ ≤ 2 := by
      have := norm_sub_le (D (2 * i)) (D (2 * i + 1))
      rw [norm_D, norm_D] at this
      linarith
    nlinarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_D]
    linarith

lemma s_mem (j : ℕ) : s j ∈ K := by
  intro k
  rw [P_s]
  split_ifs
  · exact (c_pos j).le
  · exact le_rfl

structure Idx where
  j : ℕ
  i : ℕ

instance : Preorder Idx := Preorder.lift Idx.j

lemma Idx.le_iff {a b : Idx} : a ≤ b ↔ a.j ≤ b.j := Iff.rfl

instance : IsDirected Idx (· ≤ ·) :=
  ⟨fun a b => ⟨⟨max a.j b.j, 0⟩, Idx.le_iff.2 (le_max_left _ _), Idx.le_iff.2 (le_max_right _ _)⟩⟩

instance : Nonempty Idx := ⟨⟨0, 0⟩⟩

end OMA.MO153191

open OMA.MO153191 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_153191.main := by
  refine ⟨L1, inferInstance, inferInstance, inferInstance, K, ?_, ?_, ?_, ?_, ?_, ?_,
    Idx, inferInstance, inferInstance, inferInstance, fun α => z α.j α.i, fun _ => 0,
    fun α => s α.j, 0, ?_, ?_, ?_, ?_⟩
  · -- closed
    have : K = ⋂ k, (P k) ⁻¹' Set.Ici 0 := by
      ext f; simp [K]
    rw [this]
    exact isClosed_iInter fun k => isClosed_Ici.preimage (P k).continuous
  · intro x hx y hy k
    rw [map_add]
    exact add_nonneg (hx k) (hy k)
  · intro a ha x hx k
    rw [map_smul]
    exact mul_nonneg ha (hx k)
  · intro x hx hnx
    have h0 : ∀ k, P k x = 0 := fun k =>
      le_antisymm (by have := hnx k; rw [map_neg] at this; linarith) (hx k)
    have hx0 : ∀ i, x i = 0 := by
      intro i
      cases i with
      | zero => rw [coord_zero, h0]
      | succ m => rw [coord_succ, h0, h0, sub_zero]
    exact lp.ext (funext fun i => by rw [hx0 i]; simp)
  · refine ⟨D 0, mem_interior.2 ⟨Metric.ball (D 0) (1 / 2), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro f hf k
    have h1 : P k f = P k (D 0) + P k (f - D 0) := by
      rw [← map_add]; congr 1; abel
    have h2 := abs_P_le k (f - D 0)
    have h3 : ‖f - D 0‖ < 1 / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hf
    rw [h1, P_D, if_pos (Nat.zero_le k)]
    have := neg_abs_le (P k (f - D 0))
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨j, hj⟩ := exists_nat_gt C
    have hdiff : c j • D 0 - s j ∈ K := by
      intro k
      rw [map_sub, map_smul, P_D, P_s, if_pos (Nat.zero_le k), smul_eq_mul]
      split_ifs <;> simp [(c_pos j).le]
    have h := hC (s j) (c j • D 0) (s_mem j) hdiff
    rw [norm_smul, norm_D, Real.norm_eq_abs, abs_of_pos (c_pos j), mul_one] at h
    have h1 := norm_s_ge j
    have h2 : C * c j < 1 := by
      unfold c
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    filter_upwards [Filter.mem_atTop (⟨N, 0⟩ : Idx)] with β hβ
    have hβ' : N ≤ β.j := hβ
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_z_le _ _) ?_
    have h1 : (N : ℝ) ≤ β.j := by exact_mod_cast hβ'
    rw [div_lt_iff₀ hε] at hN
    unfold c
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · intro α
    refine ⟨?_, ?_⟩
    · rintro a ⟨β, hβ, rfl⟩
      rw [sub_zero]
      intro k
      rw [P_z]
      split_ifs <;> first | exact (c_pos _).le | exact le_rfl
    · intro u hu k
      rw [zero_sub, map_neg]
      obtain ⟨m, hm1, hm2⟩ : ∃ m, α.j ≤ m ∧ k + 1 ≤ m :=
        ⟨max α.j (k + 1), le_max_left _ _, le_max_right _ _⟩
      have h := hu (z m m) ⟨⟨m, m⟩, Idx.le_iff.2 hm1, rfl⟩ k
      rw [map_sub, P_z, if_neg (lt_irrefl _), if_neg (by omega)] at h
      linarith
  · intro α
    refine ⟨?_, ?_⟩
    · rintro a ⟨β, hβ, rfl⟩ k
      have hβ' : α.j ≤ β.j := hβ
      have hc := c_anti hβ'
      have h1 := c_pos α.j
      have h2 := c_pos β.j
      rw [map_sub, P_s, P_z]
      split_ifs <;> first | linarith | (exfalso; omega)
    · intro u hu k
      rw [map_sub, P_s]
      by_cases hk : 2 * α.j ≤ k ∨ k % 2 = 0
      · rw [if_pos hk]
        rcases Nat.lt_or_ge k (2 * α.j) with hlt | hge
        · have h := hu (z α.j (k / 2)) ⟨⟨α.j, k / 2⟩, Idx.le_iff.2 le_rfl, rfl⟩ k
          rw [map_sub, P_z, if_pos (by omega), if_pos (by omega)] at h
          linarith
        · have h := hu (z α.j α.j) ⟨⟨α.j, α.j⟩, Idx.le_iff.2 le_rfl, rfl⟩ k
          rw [map_sub, P_z, if_neg (lt_irrefl _), if_pos hge] at h
          linarith
      · rw [if_neg hk]
        have h := hu (z α.j α.j) ⟨⟨α.j, α.j⟩, Idx.le_iff.2 le_rfl, rfl⟩ k
        rw [map_sub, P_z, if_neg (lt_irrefl _), if_neg (by omega)] at h
        linarith
  · rintro ⟨_, hp⟩
    have h := (Metric.tendsto_nhds.1 hp) 1 one_pos
    obtain ⟨β, hβ⟩ := h.exists
    rw [dist_zero_right] at hβ
    linarith [norm_s_ge β.j]
