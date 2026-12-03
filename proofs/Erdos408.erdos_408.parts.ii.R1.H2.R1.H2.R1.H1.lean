import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos408.erdos_408.parts.ii.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos408.erdos_408.parts.ii.R1.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0

/-!
From the discrete bound `V n * (log log n) ^ 5 ≤ M * log n` for `n ≥ N ≥ 16` we get the real-variable
bound with `B = 32 * M`: for `x ≥ N` put `n = ⌊x⌋₊ ≥ 16`; then `log n ≤ log x`, and `x < n + 1 ≤ n ^ 2`
gives `log log x ≤ log 2 + log log n ≤ 2 * log log n`, so `(log log x) ^ 5 ≤ 32 * (log log n) ^ 5`.
-/

namespace OMA.Erdos408Step

open Real

lemma aux (V : ℝ) (M n : ℕ) (x : ℝ) (h16 : 16 ≤ n) (hn : n = ⌊x⌋₊) (hx0 : 0 ≤ x)
    (key : V * Real.log (Real.log (n : ℝ)) ^ 5 ≤ (M : ℝ) * Real.log (n : ℝ)) :
    V ≤ (32 * (M : ℝ)) * Real.log x / Real.log (Real.log x) ^ 5 := by
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
  have hnx : (n : ℝ) ≤ x := by rw [hn]; exact Nat.floor_le hx0
  have hxn : x < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one x
  have hnpos : (0 : ℝ) < n := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  -- log n ≥ 2
  have he2 : Real.exp 2 < 16 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hlogn2 : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; linarith
  have hlognx : Real.log n ≤ Real.log x := Real.log_le_log hnpos hnx
  have hlogx2 : 2 ≤ Real.log x := le_trans hlogn2 hlognx
  -- log x ≤ 2 log n
  have hsq : x ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogx_le : Real.log x ≤ 2 * Real.log n := by
    have := Real.log_le_log hxpos hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlln_pos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hll2 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn2
  have hllx_le : Real.log (Real.log x) ≤ 2 * Real.log (Real.log n) := by
    have h1 : Real.log (Real.log x) ≤ Real.log (2 * Real.log n) :=
      Real.log_le_log (by linarith) hlogx_le
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith
  have hpow : Real.log (Real.log x) ^ 5 ≤ 32 * Real.log (Real.log n) ^ 5 := by
    have h := pow_le_pow_left₀ hllx_pos.le hllx_le 5
    calc Real.log (Real.log x) ^ 5 ≤ (2 * Real.log (Real.log n)) ^ 5 := h
      _ = 32 * Real.log (Real.log n) ^ 5 := by ring
  have hA : 0 < Real.log (Real.log n) ^ 5 := pow_pos hlln_pos 5
  have hB : 0 < Real.log (Real.log x) ^ 5 := pow_pos hllx_pos 5
  have hV : V ≤ (M : ℝ) * Real.log n / Real.log (Real.log n) ^ 5 := by
    rw [le_div_iff₀ hA]; exact key
  refine le_trans hV ?_
  rw [div_le_div_iff₀ hA hB]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hln0 : 0 ≤ Real.log n := by linarith
  calc (M : ℝ) * Real.log n * Real.log (Real.log x) ^ 5
      ≤ (M : ℝ) * Real.log x * (32 * Real.log (Real.log n) ^ 5) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlognx hM) hpow hB.le
        exact mul_nonneg hM (by linarith)
    _ = 32 * (M : ℝ) * Real.log x * Real.log (Real.log n) ^ 5 := by ring

end OMA.Erdos408Step

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h
  dsimp only at h ⊢
  obtain ⟨M, N, hN, hb⟩ := h
  refine ⟨32 * (M : ℝ), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg N) hx
  have hn : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have key := hb ⌊x⌋₊ hn
  exact OMA.Erdos408Step.aux _ M ⌊x⌋₊ x (le_trans hN hn) rfl hx0 key
