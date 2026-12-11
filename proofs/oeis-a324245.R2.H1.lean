import OMAReductions.R_oeis_a324245_R2

/-! oeis-a324245.R2.H1: write `n = 64 q + r`. For each of the 52 admissible residues `r` the
first (at most four) steps of `a` follow a branch fixed by `r`, each step mapping one linear
function of `q` to another, and the last value is below `64 q + r`. -/

namespace OMA.P_oeis_a324245_R2_H1

open OMA.S_oeis_a324245

theorem s0 (q : ℕ) (hq : 0 < 64 * q + 0) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 0) < 64 * q + 0 := by
  have e1 : a (64 * q + 0) = 48 * q + 0 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s1 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 1) < 64 * q + 1 := by
  have e1 : a (64 * q + 1) = 96 * q + 2 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 2) = 24 * q + 0 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s2 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 2) < 64 * q + 2 := by
  have e1 : a (64 * q + 2) = 16 * q + 0 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s3 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 3) < 64 * q + 3 := by
  have e1 : a (64 * q + 3) = 96 * q + 5 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 5) = 144 * q + 8 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 8) = 108 * q + 6 := by unfold a; split_ifs <;> omega
  have e4 : a (108 * q + 6) = 27 * q + 1 := by unfold a; split_ifs <;> omega
  refine ⟨4, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3, e4]
  omega

theorem s4 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 4) < 64 * q + 4 := by
  have e1 : a (64 * q + 4) = 48 * q + 3 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s5 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 5) < 64 * q + 5 := by
  have e1 : a (64 * q + 5) = 96 * q + 8 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 8) = 72 * q + 6 := by unfold a; split_ifs <;> omega
  have e3 : a (72 * q + 6) = 18 * q + 1 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s6 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 6) < 64 * q + 6 := by
  have e1 : a (64 * q + 6) = 16 * q + 1 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s7 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 7) < 64 * q + 7 := by
  have e1 : a (64 * q + 7) = 96 * q + 11 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 11) = 144 * q + 17 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 17) = 216 * q + 26 := by unfold a; split_ifs <;> omega
  have e4 : a (216 * q + 26) = 54 * q + 6 := by unfold a; split_ifs <;> omega
  refine ⟨4, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3, e4]
  omega

theorem s8 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 8) < 64 * q + 8 := by
  have e1 : a (64 * q + 8) = 48 * q + 6 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s9 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 9) < 64 * q + 9 := by
  have e1 : a (64 * q + 9) = 96 * q + 14 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 14) = 24 * q + 3 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s10 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 10) < 64 * q + 10 := by
  have e1 : a (64 * q + 10) = 16 * q + 2 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s11 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 11) < 64 * q + 11 := by
  have e1 : a (64 * q + 11) = 96 * q + 17 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 17) = 144 * q + 26 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 26) = 36 * q + 6 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s12 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 12) < 64 * q + 12 := by
  have e1 : a (64 * q + 12) = 48 * q + 9 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s14 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 14) < 64 * q + 14 := by
  have e1 : a (64 * q + 14) = 16 * q + 3 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s16 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 16) < 64 * q + 16 := by
  have e1 : a (64 * q + 16) = 48 * q + 12 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s17 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 17) < 64 * q + 17 := by
  have e1 : a (64 * q + 17) = 96 * q + 26 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 26) = 24 * q + 6 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s18 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 18) < 64 * q + 18 := by
  have e1 : a (64 * q + 18) = 16 * q + 4 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s20 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 20) < 64 * q + 20 := by
  have e1 : a (64 * q + 20) = 48 * q + 15 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s21 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 21) < 64 * q + 21 := by
  have e1 : a (64 * q + 21) = 96 * q + 32 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 32) = 72 * q + 24 := by unfold a; split_ifs <;> omega
  have e3 : a (72 * q + 24) = 54 * q + 18 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s22 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 22) < 64 * q + 22 := by
  have e1 : a (64 * q + 22) = 16 * q + 5 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s24 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 24) < 64 * q + 24 := by
  have e1 : a (64 * q + 24) = 48 * q + 18 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s25 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 25) < 64 * q + 25 := by
  have e1 : a (64 * q + 25) = 96 * q + 38 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 38) = 24 * q + 9 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s26 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 26) < 64 * q + 26 := by
  have e1 : a (64 * q + 26) = 16 * q + 6 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s27 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 27) < 64 * q + 27 := by
  have e1 : a (64 * q + 27) = 96 * q + 41 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 41) = 144 * q + 62 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 62) = 36 * q + 15 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s28 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 28) < 64 * q + 28 := by
  have e1 : a (64 * q + 28) = 48 * q + 21 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s29 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 29) < 64 * q + 29 := by
  have e1 : a (64 * q + 29) = 96 * q + 44 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 44) = 72 * q + 33 := by unfold a; split_ifs <;> omega
  have e3 : a (72 * q + 33) = 108 * q + 50 := by unfold a; split_ifs <;> omega
  have e4 : a (108 * q + 50) = 27 * q + 12 := by unfold a; split_ifs <;> omega
  refine ⟨4, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3, e4]
  omega

theorem s30 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 30) < 64 * q + 30 := by
  have e1 : a (64 * q + 30) = 16 * q + 7 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s32 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 32) < 64 * q + 32 := by
  have e1 : a (64 * q + 32) = 48 * q + 24 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s33 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 33) < 64 * q + 33 := by
  have e1 : a (64 * q + 33) = 96 * q + 50 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 50) = 24 * q + 12 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s34 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 34) < 64 * q + 34 := by
  have e1 : a (64 * q + 34) = 16 * q + 8 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s36 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 36) < 64 * q + 36 := by
  have e1 : a (64 * q + 36) = 48 * q + 27 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s37 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 37) < 64 * q + 37 := by
  have e1 : a (64 * q + 37) = 96 * q + 56 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 56) = 72 * q + 42 := by unfold a; split_ifs <;> omega
  have e3 : a (72 * q + 42) = 18 * q + 10 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s38 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 38) < 64 * q + 38 := by
  have e1 : a (64 * q + 38) = 16 * q + 9 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s39 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 39) < 64 * q + 39 := by
  have e1 : a (64 * q + 39) = 96 * q + 59 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 59) = 144 * q + 89 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 89) = 216 * q + 134 := by unfold a; split_ifs <;> omega
  have e4 : a (216 * q + 134) = 54 * q + 33 := by unfold a; split_ifs <;> omega
  refine ⟨4, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3, e4]
  omega

theorem s40 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 40) < 64 * q + 40 := by
  have e1 : a (64 * q + 40) = 48 * q + 30 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s41 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 41) < 64 * q + 41 := by
  have e1 : a (64 * q + 41) = 96 * q + 62 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 62) = 24 * q + 15 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s42 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 42) < 64 * q + 42 := by
  have e1 : a (64 * q + 42) = 16 * q + 10 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s43 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 43) < 64 * q + 43 := by
  have e1 : a (64 * q + 43) = 96 * q + 65 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 65) = 144 * q + 98 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 98) = 36 * q + 24 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s44 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 44) < 64 * q + 44 := by
  have e1 : a (64 * q + 44) = 48 * q + 33 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s46 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 46) < 64 * q + 46 := by
  have e1 : a (64 * q + 46) = 16 * q + 11 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s48 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 48) < 64 * q + 48 := by
  have e1 : a (64 * q + 48) = 48 * q + 36 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s49 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 49) < 64 * q + 49 := by
  have e1 : a (64 * q + 49) = 96 * q + 74 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 74) = 24 * q + 18 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s50 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 50) < 64 * q + 50 := by
  have e1 : a (64 * q + 50) = 16 * q + 12 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s52 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 52) < 64 * q + 52 := by
  have e1 : a (64 * q + 52) = 48 * q + 39 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s53 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 53) < 64 * q + 53 := by
  have e1 : a (64 * q + 53) = 96 * q + 80 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 80) = 72 * q + 60 := by unfold a; split_ifs <;> omega
  have e3 : a (72 * q + 60) = 54 * q + 45 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s54 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 54) < 64 * q + 54 := by
  have e1 : a (64 * q + 54) = 16 * q + 13 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s56 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 56) < 64 * q + 56 := by
  have e1 : a (64 * q + 56) = 48 * q + 42 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s57 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 57) < 64 * q + 57 := by
  have e1 : a (64 * q + 57) = 96 * q + 86 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 86) = 24 * q + 21 := by unfold a; split_ifs <;> omega
  refine ⟨2, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2]
  omega

theorem s58 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 58) < 64 * q + 58 := by
  have e1 : a (64 * q + 58) = 16 * q + 14 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s59 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 59) < 64 * q + 59 := by
  have e1 : a (64 * q + 59) = 96 * q + 89 := by unfold a; split_ifs <;> omega
  have e2 : a (96 * q + 89) = 144 * q + 134 := by unfold a; split_ifs <;> omega
  have e3 : a (144 * q + 134) = 36 * q + 33 := by unfold a; split_ifs <;> omega
  refine ⟨3, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1, e2, e3]
  omega

theorem s60 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 60) < 64 * q + 60 := by
  have e1 : a (64 * q + 60) = 48 * q + 45 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

theorem s62 (q : ℕ) : ∃ j : ℕ, j ≤ 4 ∧ a^[j] (64 * q + 62) < 64 * q + 62 := by
  have e1 : a (64 * q + 62) = 16 * q + 15 := by unfold a; split_ifs <;> omega
  refine ⟨1, by norm_num, ?_⟩
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq]
  rw [e1]
  omega

end OMA.P_oeis_a324245_R2_H1

open OMA.S_oeis_a324245 OMA.P_oeis_a324245_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a324245_R2.H1 := by
  intro n hn hmem
  obtain ⟨q, r, hr64, rfl⟩ : ∃ q r, r < 64 ∧ n = 64 * q + r :=
    ⟨n / 64, n % 64, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 64).symm⟩
  have hr : r ∉ ([13, 15, 19, 23, 31, 35, 45, 47, 51, 55, 61, 63] : List ℕ) := by
    rwa [show (64 * q + r) % 64 = r by omega] at hmem
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 39 ∨ r = 40 ∨ r = 41 ∨ r = 42 ∨ r = 43 ∨ r = 44 ∨ r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 ∨ r = 54 ∨ r = 55 ∨ r = 56 ∨ r = 57 ∨ r = 58 ∨ r = 59 ∨ r = 60 ∨ r = 61 ∨ r = 62 ∨ r = 63 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s0 q hn
  · exact s1 q
  · exact s2 q
  · exact s3 q
  · exact s4 q
  · exact s5 q
  · exact s6 q
  · exact s7 q
  · exact s8 q
  · exact s9 q
  · exact s10 q
  · exact s11 q
  · exact s12 q
  · exact (hr (by decide)).elim
  · exact s14 q
  · exact (hr (by decide)).elim
  · exact s16 q
  · exact s17 q
  · exact s18 q
  · exact (hr (by decide)).elim
  · exact s20 q
  · exact s21 q
  · exact s22 q
  · exact (hr (by decide)).elim
  · exact s24 q
  · exact s25 q
  · exact s26 q
  · exact s27 q
  · exact s28 q
  · exact s29 q
  · exact s30 q
  · exact (hr (by decide)).elim
  · exact s32 q
  · exact s33 q
  · exact s34 q
  · exact (hr (by decide)).elim
  · exact s36 q
  · exact s37 q
  · exact s38 q
  · exact s39 q
  · exact s40 q
  · exact s41 q
  · exact s42 q
  · exact s43 q
  · exact s44 q
  · exact (hr (by decide)).elim
  · exact s46 q
  · exact (hr (by decide)).elim
  · exact s48 q
  · exact s49 q
  · exact s50 q
  · exact (hr (by decide)).elim
  · exact s52 q
  · exact s53 q
  · exact s54 q
  · exact (hr (by decide)).elim
  · exact s56 q
  · exact s57 q
  · exact s58 q
  · exact s59 q
  · exact s60 q
  · exact (hr (by decide)).elim
  · exact s62 q
  · exact (hr (by decide)).elim
