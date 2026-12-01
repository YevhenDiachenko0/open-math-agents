import OMAStatements.S_mo_82784
import Mathlib

namespace OMA.MO82784
open OMA.S_mo_82784

noncomputable def e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

lemma e_pos (n : ℕ) : 0 < e n := by unfold e; positivity

lemma e_le_half (n : ℕ) : e n ≤ 1 / 2 := by
  unfold e
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The points `0, e n, 1, 2, 3, ...` of the real line. -/
noncomputable def io (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => e n
  | (k + 2) => (k : ℝ) + 1

lemma io_step (n k : ℕ) : e n ≤ io n (k + 1) - io n k ∧ io n (k + 1) - io n k ≤ 1 := by
  have h1 := e_pos n
  have h2 := e_le_half n
  rcases k with _ | _ | k
  · simp only [io]; constructor <;> linarith
  · simp only [io]; constructor <;> norm_num <;> linarith
  · simp only [io]; push_cast; constructor <;> linarith

lemma io_strictMono (n : ℕ) : StrictMono (io n) :=
  strictMono_nat_of_lt_succ (fun k => by
    have := (io_step n k).1
    have := e_pos n
    linarith)

lemma io_gap_lt (n : ℕ) {x y : ℕ} (h : x < y) : e n ≤ io n y - io n x := by
  have h1 : io n (x + 1) ≤ io n y := (io_strictMono n).monotone (by omega)
  have := (io_step n x).1
  linarith

lemma io_gap (n : ℕ) {x y : ℕ} (h : x ≠ y) : e n ≤ |io n x - io n y| := by
  rcases lt_or_gt_of_ne h with h | h
  · have := io_gap_lt n h
    rw [abs_sub_comm]
    exact le_trans this (le_abs_self _)
  · have := io_gap_lt n h
    exact le_trans this (le_abs_self _)

lemma io_pred (n x : ℕ) :
    0 ≤ io n x - ((x - 1 : ℕ) : ℝ) ∧ io n x - ((x - 1 : ℕ) : ℝ) ≤ e n := by
  have h1 := e_pos n
  rcases x with _ | _ | k
  · simp only [io]; constructor <;> simp <;> linarith
  · simp only [io]; constructor <;> simp <;> linarith
  · have h : (k + 1 + 1 - 1 : ℕ) = k + 1 := by omega
    rw [h]
    simp only [io]; push_cast; constructor <;> linarith

lemma rad_le {X : Type} (d : X → X → ℝ) (hd : ∀ x y, 0 ≤ d x y) (x y : X) (h : y ≠ x) :
    rad d x ≤ d x y := by
  unfold rad
  apply csInf_le
  · exact ⟨0, fun r ⟨z, _, hz⟩ => le_trans (hd x z) hz⟩
  · exact ⟨y, h, le_refl _⟩

lemma le_rad {X : Type} (d : X → X → ℝ) (x y0 : X) (h0 : y0 ≠ x) (c : ℝ)
    (hc : ∀ y, y ≠ x → c ≤ d x y) : c ≤ rad d x := by
  unfold rad
  apply le_csInf
  · exact ⟨d x y0, y0, h0, le_refl _⟩
  · rintro r ⟨y, hy, hr⟩
    exact le_trans (hc y hy) hr

noncomputable def dn (n : ℕ) (x y : ℕ) : ℝ := |io n x - io n y|

noncomputable def dl (x y : ℕ) : ℝ := |(x : ℝ) - (y : ℝ)|

lemma dn_metric (n : ℕ) : IsMetric (dn n) := by
  refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
  unfold dn
  rw [abs_eq_zero, sub_eq_zero]
  exact (io_strictMono n).injective.eq_iff

lemma dl_metric : IsMetric dl := by
  refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
  unfold dl
  rw [abs_eq_zero, sub_eq_zero]
  exact Nat.cast_inj

lemma cast_pred (y : ℕ) : (y : ℝ) - 1 ≤ ((y - 1 : ℕ) : ℝ) := by
  rcases y with _ | y
  · simp
  · simp

lemma dn_lf (n : ℕ) : LocallyFinite (dn n) := by
  intro x r
  apply Set.Finite.subset (Set.finite_Iic (Nat.ceil (io n x + r + 1)))
  intro y hy
  simp only [Set.mem_ofPred_eq, dn] at hy
  simp only [Set.mem_Iic]
  have h1 := (io_pred n y).1
  have h2 := cast_pred y
  have h3 := abs_le.mp hy
  have h4 : (y : ℝ) ≤ io n x + r + 1 := by linarith [h3.1]
  exact Nat.cast_le.mp (le_trans h4 (Nat.le_ceil _))

lemma dl_lf : LocallyFinite dl := by
  intro x r
  apply Set.Finite.subset (Set.finite_Iic (Nat.ceil ((x : ℝ) + r)))
  intro y hy
  simp only [Set.mem_ofPred_eq, dl] at hy
  simp only [Set.mem_Iic]
  have h3 := abs_le.mp hy
  have h4 : (y : ℝ) ≤ (x : ℝ) + r := by linarith [h3.1]
  exact Nat.cast_le.mp (le_trans h4 (Nat.le_ceil _))

lemma gh : GHTendsto dn dl := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ⟨fun x y => y = x - 1, fun x => ⟨x - 1, rfl⟩, fun y => ⟨y + 1, by simp⟩, ?_⟩⟩
  rintro x y x' y' rfl rfl
  have he : e n ≤ ε := by
    unfold e
    rw [div_le_iff₀ (by positivity)]
    have h0 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1 : 1 / ε < N := hN
    rw [div_lt_iff₀ hε] at h1
    nlinarith [mul_le_mul_of_nonneg_right h0 hε.le]
  have a1 := io_pred n x
  have a2 := io_pred n x'
  unfold dn dl
  have h := abs_abs_sub_abs_le_abs_sub (io n x - io n x') (((x - 1 : ℕ) : ℝ) - ((x' - 1 : ℕ) : ℝ))
  refine le_trans h ?_
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

lemma dn_step (n : ℕ) (a b : ℕ) (h : a = b + 1 ∨ b = a + 1) : dn n a b ≤ 1 := by
  have h1 := e_pos n
  unfold dn
  rcases h with h | h
  · subst h
    have := io_step n b
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · subst h
    have := io_step n a
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma dn_conn (n : ℕ) : DeltaConnected (dn n) (1 - e n) := by
  have h1 := e_pos n
  have h2 := e_le_half n
  have hlo : ∀ x, e n ≤ rad (dn n) x := fun x =>
    le_rad (dn n) x (x + 1) (by omega) (e n) (fun y hy => io_gap n (Ne.symm hy))
  have hhi : ∀ x, rad (dn n) x ≤ 1 := fun x =>
    le_trans (rad_le (dn n) (fun _ _ => abs_nonneg _) x (x + 1) (by omega))
      (dn_step n _ _ (Or.inr rfl))
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro x y
    rw [abs_le]
    constructor <;> linarith [hlo x, hlo y, hhi x, hhi y]
  · intro δ' _ h
    have v2 : io n 2 = 1 := by simp [io]
    have v3 : io n 3 = 2 := by simp [io]; norm_num
    have v4 : io n 4 = 3 := by simp [io]; norm_num
    have h3 : 1 ≤ rad (dn n) 3 := by
      apply le_rad (dn n) 3 4 (by omega)
      intro y hy
      unfold dn
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have : io n y ≤ io n 2 := (io_strictMono n).monotone (by omega)
        exact le_trans (by linarith) (le_abs_self _)
      · have : io n 4 ≤ io n y := (io_strictMono n).monotone (by omega)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
    have h0 : rad (dn n) 0 ≤ e n := by
      have := rad_le (dn n) (fun _ _ => abs_nonneg _) 0 1 (by omega)
      refine le_trans this ?_
      unfold dn
      simp only [io]
      rw [abs_le]; constructor <;> linarith
    have := h 3 0
    have := le_abs_self (rad (dn n) 3 - rad (dn n) 0)
    linarith
  · intro x y
    by_cases hxy : x ≤ y
    · refine ⟨y - x, fun i => x + i, by simp, by simp; omega, ?_⟩
      intro i _
      have := dn_step n (x + (i + 1)) (x + i) (Or.inl (by omega))
      apply le_min <;> linarith [hlo (x + (i + 1)), hlo (x + i)]
    · refine ⟨x - y, fun i => x - i, by simp, by simp; omega, ?_⟩
      intro i hi
      have := dn_step n (x - (i + 1)) (x - i) (Or.inr (by omega))
      apply le_min <;> linarith [hlo (x - (i + 1)), hlo (x - i)]

lemma dl_chains (n : ℕ) : Chains dl (dn n) (1 - e n) := by
  have h1 := e_pos n
  have hlo : ∀ x, e n ≤ rad (dn n) x := fun x =>
    le_rad (dn n) x (x + 1) (by omega) (e n) (fun y hy => io_gap n (Ne.symm hy))
  intro x y
  by_cases hxy : x ≤ y
  · refine ⟨y - x, fun i => x + i, by simp, by simp; omega, ?_⟩
    intro i _
    have : dl (x + (i + 1)) (x + i) ≤ 1 := by
      unfold dl; push_cast; rw [abs_le]; constructor <;> linarith
    apply le_min <;> linarith [hlo (x + (i + 1)), hlo (x + i)]
  · refine ⟨x - y, fun i => x - i, by simp, by simp; omega, ?_⟩
    intro i hi
    have hk : x - i = x - (i + 1) + 1 := by omega
    have : dl (x - (i + 1)) (x - i) ≤ 1 := by
      rw [hk]; unfold dl; push_cast; rw [abs_le]; constructor <;> linarith
    apply le_min <;> linarith [hlo (x - (i + 1)), hlo (x - i)]

lemma rad_dl (x : ℕ) : rad dl x = 1 := by
  apply le_antisymm
  · have := rad_le dl (fun _ _ => abs_nonneg _) x (x + 1) (by omega)
    refine le_trans this ?_
    unfold dl
    push_cast
    rw [abs_le]; constructor <;> linarith
  · apply le_rad dl x (x + 1) (by omega)
    intro y hy
    unfold dl
    rcases lt_or_gt_of_ne hy with h | h
    · have : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)

end OMA.MO82784

open OMA.S_mo_82784 OMA.MO82784 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82784.main) := by
  intro h
  obtain ⟨δ, ht, hc⟩ := h ℕ dn dl (fun n => 1 - e n) dn_metric dl_metric dn_lf dl_lf dn_conn dl_chains gh
  obtain ⟨h0, -, hmin, -⟩ := hc
  have hδ : δ = 0 := le_antisymm (hmin 0 le_rfl (fun x y => by simp [rad_dl])) h0
  rw [hδ, Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1 / 2) (by norm_num)
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := e_le_half N
  have h3 := lt_of_le_of_lt (le_abs_self _) h1
  linarith
