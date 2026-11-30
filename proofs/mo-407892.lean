import OMAStatements.S_mo_407892
import Mathlib

namespace OMA.MO407892

abbrev H := lp (fun _ : ℕ => ℝ) 2

lemma summ_sq : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine h.congr ?_
  intro n
  simp

lemma memu : Memℓp (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine summ_sq.congr ?_
  intro n
  have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [Real.norm_eq_abs, abs_of_pos this]
  norm_num

noncomputable def u : H := ⟨fun n => 1 / ((n : ℝ) + 1), memu⟩

lemma u_apply (n : ℕ) : (u : ℕ → ℝ) n = 1 / ((n : ℝ) + 1) := rfl

noncomputable def bstd : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

noncomputable def erefl : HilbertBasis ℕ ℝ H :=
  HilbertBasis.ofRepr (Submodule.reflection (Submodule.span ℝ {u}))

lemma bstd_apply (n : ℕ) : bstd n = lp.single 2 n (1:ℝ) := by
  rw [← HilbertBasis.repr_symm_single]
  rfl

lemma erefl_apply (n : ℕ) :
    erefl n = Submodule.reflection (Submodule.span ℝ {u}) (lp.single 2 n (1:ℝ)) := by
  rw [← HilbertBasis.repr_symm_single]
  simp [erefl]

lemma inner_bstd (x : H) (n : ℕ) : inner ℝ x (bstd n) = (x : ℕ → ℝ) n := by
  rw [bstd_apply, lp.inner_single_right]
  simp

lemma inner_erefl (i j : ℕ) : inner ℝ (erefl i) (erefl j) = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp erefl.orthonormal) i j

lemma u_ne : u ≠ 0 := by
  intro h
  have := congrArg (fun f : H => (f : ℕ → ℝ) 0) h
  simp [u_apply] at this

/-- `c • u = erefl 0 + bstd 0` with `c ≠ 0`. -/
lemma key : ∃ c : ℝ, c ≠ 0 ∧ ∀ n : ℕ, c * (1 / ((n : ℝ) + 1)) =
    (erefl 0 : ℕ → ℝ) n + (lp.single 2 0 (1:ℝ) : H) n := by
  refine ⟨2 * (inner ℝ u (lp.single 2 0 (1:ℝ) : H) / ‖u‖ ^ 2), ?_, ?_⟩
  · have h1 : inner ℝ u (lp.single 2 0 (1:ℝ) : H) = 1 := by
      rw [lp.inner_single_right]; simp [u_apply]
    rw [h1]
    have : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr u_ne
    positivity
  · intro n
    rw [erefl_apply, Submodule.reflection_singleton_apply, two_smul]
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, u_apply, smul_eq_mul]
    simp only [RCLike.ofReal_real_eq_id, id]
    ring

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_407892.main) := by
  intro h
  obtain ⟨β, hβpos, hβsum, R, hR, hsub⟩ := h H erefl bstd (fun n => 1 / ((n : ℝ) + 1))
    (fun n => by positivity) summ_sq 1 one_pos
  have hmem : erefl 0 ∈ OMA.S_mo_407892.ellipsoid erefl (fun n => 1 / ((n : ℝ) + 1)) 1 := by
    have hz : ∀ n : ℕ, n ≠ 0 →
        (inner ℝ (erefl 0) (erefl n)) ^ 2 / (1 / ((n : ℝ) + 1)) ^ 2 = 0 := by
      intro n hn
      rw [inner_erefl, if_neg (Ne.symm hn)]
      simp
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => hz n (by simpa using hn)), ?_⟩
    rw [tsum_eq_single 0 hz, inner_erefl]
    simp
  obtain ⟨hs, -⟩ := hsub hmem
  simp only [inner_bstd] at hs
  obtain ⟨c, hc, hkey⟩ := key
  -- summability of the coordinates of `erefl 0`
  have h1 : Summable (fun n => |(erefl 0 : ℕ → ℝ) n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      ((hs.add hβsum).div_const 2)
    have hb := hβpos n
    set a := (erefl 0 : ℕ → ℝ) n
    have e1 : a ^ 2 / β n ^ 2 = (|a| / β n) ^ 2 := by rw [div_pow, sq_abs]
    have e2 : |a| = (|a| / β n) * β n := by field_simp
    rw [e1]
    nlinarith [sq_nonneg (|a| / β n - β n)]
  have h2 : Summable (fun n => |((lp.single 2 0 (1:ℝ) : H) : ℕ → ℝ) n|) := by
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    have : n ≠ 0 := by simpa using hn
    simp [lp.single_apply, this]
  have h3 : Summable (fun n : ℕ => c * (1 / ((n : ℝ) + 1))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (h1.add h2)
    rw [hkey n, Real.norm_eq_abs]
    exact abs_add_le _ _
  have h4 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    have := h3.mul_left c⁻¹
    refine this.congr (fun n => ?_)
    field_simp
  have h5 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine h4.congr (fun n => ?_)
    push_cast
    rfl
  exact Real.not_summable_one_div_natCast h5

end OMA.MO407892

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407892.main) :=
  OMA.MO407892.disproof_aux
