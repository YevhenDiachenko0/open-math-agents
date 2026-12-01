import OMAStatements.S_mo_290425
import Mathlib

namespace OMA.MO290425

open MeasureTheory Filter Topology OMA.S_mo_290425

theorem baire : BaireSpace C(ℕ → Bool, X) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

theorem prob : IsProbabilityMeasure cantorMeasure := by
  unfold cantorMeasure
  infer_instance

/-- Maps whose `n`-th coordinate is constant. -/
def U (n : ℕ) : Set C(ℕ → Bool, X) := {f | ∃ c : ZMod (2 ^ n), ∀ t, f t n = c}

theorem U_open (n : ℕ) : IsOpen (U n) := by
  have h : U n = ⋃ c : ZMod (2 ^ n),
      {f : C(ℕ → Bool, X) | Set.MapsTo f Set.univ {y : X | y n = c}} := by
    ext f
    simp [U, Set.MapsTo]
  rw [h]
  refine isOpen_iUnion fun c => ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ?_
  have hc : Continuous fun y : X => y n := continuous_apply n
  exact (isOpen_discrete ({c} : Set (ZMod (2 ^ n)))).preimage hc

/-- Replace the `n`-th coordinate by `0`. -/
noncomputable def upd (n : ℕ) : C(X, X) :=
  ⟨fun y => Function.update y n 0, continuous_id.update n continuous_const⟩

theorem tube (C W : Set X) (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ C, Function.update y n 0 ∈ W := by
  choose! I u hIu hsub using isOpen_pi_iff.mp hW
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover (fun y => (I y : Set ℕ).pi (u y))
    (fun y hy => (isOpen_set_pi (I y).finite_toSet
      (fun i hi => (hIu y (hCW hy) i hi).1)).mem_nhds
      (fun i hi => (hIu y (hCW hy) i hi).2))
  refine ⟨(t.sup fun y => (I y).sup id) + 1, fun n hn y hy => ?_⟩
  obtain ⟨y0, hy0, hyO⟩ := Set.mem_iUnion₂.mp (hcov hy)
  apply hsub y0 (hCW (htC y0 hy0))
  intro i hi
  have hi' : i ≤ t.sup fun y => (I y).sup id :=
    le_trans (Finset.le_sup (f := id) hi) (Finset.le_sup (f := fun y => (I y).sup id) hy0)
  have hne : i ≠ n := by omega
  rw [Function.update_of_ne hne]
  exact hyO i hi

theorem tendsto_upd (f : C(ℕ → Bool, X)) :
    Tendsto (fun n => (upd n).comp f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W hW hmaps
  obtain ⟨N, hN⟩ := tube (f '' K) W (hK.image f.continuous) hW (Set.mapsTo_iff_image_subset.mp hmaps)
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  exact hN n hn (f t) (Set.mem_image_of_mem f ht)

theorem dense_V (N : ℕ) : Dense (⋃ n ≥ N, U n) := by
  intro f
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨n, hnW, hnN⟩ := (((tendsto_upd f).eventually hW).and (eventually_ge_atTop N)).exists
  refine ⟨(upd n).comp f, hnW, Set.mem_iUnion₂.mpr ⟨n, hnN, ⟨0, fun t => ?_⟩⟩⟩
  simp [upd]

theorem D_residual : (⋂ N : ℕ, ⋃ n ≥ N, U n) ∈ residual C(ℕ → Bool, X) :=
  countable_iInter_mem.mpr fun N =>
    residual_of_dense_open (isOpen_biUnion fun n _ => U_open n) (dense_V N)

theorem pigeon (f : C(ℕ → Bool, X)) (n : ℕ) :
    ∃ v : ZMod (2 ^ n), cantorMeasure {t | f t n = v} ≤ (2⁻¹ : ENNReal) ^ n := by
  have := prob
  have hcont : Continuous fun t : ℕ → Bool => f t n := (continuous_apply n).comp f.continuous
  have hmeas : ∀ v : ZMod (2 ^ n), MeasurableSet {t : ℕ → Bool | f t n = v} := fun v =>
    ((isOpen_discrete {v}).preimage hcont).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun v : ZMod (2 ^ n) => {t : ℕ → Bool | f t n = v}) := by
    intro v w hvw
    rw [Function.onFun, Set.disjoint_left]
    intro t h1 h2
    exact hvw (h1.symm.trans h2)
  have hun : (⋃ v : ZMod (2 ^ n), {t : ℕ → Bool | f t n = v}) = Set.univ := by
    ext t
    simp
  have hsum : ∑ v : ZMod (2 ^ n), cantorMeasure {t | f t n = v} = 1 := by
    have h1 := measure_iUnion (μ := cantorMeasure) hdisj hmeas
    rw [hun, measure_univ, tsum_fintype] at h1
    exact h1.symm
  have hconst : ∑ _v : ZMod (2 ^ n), (2⁻¹ : ENNReal) ^ n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  obtain ⟨v, -, hv⟩ := ENNReal.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty
    (f := fun v : ZMod (2 ^ n) => cantorMeasure {t | f t n = v})
    (g := fun _ => (2⁻¹ : ENNReal) ^ n) (by rw [hsum, hconst])
  exact ⟨v, hv⟩

theorem stepC (f : C(ℕ → Bool, X)) (hf : ∀ N : ℕ, ∃ n ≥ N, f ∈ U n) :
    ∃ x : X, cantorMeasure (f ⁻¹' ((fun a => a + x) '' B)) ≠ 0 := by
  classical
  have := prob
  choose v hv using pigeon f
  let x : X := fun n => if h : ∃ c : ZMod (2 ^ n), ∀ t, f t n = c then h.choose else v n - 1
  refine ⟨x, ?_⟩
  have hbad : ∀ n, cantorMeasure {t | f t n = x n + 1} ≤ 2 * (2⁻¹ : ENNReal) ^ n := by
    intro n
    by_cases h : ∃ c : ZMod (2 ^ n), ∀ t, f t n = c
    · have hx : x n = h.choose := dif_pos h
      by_cases hn : n = 0
      · subst hn
        calc cantorMeasure {t | f t 0 = x 0 + 1} ≤ 1 := prob_le_one
          _ ≤ 2 * (2⁻¹ : ENNReal) ^ 0 := by norm_num
      · have : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow hn⟩
        have hempty : {t : ℕ → Bool | f t n = x n + 1} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hx, h.choose_spec t]
          intro h1
          have h2 : (1 : ZMod (2 ^ n)) = 0 := by simpa using h1
          exact one_ne_zero h2
        rw [hempty, measure_empty]
        exact zero_le
    · have hx : x n = v n - 1 := dif_neg h
      have hset : {t : ℕ → Bool | f t n = x n + 1} = {t | f t n = v n} := by
        rw [hx, sub_add_cancel]
      rw [hset]
      calc cantorMeasure {t | f t n = v n} ≤ (2⁻¹ : ENNReal) ^ n := hv n
        _ ≤ 2 * (2⁻¹ : ENNReal) ^ n := le_mul_of_one_le_left zero_le (by norm_num)
  have hsum : ∑' n, cantorMeasure {t | f t n = x n + 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    norm_num
  have hBC := measure_limsup_atTop_eq_zero hsum
  have hsub : (limsup (fun n => {t : ℕ → Bool | f t n = x n + 1}) atTop)ᶜ ⊆
      f ⁻¹' ((fun a => a + x) '' B) := by
    intro t ht
    rw [Set.mem_compl_iff, Filter.mem_limsup_iff_frequently_mem, not_frequently,
      eventually_atTop] at ht
    obtain ⟨m, hm⟩ := ht
    refine ⟨f t - x, ⟨⟨f t - x - one, ⟨m, fun n hn => ?_⟩, sub_add_cancel _ _⟩, ?_⟩,
      sub_add_cancel _ _⟩
    · have h1 : f t n ≠ x n + 1 := hm n hn
      show f t n - x n - 1 ≠ 0
      intro h0
      apply h1
      have h2 : f t n - x n = 1 := sub_eq_zero.mp h0
      rw [← h2]
      ring
    · rintro ⟨m', hm'⟩
      obtain ⟨n, hn, c, hc⟩ := hf m'
      have h : ∃ c : ZMod (2 ^ n), ∀ t, f t n = c := ⟨c, hc⟩
      have hx : x n = h.choose := dif_pos h
      apply hm' n hn
      show f t n - x n = 0
      rw [hx, h.choose_spec t, sub_self]
  intro h0
  have h1 : (1 : ENNReal) ≤ 0 := by
    calc (1 : ENNReal) = cantorMeasure Set.univ := measure_univ.symm
      _ ≤ cantorMeasure (limsup (fun n => {t : ℕ → Bool | f t n = x n + 1}) atTop ∪
            f ⁻¹' ((fun a => a + x) '' B)) := by
          apply measure_mono
          intro t _
          by_cases ht : t ∈ limsup (fun n => {t : ℕ → Bool | f t n = x n + 1}) atTop
          · exact Or.inl ht
          · exact Or.inr (hsub ht)
      _ ≤ cantorMeasure (limsup (fun n => {t : ℕ → Bool | f t n = x n + 1}) atTop) +
            cantorMeasure (f ⁻¹' ((fun a => a + x) '' B)) := measure_union_le _ _
      _ = 0 := by rw [hBC, h0, add_zero]
  exact absurd h1 (by norm_num)

end OMA.MO290425

open MeasureTheory Filter Topology OMA.S_mo_290425 OMA.MO290425 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290425.main) := by
  intro hmain
  have := baire
  have hinter := inter_mem hmain D_residual
  obtain ⟨f, hfG, hfD⟩ := (dense_of_mem_residual hinter).nonempty
  obtain ⟨x, hx⟩ := stepC f (fun N => by
    have h := Set.mem_iInter.mp hfD N
    obtain ⟨n, hn, hfn⟩ := Set.mem_iUnion₂.mp h
    exact ⟨n, hn, hfn⟩)
  exact hx (hfG x)
