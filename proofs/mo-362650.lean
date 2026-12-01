import OMAStatements.S_mo_362650
import Mathlib

namespace OMA.MO362650

open MeasureTheory OMA.S_mo_362650

lemma core {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (hO : IsOpen Ω) (hne : Ω.Nonempty)
    (δ : ℝ) (hδ : 0 < δ) : 0 < volume (Ω ∩ {x | u Ω x < δ}) := by
  have hopen : IsOpen (Ω ∩ {x | u Ω x < δ}) :=
    hO.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  apply hopen.measure_pos volume
  rcases (frontier Ω).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp [u, h, hδ]⟩
  · have hb' : b ∈ closure Ω := frontier_subset_closure hb
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hb' δ hδ
    refine ⟨x, hx, ?_⟩
    show u Ω x < δ
    calc u Ω x ≤ dist x b := Metric.infDist_le_dist_of_mem hb
      _ < δ := by rwa [dist_comm]

lemma u_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ u Ω x := Metric.infDist_nonneg

end OMA.MO362650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362650.main) := by
  open MeasureTheory OMA.S_mo_362650 OMA.MO362650 in
  rintro ⟨n, Ω, hO, -, hne, h⟩
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1:ℝ)) ⊤ (volume.restrict Ω) :=
    memLp_top_const 1
  rcases h with ⟨p, -, -, hA⟩ | hC
  · obtain ⟨-, c, hc, hae⟩ := (hA (fun _ => 1)).mpr h1
    have hδ : (0:ℝ) < 1 / (c + 1) := by positivity
    have hpos := core Ω hO hne (1 / (c + 1)) hδ
    rw [ae_restrict_iff' hO.measurableSet] at hae
    have hnull : volume (Ω ∩ {x | u Ω x < 1 / (c + 1)}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae)
      rintro x ⟨hx, hu⟩ himp
      have hu : u Ω x < 1 / (c + 1) := hu
      have h2 := himp hx
      have h0 := u_nonneg Ω x
      have h3 : (u Ω x) ^ 2 ≤ (1 / (c + 1)) ^ 2 := by nlinarith
      have h4 : c * (u Ω x) ^ 2 ≤ c * (1 / (c + 1)) ^ 2 := mul_le_mul_of_nonneg_left h3 hc
      have h5 : c * (1 / (c + 1)) ^ 2 < 1 := by
        rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
        nlinarith
      rw [abs_one] at h2
      linarith
    rw [hnull] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨f, -, -, ⟨c, hc, hfc⟩, hgf⟩ := (hC (fun _ => 1)).mp h1
    have hδ : (0:ℝ) < 1 / (c + 1) := by positivity
    have hpos := core Ω hO hne (1 / (c + 1)) hδ
    have hgf' : ∀ᵐ x ∂(volume.restrict Ω), (1:ℝ) = f x := hgf
    rw [ae_restrict_iff' hO.measurableSet] at hgf'
    have hnull : volume (Ω ∩ {x | u Ω x < 1 / (c + 1)}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hgf')
      rintro x ⟨hx, hu⟩ himp
      have hu : u Ω x < 1 / (c + 1) := hu
      have h2 := himp hx
      have h3 := hfc x hx
      have h4 : c * u Ω x ≤ c * (1 / (c + 1)) := mul_le_mul_of_nonneg_left hu.le hc
      have h5 : c * (1 / (c + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      rw [← h2, abs_one] at h3
      linarith
    rw [hnull] at hpos
    exact lt_irrefl _ hpos
