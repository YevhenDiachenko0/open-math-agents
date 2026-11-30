import OMAStatements.S_mo_239503
import Mathlib

namespace OMA.MO239503

open Finset

lemma coll {α : Type} [DecidableEq α] (A : Finset α) (f : α → ℕ) (B : Finset ℕ)
    (hf : ∀ a ∈ A, f a ∈ B) :
    A.card ^ 2 ≤ B.card * ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : A.card = ∑ b ∈ B, (A.filter (fun a => f a = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have h2 : ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card
      = ∑ b ∈ B, (A.filter (fun a => f a = b)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := B)]
    · apply Finset.sum_congr rfl
      intro b _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, h⟩, hb'⟩
        exact ⟨⟨hp, hb'⟩, hq, h ▸ hb'⟩
      · rintro ⟨⟨hp, e1⟩, hq, e2⟩
        exact ⟨⟨⟨hp, hq⟩, e1.trans e2.symm⟩, e1⟩
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      exact hf _ (Finset.mem_product.mp hp').1
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

lemma count (m : ℕ) (hm : 0 < m) :
    10 * m ^ 3 ≤ (((Icc 1 (2 * m) ×ˢ Icc 1 (2 * m)) ×ˢ (Icc 1 (2 * m) ×ˢ Icc 1 (2 * m))).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 ≡ x.2.1 * x.2.2 [MOD (2 * m)])).card := by
  set P : Finset (ℕ × ℕ) := Icc 1 (2 * m) ×ˢ Icc 1 (2 * m) with hP
  set O : Finset ℕ := (range m).image (fun i => 2 * i + 1) with hO
  have hOcard : O.card = m := by
    rw [hO, Finset.card_image_of_injective _ (by intro a b h; simpa using h), card_range]
  have hOsub : O ⊆ Icc 1 (2 * m) := by
    intro x hx
    simp only [hO, mem_image, mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [mem_Icc]; omega
  have hOmem : ∀ x, x ∈ Icc 1 (2 * m) → x % 2 = 1 → x ∈ O := by
    intro x hx h
    simp only [mem_Icc] at hx
    simp only [hO, mem_image, mem_range]
    exact ⟨x / 2, by omega, by omega⟩
  have hOodd : ∀ x ∈ O, x % 2 = 1 := by
    intro x hx
    simp only [hO, mem_image, mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    omega
  set A1 : Finset (ℕ × ℕ) := O ×ˢ O with hA1
  set A2 : Finset (ℕ × ℕ) := P \ A1 with hA2
  have hA1P : A1 ⊆ P := Finset.product_subset_product hOsub hOsub
  have hPcard : P.card = 4 * m ^ 2 := by
    rw [hP, Finset.card_product, Nat.card_Icc]
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this]; ring
  have hA1card : A1.card = m ^ 2 := by rw [hA1, Finset.card_product, hOcard]; ring
  have hA2card : A2.card = 3 * m ^ 2 := by
    rw [hA2, Finset.card_sdiff_of_subset hA1P, hPcard, hA1card]; omega
  set g : ℕ × ℕ → ℕ := fun p => (p.1 * p.2) % (2 * m) with hg
  set B1 : Finset ℕ := (range m).image (fun i => 2 * i + 1) with hB1
  set B2 : Finset ℕ := (range m).image (fun i => 2 * i) with hB2
  have hB1card : B1.card ≤ m := by
    have := Finset.card_image_le (s := range m) (f := fun i => 2 * i + 1)
    simpa using this
  have hB2card : B2.card ≤ m := by
    have := Finset.card_image_le (s := range m) (f := fun i => 2 * i)
    simpa using this
  have hmod : ∀ t : ℕ, (t % (2 * m)) % 2 = t % 2 := fun t =>
    Nat.mod_mod_of_dvd t (Dvd.intro m rfl)
  have hg1 : ∀ p ∈ A1, g p ∈ B1 := by
    intro p hp
    simp only [hA1, mem_product] at hp
    have h1 := hOodd _ hp.1
    have h2 := hOodd _ hp.2
    have h3 : (p.1 * p.2) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    have h4 : g p % 2 = 1 := by rw [hg]; simp only; rw [hmod]; exact h3
    have h5 : g p < 2 * m := Nat.mod_lt _ (by omega)
    simp only [hB1, mem_image, mem_range]
    exact ⟨g p / 2, by omega, by omega⟩
  have hg2 : ∀ p ∈ A2, g p ∈ B2 := by
    intro p hp
    simp only [hA2, mem_sdiff, hP, hA1, mem_product, not_and] at hp
    obtain ⟨⟨hx, hy⟩, hne⟩ := hp
    have h3 : (p.1 * p.2) % 2 = 0 := by
      by_cases hx1 : p.1 % 2 = 1
      · have hy1 : p.2 % 2 ≠ 1 := fun h => hne (hOmem _ hx hx1) (hOmem _ hy h)
        have : p.2 % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
      · have : p.1 % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
    have h4 : g p % 2 = 0 := by rw [hg]; simp only; rw [hmod]; exact h3
    have h5 : g p < 2 * m := Nat.mod_lt _ (by omega)
    simp only [hB2, mem_image, mem_range]
    exact ⟨g p / 2, by omega, by omega⟩
  have c1 := coll A1 g B1 hg1
  have c2 := coll A2 g B2 hg2
  set F1 := (A1 ×ˢ A1).filter (fun p => g p.1 = g p.2) with hF1
  set F2 := (A2 ×ˢ A2).filter (fun p => g p.1 = g p.2) with hF2
  have hF1c : m ^ 3 ≤ F1.card := by
    rw [hA1card] at c1
    have : m * m ^ 3 ≤ m * F1.card := by
      calc m * m ^ 3 = (m ^ 2) ^ 2 := by ring
        _ ≤ B1.card * F1.card := c1
        _ ≤ m * F1.card := Nat.mul_le_mul_right _ hB1card
    exact Nat.le_of_mul_le_mul_left this hm
  have hF2c : 9 * m ^ 3 ≤ F2.card := by
    rw [hA2card] at c2
    have : m * (9 * m ^ 3) ≤ m * F2.card := by
      calc m * (9 * m ^ 3) = (3 * m ^ 2) ^ 2 := by ring
        _ ≤ B2.card * F2.card := c2
        _ ≤ m * F2.card := Nat.mul_le_mul_right _ hB2card
    exact Nat.le_of_mul_le_mul_left this hm
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [hF1, hF2, mem_filter, mem_product, hA2, mem_sdiff] at hx1 hx2
    exact hx2.1.1.2 hx1.1.1
  have hsub : F1 ∪ F2 ⊆ ((P ×ˢ P).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 ≡ x.2.1 * x.2.2 [MOD (2 * m)])) := by
    intro x hx
    rw [mem_union] at hx
    simp only [mem_filter, mem_product]
    rcases hx with hx | hx
    · simp only [hF1, mem_filter, mem_product] at hx
      exact ⟨⟨hA1P hx.1.1, hA1P hx.1.2⟩, hx.2⟩
    · simp only [hF2, mem_filter, mem_product, hA2, mem_sdiff] at hx
      exact ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

lemma pow_bound : ∀ k : ℕ, 10 ≤ k → k ^ 3 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [sq_nonneg k, Nat.mul_le_mul hk (le_refl (k^2))]
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := this
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

end OMA.MO239503

open Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  rintro ⟨C, n0, hC⟩
  obtain ⟨k0, hk0⟩ := exists_nat_gt (4 * |C|)
  set k := max (max k0 10) n0 with hk
  have hk10 : 10 ≤ k := le_trans (le_max_right k0 10) (le_max_left _ _)
  have hkk0 : k0 ≤ k := le_trans (le_max_left k0 10) (le_max_left _ _)
  have hkn0 : n0 ≤ k := le_max_right _ _
  have hkC : 4 * |C| < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast hkk0)
  set m := 2 ^ (k - 1) with hm
  have hm2 : 2 * m = 2 ^ k := by
    rw [hm, ← pow_succ']; congr 1; omega
  have hmpos : 0 < m := by positivity
  have hm_ge : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hn0 : n0 ≤ 2 * m := by
    rw [hm2]; exact le_trans hkn0 (le_of_lt (Nat.lt_two_pow_self))
  have key := hC (2 * m) hn0 (by omega) (Nat.not_prime_mul (by norm_num) (by omega))
    (fun _ => 1) (fun _ => 2 * m) (fun _ => ⟨le_refl _, by omega, le_refl _⟩)
  have hcount := OMA.MO239503.count m hmpos
  have hbox : (OMA.S_mo_239503.box (fun _ => 1) (fun _ => 2 * m)).card = 16 * m ^ 4 := by
    simp only [OMA.S_mo_239503.box, Finset.card_product, Nat.card_Icc]
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this]; ring
  have hsolcard : (10 * m ^ 3 : ℝ) ≤ ((OMA.S_mo_239503.sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card : ℝ) := by
    have : 10 * m ^ 3 ≤ (OMA.S_mo_239503.sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card := hcount
    exact_mod_cast this
  rw [hbox] at key
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hsqrt : Real.sqrt ((16 * m ^ 4 : ℕ) : ℝ) = 4 * (m : ℝ) ^ 2 := by
    have : ((16 * m ^ 4 : ℕ) : ℝ) = (4 * (m : ℝ) ^ 2) ^ 2 := by push_cast; ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at key
  have hdiv : ((16 * m ^ 4 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = 8 * (m : ℝ) ^ 3 := by
    push_cast; field_simp; ring
  rw [hdiv] at key
  have hlog : Real.log ((2 * m : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have h1 : ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ k := by rw [hm2]; push_cast; rfl
    rw [h1, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) * Real.log 2 ≤ k := by nlinarith
    have h4 : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg hk0' h3
    nlinarith
  have hpow : ((k : ℝ)) ^ 3 ≤ 2 * (m : ℝ) := by
    have := OMA.MO239503.pow_bound k hk10
    rw [← hm2] at this
    exact_mod_cast this
  have h1 := le_abs_self (((OMA.S_mo_239503.sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card : ℝ) - 8 * (m : ℝ) ^ 3)
  have hlog0 : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) ^ 2 := sq_nonneg _
  have h2 : C * (4 * (m : ℝ) ^ 2) * Real.log ((2 * m : ℕ) : ℝ) ^ 2 ≤ |C| * (4 * (m : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
    have hC' : C ≤ |C| := le_abs_self C
    have hm2' : 0 ≤ 4 * (m : ℝ) ^ 2 := by positivity
    calc C * (4 * (m : ℝ) ^ 2) * Real.log ((2 * m : ℕ) : ℝ) ^ 2
        ≤ |C| * (4 * (m : ℝ) ^ 2) * Real.log ((2 * m : ℕ) : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          exact mul_le_mul_of_nonneg_right hC' hm2'
      _ ≤ |C| * (4 * (m : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hlog
          exact mul_nonneg (abs_nonneg C) hm2'
  -- 2 m^3 ≤ 4 |C| m^2 k^2
  have h3 : 2 * (m : ℝ) ^ 3 ≤ |C| * (4 * (m : ℝ) ^ 2) * (k : ℝ) ^ 2 := by linarith
  have h4 : (m : ℝ) ≤ 2 * |C| * (k : ℝ) ^ 2 := by
    have hm2pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
    have : 2 * (m : ℝ) ^ 2 * m ≤ 2 * (m : ℝ) ^ 2 * (2 * |C| * (k : ℝ) ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hm2pos
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h5 : (k : ℝ) ^ 3 ≤ 4 * |C| * (k : ℝ) ^ 2 := by linarith
  have h6 : (k : ℝ) ^ 2 * k ≤ (k : ℝ) ^ 2 * (4 * |C|) := by nlinarith
  have h7 : (k : ℝ) ≤ 4 * |C| := le_of_mul_le_mul_left h6 (by positivity)
  linarith
