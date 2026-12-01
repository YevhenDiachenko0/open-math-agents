import OMAStatements.S_mo_448562
import Mathlib

namespace OMA.MO448562

open Polynomial NumberField
open OMA.S_mo_448562

/-- The polynomial `X ^ 2 + 9`. -/
noncomputable def f0 : ℤ[X] := X ^ 2 + C 9

lemma f0_monic : f0.Monic := monic_X_pow_add_C 9 (by norm_num)

lemma f0_natDegree : f0.natDegree = 2 := natDegree_X_pow_add_C

lemma f0_irred : Irreducible f0 := by
  rw [f0_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [f0_natDegree])
    (by rw [f0_natDegree]; norm_num)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro n hn
  rw [mem_roots f0_monic.ne_zero] at hn
  simp only [f0, IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hn
  nlinarith [sq_nonneg n]

/-- The splitting field. -/
abbrev K0 : Type := SF f0

lemma exists_root : ∃ β : K0, β ^ 2 = -9 := by
  have hs : ((f0.map (Int.castRingHom ℚ)).map (algebraMap ℚ K0)).Splits :=
    SplittingField.splits (f0.map (Int.castRingHom ℚ))
  have hdeg : ((f0.map (Int.castRingHom ℚ)).map (algebraMap ℚ K0)).degree ≠ 0 := by
    rw [degree_map, degree_map_eq_of_injective Int.cast_injective, f0,
      degree_X_pow_add_C (by norm_num)]
    norm_num
  obtain ⟨β, hβ⟩ := hs.exists_eval_eq_zero hdeg
  refine ⟨β, ?_⟩
  simp [f0] at hβ
  linear_combination hβ

/-- A square root of `-1` in the splitting field. -/
noncomputable def θ : K0 := Classical.choose exists_root / 3

lemma θ_sq : θ ^ 2 = -1 := by
  have h := Classical.choose_spec exists_root
  rw [θ, div_pow, h]
  norm_num

lemma repr (x : K0) : ∃ a b : ℚ, x = algebraMap ℚ K0 a + algebraMap ℚ K0 b * θ := by
  have htop : Algebra.adjoin ℚ ((f0.map (Int.castRingHom ℚ)).rootSet K0) = ⊤ :=
    SplittingField.adjoin_rootSet (f0.map (Int.castRingHom ℚ))
  have hx : x ∈ Algebra.adjoin ℚ ((f0.map (Int.castRingHom ℚ)).rootSet K0) := by
    rw [htop]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [mem_rootSet] at hy
    have h2 : y ^ 2 = -9 := by
      have := hy.2
      rw [aeval_def, eval₂_eq_eval_map] at this
      simp [f0] at this
      linear_combination this
    have h3 : (y - 3 * θ) * (y + 3 * θ) = 0 := by
      linear_combination h2 - 9 * θ_sq
    rcases mul_eq_zero.mp h3 with h | h
    · exact ⟨0, 3, by simp; linear_combination h⟩
    · exact ⟨0, -3, by simp; linear_combination h⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    simp only [map_add, map_sub, map_mul]
    linear_combination (algebraMap ℚ K0 b * algebraMap ℚ K0 d) * θ_sq

lemma irred_Q : Irreducible (f0.map (Int.castRingHom ℚ)) := by
  have := (f0_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp f0_irred
  rwa [algebraMap_int_eq] at this

lemma exists_conj : ∃ σ : K0 ≃ₐ[ℚ] K0, σ θ = -θ := by
  have hroot : ∀ y : K0, y ^ 2 = -9 → aeval y (f0.map (Int.castRingHom ℚ)) = 0 := by
    intro y hy
    rw [aeval_def, eval₂_eq_eval_map]
    simp [f0]
    linear_combination hy
  have h3 : (3 * θ) ^ 2 = -9 := by linear_combination 9 * θ_sq
  have h3' : (-(3 * θ)) ^ 2 = -9 := by linear_combination 9 * θ_sq
  have hmin : f0.map (Int.castRingHom ℚ) = minpoly ℚ (-(3 * θ)) :=
    minpoly.eq_of_irreducible_of_monic irred_Q (hroot _ h3') (f0_monic.map _)
  have halg : IsAlgebraic ℚ (-(3 * θ)) := Algebra.IsAlgebraic.isAlgebraic _
  have : Normal ℚ K0 := Polynomial.SplittingField.instNormal (f0.map (Int.castRingHom ℚ))
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root halg (x := 3 * θ)
    (by rw [← hmin]; exact hroot _ h3)
  refine ⟨σ, ?_⟩
  have h : σ (3 * θ) = 3 * σ θ := by rw [map_mul, map_ofNat]
  rw [h] at hσ
  linear_combination hσ / 3

lemma int_of_rat_integral {q : ℚ} (h : IsIntegral ℤ q) : ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, by simpa using hn⟩

lemma sq_mod4_even {B : ℤ} (h : Even B) : B ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ := h
  have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  omega

lemma repr_int (x : 𝓞 K0) : ∃ a b : ℤ, (x : K0) = (a : K0) + (b : K0) * θ := by
  obtain ⟨σ, hσ⟩ := exists_conj
  obtain ⟨a, b, hab⟩ := repr (x : K0)
  have hx : IsIntegral ℤ (x : K0) := RingOfIntegers.isIntegral_coe x
  have hσx : IsIntegral ℤ (σ (x : K0)) := map_isIntegral_int σ hx
  have hσx' : σ (x : K0) = algebraMap ℚ K0 a - algebraMap ℚ K0 b * θ := by
    rw [hab, map_add, map_mul, hσ, AlgEquiv.commutes, AlgEquiv.commutes]
    ring
  have ht : IsIntegral ℤ (2 * a : ℚ) := by
    have h1 : IsIntegral ℤ ((x : K0) + σ (x : K0)) := hx.add hσx
    have h2 : (x : K0) + σ (x : K0) = algebraMap ℚ K0 (2 * a) := by
      rw [hσx', hab, map_mul, map_ofNat]
      ring
    rw [h2] at h1
    exact (isIntegral_algebraMap_iff (algebraMap ℚ K0).injective).mp h1
  have hn : IsIntegral ℤ (a ^ 2 + b ^ 2 : ℚ) := by
    have h1 : IsIntegral ℤ ((x : K0) * σ (x : K0)) := hx.mul hσx
    have h2 : (x : K0) * σ (x : K0) = algebraMap ℚ K0 (a ^ 2 + b ^ 2) := by
      rw [hσx', hab, map_add, map_pow, map_pow]
      linear_combination -(algebraMap ℚ K0 b) ^ 2 * θ_sq
    rw [h2] at h1
    exact (isIntegral_algebraMap_iff (algebraMap ℚ K0).injective).mp h1
  obtain ⟨A, hA⟩ := int_of_rat_integral ht
  obtain ⟨N, hN⟩ := int_of_rat_integral hn
  have hb2 : IsIntegral ℤ (2 * b : ℚ) := by
    have hc : ((4 * N - A ^ 2 : ℤ) : ℚ) = (2 * b) ^ 2 := by
      push_cast
      rw [hA, hN]
      ring
    refine ⟨X ^ 2 - C (4 * N - A ^ 2), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, hc]
    ring
  obtain ⟨B, hB⟩ := int_of_rat_integral hb2
  have hABN : A ^ 2 + B ^ 2 = 4 * N := by
    have h : ((A ^ 2 + B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
      push_cast
      rw [hA, hB, hN]
      ring
    exact_mod_cast h
  have hAe : Even A := by
    rcases Int.even_or_odd A with h | h
    · exact h
    · exfalso
      have h1 := Int.sq_mod_four_eq_one_of_odd h
      rcases Int.even_or_odd B with h' | h'
      · have h2 := sq_mod4_even h'
        omega
      · have h2 := Int.sq_mod_four_eq_one_of_odd h'
        omega
  have hBe : Even B := by
    rcases Int.even_or_odd B with h | h
    · exact h
    · exfalso
      have h1 := Int.sq_mod_four_eq_one_of_odd h
      have h2 := sq_mod4_even hAe
      omega
  obtain ⟨a0, ha0⟩ := hAe
  obtain ⟨b0, hb0⟩ := hBe
  have ha : a = (a0 : ℚ) := by
    have : (A : ℚ) = (a0 : ℚ) + a0 := by rw [ha0]; push_cast; ring
    linarith
  have hb : b = (b0 : ℚ) := by
    have : (B : ℚ) = (b0 : ℚ) + b0 := by rw [hb0]; push_cast; ring
    linarith
  refine ⟨a0, b0, ?_⟩
  rw [hab, ha, hb]
  simp

lemma θ_int : IsIntegral ℤ θ := by
  refine ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 (by norm_num), ?_⟩
  simp [θ_sq]

/-- `θ` as an algebraic integer. -/
noncomputable def θO : 𝓞 K0 := ⟨θ, θ_int⟩

lemma θO_coe : algebraMap (𝓞 K0) K0 θO = θ := rfl

lemma root_sq (β : K0) (hβ : aeval β f0 = 0) : β ^ 2 = -9 := by
  rw [aeval_def, eval₂_eq_eval_map] at hβ
  simp [f0] at hβ
  linear_combination hβ

lemma θO_sq : θO ^ 2 = -1 := by
  apply RingOfIntegers.ext
  simp only [map_pow, map_neg, map_one]
  exact θ_sq

lemma three_dvd {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) : (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h0 : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at h0
  obtain ⟨h1, h2⟩ := key _ _ h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h1, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp h2⟩

lemma unram : Unramified K0 3 := by
  intro P hP h3 h3sq
  have h3' : (3 : 𝓞 K0) ∈ P := by exact_mod_cast h3
  have hP1 : (1 : 𝓞 K0) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hint : ∀ n : ℤ, (n : 𝓞 K0) ∈ P → (3 : ℤ) ∣ n := by
    intro n hn
    by_contra hdiv
    have hcop : IsCoprime n 3 := by
      rw [isCoprime_comm]
      exact (Int.prime_three.coprime_iff_not_dvd).mpr hdiv
    obtain ⟨u, v, huv⟩ := hcop
    apply hP1
    have h1 : (1 : 𝓞 K0) = (u : 𝓞 K0) * (n : 𝓞 K0) + (v : 𝓞 K0) * 3 := by
      have := congrArg (fun z : ℤ => (z : 𝓞 K0)) huv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat] at this
      exact this.symm
    rw [h1]
    exact P.add_mem (P.mul_mem_left _ hn) (P.mul_mem_left _ h3')
  have hsub : ∀ x ∈ P, ∃ y : 𝓞 K0, x = 3 * y := by
    intro x hx
    obtain ⟨a, b, hab⟩ := repr_int x
    have hab' : algebraMap (𝓞 K0) K0 x = (a : K0) + (b : K0) * θ := hab
    have hx' : (a : 𝓞 K0) ^ 2 + (b : 𝓞 K0) ^ 2 ∈ P := by
      have h1 : (a : 𝓞 K0) ^ 2 + (b : 𝓞 K0) ^ 2 = x * ((a : 𝓞 K0) - (b : 𝓞 K0) * θO) := by
        apply RingOfIntegers.ext
        simp only [map_add, map_mul, map_sub, map_pow, map_intCast]
        rw [hab', θO_coe]
        linear_combination (b : K0) ^ 2 * θ_sq
      rw [h1]
      exact P.mul_mem_right _ hx
    have h3n : (3 : ℤ) ∣ a ^ 2 + b ^ 2 := hint _ (by exact_mod_cast hx')
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := three_dvd h3n
    refine ⟨(a' : 𝓞 K0) + (b' : 𝓞 K0) * θO, ?_⟩
    apply RingOfIntegers.ext
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [hab, θO_coe, ha', hb']
    push_cast
    ring
  have h9 : ∀ w ∈ P ^ 2, ∃ z : 𝓞 K0, w = 9 * z := by
    intro w hw
    rw [pow_two] at hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro m hm n hn
      obtain ⟨y1, rfl⟩ := hsub m hm
      obtain ⟨y2, rfl⟩ := hsub n hn
      exact ⟨y1 * y2, by ring⟩
    · rintro _ _ ⟨z1, rfl⟩ ⟨z2, rfl⟩
      exact ⟨z1 + z2, by ring⟩
  have h3sq' : (3 : 𝓞 K0) ∈ P ^ 2 := by exact_mod_cast h3sq
  obtain ⟨z, hz⟩ := h9 _ h3sq'
  have h30 : (3 : 𝓞 K0) ≠ 0 := by norm_num
  have h1 : (1 : 𝓞 K0) = 3 * z := by
    have h : (3 : 𝓞 K0) * (1 - 3 * z) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h30
    · linear_combination h
  exact hP1 (h1 ▸ P.mul_mem_right z h3')

lemma no_frob : ¬ ∃ (P : Ideal (𝓞 K0)) (σ : K0 ≃ₐ[ℚ] K0),
    IsFrob K0 3 P σ ∧ ∃ β : K0, aeval β f0 = 0 ∧ σ β = β := by
  rintro ⟨P, σ, ⟨hP, h3, hfrob⟩, β, hβ, hσβ⟩
  have h3' : (3 : 𝓞 K0) ∈ P := by exact_mod_cast h3
  have hβ2 : β ^ 2 = -9 := root_sq β hβ
  have hσθ : σ θ = θ := by
    have h3'' : (β - 3 * θ) * (β + 3 * θ) = 0 := by linear_combination hβ2 - 9 * θ_sq
    rcases mul_eq_zero.mp h3'' with h | h
    · have hb : β = 3 * θ := by linear_combination h
      rw [hb, map_mul, map_ofNat] at hσβ
      linear_combination hσβ / 3
    · have hb : β = -(3 * θ) := by linear_combination h
      rw [hb, map_neg, map_mul, map_ofNat] at hσβ
      linear_combination -hσβ / 3
  obtain ⟨y, hy, hyP⟩ := hfrob θO
  have hyθ : y = θO := RingOfIntegers.ext (hy.trans hσθ)
  rw [hyθ] at hyP
  have h2 : 2 * θO ∈ P := by
    have e : θO - θO ^ 3 = 2 * θO := by linear_combination -θO * θO_sq
    rwa [e] at hyP
  have h4 : (4 : 𝓞 K0) ∈ P := by
    have e : (4 : 𝓞 K0) = -(2 * θO) * (2 * θO) := by linear_combination 4 * θO_sq
    rw [e]
    exact P.mul_mem_left _ h2
  have h1P : (1 : 𝓞 K0) ∈ P := by
    have e : (1 : 𝓞 K0) = 4 - 3 := by norm_num
    rw [e]
    exact P.sub_mem h4 h3'
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1P)

lemma root_mod : ∃ x : ZMod 3, (f0.map (Int.castRingHom (ZMod 3))).eval x = 0 := by
  refine ⟨0, ?_⟩
  simp [f0]
  decide

end OMA.MO448562


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448562.main) := fun h =>
  OMA.MO448562.no_frob
    ((h OMA.MO448562.f0 OMA.MO448562.f0_monic OMA.MO448562.f0_irred
      (by rw [OMA.MO448562.f0_natDegree]; norm_num) 3 Nat.prime_three OMA.MO448562.unram).mp
      OMA.MO448562.root_mod)
