import OMAStatements.S_mo_249668
import Mathlib

namespace OMA.MO249668

section generic

variable {R : Type} [CommRing R]

/-- The unipotent matrix `[[1, z], [0, 1]]`. -/
def U (z : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma U_mul (z w : R) : U z * U w = U (z + w) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [U, add_comm]

lemma U_zero : U (0 : R) = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
  rfl

lemma U_inj {z w : R} (h : U z = U w) : z = w := by
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) R => g.1 0 1) h
  simpa [U] using this

def Uhom : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun z := U z.toAdd
  map_one' := U_zero
  map_mul' a b := (U_mul _ _).symm

lemma U_zpow (z : R) (k : ℤ) : U z ^ k = U (k • z) := by
  have := map_zpow (Uhom (R := R)) (Multiplicative.ofAdd z) k
  simpa [Uhom] using this.symm

lemma U_pow (z : R) (k : ℕ) : U z ^ k = U (k • z) := by
  have := map_pow (Uhom (R := R)) (Multiplicative.ofAdd z) k
  simpa [Uhom] using this.symm

end generic

lemma comm_free_cyclic {P : Type} [Group P] [IsFreeGroup P] (hc : ∀ a b : P, a * b = b * a)
    (g g' : P) : ∃ c : P, ∃ s t : ℤ, g = c ^ s ∧ g' = c ^ t := by
  classical
  have hsub : Subsingleton (IsFreeGroup.Generators P) := by
    refine ⟨fun i j => ?_⟩
    by_contra hij
    let f : IsFreeGroup.Generators P → Equiv.Perm (Fin 3) :=
      fun k => if k = i then Equiv.swap 0 1 else if k = j then Equiv.swap 0 2 else 1
    have h := congrArg (IsFreeGroup.lift f) (hc (IsFreeGroup.of i) (IsFreeGroup.of j))
    rw [map_mul, map_mul, IsFreeGroup.lift_of, IsFreeGroup.lift_of] at h
    simp only [f, if_true, if_neg (Ne.symm hij)] at h
    revert h
    decide
  by_cases hne : Nonempty (IsFreeGroup.Generators P)
  · obtain ⟨i⟩ := hne
    set c := IsFreeGroup.of i with hcdef
    let ψ : P →* Multiplicative ℤ := IsFreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
    let χ : Multiplicative ℤ →* P := zpowersHom P c
    have hid : χ.comp ψ = MonoidHom.id P := by
      apply IsFreeGroup.ext_hom
      intro a
      have : a = i := Subsingleton.elim _ _
      subst this
      simp [ψ, χ, IsFreeGroup.lift_of, hcdef]
    have key : ∀ g : P, g = c ^ (Multiplicative.toAdd (ψ g)) := by
      intro g
      have := DFunLike.congr_fun hid g
      simpa [χ, zpowersHom_apply] using this.symm
    exact ⟨c, _, _, key g, key g'⟩
  · have htriv : ∀ g : P, g = 1 := by
      intro g
      have : MonoidHom.id P = 1 := IsFreeGroup.ext_hom (fun a => (hne ⟨a⟩).elim)
      simpa using DFunLike.congr_fun this g
    exact ⟨1, 0, 0, by simp [htriv g], by simp [htriv g']⟩

theorem no_free {R : Type} [CommRing R] [IsDomain R] [CharZero R] (ω : R)
    (hω : ∀ s t : ℤ, (t : R) = s * ω → s = 0) :
    ¬ ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R), H.FiniteIndex ∧ IsFreeGroup H := by
  rintro ⟨H, hfi, hfree⟩
  have hidx : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨na, hna, -, ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx (U (1 : R))
  obtain ⟨nb, hnb, -, hb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx (U ω)
  set m := na * nb with hm
  have hmpos : 0 < m := Nat.mul_pos hna hnb
  have hmR : (m : R) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hxH : U (1 : R) ^ m ∈ H := by
    rw [hm, pow_mul]
    exact pow_mem ha nb
  have hyH : U ω ^ m ∈ H := by
    rw [hm, mul_comm, pow_mul]
    exact pow_mem hb na
  let P : Subgroup H := (MonoidHom.range (Uhom (R := R))).comap H.subtype
  have hPc : ∀ a b : P, a * b = b * a := by
    rintro ⟨⟨a, -⟩, ⟨z, hz⟩⟩ ⟨⟨b, -⟩, ⟨w, hw⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    change a * b = b * a
    change Uhom z = a at hz
    change Uhom w = b at hw
    rw [← hz, ← hw, ← map_mul, ← map_mul, mul_comm]
  have hxP : (⟨U (1 : R) ^ m, hxH⟩ : H) ∈ P := by
    change U (1 : R) ^ m ∈ MonoidHom.range Uhom
    exact pow_mem (show U (1 : R) ∈ MonoidHom.range Uhom from ⟨Multiplicative.ofAdd 1, rfl⟩) m
  have hyP : (⟨U ω ^ m, hyH⟩ : H) ∈ P := by
    change U ω ^ m ∈ MonoidHom.range Uhom
    exact pow_mem (show U ω ∈ MonoidHom.range Uhom from ⟨Multiplicative.ofAdd ω, rfl⟩) m
  obtain ⟨c, s, t, hs, ht⟩ := comm_free_cyclic hPc ⟨_, hxP⟩ ⟨_, hyP⟩
  have hs' : U (1 : R) ^ m = ((c : H) : Matrix.SpecialLinearGroup (Fin 2) R) ^ s := by
    have := congrArg (fun p : P => ((p : H) : Matrix.SpecialLinearGroup (Fin 2) R)) hs
    simpa using this
  have ht' : U ω ^ m = ((c : H) : Matrix.SpecialLinearGroup (Fin 2) R) ^ t := by
    have := congrArg (fun p : P => ((p : H) : Matrix.SpecialLinearGroup (Fin 2) R)) ht
    simpa using this
  have e : (U (1 : R) ^ m) ^ t = (U ω ^ m) ^ s := by
    rw [hs', ht', ← zpow_mul, ← zpow_mul, mul_comm]
  rw [U_pow, U_pow, U_zpow, U_zpow] at e
  have e' := U_inj e
  have e2 : (m : R) * ((t : R) - s * ω) = 0 := by
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at e'
    linear_combination e'
  have e3 : (t : R) = s * ω := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact absurd h hmR
    · exact sub_eq_zero.mp h
  have hs0 : s = 0 := hω s t e3
  rw [hs0, zpow_zero, U_pow, ← U_zero] at hs'
  have h3 := U_inj hs'
  simp only [nsmul_eq_mul, mul_one] at h3
  exact hmR h3

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_249668.main) := by
  rintro (h | ⟨K, _, _, hK, h⟩)
  · refine no_free (R := GaussianInt) ⟨0, 1⟩ ?_ h
    intro s t hst
    have := congrArg Zsqrtd.im hst
    simpa using this.symm
  · -- an integer of `K` outside `ℚ`
    have hex : ∃ ω : NumberField.RingOfIntegers K, ∀ q : ℚ, (ω : K) ≠ algebraMap ℚ K q := by
      by_contra hcon
      push Not at hcon
      have htop : (⊥ : Subalgebra ℚ K) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) x
        obtain ⟨qa, hqa⟩ := hcon a
        obtain ⟨qb, hqb⟩ := hcon b
        rw [Algebra.mem_bot]
        refine ⟨qa / qb, ?_⟩
        rw [map_div₀, ← hqa, ← hqb]
      have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp htop
      omega
    obtain ⟨ω, hωq⟩ := hex
    refine no_free ω ?_ h
    intro s t hst
    by_contra hs
    have hsK : (s : K) ≠ 0 := by exact_mod_cast hs
    have h1 : (t : K) = s * (ω : K) := by
      have := congrArg (fun x : NumberField.RingOfIntegers K => (x : K)) hst
      simpa using this
    refine hωq ((t : ℚ) / s) ?_
    rw [map_div₀, map_intCast, map_intCast, eq_div_iff hsK, h1, mul_comm]

end OMA.MO249668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249668.main) :=
  OMA.MO249668.disproof_aux
