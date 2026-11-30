import OMAStatements.S_mo_258887
import Mathlib

open Polynomial IntermediateField

namespace OMA.MO258887

/-- Elements of degree at most two over `K` already lie in `M`. -/
theorem small_deg (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] [CharP L 2] [FiniteDimensional K L]
    (hsqL : ∀ γ : L, ∃ m : M, γ ^ 2 = algebraMap M L m)
    (hsqM : ∀ m : M, ∃ k : K, m ^ 2 = algebraMap K M k)
    (hM : ∀ θ : L, (∃ k : K, θ ^ 2 = algebraMap K L k) → ∃ m : M, θ = algebraMap M L m)
    (a : L) (ha : Module.finrank K K⟮a⟯ ≤ 2) : ∃ m : M, a = algebraMap M L m := by
  have h2 : (2 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 2
  have hK : ∀ k : K, ∃ m : M, algebraMap K L k = algebraMap M L m :=
    fun k => ⟨algebraMap K M k, IsScalarTower.algebraMap_apply K M L k⟩
  have hint : IsIntegral K a := IsIntegral.of_finite K a
  have hdeg : (minpoly K a).natDegree ≤ 2 := by rwa [← IntermediateField.adjoin.finrank hint]
  have hp0 : minpoly K a ≠ 0 := minpoly.ne_zero hint
  have hq : minpoly K a = C ((minpoly K a).coeff 2) * X ^ 2 + C ((minpoly K a).coeff 1) * X
      + C ((minpoly K a).coeff 0) :=
    eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hdeg)
  set c2 := (minpoly K a).coeff 2
  set c1 := (minpoly K a).coeff 1
  set c0 := (minpoly K a).coeff 0
  have hrel : algebraMap K L c2 * a ^ 2 + algebraMap K L c1 * a + algebraMap K L c0 = 0 := by
    have := minpoly.aeval K a
    rw [hq] at this
    simpa using this
  obtain ⟨m, hm⟩ := hsqL a
  obtain ⟨k, hk⟩ := hsqM m
  have ha4 : a ^ 4 = algebraMap K L k := by
    have : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [this, hm, ← map_pow, hk, ← IsScalarTower.algebraMap_apply]
  by_cases hc2 : c2 = 0
  · by_cases hc1 : c1 = 0
    · exfalso
      rw [hc2, hc1] at hrel
      simp only [map_zero, zero_mul, zero_add] at hrel
      have hc0 : c0 = 0 := (map_eq_zero (algebraMap K L)).mp hrel
      apply hp0
      rw [hq, hc2, hc1, hc0]; simp
    · have hne : algebraMap K L c1 ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc1
      have : a = algebraMap K L (-c0 / c1) := by
        rw [map_div₀, map_neg, eq_div_iff hne]
        rw [hc2] at hrel
        simp only [map_zero, zero_mul, zero_add] at hrel
        linear_combination hrel
      rw [this]; exact hK _
  · have hne : algebraMap K L c2 ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hc2
    set e : K := -c1 / c2 with he
    set f : K := -c0 / c2 with hf
    have hrel2 : a ^ 2 = algebraMap K L e * a + algebraMap K L f := by
      rw [he, hf, map_div₀, map_div₀, map_neg, map_neg]
      field_simp
      linear_combination hrel
    by_cases he0 : e = 0
    · rw [he0] at hrel2
      apply hM
      exact ⟨f, by rw [hrel2]; simp⟩
    · have hne3 : algebraMap K L (e ^ 3) ≠ 0 :=
        (map_ne_zero (algebraMap K L)).mpr (pow_ne_zero 3 he0)
      have : a = algebraMap K L ((k - e ^ 2 * f - f ^ 2) / e ^ 3) := by
        rw [map_div₀, eq_div_iff hne3]
        simp only [map_sub, map_mul, map_pow]
        have h4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
        rw [hrel2] at h4
        rw [ha4] at h4
        linear_combination (-(algebraMap K L e) ^ 2) * hrel2 - h4
          - (algebraMap K L e * a * algebraMap K L f) * h2
      rw [this]; exact hK _

/-- Abstract criterion: a degree 8 extension `L/K` in characteristic two, with an intermediate
field `M` of degree 4 below `L` which contains all squares of `L`, whose squares lie in `K`,
and which contains every square root of an element of `K`, has no generating set whose degrees
multiply to `[L : K]`. -/
theorem abstract_crit (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] [CharP L 2] [FiniteDimensional K L]
    (h8 : Module.finrank K L = 8) (h4 : Module.finrank M L = 4)
    (hsqL : ∀ γ : L, ∃ m : M, γ ^ 2 = algebraMap M L m)
    (hsqM : ∀ m : M, ∃ k : K, m ^ 2 = algebraMap K M k)
    (hM : ∀ θ : L, (∃ k : K, θ ^ 2 = algebraMap K L k) → ∃ m : M, θ = algebraMap M L m)
    (s : Finset L) (hs : IntermediateField.adjoin K (s : Set L) = ⊤) :
    Module.finrank K L < ∏ a ∈ s, Module.finrank K (IntermediateField.adjoin K {a}) := by
  classical
  have key := small_deg K M L hsqL hsqM hM
  have hpos : ∀ a : L, 1 ≤ Module.finrank K K⟮a⟯ := fun a => Module.finrank_pos
  set s' := s.filter (fun a => ¬ ∃ m : M, a = algebraMap M L m) with hs'
  have h3 : ∀ a ∈ s', 3 ≤ Module.finrank K K⟮a⟯ := by
    intro a ha
    by_contra hlt
    exact (Finset.mem_filter.mp ha).2 (key a (by omega))
  by_contra hcon
  rw [not_lt, h8] at hcon
  have hcard : s'.card ≤ 1 := by
    by_contra hc
    have e1 : 3 ^ s'.card ≤ ∏ a ∈ s', Module.finrank K K⟮a⟯ := by
      calc 3 ^ s'.card = ∏ _a ∈ s', 3 := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num) h3
    have e2 : ∏ a ∈ s', Module.finrank K K⟮a⟯ ≤ ∏ a ∈ s, Module.finrank K K⟮a⟯ :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) (fun a _ _ => hpos a)
    have e3 : 9 ≤ 3 ^ s'.card := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ s'.card := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  have htop : (M⟮a0⟯ : IntermediateField M L) = ⊤ := by
    have hle : IntermediateField.adjoin K (s : Set L) ≤ (M⟮a0⟯).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      by_cases hm : ∃ m : M, a = algebraMap M L m
      · obtain ⟨m, rfl⟩ := hm
        exact (M⟮a0⟯).algebraMap_mem m
      · have hmem : a ∈ s' := Finset.mem_filter.mpr ⟨ha, hm⟩
        have := ha0 hmem
        rw [Finset.mem_singleton] at this
        subst this
        exact IntermediateField.mem_adjoin_simple_self M a
    rw [hs] at hle
    rw [eq_top_iff]
    intro x _
    exact hle (IntermediateField.mem_top)
  have : Module.Finite M L := Module.Finite.of_restrictScalars_finite K M L
  have hint : IsIntegral M a0 := IsIntegral.of_finite M a0
  have hle2 : Module.finrank M M⟮a0⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    obtain ⟨m, hm⟩ := hsqL a0
    have hdvd : minpoly M a0 ∣ (X ^ 2 - C m) := minpoly.dvd M a0 (by simp [hm])
    have := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by norm_num) m)
    simpa using this
  rw [htop, IntermediateField.finrank_top', h4] at hle2
  omega


section Quad

variable {F : Type} [Field F] [CharP F 2] (c : F)

theorem quad_irred (hc : ∀ d : F, d ^ 2 ≠ c) : Irreducible (X ^ 2 - C c : F[X]) := by
  have hm : (X ^ 2 - C c : F[X]).Monic := monic_X_pow_sub_C c (by norm_num)
  have hd : (X ^ 2 - C c : F[X]).natDegree = 2 := natDegree_X_pow_sub_C
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro d hd'
  rw [mem_roots hm.ne_zero] at hd'
  have : d ^ 2 - c = 0 := by simpa using hd'
  exact hc d (sub_eq_zero.mp this)

theorem quad_two : (2 : AdjoinRoot (X ^ 2 - C c : F[X])) = 0 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have := congrArg (AdjoinRoot.of (X ^ 2 - C c : F[X])) h2
  rw [map_ofNat, map_zero] at this
  exact this

theorem quad_root_sq :
    (AdjoinRoot.root (X ^ 2 - C c : F[X])) ^ 2 = AdjoinRoot.of (X ^ 2 - C c : F[X]) c := by
  have := AdjoinRoot.mk_self (f := (X ^ 2 - C c : F[X]))
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
  exact sub_eq_zero.mp this

theorem quad_repr (θ : AdjoinRoot (X ^ 2 - C c : F[X])) :
    ∃ p q : F, θ = AdjoinRoot.of (X ^ 2 - C c : F[X]) p
      + AdjoinRoot.of (X ^ 2 - C c : F[X]) q * AdjoinRoot.root (X ^ 2 - C c : F[X]) := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective θ
  have hm : (X ^ 2 - C c : F[X]).Monic := monic_X_pow_sub_C c (by norm_num)
  have hd : (X ^ 2 - C c : F[X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hne1 : (X ^ 2 - C c : F[X]) ≠ 1 := by
    intro h; rw [h, natDegree_one] at hd; omega
  have hdeg : (f %ₘ (X ^ 2 - C c)).degree ≤ 1 := by
    have := natDegree_modByMonic_lt f hm hne1
    rw [hd] at this
    exact degree_le_of_natDegree_le (Nat.lt_succ_iff.mp this)
  refine ⟨(f %ₘ (X ^ 2 - C c)).coeff 0, (f %ₘ (X ^ 2 - C c)).coeff 1, ?_⟩
  have h1 := eq_X_add_C_of_degree_le_one hdeg
  have h2 : AdjoinRoot.mk (X ^ 2 - C c) f
      = AdjoinRoot.mk (X ^ 2 - C c) (f %ₘ (X ^ 2 - C c)) := by
    rw [AdjoinRoot.mk_eq_mk]
    refine ⟨f /ₘ (X ^ 2 - C c), ?_⟩
    have := modByMonic_add_div f (X ^ 2 - C c)
    linear_combination -this
  rw [h2]
  conv_lhs => rw [h1]
  simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  ring

theorem quad_unique (p q : F)
    (h : AdjoinRoot.of (X ^ 2 - C c : F[X]) p
      + AdjoinRoot.of (X ^ 2 - C c : F[X]) q * AdjoinRoot.root (X ^ 2 - C c : F[X]) = 0) :
    p = 0 ∧ q = 0 := by
  have h' : AdjoinRoot.mk (X ^ 2 - C c : F[X]) (C q * X + C p) = 0 := by
    simp only [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    linear_combination h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hz : (C q * X + C p : F[X]) = 0 := by
    by_contra hne
    have := natDegree_le_of_dvd h' hne
    rw [natDegree_X_pow_sub_C] at this
    have h1 : (C q * X + C p : F[X]).natDegree ≤ 1 := natDegree_linear_le
    omega
  have hp := congrArg (fun f => f.coeff 0) hz
  have hq := congrArg (fun f => f.coeff 1) hz
  simp at hp hq
  exact ⟨hp, hq⟩

theorem quad_of_inj (p p' : F)
    (h : AdjoinRoot.of (X ^ 2 - C c : F[X]) p = AdjoinRoot.of (X ^ 2 - C c : F[X]) p') :
    p = p' := by
  have := (quad_unique c (p - p') 0 (by rw [map_sub, h]; simp)).1
  exact sub_eq_zero.mp this

theorem quad_sq (p q : F) :
    (AdjoinRoot.of (X ^ 2 - C c : F[X]) p
      + AdjoinRoot.of (X ^ 2 - C c : F[X]) q * AdjoinRoot.root (X ^ 2 - C c : F[X])) ^ 2
      = AdjoinRoot.of (X ^ 2 - C c : F[X]) (p ^ 2 + q ^ 2 * c) := by
  rw [map_add, map_mul, map_pow, map_pow, ← quad_root_sq]
  linear_combination (AdjoinRoot.of (X ^ 2 - C c : F[X]) p * AdjoinRoot.of (X ^ 2 - C c : F[X]) q
    * AdjoinRoot.root (X ^ 2 - C c : F[X])) * quad_two c

theorem quad_finrank : Module.finrank F (AdjoinRoot (X ^ 2 - C c : F[X])) = 2 := by
  have hm : (X ^ 2 - C c : F[X]).Monic := monic_X_pow_sub_C c (by norm_num)
  rw [(AdjoinRoot.powerBasis' hm).finrank]
  simp [natDegree_X_pow_sub_C]

end Quad


/-- `E = F(ρ)` is a quadratic extension of `F` with `ρ ^ 2 = c`, described by normal forms. -/
def IsQuad (F E : Type) [Field F] [Field E] [Algebra F E] (c : F) (ρ : E) : Prop :=
  (∀ θ : E, ∃ p q : F, θ = algebraMap F E p + algebraMap F E q * ρ) ∧
  (∀ p q : F, algebraMap F E p + algebraMap F E q * ρ = 0 → p = 0 ∧ q = 0) ∧
  ρ ^ 2 = algebraMap F E c

theorem isQuad_adjoinRoot {F : Type} [Field F] [CharP F 2] (c : F) [Fact (Irreducible (X ^ 2 - C c : F[X]))] :
    IsQuad F (AdjoinRoot (X ^ 2 - C c : F[X])) c (AdjoinRoot.root (X ^ 2 - C c : F[X])) :=
  ⟨quad_repr c, quad_unique c, quad_root_sq c⟩

section IsQuadLemmas

variable {F E : Type} [Field F] [Field E] [Algebra F E] {c : F} {ρ : E}

theorem IsQuad.repr (h : IsQuad F E c ρ) (θ : E) :
    ∃ p q : F, θ = algebraMap F E p + algebraMap F E q * ρ := h.1 θ

theorem IsQuad.uniq (h : IsQuad F E c ρ) (p q : F)
    (h0 : algebraMap F E p + algebraMap F E q * ρ = 0) : p = 0 ∧ q = 0 := h.2.1 p q h0

theorem IsQuad.root_sq (h : IsQuad F E c ρ) : ρ ^ 2 = algebraMap F E c := h.2.2

theorem IsQuad.sq [CharP E 2] (h : IsQuad F E c ρ) (p q : F) :
    (algebraMap F E p + algebraMap F E q * ρ) ^ 2 = algebraMap F E (p ^ 2 + q ^ 2 * c) := by
  have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  rw [map_add, map_mul, map_pow, map_pow, ← h.root_sq]
  linear_combination (algebraMap F E p * algebraMap F E q * ρ) * h2

end IsQuadLemmas

section Tower

variable {K L1 L2 L3 : Type} [Field K] [Field L1] [Field L2] [Field L3]
  [Algebra K L1] [Algebra L1 L2] [Algebra L2 L3] [Algebra L1 L3] [Algebra K L3]
  [IsScalarTower L1 L2 L3] [IsScalarTower K L1 L3]
  [CharP K 2] [CharP L1 2] [CharP L2 2] [CharP L3 2]
  (x y z : K) (w : L1) (a : L2) (b : L3)

theorem tower_w_not_sq (h1 : IsQuad K L1 z w) : ∀ d : L1, d ^ 2 ≠ w := by
  intro d hd
  obtain ⟨p, q, rfl⟩ := h1.repr d
  rw [h1.sq] at hd
  have := h1.uniq (p ^ 2 + q ^ 2 * z) (-1) (by rw [hd]; simp)
  exact one_ne_zero (neg_eq_zero.mp this.2)

theorem tower_e_not_sq
    (hind : ∀ c0 c1 c2 c3 c4 c5 : K, c0 ^ 2 + c1 ^ 2 * z + c2 ^ 2 * x + c3 ^ 2 * (x * z)
      + c4 ^ 2 * y + c5 ^ 2 * (y * z) = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0)
    (h1 : IsQuad K L1 z w) (h2 : IsQuad L1 L2 w a) :
    ∀ d : L2, d ^ 2 ≠ algebraMap L1 L2 (algebraMap K L1 x * w + algebraMap K L1 y) := by
  intro d hd
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  obtain ⟨P, Q, rfl⟩ := h2.repr d
  rw [h2.sq] at hd
  have hh := (algebraMap L1 L2).injective hd
  obtain ⟨p0, p1, rfl⟩ := h1.repr P
  obtain ⟨q0, q1, rfl⟩ := h1.repr Q
  rw [h1.sq, h1.sq] at hh
  have := h1.uniq (p0 ^ 2 + p1 ^ 2 * z - y) (q0 ^ 2 + q1 ^ 2 * z - x)
    (by simp only [map_sub]; linear_combination hh)
  have := hind q0 q1 1 0 0 0 (by linear_combination this.2 + x * h2K)
  exact one_ne_zero this.2.2.1

theorem tower_sqM (h1 : IsQuad K L1 z w) : ∀ m : L1, ∃ k : K, m ^ 2 = algebraMap K L1 k := by
  intro m
  obtain ⟨p, q, rfl⟩ := h1.repr m
  exact ⟨_, h1.sq p q⟩

theorem tower_sqL (h2 : IsQuad L1 L2 w a)
    (h3 : IsQuad L2 L3 (algebraMap L1 L2 (algebraMap K L1 x * w + algebraMap K L1 y)) b) :
    ∀ γ : L3, ∃ m : L1, γ ^ 2 = algebraMap L1 L3 m := by
  intro γ
  obtain ⟨P, Q, rfl⟩ := h3.repr γ
  obtain ⟨p, q, rfl⟩ := h2.repr P
  obtain ⟨r, s, rfl⟩ := h2.repr Q
  refine ⟨(p ^ 2 + q ^ 2 * w)
    + (r ^ 2 + s ^ 2 * w) * (algebraMap K L1 x * w + algebraMap K L1 y), ?_⟩
  rw [h3.sq, h2.sq, h2.sq, IsScalarTower.algebraMap_apply L1 L2 L3]
  simp only [map_add, map_mul]

theorem tower_aux (h1 : IsQuad K L1 z w) (p' q' r' s' k : K)
    (h : algebraMap K L1 p' + algebraMap K L1 q' * w
      + (algebraMap K L1 r' + algebraMap K L1 s' * w) * (algebraMap K L1 x * w + algebraMap K L1 y)
      = algebraMap K L1 k) : q' + r' * x + s' * y = 0 := by
  have hw := h1.root_sq
  exact (h1.uniq (p' + r' * y + s' * x * z - k) (q' + r' * x + s' * y) (by
    simp only [map_add, map_sub, map_mul]
    linear_combination h - (algebraMap K L1 s' * algebraMap K L1 x) * hw)).2

theorem tower_M
    (hind : ∀ c0 c1 c2 c3 c4 c5 : K, c0 ^ 2 + c1 ^ 2 * z + c2 ^ 2 * x + c3 ^ 2 * (x * z)
      + c4 ^ 2 * y + c5 ^ 2 * (y * z) = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0)
    (h1 : IsQuad K L1 z w) (h2 : IsQuad L1 L2 w a)
    (h3 : IsQuad L2 L3 (algebraMap L1 L2 (algebraMap K L1 x * w + algebraMap K L1 y)) b) :
    ∀ θ : L3, (∃ k : K, θ ^ 2 = algebraMap K L3 k) → ∃ m : L1, θ = algebraMap L1 L3 m := by
  rintro θ ⟨k, h⟩
  obtain ⟨P, Q, rfl⟩ := h3.repr θ
  rw [h3.sq, IsScalarTower.algebraMap_apply K L1 L3, IsScalarTower.algebraMap_apply L1 L2 L3] at h
  have h' := (algebraMap L2 L3).injective h
  obtain ⟨p, q, rfl⟩ := h2.repr P
  obtain ⟨r, s, rfl⟩ := h2.repr Q
  rw [h2.sq, h2.sq, ← map_mul, ← map_add] at h'
  have h'' := (algebraMap L1 L2).injective h'
  obtain ⟨p0, p1, rfl⟩ := h1.repr p
  obtain ⟨q0, q1, rfl⟩ := h1.repr q
  obtain ⟨r0, r1, rfl⟩ := h1.repr r
  obtain ⟨s0, s1, rfl⟩ := h1.repr s
  rw [h1.sq, h1.sq, h1.sq, h1.sq] at h''
  have hu := tower_aux x y z w h1 _ _ _ _ k h''
  obtain ⟨hq0, hq1, hr0, hr1, hs0, hs1⟩ :=
    hind q0 q1 r0 r1 s0 s1 (by linear_combination hu)
  subst hq0 hq1 hr0 hr1 hs0 hs1
  refine ⟨algebraMap K L1 p0 + algebraMap K L1 p1 * w, ?_⟩
  rw [IsScalarTower.algebraMap_apply L1 L2 L3]
  simp

end Tower

section Indep

open MvPolynomial in
theorem three_indep (a b c : MvPolynomial (Fin 3) (ZMod 2))
    (h : a ^ 2 + b ^ 2 * X 0 + c ^ 2 * X 1 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hD : ∀ (i : Fin 3) (t : MvPolynomial (Fin 3) (ZMod 2)), pderiv i (t ^ 2) = 0 := by
    intro i t
    rw [Derivation.leibniz_pow, two_nsmul, CharTwo.add_self_eq_zero]
  have hb : b = 0 := by
    have := congrArg (pderiv (0 : Fin 3)) h
    simpa [Derivation.leibniz, hD, pderiv_X, Pi.single_apply] using this
  have hc : c = 0 := by
    have := congrArg (pderiv (1 : Fin 3)) h
    simpa [Derivation.leibniz, hD, pderiv_X, Pi.single_apply] using this
  subst hb hc
  refine ⟨?_, rfl, rfl⟩
  simpa using h

open MvPolynomial in
theorem poly_indep (r0 r1 r2 r3 r4 r5 : MvPolynomial (Fin 3) (ZMod 2))
    (h : r0 ^ 2 + r1 ^ 2 * X 2 + r2 ^ 2 * X 0 + r3 ^ 2 * (X 0 * X 2) + r4 ^ 2 * X 1
      + r5 ^ 2 * (X 1 * X 2) = 0) :
    r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 := by
  have hD : ∀ (i : Fin 3) (t : MvPolynomial (Fin 3) (ZMod 2)), pderiv i (t ^ 2) = 0 := by
    intro i t
    rw [Derivation.leibniz_pow, two_nsmul, CharTwo.add_self_eq_zero]
  have hz : r1 ^ 2 + r3 ^ 2 * X 0 + r5 ^ 2 * X 1 = 0 := by
    have := congrArg (pderiv (2 : Fin 3)) h
    simp [Derivation.leibniz, hD, pderiv_X, Pi.single_apply] at this
    linear_combination this
  obtain ⟨h1, h3, h5⟩ := three_indep _ _ _ hz
  subst h1 h3 h5
  have h' : r0 ^ 2 + r2 ^ 2 * X 0 + r4 ^ 2 * X 1 = 0 := by linear_combination h
  obtain ⟨h0, h2, h4⟩ := three_indep _ _ _ h'
  exact ⟨h0, rfl, h2, rfl, h4, rfl⟩

end Indep

/-- The polynomial ring `𝔽₂[x, y, z]`. -/
abbrev R0 : Type := MvPolynomial (Fin 3) (ZMod 2)

/-- The base field `K = 𝔽₂(x, y, z)`. -/
abbrev K0 : Type := FractionRing R0

noncomputable def xK : K0 := algebraMap R0 K0 (MvPolynomial.X 0)
noncomputable def yK : K0 := algebraMap R0 K0 (MvPolynomial.X 1)
noncomputable def zK : K0 := algebraMap R0 K0 (MvPolynomial.X 2)

theorem two_K : (2 : K0) = 0 := by exact_mod_cast CharP.cast_eq_zero K0 2

theorem K_indep (c0 c1 c2 c3 c4 c5 : K0)
    (h : c0 ^ 2 + c1 ^ 2 * zK + c2 ^ 2 * xK + c3 ^ 2 * (xK * zK) + c4 ^ 2 * yK
      + c5 ^ 2 * (yK * zK) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R0)
    ![c0, c1, c2, c3, c4, c5]
  have hbne : algebraMap R0 K0 (b : R0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R0 K0)).mpr (nonZeroDivisors.ne_zero b.2)
  obtain ⟨r0, hr0⟩ := hb 0
  obtain ⟨r1, hr1⟩ := hb 1
  obtain ⟨r2, hr2⟩ := hb 2
  obtain ⟨r3, hr3⟩ := hb 3
  obtain ⟨r4, hr4⟩ := hb 4
  obtain ⟨r5, hr5⟩ := hb 5
  have e0 : algebraMap R0 K0 r0 = algebraMap R0 K0 b * c0 := by rw [hr0, Algebra.smul_def]; rfl
  have e1 : algebraMap R0 K0 r1 = algebraMap R0 K0 b * c1 := by rw [hr1, Algebra.smul_def]; rfl
  have e2 : algebraMap R0 K0 r2 = algebraMap R0 K0 b * c2 := by rw [hr2, Algebra.smul_def]; rfl
  have e3 : algebraMap R0 K0 r3 = algebraMap R0 K0 b * c3 := by rw [hr3, Algebra.smul_def]; rfl
  have e4 : algebraMap R0 K0 r4 = algebraMap R0 K0 b * c4 := by rw [hr4, Algebra.smul_def]; rfl
  have e5 : algebraMap R0 K0 r5 = algebraMap R0 K0 b * c5 := by rw [hr5, Algebra.smul_def]; rfl
  have hpoly : algebraMap R0 K0 (r0 ^ 2 + r1 ^ 2 * MvPolynomial.X 2 + r2 ^ 2 * MvPolynomial.X 0
      + r3 ^ 2 * (MvPolynomial.X 0 * MvPolynomial.X 2) + r4 ^ 2 * MvPolynomial.X 1
      + r5 ^ 2 * (MvPolynomial.X 1 * MvPolynomial.X 2)) = 0 := by
    simp only [map_add, map_mul, map_pow, e0, e1, e2, e3, e4, e5]
    unfold xK yK zK at h
    linear_combination (algebraMap R0 K0 b) ^ 2 * h
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ :=
    poly_indep _ _ _ _ _ _ (IsFractionRing.injective R0 K0 (hpoly.trans (map_zero _).symm))
  rw [z0, map_zero] at e0
  rw [z1, map_zero] at e1
  rw [z2, map_zero] at e2
  rw [z3, map_zero] at e3
  rw [z4, map_zero] at e4
  rw [z5, map_zero] at e5
  have f : ∀ c : K0, 0 = algebraMap R0 K0 b * c → c = 0 := fun c hc =>
    (mul_eq_zero.mp hc.symm).resolve_left hbne
  exact ⟨f _ e0, f _ e1, f _ e2, f _ e3, f _ e4, f _ e5⟩

theorem z_not_sq : ∀ d : K0, d ^ 2 ≠ zK := by
  intro d hd
  have := K_indep d 1 0 0 0 0 (by linear_combination hd + zK * two_K)
  exact one_ne_zero this.2.1

/-- `K(w)` with `w ^ 2 = z`. -/
abbrev L1 : Type := AdjoinRoot (X ^ 2 - C zK : K0[X])

instance fact1 : Fact (Irreducible (X ^ 2 - C zK : K0[X])) := ⟨quad_irred zK z_not_sq⟩

instance char1 : CharP L1 2 := charP_of_injective_algebraMap (algebraMap K0 L1).injective 2

noncomputable abbrev w1 : L1 := AdjoinRoot.root (X ^ 2 - C zK : K0[X])

theorem q1 : IsQuad K0 L1 zK w1 := isQuad_adjoinRoot zK

/-- `K(a)` with `a ^ 2 = w`, so `a ^ 4 = z`. -/
abbrev L2 : Type := AdjoinRoot (X ^ 2 - C w1 : L1[X])

instance fact2 : Fact (Irreducible (X ^ 2 - C w1 : L1[X])) :=
  ⟨quad_irred w1 (tower_w_not_sq zK w1 q1)⟩

instance char2 : CharP L2 2 := charP_of_injective_algebraMap (algebraMap L1 L2).injective 2

noncomputable abbrev a2 : L2 := AdjoinRoot.root (X ^ 2 - C w1 : L1[X])

theorem q2 : IsQuad L1 L2 w1 a2 := isQuad_adjoinRoot w1

/-- The element `x * w + y = x * a ^ 2 + y`, seen in `K(a)`. -/
noncomputable abbrev e2 : L2 :=
  algebraMap L1 L2 (algebraMap K0 L1 xK * w1 + algebraMap K0 L1 yK)

/-- `L = K(a, b)` with `b ^ 2 = x * a ^ 2 + y`. -/
abbrev L3 : Type := AdjoinRoot (X ^ 2 - C e2 : L2[X])

instance fact3 : Fact (Irreducible (X ^ 2 - C e2 : L2[X])) :=
  ⟨quad_irred e2 (tower_e_not_sq xK yK zK w1 a2 K_indep q1 q2)⟩

instance char3 : CharP L3 2 := charP_of_injective_algebraMap (algebraMap L2 L3).injective 2

noncomputable abbrev b3 : L3 := AdjoinRoot.root (X ^ 2 - C e2 : L2[X])

theorem q3 : IsQuad L2 L3 e2 b3 := isQuad_adjoinRoot e2


theorem hsqM : ∀ m : L1, ∃ k : K0, m ^ 2 = algebraMap K0 L1 k := tower_sqM zK w1 q1

theorem hsqL : ∀ γ : L3, ∃ m : L1, γ ^ 2 = algebraMap L1 L3 m :=
  tower_sqL xK yK w1 a2 b3 q2 q3

theorem hM : ∀ θ : L3, (∃ k : K0, θ ^ 2 = algebraMap K0 L3 k) → ∃ m : L1, θ = algebraMap L1 L3 m :=
  tower_M xK yK zK w1 a2 b3 K_indep q1 q2 q3

theorem fr13 : Module.finrank L1 L3 = 4 := by
  rw [← Module.finrank_mul_finrank L1 L2 L3, quad_finrank w1, quad_finrank e2]

theorem fr03 : Module.finrank K0 L3 = 8 := by
  rw [← Module.finrank_mul_finrank K0 L1 L3, quad_finrank zK, fr13]

theorem fin03 : FiniteDimensional K0 L3 :=
  Module.finite_of_finrank_pos (by rw [fr03]; norm_num)

theorem abstract_pi (K M L : Type) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
    [Algebra K L] [IsScalarTower K M L] [CharP K 2]
    (hsqL : ∀ γ : L, ∃ m : M, γ ^ 2 = algebraMap M L m)
    (hsqM : ∀ m : M, ∃ k : K, m ^ 2 = algebraMap K M k) : IsPurelyInseparable K L := by
  rw [isPurelyInseparable_iff_pow_mem K 2]
  intro γ
  obtain ⟨m, hm⟩ := hsqL γ
  obtain ⟨k, hk⟩ := hsqM m
  refine ⟨2, ?_⟩
  rw [RingHom.mem_range]
  refine ⟨k, ?_⟩
  rw [IsScalarTower.algebraMap_apply K M L, ← hk, map_pow, ← hm]
  ring

theorem pi03 : IsPurelyInseparable K0 L3 := abstract_pi K0 L1 L3 hsqL hsqM

end OMA.MO258887

theorem OMA.solution : type_of% @OMA.S_mo_258887.main := by
  haveI := OMA.MO258887.fin03
  exact ⟨OMA.MO258887.K0, OMA.MO258887.L3, inferInstance, inferInstance, inferInstance,
    OMA.MO258887.fin03, OMA.MO258887.pi03, fun s hs => OMA.MO258887.abstract_crit OMA.MO258887.K0 OMA.MO258887.L1
      OMA.MO258887.L3 OMA.MO258887.fr03 OMA.MO258887.fr13 OMA.MO258887.hsqL OMA.MO258887.hsqM
      OMA.MO258887.hM s hs⟩
