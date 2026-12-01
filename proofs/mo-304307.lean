import OMAStatements.S_mo_304307
import Mathlib

namespace OMA.MO304307

open Submodule Module

section general

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

lemma mem2 {a b q : M} : q ∈ span ℝ (Set.range ![a, b]) ↔ ∃ s t : ℝ, s • a + t • b = q := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩
  · rintro ⟨s, t, h⟩
    exact ⟨![s, t], by simpa [Fin.sum_univ_two] using h⟩

lemma fr3 (a b c : M) : finrank ℝ (span ℝ (Set.range ![a, b, c])) ≤ 3 := by
  have := finrank_range_le_card (R := ℝ) ![a, b, c]
  simpa [Set.finrank] using this

instance fd3 (a b c : M) : FiniteDimensional ℝ (span ℝ (Set.range ![a, b, c])) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

lemma inter (H S T : Submodule ℝ M) [FiniteDimensional ℝ H] (hS : S ≤ H) (hT : T ≤ H)
    (hH : finrank ℝ H ≤ 3) (h2S : finrank ℝ S = 2) (h2T : finrank ℝ T = 2) :
    ∃ q, q ≠ 0 ∧ q ∈ S ∧ q ∈ T := by
  have : FiniteDimensional ℝ S := Submodule.finiteDimensional_of_le hS
  have : FiniteDimensional ℝ T := Submodule.finiteDimensional_of_le hT
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 : finrank ℝ (S ⊔ T : Submodule ℝ M) ≤ finrank ℝ H := Submodule.finrank_mono (sup_le hS hT)
  have h3 : S ⊓ T ≠ ⊥ := by
    intro h
    rw [h] at h1
    simp at h1
    omega
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨q, hq0, hq.1, hq.2⟩

lemma span_two (S : Submodule ℝ M) [FiniteDimensional ℝ S] (h2 : finrank ℝ S = 2) {q1 q2 : M}
    (h1 : q1 ∈ S) (h2' : q2 ∈ S) (hq1 : q1 ≠ 0) (hne : q2 ∉ span ℝ {q1}) :
    S ≤ span ℝ (Set.range ![q1, q2]) := by
  have li : LinearIndependent ℝ ![q1, q2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hne
      rw [Submodule.mem_span_singleton]
      refine ⟨-(t⁻¹ * s), ?_⟩
      have h := congrArg (fun z => t⁻¹ • z) hst
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero] at h
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_right h).symm
    subst ht
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hq1, rfl⟩
  have eq := finrank_span_eq_card li
  have le : span ℝ (Set.range ![q1, q2]) ≤ S := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2'
  exact (Submodule.eq_of_le_of_finrank_le le (by rw [eq, h2]; simp)).ge

end general

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- homogeneous lift of a point -/
def lift (v : V) : V × ℝ := (v, 1)

lemma lift_mem3 {a b c p : V} (h : p ∈ affineSpan ℝ {a, b, c}) :
    lift p ∈ span ℝ (Set.range ![lift a, lift b, lift c]) := by
  refine affineSpan_induction h ?_ ?_
  · intro x hx
    rcases hx with rfl | rfl | rfl
    · exact subset_span ⟨0, rfl⟩
    · exact subset_span ⟨1, rfl⟩
    · exact subset_span ⟨2, rfl⟩
  · intro t u v w hu hv hw
    have : lift (t • (u -ᵥ v) +ᵥ w) = t • lift u - t • lift v + lift w := by
      refine Prod.ext ?_ ?_
      · simp [lift, smul_sub]
      · simp [lift]
    rw [this]
    exact add_mem (sub_mem (smul_mem _ _ hu) (smul_mem _ _ hv)) hw

lemma lift_pair {P Q : V} (h : P ≠ Q) : LinearIndependent ℝ ![lift P, lift Q] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have c1 : s • P + t • Q = 0 := by simpa [lift] using congrArg Prod.fst hst
  have c2 : s + t = 0 := by simpa [lift] using congrArg Prod.snd hst
  have ht : t = -s := by linarith
  subst ht
  have : s • (P - Q) = 0 := by rw [smul_sub]; rw [neg_smul] at c1; exact sub_eq_zero.2 (by
    exact (add_neg_eq_zero.1 c1))
  rcases smul_eq_zero.1 this with h0 | h0
  · exact ⟨h0, by simp [h0]⟩
  · exact absurd (sub_eq_zero.1 h0) h

lemma fr2 {P Q : V} (h : P ≠ Q) : finrank ℝ (span ℝ (Set.range ![lift P, lift Q])) = 2 := by
  rw [finrank_span_eq_card (lift_pair h)]
  simp

lemma inner_lt_one {P Q : V} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (h : P ≠ Q) : (inner ℝ (P) (Q)) < 1 := by
  have h1 : (inner ℝ (P) (Q)) ≤ 1 := by
    have := real_inner_le_norm P Q
    rwa [hP, hQ, mul_one] at this
  exact lt_of_le_of_ne h1 fun h2 => h ((inner_eq_one_iff_of_norm_eq_one hP hQ).1 h2)

lemma lift_triple {D E F : V} (hD : ‖D‖ = 1) (hE : ‖E‖ = 1) (hF : ‖F‖ = 1) (hDE : D ≠ E)
    (hEF : E ≠ F) (hFD : F ≠ D) : LinearIndependent ℝ ![lift D, lift E, lift F] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have c1 : g 0 • D + g 1 • E + g 2 • F = 0 := by simpa [lift] using congrArg Prod.fst hg
  have c2 : g 0 + g 1 + g 2 = 0 := by simpa [lift] using congrArg Prod.snd hg
  have p1 := inner_lt_one hD hE hDE
  have q1 := inner_lt_one hE hF hEF
  have r1 := inner_lt_one hF hD hFD
  have e1 : g 0 + g 1 * (inner ℝ (D) (E)) + g 2 * (inner ℝ (F) (D)) = 0 := by
    have := congrArg (fun z => (inner ℝ (D) (z))) c1
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hD,
      real_inner_comm D F] using this
  have e2 : g 0 * (inner ℝ (D) (E)) + g 1 + g 2 * (inner ℝ (E) (F)) = 0 := by
    have := congrArg (fun z => (inner ℝ (E) (z))) c1
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hE,
      real_inner_comm E D] using this
  have e3 : g 0 * (inner ℝ (F) (D)) + g 1 * (inner ℝ (E) (F)) + g 2 = 0 := by
    have := congrArg (fun z => (inner ℝ (F) (z))) c1
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hF,
      real_inner_comm F E] using this
  set p := (inner ℝ (D) (E))
  set q := (inner ℝ (E) (F))
  set r := (inner ℝ (F) (D))
  have E1 : g 1 * (1 - p) + g 2 * (1 - r) = 0 := by linarith
  have E2 : g 0 * (1 - p) + g 2 * (1 - q) = 0 := by linarith
  have E3 : g 0 * (1 - r) + g 1 * (1 - q) = 0 := by linarith
  have h2 : g 2 * ((1 - q) * (1 - r)) * 2 = 0 := by
    linear_combination (1 - r) * E2 + (1 - q) * E1 - (1 - p) * E3
  have g2 : g 2 = 0 := by
    have hpos : 0 < (1 - q) * (1 - r) := mul_pos (by linarith) (by linarith)
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hpos.ne'
    · norm_num at h
  have g1 : g 1 = 0 := by
    rw [g2] at E1
    have : g 1 * (1 - p) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have g0 : g 0 = 0 := by linarith
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

lemma extract {D X : V} (hD : ‖D‖ = 1) (hX : ‖X‖ = 1) (h1 : X ≠ D) (h2 : X ≠ -D) {q : V × ℝ}
    (hq : q ∈ span ℝ (Set.range ![lift D, lift X])) (hq0 : q ≠ 0) :
    q.1 ≠ 0 ∧ q.1 ∈ span ℝ {D, X} := by
  obtain ⟨s, t, rfl⟩ := mem2.1 hq
  have e1 : (s • lift D + t • lift X).1 = s • D + t • X := by simp [lift]
  rw [e1]
  refine ⟨?_, Submodule.mem_span_pair.2 ⟨s, t, rfl⟩⟩
  intro h0
  have t1 : (inner ℝ (D) (X)) ≠ 1 := fun h => h1 ((inner_eq_one_iff_of_norm_eq_one hD hX).1 h).symm
  have t2 : (inner ℝ (D) (X)) ≠ -1 := fun h => h2 (by
    have := (inner_eq_neg_one_iff_of_norm_eq_one hD hX).1 h
    rw [this, neg_neg])
  have i1 : s + t * (inner ℝ (D) (X)) = 0 := by
    have := congrArg (fun z => (inner ℝ (D) (z))) h0
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hD] using this
  have i2 : s * (inner ℝ (D) (X)) + t = 0 := by
    have := congrArg (fun z => (inner ℝ (X) (z))) h0
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hX,
      real_inner_comm X D] using this
  set r := (inner ℝ (D) (X))
  have hs : s = 0 := by
    have h3 : s * ((1 - r) * (1 + r)) = 0 := by linear_combination i1 - r * i2
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (by linarith) t1
      · exact absurd (by linarith) t2
  have ht : t = 0 := by
    rw [hs] at i2
    simpa using i2
  apply hq0
  simp [hs, ht]

lemma four {A B C D : V} (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : ‖D‖ = 1)
    (hABC : LinearIndependent ℝ ![A, B, C]) (hDs : D ∈ span ℝ {B, C}) (hDB : D ≠ B) (hDC : D ≠ C)
    (H : Submodule ℝ (V × ℝ)) [FiniteDimensional ℝ H] (hH : finrank ℝ H ≤ 3)
    (ha : lift A ∈ H) (hb : lift B ∈ H) (hc : lift C ∈ H) (hd : lift D ∈ H) : False := by
  have hnl : ¬ LinearIndependent ℝ ![lift A, lift B, lift C, lift D] := by
    intro li
    have h4 := finrank_span_eq_card li
    have le : span ℝ (Set.range ![lift A, lift B, lift C, lift D]) ≤ H := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have := Submodule.finrank_mono le
    simp at h4
    omega
  rw [Fintype.not_linearIndependent_iff] at hnl
  obtain ⟨g, hg, i, hi⟩ := hnl
  rw [Fin.sum_univ_four] at hg
  obtain ⟨d1, d2, rfl⟩ := Submodule.mem_span_pair.1 hDs
  have c1 : g 0 • A + g 1 • B + g 2 • C + g 3 • (d1 • B + d2 • C) = 0 := by
    simpa [lift] using congrArg Prod.fst hg
  have c2 : g 0 + g 1 + g 2 + g 3 = 0 := by simpa [lift] using congrArg Prod.snd hg
  have key0 : g 0 • A + (g 1 + g 3 * d1) • B + (g 2 + g 3 * d2) • C = 0 := by
    rw [← c1]
    module
  have li := Fintype.linearIndependent_iff.1 hABC ![g 0, g 1 + g 3 * d1, g 2 + g 3 * d2] (by
    rw [Fin.sum_univ_three]
    simpa using key0)
  have z0 : g 0 = 0 := by simpa using li 0
  have z1 : g 1 + g 3 * d1 = 0 := by simpa using li 1
  have z2 : g 2 + g 3 * d2 = 0 := by simpa using li 2
  by_cases h3 : g 3 = 0
  · rw [h3] at z1 z2
    simp only [zero_mul, add_zero] at z1 z2
    fin_cases i
    · exact hi z0
    · exact hi z1
    · exact hi z2
    · exact hi h3
  · have hd12 : d1 + d2 = 1 := by
      have : g 3 * (1 - d1 - d2) = 0 := by linear_combination c2 - z0 - z1 - z2
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h3
      · linarith
    have hn : (inner ℝ (d1 • B + d2 • C) (d1 • B + d2 • C)) = 1 := by
      rw [real_inner_self_eq_norm_sq, hD]; norm_num
    have hn2 : d1 ^ 2 + 2 * d1 * d2 * (inner ℝ (B) (C)) + d2 ^ 2 = 1 := by
      rw [← hn]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hB, hC, real_inner_comm B C, RCLike.conj_to_real]
      ring
    have hd1 : d1 = 1 - d2 := by linarith
    subst hd1
    have key : d2 * (1 - d2) * ((inner ℝ (B) (C)) - 1) = 0 := by linear_combination hn2 / 2
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · apply hDB
        simp [h]
      · apply hDC
        have : d2 = 1 := by linarith
        simp [this]
    · have hin : inner ℝ B C = 1 := by linarith
      have hBC : B = C := (inner_eq_one_iff_of_norm_eq_one hB hC).1 hin
      apply hDB
      rw [← hBC, ← add_smul]
      simp

theorem core {A B C D E F X Y Z : V}
    (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hABC : LinearIndependent ℝ ![A, B, C])
    (hD : ‖D‖ = 1) (hE : ‖E‖ = 1) (hF : ‖F‖ = 1)
    (hDs : D ∈ span ℝ {B, C})
    (hEF : E ≠ F) (hFD : F ≠ D) (hDB : D ≠ B) (hCD : C ≠ D) (hDE : D ≠ E)
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1)
    (hXB : X ∈ affineSpan ℝ {B, F, D}) (hXC : X ∈ affineSpan ℝ {C, D, E}) (hXD : X ≠ D)
    (hXD' : X ≠ -D)
    (hYC : Y ∈ affineSpan ℝ {C, D, E}) (hYA : Y ∈ affineSpan ℝ {A, E, F}) (hYE : Y ≠ E)
    (hYE' : Y ≠ -E)
    (hZA : Z ∈ affineSpan ℝ {A, E, F}) (hZB : Z ∈ affineSpan ℝ {B, F, D}) (hZF : Z ≠ F)
    (hZF' : Z ≠ -F) :
    ∃ P : V, ‖P‖ = 1 ∧ P ∈ span ℝ {D, X} ∧ P ∈ span ℝ {E, Y} ∧ P ∈ span ℝ {F, Z} := by
  set HA := span ℝ (Set.range ![lift A, lift E, lift F]) with hHA
  set HB := span ℝ (Set.range ![lift B, lift F, lift D]) with hHB
  set HC := span ℝ (Set.range ![lift C, lift D, lift E]) with hHC
  set LX := span ℝ (Set.range ![lift D, lift X]) with hLX
  set LY := span ℝ (Set.range ![lift E, lift Y]) with hLY
  set LZ := span ℝ (Set.range ![lift F, lift Z]) with hLZ
  -- generators
  have aA : lift A ∈ HA := subset_span ⟨0, rfl⟩
  have eA : lift E ∈ HA := subset_span ⟨1, rfl⟩
  have fA : lift F ∈ HA := subset_span ⟨2, rfl⟩
  have bB : lift B ∈ HB := subset_span ⟨0, rfl⟩
  have fB : lift F ∈ HB := subset_span ⟨1, rfl⟩
  have dB : lift D ∈ HB := subset_span ⟨2, rfl⟩
  have cC : lift C ∈ HC := subset_span ⟨0, rfl⟩
  have dC : lift D ∈ HC := subset_span ⟨1, rfl⟩
  have eC : lift E ∈ HC := subset_span ⟨2, rfl⟩
  have xB : lift X ∈ HB := lift_mem3 hXB
  have xC : lift X ∈ HC := lift_mem3 hXC
  have yC : lift Y ∈ HC := lift_mem3 hYC
  have yA : lift Y ∈ HA := lift_mem3 hYA
  have zA : lift Z ∈ HA := lift_mem3 hZA
  have zB : lift Z ∈ HB := lift_mem3 hZB
  have le2 : ∀ {H : Submodule ℝ (V × ℝ)} {u v : V × ℝ}, u ∈ H → v ∈ H →
      span ℝ (Set.range ![u, v]) ≤ H := by
    intro H u v hu hv
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  have XB : LX ≤ HB := le2 dB xB
  have XC : LX ≤ HC := le2 dC xC
  have YC : LY ≤ HC := le2 eC yC
  have YA : LY ≤ HA := le2 eA yA
  have ZA : LZ ≤ HA := le2 fA zA
  have ZB : LZ ≤ HB := le2 fB zB
  have fX : finrank ℝ LX = 2 := fr2 (Ne.symm hXD)
  have fY : finrank ℝ LY = 2 := fr2 (Ne.symm hYE)
  have fZ : finrank ℝ LZ = 2 := fr2 (Ne.symm hZF)
  have fHA : finrank ℝ HA ≤ 3 := fr3 _ _ _
  have fHB : finrank ℝ HB ≤ 3 := fr3 _ _ _
  have fHC : finrank ℝ HC ≤ 3 := fr3 _ _ _
  have : FiniteDimensional ℝ HA := fd3 _ _ _
  have : FiniteDimensional ℝ HB := fd3 _ _ _
  have : FiniteDimensional ℝ HC := fd3 _ _ _
  have : FiniteDimensional ℝ LX := Submodule.finiteDimensional_of_le XB
  have : FiniteDimensional ℝ LY := Submodule.finiteDimensional_of_le YC
  have : FiniteDimensional ℝ LZ := Submodule.finiteDimensional_of_le ZA
  obtain ⟨qZ, qZ0, qZX, qZY⟩ := inter HC LX LY XC YC fHC fX fY
  obtain ⟨qX, qX0, qXY, qXZ⟩ := inter HA LY LZ YA ZA fHA fY fZ
  obtain ⟨qY, qY0, qYZ, qYX⟩ := inter HB LZ LX ZB XB fHB fZ fX
  -- a common nonzero vector gives the point
  have finish : ∀ q : V × ℝ, q ≠ 0 → q ∈ LX → q ∈ LY → q ∈ LZ →
      ∃ P : V, ‖P‖ = 1 ∧ P ∈ span ℝ {D, X} ∧ P ∈ span ℝ {E, Y} ∧ P ∈ span ℝ {F, Z} := by
    intro q q0 hx hy hz
    obtain ⟨n0, mX⟩ := extract hD hX hXD hXD' hx q0
    obtain ⟨-, mY⟩ := extract hE hY hYE hYE' hy q0
    obtain ⟨-, mZ⟩ := extract hF hZ hZF hZF' hz q0
    refine ⟨‖q.1‖⁻¹ • q.1, ?_, smul_mem _ _ mX, smul_mem _ _ mY, smul_mem _ _ mZ⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n0)]
  by_cases c1 : qZ ∈ LZ
  · exact finish qZ qZ0 qZX qZY c1
  by_cases c2 : qX ∈ LX
  · exact finish qX qX0 c2 qXY qXZ
  by_cases c3 : qY ∈ LY
  · exact finish qY qY0 qYX c3 qYZ
  exfalso
  -- the three lines span a common 3-space: all planes coincide
  have sX : LX ≤ span ℝ (Set.range ![qY, qZ]) :=
    span_two LX fX qYX qZX qY0 fun h => c1 ((span_singleton_le_iff_mem _ _).2 qYZ h)
  have sY : LY ≤ span ℝ (Set.range ![qZ, qX]) :=
    span_two LY fY qZY qXY qZ0 fun h => c2 ((span_singleton_le_iff_mem _ _).2 qZX h)
  have sZ : LZ ≤ span ℝ (Set.range ![qX, qY]) :=
    span_two LZ fZ qXZ qYZ qX0 fun h => c3 ((span_singleton_le_iff_mem _ _).2 qXY h)
  have dA : lift D ∈ HA := le2 (ZA qYZ) (YA qZY) (sX (subset_span ⟨0, rfl⟩))
  have eB : lift E ∈ HB := le2 (XB qZX) (ZB qXZ) (sY (subset_span ⟨0, rfl⟩))
  have fC : lift F ∈ HC := le2 (YC qXY) (XC qYX) (sZ (subset_span ⟨0, rfl⟩))
  set S := span ℝ (Set.range ![lift D, lift E, lift F]) with hS
  have fS : finrank ℝ S = 3 := by
    rw [hS, finrank_span_eq_card (lift_triple hD hE hF hDE hEF hFD)]
    simp
  have le3 : ∀ {H : Submodule ℝ (V × ℝ)}, lift D ∈ H → lift E ∈ H → lift F ∈ H → S ≤ H := by
    intro H h1 h2 h3
    rw [hS, span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have SA : S ≤ HA := le3 dA eA fA
  have SB : S = HB := Submodule.eq_of_le_of_finrank_le (le3 dB eB fB) (by rw [fS]; exact fHB)
  have SC : S = HC := Submodule.eq_of_le_of_finrank_le (le3 dC eC fC) (by rw [fS]; exact fHC)
  have bA : lift B ∈ HA := SA (SB ▸ bB)
  have cA : lift C ∈ HA := SA (SC ▸ cC)
  exact four hB hC hD hABC hDs hDB (Ne.symm hCD) HA fHA aA bA cA dA

end OMA.MO304307

open OMA.MO304307 in
theorem OMA.solution : type_of% @OMA.S_mo_304307.main := by
  intro n A B C D E F X Y Z hA hB hC hABC hD hE hF hDs hEs hFs hAE hEF hFA hBF hFD hDB hCD hDE hEC
    hX hY hZ hXB hXC hXD hXD' hYC hYA hYE hYE' hZA hZB hZF hZF'
  exact core hB hC hABC hD hE hF hDs hEF hFD hDB hCD hDE hX hY hZ hXB hXC hXD hXD' hYC hYA hYE
    hYE' hZA hZB hZF hZF'
