import OMAStatements.S_mo_186198
import Mathlib.RingTheory.PowerSeries.Basic
-- Proof (proverW67): Hartogs is a coefficient shift; products are transported to `ℤ⟦X⟧⟦X⟧`
-- (`toPS`), where `x^a` is `X^a` and the matrix identities are ring identities; strictly perfect
-- complexes have `d0 = d1` since `mulXpow a` is injective, so both fibre complexes agree.

namespace OMA.MO186198W67
open OMA.S_mo_186198

theorem mulXpow_inj {a : ℕ} {p q : Poly2} (h : mulXpow a p = mulXpow a q) : p = q := by
  funext i j
  have := congrFun (congrFun h (i + a)) j
  simpa [mulXpow] using this

theorem hartogs (p q : Poly2) (a b : ℕ) (hp : IsPoly2 p)
    (h : mulYpow b p = mulXpow a q) :
    ∃ g : Poly2, IsPoly2 g ∧ mulXpow a g = p ∧ mulYpow b g = q ∧
      ∀ g' : Poly2, mulXpow a g' = p → mulYpow b g' = q → g' = g := by
  have hlow : ∀ i j, i < a → p i j = 0 := by
    intro i j hi
    have := congrFun (congrFun h i) (j + b)
    simpa [mulYpow, mulXpow, Nat.not_le.mpr hi] using this
  have hg : mulXpow a (fun i j => p (i + a) j) = p := by
    funext i j
    simp only [mulXpow]
    split_ifs with hi
    · rw [Nat.sub_add_cancel hi]
    · exact (hlow i j (by omega)).symm
  refine ⟨fun i j => p (i + a) j, ?_, hg, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hp
    exact ⟨d, fun i j hij => hd (i + a) j (by omega)⟩
  · funext i j
    have := congrFun (congrFun h (i + a)) j
    simpa [mulYpow, mulXpow] using this
  · intro g' h1 _
    exact mulXpow_inj (h1.trans hg.symm)

/-! ## transport to `ℤ⟦X⟧⟦X⟧` -/

noncomputable def toPS (p : Poly2) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => p i j

@[simp] theorem coeff_toPS (p : Poly2) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (toPS p)) = p i j := by
  simp [toPS]

theorem toPS_inj {p q : Poly2} (h : toPS p = toPS q) : p = q := by
  funext i j
  rw [← coeff_toPS p, ← coeff_toPS q, h]

theorem intSum_eq (n : ℕ) (f : ℕ → ℤ) : intSum n f = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

theorem toPS_mul (p q : Poly2) : toPS (polyMul p q) = toPS p * toPS q := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  simp only [coeff_toPS, polyMul, intSum_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Nat.succ_eq_add_one]

theorem toPS_mulXpow (a : ℕ) (p : Poly2) : toPS (mulXpow a p) = PowerSeries.X ^ a * toPS p := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [PowerSeries.coeff_X_pow_mul', coeff_toPS]
  simp only [mulXpow]
  split_ifs <;> simp

theorem toPS_mulYpow (b : ℕ) (p : Poly2) :
    toPS (mulYpow b p) = PowerSeries.C (PowerSeries.X ^ b) * toPS p := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_toPS]
  simp only [mulYpow]
  split_ifs <;> simp

theorem toPS_add (p q : Poly2) : toPS (polyAdd p q) = toPS p + toPS q := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  simp [polyAdd]

theorem toPS_neg (p : Poly2) : toPS (polyNeg p) = - toPS p := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  simp [polyNeg]

theorem toPS_zero : toPS polyZero = 0 := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  simp [polyZero]

theorem toPS_one : toPS polyOne = 1 := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [coeff_toPS, PowerSeries.coeff_one]
  simp only [polyOne]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, PowerSeries.coeff_one]

theorem toPS_X : toPS polyX = PowerSeries.X := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [coeff_toPS, PowerSeries.coeff_X]
  simp only [polyX]
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp [hi, hj, PowerSeries.coeff_one]

theorem toPS_Y : toPS polyY = PowerSeries.C PowerSeries.X := by
  refine PowerSeries.ext fun i => PowerSeries.ext fun j => ?_
  rw [coeff_toPS, PowerSeries.coeff_C]
  simp only [polyY]
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;> simp [hi, hj, PowerSeries.coeff_X]

theorem toPS_sumRange (n : ℕ) (f : ℕ → Poly2) :
    toPS (polySumRange n f) = ∑ t ∈ Finset.range n, toPS (f t) := by
  induction n with
  | zero => simp [polySumRange, toPS_zero]
  | succ n ih => rw [polySumRange, toPS_add, ih, Finset.sum_range_succ]

theorem toPS_matMul {m k n : ℕ} (A : Fin m → Fin k → Poly2) (B : Fin k → Fin n → Poly2)
    (i : Fin m) (j : Fin n) :
    toPS (polyMatMul A B i j) = ∑ t : Fin k, toPS (A i t) * toPS (B t j) := by
  simp only [polyMatMul, toPS_sumRange]
  rw [Finset.sum_range (fun t => toPS (if ht : t < k then polyMul (A i ⟨t, ht⟩) (B ⟨t, ht⟩ j)
    else polyZero))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dif_pos t.isLt, toPS_mul]

theorem matMul_mulXpow {m k n : ℕ} (a b : ℕ) (A : Fin m → Fin k → Poly2)
    (B : Fin k → Fin n → Poly2) :
    polyMatMul (fun i j => mulXpow a (A i j)) (fun i j => mulXpow b (B i j)) =
      fun i j => mulXpow (a + b) (polyMatMul A B i j) := by
  funext i j
  apply toPS_inj
  simp only [toPS_matMul, toPS_mulXpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem part2 (r : ℕ) (B : GluedBundle r) :
    ∃ (H Hinv : Fin r → Fin r → Poly2),
        (∀ i j, IsPoly2 (H i j) ∧ IsPoly2 (Hinv i j)) ∧
        (∀ i j, mulXpow B.ax (H i j) = B.Gx i j ∧ mulYpow B.by_ (H i j) = B.Gy i j) ∧
        (∀ i j, mulXpow B.invAx (Hinv i j) = B.invGx i j ∧
          mulYpow B.invBy (Hinv i j) = B.invGy i j) ∧
        polyMatMul H Hinv = polyMatId r ∧
        polyMatMul Hinv H = polyMatId r := by
  choose H hH using fun i j =>
    hartogs (B.Gx i j) (B.Gy i j) B.ax B.by_ (B.Gx_poly i j) (B.agree i j)
  choose K hK using fun i j =>
    hartogs (B.invGx i j) (B.invGy i j) B.invAx B.invBy (B.invGx_poly i j) (B.invAgree i j)
  have hGx : B.Gx = fun i j => mulXpow B.ax (H i j) :=
    funext fun i => funext fun j => ((hH i j).2.1).symm
  have hGi : B.invGx = fun i j => mulXpow B.invAx (K i j) :=
    funext fun i => funext fun j => ((hK i j).2.1).symm
  refine ⟨H, K, fun i j => ⟨(hH i j).1, (hK i j).1⟩, fun i j => ⟨(hH i j).2.1, (hH i j).2.2.1⟩,
    fun i j => ⟨(hK i j).2.1, (hK i j).2.2.1⟩, ?_, ?_⟩
  · have := B.mulInv
    rw [hGx, hGi, matMul_mulXpow] at this
    funext i j
    exact mulXpow_inj (congrFun (congrFun this i) j)
  · have := B.invMul
    rw [hGx, hGi, matMul_mulXpow] at this
    funext i j
    exact mulXpow_inj (congrFun (congrFun this i) j)

theorem part3 (L : ℕ) (F : StrictlyPerfectComplex L) :
    F.d0 = F.d1 ∧ fiberAt0_1 F = fiberAt0_2 F ∧
      ∀ {α : Type} (Φ : (∀ k : Fin L, Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int) → α),
        Φ (fiberAt0_1 F) = Φ (fiberAt0_2 F) := by
  have hd : F.d0 = F.d1 := by
    funext k i j
    obtain ⟨a, ha⟩ := F.glue k i j
    exact mulXpow_inj ha
  have hf : fiberAt0_1 F = fiberAt0_2 F := by
    funext k i j
    show eval0 (F.d0 k i j) = eval0 (F.d1 k i j)
    rw [hd]
  exact ⟨hd, hf, fun Φ => congrArg Φ hf⟩

/-! ## Koszul identities -/

theorem d1_0 (i : Fin 1) : koszulD1 i 0 = polyX := rfl
theorem d1_1 (i : Fin 1) : koszulD1 i 1 = polyY := rfl
theorem d2_0 (j : Fin 1) : koszulD2 0 j = polyNeg polyY := rfl
theorem d2_1 (j : Fin 1) : koszulD2 1 j = polyX := rfl
theorem hx0_0 (j : Fin 1) : koszulHx0 0 j = polyOne := rfl
theorem hx0_1 (j : Fin 1) : koszulHx0 1 j = polyZero := rfl
theorem hx1_0 (i : Fin 1) : koszulHx1 i 0 = polyZero := rfl
theorem hx1_1 (i : Fin 1) : koszulHx1 i 1 = polyOne := rfl
theorem hy0_0 (j : Fin 1) : koszulHy0 0 j = polyZero := rfl
theorem hy0_1 (j : Fin 1) : koszulHy0 1 j = polyOne := rfl
theorem hy1_0 (i : Fin 1) : koszulHy1 i 0 = polyNeg polyOne := rfl
theorem hy1_1 (i : Fin 1) : koszulHy1 i 1 = polyZero := rfl

theorem id1 (i j : Fin 1) : polyMatId 1 i j = polyOne := by
  simp [polyMatId, Subsingleton.elim i j]

theorem toPS_id2 (i j : Fin 2) :
    toPS (polyMatId 2 i j) = if i = j then 1 else 0 := by
  simp only [polyMatId]
  split_ifs
  · exact toPS_one
  · exact toPS_zero

theorem hD2 : ∀ i j, eval0 (koszulD2 i j) = 0 := by decide
theorem hD1 : ∀ i j, eval0 (koszulD1 i j) = 0 := by decide

theorem part4 :
    (polyMatMul koszulD1 koszulD2 = (fun _ _ => polyZero) ∧
      polyMatMul koszulD1 koszulHx0 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHx0 koszulD1 i j) (polyMatMul koszulD2 koszulHx1 i j)) =
        (fun i j => mulXpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHx1 koszulD2 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      polyMatMul koszulD1 koszulHy0 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHy0 koszulD1 i j) (polyMatMul koszulD2 koszulHy1 i j)) =
        (fun i j => mulYpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHy1 koszulD2 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (∀ i j, eval0 (koszulD2 i j) = 0) ∧
      (∀ i j, eval0 (koszulD1 i j) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hD2, hD1⟩
  · funext i j; apply toPS_inj
    simp only [toPS_matMul, Fin.sum_univ_two, d1_0, d1_1, d2_0, d2_1, toPS_neg, toPS_X, toPS_Y,
      toPS_zero]
    ring
  · funext i j; apply toPS_inj
    simp only [toPS_matMul, Fin.sum_univ_two, d1_0, d1_1, hx0_0, hx0_1, toPS_X, toPS_Y,
      toPS_zero, toPS_one, toPS_mulXpow, id1]
    ring
  · funext i j; apply toPS_inj
    simp only [toPS_add, toPS_matMul, Fin.sum_univ_one, toPS_mulXpow, toPS_id2]
    revert i j
    simp only [Fin.forall_fin_two]
    simp only [d1_0, d1_1, d2_0, d2_1, hx0_0, hx0_1, hx1_0, hx1_1, toPS_neg, toPS_X, toPS_Y,
      toPS_zero, toPS_one]
    norm_num
  · funext i j; apply toPS_inj
    simp only [toPS_matMul, Fin.sum_univ_two, d2_0, d2_1, hx1_0, hx1_1, toPS_X, toPS_Y,
      toPS_neg, toPS_zero, toPS_one, toPS_mulXpow, id1]
    ring
  · funext i j; apply toPS_inj
    simp only [toPS_matMul, Fin.sum_univ_two, d1_0, d1_1, hy0_0, hy0_1, toPS_X, toPS_Y,
      toPS_zero, toPS_one, toPS_mulYpow, id1]
    simp
  · funext i j; apply toPS_inj
    simp only [toPS_add, toPS_matMul, Fin.sum_univ_one, toPS_mulYpow, toPS_id2]
    revert i j
    simp only [Fin.forall_fin_two]
    simp only [d1_0, d1_1, d2_0, d2_1, hy0_0, hy0_1, hy1_0, hy1_1, toPS_neg, toPS_X, toPS_Y,
      toPS_zero, toPS_one]
    norm_num
  · funext i j; apply toPS_inj
    simp only [toPS_matMul, Fin.sum_univ_two, d2_0, d2_1, hy1_0, hy1_1, toPS_X, toPS_Y,
      toPS_neg, toPS_zero, toPS_one, toPS_mulYpow, id1]
    simp

/-! ## part 5 -/

def kRk : Fin 3 → ℕ := fun k => if k.val = 1 then 2 else 1

def kD : ∀ k : Fin 2, Fin (kRk k.succ) → Fin (kRk k.castSucc) → Poly2
  | ⟨0, _⟩ => koszulD2
  | ⟨1, _⟩ => koszulD1

def kF : StrictlyPerfectComplex 2 where
  rk := kRk
  d0 := kD
  d1 := kD
  glue := fun _ _ _ => ⟨0, rfl⟩
  comp0 := by
    intro k hk i j
    match k, hk with
    | ⟨0, _⟩, _ => exact congrFun (congrFun part4.1 i) j
    | ⟨n + 1, _⟩, hk => exact absurd (show n + 1 + 1 < 2 from hk) (by omega)
  comp1 := by
    intro k hk i j
    match k, hk with
    | ⟨0, _⟩, _ => exact congrFun (congrFun part4.1 i) j
    | ⟨n + 1, _⟩, hk => exact absurd (show n + 1 + 1 < 2 from hk) (by omega)

theorem realizes_eq (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    {b1 b2 : ℕ × ℕ × ℕ} (h : RealizesFiberBetti matRank b1 b2) : b1 = b2 := by
  obtain ⟨F, h1, h2⟩ := h
  have hf := (part3 2 F).2.1
  rw [hf] at h1
  exact h1.symm.trans h2

theorem realizes_koszul (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (h0 : ∀ {m n : Nat} (M : Fin m → Fin n → Int), (∀ i j, M i j = 0) → matRank M = 0) :
    RealizesFiberBetti matRank (1, 2, 1) (1, 2, 1) := by
  have e0 : ∀ i j, fiberAt0_1 kF ⟨0, by decide⟩ i j = 0 := fun i j => hD2 i j
  have e1 : ∀ i j, fiberAt0_1 kF ⟨1, by decide⟩ i j = 0 := fun i j => hD1 i j
  have f0 : ∀ i j, fiberAt0_2 kF ⟨0, by decide⟩ i j = 0 := fun i j => hD2 i j
  have f1 : ∀ i j, fiberAt0_2 kF ⟨1, by decide⟩ i j = 0 := fun i j => hD1 i j
  refine ⟨kF, ?_, ?_⟩
  · dsimp only; rw [h0 _ e0, h0 _ e1]; rfl
  · dsimp only; rw [h0 _ f0, h0 _ f1]; rfl

end OMA.MO186198W67

open OMA.MO186198W67 in
theorem OMA.solution : type_of% @OMA.S_mo_186198.main := by
  refine ⟨fun p q a b hp _ h => hartogs p q a b hp h, fun r B => part2 r B,
    fun L F => part3 L F, part4, fun matRank h0 => ⟨by norm_num, ?_, realizes_koszul matRank h0,
      ?_, rfl⟩⟩
  · intro h
    exact absurd (congrArg Prod.fst (realizes_eq matRank h)) (by decide)
  · intro h
    exact absurd (congrArg Prod.fst (realizes_eq matRank h)) (by decide)
