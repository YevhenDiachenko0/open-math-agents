import OMAStatements.S_mo_312890
import Mathlib

-- Problem: torsion in the Atiyah-Singer index formula (MathOverflow 312890)
-- Statement: statements/mo-312890.lean (PR #303436 by @kent234535)
-- Proof: coordinates on the torsion tuples (projection, modulus, product of moduli) give the kernel of
-- the Chern character and its injectivity criterion; the mod-k sequence for Z/(m+1) is x -> (x, 0),
-- (a, b) -> b; Q/Z is the quotient of fractions with the integer-witness relation, detected through
-- Int.fract, and the coordinate homomorphisms t -> t_j / M_j separate torsion classes.

namespace OMA.P312890

open OMA.S_mo_312890

/-! ## Generic group lemmas -/

theorem ag_add_zero (A : AbGroup) (a : A.G) : A.add a A.zero = a := by
  rw [A.add_comm]; exact A.zero_add a

theorem ag_cancel (A : AbGroup) {a b c : A.G} (h : A.add a b = A.add a c) : b = c := by
  have := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at this

theorem hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  apply ag_cancel B (a := f.toFun A.zero)
  rw [← h, ag_add_zero]

theorem hom_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.G) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih =>
    show f.toFun (A.add (nsmul A n x) x) = B.add (nsmul B n (f.toFun x)) (f.toFun x)
    rw [f.map_add, ih]

theorem part1a (A B : AbGroup) (ch : AbHom A B) (hB : IsTorsionFree B) (x : A.G)
    (hx : IsTorsion A x) : ch.toFun x = B.zero := by
  obtain ⟨n, hn, h⟩ := hx
  apply hB n _ hn
  rw [← hom_nsmul, h, hom_zero]

/-! ## Z/(m+1) -/

theorem zmod_nsmul_val (m n : Nat) (a : Fin (m + 1)) :
    (nsmul (zmodAbGroup m) n a).val = (n * a.val) % (m + 1) := by
  induction n with
  | zero => simp [nsmul, zmodAbGroup]
  | succ n ih =>
    show (zmodAdd m (nsmul (zmodAbGroup m) n a) a).val = _
    simp only [zmodAdd, ih, Nat.mod_add_mod, Nat.succ_mul]

theorem zmod_kill (m : Nat) (y : Fin (m + 1)) :
    nsmul (zmodAbGroup m) (m + 1) y = (zmodAbGroup m).zero := by
  apply Fin.ext
  rw [zmod_nsmul_val, Nat.mul_mod_right]
  rfl

/-! ## Torsion tuples by coordinates -/

def tproj : (ms : List Nat) → Nat → TorsTuple ms → Nat
  | [], _, _ => 0
  | m :: _, 0, t => (Prod.fst t : Fin (m + 1)).val
  | _ :: rest, j + 1, t => tproj rest j (Prod.snd t)

def tmod : List Nat → Nat → Nat
  | [], _ => 1
  | m :: _, 0 => m + 1
  | _ :: rest, j + 1 => tmod rest j

theorem tmod_pos : ∀ (ms : List Nat) (j : Nat), 1 ≤ tmod ms j
  | [], _ => le_refl 1
  | m :: _, 0 => Nat.succ_pos m
  | _ :: rest, j + 1 => tmod_pos rest j

theorem tproj_lt : ∀ (ms : List Nat) (j : Nat) (t : TorsTuple ms), tproj ms j t < tmod ms j
  | [], _, _ => Nat.zero_lt_one
  | m :: _, 0, t => (Prod.fst t : Fin (m + 1)).isLt
  | _ :: rest, j + 1, t => tproj_lt rest j (Prod.snd t)

theorem tproj_zero : ∀ (ms : List Nat) (j : Nat), tproj ms j (torsZero ms) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => tproj_zero rest j

theorem tproj_add : ∀ (ms : List Nat) (j : Nat) (x y : TorsTuple ms),
    tproj ms j (torsAdd ms x y) = (tproj ms j x + tproj ms j y) % tmod ms j
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, j + 1, x, y => tproj_add rest j (Prod.snd x) (Prod.snd y)

theorem tproj_ext : ∀ (ms : List Nat) (x y : TorsTuple ms),
    (∀ j, tproj ms j x = tproj ms j y) → x = y
  | [], _, _, _ => rfl
  | m :: rest, x, y, h => by
    obtain ⟨a, x'⟩ := x
    obtain ⟨b, y'⟩ := y
    have h0 : a = b := Fin.ext (h 0)
    have h1 : x' = y' := tproj_ext rest x' y' (fun j => h (j + 1))
    rw [h0, h1]

/-- product of the moduli -/
def tprod : List Nat → Nat
  | [] => 1
  | m :: rest => (m + 1) * tprod rest

theorem tprod_pos : ∀ ms : List Nat, 1 ≤ tprod ms
  | [] => le_refl 1
  | m :: rest => Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.one_le_iff_ne_zero.mp (tprod_pos rest)))

theorem tmod_dvd : ∀ (ms : List Nat) (j : Nat), tmod ms j ∣ tprod ms
  | [], _ => dvd_refl 1
  | m :: rest, 0 => Dvd.intro _ rfl
  | m :: rest, j + 1 => Dvd.dvd.mul_left (tmod_dvd rest j) (m + 1)

def tsingle : (ms : List Nat) → Nat → TorsTuple ms
  | [], _ => ()
  | m :: rest, 0 => ((⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)), torsZero rest)
  | m :: rest, j + 1 => ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)), tsingle rest j)

theorem tproj_single : ∀ (ms : List Nat) (j : Nat), tproj ms j (tsingle ms j) = 1 % tmod ms j
  | [], _ => by simp [tproj, tmod]
  | _ :: _, 0 => rfl
  | _ :: rest, j + 1 => tproj_single rest j

theorem nontriv_exists : ∀ ms : List Nat, HasNontrivialTorsion ms → ∃ j, 2 ≤ tmod ms j
  | [], h => h.elim
  | m :: rest, h => by
    rcases h with h | h
    · exact ⟨0, by show 2 ≤ m + 1; omega⟩
    · obtain ⟨j, hj⟩ := nontriv_exists rest h
      exact ⟨j + 1, hj⟩

theorem triv_all : ∀ ms : List Nat, ¬ HasNontrivialTorsion ms → ∀ j, tmod ms j = 1
  | [], _, _ => rfl
  | m :: rest, h, 0 => by
    have : ¬ (1 ≤ m) := fun h' => h (Or.inl h')
    show m + 1 = 1
    omega
  | m :: rest, h, j + 1 => triv_all rest (fun h' => h (Or.inr h')) j

/-! ## The finitely generated groups -/

theorem fg_nsmul_fst (r : Nat) (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G) :
    (nsmul (fgAbGroup r ms) n x).1 = fun i => (n : Int) * x.1 i := by
  induction n with
  | zero => funext i; simp [nsmul, fgAbGroup]
  | succ n ih =>
    funext i
    show (nsmul (fgAbGroup r ms) n x).1 i + x.1 i = _
    rw [ih]; push_cast; ring

theorem fg_nsmul_snd (r : Nat) (ms : List Nat) (n : Nat) (x : (fgAbGroup r ms).G) (j : Nat) :
    tproj ms j (nsmul (fgAbGroup r ms) n x).2 = (n * tproj ms j x.2) % tmod ms j := by
  induction n with
  | zero => simp only [Nat.zero_mul, Nat.zero_mod]; exact tproj_zero ms j
  | succ n ih =>
    show tproj ms j (torsAdd ms (nsmul (fgAbGroup r ms) n x).2 x.2) = _
    rw [tproj_add, ih, Nat.mod_add_mod, Nat.succ_mul]

theorem fg_eq_zero_iff (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G) :
    x = (fgAbGroup r ms).zero ↔ (∀ i, x.1 i = 0) ∧ ∀ j, tproj ms j x.2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun j => tproj_zero ms j⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · funext i; exact h1 i
    · apply tproj_ext
      intro j
      rw [h2 j]
      exact (tproj_zero ms j).symm

theorem torsion_fst (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (hx : IsTorsion (fgAbGroup r ms) x) : ∀ i, x.1 i = 0 := by
  obtain ⟨n, hn, h⟩ := hx
  intro i
  have := congrArg (fun z => z.1 i) h
  simp only [fg_nsmul_fst] at this
  have h0 : ((fgAbGroup r ms).zero).1 i = 0 := rfl
  rw [h0] at this
  rcases mul_eq_zero.mp this with h' | h'
  · exfalso; have : (n : Int) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact this h'
  · exact h'

theorem part1b (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G) :
    (chernChar r ms).toFun x = (freeAbGroup r).zero ↔ IsTorsion (fgAbGroup r ms) x := by
  constructor
  · intro h
    have hx : ∀ i, x.1 i = 0 := fun i => congrFun h i
    refine ⟨tprod ms, tprod_pos ms, ?_⟩
    rw [fg_eq_zero_iff]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [fg_nsmul_fst]; simp [hx i]
    · rw [fg_nsmul_snd]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (tmod_dvd ms j) _)
  · intro h
    funext i
    exact torsion_fst r ms x h i

theorem part1c (r : Nat) (ms : List Nat) :
    (∀ x y : (fgAbGroup r ms).G,
      (chernChar r ms).toFun x = (chernChar r ms).toFun y → x = y) ↔
    ¬ HasNontrivialTorsion ms := by
  constructor
  · intro hinj hnt
    obtain ⟨j, hj⟩ := nontriv_exists ms hnt
    have := hinj (fun _ => 0, tsingle ms j) (fgAbGroup r ms).zero rfl
    have h2 := congrArg (fun z : (fgAbGroup r ms).G => tproj ms j z.2) this
    simp only at h2
    rw [tproj_single, show (fgAbGroup r ms).zero.2 = torsZero ms from rfl, tproj_zero,
      Nat.mod_eq_of_lt (by omega)] at h2
    exact absurd h2 one_ne_zero
  · intro htriv x y hxy
    apply Prod.ext hxy
    apply tproj_ext
    intro j
    have h1 := tproj_lt ms j x.2
    have h2 := tproj_lt ms j y.2
    rw [triv_all ms htriv j] at h1 h2
    omega

/-! ## Mod-k sequences -/

def rhoZ (m : Nat) : AbHom (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) where
  toFun x := (x, (zmodAbGroup m).zero)
  map_add x y := Prod.ext rfl ((zmodAbGroup m).zero_add _).symm

def betaZ (m : Nat) : AbHom (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (zmodAbGroup m) where
  toFun p := p.2
  map_add _ _ := rfl

def seqZ (m : Nat) :
    ExactModKSeq (zmodAbGroup m) (prodAbGroup (zmodAbGroup m) (zmodAbGroup m)) (m + 1) where
  rho := rhoZ m
  beta := betaZ m
  ker_rho_eq_kG x := by
    constructor
    · intro h
      have hx : x = (zmodAbGroup m).zero := congrArg Prod.fst h
      exact ⟨(zmodAbGroup m).zero, (zmod_kill m _).trans hx.symm⟩
    · rintro ⟨y, rfl⟩
      exact Prod.ext (zmod_kill m y) rfl
  im_rho_eq_ker_beta p := by
    constructor
    · intro h
      exact ⟨p.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  im_beta_eq_kTors x := by
    constructor
    · intro _
      exact ⟨((zmodAbGroup m).zero, x), rfl⟩
    · intro _
      exact zmod_kill m x

/-! ## Q/Z -/

def Dn (x : QFrac) : Int := ((x.2 + 1 : Nat) : Int)

theorem hD (x y : QFrac) : (qFracAdd x y).2 + 1 = (x.2 + 1) * (y.2 + 1) := by
  show (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1)
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)))

theorem qfst (x y : QFrac) : (qFracAdd x y).1 =
    x.1 * ((y.2 + 1 : Nat) : Int) + y.1 * ((x.2 + 1 : Nat) : Int) := rfl

theorem resp_right (a b1 b2 : QFrac) (h : qModZRel b1 b2) :
    qModZRel (qFracAdd a b1) (qFracAdd a b2) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  simp only [hD, qfst]
  push_cast at hq ⊢
  linear_combination ((a.2 : Int) + 1) ^ 2 * hq

theorem resp_left (a1 a2 b : QFrac) (h : qModZRel a1 a2) :
    qModZRel (qFracAdd a1 b) (qFracAdd a2 b) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  simp only [hD, qfst]
  push_cast at hq ⊢
  linear_combination ((b.2 : Int) + 1) ^ 2 * hq

theorem resp_neg (a b : QFrac) (h : qModZRel a b) : qModZRel (qFracNeg a) (qFracNeg b) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  simp only [qFracNeg]
  linear_combination -hq

def qAdd : QModZ → QModZ → QModZ :=
  Quot.lift₂ (fun x y => qModZMk (qFracAdd x y).1 (qFracAdd x y).2)
    (fun a _ _ h => Quot.sound (resp_right a _ _ h))
    (fun _ _ b h => Quot.sound (resp_left _ _ b h))

def qNeg : QModZ → QModZ :=
  Quot.lift (fun x => qModZMk (qFracNeg x).1 (qFracNeg x).2)
    (fun _ _ h => Quot.sound (resp_neg _ _ h))

theorem rel_assoc (x y z : QFrac) :
    qModZRel (qFracAdd (qFracAdd x y) z) (qFracAdd x (qFracAdd y z)) := by
  refine ⟨0, ?_⟩
  simp only [hD, qfst]
  push_cast
  ring

theorem rel_zero_add (x : QFrac) : qModZRel (qFracAdd (0, 0) x) x := by
  refine ⟨0, ?_⟩
  simp only [hD, qfst]
  push_cast
  ring

theorem rel_neg_add (x : QFrac) : qModZRel (qFracAdd (qFracNeg x) x) (0, 0) := by
  refine ⟨0, ?_⟩
  simp only [hD, qfst, qFracNeg]
  push_cast
  ring

theorem rel_comm (x y : QFrac) : qModZRel (qFracAdd x y) (qFracAdd y x) := by
  refine ⟨0, ?_⟩
  simp only [hD, qfst]
  push_cast
  ring

def QZ : AbGroup where
  G := QModZ
  zero := qModZMk 0 0
  add := qAdd
  neg := qNeg
  add_assoc a b c := by
    induction a using Quot.ind
    induction b using Quot.ind
    induction c using Quot.ind
    exact Quot.sound (rel_assoc _ _ _)
  zero_add a := by
    induction a using Quot.ind
    exact Quot.sound (rel_zero_add _)
  add_left_neg a := by
    induction a using Quot.ind
    exact Quot.sound (rel_neg_add _)
  add_comm a b := by
    induction a using Quot.ind
    induction b using Quot.ind
    exact Quot.sound (rel_comm _ _)

theorem QZ_isQ : IsQModZGroup QZ :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- the fractional-part invariant -/
def qfrac : QModZ → ℚ :=
  Quot.lift (fun x : QFrac => Int.fract ((x.1 : ℚ) / ((x.2 + 1 : Nat) : ℚ)))
    (fun x y h => by
      obtain ⟨q, hq⟩ := h
      apply Int.fract_eq_fract.mpr
      refine ⟨q, ?_⟩
      have hx : ((x.2 + 1 : Nat) : ℚ) ≠ 0 := by positivity
      have hy : ((y.2 + 1 : Nat) : ℚ) ≠ 0 := by positivity
      have hq' : (x.1 : ℚ) * ((y.2 + 1 : Nat) : ℚ) - (y.1 : ℚ) * ((x.2 + 1 : Nat) : ℚ) =
          (q : ℚ) * (((x.2 + 1 : Nat) : ℚ) * ((y.2 + 1 : Nat) : ℚ)) := by exact_mod_cast hq
      field_simp
      linear_combination hq')

theorem qfrac_mk (a : Nat) (d : Nat) (ha : a < d + 1) :
    qfrac (qModZMk (a : Int) d) = (a : ℚ) / ((d + 1 : Nat) : ℚ) := by
  show Int.fract (((a : Int) : ℚ) / ((d + 1 : Nat) : ℚ)) = _
  rw [Int.cast_natCast]
  apply Int.fract_eq_self.mpr
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    exact_mod_cast ha

theorem mk_add (a b : Int) (d : Nat) :
    QZ.add (qModZMk a d) (qModZMk b d) = qModZMk (a + b) d := by
  show qModZMk (qFracAdd (a, d) (b, d)).1 (qFracAdd (a, d) (b, d)).2 = _
  apply Quot.sound
  refine ⟨0, ?_⟩
  simp only [hD, qfst]
  push_cast
  ring

theorem mk_mod (a d : Nat) :
    qModZMk ((a % (d + 1) : Nat) : Int) d = qModZMk (a : Int) d := by
  apply Quot.sound
  refine ⟨-((a / (d + 1) : Nat) : Int), ?_⟩
  have h := Nat.mod_add_div a (d + 1)
  have h' : ((a % (d + 1) : Nat) : Int) + ((d + 1 : Nat) : Int) * ((a / (d + 1) : Nat) : Int) =
      (a : Int) := by exact_mod_cast h
  linear_combination ((d + 1 : Nat) : Int) * h'

theorem eta_add_aux (p q M : Nat) (hM : 1 ≤ M) :
    qModZMk (((p + q) % M : Nat) : Int) (M - 1) =
      QZ.add (qModZMk (p : Int) (M - 1)) (qModZMk (q : Int) (M - 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, mk_add, mk_mod, Nat.cast_add]

/-- coordinate homomorphism to Q/Z -/
def eta (r : Nat) (ms : List Nat) (j : Nat) : AbHom (fgAbGroup r ms) QZ where
  toFun x := qModZMk ((tproj ms j x.2 : Nat) : Int) (tmod ms j - 1)
  map_add x y := by
    show qModZMk ((tproj ms j (torsAdd ms x.2 y.2) : Nat) : Int) (tmod ms j - 1) = _
    rw [tproj_add]
    exact eta_add_aux _ _ _ (tmod_pos ms j)

theorem eta_val (r : Nat) (ms : List Nat) (j : Nat) (x : (fgAbGroup r ms).G) :
    qfrac ((eta r ms j).toFun x) = (tproj ms j x.2 : ℚ) / (tmod ms j : ℚ) := by
  have hM : tmod ms j - 1 + 1 = tmod ms j := Nat.sub_add_cancel (tmod_pos ms j)
  show qfrac (qModZMk ((tproj ms j x.2 : Nat) : Int) (tmod ms j - 1)) = _
  rw [qfrac_mk _ _ (by rw [hM]; exact tproj_lt ms j x.2), hM]

theorem qfrac_zero : qfrac QZ.zero = 0 := by
  show Int.fract (((0 : Int) : ℚ) / ((0 + 1 : Nat) : ℚ)) = 0
  simp

theorem part3a (r : Nat) (ms : List Nat) (x : (fgAbGroup r ms).G)
    (hx : IsTorsion (fgAbGroup r ms) x) (hne : x ≠ (fgAbGroup r ms).zero) :
    ∃ η : AbHom (fgAbGroup r ms) QZ, η.toFun x ≠ QZ.zero := by
  have h1 := torsion_fst r ms x hx
  have : ¬ ∀ j, tproj ms j x.2 = 0 := fun h => hne ((fg_eq_zero_iff r ms x).mpr ⟨h1, h⟩)
  push_neg at this
  obtain ⟨j, hj⟩ := this
  refine ⟨eta r ms j, fun h => ?_⟩
  have := congrArg qfrac h
  rw [eta_val, qfrac_zero] at this
  have hpos : (0 : ℚ) < tmod ms j := by exact_mod_cast tmod_pos ms j
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · exact hj (by exact_mod_cast h)
  · exact absurd h hpos.ne'

theorem part3b (r : Nat) (ms : List Nat) (x y : (fgAbGroup r ms).G) :
    x = y ↔ (chernChar r ms).toFun x = (chernChar r ms).toFun y ∧
      ∀ η : AbHom (fgAbGroup r ms) QZ, η.toFun x = η.toFun y := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨h1, h2⟩
    apply Prod.ext h1
    apply tproj_ext
    intro j
    have := congrArg qfrac (h2 (eta r ms j))
    rw [eta_val, eta_val] at this
    have hpos : (tmod ms j : ℚ) ≠ 0 := by
      have := tmod_pos ms j
      positivity
    rw [div_left_inj' hpos] at this
    exact_mod_cast this

theorem part4 (m : Nat) :
    let K := fgAbGroup 1 [m + 1]
    let y : K.G := (fun _ => 0, (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩, ()))
    y ≠ K.zero ∧
    nsmul K (m + 2) y = K.zero ∧
    (chernChar 1 [m + 1]).toFun y = (freeAbGroup 1).zero ∧
    ∃ η : AbHom K QZ, η.toFun y ≠ QZ.zero := by
  intro K y
  have hy0 : tproj [m + 1] 0 y.2 = 1 := rfl
  have hne : y ≠ K.zero := by
    intro h
    have := congrArg (fun z : K.G => tproj [m + 1] 0 z.2) h
    rw [hy0, show (K.zero).2 = torsZero [m + 1] from rfl, tproj_zero] at this
    exact one_ne_zero this
  refine ⟨hne, ?_, rfl, ?_⟩
  · rw [fg_eq_zero_iff]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [fg_nsmul_fst]; rfl
    · rw [fg_nsmul_snd]
      match j with
      | 0 =>
        show ((m + 2) * 1) % (m + 1 + 1) = 0
        simp
      | j + 1 =>
        show ((m + 2) * tproj [] j ()) % (tmod [] j) = 0
        exact Nat.mod_one _
  · have hx : IsTorsion K y := by
      refine ⟨m + 2, by omega, ?_⟩
      rw [fg_eq_zero_iff]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [fg_nsmul_fst]; rfl
      · rw [fg_nsmul_snd]
        match j with
        | 0 =>
          show ((m + 2) * 1) % (m + 1 + 1) = 0
          simp
        | j + 1 =>
          show ((m + 2) * tproj [] j ()) % (tmod [] j) = 0
          exact Nat.mod_one _
    exact part3a 1 [m + 1] y hx hne

/-! ## Adams operations -/

theorem part4b (m k : Nat) :
    (∀ x : (zmodAbGroup m).G, (m + 1) ∣ (k - 1) → 1 ≤ k → nsmul (zmodAbGroup m) k x = x) ∧
    (∀ x : (zmodAbGroup m).G, (m + 1) ∣ k → nsmul (zmodAbGroup m) k x = (zmodAbGroup m).zero) := by
  constructor
  · intro x hd hk
    obtain ⟨c, hc⟩ := hd
    apply Fin.ext
    refine (zmod_nsmul_val m k x).trans ?_
    have hk' : k = (m + 1) * c + 1 := by omega
    rw [hk', show ((m + 1) * c + 1) * x.val = x.val + (m + 1) * (c * x.val) by ring,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt x.isLt
  · intro x hd
    obtain ⟨c, rfl⟩ := hd
    apply Fin.ext
    refine (zmod_nsmul_val m _ x).trans ?_
    rw [Nat.mul_assoc, Nat.mul_mod_right]
    rfl

theorem main_proof : type_of% @OMA.S_mo_312890.main :=
  ⟨⟨part1a, part1b, part1c⟩,
   ⟨fun G M k E => ⟨fun x hx => (E.im_beta_eq_kTors x).mp hx,
      fun x hx => (E.ker_rho_eq_kG x).mp hx⟩,
    fun m => ⟨seqZ m⟩⟩,
   ⟨QZ, QZ_isQ, part3a, part3b, part4⟩,
   part4b⟩

end OMA.P312890

theorem OMA.solution : type_of% @OMA.S_mo_312890.main := OMA.P312890.main_proof
