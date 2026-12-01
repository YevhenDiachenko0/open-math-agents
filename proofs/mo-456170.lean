import OMAStatements.S_mo_456170
import Mathlib

namespace OMA.MO456170

open OMA.S_mo_456170

/-- Parity of a residue modulo 8, as an element of `ZMod 8`. -/
def par (x : ZMod 8) : ZMod 8 := if 4 * x = 0 then 0 else 1

/-- The sign `+1` or `-1` (as a residue modulo 8). -/
def sg (b : Bool) : ZMod 8 := if b then 1 else 7

/-- `act e g a = a + 2 e g [a odd]`. -/
def act (e g a : ZMod 8) : ZMod 8 := a + 2 * e * g * par a

theorem act_add : ∀ (b : Bool) (g h a : ZMod 8),
    act (sg b) (g + h) a = act (sg b) g (act (sg b) h a) := by decide

theorem act_neg : ∀ (b : Bool) (g a : ZMod 8), act (sg b) (-g) (act (sg b) g a) = a := by decide

theorem act_neg' : ∀ (b : Bool) (g a : ZMod 8), act (sg b) g (act (sg b) (-g) a) = a := by decide

theorem act_zero_left (e a : ZMod 8) : act e 0 a = a := by simp [act]

theorem act_zero_right (e g : ZMod 8) : act e g 0 = 0 := by simp [act, par]

theorem act_flip : ∀ (a g : ZMod 8), act (sg false) a g = act (sg true) (-a) g := by decide

set_option maxRecDepth 100000 in
theorem L1 : ∀ (b : Bool) (x2 y1 y2 z1 : ZMod 8),
    act 1 x2 y1 + act 1 (act (sg b) y1 x2 + y2) z1 = act 1 x2 (y1 + act 1 y2 z1) := by decide

set_option maxRecDepth 100000 in
theorem L2 : ∀ (b : Bool) (x2 y1 y2 z1 : ZMod 8),
    act (sg b) z1 (act (sg b) y1 x2 + y2) =
      act (sg b) (y1 + act 1 y2 z1) x2 + act (sg b) z1 y2 := by decide

/-- The underlying set `Z/8 × Z/8` of the two groups of order 64. -/
structure ZS (b : Bool) where
  a : ZMod 8
  g : ZMod 8
deriving DecidableEq, Fintype

theorem ZS.ext' {b : Bool} {x y : ZS b} (h1 : x.a = y.a) (h2 : x.g = y.g) : x = y := by
  cases x; cases y; simp_all

instance (b : Bool) : Mul (ZS b) :=
  ⟨fun x y => ⟨x.a + act 1 x.g y.a, act (sg b) y.a x.g + y.g⟩⟩

instance (b : Bool) : One (ZS b) := ⟨⟨0, 0⟩⟩

instance (b : Bool) : Inv (ZS b) :=
  ⟨fun x => ⟨-x.a - 2 * (-x.g - 2 * sg b * x.a * par x.g) * par x.a,
    -x.g - 2 * sg b * x.a * par x.g⟩⟩

theorem mul_a {b : Bool} (x y : ZS b) : (x * y).a = x.a + act 1 x.g y.a := rfl

theorem mul_g {b : Bool} (x y : ZS b) : (x * y).g = act (sg b) y.a x.g + y.g := rfl

theorem one_a {b : Bool} : (1 : ZS b).a = 0 := rfl

theorem one_g {b : Bool} : (1 : ZS b).g = 0 := rfl

theorem inv_left : ∀ (b : Bool) (x : ZS b), x⁻¹ * x = 1 := by decide

instance (b : Bool) : Group (ZS b) :=
  Group.ofLeftAxioms
    (by
      intro x y z
      apply ZS.ext'
      · rw [mul_a, mul_a, mul_a, mul_a, mul_g, add_assoc, L1]
      · rw [mul_g, mul_g, mul_g, mul_g, mul_a, L2, add_assoc])
    (by
      intro x
      apply ZS.ext'
      · rw [mul_a, one_a, one_g, act_zero_left, zero_add]
      · rw [mul_g, one_g, act_zero_right, zero_add])
    (inv_left b)

/-- The cyclic group of order 8, written multiplicatively. -/
abbrev C : Type := Multiplicative (ZMod 8)

/-- The permutation `a ↦ a + 2 e g [a odd]` of the cyclic group. -/
def actEquiv (b : Bool) (g : ZMod 8) : Equiv.Perm C where
  toFun a := Multiplicative.ofAdd (act (sg b) g (Multiplicative.toAdd a))
  invFun a := Multiplicative.ofAdd (act (sg b) (-g) (Multiplicative.toAdd a))
  left_inv a := congrArg Multiplicative.ofAdd (act_neg b g (Multiplicative.toAdd a))
  right_inv a := congrArg Multiplicative.ofAdd (act_neg' b g (Multiplicative.toAdd a))

/-- The action of the cyclic group on itself with sign `sg b`. -/
def actHom (b : Bool) : C →* Equiv.Perm C where
  toFun g := actEquiv b (Multiplicative.toAdd g)
  map_one' := Equiv.ext fun a =>
    congrArg Multiplicative.ofAdd (act_zero_left (sg b) (Multiplicative.toAdd a))
  map_mul' g h := Equiv.ext fun a =>
    congrArg Multiplicative.ofAdd
      (act_add b (Multiplicative.toAdd g) (Multiplicative.toAdd h) (Multiplicative.toAdd a))

theorem actHom_apply (b : Bool) (g a : C) :
    actHom b g a =
      Multiplicative.ofAdd (act (sg b) (Multiplicative.toAdd g) (Multiplicative.toAdd a)) := rfl

/-- The embedding of the first factor. -/
def iHom (b : Bool) : C →* ZS b where
  toFun a := ⟨Multiplicative.toAdd a, 0⟩
  map_one' := rfl
  map_mul' x y := by
    apply ZS.ext'
    · rw [mul_a]
      show Multiplicative.toAdd x + Multiplicative.toAdd y =
        Multiplicative.toAdd x + act 1 0 (Multiplicative.toAdd y)
      rw [act_zero_left]
    · rw [mul_g]
      show (0 : ZMod 8) = act (sg b) (Multiplicative.toAdd y) 0 + 0
      rw [act_zero_right, add_zero]

/-- The embedding of the second factor. -/
def jHom (b : Bool) : C →* ZS b where
  toFun g := ⟨0, Multiplicative.toAdd g⟩
  map_one' := rfl
  map_mul' x y := by
    apply ZS.ext'
    · rw [mul_a]
      show (0 : ZMod 8) = 0 + act 1 (Multiplicative.toAdd x) 0
      rw [act_zero_right, add_zero]
    · rw [mul_g]
      show Multiplicative.toAdd x + Multiplicative.toAdd y =
        act (sg b) 0 (Multiplicative.toAdd x) + Multiplicative.toAdd y
      rw [act_zero_left]

theorem ij_a (b : Bool) (a g : C) : (iHom b a * jHom b g).a = Multiplicative.toAdd a := by
  rw [mul_a]
  show Multiplicative.toAdd a + act 1 0 0 = Multiplicative.toAdd a
  rw [act_zero_right, add_zero]

theorem ij_g (b : Bool) (a g : C) : (iHom b a * jHom b g).g = Multiplicative.toAdd g := by
  rw [mul_g]
  show act (sg b) 0 0 + Multiplicative.toAdd g = Multiplicative.toAdd g
  rw [act_zero_right, zero_add]

theorem isZS (b : Bool) : IsZS (actHom true) (actHom b) (iHom b) (jHom b) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a1, g1⟩ ⟨a2, g2⟩ h
    have h1 := congrArg ZS.a h
    have h2 := congrArg ZS.g h
    simp only [ij_a, ij_g] at h1 h2
    exact Prod.ext (Multiplicative.toAdd.injective h1) (Multiplicative.toAdd.injective h2)
  · intro x
    refine ⟨(Multiplicative.ofAdd x.a, Multiplicative.ofAdd x.g), ?_⟩
    apply ZS.ext'
    · exact ij_a b _ _
    · exact ij_g b _ _
  · intro g a
    apply ZS.ext'
    · rw [ij_a, mul_a, actHom_apply]
      show (0 : ZMod 8) + act 1 (Multiplicative.toAdd g) (Multiplicative.toAdd a) =
        act (sg true) (Multiplicative.toAdd g) (Multiplicative.toAdd a)
      rw [zero_add]
      rfl
    · rw [ij_g, mul_g, actHom_apply]
      show act (sg b) (Multiplicative.toAdd a) (Multiplicative.toAdd g) + 0 =
        act (sg b) (Multiplicative.toAdd a) (Multiplicative.toAdd g)
      rw [add_zero]

theorem actHom_flip (a : C) : actHom false a = actHom true a⁻¹ :=
  Equiv.ext fun g => congrArg Multiplicative.ofAdd
    (act_flip (Multiplicative.toAdd a) (Multiplicative.toAdd g))

theorem range_eq (q : Equiv.Perm C) : q ∈ (actHom true).range ↔ q ∈ (actHom false).range := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a⁻¹, by rw [actHom_flip, inv_inv]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a⁻¹, (actHom_flip a).symm⟩

theorem card_true : Fintype.card {x : ZS true // x * x = 1} = 12 := by decide

theorem card_false : Fintype.card {x : ZS false // x * x = 1} = 4 := by decide

end OMA.MO456170

open OMA.MO456170 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456170.main) := by
  intro h
  obtain ⟨f⟩ := h C C (ZS true) (ZS false) (actHom true) (actHom true) (actHom true)
    (actHom false) (iHom true) (jHom true) (iHom false) (jHom false) (isZS true) (isZS false)
    ⟨1, fun p => by simp⟩ ⟨1, fun q => by simpa using range_eq q⟩
  have e : {x : ZS true // x * x = 1} ≃ {x : ZS false // x * x = 1} :=
    Equiv.subtypeEquiv f.toEquiv (by
      intro x
      constructor
      · intro hx
        show f x * f x = 1
        rw [← map_mul, hx, map_one]
      · intro hx
        have hx' : f x * f x = 1 := hx
        rw [← map_mul] at hx'
        exact f.injective (hx'.trans (map_one f).symm))
  have := Fintype.card_congr e
  rw [card_true, card_false] at this
  exact absurd this (by decide)
