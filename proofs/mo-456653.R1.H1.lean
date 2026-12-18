import OMAReductions.R_mo_456653_R1

/-!
# `mo-456653.R1.H1`: `PA` proves every true closed equation

Own argument. In any model `M` of `PA`, let `e : ℕ → M` be the numeral map, `e 0 = 0`,
`e (n + 1) = e n + 1`. The recursion axioms for `+` and `*` give `e a + e b = e (a + b)` and
`e a * e b = e (a * b)` (induction on `b`), and the induction axiom for `0 + x = x` gives
`0 + 1 = 1`, i.e. `e 1 = 1`. By induction on terms, every closed term `t` realizes in `M` to
`e (t evaluated in ℕ)`. So a closed equation true in `ℕ` holds in every model of `PA`.

Reduction `reductions/mo-456653.R1.lean` by @bigdegenenergy (PR #301288).
-/

namespace OMA.W48_mo456653_R1_H1

open FirstOrder Language OMA.S_mo_456653

section ops
variable {M : Type} [arithLang.Structure M]

/-- Zero, one, addition and multiplication of an `arithLang`-structure. -/
def Z : M := Structure.funMap (L := arithLang) (n := 0) (false : Bool) default
def O : M := Structure.funMap (L := arithLang) (n := 0) (true : Bool) default
def A (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) (false : Bool) ![x, y]
def Mu (x y : M) : M := Structure.funMap (L := arithLang) (n := 2) (true : Bool) ![x, y]

theorem funMap0 (f : arithLang.Functions 0) (v w : Fin 0 → M) :
    Structure.funMap f v = Structure.funMap f w := by
  congr 1
  funext i
  exact i.elim0

theorem funMap2 (f : arithLang.Functions 2) (v : Fin 2 → M) :
    Structure.funMap f v = Structure.funMap f ![v 0, v 1] := by
  congr 1
  funext i
  rcases i with ⟨_ | _ | k, hi⟩
  · rfl
  · rfl
  · exact absurd hi (by omega)

theorem realize_zero {β : Type} (w : β → M) :
    (zeroTerm : arithLang.Term β).realize w = Z :=
  funMap0 _ _ _

theorem realize_one {β : Type} (w : β → M) :
    (oneTerm : arithLang.Term β).realize w = O :=
  funMap0 _ _ _

theorem realize_add {β : Type} (w : β → M) (a b : arithLang.Term β) :
    (addTerm a b).realize w = A (a.realize w) (b.realize w) :=
  funMap2 _ _

theorem realize_mul {β : Type} (w : β → M) (a b : arithLang.Term β) :
    (mulTerm a b).realize w = Mu (a.realize w) (b.realize w) :=
  funMap2 _ _

/-- The numeral map `ℕ → M`. -/
def e : ℕ → M
  | 0 => Z
  | n + 1 => A (e n) O

end ops

/-- The induction instance used: `0 + x = x`. -/
def φ0 : arithLang.BoundedFormula Empty 1 :=
  BoundedFormula.equal (addTerm zeroTerm (Term.var (Sum.inr 0))) (Term.var (Sum.inr 0))

section model
variable (M : Theory.ModelType.{0,0,0} PA)

theorem ax1 : ∀ x : M, A x Z = x := by
  have h : M ⊨ (BoundedFormula.all
      (BoundedFormula.equal (addTerm (Term.var (Sum.inr 0)) zeroTerm) (Term.var (Sum.inr 0))) :
        arithLang.Sentence) :=
    Theory.realize_sentence_of_mem PA (Or.inl (Or.inl rfl))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
    realize_add, realize_zero, Sum.elim_inr] at h
  exact fun x => h x

theorem ax2 : ∀ x y : M, A x (A y O) = A (A x y) O := by
  have h : M ⊨ (BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (addTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (addTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) oneTerm))) :
          arithLang.Sentence) :=
    Theory.realize_sentence_of_mem PA (Or.inl (Or.inr (Or.inl rfl)))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
    realize_add, realize_one, Sum.elim_inr] at h
  exact fun x y => h x y

theorem ax3 : ∀ x : M, Mu x Z = Z := by
  have h : M ⊨ (BoundedFormula.all
      (BoundedFormula.equal (mulTerm (Term.var (Sum.inr 0)) zeroTerm) zeroTerm) :
        arithLang.Sentence) :=
    Theory.realize_sentence_of_mem PA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
    realize_mul, realize_zero, Sum.elim_inr] at h
  exact fun x => h x

theorem ax4 : ∀ x y : M, Mu x (A y O) = A (Mu x y) x := by
  have h : M ⊨ (BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.equal
        (mulTerm (Term.var (Sum.inr 0)) (addTerm (Term.var (Sum.inr 1)) oneTerm))
        (addTerm (mulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))
          (Term.var (Sum.inr 0))))) :
          arithLang.Sentence) :=
    Theory.realize_sentence_of_mem PA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.Realize, Term.realize_var,
    realize_add, realize_mul, realize_one, Sum.elim_inr] at h
  exact fun x y => h x y

/-- From the induction axiom for `0 + x = x`. -/
theorem zero_add' : ∀ x : M, A Z x = x := by
  have hI : M ⊨ inductionAxiom φ0 := Theory.realize_sentence_of_mem PA (Or.inr ⟨0, φ0, rfl⟩)
  simp only [Sentence.Realize, Formula.Realize, inductionAxiom, φ0, BoundedFormula.alls,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.Realize,
    BoundedFormula.realize_liftAt (n := 1) (n' := 1) (m := 0) (by decide), Term.realize_var,
    realize_add, realize_zero, realize_one, Sum.elim_inr] at hI
  intro x
  refine hI ⟨fun y hy => ?_, fun y hy z hz => ?_⟩ x
  · change y = Z at hy
    change A Z y = y
    rw [hy]
    exact ax1 M Z
  · change A Z y = y at hy
    change z = A y O at hz
    change A Z z = z
    rw [hz, ax2 M, hy]

theorem e_add (a : ℕ) : ∀ b : ℕ, A (e a : M) (e b) = e (a + b)
  | 0 => ax1 M _
  | b + 1 => by
    show A (e a : M) (A (e b) O) = A (e (a + b)) O
    rw [ax2 M, e_add a b]

theorem e_mul (a : ℕ) : ∀ b : ℕ, Mu (e a : M) (e b) = e (a * b)
  | 0 => ax3 M _
  | b + 1 => by
    show Mu (e a : M) (A (e b) O) = e (a * (b + 1))
    rw [ax4 M, e_mul a b, e_add M, Nat.mul_succ]

theorem e_one : (e 1 : M) = O := zero_add' M O

/-- Every closed term realizes in `M` to the numeral of its value in `ℕ`. -/
theorem eval_closed (t : arithLang.Term (Empty ⊕ Fin 0)) (w : Empty ⊕ Fin 0 → M)
    (u : Empty ⊕ Fin 0 → ℕ) : t.realize w = e (t.realize u) := by
  induction t with
  | var a => exact (a.elim (fun z => z.elim) (fun i => i.elim0))
  | @func l f ts ih =>
    rcases l with _ | _ | _ | l
    · change Bool at f
      cases f
      · show Structure.funMap _ _ = Z
        exact funMap0 _ _ _
      · show Structure.funMap _ _ = e 1
        rw [e_one]
        exact funMap0 _ _ _
    · change Empty at f
      exact f.elim
    · change Bool at f
      cases f
      · have h2 : A ((ts 0).realize w) ((ts 1).realize w) =
            (e ((ts 0).realize u + (ts 1).realize u) : M) := by
          rw [ih 0, ih 1]
          exact e_add M _ _
        exact (funMap2 _ _).trans h2
      · have h2 : Mu ((ts 0).realize w) ((ts 1).realize w) =
            (e ((ts 0).realize u * (ts 1).realize u) : M) := by
          rw [ih 0, ih 1]
          exact e_mul M _ _
        exact (funMap2 _ _).trans h2
    · change Empty at f
      exact f.elim

end model

theorem main : OMA.R_mo_456653_R1.H1 := by
  intro s t hst M v xs
  show s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs)
  rw [eval_closed M s (Sum.elim v xs) (Sum.elim default default),
    eval_closed M t (Sum.elim v xs) (Sum.elim default default)]
  congr 1
  have h := (OMA.R_mo_456653_R1.sent ℕ _ default default).mp hst
  simp only [BoundedFormula.Realize] at h
  exact h

end OMA.W48_mo456653_R1_H1

theorem OMA.solution : OMA.R_mo_456653_R1.H1 := OMA.W48_mo456653_R1_H1.main
