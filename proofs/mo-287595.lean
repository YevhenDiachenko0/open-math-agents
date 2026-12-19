import OMAStatements.S_mo_287595
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Units

/-!
Proof of mo-287595. Work in the universal case `K[X]` with `a = X`. The value
`E K[X] X` is a unit of `K[X]`, hence a constant `C c`. Evaluating at `0`
(a `K`-algebra map) and using naturality and `E K 0 = 1` gives `c = 1`.
For any `A` and `a`, the `K`-algebra map `aeval a` sends `X` to `a`, so
naturality gives `E A a = aeval a 1 = 1`.
-/

namespace OMA.MO287595W67

open Polynomial

theorem univ (K : Type) [Field K]
    (E : ∀ (A : Type) [CommRing A] [Algebra K A], A → Aˣ)
    (h0 : ∀ (A : Type) [CommRing A] [Algebra K A], E A 0 = 1)
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
      (f : A →ₐ[K] B) (a : A), f (E A a : A) = (E B (f a) : B)) :
    ((E K[X] X : K[X]ˣ) : K[X]) = 1 := by
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (E K[X] X).isUnit
  have h := hnat K[X] K (Polynomial.aeval (0 : K)) X
  rw [← hr, Polynomial.aeval_C, Polynomial.aeval_X, h0] at h
  rw [← hr]
  simp only [Units.val_one, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, Polynomial.C_1]

end OMA.MO287595W67

theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E h0 hnat A _ _ a
  apply Units.ext
  have h := hnat (Polynomial K) A (Polynomial.aeval a) Polynomial.X
  rw [OMA.MO287595W67.univ K E h0 hnat, map_one, Polynomial.aeval_X] at h
  rw [Units.val_one, h]
