import OMAStatements.S_mo_217558
import Mathlib.Algebra.Group.Defs

/-!
Proof of mo-217558. If `u` is compatible, postcomposition with `u` preserves
compatibility (both conditions compose). Conversely, take `A = B` and `c` the
identity family, which is compatible; then `alternate u c = u`. The other two
clauses hold by definition.
-/

namespace OMA.MO217558W67

open OMA.S_mo_217558

theorem compat_id {T : Tests} (B : Cycles T) : compatible (fun i (x : B.group i) => x) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem compat_comp {T : Tests} {A B C : Cycles T} {u : Family B C} {c : Family A B}
    (hu : compatible u) (hc : compatible c) : compatible (alternate u c) := by
  refine ⟨fun i x y => ?_, fun k i j e x => ?_⟩
  · show u i (c i (addCycle A i x y)) = addCycle C i (u i (c i x)) (u i (c i y))
    rw [hc.1, hu.1]
  · show u j (c j (A.op e x)) = C.op e (u i (c i x))
    rw [hc.2, hu.2]

end OMA.MO217558W67

open OMA.S_mo_217558 OMA.MO217558W67 in
theorem OMA.solution : type_of% @OMA.S_mo_217558.main := by
  intro T B C u
  refine ⟨⟨fun hu A c hc => compat_comp hu hc, fun h => h B (fun i x => x) (compat_id B)⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
