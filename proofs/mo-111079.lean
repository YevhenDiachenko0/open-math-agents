import OMAStatements.S_mo_111079
import Mathlib

namespace OMA.MO111079

open NormedSpace OMA.S_mo_111079

variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma Phi_incl (T : X →L[𝕜] X) (x : X) :
    Phi T (inclusionInDoubleDual 𝕜 X x) = inclusionInDoubleDual 𝕜 X (T x) := by
  ext g
  simp [Phi, dualMap, dual_def]

lemma closed_range [CompleteSpace X] :
    IsClosed (Set.range (inclusionInDoubleDual 𝕜 X)) := by
  exact (inclusionInDoubleDualLi (E := X) 𝕜).isometry.isUniformInducing.isComplete_range.isClosed

/-- Hahn-Banach: a functional vanishing on a closed subspace and not at a point outside. -/
lemma exists_sep {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : Submodule 𝕜 E)
    (hp : IsClosed (p : Set E)) (y : E) (hy : y ∉ p) :
    ∃ L : StrongDual 𝕜 E, L y ≠ 0 ∧ ∀ x ∈ p, L x = 0 := by
  have : IsClosed (p : Set E) := hp
  have hne : ‖p.mkQ y‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    exact hy ((Submodule.Quotient.mk_eq_zero p).1 h)
  obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (p.mkQ y) hne
  refine ⟨g.comp p.mkQL, ?_, ?_⟩
  · have : g (p.mkQ y) ≠ 0 := by
      rw [hg]
      exact_mod_cast hne
    simpa using this
  · intro x hx
    have : p.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero p).2 hx
    simp [this]

end OMA.MO111079

open NormedSpace OMA.S_mo_111079 OMA.MO111079 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111079.main) := by
  rintro ⟨𝕜, X, i1, i2, i3, i4, hns, hd⟩
  -- a point of the bidual outside the canonical image
  have hex : ∃ φ : StrongDual 𝕜 (StrongDual 𝕜 X), φ ∉ Set.range (inclusionInDoubleDual 𝕜 X) := by
    by_contra h
    push Not at h
    exact hns h
  obtain ⟨φ, hφ⟩ := hex
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    exact hφ ⟨0, by simp⟩
  obtain ⟨f, hf⟩ : ∃ f : StrongDual 𝕜 X, φ f ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ0 (ContinuousLinearMap.ext h)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  obtain ⟨x0, hx0⟩ : ∃ x0 : X, f x0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (ContinuousLinearMap.ext h)
  -- the operator S ψ = ψ f • φ on the bidual
  let S : StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 X) f).smulRight φ
  have hS : S (inclusionInDoubleDual 𝕜 X x0) = f x0 • φ := by
    simp [S, dual_def]
  let p : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) :=
    LinearMap.range (inclusionInDoubleDual 𝕜 X).toLinearMap
  have hpc : IsClosed (p : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) := by
    have := closed_range (𝕜 := 𝕜) (X := X)
    have h2 : (p : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) = Set.range (inclusionInDoubleDual 𝕜 X) := by
      ext z
      simp [p]
    rw [h2]
    exact this
  have hy : f x0 • φ ∉ p := by
    intro h
    have h2 : (f x0)⁻¹ • (f x0 • φ) ∈ p := p.smul_mem _ h
    rw [smul_smul, inv_mul_cancel₀ hx0, one_smul] at h2
    obtain ⟨x, hx⟩ := h2
    exact hφ ⟨x, hx⟩
  obtain ⟨L, hL, hLp⟩ := exists_sep (𝕜 := 𝕜) p hpc (f x0 • φ) hy
  have hLT : ∀ T : X →L[𝕜] X, L (Phi T (inclusionInDoubleDual 𝕜 X x0)) = 0 := by
    intro T
    rw [Phi_incl]
    exact hLp _ ⟨T x0, rfl⟩
  rcases hd with hd | hd
  · -- pointwise (strong operator) topology
    let ev : (StrongDual 𝕜 (StrongDual 𝕜 X) →Lₚₜ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) →L[𝕜]
        StrongDual 𝕜 (StrongDual 𝕜 X) :=
      PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) _ (inclusionInDoubleDual 𝕜 X x0)
    let U : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →Lₚₜ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :=
      {R | L (ev R) ≠ 0}
    have hU : IsOpen U := by
      have hc : Continuous fun R => L (ev R) := L.continuous.comp ev.continuous
      exact isOpen_ne_fun hc continuous_const
    have hSU : (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜)
            (StrongDual 𝕜 (StrongDual 𝕜 X)) (StrongDual 𝕜 (StrongDual 𝕜 X)) S) ∈ U := by
      show L (S (inclusionInDoubleDual 𝕜 X x0)) ≠ 0
      rw [hS]
      exact hL
    obtain ⟨R, ⟨T, rfl⟩, hRU⟩ := hd.exists_mem_open hU ⟨_, hSU⟩
    exact hRU (hLT T)
  · let U : Set (StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) :=
      {R | L (R (inclusionInDoubleDual 𝕜 X x0)) ≠ 0}
    have hU : IsOpen U := by
      have hc : Continuous fun R : (StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜]
          StrongDual 𝕜 (StrongDual 𝕜 X)) => L (R (inclusionInDoubleDual 𝕜 X x0)) :=
        ContinuousLinearMapWOT.continuous_dual_apply _ L
      exact isOpen_ne_fun hc continuous_const
    have hSU : (ContinuousLinearMapWOT.ofCLM S :
        StrongDual 𝕜 (StrongDual 𝕜 X) →WOT[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X)) ∈ U := by
      show L (S (inclusionInDoubleDual 𝕜 X x0)) ≠ 0
      rw [hS]
      exact hL
    obtain ⟨R, ⟨T, rfl⟩, hRU⟩ := hd.exists_mem_open hU ⟨_, hSU⟩
    exact hRU (hLT T)
