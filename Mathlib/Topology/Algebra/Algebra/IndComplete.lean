/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Ind-complete algebras

A topological `R`-algebra `S` is *ind-complete* (`IsIndComplete R S`) if it is a directed union
of complete `R`-subalgebras, e.g. an algebraic extension of a nonarchimedean local field.

## Main statements

* `isIndComplete_iff_forall_finite`: if `S` is T0, then `S` is ind-complete iff every finite
  subset of `S` is contained in a complete `R`-subalgebra.
-/

public section

/-- An `R`-algebra `S` is ind-complete if it is a directed union of complete `R`-subalgebras. -/
class IsIndComplete (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    [UniformSpace S] : Prop where
  exists_directedOn : ∃ 𝒯 : Set (Subalgebra R S), DirectedOn (· ≤ ·) 𝒯 ∧
    (∀ T ∈ 𝒯, IsComplete (T : Set S)) ∧ ∀ x : S, ∃ T ∈ 𝒯, x ∈ T

namespace IsIndComplete

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [UniformSpace S]

theorem of_directed {ι : Sort*} (T : ι → Subalgebra R S) (hdir : Directed (· ≤ ·) T)
    (hT : ∀ i, IsComplete (T i : Set S)) (hcov : ∀ x, ∃ i, x ∈ T i) : IsIndComplete R S where
  exists_directedOn := ⟨Set.range T, directedOn_range.2 hdir, Set.forall_mem_range.2 hT,
    fun x ↦ let ⟨i, hi⟩ := hcov x; ⟨T i, ⟨i, rfl⟩, hi⟩⟩

instance (priority := 100) of_completeSpace [CompleteSpace S] : IsIndComplete R S :=
  of_directed (fun _ : Unit ↦ ⊤) (fun _ _ ↦ ⟨(), le_rfl, le_rfl⟩)
    (fun _ ↦ by simpa using isComplete_univ) (fun _ ↦ ⟨(), trivial⟩)

theorem exists_isComplete [IsIndComplete R S] {s : Set S} (hs : s.Finite) :
    ∃ T : Subalgebra R S, s ⊆ T ∧ IsComplete (T : Set S) := by
  obtain ⟨𝒯, hdir, hc, hcov⟩ := exists_directedOn (R := R) (S := S)
  have hn : 𝒯.Nonempty := let ⟨T, hT, _⟩ := hcov 0; ⟨T, hT⟩
  obtain ⟨T, hT, hsT⟩ :=
    hdir.exists_mem_subset_of_finset_subset_biUnion (f := ((↑) : Subalgebra R S → Set S)) hn
      (s := hs.toFinset) fun x hx ↦ let ⟨T, hT, hxT⟩ := hcov x; Set.mem_biUnion hT hxT
  exact ⟨T, by simpa using hsT, hc T hT⟩

theorem exists_completeSpace [IsIndComplete R S] {σ : Type*} [Finite σ] (a : σ → S) :
    ∃ T : Subalgebra R S, (∀ i, a i ∈ T) ∧ CompleteSpace T := by
  obtain ⟨T, hT, hc⟩ := exists_isComplete (R := R) (Set.finite_range a)
  exact ⟨T, fun i ↦ hT ⟨i, rfl⟩, hc.completeSpace_coe⟩

theorem of_forall_finite [IsSemitopologicalSemiring S] [T0Space S]
    (h : ∀ s : Set S, s.Finite → ∃ T : Subalgebra R S, s ⊆ T ∧ IsComplete (T : Set S)) :
    IsIndComplete R S := by
  refine of_directed (ι := {s : Set S // s.Finite})
    (fun s ↦ (Algebra.adjoin R s.val).topologicalClosure) ?_ ?_ ?_
  · rintro ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨⟨s ∪ t, hs.union ht⟩,
      Subalgebra.topologicalClosure_mono (Algebra.adjoin_mono Set.subset_union_left),
      Subalgebra.topologicalClosure_mono (Algebra.adjoin_mono Set.subset_union_right)⟩
  · rintro ⟨s, hs⟩
    obtain ⟨T, hsT, hT⟩ := h s hs
    exact hT.of_isClosed_subset (Subalgebra.isClosed_topologicalClosure _)
      (Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le hsT) hT.isClosed)
  · exact fun x ↦ ⟨⟨{x}, Set.finite_singleton x⟩,
      Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin rfl)⟩

theorem _root_.isIndComplete_iff_forall_finite [IsSemitopologicalSemiring S] [T0Space S] :
    IsIndComplete R S ↔
      ∀ s : Set S, s.Finite → ∃ T : Subalgebra R S, s ⊆ T ∧ IsComplete (T : Set S) :=
  ⟨fun _ _ hs ↦ exists_isComplete hs, of_forall_finite⟩

theorem restrictScalars (A : Type*) [CommSemiring A] [Algebra R A] [Algebra A S]
    [IsScalarTower R A S] [IsIndComplete A S] : IsIndComplete R S := by
  obtain ⟨𝒯, hdir, hc, hcov⟩ := exists_directedOn (R := A) (S := S)
  exact of_directed (ι := 𝒯) (fun T ↦ T.val.restrictScalars R)
    ((directedOn_iff_directed.1 hdir).mono_comp (g := Subalgebra.restrictScalars R) _
      fun _ _ h _ hx ↦ h hx) (fun T ↦ hc _ T.prop)
    fun x ↦ let ⟨T, hT, hx⟩ := hcov x; ⟨⟨T, hT⟩, hx⟩

theorem of_isUniformInducing {S' : Type*} [Semiring S'] [Algebra R S'] [UniformSpace S']
    [T0Space S] [IsIndComplete R S] (f : S' →ₐ[R] S) (hf : IsUniformInducing f)
    (hc : IsClosed (Set.range f)) : IsIndComplete R S' := by
  obtain ⟨𝒯, hdir, hcT, hcov⟩ := exists_directedOn (R := R) (S := S)
  refine of_directed (ι := 𝒯) (fun T ↦ T.val.comap f)
    ((directedOn_iff_directed.1 hdir).mono_comp (g := Subalgebra.comap f) _
      fun _ _ h _ hx ↦ h hx) (fun T ↦ ?_)
    fun x ↦ let ⟨T, hT, hx⟩ := hcov (f x); ⟨⟨T, hT⟩, hx⟩
  have hT := hcT _ T.prop
  rw [← hf.isComplete_iff, Subalgebra.coe_comap, Set.image_preimage_eq_inter_range]
  exact hT.of_isClosed_subset (hT.isClosed.inter hc) Set.inter_subset_left

end IsIndComplete
