/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.MvPowerSeries.LinearMap
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The formal implicit function theorem

Let `F(X, Y)` be a family of power series with `F(0, 0) = 0` in which every monomial occurs in
only finitely many `Fᵢ`. If the Jacobian `implicitJacobian F` is surjective, then
`implicitFunction F hJ` solves `F(X, α(X)) = 0` (`subst_implicitFunction`), and if it is bijective,
this solution is unique (`eq_implicitFunction`).
-/

noncomputable section

open Finsupp Function

namespace MvPowerSeries

variable {R : Type*} [CommRing R] {ι σ τ : Type*}

/-! ## Coefficientwise fixed points -/

section FixedPoint

variable (T : (ι → MvPowerSeries τ R) → ι → MvPowerSeries τ R)

def iterLimit (i : ι) : MvPowerSeries τ R :=
  fun d ↦ coeff d ((T^[d.degree + 1]) 0 i)

variable (hT0 : ∀ a, (HasSubst a ∧ ∀ i, constantCoeff (a i) = 0) →
  HasSubst (T a) ∧ ∀ i, constantCoeff (T a i) = 0)

include hT0

theorem iterate_admissible (n : ℕ) :
    HasSubst ((T^[n]) 0) ∧ ∀ i, constantCoeff ((T^[n]) 0 i) = 0 := by
  induction n with
  | zero => simp [hasSubst_def]
  | succ n ih =>
    rw [iterate_succ_apply']
    exact hT0 _ ih

theorem iterLimit_admissible :
    HasSubst (iterLimit T) ∧ ∀ i, constantCoeff (iterLimit T i) = 0 := by
  have h0 (i : ι) : constantCoeff (iterLimit T i) = 0 := by
    simpa [iterLimit, ← coeff_zero_eq_constantCoeff_apply, coeff_apply] using
      (iterate_admissible T hT0 1).2 i
  exact ⟨⟨fun i ↦ by simp [h0 i], fun d ↦ (iterate_admissible T hT0 (d.degree + 1)).1.coeff_zero d⟩,
    h0⟩

variable (hT : ∀ (n : ℕ) a b, (HasSubst a ∧ (∀ i, constantCoeff (a i) = 0)) →
  (HasSubst b ∧ (∀ i, constantCoeff (b i) = 0)) →
  (∀ i, (n : ℕ∞) ≤ (a i - b i).order) →
  ∀ i, ((n + 1 : ℕ) : ℕ∞) ≤ (T a i - T b i).order)

include hT

theorem le_order_iterate_sub (m k : ℕ) (i : ι) :
    k ≤ ((T^[m + k]) 0 i - (T^[k]) 0 i).order := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, iterate_succ_apply', iterate_succ_apply']
    exact hT k _ _ (iterate_admissible T hT0 _) (iterate_admissible T hT0 _) ih i

theorem le_order_iterLimit_sub (n : ℕ) (i : ι) :
    n ≤ (iterLimit T i - (T^[n]) 0 i).order := by
  refine nat_le_order fun d hd ↦ ?_
  rw [map_sub, sub_eq_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact (coeff_eq_of_lt_order_sub
    ((Nat.cast_lt.mpr (lt_add_one _)).trans_le (le_order_iterate_sub T hT0 hT m _ i))).symm

theorem map_iterLimit : T (iterLimit T) = iterLimit T := by
  funext i
  ext d
  have h := hT _ _ _ (iterLimit_admissible T hT0) (iterate_admissible T hT0 _)
    (le_order_iterLimit_sub T hT0 hT (d.degree + 1)) i
  rw [← iterate_succ_apply' T] at h
  rw [coeff_eq_of_lt_order_sub ((Nat.cast_lt.mpr (by omega)).trans_le h),
    coeff_eq_of_lt_order_sub ((Nat.cast_lt.mpr (by omega)).trans_le
      (le_order_iterLimit_sub T hT0 hT (d.degree + 1 + 1) i))]

end FixedPoint

/-! ## Jacobians -/

section Jacobian

variable (F : ι → MvPowerSeries (σ ⊕ τ) R)

/-- The Jacobian of `F` with respect to the variables `Y`. -/
@[expose] public def implicitJacobian : (τ →₀ R) →ₗ[R] (ι →₀ R) :=
  Finsupp.linearCombination R fun j ↦ ofFamily F (single (Sum.inr j) 1)

variable {F}

public theorem implicitJacobian_single (j : τ) (r : R) :
    implicitJacobian F (single j r) = r • ofFamily F (single (Sum.inr j) 1) :=
  Finsupp.linearCombination_single ..

@[simp]
public theorem implicitJacobian_single_one_apply (hF : ∀ d, {i | coeff d (F i) ≠ 0}.Finite)
    (j : τ) (i : ι) : implicitJacobian F (single j 1) i = coeff (single (Sum.inr j) 1) (F i) := by
  simp [implicitJacobian_single, ofFamily_apply hF]

public theorem implicitJacobian_apply (hF : ∀ d, {i | coeff d (F i) ≠ 0}.Finite) (v : τ →₀ R)
    (i : ι) : implicitJacobian F v i = v.sum fun j r ↦ coeff (single (Sum.inr j) 1) (F i) * r := by
  simp [implicitJacobian, Finsupp.linearCombination_apply, Finsupp.sum_apply, mul_comm,
    ofFamily_apply hF]

end Jacobian

/-! ## The implicit function theorem -/

section Implicit

variable {F : ι → MvPowerSeries (σ ⊕ τ) R} (hF0 : ∀ i, constantCoeff (F i) = 0) (hF : HasSubst F)
  {a b : τ → MvPowerSeries σ R}

theorem ofFamily_X_inr (k : τ) : ofFamily (X ∘ Sum.inr : τ → MvPowerSeries (σ ⊕ τ) R)
    (single (Sum.inr k) 1) = single k 1 := by
  classical
  ext j
  simp [ofFamily_apply (HasSubst.X.comp_injective Sum.inr_injective).coeff_zero,
    coeff_index_single_X, Finsupp.single_apply, eq_comm]

theorem subst_toFamily_lmap_ofFamily_X_inr (L : (τ →₀ R) →ₗ[R] (ι →₀ R)) (ha : HasSubst a)
    (i : ι) :
    ((lmap L (ofFamily (X ∘ Sum.inr))).toFamily i).subst (Sum.elim X a) =
      (lmap L (ofFamily a)).toFamily i := by
  rw [subst_toFamily_lmap_ofFamily L (HasSubst.X.comp_injective Sum.inr_injective)
    (HasSubst.X.sumElim ha) i]
  congr 3
  funext j
  simp [subst_X (HasSubst.X.sumElim ha)]

theorem le_order_subst_sumElim_sub_subst {f : MvPowerSeries (σ ⊕ τ) R}
    (hf : ∀ k, coeff (single (Sum.inr k) 1) f = 0) (n : ℕ)
    (ha : HasSubst a ∧ ∀ j, constantCoeff (a j) = 0)
    (hb : HasSubst b ∧ ∀ j, constantCoeff (b j) = 0) (h : ∀ j, n ≤ (a j - b j).order) :
    n + 1 ≤ (f.subst (Sum.elim X a) - f.subst (Sum.elim X b)).order := by
  refine add_le_order_subst_sub_subst f (HasSubst.X.sumElim ha.1) (HasSubst.X.sumElim hb.1)
    (fun s ↦ ?_) (fun s ↦ ?_) (by simp [h]) (by rintro (s | k) <;> simp [hf])
  · exact one_le_order_iff_constCoeff_eq_zero.mpr (by rcases s with s | s <;> simp [ha.2])
  · exact one_le_order_iff_constCoeff_eq_zero.mpr (by rcases s with s | s <;> simp [hb.2])

section Existence

variable (hJ : Surjective (implicitJacobian F))

variable (F) in
/-- The solution `α` of `F(X, α(X)) = 0` given by the implicit function theorem. -/
@[expose] public def implicitFunction (j : τ) : MvPowerSeries σ R :=
  fun d ↦ coeff d (((fun a j ↦
    ((lmap (LinearMap.splittingOfFinsuppSurjective _ hJ ∘ₗ implicitJacobian F)
        (ofFamily (X ∘ Sum.inr : τ → MvPowerSeries (σ ⊕ τ) R))).toFamily j -
      (lmap (LinearMap.splittingOfFinsuppSurjective _ hJ) (ofFamily F)).toFamily j).subst
      (Sum.elim X a))^[d.degree + 1]) 0 j)

variable (F) in
/-- The step map `a ↦ (K J)(a) - (K F)(X, a)`. -/
def implicitStep (K : (ι →₀ R) →ₗ[R] (τ →₀ R)) (a : τ → MvPowerSeries σ R) (j : τ) :
    MvPowerSeries σ R :=
  ((lmap (K ∘ₗ implicitJacobian F)
      (ofFamily (X ∘ Sum.inr : τ → MvPowerSeries (σ ⊕ τ) R))).toFamily j -
    (lmap K (ofFamily F)).toFamily j).subst (Sum.elim X a)

theorem implicitFunction_apply : implicitFunction F hJ =
    iterLimit (implicitStep F (LinearMap.splittingOfFinsuppSurjective _ hJ)) :=
  rfl

variable {K : (ι →₀ R) →ₗ[R] (τ →₀ R)}

include hF0 in
theorem implicitStep_admissible (ha : HasSubst a ∧ ∀ j, constantCoeff (a j) = 0) :
    HasSubst (implicitStep F K a) ∧ ∀ j, constantCoeff (implicitStep F K a j) = 0 := by
  have hp := HasSubst.X.sumElim ha.1
  have hX0 (j : τ) : constantCoeff ((X ∘ Sum.inr : τ → MvPowerSeries (σ ⊕ τ) R) j) = 0 := by
    simp
  refine ⟨((HasSubst.toFamily_lmap_ofFamily _ hX0).sub
    (HasSubst.toFamily_lmap_ofFamily K hF0)).subst hp, fun j ↦ ?_⟩
  refine constantCoeff_subst_eq_zero hp (by rintro (s | t) <;> simp [ha.2]) ?_
  rw [map_sub, constantCoeff_toFamily_lmap_ofFamily _ hX0,
    constantCoeff_toFamily_lmap_ofFamily _ hF0, sub_zero]

theorem implicitStep_contract (n : ℕ) (ha : HasSubst a ∧ ∀ j, constantCoeff (a j) = 0)
    (hb : HasSubst b ∧ ∀ j, constantCoeff (b j) = 0) (h : ∀ j, n ≤ (a j - b j).order) (j : τ) :
    n + 1 ≤ (implicitStep F K a j - implicitStep F K b j).order := by
  refine le_order_subst_sumElim_sub_subst (fun k ↦ ?_) n ha hb h
  rw [map_sub, coeff_toFamily, coeff_toFamily, lmap_apply, lmap_apply, ofFamily_X_inr,
    LinearMap.comp_apply, implicitJacobian_single, one_smul, sub_self]

include hF in
theorem implicitStep_eq (ha : HasSubst a) (j : τ) :
    implicitStep F K a j = (lmap (K ∘ₗ implicitJacobian F) (ofFamily a)).toFamily j -
      (lmap K (ofFamily fun i ↦ (F i).subst (Sum.elim X a))).toFamily j := by
  rw [implicitStep, subst_sub (HasSubst.X.sumElim ha), subst_toFamily_lmap_ofFamily_X_inr _ ha,
    subst_toFamily_lmap_ofFamily K hF (HasSubst.X.sumElim ha)]

include hF0 hJ

@[simp]
public theorem constantCoeff_implicitFunction (j : τ) :
    constantCoeff (implicitFunction F hJ j) = 0 := by
  rw [implicitFunction_apply]
  exact (iterLimit_admissible _ fun _ ha ↦ implicitStep_admissible hF0 ha).2 j

public theorem HasSubst.implicitFunction : HasSubst (implicitFunction F hJ) := by
  rw [implicitFunction_apply]
  exact (iterLimit_admissible _ fun _ ha ↦ implicitStep_admissible hF0 ha).1

include hF in
@[simp]
public theorem subst_implicitFunction (i : ι) :
    (F i).subst (Sum.elim X (implicitFunction F hJ)) = 0 := by
  have hJK : ∀ v, implicitJacobian F (LinearMap.splittingOfFinsuppSurjective _ hJ v) = v :=
    LinearMap.leftInverse_splittingOfFinsuppSurjective _ hJ
  have ha := HasSubst.implicitFunction hF0 hJ
  rw [implicitFunction_apply] at ha ⊢
  have hfix := map_iterLimit (implicitStep F (LinearMap.splittingOfFinsuppSurjective _ hJ))
    (fun _ ha ↦ implicitStep_admissible hF0 ha)
    (fun n _ _ ha hb h ↦ implicitStep_contract n ha hb h)
  generalize LinearMap.splittingOfFinsuppSurjective _ hJ = K at hJK ha hfix ⊢
  generalize iterLimit (implicitStep F K) = a at ha hfix ⊢
  ext d
  have h : K (implicitJacobian F (ofFamily a d)) -
      K (ofFamily (fun i ↦ (F i).subst (Sum.elim X a)) d) = ofFamily a d := by
    ext j
    simpa [implicitStep_eq hF ha, lmap_apply, ofFamily_apply ha.coeff_zero] using
      congrArg (coeff d) (congrFun hfix j)
  have := congrArg (implicitJacobian F) h
  rw [map_sub, hJK, hJK, sub_eq_self] at this
  simpa [ofFamily_apply (hF.subst (HasSubst.X.sumElim ha)).coeff_zero] using
    DFunLike.congr_fun this i

end Existence

section Bijective

variable (hJ : Bijective (implicitJacobian F))

include hF0 hF hJ

public theorem eq_implicitFunction (a : τ → MvPowerSeries σ R) (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (h : ∀ i, (F i).subst (Sum.elim X a) = 0) :
    a = implicitFunction F hJ.2 := by
  have hb := HasSubst.implicitFunction hF0 hJ.2
  have hb0 := constantCoeff_implicitFunction hF0 hJ.2
  have hab (i : ι) := (h i).trans (subst_implicitFunction hF0 hF hJ.2 i).symm
  generalize implicitFunction F hJ.2 = b at hb hb0 hab ⊢
  have hlin (i : ι) (k : τ) : coeff (single (Sum.inr k) 1)
      ((lmap (implicitJacobian F) (ofFamily (X ∘ Sum.inr))).toFamily i - F i) = 0 := by
    simp [lmap_apply, ofFamily_X_inr, implicitJacobian_single_one_apply hF.coeff_zero]
  have key (n : ℕ) : ∀ j, (n : ℕ∞) ≤ (a j - b j).order := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc (d : σ →₀ ℕ) (hd : d.degree < n + 1) : ofFamily a d = ofFamily b d := by
        refine hJ.1 (Finsupp.ext fun i ↦ ?_)
        have := le_order_subst_sumElim_sub_subst (hlin i) n ⟨ha, ha0⟩ ⟨hb, hb0⟩ ih
        rw [subst_sub (HasSubst.X.sumElim ha), subst_sub (HasSubst.X.sumElim hb), hab i,
          sub_sub_sub_cancel_right, subst_toFamily_lmap_ofFamily_X_inr _ ha,
          subst_toFamily_lmap_ofFamily_X_inr _ hb] at this
        exact coeff_eq_of_lt_order_sub ((Nat.cast_lt.mpr hd).trans_le this)
      intro j
      refine nat_le_order fun d hd ↦ ?_
      rw [map_sub, sub_eq_zero]
      simpa [ofFamily_apply ha.coeff_zero, ofFamily_apply hb.coeff_zero] using
        congr($(hc d hd) j)
  funext j
  ext d
  exact coeff_eq_of_lt_order_sub ((Nat.cast_lt.mpr (lt_add_one _)).trans_le (key _ j))

end Bijective

end Implicit

/-! ## Finite-dimensional case -/

section Finite

variable [Fintype τ] [DecidableEq τ] {F : τ → MvPowerSeries (σ ⊕ τ) R}

public theorem bijective_implicitJacobian_of_isUnit
    (hJ : IsUnit (Matrix.of fun i j ↦ coeff (single (Sum.inr j) 1) (F i))) :
    Bijective (implicitJacobian F) := by
  have h : LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne (implicitJacobian F) =
      Matrix.of fun i j ↦ coeff (single (Sum.inr j) 1) (F i) := by
    ext i j
    simp [LinearMap.toMatrixAlgEquiv_apply,
      implicitJacobian_single_one_apply fun _ ↦ Set.toFinite _]
  rw [← h, isUnit_map_iff] at hJ
  exact (Module.End.isUnit_iff _).mp hJ

public theorem bijective_implicitJacobian_of_isUnit_det
    (hJ : IsUnit (Matrix.of fun i j ↦ coeff (single (Sum.inr j) 1) (F i)).det) :
    Bijective (implicitJacobian F) :=
  bijective_implicitJacobian_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hJ)

end Finite

end MvPowerSeries
