/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# The convolution algebra `L¹(G)`

Let `G` be an additive group with a right invariant s-finite measure `μ`. We define the type
synonym `MeasureTheory.L1Conv 𝕜 μ` of `L¹(G) = Lp 𝕜 1 μ`, and make it a non-unital normed ring
under the convolution `MeasureTheory.convolution`, `(f * g)(x) = ∫ f(y) g(x - y) dμ(y)`,
commutative if `G` is.

## Main definitions and results

* `MeasureTheory.L1Conv 𝕜 μ`: the type synonym of `Lp 𝕜 1 μ` whose multiplication is convolution.
  `L1Conv.toConv` and `L1Conv.ofConv` convert between the two.
* `MeasureTheory.L1Conv.coeFn_mul`: the product is `MeasureTheory.convolution` almost everywhere.
* `MeasureTheory.L1Conv.instNonUnitalNormedRing`: `L¹(G)` is a non-unital normed ring under
  convolution.
* `MeasureTheory.L1Conv.instNonUnitalNormedCommRing`: `L¹(G)` is commutative if `G` is.

## Implementation notes

We use a type synonym since `Lp 𝕜 1 μ` already has a pointwise `Star`, which is not the involution
`f ↦ (x ↦ conj (f (-x)))` of the convolution algebra.

The assumptions `[SFinite μ] [MeasurableAdd₂ G]` are needed for the convolution of two integrable
functions to be integrable. For a Haar measure, they hold if `G` is second countable.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal Convolution

namespace MeasureTheory

/-- The type synonym of `L¹(G) = Lp 𝕜 1 μ` whose multiplication is the convolution with respect to
`μ`. Use `L1Conv.toConv` and `L1Conv.ofConv` to convert between `Lp 𝕜 1 μ` and `L1Conv 𝕜 μ`. -/
structure L1Conv (𝕜 : Type*) [NormedAddCommGroup 𝕜] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) where
  /-- Converts an element of `Lp 𝕜 1 μ` to `L1Conv 𝕜 μ`. -/ toConv ::
  /-- Converts an element of `L1Conv 𝕜 μ` back to `Lp 𝕜 1 μ`. -/ ofConv : Lp 𝕜 1 μ

namespace L1Conv

open Lean.PrettyPrinter.Delaborator in
/-- This prevents `toConv f` being printed as `{ ofConv := f }` by `delabStructureInstance`. -/
@[app_delab toConv]
meta def delabToConv : Delab := delabApp

/-! ### The normed space structure -/

section Basic

variable {R 𝕜 G : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace G] {μ : Measure G}

theorem ofConv_toConv (f : Lp 𝕜 1 μ) : ofConv (toConv f) = f :=
  rfl

@[simp]
theorem toConv_ofConv (f : L1Conv 𝕜 μ) : toConv (ofConv f) = f :=
  rfl

theorem ofConv_injective : Function.Injective (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Function.LeftInverse.injective toConv_ofConv

theorem ofConv_surjective : Function.Surjective (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Function.RightInverse.surjective ofConv_toConv

@[ext]
protected theorem ext {f g : L1Conv 𝕜 μ} (h : ofConv f = ofConv g) : f = g :=
  ofConv_injective h

noncomputable instance : CoeFun (L1Conv 𝕜 μ) fun _ ↦ G → 𝕜 where
  coe f := ofConv f

variable (𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as an equivalence. -/
protected def equiv : L1Conv 𝕜 μ ≃ Lp 𝕜 1 μ where
  toFun := ofConv
  invFun := toConv
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (L1Conv 𝕜 μ) :=
  fast_instance% (L1Conv.equiv 𝕜 μ).addCommGroup

@[simp] theorem ofConv_zero : ofConv (0 : L1Conv 𝕜 μ) = 0 := rfl
@[simp] theorem toConv_zero : toConv (0 : Lp 𝕜 1 μ) = 0 := rfl
@[simp] theorem ofConv_add (f g : L1Conv 𝕜 μ) : ofConv (f + g) = ofConv f + ofConv g := rfl
@[simp] theorem toConv_add (f g : Lp 𝕜 1 μ) : toConv (f + g) = toConv f + toConv g := rfl
@[simp] theorem ofConv_neg (f : L1Conv 𝕜 μ) : ofConv (-f) = -ofConv f := rfl
@[simp] theorem toConv_neg (f : Lp 𝕜 1 μ) : toConv (-f) = -toConv f := rfl
@[simp] theorem ofConv_sub (f g : L1Conv 𝕜 μ) : ofConv (f - g) = ofConv f - ofConv g := rfl
@[simp] theorem toConv_sub (f g : Lp 𝕜 1 μ) : toConv (f - g) = toConv f - toConv g := rfl

variable (𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as an additive equivalence. -/
protected def addEquiv : L1Conv 𝕜 μ ≃+ Lp 𝕜 1 μ where
  __ := L1Conv.equiv 𝕜 μ
  map_add' _ _ := rfl

section Module

variable [Semiring R] [Module R (Lp 𝕜 1 μ)]

instance : Module R (L1Conv 𝕜 μ) :=
  fast_instance% (L1Conv.addEquiv 𝕜 μ).module R

@[simp] theorem ofConv_smul (c : R) (f : L1Conv 𝕜 μ) : ofConv (c • f) = c • ofConv f := rfl
@[simp] theorem toConv_smul (c : R) (f : Lp 𝕜 1 μ) : toConv (c • f) = c • toConv f := rfl

end Module

noncomputable instance : NormedAddCommGroup (L1Conv 𝕜 μ) :=
  NormedAddCommGroup.induced _ _
    { toFun := ofConv, map_zero' := rfl, map_add' := fun _ _ ↦ rfl : L1Conv 𝕜 μ →+ Lp 𝕜 1 μ }
    ofConv_injective

@[simp] theorem norm_ofConv (f : L1Conv 𝕜 μ) : ‖ofConv f‖ = ‖f‖ := rfl
@[simp] theorem norm_toConv (f : Lp 𝕜 1 μ) : ‖toConv f‖ = ‖f‖ := rfl

theorem isometry_ofConv : Isometry (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

theorem isometry_toConv : Isometry (toConv : Lp 𝕜 1 μ → L1Conv 𝕜 μ) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

@[fun_prop]
theorem continuous_ofConv : Continuous (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  isometry_ofConv.continuous

@[fun_prop]
theorem continuous_toConv : Continuous (toConv : Lp 𝕜 1 μ → L1Conv 𝕜 μ) :=
  isometry_toConv.continuous

instance [CompleteSpace 𝕜] : CompleteSpace (L1Conv 𝕜 μ) :=
  (isometry_ofConv.isUniformInducing.completeSpace_congr ofConv_surjective).2 inferInstance

instance [NormedField R] [NormedSpace R 𝕜] : NormedSpace R (L1Conv 𝕜 μ) where
  norm_smul_le c f := norm_smul_le c (ofConv f)

variable (R 𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as a linear isometry equivalence. -/
def linearIsometryEquiv [Semiring R] [Module R (Lp 𝕜 1 μ)] : L1Conv 𝕜 μ ≃ₗᵢ[R] Lp 𝕜 1 μ where
  __ := L1Conv.addEquiv 𝕜 μ
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem linearIsometryEquiv_apply [Semiring R] [Module R (Lp 𝕜 1 μ)] (f : L1Conv 𝕜 μ) :
    linearIsometryEquiv R 𝕜 μ f = ofConv f :=
  rfl

@[simp]
theorem linearIsometryEquiv_symm_apply [Semiring R] [Module R (Lp 𝕜 1 μ)] (f : Lp 𝕜 1 μ) :
    (linearIsometryEquiv R 𝕜 μ).symm f = toConv f :=
  rfl

end Basic

/-! ### The convolution product -/

variable {G 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace G]

section AddGroup

variable [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
  [μ.IsAddRightInvariant]

/-- The convolution `(f * g)(x) = ∫ f(y) g(x - y) dμ(y)` on `L¹(G)`. -/
noncomputable instance : Mul (L1Conv 𝕜 μ) where
  mul f g := toConv <| Integrable.toL1 _ <|
    (L1.integrable_coeFn (ofConv f)).integrable_convolution (.mul 𝕜 𝕜)
      (L1.integrable_coeFn (ofConv g))

theorem ofConv_mul (f g : L1Conv 𝕜 μ) :
    ofConv (f * g) = Integrable.toL1 _
      ((L1.integrable_coeFn (ofConv f)).integrable_convolution (.mul 𝕜 𝕜)
        (L1.integrable_coeFn (ofConv g))) :=
  rfl

theorem coeFn_mul (f g : L1Conv 𝕜 μ) : (f * g : L1Conv 𝕜 μ) =ᵐ[μ] f ⋆[.mul 𝕜 𝕜, μ] g :=
  Integrable.coeFn_toL1 <| (L1.integrable_coeFn _).integrable_convolution _ (L1.integrable_coeFn _)

theorem coeFn_toConv_mul_toConv {f g : G → 𝕜} (hf : Integrable f μ) (hg : Integrable g μ) :
    (toConv (hf.toL1 f) * toConv (hg.toL1 g) : L1Conv 𝕜 μ) =ᵐ[μ] f ⋆[.mul 𝕜 𝕜, μ] g := by
  rw [← convolution_congr _ hf.coeFn_toL1 hg.coeFn_toL1]
  exact coeFn_mul _ _

protected theorem norm_mul_le (f g : L1Conv 𝕜 μ) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  have hf := L1.integrable_coeFn (ofConv f)
  have hg := L1.integrable_coeFn (ofConv g)
  rw [← norm_ofConv, ofConv_mul, L1.norm_of_fun_eq_integral_norm, ← norm_ofConv,
    L1.norm_eq_integral_norm, ← norm_ofConv, L1.norm_eq_integral_norm]
  refine (integral_mono (hf.integrable_convolution (.mul 𝕜 𝕜) hg).norm
    (hf.norm.integrable_convolution (.mul ℝ ℝ) hg.norm) fun x ↦ ?_).trans_eq
    (integral_convolution (.mul ℝ ℝ) hf.norm hg.norm)
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [convolution_def])

protected theorem zero_mul (f : L1Conv 𝕜 μ) : 0 * f = 0 := by
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_zero, convolution_congr _ (Lp.coeFn_zero 𝕜 1 μ) .rfl, zero_convolution]
  exact (Lp.coeFn_zero 𝕜 1 μ).symm

protected theorem mul_zero (f : L1Conv 𝕜 μ) : f * 0 = 0 := by
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_zero, convolution_congr _ .rfl (Lp.coeFn_zero 𝕜 1 μ), convolution_zero]
  exact (Lp.coeFn_zero 𝕜 1 μ).symm

protected theorem smul_mul (c : 𝕜) (f g : L1Conv 𝕜 μ) : (c • f) * g = c • (f * g) := by
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_smul, ofConv_smul, convolution_congr _ (Lp.coeFn_smul c (ofConv f)) .rfl,
    smul_convolution]
  filter_upwards [coeFn_mul f g, Lp.coeFn_smul c (ofConv (f * g))] with x h h'
  rw [h', Pi.smul_apply, Pi.smul_apply, h]

protected theorem mul_smul (c : 𝕜) (f g : L1Conv 𝕜 μ) : f * (c • g) = c • (f * g) := by
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_smul, ofConv_smul, convolution_congr _ .rfl (Lp.coeFn_smul c (ofConv g)),
    convolution_smul]
  filter_upwards [coeFn_mul f g, Lp.coeFn_smul c (ofConv (f * g))] with x h h'
  rw [h', Pi.smul_apply, Pi.smul_apply, h]

protected theorem mul_add (f g h : L1Conv 𝕜 μ) : f * (g + h) = f * g + f * h := by
  have hf := L1.integrable_coeFn (ofConv f)
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_add, ofConv_add, convolution_congr _ .rfl (Lp.coeFn_add _ _)]
  filter_upwards [hf.ae_convolution_exists (.mul 𝕜 𝕜) (L1.integrable_coeFn (ofConv g)),
    hf.ae_convolution_exists (.mul 𝕜 𝕜) (L1.integrable_coeFn (ofConv h)), coeFn_mul f g,
    coeFn_mul f h, Lp.coeFn_add (ofConv (f * g)) (ofConv (f * h))] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁.distrib_add h₂, h₅, Pi.add_apply, h₃, h₄]

protected theorem add_mul (f g h : L1Conv 𝕜 μ) : (f + g) * h = f * h + g * h := by
  have hh := L1.integrable_coeFn (ofConv h)
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [ofConv_add, ofConv_add, convolution_congr _ (Lp.coeFn_add _ _) .rfl]
  filter_upwards [(L1.integrable_coeFn (ofConv f)).ae_convolution_exists (.mul 𝕜 𝕜) hh,
    (L1.integrable_coeFn (ofConv g)).ae_convolution_exists (.mul 𝕜 𝕜) hh, coeFn_mul f h,
    coeFn_mul g h, Lp.coeFn_add (ofConv (f * h)) (ofConv (g * h))] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁.add_distrib h₂, h₅, Pi.add_apply, h₃, h₄]

protected theorem mul_assoc (f g h : L1Conv 𝕜 μ) : f * g * h = f * (g * h) := by
  have hf := L1.integrable_coeFn (ofConv f)
  have hg := L1.integrable_coeFn (ofConv g)
  have hh := L1.integrable_coeFn (ofConv h)
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [convolution_congr _ (coeFn_mul f g) .rfl]
  filter_upwards [coeFn_mul f (g * h),
    hf.norm.ae_convolution_exists (.mul ℝ ℝ) (hg.norm.integrable_convolution (.mul ℝ ℝ) hh.norm)]
    with x hx hx'
  rw [hx, convolution_congr _ .rfl (coeFn_mul g h)]
  exact convolution_assoc _ _ _ _ (fun _ _ _ ↦ by simp [mul_assoc]) hf.1 hg.1 hh.1
    (hf.ae_convolution_exists _ hg) (hg.norm.ae_convolution_exists _ hh.norm) hx'

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (L1Conv 𝕜 μ) where
  __ := (inferInstance : NormedAddCommGroup (L1Conv 𝕜 μ))
  left_distrib := L1Conv.mul_add
  right_distrib := L1Conv.add_mul
  zero_mul := L1Conv.zero_mul
  mul_zero := L1Conv.mul_zero
  mul_assoc := L1Conv.mul_assoc
  norm_mul_le := L1Conv.norm_mul_le

instance instIsScalarTower : IsScalarTower 𝕜 (L1Conv 𝕜 μ) (L1Conv 𝕜 μ) where
  smul_assoc := L1Conv.smul_mul

instance instSMulCommClass : SMulCommClass 𝕜 (L1Conv 𝕜 μ) (L1Conv 𝕜 μ) where
  smul_comm c f g := (L1Conv.mul_smul c f g).symm

end AddGroup

section AddCommGroup

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

protected theorem mul_comm (f g : L1Conv 𝕜 μ) : f * g = g * f := by
  refine L1Conv.ext <| Lp.ext <| (coeFn_mul _ _).trans ?_
  rw [← convolution_flip, ContinuousLinearMap.flip_mul]
  exact (coeFn_mul g f).symm

noncomputable instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1Conv 𝕜 μ) where
  __ := (inferInstance : NonUnitalNormedRing (L1Conv 𝕜 μ))
  mul_comm := L1Conv.mul_comm

end AddCommGroup

end L1Conv

end MeasureTheory
