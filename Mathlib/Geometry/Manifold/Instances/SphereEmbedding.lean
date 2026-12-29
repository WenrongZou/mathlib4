/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Geometry.Manifold.SmoothEmbedding

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The unit sphere is smoothly embedded

We show that the inclusion of the unit sphere into a finite-dimensional real inner product space
is a smooth embedding, and deduce that `Circle.toUnits : Circle →* ℂˣ` is a smooth embedding.

## Main definitions

* `stereoRadial`: the chart of `E` given by the stereographic projection of `‖x‖⁻¹ • x` together
  with the radial coordinate `‖x‖ - 1`. In this chart, the unit sphere is the slice where the last
  coordinate vanishes.

## Main results

* `isSmoothEmbedding_subtypeVal_sphere`: the inclusion of the unit sphere into `E` is a smooth
  embedding.
* `Units.isImmersionOfComplement_of_val`: a map into the units of a complete normed algebra `R` is
  an immersion if its composition with the inclusion `Rˣ → R` is an immersion.
* `Circle.isSmoothEmbedding_toUnits`: the inclusion of the circle into `ℂˣ` is a smooth embedding.
-/

@[expose] public section

noncomputable section

open Function Manifold Metric Module Set

open scoped ContDiff

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} {m : ℕ∞ω}

theorem contDiffOn_inv_norm_smul : ContDiffOn ℝ m (fun x : E ↦ ‖x‖⁻¹ • x) {0}ᶜ := by
  intro _ hx
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
    contDiffAt_id).contDiffWithinAt

/-- The chart of `E` sending `x` to the stereographic projection of `‖x‖⁻¹ • x` from the unit
vector `v`, together with the radial coordinate `‖x‖ - 1`. It is defined away from the ray spanned
by `v`, and the unit sphere is the slice where the last coordinate vanishes. -/
def stereoRadial (hv : ‖v‖ = 1) : OpenPartialHomeomorph E ((ℝ ∙ v)ᗮ × ℝ) where
  toFun x := (stereoToFun v (‖x‖⁻¹ • x), ‖x‖ - 1)
  invFun p := (1 + p.2) • stereoInvFun hv p.1
  source := {0}ᶜ ∩ (fun x ↦ ‖x‖⁻¹ • x) ⁻¹' {x | innerSL ℝ v x ≠ (1 : ℝ)}
  target := univ ×ˢ Ioi (-1)
  map_source' x hx := by simpa using hx.1
  map_target' := by
    rintro ⟨w, t⟩ ⟨-, ht⟩
    have ht : 0 < 1 + t := neg_lt_iff_pos_add'.mp ht
    have hn : ‖(stereoInvFun hv w : E)‖ = 1 := norm_eq_of_mem_sphere _
    refine ⟨smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere _), ?_⟩
    simp only [mem_preimage, norm_smul, hn, Real.norm_of_nonneg ht.le, mul_one, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
    exact fun h ↦ stereoInvFun_ne_north_pole hv w
      (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one hv hn).mp h).symm)
  left_inv' x hx := by
    have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.1
    have hs : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by simp [norm_smul, h0]
    have := stereo_left_inv hv (x := ⟨_, hs⟩) fun h ↦ hx.2 (by simp_all)
    rw [this, add_sub_cancel, smul_smul, mul_inv_cancel₀ h0, one_smul]
  right_inv' := by
    rintro ⟨w, t⟩ ⟨-, ht⟩
    have ht : 0 < 1 + t := neg_lt_iff_pos_add'.mp ht
    have hn : ‖(stereoInvFun hv w : E)‖ = 1 := norm_eq_of_mem_sphere _
    simp only [norm_smul, hn, Real.norm_of_nonneg ht.le, mul_one, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul, stereo_right_inv, add_sub_cancel_left]
  open_source := (contDiffOn_inv_norm_smul (m := 0)).continuousOn.isOpen_inter_preimage
    isOpen_compl_singleton (isOpen_ne_fun (by fun_prop) (by fun_prop))
  open_target := isOpen_univ.prod isOpen_Ioi
  continuousOn_toFun := .prodMk
    (continuousOn_stereoToFun.comp ((contDiffOn_inv_norm_smul (m := 0)).continuousOn.mono
      inter_subset_left) fun _ h ↦ h.2) (by fun_prop)
  continuousOn_invFun := ((continuous_const.add continuous_snd).smul (continuous_subtypeVal.comp
    ((continuous_stereoInvFun hv).comp continuous_fst))).continuousOn

theorem contDiffOn_stereoRadial (hv : ‖v‖ = 1) :
    ContDiffOn ℝ m (stereoRadial hv) (stereoRadial hv).source :=
  .prodMk
    (contDiffOn_stereoToFun.comp (contDiffOn_inv_norm_smul.mono inter_subset_left) fun _ h ↦ h.2)
    fun _ hx ↦ ((contDiffAt_norm ℝ hx.1).sub contDiffAt_const).contDiffWithinAt

theorem contDiff_stereoRadial_symm (hv : ‖v‖ = 1) : ContDiff ℝ m (stereoRadial hv).symm :=
  (contDiff_const.add contDiff_snd).smul
    (contDiff_stereoInvFunAux.comp ((ℝ ∙ v)ᗮ.subtypeL.contDiff.comp contDiff_fst))

variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

theorem isImmersionOfComplement_subtypeVal_sphere :
    IsImmersionOfComplement ℝ (𝓡 n) 𝓘(ℝ, E) m ((↑) : sphere (0 : E) 1 → E) := by
  intro z
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hv : ‖((-z : sphere (0 : E) 1) : E)‖ = 1 := norm_eq_of_mem_sphere _
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-z))).repr.toContinuousLinearEquiv
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E :=
    .ofFinrankEq (by simp [Fact.out (p := finrank ℝ E = n + 1)])
  let L := (U.prodCongr (.refl ℝ ℝ)).trans e
  let ψ := (stereoRadial hv).transHomeomorph L.toHomeomorph
  refine .mk_of_continuousAt continuous_subtypeVal.continuousAt e (chartAt _ z) ψ
    (mem_chart_source _ z) ?_ (IsManifold.chart_mem_maximalAtlas z) ?_ ?_
  · have hz : ‖(z : E)‖ = 1 := norm_eq_of_mem_sphere z
    refine ⟨ne_zero_of_mem_unit_sphere z, ?_⟩
    simp only [mem_preimage, hz, inv_one, one_smul]
    norm_num [hz]
  · refine ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (L.contDiff.comp_contDiffOn (contDiffOn_stereoRadial hv)).contMDiffOn
    · exact ((contDiff_stereoRadial_symm hv).comp L.symm.contDiff).contDiffOn.contMDiffOn
  · intro u _
    let y := (stereographic' n (-z)).symm u
    have h₁ : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
    have h₂ : stereographic' n (-z) y = u := (stereographic' n (-z)).right_inv (by simp)
    change e (U (stereoToFun _ (‖(y : E)‖⁻¹ • (y : E))), ‖(y : E)‖ - 1) = e (u, 0)
    rw [h₁, inv_one, one_smul, sub_self]
    exact congr(e ($h₂, 0))

theorem isSmoothEmbedding_subtypeVal_sphere :
    IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, E) m ((↑) : sphere (0 : E) 1 → E) :=
  ⟨isImmersionOfComplement_subtypeVal_sphere.isImmersion, .subtypeVal⟩

end Sphere

section Units

variable {𝕜 R E F H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedRing R] [CompleteSpace R] [NormedAlgebra 𝕜 R]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {f : M → Rˣ}

theorem Units.isImmersionOfComplement_of_val
    (hf : IsImmersionOfComplement F I 𝓘(𝕜, R) n fun x ↦ (f x : R)) :
    IsImmersionOfComplement F I 𝓘(𝕜, R) n f := by
  intro x
  have h := hf x
  have hc : ContinuousAt f x := isOpenEmbedding_val.isEmbedding.continuousAt_iff.mpr h.continuousAt
  refine .mk_of_continuousAt hc h.equiv h.domChart ((chartAt R (f x)).trans h.codChart)
    h.mem_domChart_source ⟨mem_chart_source R (f x), h.mem_codChart_source⟩
    h.domChart_mem_maximalAtlas ?_ h.writtenInCharts
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
      ((contMDiffOn_chart (x := f x)).mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  · exact contMDiffOn_chart_symm.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono fun _ hy ↦ hy.1)
      fun _ hy ↦ hy.2

end Units

theorem Circle.isSmoothEmbedding_toUnits {m : ℕ∞ω} :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) m Circle.toUnits :=
  have := finrank_real_complex_fact'
  ⟨(Units.isImmersionOfComplement_of_val
    (isImmersionOfComplement_subtypeVal_sphere (E := ℂ))).isImmersion,
    isClosedEmbedding_toUnits.isEmbedding⟩
