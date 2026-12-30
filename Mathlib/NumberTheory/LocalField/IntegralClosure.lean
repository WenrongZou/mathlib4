/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.Integral

/-!
# Rings of integers in algebraic extensions of complete valued fields

Let `K` be a field complete with respect to a valuation of rank at most one, and `L` an algebraic
extension of `K` with a valuation extending the one on `K`. We show that `𝒪[L]` is the integral
closure of `𝒪[K]` in `L`, and that the valuation on `L` is unique up to equivalence.
-/

public section

open Polynomial Valuation ValuativeRel

theorem spectralNorm_le_one_of_valuation_le_one {K L Γ₀ : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
    (hv : ∀ a : K, ‖a‖ < 1 → v (algebraMap K L a) < 1) {x : L} (hx : v x ≤ 1) :
    spectralNorm K L x ≤ 1 := by
  by_contra! h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact absurd h (by simp [spectralNorm_zero])
  have hinv : spectralNorm K L x⁻¹ < 1 := by
    let := spectralNorm.normedField K L
    exact (norm_inv x).trans_lt (inv_lt_one_of_one_lt₀ h)
  have hvinv : 1 ≤ v x⁻¹ := by
    rw [map_inv₀]
    exact (one_le_inv₀ (by simpa [pos_iff_ne_zero] using hx0)).mpr hx
  have hroot := minpoly.aeval K x⁻¹
  rw [(minpoly.monic (Algebra.IsIntegral.isIntegral x⁻¹)).as_sum, map_add,
    add_eq_zero_iff_eq_neg] at hroot
  refine absurd congr(v $hroot) (ne_of_gt ?_)
  simp only [Valuation.map_neg, map_sum, map_mul, aeval_C, aeval_X_pow]
  refine v.map_sum_lt (by simpa using fun h ↦ absurd h hx0) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow]
  exact (mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans_le hvinv) i)
    (hv _ (norm_coeff_lt_one_of_spectralValue_lt_one hinv hi))).trans_le
    (pow_le_pow_right₀ hvinv hi.le)

namespace ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [IsNontrivial K] [IsRankLeOne K]

private noncomputable abbrev normedField : NormedField K :=
  (valuation K).absoluteValue.toNormedField

private theorem norm_lt_norm_iff {x y : K} :
    letI := normedField K
    ‖x‖ < ‖y‖ ↔ valuation K x < valuation K y :=
  NNReal.coe_lt_coe.trans <|
    (RankLeOne.strictMono' (v := valuation K)).lt_iff_lt.trans (valuation K).restrict_lt_iff

private theorem hasBasis_nhds_zero_normedField :
    letI := normedField K
    (nhds (0 : K)).HasBasis (fun _ ↦ True)
      fun γ : (ValueGroupWithZero K)ˣ ↦ {x | valuation K x < γ} := by
  let := normedField K
  refine NormedAddGroup.nhds_zero_basis_norm_lt.to_hasBasis (fun ε hε ↦ ?_) fun γ _ ↦ ?_
  · obtain ⟨x, hx0, hx⟩ := RankOne.exists_val_lt (valuation K) (γ := ⟨ε, hε.le⟩)
      (NNReal.coe_ne_zero.mp hε.ne')
    exact ⟨.mk0 (valuation K x) (by simpa using hx0), trivial,
      fun y hy ↦ ((norm_lt_norm_iff K).mpr hy).trans hx⟩
  · obtain ⟨x, hx⟩ := valuation_surjective (γ : ValueGroupWithZero K)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by simpa using hx.symm)
    exact ⟨‖x‖, norm_pos_iff.mpr hx0, fun y hy ↦ hx ▸ (norm_lt_norm_iff K).mp hy⟩

private theorem toUniformSpace_normedField [u : UniformSpace K] [IsUniformAddGroup K]
    [IsValuativeTopology K] : (normedField K).toUniformSpace = u :=
  IsUniformAddGroup.ext (let := normedField K; inferInstance) inferInstance <|
    (hasBasis_nhds_zero_normedField K).eq_of_same_basis (IsValuativeTopology.hasBasis_nhds_zero K)

end ValuativeRel

namespace Valuation.HasExtension

variable {O K L Γ₀ : Type*} [CommRing O] [Field K] [ValuativeRel K] [Field L] [Algebra O K]
  [Algebra O L] [Algebra K L] [IsScalarTower O K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀) [(valuation K).HasExtension v]

theorem valuation_le_one_of_isIntegral (hO : (valuation K).IsIntegers O) {x : L}
    (hx : IsIntegral O x) : v x ≤ 1 := by
  let φ : O →+* v.integer := (algebraMap O L).codRestrict v.integer fun a ↦ by
    rw [IsScalarTower.algebraMap_apply O K L, mem_integer_iff, val_map_le_one_iff (valuation K)]
    exact hO.map_le_one a
  exact (integer.isIntegers v).mem_of_integral (hx.map_of_comp_eq φ (RingHom.id L) rfl)

section Complete

variable [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
  [IsRankLeOne K] [Algebra.IsAlgebraic K L]

theorem valuation_coeff_minpoly_le_one {x : L} (hx : v x ≤ 1) (n : ℕ) :
    valuation K ((minpoly K x).coeff n) ≤ 1 := by
  by_cases hK : ValuativeRel.IsNontrivial K
  · obtain rfl := toUniformSpace_normedField K
    let := normedField K
    have hlt (a : K) : ‖a‖ < 1 ↔ valuation K a < 1 := by
      simpa using norm_lt_norm_iff K (x := a) (y := 1)
    have hle (a : K) : ‖a‖ ≤ 1 ↔ valuation K a ≤ 1 := by
      simpa using (norm_lt_norm_iff K (x := 1) (y := a)).not
    have : IsUltrametricDist K :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (valuation K).norm_add_le
    let : NontriviallyNormedField K := .ofNormNeOne <| by
      obtain ⟨γ, hγ0, hγ1⟩ := ValuativeRel.IsNontrivial.exists_lt_one (R := K)
      obtain ⟨a, rfl⟩ := valuation_surjective γ
      exact ⟨a, by simpa [pos_iff_ne_zero] using hγ0, ((hlt a).mpr hγ1).ne⟩
    refine (hle _).mp ((spectralValue_le_one_iff
      (minpoly.monic (Algebra.IsIntegral.isIntegral x))).mp ?_ n)
    exact spectralNorm_le_one_of_valuation_le_one v
      (fun a ha ↦ (val_map_lt_one_iff (valuation K) v a).mpr ((hlt a).mp ha)) hx
  · by_contra! h
    exact hK ⟨_, (zero_lt_one.trans h).ne', h.ne'⟩

theorem isIntegral_iff_valuation_le_one (hO : (valuation K).IsIntegers O) {x : L} :
    IsIntegral O x ↔ v x ≤ 1 := by
  refine ⟨valuation_le_one_of_isIntegral v hO, fun hx ↦ ?_⟩
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr fun n ↦
      hO.exists_of_le_one (valuation_coeff_minpoly_le_one (K := K) v hx n))
    (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  refine ⟨p, hpm, ?_⟩
  rw [IsScalarTower.algebraMap_eq O K L, ← eval₂_map, hp]
  exact minpoly.aeval K x

variable (K) in
theorem isEquiv {Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀'] (w : Valuation L Γ₀')
    [(valuation K).HasExtension w] : v.IsEquiv w :=
  have hO := integer.isIntegers (valuation K)
  isEquiv_iff_val_le_one.mpr
    ((isIntegral_iff_valuation_le_one v hO).symm.trans (isIntegral_iff_valuation_le_one w hO))

end Complete

end Valuation.HasExtension

namespace ValuativeExtension

variable {O K L : Type*} [CommRing O] [Field K] [ValuativeRel K] [Field L] [Algebra O K]
  [Algebra O L] [Algebra K L] [IsScalarTower O K L]

section Complete

variable [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
  [IsRankLeOne K] [Algebra.IsAlgebraic K L]

variable (K) in
theorem valuativeRel_unique (v : ValuativeRel L) (hv : ValuativeExtension K L)
    (w : ValuativeRel L) (hw : ValuativeExtension K L) : v = w := by
  have h (u : ValuativeRel L) (_ : ValuativeExtension K L) :
      (valuation K).HasExtension (valuation L) ∧
        ∀ x y : L, x ≤ᵥ y ↔ valuation L x ≤ valuation L y :=
    ⟨inferInstance, fun _ _ ↦ (valuation L).vle_iff_le⟩
  obtain ⟨_, hv⟩ := h v hv
  obtain ⟨_, hw⟩ := h w hw
  ext x y
  rw [hv, hw]
  exact HasExtension.isEquiv K _ _ x y

variable [ValuativeRel L] [ValuativeExtension K L]

theorem isIntegralClosure_of_isIntegers (hO : (valuation K).IsIntegers O) :
    IsIntegralClosure 𝒪[L] O L where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := (HasExtension.isIntegral_iff_valuation_le_one (valuation L) hO).trans
    ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance isIntegralClosure_integer [Algebra 𝒪[K] L] [IsScalarTower 𝒪[K] K L] :
    IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  isIntegralClosure_of_isIntegers (integer.isIntegers (valuation K))

end Complete

instance [ValuativeRel L] [ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Algebra.IsIntegral 𝒪[K] 𝒪[L] :=
  IsIntegralClosure.isIntegral_algebra 𝒪[K] L

end ValuativeExtension

namespace IsNonarchimedeanLocalField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

instance isIntegralClosure_integer [ValuativeRel L] [ValuativeExtension K L] [Algebra 𝒪[K] L]
    [IsScalarTower 𝒪[K] K L] : IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  ValuativeExtension.isIntegralClosure_integer

variable (K) in
theorem valuativeRel_unique (v : ValuativeRel L) (hv : ValuativeExtension K L)
    (w : ValuativeRel L) (hw : ValuativeExtension K L) : v = w :=
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  ValuativeExtension.valuativeRel_unique K v hv w hw

end IsNonarchimedeanLocalField
