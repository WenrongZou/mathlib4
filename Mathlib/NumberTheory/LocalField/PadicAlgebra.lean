/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local fields of characteristic zero as extensions of `ℚ_[p]`

A nonarchimedean local field `F` of characteristic zero and residue characteristic `p` is, in a
unique way, a topological `ℚ_[p]`-algebra, and it is finite over `ℚ_[p]`.
-/

public section

open Filter ValuativeRel
open scoped Topology

namespace IsNonarchimedeanLocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The residue characteristic of a nonarchimedean local field. -/
@[expose]
noncomputable def residueChar : ℕ := ringChar 𝓀[F]

lemma residueChar_apply : residueChar F = ringChar 𝓀[F] := rfl

instance : Fact (residueChar F).Prime :=
  ⟨CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])⟩

variable {F}

lemma valuation_natCast_lt_one_iff {n : ℕ} : valuation F n < 1 ↔ residueChar F ∣ n := by
  rw [residueChar_apply, ← ringChar.spec, ← map_natCast (IsLocalRing.residue 𝒪[F]),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.isIntegers (valuation F)).isUnit_iff_valuation_eq_one]
  simpa using lt_iff_le_and_ne.trans (and_iff_right (natCast_mem (valuation F).integer n))

lemma valuation_residueChar_lt_one : valuation F (residueChar F) < 1 :=
  valuation_natCast_lt_one_iff.mpr dvd_rfl

variable {p : ℕ} [hp : Fact p.Prime]

lemma residueChar_eq (h : valuation F p < 1) : residueChar F = p :=
  (Nat.prime_dvd_prime_iff_eq Fact.out hp.out).mp (valuation_natCast_lt_one_iff.mp h)

section PadicAlgebra

private lemma valuation_ratCast_le_one (h : valuation F p < 1) {q : ℚ} (hq : ‖(q : ℚ_[p])‖ ≤ 1) :
    valuation F q ≤ 1 := by
  have hden : valuation F q.den = 1 := by
    refine le_antisymm (natCast_mem (valuation F).integer _) (not_lt.mp fun hlt ↦ ?_)
    rw [valuation_natCast_lt_one_iff, residueChar_eq h] at hlt
    exact (hp.out.coprime_iff_not_dvd.mp <| PadicInt.norm_natCast_eq_one_iff.mp <|
      PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q hq)) hlt
  rw [Rat.cast_def, map_div₀, hden, div_one]
  exact intCast_mem (valuation F).integer _

variable [CharZero F]

private lemma tendsto_ratCast (h : valuation F p < 1) :
    Tendsto (Rat.cast : ℚ → F) (comap ((↑) : ℚ → ℚ_[p]) (𝓝 0)) (𝓝 0) := by
  refine (IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mpr fun γ hγ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt₀ h (Units.mk0 γ hγ)
  have hball := Metric.closedBall_mem_nhds (0 : ℚ_[p])
    (show (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) by have := hp.out.pos; positivity)
  filter_upwards [preimage_mem_comap hball] with q hq
  have hq' : ‖((q / p ^ n : ℚ) : ℚ_[p])‖ ≤ 1 := by
    push_cast
    rw [norm_div, Padic.norm_p_pow]
    exact div_le_one_of_le₀ (by simpa using hq) (by positivity)
  have hv := valuation_ratCast_le_one h hq'
  have hpF : valuation F p ≠ 0 := by simp [hp.out.ne_zero]
  push_cast at hv
  rw [map_div₀, map_pow, div_le_one₀ (pow_pos (pos_iff_ne_zero.mpr hpF) n)] at hv
  exact hv.trans_lt hn

private lemma uniformContinuous_ratCast (h : valuation F p < 1) :
    letI := IsTopologicalAddGroup.rightUniformSpace F
    letI : UniformSpace ℚ := .comap (Rat.castHom ℚ_[p]) inferInstance
    UniformContinuous (Rat.castHom F) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  let : UniformSpace ℚ := .comap (Rat.castHom ℚ_[p]) inferInstance
  have : IsUniformAddGroup ℚ := .comap (Rat.castHom ℚ_[p])
  refine uniformContinuous_of_tendsto_zero ?_
  rw [nhds_induced, map_zero]
  exact tendsto_ratCast h

variable (F p) in
/-- The continuous embedding of `ℚ_[p]` into a local field of characteristic zero and residue
characteristic `p`. -/
noncomputable def padicRingHom (h : valuation F p < 1) : ℚ_[p] →+* F :=
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : UniformSpace ℚ := .comap (Rat.castHom ℚ_[p]) inferInstance
  IsDenseInducing.extendRingHom (i := Rat.castHom ℚ_[p]) ⟨rfl⟩ (Padic.denseRange_ratCast p)
    (uniformContinuous_ratCast h)

@[fun_prop]
lemma continuous_padicRingHom (h : valuation F p < 1) : Continuous (padicRingHom F p h) :=
  letI := IsTopologicalAddGroup.rightUniformSpace F
  haveI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : UniformSpace ℚ := .comap (Rat.castHom ℚ_[p]) inferInstance
  IsDenseInducing.continuous_extendRingHom _ _ _

variable (F p) in
/-- The `ℚ_[p]`-algebra structure on a local field of characteristic zero and residue
characteristic `p`. -/
@[expose, instance_reducible]
noncomputable def padicAlgebra (h : valuation F p < 1) : Algebra ℚ_[p] F :=
  (padicRingHom F p h).toAlgebra

lemma continuousSMul_padicAlgebra (h : valuation F p < 1) :
    letI := padicAlgebra F p h
    ContinuousSMul ℚ_[p] F :=
  letI := padicAlgebra F p h
  continuousSMul_of_algebraMap _ _ (continuous_padicRingHom h)

end PadicAlgebra

variable (F p) [Algebra ℚ_[p] F] [ContinuousSMul ℚ_[p] F]

include p in
theorem finiteDimensional_padic : FiniteDimensional ℚ_[p] F :=
  .of_locallyCompactSpace ℚ_[p]

theorem valuation_natCast_lt_one : valuation F p < 1 := by
  have h : Tendsto (fun n : ℕ ↦ algebraMap ℚ_[p] F (p ^ n)) atTop (𝓝 0) := by
    rw [← map_zero (algebraMap ℚ_[p] F)]
    exact (continuous_algebraMap ℚ_[p] F).continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
  obtain ⟨n, hn⟩ := (((IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mp h) 1
    one_ne_zero).exists
  simp only [map_pow, map_natCast, Set.mem_ofPred_eq] at hn
  exact lt_of_not_ge fun h1 ↦ hn.not_ge (one_le_pow₀ h1)

theorem algebra_eq_padicAlgebra [CharZero F] :
    ‹Algebra ℚ_[p] F› = padicAlgebra F p (valuation_natCast_lt_one F p) := by
  refine Algebra.algebra_ext _ _ (congrFun ?_)
  refine (Padic.denseRange_ratCast p).equalizer (continuous_algebraMap ℚ_[p] F)
    (continuous_padicRingHom _) (funext fun q ↦ ?_)
  simp only [Function.comp_apply, map_ratCast]

end IsNonarchimedeanLocalField
