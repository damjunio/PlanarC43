import PlanarC43.CylinderReduction

noncomputable section

open Set

namespace PlanarC43

/-- The rescaling associated with a critical
    profile of degree d. -/
def criticalValueRescale
    (v : ScalarField) (d : ℕ) (r : ℝ) :
    ScalarField :=
  fun x =>
    (r ^ ((d : ℝ)^2 / (2 * (d : ℝ) - 1)))⁻¹ *
      v (r • x)


/-- The value component of the asymptotic
    convergence supplied by the classification
    theorem. -/
def CriticalValueConvergence
    (v : ScalarField) (d : ℕ)
    (P : ScalarField) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r < r₀ → r < 1 →
        ∀ x ∈ B 1,
          |criticalValueRescale v d r x - P x| ≤ ε


/-- The lower-growth condition rules out
    constant functions on the unit disk. -/
theorem lower_growth_nonconstant
    (v : ScalarField)
    (hzero : v 0 = 0)
    (hlower : LowerGrowth v) :
    ∃ x ∈ B 1, v x ≠ v 0 := by

  by_contra! hconst

  have hsup :
      sSup ((fun x => |v x|) '' B (1 / 2)) ≤ 0 := by

    apply csSup_le

    · refine ⟨|v 0|, 0, ?_, rfl⟩
      norm_num [B, Metric.mem_ball]

    · rintro a ⟨x, hx, rfl⟩

      have hxhalf :
          dist x (0 : Plane) < 1 / 2 := hx

      have hx1 : x ∈ B 1 := by
        change dist x (0 : Plane) < 1
        linarith

      change |v x| ≤ 0
      simp [hconst x hx1, hzero]

  have hh :=
    hlower (1 / 2)
      (by norm_num) (by norm_num)

  have hpos :
      0 < (1 / 2 : ℝ) ^ fourThirds :=
    Real.rpow_pos_of_pos (by norm_num) _

  linarith


/-- The rescaled coordinate of a point in B_r
    belongs to the unit disk. -/
theorem critical_inverse_scale_mem_ball
    (r : ℝ) (hr : 0 < r)
    (x : Plane) (hx : x ∈ B r) :
    r⁻¹ • x ∈ B 1 := by

  have hxn : ‖x‖ < r := by
    simpa [B, Metric.mem_ball, dist_zero_right]
      using hx

  change dist (r⁻¹ • x) (0 : Plane) < 1

  rw [dist_zero_right, norm_smul,
    Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]

  calc
    r⁻¹ * ‖x‖ < r⁻¹ * r :=
      mul_lt_mul_of_pos_left hxn (inv_pos.mpr hr)
    _ = 1 := inv_mul_cancel₀ hr.ne'


/-- Uniform convergence of the renormalized
    values implies the quantitative growth
    estimate used in the first-crossing argument. -/
theorem critical_growth_of_value_convergence
    (v P : ScalarField) (d : ℕ)
    (hP : Continuous P)
    (hconv : CriticalValueConvergence v d P) :
    CriticalGrowth v d := by

  have hcompact :
      IsCompact (Metric.closedBall (0 : Plane) 1) :=
    isCompact_closedBall _ _

  have hne :
      (Metric.closedBall (0 : Plane) 1).Nonempty := by

    refine ⟨0, ?_⟩

    norm_num [Metric.mem_closedBall]

  have hPabs :
      ContinuousOn
        (fun x : Plane => |P x|)
        (Metric.closedBall (0 : Plane) 1) :=
    hP.abs.continuousOn

  obtain ⟨y, hy, hmax⟩ :=
    hcompact.exists_isMaxOn hne hPabs

  obtain ⟨r₀, hr₀, hsmall⟩ :=
    hconv 1 (by norm_num)

  refine ⟨|P y| + 1, r₀, by positivity,
    hr₀, ?_⟩

  intro r hr hrr₀ hr1

  apply csSup_le

  · refine ⟨|v 0|, 0, ?_, rfl⟩

    simpa [B, Metric.mem_ball] using hr

  · rintro a ⟨x, hx, rfl⟩

    let ξ : Plane := r⁻¹ • x

    have hξ : ξ ∈ B 1 :=
      critical_inverse_scale_mem_ball r hr x hx

    have hback : r • ξ = x := by

      dsimp [ξ]

      rw [smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul]

    have hξclosed :
        ξ ∈ Metric.closedBall (0 : Plane) 1 :=
      Metric.ball_subset_closedBall hξ

    have hbound : |P ξ| ≤ |P y| := by

      first
      | exact hmax hξclosed
      | exact hmax ξ hξclosed

    let A : ℝ :=
      r ^ ((d : ℝ)^2 / (2 * (d : ℝ) - 1))

    have hA : 0 < A := by

      exact Real.rpow_pos_of_pos hr _

    have hc :
        |A⁻¹ * v x - P ξ| ≤ 1 := by

      simpa only [criticalValueRescale, A, hback]
        using hsmall r hr hrr₀ hr1 ξ hξ

    have hpupper :
        P ξ ≤ |P y| :=
      le_trans (le_abs_self _) hbound

    have hplower :
        -|P y| ≤ P ξ := by

      linarith [neg_abs_le (P ξ)]

    have hpair := abs_le.mp hc

    have hscaled :
        |A⁻¹ * v x| ≤ |P y| + 1 := by

      apply abs_le.mpr

      constructor <;> linarith [hpair.1, hpair.2]

    rw [abs_mul,
      abs_of_pos (inv_pos.mpr hA)] at hscaled

    change |v x| ≤ (|P y| + 1) * A

    calc
      |v x| = A * (A⁻¹ * |v x|) := by
        rw [← mul_assoc,
          mul_inv_cancel₀ hA.ne', one_mul]
      _ ≤ A * (|P y| + 1) :=
        mul_le_mul_of_nonneg_left hscaled hA.le
      _ = (|P y| + 1) * A := mul_comm _ _


/-- Only degree two is compatible with the
    first-crossing lower-growth condition. -/
theorem critical_degree_two_from_convergence
    (v P : ScalarField) (d : ℕ)
    (hd : 2 ≤ d)
    (hlower : LowerGrowth v)
    (hP : Continuous P)
    (hconv : CriticalValueConvergence v d P) :
    d = 2 := by

  exact critical_degree_eq_two v d hd hlower
    (critical_growth_of_value_convergence
      v P d hP hconv)


#print axioms lower_growth_nonconstant
#print axioms critical_inverse_scale_mem_ball
#print axioms critical_growth_of_value_convergence
#print axioms critical_degree_two_from_convergence

-- Inspect the normalization for the next module.
#print criticalRescale
#check criticalRescale_gradient

end PlanarC43
