import PlanarC43.CriticalAsymptotics

noncomputable section

open Set

namespace PlanarC43

/-- Gradient component of the local C¹ convergence
    to a critical profile. -/
def CriticalGradientConvergence
    (v : ScalarField) (d : ℕ)
    (P : ScalarField) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r < r₀ → r < 1 →
        ∀ x ∈ B 1,
          DifferentiableAt ℝ
            (criticalValueRescale v d r) x ∧
          ‖grad (criticalValueRescale v d r) x -
            grad P x‖ ≤ ε


/-- Combining homogeneity rescaling with an
    orthogonal transformation and amplitude. -/
theorem critical_value_rescale_composition
    (T : OrthogonalMap)
    (a r : ℝ)
    (v : ScalarField) (d : ℕ) :
    criticalRescale T 1 a
      (criticalValueRescale v d r) =
    criticalRescale T r
      (a * (r ^ ((d : ℝ)^2 /
        (2 * (d : ℝ) - 1)))⁻¹) v := by

  funext x

  simp [criticalRescale, scaledField,
    orthogonalField, affinePoint,
    criticalValueRescale, mul_assoc]


/-- The derivative under an orthogonal
    transformation and constant amplitude. -/
theorem critical_unit_rescale_gradient
    (T : OrthogonalMap)
    (a : ℝ)
    (f : ScalarField) (x : Plane)
    (hd : DifferentiableAt ℝ f (T x)) :
    grad (criticalRescale T 1 a f) x =
      a • T.symm (grad f (T x)) := by

  have hd' :
      DifferentiableAt ℝ f
        (T (affinePoint 0 1 x)) := by

    simpa [affinePoint] using hd

  simpa [affinePoint] using
    criticalRescale_gradient T 1 a f x hd'


/-- Rotation and positive amplitude normalize
    the degree-two profile to Aronsson's model. -/
theorem critical_unit_model_eq
    (T : OrthogonalMap)
    (a : ℝ) (ha : 0 < a)
    (P : ScalarField)
    (hmodel :
      ∀ x : Plane, P (T x) = a * Aronsson x) :
    criticalRescale T 1 a⁻¹ P = Aronsson := by

  funext x

  simp [criticalRescale, scaledField,
    orthogonalField, affinePoint,
    hmodel, ← mul_assoc, ha.ne']


/-- The degree-two profile convergence implies
    the approximation needed by model stability. -/
theorem critical_approximation_from_profile
    (v P : ScalarField)
    (d : ℕ)
    (hP : Differentiable ℝ P)
    (hconv : CriticalGradientConvergence v d P)
    (T : OrthogonalMap)
    (a : ℝ) (ha : 0 < a)
    (hmodel :
      ∀ x : Plane, P (T x) = a * Aronsson x) :
    CriticalProfileApproximation v := by

  intro ε hε

  obtain ⟨r₀, hr₀, hsmall⟩ :=
    hconv (a * ε) (mul_pos ha hε)

  let r : ℝ := min (r₀ / 2) (1 / 4)

  have hr : 0 < r := by

    exact lt_min (by linarith) (by norm_num)

  have hrle : r ≤ r₀ / 2 :=
    min_le_left _ _

  have hrquarter : r ≤ 1 / 4 :=
    min_le_right _ _

  have hrr₀ : r < r₀ := by
    linarith

  have hrhalf : r < 1 / 2 := by
    linarith

  have hrone : r < 1 := by
    linarith

  have hcoef :
      0 < a⁻¹ *
        (r ^ ((d : ℝ)^2 /
          (2 * (d : ℝ) - 1)))⁻¹ :=
    mul_pos (inv_pos.mpr ha)
      (inv_pos.mpr (Real.rpow_pos_of_pos hr _))

  refine ⟨T, r,
    a⁻¹ * (r ^ ((d : ℝ)^2 /
      (2 * (d : ℝ) - 1)))⁻¹,
    hr, hrhalf, hcoef, ?_⟩

  intro x hx

  have hTx : T x ∈ B 1 := by

    simpa [B, Metric.mem_ball, dist_zero_right]
      using hx

  obtain ⟨hwdiff, hwclose⟩ :=
    hsmall r hr hrr₀ hrone (T x) hTx

  have hW :=
    critical_unit_rescale_gradient T a⁻¹
      (criticalValueRescale v d r) x hwdiff

  have hPgrad :=
    critical_unit_rescale_gradient T a⁻¹ P x
      (hP (T x))

  have hPeq :
      criticalRescale T 1 a⁻¹ P = Aronsson :=
    critical_unit_model_eq T a ha P hmodel

  rw [← critical_value_rescale_composition
        T a⁻¹ r v d,
      ← hPeq, hW, hPgrad,
      ← smul_sub, ← map_sub,
      norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]

  rw [T.symm.norm_map]

  calc
    a⁻¹ * ‖grad (criticalValueRescale v d r) (T x) -
        grad P (T x)‖ ≤
          a⁻¹ * (a * ε) :=
      mul_le_mul_of_nonneg_left hwclose
        (inv_pos.mpr ha).le

    _ = ε := by

      rw [← mul_assoc, inv_mul_cancel₀ ha.ne',
        one_mul]


/-- Explicit external input: the critical-point
    asymptotic classification.

    Xu's Theorem 1.2 supplies the convergence.
    Example 4.3 identifies the degree-two model.

    No axiom is declared here. -/
def XuCriticalAsymptoticInput : Prop :=
  ∀ v : ScalarField,
    InfinityHarmonic (B 1) v →
    v 0 = 0 →
    (∃ x ∈ B 1, v x ≠ v 0) →
    grad v 0 = 0 →
    ∃ (d : ℕ) (P : ScalarField),
      2 ≤ d ∧
      Differentiable ℝ P ∧
      CriticalValueConvergence v d P ∧
      CriticalGradientConvergence v d P ∧
      (d = 2 →
        ∃ (T : OrthogonalMap) (a : ℝ),
          0 < a ∧
          ∀ x : Plane,
            P (T x) = a * Aronsson x)


/-- Deduction of our classification obligation
    from the actual asymptotic profile data. -/
theorem critical_classification_from_asymptotics
    (xuAsymptotic : XuCriticalAsymptoticInput) :
    CriticalClassificationInput := by

  intro v hv hzero hlower hcritical

  have hnonconstant :=
    lower_growth_nonconstant v hzero hlower

  obtain ⟨d, P, hd, hP, hvalues, hgrad,
    hmodel⟩ :=
    xuAsymptotic v hv hzero hnonconstant hcritical

  have hgrowth : CriticalGrowth v d :=
    critical_growth_of_value_convergence
      v P d hP.continuous hvalues

  refine ⟨d, hd, hgrowth, ?_⟩

  intro hd2

  obtain ⟨T, a, ha, hmodel'⟩ := hmodel hd2

  exact critical_approximation_from_profile
    v P d hP hgrad T a ha hmodel'


/-- Main theorem assembled from the separately
    identified geometric and asymptotic
    literature inputs. -/
theorem main_from_asymptotic_inputs
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xu : XuFlat)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (xuCylinder : XuFourEdgeCylinderInput D)
    (xuAsymptotic : XuCriticalAsymptoticInput) :
    MainTheorem := by

  exact main_from_geometric_inputs
    D es xu xuFinite xuIndex xuCylinder
    (critical_classification_from_asymptotics
      xuAsymptotic)


#print axioms critical_value_rescale_composition
#print axioms critical_unit_rescale_gradient
#print axioms critical_unit_model_eq
#print axioms critical_approximation_from_profile
#print axioms critical_classification_from_asymptotics
#print axioms main_from_asymptotic_inputs

end PlanarC43
