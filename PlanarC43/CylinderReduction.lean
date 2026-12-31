import PlanarC43.CriticalIndex
import PlanarC43.MainAssembly
import PlanarC43.SupportGeometry

noncomputable section

open Set

namespace PlanarC43

/-- Inverse-gradient cylinder data, before proving
    uniform convergence to the critical point. -/
def RawCylinderCoordinates (v : ScalarField) : Prop :=
  ∃ (X : ℝ → ℝ → Plane) (h : ℝ → ℝ → ℝ),
    ContinuousOn
      (fun w : ℝ × ℝ => X w.1 w.2)
      {w | 0 < w.1} ∧
    ContDiffOn ℝ ⊤
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w | 0 < w.1} ∧
    HeatEquation h ∧
    (∀ t θ : ℝ, 0 < t →
      X t (θ + 2 * Real.pi) = X t θ ∧
      h t (θ + 2 * Real.pi) = h t θ ∧
      X t θ ∈ B 1 ∧
      grad v (X t θ) = Real.exp (-t) • tau θ ∧
      X t θ =
        h t θ • nu θ +
          deriv (h t) θ • tau θ) ∧
    (∀ p : Plane, 0 < ‖p‖ → ‖p‖ < 1 →
      ∃! x : Plane, x ∈ B 1 ∧ grad v x = p)


/-- Explicit literature input: the degree-two
    inverse-gradient parametrization.

    This proposition is an assumption, not an axiom
    or a theorem proved in this file. -/
def XuFourEdgeCylinderInput
    (D : PlanarDegreeTheory) : Prop :=
  ∀ (v : ScalarField) (z : Plane),
    InfinityHarmonic (B 2) v →
    SingleCritical v z →
    BoundaryGap v →
    (∃ r : ℝ, 0 < r ∧
      Metric.closedBall z r ⊆ B (1 / 2) ∧
      D.degree (grad v) z r = -1) →
    RawCylinderCoordinates v


/-- The gradient norm has a positive lower bound
    on the closed unit disk away from the unique
    critical point. -/
theorem gradient_gap_away_from_center
    (es : EvansSavin)
    (v : ScalarField) (z : Plane)
    (hv : InfinityHarmonic (B 2) v)
    (hz : SingleCritical v z)
    (hgap : BoundaryGap v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) 1,
        ε ≤ ‖x - z‖ →
        m ≤ ‖grad v x‖ := by

  let S : Set Plane :=
    Metric.closedBall (0 : Plane) 1 ∩
      {x : Plane | ε ≤ ‖x - z‖}

  have hclosed :
      IsClosed {x : Plane | ε ≤ ‖x - z‖} :=
    isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm

  have hcompact : IsCompact S := by
    exact
      (isCompact_closedBall (0 : Plane) 1).inter_right
        hclosed

  have hsub : S ⊆ B 2 := by
    intro x hx
    have hx1 : dist x (0 : Plane) ≤ 1 := hx.1
    change dist x (0 : Plane) < 2
    linarith

  have hgrad :
      ContinuousOn (grad v) (B 2) :=
    infinityHarmonic_gradient_continuousOn_two
      es v hv

  have hcont :
      ContinuousOn
        (fun x : Plane => ‖grad v x‖) S :=
    (hgrad.mono hsub).norm

  by_cases hne : S.Nonempty

  · obtain ⟨y, hy, hmin⟩ :=
      hcompact.exists_isMinOn hne hcont

    have hyball :
        y ∈ Metric.closedBall (0 : Plane) 1 :=
      hy.1

    have hynorm : ‖y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right]
        using hyball

    have hyfar : ε ≤ ‖y - z‖ := hy.2

    have hm : 0 < ‖grad v y‖ := by

      by_cases hyint : ‖y‖ < 1

      · have hyB : y ∈ B 1 := by
          simpa [B, Metric.mem_ball, dist_zero_right]
            using hyint

        by_contra! hbad

        have hzero : grad v y = 0 :=
          norm_eq_zero.mp
            (le_antisymm hbad (norm_nonneg _))

        have hc : Critical v y := by
          exact hzero

        have heq : y = z :=
          hz.2.2 y hyB hc

        rw [heq, sub_self, norm_zero] at hyfar

        linarith

      · have hyeq : ‖y‖ = 1 := by
          linarith

        have hh := hgap y hyeq
        linarith

    refine ⟨‖grad v y‖, hm, ?_⟩

    intro x hx hfar

    have hxS : x ∈ S := ⟨hx, hfar⟩

    first
    | exact hmin hxS
    | exact hmin x hxS
    | exact (isMinOn_iff.mp hmin) hxS
    | exact (isMinOn_iff.mp hmin) x hxS

  · refine ⟨1, by norm_num, ?_⟩

    intro x hx hfar

    exact False.elim (hne ⟨x, hx, hfar⟩)


/-- Uniform collapse of the inverse-gradient
    cylinder onto its unique critical point. -/
theorem cylinder_uniform_collapse
    (es : EvansSavin)
    (v : ScalarField) (z : Plane)
    (hv : InfinityHarmonic (B 2) v)
    (hz : SingleCritical v z)
    (hgap : BoundaryGap v)
    (X : ℝ → ℝ → Plane)
    (hXball :
      ∀ t θ : ℝ, 0 < t → X t θ ∈ B 1)
    (hXgrad :
      ∀ t θ : ℝ, 0 < t →
        grad v (X t θ) =
          Real.exp (-t) • tau θ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, ∀ t θ : ℝ, T ≤ t →
        ‖X t θ - z‖ ≤ ε := by

  intro ε hε

  obtain ⟨m, hm, hmin⟩ :=
    gradient_gap_away_from_center
      es v z hv hz hgap ε hε

  let T : ℝ :=
    max 1 (-Real.log m + 1)

  refine ⟨T, ?_⟩

  intro t θ ht

  have hT1 : 1 ≤ T := by
    exact le_max_left _ _

  have hTlog :
      -Real.log m + 1 ≤ T := by
    exact le_max_right _ _

  have htpos : 0 < t := by
    linarith

  have hexp : Real.exp (-t) < m := by

    have hlog : -t < Real.log m := by
      linarith

    calc
      Real.exp (-t) <
          Real.exp (Real.log m) :=
        Real.exp_lt_exp.mpr hlog
      _ = m := Real.exp_log hm

  have hxball : X t θ ∈ B 1 :=
    hXball t θ htpos

  have hxclosed :
      X t θ ∈ Metric.closedBall (0 : Plane) 1 := by

    have hx : dist (X t θ) (0 : Plane) < 1 :=
      hxball

    exact le_of_lt hx

  have hnorm :
      ‖grad v (X t θ)‖ = Real.exp (-t) := by

    rw [hXgrad t θ htpos, norm_smul,
      Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),
      tau_unit, mul_one]

  by_contra! hfar

  have hh :=
    hmin (X t θ) hxclosed (le_of_lt hfar)

  rw [hnorm] at hh

  exact (not_lt_of_ge hh) hexp


/-- Completion of the cylinder coordinates:
    the convergence field is proved rather than
    included in the literature input. -/
theorem cylinder_coordinates_from_raw
    (es : EvansSavin)
    (v : ScalarField) (z : Plane)
    (hv : InfinityHarmonic (B 2) v)
    (hz : SingleCritical v z)
    (hgap : BoundaryGap v)
    (hraw : RawCylinderCoordinates v) :
    CylinderCoordinates v z := by

  obtain ⟨X, h, hXcont, hhsmooth,
    hheat, hdata, hunique⟩ := hraw

  have hXball :
      ∀ t θ : ℝ, 0 < t → X t θ ∈ B 1 := by

    intro t θ ht

    exact (hdata t θ ht).2.2.1

  have hXgrad :
      ∀ t θ : ℝ, 0 < t →
        grad v (X t θ) =
          Real.exp (-t) • tau θ := by

    intro t θ ht

    exact (hdata t θ ht).2.2.2.1

  have hcollapse :=
    cylinder_uniform_collapse
      es v z hv hz hgap X hXball hXgrad

  exact ⟨X, h, hXcont, hhsmooth, hheat,
    hdata, hunique, hcollapse⟩


/-- Degree reduction, conditional only on the
    explicitly stated degree and Xu inputs. -/
theorem degree_reduction_from_literature
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (xuCylinder : XuFourEdgeCylinderInput D) :
    DegreeReduction := by

  refine ⟨1 / 6, by norm_num, ?_⟩

  intro v hv hclose

  obtain ⟨z, hz, hgap, hindex⟩ :=
    single_critical_from_xu_indices
      D es xuFinite xuIndex v (1 / 6)
      (by norm_num) hv hclose

  have hraw : RawCylinderCoordinates v :=
    xuCylinder v z hv hz hgap hindex

  have hcyl : CylinderCoordinates v z :=
    cylinder_coordinates_from_raw
      es v z hv hz hgap hraw

  exact ⟨z, hz, hgap, hcyl⟩


/-- Main regularity theorem with the geometric
    proof obligation replaced by its separate
    literature inputs. -/
theorem main_from_geometric_inputs
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xu : XuFlat)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (xuCylinder : XuFourEdgeCylinderInput D)
    (classification : CriticalClassificationInput) :
    MainTheorem := by

  have hdegree : DegreeReduction :=
    degree_reduction_from_literature
      D es xuFinite xuIndex xuCylinder

  exact main_from_remaining_inputs
    es xu hdegree classification


#print axioms gradient_gap_away_from_center
#print axioms cylinder_uniform_collapse
#print axioms cylinder_coordinates_from_raw
#print axioms degree_reduction_from_literature
#print axioms main_from_geometric_inputs

end PlanarC43
