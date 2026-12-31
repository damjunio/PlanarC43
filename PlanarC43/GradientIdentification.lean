import PlanarC43.CompactnessExtraction
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
open Set Filter Topology
open scoped Topology

namespace PlanarC43

/-- Extend the product-valued limit
    from the unit-disk subtype to Plane.

    Values outside the unit disk
    play no role in the argument. -/
def diskLimitPair
    (G : C(UnitDisk, ℝ × Plane))
    (x : Plane) : ℝ × Plane := by
  classical
  exact if hx : x ∈ B 1 then
    G ⟨x, hx⟩
  else 0


theorem diskLimitPair_inside
    (G : C(UnitDisk, ℝ × Plane))
    (x : Plane)
    (hx : x ∈ B 1) :
    diskLimitPair G x =
      G ⟨x, hx⟩ := by

  classical

  simp [diskLimitPair, hx]


/-- A compact subset of the unit ball
    remains compact when considered
    as a subset of UnitDisk. -/
theorem compact_lift_to_disk
    (S : Set Plane)
    (hS : IsCompact S)
    (hsub : S ⊆ B 1) :
    IsCompact
      ((Subtype.val : UnitDisk → Plane)
        ⁻¹' S) := by

  apply Subtype.isCompact_iff.mpr

  have heq :
      (Subtype.val : UnitDisk → Plane) ''
        ((Subtype.val : UnitDisk → Plane)
          ⁻¹' S) = S := by

    ext x

    constructor

    · intro hx

      obtain ⟨y, hy, rfl⟩ := hx

      exact hy

    · intro hx

      let y : UnitDisk :=
        ⟨x, hsub hx⟩

      exact ⟨y, hx, rfl⟩

  rw [heq]

  exact hS


/-- Transfer the compact convergence
    from the subtype to the ambient
    Euclidean space. -/
theorem pair_convergence_on_compact
    (v : ℕ → ScalarField)
    (G : C(UnitDisk, ℝ × Plane))
    (φ : ℕ → ℕ)
    (hlim :
      ∀ K : Set UnitDisk, IsCompact K →
        TendstoUniformlyOn
          (fun j x =>
            solutionGradientPair v (φ j) x)
          G atTop K)
    (S : Set Plane)
    (hS : IsCompact S)
    (hsub : S ⊆ B 1) :
    TendstoUniformlyOn
      (fun j x =>
        (v (φ j) x, grad (v (φ j)) x))
      (diskLimitPair G) atTop S := by

  let K : Set UnitDisk :=
    (Subtype.val : UnitDisk → Plane)
      ⁻¹' S

  have hK : IsCompact K :=
    compact_lift_to_disk S hS hsub

  have h := hlim K hK

  apply Metric.tendstoUniformlyOn_iff.mpr

  intro ε hε

  have he :=
    Metric.tendstoUniformlyOn_iff.mp
      h ε hε

  filter_upwards [he] with j hj

  intro x hx

  let y : UnitDisk :=
    ⟨x, hsub hx⟩

  have hy : y ∈ K := hx

  have hh := hj y hy

  rw [diskLimitPair_inside G x
    (hsub hx)]

  exact hh


/-- Separate the two components of
    simultaneous uniform convergence. -/
theorem pair_uniform_convergence_components
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (P : VectorField)
    (S : Set Plane)
    (h :
      TendstoUniformlyOn
        (fun j x => (v j x, grad (v j) x))
        (fun x => (w x, P x))
        atTop S) :
    TendstoUniformlyOn v w atTop S ∧
    TendstoUniformlyOn
      (fun j => grad (v j))
      P atTop S := by

  constructor

  · apply Metric.tendstoUniformlyOn_iff.mpr

    intro ε hε

    have hh :=
      Metric.tendstoUniformlyOn_iff.mp
        h ε hε

    filter_upwards [hh] with j hj

    intro x hx

    have ht := hj x hx

    change
      dist (w x, P x)
        (v j x, grad (v j) x) < ε
      at ht

    rw [Prod.dist_eq] at ht

    exact lt_of_le_of_lt
      (le_max_left
        (dist (w x) (v j x))
        (dist (P x) (grad (v j) x)))
      ht

  · apply Metric.tendstoUniformlyOn_iff.mpr

    intro ε hε

    have hh :=
      Metric.tendstoUniformlyOn_iff.mp
        h ε hε

    filter_upwards [hh] with j hj

    intro x hx

    have ht := hj x hx

    change
      dist (w x, P x)
        (v j x, grad (v j) x) < ε
      at ht

    rw [Prod.dist_eq] at ht

    exact lt_of_le_of_lt
      (le_max_right
        (dist (w x) (v j x))
        (dist (P x) (grad (v j) x)))
      ht


/-- Uniform limits of gradients are
    gradients of the limiting function.

    We use Mathlib's theorem on
    uniform convergence of derivatives. -/
theorem gradient_limit_on_open
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (P : VectorField)
    (U : Set Plane)
    (hU : IsOpen U)
    (hd :
      ∀ j x, x ∈ U →
        DifferentiableAt ℝ (v j) x)
    (hf :
      TendstoUniformlyOn v w atTop U)
    (hg :
      TendstoUniformlyOn
        (fun j => grad (v j))
        P atTop U) :
    ∀ x ∈ U,
      DifferentiableAt ℝ w x ∧
      grad w x = P x := by

  let D := InnerProductSpace.toDual ℝ Plane

  -- The duality isometry converts
  -- gradients into Frechet derivatives.

  have hdual :
      TendstoUniformlyOn
        (fun j x => D (grad (v j) x))
        (fun x => D (P x))
        atTop U := by

    apply Metric.tendstoUniformlyOn_iff.mpr

    intro ε hε

    have hh :=
      Metric.tendstoUniformlyOn_iff.mp
        hg ε hε

    filter_upwards [hh] with j hj

    intro x hx

    have ht := hj x hx

    have heq :
        dist (D (P x))
          (D (grad (v j) x)) =
        dist (P x) (grad (v j) x) := by

      rw [dist_eq_norm,
        ← map_sub,
        LinearIsometryEquiv.norm_map,
        ← dist_eq_norm]

    rw [heq]

    exact ht

  -- Identify the derivatives of
  -- the approximating functions.

  have hderiv
      (j : ℕ)
      (x : Plane)
      (hx : x ∈ U) :
      HasFDerivAt
        (v j) (D (grad (v j) x)) x := by

    have hh :=
      (hd j x hx).hasFDerivAt

    rw [fderiv_eq_gradient_dual
      (v j) x (hd j x hx)] at hh

    exact hh

  intro x hx

  have hDerivative :
      HasFDerivAt w (D (P x)) x :=
    hasFDerivAt_of_tendstoUniformlyOn
      hU hdual hderiv
      (fun y hy => hf.tendsto_at hy)
      hx

  have hdw :
      DifferentiableAt ℝ w x :=
    hDerivative.differentiableAt

  refine ⟨hdw, ?_⟩

  have heq :=
    hDerivative.fderiv

  rw [fderiv_eq_gradient_dual
    w x hdw] at heq

  exact D.injective heq


/-- Interior differentiability
    on the whole unit ball. -/
theorem differentiable_on_unit_ball
    (es : EvansSavin)
    (v : ScalarField)
    (hv : InfinityHarmonic (B 1) v)
    (hosc : OscLE v (B 1) 2) :
    ∀ x ∈ B 1,
      DifferentiableAt ℝ v x := by

  obtain ⟨α, hα, hest⟩ :=
    uniform_compact_ball_estimates es

  intro x hx

  obtain ⟨σ, hσ, hσ1, hxσ⟩ :=
    disk_interior_radius
      (⟨x, hx⟩ : UnitDisk)

  obtain ⟨L, K, hL, hK, hbounds⟩ :=
    hest σ hσ hσ1

  have hxmem :
      x ∈ Metric.closedBall
        (0 : Plane) σ := by

    simpa only [Metric.mem_closedBall,
      dist_zero_right]
      using hxσ.le

  exact ((hbounds v hv hosc).1
    x hxmem).1


/-- The complete local C1 compactness
    statement.

    Viscosity stability of the limit
    will be established separately. -/
theorem exists_local_C1_subsequence
    (es : EvansSavin)
    (v : ℕ → ScalarField)
    (hv : ∀ j,
      InfinityHarmonic (B 1) (v j))
    (habs : ∀ j, ∀ x ∈ B 1,
      |v j x| ≤ 1) :
    ∃ (w : ScalarField) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ x ∈ B 1,
        DifferentiableAt ℝ w x) ∧
      ContinuousOn w (B 1) ∧
      (∀ S : Set Plane,
        IsCompact S →
        S ⊆ B 1 →
        TendstoUniformlyOn
          (fun j => v (φ j))
          w atTop S ∧
        TendstoUniformlyOn
          (fun j => grad (v (φ j)))
          (grad w) atTop S) := by

  obtain ⟨G, φ, hφ, hlim⟩ :=
    solutionGradientPair_subsequence
      es v hv habs

  let w : ScalarField :=
    fun x => (diskLimitPair G x).1

  let P : VectorField :=
    fun x => (diskLimitPair G x).2

  have hcomp
      (S : Set Plane)
      (hS : IsCompact S)
      (hsub : S ⊆ B 1) :
      TendstoUniformlyOn
        (fun j => v (φ j))
        w atTop S ∧
      TendstoUniformlyOn
        (fun j => grad (v (φ j)))
        P atTop S := by

    have hh :=
      pair_convergence_on_compact
        v G φ hlim S hS hsub

    have hh' :
        TendstoUniformlyOn
          (fun j x =>
            (v (φ j) x, grad (v (φ j)) x))
          (fun x => (w x, P x))
          atTop S := by

      simpa only [w, P, Prod.mk.eta]
        using hh

    exact pair_uniform_convergence_components
      (fun j => v (φ j)) w P S hh'

  have hd
      (j : ℕ)
      (x : Plane)
      (hx : x ∈ B 1) :
      DifferentiableAt ℝ
        (v (φ j)) x :=

    differentiable_on_unit_ball
      es (v (φ j)) (hv (φ j))
      (oscillation_of_unit_amplitude
        (v (φ j)) (habs (φ j)))
      x hx

  -- Identify the gradient locally
  -- on an arbitrary interior ball.

  have hidentify :
      ∀ x ∈ B 1,
        DifferentiableAt ℝ w x ∧
        grad w x = P x := by

    intro x hx

    obtain ⟨σ, hσ, hσ1, hxσ⟩ :=
      disk_interior_radius
        (⟨x, hx⟩ : UnitDisk)

    let S : Set Plane :=
      Metric.closedBall (0 : Plane) σ

    have hS : IsCompact S :=
      isCompact_closedBall _ _

    have hSsub : S ⊆ B 1 := by

      intro y hy

      have hyn :
          dist y 0 ≤ σ := hy

      change dist y 0 < 1

      exact lt_of_le_of_lt hyn hσ1

    have hballsub : B σ ⊆ S := by

      intro y hy

      have hyn :
          dist y 0 < σ := hy

      exact hyn.le

    have hc := hcomp S hS hSsub

    have hf :
        TendstoUniformlyOn
          (fun j => v (φ j))
          w atTop (B σ) :=
      hc.1.mono hballsub

    have hg :
        TendstoUniformlyOn
          (fun j => grad (v (φ j)))
          P atTop (B σ) :=
      hc.2.mono hballsub

    have hdlocal
        (j : ℕ)
        (y : Plane)
        (hy : y ∈ B σ) :
        DifferentiableAt ℝ
          (v (φ j)) y :=
      hd j y (hSsub (hballsub hy))

    have hxball : x ∈ B σ := by

      simpa only [B, Metric.mem_ball,
        dist_zero_right]
        using hxσ

    exact gradient_limit_on_open
      (fun j => v (φ j))
      w P (B σ)
      Metric.isOpen_ball
      hdlocal hf hg x hxball

  refine ⟨w, φ, hφ, ?_, ?_, ?_⟩

  · intro x hx

    exact (hidentify x hx).1

  · intro x hx

    exact
      (hidentify x hx).1.continuousAt.continuousWithinAt

  · intro S hS hsub

    have hc := hcomp S hS hsub

    refine ⟨hc.1, ?_⟩

    -- Replace P by the identified
    -- gradient of the limit.

    apply Metric.tendstoUniformlyOn_iff.mpr

    intro ε hε

    have hh :=
      Metric.tendstoUniformlyOn_iff.mp
        hc.2 ε hε

    filter_upwards [hh] with j hj

    intro x hx

    rw [(hidentify x (hsub hx)).2]

    exact hj x hx


/-- Quantified local convergence in
    the form required by BlowupData. -/
theorem local_C1_convergence_quantified
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (hlim :
      ∀ S : Set Plane,
        IsCompact S →
        S ⊆ B 1 →
        TendstoUniformlyOn
          v w atTop S ∧
        TendstoUniformlyOn
          (fun j => grad (v j))
          (grad w) atTop S) :
    ∀ r ε : ℝ,
      0 < r → r < 1 → 0 < ε →
      ∃ N : ℕ,
        ∀ j ≥ N, ∀ x ∈ B r,
          |v j x-w x| ≤ ε ∧
          ‖grad (v j) x-grad w x‖ ≤ ε := by

  intro r ε hr hr1 hε

  let S : Set Plane :=
    Metric.closedBall (0 : Plane) r

  have hS : IsCompact S :=
    isCompact_closedBall _ _

  have hsub : S ⊆ B 1 := by

    intro x hx

    have hh : dist x 0 ≤ r := hx

    change dist x 0 < 1

    exact lt_of_le_of_lt hh hr1

  have hc := hlim S hS hsub

  have hf :=
    Metric.tendstoUniformlyOn_iff.mp
      hc.1 ε hε

  have hg :=
    Metric.tendstoUniformlyOn_iff.mp
      hc.2 ε hε

  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hf.and hg)

  refine ⟨N, ?_⟩

  intro j hj x hx

  have hxS : x ∈ S := by

    have hh : dist x 0 < r := hx

    exact hh.le

  have hval := (hN j hj).1 x hxS
  have hgrad := (hN j hj).2 x hxS

  have hval' :
      dist (v j x) (w x) < ε := by

    rw [dist_comm]

    exact hval

  have hgrad' :
      dist (grad (v j) x) (grad w x) < ε := by

    rw [dist_comm]

    exact hgrad

  refine ⟨?_, ?_⟩

  · simpa only [Real.dist_eq]
      using hval'.le

  · simpa only [dist_eq_norm]
      using hgrad'.le


#print axioms diskLimitPair_inside
#print axioms compact_lift_to_disk
#print axioms pair_convergence_on_compact
#print axioms pair_uniform_convergence_components
#print axioms gradient_limit_on_open
#print axioms differentiable_on_unit_ball
#print axioms exists_local_C1_subsequence
#print axioms local_C1_convergence_quantified

end PlanarC43
