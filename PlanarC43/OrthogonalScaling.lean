import PlanarC43.AffineFlatness

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace

namespace PlanarC43

/-- Orthogonal changes of coordinates
    represented by linear isometric
    equivalences. -/
abbrev OrthogonalMap :=
  Plane ≃ₗᵢ[ℝ] Plane


/-- Pullback of a scalar field by an
    orthogonal transformation. -/
def orthogonalField
    (T : OrthogonalMap)
    (u : ScalarField) : ScalarField :=
  fun x => u (T x)


/-- Continuous linear map associated
    with an orthogonal transformation. -/
def orthogonalCLM
    (T : OrthogonalMap) :
    Plane →L[ℝ] Plane :=
  T.toLinearIsometry.toContinuousLinearMap


/-- Orthogonal maps preserve distances. -/
theorem orthogonal_dist
    (T : OrthogonalMap)
    (x y : Plane) :
    dist (T x) (T y) = dist x y :=
  T.isometry.dist_eq x y


/-- First derivative under an orthogonal
    change of coordinates. -/
theorem orthogonal_hasFDerivAt
    (T : OrthogonalMap)
    (u : ScalarField)
    (x : Plane)
    (hd : DifferentiableAt ℝ u (T x)) :
    HasFDerivAt
      (orthogonalField T u)
      ((fderiv ℝ u (T x)).comp
        (orthogonalCLM T)) x := by

  have hT :
      HasFDerivAt
        (fun y : Plane => T y)
        (orthogonalCLM T) x :=
    (orthogonalCLM T).hasFDerivAt

  exact hd.hasFDerivAt.comp x hT


theorem orthogonal_fderiv
    (T : OrthogonalMap)
    (u : ScalarField)
    (x : Plane)
    (hd : DifferentiableAt ℝ u (T x)) :
    fderiv ℝ (orthogonalField T u) x =
      (fderiv ℝ u (T x)).comp
        (orthogonalCLM T) :=
  (orthogonal_hasFDerivAt
    T u x hd).fderiv


/-- The gradient transforms by the
    inverse orthogonal map. -/
theorem orthogonal_gradient
    (T : OrthogonalMap)
    (u : ScalarField)
    (x : Plane)
    (hd : DifferentiableAt ℝ u (T x)) :
    grad (orthogonalField T u) x =
      T.symm (grad u (T x)) := by

  have hd' :
      DifferentiableAt ℝ
        (orthogonalField T u) x :=
    (orthogonal_hasFDerivAt
      T u x hd).differentiableAt

  apply
    (InnerProductSpace.toDual ℝ Plane).injective

  rw [← fderiv_eq_gradient_dual
        (orthogonalField T u) x hd',
      orthogonal_fderiv T u x hd,
      fderiv_eq_gradient_dual u (T x) hd]

  apply ContinuousLinearMap.ext

  intro q

  change
    (InnerProductSpace.toDual ℝ Plane)
      (grad u (T x)) (T q) =
    (InnerProductSpace.toDual ℝ Plane)
      (T.symm (grad u (T x))) q

  rw [InnerProductSpace.toDual_apply,
    InnerProductSpace.toDual_apply]

  have hh :=
    T.inner_map_map
      (T.symm (grad u (T x))) q

  simpa only
    [LinearIsometryEquiv.apply_symm_apply]
    using hh


/-- Orthogonal changes preserve C²
    regularity. -/
theorem orthogonal_contDiff
    (T : OrthogonalMap)
    (φ : ScalarField)
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2
      (orthogonalField T φ) := by

  have hT :
      ContDiff ℝ 2
        (fun x : Plane => T x) :=
    (orthogonalCLM T).contDiff

  exact hφ.comp hT


/-- Transformation of the second
    Frechet derivative in two arbitrary
    directions. -/
theorem orthogonal_second_apply
    (T : OrthogonalMap)
    (φ : ScalarField)
    (x v w : Plane)
    (hφ : ContDiff ℝ 2 φ) :
    (fderiv ℝ
        (fderiv ℝ
          (orthogonalField T φ)) x v) w =
    (fderiv ℝ
        (fderiv ℝ φ) (T x) (T v)) (T w) := by

  let A : Plane →L[ℝ] Plane :=
    orthogonalCLM T

  -- Precomposition of continuous
  -- linear functionals by A.

  let P :
      (Plane →L[ℝ] ℝ) →L[ℝ]
        (Plane →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL
      ℝ Plane Plane ℝ).flip A

  have hφd :
      Differentiable ℝ φ :=
    hφ.differentiable (by norm_num)

  have hD :
      ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)

  have hDd :
      Differentiable ℝ (fderiv ℝ φ) :=
    hD.differentiable (by norm_num)

  have hfun :
      fderiv ℝ (orthogonalField T φ) =
        fun y : Plane =>
          P (fderiv ℝ φ (T y)) := by

    funext y

    rw [orthogonal_fderiv
      T φ y (hφd (T y))]

    rfl

  have hT :
      HasFDerivAt
        (fun y : Plane => T y) A x :=
    A.hasFDerivAt

  have hchain :
      HasFDerivAt
        (fun y : Plane =>
          fderiv ℝ φ (T y))
        ((fderiv ℝ
          (fderiv ℝ φ) (T x)).comp A)
        x :=
    (hDd (T x)).hasFDerivAt.comp x hT

  have hP :
      HasFDerivAt
        (fun y : Plane =>
          P (fderiv ℝ φ (T y)))
        (P.comp
          ((fderiv ℝ
            (fderiv ℝ φ) (T x)).comp A))
        x :=
    P.hasFDerivAt.comp x hchain

  rw [hfun, hP.fderiv]

  rfl


/-- Orthogonal invariance of the
    unnormalized infinity Laplacian. -/
theorem infinityLaplacian_orthogonal
    (T : OrthogonalMap)
    (φ : ScalarField)
    (x : Plane)
    (hφ : ContDiff ℝ 2 φ) :
    infinityLaplacian
        (orthogonalField T φ) x =
      infinityLaplacian φ (T x) := by

  have hd :
      DifferentiableAt ℝ φ (T x) :=
    (hφ.differentiable
      (by norm_num)) (T x)

  have hg :
      T (grad (orthogonalField T φ) x) =
        grad φ (T x) := by

    rw [orthogonal_gradient T φ x hd,
      LinearIsometryEquiv.apply_symm_apply]

  unfold infinityLaplacian

  rw [orthogonal_second_apply
    T φ x
    (grad (orthogonalField T φ) x)
    (grad (orthogonalField T φ) x)
    hφ]

  rw [hg]


/-- Orthogonal pullbacks preserve
    viscosity infinity harmonicity. -/
theorem orthogonal_infinityHarmonic
    (T : OrthogonalMap)
    (Ω : Set Plane)
    (u : ScalarField)
    (hu : InfinityHarmonic Ω u) :
    InfinityHarmonic
      (T ⁻¹' Ω)
      (orthogonalField T u) := by

  constructor

  · -- Continuity.

    have hmaps :
        MapsTo T (T ⁻¹' Ω) Ω :=
      fun _ hx => hx

    exact hu.1.comp
      T.isometry.continuous.continuousOn
      hmaps

  · -- Transport viscosity tests.

    intro x hx φ hφ

    let ψ : ScalarField :=
      orthogonalField T.symm φ

    have hψ :
        ContDiff ℝ 2 ψ :=
      orthogonal_contDiff T.symm φ hφ

    have hxΩ : T x ∈ Ω :=
      hx

    have hdiff (y : Plane) :
        u y - ψ y =
          orthogonalField T u (T.symm y) -
            φ (T.symm y) := by

      simp [ψ, orthogonalField]

    have hcenter :
        u (T x) - ψ (T x) =
          orthogonalField T u x - φ x := by

      simp [ψ, orthogonalField]

    -- Orthogonal maps preserve
    -- the touching radius.

    have hnear (r : ℝ) (y : Plane)
        (hy : y ∈ Ω ∩
          Metric.ball (T x) r) :
        T.symm y ∈
          (T ⁻¹' Ω) ∩
            Metric.ball x r := by

      constructor

      · change T (T.symm y) ∈ Ω

        simpa only
          [LinearIsometryEquiv.apply_symm_apply]
          using hy.1

      · change dist (T.symm y) x < r

        have hd :
            dist (T.symm y) x =
              dist y (T x) := by

          have hh :=
            orthogonal_dist
              T.symm y (T x)

          simpa only
            [LinearIsometryEquiv.symm_apply_apply]
            using hh

        rw [hd]

        exact hy.2

    have hupper :
        UpperTouch
          (T ⁻¹' Ω)
          (orthogonalField T u) φ x →
        UpperTouch Ω u ψ (T x) := by

      intro ht

      obtain ⟨r, hr, htouch⟩ := ht

      refine ⟨r, hr, ?_⟩

      intro y hy

      rw [hdiff y, hcenter]

      exact htouch
        (T.symm y)
        (hnear r y hy)

    have hlower :
        LowerTouch
          (T ⁻¹' Ω)
          (orthogonalField T u) φ x →
        LowerTouch Ω u ψ (T x) := by

      intro ht

      obtain ⟨r, hr, htouch⟩ := ht

      refine ⟨r, hr, ?_⟩

      intro y hy

      rw [hcenter, hdiff y]

      exact htouch
        (T.symm y)
        (hnear r y hy)

    -- The PDE is invariant.

    have hΔ :
        infinityLaplacian ψ (T x) =
          infinityLaplacian φ x := by

      dsimp only [ψ]

      rw [infinityLaplacian_orthogonal
          T.symm φ (T x) hφ,
        LinearIsometryEquiv.symm_apply_apply]

    have hP :=
      hu.2 (T x) hxΩ ψ hψ

    constructor

    · intro ht

      have hh :=
        hP.1 (hupper ht)

      rw [hΔ] at hh

      exact hh

    · intro ht

      have hh :=
        hP.2 (hlower ht)

      rw [hΔ] at hh

      exact hh


/-- A ball centered at zero is
    invariant under orthogonal maps. -/
theorem orthogonal_preimage_ball
    (T : OrthogonalMap)
    (r : ℝ) :
    T ⁻¹' (B r) = B r := by

  ext x

  change dist (T x) 0 < r ↔
    dist x 0 < r

  rw [dist_zero_right,
    dist_zero_right,
    LinearIsometryEquiv.norm_map]


/-- Orthogonal invariance of infinity
    harmonicity on centered balls. -/
theorem orthogonal_infinityHarmonic_ball
    (T : OrthogonalMap)
    (u : ScalarField)
    (r : ℝ)
    (hu : InfinityHarmonic (B r) u) :
    InfinityHarmonic (B r)
      (orthogonalField T u) := by

  have hh :=
    orthogonal_infinityHarmonic
      T (B r) u hu

  rw [orthogonal_preimage_ball T r] at hh

  exact hh


/-- Oscillation is preserved on
    the corresponding domain. -/
theorem orthogonal_oscLE
    (T : OrthogonalMap)
    (Ω : Set Plane)
    (u : ScalarField)
    (M : ℝ)
    (hu : OscLE u Ω M) :
    OscLE (orthogonalField T u)
      (T ⁻¹' Ω) M := by

  intro x hx y hy

  exact hu (T x) hx (T y) hy


#print axioms orthogonal_dist
#print axioms orthogonal_hasFDerivAt
#print axioms orthogonal_fderiv
#print axioms orthogonal_gradient
#print axioms orthogonal_contDiff
#print axioms orthogonal_second_apply
#print axioms infinityLaplacian_orthogonal
#print axioms orthogonal_infinityHarmonic
#print axioms orthogonal_preimage_ball
#print axioms orthogonal_infinityHarmonic_ball
#print axioms orthogonal_oscLE

end PlanarC43
