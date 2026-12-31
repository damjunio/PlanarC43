import PlanarC43.GradientIdentification
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open Set Filter Topology
open scoped Topology

namespace PlanarC43

/-- Quartic perturbation used to
    strictify viscosity contacts. -/
def quarticPenalty (x : Plane) : ScalarField :=
  fun y => ‖y - x‖ ^ 2 * ‖y - x‖ ^ 2


theorem quarticPenalty_eq_dist
    (x y : Plane) :
    quarticPenalty x y = (dist y x)^4 := by

  simp only [quarticPenalty, dist_eq_norm]

  ring


/-- The quartic penalty is smooth and
    its first two derivatives vanish
    at its center. -/
theorem quarticPenalty_zero_jets
    (x : Plane) :
    ContDiff ℝ 2 (quarticPenalty x) ∧
    fderiv ℝ (quarticPenalty x) x = 0 ∧
    fderiv ℝ
      (fderiv ℝ (quarticPenalty x)) x = 0 := by

  let g : ScalarField :=
    fun y => ‖y - x‖ ^ 2

  have hshift :
      ContDiff ℝ 2
        (fun y : Plane => y - x) :=
    contDiff_id.sub contDiff_const

  have hgc : ContDiff ℝ 2 g :=
    hshift.norm_sq ℝ

  have hgd (y : Plane) :
      DifferentiableAt ℝ g y :=
    hgc.differentiable (by norm_num) y

  have hq :
      ContDiff ℝ 2 (quarticPenalty x) := by

    change ContDiff ℝ 2
      (fun y => g y * g y)

    exact hgc.mul hgc

  have hgzero : g x = 0 := by

    simp [g]

  -- The squared norm has a global
  -- minimum at the center.

  have hgmin : IsLocalMin g x := by

    change ∀ᶠ y in 𝓝 x, g x ≤ g y

    apply Filter.Eventually.of_forall

    intro y

    rw [hgzero]

    exact sq_nonneg ‖y-x‖

  have hgDzero :
      fderiv ℝ g x = 0 :=
    hgmin.fderiv_eq_zero

  -- Differentiate the quartic
  -- as the product g*g.

  have hformula :
      fderiv ℝ (quarticPenalty x) =
        fun y =>
          g y • fderiv ℝ g y +
          g y • fderiv ℝ g y := by

    funext y

    change
      fderiv ℝ
        (fun z => g z * g z) y =
      g y • fderiv ℝ g y +
        g y • fderiv ℝ g y

    exact fderiv_fun_mul
      (hgd y) (hgd y)

  have hqDzero :
      fderiv ℝ (quarticPenalty x) x = 0 := by

    rw [hformula]

    simp [hgzero]

  -- The first derivative of g
  -- is continuously differentiable.

  have hDg :
      ContDiff ℝ 1 (fderiv ℝ g) :=
    hgc.fderiv_right (by norm_num)

  have hgder :
      HasFDerivAt g
        (0 : Plane →L[ℝ] ℝ) x := by

    rw [← hgDzero]

    exact (hgd x).hasFDerivAt

  have hDgder :=
    (hDg.differentiable
      (by norm_num) x).hasFDerivAt

  -- Both terms in the derivative
  -- of g * Dg vanish at x.

  have hterm :
      HasFDerivAt
        (fun y => g y • fderiv ℝ g y)
        (0 : Plane →L[ℝ] (Plane →L[ℝ] ℝ)) x := by

    have hh :=
      hgder.fun_smul hDgder

    have hzero :
        ContinuousLinearMap.smulRight
          (0 : Plane →L[ℝ] ℝ)
          (0 : Plane →L[ℝ] ℝ) = 0 := by
      ext y <;> simp [ContinuousLinearMap.smulRight_apply]

    simpa [hgzero, hgDzero, hzero]
      using hh

  have hqDDzero :
      fderiv ℝ
        (fderiv ℝ (quarticPenalty x)) x = 0 := by

    rw [hformula]

    have hh := (hterm.add hterm).fderiv

    simpa using hh

  exact ⟨hq, hqDzero, hqDDzero⟩


/-- The infinity Laplacian of a C²
    test function is continuous. -/
theorem infinityLaplacian_continuous_test
    (φ : ScalarField)
    (hφ : ContDiff ℝ 2 φ) :
    Continuous (infinityLaplacian φ) := by

  have hD :
      ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)

  have hDD :
      ContDiff ℝ 0
        (fderiv ℝ (fderiv ℝ φ)) :=
    hD.fderiv_right (by norm_num)

  let D := InnerProductSpace.toDual ℝ Plane

  have hgradEq :
      grad φ =
        fun y => D.symm (fderiv ℝ φ y) := by

    funext y

    have hd :
        DifferentiableAt ℝ φ y :=
      hφ.differentiable (by norm_num) y

    rw [fderiv_eq_gradient_dual φ y hd]

    change grad φ y = D.symm (D (grad φ y))

    simp

  have hgrad :
      Continuous (grad φ) := by

    rw [hgradEq]

    exact D.symm.continuous.comp
      hD.continuous

  have hfirst :
      Continuous
        (fun y =>
          fderiv ℝ (fderiv ℝ φ) y
            (grad φ y)) :=
    hDD.continuous.clm_apply hgrad

  have hsecond :
      Continuous
        (fun y =>
          (fderiv ℝ (fderiv ℝ φ) y
            (grad φ y)) (grad φ y)) :=
    hfirst.clm_apply hgrad

  exact hsecond


/-- Adding a quartic perturbation
    does not change the infinity
    Laplacian at the contact point. -/
theorem infinityLaplacian_quartic_perturbation
    (φ : ScalarField)
    (x : Plane)
    (s : ℝ)
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2
      (fun y => φ y + s * quarticPenalty x y) ∧
    infinityLaplacian
      (fun y => φ y + s * quarticPenalty x y) x =
      infinityLaplacian φ x := by

  obtain ⟨hq, hqDzero, hqDDzero⟩ :=
    quarticPenalty_zero_jets x

  let ψ : ScalarField :=
    fun y => φ y + s * quarticPenalty x y

  have hψ : ContDiff ℝ 2 ψ :=
    hφ.add (contDiff_const.mul hq)

  have hφd (y : Plane) :
      DifferentiableAt ℝ φ y :=
    hφ.differentiable (by norm_num) y

  have hqd (y : Plane) :
      DifferentiableAt ℝ
        (quarticPenalty x) y :=
    hq.differentiable (by norm_num) y

  have hformula :
      fderiv ℝ ψ =
        fun y =>
          fderiv ℝ φ y +
          s • fderiv ℝ (quarticPenalty x) y := by

    funext y

    have hh :=
      (hφd y).hasFDerivAt.add
        ((hqd y).hasFDerivAt.const_smul s)

    exact hh.fderiv

  have hfirst :
      fderiv ℝ ψ x = fderiv ℝ φ x := by

    rw [hformula]

    simp [hqDzero]

  have hDφ :
      ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (by norm_num)

  have hDq :
      ContDiff ℝ 1
        (fderiv ℝ (quarticPenalty x)) :=
    hq.fderiv_right (by norm_num)

  have hsecond :
      fderiv ℝ (fderiv ℝ ψ) x =
        fderiv ℝ (fderiv ℝ φ) x := by

    rw [hformula]

    have hdφ :=
      (hDφ.differentiable
        (by norm_num) x).hasFDerivAt

    have hdq :=
      (hDq.differentiable
        (by norm_num) x).hasFDerivAt

    have hh :=
      (hdφ.add (hdq.const_smul s)).fderiv

    simpa [hqDDzero] using hh

  have hψd :
      DifferentiableAt ℝ ψ x :=
    hψ.differentiable (by norm_num) x

  have hgrad :
      grad ψ x = grad φ x := by

    apply (InnerProductSpace.toDual ℝ Plane).injective

    rw [← fderiv_eq_gradient_dual ψ x hψd,
        ← fderiv_eq_gradient_dual φ x (hφd x)]

    exact hfirst

  refine ⟨hψ, ?_⟩

  change infinityLaplacian ψ x =
    infinityLaplacian φ x

  unfold infinityLaplacian

  rw [hsecond, hgrad]


/-- Signed formulation of the
    viscosity stability argument.

    s = 1 corresponds to upper contacts.
    s = -1 corresponds to lower contacts. -/
theorem signed_viscosity_limit
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (hv : ∀ j, InfinityHarmonic (B 1) (v j))
    (hlim :
      ∀ S : Set Plane,
        IsCompact S →
        S ⊆ B 1 →
        TendstoUniformlyOn v w atTop S)
    (x : Plane)
    (hx : x ∈ B 1)
    (φ : ScalarField)
    (hφ : ContDiff ℝ 2 φ)
    (s : ℝ)
    (hs : s = 1 ∨ s = -1)
    (htouch :
      ∃ r : ℝ, 0 < r ∧
        ∀ y ∈ B 1 ∩ Metric.ball x r,
          s * (w y - φ y) ≤
            s * (w x - φ x)) :
    0 ≤ s * infinityLaplacian φ x := by

  obtain ⟨r, hr, hcontact⟩ := htouch

  have hs2 : s * s = 1 := by

    rcases hs with h | h <;>
      rw [h] <;> norm_num

  let ψ : ScalarField :=
    fun y => φ y + s * quarticPenalty x y

  obtain ⟨hψ, hoperator⟩ :=
    infinityLaplacian_quartic_perturbation
      φ x s hφ

  have hoperator' :
      infinityLaplacian ψ x =
        infinityLaplacian φ x :=
    hoperator

  -- Assume the desired inequality
  -- fails. It then fails throughout
  -- a neighborhood of x.

  by_contra! hnegative

  have hnegψ :
      s * infinityLaplacian ψ x < 0 := by

    rw [hoperator']

    exact hnegative

  have hcont :
      Continuous
        (fun z =>
          s * infinityLaplacian ψ z) :=
    continuous_const.mul
      (infinityLaplacian_continuous_test ψ hψ)

  have hnegOpen :
      IsOpen
        {z : Plane |
          s * infinityLaplacian ψ z < 0} :=
    isOpen_lt hcont continuous_const

  have hnegNhds :
      {z : Plane |
        s * infinityLaplacian ψ z < 0}
          ∈ 𝓝 x :=
    hnegOpen.mem_nhds hnegψ

  obtain ⟨d, hd, hdsub⟩ :=
    Metric.mem_nhds_iff.mp hnegNhds

  -- Choose a closed ball contained in
  -- the contact region and B₁.

  have hxn : dist x 0 < 1 := hx

  let R : ℝ :=
    min (r/2) (min ((1-dist x 0)/2) d)

  have hR : 0 < R := by

    dsimp [R]

    apply lt_min (by positivity)

    apply lt_min

    · linarith only [hxn]

    · exact hd

  have hRr : R ≤ r/2 :=
    min_le_left _ _

  have hRx :
      R ≤ (1-dist x 0)/2 :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hRd : R ≤ d :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  let S : Set Plane :=
    Metric.closedBall x R

  have hS : IsCompact S :=
    isCompact_closedBall _ _

  have hxS : x ∈ S := by

    change dist x x ≤ R

    simpa only [dist_self] using hR.le

  have hsub : S ⊆ B 1 := by

    intro z hz

    have hzx : dist z x ≤ R := hz

    have htri := dist_triangle z x 0

    change dist z 0 < 1

    linarith only [hzx, htri, hRx, hxn]

  have hcontactS :
      ∀ z ∈ S,
        s * (w z - φ z) ≤
          s * (w x - φ x) := by

    intro z hz

    have hzx : dist z x ≤ R := hz

    apply hcontact z

    refine ⟨hsub hz, ?_⟩

    change dist z x < r

    linarith only [hzx, hRr, hr]

  -- Exact strictification identity.

  have hval (z : Plane) :
      s * (w z - ψ z) =
        s * (w z - φ z) - (dist z x)^4 := by

    calc
      s * (w z - ψ z) =
          s * (w z - φ z) -
            (s*s) * quarticPenalty x z := by

        dsimp only [ψ]

        ring

      _ = _ := by

        rw [hs2, one_mul,
          quarticPenalty_eq_dist]

  have hstrict (z : Plane)
      (hz : z ∈ S) :
      s * (w z - ψ z) ≤
        s * (w x - ψ x) - (dist z x)^4 := by

    have hh := hcontactS z hz

    rw [hval z, hval x]

    simp only [dist_self,
      zero_pow (by decide : (4 : ℕ) ≠ 0),
      sub_zero]

    linarith only [hh]

  -- Uniform approximation on S.

  let e : ℝ := R^4/4

  have he : 0 < e := by

    dsimp [e]

    positivity

  have hconv :=
    Metric.tendstoUniformlyOn_iff.mp
      (hlim S hS hsub) e he

  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp hconv

  have herr (z : Plane)
      (hz : z ∈ S) :
      -e < s * (v N z - w z) ∧
        s * (v N z - w z) < e := by

    have hh := hN N le_rfl z hz

    have ha :
        |v N z - w z| < e := by

      rw [abs_sub_comm]

      simpa only [Real.dist_eq] using hh

    obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha

    rcases hs with h | h

    · rw [h]

      constructor <;>
        linarith only [ha₁, ha₂]

    · rw [h]

      constructor <;>
        linarith only [ha₁, ha₂]

  -- Find a maximum of the signed
  -- approximating contact function.

  let f : ScalarField :=
    fun z => s * (v N z - ψ z)

  have hfcont : ContinuousOn f S :=
    continuousOn_const.mul
      (((hv N).1.mono hsub).sub
        hψ.continuous.continuousOn)

  obtain ⟨y, hyS, hymax⟩ :=
    hS.exists_isMaxOn
      ⟨x, hxS⟩ hfcont

  have hmax (z : Plane)
      (hz : z ∈ S) :
      s * (v N z - ψ z) ≤
        s * (v N y - ψ y) := by

    exact hymax hz

  -- The maximum cannot lie on
  -- the boundary of S.

  have hyInterior :
      dist y x < R := by

    by_contra! hboundary

    have hyR : dist y x ≤ R := hyS

    have hdist :
        dist y x = R :=
      le_antisymm hyR hboundary

    have hst := hstrict y hyS

    rw [hdist] at hst

    have hex := herr x hxS
    have hey := herr y hyS

    have hm := hmax x hxS

    have hxidentity :
        s * (v N x - ψ x) =
          s * (w x - ψ x) +
          s * (v N x - w x) := by

      ring

    have hyidentity :
        s * (v N y - ψ y) =
          s * (w y - ψ y) +
          s * (v N y - w y) := by

      ring

    rw [hxidentity, hyidentity] at hm

    have hgap : 2*e < R^4 := by

      have hp : 0 < R^4 := by
        positivity

      dsimp [e]

      linarith only [hp]

    linarith only
      [hst, hex.1, hey.2, hm, hgap]

  -- Since y is an interior maximum,
  -- it is a legitimate viscosity
  -- contact point for v_N.

  let η : ℝ := R - dist y x

  have hη : 0 < η := by

    dsimp [η]

    linarith only [hyInterior]

  have hlocal :
      ∀ z ∈ B 1 ∩ Metric.ball y η,
        s * (v N z - ψ z) ≤
          s * (v N y - ψ y) := by

    intro z hz

    apply hmax z

    have hzy : dist z y < η := hz.2

    have ht := dist_triangle z y x

    change dist z x ≤ R

    dsimp [η] at hzy

    linarith only [hzy, ht]

  have hy1 : y ∈ B 1 :=
    hsub hyS

  -- Apply the appropriate viscosity
  -- inequality according to the sign.

  have hpositive :
      0 ≤ s * infinityLaplacian ψ y := by

    rcases hs with hsign | hsign

    · have hupper :
          UpperTouch (B 1) (v N) ψ y := by

        refine ⟨η, hη, ?_⟩

        intro z hz

        have hh := hlocal z hz

        rw [hsign, one_mul, one_mul] at hh

        exact hh

      have hh :=
        ((hv N).2 y hy1 ψ hψ).1 hupper

      simpa only [hsign, one_mul]
        using hh

    · have hlower :
          LowerTouch (B 1) (v N) ψ y := by

        refine ⟨η, hη, ?_⟩

        intro z hz

        have hh := hlocal z hz

        rw [hsign] at hh

        linarith only [hh]

      have hh :=
        ((hv N).2 y hy1 ψ hψ).2 hlower

      rw [hsign]

      linarith only [hh]

  -- But the entire small ball was
  -- contained in the negative region.

  have hyd : y ∈ Metric.ball x d := by

    change dist y x < d

    exact lt_of_lt_of_le hyInterior hRd

  have hnegative_y :
      s * infinityLaplacian ψ y < 0 :=
    hdsub hyd

  linarith only [hpositive, hnegative_y]


/-- Stability of infinity-harmonicity
    under locally uniform convergence. -/
theorem infinityHarmonic_local_uniform_limit
    (v : ℕ → ScalarField)
    (w : ScalarField)
    (hv : ∀ j, InfinityHarmonic (B 1) (v j))
    (hw : ContinuousOn w (B 1))
    (hlim :
      ∀ S : Set Plane,
        IsCompact S →
        S ⊆ B 1 →
        TendstoUniformlyOn v w atTop S) :
    InfinityHarmonic (B 1) w := by

  refine ⟨hw, ?_⟩

  intro x hx φ hφ

  constructor

  · intro hupper

    obtain ⟨r, hr, ht⟩ := hupper

    have htouch :
        ∃ r : ℝ, 0 < r ∧
          ∀ y ∈ B 1 ∩ Metric.ball x r,
            (1 : ℝ) * (w y - φ y) ≤
              1 * (w x - φ x) := by

      refine ⟨r, hr, ?_⟩

      intro y hy

      simpa only [one_mul] using ht y hy

    have hh :=
      signed_viscosity_limit
        v w hv hlim x hx φ hφ
        1 (Or.inl rfl) htouch

    simpa only [one_mul] using hh

  · intro hlower

    obtain ⟨r, hr, ht⟩ := hlower

    have htouch :
        ∃ r : ℝ, 0 < r ∧
          ∀ y ∈ B 1 ∩ Metric.ball x r,
            (-1 : ℝ) * (w y - φ y) ≤
              (-1) * (w x - φ x) := by

      refine ⟨r, hr, ?_⟩

      intro y hy

      have hh := ht y hy

      linarith only [hh]

    have hh :=
      signed_viscosity_limit
        v w hv hlim x hx φ hφ
        (-1) (Or.inr rfl) htouch

    linarith only [hh]


/-- Local C¹ compactness with an
    infinity-harmonic limiting function.

    All analytical components of the
    extraction are combined here. -/
theorem infinityHarmonic_C1_subsequence
    (es : EvansSavin)
    (v : ℕ → ScalarField)
    (hv : ∀ j, InfinityHarmonic (B 1) (v j))
    (habs : ∀ j, ∀ x ∈ B 1,
      |v j x| ≤ 1) :
    ∃ (w : ScalarField) (φ : ℕ → ℕ),
      StrictMono φ ∧
      InfinityHarmonic (B 1) w ∧
      (∀ x ∈ B 1,
        DifferentiableAt ℝ w x) ∧
      (∀ S : Set Plane,
        IsCompact S →
        S ⊆ B 1 →
        TendstoUniformlyOn
          (fun j => v (φ j))
          w atTop S ∧
        TendstoUniformlyOn
          (fun j => grad (v (φ j)))
          (grad w) atTop S) := by

  obtain ⟨w, φ, hφ, hd, hc, hlim⟩ :=
    exists_local_C1_subsequence
      es v hv habs

  have hw :
      InfinityHarmonic (B 1) w :=
    infinityHarmonic_local_uniform_limit
      (fun j => v (φ j))
      w
      (fun j => hv (φ j))
      hc
      (fun S hS hsub => (hlim S hS hsub).1)

  exact ⟨w, φ, hφ, hw, hd, hlim⟩


#print axioms quarticPenalty_eq_dist
#print axioms quarticPenalty_zero_jets
#print axioms infinityLaplacian_continuous_test
#print axioms infinityLaplacian_quartic_perturbation
#print axioms signed_viscosity_limit
#print axioms infinityHarmonic_local_uniform_limit
#print axioms infinityHarmonic_C1_subsequence

end PlanarC43
