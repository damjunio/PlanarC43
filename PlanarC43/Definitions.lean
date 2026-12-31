import Mathlib

/-! Mathematical interface for Araújo, Planar_C43(1).tex, December 2026.
    Global representatives are used for functions on open disks. All PDE
    tests and regularity conditions are local to the specified domain. -/

noncomputable section
namespace PlanarC43

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev ScalarField := Plane → ℝ
abbrev VectorField := Plane → Plane

def B (r : ℝ) : Set Plane := Metric.ball 0 r

def grad (u : ScalarField) : VectorField := gradient u

/-- The unnormalized infinity Laplacian, using the second Fréchet derivative. -/
def infinityLaplacian (φ : ScalarField) (x : Plane) : ℝ :=
  (fderiv ℝ (fderiv ℝ φ) x (grad φ x)) (grad φ x)

/-- Local touching modulo an additive constant, with tests smooth near x.
    Global C² test functions suffice on an open domain by cutoff;
    equivalence with the local-test formulation remains a proof obligation. -/
def UpperTouch (Ω : Set Plane) (u φ : ScalarField) (x : Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Ω ∩ Metric.ball x r,
    u y - φ y ≤ u x - φ x

def LowerTouch (Ω : Set Plane) (u φ : ScalarField) (x : Plane) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Ω ∩ Metric.ball x r,
    u x - φ x ≤ u y - φ y

def InfinityHarmonic (Ω : Set Plane) (u : ScalarField) : Prop :=
  ContinuousOn u Ω ∧
  ∀ x ∈ Ω, ∀ φ : ScalarField, ContDiff ℝ 2 φ →
    (UpperTouch Ω u φ x → 0 ≤ infinityLaplacian φ x) ∧
    (LowerTouch Ω u φ x → infinityLaplacian φ x ≤ 0)

/-- An upper bound on oscillation, without a conditional supremum. -/
def OscLE (u : ScalarField) (Ω : Set Plane) (M : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, |u x - u y| ≤ M

def osc (u : ScalarField) (Ω : Set Plane) : ℝ :=
  sSup (u '' Ω) - sInf (u '' Ω)

def HolderBound {E : Type*} [PseudoMetricSpace E]
    (g : Plane → E) (Ω : Set Plane) (α C : ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, dist (g x) (g y) ≤ C * (dist x y) ^ α

def GradBound (u : ScalarField) (Ω : Set Plane) (C : ℝ) : Prop :=
  ∀ x ∈ Ω, ‖grad u x‖ ≤ C

def third : ℝ := 1 / 3
def twoThirds : ℝ := 2 / 3
def fourThirds : ℝ := 4 / 3

def Aronsson (x : Plane) : ℝ := |x 0| ^ fourThirds - |x 1| ^ fourThirds

/-- Squared gradient length. -/
def speedSquared (u : ScalarField) (x : Plane) : ℝ := ‖grad u x‖ ^ 2

def Critical (u : ScalarField) (x : Plane) : Prop := grad u x = 0

def Normalized (u : ScalarField) : Prop :=
  InfinityHarmonic (B 1) u ∧ OscLE u (B 1) 1

def NormalizedEndpoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : ScalarField, Normalized u →
    HolderBound (grad u) (B (1/2)) third C

/-- Exact scaled conclusion of Theorem 1.1 in pointwise form.
    The two terms have a common bound separately; their sum is bounded
    by twice that constant. C¹ is included explicitly. -/
def MainTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (u : ScalarField) (a : Plane) (R M : ℝ),
    0 < R → 0 ≤ M → InfinityHarmonic (Metric.ball a R) u →
    OscLE u (Metric.ball a R) M →
    ContDiffOn ℝ 1 u (Metric.ball a (R/2)) ∧
    (∀ x ∈ Metric.ball a (R/2), R * ‖grad u x‖ ≤ C * M) ∧
    (∀ x ∈ Metric.ball a (R/2), ∀ y ∈ Metric.ball a (R/2),
      R ^ fourThirds * dist (grad u x) (grad u y) ≤
        C * M * dist x y ^ third)

def SpeedTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (u : ScalarField) (a : Plane) (R M : ℝ),
    0 < R → 0 ≤ M → InfinityHarmonic (Metric.ball a R) u →
    OscLE u (Metric.ball a R) M →
    ∀ x ∈ Metric.ball a (R/2), ∀ y ∈ Metric.ball a (R/2),
      R ^ (8/3 : ℝ) * |speedSquared u x - speedSquared u y| ≤
        C * M^2 * dist x y ^ twoThirds

end PlanarC43
