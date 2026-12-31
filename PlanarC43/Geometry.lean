import PlanarC43.Inputs

noncomputable section
namespace PlanarC43

/-! Section 3 and the geometric part of Section 4. These are proof targets.
    In particular, `CylinderCoordinates` is the analytic consequence of
    Lemma 3.1 in the d=2 case; it is not a substitute for the full proof
    of the angular covering and local degree assertions. -/

def tau (θ : ℝ) : Plane := WithLp.toLp 2 (fun i : Fin 2 =>
  if i = 0 then Real.cos θ else Real.sin θ)
def nu (θ : ℝ) : Plane := WithLp.toLp 2 (fun i : Fin 2 =>
  if i = 0 then Real.sin θ else -Real.cos θ)

def SingleCritical (v : ScalarField) (z : Plane) : Prop :=
  z ∈ B 1 ∧ Critical v z ∧ ∀ x ∈ B 1, Critical v x → x = z

def BoundaryGap (v : ScalarField) : Prop :=
  ∀ x : Plane, ‖x‖ = 1 → 1 < ‖grad v x‖

def CylinderCoordinates (v : ScalarField) (z : Plane) : Prop :=
  ∃ (X : ℝ → ℝ → Plane) (h : ℝ → ℝ → ℝ),
    ContinuousOn (fun w : ℝ × ℝ => X w.1 w.2) {w | 0 < w.1} ∧
    ContDiffOn ℝ ⊤ (fun w : ℝ × ℝ => h w.1 w.2) {w | 0 < w.1} ∧
    HeatEquation h ∧
    (∀ t θ : ℝ, 0 < t → X t (θ+2*Real.pi) = X t θ ∧
      h t (θ+2*Real.pi) = h t θ ∧ X t θ ∈ B 1 ∧
      grad v (X t θ) = Real.exp (-t) • tau θ ∧
      X t θ = h t θ • nu θ + deriv (h t) θ • tau θ) ∧
    (∀ p : Plane, 0 < ‖p‖ → ‖p‖ < 1 →
      ∃! x : Plane, x ∈ B 1 ∧ grad v x = p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t θ : ℝ, T ≤ t → ‖X t θ-z‖ ≤ ε)

/-- A target for the degree argument in Proposition 4.1. -/
def DegreeReduction : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ v : ScalarField, InfinityHarmonic (B 2) v →
    GradClose v ε₀ → ∃ z : Plane, SingleCritical v z ∧ BoundaryGap v ∧
      CylinderCoordinates v z

/-- Analytic target for (inverse), after the degree and heat steps. -/
def InverseComparison : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (v : ScalarField) (z : Plane) (ε : ℝ),
    0 ≤ ε → ε ≤ 1/3 → GradClose v ε → SingleCritical v z →
    CylinderCoordinates v z →
    ∀ x ∈ B 1, 0 < ‖grad v x‖ → ‖grad v x‖ ≤ Real.exp (-2) →
      ‖x-z-cubicInverse (grad v x)‖ ≤ C*ε*‖grad v x‖^3

end PlanarC43
