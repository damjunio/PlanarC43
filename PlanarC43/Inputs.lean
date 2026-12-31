import PlanarC43.Definitions

noncomputable section
namespace PlanarC43

/-! Statements of the external results and new proof obligations. No axioms
    are introduced. The manuscript's cited theorems are not proved here. -/

def Q (r : ℝ) : Set Plane := {x | |x 0| < r ∧ |x 1| < r}

def EvansSavin : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ (u : ScalarField) (M : ℝ),
    0 ≤ M → InfinityHarmonic (B 1) u → OscLE u (B 1) M →
    ContDiffOn ℝ 1 u (B (1/2)) ∧ GradBound u (B (1/2)) (C*M) ∧
      HolderBound (grad u) (B (1/2)) α (C*M)

def XuFlat : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ f : ScalarField,
    InfinityHarmonic (Q 4) f → (∀ x ∈ Q 4, |f x - x 0| < δ) →
    (∀ x ∈ Q 1, 0 < ‖grad f x‖) ∧
    HolderBound (grad f) (Q 1) third C ∧
    HolderBound (fun x => Real.log ‖grad f x‖) (Q 1) twoThirds C

/-- Lemma 2.1, the nonzero-slope estimate. -/
def NonzeroSlope : Prop :=
  ∀ M m : ℝ, 0 < M → 0 < m → ∃ η C : ℝ,
    0 < η ∧ η < 1/4 ∧ 0 < C ∧ ∀ w : ScalarField,
    InfinityHarmonic (B 1) w → OscLE w (B 1) M → m ≤ ‖grad w 0‖ →
    HolderBound (grad w) (B η) third C

/-- The explicit inverse of D Aronsson; expressed in Euclidean coordinates. -/
def cubicInverse (p : Plane) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then (27/64 : ℝ) * (p 0)^3 else -(27/64 : ℝ) * (p 1)^3)

def GradClose (v : ScalarField) (ε : ℝ) : Prop :=
  ∀ x ∈ B 1, ‖grad v x - grad Aronsson x‖ ≤ ε

/-- Proposition 4.1 in full: uniqueness, inverse comparison and endpoint. -/
def ModelStability : Prop :=
  ∃ ε₀ ρ C : ℝ, 0 < ε₀ ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < C ∧
  ∀ (v : ScalarField) (ε : ℝ), InfinityHarmonic (B 2) v →
    0 ≤ ε → ε ≤ ε₀ → GradClose v ε →
    ∃ z ∈ B 1, Critical v z ∧
      (∀ x ∈ B 1, Critical v x → x = z) ∧
      (∀ p : Plane, 0 < ‖p‖ → ‖p‖ ≤ Real.exp (-2) →
        (∃! x : Plane, x ∈ B 1 ∧ grad v x = p) ∧
        ∀ x ∈ B 1, grad v x = p →
          ‖x - z - cubicInverse p‖ ≤ C*ε*‖p‖^3) ∧
      HolderBound (grad v) (B ρ) third C

/-- Growth retained under the first-crossing normalization, written with
    a supremum on an open disk (equivalent to the closed disk here). -/
def LowerGrowth (v : ScalarField) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → t ^ fourThirds ≤ sSup ((fun x => |v x|) '' B t)

/-- Nonzero homogeneous critical profile of order d, needed in Section 5.
    The exact C¹ convergence to the profile is recorded as a proof obligation
    in the blueprint; this definition only captures the growth consequence. -/
def CriticalGrowth (v : ScalarField) (d : ℕ) : Prop :=
  ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → r < 1 →
    sSup ((fun x => |v x|) '' B r) ≤ C * r ^ ((d : ℝ)^2/(2*(d : ℝ)-1))

/-- Analytic Fourier tail estimate: a periodic support-function error k
    satisfying k_t = k_θθ+k, bounded as t→∞, has a stationary first mode.
    Partial derivatives are represented using ordinary derivatives. -/
def HeatEquation (k : ℝ → ℝ → ℝ) : Prop :=
  ∀ t θ : ℝ, 0 < t →
    deriv (fun s => k s θ) t = deriv (deriv (k t)) θ + k t θ

def FourierTail : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ → ℝ) (ε : ℝ),
    0 ≤ ε → ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1} →
    (∀ t θ : ℝ, k t (θ + 2*Real.pi) = k t θ) → HeatEquation k →
    (∃ M : ℝ, ∀ t θ : ℝ, 1 ≤ t → |k t θ| ≤ M) →
    (∀ θ : ℝ, |k 1 θ| ≤ ε) →
    ∃ a b : ℝ, ∀ t θ : ℝ, 2 ≤ t →
      |k t θ - (a*Real.sin θ + b*Real.cos θ)| +
        |deriv (k t) θ - (a*Real.cos θ - b*Real.sin θ)| ≤
          C*ε*Real.exp (-3*(t-1))

end PlanarC43
