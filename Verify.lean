import PlanarC43

/-!
Run from the directory containing lakefile.toml.
    lake build
    lake env lean Verify.lean

This file checks the conditional theorem against the two displayed estimates.
The seven arguments below are external inputs. The axiom report is a separate
diagnostic and does not prove these inputs or the optimality assertions.
-/

namespace PlanarC43

#check paper_from_all_literature_inputs

-- State both inequalities explicitly so the types and exponents can be inspected.
example
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xu : XuFlat)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (xuCylinder : XuFourEdgeCylinderInput D)
    (xuAsymptotic : XuCriticalAsymptoticInput) :
    (∃ C : ℝ, 0 < C ∧ ∀ (u : ScalarField) (a : Plane) (R M : ℝ),
      0 < R → 0 ≤ M → InfinityHarmonic (Metric.ball a R) u →
      OscLE u (Metric.ball a R) M →
      ContDiffOn ℝ 1 u (Metric.ball a (R/2)) ∧
      (∀ x ∈ Metric.ball a (R/2), R * ‖grad u x‖ ≤ C * M) ∧
      (∀ x ∈ Metric.ball a (R/2), ∀ y ∈ Metric.ball a (R/2),
        R ^ (4/3 : ℝ) * dist (grad u x) (grad u y) ≤
          C * M * dist x y ^ (1/3 : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (u : ScalarField) (a : Plane) (R M : ℝ),
      0 < R → 0 ≤ M → InfinityHarmonic (Metric.ball a R) u →
      OscLE u (Metric.ball a R) M →
      ∀ x ∈ Metric.ball a (R/2), ∀ y ∈ Metric.ball a (R/2),
        R ^ (8/3 : ℝ) * |‖grad u x‖ ^ 2 - ‖grad u y‖ ^ 2| ≤
          C * M^2 * dist x y ^ (2/3 : ℝ)) := by
  exact paper_from_all_literature_inputs
    D es xu xuFinite xuIndex xuCylinder xuAsymptotic

-- Inspect the hypotheses and the two conclusions.
#print PlanarDegreeTheory
#print EvansSavin
#print XuFlat
#print XuFiniteCriticalInput
#print XuLocalIndexInput
#print XuFourEdgeCylinderInput
#print RawCylinderCoordinates
#print XuCriticalAsymptoticInput
#print MainTheorem
#print SpeedTheorem

-- Inspect logical dependencies of the original theorem.
#print axioms paper_from_all_literature_inputs

end PlanarC43
