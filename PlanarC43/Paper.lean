import PlanarC43.Geometry
import PlanarC43.FirstCrossing
import PlanarC43.TwoPoint
import PlanarC43.Algebra
import PlanarC43.Compactness

namespace PlanarC43

/-! Main dependency graph. These are theorem statements representing the
    remaining tasks, not opaque axioms. Supply each as a hypothesis until
    its proof is implemented. -/

def NonzeroFromLiterature : Prop := EvansSavin → XuFlat → NonzeroSlope

def StabilityFromGeometry : Prop := DegreeReduction → InverseComparison → NonzeroSlope → ModelStability
def InverseFromHeat : Prop := FourierTail → InverseComparison

def CriticalFromStability : Prop := ModelStability → CriticalTransfer

def ScaleEndpoint : Prop := EvansSavin → NormalizedEndpoint → MainTheorem

def SpeedFromEndpoint : Prop := XuFlat → MainTheorem → SpeedTheorem

/-- Conditional theorem: the complete paper-level implication. The open
    propositions include the geometric results of Xu; see BLUEPRINT.md. -/
theorem paper_conditional
    (es : EvansSavin) (xu : XuFlat) (heat : FourierTail)
    (localProof : NonzeroFromLiterature)
    (degree : DegreeReduction) (inverseProof : InverseFromHeat)
    (geometryProof : StabilityFromGeometry)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (scalingProof : ScaleEndpoint)
    (speedProof : SpeedFromEndpoint) : MainTheorem ∧ SpeedTheorem := by
  have localEstimate := localProof es xu
  have modelEstimate := geometryProof degree (inverseProof heat) localEstimate
  have endpoint := endpoint_of_compactness crossingProof localEstimate
    (criticalProof modelEstimate)
  have main := scalingProof es endpoint
  exact ⟨main, speedProof xu main⟩

#print axioms paper_conditional
#print axioms cubic_model_squared
#print axioms spectral_term
#print axioms no_bad_pair

end PlanarC43
