import LQG.Kinematics.TorusNetworkALMarginal
import LQG.Kinematics.UnresolvedWilsonSchurChannel
import Mathlib.Probability.HasLaw
/-! Exact pushforward of the original whole-curve cylindrical measure
to the n relative observation frames *including* the base, together
with the two shared unconjugated monodromy seeds. The latter distinction
is essential: in the based-cycle dictionary the lens at the base is 1
and is NOT independent Haar. The present coordinates leave both class
seeds unbased and rotate their relative frame uniformly at every sample. -/
noncomputable section
namespace LQG.Kinematics.Graph.SharedKnotHaar
open MeasureTheory MeasureTheory.Measure ClosedCircle Spin
variable {J:Type*} [Fintype J]
def orientation (v w:J↪Phase) (z:Frames×Frames) (i:J):SU2:=z.1 (v i)*(z.2 (w i))⁻¹
theorem relative_law (v w:J↪Phase):
    MeasurePreserving (orientation v w) ((Interval.framesLaw Phase).prod (Interval.framesLaw Phase)) (graphHaar J):=by
  let f (x:Frames) (b:J→SU2) (i:J):SU2:=x (v i)*(b i)⁻¹
  have rot (x:Frames):MeasurePreserving (f x) (graphHaar J) (graphHaar J):=
    measurePreserving_pi _ _ (fun i=>(measurePreserving_mul_left H (x (v i))).comp reverse_haar)
  let g (x y:Frames):J→SU2:=f x (fun i=>y (w i))
  have mg:Measurable (Function.uncurry g):=by unfold g f;fun_prop
  have map (x:Frames):MeasurePreserving (g x) (Interval.framesLaw Phase) (graphHaar J):=
    (rot x).comp (Interval.distinct_frames w)
  exact measurePreserving_snd.comp <| (MeasurePreserving.id (Interval.framesLaw Phase)).skew_product mg
    (Filter.Eventually.of_forall fun x=>(map x).map_eq)

def fullFrameMap (v w:J↪Phase) (z:Input):(J→SU2)×(SU2×SU2):=(orientation v w z.1,z.2)
theorem read_law (v w:J↪Phase):
    MeasurePreserving (fullFrameMap v w) law ((graphHaar J).prod (H.prod H)):=
  (relative_law v w).prod (MeasurePreserving.id _)
def atMark (j:ℕ) (v w:J↪Phase) (z:Input) (i:J):ℂ:=
  let a:Sample:=(z.1.1,z.2.1)
  let b:Sample:=(z.1.2,z.2.2)
  character j (transport a (v i).val ((v i).val+1)*transport b (w i).val ((w i).val+1))
def mixedChar (j:ℕ) (m k r:SU2):ℂ:=character j (r*k*r⁻¹*m)
theorem there_and_back (j:ℕ) (v w:J↪Phase) (z:Input) (i:J):
    atMark j v w z i=mixedChar j z.2.1 z.2.2 (orientation v w z.1 i):=by
  let a:=z.1.1 (v i);let b:=z.1.2 (w i);let m:=z.2.1;let k:=z.2.2
  unfold atMark;dsimp only;rw [closing,closing]
  change character j (a⁻¹*m*a*(b⁻¹*k*b))=character j ((a*b⁻¹)*k*(a*b⁻¹)⁻¹*m)
  have cyc (c d:SU2):character j (c*d)=character j (d*c):=by
    simp only [character,Dmul];exact Matrix.trace_mul_comm _ _
  rw [show a⁻¹*m*a*(b⁻¹*k*b)=a⁻¹*(m*((a*b⁻¹)*k*(a*b⁻¹)⁻¹))*a⁻¹⁻¹ by group,
    character_conjugate,cyc]
#print axioms read_law
#print axioms there_and_back
end LQG.Kinematics.Graph.SharedKnotHaar
