import LQG.Kinematics.TrefoilHaarFiberMoments
import LQG.Kinematics.TrefoilPrefixFactorization
import LQG.Kinematics.UnresolvedWilsonActualHaar
/-! The terminal coarse holonomy and five running prefix matrices are
independent SU(2) Haar variables under the six-edge AL graph measure.
Conditioning is given by explicit inverse coordinates at *any* terminal
matrix; division by a zero-measure fiber is never used. Our terminal
triplet integral is written in inverse integration order, matching the
physical noncommutative product, not swapping consecutive kicks. -/
noncomputable section
namespace LQG.Kinematics.Graph.KnotFiber
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.PetalOrientation LQG.Kinematics.Trefoil
abbrev S:=SU2
abbrev Six:=S×(S×(S×(S×(S×S))))
def law:Measure Six:=H.prod (H.prod (H.prod (H.prod (H.prod H))))
def extend {T:Type*} (f:S→T→T) (s:S) (p:S×T):S×T:=
  (s*p.1,f (s*p.1) p.2)
structure Legal {T:Type*} [MeasurableSpace T] (μ:Measure T) (f:S→T→T):Prop where
  joint:Measurable (Function.uncurry f)
  slice:∀s,MeasurePreserving (f s) μ μ
theorem Legal.next {T:Type*} [MeasurableSpace T] {μ:Measure T} [SFinite μ] {f:S→T→T}
    (c:Legal μ f):Legal (H.prod μ) (extend f) where
  joint:=by
    change Measurable (fun p:S×(S×T)=>(p.1*p.2.1,f (p.1*p.2.1) p.2.2))
    exact (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (c.joint.comp ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  slice s:=(measurePreserving_mul_left H s).skew_product (g:=fun a t=>f (s*a) t)
    (c.joint.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
    (Filter.Eventually.of_forall fun a=>(c.slice (s*a)).map_eq)
def last (s t:S):S:=s*t
theorem end_legal:Legal H last:=⟨measurable_fst.mul measurable_snd,measurePreserving_mul_left H⟩
def prefixes:Six→Six:=extend (extend (extend (extend (extend last)))) 1
theorem true_product_prefixes:MeasurePreserving prefixes law law:=
  end_legal.next.next.next.next.next.slice 1

/-- Five independent prefixes then total lap m, and their pointwise inverse. -/
def raw (p:Six):Six:=(p.1,(p.1⁻¹*p.2.1,(p.2.1⁻¹*p.2.2.1,
  (p.2.2.1⁻¹*p.2.2.2.1,(p.2.2.2.1⁻¹*p.2.2.2.2.1,p.2.2.2.2.1⁻¹*p.2.2.2.2.2)))))
theorem reconstruct (s:Six):raw (prefixes s)=s:=by
  rcases s with ⟨a,b,c,d,e,m⟩;simp [raw,prefixes,extend,last,mul_assoc]
theorem independent (s:Six):prefixes (raw s)=s:=by
  rcases s with ⟨a,b,c,d,e,m⟩;simp [raw,prefixes,extend,last,mul_assoc]
theorem inverse_preserves:MeasurePreserving raw law law:=by
  have mr:Measurable raw:=by unfold raw;fun_prop
  refine ⟨mr,?_⟩
  calc law.map raw=(law.map prefixes).map raw:=congrArg (fun x:Measure Six=>x.map raw) true_product_prefixes.map_eq.symm
       _=law.map (raw ∘ prefixes):=Measure.map_map mr true_product_prefixes.measurable
       _=law:=by rw [show raw ∘ prefixes=id from funext reconstruct,Measure.map_id]

def realMean:Fiber.Mean ℝ:={WilsonMatrix.HiddenLink.haar with
  scale:=by intro c f _;exact integral_const_mul _ _}
abbrev quat:=WilsonMatrix.HiddenLink.quaternion
def output (k:PetalOrientation.Spin ℝ) (p q r s t:S):PetalOrientation.Spin ℝ:=
  Fiber.mixed k (Fiber.mixed k⁻¹ (Fiber.mixed k (Fiber.mixed k⁻¹ (Fiber.mixed k k⁻¹ (quat t))
    (quat s)) (quat r)) (quat q)) (quat p)
theorem normalized_triplet (k:PetalOrientation.Spin ℝ) (zero:k.val.tr=0):
    243*(∫t:S,∫s:S,∫r:S,∫q:S,∫p:S,Fiber.triplet (output k p q r s t) ∂H ∂H ∂H ∂H ∂H)=1:=
  Fiber.six_moment realMean k zero
/-- The six original ordered-knot edges, reconstructed from the sampled
prefixes at identity coarse lap, have exactly the above pulsed output. -/
def hidden (p q r s t:S) (i:Fin 5):PetalOrientation.Spin ℝ:=
  match i.val with | 0=>quat p | 1=>quat q | 2=>quat r | 3=>quat s | _=>quat t
theorem finite_observable (k:PetalOrientation.Spin ℝ) (p q r s t:S):
    lap (netPulse k (Fine.fromPrefix (hidden p q r s t) 1))=output k p q r s t:=by
  rw [Fine.actual_pulses];change _=_
  simp only [ClosedCarrier.Laws.unitL,hidden,Fine.transported,output,Fiber.mixed,ClosedCarrier.Laws.assoc]
#print axioms true_product_prefixes
#print axioms inverse_preserves
#print axioms normalized_triplet
#print axioms finite_observable
end LQG.Kinematics.Graph.KnotFiber
