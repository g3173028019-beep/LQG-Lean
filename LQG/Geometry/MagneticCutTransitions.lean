import LQG.Geometry.CutTransitionElements
/-! Genuine magnetic flux waves on any finite set of constituent slots.
The insertion may act on any subregion of the cut, including one full
spin-j bundle with entangled spectators. No reduced Wigner matrix
element, channel coefficients or nearest-neighbor support are supplied
as input. -/
namespace LQG.Geometry.MagneticCutTransitions
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.LabeledPauliEdges (Config Wf)
open LQG.Geometry.CollectiveFluxBrackets (flux flux_scale overlap_bracket)
open LQG.Geometry.OrientedShapeCommutator (axisCross contained)
open LQG.Geometry.CutCasimirTransport
open LQG.Geometry.CutTransitionElements
variable {A R:Type} [DecidableEq A] [CommRing R]
/-- Pauli flux is twice angular momentum; h=1/2 in the application. -/
def J (i h:R) (u:List A):Trio (Config A) R:=fun a f=>sm h (flux i u a f)
theorem Jlin (i h:R) (u:List A) (a:Axis):lin (J i h u a) := by
 intro c d f g
 have e:=LQG.Geometry.CollectiveFluxBrackets.linear i u a c d f g
 funext s;have es:=congrFun e s
 change h*(flux i u a (LQG.Geometry.CollectiveMagneticPolynomial.mix c d f g)) s=_
 rw [es]
 simp only [J,sm,mix,LQG.Geometry.CollectiveMagneticPolynomial.mix];grind

theorem genuine_vector (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v:List A)
 (hv:v.Nodup) (hu:∀a,a∈u→a∈v):Cov i (J i h v) (J i h u) := by
 intro a b f;funext s
 have e:=overlap_bracket i ii u v hv b a f s;rw [contained i u v hu] at e
 have scl (V:List A) (a:Axis) (F:Wf A R):flux i V a (sm h F)=sm h (flux i V a F) :=
  flux_scale i V a h F
 have HS (a b t:R) (E:a-b=2*i*t):h*(h*a)-h*(h*b)=i*(h*t) := by
  have k:=congrArg (fun q=>q*(i*(h*t))) hh
  calc _ = h*h*(a-b) := by grind
       _ = i*(h*t) := by rw [E];grind
 have E:=HS _ _ _ e
 cases a <;> cases b <;> simp only [J,alt,scl,sm,axisCross,add] at E ⊢ <;> grind

theorem physical_casimir_selection (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v:List A)
 (hv:v.Nodup) (hu:∀a,a∈u→a∈v)
 (F:Wf A R→R) (LF:scalarLin F) (f:Wf A R) (source target:R)
 (ket:cas (J i h v) f=sm source f)
 (bra:∀ψ,F (cas (J i h v) ψ)=target*F ψ) (a:Axis):
 (target-source)*((target-source)^2-2*(target-source)-4*source)*F (J i h u a f)=0 :=
 actual_polynomial i ii F LF (J i h v) (J i h u)
 (Jlin i h v) (Jlin i h u) (genuine_vector i h ii hh v v hv (fun _ e=>e))
 (genuine_vector i h ii hh u v hv hu) f source target ket bra a

/-- The six explicit factors correspond to the three admissible
nonnegative target spins p=q,q±1 (the other roots are reflected
labels). Division-free, including spin-zero source or target. -/
theorem spin_factors (i h:R) (ii:i*i= -1) (hh:2*h=1) (u v:List A)
 (hv:v.Nodup) (hu:∀a,a∈u→a∈v)
 (F:Wf A R→R) (LF:scalarLin F) (f:Wf A R) (p q:R)
 (ket:cas (J i h v) f=sm (q*(q+1)) f)
 (bra:∀ψ,F (cas (J i h v) ψ)=(p*(p+1))*F ψ) (a:Axis):
 ((p-q)*(p+q+1)*(p-q-1)*(p+q+2)*(p-q+1)*(p+q))*F (J i h u a f)=0 := by
 rw [←LQG.Geometry.CutVectorSelection.casimir_factor p q]
 exact physical_casimir_selection i h ii hh u v hv hu F LF f _ _ ket bra a

#print axioms genuine_vector
#print axioms spin_factors
end LQG.Geometry.MagneticCutTransitions
