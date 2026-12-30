import LQG.Canonical.ADMCurvedLocalFunctionals
/-! Three-dimensional Kuchař-density/Markopoulou symbol. The field-space
gradient contains an explicit δq term because the volume and inverse
metric used in c=C/ρ and d=qⁱʲCᵢCⱼ/ρ² vary. Its contribution is computed
from the full curved ADM algebra, not from a spherical reduction. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]

def outer (x y:Vec R)(i j:Ix):R:=x i*y j
def covMomentum (D:Derivs R)(m:MetricData R)(p:Mat R):Vec R:=
  momentumCovector D (conn D m) m.q p
def clockC (m:MetricData R)(C:R):R:=m.inv*C
def clockD (m:MetricData R)(l:Vec R):R:=m.inv*m.inv*dotV l (shiftVector m.u l)
def clockShift (m:MetricData R)(l:Vec R)(Kd:R):Vec R:=asVec (2*Kd*m.inv) (shiftVector m.u l)
def clockMetricCoeff (m:MetricData R)(C:R)(l:Vec R)(K Kc Kd:R):Mat R:=
  sub (sm (m.half*m.ρ*(K-clockC m C*Kc-2*clockD m l*Kd)) m.u)
    (sm (Kd*m.inv) (outer (shiftVector m.u l) (shiftVector m.u l)))
def clockPDE (d K Kc Kd:R):R:=Kc*Kc+2*K*Kd-4*d*Kd*Kd

theorem metric_lower_raise (m:MetricData R)(b:Vec R):
    shiftVector m.q (shiftVector m.u b)=b :=by
  have e:shiftVector m.q (shiftVector m.u b)=shiftVector (prod m.q m.u) b :=by
    funext i;simp only [shiftVector,prod,three];grind
  rw [e,m.qu]
  funext i;cases i <;>simp [shiftVector,three,Id] <;>grind

theorem metric_shift_dual (m:MetricData R)(a b:Vec R):
    dotV (shiftVector m.u a) b=dotV (shiftVector m.u b) a :=by
  simp only [shiftVector,dotV,three,m.us];grind
theorem dot_swap (a b:Vec R):dotV a b=dotV b a:=by simp only [dotV,three];grind
theorem dot_scaled (t:R)(a b:Vec R):dotV (asVec t a) b=t*dotV a b:=by
  simp only [dotV,asVec,three];grind

theorem clock_metric_sym (m:MetricData R)(C:R)(l:Vec R)(K Kc Kd:R)(i j:Ix):
    clockMetricCoeff m C l K Kc Kd i j=clockMetricCoeff m C l K Kc Kd j i:=by
  simp only [clockMetricCoeff,sm,sub,outer,m.us];grind

private theorem contact_rearrange (m:MetricData R)(b:Mat R)(w v:Vec R):
  three (fun i=>three (fun j=>three (fun k=>b i j*m.q i k*w k*v j)))=
    three (fun j=>three (fun i=>b i j*(shiftVector m.q w i)*v j)) :=by
  simp only [shiftVector,three];grind

private theorem frame_contraction (m:MetricData R)(l v:Vec R)(t s e:R):
  let r:=shiftVector m.u l
  let b:=sub (sm s m.u) (sm e (outer r r))
  three (fun j=>three (fun i=>b i j*(shiftVector m.q (asVec t r) i)*v j))=
    t*(s-e*dotV l r)*dotV r v :=by
  dsimp only []
  rw [raisedScale,metric_lower_raise]
  simp only [sub,sm,asVec,outer,dotV,shiftVector,three,m.us];grind

theorem symbol_factor (m:MetricData R)(C Q K a d':R):
    let c:=clockC m C;let d:=m.inv*m.inv*Q
    let k:=2*d'*m.inv; let e:=d'*m.inv
    let t:=m.half*m.ρ*(K-c*a-2*d*d')
    a*a + a*k*C + k*k*Q + 2*k*(t-e*Q)=clockPDE d K a d' :=by
  let d:=m.inv*m.inv*Q;let c:=clockC m C;let k:=2*d'*m.inv
  let z:=K-c*a-2*d*d'
  have hh:(2:R)*m.half=1:=by have h:=m.halves;grind
  have a0:2*(m.half*m.ρ*z)=m.ρ*z:=by have r:=congrArg (fun v:R=>v*m.ρ*z) hh;grind
  have a1:k*m.ρ=2*d':=by have r:=congrArg (fun v:R=>2*d'*v) m.unit;dsimp [k];grind
  have a2:k*C=2*d'*c:=by simp only [k,c,clockC];grind
  have a3:k=2*(d'*m.inv):=by dsimp [k];grind
  change a*a+a*k*C+k*k*Q+2*k*(m.half*m.ρ*z-d'*m.inv*Q)=clockPDE d K a d'
  calc
    _ = a*a+a*(k*C)+k*(2*(m.half*m.ρ*z)) := by
      have v:=congrArg (fun v:R=>k*Q*v) a3;grind
    _ = a*a+a*(2*d'*c)+2*d'*z :=by rw [a0,a2,←Semiring.mul_assoc k m.ρ z,a1]
    _ = _ :=by unfold clockPDE z;grind

/-- Bulk bracket of ρ K(c,d) from independently evaluated canonical
normal/spatial/contact pieces. Multiplies the lapse Wronskian contracted
with the actual raised momentum constraint. No constraint is set to zero. -/
theorem multidim_clock_symbol (D:Derivs R)(dc:commuteSpace D)(m:MetricData R)(p:Mat R)
    (ps:∀i j,p i j=p j i)(K Kc Kd n s:R):
    let l:=covMomentum D m p;let C:=scalarDensity D m p;let v:=shiftVector m.u l
    let w:=clockShift m l Kd;let b:=clockMetricCoeff m C l K Kc Kd
    modBoundary D (compositeCanonical D m p b Kc w n s)
      (clockPDE (clockD m l) K Kc Kd*dotV v (beta D n s)) :=by
  let l:=covMomentum D m p;let C:=scalarDensity D m p;let v:=shiftVector m.u l
  let w:=clockShift m l Kd;let b:=clockMetricCoeff m C l K Kc Kd
  let k:=2*Kd*m.inv;let Q:=dotV l v;let z:=dotV v (beta D n s)
  have br:=composite_bulk D dc m p b ps Kc w n s
  have cf:=contact_evaluated D m p n s Kc w b (clock_metric_sym m C l K Kc Kd)
  rw [contact_rearrange] at cf
  change contactTerm D m p n s Kc w b=2*three _ at cf
  have ev:=frame_contraction m l (beta D n s) k (m.half*m.ρ*(K-clockC m C*Kc-2*clockD m l*Kd)) (Kd*m.inv)
  change three (fun j=>three (fun i=>b i j*(shiftVector m.q w i)*beta D n s j))=_ at ev
  rw [ev] at cf
  have f:=symbol_factor m C Q K Kc Kd
  change Kc*Kc+Kc*k*C+k*k*Q+2*k*((m.half*m.ρ*(K-clockC m C*Kc-2*clockD m l*Kd))-Kd*m.inv*Q)=_ at f
  have sg:shiftDensity D m p (shiftVector m.u (beta D n s))=z:=metric_shift_dual m (beta D n s) l
  have sgw:shiftDensity D m p w=k*Q:=by
    change dotV (asVec k v) l=k*dotV l v;rw [dot_scaled,dot_swap v l]
  have wz:dotV w (beta D n s)=k*z:=dot_scaled k v _
  obtain ⟨F,e⟩:=br
  refine ⟨F,?_⟩
  rw [sg,sgw,wz,cf] at e
  change compositeCanonical D m p b Kc w n s=_
  have fact:=congrArg (fun r:R=>r*z) f
  change _=clockPDE (clockD m l) K Kc Kd*z at fact
  change _=2*(k*(_-Kd*m.inv*Q)*z) at cf
  change compositeCanonical D m p b Kc w n s=
    Kc*Kc*z+Kc*(k*z)*C+k*z*(k*Q)+2*(k*(_-Kd*m.inv*Q)*z)+ordinaryDiv D F at e
  grind

#print axioms multidim_clock_symbol
end LQG.Canonical.CurvedADM
