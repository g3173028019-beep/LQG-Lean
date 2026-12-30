import Std

/-! Inward-gradient central dust focusing. The interval computation
certifies which of two actual material clocks reaches its geometric
singularity first for H=H_*[1+cos(H_*x)/4]. The companion proof supplies
the differential inclusion and the universal Gaussian log tide. -/
namespace LQG.Canonical.CubicDustFocusingSingularity

structure Box where
  ulo : Nat
  vlo : Nat
  ilo : Nat
  uhi : Nat
  vhi : Nat
  ihi : Nat
deriving DecidableEq, Repr

def scale : Nat := 10000000000
def mesh : Nat := 200
def ceilQ (p q : Nat) := (p+q-1)/q

/-- x=a/200=√D; fixed-point u=1−y, v=−dy/dD,
I=integral of y⁻². The provisional outward tube Uhi+1/400
is verified at each step before accepting the tighter endpoint. -/
def step (a : Nat) (s : Box) : Option Box := Id.run do
  let S:=scale; let m:=mesh; let pad:=S/400
  if s.uhi+pad≥S || s.ulo≥S || a=0 then return none
  let ih:=s.ihi + ceilQ (2*(a+1)*S^3) (m^2*(S-s.uhi-pad)^2)
  let vh:=s.vhi + ceilQ (32*m^5*ih) (125*a^6)
  let uh:=s.uhi + ceilQ (2*(a+1)*vh) (m^2)
  if uh>s.uhi+pad then return none
  return some {
    ulo:=s.ulo+2*a*s.vlo/m^2,
    vlo:=s.vlo+32*m^5*s.ilo/(125*(a+1)^6),
    ilo:=s.ilo+2*a*S^3/(m^2*(S-s.ulo)^2),
    uhi:=uh,vhi:=vh,ihi:=ih }

def walk : Nat → Nat → Box → Option Box
  | 0,_,s => some s
  | n+1,a,s => match step a s with
    | none => none
    | some t => walk n (a+1) t

def intervals : List (Nat × Box) := [
  (200, ⟨0,0,0,0,0,0⟩),
  (300, ⟨93293094,151447373,12547869025,103539770,161880101,12671527415⟩),
  (400, ⟨455104068,246226740,30970464245,490173296,260267584,31327803114⟩),
  (500, ⟨1064083610,289363723,57258377408,1134982024,304838454,58125782585⟩),
  (600, ⟨1893318086,311645684,95104028257,2010104006,327883951,97129091084⟩),
  (700, ⟨2928727766,324810451,151624396754,3101270653,341575816,156390133412⟩),
  (800, ⟨4163616651,333638025,242173927500,4401944468,350864851,254048090510⟩),
  (900, ⟨5595698395,340400540,406784103130,5910347367,358148301,440967894543⟩),
  (1000, ⟨7226459822,346582764,793017173541,7629296178,365181894,935634679931⟩),
  (1100, ⟨9064650828,354871665,2780430244841,9574204202,377730786,6309204180172⟩)
]

/-- Each segment includes every step guard, not only the decimal endpoints.
No external numeric evaluator, interval library, or native_decide axiom. -/
def validIntervals := (intervals.zip intervals.tail).all fun w=>
  decide (w.2.1=w.1.1+100 ∧ walk 100 w.1.1 w.1.2=some w.2.2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem shootingCertificate : validIntervals=true := by decide +kernel

/-- For the original cosine c=16/125 the Brown root is bracketed by
27/5 and 65/12 IN x=√D. The Gaussian is still positive at x=11/2;
its positive outgoing speed then bounds its remaining D-lifetime. -/
def brownSign (x : Rat) := 15*125*x^3-4*16*(x^5-1)
theorem timings :
    0<brownSign (27/5) ∧ brownSign (65/12)<0 ∧
    (65/12:Rat)<11/2 ∧ (9574204202:Rat)/10000000000<1 ∧
    (121:Rat)/4+(10000000000-9064650828)/354871665<33 := by decide +kernel

/-- Eliminate the auxiliary transverse derivative Z without dividing
by a quantity that vanishes at focusing. Here d=D, r=√D and
z' = D*y'''+(7/2)y'' is the derivative of the normal Einstein row.
Therefore d(D^(7/2)y'')/dD = −c y^(-2). -/
theorem eliminatedRow (r d yp₂ yp₃ zp c mass : Rat)
    (hd : d=r^2) (hz : zp=d*yp₃+(7/2)*yp₂)
    (hsrc : r^5*zp= -c*mass) :
    r^7*yp₃+(7/2)*r^5*yp₂= -c*mass := by grind

/-- Coefficient actually left in proper time. r=√D*, the speed
is b/r, and the logarithmic length coefficient has cube 3c/r^7. -/
theorem properTimeCoeff (r b c k v : Rat) (hk : r^7*k=3*c)
    (hv : r*v=b) : 3*(2*c*b^2)=2*r^9*k*v^2 := by grind

#print axioms shootingCertificate
#print axioms timings
#print axioms eliminatedRow
#print axioms properTimeCoeff
end LQG.Canonical.CubicDustFocusingSingularity
