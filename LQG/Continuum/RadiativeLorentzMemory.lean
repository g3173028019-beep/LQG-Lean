import Init.Grind

/-! Trace-blind exact radiative Lorentz holonomy on a four-spacelike-
geodesic quadrilateral. A calibrated timelike ray and screen recover
its signed null rotation. The wave has both polarizations. -/
namespace LQG.Continuum.RadiativeLorentzMemory

structure V where
  u : Rat
  v : Rat
  x : Rat
  y : Rat
  deriving DecidableEq
def ip (r q : V) := -r.u*q.v-r.v*q.u+r.x*q.x+r.y*q.y
def N (a b : Rat) (r : V) : V :=
  ⟨r.u,r.v+a*r.x+b*r.y+(a^2+b^2)*r.u/2,r.x+a*r.u,r.y+b*r.u⟩
def half (r : V) : V := ⟨2*r.u,r.v/2,r.x,r.y⟩
def clock : V := ⟨1,1,0,0⟩
def screenX : V := ⟨0,0,1,0⟩
def screenY : V := ⟨0,0,0,1⟩

theorem lorentz_null_rotation (a b : Rat) (r q : V) :
  ip (N a b r) (N a b q)=ip r q := by
  cases r; cases q
  unfold ip N
  grind
theorem common_squeeze (a b : Rat) (r : V) :
  half (N a b r)=N (a/2) (b/2) (half r) := by
  cases r
  simp [half,N] <;> grind
theorem composition (a b c d : Rat) (r : V) :
  N a b (N c d r)=N (a+c) (b+d) r := by
  cases r
  simp [N] <;> grind
theorem measured (a b : Rat) :
  ip screenX (N a b clock)=a ∧ ip screenY (N a b clock)=b ∧
  -(ip clock (N a b clock))/2-1=(a^2+b^2)/4 := by
  unfold ip screenX screenY N clock
  grind

theorem log_two_geodesic_disk :
  (5/4:Rat)^2-(3/4:Rat)^2=1 ∧ (5/4:Rat)*(3/4)/2=15/32 ∧
  (4:Rat)-(1/4)*(17/8)=111/32 ∧ (111/32:Rat)-(15/32:Rat)^2=3327/1024 ∧
  -(ip clock (N (3/4) 0 clock))/2-1=9/64 := by decide +kernel

/-- Independent stock-kernel integral of the squared primitive of both
specified smooth-enough, zero-impulse polarizations. -/
def P : List Rat := [0,0,0,0,256,-1024,1536,-1024,256]
def X : List Rat := [0,0,0,0,-256,1536,-3584,4096,-2304,512]
def integralProduct (a b : List Rat) : Rat :=
  ((List.range a.length).map (fun i =>
    ((List.range b.length).map (fun j => a[i]!*b[j]!/((i+j+1:Nat):Rat))).sum)).sum
theorem actual_zero_impulse_memory :
  P.sum=0 ∧ X.sum=0 ∧
  integralProduct P P+integralProduct X X=131072/415701 := by decide +kernel

theorem stf_square (a b x y : Rat) :
 a*(a*x+b*y)+b*(b*x-a*y)=(a^2+b^2)*x ∧
 b*(a*x+b*y)-a*(b*x-a*y)=(a^2+b^2)*y := by grind

/-- K times an integral coefficient is integral throughout four actual
Volterra iterations. Avoid four nested floating integrations or any
unchecked numerical derivative. A complex coefficient represents a
2x2 STF action on the conjugate transverse displacement. -/
structure ZI where
  re : Int
  im : Int
  deriving DecidableEq, Inhabited
def z0 : ZI := ⟨0,0⟩
def sumZ (p : List ZI) : ZI :=
  p.foldl (fun a b => ⟨a.re+b.re,a.im+b.im⟩) z0
def productConj (a b : ZI) : ZI :=
  ⟨a.re*b.re+a.im*b.im,a.im*b.re-a.re*b.im⟩
def waveH : List ZI :=
  [⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨1024,-1024⟩,⟨-5120,7680⟩,
   ⟨9216,-21504⟩,⟨-7168,28672⟩,⟨2048,-18432⟩,⟨0,4608⟩]
def K : Int := 9690712164777231700912800
def integZ (p : List ZI) : List ZI :=
  z0 :: p.mapIdx (fun i z =>
    let k := K / (Int.ofNat (i+1))
    ⟨k*z.re,k*z.im⟩)
def accelerate (p : List ZI) : List ZI :=
  (List.range (p.length+waveH.length-1)).map (fun k =>
    sumZ ((List.range waveH.length).map (fun i =>
      if i≤k ∧ k-i<p.length then productConj (waveH[i]!) (p[k-i]!) else z0)))
def pos : Nat → List ZI
  | 0 => [⟨1,0⟩]
  | n+1 => integZ (integZ (accelerate (pos n)))
def finalVelocity (previousOrder : Nat) := sumZ (integZ (accelerate (pos previousOrder)))
theorem integration_scale_exact :
  (List.range 45).all (fun i => K%(Int.ofNat (i+1)) == 0) = true := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem actual_cubic_and_quartic_handed_memory :
  (finalVelocity 2).re=0 ∧ (finalVelocity 2).im*339319575=8388608*K^5 ∧
  (finalVelocity 3).im*705982710668610375=775335012466688*K^7 := by decide +kernel
#print axioms actual_cubic_and_quartic_handed_memory

#print axioms lorentz_null_rotation
#print axioms measured
#print axioms actual_zero_impulse_memory
end LQG.Continuum.RadiativeLorentzMemory
