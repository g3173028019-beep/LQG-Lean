import LQG.Continuum.ReggePolarizedImpulseTrain
/-! Smooth, time-dependent plus AND cross waves from a train of exact
Penrose sewings. Both transverse meshes may be translated independently;
we add the two affine profiles on their common cell refinement.
No commuting of time-dependent tidal matrices is assumed. -/
namespace LQG.Continuum.SmoothWave
open Lean.Grind Std NullImpulse NullWaveTrain
attribute [local instance] Semiring.natCast
variable {R:Type}[CommRing R]
/-- s=x+y and t=x−y are diamond coordinates. Pull the affine profile
back to the true Cartesian transverse plane before composing shifts. -/
def pullDiamond (p:Patch R):Patch R:=⟨p.a+p.b,p.a-p.b,p.c⟩
def profile (A B h i j k l:R):Patch R:=
 sum (cell A h i j) (pullDiamond (cell B h k l))
theorem actual_profile (A B h i j k l x y:R):
 shift (profile A B h i j k l) x y=
 shift (cell A h i j) x y+shift (cell B h k l) (x+y) (x-y):=by
 simp only [shift,profile,sum,pullDiamond];grind
theorem cell_error_exact (A B h i j k l x y u v w z:R)
 (X:x=i+u)(Y:y=j+v)(S:x+y=k+w)(T:x-y=l+z):
 shift (profile A B h i j k l) x y - (A*(x^2-y^2)+4*B*x*y)=
 A*(u*(h-u)-v*(h-v))+B*(w*(h-w)-z*(h-z)):=by
 have E:=interpolation_error A h i j u v
 have J:=interpolation_error B h k l w z
 rw [actual_profile];rw [←X,←Y] at E;rw [←S,←T] at J;grind
/-- Measured velocity increment is the affine slope at the ACTUAL
location on this screen, with both axis and diamond offsets. Express
it as the physical tidal matrix at that point plus a signed mesh error. -/
theorem refracted_velocity (A B h i j k l x y u v w z:R)
 (X:x=i+u)(Y:y=j+v)(S:x+y=k+w)(T:x-y=l+z):
 let p:=profile A B h i j k l
 let f:=tidal (2*A) (4*B) ⟨x,y⟩
 p.a-f.x=A*(h-2*u)+B*((h-2*w)-(h-2*z)) ∧
 p.b-f.y= -A*(h-2*v)+B*((h-2*w)+(h-2*z)):=by
 simp only [profile,sum,pullDiamond,cell,tidal];grind
def drift_kick (u a b:R)(x:Ray R):Ray R:=free u (kick a b (free u x))
def measured (u:R)(p:Patch R)(x:Ray R):Ray R:=
 free u (NullWaveTrain.offset (free u x) ⟨p.a,p.b⟩)
theorem true_step (u a b:R)(p:Patch R)(x:Ray R):
 let m:=(free u x).p
 let e:=sub ⟨p.a,p.b⟩ (tidal a b m)
 let g:=measured u p x
 let f:=drift_kick u a b x
 sub g.p f.p=smul u e ∧ sub g.v f.v=e:=by
 simp only [drift_kick,measured,NullWaveTrain.offset,NullWaveTrain.free,NullWaveTrain.kick,NullWaveTrain.tidal,NullWaveTrain.sub,NullWaveTrain.smul,NullWaveTrain.add,Vec.mk.injEq];grind
/-- In free strips v'=(|p|²+ε)/2; the actual affine cut jumps v by
F(x). The proper accumulated longitudinal displacement of one complete
cell is not a second independent arbitrary numerical interpolation. -/
def doubleLong (u epsilon:R)(before after:Vec R)(F:R):R:=
 u*(dot before before+epsilon)+2*F+u*(dot after after+epsilon)
theorem longitudinal_slope (u ep F G:R)(p v q:Vec R):
 doubleLong u ep p (add v q) F-doubleLong u ep p v G=
 2*(F-G)+u*(2*dot v q+dot q q):=by
 simp only [doubleLong,add,dot];grind
/-- The smooth focusing/defocusing sectors of a constant sandwich
have one-step matrices with unit determinant, not dissipative explicit
Euler dynamics. For focusing put λ=−ω². -/
def os1 (half lambda x p:R):R×R:=
 let gain:=2*half*lambda*(x+half*p)
 (x+2*half*p+half*gain,p+gain)
theorem centered_oscillator (v L:R):
 let col₁:=os1 v L 1 0;let col₂:=os1 v L 0 1
 col₁.1=1+2*v^2*L ∧ col₁.1=col₂.2 ∧
 col₁.1*col₂.2-col₂.1*col₁.2=1:=by
 simp only [os1];grind
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem one_pow {b:R}(H:1≤b)(n:Nat):1≤b^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];grind
 | succ n ih=>
   have p:0≤b^n:=by have B:0≤(1:R):=OrderedRing.zero_le_one;grind
   have K:=OrderedRing.mul_le_mul_of_nonneg_left H p
   rw [Semiring.pow_succ];grind
/-- Error accumulation with U equal to a one-cell physical noise
bound (of size δh+δ³), rather than an unweighted mesh-width error
on every null slice. -/
theorem refinement (err:Nat→R)(b U:R)(B:1≤b)(pos:0≤U)(N:Nat)
 (step:∀j,j<N→err (j+1)≤b*err j+U):
 err N≤b^N*(err 0+(N:R)*U):=by
 induction N with
 | zero=>simp only [Semiring.pow_zero,Semiring.natCast_zero];grind
 | succ N ih=>
   have pre:=ih (fun j h=>step j (by omega))
   have bp:0≤b:=by have O:0≤(1:R):=OrderedRing.zero_le_one;grind
   have K:=OrderedRing.mul_le_mul_of_nonneg_left pre bp
   have R0:=OrderedRing.mul_le_mul_of_nonneg_right (one_pow B (N+1)) pos
   have s:=step N (by omega)
   rw [Semiring.pow_succ] at R0 ⊢;rw [Semiring.natCast_succ];grind
end ordered
#print axioms cell_error_exact
#print axioms refracted_velocity
#print axioms true_step
#print axioms refinement
#print axioms centered_oscillator
end LQG.Continuum.SmoothWave
