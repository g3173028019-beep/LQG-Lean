import Std.Tactic
/-! Positive SU(2) BF cylinder on a cubic spatial T³, split spatial
plaquette square roots and actual temporal heat links. Each of the four
transverse Gaussian components has an (n+1)-site path precision matrix.
It has endpoint entries a, bulk 2a and off-diagonal −1 after rescaling.
We compute its determinant for EVERY n, not a reflection heuristic.
This is the finite determinant underlying the effective boundary measure
and the collapse threshold n²*(spatial stiffness)*(temporal diffusivity). -/
namespace LQG.Kinematics.CubicalCylinder
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def K (a:R):Nat→R | 0=>1 | 1=>a | n+2=>2*a*K a (n+1)-K a n
def U (a:R):Nat→R | 0=>1 | 1=>2*a | n+2=>2*a*U a (n+1)-U a n
def pathDet (a:R)(n:Nat):R:=a*K a (n+1)-K a n
/-- n+1 = number of actual time steps. The endpoint determinant has
(a²−1)U_n(a) rather than the Dirichlet-both-ends polynomial U_{n+2}. -/
theorem precision (a:R)(n:Nat):pathDet a n=(a^2-1)*U a n:=by
 match n with
 | 0=>dsimp [pathDet,K,U];grind
 | 1=>dsimp [pathDet,K,U];grind
 | n+2=>
  have h:=precision a n;have j:=precision a (n+1)
  dsimp only [pathDet] at *
  rw [show n+2+1=n+1+2 by omega,K]
  rw [show n+1+1=n+2 by omega] at j
  rw [show K a (n+2)=2*a*K a (n+1)-K a n from rfl] at *
  rw [U];grind
theorem one (q d:R):pathDet (1+2*q*d) 0=4*q*d*(1+q*d):=by dsimp [pathDet,K];grind
theorem two (q d:R):pathDet (1+2*q*d) 1=8*q*d*(1+q*d)*(1+2*q*d):=by dsimp [pathDet,K];grind
/-- Repeating on two half time slabs gives an extra strictly positive
D-dependent factor even if the total time diffusion is held fixed. -/
theorem two_half (q d:R):
 pathDet (1+q*d) 1=4*q*d*(1+q*d)*(1+q*d/2):=by dsimp [pathDet,K];grind
/-- From the positive real characteristic roots e^{±h}, no trig series. -/
def pwr (x:R):Nat→R | 0=>1 | n+1=>x*pwr x n
theorem roots (t v:R)(inv:t*v=1)(n:Nat):
 (t-v)*U ((t+v)/2) n = pwr t (n+1)-pwr v (n+1):=by
 match n with
 | 0=>dsimp [U,pwr];grind
 | 1=>dsimp [U,pwr];grind
 | n+2=>
  have h:=roots t v inv n;have j:=roots t v inv (n+1)
  rw [U]
  have a:=congrArg (fun z:R=>(t+v)*z) j
  dsimp only [pwr] at h j a ⊢
  have b:=congrArg (fun z:R=>z*(pwr t n)) inv
  have c:=congrArg (fun z:R=>z*(pwr v n)) inv
  grind
theorem strict_extra (h q:R)(hh:0<h)(hq:0<q)(a b:R)(a0:0≤a)(ab:a<b):
 1+q*a<1+q*b ∧
 (1+q*a)^2*(1+h*a)^2<(1+q*b)^2*(1+h*b)^2:=by
 have b0:0<b:=by grind
 have d:=OrderedRing.mul_pos hq (show 0<b-a by grind)
 have e:=OrderedRing.mul_pos hh (show 0<b-a by grind)
 have ha:=OrderedRing.mul_nonneg (show 0≤h by grind) a0;have qa:=OrderedRing.mul_nonneg (show 0≤q by grind) a0
 have d':=OrderedRing.mul_pos (show 0<q*(b-a) by grind) (show 0<1+h*b by grind)
 have e':=OrderedRing.mul_pos (show 0<h*(b-a) by grind) (show 0<1+q*a by grind)
 have p:0<(1+q*b)*(1+h*b)-(1+q*a)*(1+h*a):=by grind
 have ps:=OrderedRing.mul_pos (show 0<1+q*a by grind) (show 0<1+h*a by grind)
 have w:=OrderedRing.mul_pos p (show 0<(1+q*b)*(1+h*b)+(1+q*a)*(1+h*a) by grind)
 grind
#print axioms precision
#print axioms roots
#print axioms two_half
#print axioms strict_extra
end LQG.Kinematics.CubicalCylinder
