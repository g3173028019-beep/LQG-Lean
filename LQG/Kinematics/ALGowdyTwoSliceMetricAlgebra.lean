import Std.Tactic

/-! Two actual areal-time metric quadratures in polarized Gowdy.
The mode transfer is built from its two fundamental solutions and their
canonical momenta; the product of the two length-reconstructed Weyls
retains the central phase. No simultaneous classical sampling is assumed. -/
namespace LQG.Kinematics.GowdyMetricTimeTomography
open Lean.Grind
variable {R : Type} [CommRing R]

structure Frame (R : Type) where
  j : R
  y : R
  pj : R
  py : R

def w (F : Frame R) : R := F.j*F.py-F.y*F.pj
def a (F G : Frame R) : R := G.j*F.py-G.y*F.pj
def b (F G : Frame R) : R := F.j*G.y-F.y*G.j
def c (F G : Frame R) : R := G.pj*F.py-G.py*F.pj
def d (F G : Frame R) : R := F.j*G.py-F.y*G.pj
def value (F : Frame R) (u v : R) : R := F.j*u+F.y*v
def momentum (F : Frame R) (u v : R) : R := F.pj*u+F.py*v

theorem actual_transfer (F G : Frame R) (u v : R) :
    a F G * value F u v + b F G * momentum F u v = w F * value G u v ∧
    c F G * value F u v + d F G * momentum F u v = w F * momentum G u v := by
  dsimp [a,b,c,d,value,momentum,w]; constructor <;> grind

theorem transfer_symplectic (F G : Frame R) :
    a F G*d F G-b F G*c F G=w F*w G := by dsimp [a,b,c,d,w]; grind

/-- Two area-time shots and their return symplectic product use the same
Gowdy Bessel Wronskian, not a guessed massless sin(n(s-t))/n. -/
theorem invert_actual (F G : Frame R) (u v j : R) (wf : w F=1) (inv : b F G*j=1) :
    j*(value G u v-a F G*value F u v)=momentum F u v := by
  have k := (actual_transfer F G u v).1
  rw [wf] at k
  grind

@[ext] structure Word (R : Type) where
  x : R
  p : R
  z : R
def prod (u v : Word R) : Word R :=
  ⟨u.x+v.x,u.p+v.p,u.z+v.z+u.x*v.p-u.p*v.x⟩
def now (u : R) : Word R := ⟨u,0,0⟩
def later (A B u : R) : Word R := ⟨A*u,B*u,0⟩
def center (p : R) : Word R := ⟨0,0,p⟩
def bare (x p : R) : Word R := ⟨x,p,0⟩

theorem arbitrary_weyl (A B j x p : R) (inv : B*j=1) :
    prod (center (-(x-A*j*p)*p))
      (prod (now (x-A*j*p)) (later A B (j*p))) = bare x p := by
  apply Word.ext <;> dsimp [prod,center,now,later,bare] <;> grind

theorem resonant_words (A : R) (u : R) : later A 0 u = now (A*u) := by
  apply Word.ext <;> dsimp [later,now] <;> grind

theorem commutator_phase (A B u v : R) :
    (prod (now u) (later A B v)).z - (prod (later A B v) (now u)).z=2*B*u*v := by
  dsimp [prod,now,later]; grind

#print axioms actual_transfer
#print axioms transfer_symplectic
#print axioms invert_actual
#print axioms arbitrary_weyl
#print axioms resonant_words
#print axioms commutator_phase
end LQG.Kinematics.GowdyMetricTimeTomography
