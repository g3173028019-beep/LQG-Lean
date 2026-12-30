import Std.Tactic

/-! Outgoing null, dressed real-Barbero memory pointer in the
linearized two-helicity graviton theory.  Native checks of the color
response and logarithmically spaced finite observation windows. -/
namespace LQG.Kinematics.GravitonBarberoMemory
open Lean.Grind

variable {R : Type} [CommRing R]
/-- In a positively oriented transverse screen J(U,V)=(-V,U).
Retarded spatial differentiation contributes -J rather than +J. -/
def ox (g u v : R) := g*u+v
def oy (g u v : R) := g*v-u
def ix (g u v : R) := g*u-v
def iy (g u v : R) := g*v+u
theorem two_helicities (g u v : R) :
    g*ox g u v-oy g u v=(1+g^2)*u ∧
    g*oy g u v+ox g u v=(1+g^2)*v := by
  simp only [ox,oy]
  constructor <;> grind
theorem either_stationary_branch (g u v : R) :
    (ox g u v)^2+(oy g u v)^2=(1+g^2)*(u^2+v^2) ∧
    (ix g u v)^2+(iy g u v)^2=(1+g^2)*(u^2+v^2) := by
  simp only [ox,oy,ix,iy]
  constructor <;> grind

def p2 : Nat → Int
  | 0 => 1
  | n+1 => 2*p2 n
/-- Numerator at scale 2^n of the off-diagonal row sum
sum_(d=1)^n 2^(-d). -/
def offrow : Nat → Int
  | 0 => 0
  | n+1 => 2*offrow n+1
/-- Numerator at scale 2^n of sum_(i,j=0)^(n-1) 2^(-|i-j|).
Adding a window gives one diagonal and two complete off-diagonal rows. -/
def joint : Nat → Int
  | 0 => 0
  | n+1 => 2*joint n+2*p2 n+4*offrow n
theorem row_exact (n : Nat) : offrow n=p2 n-1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [offrow,p2,ih]; grind
theorem joint_exact (n : Nat) : joint n=(3*(n:Int)-4)*p2 n+4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [joint,p2,ih,row_exact,Int.natCast_succ]
    grind
theorem p2_pos (n : Nat) : 1≤p2 n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [p2]; omega
theorem joint_bound (n : Nat) : joint n≤3*(n:Int)*p2 n := by
  rw [joint_exact]
  have h:=p2_pos n
  grind

#print axioms two_helicities
#print axioms either_stationary_branch
#print axioms joint_exact
#print axioms joint_bound
end LQG.Kinematics.GravitonBarberoMemory
