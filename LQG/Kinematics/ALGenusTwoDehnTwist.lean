import LQG.Kinematics.ALGenusTwoActualSeam
/-! A single genuine separating Dehn twist fixes the first handle
and conjugates BOTH generators of the second handle by their common
seam, preserving the four-letter relators. Fourier modes of the
relative angle rotate by twice the seam angle. We give the exact
finite Cesàro readout (no Diophantine rate hypothesis). -/
namespace LQG.Kinematics.GenusTwoTwist
open Lean.Grind
open LQG.Kinematics.ClosedCarrier
open LQG.Kinematics.GenusTwoSeam
open LQG.Kinematics.PetalOrientation
section Group
variable {G:Type}[One G][Mul G][Inv G][Laws G]
def conj (x y:G):G:=x*y*x⁻¹
theorem conj_prod (x y z:G):conj x (y*z)=conj x y*conj x z:=by
 simp only [conj,Laws.assoc,inv_left]
theorem conj_inv (x y:G):conj x y⁻¹=(conj x y)⁻¹:=by
 simp only [conj,inv_mul,inv_inv,Laws.assoc]
theorem welded (x y z:G):handle (conj x y) (conj x z)=conj x (handle y z):=by
 simp only [handle,conj_prod,conj_inv]
theorem preserves_relator (C k l:G)(comm:C*handle k l=handle k l*C):
 handle (conj C k) (conj C l)=handle k l:=by
 rw [welded,conj,comm,Laws.assoc,Laws.inverseR,Laws.unitR]
end Group
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
structure P (R:Type) where
 x:R
 y:R
def prod (p q:P R):P R:=⟨p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x⟩
def plus (p q:P R):P R:=⟨p.x+q.x,p.y+q.y⟩
def pow (p:P R):Nat→P R | 0=>⟨1,0⟩ | n+1=>prod p (pow p n)
def sum (p:P R):Nat→P R | 0=>⟨0,0⟩ | n+1=>plus (sum p n) (pow p n)
def sq (p:P R):R:=p.x^2+p.y^2
theorem norm_prod (p q:P R):sq (prod p q)=sq p*sq q:=by dsimp [sq,prod];grind
def diff (a:P R):P R:=⟨1-a.x,-a.y⟩
theorem geometric (p:P R)(n:Nat):prod (diff p) (sum p n)=diff (pow p n):=by
 induction n with
 | zero=>dsimp [diff,pow,prod,sum];rw [P.mk.injEq];constructor <;>grind
 | succ n ih=>
   have a:=congrArg P.x ih;have b:=congrArg P.y ih
   dsimp [diff,prod] at a b
   cases h:prod (diff p) (sum p (n+1)) with
   | mk x y=>
    have hx:=congrArg P.x h;have hy:=congrArg P.y h
    dsimp [sum,plus,prod,diff] at hx hy
    change P.mk x y=diff (prod p (pow p n))
    dsimp [diff,prod];grind
theorem unit_power (p:P R)(unit:sq p=1)(n:Nat):sq (pow p n)=1:=by
 induction n with
 | zero=>dsimp [sq,pow];grind
 | succ n ih=>rw [pow,norm_prod,unit,ih];grind
theorem fejer (p:P R)(unit:sq p=1)(n:Nat):
 (2-2*p.x)*sq (sum p n)=2-2*(pow p n).x:=by
 have z:=congrArg sq (geometric p n);rw [norm_prod] at z
 have u:=unit_power p unit n
 unfold sq at u unit
 dsimp only [sq,diff] at z
 dsimp [sq];grind
def root (d s:R):P R:=⟨d,s⟩
theorem rotation_of_wilson (d s:R)(unit:d*d+s*s=1)(g k:Q R):
 let read:=fun v:Q R => P.mk (cosRead g v) (g.v.x*v.v.y-g.v.y*v.v.x)
 read (twist d s k)=prod (pow (root d s) 2) (read k):=by
 obtain ⟨_,_,hx,hy⟩:=actual_twist d s unit k
 dsimp only;rw [mixed_cos,mixed_cos,hx,hy];dsimp [prod,root,pow];grind
/-- A true integer-spin observable: chi_1=4 M²−1 for the half trace M.
In the twisted sector with zero mean, it has only harmonic two after
subtracting its phase average, which creates the interior resonance. -/
theorem adjoint_harmonic (A c s:R)(unit:c*c+s*s=1):
 4*(-A*c)^2-1=(2*A^2-1)+2*A^2*(c*c-s*s):=by grind
#print axioms preserves_relator
#print axioms fejer
#print axioms rotation_of_wilson
#print axioms adjoint_harmonic
end LQG.Kinematics.GenusTwoTwist
