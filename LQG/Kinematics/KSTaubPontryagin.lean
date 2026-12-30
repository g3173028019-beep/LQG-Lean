import LQG.Kinematics.WilsonPetalOrientation

/-! Actual rotation/boost Lie bracket and vector trace in the Lorentz
Chern-Simons primitive, with non-product Taub boundary. -/
namespace LQG.Kinematics.KS.TaubPontryagin
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]
structure Lor (R : Type) where
  j : V R
  k : V R
def br (a b : Lor R) : Lor R :=
  ⟨(a.j.cross b.j).plus (V.neg (a.k.cross b.k)),
   (a.j.cross b.k).plus (a.k.cross b.j)⟩
def tracePair (a b : Lor R) := 2*(a.k.dot b.k-a.j.dot b.j)
def first (g h : R) : Lor R := ⟨⟨g,0,0⟩,⟨h,0,0⟩⟩
def second (g h : R) : Lor R := ⟨⟨0,g,0⟩,⟨0,h,0⟩⟩
def third (g h : R) : Lor R := ⟨⟨0,0,g⟩,⟨0,0,h⟩⟩
def cs (a b c : Lor R) :=
  -tracePair a a-tracePair b b-tracePair c c+2*tracePair a (br b c)
/-- g=delta/2, so the LC angular components are g,g,1-2g².
u,v are the *actual* proper-time derivatives of a,c. -/
theorem true_lorentz (g u v : R) :
    cs (first g u) (second g u) (third (1-2*g^2) v)
     = (4*g^2-1)^2+1-2*(v-2*g*u)^2 := by
  dsimp [cs,tracePair,br,first,second,third,V.cross,V.plus,V.neg,V.dot]; grind
def realCS (g u v gamma : R) :=
  cs (first (g+gamma*u) 0) (second (g+gamma*u) 0)
     (third (1-2*g^2+gamma*v) 0)
theorem even_real_barbero (g u v gamma : R) :
    realCS g u v gamma+realCS g u v (-gamma)
     =2*((4*g^2-1)^2+1)+4*gamma^2*(v-2*g*u)^2 := by
  dsimp [realCS,cs,tracePair,br,first,second,third,V.cross,V.plus,V.neg,V.dot]; grind
/-- Exact, signed endpoint check for m/ell=6, x from 0 to 1.
Each displayed integer is twelve times the corresponding index term. -/
theorem actual_slab :
    ((12-1:Int)^2-2*(-7:Int)^2)-((4-1:Int)^2-2*(12:Int)^2)=302 ∧
    (302:Int)-112+2*(49-144)=0 := by decide
end LQG.Kinematics.KS.TaubPontryagin
