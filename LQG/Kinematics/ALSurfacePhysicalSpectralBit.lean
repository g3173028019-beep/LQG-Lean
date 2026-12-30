import LQG.Kinematics.ALSurfaceRadicalCharge
import LQG.Kinematics.ALChargedBoundarySpectrum
/-! Apply exact radical arithmetic to the *actual* two distinct
normalizations of the area operator. Twice transverse area records
the interior center charge; four times unrestricted area records
the charge on the surface, not either side separately. -/
namespace LQG.Kinematics.ChargedSurface
open LQG.Kinematics.AreaRadical
open Lean.Grind
variable {R:Type}[CommRing R]{C:ZMap R}
theorem oddSquare (n:Int):n*(n+2)%2=n%2:=by
 rw [Int.mul_emod]
 have k:(n+2)%2=n%2:=by omega
 have z:n%2=0 ∨ n%2=1:=by omega
 rcases z with h|h <;> simp [k,h]
theorem radial_parity (u d t:Nat)(p:t%2=(u+d)%2):
 rad u d t%2=((u:Int)+(d:Int))%2:=by
 have tri:(t:Int)%2=((u:Int)+(d:Int))%2:=by omega
 have w:rad u d t=2*((u:Int)*(u+2)+(d:Int)*(d+2))-(t:Int)*(t+2):=by dsimp [rad];grind
 rw [w];have v:=oddSquare (t:Int);omega
structure Contact (C:ZMap R) where
 up:Nat
 down:Nat
 joint:Nat
 parity:joint%2=(up+down)%2
 area4:R
 gram:area4*area4=C.c (rad up down joint)
def Contact.root (x:Contact C):Root C:=⟨x.area4,rad x.up x.down x.joint,x.gram⟩
def sideSum:List (Contact C)→Int
 | []=>0 | v::vs=>(v.up:Int)+(v.down:Int)+sideSum vs
theorem total_surface_parity (xs:List (Contact C)):
 iSum (xs.map Contact.root)%2=sideSum xs%2:=by
 induction xs with
 | nil=>rfl
 | cons v vs ih=>
  change (rad v.up v.down v.joint+iSum (vs.map Contact.root))%2=
   ((v.up:Int)+(v.down:Int)+sideSum vs)%2
  have t:=radial_parity _ _ _ v.parity;omega
theorem same_general_area_same_surface_matter (xs ys:List (Contact C))
 (e:vSum (xs.map Contact.root)=vSum (ys.map Contact.root)):
 sideSum xs%2=sideSum ys%2:=by
 have h:=equal_sum_charge _ _ e
 rw [total_surface_parity,total_surface_parity] at h;exact h
structure Crossing (C:ZMap R) where
 n:Nat
 area2:R
 gram:area2*area2=C.c ((n:Int)*(n+2))
def Crossing.root (x:Crossing C):Root C:=⟨x.area2,(x.n:Int)*(x.n+2),x.gram⟩
def enclosed:List (Crossing C)→Int
 | []=>0 | v::vs=>(v.n:Int)+enclosed vs
theorem transverse_parity (xs:List (Crossing C)):
 iSum (xs.map Crossing.root)%2=enclosed xs%2:=by
 induction xs with
 | nil=>rfl
 | cons v vs ih=>
  change ((v.n:Int)*(v.n+2)+iSum (vs.map Crossing.root))%2=((v.n:Int)+enclosed vs)%2
  have t:=oddSquare (v.n:Int);omega
theorem same_transverse_area_same_interior_matter (xs ys:List (Crossing C))
 (e:vSum (xs.map Crossing.root)=vSum (ys.map Crossing.root)):
 enclosed xs%2=enclosed ys%2:=by
 have h:=equal_sum_charge _ _ e
 rw [transverse_parity,transverse_parity] at h;exact h
#print axioms radial_parity
#print axioms same_general_area_same_surface_matter
#print axioms same_transverse_area_same_interior_matter
end LQG.Kinematics.ChargedSurface
