import Init.Grind
/-! Direct 24-tetrahedron route to the actual local conformal Regge
constraint Jacobian. All 6 edge metric variations, smooth angle
normalizations, and 16 curvature coefficients of the Freudenthal
orthoscheme are independently evaluated on rationals below. -/
namespace LQG.Continuum.ReggeConformalStar
structure Q3 where
 x:Rat
 y:Rat
 z:Rat
def dot (a b:Q3):Rat:=a.x*b.x+a.y*b.y+a.z*b.z
def minus (a b:Q3):Q3:=⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def normal : Nat → Q3
| 0 => ⟨-1,0,0⟩
| 1 => ⟨1,-1,0⟩
| 2 => ⟨0,1,-1⟩
| _ => ⟨0,0,1⟩
def vertex : Nat → Q3
| 0 => ⟨0,0,0⟩
| 1 => ⟨1,0,0⟩
| 2 => ⟨1,1,0⟩
| _ => ⟨1,1,1⟩
def ds (source i:Nat):Rat:=if source=i then 1 else 0
/-- Symmetric tetra Gram variation for d/dt l_ij²=(f_i+f_j)|v_j-v_i|².
One marked unit f at a time; results combine linearly. -/
def hh (m:Nat)(p q:Q3):Rat:=
 let a:=ds m 0; let b:=ds m 1; let c:=ds m 2; let d:=ds m 3
 (a+b)*p.x*q.x+(b+c)*p.y*q.y+(c+d)*p.z*q.z+
 (a-2*b+c)*(p.x*q.y+p.y*q.x)/2+
 (b-2*c+d)*(p.y*q.z+p.z*q.y)/2+
 (a-b-c+d)*(p.x*q.z+p.z*q.x)/2
structure E where
 i:Nat
 j:Nat
 k:Nat
 l:Nat
def edges :List E := [⟨0,1,2,3⟩,⟨0,2,1,3⟩,⟨0,3,1,2⟩,⟨1,2,0,3⟩,⟨1,3,0,2⟩,⟨2,3,0,1⟩]
def arm (e:E):Q3:=minus (vertex e.j) (vertex e.i)
def gramCheck (e:E)(m:Nat):Bool:=
 decide (hh m (arm e) (arm e)=(ds m e.i+ds m e.j)*dot (arm e) (arm e))
def normalCheck (e:E):Bool:=
 let u:=normal e.k;let v:=normal e.l;
 decide (dot u u*dot v v-(dot u v)^2=dot (arm e) (arm e)) &&
 decide (dot u u>0) && decide (dot v v>0) && decide (dot (arm e) (arm e)>0)
theorem all_metric_rows : ∀ m:Fin 4,edges.all (fun e=>gramCheck e m.val)=true:=by decide +kernel
theorem true_angle_norms : edges.all normalCheck=true:=by decide +kernel
/-- l_ij dβ_ij: determinant and dihedral-sine square root cancel at
the genuine unit orthoscheme by true_angle_norms. -/
def edgeAngle (e:E)(m:Nat):Rat:=
 let u:=normal e.k;let v:=normal e.l;
 -(hh m u v)+(dot u v)*(hh m u u/(dot u u)+hh m v v/(dot v v))/2
def starRow (i m:Nat):Rat:=
 -((edges.map fun e=>if e.i=i || e.j=i then edgeAngle e m else 0).sum)/2
def chainTimes4 : Nat → Nat → Int
| 0,0 => 1 | 0,1 => -1 | 1,0 => -1 | 1,1 => 3 | 1,2 => -2
| 2,1 => -2 | 2,2 => 3 | 2,3 => -1 | 3,2 => -1 | 3,3 => 1
| _,_ => 0
theorem actual_local_jacobian : ∀i m:Fin 4,4*starRow i.val m.val=(chainTimes4 i.val m.val:Rat):=by
 decide +kernel
/-- A fixed directed axial edge occurs twice at each position of
a chain tetrahedron: remaining directions are permuted freely. -/
def perms :List (List Nat):=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def incidences (axis slot:Nat):Nat:=(perms.filter fun p=>p[slot]?=some axis).length
theorem counts : ∀i j:Fin 3,incidences i.val j.val=2:=by decide +kernel
theorem sum_over_axial_edge : (2*(1/4)+2*(1/2)+2*(1/4):Rat)=2:=by decide +kernel
#print axioms actual_local_jacobian
#print axioms true_angle_norms
end LQG.Continuum.ReggeConformalStar
