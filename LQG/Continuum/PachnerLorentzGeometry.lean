import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
/-! Borissova–Dittrich, arXiv:2303.07367v2, eq. (55).
Two independently supplied integer Minkowski circuits for the same 4→2 move.
Volumes below are invariant Gram volumes, not chosen simplex weights. -/
namespace LQG.Continuum.Pachner42
open Matrix Finset
abbrev Data6:=Matrix (Fin 6) (Fin 4) ℤ
def A:Data6:=!![1,0,0,0; -1,0,0,0; 0,2,2,2; 0,2,-2,-2; 0,-2,2,-2; 0,-2,-2,2]
def B:Data6:=!![0,1,0,0; 0,-1,0,0; 2,0,1,1; 2,0,-1,-1; -2,0,1,-1; -2,0,-1,1]
def metric:Matrix (Fin 4) (Fin 4) ℤ:=diagonal ![-1,1,1,1]
def frame (p:Data6)(i:Fin 6):Matrix (Fin 4) (Fin 4) ℤ:=fun j a=>
 p (i.succAbove j.succ) a-p (i.succAbove 0) a
def gram (p:Data6)(i:Fin 6):=frame p i * metric * (frame p i)ᵀ
theorem gram_det (p:Data6)(i:Fin 6):(gram p i).det= -((frame p i).det)^2:=by
  simp only [gram, det_mul, det_transpose, metric, det_diagonal, Fin.prod_univ_four];simp;ring
def det4 (m:Matrix (Fin 4) (Fin 4) ℤ):ℤ:=
  ∑ j:Fin 4,(-1)^j.val*m 0 j*
   (let a:=m.submatrix Fin.succ j.succAbove
    a 0 0*a 1 1*a 2 2-a 0 0*a 1 2*a 2 1-a 0 1*a 1 0*a 2 2+
    a 0 1*a 1 2*a 2 0+a 0 2*a 1 0*a 2 1-a 0 2*a 1 1*a 2 0)
theorem det4_true (m:Matrix (Fin 4) (Fin 4) ℤ):det4 m=m.det:=by
  rw [Matrix.det_succ_row_zero m];unfold det4;apply Finset.sum_congr rfl
  intro j _;rw [Matrix.det_fin_three]
theorem oriented_minors_A (i:Fin 6):det4 (frame A i)= ![-128,128,64,-64,64,-64] i:=by
  fin_cases i <;> decide
theorem oriented_minors_B (i:Fin 6):det4 (frame B i)= ![32,-32,-16,16,-16,16] i:=by
  fin_cases i <;> decide
def volume4 (p:Data6)(i:Fin 6):ℚ:=((abs (det4 (frame p i)) : ℤ) : ℚ)/24
theorem gram_volume (p:Data6)(i:Fin 6):
   ((gram p i).det:ℚ)= -((24:ℚ)*volume4 p i)^2:=by
  rw [gram_det];unfold volume4;rw [det4_true];push_cast;rw [show ∀x:ℚ,24*(x/24)=x by intro x;ring];norm_cast;rw [sq_abs]
def squared (p:Data6)(i j:Fin 6):ℤ:=
 let v:Fin 4→ℤ:=fun a=>p i a-p j a
 0-(v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2
def outer (k:Fin 4):Fin 6:=k.succ.succ
/-- Signed 4D global factor, eq. (55); no absolute value is taken on squared lengths. -/
def D42 (p:Data6):ℚ:= -(∑k:Fin 4,((squared p 0 (outer k)+squared p 1 (outer k)-squared p 0 1:ℤ):ℚ)*volume4 p (outer k))/8
def bulkFromD (p:Data6):ℚ:= -D42 p*volume4 p 0*volume4 p 1/(48*∏k:Fin 4,volume4 p (outer k))
theorem all_volume_A (i:Fin 6):volume4 A i= (![16,16,8,8,8,8] i:ℚ)/3:=by
  unfold volume4;rw [oriented_minors_A];fin_cases i <;> norm_num
theorem all_volume_B (i:Fin 6):volume4 B i= (![4,4,2,2,2,2] i:ℚ)/3:=by
  unfold volume4;rw [oriented_minors_B];fin_cases i <;> norm_num
theorem opposite_D : D42 A= -104/3 ∧ D42 B=2:=by
  unfold D42; simp only [all_volume_A,all_volume_B,Fin.sum_univ_four];norm_num [squared,A,B,outer]
theorem opposite_hessians : bulkFromD A=13/32 ∧ bulkFromD B= -3/8:=by
  unfold bulkFromD;rw [opposite_D.1,opposite_D.2];simp only [all_volume_A,all_volume_B,Fin.prod_univ_four];norm_num [outer]
theorem squared_data_A (k l:Fin 4):
 squared A 0 1= -4 ∧ squared A 0 (outer k)=11 ∧ squared A 1 (outer k)=11 ∧
 squared A (outer k) (outer l)=(if k=l then 0 else 32):=by
  fin_cases k <;>fin_cases l <;>decide
theorem squared_data_B (k l:Fin 4):
 squared B 0 1=4 ∧ squared B 0 (outer k)= -1 ∧ squared B 1 (outer k)= -1 ∧
 squared B (outer k) (outer l)=(if k=l then 0 else if k.val/2=l.val/2 then 8 else -12):=by
  fin_cases k <;>fin_cases l <;>decide
/-- The interior segment and the opposite tetrahedron meet at their respective
barycenters; no point is being put artificially on an external simplex. -/
theorem positive_intersection (p:Data6)(hp:p=A ∨ p=B)(c:Fin 4):
  2*(p 0 c+p 1 c)=∑k:Fin 4,p (outer k) c:=by
  rcases hp with rfl|rfl <;>fin_cases c <;>decide
#print axioms gram_volume
#print axioms opposite_D
#print axioms opposite_hessians
end LQG.Continuum.Pachner42
