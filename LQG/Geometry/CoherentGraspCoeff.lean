import LQG.Geometry.CoherentGraspTransition
import LQG.Geometry.CoherentSaddleError

namespace LQG.Geometry.CoherentGraspCoeff
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.CoherentGraspTransition LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.SpinParity (index)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Continuum.MatrixClass (su2HalfTr su2_apply_one_zero su2_apply_one_one)

theorem T_herm (g:SU2) (i:Fin 4) (a:Axis) : T g i a=herm (ray (dirs i)) (act (half (index a)) (act g.val (ray (dirs i)))) := by
  rw [←ray_mul]
  simp [T,transition,herm,act,ray,dotProduct,Matrix.mulVec,Fin.sum_univ_two]

def tx (g:SU2) (i:Fin 4) : ℂ := (((su2HalfTr g*normal i 0-yCoord g*normal i 2+zCoord g*normal i 1)/2:ℝ):ℂ)+Complex.I*((xCoord g/2:ℝ):ℂ)
def ty (g:SU2) (i:Fin 4) : ℂ := (((su2HalfTr g*normal i 1-zCoord g*normal i 0+xCoord g*normal i 2)/2:ℝ):ℂ)+Complex.I*((yCoord g/2:ℝ):ℂ)
def tz (g:SU2) (i:Fin 4) : ℂ := (((su2HalfTr g*normal i 2-xCoord g*normal i 1+yCoord g*normal i 0)/2:ℝ):ℂ)+Complex.I*((zCoord g/2:ℝ):ℂ)

theorem T_x (g:SU2) (i:Fin 4) : T g i .x=tx g i := by
  have hu:=ray_unit (dirs i)
  have hz:=su2_apply_one_zero g
  have hh:=su2_apply_one_one g
  simp only [sizeSq,normSq_apply] at hu
  rw [T_herm]
  apply Complex.ext
  · norm_num [tx,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  · norm_num [tx,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 1).im/2)*hu

theorem T_y (g:SU2) (i:Fin 4) : T g i .y=ty g i := by
  have hu:=ray_unit (dirs i)
  have hz:=su2_apply_one_zero g
  have hh:=su2_apply_one_one g
  simp only [sizeSq,normSq_apply] at hu
  rw [T_herm]
  apply Complex.ext
  · norm_num [ty,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  · norm_num [ty,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 1).re/2)*hu

theorem T_z (g:SU2) (i:Fin 4) : T g i .z=tz g i := by
  have hu:=ray_unit (dirs i)
  have hz:=su2_apply_one_zero g
  have hh:=su2_apply_one_one g
  simp only [sizeSq,normSq_apply] at hu
  rw [T_herm]
  apply Complex.ext
  · norm_num [tz,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
  · norm_num [tz,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 0).im/2)*hu

theorem O_coord (g:SU2) (i:Fin 4) : O g i=(su2HalfTr g:ℂ)+Complex.I*(coord g i:ℂ) := by
  unfold O;rw [ray_mul,overlap_coords g _ (ray_unit _)];rfl

theorem coeff_real (g:SU2) : (coeff g).re=2/27+(4*xCoord g*yCoord g-5*xCoord g*zCoord g-5*yCoord g*zCoord g)/27 := by
  rw [coeff]
  simp only [T_x,T_y,T_z,O_coord,tx,ty,tz,coord,normal_exact]
  norm_num [expected,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  linear_combination ((2*(su2HalfTr g)^2+2*(xCoord g)^2+4*xCoord g*yCoord g-5*xCoord g*zCoord g+2*(yCoord g)^2-5*yCoord g*zCoord g+2*(zCoord g)^2)/27+2/27)*coords_unit g

theorem coeff_imag (g:SU2) : (coeff g).im=su2HalfTr g*(5*xCoord g+5*yCoord g-16*zCoord g)/81 := by
  rw [coeff]
  simp only [T_x,T_y,T_z,O_coord,tx,ty,tz,coord,normal_exact]
  norm_num [expected,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  linear_combination (su2HalfTr g*(5*xCoord g+5*yCoord g-16*zCoord g)/81)*coords_unit g

#print axioms T_x
#print axioms T_y
#print axioms T_z
#print axioms coeff_real
#print axioms coeff_imag
end
end LQG.Geometry.CoherentGraspCoeff
