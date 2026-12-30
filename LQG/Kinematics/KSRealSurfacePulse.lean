import LQG.Kinematics.KSFiniteSurfaceRotor
import LQG.Kinematics.WilsonMatrixRealDictionary
/-! Pinned Mathlib: differentiate the true signed two-end SU(2) pulse
on actual matrix coordinate products (allows repeated links). The
8π period is enough even at a single open half-link, unlike a
through-crossing-only period. -/
noncomputable section
namespace LQG.Kinematics.KS.Matrices
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.AnalyticMesh (Side)
open LQG.Kinematics.AnalyticMesh.FaceElimination.Grid.Classic (Slot coord)
open LQG.Kinematics.Graph WilsonMatrix
def turn (i:Axis)(w t:ℝ):SU2:=fromUnit (rotor i (Real.cos (w*t/4)) (Real.sin (w*t/4))) (by
 rw [rotor_norm];nlinarith [Real.sin_sq_add_cos_sq (w*t/4)])
def pulse (i:Axis)(e:Ports)(t:ℝ)(U:SU2):SU2:=
 turn i (sign e.1) t*U*turn i (-sign e.2) t
theorem turn_zero (i:Axis)(w:ℝ):turn i w 0=1:=by
 apply Subtype.ext;change repr _=1;ext a b;fin_cases a <;> fin_cases b <;> cases i <;>
  simp [rotor,unit,V.scale,repr,SpinAxis.pairMat]
theorem pulse_zero (i:Axis)(e:Ports)(U:SU2):pulse i e 0 U=U:=by simp [pulse,turn_zero]
private theorem turn_full (i:Axis)(w:ℝ)(hs:w=1 ∨ w= -1 ∨ w=0):turn i w (8*Real.pi)=1:=by
 have q:Real.cos (w*(8*Real.pi)/4)=1 ∧ Real.sin (w*(8*Real.pi)/4)=0:=by
  rcases hs with rfl|rfl|rfl <;> ring_nf <;> simp [mul_comm,Real.cos_two_pi,Real.sin_two_pi]
 change fromUnit _ _=1;apply Subtype.ext;change repr _=1
 ext a b;fin_cases a <;> fin_cases b <;> cases i <;> simp [rotor,unit,V.scale,repr,SpinAxis.pairMat,q.1,q.2]
theorem period (i:Axis)(e:Ports)(U:SU2):pulse i e (8*Real.pi) U=U:=by
 have A:sign (R:=ℝ) e.1=1 ∨ sign (R:=ℝ) e.1= -1 ∨ sign (R:=ℝ) e.1=0:=by cases e.1 <;> simp [sign]
 have B:-sign (R:=ℝ) e.2=1 ∨ -sign (R:=ℝ) e.2= -1 ∨ -sign (R:=ℝ) e.2=0:=by cases e.2 <;> simp [sign]
 simp [pulse,turn_full _ _ A,turn_full _ _ B]
private theorem cs (w:ℝ):HasDerivAt (fun t:ℝ=>Real.cos (w*t/4)) 0 0:=by
 have d:=((hasDerivAt_id (0:ℝ)).const_mul w).div_const 4
 simpa [Function.comp_def] using (Real.hasDerivAt_cos (w*0/4)).comp 0 d
private theorem sn (w:ℝ):HasDerivAt (fun t:ℝ=>Real.sin (w*t/4)) (w/4) 0:=by
 have d:=((hasDerivAt_id (0:ℝ)).const_mul w).div_const 4
 simpa [Function.comp_def] using (Real.hasDerivAt_sin (w*0/4)).comp 0 d
theorem actual_derivative (i:Axis)(e:Ports)(U:SU2)(j:Slot):
 HasDerivAt (fun t:ℝ=>coord (code (pulse i e t U)) j)
  ((1/4:ℝ)*use (edge i e) (coord (code U)) j) 0:=by
 let a:ℝ:=sign e.1;let b:ℝ:= -sign e.2;let p:=code U
 let cs' (c t:ℝ):=Real.cos (c*t/4);let sn' (c t:ℝ):=Real.sin (c*t/4)
 have obs:(fun t:ℝ=>coord (code (pulse i e t U)) j)=fun t=>
  cs' a t*cs' b t*coord p j+sn' a t*cs' b t*coord ((unit i).prod p) j+
  cs' a t*sn' b t*coord (p.prod (unit i)) j+sn' a t*sn' b t*coord (((unit i).prod p).prod (unit i)) j:=by
   funext t;unfold pulse turn;rw [code_mul,code_mul,fromUnit_code,fromUnit_code];exact four_channels i _ _ _ _ _ _
 rw [obs]
 have H:=(((((cs a).mul (cs b)).mul_const (coord p j)).add
   (((sn a).mul (cs b)).mul_const (coord ((unit i).prod p) j))).add
   (((cs a).mul (sn b)).mul_const (coord (p.prod (unit i)) j))).add
   (((sn a).mul (sn b)).mul_const (coord (((unit i).prod p).prod (unit i)) j))
 convert H using 1 <;> dsimp only [cs',sn'] <;> simp [edge,actual,p,a,b] <;> ring
theorem actual_tensor {P:Type}(i:Axis)(g:P→Ports)(U:P→SU2)(reads:List P)(z:Index reads):
 HasDerivAt (fun t:ℝ=>readTensor (fun p=>code (pulse i (g p) t (U p))) reads z)
  ((1/4:ℝ)*rawFlux g reads i (readTensor (fun p=>code (U p)) reads) z) 0:=by
 induction reads with
 | nil=>simpa [readTensor,rawFlux,T] using hasDerivAt_const (0:ℝ) (1:ℝ)
 | cons p ps ih=>
  rcases z with ⟨j,z⟩;have h:=(actual_derivative i (g p) (U p) j).mul (ih z)
  convert h using 1
  change _=_
  dsimp only [readTensor,rawFlux,T];rw [T_scale]
  simp only [pulse_zero];dsimp only [edge,use];ring
theorem herm_normalization:16*((-Complex.I/4)*(-Complex.I/4))= -1:=by
 norm_num [Complex.I_mul_I];ring_nf;simp [Complex.I_sq]
#print axioms actual_derivative
#print axioms period
end LQG.Kinematics.KS.Matrices
