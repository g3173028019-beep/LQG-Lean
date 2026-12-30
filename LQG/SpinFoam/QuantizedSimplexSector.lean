import LQG.SpinFoam.GramReggePackets
import LQG.SpinFoam.FixedStationary
/-! Construct an admissible Regge sector from five actual future timelike
unit normals, their signed volume closure and quantized face areas. The
only added tests are node parity and positivity of the anchored three-normal
Gram determinants; no frame, spinor or critical point is an input. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set Finset GroupHessian Benchmark SpinLift
noncomputable section
variable (P:NormalGeometry)
def geoGram (i j:Fin 4):ℝ:=triangleGram (-mink (P.normal 0) (P.normal i.succ)) (-mink (P.normal 0) (P.normal j.succ)) (-mink (P.normal i.succ) (P.normal j.succ))
def normalAngle(e:Face):ℝ:=Real.log (P.ratio e)
def normalAction:ℝ:=∑e:Face,((P.twoSpin e:ℝ)/2)*normalAngle P e
theorem normalsPositive(e:Face):0<P.twoSpin e:=by
  have z:=P.spin_sine e
  have nz:P.orientation e*P.sine e≠0:=mul_ne_zero (P.orientation_ne e) (P.sine_ne e)
  by_contra! bad;have n:P.twoSpin e=0:=Nat.eq_zero_of_le_zero bad
  rw [n,Nat.cast_zero,zero_div] at z;exact nz z
lemma read_hermitian (v:Four):readNormal (hermitianFour v)=v:=by
  rcases v with ⟨t,x,y,z⟩;ext <;>simp [readNormal,hermitianFour,Complex.mul_re,Complex.mul_im] <;>ring
lemma spin_normal(a:Tet):normalAt (P.spinFrame a)=P.normal a:=by
  rw [normalAt,P.spinFrameGram,read_hermitian]
lemma spin_triangle(i j:Fin 4):rapidityGram P.spinFrame i j=geoGram P i j:=by
  simp only [rapidityGram,cosh_is_gram,spin_normal,geoGram]
variable {P} (R:NormalGeometry.GeometricDatum P)
def gaugeSource:=gaugeData (R.D.frame 0)⁻¹ R.D
lemma normal_log(e:Face):logRatio (gaugeSource R) e=normalAngle P e:=by
  rw [gaugeSource,gauge_log];unfold logRatio normalAngle;rw [R.ratio]
lemma angle_cosh_sinh(e:Face):Real.cosh (normalAngle P e)=P.cosine e ∧ Real.sinh (normalAngle P e)=P.sine e:=by
  obtain ⟨R⟩:=P.resolved
  have h:=NormalGeometry.geometric_log R e
  have l:logRatio R.D e=normalAngle P e:=by unfold logRatio normalAngle;rw [R.ratio]
  rw [l] at h;exact h.symm
lemma gaugeGram(i j:Fin 4):rapidityGram (gaugeSource R).frame i j=geoGram P i j:=by
  unfold rapidityGram;change triangleGram (coshBetween (_*_) (_*_)) (coshBetween (_*_) (_*_)) (coshBetween (_*_) (_*_))=_
  rw [gauge_cosh,gauge_cosh,gauge_cosh,R.frame];exact spin_triangle P i j
abbrev NodeParity(P:NormalGeometry):Prop:=∀a,Even (degree P.twoSpin a)
abbrev StrictGram(P:NormalGeometry):Prop:=∀i j:Fin 4,i≠j→0<geoGram P i j
attribute [local irreducible] rapidityGram
def normalSector (γ:ℝ)(h:NodeParity P)(g:StrictGram P):GramSector γ:=by
  refine ⟨gaugeSource R,?_,?_,?_,?_,?_⟩
  · exact inv_mul_cancel _
  · intro e;change 0<R.D.twoSpin e;rw [R.spin];exact normalsPositive P e
  · intro a;change Even (degree R.D.twoSpin a);rw [R.spin];exact h a
  · exact gauge_solution _ _ _ (NormalGeometry.solution R γ)
  · intro i j n;rw [gaugeGram];exact g i j n
#print axioms angle_cosh_sinh
#print axioms gaugeGram
#print axioms normalSector
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
