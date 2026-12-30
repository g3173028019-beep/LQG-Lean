import LQG.Continuum.IntegratedFrameRephasing
import LQG.Continuum.ThinVortex
/-! Periodic flat one-form center transformation on a true 4d lattice.
It can intersect the chosen noncontractible Wilson loop once but pierces
any elementary plaquette in 0 or 2 sides. Central factors commute with all
unbounded, noncompact Phi corner matrices, not only with a zero-boost trace. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace LQG.Continuum.HanPolar
open CubeStar LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Magnetic
abbrev NBox (l:ℕ):=Torus (l+1)
def marked {l:ℕ}(a:Axis)(v:NBox l)(i:Axis):Bool:=decide (i=a ∧ v a=0)
def centerTag (b:Bool):SU2:=if b then Lightlike.SU2.negOne else 1
def parity (n:ℕ)(b:Bool):ℂ:=if b then (-1)^n else 1
def sheet {l:ℕ}(a:Axis):Links (NBox l):=fun e=>centerTag (marked a e.1 e.2)
theorem parity_squares (n:ℕ)(b:Bool):parity n b*parity n b=1:=by
  cases b <;> simp only [parity,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [←mul_pow];norm_num
theorem center_inv (b:Bool):(centerTag b)⁻¹=centerTag b:=by
  cases b
  · simp [centerTag]
  · apply inv_eq_of_mul_eq_one_left
    simpa [centerTag,pow_two] using LQG.Continuum.Cube.neg_square
theorem D_tag (n:ℕ)(b:Bool):Spin.D n (centerTag b)=parity n b • (1:Matrix (MagIx n) (MagIx n) ℂ):=by
  cases b
  · simp [centerTag,D_one,parity]
  · exact Lightlike.SU2.spinMat_negOne (n:=n)
theorem tag_fwd (n:ℕ)(b:Bool)(U:SU2):Spin.D n (centerTag b*U)=parity n b •Spin.D n U:=by
  rw [Spin.Dmul,D_tag,Matrix.smul_mul,one_mul]
theorem tag_bwd (n:ℕ)(b:Bool)(U:SU2):Spin.D n (centerTag b*U)⁻¹=parity n b •Spin.D n U⁻¹:=by
  rw [_root_.mul_inv_rev,center_inv,Spin.Dmul,D_tag,Matrix.mul_smul,mul_one]
theorem crossing {l:ℕ}(a:Axis)(v:NBox l){i j:Axis}(h:i≠j):
 marked a (v+step (l+1) j) i=marked a v i:=by
  by_cases hi:i=a
  · subst i;simp [marked,step,Pi.add_apply,h]
  · simp [marked,hi]
theorem axes_differ (d:Plane):firstAxis d≠secondAxis d:=by fin_cases d <;> decide
def charges {l:ℕ}(a:Axis)(v:NBox l)(d:Plane)(n:ℕ):Fin 4→ℂ:=
 ![parity n (marked a v (firstAxis d)),parity n (marked a v (secondAxis d)),
   parity n (marked a v (firstAxis d)),parity n (marked a v (secondAxis d))]
theorem seam_brot {l:ℕ}(a:Axis)(v:NBox l)(d:Plane)(n:ℕ)(U:Links (NBox l))(k:Fin 4):
 Spin.D n (brot (step (l+1)) v d k (sheet a*U))=charges a v d n k •Spin.D n (brot (step (l+1)) v d k U):=by
  fin_cases k <;> simp [brot,charges,sheet,Pi.mul_apply,tag_fwd,center_inv,Spin.Dmul,D_tag,Matrix.smul_mul,Matrix.mul_smul,crossing a v (axes_differ d),crossing a v (axes_differ d).symm]
theorem seam_word {l:ℕ}(a:Axis)(v:NBox l)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld (NBox l))(U:Links (NBox l)):
 ringWord (spinFactor (step (l+1)) g n v d X (sheet a*U))=ringWord (spinFactor (step (l+1)) g n v d X U):=by
  have E(k:Fin 4):spinFactor (step (l+1)) g n v d X (sheet a*U) k=charges a v d n k •spinFactor (step (l+1)) g n v d X U k:=by
    simp only [spinFactor,seam_brot,Matrix.mul_smul]
  simp only [ringWord,E,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  let x:=parity n (marked a v (firstAxis d));let y:=parity n (marked a v (secondAxis d))
  have z:y*x*y*x=1:=by calc _=(x*x)*(y*y):=by ring
                             _=_:=by rw [parity_squares,parity_squares,mul_one]
  change (y*x*y*x) • (ringWord (spinFactor (step (l+1)) g n v d X U))=_;rw [z,one_smul];rfl
theorem seam_invariance {l:ℕ}(a:Axis)(A:ℕ)(lam g:ℝ)(Y:BField (NBox l))(U:Links (NBox l)):
 model (step (l+1)) A lam g (Y,sheet a*U)=model (step (l+1)) A lam g (Y,U):=by
  simp only [←original_global,microModel,microFace,seam_word]
#print axioms seam_word
#print axioms seam_invariance
end LQG.Continuum.HanPolar
