import LQG.Canonical.ClockCurlDatum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
/-! A necessary *spatial* integrability condition for solving all three
momentum constraints with one scalar. At a zero of the gravitational
momentum covector, any nondegenerate clock momentum enforces dD=0.
The proof is local (equalities on a germ suffice), and uses equality of
actual mixed derivatives of φ. -/
namespace LQG.Canonical.ClockCurl
noncomputable section
open Filter Topology Vendor.Lightlike
set_option backward.isDefEq.respectTransparency false
def basis (i:Coord):V3:=Pi.single i 1
theorem partial_diff {φ:V3→ℝ} (hf:ContDiff ℝ 2 φ)(i:Coord)(x:V3):DifferentiableAt ℝ (pd i φ) x:=by
  have hf':Differentiable ℝ (fderiv ℝ φ):=(hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  exact (hf' x).clm_apply (differentiableAt_const (basis i))
theorem mixed {φ:V3→ℝ}(hf:ContDiff ℝ 2 φ)(x:V3)(i j:Coord):
    pd i (pd j φ) x=pd j (pd i φ) x:=by
  have df:DifferentiableAt ℝ (fderiv ℝ φ) x:=(hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) _
  have ee(i j:Coord):pd i (pd j φ) x=fderiv ℝ (fderiv ℝ φ) x (basis i) (basis j):=by
    unfold pd;rw [fderiv_clm_apply df (differentiableAt_const (Pi.single j (1:ℝ):V3))];simp [basis]
  rw [ee,ee];exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
theorem necessary {A:V3→Coord→ℝ}{φ π:V3→ℝ}{x:V3}
    (hφ:ContDiff ℝ 2 φ)(hπ:DifferentiableAt ℝ π x)(non:π x≠0)(z:∀i,A x i=0)
    (eq:∀ᶠ y in 𝓝 x,∀i,A y i+π y*pd i φ y=0)(i j:Coord):
    pd i (fun y=>A y j) x=pd j (fun y=>A y i) x:=by
  have gradzero(k:Coord):pd k φ x=0:=by
    have u:=eq.self_of_nhds k;rw [z,zero_add] at u;exact (mul_eq_zero.mp u).resolve_left non
  have derivative(i j:Coord):pd i (fun y=>A y j) x= -π x*pd i (pd j φ) x:=by
    have ae:(fun y=>A y j) =ᶠ[𝓝 x] (fun y=> -(π y*pd j φ y)):=by
      filter_upwards [eq] with y hy;linarith [hy j]
    change fderiv ℝ (fun y=>A y j) x (basis i)= -π x*(fderiv ℝ (pd j φ) x (basis i))
    rw [ae.fderiv_eq,fderiv_fun_neg,fderiv_fun_mul hπ (partial_diff hφ j x)]
    simp [gradzero]
  rw [derivative,derivative,mixed hφ x i j]
#print axioms mixed
#print axioms necessary
end
end LQG.Canonical.ClockCurl
