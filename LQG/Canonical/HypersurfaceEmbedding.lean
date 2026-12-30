import LQG.Canonical.HypersurfaceNormalVariation

/-! Move the actual immersion X_s=X+sNn_X, recompute its tangent fields
by spatial Frechet differentiation and its normal by the Lorentzian Hodge
formula, then differentiate that normal in s. No variation formula for n
or for the tangent basis is postulated. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def coordinate (a:Coord) : V3 := Pi.single a 1
def tangents (X:V3→V) (x:V3) (a:Coord) : V := fderiv ℝ X x (coordinate a)
def normalAt (X:V3→V) (x:V3) := normal (tangents X x)
def velocity (X:V3→V) (N:V3→ℝ) (x:V3) := N x • normalAt X x
def move (X:V3→V) (N:V3→ℝ) (s:ℝ) (x:V3) := X x+s • velocity X N x
def gradient (N:V3→ℝ) (x:V3) (a:Coord) := fderiv ℝ N x (coordinate a)

theorem tangent_diff {X:V3→V} (hX:ContDiff ℝ 2 X) : Differentiable ℝ (tangents X) := by
  apply differentiable_pi.mpr; intro a
  exact ((hX.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).clm_apply
    (differentiable_const (coordinate a))

theorem normalAt_diff {X:V3→V} {x:V3} (hX:ContDiff ℝ 2 X) (h:timeLike (tangents X x)) :
    DifferentiableAt ℝ (normalAt X) x := (normal_diff h).comp x (tangent_diff hX x)

theorem normalAt_jet {X:V3→V} {x:V3} (hX:ContDiff ℝ 2 X) (h:timeLike (tangents X x)) (a:Coord) :
    eta (normalAt X x) (fderiv ℝ (normalAt X) x (coordinate a))=0 := by
  rw [show normalAt X=normal ∘ tangents X from rfl,fderiv_comp x (normal_diff h) (tangent_diff hX x)]
  change eta (normal (tangents X x)) (fderiv ℝ normal (tangents X x)
    ((fderiv ℝ (tangents X) x) (coordinate a)))=0
  rw [normal_gradient h,liftCovector,pair_normal]

theorem velocity_diff {X:V3→V} {N:V3→ℝ} {x:V3} (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hN:DifferentiableAt ℝ N x) :
    DifferentiableAt ℝ (velocity X N) x := hN.smul (normalAt_diff hX h)

theorem moved_tangents {X:V3→V} {N:V3→ℝ} {x:V3} (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hN:DifferentiableAt ℝ N x) (s:ℝ) :
    tangents (move X N s) x=tangents X x+s • tangents (velocity X N) x := by
  funext i
  unfold tangents move
  have hs : DifferentiableAt ℝ (fun y=>s • velocity X N y) x := (velocity_diff hX h hN).const_smul s
  rw [fderiv_fun_add (hX.differentiable (by norm_num) x) hs,
      fderiv_fun_const_smul (velocity_diff hX h hN) s]
  rfl

theorem tangent_lapse {X:V3→V} {N:V3→ℝ} {x:V3} (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hN:DifferentiableAt ℝ N x) (i:Coord) :
    -eta (normalAt X x) (tangents (velocity X N) x i)=gradient N x i := by
  have d : tangents (velocity X N) x i = N x • fderiv ℝ (normalAt X) x (coordinate i) +
      gradient N x i • normalAt X x := by
    unfold tangents velocity gradient; rw [fderiv_fun_smul hN (normalAt_diff hX h)]; rfl
  rw [d,eta_add_r,Samuel.eta_smul_r,Samuel.eta_smul_r,normalAt_jet hX h,
    show eta (normalAt X x) (normalAt X x)= -1 from unit _ h]; ring

theorem moved_normal_jet {X:V3→V} {N:V3→ℝ} {x:V3} (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hN:DifferentiableAt ℝ N x) :
    HasDerivAt (fun s=>normalAt (move X N s) x)
      (liftCovector (tangents X x) (gradient N x)) 0 := by
  let e:=tangents X x
  let b:=tangents (velocity X N) x
  have dl : HasDerivAt (fun s:ℝ=>e+s • b) b 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) e).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const b)
  have dnorm : DifferentiableAt ℝ normal (e+(0:ℝ) • b) := by simpa using normal_diff h
  have line := dnorm.hasFDerivAt.comp_hasDerivAt (0:ℝ) dl
  simp only [zero_smul,add_zero] at line
  have df : fderiv ℝ normal e b =liftCovector e (gradient N x) := by
    rw [normal_gradient h]; congr 1; funext i; exact tangent_lapse hX h hN i
  have eqn (s:ℝ):normalAt (move X N s) x=normal (e+s • b):=
    congrArg normal (moved_tangents hX h hN s)
  simp_rw [eqn]; rw [←df]; exact line

#print axioms moved_normal_jet
end
end LQG.Canonical.Hypersurface
