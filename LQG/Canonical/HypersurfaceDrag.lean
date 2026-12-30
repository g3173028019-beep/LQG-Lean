import LQG.Canonical.HypersurfaceBracket

/-! Tangential motion of the same immersion and the advection of its
generated normal. The only ingredient used to exchange two real spatial
derivatives is the C² Schwarz theorem. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def shiftVelocity (X:V3→V) (Y:V3→V3) (x:V3) := fderiv ℝ X x (Y x)
def perturb (X B:V3→V) (s:ℝ) (x:V3) := X x+s • B x

theorem transport_tangent {X B:V3→V} {x:V3} (hX:DifferentiableAt ℝ X x) (hB:DifferentiableAt ℝ B x)
    (s:ℝ) : fderiv ℝ (perturb X B s) x=fderiv ℝ X x+s • fderiv ℝ B x := by
  have h : DifferentiableAt ℝ (fun y=>s • B y) x := hB.const_smul s
  unfold perturb; rw [fderiv_fun_add hX h,fderiv_fun_const_smul hB s]

theorem transport_normal {X B:V3→V} {x:V3} (hX:DifferentiableAt ℝ X x) (hB:DifferentiableAt ℝ B x)
    (h:timeLike (tangents X x)) :
    HasDerivAt (fun s=>normalAt (perturb X B s) x)
      (fderiv ℝ normal (tangents X x) (tangents B x)) 0 := by
  let e:=tangents X x; let de:=tangents B x
  have d : HasDerivAt (fun s:ℝ=>e+s • de) de 0 := by
    simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) e).fun_add ((hasDerivAt_id' (0:ℝ)).smul_const de)
  have dz : DifferentiableAt ℝ normal (e+(0:ℝ) • de) := by simpa using normal_diff h
  have res:=dz.hasFDerivAt.comp_hasDerivAt (0:ℝ) d
  simp only [zero_smul,add_zero] at res
  have eqn (s:ℝ) : normalAt (perturb X B s) x=normal (e+s •de) := by
    apply congrArg normal; funext i
    change fderiv ℝ (perturb X B s) x (coordinate i)=_
    rw [transport_tangent hX hB]; rfl
  simp_rw [eqn]; exact res

theorem push_is_derivative (X:V3→V) (x b:V3) : push (tangents X x) b=fderiv ℝ X x b := by
  have id : ∑ i,b i • coordinate i=b := by
    funext i; simp [coordinate,Finset.sum_apply,Pi.single_apply]
  calc
    _=fderiv ℝ X x (∑ i,b i • coordinate i) := by simp [push,tangents,map_sum]
    _=_ := by rw [id]

theorem shift_diff {X:V3→V} {Y:V3→V3} {x:V3} (hX:ContDiff ℝ 2 X) (hy:DifferentiableAt ℝ Y x) :
    DifferentiableAt ℝ (shiftVelocity X Y) x :=
  ((hX.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x).clm_apply hy

theorem shift_jet {X:V3→V} {Y:V3→V3} {x:V3} (hX:ContDiff ℝ 2 X) (hy:DifferentiableAt ℝ Y x) (w:V3) :
    fderiv ℝ (shiftVelocity X Y) x w =
      fderiv ℝ (fderiv ℝ X) x w (Y x)+fderiv ℝ X x (fderiv ℝ Y x w) := by
  unfold shiftVelocity
  rw [fderiv_clm_apply ((hX.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x) hy]
  simp [add_comm]

theorem mov_frame {X:V3→V} {Y:V3→V3} {x:V3} (hX:ContDiff ℝ 2 X) (hy:DifferentiableAt ℝ Y x) (i:Coord) :
    tangents (shiftVelocity X Y) x i =
      (fderiv ℝ (tangents X) x (Y x)) i +
        push (tangents X x) (fderiv ℝ Y x (coordinate i)) := by
  rw [push_is_derivative]; change fderiv ℝ (shiftVelocity X Y) x (coordinate i)=_
  rw [shift_jet hX hy]; congr 1
  have hi:=fderiv_apply (tangent_diff hX x) i
  apply_fun (fun D=>D (Y x)) at hi
  have folded : (fun y=>tangents X y i)=(fun y=>fderiv ℝ X y (coordinate i)):=rfl
  rw [folded,fderiv_clm_apply ((hX.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x)
    (differentiableAt_const (coordinate i))] at hi
  change fderiv ℝ (fderiv ℝ X) x (coordinate i) (Y x)=_
  rw [hX.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp) (coordinate i) (Y x)]
  simpa using hi

theorem advected_normal {X:V3→V} {Y:V3→V3} {x:V3} (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hy:DifferentiableAt ℝ Y x) :
    HasDerivAt (fun s=>normalAt (perturb X (shiftVelocity X Y) s) x)
      (fderiv ℝ (normalAt X) x (Y x)) 0 := by
  apply (transport_normal (hX.differentiable (by norm_num) x) (shift_diff hX hy) h).congr_deriv
  rw [show normalAt X=normal∘tangents X from rfl,fderiv_comp x (normal_diff h) (tangent_diff hX x)]
  change fderiv ℝ normal (tangents X x) _= fderiv ℝ normal (tangents X x) _
  rw [normal_gradient h,normal_gradient h]; congr 1; funext i
  rw [mov_frame hX hy i,eta_add_r,pair_normal,add_zero]; rfl

#print axioms advected_normal
end
end LQG.Canonical.Hypersurface
