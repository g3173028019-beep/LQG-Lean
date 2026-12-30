import LQG.Canonical.HypersurfaceDrag

/-! All three geometric 3+1 hypersurface-deformation brackets, from one
definition of normal and tangential embedding velocities, with the same
ordering throughout. These are embedding identities, not an unsupported
off-shell quantum Hamiltonian algebra. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def shiftBracket (X:V3→V) (Y Z:V3→V3) (x:V3) : V :=
  deriv (fun s=>shiftVelocity (perturb X (shiftVelocity X Z) s) Y x) 0-
    deriv (fun s=>shiftVelocity (perturb X (shiftVelocity X Y) s) Z x) 0
def mixedBracket (X:V3→V) (Y:V3→V3) (N:V3→ℝ) (x:V3) : V :=
  deriv (fun s=>shiftVelocity (perturb X (velocity X N) s) Y x) 0-
    deriv (fun s=>velocity (perturb X (shiftVelocity X Y) s) N x) 0

def lieShift (Y Z:V3→V3) (x:V3) := fderiv ℝ Z x (Y x)-fderiv ℝ Y x (Z x)

theorem transport_shift {X B:V3→V} {x:V3} (Y:V3→V3) (hX:DifferentiableAt ℝ X x) (hb:DifferentiableAt ℝ B x) :
    HasDerivAt (fun s=>shiftVelocity (perturb X B s) Y x) (fderiv ℝ B x (Y x)) 0 := by
  have h (s:ℝ) : shiftVelocity (perturb X B s) Y x=fderiv ℝ X x (Y x)+s • fderiv ℝ B x (Y x) :=
    by rw [shiftVelocity,transport_tangent hX hb];rfl
  simp_rw [h]
  simpa only [zero_add,one_smul] using (hasDerivAt_const (0:ℝ) (fderiv ℝ X x (Y x))).fun_add
    ((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ B x (Y x)))

theorem shift_bracket {X:V3→V} (Y Z:V3→V3) (x:V3) (hX:ContDiff ℝ 2 X)
    (hy:DifferentiableAt ℝ Y x) (hz:DifferentiableAt ℝ Z x) :
    shiftBracket X Y Z x=shiftVelocity X (lieShift Y Z) x := by
  have hx:=hX.differentiable (by norm_num) x
  rw [shiftBracket,(transport_shift Y hx (shift_diff hX hz)).deriv,(transport_shift Z hx (shift_diff hX hy)).deriv,
    shift_jet hX hz,shift_jet hX hy,hX.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp) (Y x) (Z x)]
  simp [shiftVelocity,lieShift,map_sub]

theorem mixed_bracket {X:V3→V} (Y:V3→V3) (N:V3→ℝ) (x:V3) (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hy:DifferentiableAt ℝ Y x) (hn:DifferentiableAt ℝ N x) :
    mixedBracket X Y N x = fderiv ℝ N x (Y x) • normalAt X x := by
  have a:=transport_shift Y (hX.differentiable (by norm_num) x) (velocity_diff hX h hn)
  have b : HasDerivAt (fun s=>velocity (perturb X (shiftVelocity X Y) s) N x)
    (N x • fderiv ℝ (normalAt X) x (Y x)) 0 := (advected_normal hX h hy).const_smul (N x)
  rw [mixedBracket,a.deriv,b.deriv]
  change fderiv ℝ (fun y=>N y • normalAt X y) x (Y x) - _ = _
  rw [fderiv_fun_smul hn (normalAt_diff hX h)]
  change N x • fderiv ℝ (normalAt X) x (Y x)+fderiv ℝ N x (Y x) • normalAt X x-_=_
  abel

#print axioms normal_bracket
#print axioms shift_bracket
#print axioms mixed_bracket
end
end LQG.Canonical.Hypersurface
