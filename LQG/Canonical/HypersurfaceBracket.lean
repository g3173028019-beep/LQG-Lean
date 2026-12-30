import LQG.Canonical.HypersurfaceEmbedding

/-! The geometric normal-normal hypersurface commutator on arbitrary
regular spacelike immersions in flat 3+1 spacetime. Our ordering is
D(V_N)[V_M]−D(V_M)[V_N]. The field-dependent inverse induced metric
is derived directly by moving X, not a Dirac-algebra axiom.
C. Teitelboim, Ann. Phys. 79 (1973), 542–557,
doi:10.1016/0003-4916(73)90096-1. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def normalBracket (X:V3→V) (N M:V3→ℝ) (x:V3) : V :=
  deriv (fun s=>velocity (move X M s) N x) 0 -
    deriv (fun s=>velocity (move X N s) M x) 0

def beta (N M:V3→ℝ) (x:V3) : V3 := N x • gradient M x - M x • gradient N x

theorem normal_bracket {X:V3→V} (N M:V3→ℝ) (x:V3) (hX:ContDiff ℝ 2 X)
    (h:timeLike (tangents X x)) (hN:DifferentiableAt ℝ N x) (hM:DifferentiableAt ℝ M x) :
    normalBracket X N M x =
      push (tangents X x) ((metric (tangents X x))⁻¹ *ᵥ beta N M x) := by
  have d (P Q:V3→ℝ) (hq:DifferentiableAt ℝ Q x) :
      deriv (fun s=>velocity (move X Q s) P x) 0=
        P x • liftCovector (tangents X x) (gradient Q x) :=
    ((moved_normal_jet hX h hq).const_smul (P x)).deriv
  change normalBracket X N M x=liftCovector (tangents X x) (beta N M x)
  rw [normalBracket,d N M hM,d M N hN]
  apply separate h
  · rw [eta_sub_r,Samuel.eta_smul_r,Samuel.eta_smul_r]
    simp [liftCovector,pair_normal]
  · intro i
    rw [eta_sub_r,Samuel.eta_smul_r,Samuel.eta_smul_r,dual_pair h,dual_pair h,dual_pair h]
    rfl

#print axioms normal_bracket
end
end LQG.Canonical.Hypersurface
