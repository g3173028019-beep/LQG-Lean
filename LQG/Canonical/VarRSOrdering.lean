import LQG.Canonical.VarGaussVolume

/-! Explicit distinction between graph-projective RS (sum of |q| inside
the root) and the alternative sum of roots. On a four-valent Gauss
grasp eigenstate all four |q| eigenvalues coincide. With the same
per-triple normalization the two vertex volume eigenvalues differ
exactly by 2; both are unchanged by conical re-embedding. -/
namespace LQG.Canonical.VarTetra.Realized.Order
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.FourGaussGrasp
open LQG.Geometry.FluxTetrahedron
open scoped MatrixOrder ComplexOrder
def single (κ:ℝ) (n:E→ℕ) (t:Triple E):=cfc (shape κ) (grasp (geomLegs n) t)
def outside (κ:ℝ) (n:E→ℕ):=single κ n (0,1,2)+single κ n (0,1,3)+single κ n (0,2,3)+single κ n (1,2,3)
theorem one_root (κ:ℝ) (n:E→ℕ) (t:Triple E) (ht:distinct t) (w:SpinBasis n→ℂ) (r:ℝ)
    (hg:grasp (geomLegs n) t*ᵥw=(r:ℂ) •w):
    single κ n t*ᵥw=(shape κ r:ℂ) •w:=by
  have hh: (grasp (geomLegs n) t).IsHermitian:=grasp_hermitian _ _ ht (legs_herm n) (legs_commute n)
  unfold single;rw [hh.cfc_eq]
  exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hh _ w _ hg
theorem ordering (κ:ℝ) (n:E→ℕ) (w:SpinBasis n→ℂ) (r:ℝ)
    (hv:gauss (geomLegs n) w) (he:g012 n*ᵥw=(r:ℂ) •w):
    outside κ n*ᵥw=(2:ℂ) •(RSvolume κ n*ᵥw):=by
  obtain ⟨a,b,c⟩:=actual_four_relations n w hv
  change grasp (geomLegs n) (0,1,2)*ᵥw=(r:ℂ) •w at he
  rw [he] at a b c
  have aa:grasp (geomLegs n) (0,1,3)*ᵥw=((-r:ℝ):ℂ) •w:=by simpa using a
  have cc:grasp (geomLegs n) (1,2,3)*ᵥw=((-r:ℝ):ℂ) •w:=by simpa using c
  simp only [outside,add_mulVec,one_root κ n _ (by unfold distinct;decide) w r he,
    one_root κ n _ (by unfold distinct;decide) w (-r) aa,
    one_root κ n _ (by unfold distinct;decide) w r b,
    one_root κ n _ (by unfold distinct;decide) w (-r) cc,
    RS_four_eigen κ n w r hv he,shape,abs_neg,←add_smul,smul_smul]
  congr 1
  have s:Real.sqrt (κ^3*(4*|r|)/8)=2*Real.sqrt (κ^3*|r|/8):=by
    rw [show κ^3*(4*|r|)/8=4*(κ^3*|r|/8) by ring,Real.sqrt_mul (by norm_num: (0:ℝ)≤4)]
    norm_num
  rw [s];push_cast;ring
#print axioms ordering
end
end LQG.Canonical.VarTetra.Realized.Order
