import LQG.Continuum.HanMagneticReality
import LQG.Continuum.HanExactGaugeLaw
/-! For every finite cutoff and every actual noncompact configuration Han's
normalized full Boltzmann amplitude is pointwise real, as is the effective
compact weight after boost integration. This is not a positivity result. -/
noncomputable section
open Complex Matrix Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial LQG.Kinematics.Graph
variable {V:Type*}[AddCommGroup V]
theorem actual_read_real (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld V)(U:Links V):
 conj (readSpin δ v d n g X U)=readSpin δ v d n g X U:=by
  have P(k:Fin 4):realStructure (spinFactor δ g n v d X U k):=
    multiply_structure (phi_real_structure ..) (compact_structure ..)
  have q:=closed_trace_real (multiply_structure (P 0) (multiply_structure (P 1) (multiply_structure (P 2) (P 3))))
  simp only [readSpin,ringWord,map_div₀,map_add,map_natCast,map_one,q]
theorem actual_face_real (δ:Axis→V)(v:V)(d:Plane)(A:ℕ)(l g:ℝ)(X:Fld V)(U:Links V):
 conj (microFace δ A l g v d X U)=microFace δ A l g v d X U:=by
  change conj (observe A l (fun i=>readSpin δ v d (i.val+1) g X U))=_
  unfold observe;simp only [map_div₀,map_sum,map_mul,map_prod,map_pow,conj_ofReal,actual_read_real]
  rfl
variable [Fintype V]
theorem configuration_real (δ:Axis→V)(A:ℕ)(l g:ℝ)(X:Fld V)(U:Links V):
 conj (microModel δ A l g X U)=microModel δ A l g X U:=by
  unfold microModel;simp only [map_prod,actual_face_real]
theorem polar_real (δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V)(U:Links V):
 conj (model δ A l g (Y,U))=model δ A l g (Y,U):=by
  simp only [←original_global,configuration_real]
theorem effective_real (δ:Axis→V)(A:ℕ)(l g:ℝ)(U:Links V):
 conj (effectiveWeight δ A l g U)=effectiveWeight δ A l g U:=by
  unfold effectiveWeight;rw [←integral_conj];simp_rw [polar_real]
#print axioms actual_read_real
#print axioms effective_real
end LQG.Continuum.HanPolar

