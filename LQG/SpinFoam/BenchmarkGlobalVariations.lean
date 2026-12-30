import LQG.SpinFoam.MatchedPhysicalWedge
import LQG.SpinFoam.BenchmarkHessianCertificate

/-! The 24 gauge-fixed relative group coordinates are shared across all
ten wedges, not just at stationary values but along the actual global
perturbation. The resulting 44-real-direction physical null test excludes
every nonzero direction for the positive-Regge benchmark. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Finset Benchmark Laplace
open scoped Matrix BigOperators ComplexConjugate
noncomputable section

def MatrixMatch.swap{F G:ℝ→Mat2}(m:MatrixMatch F G):MatrixMatch G F:=
 ⟨m.same.symm,m.velocity,m.right,m.left,m.rs,m.ls⟩
def atlas(e:Face):WedgeAtlas:=
  ⟨frames e.1.1*unitAxes (wedge e).xi (wedge e).ux,(wedge e).xi,(wedge e).eta,(wedge e).ux,(wedge e).uy,
   1,localS e,one_ne_zero,localS_not_zero e⟩

theorem target_diagonal(e:Face):
  (unitAxes (wedge e).xi (wedge e).ux)⁻¹*((frames e.1.1)⁻¹*frames e.1.2)*unitAxes (antipode (wedge e).eta) ((sizeSq_antipode _).trans (wedge e).uy)=Laplace.diagonal (edgeS e) (edgeS_not_zero e):=by
    have h:=Classical.choose_spec (singular_pair (wedge e).nz (wedge e).ux (wedge e).uy (wedge e).saturates (wedge e).critical)
    exact diagonal_for_pair _ (wedge e).ux ((sizeSq_antipode _).trans (wedge e).uy) (edgeS_not_zero e) h.2.1 h.2.2

def match_left(e:Face)(V:Mat2)(tr:V.trace=0):MatrixMatch ((atlas e).leftM V) (commonMatrix (frames e.1.1) V):=
   (node_match (frames e.1.1) (atlas e).P (wedge e).ux one_ne_zero V tr (zero_source _ _ _ _)).swap
def match_right(e:Face)(V:Mat2)(tr:V.trace=0):MatrixMatch ((atlas e).rightM V) (commonMatrix (frames e.1.2) V):=
   (node_match (frames e.1.2) (atlas e).P ((sizeSq_antipode _).trans (wedge e).uy) (localS_not_zero e) V tr (zero_target (wedge e).ux (wedge e).uy (edgeS_not_zero e) (target_diagonal e) _)).swap

/-- Multiplying the node by this determinant-one curve gives the matrix
used by all neighboring faces, with identically fixed node zero if V₀=0. -/
def globalFrame(X:Frame)(V:Mat2)(t:ℝ):Frame:=frame 1 one_ne_zero (readJet V) t*X
theorem global_matrix(X:Frame)(V:Mat2)(t:ℝ):(globalFrame X V t).valᴴ=commonMatrix X V t:=by
  change ((raw 1 (readJet V) t)ᴴ*X.val)ᴴ=X.valᴴ*raw 1 (readJet V) t;rw [conjTranspose_mul,conjTranspose_conjTranspose]

def physicalAtten (V:Tet→Mat2)(w:Face→ℂ)(e:Face):ℝ:=deriv (deriv (fun t=>
  fieldReal (spins e) (wedge e).xi (wedge e).eta (endPath (commonMatrix (frames e.1.1) (V e.1.1))
      (commonMatrix (frames e.1.2) (V e.1.2)) (cutRay (atlas e).P (w e)) t))) 0
def physicalMixed(γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(e:Face)(η:ℂ):ℝ:=deriv
  (physicalTest (fieldK (spins e) (γ*((spins e:ℝ)/2)) (wedge e).xi (wedge e).eta)
    (commonMatrix (frames e.1.1) (V e.1.1)) (commonMatrix (frames e.1.2) (V e.1.2)) (atlas e).P (w e) η) 0

theorem attenuation_row(V:Tet→Mat2)(w:Face→ℂ)(e:Face)(tr:∀i,(V i).trace=0):physicalAtten V w e=atten V w e:=by
  rw [physicalAtten,←lead_succ e]
  exact (atlas e).compare_curvature _ _ _ _ (match_left e _ (tr _)) (match_right e _ (tr _))
theorem imaginary_row(γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(e:Face)(η:ℂ)(tr:∀i,(V i).trace=0):physicalMixed γ V w e η=mixed γ V w e η:=by
  have H:=(atlas e).compare_mixed (lead e+1) (γ*((spins e:ℝ)/2)) (V e.1.1) (V e.1.2) (w e) η (match_left e _ (tr e.1.1)) (match_right e _ (tr e.1.2))
  unfold physicalMixed mixed
  simpa only [lead_succ e] using! H

theorem global_tangent_kernel(γ:ℝ)(V:Tet→Mat2)(w:Face→ℂ)(fix:V 0=0)(tr:∀i,(V i).trace=0)
  (sum:(∑e,physicalAtten V w e)=0)(mixedRows:∀e,physicalMixed γ V w e 1=0 ∧ physicalMixed γ V w e I=0):V=0 ∧ w=0:=by
  simp only [fun e=>attenuation_row V w e tr] at sum
  exact vertex_null_certificate γ V w fix tr sum (fun e=>by simpa only [imaginary_row γ V w e _ tr] using mixedRows e)

#print axioms global_matrix
#print axioms attenuation_row
#print axioms imaginary_row
#print axioms global_tangent_kernel
end
end LQG.SpinFoam.GroupHessian
