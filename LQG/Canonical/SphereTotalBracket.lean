import LQG.Canonical.RadialScalarFunctional
import LQG.Canonical.SphereSurfaceBracket

/-! Assemble the *full* phase-space bracket of gravitation plus the
ordinary scalar from three independent canonical pairs. Scalar
dependence on the triad is included, not assumed absent. Its two
independently differentiated contributions cancel between N and M. -/
namespace LQG.Canonical.Sphere.Matter
noncomputable section
open MeasureTheory Set
def metricA (a b P u V:ℝ):ℝ:=1/2*(-P^2/(a^2*b)+3*a^2*u^2/b+2*b*V)
def metricB (a b P u V:ℝ):ℝ:=1/2*(-P^2/(a*b^2)-a^3*u^2/b^2+2*a*V)
theorem metric_jet {A B:ℝ→ℝ} {t da db:ℝ} (n P u V:ℝ)
    (ha:HasDerivAt A da t) (hb:HasDerivAt B db t) (hA:A t≠0) (hB:B t≠0):
    HasDerivAt (fun z=>H n (A z) (B z) P u V)
      (n*metricA (A t) (B t) P u V*da+n*metricB (A t) (B t) P u V*db) t:=by
  have hp:=(hasDerivAt_const t (P^2)).div (ha.mul hb) (mul_ne_zero hA hB)
  have hu:=(((ha.pow 3).mul_const (u^2)).div hb hB)
  have hv:=(((ha.const_mul 2).mul hb).mul_const V)
  apply HasDerivAt.congr_deriv (((hp.add hu).add hv).const_mul (n/2))
  unfold metricA metricB;simp only [Pi.mul_apply,Pi.pow_apply];field_simp [hA,hB];ring
structure Gradient where
  A:ℝ
  B:ℝ
  P:ℝ
  K:ℝ
  Q:ℝ
  mom:ℝ
def pairing (v w:Gradient):ℝ:=v.P*w.A-v.A*w.P+v.K*w.B-v.B*w.K+v.Q*w.mom-v.mom*w.Q
def cgrad (d:Radial) (s:Scalar) (N:Fld) (x:ℝ):Gradient:=
  let a:=d.A x;let b:=d.B x;let p:=d.P x;let k:=d.K x;let u:=d.A.dx x
  let q:=s.phi x;let P:=s.pi x;let v:=s.phi.dx x;let V:=s.U q
  let n:=N x;let dn:=N.dx x
  ⟨-1/2*eulerA n dn (N.dx.dx x) a b u (d.A.dx.dx x) (d.B.dx x) (d.f k)+n*metricA a b P v V,
   -1/2*jacB n dn a b u (d.f k)+n*metricB a b P v V,-1/2*jacP n (d.g k),
   -1/2*jacK n a b p (d.f.dx k) (d.g.dx k),gradQ d s N x,gradP d s N x⟩
theorem total_pointwise (d:Radial) (s:Scalar) (N M:Fld) (x:ℝ):
    pairing (cgrad d s N x) (cgrad d s M x)=localPB d N M x+
      W N M x*(d.A x^2/d.B x^2)*(s.pi x*s.phi.dx x):=by
  have h:=scalar_bracket (N x) (N.dx x) (M x) (M.dx x) (d.A x) (d.B x) (s.pi x) (s.phi.dx x)
     (Aφd d s x) (s.U.dx (s.phi x)) (d.aPos _).ne' (d.bPos _).ne'
  unfold PB at h
  unfold pairing cgrad localPB poissonJet gradQ gradP W
  dsimp only
  rw [←h]
  unfold jacK jacP;ring
namespace Example
def scalar:Scalar:=⟨⟨id,contDiff_id⟩,⟨fun x=>-vv x,by unfold vv;fun_prop (disch:=intro x;positivity)⟩,
  ⟨fun _=>0,contDiff_const⟩⟩
theorem phi_deriv (x:ℝ):scalar.phi.dx x=1:=by simp [Fld.dx,scalar]
theorem physical_counterexample:
    (∀x,gravH x+matterH x=0 ∧ gravD x+matterD x=0) ∧
    (∫x in (0:ℝ)..1,pairing (cgrad data scalar N x) (cgrad data scalar M x))= -1/30:=by
  refine ⟨full_surface,?_⟩
  have cmp (x:ℝ):pairing (cgrad data scalar N x) (cgrad data scalar M x)=localPB data N M x+matterTerm x:=by
    rw [total_pointwise,actual_matter,phi_deriv]
    change localPB data N M x+W N M x*((1:ℝ)^2/1^2)*(-vv x*1)=_
    simp [matterD]
  simp_rw [cmp]
  exact surface_obstruction.2
#print axioms metric_jet
#print axioms total_pointwise
#print axioms physical_counterexample
end Example
end
end LQG.Canonical.Sphere.Matter
