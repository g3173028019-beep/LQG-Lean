import LQG.Canonical.RadialFirstVariation

/-! Actual integrated first variations, including the endpoint momentum
conjugate to the radial derivative. No postulated functional gradients. -/
namespace LQG.Canonical.Sphere
noncomputable section
open Set Filter Topology MeasureTheory
variable (d:Radial) (N:Fld) (y:Variation)
theorem material_jet (x:ℝ):
    HasDerivAt (fun s=>integrand d N y s x) (variationJet d N y x) 0:=by
  have expd (c:ℝ):HasDerivAt (fun s:ℝ=>Real.exp (s*c)) c 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const c).exp)
  have ha:= (expd (y.h x)).const_mul (d.A x)
  have hb:= (expd (y.v x)).const_mul (d.B x)
  have hk:=((hasDerivAt_id' (0:ℝ)).mul_const (y.z x)).const_add (d.K x)
  have hp:=((hasDerivAt_id' (0:ℝ)).mul_const (y.q x)).const_add (d.P x)
  have hu:=((((hasDerivAt_id' (0:ℝ)).mul_const (d.A x)).mul_const (y.h.dx x)).const_add (d.A.dx x)).mul (expd (y.h x))
  have h0a:(fun s=>aPath d y s x) 0≠0:=by simpa [aPath] using (d.aPos x).ne'
  have h0b:(fun s=>bPath d y s x) 0≠0:=by simpa [bPath] using (d.bPos x).ne'
  have ff:HasDerivAt d.f.val (d.f.dx (d.K x)) ((fun s=>kPath d y s x) 0):=by
    simpa [kPath] using d.f.hd (d.K x)
  have gg:HasDerivAt d.g.val (d.g.dx (d.K x)) ((fun s=>kPath d y s x) 0):=by
    simpa [kPath] using d.g.hd (d.K x)
  have h:=jet (a:=fun s=>aPath d y s x) (b:=fun s=>bPath d y s x) (k:=fun s=>kPath d y s x)
    (p:=fun s=>pPath d y s x) (u:=fun s=>uPath d y s x) (N x) (N.dx x) ff gg ha hb hk hp hu h0a h0b
  simpa [integrand,variationJet,aPath,bPath,uPath,pPath,kPath,deltaU,deltaA,deltaB,
    Function.comp_apply,add_comm (d.A.dx x*y.h x)] using h
def weak (x:ℝ):ℝ:=
  eulerA (N x) (N.dx x) (N.dx.dx x) (d.A x) (d.B x) (d.A.dx x) (d.A.dx.dx x) (d.B.dx x)
    (d.f (d.K x))*deltaA d y x+
  jacB (N x) (N.dx x) (d.A x) (d.B x) (d.A.dx x) (d.f (d.K x))*deltaB d y x+
  jacK (N x) (d.A x) (d.B x) (d.P x) (d.f.dx (d.K x)) (d.g.dx (d.K x))*y.z x+
  jacP (N x) (d.g (d.K x))*y.q x
def boundary (x:ℝ):ℝ:=jacU (N x) (N.dx x) (d.A x) (d.B x) (d.A.dx x)*deltaA d y x
theorem boundary_jet (x:ℝ):HasDerivAt (boundary d N y) (variationJet d N y x-weak d N y x) x:=by
  have hj:=jacU_derivative (N.hd x) (N.dx.hd x) (d.A.hd x) (d.B.hd x) (d.A.dx.hd x) rfl rfl (d.bPos x).ne'
  have h:=hj.mul ((d.A.hd x).mul (y.h.hd x))
  apply HasDerivAt.congr_deriv h
  unfold variationJet weak eulerA deltaA deltaU
  simp only [Pi.mul_apply];ring
theorem weak_variation (lo hi:ℝ)
    (iw:IntervalIntegrable (weak d N y) volume lo hi)
    (ij:IntervalIntegrable (variationJet d N y) volume lo hi):
    HasDerivAt (action d N y lo hi)
      (-1/2*((∫x in lo..hi,weak d N y x)+boundary d N y hi-boundary d N y lo)) 0:=by
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>boundary_jet d N y x) (ij.sub iw)
  rw [intervalIntegral.integral_sub ij iw] at I
  apply HasDerivAt.congr_deriv (integrated_jet d N y lo hi (material_jet d N y))
  linarith
#print axioms material_jet
#print axioms weak_variation
end
end LQG.Canonical.Sphere
