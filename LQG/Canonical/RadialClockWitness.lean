import LQG.Canonical.StrongRadialClock
/-! One and the same real inhomogeneous off-shell field separates the
two algebras. For the compact-interval tests, the undeparametrized
ordinary gravitational bracket is 64/315, while the KG-clock bracket
of the true actions is zero. The original momentum density is 1/4,
not silently imposed as a constraint. -/
namespace LQG.Canonical.Sphere.Clock.Witness
noncomputable section
open MeasureTheory
def oneF:Fld:=⟨fun _=>1,contDiff_const⟩
def zeroF:Fld:=⟨fun _=>0,contDiff_const⟩
def kF:Fld:=⟨fun x=>x/4,by fun_prop⟩
def sqF:Fld:=⟨fun x=>x^2,by fun_prop⟩
def idF:Fld:=⟨id,contDiff_id⟩
def d:Radial:=⟨oneF,oneF,zeroF,kF,sqF,idF,fun _=>zero_lt_one,fun _=>zero_lt_one⟩
def N:Fld:=⟨fun x=>(1-x^2)^2,by fun_prop⟩
def M:Fld:=⟨fun x=>x*N x,by have h:=N.sm;exact contDiff_id.mul h⟩
theorem und (x:ℝ):oneF.dx x=0 ∧oneF.dx.dx x=0:=by simp [Fld.dx,oneF]
theorem kd (x:ℝ):kF.dx x=1/4:=by
  change deriv (fun y:ℝ=>y/4) x=1/4;exact ((hasDerivAt_id' x).div_const (4:ℝ)).deriv
theorem nd (x:ℝ):N.dx x= -4*x*(1-x^2):=by
  change deriv (fun t:ℝ=>(1-t^2)^2) x=_
  have e:=((((hasDerivAt_id' x).pow 2).const_sub 1).pow 2).deriv
  apply e.trans;simp only [Pi.pow_apply];ring
theorem data (x:ℝ):C (point d x)= -(1+(x/4)^2)/2 ∧ D (point d x)=1/4:=by
  obtain ⟨u,v⟩:=und x
  change -(1+(x/4)^2)*1/(2*1)-0*(x/4)+3*1*(oneF.dx x)^2/(2*1)+1^2*oneF.dx.dx x/1-
    1^2*oneF.dx x*oneF.dx x/1^2= _ ∧1*kF.dx x-0*oneF.dx x=_
  rw [u,v,kd];constructor <;>ring
theorem patch:Patch d:=by
  intro x;obtain ⟨cc,dd⟩:=data x
  have hx:0≤(x/4)^2:=sq_nonneg _
  change C (point d x)/(1*1)<0 ∧ D (point d x)^2/1^4<(C (point d x)/(1*1))^2
  rw [cc,dd];constructor <;>nlinarith [sq_nonneg ((x/4)^2)]
theorem shift_one (x:ℝ):radialD d x=1/4:=by
  have idd(y:ℝ):idF.dx y=1:=by simp [Fld.dx,idF]
  simp [radialD,shift,d,kd,idd,oneF,zeroF]
theorem no_defect (x:ℝ):anomaly d x=0:=by
  have u:= (und x).1;simp [anomaly,defect,d,u]
theorem Wv (x:ℝ):W N M x=(1-x^2)^4:=by
  have em:M.dx x=N x+x*N.dx x:=by
    change deriv (fun t:ℝ=>t*N t) x=_
    rw [show (fun t:ℝ=>t*N t)=(fun t:ℝ=>t)*N.val from funext (fun _=>rfl)]
    simpa only [one_mul] using ((hasDerivAt_id' x).mul (N.hd x)).deriv
  unfold W;rw [em];change (1-x^2)^2*((1-x^2)^2+x*N.dx x)-x*(1-x^2)^2*N.dx x=_
  ring
def primitive (x:ℝ):ℝ:=x/4-x^3/3+3*x^5/10-x^7/7+x^9/36
theorem anti (x:ℝ):HasDerivAt primitive ((1-x^2)^4*(1/4)) x:=by
  have i:=hasDerivAt_id' x
  apply HasDerivAt.congr_deriv (((((i.div_const 4).sub ((i.pow 3).div_const 3)).add
    (((i.pow 5).const_mul 3).div_const 10)).sub ((i.pow 7).div_const 7)).add ((i.pow 9).div_const 36))
  ring
theorem distinct:
    (∫x in (-1:ℝ)..1,localPB d N M x)=64/315 ∧
    HasDerivAt (action d (flow (clockJet d patch) M) N (-1) 1) 0 0:=by
  constructor
  · have e:=Sphere.integrated d N M (-1) 1
    have u:Continuous (fun x:ℝ=>(1-x^2)^4*(1/4)):=by fun_prop
    have ev:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>anti x)
      (u.intervalIntegrable (μ:=volume) (a:=(-1:ℝ)) (b:=1))
    simp only [flux,Sphere.current,Wv,shift_one,no_defect,add_zero] at e
    rw [ev] at e;norm_num [primitive] at e;linarith
  · apply strong
    · norm_num [N]
    · rw [nd];norm_num
    · norm_num [N]
    · rw [nd];norm_num
#print axioms data
#print axioms distinct
end
end LQG.Canonical.Sphere.Clock.Witness
