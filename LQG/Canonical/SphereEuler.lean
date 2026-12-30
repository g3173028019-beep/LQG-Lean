import LQG.Canonical.SphereHamiltonian

/-! Radial Euler–Lagrange derivative and local bracket of the actual
jet-differentiated spherical Hamiltonian. W=N M′−M N′. An exact total
derivative, not discarded pointwise, accounts for the second lapse jet. -/
namespace LQG.Canonical.Sphere
noncomputable section
def duJac (n dn ddn a b u du db:ℝ):ℝ:=
  dn*2*a*u/b+n*2*(u^2+a*du)/b-n*2*a*u*db/b^2+
  ddn*2*a^2/b+dn*4*a*u/b-dn*2*a^2*db/b^2
theorem jacU_derivative {N N1 A B U:ℝ→ℝ} {x d dh da db du:ℝ}
    (hn:HasDerivAt N d x) (hn1:HasDerivAt N1 dh x) (ha:HasDerivAt A da x)
    (hb:HasDerivAt B db x) (hu:HasDerivAt U du x)
    (hn':N1 x=d) (ha':U x=da) (hb0:B x≠0):
    HasDerivAt (fun t=>jacU (N t) (N1 t) (A t) (B t) (U t))
      (duJac (N x) (N1 x) dh (A x) (B x) (U x) du db) x:=by
  have h:=(((((hn.mul_const 2).mul ha).mul hu).div hb hb0)).add
     ((((hn1.mul_const 2).mul (ha.pow 2)).div hb hb0))
  apply HasDerivAt.congr_deriv h
  unfold duJac
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.div_apply]
  rw [←hn',←ha'];field_simp [hb0];ring

def eulerA (n dn ddn a b u du db f:ℝ):ℝ:=jacA n dn a b u f-duJac n dn ddn a b u du db
def poissonJet (n dn ddn m dm ddm a b p u du db f df g dg:ℝ):ℝ:=(
   jacP n g*eulerA m dm ddm a b u du db f-eulerA n dn ddn a b u du db f*jacP m g+
   jacK n a b p df dg*jacB m dm a b u f-jacB n dn a b u f*jacK m a b p df dg)/4
def shift (a b p u dk dg:ℝ):ℝ:=dg*a^2/b^2*(b*dk-p*u)
def defect (a b u df g:ℝ):ℝ:=(2*g-df)*a*u/(2*b)
def current (w a b g:ℝ):ℝ:=w*g*a^2/b
def currentDx (w dw a b u db g dg dk:ℝ):ℝ:=
  dw*g*a^2/b+w*(dg*dk*a^2/b+2*g*a*u/b-g*a^2*db/b^2)
theorem bracket_point (n dn ddn m dm ddm a b p u du db f df g dg dk:ℝ)
    (ha:a≠0) (hb:b≠0):
    poissonJet n dn ddn m dm ddm a b p u du db f df g dg+
      currentDx (n*dm-m*dn) (n*ddm-m*ddn) a b u db g dg dk=
    (n*dm-m*dn)*(shift a b p u dk dg+defect a b u df g):=by
  unfold poissonJet jacP eulerA jacA duJac jacK jacB currentDx shift defect
  field_simp [ha,hb];ring
/-- The consistency equation is necessary on the unrestricted jet
domain even on the subspace with *zero* radial diffeomorphism generator. -/
theorem defect_iff (df g:ℝ):(∀a b u:ℝ,0<a→0<b→defect a b u df g=0) ↔ 2*g=df:=by
  constructor
  · intro h;have H:=h 1 1 1 (by norm_num) (by norm_num)
    unfold defect at H;linarith
  · intro h a b u ha hb;simp [defect,h]
#print axioms jacU_derivative
#print axioms bracket_point
#print axioms defect_iff
end
end LQG.Canonical.Sphere
