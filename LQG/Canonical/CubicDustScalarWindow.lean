import Std
namespace LQG.Canonical.CubicDustScalarWindow
/-- The squared speed coefficient of the original second K, in the scalar
longitudinal-volume family. Delta is the centered adjacent radial difference. -/
theorem fisher (k s r phase delta : Rat)
    (normal : 32*r*phase= -k*s^2*delta) :
    1024*r^2*(s*phase)^2=k^2*s^6*delta^2 := by
  have h := congrArg (fun (x : Rat) => x*x) normal
  change (32*r*phase)*(32*r*phase)=(-k*s^2*delta)*(-k*s^2*delta) at h
  calc
    1024*r^2*(s*phase)^2 = s^2*((32*r*phase)*(32*r*phase)) := by grind
    _ = s^2*((-k*s^2*delta)*(-k*s^2*delta)) := by rw [h]
    _ = k^2*s^6*delta^2 := by grind
/-- Fixed exact nonconstant radial fixture evaluated by the original
four-signed-cell dual jet; c=3/5, s=4/5 are half angles. -/
theorem nonlinear_fixture :
    (3/4 : Rat)^2*(24/25)^6*(1443/6160)/1024=9467523/93994140625 := by decide +kernel
/-- Any four-component reduced Hessian H_ij=g_i*g_j*S_ij with the actual
weights (b,1/b,1,b²) gives a symplectic generator of order b in the
rescaled variables. Denominator-free expression of all four row actions. -/
structure V where
  x : Rat
  a : Rat
  w : Rat
  p : Rat
def weight (b ib : Rat) (v : V) : V := ⟨b*v.x,ib*v.a,v.w,b*b*v.p⟩
def sy (v : V) : V := ⟨v.w,v.p,-v.x,-v.a⟩
theorem balanced (b ib : Rat) (v : V) (inv : b*ib=1) :
    let y := weight b ib (sy (weight b ib v))
    y.x=b*(sy v).x ∧ y.a=b*(sy v).a ∧ y.w=b*(sy v).w ∧ y.p=b*(sy v).p := by
  have h : ib*(b*b)=b := calc
    ib*(b*b)=b*(b*ib) := by grind
    _ = b := by rw [inv] <;> grind
  dsimp [weight,sy]
  constructor
  · rfl
  constructor
  · calc
      _ = (ib*(b*b))*v.p := by grind
      _ = _ := by rw [h]
  constructor
  · grind
  · calc
      _ = -(ib*(b*b))*v.a := by grind
      _ = _ := by rw [h] <;> grind
end LQG.Canonical.CubicDustScalarWindow
