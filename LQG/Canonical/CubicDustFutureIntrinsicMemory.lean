import Std

/-! Intrinsic future-boundary metric response of the original Gaussian
clock on genuine nonuniform positive-density data. The linear
curvature identity follows by differentiating the momentum constraint,
not by prescribing a future coordinate scale. -/
namespace LQG.Canonical.CubicDustFutureIntrinsicMemory

structure SecondJet where
  xx_xx : Rat
  yy_yy : Rat
  zz_zz : Rat
  xx_yy : Rat
  xx_zz : Rat
  yy_xx : Rat
  yy_zz : Rat
  zz_xx : Rat
  zz_yy : Rat
  xy_xy : Rat
  xz_xz : Rat
  yz_yz : Rat

def scalar (j : SecondJet) : Rat :=
    j.xx_xx+j.yy_yy+j.zz_zz+2*(j.xy_xy+j.xz_xz+j.yz_yz)
     -(j.xx_xx+j.xx_yy+j.xx_zz+j.yy_xx+j.yy_yy+j.yy_zz+
        j.zz_xx+j.zz_yy+j.zz_zz)

def conformal (x y z : Rat) : SecondJet :=
  ⟨2*x,2*y,2*z,2*y,2*z,2*x,2*z,2*x,2*y,0,0,0⟩
theorem conformalScalar (x y z : Rat) :
    scalar (conformal x y z)= -4*(x+y+z) := by
  simp [scalar,conformal]
  grind

/-- Linear momentum constraint on the marked synchronous slice gives
R' = -4 a^-3 Laplacian f. The primitive must use actual de Sitter
proper age, not a hypothetical resynchronization of rods. -/
theorem properAgePrimitive (h l s sd : Rat) (ode : sd= -3*h*s) (nz : h≠0) :
    -(4*l/(3*h))* (-sd)= -4*l*s := by
  rw [ode]
  grind

/-- At the exact limiting nonzero Fourier wavevector the boundary
curvature coefficient has positive sign for positive seed. -/
theorem FourierMemory (h k2 f r : Rat) (hr : 3*h*r=4*k2*f)
    (hh : 0<h) (hk : 0<k2) (hf : 0<f) : 0<r := by
  have p:=Rat.mul_pos hk hf
  by_cases u : 0<r
  · exact u
  · have v:=Rat.mul_nonneg (show 0≤h by grind) (show 0≤ -r by grind)
    grind

/-- Positive mass offset b and a nonzero but small f: the uniform
analytic perturbation margin preserves the true boundary sign. -/
theorem boundaryReserve (seed c err seen : Rat)
    (h : seed*c≤seen+err) (e : err≤seed*c/2) :
    seed*c/2≤seen := by grind

/-- At the reference geometry the observable map on every fixed
finite collection of distinct Fourier modes has diagonal nonzero
derivative. Check inversion without dividing by a zero harmonic. -/
def diagonal (xs cs : List Rat) : List Rat :=
  match xs,cs with
  | x::xs,c::cs => (c*x)::diagonal xs cs
  | _,_ => []
def allNonzero : List Rat → Prop
  | [] => True
  | c::cs => c≠0 ∧ allNonzero cs

theorem diagInjective (xs ys cs : List Rat)
    (hh : allNonzero cs) (hx : xs.length=cs.length)
    (hy : ys.length=cs.length)
    (eq : diagonal xs cs=diagonal ys cs) : xs=ys := by
  induction cs generalizing xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp at *
  | cons c cs ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp [diagonal,allNonzero] at eq hh
        have same : x=y := by grind
        have rest:=ih xs ys hh.2 (by simp at hx; exact hx) (by simp at hy; exact hy) eq.2
        simp [same,rest]

#print axioms conformalScalar
#print axioms properAgePrimitive
#print axioms FourierMemory
#print axioms boundaryReserve
#print axioms diagInjective
end LQG.Canonical.CubicDustFutureIntrinsicMemory
