import Std.Tactic

/-! Physical-volume centered energy for a high-volume packet of the
full coupled negative-exponential LQC constraint.  This file checks
the finite differential symbols and weighted sine alias inequalities;
the companion note proves the original-operator estimates. -/
namespace LQG.Phenomenology.ExponentialUniformVolumeMomentTransport
open Lean.Grind

section Transport
variable {R : Type} [CommRing R]

/-- Exact product rule for the order-j coefficient of
P(a exp(ijQ)), after using Q_t = σvQ_b and P Q=σv_t Q_b. -/
theorem cancel_chiral_transport (s v vt q a at' ab : R)
    (hs : s^2=1) (ha : 2*v*(at'-s*v*ab) = -vt*a) :
    2*(at'*(s*v*q)-v^2*ab*q)+s*vt*a*q=0 := by
  calc
    _=s*q*(2*v*(at'-s*v*ab)+vt*a) := by grind
    _=0 := by rw [ha]; grind

/-- Factor the unsymmetrized wave operator; the correction term is
v_t a_b, not v v_b a_b.  D_- depends on the evolving true speed. -/
theorem factored_wave (s v vt vb att atb ab abb : R)
    (hs : s^2=1) :
    (att-s*(vt*ab+v*atb)) +
      s*v*(atb-s*(vb*ab+v*abb)) + s*vt*ab =
      att-v*(vb*ab+v*abb) := by grind

/-- Squared norm of the first centered Fourier derivative of a real
amplitude and real eikonal.  z=j(Q_b−1) and g=∂_b a. -/
theorem centered_symbol (z a g : R) :
    (z*a)^2+g^2 = z^2*a^2+g^2 := by grind

/-- The integrated variance subtracts the square of the whole
conditional first moment, not the average of the square of each
clock's first moment. -/
theorem centered_variance (m0 m1 m2 j : R) :
    m0*(m2-2*j*m1+j^2*m0)-(m1-j*m0)^2=m0*m2-m1^2 := by grind
end Transport

/-- Weighted negative sine alias k=−m.  Clearing j² controls the
original first centered derivative by the full Fourier fourth
moment, without discarding negative Fourier coefficients by hand. -/
theorem centered_negative_alias (m j : Rat) (hm : 0≤m) (hj : 0≤j) :
    (m-j)^2*m*j≤(m+j)^4 ∧ (m+j)^2*j^2≤(m+j)^4 := by
  have t := Rat.mul_nonneg hm hj
  have x := OrderedRing.sq_nonneg (a:=m-j)
  have y := OrderedRing.sq_nonneg (a:=m+j)
  have a := OrderedRing.sq_nonneg (a:=m)
  have b := OrderedRing.sq_nonneg (a:=j)
  have h1 : (m-j)^2≤(m+j)^2 := by grind
  have h2 : m*j≤(m+j)^2 := by grind
  have h3 : j^2≤(m+j)^2 := by grind
  have p := Rat.mul_nonneg (show 0≤(m+j)^2-(m-j)^2 by grind) t
  have q := Rat.mul_nonneg y (show 0≤(m+j)^2-m*j by grind)
  have w := Rat.mul_nonneg y (show 0≤(m+j)^2-j^2 by grind)
  constructor <;> grind

/-- Window factor for the true clock weight τ⁻²: after changing
x=T/τ the second moment uses x⁴, and the endpoint is x=1/R. -/
theorem window_factor {R : Type} [CommRing R] (h : R) :
    (1-h)*(1+h+h^2+h^3+h^4)=1-h^5 := by grind

end LQG.Phenomenology.ExponentialUniformVolumeMomentTransport
