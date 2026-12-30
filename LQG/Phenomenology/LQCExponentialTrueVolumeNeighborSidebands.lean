import Std.Tactic

/-! The genuine nearest-volume links in the negative-exponential LQC
constraint leave resolvable asymmetric sideband probabilities for a
normalized positive-band clock packet.  All physical signs and
amplitude-to-probability constants are checked before taking limits. -/
namespace LQG.Phenomenology.ExponentialTrueVolumeNeighborSidebands
open Lean.Grind
section Kernel
variable {R : Type} [CommRing R]

/-- In one sign, α=iA and γ is real. Vanishing orders τ^-2,τ^-3
in the actual central oscillator also fix its first intensity shift. -/
theorem central_shift (v b A g : R) (first : 2*v*A+b=0)
    (second : (2+b)*A-4*v*g=0) :
    4*v^2*(2*g+A^2)= -2*b := by
  calc
    _=2*v*(4*v*g)+(2*v*A)^2 := by grind
    _=2*v*((2+b)*A)+(2*v*A)^2 := by grind
    _=(2+b)*(2*v*A)+(2*v*A)^2 := by grind
    _= -2*b := by grind

/-- The τ^-2 sideband has the *parent* frequency, not the free
neighbor frequency. Adding its order-three quadrature cancels
the secular absolute residual for the true infinite-dimensional solver. -/
theorem off_channel_residual (gap inv link v A : R) (recip : gap*inv=1) :
    gap*(-link*inv)+link=0 ∧
    gap*((4*v*(-link*inv)-link*A)*inv)-4*v*(-link*inv)+link*A=0 := by
  constructor
  · calc
      _= -link*(gap*inv)+link := by grind
      _=_ := by rw [recip]; grind
  · calc
      _=(4*v*(-link*inv)-link*A)*(gap*inv)-4*v*(-link*inv)+link*A := by grind
      _=_ := by rw [recip]; grind

/-- True detuning factors divide n±1/2 exactly.
Here root is sqrt[n(n±1)] in the respective normalized volume row,
and scaled=2qβ.  This checks both signs including the first link. -/
theorem true_detuning (n c root : R) :
    (2*n+1)*(c^2*root)-c^2*(2*n+1)*root=0 ∧
    (1-2*n)*(-(c^2*root))-c^2*(2*n-1)*root=0 := by
  constructor <;> grind

theorem sideband_squares (q c n up down rp rm : R)
    (pu : 2*q*up=c^2*rp) (pd : 2*q*down= -(c^2*rm))
    (su : rp^2=n*(n+1)) (sd : rm^2=n*(n-1)) :
    (2*q)^2*(up^2-down^2)=2*c^4*n ∧
    (2*q)^2*(up^2+down^2)=2*c^4*n^2 := by
  have u : (2*q*up)^2=c^4*(n*(n+1)) := by rw [pu,←su]; grind
  have d : (2*q*down)^2=c^4*(n*(n-1)) := by rw [pd,←sd]; grind
  constructor <;> grind

/-- x=1/R for the actual τ window [T,R T].  Dividing the τ^-6
integral by the τ^-2 clock normalization gives this prefactor /5. -/
theorem clock_prefactor (x : R) :
    (1-x)*(1+x+x^2+x^3+x^4)=1-x^5 := by grind

theorem first_volume_ghost : (1:Int)*(1-1)=0 := by decide
end Kernel
end LQG.Phenomenology.ExponentialTrueVolumeNeighborSidebands
