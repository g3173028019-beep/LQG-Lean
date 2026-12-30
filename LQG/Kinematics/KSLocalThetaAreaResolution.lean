import Std.Tactic

/-! The actual SU(2) stabilizer-fiber bound for the microscopic
paired-loop extrinsic orientation readout. -/
namespace LQG.Kinematics.KS.LocalThetaAreaResolution
open Lean.Grind

def axialProjection {R : Type} [CommRing R] (s v c p : R) :=
  (s*c-v*p,v*c+s*p)

theorem axial_compose {R : Type} [CommRing R] (s v c p d q : R) :
    axialProjection (axialProjection s v c p).1
      (axialProjection s v c p).2 d q =
    axialProjection s v (c*d-p*q) (c*q+p*d) := by
  unfold axialProjection
  congr 1 <;> grind only

theorem axial_norm {R : Type} [CommRing R] (s v c p : R)
    (h : c^2+p^2=1) :
    (axialProjection s v c p).1^2+(axialProjection s v c p).2^2=s^2+v^2 := by
  unfold axialProjection
  have hh : (s*c-v*p)^2+(v*c+s*p)^2=(s^2+v^2)*(c^2+p^2) := by grind only
  rw [hh,h]
  grind only

/-- Magnetic character on exp(I theta) in doubled-spin n.
The union of all channels below a cutoff N is contained in a single
ordinary Fourier band (not N^3 independent angular frequencies). -/
def mag (n i : Nat) : Int := 2*(i:Int)-(n:Int)

theorem charge_band (N n i : Nat) (hn:n<N) (hi:i≤n) :
    -(N:Int)+1≤mag n i ∧ mag n i≤(N:Int)-1 := by
  unfold mag
  omega

theorem nonnegative_band_realized (N k : Nat) (h:k<N) :
    mag k k=(k:Int) ∧ mag k 0= -(k:Int) := by
  unfold mag
  omega

theorem band_count (N : Nat) (h:0<N) :
    (N-1)+1+(N-1)=2*N-1 := by omega

end LQG.Kinematics.KS.LocalThetaAreaResolution
