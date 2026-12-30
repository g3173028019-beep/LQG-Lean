import Std.Tactic

/-! Finite wavepacket moments for the spin-two Kerr superradiant
two-port channel. Continuum mode normalization, finite-section
limit and Shale obstruction are given in the analytic companion. -/
namespace LQG.Kinematics.KerrGravitonPackets
open Lean.Grind
variable {R : Type} [CommRing R]

/-- r,t denote squared unit-symplectic reflection and
phase-conjugating amplitudes. The horizon formation enters with a
minus sign in the CCR, but positive spontaneous emission in N. -/
theorem ccr_vs_occupancy (r t n a : R) (ccr:r-t=1) :
    r*a+t*(1+n)=a+t*(1+n+a) := by grind
theorem vacuum_amplification (r t : R) (ccr:r-t=1) : t=r-1 := by grind

/-- Negative signed greybody divided by exp(βk)−1 at k<0
equals Z(1+n). This form does not make threshold substitutions. -/
theorem signed_thermal (x y n : R) (xy:x*y=1) (hot:(y-1)*n=1) :
    (1-x)*(1+n)=1 := by grind

def sumN (f : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => sumN f n+f n

theorem sum_add (f g : Nat → R) (n : Nat) :
    sumN (fun j => f j+g j) n=sumN f n+sumN g n := by
  induction n with
  | zero => simp [sumN] <;> grind
  | succ n ih => simp only [sumN,ih]; grind

def gap (a b : Nat) := a-b+(b-a)
theorem gap_sym (a b : Nat) : gap a b=gap b a := by dsimp [gap]; omega
theorem gap_diag (n : Nat) : gap n n=0 := by simp [gap]

/-- Actual finite Toeplitz square trace when f(d)=|c_d|².
Appending one packet adds its diagonal and precisely two copies
of the covariance squared for each old packet. -/
def toeSquare (f : Nat → R) (n : Nat) :=
  sumN (fun i => sumN (fun j => f (gap i j)) n) n

theorem add_packet (f : Nat → R) (n : Nat) :
    toeSquare f (n+1)=toeSquare f n+f 0+
      2*sumN (fun j => f (gap n j)) n := by
  let u : Nat → R := fun i => sumN (fun j => f (gap i j)) n
  let v : Nat → R := fun i => f (gap n i)
  have swap : (fun i => sumN (fun j => f (gap i j)) (n+1)) =
            (fun i => u i+v i) := by
    funext i
    simp only [sumN,u,v]
    rw [gap_sym i n]
  change sumN (fun i => sumN (fun j => f (gap i j)) (n+1)) n+
    (sumN (fun j => f (gap n j)) n+f (gap n n))=_
  rw [swap,sum_add,gap_diag]
  change (toeSquare f n+sumN v n)+(sumN v n+f 0)=
    toeSquare f n+f 0+2*sumN v n
  grind

/-- Determinant of the vacuum inverse probability for two
orthogonal measured modes with correlated occupation. -/
theorem two_packet_det (n u v : R) :
    (1+n)^2-(u^2+v^2) = 1+2*n+n^2-u^2-v^2 := by grind

/-- The d-th finite-section covariance diagonal has exactly N−d
members; this count has no periodic wrap of the measured modes. -/
theorem offset_in_bank (n d j : Nat) : j+d<n ↔ j<n-d := by omega
end LQG.Kinematics.KerrGravitonPackets
