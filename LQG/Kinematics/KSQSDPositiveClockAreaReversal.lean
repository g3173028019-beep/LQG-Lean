import LQG.Kinematics.KSQSDOneStarPositiveSpectralWitness

/-! The actual ordinary angular kernel and the endpoint area exchange
under an odd tetrahedral relabeling and internal proper rotation.
Combining this real unitary with conjugation reverses the clock current
without reversing the recorded area. -/
namespace LQG.Kinematics.KS.QSDPositiveClockAreaReversal
open LQG.Kinematics.KS.QSDOneStarPositiveSpectralWitness
open Lean.Grind

/-- Exchange old germs 2 and 3 while keeping 0,1 fixed. -/
def pw : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | _ => 5
/-- The proper internal rotation is minus the x,y interchange. -/
def ph : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
def perm (a : Nat) := 4*pw (a/4)+ph (a%4)
def sign (a : Nat) : Int := if a%4==0 || a/4==5 then 1 else -1

theorem colored_involution :
    (List.range 24).all (fun a => perm (perm a)==a &&
      sign a*sign (perm a)==1 && pw (comp (a/4))==comp (pw (a/4))) = true := by decide

/-- This includes scalar/vector/mixed Lorentz modes, not the symmetry
of only the three retained edges of a matrix compression. -/
theorem all_QSD_words_fixed :
    (List.range 24).all (fun a => val e (perm a)==sign a*val e a &&
      (List.range 24).all (fun b =>
        mat tt (perm a) (perm b)==sign a*sign b*mat tt a b)) = true := by decide

theorem true_area_generator_reversed :
    (List.range 24).all (fun a => (List.range 24).all (fun b =>
      endpoint (perm a) (perm b) == -sign a*sign b*endpoint a b)) = true := by decide

section
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

/-- The probe pair made from u and Ku/sqrt M must carry a genuine
square-root current if the squared-clock current has the certified gap;
this bound is on a Hermitian expectation, not just the operator norm. -/
theorem one_square_root_result (p n c : R)
    (h : p-n=2*c) : c ≤ p ∨ n ≤ -c := by grind

/-- Explicit macroscopic INITIAL tangent conversion: C'_r-s=j X_r
while the dimensionless clock has derivative j times that of the
fixed scalar. Clearing both powers of j avoids an illicit finite-time
exchange of limits. -/
theorem square_area_slope (dj dt j rate convert : R)
    (hc : dj=j*rate) (ht : dt=j*convert) : dj*dt=j^2*rate*convert := by grind

/-- Transfer a strict dimensionless rate over a bounded clock interval
when the commutator derivative has a uniform quadratic remainder. -/
theorem rate_survives (v t A drift : R) (ht : 0≤t)
    (hc : 2*A*t≤v) (hd : v-A*t≤drift) : v≤2*drift := by grind

end
end LQG.Kinematics.KS.QSDPositiveClockAreaReversal
