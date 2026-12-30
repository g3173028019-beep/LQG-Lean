import Lean
import LQG.SpinFoam.RadialSupportCost

/- Local spin-budget/quantum-volume bridge. The full Hermitian Jacobi
   spectral comparison is analytic; the weighted defects and bond factors
   below are formal identities, not simulated probabilities. -/
namespace LQG.SpinFoam.ThresholdTetraVolume
open Lean.Grind
abbrev E := Nat × Nat
def support : List (E × Int) :=
 [((1,5),1),((1,7),1),((5,7),1),((8,10),1),((8,14),1),((10,14),1),
  ((2,6),2),((9,13),2),((3,11),2),((4,12),2)]
def T₁₄ (r : Nat → Int) := r 1+r 2+r 3+r 4+r 5+r 6+r 7+r 8+r 9+r 10+r 11+r 12+r 13+r 14
def DL (d : E → Int) :=
  d (1,5)+d (1,7)+d (5,7)+d (8,10)+d (8,14)+d (10,14)+
  2*d (2,6)+2*d (9,13)+2*d (3,11)+2*d (4,12)
def toll (r : Nat → Int) (d : E → Int) :=
 (support.map (fun z => z.2*(r z.1.1+r z.1.2-d z.1))).sum

/-- No one counts a radial face twice or drops a sign when measuring
    the global excess from local directional tetra defects. -/
theorem exactToll (r : Nat → Int) (d : E → Int) :
    toll r d=2*T₁₄ r-DL d := by
  simp only [toll,support,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
             Prod.fst,Prod.snd,T₁₄,DL]
  omega

def sumUp (a : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => sumUp a k + a k
theorem signedTelescope (m p : Nat → Int) (sign : Int) (k : Nat) :
  sumUp (fun s => p s-sign*(m (s+1)-m s)) k =
    sumUp p k-sign*(m k-m 0) := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih =>
    simp only [sumUp];rw [ih]
    grind only

/- The high-lower and low-upper pair endpoint factors coalesce on the
    same admissible cut as the longitudinal cost approaches saturation. -/
variable {K : Type} [CommRing K]
theorem squeezedBondFactors (q t u : K) :
    ((q+t)^2-q^2)*((q+t+u+1)^2-(q+t)^2) =
    t*(2*q+t)*(u+1)*(2*(q+t)+u+1) := by grind only

/-- Product of the four leading factors, including the actual 4Q
    normalization. This leaves q only in a factor which cancels exactly. -/
theorem limitingBond (a b c d q t g : K) :
    (4*a*b)*(2*q*t)*(2*q*(g+1-t))*(4*c*d) =
    (4*q^2)*(16*a*b*c*d*t*(g+1-t)) := by grind only

/-- Actual SU(2) doubled cut labels at a saturated and one-excess
    physical tetra: there is respectively one channel and then two. -/
def diff (x y : Nat) := x-y+(y-x)
def legal (a b k : Nat) := decide (diff a b≤k ∧ k≤a+b) && ((a+b+k)%2==0)
def cuts (a b c d : Nat) := (List.range (a+b+1)).filter (fun k =>
  legal a b k && legal c d k)
theorem sampleSingleQuantum :
  cuts 6 10 24 8=[16] ∧ cuts 8 10 24 8=[16,18] := by decide

#print axioms exactToll
#print axioms squeezedBondFactors
end LQG.SpinFoam.ThresholdTetraVolume
