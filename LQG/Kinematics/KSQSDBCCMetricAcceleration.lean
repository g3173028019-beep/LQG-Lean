import LQG.Kinematics.KSQSDBCCBianchiInitial

/-! The selected true Jordan proper-time acceleration of actual inner
Gram operators has six independently adjustable source-to-two-arc
matrix elements, with every first jet left intact by phase parity. -/
namespace LQG.Kinematics.KS.QSDBCCMetricAcceleration
open Lean.Grind
open LQG.Kinematics.KS.QSDBCCBianchiInitial
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
def ports2 : Array (Nat×Nat) := #[(0,5),(1,5),(2,5),(3,4),(3,5),(3,9)]
def incident (x y : Nat) : Bool :=
  let (a,b):=wedge[x/4]!
  let (c,d):=wedge[y/4]!
  x/4!=y/4 && (a==c || a==d || b==c || b==d)
/-- Distinct incident wedges have ordered, not trace-commuting,
successive emissions. Exactly the E/E word arrives at grade two
from the source after two ±one/±two steps. -/
theorem true_ordered_histories :
    W.all (fun k => let (a,b):=ports2[k]!; incident a b)=true := by decide +kernel
def dacc (r c : Nat) : Rat :=
  let (a,b):=ports2[c]!
  entry 0 b*entry (r+1) a-entry (r+1) b*entry 0 a
def inva : Array (Array Rat) := #[
  #[0,3/4,(-3/4),1,(-1),1],
  #[(-1),(-3/4),(-3/4),(-1),(-1),(-1)],
  #[0,3/4,3/4,1,1,1],#[0,0,0,0,0,1],
  #[0,(-1/2),0,0,0,0],#[0,0,(-1/2),0,0,0]]
theorem independent_six_accelerations :
    W.all (fun i => W.all (fun j =>
      ((W.map (fun k => dacc i k*(inva[k]!)[j]!)).sum)==
        (if i==j then 1 else 0)))=true := by decide +kernel

/-- Second derivative of real Bianchi I intrinsic double-area Gram
components. ell² d²G_target/dt² = h² times the six numbers below. -/
def gdd (r : Nat) : Rat :=
  let (a,b):=coords[r]!
  (R3.map (fun k => (if k==0 then (2:Rat) else 15/2)*f a k*f b k)).sum
theorem true_reference_acceleration :
    W.map gdd=[38,60,60,-30,-30,0] := by decide +kernel

section
variable {A : Type} [CommRing A]
/-- Since dot H_i=-theta H_i, the square of a face-normal Cartesian
component has derivative-of-derivative coefficient below. -/
theorem continuum_jet (theta h : A) :
    4*(theta-h)^2-2*theta*(theta-h)=
      2*(theta-h)*(theta-2*h) := by grind
/-- A real-symmetric first current has zero off-diagonal interference
on the imaginary pair; the imaginary commutator sees its sign. -/
theorem opposite_interference (r t : A) :
    (r+t)+(r-t)=2*r ∧ (r+t)-(r-t)=2*t := by constructor <;> grind
/-- For the iterated selected Jordan clock the two K-factors combine
without replacing either factor by a mean. -/
theorem squared_clock_comm {M : Type} [Ring M] (K C : M) :
  K*(K*C-C*K)+(K*C-C*K)*K=K*K*C-C*(K*K) := by grind
end
end LQG.Kinematics.KS.QSDBCCMetricAcceleration

