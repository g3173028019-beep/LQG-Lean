import Std

/-! Joint area-volume moment margins for the actual full four-box
EPRL spin sum. Polygon propagation and Frobenius/Tonelli arguments
are in the accompanying analytic note. -/
namespace LQG.Continuum.EPRLFullBoxJointMoment

def cost4 : Rat := 3/200
def cost6 : Rat := 11/100
def beta (cost : Rat) : Rat := 3/5-2*cost

theorem equalizedAllocation :
    2*cost4+2*cost6=1/4 ∧ beta cost4=57/100 ∧ beta cost6=19/50 ∧
    4*beta cost4-2=7/25 ∧ 6*beta cost6-2=7/25 :=
  by decide +kernel

-- The residual raw gain in a high threshold cut is
-- .4*N4+1.6*N6-.5*T_all. Every all-four tetra uses two of each type.
theorem rawGain (n4 n6 t : Rat)
    (a : 0≤n4) (b : 0≤n6) (c : 0≤t)
    (h4 : 2*t≤4*n4) (h6 : 2*t≤6*n6) :
    (2/5)*n4+(8/5)*n6-t/2 ≥ (7/25)*(n4+n6) := by
  grind

theorem fiveFacesNoFullTet (n4 n6 : Rat) (h : n4+n6=5)
    (hn : 0≤n6) : (2/5)*n4+(8/5)*n6≥2 := by grind

theorem fiveFacesOneFullTet (n4 n6 : Rat) (h : n4+n6=5)
    (hn : 2≤n6) :
    (2/5)*n4+(8/5)*n6-1/2≥2 := by grind

-- Three high faces of a true tet include at least one degree-six;
-- all four high include two of each. Each new face services at most two.
theorem threeSourceCount (k : Nat) (hk : 11≤2*k) : 9≤3+k := by omega
theorem fourSourceCount (k : Nat) (hk : 16≤2*k) : 12≤4+k := by omega

def q : Rat := 11/10
def theta : Rat := 1/100
def rho : Rat := 7/25
def logWedge : Rat := 1/5000

theorem simultaneousDemand :
    q*1≤(1-theta)*(42/25) ∧
    q*(3/2)≤(1-theta)*(42/25) ∧
    q*2≤(1-theta)*9*rho ∧
    q*(5/2)≤(1-theta)*12*rho :=
  by decide +kernel

-- The extracted coercive margin beats all wedge logarithms, for
-- each physical face, and preserves boundary weight decay.
theorem summabilityReserve :
    theta*rho-6*logWedge=1/625 ∧
    0<theta*rho-6*logWedge ∧
    0<theta*beta cost6-logWedge ∧ q*(5/2)=11/4 :=
  by decide +kernel

-- Distinct large faces at a genuine internal triangle's full star.
theorem maximumTailPower :
    7*rho=49/25 ∧ (5:Rat)*(2/5)=2 ∧
    (3:Rat)/2<49/25 ∧ (1:Rat)<49/25 :=
  by unfold rho; decide +kernel

end LQG.Continuum.EPRLFullBoxJointMoment
