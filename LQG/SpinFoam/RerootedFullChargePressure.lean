import LQG.SpinFoam.UnrestrictedChargePhysicalColumns

namespace LQG.SpinFoam.RerootedFullChargePressure
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.InteriorLowAllTagPressure (order)
open LQG.SpinFoam.AxialPairComparablePressure (Edge)
open LQG.SpinFoam.AllTagRadialExteriorTail (imageEdge)
open LQG.SpinFoam.CofinalMixedForestPressure (oppositeAcross)
open LQG.SpinFoam.FusedChargeComparablePressure (flagsAt quart)

abbrev Symmetry := (Nat × Nat × Nat × Nat) × Bool
def syms : List Symmetry :=
  allFaces.flatMap (fun f => [(order f,false),(order f,true)])
def move (g : Symmetry) (e : Edge) : Edge := imageEdge g.1 g.2 e
def stabilizer (e : Edge) : List Symmetry := syms.filter (fun g => move g e == e)
def orbitCount (e x y : Edge) : Nat :=
  ((stabilizer e).filter (fun g => move g x == y)).length
def extreme (v : Nat) : Bool := rank v == 1 || rank v == 3
def matchDeg (v : Nat) : Nat :=
  (matched.filter (fun e => e.1 == v || e.2 == v)).length

set_option maxHeartbeats 9000000 in
/-- The 48 actual incidence symmetries give a transitive four-point
stabilizer on each physical quartet. All four leaf-pivot choices occur
with equal frequency, including when other quartets have been removed. -/
theorem quartet_pivots :
    syms.length = 48 ∧ syms.eraseDups.length = 48 ∧
    matched.all (fun e => (stabilizer e).length == 4 &&
      (quart e).all (fun x => (quart e).all (fun y => orbitCount e x y == 1))) = true := by
  decide +kernel

set_option maxHeartbeats 1400000 in
/-- Every physical matched side has both parity options and every extreme
appears on three such sides; every ordinary side has a unique extreme. -/
theorem physical_roots :
    matched.all oppositeAcross = true ∧
    (nodes.filter extreme).length = 8 ∧
    nodes.all (fun v => matchDeg v == (if extreme v then 3 else 0)) = true ∧
    unmatched.all (fun e => extreme e.1 != extreme e.2) = true := by
  decide +kernel

/-- Root-change preserves the actual character under charge closure. -/
theorem axial_character (qa qb qc s t : Int) (h : qa+qb+qc=0) :
    qc*(-t)+qb*(s-t)=qa*t+qb*s := by
  have hc : qc = -(qa+qb) := by omega
  subst qc
  grind

/-- The magnetic wire retains the true difference on both incident flags
and diagonal replication never sums unrelated source or target charges. -/
theorem coupled_charge_wire (s1 s2 t1 t2 nu : Int)
    (hs : s1=s2) (h1 : t1=s1+nu) (h2 : t2=s2+nu) :
    t1=t2 ∧ nu=t1-s1 ∧ nu=t2-s2 := by omega

/-- Two globally available DAG orientations exchange which of the two
actual flag pairs can spend its cap. The optimal mean per matched side
and slice pays at least one tenth of the extreme-pair log h. -/
theorem averaged_root_trade (a b h : Int) :
    16*h ≤ 5*(max (a+b) (8*(h-a))+max (a+b) (8*(h-b))) := by
  omega

/-- Source and target each carry the three matched neighbours of every
extreme. Five tenths of the positive base cost are paid with slack. -/
theorem extreme_count_credit (X : Int) : 2*(3*X)-5*X=X := by omega

/-- Every ordinary side has an extreme endpoint. Its excess is in I.
A middle radial degree is controlled by one such side and its band excess D. -/
theorem anchor (X I D x m n y : Int)
    (h : 0≤I ∧ 0≤D ∧ x≤X ∧ max 0 (m-x)≤I ∧ max 0 (n-x)≤I)
    (hd : max 0 (max x y-max m n)≤D) :
    max x (max y (max m n)) ≤ X+I+D := by omega

/-- Cleared coercive estimate, in twentieths of a log dimension. -/
theorem norm_tail (X I D ell : Int)
    (h : 0≤I ∧ 0≤D ∧ ell≤X+I+D) :
    2*ell ≤ 2*X+5*I+10*D := by omega

#print axioms quartet_pivots
#print axioms physical_roots
#print axioms axial_character
#print axioms coupled_charge_wire
#print axioms averaged_root_trade
#print axioms anchor
#print axioms norm_tail
end LQG.SpinFoam.RerootedFullChargePressure
