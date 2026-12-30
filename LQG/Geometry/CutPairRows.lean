import LQG.Geometry.PairPairMagneticMoment
import LQG.Geometry.TwoRayCoherentIntertwiner
/-! Three actual two-insertion channels of the squared partial Casimir:
same edge, two edges sharing a slot, and two disjoint edges. No
independence hypothesis for the projected spins is made. -/
namespace LQG.Geometry.CutPairRows
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.SubsetFluxCasimir LQG.Geometry.PacketRelabeling
open LQG.Geometry.PhysicalPauliPermutations LQG.Geometry.ProjectedLocalReadout
open LQG.Geometry.FluxMatchingMarginal LQG.Geometry.PairPairMagneticMoment
variable {R:Type} [CommRing R]
attribute [local instance] Ring.intCast Semiring.natCast

def antis (n:Nat) (u v:Polar R) (t:List (Polar R)) :=
  raw n (u::v::t)-two n (sites t) u.1 v.1 v.2 u.2
theorem antis_one (n:Nat) (u v:Polar R) (t:List (Polar R)) :
    antis (n+1) u v t=((n+2:Int):R)*bondW u v*raw n t := by
  have h:=unnormalized n (sites t) u.1 v.1 u.2 v.2
  change two (n+1) (sites t) u.1 v.1 u.2 v.2 - _ = _
  unfold bondW raw;grind

def arms (f:State R) : State R := fun p=>
  p12 (p13 f) p+p13 (p12 f) p+(p12 (p23 f) p+p23 (p12 f) p)
theorem arms_exact (f:State R) : arms f=combine 2 (-2) f (swap f) := by
  funext p;rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [arms,p12,p13,p23,swap,swap13,swap23,combine] <;> grind

/-- The two possible overlapping arms (13 and 23) against (12), with
both operator orders retained, as a readout on the physical magnetic state. -/
def shared (n:Nat) (u v w:Polar R) (t:List (Polar R)) :=
  read3 n (sites t) u.1 v.1 w.1 (arms (wave u.2 v.2 w.2))
theorem shared_eq (n:Nat) (u v w:Polar R) (t:List (Polar R)) :
    shared n u v w t=2*antis n u v (w::t) := by
  unfold shared;rw [arms_exact,read3_lin,swap_wave,read3_wave,read3_wave]
  unfold antis raw two amp sites;simp only [List.map_cons];grind

/-- (I−S12)(I−S34) in the actual complex product packets. -/
def disjoint (n:Nat) (u v w z:Polar R) (ds:List (Polar R)) :=
  four n (sites ds) u.1 v.1 w.1 z.1 u.2 v.2 w.2 z.2-
  four n (sites ds) u.1 v.1 w.1 z.1 v.2 u.2 w.2 z.2-
  four n (sites ds) u.1 v.1 w.1 z.1 u.2 v.2 z.2 w.2+
  four n (sites ds) u.1 v.1 w.1 z.1 v.2 u.2 z.2 w.2
def productWeight (n:Nat) (u v w z:Polar R) (ds:List (Polar R)) :=
  bondW u v*bondW w z*raw n ds
theorem disjoint_eq (n:Nat) (u v w z:Polar R) (ds:List (Polar R)) :
    disjoint (n+2) u v w z ds=
       ((n+3:Int):R)*((n+2:Int):R)*productWeight n u v w z ds := by
  unfold disjoint productWeight raw bondW;rw [double_delete];grind

def sumRow2 (n:Nat) (u v:Polar R) (s t:List (Polar R)) :=
  4*antis n u v (s++t)+
  ((holesG s).map (fun h=>shared n u v h.1 (h.2++t))).sum+
  2*((pairs s).map (fun g=>disjoint n u v g.1 g.2.1 (g.2.2++t))).sum

def pairMass2 (n:Nat) (u v:Polar R) (s t:List (Polar R)) :=
  ((pairs s).map (fun g=>productWeight n u v g.1 g.2.1 (g.2.2++t))).sum

theorem const_sum {A:Type} (v:List A) (c:R) : (v.map (fun _=>c)).sum=(v.length:R)*c := by
  induction v with
  | nil => simp;grind
  | cons h t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ,ih];grind

/-- A fixed marked edge against the COMPLETE internal-edge sum:
four times its mean from squaring twice its projection, both possible arms
for each other internal constituent, and all spectator-subset disjoint pairs. -/
theorem row_exact (n:Nat) (u v:Polar R) (s t:List (Polar R)) :
    sumRow2 (n+2) u v s t=
    2*((s.length:R)+2)*antis (n+2) u v (s++t)+
    2*((n+3:Int):R)*((n+2:Int):R)*pairMass2 n u v s t := by
  have hm:(holesG s).map (fun h=>shared (n+2) u v h.1 (h.2++t))=
    (holesG s).map (fun _=>2*antis (n+2) u v (s++t)) := by
    apply List.map_congr_left
    intro h hh
    have he:raw (n+1) (h.1::(h.2++t))=raw (n+1) (s++t) :=
      perm_sites _ [] (((holes_perm s h hh).symm.append_right t).map _)
    rw [shared_eq,antis_one,antis_one,he]
  unfold sumRow2 pairMass2
  rw [hm,const_sum,holes_count]
  simp only [disjoint_eq]
  rw [TwoRayCoherentIntertwiner.sum_out_factor]
  grind

#print axioms arms_exact
#print axioms disjoint_eq
#print axioms row_exact
end LQG.Geometry.CutPairRows
