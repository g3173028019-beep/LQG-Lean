import LQG.Geometry.HeronPhysicalGap
/-! Construct the actual cut from FOUR INDEPENDENT doubled magnetic
labels. Parity and polygon admissibility decide whether any singlet exists.
No equal labels and no integral-intermediate-spin assumption. -/
namespace LQG.Geometry.FourSpinLabelGap
open Lean.Grind Std
open LQG.Geometry.HeronCutEstimates LQG.Geometry.HeronPhysicalGap
open LQG.Geometry.HeronBondGeometry (heron_normalization)
open LQG.Geometry.HeronReducedFlux (triangle)
open LQG.Geometry.HermitianSpinorCriterion LQG.Geometry.VolumeSpectralPolynomials
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.LegendreSchwingerChart (cancel)

def dif (a b:Nat):Nat:=if a≤b then b-a else a-b
def lo (a b c f:Nat):Nat:=max (dif a b) (dif c f)
def low (a b c f:Nat):Nat:=min (dif a b) (dif c f)
def hi (a b c f:Nat):Nat:=min (a+b) (c+f)
def high (a b c f:Nat):Nat:=max (a+b) (c+f)
def width (a b c f:Nat):Nat:=(hi a b c f-lo a b c f)/2
def Admissible (a b c f:Nat):Prop:=(a+b+c+f)%2=0 ∧ lo a b c f≤hi a b c f
def half (n:Nat):Rat:=(n:Rat)/2
theorem half_id (n:Nat):2*half n=(n:Rat):=divide _ _ (by grind)
theorem half_le (a b:Nat) (h:a≤b):half a≤half b := by
 have p:=half_id a;have q:=half_id b;have t:=Rat.natCast_le_natCast.mpr h;grind
theorem half_nonneg (n:Nat):0≤half n:=by
 have c:=half_id n;have d:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);grind

theorem parity (a b:Nat):dif a b%2=(a+b)%2 := by
 unfold dif;split <;> omega
theorem exact_width (a b c f:Nat) (h:Admissible a b c f):
 lo a b c f+2*width a b c f=hi a b c f := by
 have ab:=parity a b;have cf:=parity c f
 have p:=h.1;have q:=h.2
 have equal:lo a b c f%2=hi a b c f%2 := by
   unfold lo hi
   simp only [Nat.max_def,Nat.min_def]
   split <;> split <;> omega
 unfold width;omega

theorem half_span (a b c f:Nat) (h:Admissible a b c f):
 half (lo a b c f)+(width a b c f:Rat)=half (hi a b c f) := by
 have H:=exact_width a b c f h
 have E:=congrArg (fun t:Nat=>(t:Rat)) H
 simp only [Semiring.natCast_add,Semiring.natCast_mul] at E
 have z:=half_id (lo a b c f);have t:=half_id (hi a b c f);grind
def toCut (a b c f:Nat) (h:Admissible a b c f):Cut (width a b c f) where
 u:=half (lo a b c f)
 v:=half (low a b c f)
 b:=half (high a b c f)+1
 vpos:=half_nonneg _
 vle:=half_le _ _ (by unfold lo low;omega)
 ble:=by have q:=half_span a b c f h;have z:=half_le (hi a b c f) (high a b c f) (by unfold hi high;omega);grind

theorem sorted_sum (a b c f:Nat) (k:Rat):
 ((half (hi a b c f)+1)^2-k^2)*((half (high a b c f)+1)^2-k^2) =
 ((half a+half b+1)^2-k^2)*((half c+half f+1)^2-k^2) := by
 have add (s t:Nat):half (s+t)=half s+half t:=by
   have e:=half_id (s+t);rw [Semiring.natCast_add] at e;have u:=half_id s;have v:=half_id t;grind
 by_cases h:a+b≤c+f <;> simp [hi,high,Nat.max_def,Nat.min_def,h,add] <;> grind

theorem sorted_difference (a b c f:Nat) (k:Rat):
 (k^2-(half (lo a b c f))^2)*(k^2-(half (low a b c f))^2)=
 (k^2-(half a-half b)^2)*(k^2-(half c-half f)^2) := by
 have diff (s t:Nat):(half (dif s t))^2=(half s-half t)^2:=by
   have hs:=half_id s;have ht:=half_id t
   by_cases p:s≤t
   · have e:=half_id (t-s)
     have eq:=congrArg (fun n:Nat=>(n:Rat)) (show t-s+s=t by omega)
     simp only [Semiring.natCast_add] at eq
     have v:half (t-s)=half t-half s:=by grind
     simp only [dif,ite_eq_left p,v];grind
   · have e:=half_id (s-t)
     have eq:=congrArg (fun n:Nat=>(n:Rat)) (show s-t+t=s by omega)
     simp only [Semiring.natCast_add] at eq
     have v:half (s-t)=half s-half t:=by grind
     simp only [dif,ite_eq_right p,v]
 by_cases h:dif a b≤dif c f <;> simp [lo,low,Nat.max_def,Nat.min_def,h,diff] <;> grind

/-- Explicit bond at transition u+s-1 to u+s. s=0 is not used by
the characteristic polynomial and is set to the same endpoint as L. -/
def physicalBond (a b c f:Nat) (h:Admissible a b c f):Nat→Rat
 | 0=>L (toCut a b c f h) 0
 | t+1=>let k:=half (lo a b c f)+((t+1:Nat):Rat)
        triangle (half a) (half b) k * triangle (half c) (half f) k/(4*k^2-1)

theorem raw_bond (a b c f:Nat) (h:Admissible a b c f):
 physicalBond a b c f h=L (toCut a b c f h) := by
 funext s;cases s with
 | zero=>rfl
 | succ s=>
  let P:=toCut a b c f h;let k:=K P (s+1)
  have kp:1≤k:=(k_data P (s+1) (by omega)).2
  have ap:A P=half (hi a b c f)+1:=by have z:=half_span a b c f h;dsimp [A,P,toCut];grind
  have D:=(sorted_difference a b c f k)
  have S:=(sorted_sum a b c f k)
  have norm:=heron_normalization (half a) (half b) (half c) (half f) P.u P.v (A P) P.b k kp D (by rw [ap];exact S)
  have d:4*k^2-1≠0:=(fun H=>by have q:=LQG.Geometry.PairedGapFactors.phi_denom k kp;grind)
  change (triangle (half a) (half b) k*triangle (half c) (half f) k)/(4*k^2-1)=F P (s+1)*G P (s+1)
  apply cancel _ _ (4*k^2-1) d
  rw [divide _ _ d];exact norm.symm

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem four_spin_gap (a b c f:Nat) (h:Admissible a b c f) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q)
 (x:R) (nz:x≠0) (eigenvalue:poly (fun k=>e.f (physicalBond a b c f h k)) x (width a b c f+1)=0) :
 (e.f (half (hi a b c f)+1))^2≤16*x^2 := by
 rw [raw_bond] at eigenvalue
 have q:=genuine_root_gap (toCut a b c f h) e pos x nz eigenvalue
 have t:A (toCut a b c f h)=half (hi a b c f)+1:=by dsimp [A,toCut];rw [half_span a b c f h]
 rw [t] at q;exact q
#print axioms raw_bond
#print axioms four_spin_gap
end LQG.Geometry.FourSpinLabelGap
