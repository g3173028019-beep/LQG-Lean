import LQG.Geometry.HeronBondGeometry
import LQG.Geometry.PairedInverseBudget
/-! Explicit comparison row for a generic four-spin recoupling interval.
Neither ratios of generic bonds nor the small eigenvalue are assumptions. -/
namespace LQG.Geometry.HeronCutEstimates
open Lean.Grind Std
open LQG.Geometry.PairedInverseBudget (count rec weight harmonic sum_le rec_data reverse_weights)
open LQG.Geometry.HeronBondGeometry LQG.Geometry.PairedGapFactors
open LQG.Geometry.FourFaceFiniteTransform (sums sum_scale)
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.VolumeClassicalEnvelope (nn_sq sqmon)
structure Cut (n:Nat) where
 u:Rat
 v:Rat
 b:Rat
 vpos:0≤v
 vle:v≤u
 ble:u+(n:Rat)+1≤b
def A {n:Nat} (P:Cut n):Rat:=P.u+(n:Rat)+1
def K {n:Nat} (P:Cut n) (s:Nat):Rat:=P.u+(s:Rat)
def F {n:Nat} (P:Cut n) (s:Nat):Rat:=lowerFactor P.u P.v (K P s)
def G {n:Nat} (P:Cut n) (s:Nat):Rat:=gamma (A P) P.b (K P s)
def L {n:Nat} (P:Cut n) (s:Nat):Rat:=F P s*G P s
def H (i:Nat):Rat:=4*sums (i+1) (fun j=>weight (j+1))
def W {n:Nat} (P:Cut n) (i:Nat):Rat:=H i/G P (2*i+1)
def budget {n:Nat} (P:Cut n) (k:Nat):Rat:=sums k (W P)

theorem k_data {n:Nat} (P:Cut n) (s:Nat) (hs:1≤s):
  P.u<K P s ∧ 1≤K P s := by
 have h:=Rat.natCast_le_natCast.mpr hs;have v:=P.vpos;have u:=P.vle;unfold K;grind

theorem increasing {n:Nat} (P:Cut n) (s t:Nat) (hs:1≤s) (st:s≤t):
  0<F P s ∧ F P s≤F P t := by
 have h:=k_data P s hs;apply angular_law _ _ _ _ P.vpos P.vle h.1 h.2
 have hst:=Rat.natCast_le_natCast.mpr st;unfold K;grind

theorem decreasing {n:Nat} (P:Cut n) (s t:Nat) (hs:1≤s) (st:s≤t) (ht:t≤n+1):
 0≤G P t ∧ G P t≤G P s := by
 have h:=k_data P s hs;have p:=Rat.natCast_le_natCast.mpr st
 have q:=Rat.natCast_le_natCast.mpr ht
 rw [Semiring.natCast_succ] at q
 apply gamma_decreasing _ _ _ _ (by grind) _ _ P.ble
 · unfold K;grind
 · unfold K;grind

theorem gpos {n:Nat} (P:Cut n) (s:Nat) (hs:1≤s) (ht:s≤n):
  0<G P s ∧ (A P)^2*((n:Rat)+1-(s:Rat))^2≤G P s := by
 have z:=k_data P s hs;have le:=Rat.natCast_le_natCast.mpr ht
 have e:K P s<A P:=by unfold K A;grind
 have d:=edge_floor (A P) P.b (K P s) (by grind) e P.ble
 have a:A P-K P s=(n:Rat)+1-(s:Rat):=by unfold A K;grind
 rw [a] at d;exact ⟨d.2,d.1⟩

theorem inv_id (i:Nat) (h:0<i): ((i:Rat)^2)*weight i=1 := by
 have u:=(rec_data i h).2
 calc _=((i:Rat)*rec i)^2:=by unfold weight;grind
      _=_:=by rw [u];grind

theorem angular_step {n:Nat} (P:Cut n) (i:Nat):1≤F P (2*i+1)*(4*weight (i+1)) := by
 have k:=k_data P (2*i+1) (by omega)
 have low:=lower_floor P.u P.v (K P (2*i+1)) P.vpos P.vle k.1 k.2
 have id:K P (2*i+1)-P.u=((2*i+1:Nat):Rat):=by unfold K;grind
 rw [id] at low
 have ur:=OrderedRing.natCast_nonneg (R:=Rat) (a:=i+1)
 have gr:=sqmon ur (Rat.natCast_le_natCast.mpr (show i+1≤2*i+1 by omega))
 have h:=OrderedRing.mul_nonneg (show 0≤4*F P (2*i+1)-((i+1:Nat):Rat)^2 by change 0≤4*lowerFactor _ _ _-_;grind)
             (nn_sq (rec (i+1)))
 change 0≤(4*F P (2*i+1)-((i+1:Nat):Rat)^2)*weight (i+1) at h
 have v:=inv_id (i+1) (by omega);grind

theorem H_limits (i:Nat):0≤H i ∧ H i≤8 := by
 have s (k:Nat):0≤sums k (fun j=>weight (j+1)):=by
  induction k with
  | zero=>simp [sums]
  | succ k ih=>have p:=nn_sq (rec (k+1));rw [sums];change 0≤_+ (rec (k+1))^2;grind
 have t:=harmonic (i+1);have r:=s (i+1);unfold H;grind

theorem row_value {n:Nat} (P:Cut n) (i:Nat) (hi:i<count n):
  G P (2*i+1)*W P i=H i ∧ 0≤W P i := by
 have p:=(gpos P (2*i+1) (by omega) (by unfold count at hi;omega)).1
 have a:G P (2*i+1)*W P i=H i:=divide _ _ (by grind)
 refine ⟨a,?_⟩;apply Classical.byContradiction;intro no
 have l:=OrderedRing.mul_pos p (show 0< -W P i by grind);have h:=(H_limits i).1;grind

theorem start {n:Nat} (P:Cut n) (h:0<count n):1≤L P 1*W P 0 := by
 have m:=(row_value P 0 h).1;have a:=angular_step P 0
 change G P 1*W P 0=H 0 at m
 have e:H 0=4*weight 1:=by change 4*(0+weight 1)=4*weight 1;grind
 change 1≤F P 1*(4*weight 1) at a
 calc _≤F P 1*(H 0):=by rw [e];exact a
      _=L P 1*W P 0:=by rw [←m];unfold L;grind

theorem next_row {n:Nat} (P:Cut n) (i:Nat) (hi:i+1<count n):
 1+L P (2*i+2)*W P i≤L P (2*(i+1)+1)*W P (i+1) := by
 let a:=2*i+1;let b:=2*i+2;let c:=2*(i+1)+1
 have I:=increasing P b c (by dsimp [b];omega) (by dsimp [b,c];omega)
 have D:=decreasing P a b (by dsimp [a];omega) (by dsimp [a,b];omega) (by dsimp [b];unfold count at hi;omega)
 have G0:=row_value P i (by omega);have G1:=(row_value P (i+1) hi).1
 change G P a*W P i=H i ∧ 0≤W P i at G0
 change G P c*W P (i+1)=H (i+1) at G1
 have z:=OrderedRing.mul_nonneg (show 0≤G P a-G P b by grind) G0.2
 have z':=OrderedRing.mul_nonneg (show 0≤F P b by grind) (show 0≤H i-G P b*W P i by grind)
 have z'':=OrderedRing.mul_nonneg (show 0≤F P c-F P b by grind) (H_limits i).1
 have inc:H (i+1)=H i+4*weight (i+1+1):=by unfold H;rw [sums];grind
 have low:=angular_step P (i+1);change 1≤F P c*(4*weight (i+1+1)) at low
 change 1+(F P b*G P b)*W P i≤(F P c*G P c)*W P (i+1)
 calc _ ≤ F P c*(H i+4*weight (i+1+1)):=by grind
      _=(F P c*G P c)*W P (i+1):=by rw [←inc,←G1];grind

#print axioms next_row
end LQG.Geometry.HeronCutEstimates
