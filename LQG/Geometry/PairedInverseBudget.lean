import LQG.Geometry.PairedInverseTransfer
/-! Verified Frobenius budget for the TRUE magnetic transfer inverse.
Finite sums only. The elementary telescoping bound 1+∑1/[s(s−1)]≤2
avoids importing the Basel series or any numerical eigenvalue estimate. -/
namespace LQG.Geometry.PairedInverseBudget
open Lean.Grind
open LQG.Geometry.PairedGapFactors LQG.Geometry.PairedInverseTransfer
open LQG.Geometry.FourFaceFiniteTransform (sums sum_scale sum_congr sum_shift)
open LQG.Geometry.VolumeClassicalEnvelope (sqmon nn_sq)

def count (m:Nat):Nat:=(m+1)/2
def rec (k:Nat):Rat:=(k:Rat)⁻¹
def weight (k:Nat):Rat:=(rec k)^2
def invEntry (m p i j:Nat):Rat:=invSq m p j (i-j)
def total (m p:Nat):Rat:=
 sums (count m) (fun i=>sums (i+1) (fun j=>invEntry m p i j))

theorem sum_le (n:Nat) (f g:Nat→Rat) (H:∀k,k<n→f k≤g k):sums n f≤sums n g := by
 induction n with
 | zero=>simp [sums]
 | succ k ih=>have a:=ih (fun z h=>H _ (by omega));have b:=H k (by omega);rw [sums,sums];grind

theorem rec_data (k:Nat) (hk:0<k):0<rec k ∧ (k:Rat)*rec k=1 := by
 have hp:(0:Rat)<k:=Rat.natCast_lt_natCast.mpr hk
 have I:=Field.mul_inv_cancel (show (k:Rat)≠0 by grind)
 change 0<(k:Rat)⁻¹ ∧ (k:Rat)*(k:Rat)⁻¹=1
 refine ⟨?_,I⟩;apply Classical.byContradiction;intro hn
 have s:=OrderedRing.mul_nonneg (show (0:Rat)≤k by grind) (show 0≤ -(k:Rat)⁻¹ by grind);grind

theorem tail_step (k:Nat) (h:0<k):weight (k+1)+rec (k+1)≤rec k := by
 have ⟨a,b⟩:=rec_data k h;have ⟨c,d⟩:=rec_data (k+1) (by omega)
 let x:Rat:=k;let y:Rat:=(k+1:Nat)
 have E:y=x+1:=Semiring.natCast_succ (α:=Rat) _
 have xp:0<x:=Rat.natCast_lt_natCast.mpr h
 have yp:0<y:=by grind
 change x*rec k=1 at b;change y*rec (k+1)=1 at d
 have d2:y^2*weight (k+1)=1 := by
  have z:=congrArg (fun t:Rat=>t*t) d;unfold weight;grind
 have y2:=OrderedRing.mul_pos yp yp
 have e:x*y^2*rec k=y^2:=by
  calc _=y^2*(x*rec k):=by grind
       _=_:=by rw [b];grind
 have g:x*y^2*(weight (k+1)+rec (k+1))=x+x*y := by
  calc _=x*(y^2*weight (k+1))+(x*y)*(y*rec (k+1)):=by grind
       _=_:=by rw [d2,d];grind
 apply Classical.byContradiction;intro hn
 have pos:=OrderedRing.mul_pos (OrderedRing.mul_pos xp (show 0<y^2 by grind))
   (show 0<weight (k+1)+rec (k+1)-rec k by grind)
 have k0:x*y^2*((weight (k+1)+rec (k+1))-rec k)=(x+x*y)-y^2:=by
   calc _=x*y^2*(weight (k+1)+rec (k+1))-x*y^2*rec k:=by grind
        _=_:=by rw [g,e]
 rw [k0] at pos
 rw [E] at pos;grind

theorem harmonic (n:Nat):sums n (fun j=>weight (j+1))≤2 := by
 cases n with
 | zero=>decide
 | succ n=>
  have main (k:Nat):sums (k+1) (fun j=>weight (j+1))+rec (k+1)≤2 := by
   induction k with
   | zero=>
     have E:= (rec_data 1 (by decide)).2
     have e:rec 1=1:=by grind
     change 0+(rec 1)^2+rec 1≤2
     rw [e];grind
   | succ k ih=>have h:=tail_step (k+1) (by omega);rw [sums];grind
  have z:=main n;have p:=(rec_data (n+1) (by omega)).1;grind

theorem reverse_weights (d:Nat):sums d (fun i=>weight (d-i))=sums d (fun i=>weight (i+1)) := by
 induction d with
 | zero=>rfl
 | succ d ih=>
  let f:=fun i=>weight (d+1-i)
  have e:sums d (fun k=>f (k+1))=sums d (fun k=>weight (d-k)):=by
   apply sum_congr;intro k h;dsimp [f];rw [show d+1-(k+1)=d-k by omega]
  have h:=sum_shift d f;rw [e,ih] at h
  change sums (d+1) f=_
  rw [sums,sums];change sums d f+f d = sums d (fun i=>weight (i+1))+weight (d+1)
  have k:f 0=weight (d+1):=by rfl
  rw [k] at h;grind

theorem entry_bound (m p i j:Nat) (h:i<count m) (hj:j≤i):
 ((m:Rat)+1)^2*invEntry m p i j≤4*weight (j+1)*weight (count m-i) := by
 have hi:2*i+1≤m:=by unfold count at h;omega
 have ind:index j (i-j)=2*i+1:=by unfold index;omega
 have H:=separated_floor m p j (i-j) (by rw [ind];omega)
 have pos:=envelope m p j (i-j) (by rw [ind];omega)
 let a:Rat:=(m:Rat)+1;let z:=invEntry m p i j
 have zp:0<z:=pos.1
 change z*((index j 0:Nat):Rat)^2*a^2*(a-((index j (i-j):Nat):Rat))^2≤4 at H
 rw [ind] at H
 let u:Rat:=(j+1:Nat);let v:Rat:=(count m-i:Nat)
 have up:0<u:=Rat.natCast_lt_natCast.mpr (show 0<j+1 by omega)
 have vp:0<v:=Rat.natCast_lt_natCast.mpr (show 0<count m-i by omega)
 have uc:u≤(index j 0:Rat):=Rat.natCast_le_natCast.mpr (by unfold index;omega)
 have vc:v≤a-((2*i+1:Nat):Rat):=by
  have eq:=Rat.natCast_le_natCast.mpr (show count m-i+(2*i+1)≤m+1 by unfold count at *;omega)
  change ((count m-i:Nat):Rat)≤((m:Rat)+1)-((2*i+1:Nat):Rat)
  have K:((count m-i:Nat):Rat)+((2*i+1:Nat):Rat)≤(m:Rat)+1:=by
   simpa only [Semiring.natCast_add,Semiring.natCast_succ] using eq
  grind
 have us:=sqmon (show 0≤u by grind) uc;have vs:=sqmon (show 0≤v by grind) vc
 have yz:=product_nn (u^2) (v^2) ((index j 0:Rat)^2) ((a-((2*i+1:Nat):Rat))^2)
  (nn_sq _) (nn_sq _) (by grind) (by grind)
 have floor:a^2*z*(u^2*v^2)≤4:=by
  have p:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (nn_sq a) (show 0≤z by grind))
   (show 0≤(index j 0:Rat)^2*(a-((2*i+1:Nat):Rat))^2-u^2*v^2 by grind);grind
 have iu:=(rec_data (j+1) (by omega)).2;have iv:=(rec_data (count m-i) (by omega)).2
 change u*rec (j+1)=1 at iu;change v*rec (count m-i)=1 at iv
 have inv:(u^2*v^2)*(weight (j+1)*weight (count m-i))=1 := by
  unfold weight;calc _=(u*rec (j+1))^2*(v*rec (count m-i))^2:=by grind
                     _=_:=by rw [iu,iv];grind
 have mult:=OrderedRing.mul_nonneg (show 0≤4-a^2*z*(u^2*v^2) by grind)
  (OrderedRing.mul_nonneg (nn_sq (rec (j+1))) (nn_sq (rec (count m-i))))
 change a^2*z≤_
 change 0≤(4-a^2*z*(u^2*v^2))*(weight (j+1)*weight (count m-i)) at mult
 have eq:(a^2*z*(u^2*v^2))*(weight (j+1)*weight (count m-i))=a^2*z := by
  calc _=a^2*z*((u^2*v^2)*(weight (j+1)*weight (count m-i))):=by grind
       _=_:=by rw [inv];grind
 grind

theorem frobenius (m p:Nat):((m:Rat)+1)^2*total m p≤16 := by
 let a:Rat:=(m:Rat)+1
 have row (i:Nat) (hi:i<count m):a^2*sums (i+1) (fun j=>invEntry m p i j)≤8*weight (count m-i) := by
  have e:=sum_le (i+1) (fun j=>a^2*invEntry m p i j)
   (fun j=>(4*weight (count m-i))*weight (j+1))
   (fun j hj=>by have H:=entry_bound m p i j hi (by omega);change a^2*invEntry m p i j≤_ at H;grind)
  rw [sum_scale,sum_scale] at e
  have n:=OrderedRing.mul_nonneg (show 0≤2-sums (i+1) (fun j=>weight (j+1)) by have z:=harmonic (i+1);grind)
    (nn_sq (rec (count m-i)))
  change 0≤(2-sums (i+1) (fun j=>weight (j+1)))*weight (count m-i) at n;grind
 have z:=sum_le (count m) _ _ row;rw [sum_scale,sum_scale,reverse_weights] at z
 have u:=harmonic (count m);change a^2*sums (count m) (fun i=>sums (i+1) (fun j=>invEntry m p i j))≤16
 grind

#print axioms harmonic
#print axioms entry_bound
#print axioms frobenius
end LQG.Geometry.PairedInverseBudget
