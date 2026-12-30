import LQG.Geometry.VolumeWindowAccuracy
/-! Exact discrete maximizing channel for the classical shape symbol.
Both its error in squared peak height and its position are bounded without
irrational arithmetic. This is used to compare true finite-state windows
to a uniform envelope on the same untruncated Hilbert space. -/
namespace LQG.Geometry.VolumeDiscreteCrest
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeClassicalEnvelope
open LQG.Geometry.VolumeWindowAccuracy
set_option maxHeartbeats 1800000
def cross (n k:Nat) := (A n)^2≤3*(k:Rat)^2+3*k+1
def isCrest (n k:Nat) := cross n k ∧ ∀r,r<k→¬cross n r

theorem least (P:Nat→Prop) (m:Nat) (h:P m) : ∃k,k≤m ∧ P k ∧ ∀r,r<k→¬P r := by
 classical
 have choice (a:Nat) : (∀r,r≤a→¬P r) ∨ ∃k,k≤a ∧ P k ∧ ∀r,r<k→¬P r := by
   induction a with
   | zero=>by_cases hp:P 0
           · exact .inr ⟨0,by omega,hp,fun r hr=>False.elim (by omega)⟩
           · exact .inl (fun r hr=>by rwa [show r=0 by omega])
   | succ a ih=>
     rcases ih with h|⟨k,hk,ha,hx⟩
     · by_cases hp:P (a+1)
       · exact .inr ⟨a+1,by omega,hp,fun r hr=>h r (by omega)⟩
       · left;intro r hr;by_cases e:r=a+1
         · simpa [e] using hp
         · exact h r (by omega)
     · exact .inr ⟨k,by omega,ha,hx⟩
 rcases choice m with z|z
 · exact False.elim (z m (by omega) h)
 · exact z

theorem exists_crest (n:Nat) : ∃k,k≤n ∧ isCrest n k := by
 have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have s:=nn_sq (n:Rat)
 exact least (cross n) n (by unfold cross A;grind)

theorem mono_cross (n a b:Nat) (h:a≤b) (hx:cross n a) : cross n b := by
 have ar:=OrderedRing.natCast_nonneg (R:=Rat) (a:=a)
 have br:=Rat.natCast_le_natCast.mpr h
 have ss:=sqmon ar br;unfold cross at *;grind
theorem discrete_diff (n k:Nat) : cell n (k+1)-cell n k=(A n)^2-3*(k:Rat)^2-3*k-1 := by
 unfold cell;simp only [Semiring.natCast_succ];grind

theorem biggest (n k r:Nat) (e:isCrest n k) : cell n r≤cell n k := by
 have inc (m:Nat) (hm:m<k) : cell n m≤cell n (m+1) := by
   have z:=e.2 m hm;unfold cross at z;have d:=discrete_diff n m;grind
 have dec (m:Nat) (hm:k≤m) : cell n (m+1)≤cell n m := by
   have z:=mono_cross n k m hm e.1;unfold cross at z;have d:=discrete_diff n m;grind
 by_cases h:k≤r
 · have h0 (d:Nat) : cell n (k+d)≤cell n k := by
     induction d with
     | zero=>simp
     | succ d ih=>exact Rat.le_trans (dec (k+d) (by omega)) ih
   rw [←show k+(r-k)=r by omega];exact h0 _
 · have h0 (d:Nat) (hd:r+d≤k) : cell n r≤cell n (r+d) := by
     induction d with
     | zero=>simp
     | succ d ih=>exact Rat.le_trans (ih (by omega)) (inc (r+d) (by omega))
   exact (show cell n r≤cell n k from by simpa [show r+(k-r)=k by omega] using h0 (k-r) (by omega))

/-- 4a⁶−27 C²=(a²−3k²)²(4a²−3k²) at the actual grid crest.
The residual from the continuum extremum is O(a^4), not O(a^6). -/
theorem crest_error (n k:Nat) (hk:k≤n) (e:isCrest n k) :
 0≤4*(A n)^6-27*(cell n k)^2 ∧
 4*(A n)^6-27*(cell n k)^2≤4*(A n)^2*(3*(A n)+1)^2 := by
 have h:=(peak n k (by omega)).2
 have k0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have n0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have kr:=Rat.natCast_le_natCast.mpr hk
 let t:=(A n)^2-3*(k:Rat)^2
 let a:=3*(A n)+1
 have u:t≤a := by have z:=e.1;unfold cross at z;dsimp [t,a,A] at *;grind
 have v:-a≤t := by
   cases k with
   | zero=>dsimp [a,t,A];have st:=nn_sq ((n:Rat)+1);grind
   | succ k=>
     have z:=e.2 k (by omega);unfold cross at z
     have kk:=Rat.natCast_le_natCast.mpr hk
     simp only [Semiring.natCast_succ] at kk
     dsimp [t,a];simp only [Semiring.natCast_succ];unfold A at *;grind
 have x:0≤a-t:=by grind
 have y:0≤a+t:=by grind
 have pp:=OrderedRing.mul_nonneg x y
 have sa:=nn_sq (A n);have st:=nn_sq t;have sk:=nn_sq (k:Rat)
 have e1:=OrderedRing.mul_nonneg (show 0≤a^2-t^2 by grind) sa
 have e2:=OrderedRing.mul_nonneg st sk
 have fact:4*(A n)^6-27*(cell n k)^2=t^2*(4*(A n)^2-3*(k:Rat)^2) := by dsimp [t,cell];grind
 change _ ∧ _≤4*(A n)^2*a^2;rw [fact];constructor
 · rw [←fact];grind
 · grind

theorem room (n k d:Nat) (e:isCrest n k) (hd:3*(d+2)≤n+1) : k+d≤n := by
 cases k with
 | zero=>omega
 | succ k=>
   have prev:=e.2 k (by omega);unfold cross at prev
   have h0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
   have na:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
   have a0:0≤A n:=by dsimp [A];grind
   have le:3*(k:Rat)≤2*A n := by
     apply Classical.byContradiction;intro h
     have x:0<3*(k:Rat)-2*A n:=by grind
     have y:0<3*(k:Rat)+2*A n:=by grind
     have s:=OrderedRing.mul_pos x y;have t:=nn_sq (A n);grind
   have nn:3*k≤2*(n+1):=Rat.natCast_le_natCast.mp (by simp only [Semiring.natCast_mul,Semiring.natCast_succ];unfold A at le;grind)
   omega
#print axioms crest_error
#print axioms room
end LQG.Geometry.VolumeDiscreteCrest
