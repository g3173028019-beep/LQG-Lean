import LQG.Geometry.VolumeWindowTrials
/-! Uniform effective lower/upper readout approximation for a packet
supported on d+1 adjacent physical coupling labels. It samples the real
shape symbol l(a²−l²), a=n+1, with normalized error at most
1/(d+1)+2d/a. This remains valid at the edges. -/
namespace LQG.Geometry.VolumeWindowAccuracy
open Lean.Grind LQG.Geometry.VolumeWindowTrials LQG.Geometry.EqualSpinVolumeChain
open LQG.Geometry.FourFaceFiniteTransform LQG.Geometry.VolumeRayleighForm LQG.Geometry.VolumeClassicalEnvelope
set_option maxHeartbeats 1700000
theorem lip (n l s d:Nat) (h:l≤s) (hs:s≤n+1) (hd:s≤l+d) :
 -2*(A n)^2*(d:Rat)≤cell n s-cell n l ∧ cell n s-cell n l≤2*(A n)^2*(d:Rat) := by
 have l0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=l)
 have tr:=Rat.natCast_le_natCast.mpr h
 have sr:=Rat.natCast_le_natCast.mpr hs
 have dr:=Rat.natCast_le_natCast.mpr hd
 simp only [Semiring.natCast_add,Semiring.natCast_succ] at sr dr
 change (s:Rat)≤A n at sr
 have d₀:0≤(s:Rat)-l:=by grind
 have d₁:0≤(d:Rat)-((s:Rat)-l):=by grind
 have s0:0≤(s:Rat):=by grind
 have a0:0≤A n:=by grind
 have ls:0≤(l:Rat)*s:=OrderedRing.mul_nonneg l0 s0
 have b1:=sqmon s0 sr;have b2:=sqmon l0 (show (l:Rat)≤A n by grind)
 have x0:0≤(A n)-(l:Rat):=by grind
 have x1:=OrderedRing.mul_nonneg s0 x0
 have x2:=OrderedRing.mul_nonneg a0 (show 0≤A n-(s:Rat) by grind)
 have b3:0≤(A n)^2-(l:Rat)*s:=by grind
 let c:=(A n)^2-(s:Rat)^2-s*l-(l:Rat)^2
 have ub:0≤2*(A n)^2-c := by
   have a:=nn_sq (A n);have b:=nn_sq (s:Rat);have e:=nn_sq (l:Rat);dsimp [c];grind
 have lb:0≤2*(A n)^2+c:=by dsimp [c];grind
 have e1:=OrderedRing.mul_nonneg d₀ ub;have e2:=OrderedRing.mul_nonneg d₀ lb
 have e3:=OrderedRing.mul_nonneg d₁ (nn_sq (A n))
 dsimp [c] at e1 e2;unfold cell;grind

theorem midpoint (l d:Nat) : 2*sums d (fun i=>((l+i+1:Nat):Rat))=(d:Rat)*(2*(l:Rat)+d+1) := by
 induction d with
 | zero=>simp [sums]
 | succ d ih=>simp only [sums,Semiring.natCast_succ,Semiring.natCast_add];grind

theorem window_accuracy (n l d:Nat) (h:l+d≤n) :
 let T:=(d:Rat)*(2*(l:Rat)+d+1);let err:=2*(A n)^2*(d:Rat)
 T*(cell n l-err)≤quad n (window l d) (window l d) ∧
 quad n (window l d) (window l d)≤T*(cell n l+err) := by
 let T:=(d:Rat)*(2*(l:Rat)+d+1);let err:=2*(A n)^2*(d:Rat)
 have bd (i:Nat) (hi:i<d) :
   (cell n l-err)*((l+i+1:Nat):Rat)≤W n (l+i+1) ∧ W n (l+i+1)≤(cell n l+err)*((l+i+1:Nat):Rat) := by
   have hh:=lip n l (l+i+1) d (by omega) (by omega) (by omega)
   have j:=OrderedRing.natCast_nonneg (R:=Rat) (a:=l+i+1)
   have a:=OrderedRing.mul_le_mul_of_nonneg_right (show cell n l-err≤cell n (l+i+1) by dsimp [err];grind) j
   have b:=OrderedRing.mul_le_mul_of_nonneg_right (show cell n (l+i+1)≤cell n l+err by dsimp [err];grind) j
   rw [show W n (l+i+1)=cell n (l+i+1)*((l+i+1:Nat):Rat) by unfold W cell;grind]
   exact ⟨a,b⟩
 have e:=mono d _ _ (fun i hi=>(bd i hi).1)
 have f:=mono d _ _ (fun i hi=>(bd i hi).2)
 rw [sum_scale] at e f
 rw [window_quad n l d h];dsimp only [err,T] at *;have m:=midpoint l d
 have x:(2*sums d (fun i=>((l+i+1:Nat):Rat)))*(cell n l-2*(A n)^2*d)≤
    2*sums d (fun i=>W n (l+i+1)):=by grind
 have y:2*sums d (fun i=>W n (l+i+1))≤
    (2*sums d (fun i=>((l+i+1:Nat):Rat)))*(cell n l+2*(A n)^2*d):=by grind
 rw [m] at x y;exact ⟨x,y⟩
#print axioms window_accuracy
end LQG.Geometry.VolumeWindowAccuracy
