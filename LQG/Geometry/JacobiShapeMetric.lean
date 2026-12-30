import LQG.Geometry.VolumeAngleConcentration
/-! Why the weight 2k+1 gives measured recoupling probabilities. Diagonal
self-adjointness of the actual distinct 01 Schwinger observable and
self-adjointness of the actual volume determine the entire form, even
before positivity is assumed. Works coordinatewise on a complex form. -/
namespace LQG.Geometry.JacobiShapeMetric
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 1600000

def H (n t r:Nat) := path n (basis t) r/wt r
def commPair (n:Nat) (G:Nat→Nat→Rat) :=
 ∀k l,k≤n→l≤n→eig n (k:Rat)*G k l=G k l*eig n (l:Rat)
def commVolume (n:Nat) (G:Nat→Nat→Rat) :=
 ∀s t,s≤n→t≤n→sums (n+1) (fun r=>G s r*H n t r)=sums (n+1) (fun r=>H n s r*G r t)

theorem eig_separated (n k l:Nat) (h:k<l) : 0<eig n (k:Rat)-eig n (l:Rat) := by
 have a:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have b:=Rat.natCast_lt_natCast.mpr h
 have d:=OrderedRing.mul_pos (show 0<(l:Rat)-k by grind) (show 0<(l:Rat)+k+1 by grind)
 unfold eig;grind

theorem orthogonal (n:Nat) (G:Nat→Nat→Rat) (hp:commPair n G)
 (k l:Nat) (hk:k≤n) (hl:l≤n) (h:k≠l) : G k l=0 := by
 have x:=hp k l hk hl
 by_cases b:k<l
 · have p:=eig_separated n k l b
   apply cancel _ _ (eig n (k:Rat)-eig n (l:Rat)) (by grind);grind
 · have p:=eig_separated n l k (by omega)
   apply cancel _ _ (eig n (l:Rat)-eig n (k:Rat)) (by grind);grind

theorem isolated (s k:Nat) (h:k<s) (f:Nat→Rat) (hz:∀r,r<s→r≠k→f r=0) : sums s f=f k := by
 induction s with
 | zero=>omega
 | succ s ih=>by_cases e:s=k
              · subst k;have z:=LQG.Geometry.EqualSpinVolumeSynthesis.zero_sum s f (fun r hr=>hz r (by omega) (by omega))
                rw [sums,z];grind
              · rw [sums,ih (by omega) (fun r hr he=>hz r (by omega) he),hz s (by omega) e];grind

theorem no_gap (n s:Nat) (lo:0<s) (hi:s≤n) : 0<W n s := by
 have a0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have s0:0<(s:Rat):=Rat.natCast_lt_natCast.mpr lo
 have b:=Rat.natCast_le_natCast.mpr hi
 have x:0<A n-(s:Rat):=by unfold A;grind
 have y:0<A n+(s:Rat):=by unfold A;grind
 have p:=OrderedRing.mul_pos s0 s0
 have z:=OrderedRing.mul_pos p (OrderedRing.mul_pos x y)
 unfold W;grind

theorem neighbors (n k:Nat) :
 wt k*H n (k+1) k=W n (k+1) ∧ wt (k+1)*H n k (k+1)=W n (k+1) := by
 have h (r t:Nat):wt r*H n t r=path n (basis t) r := divide _ _ (wtNz r)
 rw [h,h];constructor
 · cases k with
   | zero=>simp [path,basis]
   | succ k=>simp [path,basis,show k≠k+2 by omega] <;> grind
 · simp [path,basis] <;> grind

/-- Common symmetrizers of the measured pair and volume are exactly
one dimensional; on coordinates 0..n, G_kl=δ_kl (2k+1) G_00. -/
theorem unique (n:Nat) (G:Nat→Nat→Rat) (hp:commPair n G) (hv:commVolume n G)
 (k l:Nat) (hk:k≤n) (hl:l≤n) : G k l=(if k=l then wt k*G 0 0 else 0) := by
 have cross (r:Nat) (hr:r<n) : wt r*G (r+1) (r+1)=wt (r+1)*G r r := by
   have q:=hv r (r+1) (by omega) (by omega)
   rw [isolated _ r (by omega) _ (fun i hi he=>by rw [orthogonal n G hp r i (by omega) (by omega) (by omega)];grind),
       isolated _ (r+1) (by omega) _ (fun i hi he=>by rw [orthogonal n G hp i (r+1) (by omega) (by omega) he];grind)] at q
   have w:=no_gap n (r+1) (by omega) (by omega)
   have ⟨u,v⟩:=neighbors n r
   apply cancel _ _ (W n (r+1)) (by grind)
   calc _ = wt r*(wt (r+1)*H n r (r+1)*G (r+1) (r+1)) := by rw [v];grind
        _ = wt (r+1)*(wt r*(G r r*H n (r+1) r)) := by rw [q];grind
        _ = _ := by rw [show wt r*(G r r*H n (r+1) r)=(wt r*H n (r+1) r)*G r r by grind,u];grind
 have diag (r:Nat) (hr:r≤n):G r r=wt r*G 0 0 := by
   induction r with
   | zero=>simp [wt] <;> grind
   | succ r ih=>
     have h:=cross r (by omega);rw [ih (by omega)] at h
     apply cancel _ _ (wt r) (wtNz _);grind
 by_cases h:k=l
 · subst l;rw [ite_eq_left rfl];exact diag k hk
 · simp [h,orthogonal n G hp k l hk hl h]
#print axioms unique
end LQG.Geometry.JacobiShapeMetric
