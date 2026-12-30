import LQG.Geometry.FourFaceMeanSquareVolume
/-! Real positive reciprocal hopping form of the oriented four-face
volume. Alternating phases i^k remove the imaginary skew matrix; an
explicit positive rational balance turns it into a self-adjoint Jacobi
operator with simple weight (2k+1). No spectral input is assumed. -/
namespace LQG.Geometry.EqualSpinVolumeChain
open Lean.Grind LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.LegendreSchwingerChart
open LQG.Geometry.EqualSpinVolumeParity LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1800000
def A (n:Nat) : Rat := (n:Rat)+1
def W (n s:Nat) : Rat := (s:Rat)^2*((A n)^2-(s:Rat)^2)
def balance (n:Nat) : Nat→Rat
 | 0=>1 | k+1=>balance n k*((n:Rat)-k)/((n:Rat)+k+2)
theorem bstep (n k:Nat) :
 ((n:Rat)+k+2)*balance n (k+1)=balance n k*((n:Rat)-k) := by
 have hn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have hk:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 exact divide _ _ (by grind)

theorem positive_balance (n k:Nat) (h:k≤n) : 0<balance n k := by
 induction k with
 | zero=>change (0:Rat)<1;decide
 | succ k ih=>
   have hp:=ih (by omega)
   have hnat:=congrArg (fun a:Nat=>(a:Rat)) (show k+(n-(k+1))+1=n by omega)
   simp only [Semiring.natCast_add] at hnat
   have hr:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n-(k+1))
   have a:0<(n:Rat)-k:=by grind
   have hk:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
   have d:0<(n:Rat)+k+2:=by grind
   have v:=OrderedRing.mul_pos hp a;rw [←bstep] at v
   have e:=OrderedRing.mul_pos_iff.mp v;grind

theorem end_weights (n:Nat) : W n 0=0 ∧ W n (n+1)=0 := by
 simp only [W,A,Semiring.natCast_succ];grind
theorem w_nonneg (n s:Nat) (h:s≤n+1) : 0≤W n s := by
 have sr:=OrderedRing.natCast_nonneg (R:=Rat) (a:=s)
 have n0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have sn:(s:Rat)≤A n := by unfold A;have e:=Rat.natCast_le_natCast.mpr h;simp only [Semiring.natCast_succ] at e;exact e
 have a:0≤A n-(s:Rat):=by grind
 have b:0≤A n+(s:Rat):=by unfold A;grind
 have d:=OrderedRing.mul_nonneg a b
 have f:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg sr sr) d
 unfold W;grind

theorem two_hops (n k:Nat) :
 rise n k*balance n k=balance n (k+1)*W n (k+1) ∧
 fall n ((k+1:Nat):Rat)*balance n (k+1)=balance n k*W n (k+1) := by
 have b:=bstep n k
 simp only [rise,fall,W,A,Semiring.natCast_succ];constructor
 · calc _ = ((k:Rat)+1)^2*((n:Rat)-k)*(balance n k*((n:Rat)-k)) := by grind
        _ = _ := by rw [←b];grind
 · calc _ = ((k:Rat)+1)^2*((n:Rat)+k+2)*(((n:Rat)+k+2)*balance n (k+1)) := by grind
        _ = _ := by rw [b];grind

def upperPlus (n:Nat) (w:Nat→Rat) : Nat→Rat
 | 0=>fall n 1*w 1
 | k+1=>rise n k*w k+fall n ((k+2:Nat):Rat)*w (k+2)
def path (n:Nat) (f:Nat→Rat) : Nat→Rat
 | 0=>W n 1*f 1
 | k+1=>W n (k+1)*f k+W n (k+2)*f (k+2)

/-- First phase removal is explicitly checked on the real and imaginary
coordinates for any scalar i with i²=−1; no division by i or root choices. -/
theorem phase_gauge (n:Nat) (f:Nat→Rat) (k:Nat) :
    let sign:Nat→Rat:=fun r=>(-1:Rat)^(r/2)
    row n (fun r=>if r%2=0 then sign r*f r else 0) k=
      (if k%2=0 then 0 else sign k*upperPlus n f k) ∧
    row n (fun r=>if r%2=1 then sign r*f r else 0) k=
      (if k%2=0 then -sign k*upperPlus n f k else 0) := by
 cases k with
 | zero=>simp [row,upperPlus];grind
 | succ k=>
   have he:(k+2)/2=k/2+1:=by omega
   by_cases h:k%2=0
   · have h1:(k+1)%2=1:=by omega
     have h2:(k+2)%2=0:=by omega
     have hh:(k+1)/2=k/2:=by omega
     simp [row,upperPlus,h,h1,h2,he,hh,Semiring.pow_succ];grind
   · have h0:k%2=1:=by omega
     have h1:(k+1)%2=0:=by omega
     have h2:(k+2)%2=1:=by omega
     have hh:(k+1)/2=k/2+1:=by omega
     simp [row,upperPlus,h,h0,h1,h2,he,hh,Semiring.pow_succ];grind

/-- Ψ_k=(−i)^k b_k f_k gives the positive sign for Q=−iK/4
(or use i^k for its negative). Physical norm in the balanced path
description is proportional to Σ(2k+1)|f_k|². -/
theorem balanced (n:Nat) (f:Nat→Rat) (k:Nat) :
  upperPlus n (fun r=>balance n r*f r) k=balance n k*path n f k := by
 cases k with
 | zero=>
   have h:=(two_hops n 0).2
   change fall n 1*(balance n 1*f 1)=balance n 0*(W n 1*f 1);grind
 | succ k=>
   have a:=(two_hops n k).1;have b:=(two_hops n (k+1)).2
   change rise n k*(balance n k*f k)+fall n ((k+2:Nat):Rat)*(balance n (k+2)*f (k+2))=_
   calc _ = rise n k*balance n k*f k+fall n ((k+2:Nat):Rat)*balance n (k+2)*f (k+2) := by grind
        _ = _ := by rw [a,b];unfold path;grind
#print axioms balanced
#print axioms phase_gauge
end LQG.Geometry.EqualSpinVolumeChain
