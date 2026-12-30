import LQG.Geometry.VolumeClassicalEnvelope
/-! Matching lower estimates for the largest volume: actual balanced
channel wave packets are constant on [l,l+d] and zero off that interval.
Their exact finite Rayleigh form and two-sided non-asymptotic bounds are
independent of any extremal-eigenvector ansatz. -/
namespace LQG.Geometry.VolumeWindowTrials
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.VolumeClassicalEnvelope LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeSynthesis (zero_sum)
set_option maxHeartbeats 1600000
def window (l d k:Nat) : Rat := if l≤k ∧ k≤l+d then 1 else 0
theorem append_sum (a b:Nat) (f:Nat→Rat) : sums (a+b) f=sums a f+sums b (fun i=>f (a+i)) := by
 induction b with
 | zero=>simp [sums];grind
 | succ b ih=>simp only [Nat.add_succ,sums,ih];grind

theorem trim (l m N:Nat) (h:l+m≤N) (f:Nat→Rat) :
 sums N (fun k=>if l≤k ∧ k<l+m then f k else 0)=sums m (fun i=>f (l+i)) := by
 let a:=fun k=>if l≤k ∧ k<l+m then f k else 0
 have left:sums l a=0 := by apply zero_sum;intro k hk;dsimp [a];simp [show ¬l≤k by omega]
 have mid:sums m (fun i=>a (l+i))=sums m (fun i=>f (l+i)) := by
   apply sum_congr;intro i hi;dsimp [a];simp [show l+i<l+m by omega]
 have tail:sums (N-(l+m)) (fun i=>a (l+m+i))=0 := by
   apply zero_sum;intro i _;dsimp [a];simp [show ¬l+m+i<l+m by omega]
 change sums N a=_
 calc _=sums ((l+m)+(N-(l+m))) a := by rw [show l+m+(N-(l+m))=N by omega]
      _=sums (l+m) a+0 := by rw [append_sum,tail]
      _=_ := by rw [append_sum,left,mid];grind

theorem window_norm (n l d:Nat) (h:l+d≤n) :
 norm n (window l d)=((d:Rat)+1)*(2*(l:Rat)+d+1) := by
 have e:norm n (window l d)=sums (n+1) (fun k=>if l≤k ∧ k<l+(d+1) then wt k else 0) := by
   unfold norm;apply sum_congr;intro k _;dsimp [window]
   by_cases h0:l≤k ∧ k≤l+d
   · rw [if_pos h0,if_pos (show l≤k ∧ k<l+(d+1) by omega)];grind
   · rw [if_neg h0,if_neg (show ¬(l≤k ∧ k<l+(d+1)) by omega)];grind
 rw [e,trim _ _ _ (by omega)]
 clear e h n
 induction d with
 | zero=>simp [sums,wt];grind
 | succ d ih=>rw [sums,ih];simp only [wt,Semiring.natCast_succ,Semiring.natCast_add];grind

theorem window_quad (n l d:Nat) (h:l+d≤n) :
 quad n (window l d) (window l d)=2*sums d (fun i=>W n (l+i+1)) := by
 rw [edges]
 have eq':sums n (fun k=>W n (k+1)*(window l d k*window l d (k+1)+window l d (k+1)*window l d k))=
   sums n (fun k=>if l≤k ∧ k<l+d then 2*W n (k+1) else 0) := by
   apply sum_congr;intro k hk;dsimp [window]
   by_cases h0:l≤k ∧ k<l+d
   · rw [if_pos h0,if_pos (show l≤k ∧ k≤l+d by omega),if_pos (show l≤k+1 ∧ k+1≤l+d by omega)];grind
   · rw [if_neg h0]
     by_cases h1:l≤k ∧ k≤l+d
     · rw [if_pos h1,if_neg (show ¬(l≤k+1 ∧ k+1≤l+d) by omega)];grind
     · rw [if_neg h1];grind
 rw [eq',trim _ _ _ h,sum_scale]

theorem constant (n:Nat) (x:Rat) : sums n (fun _=>x)=(n:Rat)*x := by
 induction n with
 | zero=>simp [sums]
 | succ n ih=>simp only [sums,ih,Semiring.natCast_succ];grind

theorem band (n l d:Nat) (h:l+d≤n) (h₁:0<d) :
 let lo:Rat:=l+1;let hi:Rat:=(l:Rat)+d
 2*(d:Rat)*lo^2*((A n)^2-hi^2)≤quad n (window l d) (window l d) ∧
 quad n (window l d) (window l d)≤2*(d:Rat)*hi^2*((A n)^2-lo^2) := by
 let lo:Rat:=(l:Rat)+1;let hi:Rat:=(l:Rat)+d
 have lo0:0≤lo:=by have e:=OrderedRing.natCast_nonneg (R:=Rat) (a:=l);dsimp [lo];grind
 have hiA:hi≤A n := by
   have e:=Rat.natCast_le_natCast.mpr h;simp only [Semiring.natCast_add] at e;dsimp [hi,A];grind
 have lower (i:Nat) (hi':i<d) :
   lo^2*((A n)^2-hi^2)≤W n (l+i+1) ∧ W n (l+i+1)≤hi^2*((A n)^2-lo^2) := by
   let j:Rat:=((l+i+1:Nat):Rat)
   have z₁:lo≤j := by have e:=Rat.natCast_le_natCast.mpr (show l+1≤l+i+1 by omega);simpa [lo,j,Semiring.natCast_succ] using e
   have z₂:j≤hi := by have e:=Rat.natCast_le_natCast.mpr (show l+i+1≤l+d by omega);simpa [hi,j,Semiring.natCast_add] using e
   have j0:0≤j:=by grind
   have h0:0≤hi:=by grind
   have s1:=sqmon lo0 z₁;have s2:=sqmon j0 z₂
   have s3:=sqmon h0 hiA;have s4:=sqmon j0 (show j≤A n by grind)
   have e1:=OrderedRing.mul_nonneg s1 s3;have e2:=OrderedRing.mul_nonneg (nn_sq j) s2
   have e3:=OrderedRing.mul_nonneg s2 s4;have e4:=OrderedRing.mul_nonneg (nn_sq hi) s1
   change lo^2*((A n)^2-hi^2)≤j^2*((A n)^2-j^2) ∧ j^2*((A n)^2-j^2)≤hi^2*((A n)^2-lo^2);grind
 have a:=mono d (fun _=>lo^2*((A n)^2-hi^2)) _ (fun i h=>(lower i h).1)
 have b:=mono d _ (fun _=>hi^2*((A n)^2-lo^2)) (fun i h=>(lower i h).2)
 rw [constant] at a b;rw [window_quad _ _ _ h];dsimp only [lo,hi] at a b;grind
#print axioms band
#print axioms window_quad
end LQG.Geometry.VolumeWindowTrials
