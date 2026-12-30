import LQG.Geometry.SingletPairVolumeResponse
import LQG.Geometry.CyclicTangentVolume
/-! A genuine positive rescaling of two appended tangents is invisible
to the entire signed AL operator on their magnetic singlet sector,
for arbitrary node valence, edge spins, and old embedding. -/
namespace LQG.Geometry.CollinearPairVolumeTransfer
open Lean.Grind Std
open LQG.Geometry.CyclicTangentVolume (Ray det orientation)
open LQG.Geometry.SingletPairVolumeResponse (raw)
open LQG.Geometry.OrientedTripleIncidence
open LQG.Geometry.CollectiveFluxBrackets (flux)
open LQG.Geometry.LabeledPauliEdges (Wf Config)
variable {A X R K:Type} [DecidableEq A] [CommRing R] [Field K] [LE K] [LT K] [DecidableLT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def times (a:K) (t:Ray K):Ray K:=(a*t.1,a*t.2.1,a*t.2.2)
theorem rescaled (x y z:Ray K) (a:K) (p:0<a):orientation (R:=R) x y (times a z)=orientation x y z:=by
 have E:det x y (times a z)=a*det x y z:=by unfold det times;grind
 unfold orientation;rw [E]
 by_cases h:0<det x y z
 · have P:=OrderedRing.mul_pos p h;simp [P,h]
 · by_cases g:det x y z<0
   · have N:=OrderedRing.mul_pos p (show 0< -det x y z by grind)
     have m:a*det x y z<0:=by grind; 
     simp [h,g,m,show ¬0<a*det x y z by grind]
   · have e:det x y z=0:=by grind
     simp [e,Semiring.mul_zero]
theorem tangent_repeat (x z:Ray K) (a:K):orientation (R:=R) x z (times a z)=0:=by
 have E:det x z (times a z)=0:=by unfold det times;grind
 unfold orientation;rw [E];split <;> first | grind | (split <;> grind)
theorem pair_zero (l:List X):pairs l (fun _ _=>(0:R))=0:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [pairs,zeros l _ (fun _ _=>rfl),ih];grind
theorem transparent (i:R) (ii:i*i= -1) (l:List X) (p m:X) (V:X→List A) (t:X→Ray K)
 (a:K) (pos:0<a) (sameRay:t m=times a (t p)) (np:(V p).Nodup)
 (f:Wf A R) (closure:∀k,flux i (V p++V m) k f=fun _=>0) (s:Config A):
 raw i (l++[p,m]) V (fun x y z=>orientation (t x) (t y) (t z)) f s=
 raw i l V (fun x y z=>orientation (t x) (t y) (t z)) f s:=by
 rw [LQG.Geometry.SingletPairVolumeResponse.response i ii _ _ _ _ _ np _ closure _]
 have W (x y:X):orientation (R:=R) (t x) (t y) (t p)-orientation (t x) (t y) (t m)=0:=by
   rw [sameRay,rescaled _ _ _ _ pos];grind
 have Z (x:X):orientation (R:=R) (t x) (t p) (t m)=0:=by rw [sameRay,tangent_repeat]
 simp only [W,Z,Semiring.mul_zero,Semiring.zero_mul,pair_zero,zeros l _ (fun _ _=>rfl)];grind
#print axioms transparent
end LQG.Geometry.CollinearPairVolumeTransfer
