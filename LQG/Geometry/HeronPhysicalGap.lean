import LQG.Geometry.HeronCutEstimates
import LQG.Geometry.PairedPhysicalGap
/-! Generic Heron matrix, not just the equal-pair specialization. For
arbitrary unequal four-spin data and either cut parity, its NONZERO
physical orientation roots satisfy 16x² ≥ (1+k_max)² with x=4Q. The
identification of Heron's matrix for generic spins uses the standard
spin-1 reduced SU(2) tensor calculation (see the companion physics note). -/
namespace LQG.Geometry.HeronPhysicalGap
open Lean.Grind Std LQG.Geometry.HeronCutEstimates
open LQG.Geometry.PairedInverseBudget (count weight rec harmonic sum_le reverse_weights)
open LQG.Geometry.FourFaceFiniteTransform (sums sum_scale)
open LQG.Geometry.VolumeClassicalEnvelope (sqmon nn_sq)
open LQG.Geometry.HermitianSpinorCriterion LQG.Geometry.JacobiLowEnergyBarrier
open LQG.Geometry.VolumeSpectralPolynomials
open LQG.Geometry.PairedPhysicalGap (monotone nonnegative_square nonzero_product inc_sixteen)
theorem row_bound {n:Nat} (P:Cut n) (i:Nat) (hi:i<count n):
 (A P)^2*W P i≤8*weight (count n-i) := by
 let t:Rat:=((count n-i:Nat):Rat);let s:=2*i+1
 have st:s≤n:=by dsimp [s];unfold count at hi;omega
 have t0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=count n-i)
 have le:t≤(n:Rat)+1-(s:Rat):=by
   have h:=Rat.natCast_le_natCast.mpr (show (count n-i)+s≤n+1 by dsimp [s];unfold count at hi ⊢;omega)
   simp only [Semiring.natCast_add,Semiring.natCast_succ] at h
   dsimp [t];grind
 have g:=(gpos P s (by dsimp [s];omega) st).2
 have sq:=sqmon t0 le
 have c:=OrderedRing.mul_nonneg sq (nn_sq (A P))
 have w:=row_value P i hi
 change G P s*W P i=H i ∧ 0≤W P i at w
 have z:=OrderedRing.mul_nonneg (show 0≤G P s-(A P)^2*t^2 by grind) w.2
 have h:=(H_limits i).2
 have s1:(A P)^2*t^2*W P i≤8:=by grind
 have iv:=inv_id (count n-i) (by omega)
 change t^2*weight (count n-i)=1 at iv
 have fin:=OrderedRing.mul_nonneg (show 0≤8-(A P)^2*t^2*W P i by grind) (nn_sq (rec (count n-i)))
 change 0≤(8-(A P)^2*t^2*W P i)*weight (count n-i) at fin
 have eq:((A P)^2*t^2*W P i)*weight (count n-i)=(A P)^2*W P i := by
   calc _=(A P)^2*W P i*(t^2*weight (count n-i)):=by grind
        _=_:=by rw [iv];grind
 grind

theorem uniform_budget {n:Nat} (P:Cut n):
 (A P)^2*budget P (count n)≤16 := by
 have row:=sum_le (count n) (fun i=>(A P)^2*W P i) (fun i=>8*weight (count n-i)) (row_bound P)
 rw [sum_scale,sum_scale,reverse_weights] at row
 have h:=harmonic (count n);change (A P)^2*sums (count n) (W P)≤16;grind

theorem prefix_cap {n:Nat} (P:Cut n) (i:Nat) (hi:i≤count n):budget P i≤budget P (count n) := by
 have inc (k:Nat) (hk:i≤k) (h:k≤count n):budget P i≤budget P k := by
  induction k with
  | zero=>
    have e:i=0:=by omega
    rw [e];grind
  | succ k ih=>
    by_cases eq:i=k+1
    · rw [eq];grind
    · have z:=ih (by omega) (by omega);have w:=(row_value P k (by omega)).2
      change budget P i≤budget P k+W P k;grind
 exact inc _ hi (by omega)

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem genuine_root_gap {n:Nat} (P:Cut n) (e:Inclusion Rat R) (pos:∀q:Rat,0<q→0<e.f q)
 (x:R) (nz:x≠0) (root:poly (fun k=>e.f (L P k)) x (n+1)=0) : (e.f (A P))^2≤16*x^2 := by
 let d:=count n;let l:=fun k=>e.f (L P k)
 let w:=fun k=>e.f (W P k);let B:=fun k=>e.f (budget P k)
 have odds (i:Nat) (h:i<d):0<l (2*i+1):=by
  have a:=(increasing P (2*i+1) (2*i+1) (by omega) (by omega)).1
  have b:=(gpos P (2*i+1) (by omega) (by dsimp [d,count] at h;omega)).1
  exact pos _ (OrderedRing.mul_pos a b)
 have evens (i:Nat) (h:i<d):0≤l (2*i+2):=by
  have a:=(increasing P (2*i+2) (2*i+2) (by omega) (by omega)).1
  have b:=(decreasing P (2*i+2) (2*i+2) (by omega) (by omega) (by dsimp [d,count] at h;omega)).1
  have z:=monotone e pos _ _ (OrderedRing.mul_nonneg (show 0≤F P (2*i+2) by grind) b)
  rw [e.zero] at z;exact z
 have z:B 0=0:=e.zero
 have add (i:Nat) (_:i<d):B (i+1)=B i+w i:=e.add _ _
 have f (h:0<d):1≤l 1*w 0:=by
   have q:=monotone e pos _ _ (start P h)
   simpa only [e.one,e.mul,l,w] using q
 have nx (i:Nat) (h:i+1<d):1+l (2*i+2)*w i≤l (2*(i+1)+1)*w (i+1):=by
   have q:=monotone e pos _ _ (next_row P i h)
   simpa only [e.one,e.add,e.mul,l,w] using q
 have x2:=nonnegative_square x
 have lower:1≤x^2*B d:=by
   apply Classical.byContradiction;intro no
   have sm (i:Nat) (h:i≤d):0<1-x^2*B i:=by
    have zz:=monotone e pos _ _ (prefix_cap P i h)
    change B i≤B d at zz
    have yy:=OrderedRing.mul_nonneg x2 (show 0≤B d-B i by grind);grind
   have H:=super_barrier l w B x d odds evens z add f nx sm d (by omega)
   have ne (i:Nat) (h:i<d):l (2*i+1)≠0:=by have y:=odds i h;grind
   have k:=continuants l x d ne;have ss:=scale_ne l d ne
   have ae:(position l x d).1≠0:=by have y:=H.2.2.1;grind
   have be:(position l x d).2≠0:=by have y:=H.2.2.2.1;grind
   change poly l x (n+1)=0 at root
   by_cases q:n+1=2*d
   · rw [q,k.1] at root;exact nonzero_product _ _ ss ae root
   · have r:n+1=2*d+1:=by dsimp [d,count] at *;omega
     rw [r,k.2] at root;exact nonzero_product _ _ (nonzero_product _ _ nz ss) be root
 have upper:=monotone e pos _ _ (uniform_budget P)
 rw [e.mul,inc_sq,inc_sixteen] at upper
 let a:=e.f (A P);change (a*a)*B d≤16 at upper
 have u:=OrderedRing.mul_nonneg (nonnegative_square a) (show 0≤x^2*B d-1 by grind)
 have v:=OrderedRing.mul_nonneg x2 (show 0≤16-a*a*B d by grind)
 change a^2≤16*x^2;grind
#print axioms row_bound
#print axioms genuine_root_gap
end LQG.Geometry.HeronPhysicalGap
