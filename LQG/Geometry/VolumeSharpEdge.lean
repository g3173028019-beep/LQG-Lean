import LQG.Geometry.VolumeDiscreteCrest
/-! Finite, two-sided spectral-edge control. Every state's squared
Rayleigh quotient is bounded above and an explicit physical trial state
comes within the given error below. The statements use rational x4Q
Rayleigh quotients; taking d→∞ and d/(n+1)→0 recovers the sharp edge
|Q|_max/(n+1)^3 → 1/(6√3). -/
namespace LQG.Geometry.VolumeSharpEdge
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.VolumeClassicalEnvelope LQG.Geometry.VolumeWindowAccuracy LQG.Geometry.VolumeDiscreteCrest
open LQG.Geometry.VolumeWindowTrials LQG.Geometry.FourFaceVolumeTrace
set_option maxHeartbeats 1800000
def ray (n:Nat) (f:Nat→Rat) := quad n f f/norm n f
theorem le_cancel {x y b:Rat} (hb:0<b) (h:b*x≤b*y) : x≤y := by
 apply Classical.byContradiction;intro hn
 have z:0<x-y:=by grind
 have p:=OrderedRing.mul_pos hb z;grind

theorem scale3 (n k:Nat) (hk:k≤n) : cell n k≤(A n)^3 := by
 have a:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have b:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have p:=Rat.natCast_le_natCast.mpr hk
 have h:0≤A n-(k:Rat):=by dsimp [A];grind
 have z:=OrderedRing.mul_nonneg h (nn_sq (A n));have q:=OrderedRing.mul_nonneg b (nn_sq (k:Rat))
 unfold cell;grind

theorem state_upper (n k:Nat) (e:isCrest n k) (f:Nat→Rat) (hn:0<norm n f) :
   -(cell n k+(A n)^2/2)≤ray n f ∧ ray n f≤cell n k+(A n)^2/2 := by
 let g:=cell n k
 have r (i:Nat) (_:i≤n) : W n i+W n (i+1)≤(g+(A n)^2/2)*wt i := by
   have h1:=biggest n k i e;have h2:=biggest n k (i+1) e
   change cell n i≤g at h1;change cell n (i+1)≤g at h2
   have w:0≤wt i:=by have h:=wtPos i;grind
   have b:=OrderedRing.mul_le_mul_of_nonneg_left (show cell n i+cell n (i+1)≤2*g by grind) w
   have nn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=i)
   have z:0≤wt i-1:=by unfold wt;grind
   have s:=OrderedRing.mul_nonneg z (nn_sq (A n));have u:=row_sum n i;have p:=nn_sq (i:Rat)
   have half:2*((A n)^2/2)=(A n)^2:=divide _ _ (by decide)
   grind
 have hh:=row_bound n f (g+(A n)^2/2) r
 have div:=divide (quad n f f) (norm n f) (by grind);change norm n f*ray n f=_ at div
 change -(g+_)≤_ ∧ _≤g+_
 constructor <;> apply le_cancel hn <;> grind

theorem upper_square (n:Nat) (f:Nat→Rat) (hn:0<norm n f) :
   27*(ray n f)^2≤4*(A n)^6+27*(A n)^5+27*(A n)^4/4 := by
 obtain ⟨k,hk,he⟩:=exists_crest n
 obtain ⟨h1,h2⟩:=state_upper n k he f hn
 let c:=cell n k;let a:=A n;let g:=c+a^2/2;let x:=ray n f
 have ll:0≤g-x:=by dsimp [g,c,a,x];grind
 have rr:0≤g+x:=by dsimp [g,c,a,x];grind
 have sq:=OrderedRing.mul_nonneg ll rr
 have cp:=peak n k (by omega);have c3:=scale3 n k hk
 have e:=OrderedRing.mul_nonneg (show 0≤a^3-c by dsimp [a,c];grind) (nn_sq a)
 have half:2*(a^2/2)=a^2:=divide _ _ (by decide)
 have q:4*(27*a^4/4)=27*a^4:=divide _ _ (by decide)
 dsimp [g,c,a,x] at sq e half q;grind

theorem trial (n k d:Nat) (hk:k+d≤n) :
 0<norm n (window k d) ∧
 (d:Rat)*(cell n k-2*(A n)^2*d)≤((d:Rat)+1)*ray n (window k d) := by
 have k0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have d0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=d)
 let t:=2*(k:Rat)+d+1
 have t0:0<t:=by dsimp [t];grind
 have h:0<(d:Rat)+1:=by grind
 have normeq:=window_norm n k d hk
 change norm n (window k d)=((d:Rat)+1)*t at normeq
 have normpos:0<norm n (window k d):=normeq ▸ OrderedRing.mul_pos h t0
 have e:=(window_accuracy n k d hk).1
 change ((d:Rat)*t)*(cell n k-2*(A n)^2*d)≤_ at e
 have div:=divide (quad n (window k d) (window k d)) (norm n (window k d)) (by grind)
 change norm n (window k d)*ray n (window k d)= _ at div;rw [normeq] at div
 constructor;exact normpos
 apply le_cancel t0;grind

/-- Explicit lower bound on the edge deficit at window length d. The
condition leaves enough labels above the true (discrete) peak. -/
theorem lower_square (n d:Nat) (hd:3*(d+2)≤n+1) :
 ∃f:Nat→Rat, 0<norm n f ∧
  ((d:Rat)+1)*(4*(A n)^6-27*(ray n f)^2)≤
    ((d:Rat)+1)*4*(A n)^2*(3*(A n)+1)^2+
    54*(A n)^3*((A n)^3+2*(A n)^2*(d:Rat)*((d:Rat)+1)) := by
 obtain ⟨k,hk,he⟩:=exists_crest n
 obtain ⟨pos,b⟩:=trial n k d (room n k d he hd)
 let f:=window k d;let a:=A n;let x:=ray n f;let c:=cell n k;let t:=(d:Rat)+1
 have d0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=d)
 have a0:0≤a:=by dsimp [a,A];have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);grind
 have t0:0≤t:=by dsimp [t];grind
 have c0:0≤c:=(peak n k (by omega)).1
 have cm:=scale3 n k hk
 change c≤a^3 at cm
 let E:=a^3+2*a^2*(d:Rat)*t
 change (d:Rat)*(c-2*a^2*d)≤t*x at b
 have aprox:t*(c-x)≤E := by
   have q:=OrderedRing.mul_nonneg (nn_sq a) d0
   dsimp [E,t] at b ⊢;grind
 have nonneg:0≤E := by
    have s:=nn_sq a
    have p:=OrderedRing.mul_nonneg s a0
    have q:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg s d0) t0
    dsimp [E];grind
 have ex:=OrderedRing.mul_nonneg (show 0≤E-t*(c-x) by grind) c0
 have ec:=OrderedRing.mul_nonneg (show 0≤a^3-c by grind) nonneg
 have sq:=OrderedRing.mul_nonneg t0 (nn_sq (x-c))
 have near:=OrderedRing.mul_le_mul_of_nonneg_left (crest_error n k hk he).2 t0
 change t*(4*a^6-27*c^2)≤t*(4*a^2*(3*a+1)^2) at near
 refine ⟨f,pos,?_⟩
 change t*(4*a^6-27*x^2)≤t*4*a^2*(3*a+1)^2+54*a^3*E;grind
#print axioms upper_square
#print axioms lower_square
end LQG.Geometry.VolumeSharpEdge
