import LQG.Geometry.EqualSpinVolumeSynthesis
/-! Exact arbitrary equal-spin parity for the measured oriented volume.
The zero test below uses successive *actual mixed spinor actions* on the
synthesized polynomials and all boundary evaluations. Coordinate
uniqueness and surjectivity prevent hidden solutions from basis choice. -/
namespace LQG.Geometry.EqualSpinPhysicalNullity
open Lean.Grind LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.EqualSpinVolumeParity
open LQG.Geometry.EqualSpinVolumeSynthesis LQG.Geometry.ShapePolynomialUniqueness
open LQG.Geometry.SchwingerShapeReduction
set_option maxHeartbeats 1700000

theorem recover_all (m:Nat) (f:Nat→Rat) : ∃g,∀r,r<m→synth m g r=f r := by
 induction m generalizing f with
 | zero=>exact ⟨fun _=>0,fun _ h=>False.elim (by omega)⟩
 | succ m ih=>
   let c:=f m/(P m m)
   have cn:c*P m m=f m := by
     have e:=Field.mul_inv_cancel (leading_nonzero m);dsimp [c];rw [Field.div_eq_mul_inv];grind
   obtain ⟨t,ht⟩:=ih (fun r=>f r-c*P m r)
   let g:=fun k=>if k=m then c else t k
   have eq (r:Nat) : synth m g r=synth m t r := by
     unfold synth;apply sum_congr;intro k hk;simp [g,show k≠m by omega]
   refine ⟨g,?_⟩;intro r hr
   change synth m g r+g m*P m r=f r
   rw [eq];simp only [g,if_pos rfl]
   by_cases h:r=m
   · subst r;rw [outside m m t (by omega),cn];grind
   · rw [ht r (by omega)];grind

theorem scaled_onto (n:Nat) (f:Nat→Rat) : ∃w, w (n+1)=0 ∧ ∀r,r≤n→synth (n+1) (weights w) r=f r := by
 obtain ⟨g,h⟩:=recover_all (n+1) f
 let w:=fun k:Nat=>if k≤n then g k/(2*(k:Rat)+1) else 0
 have eq (k:Nat) (hk:k≤n) : weights w k=g k := by
   have nn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
   have nz:2*(k:Rat)+1≠0 := by grind
   have e:=Field.mul_inv_cancel nz;unfold weights w;rw [if_pos hk,Field.div_eq_mul_inv];grind
 refine ⟨w,by simp [w,show ¬n+1≤n by omega],?_⟩;intro r hr;rw [←h r (by omega)]
 unfold synth;apply sum_congr;intro k hk;rw [eq k (by omega)]

def response (n:Nat) (w:Nat→Rat) (z:Boundary Rat) :=
 let g:=synth (n+1) (weights w)
 pairAct z .ab (packet n (yApply n g) (n+1))-pairAct z .ac (packet n (xApply n g) (n+1))

theorem physical_read (n:Nat) (w:Nat→Rat) (end0:w (n+1)=0) (z:Boundary Rat) :
 response n w z=eval n (synth (n+1) (row n w)) z := by
 let g:=synth (n+1) (weights w)
 have ye:yApply n g (n+1)=0 := by
   have endg:g (n+1)=0 := outside _ _ _ (by omega)
   change ((n:Rat)+1)*(2*(n:Rat)-n)*g (n+1)+((n:Rat)-n)^2*g n=0
   rw [endg];grind
 change pairAct z .ab (packet n (yApply n g) (n+1))-pairAct z .ac (packet n (xApply n g) (n+1))=_
 rw [x_transfer _ _ _ ye,y_transfer];unfold eval
 calc _=sums (n+1) (fun r=>(xApply n (yApply n g) r-yApply n (xApply n g) r)*F n r z) := by
       let a:=fun r=>xApply n (yApply n g) r*F n r z
       let b:=fun r=>yApply n (xApply n g) r*F n r z
       have e:sums (n+1) (fun r=>a r+(-1)*b r)=sums (n+1) a-sums (n+1) b := by rw [sum_add,sum_scale];grind
       rw [←e];apply sum_congr;intro r _;dsimp [a,b];grind
      _ = _ := by apply sum_congr;intro r _;rw [←assembled n w end0 r];rfl

theorem read_iff (n:Nat) (w:Nat→Rat) (end0:w (n+1)=0) :
 (∀z:Boundary Rat,response n w z=0) ↔ kernel n w := by
 constructor
 · intro h
   have q:=chart_unique n (synth (n+1) (row n w)) (fun z=>(physical_read n w end0 z).symm.trans (h z))
   have c:=undo (n+1) (row n w) (fun r hr=>q r (by omega))
   exact ⟨end0,fun r hr=>c r (by omega)⟩
 · intro h z
   rw [physical_read _ _ end0];unfold eval;apply zero_sum;intro k _
   have e:synth (n+1) (row n w) k=0 := by
     unfold synth;apply zero_sum;intro i hi;rw [h.2 i (by omega)];grind
   rw [e];grind

theorem integer_spin (m:Nat) (w:Nat→Rat) (he:w (2*m+1)=0) :
 (∀z,response (2*m) w z=0) ↔ ∀k,k≤2*m+1→w k=w 0*seed (2*m) k :=
 (read_iff _ _ he).trans (even_kernel m w)

theorem half_odd_spin (m:Nat) (w:Nat→Rat) (he:w (2*m+2)=0) :
 (∀z,response (2*m+1) w z=0) ↔ ∀k,k≤2*m+2→w k=0 :=
 (read_iff _ _ he).trans (odd_kernel m w)
#print axioms integer_spin
#print axioms half_odd_spin
#print axioms scaled_onto
end LQG.Geometry.EqualSpinPhysicalNullity
