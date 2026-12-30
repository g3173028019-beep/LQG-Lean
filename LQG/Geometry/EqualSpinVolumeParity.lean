import LQG.Geometry.EqualSpinVolumeColumns
/-! Typed zero-mode recurrence of the genuine grasp columns. In the
scaled basis (2k+1)P_k, all odd labels vanish; the even components follow
a positive two-step recurrence. The last row kills it for half-odd j
(n=2j odd) and leaves exactly one dimension for integral j (n even). -/
namespace LQG.Geometry.EqualSpinVolumeParity
open Lean.Grind LQG.Geometry.LegendreSchwingerChart LQG.Geometry.EqualSpinVolumeColumns
set_option maxHeartbeats 1300000
def row (n:Nat) (w:Nat→Rat) : Nat→Rat
 | 0=> -fall n 1*w 1
 | k+1=>rise n k*w k-fall n ((k+2:Nat):Rat)*w (k+2)
def kernel (n:Nat) (w:Nat→Rat) := w (n+1)=0 ∧ ∀r,r≤n→row n w r=0
def seed (n:Nat) : Nat→Rat
 | 0=>1 | 1=>0
 | k+2=>rise n k*seed n k/fall n ((k+2:Nat):Rat)

theorem fall_pos (n k:Nat) : 0<fall n ((k+1:Nat):Rat) := (irreducible n (k+1)).2.1 (by omega)
theorem fall_nz (n k:Nat) : fall n ((k+1:Nat):Rat)≠0 := by have e:=fall_pos n k;grind

theorem seed_step (n k:Nat) : fall n ((k+2:Nat):Rat)*seed n (k+2)=rise n k*seed n k := by
 have h:=Field.mul_inv_cancel (fall_nz n (k+1));rw [seed,Field.div_eq_mul_inv];grind

theorem seed_odd (n m:Nat) : seed n (2*m+1)=0 := by
 induction m with
 | zero=>rfl
 | succ m ih=>
   rw [show 2*(m+1)+1=(2*m+1)+2 by omega]
   apply cancel _ _ _ (fall_nz n (2*m+1+1));rw [seed_step,ih];grind
theorem even_pos (n m:Nat) (h:2*m≤n+1) : 0<seed n (2*m) := by
 induction m with
 | zero=>change (0:Rat)<1;decide
 | succ m ih=>
   have hp:=ih (by omega)
   have ha:0<rise n ((2*m:Nat):Rat) := (irreducible n (2*m)).1 (by omega)
   have hr:=OrderedRing.mul_pos ha hp
   have hs:=seed_step n (2*m)
   have hd:=fall_pos n (2*m+1)
   rw [←hs] at hr;rw [show 2*(m+1)=2*m+2 by omega]
   have e:=OrderedRing.mul_pos_iff.mp hr;grind

theorem row_forces (n:Nat) (w:Nat→Rat) (hz:∀r,r≤n→row n w r=0) (k:Nat) (hk:k≤n+1) :
    w k=w 0*seed n k := by
 have first:w 1=0 := by
   have e:=hz 0 (by omega);unfold row at e
   apply cancel _ _ _ (fall_nz n 0);grind
 have pair (m:Nat) : (m≤n+1→w m=w 0*seed n m) ∧ (m+1≤n+1→w (m+1)=w 0*seed n (m+1)) := by
   induction m with
   | zero=>simp [first,seed]
   | succ m ih=>
     refine ⟨ih.2,?_⟩
     intro hm;have e:=hz (m+1) (by omega);change rise n m*w m-fall n ((m+2:Nat):Rat)*w (m+2)=0 at e
     have s:=seed_step n m
     have p:=ih.1 (by omega)
     apply cancel _ _ _ (fall_nz n (m+1))
     calc _ = rise n m*(w 0*seed n m) := by rw [←p];grind
          _ = w 0*(fall n ((m+2:Nat):Rat)*seed n (m+2)) := by rw [s];grind
          _ = _ := by grind
 exact (pair k).1 hk

theorem even_kernel (m:Nat) (w:Nat→Rat) :
    kernel (2*m) w ↔ ∀k,k≤2*m+1→w k=w 0*seed (2*m) k := by
 constructor
 · intro h;exact row_forces _ w h.2
 · intro h
   constructor
   · rw [h _ (by omega),seed_odd];grind
   · intro r hr;cases r with
     | zero=>simp only [row,h 1 (by omega),seed];grind
     | succ k=>
       simp only [row];rw [h k (by omega),h (k+2) (by omega)]
       calc _ = w 0*(rise ((2*m:Nat):Rat) k*seed (2*m) k-fall ((2*m:Nat):Rat) ((k+2:Nat):Rat)*seed (2*m) (k+2)) := by grind
            _ = 0 := by rw [seed_step];grind

theorem explicit_zero_mode (m:Nat) :
  kernel (2*m) (seed (2*m)) ∧ seed (2*m) 0=1 ∧
    ∀r,2*r≤2*m→0<seed (2*m) (2*r) := by
 refine ⟨(even_kernel _ _).mpr (fun k _=>by change _=1*_;grind),rfl,?_⟩
 intro r hr;exact even_pos _ _ (by omega)

theorem odd_kernel (m:Nat) (w:Nat→Rat) :
    kernel (2*m+1) w ↔ ∀k,k≤2*m+2→w k=0 := by
 constructor
 · intro h
   have e:=row_forces (2*m+1) w h.2
   have ep:=e (2*m+2) (by omega);rw [h.1] at ep
   have hp:=even_pos (2*m+1) (m+1) (by omega)
   rw [show 2*(m+1)=2*m+2 by omega] at hp
   have nz:seed (2*m+1) (2*m+2)≠0 := by grind
   have z:w 0=0 := by apply cancel _ _ _ nz;grind
   intro k hk;rw [e _ hk,z];grind
 · intro h;constructor
   · exact h _ (by omega)
   · intro r hr;cases r with
     | zero=>simp only [row,h 1 (by omega)];grind
     | succ k=>simp only [row,h k (by omega),h (k+2) (by omega)];grind
#print axioms explicit_zero_mode
#print axioms odd_kernel
end LQG.Geometry.EqualSpinVolumeParity
