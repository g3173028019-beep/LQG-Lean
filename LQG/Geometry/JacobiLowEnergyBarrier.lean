import LQG.Geometry.VolumeSpectralPolynomials
/-! A quantitative zero-free interval for a finite bipartite Jacobi path,
proved by the two parity continuants themselves. Handles either parity,
including paths with an exact zero mode. -/
namespace LQG.Geometry.JacobiLowEnergyBarrier
open Lean.Grind Std LQG.Geometry.VolumeSpectralPolynomials
variable {R:Type} [Field R]

def oddScale (L:Nat→R):Nat→R
 | 0=>1
 | i+1=> -(L (2*i+1))*oddScale L i

def position (L:Nat→R) (x:R):Nat→R×R
 | 0=>(1,1)
 | i+1=>let q:=position L x i;let t:=q.2/L (2*i+1);let a:=q.1-x^2*t
         (a,a+L (2*i+2)*t)

theorem real_divide (a b:R) (h:b≠0): b*(a/b)=a := by
 rw [Field.div_eq_mul_inv]
 have h':=Field.mul_inv_cancel h
 calc _=a*(b*b⁻¹):=by grind
      _=a:=by rw [h'];grind

theorem continuants (L:Nat→R) (x:R) (d:Nat) (bound:∀i,i<d→L (2*i+1)≠0):
 poly L x (2*d)=oddScale L d*(position L x d).1 ∧
 poly L x (2*d+1)=x*oddScale L d*(position L x d).2 := by
 induction d with
 | zero=>simp [position,oddScale,poly] <;> grind
 | succ d ih=>
   have prev:=ih (fun i h=>bound i (by omega))
   let s:=oddScale L d;let a:=(position L x d).1;let b:=(position L x d).2
   let c:=L (2*d+1);let e:=L (2*d+2);let t:=b/c
   have mul:c*t=b:=real_divide b c (bound d (by omega))
   have d0:poly L x (2*d)=s*a:=prev.1
   have d1:poly L x (2*d+1)=x*s*b:=prev.2
   have d2:poly L x (2*d+2)=(-c*s)*(a-x^2*t):=by
     rw [poly,d0,d1]
     change x*(x*s*b)-c*(s*a)=_
     rw [←mul];grind
   have d3:poly L x ((2*d+1)+2)=x*(-c*s)*(a-x^2*t+e*t):=by
     rw [poly,d2,d1]
     change x*((-c*s)*(a-x^2*t))-e*(x*s*b)=_
     rw [←mul];grind
   constructor
   · rw [show 2*(d+1)=2*d+2 by omega];exact d2
   · rw [show 2*(d+1)+1=(2*d+1)+2 by omega];exact d3

theorem scale_ne (L:Nat→R) (d:Nat) (h:∀i,i<d→L (2*i+1)≠0):oddScale L d≠0 := by
 induction d with
 | zero=>exact Ne.symm Field.zero_ne_one
 | succ d ih=>
   have pr:=ih (fun i q=>h i (by omega));have cur:=h d (by omega)
   intro z
   change -(L (2*d+1))*oddScale L d=0 at z
   have iz:=congrArg (fun z:R=>z*(L (2*d+1))⁻¹) z
   have inv:=Field.mul_inv_cancel cur
   apply pr;calc _=oddScale L d*(L (2*d+1)*(L (2*d+1))⁻¹):=by rw [inv];grind
                 _=_:=by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem super_barrier (L w budget:Nat→R) (x:R) (d:Nat)
 (odd:∀i,i<d→0<L (2*i+1)) (even:∀i,i<d→0≤L (2*i+2))
 (zeroB:budget 0=0) (addB:∀i,i<d→budget (i+1)=budget i+w i)
 (first:0<d→1≤L 1*w 0)
 (next:∀i,i+1<d→1+L (2*i+2)*w i≤L (2*(i+1)+1)*w (i+1))
 (small:∀i,i≤d→0<1-x^2*budget i) :
 ∀i,i≤d→ 1-x^2*budget i≤(position L x i).1 ∧ (position L x i).1≤1 ∧
    0<(position L x i).1 ∧ 0<(position L x i).2 ∧
    (i<d→(position L x i).2≤L (2*i+1)*w i) := by
 intro i
 induction i with
 | zero=>
   intro _
   simp only [position,zeroB]
   refine ⟨by grind,by grind,by grind,by grind,?_⟩
   intro h;have e:=first h;change 1≤L 1*w 0;grind
 | succ i ih=>
   intro hi
   have hi':i<d:=by omega
   let a:=(position L x i).1;let b:=(position L x i).2
   let c:=L (2*i+1);let e:=L (2*i+2);let t:=b/c;let y:=a-x^2*t
   have ⟨lo,top,ap,bp,old⟩:=ih (by omega)
   change 1-x^2*budget i≤a at lo;change a≤1 at top;change 0<b at bp
   have cap:b≤c*w i:=old hi'
   have cp:0<c:=odd i hi';have en:0≤e:=even i hi'
   have M:c*t=b:=real_divide b c (by grind)
   have tp:0<t:=by
     apply Classical.byContradiction;intro no
     have z:=OrderedRing.mul_nonneg (show 0≤c by grind) (show 0≤ -t by grind);grind
   have tw:t≤w i:=by
     apply Classical.byContradiction;intro no
     have z:=OrderedRing.mul_pos cp (show 0<t-w i by grind);grind
   have x2:0≤x^2:=by
     by_cases hx:0≤x
     · have z:=OrderedRing.mul_nonneg hx hx;grind
     · have z:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind
   have z:=OrderedRing.mul_nonneg x2 (show 0≤w i-t by grind)
   have z':=OrderedRing.mul_nonneg x2 (show 0≤t by grind)
   have r:1-x^2*budget (i+1)≤y:=by rw [addB i hi'];dsimp [y];grind
   have yp:0<y:=by have sm:=small (i+1) hi;grind
   have yt:y≤1:=by dsimp [y];grind
   have et:=OrderedRing.mul_nonneg en (show 0≤t by grind)
   change 1-x^2*budget (i+1)≤y ∧ y≤1 ∧ 0<y ∧ 0<y+e*t ∧ _
   refine ⟨r,yt,yp,by grind,?_⟩
   intro j
   have n:=next i j
   have z:=OrderedRing.mul_nonneg en (show 0≤w i-t by grind)
   change y+e*t≤L (2*(i+1)+1)*w (i+1)
   change 1+e*w i≤L (2*(i+1)+1)*w (i+1) at n
   grind

theorem barrier (L w budget:Nat→R) (x:R) (d:Nat)
 (odd:∀i,i<d→0<L (2*i+1)) (even:∀i,i<d→0≤L (2*i+2))
 (zeroB:budget 0=0) (addB:∀i,i<d→budget (i+1)=budget i+w i)
 (first:0<d→L 1*w 0=1)
 (next:∀i,i+1<d→L (2*(i+1)+1)*w (i+1)=1+L (2*i+2)*w i)
 (small:∀i,i≤d→0<1-x^2*budget i) :
 ∀i,i≤d→ 1-x^2*budget i≤(position L x i).1 ∧ (position L x i).1≤1 ∧
    0<(position L x i).1 ∧ 0<(position L x i).2 ∧
    (i<d→(position L x i).2≤L (2*i+1)*w i) := by
 apply super_barrier L w budget x d odd even zeroB addB _ _ small
 · intro h;rw [first h];grind
 · intro i h;rw [next i h];grind

#print axioms continuants
#print axioms barrier
end LQG.Geometry.JacobiLowEnergyBarrier
