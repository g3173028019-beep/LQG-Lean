import LQG.Geometry.MirrorHaarGeometry
/-! From the exact quaternion mirror expression to a uniform bound on the
full many-body **integrand**. Includes the finite arithmetic–geometric
mean proved without real-analysis libraries and without a dimension cut. -/
namespace LQG.Geometry.MirrorProductEnvelope
open Std Lean.Grind
open LQG.Geometry.HaarTangentGeometry LQG.Geometry.MirrorHaarGeometry
open LQG.Geometry.CoherentGaussSupport (CSpin)
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def total (q:R):Nat→R | 0=>0 | n+1=>q+total q n
theorem pick {a:R} {xs:List R} (h:a∈xs):∃l:List R,l.length+1=xs.length ∧ xs.sum=a+l.sum ∧
 xs.prod=a*l.prod ∧ ∀x∈l,x∈xs:=by
 induction xs with
 | nil=>simp at h
 | cons b xs ih=>
  rcases List.mem_cons.mp h with rfl|h'
  · exact ⟨xs,rfl,rfl,rfl,fun _ hh=>.tail _ hh⟩
  · obtain ⟨l,len,s,p,k⟩:=ih h'
    refine ⟨b::l,by simp only [List.length_cons];omega,?_,?_,?_⟩
    · simp only [List.sum_cons];rw [s];grind
    · simp only [List.prod_cons];rw [p];grind
    · intro x hx;rcases List.mem_cons.mp hx with rfl|u;exact .head _;exact .tail _ (k x u)
theorem above (c:R) (l:List R) (h:∀x∈l,c≤x):total c l.length≤l.sum:=by
 induction l with
 | nil=>simp [total]
 | cons x t ih=>
  have a:=h x (.head _);have e:=ih (fun y z=>h y (.tail _ z))
  simp only [List.length_cons,List.sum_cons,total];grind
theorem prodpos (l:List R) (h:∀x∈l,0≤x):0≤l.prod:=by
 induction l with
 | nil=>have z:=OrderedRing.zero_lt_one (R:=R);simp;grind
 | cons x t ih=>exact OrderedRing.mul_nonneg (h x (.head _)) (ih (fun y hy=>h y (.tail _ hy)))
theorem cap (c:R) (l:List R) (hc:0≤c) (h:∀x∈l,0≤x ∧ x≤c):l.prod≤c^l.length:=by
 induction l with
 | nil=>simp [Semiring.pow_zero]
 | cons x t ih=>
  have a:=h x (.head _);have e:=ih (fun y z=>h y (.tail _ z))
  have b:=prodpos t (fun y hy=>(h y (.tail _ hy)).1)
  have k:=OrderedRing.mul_nonneg (show 0≤c-x by grind) b
  have v:=OrderedRing.mul_nonneg hc (show 0≤c^t.length-t.prod by grind)
  simp only [List.prod_cons,List.length_cons,Semiring.pow_succ];grind

theorem agm (c:R) (hc:0≤c) (l:List R) (hn:∀x∈l,0≤x) (hs:l.sum≤total c l.length):
 l.prod≤c^l.length := by
 have key (n:Nat):∀s:List R,s.length=n→(∀x∈s,0≤x)→s.sum≤total c n→s.prod≤c^n:=by
  induction n with
  | zero=>
   intro s sl z h
   have e:=List.length_eq_zero_iff.mp sl
   simp [e,Semiring.pow_zero]
  | succ n ih=>
   intro s sl pos sum
   by_cases small:∀x∈s,x≤c
   · rw [←sl];exact cap c s hc (fun x hx=>⟨pos x hx,small x hx⟩)
   · obtain ⟨a,ha,over⟩:∃a∈s,c<a:=by
       apply Classical.byContradiction;intro h;apply small;intro x hx
       by_cases u:x≤c;exact u;exact False.elim (h ⟨x,hx,by grind⟩)
     obtain ⟨u,lu,su,pu,mu⟩:=pick ha
     have ulen:u.length=n:=by omega
     obtain ⟨b,hb,under⟩:∃b∈u,b<c:=by
       apply Classical.byContradiction;intro h
       have z:=above c u (by intro x hx;by_cases x0:c≤x;exact x0;exact False.elim (h ⟨x,hx,by grind⟩))
       rw [ulen] at z;simp only [total] at sum;grind
     obtain ⟨v,lv,sv,pv,mv⟩:=pick hb
     have vn:∀x∈v,0≤x:=fun x hx=>pos x (mu x (mv x hx))
     have bp:=pos b (mu b hb)
     have vl:v.length+1=n:=by omega
     have le:0≤a+b-c:=by grind
     have f:=ih ((a+b-c)::v) vl (by intro x hh;rcases List.mem_cons.mp hh with rfl|h;exact le;exact vn x h)
       (by simp only [List.sum_cons];simp only [total] at sum;grind)
     have vp:=prodpos v vn
     have d:=OrderedRing.mul_nonneg (show 0≤a-c by grind) (show 0≤c-b by grind)
     have d':=OrderedRing.mul_nonneg (show 0≤(a+b-c)*c-a*b by grind) vp
     have scaled:=OrderedRing.mul_nonneg hc (show 0≤c^n-(a+b-c)*v.prod by change (a+b-c)*v.prod≤c^n at f;grind)
     rw [pu,pv,Semiring.pow_succ];grind
 exact key l.length l rfl hn hs

def localSq (a:R) (b:V R) (u:CSpin R):R:=qnorm (inner u (haarAction a b (mirror u)))
def frame (s:List (CSpin R)) (t:V R):R:=(s.map (fun u=>(dot (bloch u) t)^2)).sum
theorem sum_rule (s:List (CSpin R)) (a:R) (b:V R) (unit:∀u∈s,spinNorm u=1):
 (s.map (localSq a b)).sum+frame s (axis a b)=total (norm (axis a b)) s.length := by
 induction s with
 | nil=>simp [frame,total] <;> grind
 | cons u s ih=>
  have z:=ih (fun v hv=>unit v (.tail _ hv))
  have e:=cross_overlap u a b;rw [unit u (.head _)] at e
  change localSq a b u=_ at e
  simp only [List.map_cons,List.sum_cons,frame,List.length_cons,total] at *;grind

/-- With c=1−lambda_min/M, the premises follow from the lower frame
eigenvalue and the unit quaternion. The LHS is the true tensor-product
squared modulus, not a product of independent outcome probabilities. -/
theorem integrand (s:List (CSpin R)) (a:R) (b:V R) (c:R) (hc:0≤c) (unit:∀u∈s,spinNorm u=1)
 (upper:total (norm (axis a b)) s.length-frame s (axis a b)≤total c s.length):
 (s.map (localSq a b)).prod≤c^s.length := by
 have tr:=sum_rule s a b unit
 have z:=agm c hc (s.map (localSq a b)) (by
   intro x hx;obtain ⟨u,_,rfl⟩:=List.mem_map.mp hx
   have p:=OrderedRing.sq_nonneg (a:=(inner u (haarAction a b (mirror u))).1)
   have q:=OrderedRing.sq_nonneg (a:=(inner u (haarAction a b (mirror u))).2)
   unfold localSq qnorm;grind)
   (by rw [List.length_map];grind)
 rw [List.length_map] at z;exact z
#print axioms agm
#print axioms integrand
end LQG.Geometry.MirrorProductEnvelope
