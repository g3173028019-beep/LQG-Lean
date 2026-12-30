import LQG.Continuum.ClockTraceRankRigidity
/-! A pressure-independent three-clock test. A bulk shift multiplies
M_j by a freely varying b^j; the effective rank M1²/M2 and relative
Hankel gap M1 M3/M2²-1 do not change. Saturating the gap forces one
nonzero modulus, with actual integer multiplicity, to every longer
integer clock. Near saturation has a dimension-free integer-rank bound. -/
namespace LQG.Continuum.TraceRigidity
open Std Lean.Grind SpectralTail
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem scale_power (x:R)(L:List R)(p:Nat):
 totalPower p (L.map (fun y=>x*y))=x^p*totalPower p L:=by
 induction L with
 | nil=>simp only [List.map_nil,totalPower];grind
 | cons y L ih=>simp only [List.map_cons,totalPower,CommSemiring.mul_pow,ih];grind
private theorem rescale_bound (A B C K t:R)(G:t*B=A)
 (b:(t*A-K)^2 ≤ 4*(t*A)*(t^3*C-2*(t^2*B)+t*A)):
 (A^2-K*B)^2*B^2 ≤ 4*A^4*(A*C-B^2):=by
 subst A
 have q:0 ≤ B^4:=by have h:=OrderedRing.sq_nonneg (a:=B^2);grind
 have h:=OrderedRing.mul_le_mul_of_nonneg_right b q
 grind

/-- t = M1/M2 whenever M2 is nonzero. K counts weights at least the
half line M2/(2 M1). No pressure estimate appears. -/
theorem pressure_free_rank (L:List R)(pos:∀x∈L,0 ≤ x)(t:R)(tp:0 ≤ t)
 (scale:t*totalPower 2 L=totalPower 1 L):
 let M:=fun q=>totalPower q L
 let K:=rank (L.map (fun x=>t*x))
 (M 1^2-(K:R)*M 2)^2*M 2^2 ≤ 4*(M 1)^4*(M 1*M 3-M 2^2):=by
 let xs:=L.map (fun x=>t*x)
 have P:∀x∈xs,0 ≤ x:=by
   intro x hx;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
   exact OrderedRing.mul_nonneg tp (pos y hy)
 have b:=three_trace_rank xs P
 dsimp only [xs] at b
 simp only [scale_power,Semiring.pow_one] at b
 exact rescale_bound _ _ _ _ _ scale b

def countPos:List R→Nat
 | []=>0
 | x::L=>if x ≤ 0 then countPos L else countPos L+1
private theorem mass_square (L:List R)(r:R):
 integ (fun x=>x*(x-r)^2) L=totalPower 3 L-2*r*totalPower 2 L+r^2*totalPower 1 L:=by
 induction L with
 | nil=>simp only [integ,totalPower];grind
 | cons x L ih=>simp only [integ,totalPower,Semiring.pow_one,ih];grind
private theorem positive_terms (L:List R)(f:R→R)(pos:∀x∈L,0 ≤ f x):
 0 ≤ integ f L ∧ (integ f L=0→∀x∈L,f x=0):=by
 induction L with
 | nil=>simp only [integ,List.not_mem_nil];grind
 | cons y L ih=>
   have pp:∀x∈L,0 ≤ f x:=fun x q=>pos x (by simp [q])
   have h:=ih pp;have Y:=pos y (by simp)
   simp only [integ,List.mem_cons];grind
private theorem binary_trace (L:List R)(r:R)(P:∀x∈L,0 ≤ x)(h:∀x∈L,x=0 ∨ x=r)(q:Nat):
 totalPower (q+1) L=(countPos L:R)*r^(q+1):=by
 induction L with
 | nil=>simp only [totalPower,countPos,Semiring.natCast_zero];grind
 | cons x L ih=>
   have p:=P x (by simp)
   have X:=h x (by simp)
   have v:=ih (fun y b=>P y (by simp [b])) (fun y b=>h y (by simp [b]))
   by_cases z:x ≤ 0
   · have x0:x=0:=by grind
     subst x
     simp only [totalPower,countPos,z,ite_true,v,Semiring.pow_succ,Semiring.mul_zero];grind
   · have xr:x=r:=by grind
     simp only [totalPower,countPos,z,ite_false,v,Semiring.natCast_succ];grind

theorem saturated_all_clocks (L:List R)(P:∀x∈L,0 ≤ x)(r:R)
 (mpos:0<totalPower 1 L)(e:r*totalPower 1 L=totalPower 2 L)
 (sat:totalPower 1 L*totalPower 3 L=(totalPower 2 L)^2):
 (∀x∈L,x=0 ∨ x=r) ∧ ∀q:Nat,totalPower (q+1) L=(countPos L:R)*r^(q+1):=by
 let D:=integ (fun x=>x*(x-r)^2) L
 have N:=positive_terms L (fun x=>x*(x-r)^2) (fun x hx=>OrderedRing.mul_nonneg (P x hx) OrderedRing.sq_nonneg)
 have gh:totalPower 1 L*D=0:=by
   dsimp only [D];rw [mass_square,←e];rw [←e] at sat;grind
 have z:D=0:=by
   by_cases h:D=0
   · exact h
   · have dpos:0<D:=by change 0 ≤ D ∧ _ at N;grind
     have bad:=OrderedRing.mul_pos mpos dpos;grind
 have two:∀x∈L,x=0 ∨ x=r:=by
   intro x hx;have z0:=N.2 z x hx
   have xp:=P x hx
   by_cases x0:x=0
   · exact Or.inl x0
   · right
     by_cases xr:x=r
     · exact xr
     · have d:0 < x:=by grind
       have k:=OrderedRing.sq_pos (show x-r≠0 by grind)
       have bad:=OrderedRing.mul_pos d k;grind
 exact ⟨two,fun q=>binary_trace L r P two q⟩
#print axioms pressure_free_rank
#print axioms saturated_all_clocks
end LQG.Continuum.TraceRigidity
