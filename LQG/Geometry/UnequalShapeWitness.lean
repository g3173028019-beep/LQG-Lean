import LQG.Geometry.UnequalShapeEnvelope
import LQG.Geometry.EqualSpinCoherentRank
/-! Construct labelled matching representatives for every surviving
cross-ratio monomial at four heterogeneous spins. Admissibility is
entirely in terms of raw physical labels, not an assumed perfect matching. -/
namespace LQG.Geometry.UnequalShapeWitness
open Lean.Grind Std LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.FourFaceHaarSpan
open LQG.Geometry.EqualSpinCoherentRank
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourFaceMatchingSpace
variable {R:Type} [CommRing R]
def chain (m:Spins) := (List.replicate (off m .ab) (edgeEnds .ab))++
 List.replicate (off m .ac) (edgeEnds .ac)++List.replicate (off m .ad) (edgeEnds .ad)++
 List.replicate (off m .bc) (edgeEnds .bc)++List.replicate (off m .bd) (edgeEnds .bd)++
 List.replicate (off m .cd) (edgeEnds .cd)
def seed (m:Spins) (a b:Nat):=chain m++witness a b
def total (m:Spins) (T:Nat):Prop:=m .a+m .b+m .c+m .d=2*T
def admissible (m:Spins) (T:Nat):Prop:=total m T ∧ ∀i,m i≤T

theorem half_off (m:Spins) (T:Nat) (h:total m T) (e:Edge):
 off m e=m (edgeEnds e).1 + m (edgeEnds e).2 - T := by
 unfold total at h;cases e <;> simp only [off,edgeEnds,opp] <;> omega
def incidentCount (m:Spins):Leg→Nat
 | .a=>off m .ab+off m .ac+off m .ad
 | .b=>off m .ab+off m .bc+off m .bd
 | .c=>off m .ac+off m .bc+off m .cd
 | .d=>off m .ad+off m .bd+off m .cd
theorem regular_residue (m:Spins) (T:Nat) (h:admissible m T) (i:Leg):
 incidentCount m i+rankDegree m=m i := by
 obtain ⟨t,ok⟩:=h;have a:=ok .a;have b:=ok .b;have c:=ok .c;have d:=ok .d
 have o:=half_off m T t;unfold total at t
 cases i <;> simp only [incidentCount,rankDegree,o,edgeEnds] <;> omega
/-- Geometric polygon and parity decide the dimension without sorting
the input. N=min(all four occupancies and their complements). -/
theorem class_degree (m:Spins) (T:Nat) (h:admissible m T):
 rankDegree m=min (min (min (m .a) (m .b)) (min (m .c) (m .d)))
   (T-max (max (m .a) (m .b)) (max (m .c) (m .d))) := by
 obtain ⟨t,ok⟩:=h;have a:=ok .a;have b:=ok .b;have c:=ok .c;have d:=ok .d
 have o:=half_off m T t;unfold total at t;simp only [rankDegree,o,edgeEnds];omega

theorem ends_copy (n:Nat) (p:Leg×Leg) (j:Leg):
 (ends (List.replicate n p)).count j=n*(([p.1,p.2]:List Leg).count j) := by
 induction n with
 | zero=>simp [ends]
 | succ n ih=>
  simp only [ends,List.replicate_succ,List.flatMap_cons,List.count_append] at *;rw [ih];grind
theorem joined_ends (p q:List (Leg×Leg)):ends (p++q)=ends p++ends q:=List.flatMap_append ..
theorem chain_count (m:Spins) (i:Leg):(ends (chain m)).count i=incidentCount m i := by
 cases i <;> simp [chain,joined_ends,List.count_append,ends_copy,incidentCount,edgeEnds,List.count_cons] <;> omega
theorem seed_count (m:Spins) (T a b:Nat) (h:admissible m T) (ab:a+b=rankDegree m) (i:Leg):
 (ends (seed m a b)).count i=m i := by
 simp only [seed,joined_ends,List.count_append,chain_count,end_count,ab,regular_residue m T h i]

theorem append_cost (z:Boundary R) (s t:List (Leg×Leg)):
 prodEdges z (s++t)=prodEdges z s*prodEdges z t:=by
 induction s with
 | nil=>simp [prodEdges];grind
 | cons p s ih=>simp only [List.cons_append,prodEdges,ih];grind
theorem copies (z:Boundary R) (e:Edge) (n:Nat):prodEdges z (List.replicate n (edgeEnds e))=braw z e^n:=by
 induction n with
 | zero=>simp [prodEdges,Semiring.pow_zero]
 | succ n ih=>simp only [List.replicate_succ,prodEdges,ih,Semiring.pow_succ,braw];grind
theorem weight (m:Spins) (z:Boundary R) (a b:Nat):prodEdges z (seed m a b)=env m z*(U z^a*V z^b):=by
 simp only [seed,chain,append_cost,copies,mon_value,env]

theorem seed_size (m:Spins) (T a b:Nat) (h:admissible m T) (ab:a+b=rankDegree m):
 (seed m a b).length=T := by
 have endpoint (s:List (Leg×Leg)) :
    (ends s).count .a+(ends s).count .b+(ends s).count .c+(ends s).count .d=2*s.length:=by
  induction s with
  | nil=>rfl
  | cons p s ih=>
    rcases p with ⟨x,y⟩;cases x <;> cases y <;>
     simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.count_cons,List.length_cons] at ih ⊢ <;> grind
 have e:=endpoint (seed m a b)
 simp only [seed_count m T a b h ab] at e
 have q:=h.1;unfold total at q;omega
#print axioms seed_count
#print axioms weight
#print axioms class_degree
end LQG.Geometry.UnequalShapeWitness
