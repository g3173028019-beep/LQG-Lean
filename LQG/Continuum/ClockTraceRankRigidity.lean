import LQG.Continuum.ClockSpectralCutoff
/-! Three-trace rank rigidity.  For an actual unweighted nonnegative
transfer-block spectrum W, let M_p=Tr W^p and let K count eigenvalues
>=1/2 (multiplicity included). Then
  (M_1-K)^2 <= 4 M_1 (M_3-2 M_2+M_1).
All ranks and eigenvalue sizes are allowed. In particular any finite
equal N,2N,3N trace limit is an integer. Unlike Hankel positivity, this
uses the unit multiplicity of each state in a genuine trace, not an
arbitrary reweighted positive spectral measure. -/
namespace LQG.Continuum.TraceRigidity
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
def gap (x:R):R:=if x ≤ 1 then 1-x else x-1
def occ (x:R):Nat:=if 1 ≤ 2*x then 1 else 0
def rank:List R→Nat
 | []=>0
 | x::L=>occ x+rank L
def integ (f:R→R):List R→R
 | []=>0
 | x::L=>f x+integ f L
def mass (L:List R):R:=integ id L
def err (L:List R):R:=integ (fun x=>x*gap x) L
def variance (L:List R):R:=integ (fun x=>x*gap x*gap x) L

private theorem gap_sign (x:R):
 0 ≤ gap x ∧ -(gap x) ≤ x-1 ∧ x-1 ≤ gap x ∧ gap x*gap x=(x-1)*(x-1):=by
 by_cases h:x ≤ 1 <;> simp only [gap,h,ite_true,ite_false] <;> grind
private theorem point_rounding (x:R)(pos:0 ≤ x):
 -(2*x*gap x) ≤ x-(occ x:R) ∧ x-(occ x:R) ≤ 2*x*gap x:=by
 have g:=gap_sign x
 by_cases h:1 ≤ 2*x
 · have q:=OrderedRing.mul_nonneg (show 0 ≤ 2*x-1 by grind) g.1
   simp only [occ,h,ite_true,Semiring.natCast_one];grind
 · have low:x ≤ 1:=by grind
   have q:=OrderedRing.mul_nonneg pos (show 0 ≤ 1-2*x by grind)
   have nn:=OrderedRing.mul_nonneg pos g.1
   rw [gap,if_pos low] at *
   simp only [occ,h,ite_false,Semiring.natCast_zero];grind

private theorem total_rounding (L:List R)(P:∀x∈L,0 ≤ x):
 -(2*err L) ≤ mass L-(rank L:R) ∧ mass L-(rank L:R) ≤ 2*err L:=by
 induction L with
 | nil=>simp only [rank,err,mass,integ,Semiring.natCast_zero];grind
 | cons x L ih=>
   have h:=ih (fun y q=>P y (by simp [q]))
   have r:=point_rounding x (P x (by simp))
   simp only [err,mass,integ,rank,id_eq,Semiring.natCast_add] at h ⊢;grind

private theorem centered_square (L:List R)(P:∀x∈L,0 ≤ x)(z:R):
 0 ≤ mass L*z*z-2*err L*z+variance L:=by
 induction L with
 | nil=>simp only [mass,err,variance,integ];grind
 | cons x L ih=>
   have h:=ih (fun y q=>P y (by simp [q]))
   have q:=OrderedRing.mul_nonneg (P x (by simp)) (OrderedRing.sq_nonneg (a:=z-gap x))
   simp only [mass,err,variance,integ,id_eq] at h ⊢;grind
private theorem weighted_cs (L:List R)(P:∀x∈L,0 ≤ x):
 err L*err L ≤ mass L*variance L:=by
 induction L with
 | nil=>simp only [mass,err,variance,integ];grind
 | cons x L ih=>
   have pp:∀y∈L,0 ≤ y:=fun y q=>P y (by simp [q])
   have h:=ih pp
   have q:=OrderedRing.mul_nonneg (P x (by simp)) (centered_square L pp (gap x))
   simp only [mass,err,variance,integ,id_eq] at q h ⊢;grind

/-- The dispersion is determined by three traces, not by an
unobservable hypothesis on approximate projectors. -/
theorem moment_id (L:List R):
 mass L=SpectralTail.totalPower 1 L ∧
 variance L=SpectralTail.totalPower 3 L-2*SpectralTail.totalPower 2 L+SpectralTail.totalPower 1 L:=by
 induction L with
 | nil=>simp only [mass,variance,integ,SpectralTail.totalPower];grind
 | cons x L ih=>
   have g:gap x*gap x=(x-1)*(x-1):=(gap_sign x).2.2.2
   have t:=congrArg (fun a=>x*a) g
   simp only [mass,variance,integ,id_eq,SpectralTail.totalPower,Semiring.pow_one] at ih ⊢
   grind

theorem three_trace_rank (L:List R)(P:∀x∈L,0 ≤ x):
 let M:=fun n=>SpectralTail.totalPower n L
 (M 1-(rank L:R))^2 ≤ 4*M 1*(M 3-2*M 2+M 1):=by
 have ee:=total_rounding L P
 have c:=weighted_cs L P
 have nn:=OrderedRing.mul_nonneg (show 0 ≤ 2*err L-(mass L-(rank L:R)) by grind)
                 (show 0 ≤ 2*err L+(mass L-(rank L:R)) by grind)
 have id:=moment_id L
 dsimp only;rw [←id.2,←id.1];grind
#print axioms three_trace_rank
/-- Quantitative obstruction to an intermediate fractional plateau.
When the first trace is at least delta from either adjacent integer,
the three-trace dispersion cannot be arbitrarily small. -/
theorem between_integers (L:List R)(P:∀x∈L,0 ≤ x)(k:Nat)(δ:R)(d0:0 ≤ δ)
 (lo:(k:R)+δ ≤ SpectralTail.totalPower 1 L)(hi:SpectralTail.totalPower 1 L ≤ (k:R)+1-δ):
 δ^2 ≤ 4*SpectralTail.totalPower 1 L*
  (SpectralTail.totalPower 3 L-2*SpectralTail.totalPower 2 L+SpectralTail.totalPower 1 L):=by
 let M:=SpectralTail.totalPower 1 L
 have B: (M-(rank L:R))^2 ≤ _:=three_trace_rank L P
 change (k:R)+δ ≤ M at lo
 change M ≤ (k:R)+1-δ at hi
 by_cases h:rank L ≤ k
 · have u:=OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ h
   have n:=OrderedRing.mul_nonneg (show 0 ≤ M-(rank L:R)-δ by grind) (show 0 ≤ M-(rank L:R)+δ by grind)
   grind
 · have u:=OrderedRing.natCast_le_natCast_of_le (R:=R) _ _ (show k+1 ≤ rank L by omega)
   rw [Semiring.natCast_succ] at u
   have n:=OrderedRing.mul_nonneg (show 0 ≤ (rank L:R)-M-δ by grind) (show 0 ≤ (rank L:R)-M+δ by grind)
   grind
#print axioms between_integers
end LQG.Continuum.TraceRigidity
