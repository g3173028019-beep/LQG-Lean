import LQG.Phenomenology.ThiemannExtensionJacobiProjectors

/-! # Construct every actual volume row in the endpoint sign-cut formula
Build the value-and-derivative jets of the ordinary Legendre polynomials
at any rational threshold from P₀=1, P₁=x; prove both derivative
relations by induction, rather than assuming them in a two-row
certificate. This binds the exact two-site spectral-density difference
and its full finite window primitive for every pair of original labels.
No integral or new physics is postulated by the finite recursion. -/
namespace LQG.Phenomenology.TRAllSiteSignKernels
open Lean.Grind Std
structure PairJet where
  a : Rat
  b : Rat
  da : Rat
  db : Rat
deriving Repr
/-- At index k: (P_k,P_(k+1),P'_k,P'_(k+1)). The derivative
step is the formal product rule in the same scalar polynomial. -/
def jet (x:Rat) : Nat → PairJet
| 0 => ⟨1,x,0,1⟩
| k+1 =>
  let old:=jet x k
  let n:Rat:=(k:Rat)+1
  ⟨old.b,((2*n+1)*x*old.b-n*old.a)/(n+1),
     old.db,((2*n+1)*(old.b+x*old.db)-n*old.da)/(n+1)⟩

private theorem advance (n x a b da db c dc:Rat)
    (nz:n+1≠0) (ri:(n+1)*c=(2*n+1)*x*b-n*a)
    (dr:(n+1)*dc=(2*n+1)*(b+x*db)-n*da)
    (ha:(1-x^2)*da=n*(x*a-b)) (hb:(1-x^2)*db=n*(a-x*b)) :
    (1-x^2)*db=(n+1)*(x*b-c) ∧ (1-x^2)*dc=(n+1)*(b-x*c) := by
  constructor
  · clear ha dr nz
    grind
  · have h:(n+1)*((1-x^2)*dc)=(n+1)*((n+1)*(b-x*c)) := by
      calc
        _ = (1-x^2)*((n+1)*dc) := by clear ha hb ri dr;grind
        _ = (2*n+1)*((1-x^2)*b+x*((1-x^2)*db))-n*((1-x^2)*da) := by
          rw [dr];clear ha hb ri dr;grind
        _ = (n+1)*((n+1)*b)-((n+1)*x)*((2*n+1)*x*b-n*a) := by
          rw [ha,hb];clear ha hb ri dr;grind
        _ = _ := by rw [←ri];clear ha hb ri dr;grind
    clear ha hb ri dr;grind

private theorem jet_derivatives (k:Nat)(x:Rat) :
    let p:=jet x k;let n:Rat:=(k:Rat)+1
    (1-x^2)*p.da=n*(x*p.a-p.b) ∧ (1-x^2)*p.db=n*(p.a-x*p.b) := by
  induction k with
  | zero=>simp only [jet];grind
  | succ k ih=>
    let p:=jet x k
    let n:Rat:=(k:Rat)+1
    have hk:0≤(k:Rat):=Rat.natCast_nonneg
    have nz:n+1≠0:=by dsimp [n];grind
    obtain ⟨ha,hb⟩:=ih
    let c:=((2*n+1)*x*p.b-n*p.a)/(n+1)
    let dc:=((2*n+1)*(p.b+x*p.db)-n*p.da)/(n+1)
    have rr:(n+1)*c=(2*n+1)*x*p.b-n*p.a := by dsimp [c];grind
    have rd:(n+1)*dc=(2*n+1)*(p.b+x*p.db)-n*p.da := by dsimp [dc];grind
    have h:= advance n x p.a p.b p.da p.db c dc nz rr rd ha hb
    have h1: ((1:Nat):Rat)=1 := by decide +kernel
    simpa only [jet,Rat.natCast_add,h1] using h

/-- Cleared derivative of the full original normalized spectral
boundary matrix (with label factors sqrt(mn) external).
Every input jet below is actually computed, not free polynomial data. -/
theorem all_rows (j k:Nat)(x:Rat) :
    let m:Rat:=(j:Rat)+1;let n:Rat:=(k:Rat)+1
    let p:=jet x j;let q:=jet x k
    2*(1-x^2)*(p.db*q.b+p.b*q.db-p.da*q.a-p.a*q.da) =
    (m+n)*((1-x)*(p.a+p.b)*(q.a+q.b)-(1+x)*(p.a-p.b)*(q.a-q.b)) := by
  have hp:=jet_derivatives j x
  have hq:=jet_derivatives k x
  exact TRExtensionJacobiProjectors.jacobi_boundary _ _ _ _ _ _ _ _ _ _ _ hp.1 hp.2 hq.1 hq.2

/-- Actual first-M trace from the explicitly generated polynomials. -/
def twiceCutTrace (x:Rat) : Nat→Rat
| 0=>0
| n+1=>let q:=jet x n;twiceCutTrace x n+q.a^2-q.b^2

theorem all_cutoffs (x:Rat)(m:Nat) :
    twiceCutTrace x m=1-(jet x m).a^2 := by
  induction m with
  | zero=>simp only [twiceCutTrace,jet];grind
  | succ m ih=>simp only [twiceCutTrace,jet,ih];grind
end LQG.Phenomenology.TRAllSiteSignKernels
#print axioms LQG.Phenomenology.TRAllSiteSignKernels.all_rows
#print axioms LQG.Phenomenology.TRAllSiteSignKernels.all_cutoffs
