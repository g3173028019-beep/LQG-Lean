import LQG.Canonical.ADMCurvedMetricCompatibility
/-! Differentiate the actual three-dimensional determinant, metric
inverse and inverse volume in an arbitrary chart. These identities
ensure that all algebraic variations of the ADM density depend only
on δq, never on a derivative of its smearing lapse. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
structure AlgDer (R:Type) [CommRing R] where
  d:R→R
  add:∀a b,d (a+b)=d a+d b
  sub:∀a b,d (a-b)=d a-d b
  mul:∀a b,d (a*b)=d a*b+a*d b
def varDer {D:Derivs R}(V:Variation D):AlgDer R:=⟨V.v,V.add,V.sub,V.mul⟩
def spatialDer (D:Derivs R)(i:Ix):AlgDer R:=⟨D.d i,D.add i,D.sub i,D.mul i⟩
theorem d_zero (A:AlgDer R):A.d 0=0:=by
  have e:=A.add 0 0; have k:(0:R)+0=0:=by grind
  rw [k] at e;grind
theorem d_one (A:AlgDer R):A.d 1=0:=by
  have e:=A.mul 1 1;have k:(1:R)*1=1:=by grind
  rw [k] at e;grind
theorem d_two (A:AlgDer R):A.d 2=0:=by
  have t:(2:R)=1+1:=by grind
  rw [t,A.add,d_one];grind
theorem d_three (A:AlgDer R)(f:Ix→R): A.d (three f)=three (fun i=> A.d (f i)):=by
  unfold three;simp only [A.add]
def adv:Ix→Ix | .x=>.y | .y=>.z | .z=>.x
def adjMetric (q:Mat R)(i j:Ix):R:=
  q (adv j) (adv i)*q (adv (adv j)) (adv (adv i))-
  q (adv j) (adv (adv i))*q (adv (adv j)) (adv i)
def detMetric (q:Mat R):R:=three fun i=>q .x i*adjMetric q i .x
def entryD (A:AlgDer R)(q:Mat R):Mat R:=fun i j=>A.d (q i j)
def matPlus (q h:Mat R):Mat R:=fun i j=>q i j+h i j

theorem adj_mul_metric (q:Mat R):prod (adjMetric q) q=sm (detMetric q) Id:=by
  funext i j;cases i <;>cases j <;>simp [prod,sm,adjMetric,detMetric,Id,three,adv] <;>grind

theorem adj_eq_inverse (q u:Mat R)(qu:prod q u=Id):
    adjMetric q=sm (detMetric q) u := by
  calc
    _ = prod (adjMetric q) Id :=(right_id _).symm
    _ = prod (adjMetric q) (prod q u) :=by rw [qu]
    _ = prod (prod (adjMetric q) q) u :=(assoc _ _ _).symm
    _ = _ :=by rw [adj_mul_metric,sm_left,left_id]

theorem actual_det_derivative (A:AlgDer R)(q:Mat R):
    A.d (detMetric q) = tr (prod (adjMetric q) (entryD A q)) := by
  simp only [detMetric,adjMetric,entryD,tr,prod,three,A.add,A.sub,A.mul,adv];grind

theorem actual_volume_derivative (A:AlgDer R)(q u:Mat R)(qu:prod q u=Id)
    (ρ inv half:R)(volume:ρ*ρ=detMetric q)(unit:inv*ρ=1)(hh:half+half=1):
    A.d ρ=half*ρ*tr (prod u (entryD A q)):=by
  have e:=congrArg A.d volume
  rw [A.mul,actual_det_derivative,adj_eq_inverse q u qu,sm_left,tr_sm,←volume] at e
  calc
    A.d ρ = (half+half)*(inv*ρ)*A.d ρ := by rw [hh,unit];grind
    _ = half*inv*(A.d ρ*ρ+ρ*A.d ρ) :=by grind
    _ = _ :=by rw [e]; have t:=congrArg (fun z:R=>half*ρ*z*tr (prod u (entryD A q))) unit;grind

theorem matrix_derivative_product (A:AlgDer R)(q u:Mat R):
    entryD A (prod q u)=matPlus (prod (entryD A q) u) (prod q (entryD A u)) := by
  funext i j;simp only [entryD,prod,d_three,A.mul,three_add,matPlus]

theorem left_distrib_matrix (u a b:Mat R):prod u (matPlus a b)=matPlus (prod u a) (prod u b):=by
  funext i j;simp only [matPlus,prod,Semiring.left_distrib,three_add]

theorem actual_inverse_derivative (A:AlgDer R)(q u:Mat R)(qu:prod q u=Id)(uq:prod u q=Id):
    entryD A u=sm (-1) (prod (prod u (entryD A q)) u) := by
  have e:=congrArg (fun t:Mat R=>prod u (entryD A t)) qu
  change prod u (entryD A (prod q u))=prod u (entryD A Id) at e
  rw [matrix_derivative_product,left_distrib_matrix,←assoc u q,uq,left_id,
      ←assoc u (entryD A q)] at e
  have zero :entryD A Id=(fun _ _=>0) :=by
    funext i j;unfold entryD Id;split <;>simp only [d_zero,d_one]
  rw [zero] at e
  funext i j
  have v:=congrArg (fun t:Mat R=>t i j) e
  change (prod (prod u (entryD A q)) u) i j+entryD A u i j=three (fun k=>u i k*0) at v
  unfold sm;simp only [three] at v;grind

theorem actual_inverse_volume_derivative (A:AlgDer R)(ρ inv:R)(unit:inv*ρ=1):
    A.d inv = -(inv*inv*A.d ρ) := by
  have t:=congrArg A.d unit;rw [A.mul,d_one] at t
  have s:=congrArg (fun x:R=>inv*x) t
  have z:=congrArg (fun x:R=>x*A.d inv) unit
  grind

#print axioms actual_volume_derivative
#print axioms actual_inverse_derivative
end LQG.Canonical.CurvedADM
