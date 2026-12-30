import LQG.Canonical.FluxTangentInverse

/-! # Solving Cartan, not postulating Γ
The algebraic map from an unknown su(2) connection to its contribution
Γ_a×e_b−Γ_b×e_a is exactly the first cofactor variation at e under the
Hodge identification of chart two-forms with three components. Its explicit
inverse supplies both the unique torsion-free spin connection and the unique
linearized spin-connection response for a given coframe variation.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem tangentMatrix_deform (p : FiberForm) (B : M3) (hn : fiberDet p≠0) :
    tangentMatrix p (deform B p)=B := by
  ext a b
  simp only [tangentMatrix,Matrix.of_apply,deform,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,dual_pair p hn]
  simp

theorem lift_of_cofVar (p v : FiberForm) (hn : fiberDet p≠0) :
    liftFluxVariation p (cofVar p v)=v := by
  let B := tangentMatrix p v
  have hv : deform B p=v := deform_spans p v hn
  have hE : fiberDet (fiberFlux p)≠0 := by rw [det_cofactor]; exact pow_ne_zero _ hn
  rw [← hv,cof_deform_matrix,liftFluxVariation,tangentMatrix_deform _ _ hE,
    fluxTangent_leftInverse]

def dualTwo (F : FiberTwo) : FiberForm := ![F 1 2,F 2 0,F 0 1]

private theorem dual_inj (F G : FiberTwo) (hf : ∀ a b, F a b = -F b a)
    (hg : ∀ a b, G a b = -G b a) (h : dualTwo F=dualTwo G) : F=G := by
  have h12 : F 1 2=G 1 2 := congrFun h 0
  have h20 : F 2 0=G 2 0 := congrFun h 1
  have h01 : F 0 1=G 0 1 := congrFun h 2
  have diag (T : FiberTwo) (ht : ∀ i j, T i j = -T j i) (i : Coord) : T i i=0 := by
    funext k
    have hh := congrFun (ht i i) k
    change T i i k = -(T i i k) at hh
    change T i i k=0; linarith
  have h21 := (hf 2 1).trans ((congrArg Neg.neg h12).trans (hg 2 1).symm)
  have h02 := (hf 0 2).trans ((congrArg Neg.neg h20).trans (hg 0 2).symm)
  have h10 := (hf 1 0).trans ((congrArg Neg.neg h01).trans (hg 1 0).symm)
  funext i j
  have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
  have hj : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
  rcases hi with h|h|h <;> rcases hj with g|g|g <;> subst i <;> subst j <;>
    first | assumption | rw [diag F hf,diag G hg]

private theorem pairVar_anti (p B : FiberForm) (i j : Coord) :
    pairVar p B i j= - pairVar p B j i := by
  simp only [pairVar,neg_add,cross_anticomm,add_comm]

/-- Invert the connection contribution to the torsion two-form at a point. -/
def solveTwo (p : FiberForm) (F : FiberTwo) : FiberForm := liftFluxVariation p (dualTwo F)

theorem solveTwo_spec (p : FiberForm) (F : FiberTwo) (hn : fiberDet p≠0)
    (hf : ∀ i j, F i j = - F j i) :
    pairVar p (solveTwo p F) = F :=
  dual_inj _ _ (pairVar_anti _ _) hf (cof_flux_lift p (dualTwo F) hn)

theorem solveTwo_unique (p B : FiberForm) (F : FiberTwo) (hn : fiberDet p≠0)
    (h : pairVar p B=F) : B=solveTwo p F := by
  rw [← h]; exact (lift_of_cofVar p B hn).symm

def bareCurl (e : Form1) (x : V3) : FiberTwo := fun i j => dCoord (e j) x i - dCoord (e i) x j

theorem cartan_as_pair (A e : Form1) (x : V3) (i j : Coord) :
    covCurl A e x i j = bareCurl e x i j +
      pairVar (fun k => e k x) (fun k => A k x) i j := by
  simp only [covCurl,covDerivative,bareCurl,pairVar,← cross_anticomm (A j x) (e i x)]
  abel

def canonicalGamma (e : Form1) : Form1 := fun i y =>
  solveTwo (fun j => e j y) (fun a b => -bareCurl e y a b) i

theorem canonicalGamma_torsion (e : Form1) (x : V3) (hn : fiberDet (fun i => e i x)≠0)
    (a b : Coord) : covCurl (canonicalGamma e) e x a b=0 := by
  have h (i j : Coord) : -bareCurl e x i j = - - bareCurl e x j i := by
    simp only [bareCurl]; abel
  have hs := congrFun (congrFun (solveTwo_spec (fun i => e i x) _ hn h) a) b
  rw [cartan_as_pair, show pairVar (fun i => e i x) (fun i => canonicalGamma e i x) a b =
    -bareCurl e x a b from hs,add_neg_cancel]

theorem canonicalGamma_unique (A e : Form1) (x : V3) (hn : fiberDet (fun i => e i x)≠0)
    (hT : ∀ i j, covCurl A e x i j=0) : (fun i => A i x) = fun i => canonicalGamma e i x := by
  apply solveTwo_unique _ _ _ hn
  funext i j
  have h := hT i j
  rw [cartan_as_pair] at h
  exact eq_neg_of_add_eq_zero_right h

def spinResponse (A e v : Form1) (x : V3) : FiberForm :=
  solveTwo (fun i => e i x) (fun i j => -covCurl A v x i j)

theorem spinResponse_spec (A e v : Form1) (x : V3) (hn : fiberDet (fun i => e i x)≠0) :
    linearizedCartan A e v (spinResponse A e v x) x := by
  have h (i j : Coord) : -covCurl A v x i j = - -covCurl A v x j i := by
    simp only [covCurl]; abel
  intro i j
  have hs := congrFun (congrFun (solveTwo_spec (fun k => e k x) _ hn h) i) j
  change (spinResponse A e v x i ⨯₃ e j x)+(e i x ⨯₃ spinResponse A e v x j)=
     -covCurl A v x i j at hs
  rw [← cross_anticomm (spinResponse A e v x j) (e i x)] at hs
  linear_combination (norm := abel) hs

#print axioms canonicalGamma_torsion
#print axioms canonicalGamma_unique
#print axioms spinResponse_spec
end
end LQG.Canonical
