import LQG.SpinFoam.AllSpinEnvelope

/-! Fixed finite simplicial incidence data, normalized coherent vertex of this
project with ordinary face dimension d=2j+1 and optional per-wedge factor
d^{-p}. Compare Miković--Vojinović, arXiv:1101.3294v6, Eqs. (4), (16),
(17). This leaf does not conceal additional edge or boundary-spin weights. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Finset
noncomputable section

def dimSpin (n:ℕ):ℝ:=(n:ℝ)+1
theorem dimSpin_pos (n:ℕ):0 < dimSpin n:=by unfold dimSpin;positivity

private theorem rpow_product {I:Type*} (s:Finset I)(w:I→ℝ)(h:∀i,0 ≤ w i)(p:ℝ):
  (∏i∈s,w i)^p=∏i∈s,(w i)^p:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,Real.mul_rpow (h i) (prod_nonneg (fun j _=>h j)),ih]

def adjustedVertex (p γ:ℝ)(D:Boundary)(cross:ℕ):ℂ:=finiteVertex γ D cross/((allDim D)^p:ℝ)
theorem adjusted_major (p γ:ℝ)(D:Boundary)(cross:ℕ):
  ‖adjustedVertex p γ D cross‖ ≤ universalConstant * ∏ e, dimSpin (D.twoSpin e) ^ (-(p+1/5)):=by
  rw [adjustedVertex,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (dim_pos D).le _)]
  apply (div_le_div_of_nonneg_right ((signed_bounded γ D cross).trans (mixed_spin_bound γ D)) (Real.rpow_nonneg (dim_pos D).le p)).trans_eq
  rw [div_div,←Real.rpow_add (dim_pos D),div_eq_mul_inv,←Real.rpow_neg (dim_pos D).le,add_comm (1/5:ℝ) p]
  change universalConstant*(∏e,dimSpin (D.twoSpin e))^_ = _
  rw [rpow_product _ _ (fun e=>(dimSpin_pos _).le)]

variable {V F:Type*}[Fintype V][Fintype F][DecidableEq F]

def degree (inc:V→Face→F)(f:F):ℕ:=(univ.filter fun q:V×Face=>inc q.1 q.2=f).card

theorem collect_faces (inc:V→Face→F)(w:F→ℝ)(q:ℝ)(pos:∀f,0<w f):
  (∏v:V,∏e:Face,w (inc v e)^q)=∏f:F,w f^(q*(degree inc f:ℝ)):=by
  rw [←Fintype.prod_prod_type (f:=fun a:V×Face=>w (inc a.1 a.2)^q)]
  rw [←Finset.prod_fiberwise' (univ:Finset (V×Face)) (fun a=>inc a.1 a.2) (fun f=>w f^q)]
  apply prod_congr rfl;intro f _
  rw [prod_const,←Real.rpow_mul_natCast (pos f).le];rfl

def foamTerm (p:ℝ)(γ:V→ℝ)(n:F→ℕ)(D:V→Boundary)(cross:V→ℕ):ℂ:=
  (∏ f:F,dimSpin (n f):ℝ)*∏v:V,adjustedVertex p (γ v) (D v) (cross v)

theorem finite_foam_major (p:ℝ)(γ:V→ℝ)(inc:V→Face→F)(n:F→ℕ)(D:V→Boundary)
    (assignment:∀v e,(D v).twoSpin e=n (inc v e))(cross:V→ℕ):
  ‖foamTerm p γ n D cross‖ ≤ universalConstant^(Fintype.card V)*
       ∏f:F,dimSpin (n f) ^ (1-(p+1/5)*(degree inc f:ℝ)):=by
  rw [foamTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (prod_nonneg (fun f _=>(dimSpin_pos _).le)),norm_prod]
  have B:=Finset.prod_le_prod₀ (s:=(univ:Finset V)) (fun v _=>norm_nonneg _) (fun v _=>adjusted_major p (γ v) (D v) (cross v))
  apply (mul_le_mul_of_nonneg_left B (prod_nonneg (fun f _=>(dimSpin_pos _).le))).trans_eq
  simp_rw [assignment]
  rw [prod_mul_distrib,prod_const,card_univ,collect_faces inc (fun f=>dimSpin (n f)) _ (fun f=>dimSpin_pos _),mul_left_comm,←prod_mul_distrib]
  apply congrArg (_ * ·)
  apply prod_congr rfl;intro f _
  calc
    _ = dimSpin (n f)^((1:ℝ)+(-(p+1/5))*(degree inc f:ℝ)):=by rw [Real.rpow_add (dimSpin_pos _),Real.rpow_one]
    _ = _:=by congr 1;ring

#print axioms adjusted_major
#print axioms finite_foam_major
end
end LQG.SpinFoam.Magnetic
