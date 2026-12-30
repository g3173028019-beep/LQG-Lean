import LQG.Geometry.ReggeBulkInverseTaylor
import LQG.Geometry.GaussianHistoryTransport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Actual Lorentzian bulk Einstein density Taylor estimate of paper
28, including determinant and volume density rather than treating
their errors as external assumptions. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open Matrix Finset
noncomputable section

def addExprList : List Expr→Expr
  | [] => .lit 0
  | p::ps => p+addExprList ps

theorem eval_addExprList (z : Jet) (ps : List Expr) :
    eval z (addExprList ps)=(ps.map (eval z)).sum := by
  induction ps with
  | nil=>rfl
  | cons p ps ih => simp only [addExprList,List.map_cons,List.sum_cons]; change eval z p+eval z (addExprList ps)=_; rw [ih]

def detTerm (σ : Equiv.Perm I) : Expr :=
  .lit (((Equiv.Perm.sign σ : ℤ):ℝ))*
    g (σ 0) 0*g (σ 1) 1*g (σ 2) 2*g (σ 3) 3
def detExpr : Expr := addExprList ((Finset.univ : Finset (Equiv.Perm I)).toList.map detTerm)

theorem eval_detExpr (z : Jet) :
    eval z detExpr=(Matrix.of (fun i j=>z (.metric i j)) : Matrix I I ℝ).det := by
  rw [detExpr,eval_addExprList,Matrix.det_apply',List.map_map,
    Finset.sum_map_toList]
  apply sum_congr rfl
  intro σ _
  simp [detTerm,g,eval,Fin.prod_univ_four]; ring

theorem order_detTerm (σ : Equiv.Perm I) :
    deltaOrder (detTerm σ)=2 ∧ remainderOrder (detTerm σ)=4 := by constructor <;> rfl

theorem order_detList (ps : List Expr)
    (hp : ∀ p∈ps,2≤deltaOrder p ∧ 4≤remainderOrder p) :
    2≤deltaOrder (addExprList ps) ∧ 4≤remainderOrder (addExprList ps) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have h := hp p (by simp)
    have h' := ih (fun q hq=>hp q (by simp [hq]))
    simp only [addExprList,d_add,r_add,Nat.le_min]
    exact ⟨⟨h.1,h'.1⟩,⟨h.2,h'.2⟩⟩

theorem order_detExpr : 2≤deltaOrder detExpr ∧ 4≤remainderOrder detExpr := by
  apply order_detList
  intro p hp
  obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hp
  rw [(order_detTerm σ).1,(order_detTerm σ).2]
  exact ⟨le_rfl,le_rfl⟩

theorem det_actual_rate (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s, |x s|≤B) (hy : ∀ s, |y s|≤B)
    (hd : ∀ s, |y s-x s|≤M*h^(slotOrder s)) :
    |eval y detExpr-eval x detExpr|≤deltaCoeff B M detExpr*h^2 ∧
    |actualRemainder x y detExpr|≤remCoeff B M detExpr*h^4 := by
  exact ⟨(actual_weighted_delta B M h hB hM hh h1 x y hx hy hd detExpr).trans
      (raise_order _ _ h _ hh h1 order_detExpr.1 (deltaCoeff_nonneg _ _ hB hM _)),
    (actual_weighted_remainder B M h hB hM hh h1 x y hx hy hd detExpr).trans
      (raise_order _ _ h _ hh h1 order_detExpr.2 (remCoeff_nonneg _ _ hB hM _))⟩

/-- True Lorentzian volume density (negative determinant branch).
Its Taylor remainder has an exact squared-density-increment formula. -/
def lorentzDensity (z : Jet) : ℝ := Real.sqrt (-eval z detExpr)

theorem density_exact_remainder (a b : ℝ) (ha : a<0) (hb : b≤0) :
    Real.sqrt (-b)-Real.sqrt (-a)+(b-a)/(2*Real.sqrt (-a)) =
      -((Real.sqrt (-b)-Real.sqrt (-a))^2)/(2*Real.sqrt (-a)) := by
  have hp : 0<Real.sqrt (-a) := Real.sqrt_pos.2 (by linarith)
  field_simp [hp.ne']
  nlinarith [Real.sq_sqrt (neg_nonneg.mpr ha.le),Real.sq_sqrt (neg_nonneg.mpr hb)]

theorem actual_density_rate (B M h r : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (hr : 0<r) (x y : Jet)
    (hx : ∀ s, |x s|≤B) (hy : ∀ s, |y s|≤B)
    (hd : ∀ s, |y s-x s|≤M*h^(slotOrder s))
    (ha : eval x detExpr<0) (hb : eval y detExpr<0)
    (hxr : r≤lorentzDensity x) (hyr : r≤lorentzDensity y) :
    |lorentzDensity y-lorentzDensity x|≤deltaCoeff B M detExpr*h^2/(2*r) ∧
    |lorentzDensity y-lorentzDensity x+
      firstVariation x (increment x y) detExpr/(2*lorentzDensity x)|≤
       ((deltaCoeff B M detExpr)^2/(8*r^3)+remCoeff B M detExpr/(2*r))*h^4 := by
  obtain ⟨hD,hR⟩ := det_actual_rate B M h hB hM hh h1 x y hx hy hd
  have hΔ := sqrt_error (-eval y detExpr) (-eval x detExpr) r (deltaCoeff B M detExpr*h^2)
    (by linarith) (by linarith) hr hyr hxr (by simpa only [neg_sub_neg,abs_sub_comm] using hD)
  refine ⟨hΔ,?_⟩
  have hpx : 0<lorentzDensity x := hr.trans_le hxr
  have he := density_exact_remainder (eval x detExpr) (eval y detExpr) ha hb.le
  change lorentzDensity y-lorentzDensity x+(eval y detExpr-eval x detExpr)/(2*lorentzDensity x)=_ at he
  have hsq : |lorentzDensity y-lorentzDensity x|^2≤
      (deltaCoeff B M detExpr*h^2/(2*r))^2 :=
    pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have hR' : |firstVariation x (increment x y) detExpr-(eval y detExpr-eval x detExpr)|≤
      remCoeff B M detExpr*h^4 := by
    simpa only [actualRemainder,abs_sub_comm] using hR
  rw [show lorentzDensity y-lorentzDensity x+
      firstVariation x (increment x y) detExpr/(2*lorentzDensity x) =
    (lorentzDensity y-lorentzDensity x+(eval y detExpr-eval x detExpr)/(2*lorentzDensity x))+
    (firstVariation x (increment x y) detExpr-(eval y detExpr-eval x detExpr))/(2*lorentzDensity x) by ring,
    he]
  change |-(lorentzDensity y-lorentzDensity x)^2/(2*lorentzDensity x)+
      (firstVariation x (increment x y) detExpr-(eval y detExpr-eval x detExpr))/(2*lorentzDensity x)|≤_
  calc
    _≤|-(lorentzDensity y-lorentzDensity x)^2/(2*lorentzDensity x)|+
        |(firstVariation x (increment x y) detExpr-(eval y detExpr-eval x detExpr))/(2*lorentzDensity x)| := abs_add_le _ _
    _ = |lorentzDensity y-lorentzDensity x|^2/(2*lorentzDensity x)+
        |firstVariation x (increment x y) detExpr-(eval y detExpr-eval x detExpr)|/(2*lorentzDensity x) := by
      simp [abs_div,abs_of_pos hpx,abs_mul,abs_pow]
    _≤(deltaCoeff B M detExpr*h^2/(2*r))^2/(2*r)+(remCoeff B M detExpr*h^4)/(2*r) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hsq (by positivity : 0≤2*lorentzDensity x)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
      · exact (div_le_div_of_nonneg_right hR' (by positivity : 0≤2*lorentzDensity x)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (remCoeff_nonneg _ _ hB hM _) (pow_nonneg hh _)) (by positivity) (by linarith))
    _=_ := by field_simp [hr.ne']; ring


theorem fv_detTerm_eq (x y : Jet) (σ : Equiv.Perm I) :
    firstVariation x (increment x y) (detTerm σ)=
      firstVariation x (trueMetricIncrement x y) (detTerm σ) := by
  simp [detTerm,g,firstVariation,increment,trueMetricIncrement]

theorem fv_detList_eq (x y : Jet) (ps : List Expr)
    (h : ∀ p∈ps, firstVariation x (increment x y) p =
      firstVariation x (trueMetricIncrement x y) p) :
    firstVariation x (increment x y) (addExprList ps)=
      firstVariation x (trueMetricIncrement x y) (addExprList ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change firstVariation x (increment x y) p+firstVariation x (increment x y) (addExprList ps)=
        firstVariation x (trueMetricIncrement x y) p+firstVariation x (trueMetricIncrement x y) (addExprList ps)
      rw [h p (by simp),ih (fun q hq=>h q (by simp [hq]))]

theorem fv_detExpr_eq (x y : Jet) :
    firstVariation x (increment x y) detExpr=firstVariation x (trueMetricIncrement x y) detExpr := by
  apply fv_detList_eq
  intro p hp
  obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hp
  exact fv_detTerm_eq x y σ

def densityVariation (x y : Jet) : ℝ :=
  -firstVariation x (trueMetricIncrement x y) detExpr/(2*lorentzDensity x)

def actualRaisedDensity (z : Jet) (p : Expr) : ℝ := lorentzDensity z*eval z p

/-- Complete actual Lorentzian raised Einstein density O(h²) Taylor
remainder of paper 28: no independent density increment assumption. -/
theorem actual_raised_density_taylor (B M h r : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (hr : 0<r) (x y : Jet)
    (hx : ∀ s,|x s|≤B) (hy : ∀ s,|y s|≤B)
    (hm : mp (fun i j=>x (.inverse i j)) (fun i j=>x (.metric i j))=ident)
    (hn : mp (fun i j=>y (.metric i j)) (fun i j=>y (.inverse i j))=ident)
    (hd : ∀ s,|y s-x s|≤M*h^(slotOrder s))
    (ha : eval x detExpr<0) (hb : eval y detExpr<0)
    (hxr : r≤lorentzDensity x) (hyr : r≤lorentzDensity y)
    (p : Expr) (hp : remainderOrder p=2) :
    |actualRaisedDensity y p-actualRaisedDensity x p-
        (densityVariation x y*eval x p+lorentzDensity x*firstVariation x (trueMetricIncrement x y) p)|≤
      (((deltaCoeff B M detExpr)^2/(8*r^3)+remCoeff B M detExpr/(2*r))*bound B p+
        Real.sqrt (bound B detExpr)*(remCoeff B M p+lipschitz B p*(256*B^3*M^2))+
        deltaCoeff B M detExpr/(2*r)*(2*bound B p))*h^2 := by
  let Cρ := (deltaCoeff B M detExpr)^2/(8*r^3)+remCoeff B M detExpr/(2*r)
  let Cg := remCoeff B M p+lipschitz B p*(256*B^3*M^2)
  let V := deltaCoeff B M detExpr/(2*r)
  have hCρ : 0≤Cρ := by
    dsimp [Cρ]
    exact add_nonneg (by positivity) (div_nonneg (remCoeff_nonneg _ _ hB hM _) (by positivity))
  obtain ⟨hD,hR⟩ := actual_density_rate B M h r hB hM hh h1 hr x y hx hy hd ha hb hxr hyr
  rw [fv_detExpr_eq x y] at hR
  have hR' : |lorentzDensity y-lorentzDensity x-densityVariation x y|≤Cρ*h^2 := by
    unfold densityVariation
    rw [neg_div,sub_neg_eq_add]
    exact hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh h1 (by decide : 2≤4)) hCρ)
  have hg := actual_metric_bulk_taylor_aux B M h hB hM hh h1 x y hx hy hm hn hd p hp
  have hΔg : |eval y p-eval x p|≤2*bound B p := by
    linarith [abs_sub (eval y p) (eval x p),eval_bound B hB x hx p,eval_bound B hB y hy p]
  have hρmax : lorentzDensity x≤Real.sqrt (bound B detExpr) := by
    unfold lorentzDensity
    exact Real.sqrt_le_sqrt ((neg_le_abs _).trans (eval_bound B hB x hx _))
  have hV : |lorentzDensity y-lorentzDensity x|≤V*h^2 := by
    dsimp [V]
    convert hD using 1 <;> ring
  have hρ0 : 0≤lorentzDensity x := by unfold lorentzDensity; positivity
  unfold actualRaisedDensity
  rw [show lorentzDensity y*eval y p-lorentzDensity x*eval x p-
    (densityVariation x y*eval x p+lorentzDensity x*firstVariation x (trueMetricIncrement x y) p)=
    (lorentzDensity y-lorentzDensity x-densityVariation x y)*eval x p+
    lorentzDensity x*(eval y p-eval x p-firstVariation x (trueMetricIncrement x y) p)+
      (lorentzDensity y-lorentzDensity x)*(eval y p-eval x p) by ring]
  have hA : |(lorentzDensity y-lorentzDensity x-densityVariation x y)*eval x p|≤
      Cρ*h^2*bound B p := by
    rw [abs_mul]
    exact mul_le_mul hR' (eval_bound B hB x hx p) (abs_nonneg _) (mul_nonneg hCρ (sq_nonneg _))
  have hB' : |lorentzDensity x*(eval y p-eval x p-firstVariation x (trueMetricIncrement x y) p)|≤
      Real.sqrt (bound B detExpr)*(Cg*h^2) := by
    rw [abs_mul,abs_of_nonneg hρ0]
    exact mul_le_mul hρmax hg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hC : |(lorentzDensity y-lorentzDensity x)*(eval y p-eval x p)|≤
      (V*h^2)*(2*bound B p) := by
    rw [abs_mul]
    exact mul_le_mul hV hΔg (abs_nonneg _)
      (mul_nonneg (div_nonneg (deltaCoeff_nonneg _ _ hB hM _) (by positivity)) (sq_nonneg _))
  calc
    _≤_ := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _≤Cρ*h^2*bound B p+Real.sqrt (bound B detExpr)*(Cg*h^2)+(V*h^2)*(2*bound B p) :=
      add_le_add (add_le_add hA hB') hC
    _=_ := by dsimp [Cρ,Cg,V]; ring

#print axioms actual_raised_density_taylor

#print axioms eval_detExpr
#print axioms order_detExpr
#print axioms actual_density_rate
end
end LQG.Geometry.FourDimensionalMetricJet
