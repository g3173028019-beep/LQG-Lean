import LQG.Geometry.ReggeBulkTaylor
import LQG.Geometry.SignedReggeDistribution

/-! Actual metric inverse Taylor remainder for paper 28's raised bulk
Einstein tensor. The inverse slot increment is not independently
postulated: derive it from the exact inverse matrix identities. -/
namespace LQG.Geometry.FourDimensionalMetricJet
noncomputable section

theorem inverse_quadratic_identity (A B C D : Mat)
    (hBA : mp B A=ident) (hCD : mp C D=ident) :
    (fun i j=>D i j-B i j+mp (mp B (fun a b=>C a b-A a b)) B i j) =
      mp (mp (mp (mp B (fun a b=>C a b-A a b)) B) (fun a b=>C a b-A a b)) D := by
  let E : Mat := fun a b=>C a b-A a b
  have h (i j : I) : B i j-D i j=mp (mp B E) D i j :=
    inverse_difference A B C D hBA hCD i j
  have hes : (fun i j=>B i j-D i j)=mp (mp B E) D := by funext i j; exact h i j
  funext i j
  change D i j-B i j+mp (mp B E) B i j =
    mp (mp (mp (mp B E) B) E) D i j
  rw [show D i j-B i j+mp (mp B E) B i j=
      mp (mp B E) (fun i j=>B i j-D i j) i j by
        calc
          _ = mp (mp B E) B i j-mp (mp B E) D i j := by linarith [h i j]
          _ = _ := by simp only [mp,sumR]; ring]
  rw [hes]
  simp only [mp_assoc]

/-- Quantitative actual inverse quadratic Taylor error:
four finite contractions, three actual inverse factors, two metric
increments. -/
theorem inverse_quadratic_bound (A B C D : Mat) (b e : ℝ)
    (hb : 0≤b) (he : 0≤e)
    (hBA : mp B A=ident) (hCD : mp C D=ident)
    (hB : ∀ i j, |B i j|≤b) (hD : ∀ i j, |D i j|≤b)
    (hAC : ∀ i j, |C i j-A i j|≤e) (i j : I) :
    |D i j-B i j+mp (mp B (fun a b=>C a b-A a b)) B i j|≤256*b^3*e^2 := by
  have h := congrFun (congrFun (inverse_quadratic_identity A B C D hBA hCD) i) j
  rw [h]
  let E : Mat := fun a b=>C a b-A a b
  have h1 (i j : I) : |mp B E i j|≤4*b*e := mp_bound B E b e hb hB hAC i j
  have h2 (i j : I) : |mp (mp B E) B i j|≤4*(4*b*e)*b :=
    mp_bound _ _ _ _ (by positivity) h1 hB i j
  have h3 (i j : I) : |mp (mp (mp B E) B) E i j|≤4*(4*(4*b*e)*b)*e :=
    mp_bound _ _ _ _ (by positivity) h2 hAC i j
  calc
    _ ≤ 4*(4*(4*(4*b*e)*b)*e)*b := mp_bound _ _ _ _ (by positivity) h3 hD i j
    _ = _ := by ring

theorem firstVariation_actual_derivative (z : ℝ→Jet) (d : Jet) (t : ℝ)
    (hz : ∀ s, HasDerivAt (fun x=>z x s) (d s) t) (p : Expr) :
    HasDerivAt (fun x=>eval (z x) p) (firstVariation (z t) d p) t := by
  induction p with
  | var s => exact hz s
  | lit r => exact hasDerivAt_const t r
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq
  | minus p hp => exact hp.neg

/-- The first variation is truly linear in the complete derivative
jet, and its uniform error bound allows replacing an inverse secant
by the derivative proved from actual metric inversion. -/
theorem firstVariation_increment_bound (B e : ℝ) (hB : 0≤B) (he : 0≤e)
    (x d f : Jet) (hx : ∀ s, |x s|≤B)
    (hdf : ∀ s,|d s-f s|≤e) (p : Expr) :
    |firstVariation x d p-firstVariation x f p|≤lipschitz B p*e := by
  induction p with
  | var s => simpa [firstVariation,lipschitz] using hdf s
  | lit r => simp [firstVariation,lipschitz]
  | minus p hp => simpa only [firstVariation,lipschitz,neg_sub_neg,abs_sub_comm] using hp
  | plus p q hp hq =>
    simp only [firstVariation,lipschitz]
    rw [show firstVariation x d p+firstVariation x d q-
       (firstVariation x f p+firstVariation x f q)=
       (firstVariation x d p-firstVariation x f p)+(firstVariation x d q-firstVariation x f q) by ring]
    calc
      _≤lipschitz B p*e+lipschitz B q*e := (abs_add_le _ _).trans (add_le_add hp hq)
      _ = _ := by ring
  | times p q hp hq =>
    simp only [firstVariation,lipschitz]
    rw [show firstVariation x d p*eval x q+eval x p*firstVariation x d q-
        (firstVariation x f p*eval x q+eval x p*firstVariation x f q) =
        (firstVariation x d p-firstVariation x f p)*eval x q+
          eval x p*(firstVariation x d q-firstVariation x f q) by ring]
    calc
      _≤|(firstVariation x d p-firstVariation x f p)*eval x q|+
        |eval x p*(firstVariation x d q-firstVariation x f q)| := abs_add_le _ _
      _≤lipschitz B p*e*bound B q+bound B p*(lipschitz B q*e) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul hp (eval_bound B hB x hx q) (abs_nonneg _) (mul_nonneg (lipschitz_nonneg B hB p) he))
          (mul_le_mul (eval_bound B hB x hx p) hq (abs_nonneg _) (bound_nonneg B hB p))
      _=_ := by ring

def trueMetricIncrement (x y : Jet) : Jet
  | .inverse i j =>
    -mp (mp (fun a b=>x (.inverse a b)) (fun a b=>y (.metric a b)-x (.metric a b)))
       (fun a b=>x (.inverse a b)) i j
  | s => y s-x s

theorem true_increment_error (x y : Jet) (B e : ℝ) (hB : 0≤B) (he : 0≤e)
    (hx : ∀ s,|x s|≤B) (hy : ∀ s,|y s|≤B)
    (hm : mp (fun i j=>x (.inverse i j)) (fun i j=>x (.metric i j))=ident)
    (hn : mp (fun i j=>y (.metric i j)) (fun i j=>y (.inverse i j))=ident)
    (hAC : ∀ i j,|y (.metric i j)-x (.metric i j)|≤e) (s : Slot) :
    |increment x y s-trueMetricIncrement x y s|≤256*B^3*e^2 := by
  cases s with
  | inverse i j =>
    simp only [increment,trueMetricIncrement,sub_neg_eq_add]
    exact inverse_quadratic_bound _ _ _ _ B e hB he hm hn
      (fun i j=>hx _) (fun i j=>hy _) hAC i j
  | metric i j | first _ i j | second _ _ i j =>
    simp [increment,trueMetricIncrement]; positivity

/-- Actual raised Einstein Taylor estimate along the true metric jet
direction, not the independently varied inverse-slot secant. -/
theorem actual_metric_bulk_taylor_aux (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s,|x s|≤B) (hy : ∀ s,|y s|≤B)
    (hm : mp (fun i j=>x (.inverse i j)) (fun i j=>x (.metric i j))=ident)
    (hn : mp (fun i j=>y (.metric i j)) (fun i j=>y (.inverse i j))=ident)
    (hd : ∀ s,|y s-x s|≤M*h^(slotOrder s)) (p : Expr) (hp : remainderOrder p=2) :
    |eval y p-eval x p-firstVariation x (trueMetricIncrement x y) p|≤
        (remCoeff B M p+lipschitz B p*(256*B^3*M^2))*h^2 := by
  have hr := actual_weighted_remainder B M h hB hM hh h1 x y hx hy hd p
  rw [hp] at hr
  have hd' : ∀ s,|increment x y s-trueMetricIncrement x y s|≤256*B^3*(M*h^2)^2 :=
    true_increment_error x y B _ hB (by positivity) hx hy hm hn
      (fun a b=>hd (.metric a b))
  have hf := firstVariation_increment_bound B _ hB (by positivity) x (increment x y)
    (trueMetricIncrement x y) hx hd' p
  have hh4 : h^4≤h^2 := pow_le_pow_of_le_one hh h1 (by decide)
  change |eval y p-eval x p-firstVariation x (trueMetricIncrement x y) p|≤_
  rw [show eval y p-eval x p-firstVariation x (trueMetricIncrement x y) p=
    actualRemainder x y p+(firstVariation x (increment x y) p-firstVariation x (trueMetricIncrement x y) p) by
      unfold actualRemainder; ring]
  calc
    _≤|actualRemainder x y p|+|firstVariation x (increment x y) p-firstVariation x (trueMetricIncrement x y) p| := abs_add_le _ _
    _≤remCoeff B M p*h^2+lipschitz B p*(256*B^3*(M*h^2)^2) := add_le_add hr hf
    _=remCoeff B M p*h^2+(lipschitz B p*(256*B^3*M^2))*h^4 := by ring
    _≤remCoeff B M p*h^2+(lipschitz B p*(256*B^3*M^2))*h^2 := by
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left hh4 (mul_nonneg (lipschitz_nonneg B hB p) (by positivity))
    _=_ := by ring


theorem actual_metric_bulk_taylor (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s,|x s|≤B) (hy : ∀ s,|y s|≤B)
    (hm : mp (fun i j=>x (.inverse i j)) (fun i j=>x (.metric i j))=ident)
    (hn : mp (fun i j=>y (.metric i j)) (fun i j=>y (.inverse i j))=ident)
    (hd : ∀ s,|y s-x s|≤M*h^(slotOrder s)) (i j : I) :
    |eval y (raisedEinstein i j)-eval x (raisedEinstein i j)-
      firstVariation x (trueMetricIncrement x y) (raisedEinstein i j)|≤
        (remCoeff B M (raisedEinstein i j)+lipschitz B (raisedEinstein i j)*(256*B^3*M^2))*h^2 :=
  actual_metric_bulk_taylor_aux B M h hB hM hh h1 x y hx hy hm hn hd
    (raisedEinstein i j) (order_raisedEinstein i j).2

#print axioms inverse_quadratic_identity
#print axioms firstVariation_actual_derivative
#print axioms actual_metric_bulk_taylor
end
end LQG.Geometry.FourDimensionalMetricJet
