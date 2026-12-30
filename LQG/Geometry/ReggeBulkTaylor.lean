import LQG.Geometry.FourDimensionalActualCurvature

/-! Paper 28's bulk remainder: true full raised Einstein tensor has
at most one second-jet factor or two first-jet factors, with all
inverse/metric coefficients of order zero. This proves the actual
weighted h² Taylor estimate rather than assuming it for a curvature
coefficient. -/
namespace LQG.Geometry.FourDimensionalMetricJet
noncomputable section

def slotOrder : Slot→ℕ
  | .metric _ _ => 2
  | .inverse _ _ => 2
  | .first _ _ _ => 1
  | .second _ _ _ _ => 0

/-- Capped order of the first input increment. A literal has zero
increment, assigned harmless order four in the bounds. -/
def deltaOrder : Expr→ℕ
  | .var s => slotOrder s
  | .lit _ => 4
  | .plus p q => min (deltaOrder p) (deltaOrder q)
  | .times p q => min (deltaOrder p) (deltaOrder q)
  | .minus p => deltaOrder p

/-- Order of the true Taylor remainder from all products of distinct
increment factors. Linear inputs have identically zero remainder. -/
def remainderOrder : Expr→ℕ
  | .var _ => 4
  | .lit _ => 4
  | .plus p q => min (remainderOrder p) (remainderOrder q)
  | .times p q => min (min (remainderOrder p) (remainderOrder q)) (deltaOrder p+deltaOrder q)
  | .minus p => remainderOrder p

def firstVariation (x d : Jet) : Expr→ℝ
  | .var s => d s
  | .lit _ => 0
  | .plus p q => firstVariation x d p+firstVariation x d q
  | .times p q => firstVariation x d p*eval x q+eval x p*firstVariation x d q
  | .minus p => -firstVariation x d p

def deltaCoeff (B M : ℝ) (p : Expr) : ℝ := lipschitz B p*M

def remCoeff (B M : ℝ) : Expr→ℝ
  | .var _ => 0
  | .lit _ => 0
  | .plus p q => remCoeff B M p+remCoeff B M q
  | .times p q => remCoeff B M p*bound B q+bound B p*remCoeff B M q+
      deltaCoeff B M p*deltaCoeff B M q
  | .minus p => remCoeff B M p

theorem deltaCoeff_nonneg (B M : ℝ) (hB : 0≤B) (hM : 0≤M) (p : Expr) :
    0≤deltaCoeff B M p := mul_nonneg (lipschitz_nonneg B hB p) hM
theorem remCoeff_nonneg (B M : ℝ) (hB : 0≤B) (hM : 0≤M) (p : Expr) :
    0≤remCoeff B M p := by
  induction p with
  | var _ | lit _ => exact le_rfl
  | minus p hp => exact hp
  | plus p q hp hq => exact add_nonneg hp hq
  | times p q hp hq =>
      change 0≤remCoeff B M p*bound B q+bound B p*remCoeff B M q+deltaCoeff B M p*deltaCoeff B M q
      exact add_nonneg (add_nonneg (mul_nonneg hp (bound_nonneg B hB q))
        (mul_nonneg (bound_nonneg B hB p) hq))
        (mul_nonneg (deltaCoeff_nonneg _ _ hB hM p) (deltaCoeff_nonneg _ _ hB hM q))

theorem pow_order (a b : ℕ) (h : ℝ) (hh : 0≤h) (h1 : h≤1) (hab : a≤b) :
    h^b≤h^a := pow_le_pow_of_le_one hh h1 hab
theorem raise_order (a b : ℕ) (h C : ℝ) (hh : 0≤h) (h1 : h≤1)
    (hab : a≤b) (hC : 0≤C) : C*h^b≤C*h^a :=
  mul_le_mul_of_nonneg_left (pow_order a b h hh h1 hab) hC

theorem actual_weighted_delta (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s, |x s|≤B) (hy : ∀ s, |y s|≤B)
    (hd : ∀ s, |y s-x s|≤M*h^(slotOrder s)) (p : Expr) :
    |eval y p-eval x p|≤deltaCoeff B M p*h^(deltaOrder p) := by
  induction p with
  | var s => simpa [eval,deltaCoeff,lipschitz,deltaOrder] using hd s
  | lit r => simp [eval,deltaCoeff,lipschitz]
  | minus p hp => simpa only [eval,deltaOrder,deltaCoeff,lipschitz,neg_sub_neg,abs_sub_comm] using hp
  | plus p q hp hq =>
    simp only [eval,deltaOrder]
    rw [show eval y p+eval y q-(eval x p+eval x q) =
      (eval y p-eval x p)+(eval y q-eval x q) by ring]
    calc
      _ ≤ |eval y p-eval x p|+|eval y q-eval x q| := abs_add_le _ _
      _ ≤ deltaCoeff B M p*h^(min (deltaOrder p) (deltaOrder q))+
        deltaCoeff B M q*h^(min (deltaOrder p) (deltaOrder q)) :=
        add_le_add (hp.trans (raise_order _ _ h _ hh h1 (min_le_left _ _)
          (deltaCoeff_nonneg _ _ hB hM _)))
          (hq.trans (raise_order _ _ h _ hh h1 (min_le_right _ _)
            (deltaCoeff_nonneg _ _ hB hM _)))
      _ = _ := by unfold deltaCoeff; simp only [lipschitz]; ring
  | times p q hp hq =>
    simp only [eval,deltaOrder]
    rw [show eval y p*eval y q-eval x p*eval x q =
      (eval y p-eval x p)*eval y q+eval x p*(eval y q-eval x q) by ring]
    have hP := hp.trans (raise_order (min (deltaOrder p) (deltaOrder q)) (deltaOrder p) h _ hh h1 (min_le_left _ _)
      (deltaCoeff_nonneg _ _ hB hM p))
    have hQ := hq.trans (raise_order (min (deltaOrder p) (deltaOrder q)) (deltaOrder q) h _ hh h1 (min_le_right _ _)
      (deltaCoeff_nonneg _ _ hB hM q))
    calc
      _ ≤ |(eval y p-eval x p)*eval y q|+|eval x p*(eval y q-eval x q)| := abs_add_le _ _
      _ ≤ deltaCoeff B M p*h^(min (deltaOrder p) (deltaOrder q))*bound B q+
        bound B p*(deltaCoeff B M q*h^(min (deltaOrder p) (deltaOrder q))) := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul hP (eval_bound B hB y hy q) (abs_nonneg _)
            (mul_nonneg (deltaCoeff_nonneg _ _ hB hM _) (pow_nonneg hh _)))
          (mul_le_mul (eval_bound B hB x hx p) hQ (abs_nonneg _) (bound_nonneg B hB _))
      _ = _ := by unfold deltaCoeff; simp only [lipschitz]; ring

def increment (x y : Jet) : Jet := fun s => y s-x s
def actualRemainder (x y : Jet) (p : Expr) : ℝ :=
  eval y p-eval x p-firstVariation x (increment x y) p

set_option maxHeartbeats 150000 in
theorem actual_weighted_remainder (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s, |x s|≤B) (hy : ∀ s, |y s|≤B)
    (hd : ∀ s, |y s-x s|≤M*h^(slotOrder s)) (p : Expr) :
    |actualRemainder x y p|≤remCoeff B M p*h^(remainderOrder p) := by
  induction p with
  | var s => simp [actualRemainder,eval,firstVariation,increment,remCoeff]
  | lit r => simp [actualRemainder,eval,firstVariation,remCoeff]
  | minus p hp =>
    have he : actualRemainder x y (.minus p) = -actualRemainder x y p := by
      unfold actualRemainder; simp only [eval,firstVariation]; ring
    rw [he,abs_neg]; exact hp
  | plus p q hp hq =>
    have he : actualRemainder x y (.plus p q) = actualRemainder x y p+actualRemainder x y q := by
      unfold actualRemainder; simp only [eval,firstVariation]; ring
    rw [he]
    simp only [remainderOrder,remCoeff]
    calc
      _ ≤ |actualRemainder x y p|+|actualRemainder x y q| := abs_add_le _ _
      _ ≤ remCoeff B M p*h^(min (remainderOrder p) (remainderOrder q))+
        remCoeff B M q*h^(min (remainderOrder p) (remainderOrder q)) :=
        add_le_add (hp.trans (raise_order _ _ h _ hh h1 (min_le_left _ _)
          (remCoeff_nonneg _ _ hB hM _)))
          (hq.trans (raise_order _ _ h _ hh h1 (min_le_right _ _)
            (remCoeff_nonneg _ _ hB hM _)))
      _ = _ := by ring
  | times p q hp hq =>
    have he : actualRemainder x y (.times p q) =
      actualRemainder x y p*eval x q+eval x p*actualRemainder x y q+
        (eval y p-eval x p)*(eval y q-eval x q) := by
      unfold actualRemainder; simp only [eval,firstVariation]; ring
    rw [he]
    let k := min (min (remainderOrder p) (remainderOrder q)) (deltaOrder p+deltaOrder q)
    change _ ≤ (remCoeff B M p*bound B q+bound B p*remCoeff B M q+
      deltaCoeff B M p*deltaCoeff B M q)*h^k
    have hkp : k≤remainderOrder p := (min_le_left _ _).trans (min_le_left _ _)
    have hkq : k≤remainderOrder q := (min_le_left _ _).trans (min_le_right _ _)
    have hkD : k≤deltaOrder p+deltaOrder q := min_le_right _ _
    have hP := hp.trans (raise_order _ _ h _ hh h1 hkp (remCoeff_nonneg _ _ hB hM p))
    have hQ := hq.trans (raise_order _ _ h _ hh h1 hkq (remCoeff_nonneg _ _ hB hM q))
    have hdp := actual_weighted_delta B M h hB hM hh h1 x y hx hy hd p
    have hdq := actual_weighted_delta B M h hB hM hh h1 x y hx hy hd q
    have hD : |(eval y p-eval x p)*(eval y q-eval x q)| ≤
        deltaCoeff B M p*deltaCoeff B M q*h^k := by
      rw [abs_mul]
      calc
        _ ≤ (deltaCoeff B M p*h^deltaOrder p)*(deltaCoeff B M q*h^deltaOrder q) :=
          mul_le_mul hdp hdq (abs_nonneg _)
            (mul_nonneg (deltaCoeff_nonneg _ _ hB hM _) (pow_nonneg hh _))
        _ = (deltaCoeff B M p*deltaCoeff B M q)*h^(deltaOrder p+deltaOrder q) := by rw [pow_add]; ring
        _ ≤ _ := raise_order _ _ h _ hh h1 hkD
          (mul_nonneg (deltaCoeff_nonneg _ _ hB hM _) (deltaCoeff_nonneg _ _ hB hM _))
    have hA : |actualRemainder x y p*eval x q|≤
        (remCoeff B M p*h^k)*bound B q := by
      rw [abs_mul]
      exact mul_le_mul hP (eval_bound B hB x hx q) (abs_nonneg _)
        (mul_nonneg (remCoeff_nonneg B M hB hM p) (pow_nonneg hh k))
    have hB' : |eval x p*actualRemainder x y q|≤
        bound B p*(remCoeff B M q*h^k) := by
      rw [abs_mul]
      exact mul_le_mul (eval_bound B hB x hx p) hQ (abs_nonneg _) (bound_nonneg B hB p)
    have hsum := (abs_add_le (actualRemainder x y p*eval x q+eval x p*actualRemainder x y q)
      ((eval y p-eval x p)*(eval y q-eval x q))).trans
      (add_le_add_left (abs_add_le (actualRemainder x y p*eval x q) (eval x p*actualRemainder x y q)) _)
    apply hsum.trans
    calc
      _ ≤ (remCoeff B M p*h^k)*bound B q+bound B p*(remCoeff B M q*h^k)+
        deltaCoeff B M p*deltaCoeff B M q*h^k := add_le_add (add_le_add hA hB') hD
      _ = _ := by ring

/-- Exact full raised Einstein tensor expression, prior to multiplication
by the actual volume density. -/
def raisedEinstein (i j : I) : Expr :=
  sum4 (fun a => sum4 (fun b => gi i a*gi j b*einstein a b))


theorem d_add (p q : Expr) : deltaOrder (p+q)=min (deltaOrder p) (deltaOrder q) := rfl
theorem d_mul (p q : Expr) : deltaOrder (p*q)=min (deltaOrder p) (deltaOrder q) := rfl
theorem d_sub (p q : Expr) : deltaOrder (p-q)=min (deltaOrder p) (deltaOrder q) := rfl
theorem d_neg (p : Expr) : deltaOrder (-p)=deltaOrder p := rfl
theorem r_add (p q : Expr) : remainderOrder (p+q)=min (remainderOrder p) (remainderOrder q) := rfl
theorem r_mul (p q : Expr) : remainderOrder (p*q)=min (min (remainderOrder p) (remainderOrder q)) (deltaOrder p+deltaOrder q) := rfl
theorem r_sub (p q : Expr) : remainderOrder (p-q)=min (remainderOrder p) (remainderOrder q) := rfl
theorem r_neg (p : Expr) : remainderOrder (-p)=remainderOrder p := rfl

theorem order_gamma (r a b : I) : deltaOrder (gamma r a b)=1 ∧
    remainderOrder (gamma r a b)=3 := by constructor <;> rfl

theorem order_invDerivative (a i j : I) : deltaOrder (invDerivative a i j)=1 ∧
    remainderOrder (invDerivative a i j)=3 := by constructor <;> rfl

theorem order_dGamma (k r a b : I) : deltaOrder (dGamma k r a b)=0 ∧
    remainderOrder (dGamma k r a b)=2 := by
  simp only [dGamma,sum4,d_add,d_mul,d_sub,r_add,r_mul,r_sub,
    (order_invDerivative _ _ _).1,(order_invDerivative _ _ _).2,
    gi,dg,ddg,deltaOrder,remainderOrder,slotOrder]
  decide

theorem order_Riemann (r s a b : I) : deltaOrder (riemann r s a b)=0 ∧
    remainderOrder (riemann r s a b)=2 := by
  simp only [riemann,sum4,d_add,d_mul,d_sub,r_add,r_mul,r_sub,
    (order_gamma _ _ _).1,(order_gamma _ _ _).2,
    (order_dGamma _ _ _ _).1,(order_dGamma _ _ _ _).2]
  decide

theorem order_Ricci (i j : I) : deltaOrder (ricci i j)=0 ∧
    remainderOrder (ricci i j)=2 := by
  simp only [ricci,sum4,d_add,r_add,(order_Riemann _ _ _ _).1,(order_Riemann _ _ _ _).2]
  decide

theorem order_scalar : deltaOrder scalar=0 ∧ remainderOrder scalar=2 := by
  simp only [scalar,gi,sum4,d_mul,d_add,r_mul,r_add,deltaOrder,remainderOrder,slotOrder,
    (order_Ricci _ _).1,(order_Ricci _ _).2]
  decide

theorem order_Einstein (i j : I) : deltaOrder (einstein i j)=0 ∧
    remainderOrder (einstein i j)=2 := by
  simp only [einstein,g,d_sub,d_mul,r_sub,r_mul,deltaOrder,remainderOrder,slotOrder,
    (order_Ricci _ _).1,(order_Ricci _ _).2,order_scalar.1,order_scalar.2]
  decide

theorem order_raisedEinstein (i j : I) :
    deltaOrder (raisedEinstein i j)=0 ∧ remainderOrder (raisedEinstein i j)=2 := by
  simp only [raisedEinstein,gi,sum4,d_add,d_mul,r_add,r_mul,deltaOrder,remainderOrder,
    slotOrder,(order_Einstein _ _).1,(order_Einstein _ _).2]
  decide
theorem raised_Einstein_actual_remainder (B M h : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hh : 0≤h) (h1 : h≤1) (x y : Jet)
    (hx : ∀ s, |x s|≤B) (hy : ∀ s, |y s|≤B)
    (hd : ∀ s, |y s-x s|≤M*h^(slotOrder s)) (i j : I) :
    |actualRemainder x y (raisedEinstein i j)|≤remCoeff B M (raisedEinstein i j)*h^2 := by
  have h := actual_weighted_remainder B M h hB hM hh h1 x y hx hy hd (raisedEinstein i j)
  rw [(order_raisedEinstein i j).2] at h
  exact h

#print axioms actual_weighted_remainder
#print axioms order_raisedEinstein
#print axioms raised_Einstein_actual_remainder
end
end LQG.Geometry.FourDimensionalMetricJet
