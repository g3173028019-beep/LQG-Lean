import LQG.Canonical.ADMPhaseBracket

/-! Re-identify the bracket with the *independent* ADM divergence constraint
on an entire nonhomogeneous flat-metric locus, without imposing a single
constraint on momentum. Compact test lapses; no boundary terms postulated. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

def lapseShift (N M:V3→ℝ) (i:Coord) (x:V3) := N x*pd i M x-M x*pd i N x
def shiftPair (P:Tensor) (N M:V3→ℝ) (x:V3) := ∑a,∑b, 2*P x a b*pd b (lapseShift N M a) x
def spatialConstraint (P:Tensor) (N M:V3→ℝ) (x:V3) :=
  ∑i,-2*lapseShift N M i x*Vendor.Lightlike.Canonical.momentumDivergence (fun _=>(1:M3)) P i x

theorem shift_reg {N M:V3→ℝ} (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (a:Coord) :
    ContDiff ℝ 1 (lapseShift N M a) :=
  ((hn.of_le (by norm_num)).mul (pd_one hm a)).sub ((hm.of_le (by norm_num)).mul (pd_one hn a))

theorem shift_support {N M:V3→ℝ} (cn:HasCompactSupport N) (cm:HasCompactSupport M) (a:Coord) :
    HasCompactSupport (lapseShift N M a) := cn.mul_right.sub cm.mul_right

theorem shift_product {N M:V3→ℝ} (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (x:V3) (a b:Coord) :
    pd b (lapseShift N M a) x = N x*d2 M b a x-M x*d2 N b a x+
      (pd b N x*pd a M x-pd b M x*pd a N x) := by
  have n :=hn.differentiable (by norm_num) x
  have m :=hm.differentiable (by norm_num) x
  have n' := (pd_one hn a).differentiable (by norm_num) x
  have m' := (pd_one hm a).differentiable (by norm_num) x
  change fderiv ℝ (fun y=>N y*pd a M y-M y*pd a N y) x _=_
  have d : DifferentiableAt ℝ (fun y=>N y*pd a M y) x:=n.mul m'
  have e : DifferentiableAt ℝ (fun y=>M y*pd a N y) x:=m.mul n'
  rw [fderiv_fun_sub d e,fderiv_fun_mul n m',fderiv_fun_mul m n']
  simp [pd,d2];ring

theorem shift_contract {N M:V3→ℝ} (P:Tensor) (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M)
    (x:V3) (hs:(P x)ᵀ=P x) : hessPair P N M x=shiftPair P N M x := by
  have e (a b:Coord):P x b a=P x a b:=congrArg (fun z:M3=>z a b) hs
  simp only [hessPair,shiftPair,shift_product hn hm,Fin.sum_univ_three,e 0 1,e 0 2,e 1 2];ring

theorem shift_to_div (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M:V3→ℝ} {P:Tensor}
    (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (hp:regular P)
    (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    (∫ x,shiftPair P N M x ∂μ)=∫ x,spatialConstraint P N M x ∂μ := by
  let T := fun a b (x:V3)=>pd b (lapseShift N M a) x*P x a b
  let S := fun a b (x:V3)=>lapseShift N M a x*pd b (fun y=>P y a b) x
  have h (a b:Coord): ContDiff ℝ 1 (fun x=>P x a b):=(hp _ _).of_le (by norm_num)
  have ti (a b:Coord):Integrable (T a b) μ :=
    test_integ μ (pd_c (shift_reg hn hm a) b) ((h a b).continuous) (pd_compact (shift_support cn cm a) b)
  have si (a b:Coord):Integrable (S a b) μ :=
    test_integ μ (shift_reg hn hm a).continuous (pd_c (h a b) b) (shift_support cn cm a)
  have eq (a b:Coord): (∫ x,T a b x ∂μ)=-(∫ x,S a b x ∂μ):= by
    have v := one_parts μ b (shift_reg hn hm a) (h a b) (shift_support cn cm a)
    change (∫ x,S a b x ∂μ)=-(∫ x,T a b x ∂μ) at v
    linarith
  have L (x:V3):shiftPair P N M x=2*(∑a,∑b,T a b x) := by
    simp [shiftPair,T,Fin.sum_univ_three];ring
  have R (x:V3):spatialConstraint P N M x= -(2*(∑a,∑b,S a b x)) := by
    simp [spatialConstraint,S,Vendor.Lightlike.Canonical.momentumDivergence,
      Vendor.Lightlike.christoffel_const,Fin.sum_univ_three];ring
  simp_rw [L,R]
  rw [integral_neg,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>ti a b)),
    integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>si a b))]
  simp_rw [integral_finsetSum _ (fun b _=>ti _ b), integral_finsetSum _ (fun b _=>si _ b),eq,
    Finset.sum_neg_distrib];ring

/-- The classical H-H bracket at every (δ,π(x)) with symmetric C² π. The
momentum gradient contracted in 'bracketDensity' is the one proved in
'momentum_lapse' by differentiating this same H. No Einstein input. -/
theorem normal_normal_flat (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N M:V3→ℝ} {P:Tensor}
    (hn:ContDiff ℝ 2 N) (hm:ContDiff ℝ 2 M) (hp:regular P) (hs:∀ x,(P x)ᵀ=P x)
    (cn:HasCompactSupport N) (cm:HasCompactSupport M) :
    (∫ x,bracketDensity N M P x ∂μ)=∫ x,spatialConstraint P N M x ∂μ := by
  rw [density_bracket_Hessian μ hn hm hp cn cm]
  simp_rw [fun x=>shift_contract P hn hm x (hs x)]
  exact shift_to_div μ hn hm hp cn cm

#print axioms normal_normal_flat
end
end LQG.Canonical.ADMVariation
