import LQG.Canonical.CodazziMomentum
import LQG.Canonical.ADMSmoothData
import LQG.Canonical.UpstreamMomentumADM

/-! Direct equivalence of Barbero's vector constraint and the upstream
metric ADM momentum constraint. The comparison lowers one index of the true
weight-one momentum; the Christoffel trace must not be counted twice. -/
namespace LQG.Canonical
open Matrix
noncomputable section

theorem actual_lowered_momentum (e K : Form1) (x : V3) (hd : 0<fiberDet (fun i=>e i x)) (a b : Coord) :
    mixedMomentum e K a b x = ((pullMomentum e K x)*(triadMetric e x)) a b := by
  let p:=fun i=>e i x
  let X:=mixedExtrinsic p (fun i=>K i x)
  have hp : 0<fiberDet p := hd
  have hq : IsUnit (metricMat p).det := by rw [det_metricMat]; exact (pow_ne_zero _ hd.ne').isUnit
  have h:=congrFun (congrFun (legendre_lower (metricMat p) X hq) a) b
  have raw (j k : Coord) : rawEK e K j k x=fiberDet p*X j k := by
    change fiberFlux p j ⬝ᵥ K k x=fiberDet p*(dualFrame p j ⬝ᵥ K k x)
    rw [dualFrame,smul_dotProduct,smul_eq_mul]; field_simp [hp.ne']
  change _ = (legendrePi (metricMat p) X*metricMat p) a b
  rw [h,det_metricMat,Real.sqrt_sq_eq_abs,abs_of_pos hp]
  simp only [mixedMomentum,raw,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.one_apply,←Finset.mul_sum]
  split_ifs <;> simp [Matrix.trace,p] <;> ring

private theorem lower_derivative (h P : V3→M3) (y : V3) (a i b : Coord)
    (hh : ∀ i j,DifferentiableAt ℝ (fun x=>h x i j) y)
    (hP : ∀ i j,DifferentiableAt ℝ (fun x=>P x i j) y) :
    scalarD (fun x=>(P x*h x) i b) y a =
      ∑ k,(Vendor.Lightlike.pd a (fun x=>P x i k) y*h y k b+
        P y i k*Vendor.Lightlike.pd a (fun x=>h x k b) y) := by
  have r {f : V3→ℝ} (hf : DifferentiableAt ℝ f y) :
      HasDerivAt (fun t=>f (coordLine y a t)) (Vendor.Lightlike.pd a f y) 0 := by
    have d:= (hf.lineDifferentiableAt (v:=Pi.single a 1)).hasDerivAt
    exact d.congr_deriv (scalarD_fderiv f y a hf)
  have d (k : Coord) := (r (hP i k)).fun_mul (r (hh k b))
  have z:=(HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>d k)).deriv
  simpa only [scalarD,Matrix.mul_apply,coordLine_zero] using z

private theorem raise_divergence (C : Coord→Coord→Coord→ℝ) (q P : M3)
    (dP : Coord→Coord→Coord→ℝ) (symD : ∀ a i j, dP a i j=dP a j i) (b : Coord) :
    (∑ a,∑ k,(dP a a k*q k b+P a k*(∑l,(C l a k*q l b+C l a b*q k l))))-
      (∑ a,∑ k,C k a b*(P*q) a k) =
    ∑ k, q k b*((∑ a,dP a k a) + ∑ i,∑ j,C k i j*P i j) := by
  have h10 (a : Coord):=symD a 1 0
  have h20 (a : Coord):=symD a 2 0
  have h21 (a : Coord):=symD a 2 1
  norm_num [Matrix.mul_apply,Fin.sum_univ_three,h10,h20,h21]; ring

theorem mixedDiv_upstream (Γ e K : Form1) (x : V3) (b : Coord)
    (he : ∀ i, CTwo (e i)) (hd : ∀ y,0<fiberDet (fun i=>e i y))
    (hπ : ∀ i j,DifferentiableAt ℝ (fun y=>pullMomentum e K y i j) x)
    (hT : ∀ a b,covCurl Γ e x a b=0)
    (hS : ∀ y a b,K a y ⬝ᵥ e b y=K b y ⬝ᵥ e a y) :
    mixedDiv Γ e K b x = ∑ k,triadMetric e x k b *
       Vendor.Lightlike.Canonical.momentumDivergence (triadMetric e) (pullMomentum e K) k x := by
  let q : V3→M3 :=triadMetric e
  let P : V3→M3 :=pullMomentum e K
  let C:=christoffel Γ e x
  let dP:=fun a i j=>Vendor.Lightlike.pd a (fun y=>P y i j) x
  have sym (i j : Coord) : (fun y=>P y i j)=(fun y=>P y j i) := by
    funext y
    exact congrFun (congrFun (legendre_momentum_symmetric _ _ (hd y).ne' (hS y)) j) i
  have symD (a i j : Coord) : dP a i j=dP a j i := congrArg (fun f=>Vendor.Lightlike.pd a f x) (sym i j)
  have metric (a k b : Coord) :
      Vendor.Lightlike.pd a (fun y=>q y k b) x = ∑ l,(C l a k*q x l b+C l a b*q x k l) := by
    calc _ = scalarD (fun y=>q y k b) x a := (scalarD_fderiv _ x a (triadMetric_regular e he k b x)).symm
         _ = _ := christoffel_metric Γ e x (fun i j=>ctwo_regular _ (he j) x i) (hd x).ne' a k b
  have low (a k : Coord) (y : V3) : mixedMomentum e K a k y=(P y*q y) a k :=
    actual_lowered_momentum e K y (hd y) a k
  have term (a : Coord) : scalarD (mixedMomentum e K a b) x a =
      ∑ k,(dP a a k*q x k b+P x a k*(∑ j,(C j a k*q x j b+C j a b*q x k j))) := by
    have ee : mixedMomentum e K a b = (fun y=>(P y*q y) a b) := funext (low a b)
    rw [ee,lower_derivative q P x a a b (fun i j=>triadMetric_regular e he i j x) hπ]
    simp_rw [metric]; rfl
  unfold mixedDiv Vendor.Lightlike.Canonical.momentumDivergence
  simp_rw [term,low,imported_christoffel Γ e x he (hd x).ne' hT]
  exact raise_divergence C (q x) (P x) dP symD b

#print axioms mixedDiv_upstream
end
end LQG.Canonical
