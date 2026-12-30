import LQG.Canonical.MetricMomentum

/-! The true Legendre momentum is differentiable wherever the oriented triad
is nondegenerate. The proof differentiates the explicit cross products rather
than assuming regularity of an independently introduced ADM momentum. -/
namespace LQG.Canonical
open Matrix
noncomputable section

private theorem dotD {f g : Field} {x : V3} (hf : componentDiff f x) (hg : componentDiff g x) :
    DifferentiableAt ℝ (fun y=>f y ⬝ᵥ g y) x :=
  DifferentiableAt.fun_sum fun i _=>(hf i).fun_mul (hg i)

private theorem crossD {f g : Field} {x : V3} (hf : componentDiff f x) (hg : componentDiff g x) :
    componentDiff (fun y=>f y ⨯₃ g y) x := by
  intro i
  have h (a b : Coord) := ((hf a).fun_mul (hg b)).fun_sub ((hf b).fun_mul (hg a))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem actual_momentum_regular (e K : Form1) (x : V3)
    (he : ∀ i,componentDiff (e i) x) (hK : ∀ i,componentDiff (K i) x)
    (hd : ∀ y,0<fiberDet (fun i=>e i y)) (i j : Coord) :
    DifferentiableAt ℝ (fun y=>pullMomentum e K y i j) x := by
  let p:=fun (y : V3) (i : Coord)=>e i y
  have flux (i : Coord) : componentDiff (fun y=>fiberFlux (p y) i) x := by
    fin_cases i
    · exact crossD (he 1) (he 2)
    · exact crossD (he 2) (he 0)
    · exact crossD (he 0) (he 1)
  have detD : DifferentiableAt ℝ (fun y=>fiberDet (p y)) x := dotD (he 0) (crossD (he 1) (he 2))
  have dual (i : Coord) : componentDiff (fun y=>dualFrame (p y) i) x :=
    fun b=>(detD.inv (hd x).ne').fun_mul (flux i b)
  have A (a b : Coord) : DifferentiableAt ℝ (rawEK e K a b) x := dotD (flux a) (hK b)
  have M (a b : Coord) : DifferentiableAt ℝ (mixedMomentum e K a b) x := by
    by_cases s:a=b
    · subst b; unfold mixedMomentum; simp only [ite_true]
      exact (A a a).fun_sub (DifferentiableAt.fun_sum (fun k _=>A k k))
    · unfold mixedMomentum; simpa [s] using A a b
  have f (y : V3) : pullMomentum e K y i j = ∑ k,mixedMomentum e K i k y*invMetric (p y) k j := by
    have hu : IsUnit (metricMat (p y)).det := by rw [det_metricMat]; exact (pow_ne_zero _ (hd y).ne').isUnit
    let P:=pullMomentum e K y
    let q:=metricMat (p y)
    have h : P=(P*q)*q⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hu).symm
    have h':=congrFun (congrFun h i) j
    calc
      _ = ((P*q)*q⁻¹) i j := h'
      _ = _ := by
        rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro k _
        rw [←inv_metricMat (p y) (hd y).ne' k j,actual_lowered_momentum e K y (hd y)]
        rfl
  simp_rw [f]
  exact DifferentiableAt.fun_sum fun k _=>(M i k).fun_mul (dotD (dual k) (dual j))

#print axioms actual_momentum_regular
end
end LQG.Canonical
