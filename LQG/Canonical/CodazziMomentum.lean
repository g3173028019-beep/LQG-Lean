import LQG.Canonical.CartanBianchi
import LQG.Canonical.CoframeVariation

/-! The density-weight-one correction to the mixed ADM momentum divergence.
The derivative of the cofactor triad carries a trace-Christoffel term. Prove
it from differentiating the actual coframe, so no conservation equation is
assumed in deriving the momentum constraint. -/
namespace LQG.Canonical
open Matrix
noncomputable section

def rawEK (e K : Form1) (a b : Coord) (x : V3) := triadFlux e a x ⬝ᵥ K b x
def mixedMomentum (e K : Form1) (a b : Coord) (x : V3) :=
  rawEK e K a b x - (if a=b then ∑ j,rawEK e K j j x else 0)

def mixedDiv (Γ e K : Form1) (b : Coord) (x : V3) :=
  (∑ a,scalarD (mixedMomentum e K a b) x a) -
  ∑ a,∑ c,christoffel Γ e x c a b*mixedMomentum e K a c x

def rawRate (C : Coord→Coord→Coord→ℝ) (M : Coord→Coord→ℝ)
    (R : Coord→Coord→Coord→ℝ) (i a b : Coord) :=
  (∑k,C k i k)*M a b - (∑k,C a i k*M k b) + R i a b

theorem flux_chart_regular (e : Form1) (x : V3) (he : ChartRegular e x) : ChartRegular (triadFlux e) x := by
  intro i a; fin_cases a
  · exact regular_cross _ _ x i (he i 1) (he i 2)
  · exact regular_cross _ _ x i (he i 2) (he i 0)
  · exact regular_cross _ _ x i (he i 0) (he i 1)

theorem covariant_flux_rate (Γ e : Form1) (x : V3) (he : ChartRegular e x)
    (hd : fiberDet (fun i=>e i x)≠0) (i a : Coord) :
    covDerivative Γ (triadFlux e a) x i = (∑ k,christoffel Γ e x k i k) • triadFlux e a x -
      ∑ k,christoffel Γ e x a i k • triadFlux e k x := by
  let p : FiberForm := fun j=>e j x
  let v : FiberForm := fun j=>covDerivative Γ (e j) x i
  have h : covDerivative Γ (triadFlux e a) x i=cofVar p v a := by
    fin_cases a
    · exact covDerivative_cross _ _ _ x i (he i 1) (he i 2)
    · exact covDerivative_cross _ _ _ x i (he i 2) (he i 0)
    · exact covDerivative_cross _ _ _ x i (he i 0) (he i 1)
  have c:=cof_deform p (tangentMatrix p v) a
  rw [deform_spans p v hd] at c
  exact h.trans c

theorem rawEK_rate (Γ e K : Form1) (x : V3) (he : ChartRegular e x) (hK : ChartRegular K x)
    (hn : fiberDet (fun i=>e i x)≠0) (i a b : Coord) :
    HasDerivAt (fun t=>rawEK e K a b (coordLine x i t))
      (rawRate (christoffel Γ e x) (fun j k=>rawEK e K j k x)
        (fun m j k=>triadFlux e j x ⬝ᵥ covDerivative Γ (K k) x m) i a b) 0 := by
  have h:=hasDerivAlong_dot Γ (triadFlux e a) (K b) x i (flux_chart_regular e x he i a) (hK i b)
  rw [covariant_flux_rate Γ e x he hn i a] at h
  simpa only [rawEK,rawRate,sub_dotProduct,smul_dotProduct,smul_eq_mul,sum_dotProduct] using h

private theorem mixed_cancel (C : Coord→Coord→Coord→ℝ) (M : Coord→Coord→ℝ)
    (R : Coord→Coord→Coord→ℝ) (hC : ∀ i j k, C i j k=C i k j) (b : Coord) :
    (∑ a,(rawRate C M R a a b - (if a=b then ∑ j,rawRate C M R a j j else 0))) -
      (∑ a,∑ k,C k a b*(M a k-(if a=k then ∑ j,M j j else 0))) =
      (∑ a,R a a b)-(∑ a,R b a a) := by
  have h10 (i : Coord):=hC i 1 0
  have h20 (i : Coord):=hC i 2 0
  have h21 (i : Coord):=hC i 2 1
  fin_cases b <;> norm_num [rawRate,Fin.sum_univ_three,h10,h20,h21] <;> ring

theorem codazzi_is_momentum_divergence (Γ e K : Form1) (x : V3) (he : ChartRegular e x)
    (hK : ChartRegular K x) (hn : fiberDet (fun i=> e i x)≠0)
    (hT : ∀ a b,covCurl Γ e x a b=0) (b : Coord) :
    vectorComponent (fun a=>triadFlux e a x) (covCurl Γ K x) b = -mixedDiv Γ e K b x := by
  let C:=christoffel Γ e x
  let M:=fun j k=>rawEK e K j k x
  let R:=fun m j k=>triadFlux e j x ⬝ᵥ covDerivative Γ (K k) x m
  have h (i a j : Coord):=rawEK_rate Γ e K x he hK hn i a j
  have rate (a i j : Coord) : scalarD (mixedMomentum e K i j) x a =
      rawRate C M R a i j-(if i=j then ∑ k,rawRate C M R a k k else 0) := by
    by_cases s:i=j
    · subst j; unfold scalarD mixedMomentum; simp only [if_true]
      exact ((h a i i).fun_sub (HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>h a k k))).deriv
    · simp [scalarD,mixedMomentum,s]; exact (h a i j).deriv
  have z:=mixed_cancel C M R (christoffel_symmetric Γ e x hT) b
  unfold mixedDiv
  simp_rw [rate]
  change _ = -((∑ a,(_-(_ : ℝ)))-(∑ a,∑ k,C k a b*(M a k-(if a=k then ∑ j,M j j else 0))))
  rw [z]
  simp only [vectorComponent,covCurl,dotProduct_sub,Finset.sum_sub_distrib,R]; ring

#print axioms covariant_flux_rate
#print axioms codazzi_is_momentum_divergence
end
end LQG.Canonical
