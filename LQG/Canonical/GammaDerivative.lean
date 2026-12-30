import LQG.Canonical.GammaDifferentiable

/-! # The response solving linearized Cartan is the actual derivative of Γ[e]
Keep the spatial chart point fixed. Nondegeneracy persists for small parameter
near zero; differentiate Cartan on that neighborhood, then invoke the explicit
algebraic inverse from the coframe. This avoids replacing Γ by an arbitrarily
chosen field with a presumed linearization.
-/
namespace LQG.Canonical
open Matrix Filter
open scoped Topology
noncomputable section

def pathDeriv (f : ℝ → V3) (v : V3) : Prop := ∀ i, HasDerivAt (fun t=>f t i) (v i) 0

theorem cross_path_deriv (f g : ℝ → V3) (u v : V3) (hf : pathDeriv f u) (hg : pathDeriv g v) :
    pathDeriv (fun t=>f t ⨯₃ g t) (u ⨯₃ g 0 + f 0 ⨯₃ v) := by
  have h (i j : Coord) := ((hf i).fun_mul (hg j)).fun_sub ((hf j).fun_mul (hg i))
  have h' (i j : Coord) : HasDerivAt (fun t=>f t i*g t j-f t j*g t i)
      ((u i*g 0 j-u j*g 0 i)+(f 0 i*v j-f 0 j*v i)) 0 := (h i j).congr_deriv (by ring)
  intro k
  fin_cases k
  · exact h' 1 2
  · exact h' 2 0
  · exact h' 0 1

theorem bareCurl_affine (e v : Form1) (x : V3) (he : ChartRegular e x) (hv : ChartRegular v x)
    (a b : Coord) (t : ℝ) :
    bareCurl (connection e v t) x a b = bareCurl e x a b + t • bareCurl v x a b := by
  have aff (i j : Coord) : dCoord (connection e v t j) x i =
      dCoord (e j) x i+t • dCoord (v j) x i := dCoord_affine _ _ x i t (he i j) (hv i j)
  simp only [bareCurl,aff,smul_sub]; abel

theorem spinResponse_unique (A e v : Form1) (x : V3) (B : FiberForm)
    (hn : fiberDet (fun i => e i x) ≠ 0) (hB : linearizedCartan A e v B x) :
    B=spinResponse A e v x := by
  apply solveTwo_unique _ _ _ hn
  funext a b
  rw [pairVar,← cross_anticomm (B b) (e a x),hB a b]
  abel

/-- Actual derivative of the explicit spin connection. -/
theorem gamma_has_derivative (e v : Form1) (x : V3)
    (he : ChartRegular e x) (hv : ChartRegular v x) (hn : fiberDet (fun i=>e i x)≠0) (a : Coord) :
    pathDeriv (fun t=>canonicalGamma (connection e v t) a x)
      (spinResponse (canonicalGamma e) e v x a) := by
  let p := fun t i => connection e v t i x
  let G := fun t i => canonicalGamma (connection e v t) i x
  let U : FiberForm := fun i j => deriv (fun t=>G t i j) 0
  have p0 (i : Coord) : p 0 i=e i x := by simp [p,connection]
  have g0 (i : Coord) : G 0 i=canonicalGamma e i x := by
    have con : connection e v 0=e := by funext j y; simp [connection]
    simp [G,con]
  have dG (i : Coord) : pathDeriv (fun t=>G t i) (U i) :=
    fun j => (gamma_path_diff e v x he hv hn i j).hasDerivAt
  have dp (i : Coord) : pathDeriv (fun t=>p t i) (v i x) := by
    intro j
    simpa [p,connection] using ((hasDerivAt_const (0:ℝ) (e i x j)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (v i x j)))
  have detD := pathDetDiff p (fun i j => (dp i j).differentiableAt)
  have h0 : fiberDet (p 0)≠0 := by simpa [p,connection] using hn
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), fiberDet (p t)≠0 :=
    (detD.continuousAt.ne_iff_eventually_ne (show ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 from continuousAt_const)).1 h0
  have c (i j : Coord) := cross_path_deriv (fun t=>G t i) (fun t=>p t j)
    (U i) (v j x) (dG i) (dp j)
  have d (i j : Coord) : pathDeriv (fun t=>bareCurl (connection e v t) x i j)
      (bareCurl v x i j) := by
    intro k
    simp_rw [bareCurl_affine e v x he hv]
    simpa using ((hasDerivAt_const (0:ℝ) (bareCurl e x i j k)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (bareCurl v x i j k)))
  have H (i j k : Coord) : (bareCurl v x i j k +
      (U i ⨯₃ p 0 j + G 0 i ⨯₃ v j x) k) -
      (U j ⨯₃ p 0 i + G 0 j ⨯₃ v i x) k = 0 := by
    have hd := (((d i j k).fun_add (c i j k)).fun_sub (c j i k))
    have hz : (fun t => bareCurl (connection e v t) x i j k+
        (G t i ⨯₃ p t j) k-(G t j ⨯₃ p t i) k) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
      filter_upwards [hnear] with t ht
      have eq := congrFun (canonicalGamma_torsion (connection e v t) x ht i j) k
      dsimp only [covCurl,covDerivative,Pi.sub_apply,Pi.add_apply,Pi.zero_apply] at eq
      dsimp only [bareCurl,G,p,Pi.sub_apply]
      linarith
    exact hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz)
  have hU : linearizedCartan (canonicalGamma e) e v U x := by
    intro i j; funext k
    have hh := H i j k
    simp only [p0,g0,bareCurl,Pi.add_apply,Pi.sub_apply] at hh
    simp only [covCurl,covDerivative,Pi.add_apply,Pi.sub_apply]
    linarith
  rw [← spinResponse_unique _ _ _ x U hn hU]
  exact dG a

#print axioms gamma_has_derivative
end
end LQG.Canonical
