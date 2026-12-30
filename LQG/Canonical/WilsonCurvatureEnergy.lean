import LQG.Canonical.WilsonAreaCurvature

/-! Small Wilson loops measure the squared local connection curvature.
The Wilson trace has no linear area coefficient, so the previous full matrix
limit must be combined with unitarity before taking a second-order deficit.
The two signed side lengths may shrink independently. -/
noncomputable section
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis Matrix Filter Topology

def hsSquare (M : M2) := ∑ i, ∑ j, Complex.normSq (M i j)
def halfTrace (g : SU2) := g.val.trace.re / 2
def deficit (g : SU2) (S : ℝ) := (1-halfTrace g) / S^2

theorem hs_cont : Continuous hsSquare :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

private theorem hs_row (g : SU2) (i : Fin 2) :
    Complex.normSq (g.val i 0)+Complex.normSq (g.val i 1)=1 := by
  have h:=congrArg (fun M:M2=>(M i i).re) (Matrix.mem_unitaryGroup_iff.mp g.property.1)
  simpa [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,Complex.mul_re,
    Complex.normSq_apply,Matrix.one_apply] using h

theorem hs_deficit (g : SU2) : hsSquare (g.val-1)=4*(1-halfTrace g) := by
  simp [hsSquare,halfTrace,Fin.sum_univ_two,Matrix.trace_fin_two,Complex.normSq_sub,
    Matrix.one_apply]; linarith [hs_row g 0,hs_row g 1]

theorem hs_hat (v : V3) : hsSquare (hat v)=(v ⬝ᵥ v)/2 := by
  simp [hsSquare,hat,pairMat,Fin.sum_univ_two,dotProduct,Fin.sum_univ_three,Complex.normSq_apply]
  ring

theorem hs_scaled (M : M2) (s : ℝ) : hsSquare (s • M)=s^2*hsSquare M := by
  simp [hsSquare,Fin.sum_univ_two,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem wilson_energy_limit (E : EdgePair) (A : Form1) (x : V3) (a b : Coord)
    (rA : ChartRegular A x)
    (H : ∀ p, mx (mat E.h) p = mat E.h p * patchComponent A x a b a p)
    (V : ∀ p, my (mat E.v) p = mat E.v p * patchComponent A x a b b p) :
    Tendsto (fun p:Plane=>deficit (box E p) (p.1*p.2)) (𝓝[nonzeroArea] (0,0))
      (𝓝 ((curvature A x a b ⬝ᵥ curvature A x a b)/8)) := by
  have eqn (p : Plane) : hsSquare (areaQuotient (mat (box E)) p)/4 =
      deficit (box E p) (p.1*p.2) := by
    rw [areaQuotient,hs_scaled]; change (p.1*p.2)⁻¹^2*hsSquare ((box E p).val-1)/4=_
    rw [hs_deficit,deficit,div_eq_mul_inv,div_eq_mul_inv,inv_pow]; ring
  have lim:=((hs_cont.tendsto _).comp (patch_curvature_area E A x a b rA H V)).div_const 4
  simp only [Function.comp_def,eqn,hs_hat] at lim
  convert lim using 2 <;> ring

#print axioms hs_deficit
#print axioms wilson_energy_limit
end LQG.Canonical.Plaquette
