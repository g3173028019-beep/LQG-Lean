import LQG.Phenomenology.BianchiAnisotropyCharge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Conditional decay of the actual directional shear in effective Bianchi I
For isotropic matter and a proper-time Hamiltonian solution with V(t)→∞,
the exact charges force holonomy-phase differences to vanish. Here we
bridge that to σ²(t)→0 via the trigonometric derivatives of the actual
Thiemann-regularized Hamiltonian. No common limit of the individual phases
is needed. This does not prove expansion, monotonicity, classicality, or
a vanishing expansion-normalized shear.
-/
namespace LQG.Phenomenology.Thiemann

open LQG.Phenomenology.FlatFLRW Filter
open scoped Topology
noncomputable section

/-- Pairs of uniformly bounded scalar signals whose difference vanishes.
Finite sums and products preserve this property without convergence of the
individual signals. This is needed for the trigonometric Hamiltonian factors. -/
private structure Close (f g : ℝ → ℝ) : Prop where
  cap : ∃ C : ℝ, ∀ t, |f t| ≤ C ∧ |g t| ≤ C
  gap : Tendsto (fun t => f t-g t) atTop (𝓝 0)

private theorem Close.const (a : ℝ) : Close (fun _ => a) (fun _ => a) :=
  ⟨⟨|a|,fun _ => ⟨le_rfl,le_rfl⟩⟩, by simp⟩

private theorem Close.add {f g F G : ℝ → ℝ} (p : Close f g) (q : Close F G) :
    Close (fun t => f t+F t) (fun t => g t+G t) := by
  obtain ⟨A,hA⟩ := p.cap; obtain ⟨B,hB⟩ := q.cap
  refine ⟨⟨A+B,fun t => ⟨(abs_add_le _ _).trans (add_le_add (hA t).1 (hB t).1),
    (abs_add_le _ _).trans (add_le_add (hA t).2 (hB t).2)⟩⟩,?_⟩
  have he : (fun t => f t+F t-(g t+G t)) = fun t => (f t-g t)+(F t-G t) := by ext;ring
  rw [he]; simpa using p.gap.add q.gap

private theorem Close.neg {f g : ℝ → ℝ} (p : Close f g) :
    Close (fun t => -f t) (fun t => -g t) := by
  obtain ⟨A,hA⟩ := p.cap
  refine ⟨⟨A,by simpa using hA⟩,?_⟩
  have he : (fun t => -f t- -g t) = fun t => -(f t-g t) := by ext;ring
  rw [he]; simpa using p.gap.neg

private theorem Close.sub {f g F G : ℝ → ℝ} (p : Close f g) (q : Close F G) :
    Close (fun t => f t-F t) (fun t => g t-G t) := by simpa only [sub_eq_add_neg] using p.add q.neg

private theorem bounded_vanishing_mul {f d : ℝ → ℝ} {C : ℝ}
    (hc : ∀t, |f t| ≤ C) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun t => f t*d t) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun t => C*|d t|)
  · intro t; rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc t) (abs_nonneg _)
  · simpa using hd.abs.const_mul C

private theorem Close.mul {f g F G : ℝ → ℝ} (p : Close f g) (q : Close F G) :
    Close (fun t => f t*F t) (fun t => g t*G t) := by
  obtain ⟨A,hA⟩ := p.cap; obtain ⟨B,hB⟩ := q.cap
  have hA' : 0 ≤ A := (abs_nonneg _).trans (hA 0).1
  refine ⟨⟨A*B,fun t => ?_⟩, ?_⟩
  · simp only [abs_mul]
    exact ⟨mul_le_mul (hA t).1 (hB t).1 (abs_nonneg _) hA',
      mul_le_mul (hA t).2 (hB t).2 (abs_nonneg _) hA'⟩
  · have he : (fun t => f t*F t-g t*G t) =
        fun t => f t*(F t-G t)+G t*(f t-g t) := by ext;ring
    rw [he]
    simpa using (bounded_vanishing_mul (fun t => (hA t).1) q.gap).add
      (bounded_vanishing_mul (fun t => (hB t).2) p.gap)

private theorem sin_close {f g : ℝ → ℝ}
    (h : Tendsto (fun t => f t-g t) atTop (𝓝 0)) :
    Close (fun t => Real.sin (f t)) (fun t => Real.sin (g t)) := by
  refine ⟨⟨1,fun _ => ⟨Real.abs_sin_le_one _,Real.abs_sin_le_one _⟩⟩,?_⟩
  apply squeeze_zero_norm (a := fun t => |f t-g t|)
  · exact fun t => Real.abs_sin_sub_sin_le _ _
  · simpa using h.abs

private theorem cos_close {f g : ℝ → ℝ}
    (h : Tendsto (fun t => f t-g t) atTop (𝓝 0)) :
    Close (fun t => Real.cos (f t)) (fun t => Real.cos (g t)) := by
  refine ⟨⟨1,fun _ => ⟨Real.abs_cos_le_one _,Real.abs_cos_le_one _⟩⟩,?_⟩
  apply squeeze_zero_norm (a := fun t => |f t-g t|)
  · exact fun t => Real.abs_cos_sub_cos_le _ _
  · simpa using h.abs

private theorem pFirst_close (M : Model) {x y z X Y Z : ℝ → ℝ}
    (h1 : Tendsto (fun t => x t-X t) atTop (𝓝 0))
    (h2 : Tendsto (fun t => y t-Y t) atTop (𝓝 0))
    (h3 : Tendsto (fun t => z t-Z t) atTop (𝓝 0)) :
    Close (fun t => pFirst M (x t) (y t) (z t)) (fun t => pFirst M (X t) (Y t) (Z t)) := by
  have sx := sin_close h1; have cx := cos_close h1
  have sy := sin_close h2; have cy := cos_close h2
  have cz := cos_close h3
  let δ := Close.const (lorentz M)
  exact ((cx.mul sy).mul ((Close.const 1).sub ((δ.mul (cx.add cz)).mul (cy.add cz)))).add
    ((((sx.mul sy).mul δ).mul sx).mul (cy.add cz))

private theorem pLast_close (M : Model) {x y z X Y Z : ℝ → ℝ}
    (h1 : Tendsto (fun t => x t-X t) atTop (𝓝 0))
    (h2 : Tendsto (fun t => y t-Y t) atTop (𝓝 0))
    (h3 : Tendsto (fun t => z t-Z t) atTop (𝓝 0)) :
    Close (fun t => pLast M (x t) (y t) (z t)) (fun t => pLast M (X t) (Y t) (Z t)) := by
  have sx := sin_close h1; have cx := cos_close h1
  have sy := sin_close h2; have cy := cos_close h2
  have sz := sin_close h3; have cz := cos_close h3
  exact ((((sx.mul sy).mul (Close.const (lorentz M))).mul sz).mul ((cx.add cy).add ((Close.const 2).mul cz)))

private theorem grad_close (M : Model) {x y z X Y Z : ℝ → ℝ}
    (h1 : Tendsto (fun t => x t-X t) atTop (𝓝 0))
    (h2 : Tendsto (fun t => y t-Y t) atTop (𝓝 0))
    (h3 : Tendsto (fun t => z t-Z t) atTop (𝓝 0)) :
    Close (fun t => logTriadRate M (x t) (y t) (z t)) (fun t => logTriadRate M (X t) (Y t) (Z t)) :=
  (Close.const (-M.γ/M.lam)).mul (((pFirst_close M h1 h2 h3).add (pLast_close M h2 h3 h1)).add
    (pFirst_close M h1 h3 h2))

theorem shear_vanishes_if_phases_close (M : Model) (w : Fin 3 → ℝ → ℝ)
    (h : ∀ i j, Tendsto (fun t => w i t - w j t) atTop (𝓝 0)) :
    Tendsto (fun t => shear M (w 0 t) (w 1 t) (w 2 t)) atTop (𝓝 0) := by
  have q01 := (grad_close M (h 0 1) (h 1 2) (h 2 0)).gap
  have q12 := (grad_close M (h 1 2) (h 2 0) (h 0 1)).gap
  have q20 := (grad_close M (h 2 0) (h 0 1) (h 1 2)).gap
  let q0 := fun t => logTriadRate M (w 0 t) (w 1 t) (w 2 t)
  let q1 := fun t => logTriadRate M (w 1 t) (w 2 t) (w 0 t)
  let q2 := fun t => logTriadRate M (w 2 t) (w 0 t) (w 1 t)
  have he : (fun t => shear M (w 0 t) (w 1 t) (w 2 t)) =
      fun t => ((q0 t-q1 t)^2+(q1 t-q2 t)^2+(q2 t-q0 t)^2)/3 := by
    ext t; unfold shear hubbleDir; dsimp [q0,q1,q2]; ring
  rw [he]
  simpa [q0,q1,q2] using (((q01.pow 2).add (q12.pow 2)).add (q20.pow 2)).div_const 3

theorem effective_shear_decays (M : Model) (energy : ℝ → ℝ) (u z : ℝ → Fin 3 → ℝ)
    (hz : ∀ i t, HasDerivAt (fun s => z s i) (chargeRate M energy (u t) (z t) i) t)
    (hV : Tendsto (fun t => chartVolume (u t)) atTop atTop) :
    Tendsto (fun t => shear M (holonomyPhase M (u t) (z t) 0)
       (holonomyPhase M (u t) (z t) 1) (holonomyPhase M (u t) (z t) 2)) atTop (𝓝 0) :=
  shear_vanishes_if_phases_close M (fun i t => holonomyPhase M (u t) (z t) i)
    (phase_gap_redshifts M energy u z hz hV)

end
end LQG.Phenomenology.Thiemann

#print axioms LQG.Phenomenology.Thiemann.effective_shear_decays
