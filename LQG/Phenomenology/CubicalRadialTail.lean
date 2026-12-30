import LQG.Phenomenology.CubicalRadialMoments

/-! # Exact two powers of concentration in the radial Haar tail
Subtracting free Taylor saddle values costs two powers of 1−a². The
integral of that weight is obtained from consecutive Catalan moments,
not from an assumed Gaussian approximation on the group. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section

theorem moment_step (n:ℕ):scalarMoment (n+1)=
   ((2*(n:ℝ)+1)/(2*((n:ℝ)+2)))*scalarMoment n:=by
  have hc:((n:ℝ)+1)*((n+1).centralBinom:ℝ)=2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ):=by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold scalarMoment;push_cast;rw [pow_succ]
  field_simp;linear_combination (2*((n:ℝ)+2))*hc

theorem moment_second (n:ℕ):
    scalarMoment n-2*scalarMoment (n+1)+scalarMoment (n+2)=
      15*scalarMoment n/(4*((n:ℝ)+2)*((n:ℝ)+3)):=by
  rw [moment_step (n+1),moment_step n];push_cast;field_simp;ring

theorem even_pairing (n:ℕ):
    (∫g:SU2,(scalarPart g^2)^n ∂H)=scalarMoment n:=by simp_rw [←pow_mul,scalar_even_moment]

private theorem signed_sum {S:Type*} [MeasurableSpace S] (μ:Measure S) (f g h:S→ℝ)
    (hf:Integrable f μ) (hg:Integrable g μ) (hh:Integrable h μ):
    (∫s,f s-2*g s+h s ∂μ)=(∫s,f s ∂μ)-2*(∫s,g s ∂μ)+(∫s,h s ∂μ):=by
  have hg2:Integrable (fun s=>2*g s) μ:=hg.const_mul 2
  have hfg:Integrable (fun s=>f s-2*g s) μ:=hf.sub hg2
  rw [integral_add hfg hh,integral_sub hf hg2,integral_const_mul]

theorem radial_tail (n:ℕ):
    (∫g:SU2,(1-scalarPart g^2)^2*(scalarPart g^2)^n ∂H)=
    15*scalarMoment n/(4*((n:ℝ)+2)*((n:ℝ)+3)):=by
  let T:ℕ→SU2→ℝ:=fun j g=>(scalarPart g^2)^j
  have hi (j:ℕ):Integrable (T j) H:=
    ((scalar_cont.pow 2).pow j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have w:(fun g:SU2=>(1-scalarPart g^2)^2*(scalarPart g^2)^n)=
     fun g=>T n g-2*T (n+1) g+T (n+2) g:=by
    funext g;dsimp only [T];rw [pow_succ _ (n+1),pow_succ _ n];ring
  rw [w,signed_sum H (T n) (T (n+1)) (T (n+2)) (hi n) (hi _) (hi _)]
  change (∫g,(scalarPart g^2)^n ∂H)-2*(∫g,(scalarPart g^2)^(n+1) ∂H)+(∫g,(scalarPart g^2)^(n+2) ∂H)=_
  rw [even_pairing n,even_pairing (n+1),even_pairing (n+2),moment_second]

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.radial_tail
