import LQG.SpinFoam.FiveSimplexBoundary

/-! Include explicitly the d_j coming from each normalized SU(2) coherent
identity resolution, rather than silently declaring angular measure equal
to the measure in the spin-intertwiner convention. On ∂Δ⁵ there are exactly
three such factors per internal face. This shifts required per-wedge damping
by +1; no statement about the p=0 unregulated sum follows. -/
namespace LQG.SpinFoam.Magnetic.SphereFour
open LQG.Kinematics LQG.Kinematics.Graph Edge MeasureTheory Finset
noncomputable section

def resolutionWeight (n:Triangle→ℕ):ℝ:=∏a:Flag,dimSpin (n a.1)
theorem resolution_flags (n:Triangle→ℕ):resolutionWeight n=∏t:Triangle,(dimSpin (n t))^3:=by
  rw [resolutionWeight,Fintype.prod_sigma];apply prod_congr rfl;intro t _
  change (∏_y:{s:Node // s∈t.val},dimSpin (n t))=_
  rw [prod_const,card_univ,Fintype.card_coe,t.property]

theorem resolution_wedges (n:Triangle→ℕ)(A:Flag→SU2):
    resolutionWeight n=∏v:Node,allDim (data n A v):=by
  rw [resolution_flags]
  change _=∏v:Node,∏e:Face,dimSpin (n (triangle v e))
  symm
  rw [←Fintype.prod_prod_type (f:=fun a:Node×Face=>dimSpin (n (triangle a.1 a.2))),
    ←Finset.prod_fiberwise' (univ:Finset (Node×Face)) (fun a=>triangle a.1 a.2) (fun t=>dimSpin (n t))]
  apply prod_congr rfl;intro t _;rw [prod_const];change _^(degree triangle t)=_;rw [triangle_valence]

theorem adjust_one (p γ:ℝ)(D:Boundary)(c:ℕ):
   (allDim D:ℂ)*adjustedVertex p γ D c=adjustedVertex (p-1) γ D c:=by
  rw [adjustedVertex,adjustedVertex,Real.rpow_sub (dim_pos D),Real.rpow_one,Complex.ofReal_div]
  have h : ((allDim D:ℝ):ℂ) ≠ 0:=Complex.ofReal_ne_zero.mpr (dim_pos D).ne'
  have k : (((allDim D)^p:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (dim_pos D) p).ne'
  field_simp

theorem resolvedTerm_eq (p γ:ℝ)(n:Triangle→ℕ)(A:Flag→SU2)(cross:Node→ℕ):
   (resolutionWeight n:ℂ)*foamTerm p (fun _=>γ) n (data n A) cross =
       foamTerm (p-1) (fun _=>γ) n (data n A) cross:=by
  rw [resolution_wedges n A,Complex.ofReal_prod,foamTerm,foamTerm,mul_left_comm,←prod_mul_distrib]
  apply congrArg (_*·)
  apply prod_congr rfl;intro v _;exact adjust_one p γ _ _

theorem fully_resolved_sphere (p γ:ℝ)(cross:Node→ℕ)(hp:22/15 < p):
  (∀n,Integrable (fun A:Flag→SU2=>(resolutionWeight n:ℂ)*foamTerm p (fun _=>γ) n (data n A) cross) flagHaar) ∧
  Summable (fun n:Triangle→ℕ=>∫A,‖(resolutionWeight n:ℂ)*foamTerm p (fun _=>γ) n (data n A) cross‖ ∂flagHaar):=by
  simp_rw [resolvedTerm_eq];apply all_sphere_spins;linarith

#print axioms resolvedTerm_eq
#print axioms fully_resolved_sphere
end
end LQG.SpinFoam.Magnetic.SphereFour
