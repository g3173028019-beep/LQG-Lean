import LQG.SpinFoam.DimensionFreeCartan
import LQG.SpinFoam.FrameCartanMidpoint
import LQG.SpinFoam.OffShellSuppression

/-! A dimension-free global SL₂(ℂ) bound on the complete normalized
coherent EPRL matrix coefficient, uniform in boundary polarization, doubled
spin and γ: |A_f|  ≤  16 r/sinh r. Essential for unbounded-Haar limits. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set LightlikePort Laplace
noncomputable section

theorem sinh_le_rapidity_cosh {r:ℝ}(hr:0  ≤  r):Real.sinh r  ≤  r*Real.cosh r:=by
  let F:=fun t:ℝ=>t*Real.cosh t-Real.sinh t
  have der(t:ℝ):HasDerivAt F (t*Real.sinh t) t:=by
    apply ((((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t))).congr_deriv;ring
  have mon:MonotoneOn F (Ici 0):=monotoneOn_of_deriv_nonneg (convex_Ici _) ((show Continuous F from by unfold F; fun_prop).continuousOn)
    (fun x _=>(der x).differentiableAt.differentiableWithinAt) (fun x hx=>by
      rw [(der x).deriv];have ht:0  ≤  x:=interior_subset hx;exact mul_nonneg ht (Real.sinh_nonneg_iff.mpr ht))
  have H:=mon (show (0:ℝ) ∈ Ici 0 by simp) (Set.mem_Ici.mpr hr) hr
  simpa [F] using H

theorem reciprocal_le_spherical {x:ℝ}(hx:1  ≤  x):1/x  ≤  sphericalBound x:=by
  let r:=Real.arcosh x
  have h0:0  ≤  r:=Real.arcosh_nonneg hx
  have h1:Real.cosh r=x:=Real.cosh_arcosh hx
  change 1/x  ≤  if r=0 then 1 else r/Real.sinh r
  split_ifs with hr
  · exact div_le_one_of_le₀ hx (by linarith)
  · apply (div_le_div_iff₀ (by linarith) (Real.sinh_pos_iff.mpr (lt_of_le_of_ne h0 (Ne.symm hr)))).mpr
    rw [one_mul,←h1];exact sinh_le_rapidity_cosh h0

theorem face_dimension_free (γ:ℝ)(n:ℕ)(X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    ‖physicalFace γ n X Y ξ η‖  ≤  16*sphericalBound (coshDist (X⁻¹*Y)):=by
  let x:=coshDist (X⁻¹*Y)
  let S:=sphericalBound x
  have h1:1  ≤  x:=coshDist_at_least_one _
  have hp:0 < S:=sphericalBound_pos _
  have hr:1/x  ≤  S:=reciprocal_le_spherical h1
  have W:(n:ℂ)+1=↑((n:ℝ)+1):=by norm_cast
  have size:‖physicalFace γ n X Y ξ η‖=Real.pi⁻¹*(((n:ℝ)+1)*‖∫z:ℂ,chartDensity γ n X Y ξ η z‖):=by
    simp only [physicalFace,norm_mul,coherentPhase_norm,W,norm_real,Real.norm_of_nonneg (by positivity : 0  ≤  (n:ℝ)+1),mul_assoc]
  change _  ≤  16*S
  by_cases small:n < 2
  · have p : (n:ℝ)+1 ≤ 2 :=by exact_mod_cast (Nat.succ_le_of_lt small)
    have e:=general_edge_envelope γ n X Y hx hy
    calc _  ≤  Real.pi⁻¹*(((n:ℝ)+1)*(Real.pi*S)) :=by rw [size];gcongr
         _ = ((n:ℝ)+1)*S :=by field_simp [Real.pi_ne_zero]
         _  ≤  16*S :=mul_le_mul_of_nonneg_right (by linarith) hp.le
  by_cases low:x ≤ 2
  · apply (physical_norm_at_most_one γ n X Y hx hy).trans
    have h : (1:ℝ)/2  ≤  1/x:=one_div_le_one_div_of_le (by linarith) low
    linarith
  obtain ⟨r,a,b,ha,hb,phase,changeFrames⟩:=midpoint γ n X Y hx hy
  have Sep:separation r=2*(x-1):=by unfold separation;rw [←phase]
  have hx2:2 < x:=lt_of_not_ge low
  have hs:0 < separation r:=by rw [Sep];linarith
  have hh:=dimension_free_cartan γ r (Nat.le_of_not_gt small) hs ha hb
  rw [size,changeFrames]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr Real.pi_pos.le)).trans
  rw [Sep]
  calc
    _ = 8/(x-1) := by field_simp [Real.pi_ne_zero] <;> ring
    _  ≤  16*(1/x) :=by rw [mul_one_div,div_le_div_iff₀ (by linarith) (by linarith)];linarith
    _  ≤  _ := mul_le_mul_of_nonneg_left hr (by norm_num)

#print axioms face_dimension_free
end
end LQG.SpinFoam.Magnetic
