import LQG.Canonical.AOSHybridExterior
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
def rawAx (k B z u:ℝ):=((k+2)*B-3*z)/u^2
def rawPo (k B z u:ℝ):= B^2/(u^2*(k*B+3*z)^2)*((k+2)*k^2*B+3*z/4*(k^2+3*(k+2*z/B)^2))
def den (k z:ℝ):=k*z+(k+3)
def num (k z:ℝ):=2*k*z^2+(k+3)*z-(k+3)
def gapF (k z:ℝ):= -6*num k z/(den k z)^2
def gap1 (k z:ℝ):= -6*((4*k*z+(k+3))*den k z-2*k*num k z)/(den k z)^3
def sumF (k z:ℝ):=2*((k+2)*(z+1)-3)+gapF k z
def sum1 (k z:ℝ):=2*(k+2)+gap1 k z
theorem pair_factor {k z v:ℝ} (hk:0<k) (hz:0<z) (hv:0<v) :
    rawPo k (z*(z+1)) z v-rawAx k (z*(z+1)) z v=z*gapF k z/v^2 ∧
    rawPo k (z*(z+1)) z v+rawAx k (z*(z+1)) z v=z*sumF k z/v^2 := by
  have hd : den k z≠0 := by unfold den;positivity
  have e : k*(z*(z+1))+3*z=z*den k z := by unfold den;ring
  have h : rawPo k (z*(z+1)) z v-rawAx k (z*(z+1)) z v=z*gapF k z/v^2 := by
    unfold rawPo rawAx gapF;rw [e];field_simp [hz.ne',hv.ne',hd,show z+1≠0 by positivity] <;> unfold den num <;> ring
  refine ⟨h,?_⟩;unfold sumF;unfold rawAx at h ⊢;linear_combination h
theorem gap_slope (k z:ℝ)(hd:den k z≠0):HasDerivAt (gapF k) (gap1 k z) z := by
  have n : HasDerivAt (num k) (4*k*z+(k+3)) z := by
    convert ((((hasDerivAt_id z).pow 2).const_mul (2*k)).add ((hasDerivAt_id z).const_mul (k+3))).sub_const (k+3) using 1 <;> (try rfl) <;> (try (funext y; simp [num,Pi.add_apply] <;> ring)) <;> simp [num] <;> ring
  have d : HasDerivAt (den k) k z := by
    change HasDerivAt (fun x:ℝ=>k*x+(k+3)) k z
    simpa only [id_eq,mul_one] using! ((hasDerivAt_id z).const_mul k).add_const (k+3)
  have h:=(n.const_mul (-6)).fun_div (d.pow 2) (pow_ne_zero 2 hd)
  convert h using 1 <;> (try rfl) <;> (try (funext y;rfl)) <;> (try dsimp [gapF,gap1]) <;> field_simp [hd] <;> ring
theorem sum_slope (k z:ℝ)(hd:den k z≠0):HasDerivAt (sumF k) (sum1 k z) z := by
  change HasDerivAt (fun x=>2*((k+2)*(x+1)-3)+gapF k x) (2*(k+2)+gap1 k z) z
  simpa only [id_eq,mul_one] using! (((((hasDerivAt_id z).add_const 1).const_mul (k+2)).sub_const 3).const_mul 2).fun_add (gap_slope k z hd)
theorem gap_horizon {k:ℝ}(hk:0<k):gapF k 0=6/(k+3) ∧ gap1 k 0= -18*(k+1)/(k+3)^2 ∧
    sumF k 0=2*k*(k+2)/(k+3) ∧ sum1 k 0=2*(k^3+8*k^2+12*k+9)/(k+3)^2 := by
  have ne : k+3≠0 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> simp [gapF,gap1,num,den,sumF,sum1] <;> field_simp [ne] <;> ring
#print axioms pair_factor
#print axioms gap_slope
#print axioms gap_horizon
end
end LQG.Canonical.AOS.Hybrid
