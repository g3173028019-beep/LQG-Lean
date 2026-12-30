import LQG.Canonical.ChangingSpinCreationShift
import LQG.Canonical.CoreClosureCalculus
/-! Exact rank-one positive commutator of the graph-changing vertex
with the oldest-minus unilateral shift. The virial identity is proved
on the original finite core, and extended in the graph norm, without
postulating a spectral theorem, compactness, or an eigenfunction. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
def Z:H→L[ℂ]H:=(innerSL ℂ (ket [])).smulRight ((dn:ℂ) •ket [])
theorem Z_apply(x:H):Z x=x [] •((dn:ℂ) •ket []):=by rw [Z,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,ket_eval]
theorem Z_ket(p:Word):Z (ket p)=if p=[] then (dn:ℂ) •ket [] else 0:=by
  rw [Z_apply,ket_coeff];by_cases h:p=[] <;>simp [h]
theorem commutator(g:ℝ)(f:Word→₀ℂ):vertex g (shiftCore f)=S (vertex g f)+Z (synth f):=by
  have h:(vertex g).comp shiftCore=S.toLinearMap.comp (vertex g)+Z.toLinearMap.comp synth:=by
    apply Finsupp.lhom_ext;intro p c
    simp only [LinearMap.comp_apply,LinearMap.add_apply,shift_single,vertex,synth,Finsupp.linearCombination_single,
      LinearIsometry.coe_toLinearMap,ContinuousLinearMap.coe_coe,map_smul,commutator_column,Z_ket,smul_add]
  exact LinearMap.congr_fun h f
theorem positive_pair(x:H):inner ℂ x (Z x)=Complex.ofReal (dn*‖x []‖^2):=by
  rw [Z_apply,inner_smul_right,inner_smul_right,←inner_conj_symm (𝕜:=ℂ) x (ket []),ket_eval]
  rw [mul_left_comm,Complex.ofReal_mul]
  congr 1;rw [Complex.ofReal_pow];simpa only [Complex.star_def] using Complex.mul_conj' (x [])
theorem virial(g:ℝ)(f:Word→₀ℂ):
    inner ℂ (vertex g f) (S (synth f))-inner ℂ (synth f) (S (vertex g f))=inner ℂ (synth f) (Z (synth f)):=by
  rw [←synth_shift,core_sym,commutator,inner_add_right];ring
def graph(g:ℝ):Set (H×H):=Set.range (fun f:Word→₀ℂ=>(synth f,vertex g f))
theorem closed_virial(g:ℝ){x y:H}(h:(x,y)∈closure (graph g)):
    inner ℂ y (S x)-inner ℂ x (S y)=inner ℂ x (Z x):=by
  apply CoreClosure.virial (graph g) S.toContinuousLinearMap Z _ (x,y) h
  rintro _ ⟨f,rfl⟩;exact virial g f
theorem bare_amplitude_zero(g E:ℝ){x:H}(h:(x,(E:ℂ) •x)∈closure (graph g)):x []=0:=by
  have eq:=closed_virial g h
  rw [inner_smul_left,map_smul,inner_smul_right,Complex.conj_ofReal,sub_self,positive_pair] at eq
  have de:0<dn:=by unfold dn;positivity
  have e:dn*‖x []‖^2=0:=Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using eq.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left de.ne'))
#print axioms commutator
#print axioms closed_virial
#print axioms bare_amplitude_zero
end
end LQG.Canonical.ChangingSpinTree
