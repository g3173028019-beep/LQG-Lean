import LQG.Canonical.FormOperator
/-! Compact form Hamiltonian: its point-spectrum subspaces are complete
and each has finite dimension. The shift is an actual inverse on the
maximal operator domain. -/
namespace LQG.Canonical.FormOperator
noncomputable section
open scoped InnerProductSpace LinearPMap
variable {D H:Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem shifted_inverse(β:Data D H)(x:(A β).domain):B β (A β x+(x:H))=(x:H):=by
  obtain ⟨f,rfl⟩:=lift_surj β x;rw [eval,lift_val,sub_add_cancel]
def eig(β:Data D H)(r:ℂ):Submodule ℂ H:=
  (((A β).toFun-r •(A β).domain.subtype).ker).map (A β).domain.subtype
theorem eig_iff(β:Data D H)(r:ℂ)(u:H):u∈eig β r ↔ ∃hu:u∈(A β).domain,A β ⟨u,hu⟩=r •u:=by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,sub_eq_zero.mp hv⟩
  · rintro ⟨hu,hv⟩
    exact ⟨⟨u,hu⟩,sub_eq_zero.mpr hv,rfl⟩
theorem resolvent_eigen(β:Data D H){u:H}{μ:ℂ}(hm:μ≠0)(h:B β u=μ •u):
    u∈eig β (μ⁻¹-1):=by
  have m:B β (μ⁻¹ •u)=u:=by rw [map_smul,h,smul_smul,inv_mul_cancel₀ hm,one_smul]
  let v:=lift β (μ⁻¹ •u)
  have ev:(v:H)=u:=m
  apply (eig_iff ..).mpr;refine ⟨ev ▸ v.property,?_⟩
  have one:A β v=(μ⁻¹-1) •u:=by rw [show v=lift β (μ⁻¹ •u) from rfl,eval,m,sub_smul,one_smul]
  exact (congrArg (A β) (Subtype.ext ev.symm)).trans one
theorem pencil(β:Data D H){r:ℂ}{u:H}(h:u∈eig β r): (r+1) • B β u=u:=by
  obtain ⟨hu,hh⟩:=(eig_iff ..).mp h
  have d:=shifted_inverse β ⟨u,hu⟩
  rw [hh] at d;change B β (r •u +u)=u at d
  rw [map_add,map_smul] at d
  simpa only [add_smul,one_smul] using d
theorem eig_eq(β:Data D H)(r:ℂ)(hr:r+1≠0):eig β r=Module.End.eigenspace (B β).toLinearMap (r+1)⁻¹:=by
  ext u;rw [Module.End.mem_eigenspace_iff];change _ ↔ B β u=(r+1)⁻¹ •u
  constructor
  · intro h
    have e:=congrArg (fun y:H=>(r+1)⁻¹ •y) (pencil β h)
    simpa only [smul_smul,inv_mul_cancel₀ hr,one_smul] using e
  · intro h
    have e:=resolvent_eigen β (inv_ne_zero hr) h
    simpa only [inv_inv,add_sub_cancel_right] using e
theorem finite_multiplicity(β:Data D H)(r:ℂ):FiniteDimensional ℂ (eig β r):=by
  by_cases h:r+1=0
  · have e:eig β r=⊥:=by
      apply (Submodule.eq_bot_iff _).mpr;intro u hu
      have s:=pencil β hu;rw [h,zero_smul] at s;exact s.symm
    rw [e];infer_instance
  · rw [eig_eq β r h]
    exact ContinuousLinearMap.finite_dimensional_eigenspace (compact β) _ (inv_ne_zero h)
theorem complete_eigenmodes(β:Data D H):(⨆r:ℂ,eig β r).topologicalClosure=⊤:=by
  have ort:=(ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (T:=B β) (compact β) (positive β).isSymmetric)
  have inc:(⨆μ:ℂ,Module.End.eigenspace (B β).toLinearMap μ)≤⨆r:ℂ,eig β r:=by
    apply iSup_le;intro μ u h
    have he:=Module.End.mem_eigenspace_iff.mp h
    by_cases hm:μ=0
    · subst μ;rw [zero_smul] at he
      have hz:u=0:=(inj β) (he.trans (map_zero (B β)).symm)
      rw [hz];exact Submodule.zero_mem _
    · exact (le_iSup (eig β) (μ⁻¹-1)) (resolvent_eigen β hm he)
  have eo:(⨆r:ℂ,eig β r)ᗮ=⊥:=le_antisymm ((Submodule.orthogonal_le inc).trans ort.le) bot_le
  rw [←Submodule.orthogonal_orthogonal_eq_closure,eo,Submodule.bot_orthogonal_eq_top]
#print axioms shifted_inverse
#print axioms finite_multiplicity
#print axioms complete_eigenmodes
end
end LQG.Canonical.FormOperator
