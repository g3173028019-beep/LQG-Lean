import LQG.Phenomenology.BianchiLocalExistence

/-! # Identification of the flow with the six physical Bianchi equations
Check all canonical basis directions at fixed charge or triad, with the
dependence of μ̄_i on the physical volume kept inside the Hamiltonian.
The result connects the genuine local ODE to the same physical
CanonicalAt predicate used in the late-time sufficient-basin theorem.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge Real Set
noncomputable section

theorem path_linear {M : Model} {p : ℝ} (v w : Chart) :
    HasDerivAt (fun s:ℝ=>H M p (v+s•w)) ((fderiv ℝ (H M p) v) w) 0 := by
  have hh : HasDerivAt (fun s:ℝ=>v+s•w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have hd := ((H_smooth M p 1).differentiable_one (v+(0:ℝ)•w)).hasFDerivAt
  simpa [Function.comp_def] using hd.comp_hasDerivAt 0 hh

theorem path_charge (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    bracketScale M*fderiv ℝ (H M p) v (eU i)=chargeRate M (energy p) v.1 v.2 i := by
  have he (s : ℝ) : v+s•eU i=(translateLeg v.1 i s,v.2) := by
    ext j <;> simp [eU,translateLeg,Pi.single_apply] <;> split <;> simp_all
  rw [←(path_linear (M:=M) (p:=p) v (eU i)).deriv]
  unfold chargeRate bracketScale
  simp_rw [he];rfl

def atGrad (M : Model) (v : Chart) (i : Fin 3) : ℝ :=
  let h:=holonomyPhase M v.1 v.2
  ![grad M (h 0) (h 1) (h 2), grad M (h 1) (h 2) (h 0), grad M (h 2) (h 0) (h 1)] i

theorem path_triad (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    fderiv ℝ (H M p) v (eZ i)=M.lam*atGrad M v i/(8*Real.pi*M.G*M.lam^2) := by
  let V:=chartVolume v.1
  let h:=holonomyPhase M v.1 v.2
  let δ:=fun j:Fin 3=>if j=i then (1:ℝ) else 0
  have hV : 0<V:=exp_pos _
  have hx (j : Fin 3) : HasDerivAt (fun s:ℝ=>h j+s*(M.lam/V*δ j)) (M.lam/V*δ j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (M.lam/V*δ j)).const_add (h j)
  have hc (s : ℝ) (j : Fin 3) :
      holonomyPhase M (v+s•eZ i).1 (v+s•eZ i).2 j = h j+s*(M.lam/V*δ j) := by
    simp [eZ,holonomyPhase,h,V,δ,Pi.single_apply]
    split <;> simp_all <;> ring
  let g:=fun s:ℝ=>F M (h 0+s*(M.lam/V*δ 0)) (h 1+s*(M.lam/V*δ 1)) (h 2+s*(M.lam/V*δ 2))
  have hd:=F_along M (hx 0) (hx 1) (hx 2)
  have hF : HasDerivAt g (M.lam/V*atGrad M v i) 0 := by
    apply hd.congr_deriv
    simp only [zero_mul,add_zero,weightedGrad]
    fin_cases i <;> simp [δ,atGrad,h] <;> ring
  have he : (fun s:ℝ=>H M p (v+s•eZ i))=
      fun s =>V*g s/(8*Real.pi*M.G*M.lam^2)+energy p V := by
    funext s
    unfold H chartHamiltonian anisotropicConstraint
    simp_rw [hc]
    simp [V,g,eZ]
  have h1 := path_linear (M:=M) (p:=p) v (eZ i)
  rw [he] at h1
  have h2 := (((hF.const_mul V).div_const (8*Real.pi*M.G*M.lam^2)).add_const (energy p V))
  rw [h1.unique h2]
  field_simp [hV.ne']

theorem drift_coords (M : Model) (p : ℝ) (v : Chart) (i : Fin 3) :
    (drift M p v).1 i = -M.γ/M.lam*atGrad M v i ∧
    (drift M p v).2 i = chargeRate M (energy p) v.1 v.2 i := by
  have h1 : (drift M p v).1 i= -(bracketScale M)*fderiv ℝ (H M p) v (eZ i) := by
    simp [drift,eU,eZ,Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq,Prod.fst_sum]
  have h2 : (drift M p v).2 i= (bracketScale M)*fderiv ℝ (H M p) v (eU i) := by
    simp [drift,eU,eZ,Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq,Prod.snd_sum]
  refine ⟨?_,h2.trans (path_charge M p v i)⟩
  rw [h1,path_triad,bracketScale]
  field_simp [Real.pi_ne_zero,M.G_pos.ne',M.lam_pos.ne']
  <;> ring

/-- The sufficient basin uses exactly the ODE that locally exists for
every point on the physical massless Hamiltonian sheet. -/
theorem genuine_local_CanonicalAt (M : Model) (p t₀ : ℝ) (v : Chart) (hs : H M p v=0) :
    ∃ u z : ℝ→Vec, (u t₀,z t₀)=v ∧ ∃ ε>0, ∀ t∈Ioo (t₀-ε) (t₀+ε),
      CanonicalAt M (energy p) u z t := by
  obtain ⟨f,h0,ε,hε,hsol⟩:=local_solution M p t₀ v
  refine ⟨fun t=>(f t).1,fun t=>(f t).2,h0,ε,hε,?_⟩
  intro t ht
  obtain ⟨hd,hH⟩:=hsol _ ht
  have hx (i : Fin 3) := hasDerivAt_pi.mp hd.fst i
  have hz (i : Fin 3) := hasDerivAt_pi.mp hd.snd i
  refine ⟨?_,?_,?_,?_,hH.trans hs⟩
  · exact (hx 0).congr_deriv (drift_coords M p (f t) 0).1
  · exact (hx 1).congr_deriv (drift_coords M p (f t) 1).1
  · exact (hx 2).congr_deriv (drift_coords M p (f t) 2).1
  · intro i;exact (hz i).congr_deriv (drift_coords M p (f t) i).2

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.genuine_local_CanonicalAt
