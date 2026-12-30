import LQG.Continuum.EPRLNativeRestRows
import LQG.Continuum.EPRLNativeConormalScale

namespace LQG.Continuum.EPRLNativeWeightedRows
noncomputable section
set_option maxHeartbeats 700000
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeRestConormal
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeClosureTransport (charge charge_zero charge_differentiable)
open LQG.Continuum.EPRLOriginalGroupLinearization
open Complex Matrix Filter
open scoped Topology BigOperators Matrix ComplexConjugate
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

/-- The physical signed sinh is a SINGLE value on both oriented
ends of each true wedge. The actual original Gram first-jet theorem
supplies these equations at its native signed reference. -/
structure FaceSinhJet where
  s:Face→ℝ→ℝ
  smooth:∀ e,DifferentiableAt ℝ (s e) 0
  nonzero:∀ e,s e 0≠0
  left0:∀ e k,restAxis (V.frames e.val.1 0) k (boostGram (V.frames e.val.2 0))=
    s e 0*boundaryAxis k (V.front e 0)
  right0:∀ e k,restAxis (V.frames e.val.2 0) k (boostGram (V.frames e.val.1 0))=
    s e 0*boundaryAxis k (V.back e 0)
  leftJet:∀ e k,HasDerivAt (fun t=>restAxis (V.frames e.val.1 t) k (boostGram (V.frames e.val.2 t))-
    s e t*boundaryAxis k (V.front e t)) 0 0
  rightJet:∀ e k,HasDerivAt (fun t=>restAxis (V.frames e.val.2 t) k (boostGram (V.frames e.val.1 t))-
    s e t*boundaryAxis k (V.back e t)) 0 0

def faceCoeff (J:FaceSinhJet V) (e:Face) (t:ℝ):ℝ :=
  V.spin e t/(W (f:=f) e.val.1*W (f:=f) e.val.2*J.s e t)

def pairCoeff (J:FaceSinhJet V) (a b:Tet) (t:ℝ):ℝ :=
  if h:a<b then faceCoeff V J ⟨(a,b),h⟩ t
  else if h:b<a then faceCoeff V J ⟨(b,a),h⟩ t else 0

theorem pairCoeff_symm (J:FaceSinhJet V) (a b:Tet) (t:ℝ):
    pairCoeff V J a b t=pairCoeff V J b a t := by
  unfold pairCoeff
  rcases lt_trichotomy a b with h|h|h
  · simp [h,not_lt_of_gt h]
  · subst b; rfl
  · simp [h,not_lt_of_gt h]

theorem pairCoeff_self (J:FaceSinhJet V) (a:Tet) (t:ℝ):pairCoeff V J a a t=0 := by simp [pairCoeff]

theorem pairCoeff_face (J:FaceSinhJet V) (e:Face) (t:ℝ):
    pairCoeff V J e.val.1 e.val.2 t=faceCoeff V J e t:=by
  unfold pairCoeff
  rw [dif_pos e.property]

theorem faceCoeff_differentiable (J:FaceSinhJet V) (e:Face):
    DifferentiableAt ℝ (faceCoeff V J e) 0 := by
  unfold faceCoeff
  exact ((V.spinSmooth e).differentiableAt (by norm_num)).div
    ((differentiableAt_const _).mul (J.smooth e)) (mul_ne_zero (mul_ne_zero (W_ne (hf:=hf) _) (W_ne (hf:=hf) _)) (J.nonzero e))

theorem pairCoeff_differentiable (J:FaceSinhJet V) (a b:Tet):
    DifferentiableAt ℝ (pairCoeff V J a b) 0 := by
  unfold pairCoeff
  by_cases h:a<b
  · simpa [h] using faceCoeff_differentiable V J ⟨(a,b),h⟩
  · by_cases h':b<a
    · simpa [h,h'] using faceCoeff_differentiable V J ⟨(b,a),h'⟩
    · simp [h,h']

def fullCoeff (J:FaceSinhJet V) (k:ℝ) (a b:Tet) (t:ℝ):ℝ :=
  if a=b then k else pairCoeff V J a b t

theorem fullCoeff_differentiable (J:FaceSinhJet V) (k:ℝ) (a b:Tet):
    DifferentiableAt ℝ (fullCoeff V J k a b) 0 := by
  by_cases h:a=b
  · have he:fullCoeff V J k a b=(fun _:ℝ=>k):=by funext t; simp [fullCoeff,h]
    rw [he]
    exact differentiableAt_const _
  · have he:fullCoeff V J k a b=pairCoeff V J a b:=by funext t; simp [fullCoeff,h]
    rw [he]
    exact pairCoeff_differentiable V J a b

theorem fullCoeff_symm (J:FaceSinhJet V) (k:ℝ) (a b:Tet) (t:ℝ):
    fullCoeff V J k a b t=fullCoeff V J k b a t := by
  by_cases h:a=b
  · subst b;rfl
  · simp [fullCoeff,h,Ne.symm h,pairCoeff_symm V J a b t]

def row (J:FaceSinhJet V) (k:ℝ) (a:Tet) (t:ℝ):Vec :=
  fun l=>∑ b:Tet,fullCoeff V J k a b t*normalCurve V b t l

def faceWeighted (J:FaceSinhJet V) (a:Tet) (k:Fin 3) (e:Face) (t:ℝ):ℝ :=
  if e.val.1=a then faceCoeff V J e t*W (f:=f) e.val.2*restAxis (V.frames a t) k (boostGram (V.frames e.val.2 t))
  else if e.val.2=a then faceCoeff V J e t*W (f:=f) e.val.1*restAxis (V.frames a t) k (boostGram (V.frames e.val.1 t)) else 0

theorem row_rest_sum (J:FaceSinhJet V) (c:ℝ) (a:Tet) (k:Fin 3) (t:ℝ):
    restAxis (V.frames a t) k (covMatrix (row V J c a t))=∑ e:Face,faceWeighted V J a k e t := by
  let G:Vec→ₗ[ℝ]ℝ:=(restAxis (V.frames a t) k).comp covMap
  have hrow:row V J c a t=∑ b:Tet,fullCoeff V J c a b t • normalCurve V b t:=by
    funext l
    simp [row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have H:=congrArg G hrow
  simp only [G,LinearMap.comp_apply,covMap,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,normalCurve_matrix] at H
  change _=∑ b:Tet,fullCoeff V J c a b t*(W (f:=f) b*restAxis (V.frames a t) k (boostGram (V.frames b t))) at H
  rw [H]
  let F:=fun b:Tet=>fullCoeff V J c a b t*(W (f:=f) b*restAxis (V.frames a t) k (boostGram (V.frames b t)))
  have hSelf:F a=0:=by simp [F,rest_self]
  rw [←nodeSumNeighbors a F hSelf]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1:e.val.1=a
  · have hn:e.val.2≠a:=by rw [←h1];exact e.property.ne'
    rw [if_pos h1]
    unfold F faceWeighted
    rw [if_pos h1,fullCoeff,if_neg (Ne.symm hn),←h1,pairCoeff_face]
    ring
  · by_cases h2:e.val.2=a
    · have hn:e.val.1≠a:=h1
      rw [if_neg h1,if_pos h2]
      unfold F faceWeighted
      rw [if_neg h1,if_pos h2,fullCoeff,if_neg (Ne.symm hn),←h2,pairCoeff_symm V J e.val.2 e.val.1 t,pairCoeff_face]
      ring
    · simp [faceWeighted,h1,h2]

def chargeTerm (a:Tet) (k:Fin 3) (e:Face) (t:ℝ):ℝ :=
  V.spin e t*(if e.val.1=a then boundaryAxis k (V.front e t)
    else if e.val.2=a then boundaryAxis k (V.back e t) else 0)

theorem faceWeighted_error_jet (J:FaceSinhJet V) (a:Tet) (k:Fin 3) (e:Face):
    faceWeighted V J a k e 0-chargeTerm V a k e 0/W (f:=f) a=0 ∧
    HasDerivAt (fun t=>faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a) 0 0 := by
  have hs:J.s e 0≠0:=J.nonzero e
  have hS:∀ᶠ t in 𝓝 0,J.s e t≠0:=(J.smooth e).continuousAt.eventually_ne hs
  by_cases h1:e.val.1=a
  · let E:=fun t=>restAxis (V.frames e.val.1 t) k (boostGram (V.frames e.val.2 t))-
      J.s e t*boundaryAxis k (V.front e t)
    have E0:E 0=0:=sub_eq_zero.mpr (J.left0 e k)
    have hD:HasDerivAt E 0 0:=J.leftJet e k
    let M:=fun t=>faceCoeff V J e t*W (f:=f) e.val.2
    have hM:DifferentiableAt ℝ M 0:=(faceCoeff_differentiable V J e).mul_const _
    have hME:HasDerivAt (fun t=>M t*E t) 0 0:=by simpa [E0] using hM.hasDerivAt.fun_mul hD
    have he:(fun t=>M t*E t)=ᶠ[𝓝 0](fun t=>faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a) := by
      filter_upwards [hS] with t ht
      simp only [M,E,faceWeighted,chargeTerm,if_pos h1,faceCoeff]
      rw [←h1]
      field_simp [W_ne (hf:=hf) e.val.1,W_ne (hf:=hf) e.val.2,ht]
    exact ⟨by
        have hh:=he.self_of_nhds
        change M 0*E 0=faceWeighted V J a k e 0-chargeTerm V a k e 0/W (f:=f) a at hh
        rw [E0,mul_zero] at hh
        exact hh.symm,hME.congr_of_eventuallyEq he.symm⟩
  · by_cases h2:e.val.2=a
    · let E:=fun t=>restAxis (V.frames e.val.2 t) k (boostGram (V.frames e.val.1 t))-
        J.s e t*boundaryAxis k (V.back e t)
      have E0:E 0=0:=sub_eq_zero.mpr (J.right0 e k)
      have hD:HasDerivAt E 0 0:=J.rightJet e k
      let M:=fun t=>faceCoeff V J e t*W (f:=f) e.val.1
      have hM:DifferentiableAt ℝ M 0:=(faceCoeff_differentiable V J e).mul_const _
      have hME:HasDerivAt (fun t=>M t*E t) 0 0:=by simpa [E0] using hM.hasDerivAt.fun_mul hD
      have he:(fun t=>M t*E t)=ᶠ[𝓝 0](fun t=>faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a) := by
        filter_upwards [hS] with t ht
        simp only [M,E,faceWeighted,chargeTerm,if_neg h1,if_pos h2,faceCoeff]
        rw [←h2]
        field_simp [W_ne (hf:=hf) e.val.1,W_ne (hf:=hf) e.val.2,ht]
      exact ⟨by
        have hh:=he.self_of_nhds
        change M 0*E 0=faceWeighted V J a k e 0-chargeTerm V a k e 0/W (f:=f) a at hh
        rw [E0,mul_zero] at hh
        exact hh.symm,hME.congr_of_eventuallyEq he.symm⟩
    · simp [faceWeighted,chargeTerm,h1,h2]
      exact hasDerivAt_const _ _

theorem row_rest_value_and_derivative (J:FaceSinhJet V) (c:ℝ) (a:Tet) (k:Fin 3)
    (closure:deriv (charge V a k) 0=0):
    restAxis (V.frames a 0) k (covMatrix (row V J c a 0))=0 ∧
    HasDerivAt (fun t=>restAxis (V.frames a t) k (covMatrix (row V J c a t))) 0 0 := by
  let E:=fun t=>∑ e:Face,(faceWeighted V J a k e t-chargeTerm V a k e t/W (f:=f) a)
  have hE0:E 0=0:=Finset.sum_eq_zero (fun e _=>(faceWeighted_error_jet V J a k e).1)
  have hE:HasDerivAt E 0 0 := by
    have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>(faceWeighted_error_jet V J a k e).2)
    simpa only [Finset.sum_const_zero] using H
  have hEq:(fun t=>restAxis (V.frames a t) k (covMatrix (row V J c a t)))=
      fun t=>E t+charge V a k t/W (f:=f) a := by
    funext t
    rw [row_rest_sum]
    unfold E
    simp only [Finset.sum_sub_distrib,←Finset.sum_div]
    have hc:charge V a k t=∑ e:Face,chargeTerm V a k e t:=rfl
    rw [hc,sub_add_cancel]
  refine ⟨?_,?_⟩
  · rw [show restAxis (V.frames a 0) k (covMatrix (row V J c a 0))=E 0+charge V a k 0/W (f:=f) a from congrFun hEq 0,
      hE0,charge_zero,zero_div,add_zero]
  · rw [hEq]
    have hC:HasDerivAt (charge V a k) 0 0 := (charge_differentiable V a k).hasDerivAt.congr_deriv closure
    simpa using hE.fun_add (hC.div_const (W (f:=f) a))

/-- The exact native original closure fixes the same nonzero
reference coefficient on all ten physical faces. Its derivative
leaves precisely the genuine off-diagonal conormal tangent equations. -/
theorem physical_weighted_conormal_rows (J:FaceSinhJet V)
    (closure:∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0):
    ∃ c:ℝ,c≠0 ∧
      ∃ dN:Tet→Vec,∃ dS:Tet→Tet→ℝ,
      (∀ a l,HasDerivAt (fun t=>normalCurve V a t l) (dN a l) 0) ∧
      (∀ a b,HasDerivAt (fullCoeff V J c a b) (dS a b) 0) ∧
      (∀ a b,fullCoeff V J c a b 0=c) ∧
      (∀ a b,dS a b=dS b a) ∧
      ∀ a,wedgeVanishing (covector f a) (fun l=>weighted f (dS a) l+c*(∑ b,dN b l)) := by
  let S:=fun a b=>pairCoeff V J a b 0
  have hS:∀ a b,S a b=S b a:=fun a b=>pairCoeff_symm V J a b 0
  have hRow0:∀ a,row V J 0 a 0=weighted f (S a) := by
    intro a
    funext l
    simp only [row,weighted,normalCurve_zero]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hh:a=b
    · subst b;simp [fullCoeff,S,pairCoeff_self]
    · simp [fullCoeff,S,hh]
  have hw:∀ a,wedgeVanishing (covector f a) (weighted f (S a)) := by
    intro a
    apply native_row_rest_wedge f hf a
    intro k
    rw [←hRow0,←V.frames0]
    exact (row_rest_value_and_derivative V J 0 a k (closure a k)).1
  obtain ⟨c,hc⟩:=actual_wedge_closure_rank_one f hf S hS hw
  have hcNZ:c≠0 := by
    have h:=hc 0 1 (by decide)
    let e:Face:=⟨(0,1),by decide⟩
    have he:S 0 1=faceCoeff V J e 0:=pairCoeff_face V J e 0
    rw [he] at h
    rw [←h]
    exact div_ne_zero (V.spin_positive e).ne' (mul_ne_zero (mul_ne_zero (W_ne (hf:=hf) _) (W_ne (hf:=hf) _)) (J.nonzero e))
  let dN:=fun a l=>deriv (fun t=>normalCurve V a t l) 0
  let dS:=fun a b=>deriv (fullCoeff V J c a b) 0
  have dNjet:∀ a l,HasDerivAt (fun t=>normalCurve V a t l) (dN a l) 0 :=
    fun a l=>((normalCurve_smooth V a l).differentiableAt (by norm_num)).hasDerivAt
  have dSjet:∀ a b,HasDerivAt (fullCoeff V J c a b) (dS a b) 0 :=
    fun a b=>(fullCoeff_differentiable V J c a b).hasDerivAt
  have hC:∀ a b,fullCoeff V J c a b 0=c := by
    intro a b
    by_cases h:a=b
    · simp [fullCoeff,h]
    · simpa [fullCoeff,h,S] using hc a b h
  have dsym:∀ a b,dS a b=dS b a:=by
    intro a b
    unfold dS
    rw [show fullCoeff V J c a b=fullCoeff V J c b a from funext (fullCoeff_symm V J c a b)]
  refine ⟨c,hcNZ,dN,dS,dNjet,dSjet,hC,dsym,?_⟩
  intro a
  let D:=fun l=>weighted f (dS a) l+c*(∑ b,dN b l)
  have row0:row V J c a 0=0:=by
    funext l
    simp only [row,hC,normalCurve_zero,←Finset.mul_sum]
    have hZ:=congrFun (actual_sum_zero f hf) l
    simp only [weighted,one_mul,Pi.zero_apply] at hZ
    rw [hZ,mul_zero,Pi.zero_apply]
  have dRow:∀ l,HasDerivAt (fun t=>row V J c a t l) (D l) 0 := by
    intro l
    have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun b _=>(dSjet a b).fun_mul (dNjet b l))
    simpa [row,D,weighted,hC,normalCurve_zero,Finset.sum_add_distrib,←Finset.mul_sum] using H
  apply native_row_rest_wedge f hf a D
  intro k
  have hP:=restCov_zero_row_derivative V a k row0 dRow
  have hQ:HasDerivAt (fun t=>restAxis (V.frames a t) k (covMatrix (row V J c a t))) 0 0 :=
    (row_rest_value_and_derivative V J c a k (closure a k)).2
  have hZero := hP.deriv.symm.trans hQ.deriv
  simpa [V.frames0] using hZero

#print axioms faceWeighted_error_jet
#print axioms physical_weighted_conormal_rows
end
end LQG.Continuum.EPRLNativeWeightedRows
