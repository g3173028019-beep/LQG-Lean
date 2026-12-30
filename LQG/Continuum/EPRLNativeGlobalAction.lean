import LQG.Continuum.EPRLNativeFullChartBase

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeFixedAreaInverse
open LQG.Continuum.EPRLFixedAreaComplement
open Complex Matrix Finset Module Filter
open scoped BigOperators Topology Matrix

abbrev NativeBoundaryField := ℕ→FullSlots→ℝ
abbrev NativeFiniteField := Fin 16→FullSlots→ℝ
abbrev NativeGlobalDomain := NativeFiniteField × (Fin 24→LieDomain)

theorem localBase_bound : ∀ (f:Fin 24) (i:LocalSlot),localBase f i<16:=by decide +kernel

def actualFlag (f:Fin 24):Flag:=nativeFlags[f.val]!
def readBoundary (f:Fin 24) (b:NativeFiniteField):BoundaryDomain:=
  fun i=>b ⟨localBase f i,localBase_bound f i⟩ (globalSlot f i)
def readNative (f:Fin 24) (x:NativeGlobalDomain):FullLocalDomain:=(readBoundary f x.1,x.2 f)
theorem readNative_zero (f:Fin 24):readNative f 0=0:=rfl
theorem readNative_add (f:Fin 24) (x y:NativeGlobalDomain):readNative f (x+y)=readNative f x+readNative f y:=rfl
theorem readNative_smul (f:Fin 24) (t:ℝ) (x:NativeGlobalDomain):readNative f (t • x)=t • readNative f x:=rfl
theorem readNative_smooth (f:Fin 24):ContDiff ℝ 2 (readNative f):=by
  have hB:ContDiff ℝ 2 (fun x:NativeGlobalDomain=>readBoundary f x.1):=by
    apply contDiff_pi.mpr
    intro i
    have h0:ContDiff ℝ 2 (fun x:NativeGlobalDomain=>x.1):=contDiff_fst
    have h1:ContDiff ℝ 2 (fun b:NativeFiniteField=>b (⟨localBase f i,localBase_bound f i⟩:Fin 16)):=contDiff_apply ℝ _ _
    have h2:ContDiff ℝ 2 (fun b:FullSlots→ℝ=>b (globalSlot f i)):=contDiff_apply ℝ _ _
    exact h2.comp (h1.comp h0)
  have hU:ContDiff ℝ 2 (fun x:NativeGlobalDomain=>x.2 f):=
    (show ContDiff ℝ 2 (fun u:Fin 24→LieDomain=>u f) from contDiff_apply ℝ _ _).comp contDiff_snd
  exact hB.prodMk hU

def originalNativeAction (S:Fin 24→CriticalConfiguration) (B:∀ f,NativeBoundaryChart (S f))
    (gamma:ℝ) (x:NativeGlobalDomain):ℂ:=
  ∑ f:Fin 24,physicalLocalAction (S f) (B f) (actualFlag f) gamma (readNative f x)

theorem originalNativeAction_smooth (S:Fin 24→CriticalConfiguration) (B:∀ f,NativeBoundaryChart (S f))
    (gamma:ℝ) (one:∀ f e,(S f).D.twoSpin e=1):
    ContDiffAt ℝ 2 (originalNativeAction S B gamma) 0:=by
  apply ContDiffAt.sum
  intro f _
  have H:=physicalLocalAction_smooth (S f) (B f) (actualFlag f) gamma (one f)
  have H':ContDiffAt ℝ 2 (physicalLocalAction (S f) (B f) (actualFlag f) gamma) (readNative f 0):=by simpa [readNative_zero] using H
  exact H'.comp 0 (readNative_smooth f).contDiffAt

theorem original_native_hessian_pullback (S:Fin 24→CriticalConfiguration) (B:∀ f,NativeBoundaryChart (S f))
    (gamma:ℝ) (one:∀ f e,(S f).D.twoSpin e=1) (x y:NativeGlobalDomain):
    hessian (originalNativeAction S B gamma) x y=
      ∑ f:Fin 24,hessian (physicalLocalAction (S f) (B f) (actualFlag f) gamma)
        (readNative f x) (readNative f y):=by
  unfold originalNativeAction
  let G (f:Fin 24):FullLocalDomain→ℂ:=physicalLocalAction (S f) (B f) (actualFlag f) gamma
  have H (f:Fin 24):ContDiffAt ℝ 2 (G f) 0:=physicalLocalAction_smooth _ _ _ _ (one f)
  have H' (f:Fin 24):ContDiffAt ℝ 2 (fun w=>G f (readNative f w)) 0:=by
    have C:ContDiffAt ℝ 2 (G f) (readNative f 0):=by simpa [readNative_zero] using H f
    exact C.comp 0 (readNative_smooth f).contDiffAt
  rw [hessian_finite_sum (fun f w=>G f (readNative f w)) H']
  apply Finset.sum_congr rfl
  intro f _
  have he (t s:ℝ):readNative f (t • x+s • y)=t • readNative f x+s • readNative f y:=by rw [readNative_add,readNative_smul,readNative_smul]
  apply Complex.ext
  · have h1:=component_mixed (H' f) x y Complex.reCLM
    have h2:=component_mixed (H f) (readNative f x) (readNative f y) Complex.reCLM
    simp only [he] at h1
    exact h1.symm.trans h2
  · have h1:=component_mixed (H' f) x y Complex.imCLM
    have h2:=component_mixed (H f) (readNative f x) (readNative f y) Complex.imCLM
    simp only [he] at h1
    exact h1.symm.trans h2

def actualBlochBoundary (q:Torus) (z:FullVector):Fin 16→FullSlots→ℂ:=
  fun p i=>basePhase q p.val*z i
theorem actual_bloch_pullback (q:Torus) (z:FullVector) (f:Fin 24) (i:LocalSlot):
    actualBlochBoundary q z ⟨localBase f i,localBase_bound f i⟩ (globalSlot f i)=
      (pullback q f *ᵥ z) i:=by rw [pullback_apply];rfl

#print axioms localBase_bound
#print axioms originalNativeAction_smooth
#print axioms original_native_hessian_pullback
#print axioms actual_bloch_pullback
end
end LQG.Continuum.EPRLNativeFullChart
