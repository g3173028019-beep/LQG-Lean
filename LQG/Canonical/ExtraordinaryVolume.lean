import LQG.Geometry.ActualVolume

/-! Extraordinary vertices created at a split original edge carry no AL
volume even off the Gauss singlet. This uses the actual finite-valence
spin matrices, orientation factors and spectral square root. The argument
also applies to a holonomy insertion if the before/after tangent legs
stay in the plane; zero initial volume alone would NOT justify it.
Compare Thiemann, Quantum Spin Dynamics II, gr-qc/9606090, §1. -/
namespace LQG.Canonical.Extraordinary
open LQG.Geometry.FluxTetrahedron LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open Matrix Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

def coplanar {ι:Type} (T:ι→V) := ∃u v:V,∀i,∃r s:ℝ,T i=r •u+s •v

theorem planar_triple (u v:V) (a b c d e f:ℝ) :
    jac (a • u+b • v) (c • u+d • v) (e • u+f • v)=0 :=by
  simp [jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply];ring

theorem planar_sign {ι:Type} {T:ι→V} (h:coplanar T) (t:Triple ι) : orientation T t=0 :=by
  obtain ⟨u,v,w⟩:=h
  obtain ⟨a,b,h₁⟩:=w t.1;obtain ⟨c,d,h₂⟩:=w t.2.1;obtain ⟨e,f,h₃⟩:=w t.2.2
  simp [orientation,h₁,h₂,h₃,planar_triple]

theorem planar_Q {ι:Type} [Fintype ι] [LinearOrder ι] (n:ι→ℕ) {T:ι→V} (h:coplanar T) : actualQ n T=0 :=by
  simp [actualQ,raw,planar_sign h]

theorem planar_V {ι:Type} [Fintype ι] [LinearOrder ι] (κ:ℝ) (n:ι→ℕ) {T:ι→V} (h:coplanar T)
    (v:SpinBasis n→ℂ):Vop κ n T*ᵥv=0 :=by
  have vv:=V_eigen κ n T v 0 (by simp [planar_Q n h]);simpa [shape] using vv

def cut (p q:V) (t:ℝ) : V:=p+t •(q-p)
def splitStar (p q w:V) (t:ℝ) : Fin 3→V := ![p-cut p q t,q-cut p q t,w-cut p q t]

theorem split_coplanar (p q w:V) (t:ℝ) : coplanar (splitStar p q w t) :=by
  refine ⟨q-p,w-cut p q t,?_⟩;intro i;fin_cases i
  · refine ⟨-t,0,?_⟩;simp [splitStar,cut]
  · refine ⟨1-t,0,?_⟩;simp [splitStar,cut,sub_smul];abel
  · exact ⟨0,1,by simp [splitStar]⟩

theorem split_volume_is_zero (κ t:ℝ) (p q w:V) (n:Fin 3→ℕ) (v:SpinBasis n→ℂ) :
    Vop κ n (splitStar p q w t)*ᵥv=0 := planar_V _ _ (split_coplanar p q w t) v

theorem add_retraced {ι:Type} {T:ι→V} (h:coplanar T) (i:ι) (t:ℝ) :
    coplanar (Sum.elim T (fun _:Unit=>t • T i)) :=by
  obtain ⟨u,v,w⟩:=h;use u,v;rintro (k|_)
  · exact w k
  · obtain ⟨a,b,e⟩:=w i; refine ⟨t*a,t*b,?_⟩;simp [e,smul_add,smul_smul]

/-- Any rectangular spin-channel matrix, so in particular regardless of
which recoupling coefficients an admissible holonomy segment carries. -/
theorem volume_insertion {ι κ':Type} [Fintype ι] [LinearOrder ι] [Fintype κ'] [LinearOrder κ']
    (κ:ℝ) (n:ι→ℕ) (m:κ'→ℕ) {T:ι→V} {S:κ'→V} (ht:coplanar T) (hs:coplanar S)
    (U:Matrix (SpinBasis m) (SpinBasis n) ℂ) (v:SpinBasis n→ℂ) :
    Vop κ m S*ᵥ(U*ᵥv)-U*ᵥ(Vop κ n T*ᵥv)=0 :=by
  rw [planar_V _ _ ht,planar_V _ _ hs,mulVec_zero,sub_self]

#print axioms split_volume_is_zero
#print axioms volume_insertion
end
end LQG.Canonical.Extraordinary
