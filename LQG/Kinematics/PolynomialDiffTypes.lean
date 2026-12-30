import LQG.Kinematics.DigonCrossingInvariant
/-! Infinitely many explicitly separated diffeomorphism types: one arc
is the x-axis, the other the finite polynomial with simple zeros at
0,...,n+1, and both are restricted to those same outer endpoints. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon.Family
open PL Set
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def y (n:ℕ) (t:ℝ):ℝ:=∏i:Fin (n+2),(t-((i:ℕ):ℝ))
theorem zeros (n:ℕ) (t:ℝ):y n t=0 ↔ ∃i:Fin (n+2),t=((i:ℕ):ℝ):=by
  simp only [y,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
theorem at_zero (n:ℕ):y n 0=0:=(zeros n 0).mpr ⟨0,by simp⟩
theorem at_end (n:ℕ):y n ((n:ℝ)+1)=0:=(zeros n _).mpr ⟨Fin.last (n+1),by simp⟩
def bump (n:ℕ):XGraph:=⟨y n,fun _=>0,by unfold y;fun_prop,analyticOnNhd_const⟩
def axis (t:ℝ):Point:=![t,0,0]
theorem tr_diff (n:ℕ):Track.X Atlas.zero≠Track.X (bump n):=by
  intro e;have h:=congrArg (fun j=>point j (-1) 1) e
  change (0:ℝ)=y n (-1) at h
  obtain ⟨i,p⟩:=(zeros n _).mp h.symm;have:=Nat.cast_nonneg (α:=ℝ) (i:ℕ);linarith
theorem v_diff (n:ℕ):axis 0≠axis ((n:ℝ)+1):=by
  intro e;have p:=congrFun e 0;change (0:ℝ)=n+1 at p;linarith [Nat.cast_nonneg (α:=ℝ) n]
def lens (n:ℕ):Lens where
  c:=two _ _ (tr_diff n)
  v:=two _ _ (v_diff n)
  onc i j:=by
    fin_cases i <;> fin_cases j
    · exact ⟨0,rfl⟩
    · exact ⟨(n:ℝ)+1,rfl⟩
    · refine ⟨0,?_⟩;change ![(0:ℝ),y n 0,0]=![0,0,0];rw [at_zero]
    · refine ⟨(n:ℝ)+1,?_⟩;change ![(n:ℝ)+1,y n ((n:ℝ)+1),0]=![(n:ℝ)+1,0,0];rw [at_end]
def sites (n:ℕ) (i:Fin (n+2)):Point:=axis (i:ℕ)
theorem exactly (n:ℕ):crossings (lens n)=Set.range (sites n):=by
  ext p;constructor
  · rintro ⟨⟨t,_,e⟩,⟨u,_,h⟩⟩
    change axis t=p at e;change ![u,y n u,0]=p at h
    have a:u=t:=congrFun (h.trans e.symm) 0
    have z:y n u=0:=congrFun (h.trans e.symm) 1
    obtain ⟨i,hi⟩:=(zeros n u).mp z
    exact ⟨i,(congrArg axis (hi.symm.trans a)).trans e⟩
  · rintro ⟨i,rfl⟩
    have le:(i:ℕ)≤n+1:=by omega
    have lt:((i:ℕ):ℝ)∈uIcc (0:ℝ) ((n:ℝ)+1):=mem_uIcc_of_le (Nat.cast_nonneg _) (by exact_mod_cast le)
    constructor
    · exact ⟨(i:ℕ),lt,rfl⟩
    · refine ⟨(i:ℕ),lt,?_⟩
      change ![((i:ℕ):ℝ),y n (i:ℕ),0]=![((i:ℕ):ℝ),0,0]
      rw [(zeros n _).mpr ⟨i,rfl⟩]
theorem count (n:ℕ):(crossings (lens n)).ncard=n+2:=by
  have inj:Function.Injective (sites n):=by intro i j e;apply Fin.ext;have q:((i:ℕ):ℝ)=((j:ℕ):ℝ):=congrFun e 0;exact_mod_cast q
  rw [exactly,Set.ncard_range_of_injective inj];simp
theorem kind_injective:Function.Injective (fun n=>kind (lens n)):=by
  intro n m eq;have q:=topological_obstruction _ _ eq;rw [count,count] at q;omega
theorem physical_orthonormal:Orthonormal ℂ (fun i:ℕ×ℕ=>basis (i.1,kind (lens i.2))):=by
  rw [orthonormal_iff_ite];rintro ⟨m,i⟩ ⟨n,j⟩;simp only [basis_gram,Prod.mk.injEq,kind_injective.eq_iff]
#print axioms exactly
#print axioms kind_injective
#print axioms physical_orthonormal
end LQG.Kinematics.Graph.Curved.Atlas.Digon.Family

