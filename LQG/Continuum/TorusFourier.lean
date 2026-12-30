import LQG.Continuum.TwistedMomenta
import Mathlib.Analysis.Fourier.ZMod
/-! Exact four-dimensional Fourier inversion for the finite torus. The
factorized proof uses primitive characters of Z/sZ and no spectral or
continuum hypothesis. This is used to establish completeness of twisted
color waves, not just their dispersion. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
def char4 {l:ℕ} (n x:Lattice l):ℂ:=∏i:Dir,ZMod.stdAddChar (n i*x i)
theorem char_add {l:ℕ} (n x y:Lattice l):char4 n (x+y)=char4 n x*char4 n y:=by
  simp [char4,Pi.add_apply,mul_add,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]
theorem char_sum {l:ℕ} (x:Lattice l):
    (∑n:Lattice l,char4 n x)=if x=0 then ((l+1:ℕ):ℂ)^4 else 0:=by
  classical
  unfold char4;rw [←Fintype.prod_sum (fun i:Dir=>fun a:Cycle l=>ZMod.stdAddChar (a*x i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (l+1)),ZMod.card]
  by_cases h:x=0
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩:∃i:Dir,x i≠0:=by by_contra! hn;exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i);simp [hi]
theorem inversion_raw {l:ℕ} (f:Lattice l→ℂ) (x:Lattice l):
    (∑n:Lattice l,char4 n x*(∑y:Lattice l,char4 n (-y)*f y))=((l+1:ℕ):ℂ)^4*f x:=by
  classical
  calc _=∑n:Lattice l,∑y:Lattice l,char4 n (x-y)*f y:=by
            apply Finset.sum_congr rfl;intro n _
            rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro y _
            rw [sub_eq_add_neg,char_add,mul_assoc]
       _=∑y:Lattice l,(∑n:Lattice l,char4 n (x-y))*f y:=by
            rw [Finset.sum_comm];simp [Finset.sum_mul]
       _=_:=by simp_rw [char_sum];simp [sub_eq_zero,ite_mul]
theorem chirped_complete {l:ℕ} (chirp f:Lattice l→ℂ) (h:∀x,chirp x≠0):
    ∃a:Lattice l→ℂ,∀x,f x=∑n:Lattice l,a n*(chirp x*char4 n x):=by
  let V:ℂ:=((l+1:ℕ):ℂ)^4
  have hv:V≠0:=by unfold V;positivity
  let g:=fun y:Lattice l=>f y/chirp y
  let d:=fun n:Lattice l=>∑y:Lattice l,char4 n (-y)*g y
  refine ⟨fun n=>d n/V,?_⟩;intro x
  have hh:∑n:Lattice l,char4 n x*d n=V*g x:=inversion_raw g x
  calc f x=(chirp x/V)*(V*g x):=by unfold g;field_simp [h x,hv]
       _=(chirp x/V)*(∑n:Lattice l,char4 n x*d n):=by rw [hh]
       _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro n _;ring
#print axioms inversion_raw
#print axioms chirped_complete
end LQG.Continuum.Sheet.Twist
