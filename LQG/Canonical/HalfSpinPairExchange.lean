import LQG.Geometry.HalfSpinPairCasimir
import LQG.Canonical.HalfGaussCompleteness
/-! Exchange formula for the true double grasp on every distinct pair of
half-spin legs of the four-valent vertex, without requiring a Gauss
state. Gives the complete singlet/triplet resolution for all six wedges. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.HalfSpinActual LQG.Geometry.GeneralGraspCasimir
abbrev leg:=geomLegs n
def D (i j:Fin 4):Mat B:=dot (leg i) (leg j)
def exchange (i j:Fin 4) (v:B→ℂ) (p:B):ℂ:=v (p ∘ Equiv.swap i j)
theorem updates (p:B) (i j:Fin 4) (h:i≠j):
    Function.update (Function.update p i (p j)) j (p i)=p ∘ Equiv.swap i j:=by
  funext a;by_cases hi:a=i
  · subst a;simp [h]
  by_cases hj:a=j
  · subst a;simp
  simp [Function.update_of_ne,hi,hj,Equiv.swap_apply_of_ne_of_ne]
theorem inv (i j:Fin 4) (v:B→ℂ):exchange i j (exchange i j v)=v:=by
  funext p;unfold exchange;congr 1;funext a;simp
theorem spin_exchange (i j:Fin 4) (hi:i≠j) (v:B→ℂ) (p:B):
    (D i j*ᵥv) p=(1/2:ℂ)*exchange i j v p-(1/4:ℂ)*v p:=by
  have H:=updates p i j hi
  simp only [D,dot,add_mulVec,Pi.add_apply,←mulVec_mulVec,actual_J_action,
    Function.update_of_ne hi.symm,exchange]
  rw [←H]
  rcases fin2_cases (p i) with hx|hx <;> rcases fin2_cases (p j) with hy|hy
  all_goals
    have ex:Function.update p i (p i)=p:=Function.update_eq_self _ _
    have ey:Function.update p j (p j)=p:=Function.update_eq_self _ _
    rw [hx] at ex;rw [hy] at ey
    simp [sigmaHalf,signZ,bOf,iOf,hx,hy,ex,ey] <;> ring_nf <;>norm_num [Complex.I_sq] <;>ring
def sector (sgn:ℂ) (i j:Fin 4) (v:B→ℂ):B→ℂ:=fun p=>(v p+sgn*exchange i j v p)/2
theorem split (i j:Fin 4) (v:B→ℂ):sector (-1) i j v+sector 1 i j v=v:=by
  funext p;simp [sector];ring
theorem swap_sector (s:ℂ) (hs:s^2=1) (i j:Fin 4) (v:B→ℂ):
    exchange i j (sector s i j v)=s •sector s i j v:=by
  funext p
  have e:=congrFun (inv i j v) p
  change (exchange i j v p+s*exchange i j (exchange i j v) p)/2=s*((v p+s*exchange i j v p)/2)
  rw [e];linear_combination (norm:=ring) -(exchange i j v p/2)*hs
theorem D_sector (s:ℂ) (hs:s^2=1) (i j:Fin 4) (hi:i≠j) (v:B→ℂ):
    D i j*ᵥsector s i j v=(s/2-1/4) •sector s i j v:=by
  funext p;rw [spin_exchange i j hi,swap_sector s hs];simp;ring
#print axioms spin_exchange
#print axioms D_sector
end
end LQG.Canonical.WedgeDynamics
