import LQG.Canonical.HalfSpinPairExchange
/-! A child node has two additional half-spin flags. This reusable
arbitrary-valence result calculates the real double grasp from
its local SU(2) generators; no special four-node dimension is used. -/
namespace LQG.Canonical.HalfArray
noncomputable section
open Matrix Finset LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.FiniteLegLift
open LQG.Geometry.HalfSpinActual (bOf iOf fin2_cases)
open LQG.Geometry.FundamentalSpinBridge (real_fundamental_spin)
open LQG.Geometry.SpinParity (index)
open LQG.Kinematics.Graph.SpinDiff (half)
variable {N:ℕ}
abbrev colors (N:ℕ):Fin N→ℕ:=fun _=>1
abbrev Index (N:ℕ):=Fin N→Fin 2
abbrev leg (i:Fin N):=geomLegs (colors N) i
def dip (i j:Fin N):Mat (Index N):=dot (leg i) (leg j)
def swap (i j:Fin N) (w:Index N→ℂ) (b:Index N):ℂ:=w (b ∘ Equiv.swap i j)
def part (s:ℂ) (i j:Fin N) (w:Index N→ℂ) (b:Index N):ℂ:=(w b+s*swap i j w b)/2
def proj (i j:Fin N):Mat (Index N):=(1/4:ℂ) •1-dip i j
theorem actual_J (a:Axis) (i:Fin N) (w:Index N→ℂ) (b:Index N):
    (leg i a*ᵥw) b=(sigmaHalf a (bOf (b i))).1*w (Function.update b i (iOf (sigmaHalf a (bOf (b i))).2)):=by
  change (place (fun _:Fin N=>Fin 2) i (LQG.Geometry.SpinParity.localSpin 1 a)*ᵥw) b=_
  rw [action,real_fundamental_spin]
  change (∑c:Fin 2,half (index a) (b i) c*w (Function.update b i c))=_
  cases a <;> rcases fin2_cases (b i) with h|h <;>simp [Fin.sum_univ_two,h,half,index,sigmaHalf,bOf,iOf,signZ]
theorem updates (i j:Fin N) (hi:i≠j) (p:Index N):
    Function.update (Function.update p i (p j)) j (p i)=p ∘ Equiv.swap i j:=by
  funext k;by_cases a:k=i; · subst k;simp [hi]
  by_cases b:k=j; · subst k;simp
  simp [Function.update_of_ne,a,b,Equiv.swap_apply_of_ne_of_ne]
theorem exchange (i j:Fin N) (h:i≠j) (w:Index N→ℂ) (p:Index N):
    (dip i j*ᵥw) p=(1/2:ℂ)*swap i j w p-(1/4:ℂ)*w p:=by
  simp only [dip,dot,add_mulVec,Pi.add_apply,←mulVec_mulVec,actual_J,Function.update_of_ne h.symm,swap]
  rw [←updates i j h p]
  rcases fin2_cases (p i) with hx|hx <;>rcases fin2_cases (p j) with hy|hy
  all_goals
    have fi:=Function.update_eq_self i p;have fj:=Function.update_eq_self j p
    rw [hx] at fi;rw [hy] at fj
    simp [sigmaHalf,signZ,bOf,iOf,hx,hy,fi,fj] <;>ring_nf <;>norm_num [Complex.I_sq] <;>ring
theorem split (i j:Fin N) (w:Index N→ℂ):part (-1) i j w+part 1 i j w=w:=by
  funext p;simp [part];ring
theorem branches (i j:Fin N) (h:i≠j) (w:Index N→ℂ) (s:ℂ) (hs:s^2=1):
    dip i j*ᵥpart s i j w=(s/2-1/4) •part s i j w:=by
  funext p;rw [exchange i j h];simp [part,swap,Function.comp_def]
  ring_nf; rw [hs];ring
theorem singlet (i j:Fin N) (h:i≠j) (w:Index N→ℂ):proj i j*ᵥw=part (-1) i j w:=by
  funext p;simp [proj,part,sub_mulVec,smul_mulVec,exchange i j h];ring
theorem disjoint_projections (i j k l:Fin N) (hij:i≠j) (hkl:k≠l)
    (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l):
    proj i j*proj k l=proj k l*proj i j:=by
  have h:Function.Commute (Equiv.swap i j) (Equiv.swap k l):=by
    intro a;by_cases ai:a=i <;>by_cases aj:a=j <;>by_cases ak:a=k <;>by_cases al:a=l <;>
      simp_all [Equiv.swap_apply_of_ne_of_ne,Ne.symm]
  apply Matrix.ext_iff_mulVec.mpr;intro w;funext p
  simp only [←mulVec_mulVec,singlet _ _ hij,singlet _ _ hkl,part,swap]
  have e:(p ∘ Equiv.swap i j) ∘ Equiv.swap k l=(p ∘ Equiv.swap k l) ∘ Equiv.swap i j:=funext (fun a=>congrArg p (h a))
  rw [e];ring
#print axioms exchange
#print axioms branches
#print axioms disjoint_projections
end
end LQG.Canonical.HalfArray
