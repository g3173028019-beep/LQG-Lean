import LQG.Canonical.HalfArrayExchange
import LQG.Canonical.ChildOpenInsertion
/-! Equal-color reindexing intertwines the actual sum of flux generators.
Appending an SU(2) symplectic spinor singlet to an arbitrary four-leg
Gauss state gives a six-leg Gauss state. This is used to check the
newly created AALM special-loop state, not assumed as a Ward identity. -/
namespace LQG.Canonical.HalfArray
noncomputable section
open Matrix Finset LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (bOf iOf)
open LQG.Canonical.ChildOpen (eps)
variable {N:ℕ}
def σ (a:Axis) (x:Fin 2):ℂ:=(sigmaHalf a (bOf x)).1
def flip (a:Axis) (x:Fin 2):Fin 2:=iOf (sigmaHalf a (bOf x)).2
def perm (e:Equiv.Perm (Fin N)) (w:Index N→ℂ) (p:Index N):ℂ:=w (p ∘ e)
theorem pull_update (e:Equiv.Perm (Fin N)) (p:Index N) (j:Fin N) (v:Fin 2):
    (Function.update p (e j) v) ∘e=Function.update (p ∘e) j v:=by
  funext k;by_cases h:k=j
  · subst k;simp
  · simp [Function.update_of_ne,h,e.injective.ne h]
theorem perm_total (e:Equiv.Perm (Fin N)) (w:Index N→ℂ) (a:Axis):
    (∑k:Fin N,leg k a)*ᵥperm e w=perm e ((∑k:Fin N,leg k a)*ᵥw):=by
  funext p;simp only [Matrix.sum_mulVec,Finset.sum_apply,perm,actual_J]
  rw [←Equiv.sum_comp e (fun j=> (sigmaHalf a (bOf (p j))).1*w ((Function.update p j (iOf (sigmaHalf a (bOf (p j))).2)) ∘e))]
  simp only [Function.comp_apply,pull_update]
theorem perm_gauss (e:Equiv.Perm (Fin N)) (w:Index N→ℂ) (hw:gauss leg w):gauss leg (perm e w):=by
  intro a;rw [perm_total,hw a];rfl
theorem eps_invariant (a:Axis) (r s:Fin 2):
    σ a r*eps (flip a r) s+σ a s*eps r (flip a s)=0:=by
  cases a <;>fin_cases r <;>fin_cases s <;>norm_num [σ,flip,bOf,iOf,sigmaHalf,signZ,eps]
def oldIndex (p:Index 6):Index 4:=fun j=>p (Fin.castAdd 2 j)
def withSinglet (w:Index 4→ℂ) (p:Index 6):ℂ:=w (oldIndex p)*eps (p 4) (p 5)
theorem old_update (p:Index 6) (k:Fin 4) (v:Fin 2):
    oldIndex (Function.update p (Fin.castAdd 2 k) v)=Function.update (oldIndex p) k v:=by
  funext j;by_cases h:j=k
  · subst j;simp [oldIndex]
  · have h':Fin.castAdd 2 j≠Fin.castAdd 2 k:=fun hz=>h (Fin.ext (congrArg (fun v:Fin 6=>v.val) hz))
    simp [oldIndex,Function.update_of_ne,h,h']
theorem new_update (p:Index 6) (k:Fin 6) (hk:4≤k.val) (v:Fin 2):
    oldIndex (Function.update p k v)=oldIndex p:=by
  funext j;have h:Fin.castAdd 2 j≠k:=fun he=>by have hv:=congrArg Fin.val he; change j.val=k.val at hv;omega
  simp [oldIndex,Function.update_of_ne,h]
theorem six_sum {M:Type} [AddCommMonoid M] (f:Fin 6→M):
    ∑k,f k=(∑j:Fin 4,f (Fin.castAdd 2 j))+f 4+f 5:=by
  simp [Fin.sum_univ_succ];abel
theorem append_total (w:Index 4→ℂ) (a:Axis):
    (∑k:Fin 6,leg k a)*ᵥwithSinglet w=withSinglet ((∑k:Fin 4,leg k a)*ᵥw):=by
  funext p
  rw [Matrix.sum_mulVec];simp only [Finset.sum_apply,six_sum];unfold withSinglet
  simp only [actual_J,Matrix.sum_mulVec,Finset.sum_apply]
  let c(k:Fin 6):=σ a (p k)
  let v(k:Fin 6):=flip a (p k)
  have h4(j:Fin 4):(4:Fin 6)≠Fin.castAdd 2 j:=fun he=>by have hv:=congrArg Fin.val he;change 4=j.val at hv;omega
  have h5(j:Fin 4):(5:Fin 6)≠Fin.castAdd 2 j:=fun he=>by have hv:=congrArg Fin.val he;change 5=j.val at hv;omega
  simp only [old_update,new_update p 4 (by decide),new_update p 5 (by decide),
    Function.update_self,Function.update_of_ne (by decide:(5:Fin 6)≠4),Function.update_of_ne (by decide:(4:Fin 6)≠5),
    Function.update_of_ne (h4 _),Function.update_of_ne (h5 _)]
  change (∑j:Fin 4,c (Fin.castAdd 2 j)*(w (Function.update (oldIndex p) j (v (Fin.castAdd 2 j)))*eps (p 4) (p 5)))+
    c 4*(w (oldIndex p)*eps (v 4) (p 5))+c 5*(w (oldIndex p)*eps (p 4) (v 5))=
    (∑j:Fin 4,c (Fin.castAdd 2 j)*w (Function.update (oldIndex p) j (v (Fin.castAdd 2 j))))*eps (p 4) (p 5)
  simp only [←mul_assoc,←Finset.sum_mul]
  have h:=eps_invariant a (p 4) (p 5)
  change c 4*eps (v 4) (p 5)+c 5*eps (p 4) (v 5)=0 at h
  linear_combination w (oldIndex p)*h
theorem append_gauss (w:Index 4→ℂ) (hw:gauss leg w):gauss leg (withSinglet w):=by
  intro a;rw [append_total,hw a];funext p;simp [withSinglet]
#print axioms perm_total
#print axioms append_total
#print axioms append_gauss
end
end LQG.Canonical.HalfArray
