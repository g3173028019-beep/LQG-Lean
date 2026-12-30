import LQG.Canonical.ChildCurvatureMeasurement
import LQG.Canonical.SixGraspIdentity
/-! Reindexing the first two slots to an arbitrary chosen old wedge
intertwines the true placed SU(2) loop holonomy and the full Euclidean
creation operator. This prevents replacing different physical wedges
by six copies of the same state. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.SpecialLoop LQG.Canonical.HalfArray
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.FiniteLegLift (action)
open LQG.Kinematics.Graph (SU2)
open LQG.Canonical.WedgeDynamics (D spin_exchange sector exchange)
def route (d:Fin 6):Equiv.Perm (Fin 4):=
  (Equiv.swap (wi d) 0).trans (Equiv.swap (Equiv.swap (wi d) 0 (wj d)) 1)
theorem destination (d:Fin 6):route d (wi d)=0 ∧ route d (wj d)=1:=by fin_cases d <;>decide
def pull (e:Equiv.Perm (Fin 4)):B≃B where
  toFun p:=p ∘e
  invFun p:=p ∘e.symm
  left_inv p:=by funext i;simp
  right_inv p:=by funext i;simp
theorem crossing (e:Equiv.Perm (Fin 4)) (i j:Fin 4) (p:B):
    (p ∘e) ∘Equiv.swap i j=(p ∘Equiv.swap (e i) (e j)) ∘e:=by
  funext k;apply congrArg p
  have h:=congrArg (fun z:Equiv.Perm (Fin 4)=>z (e k)) (Equiv.symm_trans_swap_trans i j e)
  change e ((Equiv.swap i j) (e.symm (e k)))=(Equiv.swap (e i) (e j)) (e k) at h
  rw [e.symm_apply_apply] at h;exact h
theorem hol_pull (e:Equiv.Perm (Fin 4)) (i:Fin 4) (g:SU2) (w:B→ℂ):
    perm e (hol i g*ᵥw)=hol (e i) g*ᵥperm e w:=by
  funext p;simp only [hol,perm,action,Function.comp_apply,pull_update]
theorem dip_pull (e:Equiv.Perm (Fin 4)) (i j:Fin 4) (h:i≠j) (w:B→ℂ):
    perm e (D i j*ᵥw)=D (e i) (e j)*ᵥperm e w:=by
  funext p;simp only [perm,spin_exchange _ _ h,spin_exchange _ _ (e.injective.ne h),WedgeDynamics.exchange,crossing]
theorem sector_pull (e:Equiv.Perm (Fin 4)) (s:ℂ) (i j:Fin 4) (w:B→ℂ):
    perm e (sector s i j w)=sector s (e i) (e j) (perm e w):=by
  funext p;simp only [perm,sector,WedgeDynamics.exchange,crossing]
theorem routed_grow (d:Fin 6) (g:SU2) (w:B→ℂ):
    perm (route d) (grow (wi d) (wj d) w g)=grow 0 1 (perm (route d) w) g:=by
  have eq(i j:Fin 4)(v:B→ℂ):grow i j v g=loopOp i j g*ᵥv:=funext (fun p=>(acts _ _ _ _ _).symm)
  have h:=destination d
  rw [eq,eq,intrinsic _ _ (distinctEnds d),intrinsic _ _ (by decide)]
  simp only [LQG.Geometry.ALGauss.br,sub_mulVec,←mulVec_mulVec]
  have dist (x y:B→ℂ):perm (route d) (x-y)=perm (route d) x-perm (route d) y:=rfl
  rw [dist,dip_pull _ _ _ (distinctEnds d),hol_pull,hol_pull,dip_pull _ _ _ (distinctEnds d),h.1,h.2]
def coords:Pair×Pair≃B where
  toFun z:=bits z.2 z.1
  invFun p:=((p 2,p 3),(p 0,p 1))
  left_inv _:=rfl
  right_inv p:=by funext i;fin_cases i <;>rfl
#print axioms routed_grow
#print axioms sector_pull
end
end LQG.Canonical.ChildOpen
