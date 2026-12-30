import LQG.Continuum.HanReflectionHaarLaw
import Mathlib.GroupTheory.Perm.Fin
import LQG.SpinFoam.GaugeAnchorExchange
/-! Changing which of the eight SL₂(C) half-edges is pinned is a
genuine Haar-preserving change of seven NONCOMPACT variables. The
distinguished coordinate is inverted; the other six are jointly
left-translated conditional on that coordinate. -/
noncomputable section
open Finset MeasureTheory
namespace LQG.Continuum.HanBulk
open CubeStar LQG.SpinFoam LQG.SpinFoam.LightlikePort
def repin (σ:Half≃Half)(X:CubeStar.Config):CubeStar.Config:=fun i=>(pin X (σ 0))⁻¹*pin X (σ i.succ)
theorem repin_at (σ:Half≃Half)(X:CubeStar.Config)(i:Half):
 pin (repin σ X) i=(pin X (σ 0))⁻¹*pin X (σ i):=by
  refine Fin.cases (by simp [pin]) (fun j=>?_) i;rfl
private theorem bruhat_inv:haarC.IsInvInvariant:=by
  letI:=LQG.SpinFoam.AngularTriangle.Projective.Resolved.canonical_inv
  constructor
  change Measure.map Inv.inv haarC=haarC
  conv_lhs=>rw [haarC_eq_smul,Measure.map_smul _ measurable_inv.aemeasurable,Measure.map_inv_eq_self]
  exact haarC_eq_smul.symm
theorem anchor_swap_law (i:Fin 7):MeasurePreserving (repin (Equiv.swap 0 i.succ)) starHaar starHaar:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin 7=>Frame) i
  let μ:=Measure.pi (fun _:Fin 6=>haarC)
  have split:MeasurePreserving e starHaar (haarC.prod μ):=measurePreserving_piFinSuccAbove _ i
  let f(p:Frame×(Fin 6→Frame)):=(p.1⁻¹,fun j=>p.1⁻¹*p.2 j)
  letI:=bruhat_inv
  have M:Measurable (fun p:Frame×(Fin 6→Frame)=>fun j:Fin 6=>p.1⁻¹*p.2 j):=
    Measurable.of_eval fun j=>measurable_fst.inv.mul ((measurable_pi_apply j).comp measurable_snd)
  have Q(a:Frame):Measure.map (fun y:Fin 6→Frame=>fun j=>a⁻¹*y j) μ=μ:=
    (measurePreserving_pi (fun _:Fin 6=>haarC) (fun _:Fin 6=>haarC) (fun _=>measurePreserving_mul_left haarC a⁻¹)).map_eq
  have skew:MeasurePreserving f (haarC.prod μ) (haarC.prod μ):=
    (Measure.measurePreserving_inv haarC).skew_product (g:=fun (a:Frame) (y:Fin 6→Frame) j=>a⁻¹*y j) M (Filter.Eventually.of_forall Q)
  have eq:e.symm ∘ f ∘ e=repin (Equiv.swap 0 i.succ):=by
    funext X;apply e.injective
    change e (e.symm (f (e X)))=_
    rw [e.apply_symm_apply];apply Prod.ext
    · change (X i)⁻¹=_
      change _=(pin X ((Equiv.swap 0 i.succ) 0))⁻¹*pin X ((Equiv.swap 0 i.succ) i.succ)
      simp [pin]
    · funext j
      change (X i)⁻¹*X (i.succAbove j)=(pin X ((Equiv.swap 0 i.succ) 0))⁻¹*pin X ((Equiv.swap 0 i.succ) (i.succAbove j).succ)
      have ne:(i.succAbove j).succ≠i.succ:=fun e=>i.succAbove_ne j (Fin.succ_injective _ e)
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ne,pin]
  have s2:MeasurePreserving e.symm (haarC.prod μ) starHaar:=MeasurePreserving.symm e split
  exact eq ▸ s2.comp (skew.comp split)
theorem any_swap_law (a:Half):MeasurePreserving (repin (Equiv.swap 0 a)) starHaar starHaar:=by
  refine Fin.cases ?_ anchor_swap_law a
  have e:repin (Equiv.swap (0:Half) 0)=id:=by funext X j;simp [repin,pin]
  rw [e];exact MeasurePreserving.id _
theorem reroute_law (σ:Fin 7≃Fin 7):
 MeasurePreserving (fun X:CubeStar.Config=>fun i=>X (σ i)) starHaar starHaar:=by
  let e:=MeasurableEquiv.piCongrLeft (fun _:Fin 7=>Frame) σ.symm
  have H:MeasurePreserving e starHaar starHaar:=measurePreserving_piCongrLeft (fun _:Fin 7=>haarC) σ.symm
  have eq:e=(fun X:CubeStar.Config=>fun i=>X (σ i)):=by
    funext X i;change Equiv.piCongrLeft (fun _:Fin 7=>Frame) σ.symm X i=_;rw [Equiv.piCongrLeft_apply_eq_cast];rfl
  rwa [←eq]
theorem repin_law (σ:Half≃Half):MeasurePreserving (repin σ) starHaar starHaar:=by
  obtain ⟨a,p,h⟩:∃(a:Half)(p:Equiv.Perm (Fin 7)),Equiv.Perm.decomposeFin.symm (a,p)=σ:=by
    rcases eq:Equiv.Perm.decomposeFin σ with ⟨a,p⟩
    exact ⟨a,p,by rw [←eq,Equiv.symm_apply_apply]⟩
  subst σ
  have e:repin (Equiv.Perm.decomposeFin.symm (a,p))=(fun (X:CubeStar.Config) i=>X (p i))∘repin (Equiv.swap 0 a):=by
    funext X j
    simp [repin,Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [e];exact (reroute_law p).comp (any_swap_law a)
#print axioms anchor_swap_law
#print axioms repin_law
end LQG.Continuum.HanBulk

