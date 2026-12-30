import LQG.Kinematics.EntireAnalyticDiffRigging
/-! Flat holonomy evaluation, on *finite* magnetic polynomials, annihilates
the exact full analytic-Diff rigging nullspace. This finite-sum argument
does not postulate a continuous vacuum functional on all orbit ℓ². -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set Finset Spin
open scoped Pointwise
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def polynomial (w:Bank):Packet→ₗ[ℂ]ℂ:=Finsupp.linearCombination ℂ (fun m=>IndexFourier.value m w)
def unitBank:Bank:=fun _=>1
theorem value_move_flat (F:Diff) (m:Mode):IndexFourier.value (F•m) unitBank=IndexFourier.value m unitBank:=by
  change IndexFourier.value (m.embDomain (perm F).toEmbedding) _=_
  simp only [IndexFourier.value,Finsupp.support_embDomain,Finset.prod_map,Finsupp.embDomain_apply_self];rfl
def evalClass:Class→ℂ:=Quotient.lift (fun m=>IndexFourier.value m unitBank/amp m) (by
  intro m n h
  obtain ⟨F,e⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h);subst m
  have a:amp (F•n)=amp n:=congrArg (fun j:ℕ=>(Real.sqrt (j:ℝ):ℂ)⁻¹) (same_mult (cls_move F n))
  rw [value_move_flat,a])
theorem eval_orbits (p:Packet):∑o∈p.support.image cls,reduce p o*evalClass o=polynomial unitBank p:=by
  simp_rw [read_class,Finset.sum_mul];rw [Finset.sum_comm]
  change _=∑m∈p.support,p m*IndexFourier.value m unitBank
  apply Finset.sum_congr rfl;intro m hm;rw [Finset.sum_eq_single (cls m)]
  · simp only [if_pos rfl];change p m*amp m*(IndexFourier.value m unitBank/amp m)=_;field_simp [amp_ne]
  · intro o _ e;rw [if_neg (Ne.symm e),zero_mul]
  · intro h;exact False.elim (h (Finset.mem_image_of_mem cls hm))
theorem survives {u:tests} (h:polynomial unitBank (coeff u)≠0):rig u≠0:=by
  intro z;apply h;rw [←eval_orbits]
  have zr:reduce (coeff u)=0:=z
  simp [zr]
#print axioms eval_orbits
#print axioms survives
end LQG.Kinematics.Graph.AnalyticLines.Orbits
