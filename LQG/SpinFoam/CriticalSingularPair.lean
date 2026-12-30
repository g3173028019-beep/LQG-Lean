import LQG.SpinFoam.FrameCartanMidpoint

/-! Intrinsic necessary and sufficient criterion for existence of the
saturated, projectively stationary EPRL wedge at the given Lorentz frames.
It is stronger than just matching the projective real maximizer. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory LightlikePort Laplace Edge
open scoped ComplexConjugate
noncomputable section

def singularFor (G:Frame)(ξ χ:Spinor):Prop:=∃s:ℂ,s≠0 ∧ act G.val χ=scale s ξ ∧ transport G ξ=scale (conj s) χ
def criticalFor (X Y:Frame)(ξ η:Spinor):Prop:=∃z:Spinor,z≠(0,0) ∧ lorentzRatio X Y z ξ η=1 ∧ ∀w,tangentGap X Y z w=0

theorem inverse_transport (X:Frame)(ξ:Spinor):transport X (transport X⁻¹ ξ)=ξ :=by
  rw [←transport_mul_frame,inv_mul_cancel];apply Prod.ext <;> simp [transport]

theorem normalize_inv {s:ℂ}(hs:s≠0)(w:Spinor):scale s⁻¹ (scale s w)=w :=by
  apply Prod.ext <;> simp [scale,←mul_assoc,hs]

theorem critical_iff_singular (X Y:Frame){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    criticalFor X Y ξ η ↔ singularFor (X⁻¹*Y) ξ (antipode η):=by
  constructor
  · rintro ⟨z,hz,sat,crit⟩;exact singular_pair hz hx hy sat crit
  · rintro ⟨s,s0,hact,htran⟩
    let G:=X⁻¹*Y
    let z:=transport X⁻¹ ξ
    have nzξ:ξ≠(0,0):=by rintro rfl;simp [sizeSq] at hx
    have nz:z≠(0,0):=transport_ne_zero _ nzξ
    have XX:transport X z=ξ:=inverse_transport ..
    have YY:transport Y z=scale (conj s) (antipode η):=by
      have T:transport (X⁻¹*Y) (transport X z)=transport Y z:=by rw [←transport_mul_frame,mul_inv_cancel_left]
      rwa [XX,htran,eq_comm] at T
    have cs:conj s≠0:=by simpa using s0
    have sqP:act (boostGram G) ξ=scale (normSq s:ℂ) ξ:=by
      rw [boostGram_action,htran,act_scale,hact,normSq_eq_conj_mul_self]
      apply Prod.ext <;> simp [scale,mul_assoc]
    refine ⟨z,nz,(saturated_iff_aligned X Y nz hx hy).mpr ⟨⟨1,by simp [XX,scale]⟩,⟨(conj s)⁻¹,by rw [YY,normalize_inv cs]⟩⟩,?_⟩
    apply (stationary_from_eigen nz (normSq_pos.mpr s0) _).2
    rw [XX];exact sqP

theorem singular_from_alignment (G:Frame){a b:Spinor}(ha:sizeSq a=1)(hb:sizeSq b=1)
    (F:areaDet a (act G.val b)=0)(B:areaDet b (transport G a)=0):singularFor G a b:=by
  have az:a≠(0,0):=by rintro rfl;simp [sizeSq] at ha
  have bz:b≠(0,0):=by rintro rfl;simp [sizeSq] at hb
  obtain ⟨s,hs⟩:=(det_zero_iff a _ az).mp F
  obtain ⟨t,ht⟩:=(det_zero_iff b _ bz).mp B
  have rel:=herm_adjoint_transport G b a
  rw [hs,ht,herm_scale_left,herm_scale_right,herm_self_size,herm_self_size,ha,hb,ofReal_one,mul_one,mul_one] at rel
  have ns:s≠0:=by
    intro h
    have e:transport G a=(0,0):=by rw [ht,rel,h];simp [scale]
    exact transport_ne_zero _ az e
  exact ⟨s,ns,hs,rel ▸ ht⟩

theorem comp_inv (h:SU2compact)(z:Spinor):act h⁻¹.val z=transport (embed h) z:=by
  calc _ = act (embed h⁻¹).val (act (embed h).val (transport (embed h) z)) := by change act h⁻¹.val z=act h⁻¹.val (act h.val (transport (embed h) z));rw [transport_unitary_inverse]
       _ = _ :=by rw [←act_mul_frame,show embed h⁻¹*embed h=1 by simp [embed]];exact unit_action _

theorem pull_singular (u v:SU2compact)(A:Frame)(a b:Spinor)
    (H:singularFor A (act u⁻¹.val a) (act v.val b)):singularFor (embed u*A*embed v) a b:=by
  obtain ⟨s,h0,L,R⟩:=H
  have left(z:Spinor):act (embed u).val (act u⁻¹.val z)=z:=by rw [comp_inv];exact transport_unitary_inverse u z
  have right(z:Spinor):transport (embed v) (act v.val z)=z:=by
    rw [←comp_inv];change act (embed v⁻¹).val (act (embed v).val z)=_
    rw [←act_mul_frame,show embed v⁻¹*embed v=1 by simp [embed]];exact unit_action _
  refine ⟨s,h0,?_,?_⟩
  · rw [act_mul_frame,act_mul_frame];change act (embed u).val (act A.val (act v.val b))=_
    rw [L,act_scale,left]
  · rw [transport_mul_frame,transport_mul_frame,←comp_inv u a,R,transport_scale,right]

#print axioms critical_iff_singular
#print axioms pull_singular
end
end LQG.SpinFoam.Magnetic
