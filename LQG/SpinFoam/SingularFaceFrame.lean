import LQG.SpinFoam.CoherentNormalization
import LQG.SpinFoam.GeometricFace

/-! Choose compact endpoint frames from the actual incident rays. At a
critical Lorentzian face the recentered relative SL₂(C) matrix is diagonal;
this conclusion uses *both* coherent-ray alignment and projective stationarity.
No SVD or alignment hypotheses are assumed independently of these equations. -/
namespace LQG.SpinFoam.Laplace
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

abbrev north:Spinor:=(1,0)
abbrev south:Spinor:=(0,-1)
def unitAxes (ξ:Spinor) (h:sizeSq ξ=1):Frame:=alignBasis (antipode ξ) ((sizeSq_antipode ξ).trans h)
theorem axes_north (ξ:Spinor) (h:sizeSq ξ=1):act (unitAxes ξ h).val north=ξ := by
  apply Prod.ext <;> simp [unitAxes,alignBasis,antipode,north,act]
theorem axes_length (ξ:Spinor) (h:sizeSq ξ=1) (w:Spinor):
    sizeSq (transport (unitAxes ξ h) w)=sizeSq w := size_alignBasis ..
theorem axes_back (ξ:Spinor) (h:sizeSq ξ=1):transport (unitAxes ξ h) ξ=north := by
  apply Prod.ext
  · change conj ((unitAxes ξ h).val 0 0)*ξ.1+conj ((unitAxes ξ h).val 1 0)*ξ.2=1
    calc
      _ = (sizeSq ξ:ℂ) := by simp [unitAxes,alignBasis,antipode,sizeSq,normSq_eq_conj_mul_self]
      _ = 1 := by rw [h,ofReal_one]
  · simp [unitAxes,alignBasis,antipode,transport,north];ring

theorem axis_undo (ξ:Spinor) (h:sizeSq ξ=1):act (unitAxes ξ h)⁻¹.val ξ=north := by
  calc
    _ = act (unitAxes ξ h)⁻¹.val (act (unitAxes ξ h).val north) := by rw [axes_north]
    _ = _ := by rw [←act_mul_frame,inv_mul_cancel];exact unit_action _
theorem axis_undo_star (ξ:Spinor) (h:sizeSq ξ=1):transport (unitAxes ξ h)⁻¹ north=ξ := by
  calc
    _ = transport (unitAxes ξ h)⁻¹ (transport (unitAxes ξ h) ξ) := by rw [axes_back]
    _ = _ := by rw [←transport_mul_frame,mul_inv_cancel];apply Prod.ext <;> simp [transport]

/-- G is the measured relative frame X⁻¹Y, not an auxiliary fitted boost. -/
theorem singular_pair {X Y:Frame} {z ξ η:Spinor} (hz:z≠(0,0))
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) (hs:lorentzRatio X Y z ξ η=1) (hg:∀ w,tangentGap X Y z w=0):
    ∃ s:ℂ,s≠0 ∧ act (X⁻¹*Y).val (antipode η)=scale s ξ ∧ transport (X⁻¹*Y) ξ=scale (conj s) (antipode η) := by
  let A:=transport X z
  let B:=transport Y z
  let G:=X⁻¹*Y
  have tran : transport G A=B := by dsimp [G,A,B];rw [←transport_mul_frame,mul_inv_cancel_left]
  have back : act G.val B=scale (↑(sizeSq B/sizeSq A):ℂ) A := by
    have hh:=gradient_boost_eigen hz hg
    rw [boostGram_action] at hh;change act G.val (transport G A)=_ at hh; rwa [tran] at hh
  obtain ⟨⟨c,HC⟩,⟨d,HD⟩⟩:=(saturated_iff_aligned X Y hz hξ hη).mp hs
  change ξ=scale c A at HC;change antipode η=scale d B at HD
  have c0:c≠0:=by intro hc;rw [HC,sizeSq_scale,hc] at hξ;simp at hξ
  have d0:d≠0:=by intro hd;have hη':=(sizeSq_antipode η).trans hη;rw [HD,sizeSq_scale,hd] at hη';simp at hη'
  let s:ℂ:=d*↑(sizeSq B/sizeSq A)/c
  let t:ℂ:=c/d
  have sp:act G.val (antipode η)=scale s ξ := by
    rw [HD,act_scale,back,HC];apply Prod.ext <;> dsimp only [s,scale] <;> field_simp [c0] <;> ring
  have tp:transport G ξ=scale t (antipode η):=by
    rw [HC,transport_scale,tran,HD];apply Prod.ext <;> dsimp only [t,scale] <;> field_simp [d0] <;> ring
  have eq : t=conj s := by
    have HH:=herm_adjoint_transport G (antipode η) ξ
    simpa only [tp,sp,herm_scale_left,herm_scale_right,herm_self_size,hξ,sizeSq_antipode,hη,ofReal_one,mul_one] using HH
  have hpB:0<sizeSq B:=sizeSq_pos (transport_ne_zero Y hz)
  have hpA:0<sizeSq A:=sizeSq_pos (transport_ne_zero X hz)
  have hn : (↑(sizeSq B/sizeSq A):ℂ)≠0 := ofReal_ne_zero.mpr (div_pos hpB hpA).ne'
  exact ⟨s,div_ne_zero (mul_ne_zero d0 hn) c0,sp,eq ▸ tp⟩

def diagonal (s:ℂ) (hs:s≠0):Frame:=LightlikePort.SL2C.mk s 0 0 s⁻¹ (by simp [hs])
private theorem diagonal_of_north (M:Frame) {s:ℂ} (hs:s≠0)
    (col:act M.val north=scale s north) (row:transport M north=scale (conj s) north):
    M=diagonal s hs := by
  have d0:M.val 0 0=s:=by simpa [north,act,scale] using congrArg Prod.fst col
  have b0:M.val 0 1=0:=by simpa [north,transport,scale] using congrArg (fun x:Spinor=>conj x.2) row
  have c0:M.val 1 0=0:=by simpa [north,act,scale] using congrArg Prod.snd col
  have d1:M.val 1 1=s⁻¹:=by
    have hd:=LightlikePort.SL2C.det_eq M;rw [d0,b0,zero_mul,sub_zero] at hd
    apply (mul_left_cancel₀ hs);simpa [hs] using hd
  apply Subtype.ext
  apply Matrix.ext
  intro i j;fin_cases i <;> fin_cases j
  · exact d0
  · exact b0
  · exact c0
  · exact d1

theorem diagonal_for_pair (G:Frame) {ξ χ:Spinor} (hξ:sizeSq ξ=1) (hχ:sizeSq χ=1)
    {s:ℂ} (hs:s≠0) (u:act G.val χ=scale s ξ) (v:transport G ξ=scale (conj s) χ):
    (unitAxes ξ hξ)⁻¹*G*unitAxes χ hχ=diagonal s hs := by
  let M:Frame:=(unitAxes ξ hξ)⁻¹*G*unitAxes χ hχ
  have col : act M.val north=scale s north := by
    simp only [M,act_mul_frame,axes_north,u,act_scale,axis_undo]
  have row : transport M north=scale (conj s) north := by
    simp only [M,transport_mul_frame,axis_undo_star,v,transport_scale,axes_back]
  exact diagonal_of_north M hs col row

#print axioms singular_pair
#print axioms diagonal_for_pair
end
end LQG.SpinFoam.Laplace
