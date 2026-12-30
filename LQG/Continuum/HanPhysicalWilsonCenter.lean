import LQG.Continuum.HanUniformWilsonTransfer
import LQG.Continuum.HanHigherSpinLock
/-! On growing physical boxes it is the holonomy of the ORIGINAL
compact links that concentrates near the center. The fundamental need
not select +1, whereas every integer-spin compact Wilson trace does. -/
noncomputable section
open Set Finset Filter Real MeasureTheory
open scoped Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket MatrixClass CenterResidue LQG.Kinematics.Graph
theorem wilson_cont (n:ℕ):Continuous (wilson n):=Complex.continuous_re.comp ((Spin.Dc n).matrix_trace.div_const _)
theorem half_abs_le (U:SU2):|wilson 1 U| ≤ 1:=by
  obtain ⟨h,θ,_,_,H⟩:=exists_conj_torusExp_Icc U
  unfold wilson;rw [H,Spin.character_conjugate,Nat.cast_one,half_angle,Complex.ofReal_re]
  exact Real.abs_cos_le_one θ
theorem compact_link_gap {E:Set SU2}(ec:IsClosed E)(a:(1:SU2)∉E)(b:Lightlike.SU2.negOne∉E):
 ∃c:ℝ,c<1 ∧ ∀U∈E,|wilson 1 U| ≤ c:=by
  by_cases ne:E.Nonempty
  · obtain ⟨x,hx,top⟩:=ec.isCompact.exists_isMaxOn ne (wilson_cont 1).abs.continuousOn
    have h:|wilson 1 x|≠1:=by
      intro z;rcases (fundamental_rigid x).mp z with e|e
      · exact a (e ▸ hx)
      · exact b (e ▸ hx)
    exact ⟨_,lt_of_le_of_ne (half_abs_le x) h,fun U hU=>top hU⟩
  · exact ⟨0,by norm_num,fun U h=>(ne ⟨U,h⟩).elim⟩
variable {V:Type*}[Fintype V][AddCommGroup V]
def linkEvent (δ:Axis→V)(p:V×Plane)(E:Set SU2):Set (Both V):={Y|squareHol δ p.1 p.2 Y.2∈E}
theorem union_pair {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)(A B:Set (Both V)):
 polarProb δ t g m (A∪B) ≤ polarProb δ t g m A+polarProb δ t g m B:=by
  let F(b:Bool):=cond b B A
  have e:(⋃b,F b)=A∪B:=by ext x;simp [F,Set.mem_union,or_comm]
  have h:=polar_union ht δ g hm F;rw [e] at h;simpa [F,add_comm] using h
private theorem split_real (f w c e:ℝ)(h:|w| ≤ c):e ≤ |f-w| ∨ |f| ≤ c+e:=by
  by_cases x:e ≤ |f-w|
  · exact Or.inl x
  · right;have D:|f-w|<e:=lt_of_not_ge x
    calc |f|=|(f-w)+w|:=by rw [sub_add_cancel]
         _≤_:=abs_add_le _ _
         _≤_:=by linarith only [D,h]
private theorem link_split (δ:Axis→V)(g:ℝ)(v:V)(d:Plane){E:Set SU2}{c:ℝ}(e:ℝ)(H:∀U∈E,|wilson 1 U| ≤ c):
 linkEvent δ (v,d) E ⊆ readError δ g 1 v d e ∪ jointOff δ g (v,d) (c+e):=by
  intro Y h
  exact split_real ((readSpin δ v d 1 g (fieldOf Y.1) Y.2).re) (wilson 1 (squareHol δ v d Y.2)) c e (H _ h)
theorem physical_link_center {t:ℝ}(ht:t∈band)(g:ℝ){E:Set SU2}(ec:IsClosed E)
 (a:(1:SU2)∉E)(b:Lightlike.SU2.negOne∉E){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 polarProb δ t g m (linkEvent δ (v,d) E)<ε:=by
  obtain ⟨c,c1,H⟩:=compact_link_gap ec a b
  let e:ℝ:=(1-c)/3
  have ex:0<e:=by dsimp [e];linarith
  have ce:c+e<1:=by dsimp [e];linarith
  have εp:0<ε/2:=by linarith
  filter_upwards [uniform_trace_transfer.{u} ht g 1 ex εp,physical_tagged_plaquette.{u} ht g ce εp,eventually_ge_atTop (1:ℕ)] with m T C hm
  intro V _ _ δ v d
  let A:=readError δ g 1 v d e
  let B:=jointOff δ g (v,d) (c+e)
  have sub:linkEvent δ (v,d) E ⊆ A∪B:=link_split δ g v d e H
  have h:polarProb δ t g m (linkEvent δ (v,d) E) ≤ polarProb δ t g m A+polarProb δ t g m B:=
   (polar_subset ht δ g hm sub).trans (union_pair ht δ g hm A B)
  have hA:polarProb δ t g m A<ε/2:=T V δ v d
  have hB:polarProb δ t g m B<ε/2:=C V δ v d
  linarith only [h,hA,hB]
theorem integer_spin_local {t:ℝ}(ht:t∈band)(g:ℝ)(j:ℕ){e ε:ℝ}(ep:0<e)(εp:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 polarProb δ t g m (linkEvent δ (v,d) {U|e ≤ |wilson (2*j) U-1|})<ε:=by
  let E:Set SU2:={U|e ≤ |wilson (2*j) U-1|}
  have atCenter (b:Bool):centerTag b∉E:=by
    intro h;change e ≤ |(Spin.character _ (centerTag b)/(_+1)).re-1| at h
    rw [center_character] at h;cases b <;> simp [parity,pow_mul] at h <;> linarith
  exact physical_link_center ht g (isClosed_le continuous_const ((wilson_cont _).sub continuous_const).abs) (atCenter false) (atCenter true) εp
#print axioms physical_link_center
#print axioms integer_spin_local
end LQG.Continuum.HanBulk
