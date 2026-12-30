import LQG.Kinematics.CommonGroupWilsonSectors
import LQG.Kinematics.PunctureHaarMean
/-! Disintegrating along one real, geometrically exposed subarc kills every
nontrivial SU(2) magnetic coefficient, not just a class-function character.
Applied to a tensor of edges, the other network can be any continuous
(non-product, gauge-invariant or not) function of all its transports. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set MeasureTheory Spin
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
def read {I:Type*} (w:I→List Piece) (z:Pin.Seed) (i:I):SU2:=word (w i) z
theorem measured {I:Type*} (w:I→List Piece):Measurable (read w):=measurable_pi_iff.mpr (fun i=>word_meas (w i))
def HasPrivate {I:Type*} (w:List Piece) (v:I→List Piece):Prop:=
  ∃a e b,w=a++e::b ∧ ∃q,Inside e q ∧ point e.c q∉trace a ∧ point e.c q∉trace b ∧ ∀j,point e.c q∉trace (v j)
theorem magnetic {I:Type*} {w:List Piece} {v:I→List Piece} (sep:HasPrivate w v)
    (s:Label) (spin:s.twiceJ≠0) (A:(I→SU2)→ℂ) (hA:Measurable A):
    (∫z,A (read v z)*Spin.coefficient s (word w z) ∂Pin.NZLaw)=0:=by
  obtain ⟨a,e,b,rfl,q,intr,l,r,away⟩:=sep
  let ν:=Pin.NZLaw.map (read v)
  let C:=fun p:(I→SU2)×SU2=>A p.1 * Spin.coefficient s p.2
  have c:Measurable C:=(hA.comp measurable_fst).mul ((PW.coefficientC s).continuous.measurable.comp measurable_snd)
  have mp:=private_joint v a b e q intr l r away
  have h:=integral_map (μ:=Pin.NZLaw) mp.measurable.aemeasurable c.aestronglyMeasurable
  rw [mp.map_eq] at h
  calc _=∫p,C p ∂(ν.prod H):=h.symm
       _=0:=by change (∫p,A p.1 * Spin.coefficient s p.2 ∂(ν.prod H))=0
               rw [integral_prod_mul (μ:=ν) (ν:=H) A (Spin.coefficient s),Surface.nontrivial_mean _ spin,mul_zero]
def remaining {E F:Type*} (w:E→List Piece) (i:E) (v:F→List Piece):E⊕F→List Piece:=
  Sum.elim (fun k=>if k=i then [] else w k) v
theorem tensor_forgets_private {E F:Type*} [Fintype E] [Fintype F] (w:E→List Piece) (v:F→List Piece) (i:E)
    (sep:HasPrivate (w i) (remaining w i v)) (s:E→Label) (pos:(s i).twiceJ≠0) (B:C(F→SU2,ℂ)):
    (∫z,B (read v z)*tensorCoefficient s (read w z) ∂Pin.NZLaw)=0:=by
  let A:=fun R:(E⊕F→SU2)=>B (fun k=>R (.inr k)) * ∏k∈Finset.univ.erase i,Spin.coefficient (s k) (R (.inl k))
  have ct:Continuous A:=(B.continuous.comp (continuous_pi (fun k=>continuous_apply (Sum.inr k:E⊕F)))).mul
    (continuous_finsetProd _ (fun k _=>(PW.coefficientC (s k)).continuous.comp (continuous_apply (Sum.inl k:E⊕F))))
  calc _=∫z,A (read (remaining w i v) z)*Spin.coefficient (s i) (word (w i) z) ∂Pin.NZLaw:=by
         apply integral_congr_ae;filter_upwards with z
         have rest:(∏k∈Finset.univ.erase i,Spin.coefficient (s k) (read (remaining w i v) z (.inl k)))=
           ∏k∈Finset.univ.erase i,Spin.coefficient (s k) (read w z k):=by
           apply Finset.prod_congr rfl;intro k hk;simp only [read,remaining,Sum.elim_inl,if_neg (Finset.ne_of_mem_erase hk)]
         change B (read v z)*(∏k,Spin.coefficient (s k) (read w z k))=
           B (read v z)*(∏k∈Finset.univ.erase i,Spin.coefficient (s k) (read (remaining w i v) z (.inl k)))*Spin.coefficient (s i) (read w z i)
         rw [rest,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
       _=0:=magnetic sep _ pos A ct.measurable
#print axioms magnetic
#print axioms tensor_forgets_private
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
