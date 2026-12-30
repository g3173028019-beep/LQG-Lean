import LQG.Kinematics.AnalyticPolynomialSpinPackets
/-! An odd response to insertion at a genuine incidence forces every
surviving magnetic term to use that incidence. This argument uses exact
Haar isometry and Hilbert orthogonality, so algebraic expansions cannot
hide cancellations at zero spin. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Orbits
open PL Set MeasureTheory MeasureTheory.Measure Spin
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem function_of_packet (p:Packet):⇑(synth p)=ᵐ[framesLaw] fun w=>polynomial w p:=by
  induction p using Finsupp.induction_linear with
  | zero=>simp only [map_zero];exact Lp.coeFn_zero ℂ 2 framesLaw
  | add p q hp hq=>
    simp only [map_add];filter_upwards [Lp.coeFn_add (synth p) (synth q),hp,hq] with w h l r
    exact h.trans (congrArg₂ (·+·) l r)
  | single m a=>
    simp only [synth,polynomial,Finsupp.linearCombination_single]
    filter_upwards [Lp.coeFn_smul a (IndexFourier.basis m),IndexFourier.rep m] with w h e
    exact h.trans (congrArg (a • ·) e)
def twist (i:Flag) (g:SU2) (w:Bank) (j:Flag):SU2:=(if j=i then g else 1)*w j
theorem twist_law (i:Flag) (g:SU2):MeasurePreserving (twist i g) framesLaw framesLaw:=by
  let a (j:Flag):SU2:=if j=i then g else 1
  let p (j:Flag):MeasurePreserving (fun x:SU2=>a j*x) H H:=measurePreserving_mul_left H _
  refine ⟨measurable_pi_iff.mpr (fun j=>(p j).measurable.comp (measurable_pi_apply j)),?_⟩
  unfold twist framesLaw Infinite.edgeLaw;rw [infinitePi_map_pi (fun _:Flag=>H) (fun j=>(p j).measurable)];simp_rw [(p _).map_eq]
def twistU (i:Flag) (g:SU2):Bipartite.BankH→ₗᵢ[ℂ]Bipartite.BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (twist_law i g)
theorem unused {i:Flag} {m:Mode} (absent:i∉m.support) (g:SU2):twistU i g (IndexFourier.basis m)=IndexFourier.basis m:=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (IndexFourier.basis m) (twist_law i g),(twist_law i g).quasiMeasurePreserving.ae_eq_comp (IndexFourier.rep m),IndexFourier.rep m] with w h l r
  refine h.trans (l.trans (Eq.trans ?_ r.symm))
  change IndexFourier.value m (twist i g w)=IndexFourier.value m w
  unfold IndexFourier.value;apply congrArg (fun x:ℂ=>(↑(Real.sqrt (∏j∈m.support,((m j).twiceJ+1:ℝ))):ℂ)*x)
  apply Finset.prod_congr rfl;intro j hj
  have neq:j≠i:=fun ej=>absent (ej ▸ hj)
  rw [twist,if_neg neq,one_mul]
theorem odd_forces_flag {i:Flag} (g:SU2) {p:Packet} (odd:∀w:Bank,polynomial (twist i g w) p= -polynomial w p):
    ∀m∈p.support,i∈m.support:=by
  intro m hm;by_contra gone
  have flip:twistU i g (synth p)= -synth p:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (synth p) (twist_law i g),(twist_law i g).quasiMeasurePreserving.ae_eq_comp (function_of_packet p),
      function_of_packet p,Lp.coeFn_neg (synth p)] with w l a b r
    exact l.trans (a.trans ((odd w).trans ((congrArg Neg.neg b.symm).trans r.symm)))
  have keep:inner ℂ (twistU i g (IndexFourier.basis m)) (twistU i g (synth p))=inner ℂ (IndexFourier.basis m) (synth p):=(twistU i g).inner_map_map _ _
  rw [unused gone,flip,inner_neg_right] at keep
  have read:inner ℂ (IndexFourier.basis m) (synth p)=p m:=(IndexFourier.orthonormal (I:=Flag)).inner_right_finsupp p m
  rw [read] at keep;apply (Finsupp.mem_support_iff.mp hm)
  linear_combination -keep/2
#print axioms function_of_packet
#print axioms odd_forces_flag
end LQG.Kinematics.Graph.AnalyticLines.Orbits
