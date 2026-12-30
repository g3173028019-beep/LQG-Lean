import LQG.SpinFoam.ReggeAngularLocalization

/-! All ten true angular integrals can be cut simultaneously around
their unique front rays. For group frames in one fixed genuine open
neighborhood the complete cut error has an exponential bound times
the *same* integrable K₅ mass as the noncompact estimate. The cutoff
is allowed to be any measurable-size smooth test with the specified
plateau; neither its support size nor derivatives enter the estimate. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Finset GroupHessian Laplace Set
noncomputable section
theorem telescope{ι:Type*}[DecidableEq ι](a b:ι→ℂ)(w:ι→ℝ){d:ℝ}(dp:0 ≤ d)
    (aa:∀i,‖a i‖ ≤ w i)(bb:∀i,‖b i‖ ≤ w i)(err:∀i,‖a i-b i‖ ≤ d*w i)(s:Finset ι):
    ‖(∏i∈s,a i)-(∏i∈s,b i)‖ ≤ (s.card:ℝ)*d*(∏i∈s,w i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s no ih=>
    have wp(j:ι):0 ≤ w j:=(norm_nonneg _).trans (aa j)
    have ap:‖∏j∈s,a j‖ ≤ ∏j∈s,w j:=by rw [norm_prod];exact prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun _ _=>aa _)
    rw [prod_insert no,prod_insert no,prod_insert no,card_insert_of_notMem no,Nat.cast_add_one]
    rw [show a i*(∏j∈s,a j)-b i*(∏j∈s,b j)=(a i-b i)*(∏j∈s,a j)+b i*((∏j∈s,a j)-(∏j∈s,b j)) by ring]
    apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
    calc _ ≤ (d*w i)*(∏j∈s,w j)+w i*((s.card:ℝ)*d*(∏j∈s,w j)):=add_le_add (mul_le_mul (err i) ap (norm_nonneg _) (mul_nonneg dp (wp i))) (mul_le_mul (bb i) ih (norm_nonneg _) (wp i))
         _ = _:=by ring
def rayAxes(D:VertexDatum)(F:Fin 4→Frame)(e:Face):Frame:=(first F e.1.1*unitAxes (D.front e) (D.unitFront e))⁻¹
def cut4(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(F G:Fin 4→Frame)(b:Face→ℂ→ℝ):ℂ:=
  ∏e:Face,subchart (b e) (D.twoSpin e) m (p e) (rayAxes D F e*first G e.1.1) (rayAxes D F e*first G e.1.2) (D.front e) (D.back e)
theorem first_cont(i:Tet):Continuous (fun G:Fin 4→Frame=>first G i):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [first0];exact continuous_const
  · simp only [firstFree];exact continuous_apply j
theorem subchart_le{b:ℂ→ℝ}(bd:∀u,0 ≤ b u ∧ b u ≤ 1)(n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    ‖subchart b n m p X Y ξ η‖ ≤ mass2 X Y:=by
  apply norm_integral_le_of_norm_le (frame_pair_integrable X Y);apply ae_of_all;intro u
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (bd _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (bd _).2).trans (full_chart_envelope _ _ _ _ _ ux uy _)
theorem all_faces_window(D:VertexDatum)(pos:∀e,0<D.twoSpin e)(F:Fin 4→Frame){t:ℝ}(tp:0<t):
    ∃r:ℝ,0<r ∧ r<1 ∧ ∃U:Set (Fin 4→Frame),IsOpen U ∧ F∈U ∧ ∀G∈U,∀b:Face→ℂ→ℝ,
    (∀e,Continuous (b e))→(∀e u,0 ≤ b e u ∧ b e u ≤ 1)→(∀e u,‖u‖<t→b e u=1)→∀m:ℕ,∀p:Face→ℝ,
    ‖bare4 D p m G-cut4 D p m F G b‖ ≤ Fintype.card Face*r^m*firstEnvelope G:=by
  classical
  choose r rp ro U uo fu H using fun e:Face=>actual_face_window (first F e.1.1) (D.unitFront e) (D.unitBack e) tp
  have non:(univ:Finset Face).Nonempty:=⟨⟨(0,1),by decide⟩,mem_univ _⟩
  obtain ⟨k,_,big⟩:=exists_max_image univ r non
  let V:=⋂e:Face,(fun G:Fin 4→Frame=>first G e.1.1) ⁻¹' U e
  have vo:IsOpen V:=isOpen_iInter_of_finite (fun e=>(uo e).preimage (first_cont _))
  refine ⟨r k,rp k,ro k,V,vo,mem_iInter.mpr (fun e=>fu e),?_⟩
  intro G gv b bc bd on m p
  unfold bare4 cut4 firstEnvelope
  rw [←card_univ];apply telescope _ _ _ (pow_nonneg (rp _).le m)
  · intro i;exact all_envelope _ _ _ _ _ (D.unitFront i) (D.unitBack i)
  · intro i;rw [←all_mass_left (rayAxes D F i)];exact subchart_le (bd i) _ _ _ _ _ (D.unitFront i) (D.unitBack i)
  · intro e;have a:=H e (first G e.1.1) (mem_iInter.mp gv e) (first G e.1.2) (b e) (bc e) (bd e) (on e) (D.twoSpin e-1) m (p e)
    simp only [Nat.sub_add_cancel (pos e)] at a
    exact a.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rp e).le (big e (mem_univ e)) m) (mass_pos ..).le)
#print axioms all_faces_window
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
