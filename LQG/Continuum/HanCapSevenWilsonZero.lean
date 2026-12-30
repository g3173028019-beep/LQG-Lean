import LQG.Continuum.HanCapSevenWilsonAreaGate
/-! Actual (not normalized or phase-quenched) finite Wilson fugacity
polynomial, with a root forced by the periodic minimal area. Every
coefficient is absolutely integrable: the mandatory single strand on
*every* face is precisely the separate A=4 integrable model; every
additional contractive spin read has norm ≤1. No interchange with a
continuum limit, and no presumption that the leading allowed term lives. -/
noncomputable section
open MeasureTheory Finset Polynomial
open scoped NNReal Polynomial
namespace LQG.Continuum.HanCapSeven
open CubeStar HanPolar HanBulk BoostRadial
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem read_first (δ:Axis→V)(g:ℝ)(p:Both V)(i:FaceIx V):
 fRead δ g p i=faceIntegral 4 1 (-g) (faceList δ i.1 i.2 p):=by
 rw [←original_local,first_cap δ (by norm_num:0<(1:ℝ))];rfl
theorem read_meas (δ:Axis→V)(g:ℝ)(i:FaceIx V):
 Measurable (fun p=>fRead δ g p i):=by
 simp_rw [read_first];apply face_meas 4 1 (-g);intro f h
 obtain ⟨k,rfl⟩:=List.mem_ofFn.mp h;exact wedge_meas _ _ _ _
theorem unit_read (δ:Axis→V)(g:ℝ)(p:Both V)(i:FaceIx V):‖fRead δ g p i‖ ≤ 1:=by
 rw [read_first]
 exact (face_majorized 4 (by norm_num) 1 (-g) (by norm_num) _).trans (major_range _).2
theorem baseline_L1 (δ:Axis→V)(g:ℝ)(c:ℝ≥0):Integrable (onePerFace δ g) (changedPolar V c):=by
 have eq:onePerFace δ g=model δ 4 1 g:=by
  funext p;simp only [onePerFace,Fintype.prod_prod_type,read_first,model]
 rw [eq,changed_polar];exact (arbitrary_source_integrable δ (by norm_num:3≤4) (by norm_num:0<(1:ℝ)) g).smul_measure_nnreal
theorem charged_L1 (δ:Axis→V)(P:List (SourceEdge V))(j:ℕ)(g:ℝ)(c:ℝ≥0)(S:Finset (FaceIx V)):
 Integrable (fun p:Both V=>sourceChar P j p.2*term δ S g p) (changedPolar V c):=by
 have M:Measurable (fun p:Both V=>∏i∈S,fRead δ g p i):=Finset.measurable_prod _ (fun i _=>read_meas δ g i)
 have B(p:Both V):‖∏i∈S,fRead δ g p i‖≤1:=by
   rw [norm_prod];exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun i _=>unit_read δ g p i)
 have T:= (baseline_L1 δ g c).mul_bdd M.aestronglyMeasurable (Filter.Eventually.of_forall B)
 exact T.bdd_mul ((source_cont P j).comp continuous_snd).aestronglyMeasurable (Filter.Eventually.of_forall (fun p=>source_bound P j p.2))
theorem actual_expansion (δ:Axis→V)(P:List (SourceEdge V))(j:ℕ)(l g:ℝ)(c:ℝ≥0):
 rawSource δ P j l g c=∑S∈(univ:Finset (FaceIx V)).powerset,
   (4*(l:ℂ))^(Fintype.card (FaceIx V)+S.card)*coeff δ P j S g c:=by
 unfold rawSource
 let a:=4*(l:ℂ);let F:=Fintype.card (FaceIx V)
 have E(p:Both V):sourceChar P j p.2*rawModel δ 7 l g p=
  ∑S∈(univ:Finset (FaceIx V)).powerset,a^(F+S.card)*(sourceChar P j p.2*term δ S g p):=by
  rw [physical_expansion,Finset.mul_sum];apply sum_congr rfl;intro S _;dsimp only [a,F];ring
 simp_rw [E]
 rw [integral_finsetSum _ (fun S _=>(charged_L1 δ P j g c S).const_mul _)]
 simp only [integral_const_mul,coeff,a,F]
/-- F+A*=6|V|+min(rc,periodArea−rc). The residual polynomial degree
is at most F−A*; it is not asserted to have nonzero constant term. -/
theorem order_at_zero {W H r h δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (hr:r≤W+1)(hc:h≤H+1)(j:ℕ)(odd:Odd j)(g:ℝ)(c:ℝ≥0):
 let A:=min (r*h) ((W+1)*(H+1)-r*h);let F:=Fintype.card (FaceIx V)
 ∃Q:ℂ[X],Q.natDegree≤F-A ∧ ∀l:ℝ,rawSource δ (wilsonPath C r h) j l g c=
 (4*(l:ℂ))^(F+A)*Q.eval (4*(l:ℂ)):=by
 classical
 intro A F
 let a:=fun (S:Finset (FaceIx V))=>coeff δ (wilsonPath C r h) j S g c
 let f:=fun (S:Finset (FaceIx V))=>if A≤S.card then monomial (S.card-A) (a S) else 0
 let U:=(univ:Finset (FaceIx V)).powerset
 refine ⟨∑S∈U,f S,?_,?_⟩
 · apply natDegree_sum_le_of_forall_le;intro S _
   have bound:S.card≤F:=Finset.card_le_univ S
   by_cases b:A≤S.card
   · simpa [f,b] using (natDegree_monomial_le (m:=S.card-A) (a S)).trans (Nat.sub_le_sub_right bound A)
   · simp [f,b]
 · intro l;rw [actual_expansion,eval_finsetSum,Finset.mul_sum]
   apply sum_congr rfl;intro S _
   by_cases b:A≤S.card
   · have n:F+S.card=(F+A)+(S.card-A):=by omega
     change _=(4*(l:ℂ))^(F+A)*(f S).eval (4*(l:ℂ))
     simp only [f,if_pos b,eval_monomial];rw [show Fintype.card (FaceIx V)+S.card=(F+A)+(S.card-A) from n,pow_add];dsimp only [a];ring
   · have zero:=forbidden_coefficient C hr hc j odd S (by change S.card<A;omega) g c
     simp [f,b,zero]
#print axioms charged_L1
#print axioms actual_expansion
#print axioms order_at_zero
end LQG.Continuum.HanCapSeven
