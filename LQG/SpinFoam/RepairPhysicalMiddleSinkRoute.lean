import LQG.SpinFoam.RepairGreenPressureRouted

/-! Exact finite magnetic topology of the original middle→sink route.
The middle ordinary output b is retained in the external cap
register. Only its radial output s enters the sink, with the two
other genuine sink inputs (direct source radial q and ordinary t).
No assertion equates this finite routing with the noncompact
three-side integrated principal operator. -/
namespace LQG.SpinFoam.Edge
open Matrix Finset Complex
open scoped Matrix InnerProductSpace
noncomputable section
set_option maxHeartbeats 250000

/-- The true input pair to the sink is carried through the middle as
spectator. Its ordinary middle output magnetic label i and tag τ
are fixed external output records, not consumed by the sink. -/
def physicalToSink (a r s q t b:ℕ) (v:TwoIx q t→TwoIx a r→ℂ)
    (i:Fin (b+1))(τ:Ix (fourSpins a r b s)):TripleIx s q t→ℂ :=
  fun k=>(twoTagRow a r b s *ᵥ v (k.1.2,k.2)) ((i,k.1.1),τ)

def physicalRoutedEnergy (a r s q t:ℕ)(M S:Finset ℕ)(v:TwoIx q t→TwoIx a r→ℂ):ℝ :=
  ∑ b∈M,∑ i:Fin (b+1),∑τ:Ix (fourSpins a r b s),∑c∈S,
    vecSq (tripleTagRow s q t c *ᵥ physicalToSink a r s q t b v i τ)

/-- Reorder only the true spectator, tag and magnetic indices;
no ordinary middle output is traced into the sink. -/
theorem physical_route_regroup (a r s q t b:ℕ)(v:TwoIx q t→TwoIx a r→ℂ):
    (∑i:Fin (b+1),∑τ:Ix (fourSpins a r b s),vecSq (physicalToSink a r s q t b v i τ))=
      ∑u:TwoIx q t,vecSq (twoTagRow a r b s *ᵥ v u):=by
  let E:(Fin (b+1)×(Ix (fourSpins a r b s)×TripleIx s q t)) ≃
      (TwoIx q t×(TwoIx b s×Ix (fourSpins a r b s))) :=
    {toFun:=fun x=>((x.2.2.1.2,x.2.2.2),((x.1,x.2.2.1.1),x.2.1))
     invFun:=fun y=>(y.2.1.1,y.2.2,((y.2.1.2,y.1.1),y.1.2))
     left_inv:=by rintro ⟨i,τ,⟨j,k⟩,l⟩;rfl
     right_inv:=by rintro ⟨⟨k,l⟩,⟨i,j⟩,τ⟩;rfl}
  let f:Fin (b+1)×(Ix (fourSpins a r b s)×TripleIx s q t)→ℝ:=
    fun x=>‖physicalToSink a r s q t b v x.1 x.2.1 x.2.2‖^2
  let g:TwoIx q t×(TwoIx b s×Ix (fourSpins a r b s))→ℝ:=
    fun y=>‖(twoTagRow a r b s *ᵥ v y.1) y.2‖^2
  calc
    _=∑x,f x:=by
      unfold vecSq
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
    _=∑y,g y:=Fintype.sum_equiv E f g (fun _=>rfl)
    _=_:=by
      rw [Fintype.sum_prod_type]
      rfl

/-- Actual corrected finite, fully tagged middle+sink magnetic route.
The ordinary middle output survives into the final array; the
incoming sink spectator pair is not replaced by a single spin. -/
theorem physical_middle_sink_bound (a r s q t L:ℕ)(M S:Finset ℕ)
    (hS:∀c∈S,L≤c)(v:TwoIx q t→TwoIx a r→ℂ):
    physicalRoutedEnergy a r s q t M S v≤((L:ℝ)+1)⁻¹*∑u,vecSq (v u):=by
  unfold physicalRoutedEnergy
  calc
    _≤∑b∈M,∑i:Fin (b+1),∑τ:Ix (fourSpins a r b s),
      ((L:ℝ)+1)⁻¹*vecSq (physicalToSink a r s q t b v i τ):=
      sum_le_sum fun b _=>sum_le_sum fun i _=>sum_le_sum fun τ _=>
        actual_sink_tag_row_norm s q t L S hS _
    _=((L:ℝ)+1)⁻¹*∑u,∑b∈M,vecSq (twoTagRow a r b s*ᵥv u):=by
      simp_rw [←Finset.mul_sum,physical_route_regroup]
      exact congrArg (fun x:ℝ=>((L:ℝ)+1)⁻¹*x) sum_comm
    _≤_:=mul_le_mul_of_nonneg_left (sum_le_sum fun u _=>actual_middle_tag_row_norm a r s M (v u))
      (by positivity)

abbrev PhysicalRouteInput (a r q t:ℕ):=TwoIx q t×TwoIx a r
abbrev PhysicalRouteOutput (a r s q t:ℕ)(M S:Finset ℕ):=
  Σ b : {b:ℕ // b∈M}, Fin (b.val+1)×Ix (fourSpins a r b.val s)×
    (Σ c:{c:ℕ // c∈S}, Fin (c.val+1)×Ix (fourSpins s q t c.val))

def physicalRouteVec (a r s q t:ℕ)(M S:Finset ℕ)(v:TwoIx q t→TwoIx a r→ℂ)
    (o:PhysicalRouteOutput a r s q t M S):ℂ :=
  (tripleTagRow s q t o.2.2.2.1.val *ᵥ
    physicalToSink a r s q t o.1.val v o.2.1 o.2.2.1) o.2.2.2.2

theorem physicalRouteVec_energy(a r s q t:ℕ)(M S:Finset ℕ)(v:TwoIx q t→TwoIx a r→ℂ):
    (∑o:PhysicalRouteOutput a r s q t M S,‖physicalRouteVec a r s q t M S v o‖^2)=
      physicalRoutedEnergy a r s q t M S v:=by
  unfold physicalRoutedEnergy
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,physicalRouteVec]
  let f(b:ℕ):ℝ:=∑i:Fin (b+1),∑τ:Ix (fourSpins a r b s),∑c:{c:ℕ // c∈S},∑x:Fin (c.val+1),∑y:Ix (fourSpins s q t c.val),
    ‖(tripleTagRow s q t c.val *ᵥ physicalToSink a r s q t b v i τ) (x,y)‖^2
  change (∑b:{b:ℕ // b∈M},f b.val)=_
  rw [Finset.sum_coe_sort M f]
  apply Finset.sum_congr rfl
  intro b _
  unfold f
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro τ _
  let g(c:ℕ):ℝ:=∑x:Fin (c+1),∑y:Ix (fourSpins s q t c),
    ‖(tripleTagRow s q t c *ᵥ physicalToSink a r s q t b v i τ) (x,y)‖^2
  change (∑ c:{c:ℕ // c∈S},g c.val)=_
  rw [Finset.sum_coe_sort S g]
  apply Finset.sum_congr rfl
  intro c _
  unfold g
  unfold vecSq
  rw [Fintype.sum_prod_type]

#print axioms physical_middle_sink_bound
#print axioms physicalRouteVec_energy
end
end LQG.SpinFoam.Edge
