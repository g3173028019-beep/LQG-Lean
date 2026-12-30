import LQG.Continuum.HanActualWilsonAreaShell
/-! Impose the area and the independent all-plaquette centre probe
on the very same actual Han source coefficient. A mismatched
fugacity parity at fixed source raises the minimum Casimir by five,
not merely by one. Above the minimum filling, this is stronger than
the area inequality alone. The staggered-column source phase is
read directly from the physical link list. -/
noncomputable section
open Finset MeasureTheory
namespace LQG.Continuum.HanActualArea
open CubeStar HanPolar HanCapSeven
open HanStaggered (par)
variable {V:Type*}[AddCommGroup V][Fintype V]
private theorem baseline (A:ℕ)(N:Occupied V A)(ad:N∈assignments V A):
 HanCasimirSelection.shell N=excessEnergy N+3*(6*Fintype.card V):=by
 have S:∀p,N p∈HanFace.states A:=Fintype.mem_piFinset.mp ad
 have three(p):3≤HanFace.energy (N p):=by
   have L:=((mem_filter.mp (S p)).2).1
   have e:0<HanCasimirArea.moment HanCasimirArea.cas (rows (N p)):=by rwa [measured_energy]
   have F:=(HanCasimirArea.actual_rows _ e).1
   have G:=HanCasimirArea.particle_gap (HanCasimirArea.unpack (rows (N p)))
   rw [measured_energy] at F;omega
 classical
 unfold HanCasimirSelection.shell excessEnergy
 calc (∑p,HanFace.energy (N p))=∑p,((HanFace.energy (N p)-3)+3):=by
        apply sum_congr rfl;intro i _;exact (Nat.sub_add_cancel (three i)).symm
      _= _:=by rw [sum_add_distrib];simp [Fintype.card_prod,Plane,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
theorem excess_phase (A:ℕ)(N:Occupied V A)(ad:N∈assignments V A):
 par (HanCasimirSelection.shell N)=par (excessEnergy N):=by
 rw [baseline A N ad,WilsonSurface.par_add,HanStaggered.product_parity,HanStaggered.product_parity]
 have three:par 3=true:=by decide
 have six:par 6=false:=by decide
 rw [three,six];simp
theorem staggered_cost {W H δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d)){A:ℕ}{N:Occupied V A}(ad:N∈assignments V A)
 (P:List (SourceEdge V))(j:ℕ)(g l:ℝ)(X:Fld V)(nonzero:coeff δ N P j g l X≠0)
 (different:par (extraCount N)≠par (j*crossings P q)):
 3*extraCount N+5≤excessEnergy N:=by
 have equal:par (j*crossings P q)=par (HanCasimirSelection.shell N):=by
   by_contra wrong;exact nonzero (HanCasimirSelection.rejected_microscopic_term δ q hq N P j g l X wrong)
 rw [excess_phase A N ad] at equal
 obtain ⟨energy,count⟩:=original_sums C ad
 have Q:=HanCasimirArea.phase_improves_cost (packed C N) (par (j*crossings P q))
     (by rw [energy];exact equal.symm) (by rw [count];exact different)
 simpa only [energy,count] using Q
/-- On an even spatial mesh take q=stagger χ with all_negative δ χ.
This is still necessary only: the full signed Lorentzian coefficient
need not be nonzero even for an allowed frontier occupation. -/
theorem combined_source_gate {W H r c δ}(C:PlaneMap (W:=W) (H:=H) (V:=V) δ)
 (hr:r≤W+1)(hc:c≤H+1)(q:V×Axis→Bool)(hq:∀v d,Odd (hits δ q v d)){A:ℕ}{N:Occupied V A}
 (ad:N∈assignments V A)(j:ℕ)(odd:Odd j)(g l:ℝ)(X:Fld V)
 (nonzero:coeff δ N (wilsonPath C r c) j g l X≠0):
 let m:=min (r*c) ((W+1)*(H+1)-r*c)
 let p:=extraCount N;let bad:=decide (par p≠par (j*crossings (wilsonPath C r c) q))
 3*p+5*max (m-p) bad.toNat≤excessEnergy N:=by
 have B:=(nonzero_needs_area C hr hc j odd ad g l X nonzero).1
 by_cases mismatch:par (extraCount N)≠par (j*crossings (wilsonPath C r c) q)
 · have G:=staggered_cost C q hq ad _ j g l X nonzero mismatch
   simp only [mismatch,decide_true,Bool.toNat_true];omega
 · simp only [mismatch,decide_false,Bool.toNat_false,Nat.max_zero];exact B
#print axioms excess_phase
#print axioms staggered_cost
#print axioms combined_source_gate
end LQG.Continuum.HanActualArea
