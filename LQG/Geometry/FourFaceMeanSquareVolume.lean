import LQG.Geometry.FourFaceVolumeTrace
/-! Exact all-spin completely-mixed squared oriented volume (dimensionless).
The trace is obtained from the actual adjacent matrix products, then an
explicit discrete primitive sums those jumps. In particular its n^6
coefficient is 1/420; this is an ensemble mean, not a sharp classical
coherent-state statement or a continuum Hamiltonian prediction. -/
namespace LQG.Geometry.FourFaceMeanSquareVolume
open Lean.Grind LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.EqualSpinVolumeParity LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 2500000

def num (a m:Rat) :=
 let h:=m*(m+1)
 h*(35*a^4*(h+1)-14*a^2*(3*h^2+h+1)+15*h^3-6*h^2+3*h+3)
def primitive (a:Rat) (m:Nat) := num a m/(210*wt m)
def result (n:Rat) := n*(n+2)*(2*n+1)*(2*n+3)*(n^2+2*n+4)

theorem p_rule (a:Rat) (m:Nat) : 210*wt m*primitive a m=num a m :=
 divide _ _ (productNz _ _ (by decide) (wtPos m))

theorem linknum (n m:Nat) :
    wt m*wt (m+1)*link n (m+1)=((m:Rat)+1)^4*(((n:Rat)+1)^2-((m:Rat)+1)^2)^2 := by
 rw [link,pair_rule];simp only [rise,fall,Semiring.natCast_succ];grind

theorem difference (n m:Nat) :
   primitive ((n:Rat)+1) (m+1)-primitive ((n:Rat)+1) m=link n (m+1) := by
 let a:=(n:Rat)+1
 let dm:=wt m;let dn:=wt (m+1)
 have hd:210*dm*dn≠0:=productNz (210*dm) dn (OrderedRing.mul_pos (by decide) (wtPos m)) (wtPos (m+1))
 apply cancel _ _ _ hd
 calc _ = dm*(210*dn*primitive a (m+1))-dn*(210*dm*primitive a m) := by dsimp [a,dm,dn];grind
      _ = wt m*num a (m+1)-wt (m+1)*num a m := by dsimp [dm,dn];rw [p_rule,p_rule];simp only [Semiring.natCast_succ]
      _ = 210*(wt m*wt (m+1)*link n (m+1)) := by
         rw [linknum];simp only [wt,num,a,Semiring.natCast_succ,Semiring.natCast_add];grind
      _ = _ := by dsimp [dm,dn];grind

theorem linked_sum (n m:Nat) : sums (m+1) (link n)=primitive ((n:Rat)+1) m := by
 induction m with
 | zero=>simp [sums,link,primitive,num,Field.div_eq_mul_inv];grind
 | succ m ih=>
   rw [sums,ih];have e:=difference n m;grind

theorem mean_formula (n:Nat) : 1680*meanQ2 n=result n := by
 have hp:=p_rule ((n:Rat)+1) n
 have rn:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have pos:0<16*((n:Rat)+1) := by grind
 have eq:=divide (sums (n+1) (trDiag n)) (16*((n:Rat)+1)) (by grind)
 change 16*((n:Rat)+1)*meanQ2 n=_ at eq
 rw [trace_fold,linked_sum] at eq
 have nz:210*wt n*(16*((n:Rat)+1))≠0:=productNz _ _ (OrderedRing.mul_pos (by decide) (wtPos n)) pos
 apply cancel _ _ _ nz
 calc _ = 1680*(210*wt n)*(16*((n:Rat)+1)*meanQ2 n) := by grind
      _ = 3360*(210*wt n*primitive ((n:Rat)+1) n) := by rw [eq];grind
      _ = _ := by rw [hp];unfold wt num result;grind

theorem no_mean (n k:Nat) : normalized n (basis k) k=0 := by
 have nz:=wtNz k;apply cancel _ _ _ nz;rw [normalized_row]
 cases k with
 | zero=>simp [basis,row]
 | succ k=>simp [basis,row,show k≠k+1 by omega,show k+2≠k+1 by omega];grind

theorem exact_scaling (n:Nat) :
  1680*meanQ2 n=4*(n:Rat)^6+24*(n:Rat)^5+67*(n:Rat)^4+108*(n:Rat)^3+88*(n:Rat)^2+24*(n:Rat) := by
 rw [mean_formula];unfold result;grind
#print axioms mean_formula
#print axioms exact_scaling
end LQG.Geometry.FourFaceMeanSquareVolume
