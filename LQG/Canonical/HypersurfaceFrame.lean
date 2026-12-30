import LQG.Canonical.HypersurfaceNormal

/-! Lorentz decomposition in the actual (generally nonorthonormal) slice
frame. The determinant test comes from a four-dimensional Laplace expansion
of the tetrad, not a postulated basis or an inverse-metric witness. -/
namespace LQG.Canonical.Hypersurface
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def tetrad (u:V) (e:Frame) : TMat := Matrix.of ![u,e 0,e 1,e 2]
def lower (v:V) : V := ![-v 0,v 1,v 2,v 3]
def push (e:Frame) (b:V3) : V := ∑ i,b i • e i

theorem det_tetrad (u:V) (e:Frame) : (tetrad u e).det = -eta u (raw e) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,tetrad,Matrix.submatrix_apply,Fin.succAbove,raw,eta,wspace,
    Matrix.adjugate_fin_three,Matrix.mulVec,dotProduct,Fin.sum_univ_three,spatial,toSpace,times]
  ring

theorem frame_unit {e:Frame} (h:timeLike e) : IsUnit (tetrad (normal e) e) := by
  rw [Matrix.isUnit_iff_isUnit_det,det_tetrad,normal,Samuel.eta_smul_l]
  have a : 0<Real.sqrt (lapseSq e) := Real.sqrt_pos.2 h
  have b : eta (raw e) (raw e)<0 := by change 0< -eta (raw e) (raw e) at h; linarith
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero a.ne') b.ne))

theorem row_pair (e:Frame) (u v:V) :
    (tetrad u e)*ᵥ(lower v)=![eta u v,eta (e 0) v,eta (e 1) v,eta (e 2) v] := by
  funext i; fin_cases i <;> simp [tetrad,lower,eta,mulVec,dotProduct,Fin.sum_univ_four]

theorem separate {e:Frame} (h:timeLike e) {u v:V} (hn:eta (normal e) u=eta (normal e) v)
    (ht:∀i,eta (e i) u=eta (e i) v) : u=v := by
  have hi := (Matrix.mulVec_injective_iff_isUnit.mpr (frame_unit h))
  have eq : lower u=lower v := hi (by rw [row_pair,row_pair]; simp [hn,ht])
  funext i; have h:=congrFun eq i; fin_cases i <;> simpa [lower] using h

theorem push_coordinates (e:Frame) (b:V3) (u:V) :
    (tetrad u e)ᵀ*ᵥ ![0,b 0,b 1,b 2]=push e b := by
  funext i; simp [tetrad,push,mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_four];ring

theorem push_inj {e:Frame} (h:timeLike e) : Function.Injective (push e) := by
  intro b c he
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_transpose _).mpr (frame_unit h))
  have eq : (![0,b 0,b 1,b 2]:V)=![0,c 0,c 1,c 2] := hi (by
    rw [push_coordinates,push_coordinates]; exact he)
  funext i; have z:=congrFun eq i.succ; fin_cases i <;> exact z

theorem pair_normal (e:Frame) (b:V3) : eta (normal e) (push e b)=0 := by
  simp [push,Fin.sum_univ_three,eta_add_r,Samuel.eta_smul_r,orth]

theorem pair_tangent (e:Frame) (a:Coord) (b:V3) : eta (e a) (push e b)=(metric e *ᵥ b) a := by
  simp [push,metric,Fin.sum_univ_three,eta_add_r,Samuel.eta_smul_r,mulVec,dotProduct]; ring

theorem metric_unit {e:Frame} (h:timeLike e) : IsUnit (metric e) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro b c eq; apply push_inj h; apply separate h
  · rw [pair_normal,pair_normal]
  · intro i; simp [pair_tangent,eq]

def liftCovector (e:Frame) (q:V3) : V := push e ((metric e)⁻¹ *ᵥ q)
theorem dual_pair {e:Frame} (h:timeLike e) (q:V3) (i:Coord) : eta (e i) (liftCovector e q) = q i := by
  rw [liftCovector,pair_tangent,mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (metric_unit h)),Matrix.one_mulVec]

#print axioms metric_unit
#print axioms dual_pair
end
end LQG.Canonical.Hypersurface
