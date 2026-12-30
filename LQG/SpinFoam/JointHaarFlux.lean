import LQG.SpinFoam.JointBoostSpectrum
import LQG.SpinFoam.EscapeBulkBound

/-! No interchange-of-limits assumption: a physical SL₂(ℂ) Haar return
has the same far density along *every* independent spin/rapidity escape.
Only the endpoint magnetic channels survive on the radial Haar scale. -/
namespace LQG.SpinFoam.Magnetic
open Finset Filter Complex Laplace
open scoped Topology ComplexConjugate
noncomputable section

theorem outer_two_pairs {n:ℕ}(hn:3≤n)(f:ℕ→ℝ)(sym:∀k≤n,f (n-k)=f k):
    ∑k∈range (n+1),f k=2*f 0+2*f 1+∑i∈middle n 2,f i.val:=by
  classical
  have in0:0∈range (n+1):=by simp
  have in1:1∈range (n+1):=mem_range.mpr (by omega)
  have inN:n∈range (n+1):=by simp
  have inP:n-1∈range (n+1):=mem_range.mpr (by omega)
  have atN:f n=f 0:=by simpa using sym 0 (Nat.zero_le _)
  have atP:f (n-1)=f 1:=sym 1 (by omega)
  let h(k:ℕ):ℝ:=if 2≤k ∧ 2≤n-k then f k else 0
  have M:(∑k∈range (n+1),h k)=∑i∈middle n 2,f i.val:=by
    rw [←Fin.sum_univ_eq_sum_range h];simp [middle,h,Finset.sum_filter]
  rw [←M]
  have e(k:ℕ)(hk:k∈range (n+1)):f k=
    (if k=0 then f 0 else 0)+(if k=1 then f 1 else 0)+(if k=n then f n else 0)+(if k=n-1 then f (n-1) else 0)+h k:=by
    have le:k≤n:=Nat.lt_succ_iff.mp (mem_range.mp hk)
    unfold h;split_ifs <;> first| omega | (simp_all <;> omega)
  rw [sum_congr rfl e];simp only [sum_add_distrib,sum_ite_eq',if_pos in0,if_pos in1,if_pos inN,if_pos inP,atN,atP];ring

theorem far_ratio_norm (γ:ℝ):‖farRatio γ‖^2=4/(1+γ^2):=by
  unfold farRatio;rw [norm_div,div_pow,norm_ofNat,←normSq_eq_norm_sq,normSq_apply]
  simp [mul_re,mul_im];ring

theorem joint_haar_flux (γ:ℝ)(N:ℕ→ℕ)(R:ℕ→ℝ)(hn:Tendsto N atTop atTop)(hr:Tendsto R atTop atTop):
  Tendsto (fun i:ℕ=>radialReturn γ (N i) (R i)) atTop (𝓝 (2/(1+γ^2))):=by
  let μ(i k:ℕ):=‖magneticTransfer γ (R i/2) (N i) k‖
  have u:=((tip_carry γ R N hr hn).pow 2).const_mul 2
  have v:=((next_tip_dies γ R N hr hn).pow 2).const_mul 2
  have C:=(((sinh_scaled_exp.comp hr).pow 2).mul ((u.add v).add (bulk_escape γ N R hr)))
  have coeff:((1/2:ℝ)^2)*(2*‖farRatio γ‖^2+2*0^2+0)=2/(1+γ^2):=by rw [far_ratio_norm];ring
  rw [coeff] at C
  apply C.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop (3:ℕ))] with i hi
  have sym:∀k≤N i,(μ i ((N i)-k))^2=(μ i k)^2:=by
    intro k hk;dsimp [μ];rw [conjugate_magnetic_weights γ (R i/2) hk,norm_conj]
  have H:=outer_two_pairs hi (fun k=>(μ i k)^2) sym
  unfold radialReturn;dsimp [μ] at H;rw [H];change _=Real.sinh (R i)^2*(2*_+2*_+middleSquare γ (R i) (N i))
  simp only [Function.comp_def]
  have x:Real.exp (R i)≠0:=(Real.exp_pos _).ne'
  field_simp <;> ring

#print axioms joint_haar_flux
end
end LQG.SpinFoam.Magnetic
