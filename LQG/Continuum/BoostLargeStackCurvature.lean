import LQG.Continuum.BoostStackHessian
/-! The exact Hessian per condensed strand converges at any supercritical
fugacity. The cutoff is 3m+1 and all spins and occupations are summed
before differentiation; no saddle spin truncation. -/
noncomputable section
open Filter
open scoped Topology
namespace LQG.Continuum.BoostJet
open HanFace Transfer BoostStability
theorem energy_as_curvature {A:ℕ} (hA:3≤A) {l:ℝ} (hl:0<l):
    mean l A (fun N=>(energy N:ℝ))=3*bareW l A:=by
  have h:= (angle_wilson hl hA).1
  change bareW l A=mean l A reducedE at h
  have e:mean l A reducedE=(1/3)*mean l A (fun N=>(energy N:ℝ)):=by
    convert mean_scale l (1/3) (fun N=>(energy N:ℝ)) using 2
    funext n;unfold reducedE;ring
  linarith
theorem curvature_density {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5)(g:ℝ)(xs:List Insertion):
    Tendsto (fun m:ℕ=>((normalized (3*m+1) l g xs).a 0).re/(m:ℝ)) atTop
      (𝓝 (3*(bend g xs+loss g xs))):=by
  have hz:1<4*l:=by have:=Fugacity.third_le_of_switch hl hs.le;linarith
  have E:= (bare_curvature_tendsto hl hz).const_mul (3*bend g xs)
  have S:= (site_limit hl hs).const_mul (loss g xs)
  apply (E.add S).congr' _ |>.trans (show 𝓝 (3*bend g xs*1+loss g xs*3)≤𝓝 (3*(bend g xs+loss g xs)) by rw [show 3*bend g xs*1+loss g xs*3=3*(bend g xs+loss g xs) by ring])
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [(exact_stack_hessian (A:=3*m+1) (by omega) hl g xs).2.2]
  rw [Complex.ofReal_re,energy_as_curvature (by omega) hl];ring
#print axioms curvature_density
end LQG.Continuum.BoostJet
