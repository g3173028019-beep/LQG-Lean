import LQG.SpinFoam.GramAngularLocalization

/-! The second star root is not a choice of principal square root: it
comes from the genuine parity involution of the same SL₂(C) group
solution. Noncollinear timelike normals ensure the two squared roots are
distinct at each noncompact star. -/
namespace LQG.SpinFoam.AngularTriangle
open Complex Matrix GroupHessian Laplace Benchmark
open scoped ComplexConjugate
noncomputable section
def mate(s:ℂˣ):ℂˣ:=Units.mk0 (conj (s:ℂ))⁻¹ (inv_ne_zero ((map_ne_zero _).mpr s.ne_zero))
theorem parity_diagonal(s:ℂˣ):parityFrame (diag s)=diag (mate s):=by
  change adjFrame (diag s)⁻¹=_
  rw [diag_inv];apply Subtype.ext;ext i j;fin_cases i <;>fin_cases j <;>simp [adjFrame,diag,Laplace.diagonal,mate,Matrix.conjTranspose_apply]
theorem parity_compact{G:Frame}(h:CompactFrame G):parityFrame G=G:=by change adjFrame G⁻¹=G;rw [adj_inv',h,inv_inv]
theorem fixed_compact{G:Frame}(h:parityFrame G=G):CompactFrame G:=by
  change adjFrame G⁻¹=G at h;rw [adj_inv'] at h;exact inv_eq_iff_eq_inv.mp h
theorem branches_collide_only_compact(s:ℂˣ)(eq:(s:ℂ)^2=(mate s:ℂ)^2):CompactFrame (diag s):=by
  have h:=congrArg norm eq
  simp only [norm_pow] at h
  have r:‖(s:ℂ)‖=‖(s:ℂ)‖⁻¹:=by simpa [mate] using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have r2:‖(s:ℂ)‖^2=1:=by
    calc
      ‖(s:ℂ)‖^2 = ‖(s:ℂ)‖*‖(s:ℂ)‖ := sq _
      _ = 1 := by nth_rw 2 [r];simp [s.ne_zero]
  have v:(s:ℂ)*conj (s:ℂ)=1:=by rw [Complex.mul_conj'];exact_mod_cast r2
  have inv:(s:ℂ)=(conj (s:ℂ))⁻¹:=eq_inv_of_mul_eq_one_left v
  have m:mate s=s:=Units.ext inv.symm
  exact fixed_compact (by rw [parity_diagonal,m])
def centre(T:Tet→Frame)(a:Tet):Frame:=(T 0)⁻¹*T a
theorem centre_identity(T:Tet→Frame):centre T 0=1:=inv_mul_cancel _
theorem centre_matched{R:Corners}{T:Tet→Frame}(M:Matched R T):Matched R (centre T):=by
  intro a b ne;obtain ⟨s,e⟩:=M a b ne
  refine ⟨s,?_⟩;change (T 0)⁻¹*T b*_=((T 0)⁻¹*T a)*_*_
  rw [mul_assoc, e];group
theorem flip_matched{R:Corners}{T:Tet→Frame}(M:Matched R T)(U:∀a b,CompactFrame (R a b)):Matched R (parityFrame ∘ T):=by
  intro a b ne;obtain ⟨s,e⟩:=M a b ne;refine ⟨mate s,?_⟩
  simpa only [Function.comp_apply,parity_mul',parity_compact (U a b),parity_compact (U b a),parity_diagonal] using congrArg parityFrame e
theorem unit_star_impossible(T:Tet→Frame)(base:T 0=1){i j:Fin 4}(h:0<rapidityGram T i j):¬CompactFrame (T i.succ):=by
  intro cu
  have nt:normalAt (T i.succ)=normalAt 1:=by simpa only [one_mul] using same_time 1 (T i.succ) cu
  have nz:(normalAt 1).2=(0:Spatial):=by simp [normalAt,readNormal,boostGram]
  have A:=covariant_area (T 0) (T i.succ) (T j.succ)
  change 0<triangleGram _ _ _ at h
  rw [←A,base,inv_one,one_mul,one_mul,nt,nz] at h
  simpa [areaSq,eu] using h
theorem star_split{R:Corners}{T:Tet→Frame}(base:T 0=1)(U:∀a b,CompactFrame (R a b)){i j:Fin 4}
    (pos:0<rapidityGram T i j)(s:ℂˣ)(rel:T i.succ*R i.succ 0=R 0 i.succ*diag s):(s:ℂ)^2≠(mate s:ℂ)^2:=by
  intro same
  apply unit_star_impossible T base pos
  have H:T i.succ=R 0 i.succ*diag s*(R i.succ 0)⁻¹:=by rw [←rel];group
  rw [H];exact compact_mul (compact_mul (U _ _) (branches_collide_only_compact s same)) (compact_inv (U _ _))
#print axioms star_split
#print axioms flip_matched
end
end LQG.SpinFoam.AngularTriangle
