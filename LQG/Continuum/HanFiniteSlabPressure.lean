import LQG.Continuum.HanRawPhysicalBox
import LQG.Continuum.HanPhysicalPositiveEdge
/-! One thermodynamic limit that follows from the signed microscopic
network: time grows at fixed spatial volume. This is a slab pressure,
not Han's isotropic four-dimensional pressure in Eq.(29). Keeping the
subleading positive multiplicity gives a genuine subextensive residue. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
private theorem column_limit (z:ℕ→ℝ)(v:ℕ)(vp:0<v){R d:ℝ}(rp:0<R)(dp:0<d)
 (Z:Tendsto (fun n:ℕ=>z n/R^(n+1)) atTop (𝓝 d)):
 (∀ᶠn:ℕ in atTop,0<z n) ∧
 Tendsto (fun n:ℕ=>log (z n)/((v:ℝ)*(n+1))) atTop (𝓝 (log R/(v:ℝ))) ∧
 Tendsto (fun n:ℕ=>compensated (log R/(v:ℝ)) (v*(n+1)) (z n)) atTop (𝓝 d):=by
  have vr:0<(v:ℝ):=by exact_mod_cast vp
  have zz:∀ᶠn:ℕ in atTop,0<z n:=by
    filter_upwards [Z.eventually_const_lt dp] with n h
    exact (div_pos_iff_of_pos_right (pow_pos rp _)).mp h
  have u:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have V:=u.const_mul_atTop vr
  have logZ:=((Real.continuousAt_log dp.ne').tendsto.comp Z).div_atTop V
  have s:Tendsto (fun n:ℕ=>log (z n/R^(n+1))/((v:ℝ)*((n:ℝ)+1))+log R/(v:ℝ)) atTop (𝓝 (log R/(v:ℝ))):=by simpa using logZ.add_const (log R/(v:ℝ))
  refine ⟨zz,s.congr' ?_,Z.congr ?_⟩
  · filter_upwards [zz] with n nz
    rw [log_div nz.ne' (pow_pos rp _).ne',Real.log_pow];push_cast
    field_simp [vr.ne',show (n:ℝ)+1≠0 from by positivity];ring
  · intro n;unfold compensated
    have arg:-(log R/(v:ℝ))*((v*(n+1):ℕ):ℝ)= -((n+1:ℕ):ℝ)*log R:=by push_cast;field_simp [vr.ne']
    rw [arg,neg_mul,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log rp];ring
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem signed_slab_pressure {t:ℝ}(ht:t∈band)(nt:CenterResidue.eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∀ᶠm:ℕ in atTop,∀hm:1 ≤ m,aligned t m→∃R:ℝ,0<R ∧ ∃d:ℕ,0<d ∧
 let z:=fun n:ℕ=>(partitionAt D (3*m+1) (t^3/4) g (n+1) (by omega)).re
 let v:=Fintype.card S
 (∀ᶠn:ℕ in atTop,0<z n) ∧
 Tendsto (fun n:ℕ=>log (z n)/((v:ℝ)*(n+1))) atTop (𝓝 (log R/(v:ℝ))) ∧
 Tendsto (fun n:ℕ=>compensated (log R/(v:ℝ)) (v*(n+1)) (z n)) atTop (𝓝 (d:ℝ)):=by
  filter_upwards [positive_thermal_edge ht nt D g] with m H;intro hm al
  obtain ⟨R,rp,d,dp,Z⟩:=H hm al
  refine ⟨R,rp,d,dp,column_limit _ _ Fintype.card_pos rp (by exact_mod_cast dp) Z⟩
#print axioms signed_slab_pressure
end LQG.Continuum.HanBulk
