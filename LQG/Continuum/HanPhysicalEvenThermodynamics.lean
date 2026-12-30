import LQG.Continuum.HanSignedEvenBulkPressure
import LQG.Continuum.HanEvenSpectralLyapunov
/-! Existence of the true signed thermodynamic pressure along even
periods for each sufficiently large cap; no aspect ratio restriction.
This fixes the bulk counterterm on this directed family; it does not
prove convergence of the subextensive renormalized physical box. -/
noncomputable section
open Filter Real MeasureTheory Set Finset
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def logDensity (a b c d m:ℕ)(t g:ℝ):ℝ:=log (rectangle a b c d m t g)/(vbox a b c d:ℝ)
def evenPressure (m:ℕ)(t g:ℝ):ℝ:=⨅n:ℕ,logDensity n n n n m t g
theorem box_cells_pos (a b c d:ℕ):0<vbox a b c d:=by simp [vbox,period]
theorem density_cycle (a b c d m:ℕ)(t g:ℝ):logDensity a b c d m t g=logDensity b c d a m t g:=by
  have sz:vbox a b c d=vbox b c d a:=by unfold vbox;ring
  rw [logDensity,logDensity,rectangle_cycle a b c d,sz]
private theorem shrink_four (f:ℕ→ℕ→ℕ→ℕ→ℝ)
 (cycle:∀a b c d,f a b c d=f b c d a)(last:∀a b c,Antitone (f a b c))
 {a b c d A B C D:ℕ}(aA:a ≤ A)(bB:b ≤ B)(cC:c ≤ C)(dD:d ≤ D):
 f A B C D ≤ f a b c d:=calc
 _=f B C D A:=cycle ..
 _ ≤ f B C D a:=last _ _ _ aA
 _=f C D a B:=cycle ..
 _ ≤ f C D a b:=last _ _ _ bB
 _=f D a b C:=cycle ..
 _ ≤ f D a b c:=last _ _ _ cC
 _=f a b c D:=cycle ..
 _ ≤ _:=last _ _ _ dD
theorem density_order {t:ℝ}(ht:t∈band)(g:ℝ){m:ℕ}(hm : 1 ≤ m)
 (pos:∀a b c d,0<rectangle a b c d m t g){a b c d A B C D:ℕ}
 (ha:a ≤ A)(hb:b ≤ B)(hc:c ≤ C)(hd:d ≤ D):logDensity A B C D m t g ≤ logDensity a b c d m t g:=by
  apply shrink_four (fun a b c d=>logDensity a b c d m t g) (fun a b c d=>density_cycle ..) _ ha hb hc hd
  intro a b c j k jk
  let Z:=fun n=>rectangle a b c n m t g
  have S:=physical_even_clock_order (axes a b c) (by omega:3 ≤ 3*m+1) (band_switch ht).1 g jk
  change Z k^(period j) ≤ Z j^(period k) at S
  have L:=Real.log_le_log (pow_pos (pos a b c k) _) S
  rw [log_pow,log_pow] at L
  unfold logDensity
  have j0:0<(vbox a b c j:ℝ):=by exact_mod_cast box_cells_pos a b c j
  have k0:0<(vbox a b c k:ℝ):=by exact_mod_cast box_cells_pos a b c k
  apply (div_le_div_iff₀ k0 j0).mpr
  have co:0 ≤ ((period a*period b*period c:ℕ):ℝ):=Nat.cast_nonneg _
  have M:=mul_le_mul_of_nonneg_left L co
  simp only [vbox,Nat.cast_mul] at *
  dsimp only [Z] at M
  linarith only [M]
theorem signed_pressure_exists {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 ∀ᶠm:ℕ in atTop,(∀a b c d,evenPressure m t g ≤ logDensity a b c d m t g) ∧
 ∀(a b c d:ℕ→ℕ),Tendsto a atTop atTop→Tendsto b atTop atTop→Tendsto c atTop atTop→Tendsto d atTop atTop→
 Tendsto (fun n=>logDensity (a n) (b n) (c n) (d n) m t g) atTop (𝓝 (evenPressure m t g)):=by
  filter_upwards [uniform_even_signed_bulk ht nt g (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m H hm
  have P(a b c d:ℕ):0<rectangle a b c d m t g:=(H a b c d).1
  let f:=fun a b c d=>logDensity a b c d m t g
  have M:=@density_order t ht _ _ hm P
  have anti:Antitone (fun n=>f n n n n):=fun _ _ jk=>M jk jk jk jk
  have floor(n:ℕ):-(m:ℝ) ≤ f n n n n:=by
    change _ ≤ log _/(vbox n n n n:ℝ)
    apply (le_div_iff₀ (by exact_mod_cast box_cells_pos n n n n)).mpr
    have l:=(abs_le.mp (H n n n n).2).1
    linarith only [l]
  have bound:BddBelow (range fun n=>f n n n n):=⟨-(m:ℝ),forall_mem_range.mpr floor⟩
  have C:Tendsto (fun n=>f n n n n) atTop (𝓝 (evenPressure m t g)):=tendsto_atTop_ciInf anti bound
  have B(a b c d):evenPressure m t g ≤ f a b c d:=by
    let n:=max (max a b) (max c d)
    refine (ciInf_le bound n).trans (M ?_ ?_ ?_ ?_) <;> dsimp [n] <;>omega
  refine ⟨B,?_⟩;intro a b c d A E K L
  let u:=fun n=>min (min (a n) (b n)) (min (c n) (d n))
  have U:Tendsto u atTop atTop:=by
    rw [tendsto_atTop];intro j
    filter_upwards [A.eventually_ge_atTop j,E.eventually_ge_atTop j,K.eventually_ge_atTop j,L.eventually_ge_atTop j] with n h h' e e'
    dsimp [u];omega
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (C.comp U) (fun n=>B ..) (fun n=>by apply M <;>dsimp [u] <;>omega)
#print axioms density_order
#print axioms signed_pressure_exists
end LQG.Continuum.HanBulk

