import LQG.Continuum.HanOriginalPressureRemainder
import LQG.Continuum.HanBlockedTransferEnergy
/-! In Han's even boxes there are TWO separately nonnegative
finite-size contributions. The extensive vacuum subtraction cannot
cancel a large density of thermally accessible levels. -/
noncomputable section
open Filter Real Finset MeasureTheory
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def sliceCells (a b c:ℕ):ℕ:=period a*period b*period c
structure CylinderLevels (a b c m:ℕ)(t g:ℝ) where
  dim:ℕ
  value:Fin dim→ℝ
  trace:∀(N:ℕ)(h:0<N),partitionAt (axes a b c) (3*m+1) (t^3/4) g N h=((∑i,value i^N:ℝ):ℂ)
theorem nonempty_levels {t:ℝ}(ht:t∈band)(a b c:ℕ)(g:ℝ){m:ℕ}(hm : 1 ≤ m):Nonempty (CylinderLevels a b c m t g):=by
  obtain ⟨d,x,H⟩:=finite_time_spectrum (axes a b c) (by omega:3 ≤ 3*m+1) (band_switch ht).1 g
  exact ⟨⟨d,x,H⟩⟩
variable {a b c m:ℕ}{t g:ℝ}
theorem cylinder_moment (L:CylinderLevels a b c m t g)(n:ℕ):
 rectangle a b c n m t g=∑i,|L.value i|^(period n):=by
  change (partitionAt _ _ _ _ (period n) (by unfold period;omega)).re=_
  rw [L.trace,Complex.ofReal_re]
  simp only [period,pow_mul,sq_abs]
def excited (L:CylinderLevels a b c m t g)(R:ℝ)(N:ℕ):ℝ:=∑i,(|L.value i|/R)^N
theorem scaled_moment (L:CylinderLevels a b c m t g){R:ℝ}(rp:0<R)(n:ℕ):
 rectangle a b c n m t g=R^(period n)*excited L R (period n):=by
  rw [cylinder_moment,excited,mul_sum];apply sum_congr rfl;intro i _
  rw [div_pow];field_simp [rp.ne']
theorem thermal_edges (L:CylinderLevels a b c m t g)(j:Fin L.dim)(max:∀i,|L.value i| ≤ |L.value j|)
 (rp:0 < |L.value j|)(N:ℕ):1 ≤ excited L |L.value j| N ∧ excited L |L.value j| N ≤ L.dim:=by
  let R:=|L.value j|
  constructor
  · calc 1=(|L.value j|/R)^N:=by simp [R,rp.ne']
         _ ≤ _:=single_le_sum (s:=univ) (f:=fun i:Fin L.dim=>(|L.value i|/R)^N) (fun i _=>pow_nonneg (div_nonneg (abs_nonneg _) rp.le) _) (mem_univ j)
  · calc _ ≤ ∑i:Fin L.dim,(1:ℝ):=sum_le_sum (fun i _=>pow_le_one₀ (div_nonneg (abs_nonneg _) rp.le) ((div_le_one rp).mpr (max i)))
         _ = _:=by simp
private theorem no_time_debt {D C:ℝ}(h:∀n:ℕ,(period n:ℝ)*D ≤ C):D ≤ 0:=by
  by_contra! hp
  obtain ⟨n,nn⟩:=exists_nat_gt (C/D)
  have large: C<(n:ℝ)*D:=(div_lt_iff₀ hp).mp nn
  have pp:(n:ℝ) ≤ (period n:ℝ):=by exact_mod_cast (show n ≤ period n by unfold period;omega)
  exact not_lt_of_ge (h n) (large.trans_le (mul_le_mul_of_nonneg_right pp hp.le))
theorem vacuum_excitation_split {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀a b c:ℕ,∀L:CylinderLevels a b c m t g,∃j:Fin L.dim,let R:=|L.value j|
 let Δ:=log R-evenPressure m t g*(sliceCells a b c:ℝ)
 0<R ∧ (∀i,|L.value i| ≤ R) ∧ 0 ≤ Δ ∧ ∀n:ℕ,let N:=period n
 let z:=rawBox (generators a b c n) (3*m+1) (t^3/4) g h
 compensated (physicalPressure m t g h) (vbox a b c n) z=exp ((N:ℝ)*Δ)*excited L R N:=by
  classical
  filter_upwards [signed_pressure_exists ht nt g,uniform_even_signed_bulk ht nt g (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m P S hm
  intro a b c L
  have nz:¬∀i,L.value i=0:=by
    intro z;have H:=(S a b c 0).1
    rw [cylinder_moment L,show period 0=2 by rfl] at H;simp [z] at H
  push Not at nz;obtain ⟨i,iw⟩:=nz
  obtain ⟨j,_,mx⟩:=exists_max_image (univ:Finset (Fin L.dim)) (fun i=>|L.value i|) ⟨i,mem_univ _⟩
  have max(i:Fin L.dim):|L.value i| ≤ |L.value j|:=mx i (mem_univ _)
  let R:=|L.value j|;have rp:0<R:=(abs_pos.mpr iw).trans_le (max i)
  let D:=log R-evenPressure m t g*(sliceCells a b c:ℝ)
  have id(n:ℕ):(vbox a b c n:ℝ)=(sliceCells a b c:ℝ)*(period n:ℝ):=by simp [sliceCells,vbox]
  refine ⟨j,rp,max,?_,?_⟩
  · have le:evenPressure m t g*(sliceCells a b c:ℝ)-log R ≤ 0:=by
      apply no_time_debt (C:=log (L.dim:ℝ));intro n
      have p:evenPressure m t g*(vbox a b c n:ℝ) ≤ log (rectangle a b c n m t g):=
        (le_div_iff₀ (by exact_mod_cast box_cells_pos a b c n)).mp (P.1 a b c n)
      have edge:=thermal_edges L j max rp (period n)
      have qpos:0<excited L R (period n):=zero_lt_one.trans_le edge.1
      have high:=Real.log_le_log qpos edge.2
      rw [id,scaled_moment L rp,log_mul (pow_ne_zero _ rp.ne') qpos.ne',log_pow] at p
      linarith only [p,high]
    linarith only [le]
  · intro n N z
    rw [physicalPressure,←four_card,original_compensated_box _ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g hp,
       four_card,←frame_box_polar _ hm (band_switch ht).1]
    change compensated (evenPressure m t g) (vbox a b c n) (rectangle a b c n m t g)=_
    have zn:R^N=exp ((N:ℝ)*log R):=by rw [exp_natCast_mul,exp_log rp]
    rw [compensated,scaled_moment L rp]
    change exp _*(R^N*excited L R N)=_
    rw [zn,←mul_assoc,←exp_add,id]
    congr 2;dsimp [D,N];ring
#print axioms vacuum_excitation_split
end LQG.Continuum.HanBulk
