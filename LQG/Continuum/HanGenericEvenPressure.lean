import LQG.Continuum.HanAllFugacityStretch
/-! Away from the provable condensation band, no large-m estimates
are used. At a fixed cap the 2⁴ seed either vanishes, annihilating
every even torus, or yields a finite pressure along every aspect ratio.
This criterion also applies at the exactly balanced fugacity. -/
noncomputable section
open Filter Finset Set Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def HasPressure (m:ℕ)(t g:ℝ):Prop:=
 (∀a b c d,evenPressure m t g ≤ logDensity a b c d m t g) ∧
 ∀(a b c d:ℕ→ℕ),Tendsto a atTop atTop→Tendsto b atTop atTop→Tendsto c atTop atTop→Tendsto d atTop atTop→
 Tendsto (fun n=>logDensity (a n) (b n) (c n) (d n) m t g) atTop (𝓝 (evenPressure m t g))
theorem zero_all_boxes {m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(z:rectangle 0 0 0 0 m t g=0):
 ∀a b c d,rectangle a b c d m t g=0:=by
  have kill(a b c d:ℕ)(seed:rectangle a b c 0 m t g=0):rectangle a b c d m t g=0:=by
    have X:=physical_even_clock_order (axes a b c) (by omega:3 ≤ 3*m+1) (by positivity:0<t^3/4) g (Nat.zero_le d)
    change (rectangle a b c d m t g)^2 ≤ (rectangle a b c 0 m t g)^(period d) at X
    rw [seed,zero_pow (show period d≠0 by unfold period;omega)] at X
    nlinarith [sq_nonneg (rectangle a b c d m t g)]
  have cyc(a b c d:ℕ)(h:rectangle a b c d m t g=0):rectangle b c d a m t g=0:=(rectangle_cycle a b c d m t g).symm.trans h
  intro a b c d
  exact kill a b c d (cyc _ _ _ _ (kill 0 a b c (cyc _ _ _ _ (kill 0 0 a b (cyc _ _ _ _ (kill 0 0 0 a z))))))
private theorem generic_clock_order {m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)
 (pos:∀a b c d,0<rectangle a b c d m t g)(a b c:ℕ):
 Antitone (fun d=>logDensity a b c d m t g):=by
  intro n k nk
  let L:=fun d=>log (rectangle a b c d m t g)
  let V:ℕ:=sliceCells a b c
  have M:=physical_even_clock_order (axes a b c) (by omega:3 ≤ 3*m+1) (by positivity:0<t^3/4) g nk
  change (rectangle a b c k m t g)^(period n) ≤ (rectangle a b c n m t g)^(period k) at M
  have E:=Real.log_le_log (pow_pos (pos a b c k) _) M
  rw [log_pow,log_pow] at E
  change (period n:ℝ)*L k ≤ (period k:ℝ)*L n at E
  change L k/((V*period k:ℕ):ℝ) ≤ L n/((V*period n:ℕ):ℝ)
  have nn:0<((V*period n:ℕ):ℝ):=by exact_mod_cast box_cells_pos a b c n
  have kn:0<((V*period k:ℕ):ℝ):=by exact_mod_cast box_cells_pos a b c k
  apply (div_le_div_iff₀ kn nn).mpr
  simp only [Nat.cast_mul];linarith only [mul_le_mul_of_nonneg_left E (Nat.cast_nonneg (α:=ℝ) V)]
theorem generic_pressure {m:ℕ}(hm : 1 ≤ m){t:ℝ}(tp:0<t)(g:ℝ)(z:0<rectangle 0 0 0 0 m t g):HasPressure m t g:=by
  obtain ⟨u,up,fl⟩:=universal_floor hm tp g z
  let f:=fun a b c d=>logDensity a b c d m t g
  have P(a b c d):0<rectangle a b c d m t g:=(pow_pos up _).trans_le (fl a b c d)
  have last:=generic_clock_order hm tp g P
  have M {a b c d A B C D:ℕ}(aA:a ≤ A)(bB:b ≤ B)(cC:c ≤ C)(dD:d ≤ D):f A B C D ≤ f a b c d:=calc
    _=f B C D A:=density_cycle ..
    _ ≤ f B C D a:=last _ _ _ aA
    _=f C D a B:=density_cycle ..
    _ ≤ f C D a b:=last _ _ _ bB
    _=f D a b C:=density_cycle ..
    _ ≤ f D a b c:=last _ _ _ cC
    _=f a b c D:=density_cycle ..
    _ ≤ _:=last _ _ _ dD
  have anti:Antitone (fun n=>f n n n n):=fun _ _ h=>M h h h h
  have floor(n:ℕ):log u ≤ f n n n n:=by
    apply (le_div_iff₀ (by exact_mod_cast box_cells_pos n n n n)).mpr
    have e:=log_le_log (pow_pos up _) (fl n n n n)
    rw [log_pow] at e;exact (mul_comm ..).le.trans e
  have bound:BddBelow (Set.range fun n=>f n n n n):=⟨log u,forall_mem_range.mpr floor⟩
  have C:Tendsto (fun n=>f n n n n) atTop (𝓝 (evenPressure m t g)):=tendsto_atTop_ciInf anti bound
  have bot(a b c d):evenPressure m t g ≤ f a b c d:=by
    let n:=max (max a b) (max c d)
    refine (ciInf_le bound n).trans (M ?_ ?_ ?_ ?_) <;>dsimp [n] <;>omega
  refine ⟨bot,?_⟩;intro a b c d h1 h2 h3 h4
  let v:=fun n=>min (min (a n) (b n)) (min (c n) (d n))
  have cv:Tendsto v atTop atTop:=by
    rw [tendsto_atTop];intro k
    filter_upwards [h1.eventually_ge_atTop k,h2.eventually_ge_atTop k,h3.eventually_ge_atTop k,h4.eventually_ge_atTop k] with n A B C D
    dsimp [v];omega
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (C.comp cv) (fun _=>bot ..) (fun _=>by apply M <;>dsimp [v] <;>omega)
#print axioms zero_all_boxes
#print axioms generic_pressure
end LQG.Continuum.HanBulk
