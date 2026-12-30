import LQG.Continuum.SheetCost
/-! A separating barrier for genuine SU(2) link-field paths on a finite
four-torus. A path that changes the measured center flux in an xy slice
must have a half-trace-zero face somewhere; its entire bare zero-boost
microscopic weight is then exponentially suppressed in the Casimir cap.
No Haar probability, tunnelling rate, or confinement claim. -/
noncomputable section
open Real Filter Set
open scoped BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue HanFace Transfer

abbrev Assignment (l:ℕ):=Lattice l→Dir→SU2
def evaluate {l:ℕ} (U:Assignment l) (x:Lattice l) (i j:Dir) : SU2:=
  square (U x i) (U (next x i) j) (U x j) (U (next x j) i)
def planes : Fin 6→Dir×Dir:=![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def surfaceFlux {l:ℕ} (U:Assignment l) (z w:Cycle l):ZMod 2 :=
  ∑ x:Cycle l,∑y:Cycle l,(bitCount (negative (evaluate U (site x y z w) 0 1)):ZMod 2)
def allWeight {l:ℕ} (U:Assignment l) (t:ℝ) (m:ℕ) :=
  ∏ p:Lattice l × Fin 6,physical t m (evaluate U p.1 (planes p.2).1 (planes p.2).2)

theorem bounded_face {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1  ≤  m) (g:SU2):|physical t m g| ≤ 1 :=by
  obtain ⟨h,u,-,-,rfl⟩:=exists_conj_torusExp_Icc g
  unfold physical height;rw [su2HalfTr_conj,su2HalfTr_torusExp,face_as_mean]
  have hl:0<t^3/4:=(band_switch ht).1
  have hA:3  ≤  3*m+1:=by omega
  apply (abs_mean hA hl _).trans
  rw [←mean_const hA hl 1]
  apply mean_mono_on hA hl
  intro n _
  have hn:=single_packet_abs n false u
  exact (hn.trans (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one u)))

theorem barrier_face {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1  ≤  m) {g:SU2} (hz:su2HalfTr g=0) :
    |physical t m g| ≤ momentBound*rate^m :=by
  have hr:0  ≤  rate:=by norm_num [rate,tilt]
  simpa [physical,hz,orient,damping,Real.cos_pi_div_two,max_eq_right hr] using global_envelope hm ht false (Real.pi/2)

theorem product_barrier {l:ℕ} (U:Assignment l) {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1  ≤  m)
    (p:Lattice l × Fin 6) (hz:su2HalfTr (evaluate U p.1 (planes p.2).1 (planes p.2).2)=0):
    |allWeight U t m|  ≤  momentBound*rate^m :=by
  classical
  let f:=fun q:Lattice l × Fin 6=>physical t m (evaluate U q.1 (planes q.2).1 (planes q.2).2)
  change |∏ q,f q| ≤ _
  rw [Finset.abs_prod,←Finset.mul_prod_erase Finset.univ (fun q=>|f q|) (Finset.mem_univ p)]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
     (fun _ _=>abs_nonneg _) (fun _ _=>bounded_face ht hm _))) (barrier_face ht hm hz)

private theorem changes_side {a b:SU2} (h:negative a≠negative b) :
    (su2HalfTr a ≤ 0 ∧ 0 ≤ su2HalfTr b) ∨ (su2HalfTr b ≤ 0 ∧ 0 ≤ su2HalfTr a) :=by
  by_cases ha:su2HalfTr a<0 <;> by_cases hb:su2HalfTr b<0 <;> simp [negative,ha,hb] at h
  · exact Or.inl ⟨ha.le,le_of_not_gt hb⟩
  · exact Or.inr ⟨hb.le,le_of_not_gt ha⟩

theorem path_barrier {l:ℕ} (U:ℝ→Assignment l) (hU:∀x i,Continuous (fun s=>U s x i))
    (z w:Cycle l) (h:surfaceFlux (U 0) z w≠surfaceFlux (U 1) z w) :
    ∃ s∈Icc (0:ℝ) 1,∃ x y:Cycle l,
      su2HalfTr (evaluate (U s) (site x y z w) 0 1)=0 ∧
      ∀ t∈band,∀ m:ℕ,1  ≤  m→|allWeight (U s) t m| ≤ momentBound*rate^m :=by
  have hd:∃ x y:Cycle l,negative (evaluate (U 0) (site x y z w) 0 1)≠
      negative (evaluate (U 1) (site x y z w) 0 1):=by
    by_contra hn;push_neg at hn
    apply h;unfold surfaceFlux;simp_rw [hn]
  obtain ⟨x,y,hxy⟩:=hd
  let a:=site x y z w
  let f:=fun s:ℝ=>su2HalfTr (evaluate (U s) a 0 1)
  have hf:Continuous f:=by
    apply continuous_su2HalfTr.comp
    exact ((hU a 0).mul (hU (next a 0) 1)).mul (((hU a 1).mul (hU (next a 1) 0)).inv)
  have across:∃ s∈Icc (0:ℝ) 1,f s=0:=by
    rcases changes_side hxy with hk|hk
    · exact intermediate_value_Icc (by norm_num: (0:ℝ) ≤ 1) hf.continuousOn hk
    · exact intermediate_value_Icc' (by norm_num: (0:ℝ) ≤ 1) hf.continuousOn hk
  obtain ⟨s,hs,hz⟩:=across
  exact ⟨s,hs,x,y,hz,fun t ht m hm=>product_barrier (U s) ht hm (a,0) hz⟩

theorem trivial_flux {l:ℕ} (z w:Cycle l) : surfaceFlux (fun _ _=>1) z w=0:=by
  simp [surfaceFlux,evaluate,square,negative_center,bitCount]
theorem realized_flux {l:ℕ} (z w:Cycle l) : surfaceFlux links z w=1:=odd_flux z w

#print axioms bounded_face
#print axioms product_barrier
#print axioms path_barrier
#print axioms realized_flux
end LQG.Continuum.Sheet
