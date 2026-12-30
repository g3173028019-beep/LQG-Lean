import LQG.Phenomenology.HorizonAreaShellRecursion

/-! # Recovering cumulative stationary states from a fixed, *physical* area bin
A pair of smallest-colour punctures has a real 0→1→0 fusion path even at
level one. Its cost h=2u√3 is independent of area and the quantized level.
The successive h-bins have nondecreasing multiplicities; telescoping them
gives a polynomially sharp comparison to the true cumulative stationary count. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

def bandWidth(u:ℝ):ℝ:=2*colorArea u 1
theorem band_pos {u:ℝ}(hu:0<u):0<bandWidth u:=mul_pos (by norm_num) (cArea_pos hu 0)

theorem vacuum_cycle {k:ℕ}(hk:1≤k){u w:ℝ}(hu:0<u)(hw:0≤w)(A:ℝ):
    shellCount k u hu (A-bandWidth u) w 0≤shellCount k u hu A w 0:=by
  have e:=insert_edge_shell (c:=0) (a:=1) (j:=0) (by decide) hk (Nat.zero_le _) (A:=A) hu hw
  have f:=insert_edge_shell (c:=1) (a:=1) (j:=0) (by decide) hk (Nat.zero_le _) (A:=A-colorArea u 1) hu hw
  have r:A-bandWidth u=A-colorArea u 1-colorArea u 1:=by unfold bandWidth;ring
  rw [r];exact f.trans e

theorem tiled_area_bound {k:ℕ}(hk:1≤k){u:ℝ}(hu:0<u)(A:ℝ)(hA:0≤A):
    stateCount k u hu A 0 ≤ (1+A/bandWidth u)*shellCount k u hu A (bandWidth u) 0:=by
  let h:=bandWidth u;have hp:0<h:=band_pos hu
  have monot(n:ℕ):shellCount k u hu (A-n*h) h 0≤shellCount k u hu A h 0:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [Nat.cast_succ,show A-((n:ℝ)+1)*h=(A-n*h)-h by ring];exact (vacuum_cycle hk hu hp.le _).trans ih
  have sum(n:ℕ):stateCount k u hu A 0-stateCount k u hu (A-n*h) 0≤n*shellCount k u hu A h 0:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have H:=monot n;change stateCount k u hu (A-n*h) 0-stateCount k u hu ((A-n*h)-h) 0≤shellCount k u hu A h 0 at H
      rw [Nat.cast_succ,show A-((n:ℝ)+1)*h=(A-n*h)-h by ring,add_mul,one_mul];linarith only [H,ih]
  let F:=⌊A/h⌋₊
  have hlt:A<((F:ℝ)+1)*h:=(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (A/h))
  have E:=sum (F+1);rw [Nat.cast_succ,empty_budget _ hu (sub_neg.mpr hlt),sub_zero] at E
  apply E.trans;apply mul_le_mul_of_nonneg_right _ (shell_nonneg k hu hp.le _ _)
  have hz:(F:ℝ)≤A/h:=Nat.floor_le (div_nonneg hA hp.le);linarith only [hz]

theorem wider_bin {k:ℕ}{u A w W:ℝ}(hu:0<u)(h:w≤W)(c:ℕ):shellCount k u hu A w c≤shellCount k u hu A W c:=by
  unfold shellCount;apply sub_le_sub_left;exact budget_mono k hu c (by linarith)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.tiled_area_bound
