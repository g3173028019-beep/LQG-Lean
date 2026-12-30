import LQG.Canonical.ADMHamiltonianJet

/-! Smooth dependence of the true ADM density on a joint parameter-space chart.
Two spatial derivatives are lost, not put in by a differentiating-under-
the-integral hypothesis. This result applies at any positive determinant,
not just the Euclidean basepoint. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike Filter Topology
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
abbrev family := ℝ → Tensor
def joint (n:ℕ∞ω) (g:family) (p:Param) := ∀ i j,ContDiffAt ℝ n (fun z:Param=>g z.1 z.2 i j) p

theorem joint_pd {n:ℕ∞ω} {F:Param→ℝ} {p:Param} (h:ContDiffAt ℝ (n+1) F p) (a:Coord) :
    ContDiffAt ℝ n (fun z:Param=>pd a (fun y=>F (z.1,y)) z.2) p := by
  have h1 : ContDiffAt ℝ 1 F p := h.of_le (by simpa using add_le_add_right (show (0:ℕ∞ω)≤n from bot_le) 1)
  have r : ContDiffAt ℝ n (spacePart F a) p := h.fderiv_right_succ.clm_apply contDiffAt_const
  apply r.congr_of_eventuallyEq
  filter_upwards [h1.eventually (by simp)] with q hq using slice_pd F q.1 q.2 a (hq.differentiableAt (by norm_num))

theorem joint_det {n:ℕ∞ω} {g:family} {p:Param} (h:joint n g p) :
    ContDiffAt ℝ n (fun z:Param=>(g z.1 z.2).det) p := by
  unfold joint at h
  simp only [Matrix.det_fin_three];fun_prop

theorem joint_inv {n:ℕ∞ω} {g:family} {p:Param} (h:joint n g p) (hd:(g p.1 p.2).det≠0) (i j:Coord) :
    ContDiffAt ℝ n (fun z:Param=>(g z.1 z.2)⁻¹ i j) p := by
  have A : ContDiffAt ℝ n (fun z:Param=>(g z.1 z.2).adjugate i j) p := by
    unfold joint at h
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
  simpa [Matrix.inv_def,Ring.inverse_eq_inv] using ((joint_det h).inv hd).mul A

theorem joint_chris {g:family} {p:Param} (h:joint 3 g p) (hd:(g p.1 p.2).det≠0) (i j k:Coord) :
    ContDiffAt ℝ 2 (fun z:Param=>Vendor.Lightlike.christoffel (g z.1) i j k z.2) p := by
  have h2:joint 2 g p:=fun a b=>(h a b).of_le (by norm_num)
  have D (a i j:Coord):ContDiffAt ℝ 2 (fun z:Param=>pd a (fun y=>g z.1 y i j) z.2) p := joint_pd (n:=2) (h i j) a
  exact contDiffAt_const.mul (ContDiffAt.sum (fun l _=>(joint_inv h2 hd i l).mul (((D j l k).add (D k l j)).sub (D l j k))))

theorem joint_Riemann {g:family} {p:Param} (h:joint 3 g p) (hd:(g p.1 p.2).det≠0) (r j a b:Coord) :
    ContDiffAt ℝ 1 (fun z:Param=>Vendor.Lightlike.riemann (g z.1) r j a b z.2) p := by
  let c := joint_chris h hd
  have c1 (i j k:Coord):ContDiffAt ℝ 1 (fun z:Param=>Vendor.Lightlike.christoffel (g z.1) i j k z.2) p:=(c i j k).of_le (by norm_num)
  have d (i j k a:Coord): ContDiffAt ℝ 1 (fun z:Param=>pd a (Vendor.Lightlike.christoffel (g z.1) i j k) z.2) p :=
    joint_pd (n:=1) (c i j k) a
  exact ((d r b j a).sub (d r a j b)).add (ContDiffAt.sum (fun l _=>
     ((c1 r a l).mul (c1 l b j)).sub ((c1 r b l).mul (c1 l a j))))

theorem joint_density {g P:family} {p:Param} (hg:joint 3 g p) (hp:joint 1 P p) (hd:0<(g p.1 p.2).det) :
    ContDiffAt ℝ 1 (fun z:Param=>H (g z.1) (P z.1) z.2) p := by
  have g1:joint 1 g p:=fun a b=>(hg a b).of_le (by norm_num)
  have inv:=joint_inv g1 hd.ne'
  have R:ContDiffAt ℝ 1 (fun z:Param=>Vendor.Lightlike.scalarCurvature (g z.1) z.2) p :=
    ContDiffAt.sum (fun i _=>ContDiffAt.sum (fun j _=>(inv i j).mul
      (ContDiffAt.sum (fun r _=>joint_Riemann hg hd.ne' r i r j))))
  have vol:ContDiffAt ℝ 1 (fun z:Param=>Real.sqrt (g z.1 z.2).det) p:=(joint_det g1).sqrt hd.ne'
  have mulreg {a b:family} (ha:joint 1 a p) (hb:joint 1 b p):joint 1 (fun t x=>a t x*b t x) p := by
    intro i j; simp only [Matrix.mul_apply];exact ContDiffAt.sum (fun k _=>(ha i k).mul (hb k j))
  have tr {a:family} (ha:joint 1 a p):ContDiffAt ℝ 1 (fun z:Param=>(a z.1 z.2).trace) p :=
    ContDiffAt.sum (fun i _=>ha i i)
  let gp:=mulreg g1 hp
  let gpgp:=mulreg (mulreg gp g1) hp
  have c : ContDiffAt ℝ 1 (fun _:Param=>1/((3:ℝ)-1)) p:=contDiffAt_const
  have K:=((tr gpgp).sub (c.mul ((tr gp).pow 2))).div vol (Real.sqrt_pos.2 hd).ne'
  exact K.sub (vol.mul R)

#print axioms joint_density
end
end LQG.Canonical.ADMVariation
