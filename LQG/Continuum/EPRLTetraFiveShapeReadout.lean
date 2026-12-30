import LQG.Continuum.EPRLTetraShapeQuantitative

/-! Five actual normalized face Gram entries and the four true face
areas determine the physical squared-rod first jet. The omitted
sixth Gram entry is forced by actual closure, not an independent
shape hypothesis. This is the intrinsic seam inverse ingredient. -/
namespace LQG.Continuum.EPRLTetraShapeReconstruction
noncomputable section
open Matrix LQG.Geometry.FluxTetrahedron
open scoped Matrix BigOperators
set_option maxHeartbeats 100000

private theorem completeFiveGram (B:Fin 4→Fin 4→ℝ) (hd:∀ i,B i i=0)
    (hs:∀ i j,B i j=B j i) (h01:B 0 1=0) (h02:B 0 2=0) (h03:B 0 3=0)
    (h12:B 1 2=0) (h13:B 1 3=0) (h23:B 2 3=0) : ∀ i j,B i j=0 := by
  have h10:= (hs 1 0).trans h01
  have h20:= (hs 2 0).trans h02
  have h30:= (hs 3 0).trans h03
  have h21:= (hs 2 1).trans h12
  have h31:= (hs 3 1).trans h13
  have h32:= (hs 3 2).trans h23
  intro i j
  fin_cases i <;> fin_cases j <;> (first | assumption | exact hd _)

variable (u v w du dv dw:V)
def shapePair (i:Fin 5) : Fin 4×Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3)] i

theorem five_shape_area_kernel (h:jac u v w≠0)
    (ha:∀ i,deriv (A u v w du dv dw i) 0=0)
    (hs:∀ i:Fin 5,deriv (S u v w du dv dw (shapePair i).1 (shapePair i).2) 0=0) :
    ∀ k,deriv (E u v w du dv dw k) 0=0 := by
  let g:=G u v w du dv dw
  have hp (i:Fin 4):0<g i i 0 := by change 0<G u v w du dv dw i i 0;rw [G_zero];exact fluxGram_diagonal_pos u v w h i
  have hd (i:Fin 4):deriv (g i i) 0=0:=by
    have hh:=((G_deriv u v w du dv dw i i).sqrt (hp i).ne').deriv
    change deriv (A u v w du dv dw i) 0=_ at hh
    rw [ha i] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hp i)).ne')
  have hrel (i:Fin 4):relativeArea u v w du dv dw i=0:=by
    change deriv (g i i) 0/(2*g i i 0)=0
    rw [hd,zero_div]
  have hderive (i j:Fin 4): deriv (S u v w du dv dw i j) 0=deriv (g i j) 0/Real.sqrt (g i i 0*g j j 0):=by
    rw [(normalized_gram_deriv u v w du dv dw h i j).deriv,hrel i,hrel j]
    simp only [zero_add,zero_mul,sub_zero]
    rfl
  have hzpair (i:Fin 5):deriv (g (shapePair i).1 (shapePair i).2) 0=0:=by
    have hJ:=hs i
    rw [hderive] at hJ
    exact (div_eq_zero_iff.mp hJ).resolve_right (Real.sqrt_pos.2 (mul_pos (hp _) (hp _))).ne'
  have h01:deriv (g 0 1) 0=0:=hzpair 0
  have h02:deriv (g 0 2) 0=0:=hzpair 1
  have h03:deriv (g 0 3) 0=0:=hzpair 2
  have h12:deriv (g 1 2) 0=0:=hzpair 3
  have h13:deriv (g 1 3) 0=0:=hzpair 4
  have hsym (i j:Fin 4):g i j=g j i:=by
    funext t
    change fluxGram (u+t•du) (v+t•dv) (w+t•dw) i j=fluxGram _ _ _ j i
    unfold fluxGram
    exact dotProduct_comm _ _
  have hRow : ∑ j:Fin 4,deriv (g 2 j) 0=0 := by
    have hD:HasDerivAt (fun t=>∑ j:Fin 4,g 2 j t) (∑ j:Fin 4,deriv (g 2 j) 0) 0 :=
      HasDerivAt.fun_sum (fun j _=>G_deriv u v w du dv dw 2 j)
    have hZ:(fun t=>∑ j:Fin 4,g 2 j t)=fun _:ℝ=>0:=by
      funext t;exact fluxGram_row _ _ _ 2
    rw [hZ] at hD
    simpa using hD.deriv.symm
  have h23:deriv (g 2 3) 0=0:=by
    rw [Fin.sum_univ_four,hsym 2 0,hsym 2 1,h02,h12,hd 2] at hRow
    simpa using hRow
  let B:Fin 4→Fin 4→ℝ:=fun i j=>deriv (g i j) 0
  have hDiag : ∀ i,B i i=0:=hd
  have b01:B 0 1=0:=h01
  have b02:B 0 2=0:=h02
  have b03:B 0 3=0:=h03
  have b12:B 1 2=0:=h12
  have b13:B 1 3=0:=h13
  have b23:B 2 3=0:=h23
  have bSym(i j:Fin 4):B i j=B j i:=congrArg (fun f:ℝ→ℝ=>deriv f 0) (hsym i j)
  have bAll := completeFiveGram B hDiag bSym b01 b02 b03 b12 b13 b23
  have hAll(i j:Fin 4):deriv (g i j) 0=0:=bAll i j
  exact actual_area_shape_fixed_rods u v w du dv dw h (fun i j=>by rw [hderive,hAll,zero_div]) ⟨0,ha 0⟩

#print axioms five_shape_area_kernel
end
end LQG.Continuum.EPRLTetraShapeReconstruction
