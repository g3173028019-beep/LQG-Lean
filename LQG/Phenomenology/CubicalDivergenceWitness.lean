import LQG.Phenomenology.CubicalRotatedFlux

/-! # A test of the full z-smeared divergence at fixed graph regulator
The other two links sit at the group identity: Ad_1−1 kills their
rotated-flux contribution, while vertex conjugation fixes them. On the
third link the z Gauss piece itself is zero. Thus no relative
normalization can cancel the surviving rotated-flux derivative.
This is the unprojected finite-spin, nonzero-regulator ordering of
2609.20703v1 (50), not a statement about removal of the regulator.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.SpinAxis LQG.Kinematics.Graph.SpinDiff
open LQG.SpinFoam.Edge (highest)
open Matrix Finset
noncomputable section

def cartanAct (u:SU2) (t:ℝ):SU2:=spinTurn t*u*(spinTurn t)⁻¹

theorem cartan_first_stays (u:SU2) (t:ℝ):(cartanAct u t).val 0 0=u.val 0 0:=by
  let a:=spinA zAxis t
  have hz:spinB zAxis t=0:=by apply Complex.ext <;> simp [spinB,zAxis]
  have hu:a*star a=1:=by
    have h:=norm_pair zAxis t;rw [hz,Complex.normSq_zero,add_zero] at h
    rw [Complex.star_def,Complex.mul_conj];exact_mod_cast h
  have ht:(spinTurn t).val=!![a,0;0,star a]:=by
    change pairMat (spinA zAxis t) (spinB zAxis t)=_;simp [hz,pairMat,a]
  change ((spinTurn t).val*u.val*(spinTurn t).valᴴ) 0 0=_
  rw [ht];simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  change a*u.val 0 0*star a=u.val 0 0
  calc _=u.val 0 0*(a*star a):=by ring
       _=_:=by rw [hu,mul_one]

abbrev Triple:=Fin 3→SU2
def testTriple (h:SU2):Triple:=![1,1,h]
def rawThree (nx ny nz:ℕ) (Fx Fy:SU2) (v:Triple):ℂ:=
  cubic nx ny nz Fx Fy (v 0) (v 1) (v 2)
def gaussZ (S:Triple→ℂ) (v:Triple):ℂ:=
  deriv (fun t:ℝ=>S (fun i=>cartanAct (v i) t)) 0
def leafFlux (S:Triple→ℂ) (v:Triple) (i:Fin 3) (F:SU2):ℂ:=
  deriv (fun t:ℝ=>S (Function.update v i (addFluxCurve F (v i) t))) 0
def remainderZ (S:Triple→ℂ) (v:Triple):ℂ:=
  ∑i,(leafFlux S v i (v i)-leafFlux S v i 1)
def fullZ (c:ℂ) (S:Triple→ℂ) (v:Triple):=gaussZ S v+c*remainderZ S v

theorem gaussZ_witness (nx ny nz:ℕ) (Fx Fy h:SU2):
    gaussZ (rawThree nx ny nz Fx Fy) (testTriple h)=0:=by
  have ht (t:ℝ):rawThree nx ny nz Fx Fy (fun i=>cartanAct (testTriple h i) t)=(h.val 0 0)^nz:=by
    change cubic nx ny nz Fx Fy (cartanAct 1 t) (cartanAct 1 t) (cartanAct h t)=_
    have ha:cartanAct 1 t=1:=by simp [cartanAct]
    rw [ha,spectator_identity,cartan_first_stays]
  unfold gaussZ;simp_rw [ht];simp

theorem final_leaf (nx ny nz:ℕ) (Fx Fy F h:SU2):
    leafFlux (rawThree nx ny nz Fx Fy) (testTriple h) 2 F=
        deriv (fun t=>D nz (addFluxCurve F h t) 0 0) 0:=by
  unfold leafFlux rawThree
  have hh (t:ℝ):cubic nx ny nz Fx Fy
      (Function.update (testTriple h) (2:Fin 3) (addFluxCurve F h t) 0)
      (Function.update (testTriple h) (2:Fin 3) (addFluxCurve F h t) 1)
      (Function.update (testTriple h) (2:Fin 3) (addFluxCurve F h t) 2)=D nz (addFluxCurve F h t) 0 0:=by
    simp [Function.update,testTriple,cubic,aligned,highest]
  simp only [show testTriple h 2=h by rfl];simp_rw [hh]

theorem exact_unprojected_divergence (nx ny:ℕ) {nz:ℕ} (hn:0<nz) (Fx Fy:SU2) {c:ℂ} (hc:c≠0):
    fullZ c (rawThree nx ny nz Fx Fy) (testTriple link)=
      c*((nz:ℂ)*(3/5:ℂ)^(nz-1)*(-(96/125:ℂ)*Complex.I)) ∧
    fullZ c (rawThree nx ny nz Fx Fy) (testTriple link)≠0:=by
  obtain ⟨hval,hnon⟩:=finite_flux_obstruction hn
  have hz:remainderZ (rawThree nx ny nz Fx Fy) (testTriple link)=
    (nz:ℂ)*(3/5:ℂ)^(nz-1)*(-(96/125:ℂ)*Complex.I):=by
    unfold remainderZ;rw [Fin.sum_univ_three]
    simp only [show testTriple link (0:Fin 3)=1 by rfl,show testTriple link (1:Fin 3)=1 by rfl,show testTriple link (2:Fin 3)=link by rfl]
    simp only [sub_self,zero_add];rw [final_leaf,final_leaf];exact hval
  rw [fullZ,gaussZ_witness,zero_add,hz]
  exact ⟨rfl,mul_ne_zero hc (hval ▸ sub_ne_zero.mpr hnon)⟩

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.exact_unprojected_divergence
