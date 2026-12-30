import LQG.Continuum.HanPointwiseReality
/-! Lorentzian time reflection before summing spins: reversing any actual
CP¹ kernel gives its Hermitian adjoint, including its Immirzi phase. A
time-oriented square splits exactly into one matrix at each time layer. -/
noncomputable section
open Matrix Complex Finset
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar BoostJet BoostRadial LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.Edge LQG.SpinFoam.LightlikePort LQG.Kinematics.Graph
theorem flip_boost (g r:ℝ)(n:ℕ):boostMatrix g (-r) n=(boostMatrix g r n)ᴴ:=by
  ext i j;by_cases e:i=j
  · subst j;simp [boostMatrix,opposite_boost,Complex.star_def]
  · simp [boostMatrix,Matrix.diagonal_apply,e,Ne.symm e]
theorem reverse_phi (g:ℝ)(n:ℕ)(G:Frame):phi g n G⁻¹=(phi g n G)ᴴ:=by
  obtain ⟨u,v,r,H⟩:=exists_cartan G
  rw [cartan_bridge] at H
  let s:=r/2
  have K:G=embed u*cartanFrame (2*s)*embed v:=by simpa only [show 2*s=r by dsimp [s];ring] using H
  have I:G⁻¹=embed v⁻¹*cartanFrame (2*(-s))*embed u⁻¹:=by
    rw [K,_root_.mul_inv_rev,_root_.mul_inv_rev,←map_inv SL2C.ofSU2,←map_inv SL2C.ofSU2,cartan_inv,show -(2*s)=2*(-s) by ring,mul_assoc]
  rw [oriented_kak _ _ _ _ _ _ I,oriented_kak _ _ _ _ _ _ K,flip_boost,D_inv,D_inv];simp [Matrix.mul_assoc]
variable {S:Type*}[AddCommGroup S]
abbrev pairV (S:Type*):=S×ZMod 2
def spacetime (D:Fin 3→S):Axis→pairV S:=Fin.lastCases (0,1) (fun j=>(D j,0))
def tx (j:Fin 3):Plane:=![2,4,5] j
theorem tx_axes (j:Fin 3):firstAxis (tx j)=j.castSucc ∧ secondAxis (tx j)=3:=by fin_cases j <;> decide
abbrev Layer (S:Type*):=S→CubeStar.Config
def pairField (X Y:Layer S):CubeStar.Field (pairV S):=fun p=>if p.2=0 then X p.1 else Y p.1
def matAt (g:ℝ)(n:ℕ)(x:CubeStar.Config)(a b:Half):MSpin n:=phi g n ((pin x a)⁻¹*pin x b)
theorem mat_reverse (g:ℝ)(n:ℕ)(x:CubeStar.Config)(a b:Half):matAt g n x b a=(matAt g n x a b)ᴴ:=by
  rw [matAt,matAt,←reverse_phi];simp
def side (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(b:Bool)(X:Layer S):MSpin n:=
 matAt g n (X a) (half 3 b) (half j.castSucc false)*matAt g n (X (a+D j)) (half j.castSucc true) (half 3 b)
theorem pure_factor {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(g:ℝ)(n:ℕ)(v:V)(d:Plane)(k:Fin 4)(Z:CubeStar.Field V):
 spinFactor δ g n v d (pinned Z) 1 k=matAt g n (Z (v+siteStep δ d k)) (CubeStar.corner d k).1 (CubeStar.corner d k).2:=by
  rw [spinFactor,brot_unit,D_one,Matrix.mul_one];rfl
theorem time_corner (j:Fin 3):CubeStar.corner (tx j)=![(half 3 false, half j.castSucc false),(half j.castSucc true,half 3 false),
  (half 3 true,half j.castSucc true),(half j.castSucc false,half 3 true)]:=by
  simp only [CubeStar.corner,(tx_axes j).1,(tx_axes j).2]
theorem time_shift (D:Fin 3→S)(j:Fin 3):siteStep (spacetime D) (tx j)=![(0,0),(D j,0),(D j,1),(0,1)]:=by
  have q:spacetime D (3:Axis)=(0,1):=rfl
  have i:spacetime D j.castSucc=(D j,0):=Fin.lastCases_castSucc ..
  rw [siteStep,(tx_axes j).1,(tx_axes j).2,q,i];simp only [Prod.mk_add_mk,add_zero,zero_add];rfl
def layer (Z:CubeStar.Field (pairV S))(t:ZMod 2):Layer S:=fun a=>Z (a,t)
theorem split_time_square [Fintype S] (D:Fin 3→S)(g:ℝ)(n:ℕ)(j:Fin 3)(a:S)(t:ZMod 2)(Z:CubeStar.Field (pairV S)):
 readSpin (spacetime D) (a,t) (tx j) n g (pinned Z) 1=
 ((side D g n j a false (layer Z t))*(side D g n j a true (layer Z (t+1)))ᴴ).trace/((n:ℂ)+1):=by
  simp only [readSpin,ringWord,pure_factor,time_corner,time_shift,show (3:Fin 4)=(2:Fin 3).succ by rfl,show (2:Fin 4)=(1:Fin 3).succ by rfl,show (2:Fin 3)=(1:Fin 2).succ by rfl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
     Matrix.head_cons,Prod.mk_add_mk,add_zero,side,layer,Matrix.conjTranspose_mul]
  simp only [←mat_reverse,Matrix.mul_assoc]
#print axioms reverse_phi
#print axioms split_time_square
end LQG.Continuum.HanReflect
