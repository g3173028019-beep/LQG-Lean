import LQG.Canonical.ChangingSpinWallKrein
import LQG.Canonical.ChangingSpinWallUpper
import LQG.Canonical.ChangingSpinCavityHilbertData
import LQG.Canonical.ChangingSpinDaughterResolvent
/-! Actual infinite ℓ² realization of the spin-wall deformation. The
s=2 object is the Dirichlet *forward cone*, not the diagonal spectral
measure of an interior vertex in the uncut s=1 tree. Requires Mathlib. -/
namespace LQG.Canonical.ChangingSpinTree.HilbertWall
noncomputable section
open MeasureTheory Filter HilbertCavity
open scoped InnerProductSpace Topology
abbrev Dg (g:ℝ)(s:ℕ):ℂ:=(diagS g s:ℂ)
def center (g:ℝ):ℝ:=(16*diagS g 1-diagS g 2)/15
def adjust (a:ℂ)(u:H):H:=u+((a-1)*u []) •ket []
theorem adjust_apply (a:ℂ)(u:H)(w:Word):
    adjust a u w=WallTransfer.rootScale a (fun p=>u p) w:=by
  change u w+((a-1)*u [])*ket [] w=_
  rw [ket_coeff]
  cases w <;>simp [WallTransfer.rootScale] <;>ring

theorem physical_edge (b:Bool):complexHop 2 b=4*complexHop 1 b:=by
  have eta := WallTransfer.wall_eta
  have om := WallTransfer.wall_omega
  cases b <;>simp only [complexHop,hopS,←eta,om,Rat.cast_mul,Rat.cast_ofNat,
    Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_mul,Complex.ofReal_neg] <;>ring
theorem base_label (w:Word):WallTransfer.label 1 w=twice w:=by
  induction w with
  | nil=>rfl
  | cons b p ih=>rw [WallTransfer.label,ih,label_next]
theorem base_row (g:ℝ)(u:H)(p:Word):
    WallTransfer.H (Dg g) complexHop 1 (fun q=>u q) p=inner ℂ (column g p) u:=by
  rw [tree_row]
  simp only [WallTransfer.H,HistoryPower.row,base_label,Dg,label_diag,complexHop,label_edge]
  congr 1
  cases p <;>simp only [HistoryPower.incoming,parentValue,base_label,complexHop,label_edge]

def resp (g x y:ℝ)(hy:0<y)(f:H):H:= -(SpineGreen.operator g x y hy f)
theorem resp_solves (g x y:ℝ)(hy:0<y)(f:H)(w:Word):
    WallTransfer.pencil (Dg g) complexHop 1 (spectralZ x y)
      (fun p=>resp g x y hy f p) w=f w:=by
  let v:=SpineGreen.operator g x y hy f
  have eq:=closed_row g (SpineGreen.operator_graph g x y hy f) w
  change spectralZ x y*v w+f w=inner ℂ (column g w) v at eq
  rw [WallTransfer.pencil,base_row,resp,inner_neg_right]
  change spectralZ x y*(-v w)-(-inner ℂ (column g w) v)=f w
  rw [←eq];ring

def bare (g x y:ℝ)(hy:0<y):ℂ:=resp g x y hy (ket []) []
def den (g x y:ℝ)(hy:0<y):ℂ:=16-15*(spectralZ x y-(center g:ℂ))*bare g x y hy
theorem center_coeff (g x y:ℝ):
    16*Dg g 1-Dg g 2-15*spectralZ x y= -15*(spectralZ x y-(center g:ℂ)):=by
  simp [Dg,center];ring

theorem lower_loss (g x y:ℝ)(hy:0<y):
    0< -(bare g x y hy).im ∧ y*‖bare g x y hy‖^2≤ -(bare g x y hy).im:=by
  let v:=SpineGreen.operator g x y hy (ket [])
  have eq: (v []).im=y*‖v‖^2:=by simpa only [ket_eval] using
    (source_im g x y (SpineGreen.operator_graph g x y hy (ket [])))
  have vn:v≠0:=by
    intro h
    have row:=closed_row g (SpineGreen.operator_graph g x y hy (ket [])) []
    change spectralZ x y*v []+ket [] []=inner ℂ (column g []) v at row
    rw [h,inner_zero_right,ket_coeff] at row
    norm_num at row
  have root:=lp.norm_apply_le_norm (p:=2) (by norm_num) v ([]:Word)
  have z:bare g x y hy= -(v []):=rfl
  rw [z,Complex.neg_im,neg_neg,norm_neg,eq]
  exact ⟨mul_pos hy (sq_pos_of_pos (norm_pos_iff.mpr vn)),
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (v []),norm_nonneg v]) root) hy.le⟩

theorem den_nonzero (g x y:ℝ)(hy:0<y):den g x y hy≠0:=by
  let m:=bare g x y hy
  obtain ⟨pos,ward⟩:=lower_loss g x y hy
  have n:0<WallTransfer.modD (x-center g) y m.re (-m.im):=by
    apply WallTransfer.upper_no_pole _ _ _ _ pos
    simpa only [Complex.sq_norm,Complex.normSq_apply,neg_sq,sq] using ward
  intro h
  have r:=congrArg Complex.re h
  have i:=congrArg Complex.im h
  change (16-15*(spectralZ x y-(center g:ℂ))*m).re=0 at r
  change (16-15*(spectralZ x y-(center g:ℂ))*m).im=0 at i
  simp [spectralZ,Complex.mul_re,Complex.mul_im] at r i
  have d₁:WallTransfer.dre (x-center g) y m.re (-m.im)=0:=by
    unfold WallTransfer.dre;linear_combination r
  have d₂:WallTransfer.dim (x-center g) y m.re (-m.im)=0:=by
    unfold WallTransfer.dim;linear_combination i
  simp [WallTransfer.modD,d₁,d₂] at n

def inverse (g x y:ℝ)(hy:0<y)(f:H):H:=
  let z:=spectralZ x y;let A:=16*Dg g 1-Dg g 2-15*z
  let u:=resp g x y hy (ket []);let v:=resp g x y hy (adjust (1/4) f)
  adjust (1/4) (v-(A*v []/den g x y hy) •u)

theorem cone_solves (g x y:ℝ)(hy:0<y)(f:H)(w:Word):
    WallTransfer.pencil (Dg g) complexHop 2 (spectralZ x y)
      (fun q=>inverse g x y hy f q) w=f w:=by
  let z:=spectralZ x y;let A:=16*Dg g 1-Dg g 2-15*z
  let u:=resp g x y hy (ket []);let v:=resp g x y hy (adjust (1/4) f)
  let k:=A*v []/den g x y hy
  have ev:den g x y hy=16+A*u []:=by unfold den;rw [show A= -15*(z-(center g:ℂ)) from center_coeff g x y];change (16:ℂ)-15*(z-(center g:ℂ))*u []=16+ -15*(z-(center g:ℂ))*u [];ring
  have norm:(16+A*u [])*k=A*v []:=by rw [←ev];dsimp [k];field_simp [den_nonzero g x y hy]
  have b(p:Word):WallTransfer.pencil (Dg g) complexHop 1 z (fun q=>u q) p=WallTransfer.spike 1 p:=by
    rw [resp_solves,ket_coeff];cases p <;>simp [WallTransfer.spike]
  have h:=WallTransfer.arbitrary_source (Dg g) complexHop physical_edge z (1/4) k (by norm_num)
    (fun q=>f q) (fun q=>u q) (fun q=>v q) b
    (fun p=>(resp_solves g x y hy (adjust (1/4) f) p).trans (adjust_apply _ _ p)) norm w
  have actual:(fun q=>inverse g x y hy f q)=WallTransfer.rootScale (1/4)
      (fun q=>v q-k*u q):=by funext q;exact adjust_apply _ _ q
  rw [actual];exact h

#print axioms resp_solves
#print axioms den_nonzero
#print axioms cone_solves
end
end LQG.Canonical.ChangingSpinTree.HilbertWall
