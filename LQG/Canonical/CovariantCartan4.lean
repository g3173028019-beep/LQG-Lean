import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Four-dimensional tetrad chart. No time gauge in this module. The first
Cartan Bianchi identity is computed from ordinary Fréchet derivatives, not
inserted as a premise for the Nieh–Yan identity. -/
namespace LQG.Canonical.Cartan4
noncomputable section
abbrev Idx := Fin 4
abbrev V := Idx→ℝ
abbrev End := V→L[ℝ]V
abbrev Conn := Idx→V→End
abbrev EField := Idx→V→V

def dir (a : Idx) : V := Pi.single a 1
def pD {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a : Idx) (f : V→Y) (x : V) : Y :=
  fderiv ℝ f x (dir a)

def nab (W : Conn) (a : Idx) (f : V→V) (x : V) : V := pD a f x + W a x (f x)
def tor (W : Conn) (e : EField) (a b : Idx) (x : V) : V := nab W a (e b) x - nab W b (e a) x
def curv (W : Conn) (a b : Idx) (x : V) : End :=
  pD a (W b) x-pD b (W a) x+(W a x).comp (W b x)-(W b x).comp (W a x)

theorem pd_add {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : V→Y} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Idx) :
    pD a (fun y=>f y+g y) x=pD a f x+pD a g x := by
  unfold pD; rw [fderiv_fun_add hf hg]; rfl

theorem pd_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : V→Y} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Idx) :
    pD a (fun y=>f y-g y) x=pD a f x-pD a g x := by
  unfold pD; rw [fderiv_fun_sub hf hg]; rfl

theorem pd_differentiable {f : V→V} (hf : ContDiff ℝ 2 f) (a : Idx) : Differentiable ℝ (pD a f) :=
  ((hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).clm_apply (differentiable_const (dir a))

theorem pd_comm {f : V→V} (hf : ContDiff ℝ 2 f) (x : V) (a b : Idx) :
    pD a (pD b f) x = pD b (pD a f) x := by
  have d : Differentiable ℝ (fderiv ℝ f) := (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have e (u v : Idx) : pD u (pD v f) x=fderiv ℝ (fderiv ℝ f) x (dir u) (dir v) := by
    unfold pD; rw [fderiv_clm_apply (d x) (differentiableAt_const (dir v))]; simp
  rw [e,e]
  exact hf.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp) _ _

theorem nab_diff {W : Conn} {f : V→V} {x : V} (a : Idx)
    (hf : ContDiff ℝ 2 f) (hw : DifferentiableAt ℝ (W a) x) :
    DifferentiableAt ℝ (nab W a f) x :=
  (pd_differentiable hf a x).fun_add (hw.clm_apply ((hf.differentiable (by norm_num)) x))

theorem pd_action {W : V→End} {f : V→V} {x : V} (hw : DifferentiableAt ℝ W x)
    (hf : DifferentiableAt ℝ f x) (a : Idx) :
    pD a (fun y=>W y (f y)) x = pD a W x (f x)+W x (pD a f x) := by
  unfold pD; rw [fderiv_clm_apply hw hf]; simp [add_comm]

theorem commutator (W : Conn) (f : V→V) (x : V) (a b : Idx) (hf : ContDiff ℝ 2 f)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) :
    nab W a (nab W b f) x - nab W b (nab W a f) x = curv W a b x (f x) := by
  have d:=hf.differentiable (by norm_num) x
  have z (i j : Idx) : pD i (nab W j f) x = pD i (pD j f) x +
      (pD i (W j) x (f x)+W j x (pD i f x)) := by
    change pD i (fun y=>pD j f y + W j y (f y)) x=_
    rw [pd_add (pd_differentiable hf j x) ((hw j).clm_apply d),pd_action (hw j) d]
  have c : curv W a b x (f x)=pD a (W b) x (f x)-pD b (W a) x (f x)
      +W a x (W b x (f x))-W b x (W a x (f x)) := rfl
  change pD a (nab W b f) x+W a x (pD b f x+W b x (f x))-
    (pD b (nab W a f) x+W b x (pD a f x+W a x (f x)))=_
  rw [z,z,pd_comm hf x a b,c,map_add,map_add]
  abel

theorem tor_skew (W : Conn) (e : EField) (a b : Idx) (x : V) : tor W e b a x= -tor W e a b x := by
  simp [tor]

theorem tor_diff {W : Conn} {e : EField} {x : V} (hw : ∀ i,DifferentiableAt ℝ (W i) x)
    (he : ∀ i,ContDiff ℝ 2 (e i)) (a b : Idx) : DifferentiableAt ℝ (tor W e a b) x :=
  (nab_diff a (he b) (hw a)).fun_sub (nab_diff b (he a) (hw b))

/-- The first Cartan Bianchi identity holds with arbitrary torsion; neither
the metric signature nor tetrad invertibility is needed for it. -/
theorem first_bianchi (W : Conn) (e : EField) (x : V) (a b c : Idx)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i)) :
    nab W a (tor W e b c) x + nab W b (tor W e c a) x + nab W c (tor W e a b) x =
      curv W a b x (e c x) + curv W b c x (e a x) + curv W c a x (e b x) := by
  have h (i j k : Idx) : nab W i (tor W e j k) x=nab W i (nab W j (e k)) x-nab W i (nab W k (e j)) x := by
    change pD i (fun y=>nab W j (e k) y-nab W k (e j) y) x+
       W i x (nab W j (e k) x-nab W k (e j) x) =
       pD i (nab W j (e k)) x+W i x (nab W j (e k) x)-
         (pD i (nab W k (e j)) x+W i x (nab W k (e j) x))
    rw [pd_sub (nab_diff j (he k) (hw j)) (nab_diff k (he j) (hw k)),map_sub]; abel
  rw [h,h,h,←commutator W (e c) x a b (he c) hw,←commutator W (e a) x b c (he a) hw,
    ←commutator W (e b) x c a (he b) hw]
  abel

#print axioms first_bianchi
end
end LQG.Canonical.Cartan4
