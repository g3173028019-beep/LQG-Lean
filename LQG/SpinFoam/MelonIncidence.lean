import LQG.SpinFoam.TwoVertexSew
import LQG.SpinFoam.BubbleLabels
/-! Riello, arXiv:1302.1781, figs 1–2; Donà, Frisoni and Wilson-Ewing,
arXiv:2206.14755 fig. 2 and eq. (6). Two nodes, four sewn tetrahedra
(numbered 0,1,2,3 here), six internal faces, and four fixed exterior
links ending on tetrahedron 4. A single coherent state is integrated per
shared tetrahedron–triangle incidence, with the dual amplitude at one
vertex; unequal exterior boundary spinors at the two ends are allowed. -/
namespace LQG.SpinFoam.Melon
open LQG.Kinematics LQG.Kinematics.Graph Complex Finset MeasureTheory Edge
open scoped ComplexConjugate
noncomputable section
def inside(e:Face):Prop:=e.1.2<4
instance :DecidablePred inside:=fun e=>inferInstanceAs (Decidable (e.1.2<4))
abbrev Internal:={e:Face // inside e}
abbrev External:={e:Face // ¬inside e}
abbrev Flag:=(Internal×Bool)⊕External
abbrev Spins:=Internal→ℕ
abbrev Rays:=Flag→SU2
abbrev U:Measure Rays:=graphHaar Flag
instance :IsProbabilityMeasure U:=by unfold U graphHaar;infer_instance
lemma counts:Fintype.card Internal=6 ∧ Fintype.card External=4 ∧ Fintype.card Flag=16:=by decide
def degreeAt (n:Spins)(b:External→ℕ)(e:Face):ℕ:=if h:inside e then n ⟨e,h⟩ else b ⟨e,h⟩
lemma degree_in (n:Spins)(b:External→ℕ)(i:Internal):degreeAt n b i=n i:=dif_pos i.2
lemma degree_out (n:Spins)(b:External→ℕ)(i:External):degreeAt n b i=b i:=dif_neg i.2
def front (u:Rays)(e:Face):Spinor:=if h:inside e then ray (u (.inl (⟨e,h⟩,false))) else ray (u (.inr ⟨e,h⟩))
def back (D:Boundary)(u:Rays)(e:Face):Spinor:=if h:inside e then ray (u (.inl (⟨e,h⟩,true))) else D.sink e
def boundary (n:Spins)(b:External→ℕ)(D:Boundary)(u:Rays):Boundary where
  twoSpin:=degreeAt n b
  source:=front u
  sink:=back D u
  source_norm:=by intro e;unfold front;split <;>exact ray_unit _
  sink_norm:=by intro e;unfold back;split;exact ray_unit _;exact D.sink_norm _
lemma front_cont(e:Face):Continuous (fun u=>front u e):=by unfold front;split_ifs <;>exact ray_cont.comp (continuous_apply _)
lemma back_cont(D:Boundary)(e:Face):Continuous (fun u=>back D u e):=by unfold back;split_ifs;exact ray_cont.comp (continuous_apply _);exact continuous_const
lemma physical_cont (γ:ℝ)(n:Spins)(b:External→ℕ)(D:Boundary)(c:ℕ):Continuous (fun u=>finiteVertex γ (boundary n b D u) c):=
  vertex_param_continuous (D:=boundary n b D) (boundary n b D (fun _=>1)) c continuous_const (fun _ _=>rfl) front_cont (back_cont D)
def dim(n:ℕ):ℝ:=(n:ℝ)+1
lemma dim_pos(n:ℕ):0<dim n:=by unfold dim;positivity
def flagSpin(n:Spins)(b:External→ℕ):Flag→ℕ:=Sum.elim (fun i=>n i.1) b
def sewWeight(n:Spins)(b:External→ℕ):ℝ:=∏i:Flag,dim (flagSpin n b i)
lemma weights (n:Spins)(b:External→ℕ):sewWeight n b=(∏i:Internal,dim (n i)^2)*∏e:External,dim (b e):=by
  rw [sewWeight,Fintype.prod_sum_type,Fintype.prod_prod_type];simp [flagSpin,Fintype.prod_bool,pow_two]
def faceWeight(n:Spins):ℝ:=∏i,dim (n i)
def pairTerm (γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):ℂ:=
  ↑(faceWeight n*sewWeight n b)*(∫u,conj (finiteVertex γ (boundary n b A u) ca)*finiteVertex γ (boundary n b B u) cb ∂U)
lemma integrable_pair (γ:ℝ)(b:External→ℕ)(A B:Boundary)(ca cb:ℕ)(n:Spins):
    Integrable (fun u=>conj (finiteVertex γ (boundary n b A u) ca)*finiteVertex γ (boundary n b B u) cb) U:=
  (((continuous_conj.comp (physical_cont ..)).mul (physical_cont ..)).integrable_of_hasCompactSupport (.of_compactSpace _))
#print axioms counts
#print axioms weights
#print axioms integrable_pair
end
end LQG.SpinFoam.Melon
