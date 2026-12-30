import LQG.Continuum.HanSpacetimeRotation
import LQG.Continuum.HanEvenClockStretch
/-! Grow a four-dimensional signed 2⁴ seed to ANY finite rectangular
four-torus with positive even periods, using four *different* exact
transfer slicings. No absolute value is inserted into the action. -/
noncomputable section
open MeasureTheory Finset Matrix
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def period (k:ℕ):ℕ:=2*(k+1)
instance period_neZero (k:ℕ):NeZero (period k):=⟨by unfold period;omega⟩
abbrev Span (k:ℕ):=ZMod (period k)
abbrev Triple (a b c:ℕ):=Span a×Span b×Span c
abbrev Four (a b c d:ℕ):=Triple a b c×Span d
def axes (a b c:ℕ):Fin 3→Triple a b c:=![(1,0,0),(0,1,0),(0,0,1)]
def generators (a b c d:ℕ):Axis→Four a b c d:=directions (axes a b c) 1
def vbox (a b c d:ℕ):ℕ:=period a*period b*period c*period d
theorem triple_card (a b c:ℕ):Fintype.card (Triple a b c)=period a*period b*period c:=by
  simp only [Triple,Fintype.card_prod,Span,ZMod.card];ring
def rectangle (a b c d m:ℕ)(t g:ℝ):ℝ:=(frameBox (generators a b c d) m (t^3/4) g).re
def rotateBox (a b c d:ℕ):Four a b c d≃+Four b c d a where
 toFun p:=((p.1.2.1,p.1.2.2,p.2),p.1.1)
 invFun p:=((p.2,p.1.1,p.1.2.1),p.1.2.2)
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
theorem rotate_generators (a b c d:ℕ)(i:Axis):
 rotateBox a b c d (generators a b c d (turnAxis i))=generators b c d a i:=by fin_cases i <;>rfl
theorem rectangle_cycle (a b c d m:ℕ)(t g:ℝ):rectangle a b c d m t g=rectangle b c d a m t g:=by
  exact congrArg Complex.re ((turn_signed (generators a b c d) m (t^3/4) g).symm.trans
     (relabel_signed (rotateBox a b c d) _ _ (rotate_generators a b c d) m (t^3/4) g))
def rectFloor (a b c d m:ℕ)(t g u:ℝ):Prop:=u^(vbox a b c d) ≤ rectangle a b c d m t g
theorem floor_cycle {a b c d m:ℕ}{t g u:ℝ}(h:rectFloor a b c d m t g u):rectFloor b c d a m t g u:=by
  unfold rectFloor at *;rw [←rectangle_cycle a b c d]
  convert h using 2 <;> unfold vbox <;> ring
def nextBase (u:ℝ):ℝ:=u^2/stretchCost
theorem next_pos {u:ℝ}(hp:0<u):0<nextBase u:=div_pos (pow_pos hp _) stretch_pos
theorem grow_last {t:ℝ}(ht:t∈band)(a b c d:ℕ)(g:ℝ){m:ℕ}(hm : 1 ≤ m){u:ℝ}(hp:0<u)
 (seed:rectFloor a b c 0 m t g u):rectFloor a b c d m t g (nextBase u):=by
  have z:u^(2*Fintype.card (Triple a b c)) ≤ (partitionAt (axes a b c) (3*m+1) (t^3/4) g 2 (by decide)).re:=by
    change u^_ ≤ rectangle a b c 0 m t g
    rw [triple_card]
    have e:2*(period a*period b*period c)=vbox a b c 0:=by unfold vbox;change 2*_= _*2;ring
    rw [e];exact seed
  have Q:=even_stretch ht (axes a b c) g hm hp z d
  change _ ≤ (partitionAt (axes a b c) (3*m+1) (t^3/4) g (2*(d+1)) (by omega)).re
  rw [triple_card] at Q;exact Q
theorem all_even_from_seed {t:ℝ}(ht:t∈band)(g:ℝ){m:ℕ}(hm : 1 ≤ m){u:ℝ}(hp:0<u)
 (seed:rectFloor 0 0 0 0 m t g u)(a b c d:ℕ):
 rectFloor a b c d m t g (nextBase (nextBase (nextBase (nextBase u)))):=by
  have A:=floor_cycle (grow_last ht 0 0 0 a g hm hp seed)
  have B:=floor_cycle (grow_last ht 0 0 a b g hm (next_pos hp) A)
  have C:=floor_cycle (grow_last ht 0 a b c g hm (next_pos (next_pos hp)) B)
  exact grow_last ht a b c d g hm (next_pos (next_pos (next_pos hp))) C
#print axioms rectangle_cycle
#print axioms all_even_from_seed
end LQG.Continuum.HanBulk

