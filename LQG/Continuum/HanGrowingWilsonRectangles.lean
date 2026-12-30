import LQG.Continuum.HanFiniteWilsonStokes
import LQG.Continuum.HanPhysicalWilsonCenter
/-! Finite Wilson rectangles of arbitrary FIXED size in lattice units
for the actual growing four-dimensional boxes. There is no deduction for
loops of fixed physical area (a growing number of cells). -/
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket MatrixClass CenterResidue LQG.Kinematics.Graph
theorem power_two_center (k:ℕ):Lightlike.SU2.negOne^k=1 ∨ Lightlike.SU2.negOne^k=Lightlike.SU2.negOne:=by
  induction k with
  | zero=>exact Or.inl (pow_zero _)
  | succ k ih=>rw [pow_succ];rcases ih with a|a
               · exact Or.inr (by rw [a,one_mul])
               · exact Or.inl (by rw [a,←pow_two,Cube.neg_square])
theorem rectangle_separation (w h:ℕ){E:Set SU2}(ec:IsClosed E)(a:(1:SU2)∉E)(b:Lightlike.SU2.negOne∉E):
 ∃c:ℝ,c<1 ∧ ∀X:Grid,rectangle X 0 0 w h∈E → ∃p:Fin w×Fin h,|wilson 1 (cell X p.1.val p.2.val)| ≤ c:=by
  classical
  let f(p:Fin w×Fin h)(X:Grid):=|wilson 1 (cell X p.1.val p.2.val)|
  let K:Set Grid:={X|rectangle X 0 0 w h∈E}
  have kc:IsCompact K:=(ec.preimage (rectangle_cont 0 0 w h)).isCompact
  apply FiniteRead.compact_separates (f:=f) (fun p=>((wilson_cont 1).comp (rectangle_cont p.1 p.2 1 1)).abs)
    (fun p X=>half_abs_le _) kc
  intro X hX all;let z(i j:ℕ):ℕ:=if cell X i j=1 then 0 else 1
  have H:∀i<w,∀j<h,cell X (0+i) (0+j)=Lightlike.SU2.negOne^(z i j):=by
    intro i wi j hj
    have c:cell X i j=1 ∨ cell X i j=Lightlike.SU2.negOne:=(fundamental_rigid _).mp (all (⟨i,wi⟩,⟨j,hj⟩))
    simp only [zero_add];by_cases one:cell X i j=1
    · simp [z,one]
    · simpa [z,one] using c.resolve_left one
  have R:=rectangular_stokes X 0 0 w h z H
  change rectangle X 0 0 w h∈E at hX
  rw [R] at hX;rcases power_two_center (∑j∈range h,∑i∈range w,z i j) with y|y
  · exact a (y ▸ hX)
  · exact b (y ▸ hX)
variable {V:Type*}[Fintype V][AddCommGroup V]
def site2 (δ:Axis→V)(v:V)(d:Plane)(i j:ℕ):V:=v+i • δ (firstAxis d)+j • δ (secondAxis d)
def pullGrid (δ:Axis→V)(v:V)(d:Plane)(U:Links V):Grid:=
 (fun p=>U (site2 δ v d p.1 p.2,firstAxis d),fun p=>U (site2 δ v d p.1 p.2,secondAxis d))
theorem pull_cell (δ:Axis→V)(v:V)(d:Plane)(U:Links V)(i j:ℕ):cell (pullGrid δ v d U) i j=squareHol δ (site2 δ v d i j) d U:=by
  have x:site2 δ v d (i+1) j=site2 δ v d i j+δ (firstAxis d):=by simp only [site2,add_nsmul,one_nsmul];abel
  have y:site2 δ v d i (j+1)=site2 δ v d i j+δ (secondAxis d):=by simp only [site2,add_nsmul,one_nsmul];abel
  simp [cell,rectangle,hone,vone,pullGrid,x,y,squareHol,brot,mul_assoc]
def rectangleEvent (δ:Axis→V)(v:V)(d:Plane)(w h:ℕ)(E:Set SU2):Set (Both V):=
 {Y|rectangle (pullGrid δ v d Y.2) 0 0 w h∈E}
theorem physical_rectangles {t:ℝ}(ht:t∈band)(g:ℝ)(w h:ℕ){E:Set SU2}(ec:IsClosed E)(a:(1:SU2)∉E)(b:Lightlike.SU2.negOne∉E){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V)(v:V)(d:Plane),
 polarProb δ t g m (rectangleEvent δ v d w h E)<ε:=by
  obtain ⟨c,c1,H⟩:=rectangle_separation w h ec a b
  let B:Set SU2:={U | |wilson 1 U| ≤ c}
  have cb:IsClosed B:=isClosed_le (wilson_cont _).abs continuous_const
  have no(Y:SU2)(k:Y=1 ∨ Y=Lightlike.SU2.negOne):Y∉B:=by
    intro el;have eq:= (fundamental_rigid Y).mpr k;change |wilson 1 Y|=1 at eq
    change |wilson 1 Y|≤c at el;linarith only [c1,el,eq]
  let n:ℝ:=w*h;have np:0≤n:=by dsimp [n];positivity
  have n1:0<n+1:=by linarith
  let e:=ε/(n+1)
  have lim:=physical_link_center.{u} ht g cb (no _ (Or.inl rfl)) (no _ (Or.inr rfl)) (div_pos ep n1)
  filter_upwards [lim,eventually_ge_atTop (1:ℕ)] with m T hm
  intro V _ _ δ v d
  let F(p:Fin w×Fin h):=linkEvent δ (site2 δ v d p.1 p.2,d) B
  have sub:rectangleEvent δ v d w h E⊆⋃p,F p:=by
    intro Y hY;obtain ⟨p,bad⟩:=H (pullGrid δ v d Y.2) hY
    rw [pull_cell] at bad;exact Set.mem_iUnion.mpr ⟨p,bad⟩
  have main:=((polar_subset ht δ g hm sub).trans (polar_union ht δ g hm F)).trans (Finset.sum_le_sum (g:=fun _:Fin w×Fin h=>e) (fun p _=>(T V δ _ _).le))
  have count:(∑_:Fin w×Fin h,e)=n*e:=by simp [n]
  rw [count] at main;apply main.trans_lt
  dsimp [e];rw [←mul_div_assoc,div_lt_iff₀ n1];nlinarith
#print axioms rectangle_separation
#print axioms pull_cell
#print axioms physical_rectangles
end LQG.Continuum.HanBulk
