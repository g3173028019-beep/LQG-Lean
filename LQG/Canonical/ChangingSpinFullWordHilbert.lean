import LQG.Canonical.ChangingSpinWordKet
import LQG.Canonical.ChangingSpinFullWallBand
import LQG.Canonical.ChangingSpinCavityLimit
/-! Match arbitrary finite-cavity word-source matrix elements to the
original project's physical self-adjoint principal sections. Not a
restriction to the bare observable; convergence uses the true ℓ²
principal-resolvent theorem on the *same* graph word. Needs Mathlib. -/
namespace LQG.Canonical.ChangingSpinTree.WordCavity
noncomputable section
open Filter Finset HilbertCavity
open scoped InnerProductSpace Topology
abbrev GG(g x y:ℝ):Nat→Nat→ℂ:=ConeHP.scalar L ShellRates.next (shift g x) rates y
abbrev G (g x y:ℝ): (n:ℕ)→Nat→ConePencil.V n→ConePencil.V n→ℂ:=
  AllWordGreen.entry ShellRates.next complexHop (GG g x y)
theorem word_mem (n:ℕ)(v:ConePencil.V (n+1)):ConePencil.word v∈depthCut n:=by
  rw [cut_depth,ConePencil.reversed,List.length_reverse]
  have e:=ConePencil.length_le v;omega

private theorem finiteRow(g x y:ℝ)(hy:0<y)(n:ℕ)(f:H)(w:Word):
    (if w∈depthCut n then precut g (depthCut n) (finiteGreen g (depthCut n) (spectralZ x y) f) w else 0)=
      spectralZ x y*(finiteGreen g (depthCut n) (spectralZ x y) f w)+f w:=by
  have t:=congrArg (fun h:H=>h w) (finite_eq g x y hy (depthCut n) f)
  change wordCut (depthCut n) (precut g (depthCut n) _) w=_ at t
  rwa [projection_coordinate] at t

private theorem outside (g x y:ℝ)(hy:0<y)(n:ℕ)(s:ConePencil.V (n+1))(w:Word)
    (out:w∉depthCut n):
    finiteGreen g (depthCut n) (spectralZ x y) (ket (ConePencil.word s)) w=0:=by
  have z:spectralZ x y≠0:=fun e=>(show (spectralZ x y).im≠0 by simpa [spectralZ] using hy.ne') (by rw [e];rfl)
  have ne:ConePencil.word s≠w:=fun e=>out (e ▸ word_mem n s)
  have h:=finiteRow g x y hy n (ket (ConePencil.word s)) w
  rw [if_neg out,ket_coeff,if_neg ne,add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left z

private theorem inside(g x y:ℝ)(hy:0<y)(n:ℕ)(s:ConePencil.V (n+1))(w:Word)(mem:w∈depthCut n):
    let u:=finiteGreen g (depthCut n) (spectralZ x y) (ket (ConePencil.word s))
    inner ℂ (column g w) u=spectralZ x y*u w+ket (ConePencil.word s) w:=by
  let cut:=depthCut n;let u:=finiteGreen g cut (spectralZ x y) (ket (ConePencil.word s))
  have kept:wordCut cut u=u:=by
    apply lp.ext;funext q;rw [projection_coordinate]
    by_cases h:q∈cut
    · rw [if_pos h]
    · rw [if_neg h];exact (outside g x y hy n s q h).symm
  have f:synth (picked cut u)=u:=(cut_synth cut u).symm.trans kept
  have gr:(synth (picked cut u),vertex g (picked cut u))∈ChangingSpinTree.G g:=(G_spec g _).mpr (subset_closure ⟨_,rfl⟩)
  have e:=finiteRow g x y hy n (ket (ConePencil.word s)) w
  rw [if_pos mem] at e
  change precut g cut u w=_ at e
  rw [cut_vertex,closed_row g gr,f] at e;exact e

theorem finite_identification (g x y:ℝ)(hy:0<y)(n:ℕ)(s p:ConePencil.V (n+1)):
    G g x y (n+1) 1 s p=
      -(finiteGreen g (depthCut n) (spectralZ x y) (ket (ConePencil.word s)) (ConePencil.word p)):=by
  let source:=ket (ConePencil.word s)
  let u:=finiteGreen g (depthCut n) (spectralZ x y) source
  let f:Word→ℂ:=fun q=> -u q
  let coord:=ConePencil.coordinate f ([]:Word) (m:=n+1)
  let ix:=ConeHP.diagonal L (shift g x) y
  have cut(w:Word)(out:n+1<w.length):f w=0:=by
    simp only [f];rw [outside g x y hy n s w (by rw [cut_depth];omega)];simp
  have base:=ConeHP.homogeneous L ShellRates.next (shift g x) rates y hy
    (fun j b=>(rates_pos j b).le) complexHop square_complex
  have vrows(q:ConePencil.V (n+1)):
      ConePencil.pencil ShellRates.next ix complexHop (n+1) 1 coord q=AllWordGreen.unit (n+1) s q:=by
    change ConePencil.pencil ShellRates.next ix complexHop (n+1) (twice []) (ConePencil.coordinate f []) q=_
    rw [ConePencil.full_word_row ShellRates.next _ _ twice label_next _ f cut q]
    let w:=ConePencil.word q
    have e:=inside g x y hy n s w (word_mem n q)
    rw [tree_row] at e
    have parent:ConePencil.localParent (fun v=>complexHop (twice v)) f [] w= -parentValue u w:=by
      cases w with
      | nil=>simp [ConePencil.localParent,parentValue]
      | cons b t=>simp [ConePencil.localParent,parentValue,f,complexHop,label_edge]
    have diag:ix (twice w)=spectralZ x y-(diag g w:ℂ):=by simp [ix,ConeHP.diagonal,ConeHP.upper,L,shift,label_diag,spectralZ];ring
    rw [AllWordGreen.word_ket,←ket_coeff]
    simp only [ConePencil.localRow,List.append_nil,parent] 
    change ix (twice w)*f w-(complexHop (twice w) true*f (true::w)+complexHop (twice w) false*f (false::w))-
      (-parentValue u w)=ket (ConePencil.word s) w
    rw [diag];simp only [complexHop,label_edge,f]
    change _ = ket (ConePencil.word s) w
    linear_combination e
  have eq:=AllWordGreen.unique ShellRates.next ix complexHop (GG g x y) base (n+1) 1
    (G g x y (n+1) 1 s) coord (fun q=>(AllWordGreen.all_rows _ _ _ _ base _ _ s q).trans (vrows q).symm)
  exact congrFun eq p

theorem fixed_word_limit (g x y:ℝ)(hy:0<y)(s:Word)(p:Word)(u:H)
    (eq:(u,spectralZ x y •u+ket s)∈ChangingSpinTree.G g):
    Tendsto (fun n=> -(finiteGreen g (depthCut n) (spectralZ x y) (ket s) p))
      atTop (𝓝 (-(u p))):=by
  have t:=(principal_resolvent g x y hy (ket s) u eq).comp depth_cofinal
  simpa only [ket_eval] using ((tendsto_const_nhds (x:=ket p)).inner (𝕜:=ℂ) t).neg
#print axioms finite_identification
#print axioms fixed_word_limit
end
end LQG.Canonical.ChangingSpinTree.WordCavity
