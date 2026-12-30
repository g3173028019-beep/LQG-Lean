import LQG.Canonical.ChangingSpinCavityHilbertData
import LQG.Canonical.ChangingSpinPhysicalLaw
/-! Bind the exact finite Schur calculation, its cutoff estimate and the
pre-existing physical principal-resolvent convergence. Sign convention:
the original project uses (H−zI)⁻¹; the normalized cone pencil is zI−H. -/
namespace LQG.Canonical.ChangingSpinTree.HilbertCavity
noncomputable section
open MeasureTheory Finset Filter
open scoped InnerProductSpace Topology

theorem projection_coordinate (s:Finset Word) (u:H) (p:Word):
    wordCut s u p=if p∈s then u p else 0:=by
  classical
  rw [←ket_eval p]
  simp only [wordCut,_root_.sum_apply,inner_sum,InnerProductSpace.rankOne_apply,
    inner_smul_right,ket_eval,ket_inner,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

def finiteU (g c r:ℝ) (n:ℕ):H:=finiteGreen g (depthCut n) (spectralZ c r) (ket [])
private theorem frow (g c r:ℝ) (hr:0<r) (n:ℕ) (p:Word):
    (if p∈depthCut n then precut g (depthCut n) (finiteU g c r n) p else 0)=
      spectralZ c r*finiteU g c r n p+ket [] p:=by
  have e:=congrArg (fun v:H=>v p) (finite_eq g c r hr (depthCut n) (ket []))
  change wordCut (depthCut n) (precut g (depthCut n) (finiteU g c r n)) p=_ at e
  rwa [projection_coordinate] at e

theorem outside (g c r:ℝ) (hr:0<r) (n:ℕ) (p:Word) (hp:p∉depthCut n):
    finiteU g c r n p=0:=by
  have z : spectralZ c r≠0 := by
    intro h
    have hi:(spectralZ c r).im=0:=by rw [h];rfl
    exact hr.ne' (by simpa [spectralZ] using hi)
  have e:=frow g c r hr n p
  have pr:([]:Word)≠p:=by intro v;subst p;exact hp ((cut_depth [] n).mpr (by simp))
  rw [if_neg hp,ket_coeff,if_neg pr,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left z

theorem inside (g c r:ℝ) (hr:0<r) (n:ℕ) (p:Word)(hp:p∈depthCut n):
    inner ℂ (column g p) (finiteU g c r n)=spectralZ c r*finiteU g c r n p+ket [] p:=by
  let s:=depthCut n;let u:=finiteU g c r n
  let f:=picked s u
  have cut:wordCut s u=u:=by
    apply lp.ext;funext q;rw [projection_coordinate]
    by_cases h:q∈s
    · rw [if_pos h]
    · rw [if_neg h];exact (outside g c r hr n q h).symm
  have sf : synth f=u := (cut_synth s u).symm.trans cut
  have mk:(synth f,vertex g f)∈G g:=(G_spec g _).mpr (subset_closure ⟨f,rfl⟩)
  have e:=frow g c r hr n p
  rw [if_pos hp] at e
  change precut g s u p=_ at e
  rw [cut_vertex,closed_row g mk,sf] at e;exact e

private theorem inherited_parent (w:Word) (u:H):
    ConePencil.localParent (fun v=>complexHop (twice v)) (fun q=> -u q) [] w= -parentValue u w := by
  cases w with
  | nil=>simp [ConePencil.localParent,parentValue]
  | cons b q=>simp [ConePencil.localParent,parentValue,complexHop,label_edge]
private theorem inherited_diag (g c r:ℝ) (w:Word):
    ConeHP.diagonal L (shift g c) r (twice w)=spectralZ c r-(diag g w:ℂ):=by
  simp [ConeHP.diagonal,ConeHP.upper,L,shift,label_diag,spectralZ];ring
private theorem root_source (m:ℕ) (p:ConePencil.V m) :
    ket [] (ConePencil.word p)=ConePencil.spike (1:ℂ) p:=by
  rw [ket_coeff]
  cases p with
  | root=>rfl
  | child b q=>simp [ConePencil.word,ConePencil.spike]

theorem finite_identification (g c r:ℝ) (hr:0<r) (n:ℕ) :
    bareValue g c r (n+1)= -(finiteU g c r n []) := by
  let u:=finiteU g c r n
  let f:Word→ℂ:=fun q=> -u q
  let w:=ConePencil.coordinate f ([]:Word) (m:=n+1)
  have sup(w':Word)(h:n+1<w'.length):f w'=0:=by
    have out:w'∉depthCut n:=by rw [cut_depth];omega
    simp [f,u,outside g c r hr n w' out]
  have rows(p:ConePencil.V (n+1)):ConePencil.pencil ShellRates.next (ConeHP.diagonal L (shift g c) r)
      complexHop (n+1) 1 w p=ConePencil.spike 1 p:=by
    change ConePencil.pencil ShellRates.next _ _ _ (twice []) (ConePencil.coordinate f []) p=_
    rw [ConePencil.full_word_row ShellRates.next _ _ twice label_next (n+1) f sup p]
    let q:=ConePencil.word p
    have hq:q∈depthCut n:=by
      rw [cut_depth];have h:=ConePencil.length_le p
      have j:(ConePencil.outward p).length=q.length:=by simp [q,ConePencil.reversed]
      omega
    have ev:=inside g c r hr n q hq
    rw [tree_row] at ev
    rw [←root_source (n+1) p]
    simp only [ConePencil.localRow,List.append_nil,inherited_diag,complexHop,label_edge,
      f,inherited_parent]
    change _=ket [] q
    linear_combination ev
  have e: w .root=bareValue g c r (n+1) :=
    (ConeHP.actual_bare L ShellRates.next (shift g c) rates r hr (fun s b=>(rates_pos s b).le)
      complexHop square_complex (n+1) 1).2 w rows
  exact e.symm

/-- A single seven-ket calculation controls the TRUE closed-operator root
Green value, with all radial/graph continuations included. -/
theorem seven_infinite (g c r:ℝ) (hr:0<r) (u:H)
    (h:(u,spectralZ c r •u+ket [])∈G g):
    ‖bareValue g c r 2+u []‖≤(323:ℝ)/576*r⁻¹^7:=by
  have seq:= (principal_resolvent g c r hr (ket []) u h).comp depth_cofinal
  have row:Tendsto (fun n=>finiteU g c r n []) atTop (𝓝 (u [])):=by
    simpa only [ket_eval] using (tendsto_const_nhds (x:=ket [])).inner (𝕜:=ℂ) seq
  have normed:= (tendsto_const_nhds (x:=bareValue g c r 2) |>.add row).norm
  apply le_of_tendsto normed
  filter_upwards [eventually_ge_atTop 2] with k hk
  have b:=seven g c r hr (k+1) (by omega)
  rwa [finite_identification g c r hr k,sub_neg_eq_add] at b
#print axioms finite_identification
#print axioms seven_infinite
end
end LQG.Canonical.ChangingSpinTree.HilbertCavity
