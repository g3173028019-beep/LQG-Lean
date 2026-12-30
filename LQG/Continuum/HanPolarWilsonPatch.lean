import LQG.Continuum.HanPhysicalCenterSection
import LQG.Continuum.HanCrossingGram
import LQG.Continuum.FiniteReadoutSeparation
/-! The true Lorentzian compressed plaquette is uniformly close to the
compact Wilson trace when its four incident sites have small bare boosts.
The directions of 28 polar variables and all four link rotations vary
freely; coincident sites/links are allowed on application. -/
noncomputable section
open Set Finset Matrix
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket PolarHaar BoostRadial BoostJet LQG.SpinFoam LQG.SpinFoam.Magnetic LQG.SpinFoam.Edge LQG.Kinematics.Graph
abbrev LocalPolar:=(Fin 4 → BConfig) × (Fin 4 → SU2)
def polarRead (g:ℝ)(n:ℕ)(d:Plane)(Y:LocalPolar):ℝ:=
 ((ringWord (fun k=>phi g n (G (frames (Y.1 k)) (corner d k))*Spin.D n (Y.2 k))).trace/((n:ℂ)+1)).re
def compactRead (n:ℕ)(Y:LocalPolar):ℝ:=(Spin.character n (Y.2 0*(Y.2 1*(Y.2 2*Y.2 3)))/((n:ℂ)+1)).re
def radiusCoord (p:Fin 4×Fin 7)(Y:LocalPolar):ℝ:=(Y.1 p.1 p.2).1
theorem coord_cont (p:Fin 4×Fin 7):Continuous (radiusCoord p):=continuous_fst.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_fst))
theorem local_read_cont (g:ℝ)(n:ℕ)(d:Plane):Continuous (polarRead g n d):=by
  have pc(k:Fin 4)(j:Half):Continuous (fun Y:LocalPolar=>pin (frames (Y.1 k)) j):=by
    induction j using Fin.cases with
    | zero=>exact continuous_const
    | succ j=>exact pos_cont.comp ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst))
  have ph:Continuous (phi g n):=continuous_matrix (physical_entry_cont _ _)
  have f(k:Fin 4):Continuous (fun Y:LocalPolar=>phi g n (G (frames (Y.1 k)) (corner d k))*Spin.D n (Y.2 k)):=
    (ph.comp ((pc k _).inv.mul (pc k _))).matrix_mul ((Spin.Dc n).comp ((continuous_apply k).comp continuous_snd))
  exact Complex.continuous_re.comp (((f 0).matrix_mul ((f 1).matrix_mul ((f 2).matrix_mul (f 3)))).matrix_trace.div_const _)
theorem compact_read_cont (n:ℕ):Continuous (compactRead n):=by
  have c(k:Fin 4):Continuous (fun Y:LocalPolar=>Y.2 k):=(continuous_apply k).comp continuous_snd
  exact Complex.continuous_re.comp (((Spin.Dc n).comp ((c 0).mul ((c 1).mul ((c 2).mul (c 3))))).matrix_trace.div_const _)
theorem local_zero (g:ℝ)(n:ℕ)(d:Plane)(Y:LocalPolar)(z:∀p,radiusCoord p Y=0):
 polarRead g n d Y=compactRead n Y:=by
  have one(k:Fin 4)(j:Half):pin (frames (Y.1 k)) j=1:=by
    induction j using Fin.cases with
    | zero=>rfl
    | succ j=>have h:(Y.1 k j).1=0:=z (k,j);simp [pin,frames,pos,boost,h,cartan_zero,Edge.embed]
  simp [polarRead,compactRead,G,one,phi_one,ringWord,←Spin.Dmul,Spin.character]
def patchBox:Set LocalPolar:=(Set.univ.pi fun _:Fin 4=>Set.univ.pi fun _:Fin 7=>Icc (-1:ℝ) 1×ˢ(Set.univ:Set SU2))×ˢ(Set.univ:Set (Fin 4→SU2))
theorem patch_compact:IsCompact patchBox:= (isCompact_univ_pi (fun _:Fin 4=>isCompact_univ_pi (fun _:Fin 7=>isCompact_Icc.prod isCompact_univ))).prod isCompact_univ
theorem patch_read_gap (g:ℝ)(n:ℕ)(d:Plane){e:ℝ}(ep:0<e):
 ∃b:ℝ,0 < b ∧ ∀Y:LocalPolar,e ≤ |polarRead g n d Y-compactRead n Y| → ∃p,b ≤ |radiusCoord p Y|:=by
  let E:Set LocalPolar:={Y|e ≤ |polarRead g n d Y-compactRead n Y|}
  have ec:IsClosed E:=isClosed_le continuous_const ((local_read_cont g n d).sub (compact_read_cont n)).abs
  let f(p:Fin 4×Fin 7)(Y:LocalPolar):=1-|radiusCoord p Y|
  have f1(p:Fin 4×Fin 7)(Y:LocalPolar):f p Y ≤ 1:=sub_le_self _ (abs_nonneg _)
  have notpeak(Y:LocalPolar)(h:Y∈patchBox∩E):¬∀p,f p Y=1:=by
    intro all
    have z(p):radiusCoord p Y=0:=by apply abs_eq_zero.mp;have eq:=all p;dsimp [f] at eq;linarith
    have e0:=h.2;change e ≤ |_ - _| at e0;rw [local_zero g n d Y z,sub_self,abs_zero] at e0;exact ep.not_ge e0
  obtain ⟨c,c1,h⟩:=FiniteRead.compact_separates (f:=f) (fun p=>continuous_const.sub (coord_cont p).abs) f1 (patch_compact.inter_right ec) notpeak
  refine ⟨min 1 (1-c),lt_min zero_lt_one (sub_pos.mpr c1),?_⟩;intro Y bad
  by_cases box:Y∈patchBox
  · obtain ⟨p,bp⟩:=h Y ⟨box,bad⟩;refine ⟨p,(min_le_right ..).trans ?_⟩;dsimp [f] at bp;linarith
  · by_contra! H;apply box
    refine ⟨?_,Set.mem_univ _⟩;intro k _ i _;have a:=((H (k,i)).le.trans (min_le_left 1 (1-c)))
    exact ⟨abs_le.mp a,Set.mem_univ _⟩
#print axioms patch_read_gap
end LQG.Continuum.HanBulk
