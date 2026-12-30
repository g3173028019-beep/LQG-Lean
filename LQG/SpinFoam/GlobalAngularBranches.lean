import LQG.SpinFoam.AngularBranchMatching

/-! The six off-anchor faces enforce a *single* common branch. A pair
of known geometrically distinct solutions exhausts the anchored frame
solutions up to the four independent spin lifts, when the measured
corner entries and their four star rapidities are nondegenerate. -/
namespace LQG.SpinFoam.AngularTriangle
noncomputable section
def Star(R:Corners)(X:Tet→Frame)(s:Fin 4→ℂˣ):Prop:=∀i:Fin 4,X i.succ*R i.succ 0=R 0 i.succ*diag (s i)
theorem star_exists{R:Corners}{X:Tet→Frame}(x:X∈realization R):∃s,Star R X s:=by
  have h(i:Fin 4):∃k:ℂˣ,X i.succ*R i.succ 0=R 0 i.succ*diag k:=by
    obtain ⟨k,e⟩:=x.2 0 i.succ (Fin.succ_ne_zero _).symm;exact ⟨k,by simpa only [x.1,one_mul] using e⟩
  choose s hs using h;exact ⟨s,hs⟩
theorem no_mixed_nodes{R:Corners}{X Y Z:Tet→Frame}{u v:Fin 4→ℂˣ}
    (x:Matched R X)(y:Matched R Y)(hu:Star R Y u)(hv:Star R Z v)
    {i j:Fin 4}(ne:i≠j)(h0:(cb R j i).val 0 0≠0)(h1:(cb R j i).val 0 1≠0)
    (dv:(u j:ℂ)^2≠(v j:ℂ)^2)(l:Signed (X i.succ) (Y i.succ))(r:Signed (X j.succ) (Z j.succ)):False:=by
  have ne':i.succ≠j.succ:=fun h=>ne (Fin.succ_injective _ h)
  let P:=R i.succ j.succ;let Q:=R j.succ i.succ
  have a:RayCoset (Y j.succ*Q) (Y i.succ*P):=coset_symm (y _ _ ne')
  have b:RayCoset (Y i.succ*P) (X i.succ*P):=coset_symm (coset_of_signed l P)
  have c:RayCoset (X i.succ*P) (X j.succ*Q):=x _ _ ne'
  exact distinct_directions (hu j) (hv j) h0 h1 dv (coset_trans (coset_trans a b) (coset_trans c (coset_of_signed r Q)))
theorem all_same_branch{R:Corners}{Y Z:Tet→Frame}{u v:Fin 4→ℂˣ}
    (y:Y∈realization R)(z:Z∈realization R)(hu:Star R Y u)(hv:Star R Z v)
    (split:∀i:Fin 4,(u i:ℂ)^2≠(v i:ℂ)^2)
    (nd:∀i j:Fin 4,i≠j→plus (ca R i j) (cb R i j)≠0)
    (X:Tet→Frame)(x:X∈realization R):
    (∀a, Signed (X a) (Y a)) ∨ (∀a,Signed (X a) (Z a)):=by
  obtain ⟨s,hs⟩:=star_exists x
  have h(i:Fin 4):Signed (X i.succ) (Y i.succ) ∨ Signed (X i.succ) (Z i.succ):=by
    obtain ⟨j,ne⟩:=exists_ne i
    exact star_orientation i j ne.symm (nd i j ne.symm) x y z (hs i) (hu i) (hv i) (split i)
  have contra {i j:Fin 4}(ne:i≠j)(a:Signed (X i.succ) (Y i.succ))(b:Signed (X j.succ) (Z j.succ)):False:=by
    have c:=nd j i ne.symm;unfold plus at c
    have h0: (cb R j i).val 0 0≠0:=fun n=>c (by simp [n])
    have h1: (cb R j i).val 0 1≠0:=fun n=>c (by simp [n])
    exact no_mixed_nodes x.2 y.2 hu hv ne h0 h1 (split j) a b
  rcases h 0 with a|b
  · left;intro n;refine Fin.cases (Or.inl (x.1.trans y.1.symm)) (fun i=>?_) n
    by_cases e:i=0
    · rwa [e]
    · exact (h i).resolve_right (contra (Ne.symm e) a)
  · right;intro n;refine Fin.cases (Or.inl (x.1.trans z.1.symm)) (fun i=>?_) n
    by_cases e:i=0
    · rwa [e]
    · exact (h i).resolve_left (fun d=>contra e d b)
#print axioms all_same_branch
end
end LQG.SpinFoam.AngularTriangle
