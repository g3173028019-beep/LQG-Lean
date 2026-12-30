import LQG.Kinematics.AtomicFluxDictionary
/-! Classification on a genuine affine plane: a continuous, nonconstant
scalar profile admits *every* real as a normalizable eigenvalue of the
same maximal selfadjoint flux. A constant profile has a half-integer
lattice. Only continuity of the restriction to the surface is needed.
The two-puncture witnesses use the actual AL projective representation. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Joint
open SpinAxis
set_option backward.isDefEq.respectTransparency false
def IsFluxEigen (n:Plane) (d:Point→Direction) (a:Point→ℝ) (r:ℝ):Prop:=
  ∃v:(Spectrum.generator n d a).domain,v.val≠0 ∧ Spectrum.generator n d a v=(r:ℂ) • v.val

def atom {n:Plane} (p:Point) (hp:n p=0) (k:ℤ):Physical n :=
  ⟨Finsupp.single p k,fun x hx=>(Finset.mem_singleton.mp (Finsupp.support_single_subset hx)) ▸ hp⟩
theorem read_atom {n:Plane} (p:Point) (hp:n p=0) (k:ℤ) (a:Point→ℝ):
    readout (atom p hp k).val a=(k:ℝ)/2*a p :=
  Finsupp.sum_single_index (by simp)
def combine {n:Plane} (q k:Physical n):Physical n := by
  classical
  exact ⟨q.val+k.val,fun p hp=>(Finset.mem_union.mp (Finsupp.support_add hp)).elim (q.property p) (k.property p)⟩
theorem read_combine {n:Plane} (q k:Physical n) (a:Point→ℝ):
    readout (combine q k).val a=readout q.val a+readout k.val a :=
  Finsupp.sum_add_index' (by simp) (by intro p i l;push_cast;ring)

private theorem read_interval {n:Plane} {a:Point→ℝ} (ha:ContinuousOn a {p|n p=0})
    {p q:Point} (hp:n p=0) (hq:n q=0) (lt:a p<a q) (r:ℝ):
    ∃v:Physical n,readout v.val a=r := by
  let path:ℝ→Point:=AffineMap.lineMap p q
  have onpath (s:ℝ):n (path s)=0:=by simp [path,n.apply_lineMap,hp,hq]
  have continuous:Continuous (a ∘ path):=ha.comp_continuous AffineMap.lineMap_continuous (fun s=>onpath s)
  have gap:0<a q-a p:=sub_pos.mpr lt
  obtain ⟨k,hk⟩:=exists_nat_gt (|r|/(a q-a p))
  have kpos:0<(k:ℝ):=(div_nonneg (abs_nonneg _) gap.le).trans_lt hk
  have small:|r|/(k:ℝ)<a q-a p:=(div_lt_iff₀ kpos).mpr (by linarith [(div_lt_iff₀ gap).mp hk,mul_comm (k:ℝ) (a q-a p)])
  have m:a p+|r|/k∈Set.Icc ((a ∘ path) 0) ((a ∘ path) 1):=by
    simp only [Function.comp_apply,path,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one,Set.mem_Icc]
    constructor <;> linarith [div_nonneg (abs_nonneg r) kpos.le]
  obtain ⟨s,hs⟩:=intermediate_value_univ (f:=a ∘ path) 0 1 continuous m
  change a (path s)=a p+|r|/k at hs
  by_cases pos:0≤r
  · refine ⟨combine (atom (path s) (onpath s) (2*k)) (atom p hp (-(2*k))),?_⟩
    rw [read_combine,read_atom,read_atom,hs,abs_of_nonneg pos];push_cast;field_simp;ring
  · refine ⟨combine (atom (path s) (onpath s) (-(2*k))) (atom p hp (2*k)),?_⟩
    rw [read_combine,read_atom,read_atom,hs,abs_of_neg (lt_of_not_ge pos)];push_cast;field_simp;ring

theorem nonconstant_eigen (n:Plane) (d:Point→Direction) (a:Point→ℝ) (ha:ContinuousOn a {p|n p=0})
    {y:Point} (hy:0<n y) {p q:Point} (hp:n p=0) (hq:n q=0) (dst:a p≠a q) (r:ℝ):
    IsFluxEigen n d a r:=by
  apply (eigenvalue_iff n d a hy r).mpr
  rcases lt_or_gt_of_ne dst with lt|lt
  · exact read_interval ha hp hq lt r
  · exact read_interval ha hq hp lt r

theorem constant_eigen (n:Plane) (d:Point→Direction) (a:Point→ℝ) {p y:Point} (hp:n p=0) (hy:0<n y)
    (c:ℝ) (const:∀x,n x=0→a x=c) (r:ℝ):IsFluxEigen n d a r ↔ ∃m:ℤ,(m:ℝ)/2*c=r := by
  rw [IsFluxEigen,eigenvalue_iff n d a hy];constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q.val.sum (fun _ k=>k),?_⟩
    unfold readout Finsupp.sum
    push_cast
    rw [Finset.sum_div,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x hx=>by rw [const x (q.property x hx)])
  · rintro ⟨k,rfl⟩;exact ⟨atom p hp k,by rw [read_atom,const p hp]⟩
#print axioms nonconstant_eigen
#print axioms constant_eigen
end LQG.Kinematics.Graph.PL.Surface.Joint
