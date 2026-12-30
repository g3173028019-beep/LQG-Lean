import LQG.Continuum.HanCrossingGram
import LQG.Continuum.HanVacuumLowerRate
/-! One four-corner template for every oriented spacetime plaquette.
The near-identity Haar neighborhood must be chosen BEFORE the lattice
or its number of sites; correlations between coincident corners are OK. -/
noncomputable section
open Filter Set Finset Matrix
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket HanReflect LQG.SpinFoam LQG.SpinFoam.Magnetic
def cellRead (g:ℝ)(d:Plane)(i:ℕ)(Y:Fin 4 → CubeStar.Config):ℝ:=
 ((ringWord (fun k=>matAt g (i+1) (Y k) (corner d k).1 (corner d k).2)).trace/(((i+1:ℕ):ℂ)+1)).re
theorem cell_physical {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(g:ℝ)(v:V)(d:Plane)(i:ℕ)(X:CubeStar.Field V):
 cellRead g d i (fun k=>X (v+siteStep δ d k))=rows δ g v d X i:=by
  unfold cellRead rows readSpin ringWord;simp only [pure_factor]
theorem cell_unit (g:ℝ)(d:Plane)(i:ℕ):cellRead g d i 1=1:=by
  have h:=cell_physical (fun _=>0:Axis→ZMod 1) g 0 d i (1:CubeStar.Field (ZMod 1));exact h.trans (rows_unit ..)
theorem cell_cont (g:ℝ)(d:Plane)(i:ℕ):Continuous (cellRead g d i):=by
  apply Complex.continuous_re.comp;apply Continuous.div_const;apply Continuous.matrix_trace
  have e(k:Fin 4):Continuous (fun Y:Fin 4 → CubeStar.Config=>matAt g (i+1) (Y k) (corner d k).1 (corner d k).2):=entry_mat .. 
  exact (e 0).matrix_mul ((e 1).matrix_mul ((e 2).matrix_mul (e 3)))
theorem common_cell (g:ℝ)(L:ℕ){a:ℝ}(a1:a<1):
 ∃B:Set CubeStar.Config,IsOpen B ∧ (1:Config)∈B ∧
 ∀Y:Fin 4 → CubeStar.Config,(∀k,Y k∈B)→∀(d:Plane)(i:ℕ),i≤3*L+1→a<cellRead g d i Y:=by
  let E:Set (Fin 4 → CubeStar.Config):=⋂j:Plane×Fin (3*L+2),{Y|a<cellRead g j.1 j.2.val Y}
  have op:IsOpen E:=isOpen_iInter_of_finite (fun j=>isOpen_lt continuous_const (cell_cont ..))
  have x:(1:Fin 4 → CubeStar.Config)∈E:=Set.mem_iInter.mpr (fun j=>by change a<cellRead g j.1 j.2.val 1;simpa only [cell_unit] using a1)
  have N:=op.mem_nhds x;rw [nhds_pi] at N
  obtain ⟨I,_,T,nb,sub⟩:=Filter.mem_pi.mp N
  let B:Set CubeStar.Config:=⋂k:Fin 4,interior (T k)
  have bop:IsOpen B:=isOpen_iInter_of_finite fun k=>isOpen_interior
  have b0:(1:Config)∈B:=Set.mem_iInter.mpr (fun k=>mem_interior_iff_mem_nhds.mpr (nb k))
  refine ⟨B,bop,b0,?_⟩;intro Y h d i hi
  have inc:Y∈I.pi T:=fun k _=>interior_subset (Set.mem_iInter.mp (h k) k)
  exact Set.mem_iInter.mp (sub inc) (d,⟨i,by omega⟩)
#print axioms common_cell
end LQG.Continuum.HanBulk
