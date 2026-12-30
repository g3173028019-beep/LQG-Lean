import LQG.Continuum.CenteredEnsemble
/-! The finite-volume off-center probability controls actual violations of
the dual vortex sheet closure equation, not only a coordinate proxy.
Periodic links are lifted to the already proved arbitrary four-lattice
Bianchi statement; this neither trivializes their flux class nor assumes
plaquettes are independent. -/
noncomputable section
open Real Matrix Filter Set MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue

theorem center_radius_sq (g:SU2):
    opdist g (center (negative g))^2=2*(1-|su2HalfTr g|):=by
  by_cases h:su2HalfTr g<0
  · have htt:su2HalfTr (Lightlike.SU2.negOne*g)= -su2HalfTr g:=by
      change ((Lightlike.SU2.negOne.val*g.val) 0 0).re= -su2HalfTr g
      simp [Lightlike.SU2.negOne_coe,su2HalfTr]
    have hd:opdist (Lightlike.SU2.negOne*g) 1=opdist g Lightlike.SU2.negOne:=by
      calc _=opdist (Lightlike.SU2.negOne*g) (Lightlike.SU2.negOne*Lightlike.SU2.negOne):=by
               rw [←pow_two,neg_square]
           _=_:=by
              change ‖Lightlike.SU2.negOne.val*g.val-Lightlike.SU2.negOne.val*Lightlike.SU2.negOne.val‖=_
              rw [←mul_sub,CStarRing.norm_mem_unitary_mul _ (Matrix.mem_specialUnitaryGroup_iff.mp Lightlike.SU2.negOne.2).1];rfl
    simpa [LQG.Continuum.Cube.center,negative,h,abs_of_neg h,htt,hd] using sq_opdist_id (Lightlike.SU2.negOne*g)
  · simpa [LQG.Continuum.Cube.center,negative,h,abs_of_nonneg (not_lt.mp h)] using sq_opdist_id g

theorem rho_cut {g:SU2} (h:(17:ℝ)/18 < |su2HalfTr g|) : opdist g (center (negative g))<1/3:=by
  nlinarith [center_radius_sq g]

theorem oriented_planes (i j:Dir) (h:i<j):∃ n:Fin 6,planes n=(i,j):=by decide +revert
theorem reverse_face {l:ℕ} (U:Assignment l) (x:Lattice l) (i j:Dir):
    evaluate U x j i=(evaluate U x i j)⁻¹:=by simp [evaluate,square]

theorem uniform_close {l:ℕ} (U:Config l) (h:U∉defect l (17/18)) (x:Lattice l) (i j:Dir):
    opdist (evaluate (asLinks U) x i j) (center (negative (evaluate (asLinks U) x i j)))<1/3:=by
  have hpos (v w:Dir) (hv:v<w):(17:ℝ)/18 < |su2HalfTr (evaluate (asLinks U) x v w)|:=by
    obtain ⟨q,hq⟩:=oriented_planes v w hv
    have hg:¬|su2HalfTr (faceAt U (x,q))| ≤ 17/18:=fun hc=>h (mem_iUnion.mpr ⟨(x,q),hc⟩)
    simpa [faceAt,hq] using lt_of_not_ge hg
  apply rho_cut
  rcases lt_trichotomy i j with hij|hij|hij
  · exact hpos i j hij
  · subst j;norm_num [evaluate,square,su2HalfTr]
  · rw [reverse_face (asLinks U) x j i];exact hpos j i hij

def periodicSite {l:ℕ} (x:Lattice l) (y:Site):Lattice l:=fun i=>x i+(y i:Cycle l)
theorem periodic_zero {l:ℕ} (x:Lattice l):periodicSite x 0=x:=by funext j;simp [periodicSite]
theorem periodic_step {l:ℕ} (x:Lattice l) (y:Site) (i:Dir):
    periodicSite x (y+axis i)=next (periodicSite x y) i:=by
  funext j;by_cases he:j=i
  · subst j;simp [periodicSite,next,axis,add_assoc]
  · simp [periodicSite,next,axis,Pi.single_eq_of_ne he]
def pull {l:ℕ} (U:Config l) (x:Lattice l):GaugeField:=fun y i=>U (periodicSite x y,i)
theorem pull_face {l:ℕ} (U:Config l) (x:Lattice l) (y:Site) (i j:Dir):
    squareAt (pull U x) y i j=evaluate (asLinks U) (periodicSite x y) i j:=by
  simp [squareAt,pull,evaluate,asLinks,periodic_step]
def measured {l:ℕ} (U:Config l) (x:Lattice l) (i j:Dir):ZMod 2:=
  bitCount (negative (evaluate (asLinks U) x i j))
def charge {l:ℕ} (U:Config l) (x:Lattice l) (i j k:Dir):ZMod 2:=
  measured U (next x i) j k+measured U x j k+measured U (next x j) i k+
  measured U x i k+measured U (next x k) i j+measured U x i j
def openSheet (l:ℕ):Set (Config l):={U|∃x i j k,charge U x i j k≠0}
theorem vanishing_charge {l:ℕ} {U:Config l} (h:U∉defect l (17/18)) (x:Lattice l) (i j k:Dir):
    charge U x i j k=0:=by
  have hc (y:Site) (v w:Dir):opdist (squareAt (pull U x) y v w) (center (negative (squareAt (pull U x) y v w)))<1/3:=by
    rw [pull_face];exact uniform_close U h _ _ _
  have hv:=vortex_sheet_closed (pull U x) hc 0 i j k
  have hp (v:Dir):periodicSite x (axis v)=next x v:=by simpa only [zero_add,periodic_zero] using periodic_step x 0 v
  simpa only [charge,d2,flux,pull_face,periodic_zero,zero_add,hp,measured] using hv

theorem open_subset (l:ℕ):openSheet l ⊆ defect l (17/18):=by
  rintro U ⟨x,i,j,k,hn⟩;by_contra h;exact hn (vanishing_charge h x i j k)
#print axioms center_radius_sq
#print axioms uniform_close
#print axioms vanishing_charge
#print axioms open_subset
end LQG.Continuum.Sheet
