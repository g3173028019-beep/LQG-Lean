import LQG.Canonical.ChangingSpinFullWordHilbert
import LQG.Canonical.ChangingSpinWallSpectrum
/-! Pass the full interior two-step observable to the actual infinite
operator by strong principal-section convergence on the ORIGINAL graph;
the bare limit, depth-one-shift limit and depth-two-shift limit agree only
after passage to infinity. This is not the unglued spin-one cone law. -/
namespace LQG.Canonical.ChangingSpinTree.WordCavity
noncomputable section
open Filter Finset HilbertCavity
open scoped InnerProductSpace Topology
abbrev state:Word:=[false,true]
def posWeight:ℂ:=ConeHP.kw L rates 1 true
def negWeight:ℂ:=ConeHP.kw L rates 1 false
def lastWeight:ℂ:=ConeHP.kw L rates 3 false

theorem constants : posWeight=1/24 ∧ negWeight=1/12 ∧ lastWeight=75/32:=by
  obtain ⟨a,b,c⟩:=FullWallWord.coefficients
  change ((ShellRates.rate 1 true:ℝ):ℂ)=1/24 ∧ ((ShellRates.rate 1 false:ℝ):ℂ)=1/12 ∧
    ((ShellRates.rate 3 false:ℝ):ℂ)=75/32
  rw [a,b,c];norm_num

private theorem shiftLimit {α:Type*}[TopologicalSpace α]{f:ℕ→α}{a:α}
    (h:Tendsto f atTop (𝓝 a))(k:ℕ):Tendsto (fun n=>f (n+k)) atTop (𝓝 a):=by
  apply h.comp;exact tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨b,by intro n hn;omega⟩

theorem polynomial_limit (g x y:ℝ)(hy:0<y)(u:H)
    (hu:(u,spectralZ x y •u+ket state)∈ChangingSpinTree.G g):
    let m:=HilbertWall.bare g x y hy;let D:=HilbertWall.den g x y hy
    let w:=spectralZ x y-(diagS g 1:ℂ)
    posWeight*D^2*(-u state)=posWeight*D*m+lastWeight*m^2*FullWallWord.dressedPlus w m m negWeight:=by
  let m:=HilbertWall.bare g x y hy;let D:=HilbertWall.den g x y hy
  let w:=spectralZ x y-(diagS g 1:ℂ)
  let V:ℕ→ℂ:=fun n=>GG g x y (n+1) 1
  let sep:=spectralZ x y-(HilbertWall.center g:ℂ)
  let dn:ℕ→ℂ:=fun n=>16-15*sep*V n
  let pn:ℕ→ℂ:=fun n=>G g x y (n+3) 1 (FullWallWord.marked (n+1)) (FullWallWord.marked (n+1))
  have f: Tendsto V atTop (𝓝 m):=by
    let a:=SpineGreen.operator g x y hy (ket [])
    have t:=fixed_word_limit g x y hy [] [] a (SpineGreen.operator_graph g x y hy (ket []))
    change Tendsto V atTop (𝓝 (-(a [])))
    apply t.congr';exact Eventually.of_forall (fun n=>(HilbertCavity.finite_identification g x y hy n).symm)
  have P:Tendsto pn atTop (𝓝 (-(u state))):=by
    have t:=shiftLimit (fixed_word_limit g x y hy state state u hu) 2
    apply t.congr';exact Eventually.of_forall (fun n=>(finite_identification g x y hy (n+2)
      (FullWallWord.marked (n+1)) (FullWallWord.marked (n+1))).symm)
  have dlim:Tendsto dn atTop (𝓝 D):=by
    change Tendsto (fun n=>(16:ℂ)-(15*sep)*V n) atTop (𝓝 (16-15*sep*m))
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul f)
  have next:=shiftLimit f 1;have next2:=shiftLimit f 2
  have plim:Tendsto (fun n=>FullWallWord.dressedPlus w (V (n+1)) (V (n+2)) negWeight)
      atTop (𝓝 (FullWallWord.dressedPlus w m m negWeight)):=by
    let h:=tendsto_const_nhds (x:=w) |>.sub ((tendsto_const_nhds (x:=negWeight)).mul next)
    exact ((h.pow 2).mul next2).sub h
  have left: Tendsto (fun n=>posWeight*(dn n)^2*pn n) atTop
      (𝓝 (posWeight*D^2*(-u state))):= ((tendsto_const_nhds.mul (dlim.pow 2)).mul P)
  have right: Tendsto (fun n=>posWeight*dn n*V n+lastWeight*(V n)^2*FullWallWord.dressedPlus w
      (V (n+1)) (V (n+2)) negWeight) atTop
      (𝓝 (posWeight*D*m+lastWeight*m^2*FullWallWord.dressedPlus w m m negWeight)):=
    (((tendsto_const_nhds.mul dlim).mul f)).add (((tendsto_const_nhds.mul (f.pow 2)).mul plim))
  have both(n:ℕ):posWeight*(dn n)^2*pn n=posWeight*dn n*V n+
      lastWeight*(V n)^2*FullWallWord.dressedPlus w (V (n+1)) (V (n+2)) negWeight:=by
    have ctr:15*HilbertWall.center g=16*diagS g 1-diagS g 2:=by unfold HilbertWall.center;ring
    have e:=FullWallWord.measured_identity J L (diagS g) x y (HilbertWall.center g) ctr hy
      complexHop square_complex (n+1)
    have eq1:ConeHP.upper L (x-diagS g 1) y=w:=by dsimp [ConeHP.upper,L,w,spectralZ];push_cast;ring
    have eq2:ConeHP.upper L x y-L.f (HilbertWall.center g)=sep:=by dsimp [ConeHP.upper,L,sep,spectralZ];ring
    dsimp only at e;rw [eq1,eq2] at e;exact e
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall both)) right

/-- This relation is to the true diagonal of the full interacting graph. -/
theorem actual_dressed (g x y:ℝ)(hy:0<y)(u:H)
    (hu:(u,spectralZ x y •u+ket state)∈ChangingSpinTree.G g):
    let m:=HilbertWall.bare g x y hy;let v:=HilbertWall.mOne g x y hy
    -u state=v+(225/4:ℂ)*(v*v)*FullWallWord.dressedPlus
      (spectralZ x y-(diagS g 1:ℂ)) m m (1/12):=by
  let m:=HilbertWall.bare g x y hy;let v:=HilbertWall.mOne g x y hy
  let D:=HilbertWall.den g x y hy;let w:=spectralZ x y-(diagS g 1:ℂ)
  have dz:D≠0:=HilbertWall.den_nonzero g x y hy
  have dv:D*v=m:=by change D*(m/D)=m;field_simp
  have e:=FullWallWord.reconstruct posWeight D lastWeight v m w negWeight (-u state)
    (by rw [constants.1];norm_num) dz dv (polynomial_limit g x y hy u hu)
  rw [constants.1,constants.2.1,constants.2.2] at e;norm_num at e ⊢;exact e
#print axioms polynomial_limit
#print axioms actual_dressed
end
end LQG.Canonical.ChangingSpinTree.WordCavity
