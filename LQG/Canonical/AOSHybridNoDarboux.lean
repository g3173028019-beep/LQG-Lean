import LQG.Canonical.AOSHybridRegular
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
open Real Set Filter
open scoped Topology
def DarbouxOn (e q k r:ℝ) : Prop := ∃ (W:ℝ→ℝ) (C:ℝ),∀x∈Ioo 0 r,
 DifferentiableAt ℝ W x ∧
 rawAx k (pbSq e (chi e x)) (w e x) (u q x) = (W x)^2-tort e q W x+C ∧
 rawPo k (pbSq e (chi e x)) (w e x) (u q x) = (W x)^2+tort e q W x+C
private theorem right_derivatives {f g:ℝ→ℝ} (h:f=ᶠ[𝓝[>] (0:ℝ)] g):
 deriv f=ᶠ[𝓝[>] (0:ℝ)] deriv g := by
 obtain ⟨r,hr,hi⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp h
 filter_upwards [Ioo_mem_nhdsGT hr] with x hx
 have h':f=ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy=>hi hy)
 exact h'.deriv_eq
theorem no_ordinary_darboux {e q k r:ℝ} (he:0≤e) (hq:0≤q) (hk:0<k)
 (nonclass:0<e ∨ 0<q) (hr:0<r) : ¬DarbouxOn e q k r := by
 rintro ⟨W,C,h⟩
 have ne : 1+e≠0 := by positivity
 have wz: w e 0=0 := (horizon e q ne).1
 have du : ∀x,u q x≠0 := fun x=>(u_pos hq x).ne'
 have dz: 0<den k (w e 0) := by rw [wz];unfold den;positivity
 have gp:0<gapF k (w e 0) := by rw [wz,(gap_horizon hk).1];positivity
 have cw:ContinuousAt (w e) 0 := (w_slope e 0 ne).continuousAt
 have cg:ContinuousAt (fun x=>gapF k (w e x)) 0 := (gap_slope k _ dz.ne').continuousAt.comp cw
 have GP : ∀ᶠ x in 𝓝[>] (0:ℝ),0<gapF k (w e x) := (cg.eventually_const_lt gp).filter_mono nhdsWithin_le_nhds
 have X : ∀ᶠ x in 𝓝[>] (0:ℝ),0<x := self_mem_nhdsWithin
 have H : ∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ W x ∧ sigma e q k x=2*((W x)^2+C) ∧ delta e q k x=2*tort e q W x := by
   filter_upwards [Ioo_mem_nhdsGT hr] with x hx
   obtain ⟨hd,ax,po⟩:=h x hx
   have p:=pair_factor hk (w_pos he hx.1) (u_pos hq x)
   rw [←physical_root e x ne] at p
   refine ⟨hd,?_,?_⟩ <;> dsimp only [sigma,delta] <;> linarith only [p.1,p.2,ax,po]
 have hSigma : sigma e q k =ᶠ[𝓝[>] (0:ℝ)] (fun y=>2*((W y)^2+C)) := H.mono (fun x h=>h.2.1)
 have ident : Z e q k =ᶠ[𝓝[>] (0:ℝ)] (fun x=>2*W x) := by
   filter_upwards [H,X,GP,right_derivatives hSigma] with x hh hx hp hs
   have wx:=w_pos he hx
   have hd:den k (w e x)≠0 := by unfold den;positivity
   have j:=dressed_jet ne (du x) hd hp.ne'
   have dd:delta e q k x≠0 := div_ne_zero (mul_ne_zero wx.ne' hp.ne') (pow_ne_zero 2 (du x))
   have hds:deriv (sigma e q k) x=2*(2*W x*deriv W x) := by
     rw [hs];simpa using (((hh.1.hasDerivAt.pow 2).add_const C).const_mul 2).deriv
   apply mul_right_cancel₀ dd
   calc
    Z e q k x*delta e q k x = tort e q (sigma e q k) x := j
    _=2*W x*delta e q k x := by rw [hh.2.2];unfold tort;rw [hds];ring
 have need:(fun x=>u q x*deriv (Z e q k) x) =ᶠ[𝓝[>] (0:ℝ)] (fun x=>gapF k (w e x)) := by
   filter_upwards [H,X,right_derivatives ident] with x hh hx hhZ
   have wx: w e x≠0 := (w_pos he hx).ne'
   have dW: deriv (Z e q k) x=2*deriv W x := by rw [hhZ];exact (hh.1.hasDerivAt.const_mul 2).deriv
   calc
    u q x * deriv (Z e q k) x = ((u q x)^2/w e x)*(2*tort e q W x) := by
      rw [dW];unfold tort; field_simp [wx,du x] <;> ring
    _=((u q x)^2/w e x)*delta e q k x := by rw [hh.2.2]
    _=gapF k (w e x) := by unfold delta;field_simp [wx,du x] <;> ring
 have hZ:=Z_smooth (k:=k) ne (du 0) dz.ne' gp.ne'
 have cv:ContinuousAt (deriv (Z e q k)) 0 := (hZ.derivWithin (m:=0) (by norm_num)).continuousAt
 have a: Tendsto (fun x=>u q x*deriv (Z e q k) x) (𝓝[>] (0:ℝ)) (𝓝 (u q 0*deriv (Z e q k) 0)) := ((u_slope q 0).continuousAt.mul cv).continuousWithinAt
 have b:Tendsto (fun x=>gapF k (w e x)) (𝓝[>] (0:ℝ)) (𝓝 (gapF k (w e 0))) := cg.continuousWithinAt
 have eq:=tendsto_nhds_unique (a.congr' need) b
 rw [wz] at eq
 have pos:0< k*(k+2)*((e+e^2/2)*(1+q)+12*q)/(3*(1+q)) := by rcases nonclass with hh|hh <;> positivity
 linarith only [eq,jet_defect he hq hk,pos]
#print axioms no_ordinary_darboux
end
end LQG.Canonical.AOS.Hybrid
