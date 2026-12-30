import LQG.SpinFoam.LorentzNormalArea

/-! A rest-frame geometric criterion for arbitrary Lorentzian tetrahedron
normals, not just the 5:2 benchmark. An ordinary noncollinear triangle
of spatial normals kills both free sl₂(C) velocities. A cover of the four
moving tetrahedra by such pairs eliminates the entire vertex group mode.
No arbitrary-coordinate entry or generic complex determinant is assumed. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Finset Matrix Benchmark
open scoped Matrix
noncomputable section

theorem three_axis_nonzero {P Q R:Mat2}(d:(threeAxes P Q R).det≠0):P≠0 ∧ Q≠0 ∧ R≠0:=by
  refine ⟨?_,?_,?_⟩ <;>intro z <;>apply d <;>simp [threeAxes,z,det_fin_three]
theorem trace_remove_normal(N:Four):hermitianFour N-(N.1:ℂ) • 1=spaceAxis N.2:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [spaceAxis,hermitianFour,Matrix.one_apply,smul_eq_mul] <;>ring

theorem pair_normal_locked(N M:Four)(V W:Mat2)(tv:V.trace=0)(tw:W.trace=0)
  (nonparallel:0<areaSq N.2 M.2)
  (nv:V*hermitianFour N=hermitianFour N*V)(mw:W*hermitianFour M=hermitianFour M*W)
  (uvw:(V-W)*((hermitianFour N).adjugate*hermitianFour M)=((hermitianFour N).adjugate*hermitianFour M)*(V-W)):
  V=0 ∧ W=0:=by
  have d:=normal_ranks_nonzero N M nonparallel
  obtain ⟨n,m,p⟩:=three_axis_nonzero d
  have nx:=remove_trace V (hermitianFour N) (N.1:ℂ) nv
  have my:=remove_trace W (hermitianFour M) (M.1:ℂ) mw
  rw [trace_remove_normal] at nx my
  obtain ⟨s,S⟩:=traceless_commuter_nonzero V _ tv (spatial_normal_trace _) n nx
  obtain ⟨t,T⟩:=traceless_commuter_nonzero W _ tw (spatial_normal_trace _) m my
  obtain ⟨r,R⟩:=traceless_commuter_nonzero (V-W) _ (by simp [tv,tw]) (pair_trace N M) p (remove_trace _ _ (gramConst N M:ℂ) uvw)
  rw [S,T] at R
  obtain ⟨a,b⟩:=three_rigid _ _ _ d _ _ _ R
  simp [S,T,a,b]

def LockedNormals (G:Tet→Frame):Prop:=∀(V:Tet→Mat2),V 0=0→(∀i,(V i).trace=0)→
  (∀i j:Tet,i<j → (V i-V j)*normalPair (G i) (G j)=normalPair (G i) (G j)*(V i-V j))→V=0

def PairCover (N:Fin 4→Four):Prop:=∀i:Fin 4,∃j k:Fin 4,j<k ∧ (i=j ∨ i=k) ∧ 0<areaSq (N j).2 (N k).2
theorem rest_normal_rigidity(G:Tet→Frame)(N:Fin 4→Four)(base:boostGram (G 0)=1)(norms:∀i,boostGram (G i.succ)=hermitianFour (N i))
    (covers:PairCover N):LockedNormals G:=by
  intro V fixed tr glue
  have front(i:Fin 4):V i.succ*hermitianFour (N i)=hermitianFour (N i)*V i.succ:=by
    have h:=glue 0 i.succ (show (0:Fin 5) < i.succ from Nat.zero_lt_succ _)
    simp only [fixed,zero_sub,neg_mul,mul_neg,normalPair,base,adjugate_one,Matrix.one_mul,norms] at h
    simpa using h
  have each{j k:Fin 4}(jk:j<k)(area:0<areaSq (N j).2 (N k).2):V j.succ=0 ∧ V k.succ=0:=by
    apply pair_normal_locked _ _ _ _ (tr _) (tr _) area (front j) (front k)
    simpa only [normalPair,norms] using glue _ _ (Fin.succ_lt_succ_iff.mpr jk)
  funext i
  refine Fin.cases fixed (fun j=>?_) i
  obtain ⟨a,b,ab,which,area⟩:=covers j
  rcases which with rfl|rfl
  · exact (each ab area).1
  · exact (each ab area).2

#print axioms pair_normal_locked
#print axioms rest_normal_rigidity
end
end LQG.SpinFoam.GroupHessian
