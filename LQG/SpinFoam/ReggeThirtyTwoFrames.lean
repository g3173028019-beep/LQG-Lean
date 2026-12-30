import LQG.SpinFoam.CompactReggeSeparation
import LQG.SpinFoam.PhysicalGroupTriple
import LQG.SpinFoam.PhysicalLiftMultiplicity

/-! The finite family used for patch separation contains exactly 32
distinct four-frame tuples, not 32 copies at one stationary point.
Changing an SL₂ center sign leaves XX† unchanged. The two Regge
orientation partners instead exchange its diagonal entries at an actual
boosted side node of the measured simplex. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian SpinLift Set Benchmark
noncomputable section
abbrev LiftIndex:=Bool × (Fin 4→Bool)
def branchRef(o:Bool)(i:Fin 4):Frame:=if o then parityFrame (frames i.succ) else frames i.succ
def centers(t:LiftIndex):Fin 4→Frame:=lifts (branchRef t.1) t.2
theorem sign_gram(X:Frame)(b:Bool):boostGram (X*centralFrame b)=boostGram X:=by
  cases b <;>simp [centralFrame,boostGram,conjTranspose_neg]
theorem side_gram_diff:boostGram (parityFrame (frames 1))≠boostGram (frames 1):=by
  have P:boostGram (parityFrame (frames 1))=(boostGram (frames 1)).adjugate:=congrArg (fun X:Frame=>X.val) (parityGramFrame (frames 1))
  rw [P,frames_gram];intro h
  have H:=congrArg (fun A:Mat2=>(A 0 0).re) h
  have n:normal 1=(Real.sqrt 22)⁻¹ • sideN 0:=rfl
  norm_num [hermitianFour,n,sideN,Benchmark.corner,adjugate_fin_two_of] at H
  linarith [show (0:ℝ)<Real.sqrt 22 from Real.sqrt_pos.mpr (by norm_num)]
theorem distinct_frames:Function.Injective centers:=by
  rintro ⟨o,a⟩ ⟨v,b⟩ eq
  have H:=congrArg (fun G:Fin 4→Frame=>boostGram (G 0)) eq
  change boostGram (branchRef o 0*centralFrame (a 0))=boostGram (branchRef v 0*centralFrame (b 0)) at H
  simp only [sign_gram] at H
  cases o <;>cases v
  · exact congrArg (Prod.mk false) (lifts_injective _ eq)
  · exact False.elim (side_gram_diff H.symm)
  · exact False.elim (side_gram_diff H)
  · exact congrArg (Prod.mk true) (lifts_injective _ eq)
theorem centre_frame(a:Tet):centre frames a=frames a:=by simp [centre,benchmark_base]
theorem signed_lift(X Y:Frame):Signed X Y ↔ ∃b:Bool,X=Y*centralFrame b:=by
  constructor
  · rintro (eq|eq)
    · exact ⟨false,by simpa [centralFrame] using eq⟩
    · exact ⟨true,by simpa [centralFrame] using eq⟩
  · rintro ⟨b,eq⟩;cases b
    · exact Or.inl (by simpa [centralFrame] using eq)
    · exact Or.inr (by simpa [centralFrame] using eq)
theorem centers_complete:reggeFrames=Set.range centers:=by
  ext G;constructor
  · rintro (left|right)
    · have h(i:Fin 4):∃b:Bool,G i=branchRef false i*centralFrame b:= (signed_lift ..).mp (by simpa only [firstFree,centre_frame,branchRef,Bool.false_eq_true,if_false] using left i.succ)
      choose b hb using h;exact ⟨(false,b),funext (fun i=>(hb i).symm)⟩
    · have h(i:Fin 4):∃b:Bool,G i=branchRef true i*centralFrame b:=(signed_lift ..).mp (by simpa only [firstFree,centre_frame,branchRef,if_true] using right i.succ)
      choose b hb using h;exact ⟨(true,b),funext (fun i=>(hb i).symm)⟩
  · rintro ⟨⟨o,b⟩,rfl⟩;cases o
    · left;intro a;refine Fin.cases ?_ (fun i=>?_) a
      · rw [first0,centre_identity];left;rfl
      · rw [firstFree,centre_frame];exact (signed_lift ..).mpr ⟨b i,rfl⟩
    · right;intro a;refine Fin.cases ?_ (fun i=>?_) a
      · rw [first0,centre_identity,parity_compact compact_one];left;rfl
      · rw [firstFree,centre_frame];exact (signed_lift ..).mpr ⟨b i,rfl⟩
theorem regge_card:Fintype.card (Set.range centers)=32:=by
  rw [←Fintype.card_congr (Equiv.ofInjective centers distinct_frames)];decide
#print axioms centers_complete
#print axioms regge_card
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
