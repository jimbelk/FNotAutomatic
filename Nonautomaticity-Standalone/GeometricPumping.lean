import DepthPump
import PositionPump
import Bounds

noncomputable section
namespace Automaticity.Line
open FReal

variable {Q : Type} [Fintype Q] (M : DFA S Q)

/-- A pumped continuation. The two cycles can be repeated independently.
Only the returns with k ≤ n are used in the comparison argument. -/
structure Continuation (q : Q) (r u b v z : Word) (I : Cell) (a : ℕ) : Prop where
  first : u ≠ []
  second : v ≠ []
  loop₁ : M.evalFrom (M.evalFrom q r) u = M.evalFrom q r
  loop₂ : M.evalFrom (M.evalFrom q (r ++ u ++ b)) v = M.evalFrom q (r ++ u ++ b)
  accepts : ∀ n m, M.evalFrom q (r ++ copies u n ++ b ++ copies v m ++ z) ∈ M.accept
  pump : Pump I (ev u) (ev b) (ev v) a

def HasContinuation (q : Q) : Prop := ∃ r u b v z I a, Continuation M q r u b v z I a

omit [Fintype Q] in
theorem from_cuts {q : Q} {w z : Word} (acc : M.evalFrom q (w ++ z) ∈ M.accept)
    {i j r k : ℕ} (ij : i < j) (jr : j ≤ r) (rk : r < k) (kw : k ≤ w.length)
    (e : atCut M q w i = atCut M q w j) (f : atCut M q w r = atCut M q w k)
    {I : Cell} {a : ℕ}
    (p : Pump I (ev (segment w i j)) (ev (segment w j r)) (ev (segment w r k)) a) :
    HasContinuation M q := by
  obtain ⟨u,v,_,rep⟩ := pump_cuts M q w ij jr rk kw e f
  refine ⟨w.take i,segment w i j,segment w j r,segment w r k,w.drop k ++ z,I,a,
    u,v,?_,?_,?_,p⟩
  · exact (between M q w ij.le).trans e.symm
  · rw [split ij.le, split jr]
    exact (between M q w rk.le).trans f.symm
  · intro n m
    rw [← List.append_assoc,run_append,rep]
    rwa [run_append] at acc

/-- Geometric pumping for a finite automaton with the four standard letters. -/
theorem geometric_pumping {q : Q}
    (bad : Exceptional M (Excursion (Fintype.card Q ^ 2)) q) : HasContinuation M q := by
  obtain ⟨w,z,acc,fail⟩ := bad
  obtain ⟨x,dx,c,cw,d|t⟩ := excursion_failure fail
  · obtain ⟨l,start,finish,peak⟩ := depth_peak d
    obtain ⟨a,b,i,j,r,k,_,lt,_,o,h,ij,jr,rk,e,f⟩ :=
      paired_cuts (y := heights w x) (atCut M q w) (depth_step w dx) cw start finish peak
    obtain ⟨n,p⟩ := depth_pump dx o h lt
    exact from_cuts M acc ij jr rk o.right.le e f p
  · obtain ⟨s,l,sign,hl,start,finish,peak⟩ := signed_peak t
    obtain ⟨a,b,i,j,r,k,la,lt,_,o,h,ij,jr,rk,e,f⟩ :=
      paired_cuts (atCut M q w) (level_step sign w x) cw start finish peak
    obtain ⟨n,p⟩ := position_pump sign (hl.trans la) lt o h
    exact from_cuts M acc ij jr rk o.right.le e f p

end Automaticity.Line
