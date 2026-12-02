import PEqualNP.MetaComplexity.Helpers.Elim
import PEqualNP.MetaComplexity.Helpers.PermInputs
import PEqualNP.Outside.V_meta_124024__k12
import PEqualNP.Outside.V_meta_123935__k11

import PEqualNP.Outside.V_meta_124596__k16
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Represents (Represents oneEach)
open PEqualNP.MetaComplexity.Helpers (gate_elim)
open PEqualNP.MetaComplexity.Helpers.PermInputs (relabel_size)

namespace PlutoResearch.Elimination

abbrev Input (n : Nat) := Fin n → Bool
private def rc {n : Nat} (a b : Fin n) : Input (n+n) :=
  fun i => decide (i.val = a.val ∨ i.val = n+b.val)
private def bits (n v : Nat) : Input n := fun i => v.testBit i.val
private def tab (v : Nat) {n : Nat} (a b : Fin n) := v.testBit (n*a.val+b.val)
private def Fits (v : Nat) (f : Input 10 → Bool) :=
  ∀ a b : Fin 5, f (rc a b) = tab v a b
private def cut {n : Nat} (f : Input (n+1) → Bool) : Input n → Bool :=
  fun y => f (Fin.snoc y false)
private def dep {n : Nat} (f : Input (n+1) → Bool) :=
  ∃ x, f (Function.update x (Fin.last n) (!(x (Fin.last n)))) ≠ f x
private def nc {n : Nat} (f : Input n → Bool) := ∃ a b, f a ≠ f b
private theorem grow {n s : Nat} {f : Input n → Bool} (h : HasCircuitSize n f s) :
    HasCircuitSize n f (s+1) := by
  obtain ⟨C,hf,hs,hr⟩ := h
  exact ⟨C,hf,by omega,hr⟩
private theorem ncUp {n : Nat} {f : Input (n+1) → Bool} (h : nc (cut f)) : nc f := by
  obtain ⟨a,b,ne⟩ := h
  exact ⟨Fin.snoc a false,Fin.snoc b false,ne⟩
private theorem dropFree {n s : Nat} {f : Input (n+2) → Bool}
    (hn : nc (cut f)) (hs : HasCircuitSize (n+2) f s) : HasCircuitSize (n+1) (cut f) s := by
  by_cases hd : dep f
  · exact gate_elim (n+1) f false s hd hn (grow hs)
  · let p : Fin (n+2) → Fin (n+1) := Fin.lastCases 0 id
    have rename := relabel_size p f s hs
    have he : (fun x : Input (n+1) => f (x ∘ p)) = cut f := by
      funext x
      let y := x ∘ p
      have same : ∀ i : Fin (n+1), y i.castSucc = x i := by
        intro i; simp [y,p]
      by_cases hl : y (Fin.last (n+1)) = false
      · have e : y = Fin.snoc x false := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hl,same]
        exact congrArg f e
      · have e : Function.update y (Fin.last (n+1)) (!(y (Fin.last (n+1)))) = Fin.snoc x false := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hl,same]
        have ne : f (Function.update y (Fin.last (n+1)) (!(y (Fin.last (n+1))))) = f y := by
          by_contra nn; exact hd ⟨y,nn⟩
        exact ne.symm.trans (congrArg f e)
    rw [he] at rename; exact rename

private theorem inputs5 : ∀ a b : Fin 5, List.ofFn (rc a b) = oneEach a b := by decide +kernel
private theorem inputs6 : ∀ a b : Fin 6, List.ofFn (rc a b) = oneEach a b := by decide +kernel

private theorem lbA {f : Input 10 → Bool} (fit : Fits 25873899 f) : ¬HasCircuitSize 10 f 11 := by
  rintro ⟨c,hf,hs,he⟩
  apply PEqualNP.Outside.V_meta_124024__k12_aux.refute_core c hf hs
  intro i j; rw [← inputs5 i j]; exact (he _).trans (fit i j)

private theorem lbB {f : Input 10 → Bool} (fit : Fits 21612047 f) : ¬HasCircuitSize 10 f 10 := by
  rintro ⟨c,hf,hs,he⟩
  have rep : Represents (fun (i j : Fin 5) => tab 21612047 i j) c := by
    intro i j; rw [← inputs5 i j]; exact (he _).trans (fit i j)
  exact PEqualNP.Outside.V_meta_123935__k11.iroot c.size (Nat.lt_succ_of_le hs)
    (PEqualNP.Outside.V_meta_123935__k11.bridge c hf rep)

private theorem nc5 {T : Nat} {f : Input 10 → Bool} (fit : Fits T f)
    (hd : tab T (0 : Fin 5) 0 ≠ tab T (0 : Fin 5) 4) : nc f := by
  exact ⟨rc (0 : Fin 5) 0,rc (0 : Fin 5) 4,fun e => hd ((fit 0 0).symm.trans (e.trans (fit 0 4)))⟩
private theorem independentLast {f : Input 12 → Bool}
    (fit : Fits 25873899 (cut (cut f))) (h : HasCircuitSize 12 f 12) : ¬dep f := by
  intro hd
  have q : nc (cut (cut f)) := nc5 fit (by decide)
  exact lbA fit (dropFree q (gate_elim 11 f false 11 hd (ncUp q) h))

private def pA : Fin 12 → Fin 12 := ![1, 0, 11, 3, 2, 4, 10, 9, 6, 7, 8, 5]
private def rA : Fin 5 → Fin 6 := ![1, 0, 4, 3, 5]
private def cA : Fin 5 → Fin 6 := ![5, 2, 3, 4, 1]
private theorem fitsA {f : Input 12 → Bool} (h : ∀ i j : Fin 6, f (rc i j) = tab 19975908733 i j) :
    Fits 25873899 (cut (cut (fun y => f (y ∘ pA)))) := by
  have a : ∀ i j : Fin 5, (Fin.snoc (Fin.snoc (rc i j) false) false ∘ pA) = rc (rA i) (cA j) := by decide +kernel
  have b : ∀ i j : Fin 5, tab 19975908733 (rA i) (cA j) = tab 25873899 i j := by decide +kernel
  intro i j; change f _ = _; rw [a i j]; exact (h _ _).trans (b i j)

private def pS : Fin 12 → Fin 12 := ![1, 0, 10, 3, 2, 4, 11, 9, 6, 7, 8, 5]
private def rS : Fin 5 → Fin 6 := ![1, 0, 4, 3, 5]
private def cS : Fin 5 → Fin 6 := ![5, 2, 3, 4, 1]
private theorem fitsS {f : Input 12 → Bool} (h : ∀ i j : Fin 6, f (rc i j) = tab 19975908733 i j) :
    Fits 25873899 (cut (cut (fun y => f (y ∘ pS)))) := by
  have a : ∀ i j : Fin 5, (Fin.snoc (Fin.snoc (rc i j) false) false ∘ pS) = rc (rS i) (cS j) := by decide +kernel
  have b : ∀ i j : Fin 5, tab 19975908733 (rS i) (cS j) = tab 25873899 i j := by decide +kernel
  intro i j; change f _ = _; rw [a i j]; exact (h _ _).trans (b i j)

private def pB : Fin 12 → Fin 12 := ![0, 11, 1, 3, 2, 4, 8, 9, 10, 6, 7, 5]
private def rB : Fin 5 → Fin 6 := ![0, 2, 4, 3, 5]
private def cB : Fin 5 → Fin 6 := ![5, 3, 4, 0, 1]
private theorem fitsB {f : Input 12 → Bool} (h : ∀ i j : Fin 6, f (rc i j) = tab 19975908733 i j) :
    Fits 21612047 (cut (cut (fun y => f (y ∘ pB)))) := by
  have a : ∀ i j : Fin 5, (Fin.snoc (Fin.snoc (rc i j) false) false ∘ pB) = rc (rB i) (cB j) := by decide +kernel
  have b : ∀ i j : Fin 5, tab 19975908733 (rB i) (cB j) = tab 21612047 i j := by decide +kernel
  intro i j; change f _ = _; rw [a i j]; exact (h _ _).trans (b i j)

theorem lowerThirteen (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (fun (i j : Fin 6) => tab 19975908733 i j) C) : 13 ≤ C.size := by
  by_contra! small
  let f : Input 12 → Bool := fun x => C.eval (List.ofFn x)
  have size : HasCircuitSize 12 f 12 := ⟨C,fan,by omega,fun _ => rfl⟩
  have truth : ∀ i j : Fin 6, f (rc i j) = tab 19975908733 i j := by
    intro i j; change C.eval _ = _; rw [inputs6]; exact rep i j
  have hA := independentLast (fitsA truth) (relabel_size pA f 12 size)
  have hS := independentLast (fitsS truth) (relabel_size pS f 12 size)
  let g : Input 12 → Bool := fun x => f (x ∘ pB)
  have fit : Fits 21612047 (cut (cut g)) := fitsB truth
  have hnc := nc5 fit (by decide)

  have d0 : dep g := by
    refine ⟨bits 12 2304, ?_⟩
    have irrelevant : f ((Function.update (bits 12 3072) (Fin.last 11) (!((bits 12 3072) (Fin.last 11)))) ∘ pA) = f ((bits 12 3072) ∘ pA) := by
      by_contra neq; exact hA ⟨bits 12 3072, neq⟩
    have e1 : (Function.update (bits 12 2304) (Fin.last 11) (!((bits 12 2304) (Fin.last 11)))) ∘ pB = (Function.update (bits 12 3072) (Fin.last 11) (!((bits 12 3072) (Fin.last 11)))) ∘ pA := by decide +kernel
    have e2 : (bits 12 3072) ∘ pA = rc (2 : Fin 6) 0 := by decide +kernel
    have e3 : (bits 12 2304) ∘ pB = rc (1 : Fin 6) 0 := by decide +kernel
    change f ((Function.update (bits 12 2304) (Fin.last 11) (!((bits 12 2304) (Fin.last 11)))) ∘ pB) ≠ f ((bits 12 2304) ∘ pB)
    rw [e1,irrelevant,e2,e3,truth,truth]; decide

  have d1 : dep (cut g) := by
    refine ⟨bits 11 1028, ?_⟩
    have irrelevant : f ((Function.update (bits 12 2052) (Fin.last 11) (!((bits 12 2052) (Fin.last 11)))) ∘ pS) = f ((bits 12 2052) ∘ pS) := by
      by_contra neq; exact hS ⟨bits 12 2052, neq⟩
    have e1 : (Fin.snoc (Function.update (bits 11 1028) (Fin.last 10) (!((bits 11 1028) (Fin.last 10)))) false) ∘ pB = (Function.update (bits 12 2052) (Fin.last 11) (!((bits 12 2052) (Fin.last 11)))) ∘ pS := by decide +kernel
    have e2 : (bits 12 2052) ∘ pS = rc (4 : Fin 6) 0 := by decide +kernel
    have e3 : (Fin.snoc (bits 11 1028) false) ∘ pB = rc (4 : Fin 6) 2 := by decide +kernel
    change f ((Fin.snoc (Function.update (bits 11 1028) (Fin.last 10) (!((bits 11 1028) (Fin.last 10)))) false) ∘ pB) ≠ f ((Fin.snoc (bits 11 1028) false) ∘ pB)
    rw [e1,irrelevant,e2,e3,truth,truth]; decide

  have smaller := gate_elim 11 g false 11 d0 (ncUp hnc) (relabel_size pB f 12 size)
  exact lbB fit (gate_elim 10 (cut g) false 10 d1 hnc smaller)
end PlutoResearch.Elimination

namespace PlutoResearch.L124974
open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.or, [7, 17]⟩,
    ⟨.or, [2, 19]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.not, [22]⟩,
    ⟨.or, [19, 21]⟩,
    ⟨.and, [23, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourteenGates :
    ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
        Nat.testBit 19975908733 (6 * i.val + j.val)) C := by
  refine ⟨candidate, ?_, ?_, by decide, by decide, ?_⟩
  · intro g hg
    simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have hb : ∀ j : Fin candidate.gates.length,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt candidate j.val).inputs,
          i < 12 + j.val := by decide +kernel
    intro j hj
    exact hb ⟨j, hj⟩
  · decide +kernel

/-- A circuit with one negation saves at least two gates against every
monotone circuit representing this table on the promised inputs. -/
theorem saving :
    ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C = 1 ∧ C.size = 14 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
        Nat.testBit 19975908733 (6*i.val+j.val)) C ∧
      ∀ D : Circuit, PEqualNP.MetaComplexity.Monotone2 D →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 D →
        PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
          Nat.testBit 19975908733 (6*i.val+j.val)) D → C.size + 2 ≤ D.size := by
  refine ⟨candidate, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, candidate]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · intro D hm hb hr
    have h := PEqualNP.Outside.V_meta_124596__k16_aux.lower D hm hb hr
    have hc : candidate.size = 14 := by decide
    omega

end PlutoResearch.L124974
