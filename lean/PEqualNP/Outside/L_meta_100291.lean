import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100291

section
namespace GateEliminationCounterexample
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def net : Circuit := ⟨[⟨.and,[0,1]⟩, ⟨.and,[0,1]⟩, ⟨.or,[3,4]⟩],5⟩
local instance : NeZero net.gates.length := ⟨by decide⟩

def copies : Finset (Fin net.gates.length) := {0,1}
def merger : Finset (Fin net.gates.length) := {2}

theorem table : ∀ x : Fin 3 → Bool,
    net.eval (List.ofFn (Function.update x 2 false)) = (x 0 && x 1) := by decide +kernel

theorem inputs_agree : ∀ x : Fin 3 → Bool,
    let w := net.wires (List.ofFn (Function.update x 2 false))
    w.getD 5 false = w.getD 3 false ∧ w.getD 5 false = w.getD 4 false := by decide +kernel

theorem refutation : ¬ (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  intro claim
  have fan : FanInTwo net := by
    intro g hg
    simp only [net,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨Or.inl rfl,by decide⟩
    · exact ⟨Or.inl rfl,by decide⟩
    · exact ⟨Or.inr (Or.inl rfl),by decide⟩
  have negs : ∀ g ∈ net.gates, g.op = .not → g.inputs.length = 1 := by
    intro g hg
    simp only [net,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl <;> intro eq <;> cases eq
  obtain ⟨D, _, small, correct⟩ := claim 3 net 2 false merger copies fan negs
    ⟨fun _ => false, rfl⟩ (by decide +kernel) (by
      intro j hj
      have eq : j = 2 := by simpa [merger] using hj
      subst j
      exact Or.inr (Or.inr ⟨3,by decide,by decide,fun x => (inputs_agree x).1⟩)) (by
      intro p hp
      have h : p = 0 ∨ p = 1 := by simpa [copies] using hp
      rcases h with rfl | rfl
      · refine ⟨by decide,?_⟩
        intro k hk
        have eq : k = 2 := (by decide +kernel : ∀ k : Fin net.gates.length, 3 ∈ (net.gates.get k).inputs → k = 2) k hk
        subst k
        exact Or.inr ⟨by decide, Or.inr ⟨4,by decide,by decide,by decide,fun x => (inputs_agree x).2⟩⟩
      · refine ⟨by decide,?_⟩
        intro k hk
        have eq : k = 2 := (by decide +kernel : ∀ k : Fin net.gates.length, 4 ∈ (net.gates.get k).inputs → k = 2) k hk
        subst k
        exact Or.inr ⟨by decide, Or.inr ⟨3,by decide,by decide,by decide,fun x => (inputs_agree x).1⟩⟩)
  have sK : merger.card = 1 := by decide +kernel
  have sP : copies.card = 2 := by decide +kernel
  have sz : net.size = 3 := rfl
  rw [sK,sP,sz] at small
  have zero : D.gates.length = 0 := by change D.gates.length + 1 + 2 ≤ 3 at small; omega
  have target (x : Fin 3 → Bool) : D.eval (List.ofFn x) = (x 0 && x 1) :=
    (correct x).trans (table x)
  obtain ⟨gs,o⟩ := D
  change gs.length = 0 at zero
  have eq : gs = [] := List.length_eq_zero_iff.mp zero
  subst gs
  cases o with
  | zero => exact Bool.noConfusion (target (fun i => decide (i = 0)))
  | succ o =>
    cases o with
    | zero => exact Bool.noConfusion (target (fun i => decide (i = 1)))
    | succ o =>
      cases o with
      | zero => exact Bool.noConfusion (target (fun i => decide (i ≠ 2)))
      | succ o =>
        have h := target (fun _ => true)
        change ([true,true,true] : List Bool).getD (o+3) false = true at h
        rw [List.getD_eq_default _ _ (by simp)] at h
        contradiction

end GateEliminationCounterexample
end

end PEqualNP.Outside.L_meta_100291

theorem PEqualNP.Outside.L_meta_100291 : (¬ (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈ (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool, D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b)))) :=
  PEqualNP.Outside.L_meta_100291.GateEliminationCounterexample.refutation
