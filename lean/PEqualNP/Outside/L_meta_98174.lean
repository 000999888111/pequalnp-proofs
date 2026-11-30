import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98174_aux
open PEqualNP.CircuitLowerBounds

def C0 : Circuit :=
  { gates := [⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [2, 7]⟩,
      ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [7, 10]⟩,
      ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [9, 12]⟩], output := 13 }

theorem fin6 (P : (Fin 6 → Bool) → Prop)
    (h : ∀ b0 b1 b2 b3 b4 b5 : Bool, P ![b0, b1, b2, b3, b4, b5]) : ∀ x, P x := by
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _ _ _ _ _

theorem h_eval : ∀ x : Fin 6 → Bool, C0.eval (List.ofFn x) =
    Nat.testBit 18374403540092911274
      (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0) := by
  apply fin6
  simp only [Fin.sum_univ_six]
  decide

theorem h_wire : ∀ x : Fin 6 → Bool, (C0.wires (List.ofFn x)).getD 9 false =
    Nat.testBit 18374403540092911274
      (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 1 then 2 ^ j.val else 0) := by
  apply fin6
  simp only [Fin.sum_univ_six]
  decide

theorem h_mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem h_cone : ∃ S : Set ℕ, 9 ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 1) ∧
    (6 ≤ w → ∀ g ∈ C0.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S) := by
  refine ⟨(({0, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) : Set ℕ), by simp, ?_⟩
  intro w hw
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hw
  rcases hw with h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨by decide, ?_⟩ <;> intro _ g hg i hi _ <;>
    simp [C0] at hg <;> subst hg <;> simp at hi <;> simp <;> omega

end PEqualNP.Outside.L_meta_98174_aux

open PEqualNP.Outside.L_meta_98174_aux in
theorem PEqualNP.Outside.L_meta_98174 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 18374403540092911274 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 1) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 18374403540092911274 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 1 then 2 ^ j.val else 0)) :=
  ⟨C0, 9, h_mono, by decide, h_eval, by decide, h_cone, h_wire⟩
