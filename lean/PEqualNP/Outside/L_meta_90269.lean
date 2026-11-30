import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_90269 : (∃ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 21 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) ∧ (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x)) := by
  refine ⟨fun j x => Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0)),
    fun j x => rfl, [⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [19, 18]⟩, ⟨.not, [3]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [24, 22]⟩], fun j => if (j : ℕ) < 18 then 5 + (j : ℕ) else 25, by decide, ?_, ?_, ?_, ?_⟩
  · have H : ∀ (k : Fin 21), ∀ a ∈ (([⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [19, 18]⟩, ⟨.not, [3]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [24, 22]⟩] : List PEqualNP.CircuitLowerBounds.Gate).get ⟨k.val, k.isLt⟩).inputs, a < 5 + k.val := by decide
    intro k g h a ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact H ⟨k, hk⟩ a ha
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i j hi hj
    have key : ∀ i : Fin 21, (([⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [19, 18]⟩, ⟨.not, [3]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [24, 22]⟩] : List PEqualNP.CircuitLowerBounds.Gate).get ⟨i.val, by simp⟩).op = PEqualNP.CircuitLowerBounds.GateOp.not → i.val = 18 := by
      intro i h
      fin_cases i <;> simp_all
    exact Fin.ext ((key ⟨i.val, i.isLt⟩ hi).trans (key ⟨j.val, j.isLt⟩ hj).symm)
  · decide +kernel
