import PEqualNP.Defs

/-!
# L-meta-58286

A fan-in-two AND/OR/NOT circuit of 13 gates for the six-vertex edge function
with mask 270699441, on the inputs that switch one or two vertices on.
-/

namespace PEqualNP.Outside.L_meta_58286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Gate from a code: 0 is AND, 1 is OR, 2 is NOT (which reads one wire). -/
def asGate (t : ℕ × ℕ × ℕ) : Gate :=
  if t.1 = 0 then ⟨GateOp.and, [t.2.1, t.2.2]⟩
  else if t.1 = 1 then ⟨GateOp.or, [t.2.1, t.2.2]⟩
  else ⟨GateOp.not, [t.2.1]⟩

/-- The gate list. -/
def codes : List (ℕ × ℕ × ℕ) := [
   (2, 5, 1),
   (1, 2, 6),
   (1, 7, 1),
   (1, 8, 0),
   (1, 3, 1),
   (1, 0, 4),
   (1, 2, 10),
   (0, 12, 6),
   (2, 13, 4),
   (2, 11, 1),
   (0, 10, 15),
   (1, 14, 16),
   (0, 9, 17)
]

/-- The circuit, with output wire 18. -/
def C : Circuit := ⟨codes.map asGate, 18⟩

/-- Every gate is AND, OR or NOT, with at most two inputs. -/
theorem fanin : FanInTwo C := by
  intro g hg
  obtain ⟨⟨o, i, j⟩, _, rfl⟩ := List.mem_map.mp (show g ∈ codes.map asGate from hg)
  unfold asGate
  split
  · simp
  · split <;> simp

/-- 13 gates. -/
theorem size_le : C.size ≤ 13 := by
  decide

/-- It computes the edge function of mask 270699441. -/
theorem correct :
    ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j))
      = (270699441 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_58286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_58286

theorem PEqualNP.Outside.L_meta_58286 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧
        ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j))
          = (270699441 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨C, fanin, size_le, correct⟩
