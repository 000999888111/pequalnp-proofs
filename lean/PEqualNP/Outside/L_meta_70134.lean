import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70134_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def gates : List Gate :=
  [⟨.or, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [12]⟩,
   ⟨.and, [10, 5]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.and, [13, 8]⟩,
   ⟨.or, [14, 15]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 19]⟩]

def circuit : Circuit := ⟨gates, 20⟩

lemma fan : FanInTwo circuit := by
  intro g hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

lemma back : NestedCover.ReadsBack 10 circuit := by
  intro j hj i hi
  have hj' : j < 11 := by simpa [circuit, gates] using hj
  interval_cases j <;>
    simp [NestedCover.gateAt, circuit, gates] at hi ⊢ <;> omega

lemma size : circuit.size ≤ 11 := by
  decide

set_option maxRecDepth 10000 in
lemma represents :
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789092 (5 * i.val + j.val))
      circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_70134_aux

theorem PEqualNP.Outside.L_meta_70134 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789092 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_70134_aux.circuit,
    PEqualNP.Outside.L_meta_70134_aux.fan,
    PEqualNP.Outside.L_meta_70134_aux.back,
    PEqualNP.Outside.L_meta_70134_aux.size,
    PEqualNP.Outside.L_meta_70134_aux.represents⟩
