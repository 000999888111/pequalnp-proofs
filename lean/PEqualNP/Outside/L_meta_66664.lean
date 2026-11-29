import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66664

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 0]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [16, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [15, 20]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [5, 22]⟩,
    ⟨.or, [21, 23]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [19, 6]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [16, 2]⟩,
    ⟨.or, [29, 1]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [30, 31]⟩,
    ⟨.or, [28, 32]⟩], 33⟩

def good (g : Gate) : Bool :=
  (match g.op with
    | .and | .or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem arity : Monotone2 witness := by
  have checked : witness.gates.all good = true := by decide +kernel
  intro g hg
  have h := List.all_eq_true.mp checked g hg
  obtain ⟨op, ins⟩ := g
  cases op <;> simp_all [good, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_66664

open PEqualNP.Outside.L_meta_66664 in
theorem PEqualNP.Outside.L_meta_66664 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56362771127 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
