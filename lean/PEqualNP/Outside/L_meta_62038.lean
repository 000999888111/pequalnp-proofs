import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62038

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [15, 7]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [1, 19]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.or, [22, 10]⟩,
    ⟨.and, [0, 23]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [19, 8]⟩,
    ⟨.and, [26, 27]⟩,
    ⟨.or, [25, 28]⟩], 29⟩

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

end PEqualNP.Outside.L_meta_62038

open PEqualNP.Outside.L_meta_62038 in
theorem PEqualNP.Outside.L_meta_62038 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43575564412 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
