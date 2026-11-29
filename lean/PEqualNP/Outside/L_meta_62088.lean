import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62088

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [8, 6]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [16, 12]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [2, 19]⟩,
    ⟨.or, [18, 20]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [23, 9]⟩,
    ⟨.or, [24, 10]⟩,
    ⟨.and, [22, 25]⟩,
    ⟨.or, [21, 26]⟩,
    ⟨.and, [0, 23]⟩,
    ⟨.or, [27, 28]⟩], 29⟩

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

end PEqualNP.Outside.L_meta_62088

open PEqualNP.Outside.L_meta_62088 in
theorem PEqualNP.Outside.L_meta_62088 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6379441956 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
