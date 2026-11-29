import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61988

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [8, 6]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.or, [19, 7]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [17, 21]⟩,
    ⟨.or, [19, 8]⟩,
    ⟨.and, [5, 23]⟩,
    ⟨.or, [22, 24]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [25, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_61988

open PEqualNP.Outside.L_meta_61988 in
theorem PEqualNP.Outside.L_meta_61988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47255844164 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
