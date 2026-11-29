import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62092_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def C : Circuit := ⟨[
  ⟨.or, [0, 2]⟩,
  ⟨.or, [7, 10]⟩,
  ⟨.and, [12, 13]⟩,
  ⟨.and, [0, 9]⟩,
  ⟨.and, [2, 8]⟩,
  ⟨.or, [3, 5]⟩,
  ⟨.or, [1, 17]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [18, 19]⟩,
  ⟨.and, [17, 10]⟩,
  ⟨.or, [6, 14]⟩,
  ⟨.or, [22, 15]⟩,
  ⟨.or, [23, 16]⟩,
  ⟨.or, [24, 20]⟩,
  ⟨.or, [25, 21]⟩], 26⟩

def leg (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem mono : Monotone2 C := by
  intro g hg
  have all : C.gates.all leg = true := by decide +kernel
  have h := List.all_eq_true.mp all g hg
  cases e : g.op <;> simp [leg, e] at h ⊢ <;> exact h

theorem back : ReadsBack 12 C := by
  have all : ∀ j : Fin C.gates.length, ∀ u ∈ (C.gates.get j).inputs, u < 12 + j.val := by decide +kernel
  intro j hj u hu
  apply all ⟨j, hj⟩ u
  simpa [gateAt, List.getD_eq_getElem?_getD, hj] using hu

end PEqualNP.Outside.L_meta_62092_aux

theorem PEqualNP.Outside.L_meta_62092 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56939084123 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_62092_aux.C, PEqualNP.Outside.L_meta_62092_aux.mono, PEqualNP.Outside.L_meta_62092_aux.back, by decide, by decide +kernel⟩
