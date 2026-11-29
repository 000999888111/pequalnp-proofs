import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67572_aux

open PEqualNP.CircuitLowerBounds

private def gs : List Gate :=
  [⟨.or, [0, 2]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [15, 11]⟩,
   ⟨.or, [1, 3]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [19, 20]⟩,
   ⟨.or, [4, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [25, 18]⟩,
   ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩]

private def C : Circuit := ⟨gs, 28⟩

private def okOp (g : Gate) : Bool :=
  match g.op with
  | GateOp.and => decide (g.inputs.length ≤ 2)
  | GateOp.or => decide (g.inputs.length ≤ 2)
  | _ => false

private theorem mono : PEqualNP.MetaComplexity.Monotone2 C := by
  have h : gs.all okOp = true := by decide
  rw [List.all_eq_true] at h
  intro g hg
  have hg' := h g hg
  unfold okOp at hg'
  split at hg'
  · next h1 => exact ⟨Or.inl h1, of_decide_eq_true hg'⟩
  · next h1 => exact ⟨Or.inr h1, of_decide_eq_true hg'⟩
  · next h1 => exact absurd hg' (by decide)

private theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  have h : (List.range gs.length).all
      (fun j => (gs.getD j ⟨GateOp.or, []⟩).inputs.all (fun i => decide (i < 12 + j))) = true := by
    decide
  rw [List.all_eq_true] at h
  intro j hj i hi
  have h1 := h j (List.mem_range.2 hj)
  rw [List.all_eq_true] at h1
  have h2 := h1 i hi
  simpa [C, PEqualNP.MetaComplexity.NestedCover.gateAt] using h2

private theorem sz : C.size ≤ 18 := by
  show gs.length ≤ 18
  decide

private theorem rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44280914994 (6 * i.val + j.val)) C := by
  decide +kernel

end PEqualNP.Outside.L_meta_67572_aux

theorem PEqualNP.Outside.L_meta_67572 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44280914994 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67572_aux.C, PEqualNP.Outside.L_meta_67572_aux.mono,
   PEqualNP.Outside.L_meta_67572_aux.rb, PEqualNP.Outside.L_meta_67572_aux.sz,
   PEqualNP.Outside.L_meta_67572_aux.rep⟩
