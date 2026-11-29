import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69716

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[
  ⟨GateOp.not, [4]⟩,
  ⟨GateOp.not, [5]⟩,
  ⟨GateOp.not, [6]⟩,
  ⟨GateOp.not, [7]⟩,
  ⟨GateOp.and, [5, 6]⟩,
  ⟨GateOp.and, [9, 10]⟩,
  ⟨GateOp.and, [5, 10]⟩,
  ⟨GateOp.and, [6, 9]⟩,
  ⟨GateOp.or, [14, 15]⟩,
  ⟨GateOp.and, [7, 8]⟩,
  ⟨GateOp.and, [4, 11]⟩,
  ⟨GateOp.and, [11, 13]⟩,
  ⟨GateOp.and, [7, 12]⟩,
  ⟨GateOp.or, [19, 20]⟩,
  ⟨GateOp.and, [11, 12]⟩,
  ⟨GateOp.and, [7, 13]⟩,
  ⟨GateOp.or, [22, 23]⟩,
  ⟨GateOp.and, [8, 22]⟩,
  ⟨GateOp.and, [4, 23]⟩,
  ⟨GateOp.or, [25, 26]⟩,
  ⟨GateOp.and, [8, 19]⟩,
  ⟨GateOp.and, [4, 20]⟩,
  ⟨GateOp.or, [28, 29]⟩,
  ⟨GateOp.and, [16, 17]⟩,
  ⟨GateOp.or, [30, 31]⟩,
  ⟨GateOp.or, [20, 23]⟩,
  ⟨GateOp.and, [16, 18]⟩,
  ⟨GateOp.or, [33, 34]⟩,
  ⟨GateOp.not, [0]⟩,
  ⟨GateOp.not, [1]⟩,
  ⟨GateOp.not, [2]⟩,
  ⟨GateOp.not, [3]⟩,
  ⟨GateOp.and, [1, 2]⟩,
  ⟨GateOp.and, [37, 38]⟩,
  ⟨GateOp.and, [1, 38]⟩,
  ⟨GateOp.and, [2, 37]⟩,
  ⟨GateOp.or, [42, 43]⟩,
  ⟨GateOp.and, [3, 36]⟩,
  ⟨GateOp.and, [0, 39]⟩,
  ⟨GateOp.and, [39, 41]⟩,
  ⟨GateOp.and, [3, 40]⟩,
  ⟨GateOp.or, [47, 48]⟩,
  ⟨GateOp.and, [39, 40]⟩,
  ⟨GateOp.and, [3, 41]⟩,
  ⟨GateOp.or, [50, 51]⟩,
  ⟨GateOp.and, [36, 50]⟩,
  ⟨GateOp.and, [0, 51]⟩,
  ⟨GateOp.or, [53, 54]⟩,
  ⟨GateOp.and, [36, 47]⟩,
  ⟨GateOp.and, [0, 48]⟩,
  ⟨GateOp.or, [56, 57]⟩,
  ⟨GateOp.and, [44, 45]⟩,
  ⟨GateOp.or, [58, 59]⟩,
  ⟨GateOp.or, [48, 51]⟩,
  ⟨GateOp.and, [44, 46]⟩,
  ⟨GateOp.or, [61, 62]⟩,
  ⟨GateOp.or, [27, 55]⟩,
  ⟨GateOp.not, [64]⟩,
  ⟨GateOp.or, [32, 60]⟩,
  ⟨GateOp.and, [35, 63]⟩,
  ⟨GateOp.and, [21, 49]⟩,
  ⟨GateOp.and, [24, 52]⟩,
  ⟨GateOp.and, [14, 42]⟩,
  ⟨GateOp.and, [15, 43]⟩,
  ⟨GateOp.or, [70, 71]⟩,
  ⟨GateOp.and, [11, 39]⟩,
  ⟨GateOp.and, [0, 4]⟩,
  ⟨GateOp.or, [73, 74]⟩,
  ⟨GateOp.and, [72, 75]⟩,
  ⟨GateOp.or, [66, 67]⟩,
  ⟨GateOp.or, [68, 69]⟩,
  ⟨GateOp.or, [76, 78]⟩,
  ⟨GateOp.or, [77, 79]⟩,
  ⟨GateOp.and, [65, 80]⟩
], 81⟩

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

lemma okOp_mem (o : GateOp) (h : okOp o = true) :
    o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := by
  cases o <;> simp_all [okOp]

lemma all_ok : ∀ g ∈ circ.gates, okOp g.op = true ∧ g.inputs.length ≤ 2 := by
  decide

lemma fan : FanInTwo circ := fun g hg => ⟨okOp_mem _ (all_ok g hg).1, (all_ok g hg).2⟩

lemma size_le : circ.size ≤ 83 := by
  decide

lemma ofFn8 (x : Fin 8 → Bool) :
    List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [List.ofFn_succ]

lemma sum8 (x : Fin 8 → Bool) :
    (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
        (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
        (if x 6 then 64 else 0) + (if x 7 then 128 else 0) := by
  simp [Fin.sum_univ_eight]

end PEqualNP.Outside.L_meta_69716

theorem PEqualNP.Outside.L_meta_69716 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0)) 83) := by
  refine ⟨PEqualNP.Outside.L_meta_69716.circ, PEqualNP.Outside.L_meta_69716.fan,
    PEqualNP.Outside.L_meta_69716.size_le, ?_⟩
  intro x
  dsimp only
  rw [PEqualNP.Outside.L_meta_69716.ofFn8, PEqualNP.Outside.L_meta_69716.sum8]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  generalize x 5 = b5
  generalize x 6 = b6
  generalize x 7 = b7
  revert b0 b1 b2 b3 b4 b5 b6 b7
  decide +kernel
