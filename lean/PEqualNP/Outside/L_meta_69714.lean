import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_69714

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.not, [2]⟩,
  ⟨.not, [4]⟩,
  ⟨.not, [7]⟩,
  ⟨.or, [6, 10]⟩,
  ⟨.and, [9, 11]⟩,
  ⟨.and, [5, 12]⟩,
  ⟨.not, [5]⟩,
  ⟨.not, [6]⟩,
  ⟨.and, [7, 15]⟩,
  ⟨.or, [4, 16]⟩,
  ⟨.and, [14, 17]⟩,
  ⟨.not, [1]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.or, [13, 20]⟩,
  ⟨.and, [8, 21]⟩,
  ⟨.and, [6, 9]⟩,
  ⟨.or, [5, 23]⟩,
  ⟨.and, [10, 24]⟩,
  ⟨.and, [14, 16]⟩,
  ⟨.or, [13, 26]⟩,
  ⟨.or, [25, 27]⟩,
  ⟨.and, [19, 28]⟩,
  ⟨.or, [22, 29]⟩,
  ⟨.and, [3, 30]⟩,
  ⟨.and, [6, 14]⟩,
  ⟨.or, [25, 32]⟩,
  ⟨.and, [4, 33]⟩,
  ⟨.or, [34, 26]⟩,
  ⟨.and, [19, 35]⟩,
  ⟨.and, [6, 25]⟩,
  ⟨.or, [36, 37]⟩,
  ⟨.and, [8, 38]⟩,
  ⟨.and, [2, 14]⟩,
  ⟨.or, [40, 7]⟩,
  ⟨.and, [4, 41]⟩,
  ⟨.and, [15, 42]⟩,
  ⟨.and, [10, 13]⟩,
  ⟨.or, [43, 44]⟩,
  ⟨.and, [19, 45]⟩,
  ⟨.or, [39, 46]⟩,
  ⟨.or, [31, 47]⟩,
  ⟨.and, [0, 48]⟩,
  ⟨.not, [3]⟩,
  ⟨.not, [0]⟩,
  ⟨.and, [7, 18]⟩,
  ⟨.and, [4, 15]⟩,
  ⟨.or, [1, 53]⟩,
  ⟨.or, [13, 54]⟩,
  ⟨.or, [52, 55]⟩,
  ⟨.and, [2, 56]⟩,
  ⟨.and, [6, 28]⟩,
  ⟨.or, [18, 43]⟩,
  ⟨.or, [58, 59]⟩,
  ⟨.and, [1, 60]⟩,
  ⟨.or, [57, 61]⟩,
  ⟨.and, [51, 62]⟩,
  ⟨.and, [1, 14]⟩,
  ⟨.and, [5, 19]⟩,
  ⟨.or, [64, 65]⟩,
  ⟨.and, [6, 66]⟩,
  ⟨.and, [10, 67]⟩,
  ⟨.or, [53, 13]⟩,
  ⟨.and, [1, 69]⟩,
  ⟨.or, [68, 70]⟩,
  ⟨.and, [2, 71]⟩,
  ⟨.and, [4, 64]⟩,
  ⟨.or, [7, 15]⟩,
  ⟨.and, [73, 74]⟩,
  ⟨.or, [72, 75]⟩,
  ⟨.or, [63, 76]⟩,
  ⟨.and, [50, 77]⟩,
  ⟨.and, [3, 19]⟩,
  ⟨.and, [8, 79]⟩,
  ⟨.or, [80, 7]⟩,
  ⟨.and, [15, 81]⟩,
  ⟨.and, [1, 2]⟩,
  ⟨.and, [51, 83]⟩,
  ⟨.or, [84, 80]⟩,
  ⟨.and, [7, 85]⟩,
  ⟨.or, [82, 86]⟩,
  ⟨.and, [14, 87]⟩,
  ⟨.and, [16, 85]⟩,
  ⟨.or, [88, 89]⟩,
  ⟨.and, [4, 90]⟩,
  ⟨.or, [5, 85]⟩,
  ⟨.and, [6, 92]⟩,
  ⟨.and, [5, 85]⟩,
  ⟨.or, [93, 94]⟩,
  ⟨.and, [9, 95]⟩,
  ⟨.and, [84, 37]⟩,
  ⟨.or, [96, 97]⟩,
  ⟨.and, [10, 98]⟩,
  ⟨.or, [91, 99]⟩,
  ⟨.or, [78, 100]⟩,
  ⟨.or, [49, 101]⟩,
  ⟨.not, [102]⟩], 103⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row0 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,false,false,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 0)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row1 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,false,false,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 16)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row2 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,true,false,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 32)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row3 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,true,false,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 48)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row4 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,false,true,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 64)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row5 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,false,true,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 80)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row6 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,true,true,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 96)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row7 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,true,true,false] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 112)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row8 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,false,false,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 128)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row9 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,false,false,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 144)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row10 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,true,false,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 160)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row11 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,true,false,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 176)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row12 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,false,true,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 192)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row13 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,false,true,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 208)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row14 : ∀ a b c d : Bool, witness.eval [a,b,c,d,false,true,true,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 224)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem row15 : ∀ a b c d : Bool, witness.eval [a,b,c,d,true,true,true,true] = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 ((if a then 1 else 0) + ((if b then 2 else 0) + ((if c then 4 else 0) + ((if d then 8 else 0) + 240)))) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem correct (x : Fin 8 → Bool) :
    witness.eval (List.ofFn x) = Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0) := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
  cases h4 : x 4 <;> cases h5 : x 5 <;> cases h6 : x 6 <;> cases h7 : x 7
  all_goals simp [h4,h5,h6,h7]
  · simpa only [Nat.add_zero] using row0 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row8 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row4 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row12 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row2 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row10 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row6 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row14 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row1 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row9 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row5 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row13 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row3 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row11 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row7 (x 0) (x 1) (x 2) (x 3)
  · simpa only [Nat.add_zero] using row15 (x 0) (x 1) (x 2) (x 3)

end PEqualNP.Outside.L_meta_69714

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.L_meta_69714 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => Nat.testBit 114774089731158836413981545499736192749456208211068287836392415192094620253631 (∑ i : Fin 8, if x i then 2 ^ (i : ℕ) else 0)) 96) := by
  refine ⟨PEqualNP.Outside.L_meta_69714.witness, ?_, ?_, PEqualNP.Outside.L_meta_69714.correct⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69714.witness]
  · decide +kernel

