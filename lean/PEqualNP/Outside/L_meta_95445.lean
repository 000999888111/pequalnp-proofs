import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_95445

def gs : List PEqualNP.CircuitLowerBounds.Gate := [⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [28, 30]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩]

def outs : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32]

theorem key : ∀ (j : Fin 25) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD (j : ℕ) 0⟩ (List.ofFn x) = Nat.testBit ([12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0)) := by
  decide +kernel

theorem notpos (i : Fin gs.length) (h : (gs.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not) : i.val = 24 := by
  fin_cases i <;> simp [gs] at h <;> rfl

end PEqualNP.Outside.L_meta_95445

theorem PEqualNP.Outside.L_meta_95445 : ∃ f : Fin 25 → (Fin 6 → Bool) → Bool, (∀ (j : Fin 25) (x : Fin 6 → Bool), f j x = Nat.testBit ([12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 25 → ℕ), gates.length ≤ 27 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) ∧ (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) ∧ (∀ (j : Fin 25) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  refine ⟨_, fun j x => rfl, PEqualNP.Outside.L_meta_95445.gs, fun j => PEqualNP.Outside.L_meta_95445.outs.getD (j : ℕ) 0, by decide, ?_, ?_, ?_, PEqualNP.Outside.L_meta_95445.key⟩
  · intro k g h a ha
    simp only [PEqualNP.Outside.L_meta_95445.gs] at h
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp at h <;> subst h <;> simp at ha <;> omega
  · simp [PEqualNP.Outside.L_meta_95445.gs]
  · intro i j hi hj
    exact Fin.ext ((PEqualNP.Outside.L_meta_95445.notpos i hi).trans (PEqualNP.Outside.L_meta_95445.notpos j hj).symm)
