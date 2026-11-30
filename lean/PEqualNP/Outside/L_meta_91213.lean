import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91213

open PEqualNP.CircuitLowerBounds

def gs : List Gate := [⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [19, 18]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 24]⟩, ⟨.or, [25, 5]⟩, ⟨.or, [26, 23]⟩]

def outs : Fin 19 → ℕ := fun j => [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27].getD (j : ℕ) 0

theorem gs_inputs : ∀ (k : ℕ) (g : Gate), gs[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k := by
  intro k g h a ha
  have hk : k < gs.length := (List.getElem?_eq_some_iff.1 h).1
  have hl : gs.length = 23 := rfl
  rw [hl] at hk
  interval_cases k <;> simp [gs] at h <;> subst h <;> simp at ha <;> omega

theorem gs_ops : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> simp

theorem gs_eval : ∀ (j : Fin 19) (x : Fin 5 → Bool), Circuit.eval ⟨gs, outs j⟩ (List.ofFn x) =
    Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0)
      (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0)) := by
  decide +kernel

end PEqualNP.Outside.L_meta_91213

theorem PEqualNP.Outside.L_meta_91213 : (∃ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 23 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x)) := by
  exact ⟨fun j x => Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0)
      (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0)),
    fun _ _ => rfl, PEqualNP.Outside.L_meta_91213.gs, PEqualNP.Outside.L_meta_91213.outs, by decide,
    PEqualNP.Outside.L_meta_91213.gs_inputs, PEqualNP.Outside.L_meta_91213.gs_ops,
    PEqualNP.Outside.L_meta_91213.gs_eval⟩
