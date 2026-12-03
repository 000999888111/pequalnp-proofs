import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [11, 16]⟩], 17⟩

def fromBits (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5

lemma fin6_eta (x : Fin 6 → Bool) :
    x = fromBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

lemma fan_ok : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

lemma readsBack_aux :
    ∀ j : Fin 12, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs,
      i < 6 + j.val := by
  decide

lemma readsBack_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  intro j hj
  exact readsBack_aux ⟨j, hj⟩

private theorem eval_false_false : ∀ b2 b3 b4 b5 : Bool,
    witness.eval (List.ofFn (fromBits false false b2 b3 b4 b5)) =
      (17216787394872504512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits false false b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_false_true : ∀ b2 b3 b4 b5 : Bool,
    witness.eval (List.ofFn (fromBits false true b2 b3 b4 b5)) =
      (17216787394872504512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits false true b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_true_false : ∀ b2 b3 b4 b5 : Bool,
    witness.eval (List.ofFn (fromBits true false b2 b3 b4 b5)) =
      (17216787394872504512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits true false b2 b3 b4 b5)) := by
  decide +kernel

private theorem eval_true_true : ∀ b2 b3 b4 b5 : Bool,
    witness.eval (List.ofFn (fromBits true true b2 b3 b4 b5)) =
      (17216787394872504512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits true true b2 b3 b4 b5)) := by
  decide +kernel

lemma eval_ok : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    witness.eval (List.ofFn (fromBits b0 b1 b2 b3 b4 b5)) =
      (17216787394872504512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fromBits b0 b1 b2 b3 b4 b5)) := by
  intro b0 b1
  cases b0 <;> cases b1
  · exact eval_false_false
  · exact eval_false_true
  · exact eval_true_false
  · exact eval_true_true

end PEqualNP.Outside.L_meta_135903_aux

theorem PEqualNP.Outside.L_meta_135903 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17216787394872504512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135903_aux.witness,
    PEqualNP.Outside.L_meta_135903_aux.fan_ok,
    PEqualNP.Outside.L_meta_135903_aux.readsBack_ok,
    rfl,
    by simp [PEqualNP.NotBracket.notCount, PEqualNP.Outside.L_meta_135903_aux.witness],
    fun x => ?_⟩
  rw [PEqualNP.Outside.L_meta_135903_aux.fin6_eta x]
  exact PEqualNP.Outside.L_meta_135903_aux.eval_ok (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
