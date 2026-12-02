import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1196

open PEqualNP.CircuitLowerBounds

private def out (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n + k

private def gates (n : ℕ) : ℕ → List Gate
  | 0 => []
  | k + 1 => gates n k ++ [⟨GateOp.or, [out n k, k + 1]⟩]

private theorem gates_length (n k : ℕ) : (gates n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gates, ih]

private theorem gates_or (n k : ℕ) (g : Gate) (hg : g ∈ gates n k) :
    g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
  induction k with
  | zero => simp [gates] at hg
  | succ k ih =>
    rw [gates, List.mem_append] at hg
    rcases hg with h | h
    · exact ih h
    · rw [List.mem_singleton.mp h]
      exact ⟨rfl, le_rfl⟩

private theorem wires_append (gs : List Gate) (g : Gate) (i j : ℕ) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], i⟩ x = Circuit.wires ⟨gs, j⟩ x ++
      [g.op.eval (g.inputs.map fun t => (Circuit.wires ⟨gs, j⟩ x).getD t false)] := by
  simp [Circuit.wires, List.foldl_append]

private theorem input_unchanged (gs : List Gate) (x : List Bool) :
    ∀ i out, i < x.length → (Circuit.wires ⟨gs, out⟩ x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    intro i o hi
    let b := g.op.eval (g.inputs.map fun t => x.getD t false)
    change (Circuit.wires ⟨gs, o⟩ (x ++ [b])).getD i false = x.getD i false
    rw [ih _ i o (by simp; omega), List.getD_append _ _ _ _ hi]

private theorem wires_length (gs : List Gate) (x : List Bool) (o : ℕ) :
    (Circuit.wires ⟨gs, o⟩ x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    simp only [Circuit.wires, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

private theorem eval_prefix (n k : ℕ) (x : List Bool) (hx : x.length = n) (hk : k < n) :
    Circuit.eval ⟨gates n k, out n k⟩ x = (x.take (k + 1)).any id := by
  induction k with
  | zero =>
    have h : 0 < x.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    change x.getD 0 false = [x[0]].any id
    rw [List.getD_eq_getElem _ _ h]
    simp
  | succ k ih =>
    have hi : k + 1 < x.length := by omega
    let w := Circuit.wires ⟨gates n k, out n k⟩ x
    have hl : w.length = n + k := by simp [w, wires_length, hx, gates_length]
    have hp : w.getD (out n k) false = (x.take (k + 1)).any id := ih (by omega)
    have hb : w.getD (k + 1) false = x[k + 1] := by
      dsimp only [w]
      rw [input_unchanged _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    have ht : x.take (k + 1 + 1) = x.take (k + 1) ++ [x[k + 1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      rfl
    rw [Circuit.eval]
    change (Circuit.wires ⟨gates n k ++ [⟨GateOp.or, [out n k, k + 1]⟩], n + k⟩ x).getD
      (n + k) false = _
    rw [wires_append _ _ _ (out n k)]
    change (w ++ [(w.getD (out n k) false || (w.getD (k + 1) false || false))]).getD
      (n + k) false = _
    rw [List.getD_append_right _ _ _ _ (by omega), ← hl, Nat.sub_self]
    change (w.getD (out n k) false || (w.getD (k + 1) false || false)) =
      (x.take (k + 1 + 1)).any id
    rw [hp, hb, ht, List.any_append]
    rfl

end PEqualNP.Outside.L_meta_1196

theorem PEqualNP.Outside.L_meta_1196 : ∀ n : ℕ, 1 ≤ n → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧ C.size = n - 1 ∧ ∀ x : List Bool, x.length = n → (C.eval x = x.any id) := by
  intro n hn
  refine ⟨⟨L_meta_1196.gates n (n - 1), L_meta_1196.out n (n - 1)⟩,
    L_meta_1196.gates_or n (n - 1), L_meta_1196.gates_length n (n - 1), ?_⟩
  intro x hx
  have h := L_meta_1196.eval_prefix n (n - 1) x hx (by omega)
  have he : n - 1 + 1 = x.length := by omega
  simpa [he] using h
