import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_375

open PEqualNP.CircuitLowerBounds PEqualNP.SyntacticFold

def run (N : ℕ) (init : List Val) (gs : List Gate) : List Gate × List Val :=
  gs.foldl (passStep N) ([], init)

theorem passRun (N : ℕ) (rho : ℕ → Option Bool) (C : Circuit) :
    pass N rho C = run N (initVals N rho) C.gates := rfl

theorem runSnoc (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) :
    run N init (gs ++ [g]) = passStep N (run N init gs) g := by
  simp [run, List.foldl_append]

theorem stepVals (N : ℕ) (st : List Gate × List Val) (g : Gate) :
    ∃ v, (passStep N st g).2 = st.2 ++ [v] := by
  unfold passStep
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepLen (N : ℕ) (st : List Gate × List Val) (g : Gate) :
    (passStep N st g).1.length ≤ st.1.length + 1 := by
  unfold passStep
  split
  · exact Nat.le_succ _
  · simp

theorem stepFold (N : ℕ) (st : List Gate × List Val) (g : Gate) (v : Val)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.val v) :
    (passStep N st g).1 = st.1 := by
  unfold passStep
  rw [h]

theorem stepKeep (N : ℕ) (st : List Gate × List Val) (g : Gate) (op : GateOp) (ws : List ℕ)
    (h : simpGate g.op (g.inputs.map fun i => st.2.getD i (Val.const false)) = Step.keep op ws) :
    (passStep N st g).1 = st.1 ++ [⟨op, ws⟩] := by
  unfold passStep
  rw [h]

theorem initLen (N : ℕ) (rho : ℕ → Option Bool) : (initVals N rho).length = N := by
  simp [initVals]

theorem runLen (N : ℕ) (init : List Val) (gs : List Gate) :
    (run N init gs).2.length = init.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    obtain ⟨v, hv⟩ := stepVals N (run N init gs) g
    rw [runSnoc, hv, List.length_append, ih, List.length_append]
    rfl

theorem runKeep (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) (a : ℕ) (d : Val)
    (ha : a < init.length + gs.length) :
    (run N init (gs ++ [g])).2.getD a d = (run N init gs).2.getD a d := by
  obtain ⟨v, hv⟩ := stepVals N (run N init gs) g
  have hl : a < (run N init gs).2.length := by
    rw [runLen]
    exact ha
  rw [runSnoc, hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hl]

theorem foldAnd (x y : Val) (bit : Bool) (h : x = Val.const bit ∨ y = Val.const bit) :
    ∃ v, simpGate GateOp.and [x, y] = Step.val v := by
  rcases h with h | h
  · subst h
    cases bit
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
  · subst h
    cases bit
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩

theorem foldOr (x y : Val) (bit : Bool) (h : x = Val.const bit ∨ y = Val.const bit) :
    ∃ v, simpGate GateOp.or [x, y] = Step.val v := by
  rcases h with h | h
  · subst h
    cases bit
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases y with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
  · subst h
    cases bit
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩
    · cases x with
      | const c => cases c <;> exact ⟨_, rfl⟩
      | wire u => exact ⟨_, rfl⟩

def Reader (N : ℕ) (init : List Val) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g : Gate, gs[j]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    ∃ a b : ℕ, g.inputs = [a, b] ∧ a < init.length + j ∧ b < init.length + j ∧
      ∃ bit : Bool,
        (run N init gs).2.getD a (Val.const false) = Val.const bit ∨
        (run N init gs).2.getD b (Val.const false) = Val.const bit

theorem readerFolds (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate)
    (h : Reader N init (gs ++ [g]) gs.length) :
    (run N init (gs ++ [g])).1 = (run N init gs).1 := by
  obtain ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩ := h
  have hgg : g' = g := by
    rw [List.getElem?_concat_length] at hg'
    exact (Option.some.inj hg').symm
  subst hgg
  rw [runKeep N init gs g' a _ ha, runKeep N init gs g' b _ hb] at hbit
  have hstep : ∃ v, simpGate g'.op
      (g'.inputs.map fun i => (run N init gs).2.getD i (Val.const false)) = Step.val v := by
    rw [hi]
    rcases hop with h | h
    · rw [h]
      exact foldAnd _ _ bit hbit
    · rw [h]
      exact foldOr _ _ bit hbit
  obtain ⟨v, hv⟩ := hstep
  rw [runSnoc]
  exact stepFold N _ g' v hv

theorem readerBack (N : ℕ) (init : List Val) (gs : List Gate) (g : Gate) (j : ℕ)
    (hj : j ≠ gs.length) (h : Reader N init (gs ++ [g]) j) : Reader N init gs j := by
  obtain ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩ := h
  have hjl : j < gs.length := by
    have h1 : j < (gs ++ [g]).length := by
      by_contra hc
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hg'
      exact absurd hg' (by simp)
    rw [List.length_append, List.length_singleton] at h1
    omega
  rw [List.getElem?_append_left hjl] at hg'
  have ha' : a < init.length + gs.length := by omega
  have hb' : b < init.length + gs.length := by omega
  rw [runKeep N init gs g a _ ha', runKeep N init gs g b _ hb'] at hbit
  exact ⟨g', hg', hop, a, b, hi, ha, hb, bit, hbit⟩

theorem foldCount (N : ℕ) (init : List Val) : ∀ (gs : List Gate) (marked : Finset ℕ),
    (∀ j ∈ marked, Reader N init gs j) → (run N init gs).1.length + marked.card ≤ gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro marked hm
    have he : marked = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨g, hg, _⟩ := hm j hj
      rw [List.getElem?_nil] at hg
      exact absurd hg (by simp)
    subst he
    exact Nat.le_refl _
  | append_singleton gs g ih =>
    intro marked hm
    have h0 : ∀ j ∈ marked.erase gs.length, Reader N init gs j := by
      intro j hj
      rw [Finset.mem_erase] at hj
      exact readerBack N init gs g j hj.1 (hm j hj.2)
    have ih0 := ih (marked.erase gs.length) h0
    rw [List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ marked
    · have h1 := readerFolds N init gs g (hm _ hin)
      have hc := Finset.card_erase_add_one hin
      rw [h1]
      omega
    · have he : marked.erase gs.length = marked := Finset.erase_eq_of_notMem hin
      rw [he] at ih0
      have hs := stepLen N (run N init gs) g
      rw [runSnoc]
      omega

theorem keptCount (N : ℕ) (init : List Val) (gs : List Gate) : (run N init gs).1.length ≤ gs.length := by
  have h := foldCount N init gs ∅ (fun j hj => absurd hj (Finset.notMem_empty j))
  simpa using h

end PEqualNP.Outside.L_lib_375

open PEqualNP.Outside.L_lib_375 in
theorem PEqualNP.Outside.L_lib_375 :
∀ (N : ℕ) (rho : ℕ → Option Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (marked : Finset (Fin C.gates.length)),
  let vals := (PEqualNP.SyntacticFold.pass N rho C).2
  (∀ j ∈ marked,
    let g := C.gates.get j
    (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    ∃ a b : ℕ, g.inputs = [a, b] ∧ a < N + j.val ∧ b < N + j.val ∧
      ∃ bit : Bool,
        vals.getD a (PEqualNP.SyntacticFold.Val.const false) =
          PEqualNP.SyntacticFold.Val.const bit ∨
        vals.getD b (PEqualNP.SyntacticFold.Val.const false) =
          PEqualNP.SyntacticFold.Val.const bit) →
  (PEqualNP.SyntacticFold.pass N rho C).1.length + marked.card ≤ C.gates.length := by
  intro N rho C marked vals hm
  have key := foldCount N (PEqualNP.SyntacticFold.initVals N rho) C.gates (marked.map Fin.valEmbedding) (by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, hij⟩ := hj
    subst hij
    obtain ⟨hop, a, b, hin, ha, hb, bit, hbit⟩ := hm i hi
    refine ⟨C.gates.get i, List.getElem?_eq_getElem i.isLt, hop, a, b, hin, ?_, ?_, bit, hbit⟩
    · rw [initLen]
      exact ha
    · rw [initLen]
      exact hb)
  rw [Finset.card_map] at key
  exact key
