import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank

/-! Markov's bound through the project's MarkedInversionRank.circuit_rank: the inputs 18 <= 50 <= 51 <= 55 (bit i
of the index is input i) carry table values 1, 0, 1, 0, two falls along one chain, so no circuit with at most one NOT
gate computes the table. -/

namespace PEqualNP.Outside.L_meta_136074_aux

open PEqualNP.CircuitLowerBounds

lemma gl {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma gr {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

lemma getD_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma getD_snoc_ge {α : Type*} (l : List α) (a : α) (i : ℕ) (d : α) (h : l.length < i) :
    (l ++ [a]).getD i d = d := by
  rw [gr l [a] i d (by omega)]
  exact getD_ge [a] (i - l.length) d (by simp only [List.length_singleton]; omega)

/-- Wire `i` of a circuit on six inputs is wire `sh i` of the shifted circuit on the inputs and `[false, true]`. -/
def sh (i : ℕ) : ℕ := if i < 6 then i else i + 2

def shG (g : Gate) : Gate := ⟨g.op, g.inputs.map sh⟩

def shC (C : Circuit) : Circuit := ⟨C.gates.map shG, sh C.output⟩

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (Circuit.mk (gs ++ [g]) 0).wires x =
      (Circuit.mk gs 0).wires x ++ [g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem wires_length (gs : List Gate) (x : List Bool) :
    ((Circuit.mk gs 0).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_snoc, List.length_append, ih]
    simp only [List.length_append, List.length_singleton]
    omega

theorem key (x : List Bool) (hx : x.length = 6) (gs : List Gate) :
    ∀ i, ((Circuit.mk (gs.map shG) 0).wires (x ++ [false, true])).getD (sh i) false =
      ((Circuit.mk gs 0).wires x).getD i false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro i
    show (x ++ [false, true]).getD (sh i) false = x.getD i false
    unfold sh
    split_ifs with h
    · exact gl x [false, true] i false (by omega)
    · rw [gr x [false, true] (i + 2) false (by omega), getD_ge x i false (by omega)]
      exact getD_ge [false, true] (i + 2 - x.length) false (by simp only [List.length_cons, List.length_nil]; omega)
  | append_singleton gs g ih =>
    intro i
    rw [List.map_append, List.map_singleton, wires_snoc, wires_snoc]
    set A := (Circuit.mk gs 0).wires x with hA
    set B := (Circuit.mk (gs.map shG) 0).wires (x ++ [false, true]) with hB
    have L1 : A.length = 6 + gs.length := by rw [hA, wires_length, hx]
    have L2 : B.length = 8 + gs.length := by
      rw [hB, wires_length]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, hx]
      try omega
    have hv : (shG g).op.eval ((shG g).inputs.map fun j => B.getD j false) =
        g.op.eval (g.inputs.map fun j => A.getD j false) := by
      simp only [shG, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact ih j
    rw [hv]
    by_cases hi : i < 6 + gs.length
    · have hs : sh i < 8 + gs.length := by unfold sh; split_ifs <;> omega
      rw [gl B _ (sh i) false (by omega), gl A _ i false (by omega)]
      exact ih i
    · by_cases he : i = 6 + gs.length
      · have hs : sh i = 8 + gs.length := by unfold sh; split_ifs <;> omega
        rw [hs, gr B _ (8 + gs.length) false (by omega), gr A _ i false (by omega)]
        have e1 : 8 + gs.length - B.length = 0 := by omega
        have e2 : i - A.length = 0 := by omega
        rw [e1, e2]
        try rfl
      · have hs : 8 + gs.length < sh i := by unfold sh; split_ifs <;> omega
        rw [getD_snoc_ge B _ (sh i) false (by omega), getD_snoc_ge A _ i false (by omega)]

theorem eval_sh (C : Circuit) (x : Fin 6 → Bool) :
    ((shC C).wires (List.ofFn x ++ [false, true])).getD (sh C.output) false = C.eval (List.ofFn x) :=
  key (List.ofFn x) (by simp) C.gates C.output

theorem fan_sh (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (shC C) := by
  intro g hg
  simp only [shC, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := h g0 hg0
  exact ⟨h1, by simpa [shG] using h2⟩

theorem nc_sh (C : Circuit) : PEqualNP.NotBracket.notCount (shC C) = PEqualNP.NotBracket.notCount C := by
  simp only [PEqualNP.NotBracket.notCount, shC, List.filter_map, List.length_map]
  rfl

def X0 : Fin 6 → Bool := ![false, true, false, false, true, false]
def X1 : Fin 6 → Bool := ![false, true, false, false, true, true]
def X2 : Fin 6 → Bool := ![true, true, false, false, true, true]
def X3 : Fin 6 → Bool := ![true, true, true, false, true, true]

theorem main : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (736338543366697152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) → 2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hc
  obtain ⟨h, hmono, hbound, hstep⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (shC C) (fan_sh C fan)
  by_contra hlt
  have nc : PEqualNP.NotBracket.notCount (shC C) ≤ 1 := by rw [nc_sh]; omega
  have p2 : 2 ^ PEqualNP.NotBracket.notCount (shC C) ≤ 2 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) nc
    simpa using this
  have hb : ∀ x, h x ≤ 1 := by
    intro x
    have h1 := hbound x
    omega
  have fall : ∀ a b : Fin 6 → Bool, a ≤ b →
      (736338543366697152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex a) = true →
      (736338543366697152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex b) = false → h a < h b := by
    intro a b hab ha hb'
    rcases Nat.lt_or_eq_of_le (hmono hab) with hl | he
    · exact hl
    · exfalso
      have s := hstep a b hab he (sh C.output) (by rw [eval_sh, hc]; exact ha)
      rw [eval_sh, hc, hb'] at s
      exact absurd s (by decide)
  have f01 := fall X0 X1 (fun i => by fin_cases i <;> decide) (by decide +kernel) (by decide +kernel)
  have f23 := fall X2 X3 (fun i => by fin_cases i <;> decide) (by decide +kernel) (by decide +kernel)
  have m12 := hmono (show X1 ≤ X2 from fun i => by fin_cases i <;> decide)
  have b3 := hb X3
  omega

end PEqualNP.Outside.L_meta_136074_aux

theorem PEqualNP.Outside.L_meta_136074 :
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C →
        (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (736338543366697152 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
        2 ≤ PEqualNP.NotBracket.notCount C) :=
  PEqualNP.Outside.L_meta_136074_aux.main
