import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_303_aux

open PEqualNP.CircuitLowerBounds

theorem foldl_len (f : List Bool → Gate → Bool) :
    ∀ (gs : List Gate) (w : List Bool),
      (gs.foldl (fun w g => w ++ [f w g]) w).length = w.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro w; simp
  | cons g gs ih => intro w; simp [List.foldl, ih]; omega

theorem foldl_prefix (f : List Bool → Gate → Bool) :
    ∀ (gs : List Gate) (w : List Bool) (i : Nat), i < w.length →
      (gs.foldl (fun w g => w ++ [f w g]) w).getD i false = w.getD i false := by
  intro gs
  induction gs with
  | nil => intro w i _; simp
  | cons g gs ih =>
    intro w i hi
    simp only [List.foldl]
    rw [ih _ i (by simp; omega)]
    simp [List.getElem?_append_left hi]

end PEqualNP.Outside.L_clb_303_aux

open PEqualNP.Outside.L_clb_303_aux in
theorem PEqualNP.Outside.L_clb_303 : (
  ∀ (n : Nat) (c : PEqualNP.CircuitLowerBounds.Circuit) (cuts : List Nat),
    PEqualNP.MetaComplexity.FanInTwo c →
    List.Pairwise (fun a b : Nat => a < b) cuts →
    (∀ i : Nat, i ∈ cuts ↔ ∃ g : PEqualNP.CircuitLowerBounds.Gate,
      c.gates[i]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
    ∀ pattern : Nat → Bool,
      ∃ d : PEqualNP.CircuitLowerBounds.Circuit, ∃ rewire : Nat → Nat,
        PEqualNP.MetaComplexity.Monotone2 d ∧ d.size + cuts.length = c.size + 2 ∧
        (∀ i < n, rewire i = i) ∧
        (∀ i < n + c.size, rewire i < n + d.size) ∧
        ∀ xs : List Bool, xs.length = n →
          let cutWires := c.gates.foldl (fun (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) =>
            w ++ [if w.length - n ∈ cuts then pattern (w.length - n)
                  else g.op.eval (g.inputs.map (fun j => w.getD j false))]) xs
          (d.wires xs).getD n false = true ∧ (d.wires xs).getD (n + 1) false = false ∧
          ∀ i < n + c.size, (d.wires xs).getD (rewire i) false = cutWires.getD i false
  ) := by
  intro n c cuts hfan hsort hcuts pattern
  open PEqualNP.CircuitLowerBounds in

  let F : List Bool → Gate → Bool := fun w g => g.op.eval (g.inputs.map (fun j => w.getD j false))
  let G : List Bool → Gate → Bool := fun w g =>
    if w.length - n ∈ cuts then pattern (w.length - n)
    else g.op.eval (g.inputs.map (fun j => w.getD j false))
  have key : ∀ k, k ≤ c.size → ∃ dg : List Gate, ∃ rw : Nat → Nat,
      (∀ g ∈ dg, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      dg.length + ((Finset.range k).filter (· ∈ cuts)).card = k ∧
      (∀ i < n, rw i = i) ∧ (∀ i < n + k, rw i < n + 2 + dg.length) ∧
      ∀ xs : List Bool, xs.length = n → ∀ i < n + k,
        (dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false])).getD (rw i) false =
        ((c.gates.take k).foldl (fun w g => w ++ [G w g]) xs).getD i false := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], id, by simp, by simp, fun i _ => rfl, fun i hi => by simp; omega, ?_⟩
      intro xs hxs i hi
      simp [List.getElem?_append_left (show i < xs.length by omega)]
    | succ k ih =>
      intro hk
      obtain ⟨dg, rw, hmono, hcard, hid, hlt, hval⟩ := ih (by omega)
      have hkc : k < c.gates.length := by simp [Circuit.size] at hk; omega
      have htake : c.gates.take (k + 1) = c.gates.take k ++ [c.gates[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkc]; rfl

      have hDlen : ∀ xs : List Bool, xs.length = n →
          (dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false])).length = n + 2 + dg.length := by
        intro xs hxs; rw [foldl_len]; simp; omega
      have hWlen : ∀ xs : List Bool, xs.length = n →
          ((c.gates.take k).foldl (fun w g => w ++ [G w g]) xs).length = n + k := by
        intro xs hxs; rw [foldl_len]; simp [hxs]; omega
      have hDn : ∀ xs : List Bool, xs.length = n →
          (dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false])).getD n false = true := by
        intro xs hxs; rw [foldl_prefix _ _ _ _ (by simp; omega)]
        rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hxs]
      have hDn1 : ∀ xs : List Bool, xs.length = n →
          (dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false])).getD (n + 1) false = false := by
        intro xs hxs; rw [foldl_prefix _ _ _ _ (by simp; omega)]
        rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hxs]
      have hrange : Finset.range (k + 1) = insert k (Finset.range k) := Finset.range_add_one
      by_cases hk' : k ∈ cuts
      · refine ⟨dg, fun i => if i = n + k then (if pattern k then n else n + 1) else rw i,
          hmono, ?_, ?_, ?_, ?_⟩
        · rw [hrange, Finset.filter_insert, if_pos hk', Finset.card_insert_of_notMem (by simp)]
          omega
        · intro i hi; dsimp only; rw [if_neg (by omega)]; exact hid i hi
        · intro i hi
          dsimp only
          by_cases h : i = n + k
          · rw [if_pos h]; split <;> omega
          · rw [if_neg h]; exact hlt i (by omega)
        · intro xs hxs i hi
          rw [htake, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          try dsimp only
          by_cases h : i = n + k
          · rw [if_pos h]
            rw [List.getD_append_right _ _ _ _ (by rw [hWlen xs hxs]; omega)]
            have : (List.foldl (fun w g => w ++ [G w g]) xs (List.take k c.gates)).length - n = k := by
              rw [hWlen xs hxs]; omega
            simp only [G, this, if_pos hk', hWlen xs hxs, h, Nat.sub_self]
            split
            · rw [hDn xs hxs]; simp_all
            · rw [hDn1 xs hxs]; simp_all
          · rw [if_neg h, List.getD_append _ _ _ _ (by rw [hWlen xs hxs]; omega)]
            exact hval xs hxs i (by omega)
      · have hnot : c.gates[k].op ≠ GateOp.not := fun h =>
          hk' ((hcuts k).2 ⟨_, List.getElem?_eq_getElem hkc, h⟩)
        have hfg := hfan _ (List.getElem_mem hkc)
        have hop : c.gates[k].op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
          have h1 := hfg.1
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ⊢
          rcases h1 with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hnot
        let σ : Nat → Nat := fun j => if j < n + k then rw j else n + 1
        let g' : Gate := ⟨c.gates[k].op, c.gates[k].inputs.map σ⟩
        refine ⟨dg ++ [g'], fun i => if i = n + k then n + 2 + dg.length else rw i,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hmono x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨hop, by simp [g', hfg.2]⟩
        · rw [hrange, Finset.filter_insert, if_neg hk', List.length_append]
          simp only [List.length_singleton]
          omega
        · intro i hi; dsimp only; rw [if_neg (by omega)]; exact hid i hi
        · intro i hi
          dsimp only
          simp only [List.length_append, List.length_singleton]
          by_cases h : i = n + k
          · rw [if_pos h]; omega
          · rw [if_neg h]; have := hlt i (by omega); omega
        · intro xs hxs i hi
          rw [htake, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          try dsimp only
          by_cases h : i = n + k
          · rw [if_pos h]
            rw [List.getD_append_right _ _ _ _ (by simp only [hWlen xs hxs, hDlen xs hxs] <;> omega)]
            rw [List.getD_append_right _ _ _ _ (by simp only [hWlen xs hxs, hDlen xs hxs] <;> omega)]
            have : (List.foldl (fun w g => w ++ [G w g]) xs (List.take k c.gates)).length - n = k := by
              rw [hWlen xs hxs]; omega
            simp only [hWlen xs hxs, hDlen xs hxs, h, Nat.sub_self, List.getD_cons_zero]
            simp only [G, F, this, if_neg hk', g', List.map_map]
            congr 1
            apply List.map_congr_left
            intro j _
            simp only [Function.comp, σ]
            split
            · exact hval xs hxs j (by omega)
            · rw [hDn1 xs hxs, List.getD_eq_default _ _ (by rw [hWlen xs hxs]; omega)]
          · have := hlt i (by omega)
            rw [if_neg h, List.getD_append _ _ _ _ (by simp only [hWlen xs hxs, hDlen xs hxs] <;> omega)]
            rw [List.getD_append _ _ _ _ (by simp only [hWlen xs hxs, hDlen xs hxs] <;> omega)]
            exact hval xs hxs i (by omega)
  obtain ⟨dg, rw, hmono, hcard, hid, hlt, hval⟩ := key c.size le_rfl
  have hset : (Finset.range c.size).filter (· ∈ cuts) = cuts.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨g, hg, _⟩ := (hcuts i).1 h
      have := (List.getElem?_eq_some_iff.1 hg).1
      simpa [Circuit.size] using this
  have hnd : cuts.Nodup := hsort.imp (fun h => Nat.ne_of_lt h)
  rw [hset, List.toFinset_card_of_nodup hnd] at hcard
  have hDlen : ∀ xs : List Bool, xs.length = n →
      (dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false])).length = n + 2 + dg.length := by
    intro xs hxs; rw [foldl_len]; simp; omega
  refine ⟨⟨[⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] ++ dg, 0⟩, rw, ?_, ?_, hid, ?_, ?_⟩
  · intro g hg
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hg
    rcases hg with hg | hg | hg
    · subst hg; simp
    · subst hg; simp
    · exact hmono g hg
  · simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil]
    simp only [Circuit.size] at hcard
    omega
  · intro i hi
    have := hlt i hi
    simp only [Circuit.size, List.length_append, List.length_cons, List.length_nil]
    omega
  · intro xs hxs
    have hw : Circuit.wires ⟨[⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] ++ dg, 0⟩ xs =
        dg.foldl (fun w g => w ++ [F w g]) (xs ++ [true, false]) := by
      simp [Circuit.wires, List.foldl_append, GateOp.eval, F]
    rw [hw]
    refine ⟨?_, ?_, ?_⟩
    · rw [foldl_prefix _ _ _ _ (by simp; omega)]
      rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hxs]
    · rw [foldl_prefix _ _ _ _ (by simp; omega)]
      rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hxs]
    · intro i hi
      have := hval xs hxs i hi
      rw [List.take_of_length_le (by simp [Circuit.size])] at this
      exact this
