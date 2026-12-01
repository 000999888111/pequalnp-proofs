import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116663

open PEqualNP.CircuitLowerBounds

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def read (gs : List Gate) (x : List Bool) (i : ℕ) : Bool :=
  (gs.foldl step x).getD i false

def AO (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

def target (x : List Bool) : Bool :=
  decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2,
    x.getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧
    x.getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

theorem lengthTape (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, step, ih]; omega

theorem getSnoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false =
      if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem gateMono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (h : ∀ i ∈ g.inputs, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
      g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases hg with he | he
  · simp only [he, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
    exact fun hh a ha => h a ha (hh a ha)
  · simp only [he, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
    exact fun ⟨a, ha, hh⟩ => ⟨a, ha, h a ha hh⟩

theorem support (N : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, AO g) (R : Finset ℕ) :
    ∃ S : Finset ℕ, S.card ≤ R.card + gs.length ∧ ∀ x y : List Bool,
      x.length = N → y.length = N →
      (∀ i ∈ S, x.getD i false = true → y.getD i false = true) →
      ∀ w ∈ R, read gs x w = true → read gs y w = true := by
  induction gs using List.reverseRecOn generalizing R with
  | nil => exact ⟨R, by simp, fun x y _ _ h => by simpa [read] using h⟩
  | append_singleton gs g ih =>
    have hg' : ∀ g' ∈ gs, AO g' := fun g' h => hg g' (by simp [h])
    have hg0 : AO g := hg g (by simp)
    let t := N + gs.length
    let R0 := if t ∈ R then R.erase t ∪ g.inputs.toFinset else R
    obtain ⟨S, hc, hS⟩ := ih hg' R0
    refine ⟨S, ?_, ?_⟩
    · have hcard : R0.card ≤ R.card + 1 := by
        simp only [R0]; split_ifs with ht
        · have := Finset.card_union_le (R.erase t) g.inputs.toFinset
          have := Finset.card_erase_of_mem ht
          have := List.toFinset_card_le g.inputs
          have : 0 < R.card := Finset.card_pos.2 ⟨t, ht⟩
          have := hg0.2
          omega
        · omega
      simp; omega
    · intro x y hx hy hxy w hw
      have e := hS x y hx hy hxy
      simp only [read, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
      rw [getSnoc, getSnoc, lengthTape, lengthTape, hx, hy]
      split_ifs with h1 h3
      · exact e w (by simp only [R0]; split_ifs <;> simp_all; omega)
      · have ht : t ∈ R := by simp only [t]; rw [← h3]; exact hw
        apply gateMono g hg0.1
        intro i hi
        exact e i (by simp [R0, ht, hi])
      · simp

theorem notDecreases (g : Gate) (hg : g.op = GateOp.not) (x y : List Bool)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => y.getD i false) = true →
      g.op.eval (g.inputs.map fun i => x.getD i false) = true := by
  cases hs : g.inputs with
  | nil => simp [hg, GateOp.eval]
  | cons i rest =>
    simp only [hg, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_true'] 
    cases hx : x.getD i false <;> cases hy : y.getD i false <;> simp_all

def neighbor (i : Fin 8) : Fin 8 := (![4, 4, 5, 5, 0, 0, 0, 0] : Fin 8 → Fin 8) i

def low (i : Fin 8) (j : Fin 8) : Bool := decide (j = neighbor i)

def high (i : Fin 8) (j : Fin 8) : Bool := low i j || decide (j = i)

theorem targetEssential : ∀ i : Fin 8,
    target (List.ofFn (low i)) = false ∧ target (List.ofFn (high i)) = true := by decide

theorem lowHigh (i : Fin 8) (w : ℕ) :
    (List.ofFn (low i)).getD w false = true → (List.ofFn (high i)).getD w false = true := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp [high]
  exact Or.inl

theorem highLow (i : Fin 8) (w : ℕ) (h : w ≠ i.val) :
    (List.ofFn (high i)).getD w false = true → (List.ofFn (low i)).getD w false = true := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp_all [high, Fin.ext_iff]

def witness : Circuit := ⟨[
    ⟨.or, [0, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 9]⟩,
    ⟨.or, [0, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [5, 6]⟩,
    ⟨.or, [13, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

theorem witnessBasis : ∀ g ∈ witness.gates, AO g := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool,
    witness.eval (List.ofFn x) = target (List.ofFn x) := by decide


open PEqualNP.CircuitLowerBounds

theorem replace
    (pre post : List Gate) (g : Gate) (out : ℕ)
    (hp : ∀ a ∈ pre, AO a) (hq : ∀ a ∈ post, AO a) (hn : g.op = GateOp.not)
    (hc : ∀ x : Fin 8 → Bool,
      read (pre ++ g :: post) (List.ofFn x) out = target (List.ofFn x)) :
    ∃ k : List Gate, ∃ o : ℕ,
      (∀ a ∈ k, AO a) ∧ k.length ≤ (pre ++ g :: post).length ∧
        ∀ x : Fin 8 → Bool, read k (List.ofFn x) o = target (List.ofFn x) := by
  let t := 8 + pre.length
  obtain ⟨S, hSc, hS⟩ := support (t + 1) post hq {out}
  by_cases ht : t ∈ S
  · obtain ⟨T, hTc, hT⟩ := support 8 pre hp (S.erase t)
    have hcard : 8 ≤ T.card := by
      have hsub : Finset.range 8 ⊆ T := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let i : Fin 8 := ⟨j, hj'⟩
        by_contra hjT
        let X := pre.foldl step (List.ofFn (low i))
        let Y := pre.foldl step (List.ofFn (high i))
        have hx : X.length = t := by simp [X, t, lengthTape]
        have hy : Y.length = t := by simp [Y, t, lengthTape]
        have hxy : ∀ w, X.getD w false = true → Y.getD w false = true := by
          intro w hw
          obtain ⟨U, _, hU⟩ := support 8 pre hp {w}
          exact hU _ _ (by simp) (by simp) (fun u _ => lowHigh i u) w (by simp) hw
        have hyx : ∀ w ∈ S.erase t, Y.getD w false = true → X.getD w false = true := by
          exact hT _ _ (by simp) (by simp) (fun w hw => highLow i w fun eq => hjT (by simpa [eq, i] using hw))
        have hin : ∀ w ∈ S, (step Y g).getD w false = true → (step X g).getD w false = true := by
          intro w hw
          simp only [step]
          rw [getSnoc, getSnoc, hx, hy]
          split_ifs with hlt heq
          · exact hyx w (Finset.mem_erase.mpr ⟨by omega, hw⟩)
          · exact notDecreases g hn X Y hxy
          · simp
        have hlenX : (step X g).length = t + 1 := by simp [step, hx]
        have hlenY : (step Y g).length = t + 1 := by simp [step, hy]
        have heh := hc (high i)
        have hel := hc (low i)
        rw [(targetEssential i).2] at heh
        rw [(targetEssential i).1] at hel
        have hpout : read post (step Y g) out = true := by
          simpa only [read, List.foldl_append, List.foldl_cons, Y] using heh
        have hlout : read post (step X g) out = false := by
          simpa only [read, List.foldl_append, List.foldl_cons, X] using hel
        have := hS _ _ hlenY hlenX hin out (by simp) hpout
        simp [hlout] at this
      simpa using Finset.card_le_card hsub
    rw [Finset.card_singleton] at hSc
    have hErase := Finset.card_erase_of_mem ht
    have hNonzero : 0 < S.card := Finset.card_pos.mpr ⟨t, ht⟩
    refine ⟨witness.gates, witness.output, witnessBasis, ?_, ?_⟩
    · simp [witness]
      omega
    · intro x
      exact witnessCorrect x
  · let z : Gate := ⟨.or, []⟩
    refine ⟨pre ++ z :: post, out, ?_, by simp, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hp a ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨Or.inr rfl, by simp [z]⟩
        · exact hq a ha
    · intro x
      let X := pre.foldl step (List.ofFn x)
      have hx : X.length = t := by simp [X, t, lengthTape]
      have hlenZ : (step X z).length = t + 1 := by simp [step, hx]
      have hlenG : (step X g).length = t + 1 := by simp [step, hx]
      have heq : ∀ w ∈ S, (step X z).getD w false = (step X g).getD w false := by
        intro w hw
        have hn : w ≠ t := fun e => ht (e ▸ hw)
        simp only [step]
        rw [getSnoc, getSnoc, hx]
        simp [hn]
      have he : read post (step X z) out = read post (step X g) out := by
        have h1 := hS _ _ hlenZ hlenG (fun w hw => by rw [heq w hw]; exact id) out (by simp)
        have h2 := hS _ _ hlenG hlenZ (fun w hw => by rw [heq w hw]; exact id) out (by simp)
        cases hz : read post (step X z) out <;> cases hg' : read post (step X g) out <;>
          simp_all
      have hh : read post (step X g) out = target (List.ofFn x) := by
        simpa only [read, List.foldl_append, List.foldl_cons, X] using hc x
      simpa only [read, List.foldl_append, List.foldl_cons, X] using he.trans hh

theorem splitNot
    (pre post : List Gate) (g : Gate) (hg : g.op = GateOp.not)
    (h : ∀ i j : Fin (pre ++ g :: post).length,
       ((pre ++ g :: post).get i).op = GateOp.not →
       ((pre ++ g :: post).get j).op = GateOp.not → i = j) :
    (∀ a ∈ pre, a.op ≠ GateOp.not) ∧ (∀ a ∈ post, a.op ≠ GateOp.not) := by
  have hmid : pre.length < (pre ++ g :: post).length := by simp
  let mid : Fin (pre ++ g :: post).length := ⟨pre.length, hmid⟩
  have hm : ((pre ++ g :: post).get mid).op = GateOp.not := by
    simpa [mid, List.get_eq_getElem, List.getElem_append_right] using hg
  constructor
  · intro a ha ha'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    let k : Fin (pre ++ g :: post).length := ⟨i, by omega⟩
    have hk : ((pre ++ g :: post).get k).op = GateOp.not := by
      simpa [k, List.get_eq_getElem, List.getElem_append_left, hi] using ha'
    have hh := congrArg Fin.val (h k mid hk hm)
    change i = pre.length at hh
    omega
  · intro a ha ha'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    let k : Fin (pre ++ g :: post).length := ⟨pre.length + 1 + i, by simp; omega⟩
    have hk : ((pre ++ g :: post).get k).op = GateOp.not := by
      have eq : pre.length + 1 + i - pre.length = i + 1 := by omega
      have hki : pre.length + 1 + i < (pre ++ g :: post).length := by simp; omega
      change ((pre ++ g :: post)[pre.length + 1 + i]'hki).op = GateOp.not
      rw [List.getElem_append_right (by omega)]
      simpa [eq] using ha' 
    have hh := congrArg Fin.val (h k mid hk hm)
    change pre.length + 1 + i = pre.length at hh
    omega

end PEqualNP.Outside.L_meta_116663

theorem PEqualNP.Outside.L_meta_116663 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 0, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by

  intro gs out hBasis hUnique hCompute
  let aoOf : ∀ a ∈ gs, a.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not → PEqualNP.Outside.L_meta_116663.AO a := by
    intro a ha hn
    obtain ⟨hop, hf⟩ := hBasis a ha
    exact ⟨hop.elim Or.inl (fun h => h.elim Or.inr fun e => (hn e).elim), hf⟩
  by_cases hNot : ∃ a ∈ gs, a.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, hg, hop⟩ := hNot
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
    obtain ⟨hp, hq⟩ := PEqualNP.Outside.L_meta_116663.splitNot pre post g hop hUnique
    exact PEqualNP.Outside.L_meta_116663.replace pre post g out
      (fun a ha => aoOf a (List.mem_append_left _ ha) (hp a ha))
      (fun a ha => aoOf a (List.mem_append_right _ (List.mem_cons_of_mem _ ha)) (hq a ha))
      hop hCompute
  · exact ⟨gs, out, fun a ha => aoOf a ha fun h => hNot ⟨a, ha, h⟩, le_rfl, hCompute⟩
