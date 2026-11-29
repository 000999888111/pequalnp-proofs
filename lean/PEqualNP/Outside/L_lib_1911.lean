import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1911_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private lemma list_getD_append_lt {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD, List.getElem?_append_left h]

private lemma list_getD_append_ge {α : Type} (a b : List α) (i : Nat) (d : α)
    (h : a.length ≤ i) : (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp only [List.getD, List.getElem?_append_right h]

private lemma wires_length_aux (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
    x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp only [List.length_append, List.length_singleton]
      omega

private lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  exact wires_length_aux C.gates x

private lemma wires_append_gate (gs : List Gate) (g : Gate) (x : List Bool) :
    ({ gates := gs ++ [g], output := 0 } : Circuit).wires x =
    ({ gates := gs, output := 0 } : Circuit).wires x ++
      [g.op.eval (g.inputs.map fun i => (({ gates := gs, output := 0 } : Circuit).wires x).getD i false)] := by
  simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma wires_prefix_getD (gs : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length) :
    (({ gates := gs, output := 0 } : Circuit).wires x).getD w false = x.getD w false := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
      rw [wires_append_gate, list_getD_append_lt]
      · exact ih
      · rw [wires_length]; omega

private lemma wires_take_getD (gs1 gs2 : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length + gs1.length) :
    (({ gates := gs1 ++ gs2, output := 0 } : Circuit).wires x).getD w false =
    (({ gates := gs1, output := 0 } : Circuit).wires x).getD w false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
      rw [← List.append_assoc, wires_append_gate, list_getD_append_lt]
      · exact ih
      · rw [wires_length, Circuit.size, List.length_append]; omega

private lemma wires_gate_eval (C : Circuit) (x : List Bool) (j : Nat) (hj : j < C.size) :
    (C.wires x).getD (x.length + j) false =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (({ gates := C.gates.take j, output := 0 } : Circuit).wires x).getD i false) := by
  have hj' : j < C.gates.length := hj
  have hsplit : C.gates = (C.gates.take j ++ [C.gates[j]'hj']) ++ C.gates.drop (j + 1) := by
    have h1 : C.gates.take (j + 1) = C.gates.take j ++ [C.gates[j]'hj'] := List.take_succ_eq_append_getElem hj'
    rw [← h1, List.take_append_drop]
  have hlen1 : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj')
  have hlen2 : (C.gates.take j ++ [C.gates[j]'hj']).length = j + 1 := by
    rw [List.length_append, hlen1, List.length_singleton]
  have hgate : gateAt C j = C.gates[j]'hj' := by
    simp only [gateAt, List.getD, List.getElem?_eq_getElem hj', Option.getD_some]
  have hCeq : C.wires x = ({ gates := C.gates, output := 0 } : Circuit).wires x := rfl
  rw [hCeq]
  conv_lhs => rw [hsplit]
  rw [wires_take_getD (C.gates.take j ++ [C.gates[j]'hj']) (C.gates.drop (j + 1)) x (x.length + j) (by omega)]
  rw [wires_append_gate, list_getD_append_ge]
  · rw [wires_length, Circuit.size, hlen1, Nat.sub_self, hgate]
    rfl
  · rw [wires_length, Circuit.size, hlen1]

private lemma wires_gate_or2 (C : Circuit) (x : List Bool) (j u v : Nat)
    (hj : j < C.size)
    (hRB : ReadsBack x.length C)
    (hop : (gateAt C j).op = GateOp.or)
    (hinp : (gateAt C j).inputs = [u, v]) :
    (C.wires x).getD (x.length + j) false =
    ((C.wires x).getD u false || (C.wires x).getD v false) := by
  have hu : u < x.length + j := hRB j hj u (by rw [hinp]; simp)
  have hv : v < x.length + j := hRB j hj v (by rw [hinp]; simp)
  have hlen : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hget : ∀ w < x.length + j,
      (({ gates := C.gates.take j, output := 0 } : Circuit).wires x).getD w false =
      (C.wires x).getD w false := by
    intro w hw
    have hCeq : C.wires x = ({ gates := C.gates.take j ++ C.gates.drop j, output := 0 } : Circuit).wires x := by
      simp only [Circuit.wires, ← hsplit]
    rw [hCeq, wires_take_getD]
    omega
  rw [wires_gate_eval C x j hj, hop, hinp]
  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  rw [hget u hu, hget v hv]

private def unitVec (m : Nat) (l : Fin m) : List Bool :=
  List.ofFn (fun z : Fin m => decide (z = l))

private lemma unitVec_length (m : Nat) (l : Fin m) : (unitVec m l).length = m := by
  simp [unitVec]

private lemma unitVec_getD (m : Nat) (l : Fin m) (w : Nat) (hw : w < m) :
    (unitVec m l).getD w false = decide (w = l.val) := by
  simp only [unitVec, List.getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some, Fin.ext_iff]

private def Fits (n : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def Supplies (n : Nat) (D : Bool → Fin n → Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∃ C : Circuit,
    ReadsBack (2 * n) C ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
      (∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)) ∧
      ∀ b i, ∃ w < 2 * n + C.size, level w ≤ D b i ∧ ∀ l : Fin (2 * n),
        (C.wires (unitVec (2 * n) l)).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private noncomputable def wireSupp (m : Nat) (C : Circuit) (w : Nat) : Finset (Fin m) :=
  Finset.univ.filter (fun l : Fin m => (C.wires (unitVec m l)).getD w false = true)

private lemma wireSupp_input (m : Nat) (C : Circuit) (w : Nat) (hw : w < m) :
    wireSupp m C w = {⟨w, hw⟩} := by
  ext l
  simp only [wireSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : (C.wires (unitVec m l)).getD w false = (unitVec m l).getD w false := by
    exact wires_prefix_getD C.gates (unitVec m l) w (by rw [unitVec_length]; exact hw)
  rw [h1, unitVec_getD m l w hw, decide_eq_true_eq]
  constructor
  · intro h; exact Fin.ext h.symm
  · intro h; rw [h]

private lemma gate_or2_inputs (m : Nat) (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.size) :
    ∃ u v : Nat, (gateAt C j).op = GateOp.or ∧ (gateAt C j).inputs = [u, v] ∧
      u < m + j ∧ v < m + j := by
  have hmem : gateAt C j ∈ C.gates := by
    have hgate : gateAt C j = C.gates[j] := by
      simp only [gateAt, List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hgate]
    exact List.getElem_mem hj
  rcases hOr2 (gateAt C j) hmem with ⟨hop, hlen⟩
  rcases List.length_eq_two.mp hlen with ⟨u, v, huv⟩
  refine ⟨u, v, hop, huv, hRB j hj u (by rw [huv]; simp), hRB j hj v (by rw [huv]; simp)⟩

private lemma wireSupp_gate (m : Nat) (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : Nat) (hj : j < C.size) :
    ∃ u v : Nat, (gateAt C j).inputs = [u, v] ∧ u < m + j ∧ v < m + j ∧
      wireSupp m C (m + j) = wireSupp m C u ∪ wireSupp m C v := by
  rcases gate_or2_inputs m C hRB hOr2 j hj with ⟨u, v, hop, huv, hu, hv⟩
  refine ⟨u, v, huv, hu, hv, ?_⟩
  ext l
  simp only [wireSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (unitVec m l).length = m := unitVec_length m l
  have hev := wires_gate_or2 C (unitVec m l) j u v hj (by rwa [hlen]) hop huv
  rw [hlen] at hev
  rw [hev, Bool.or_eq_true]

private lemma card_wireSupp_le_pow_level {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hL0 : ∀ w < m, level w = 0)
    (hLG : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (m + j)) :
    ∀ w < m + C.size, (wireSupp m C w).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      by_cases hwm : w < m
      · rw [wireSupp_input m C w hwm, Finset.card_singleton, hL0 w hwm]
        norm_num
      · let j := w - m
        have hj : j < C.size := by omega
        have hwj : m + j = w := by omega
        rcases wireSupp_gate m C hRB hOr2 j hj with ⟨u, v, huv, hu, hv, hsupp⟩
        rw [← hwj, hsupp]
        have hlu : level u < level (m + j) := hLG j hj u (by rw [huv]; simp)
        have hlv : level v < level (m + j) := hLG j hj v (by rw [huv]; simp)
        have hcu : (wireSupp m C u).card ≤ 2 ^ (level u) := ih u (by omega) (by omega)
        have hcv : (wireSupp m C v).card ≤ 2 ^ (level v) := ih v (by omega) (by omega)
        have hpu : 2 ^ (level u) ≤ 2 ^ (level (m + j) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpv : 2 ^ (level v) ≤ 2 ^ (level (m + j) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (level (m + j) - 1) + 2 ^ (level (m + j) - 1) = 2 ^ (level (m + j)) := by
          have hpos : 1 ≤ level (m + j) := by omega
          have heq : level (m + j) = (level (m + j) - 1) + 1 := by omega
          conv_rhs => rw [heq, Nat.pow_succ]
          omega
        calc (wireSupp m C u ∪ wireSupp m C v).card
            ≤ (wireSupp m C u).card + (wireSupp m C v).card := Finset.card_union_le _ _
          _ ≤ 2 ^ (level (m + j) - 1) + 2 ^ (level (m + j) - 1) := by omega
          _ = 2 ^ (level (m + j)) := hpow

private def targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image (fun j : Fin n => ⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩)

private lemma targetLit_inj (n : Nat) (i : Fin n) :
    Function.Injective (fun j : Fin n => (⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ : Fin (2 * n))) := by
  intro j1 j2 heq
  have hv := congrArg Fin.val heq
  dsimp only at hv
  apply Fin.ext
  by_cases h1 : j1 = i <;> by_cases h2 : j2 = i <;> simp only [h1, h2, ↓reduceIte] at hv <;> omega

private lemma card_targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) :
    (targetSupp n i S).card = S.card :=
  Finset.card_image_of_injective S (targetLit_inj n i)

private lemma fits_iff_or {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i z : Fin n) (hne : i ≠ z) :
    (∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ↔
    ((i ∈ M false i ∧ i ∈ M true z) ∨ (z ∈ M false i ∧ z ∈ M true z)) := by
  constructor
  · rintro ⟨j, h1, h2, hiff⟩
    by_cases hji : j = i
    · left; subst hji; exact ⟨h1, h2⟩
    · have hjz : j = z := by
        by_contra hnz
        exact hji (hiff.mpr hnz)
      right; subst hjz; exact ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨i, h1, h2, by simp [hne]⟩
    · exact ⟨z, h1, h2, by simp [hne.symm]⟩

private structure Built (m : Nat) where
  gates : List Gate
  lvl : Nat → Nat
  supp : Nat → Finset (Fin m)
  hRB : ReadsBack m { gates := gates, output := 0 }
  hOr2 : ∀ g ∈ gates, g.op = GateOp.or ∧ g.inputs.length = 2
  hLvl0 : ∀ w < m, lvl w = 0
  hSupp0 : ∀ w (hw : w < m), supp w = {⟨w, hw⟩}
  hLvlG : ∀ j < gates.length, ∀ w ∈ (gateAt { gates := gates, output := 0 } j).inputs, lvl w < lvl (m + j)
  hEval : ∀ w < m + gates.length, ∀ l : Fin m,
    (({ gates := gates, output := 0 } : Circuit).wires (unitVec m l)).getD w false = decide (l ∈ supp w)

private def Built.init (m : Nat) : Built m where
  gates := []
  lvl := fun _ => 0
  supp := fun w => if hw : w < m then {⟨w, hw⟩} else ∅
  hRB := fun j hj => by simp at hj
  hOr2 := fun _ hg => by simp at hg
  hLvl0 := fun _ _ => rfl
  hSupp0 := fun w hw => by simp only [hw, ↓reduceDIte]
  hLvlG := fun j hj => by simp at hj
  hEval := fun w hw l => by
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [Circuit.wires, List.foldl_nil, unitVec_getD m l w hw, hw, ↓reduceDIte,
      Finset.mem_singleton, Fin.ext_iff, eq_comm]

private def Built.pushOr {m : Nat} (B : Built m) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length) : Built m where
  gates := B.gates ++ [⟨GateOp.or, [u, v]⟩]
  lvl := fun w => if w = m + B.gates.length then max (B.lvl u) (B.lvl v) + 1 else B.lvl w
  supp := fun w => if w = m + B.gates.length then B.supp u ∪ B.supp v else B.supp w
  hRB := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      exact B.hRB j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption
  hOr2 := by
    intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact B.hOr2 g h1
    · exact ⟨rfl, rfl⟩
  hLvl0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hLvl0 w hw
  hSupp0 := by
    intro w hw
    have hne : w ≠ m + B.gates.length := by omega
    simp only [hne, ↓reduceIte]
    exact B.hSupp0 w hw
  hLvlG := by
    intro j hj w hw
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } j =
          gateAt { gates := B.gates, output := 0 } j := by
        simp only [gateAt, list_getD_append_lt B.gates _ j _ hlt]
      rw [hgt] at hw
      have hwm : w < m + j := B.hRB j hlt w hw
      have hne1 : w ≠ m + B.gates.length := by omega
      have hne2 : m + j ≠ m + B.gates.length := by omega
      simp only [hne1, hne2, ↓reduceIte]
      exact B.hLvlG j hlt w hw
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      have hgt : gateAt { gates := B.gates ++ [⟨GateOp.or, [u, v]⟩], output := 0 } B.gates.length =
          ⟨GateOp.or, [u, v]⟩ := by
        simp only [gateAt, list_getD_append_ge B.gates _ B.gates.length _ (le_refl _), Nat.sub_self]
        rfl
      rw [hgt] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw' | hw'
      · rw [hw']
        have hne : u ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_left _ _)
      · rw [hw']
        have hne : v ≠ m + B.gates.length := by omega
        simp only [hne, ↓reduceIte]
        exact Nat.lt_succ_of_le (le_max_right _ _)
  hEval := by
    intro w hw l
    rw [List.length_append, List.length_singleton] at hw
    rw [wires_append_gate]
    have hlen : (({ gates := B.gates, output := 0 } : Circuit).wires (unitVec m l)).length =
        m + B.gates.length := by
      rw [wires_length, unitVec_length, Circuit.size]
    by_cases hlt : w < m + B.gates.length
    · have hne : w ≠ m + B.gates.length := by omega
      rw [list_getD_append_lt _ _ w false (by omega)]
      simp only [hne, ↓reduceIte]
      exact B.hEval w hlt l
    · have hweq : w = m + B.gates.length := by omega
      subst hweq
      rw [list_getD_append_ge _ _ (m + B.gates.length) false (by omega), hlen, Nat.sub_self]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      rw [B.hEval u hu l, B.hEval v hv l]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, Finset.mem_union]
      by_cases h1 : l ∈ B.supp u <;> by_cases h2 : l ∈ B.supp v <;> simp [h1, h2]

private def Extends {m : Nat} (B1 B2 : Built m) : Prop :=
  B1.gates.length ≤ B2.gates.length ∧
  ∀ w < m + B1.gates.length, B2.lvl w = B1.lvl w ∧ B2.supp w = B1.supp w

private lemma Extends.refl {m : Nat} (B : Built m) : Extends B B :=
  ⟨le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma Extends.trans {m : Nat} {B1 B2 B3 : Built m}
    (h12 : Extends B1 B2) (h23 : Extends B2 B3) : Extends B1 B3 :=
  ⟨le_trans h12.1 h23.1, fun w hw => by
    have h1 := h12.2 w hw
    have hle := h12.1
    have h2 := h23.2 w (by omega)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

private lemma Extends.pushOr {m : Nat} (B : Built m) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length) :
    Extends B (B.pushOr u v hu hv) := by
  refine ⟨by simp [Built.pushOr], fun w hw => ?_⟩
  have hne : w ≠ m + B.gates.length := by omega
  simp [Built.pushOr, hne]

private lemma pushOr_len {m : Nat} (B : Built m) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length) :
    (B.pushOr u v hu hv).gates.length = B.gates.length + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_lvl {m : Nat} (B : Built m) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length) :
    (B.pushOr u v hu hv).lvl (m + B.gates.length) = max (B.lvl u) (B.lvl v) + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_supp {m : Nat} (B : Built m) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length) :
    (B.pushOr u v hu hv).supp (m + B.gates.length) = B.supp u ∪ B.supp v := by
  simp [Built.pushOr]

private lemma buildTree (m : Nat) : ∀ (k : Nat) (B : Built m) (L : List (Fin m)),
    1 ≤ L.length → L.length ≤ 2 ^ k →
    ∃ (B' : Built m) (w : Nat), Extends B B' ∧ w < m + B'.gates.length ∧
      B'.lvl w ≤ k ∧ B'.supp w = L.toFinset := by
  intro k
  induction k with
  | zero =>
      intro B L hne hle
      have hlen1 : L.length = 1 := by simp only [Nat.pow_zero] at hle; omega
      cases L with
      | nil => simp at hne
      | cons a t =>
          cases t with
          | nil =>
              refine ⟨B, a.val, Extends.refl B, by have := a.isLt; omega, ?_, ?_⟩
              · rw [B.hLvl0 a.val a.isLt]
              · rw [B.hSupp0 a.val a.isLt]; simp
          | cons _ _ => simp at hlen1
  | succ k ih =>
      intro B L hne hle
      by_cases hle' : L.length ≤ 2 ^ k
      · rcases ih B L hne hle' with ⟨B', w, hE, hw, hlvl, hsupp⟩
        exact ⟨B', w, hE, hw, by omega, hsupp⟩
      · have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        let L1 := L.take (2 ^ k)
        let L2 := L.drop (2 ^ k)
        have hL1_len : L1.length = 2 ^ k := List.length_take_of_le (by omega)
        have hL2_len : L2.length = L.length - 2 ^ k := List.length_drop
        rcases ih B L1 (by omega) (by omega) with ⟨B1, w1, hE1, hw1, hlvl1, hsupp1⟩
        rcases ih B1 L2 (by omega) (by omega) with ⟨B2, w2, hE2, hw2, hlvl2, hsupp2⟩
        have hw1' : w1 < m + B2.gates.length := by have := hE2.1; omega
        let B3 := B2.pushOr w1 w2 hw1' hw2
        have hE3 : Extends B2 B3 := Extends.pushOr B2 w1 w2 hw1' hw2
        refine ⟨B3, m + B2.gates.length, (hE1.trans hE2).trans hE3, ?_, ?_, ?_⟩
        · dsimp [B3]; rw [pushOr_len]; omega
        · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
        · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
          ext x
          simp only [Finset.mem_union, List.mem_toFinset, ← List.mem_append, L1, L2,
            List.take_append_drop]

private lemma buildAllTrees {n : Nat} (A : Fin n → Finset (Fin n)) (d : Fin n → Nat)
    (hA : ∀ i : Fin n, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ (d i)) :
    ∀ t : Nat, t ≤ n →
      ∃ (B : Built (2 * n)) (W : ∀ i : Fin n, i.val < t → Nat),
        ∀ i (hi : i.val < t),
          W i hi < 2 * n + B.gates.length ∧
          B.lvl (W i hi) ≤ d i ∧
          B.supp (W i hi) = targetSupp n i (A i) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨Built.init (2 * n), fun _ hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨B1, W1, hW1⟩
      let i0 : Fin n := ⟨t, by omega⟩
      let S0 := targetSupp n i0 (A i0)
      have hcard : S0.card = (A i0).card := card_targetSupp n i0 (A i0)
      have hlen : S0.toList.length = (A i0).card := by rw [Finset.length_toList, hcard]
      rcases buildTree (2 * n) (d i0) B1 S0.toList (by have := (hA i0).1; omega)
          (by have := (hA i0).2; omega) with ⟨B2, w0, hE, hw0, hlvl0, hsupp0⟩
      let W2 : ∀ i : Fin n, i.val < t + 1 → Nat := fun i hi =>
        if hlt : i.val < t then W1 i hlt else w0
      refine ⟨B2, W2, fun i hi => ?_⟩
      by_cases hlt : i.val < t
      · simp only [W2, hlt, ↓reduceDIte]
        have h1 := hW1 i hlt
        refine ⟨by have := hE.1; omega, ?_, ?_⟩
        · rw [(hE.2 _ h1.1).1]; exact h1.2.1
        · rw [(hE.2 _ h1.1).2]; exact h1.2.2
      · simp only [W2, hlt, ↓reduceDIte]
        have hieq : i = i0 := Fin.ext (by dsimp [i0]; omega)
        subst hieq
        refine ⟨hw0, hlvl0, ?_⟩
        rw [hsupp0]
        ext x; simp [S0]

private lemma supplies_of_card_le {n : Nat} (A : Fin n → Finset (Fin n)) (d : Fin n → Nat)
    (hA : ∀ i : Fin n, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ (d i)) :
    Supplies n (fun _ => d) (fun _ => A) := by
  rcases buildAllTrees A d hA n (le_refl n) with ⟨B, W, hW⟩
  let C : Circuit := { gates := B.gates, output := 0 }
  refine ⟨C, B.hRB, B.hOr2, B.lvl, B.hLvl0, B.hLvlG, fun _ i => ?_⟩
  have hi := hW i i.isLt
  refine ⟨W i i.isLt, hi.1, hi.2.1, fun l => ?_⟩
  rw [B.hEval (W i i.isLt) hi.1 l, hi.2.2]
  simp only [targetSupp, Finset.mem_image]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
  · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩

private lemma mem_finset_product {α β : Type} (s : Finset α) (t : Finset β) (p : α × β) :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

private lemma forward_dir {n : Nat} (F : Fin n → Finset (Fin n)) (d : Fin n → Nat)
    (hF_irref : ∀ i : Fin n, i ∉ F i)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ i, i ∈ A i ∧ F i ⊆ A i)
    (hfits : Fits n (fun _ => A))
    (hsup : Supplies n (fun _ => d) (fun _ => A)) :
    ∀ S : Finset (Fin n),
      S.sum (fun i => (F i).card) +
        ((S.product S).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)).card
        ≤ S.sum (fun i => 2 ^ (d i) - 1) := by
  rcases hsup with ⟨C, hRB, hOr2, level, hL0, hLG, hW⟩
  have hcardA : ∀ i : Fin n, (A i).card ≤ 2 ^ (d i) := by
    intro i
    rcases hW false i with ⟨w, hw, hle, hev⟩
    have hws : wireSupp (2 * n) C w = targetSupp n i (A i) := by
      ext l
      simp only [wireSupp, targetSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [hev l, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
      · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    have hc := card_wireSupp_le_pow_level C hRB hOr2 level hL0 hLG w hw
    rw [hws, card_targetSupp] at hc
    exact le_trans hc (Nat.pow_le_pow_right (by omega) hle)
  let R : Fin n → Finset (Fin n) := fun i => (A i).erase i \ F i
  have hFR : ∀ i : Fin n, (F i).card + (R i).card ≤ 2 ^ (d i) - 1 := by
    intro i
    have hFsub : F i ⊆ (A i).erase i := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, (hA i).2 hx⟩
      intro heq; rw [heq] at hx; exact hF_irref i hx
    have hsum := Finset.card_sdiff_add_card_eq_card hFsub
    have her : ((A i).erase i).card = (A i).card - 1 := Finset.card_erase_of_mem (hA i).1
    have hc := hcardA i
    dsimp only [R]
    omega
  intro S
  let E := (S.product S).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)
  let φ : Fin n × Fin n → ( _ : Fin n) × Fin n := fun ij =>
    if ij.2 ∈ A ij.1 then ⟨ij.1, ij.2⟩ else ⟨ij.2, ij.1⟩
  have hE_le : E.card ≤ (S.sigma R).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, E, Finset.mem_filter, mem_finset_product] at hp
      rcases hp with ⟨⟨haS, hbS⟩, hab, hbF, haF⟩
      have hne : p.1 ≠ p.2 := ne_of_lt hab
      have hor := (fits_iff_or (fun _ => A) p.1 p.2 hne).mp (hfits p.1 p.2 hne)
      simp only [Finset.mem_coe, Finset.mem_sigma, φ, R, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hba : p.2 ∈ A p.1
      · simp only [hba, ↓reduceIte]
        exact ⟨haS, ⟨hne.symm, trivial⟩, hbF⟩
      · simp only [hba, ↓reduceIte]
        have hab_mem : p.1 ∈ A p.2 := by
          rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact False.elim (hba h1)
        exact ⟨hbS, ⟨hne, hab_mem⟩, haF⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, E, Finset.mem_filter, mem_finset_product] at hp1 hp2
      have hlt1 : p1.1 < p1.2 := hp1.2.1
      have hlt2 : p2.1 < p2.2 := hp2.2.1
      dsimp only [φ] at heq
      by_cases h1 : p1.2 ∈ A p1.1 <;> by_cases h2 : p2.2 ∈ A p2.1 <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · have hf := congrArg Sigma.fst heq
        have hs := congrArg Sigma.snd heq
        exact Prod.ext hf hs
      · have hf : p1.1 = p2.2 := congrArg Sigma.fst heq
        have hs : p1.2 = p2.1 := congrArg Sigma.snd heq
        exact False.elim (not_lt.mpr (le_of_lt hlt2) (by rw [← hf, ← hs]; exact hlt1))
      · have hf : p1.2 = p2.1 := congrArg Sigma.fst heq
        have hs : p1.1 = p2.2 := congrArg Sigma.snd heq
        exact False.elim (not_lt.mpr (le_of_lt hlt2) (by rw [← hf, ← hs]; exact hlt1))
      · have hf := congrArg Sigma.fst heq
        have hs := congrArg Sigma.snd heq
        exact Prod.ext hs hf
  calc S.sum (fun i => (F i).card) + E.card
      ≤ S.sum (fun i => (F i).card) + (S.sigma R).card := Nat.add_le_add_left hE_le _
    _ = S.sum (fun i => (F i).card) + S.sum (fun i => (R i).card) := by rw [Finset.card_sigma]
    _ = S.sum (fun i => (F i).card + (R i).card) := Finset.sum_add_distrib.symm
    _ ≤ S.sum (fun i => 2 ^ (d i) - 1) := Finset.sum_le_sum (fun i _ => hFR i)

private lemma backward_dir {n : Nat} (F : Fin n → Finset (Fin n)) (d : Fin n → Nat)
    (hHall : ∀ S : Finset (Fin n),
      S.sum (fun i => (F i).card) +
        ((S.product S).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)).card
        ≤ S.sum (fun i => 2 ^ (d i) - 1)) :
    ∃ A : Fin n → Finset (Fin n), (∀ i, i ∈ A i ∧ F i ⊆ A i) ∧
      Fits n (fun _ => A) ∧ Supplies n (fun _ => d) (fun _ => A) := by
  classical
  have hF_le : ∀ i : Fin n, (F i).card ≤ 2 ^ (d i) - 1 := by
    intro i
    have h := hHall {i}
    simp only [Finset.sum_singleton] at h
    omega
  let cap : Fin n → Nat := fun i => (2 ^ (d i) - 1) - (F i).card
  have hFcap : ∀ i : Fin n, (F i).card + cap i = 2 ^ (d i) - 1 := by
    intro i; dsimp [cap]; have := hF_le i; omega
  let U : Finset (Fin n × Fin n) :=
    (Finset.univ.product Finset.univ).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)
  let slots : Fin n → Finset (Fin n × Nat) := fun i =>
    (Finset.range (cap i)).image (fun k => (i, k))
  have hcard_slots : ∀ i : Fin n, (slots i).card = cap i := by
    intro i
    dsimp [slots]
    rw [Finset.card_image_of_injective _ (fun k1 k2 h => congrArg Prod.snd h), Finset.card_range]
  have hdisj_slots : ∀ i j : Fin n, i ≠ j → Disjoint (slots i) (slots j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [slots, Finset.mem_image] at hxi hxj
    rcases hxi with ⟨_, _, rfl⟩
    rcases hxj with ⟨_, _, heq⟩
    exact hij (congrArg Prod.fst heq).symm
  let t : { e : Fin n × Fin n // e ∈ U } → Finset (Fin n × Nat) := fun e =>
    slots e.1.1 ∪ slots e.1.2
  have hcond : ∀ T : Finset { e : Fin n × Fin n // e ∈ U }, T.card ≤ (T.biUnion t).card := by
    intro T
    let S : Finset (Fin n) := T.image (fun e => e.1.1) ∪ T.image (fun e => e.1.2)
    have hbiUnion_eq : T.biUnion t = S.biUnion slots := by
      ext x
      simp only [t, S, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨e, heT, hx | hx⟩
        · exact ⟨e.1.1, Or.inl ⟨e, heT, rfl⟩, hx⟩
        · exact ⟨e.1.2, Or.inr ⟨e, heT, rfl⟩, hx⟩
      · rintro ⟨i, (⟨e, heT, rfl⟩ | ⟨e, heT, rfl⟩), hx⟩
        · exact ⟨e, heT, Or.inl hx⟩
        · exact ⟨e, heT, Or.inr hx⟩
    have hcard_bi : (T.biUnion t).card = S.sum cap := by
      rw [hbiUnion_eq, Finset.card_biUnion (fun i _ j _ hij => hdisj_slots i j hij)]
      exact Finset.sum_congr rfl (fun i _ => hcard_slots i)
    let ES := (S.product S).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)
    have hT_le_ES : T.card ≤ ES.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro e heT
      simp only [Finset.mem_coe] at heT ⊢
      have heU := e.2
      simp only [U, Finset.mem_filter, mem_finset_product, Finset.mem_univ, true_and] at heU
      simp only [ES, S, Finset.mem_filter, mem_finset_product, Finset.mem_union, Finset.mem_image]
      exact ⟨⟨Or.inl ⟨e, heT, rfl⟩, Or.inr ⟨e, heT, rfl⟩⟩, heU⟩
    have hS := hHall S
    have hSsum : S.sum (fun i => 2 ^ (d i) - 1) = S.sum (fun i => (F i).card) + S.sum cap := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hFcap i).symm)
    rw [hcard_bi]
    change S.sum (fun i => (F i).card) + ES.card ≤ S.sum (fun i => 2 ^ (d i) - 1) at hS
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond with ⟨f, hf_inj, hf_mem⟩
  let Eof : Fin n → Finset { e : Fin n × Fin n // e ∈ U } := fun i =>
    Finset.univ.filter (fun e => (f e).1 = i)
  let other : Fin n → { e : Fin n × Fin n // e ∈ U } → Fin n := fun i e =>
    if e.1.1 = i then e.1.2 else e.1.1
  let A : Fin n → Finset (Fin n) := fun i =>
    insert i (F i ∪ (Eof i).image (other i))
  have hA_basic : ∀ i : Fin n, i ∈ A i ∧ F i ⊆ A i := by
    intro i
    refine ⟨Finset.mem_insert_self i _, fun x hx => ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hfits : Fits n (fun _ => A) := by
    intro i z hne
    rw [fits_iff_or (fun _ => A) i z hne]
    by_cases hzi : z ∈ F i
    · right; exact ⟨(hA_basic i).2 hzi, (hA_basic z).1⟩
    · by_cases hiz : i ∈ F z
      · left; exact ⟨(hA_basic i).1, (hA_basic z).2 hiz⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have heU : (i, z) ∈ U := by
            simp only [U, Finset.mem_filter, mem_finset_product, Finset.mem_univ, true_and]
            exact ⟨hlt, hzi, hiz⟩
          let e : { p : Fin n × Fin n // p ∈ U } := ⟨(i, z), heU⟩
          have hm := hf_mem e
          simp only [t, slots, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
          rcases hm with ⟨k, _, hfk⟩ | ⟨k, _, hfk⟩
          · have hf1 : (f e).1 = i := congrArg Prod.fst hfk.symm
            right
            refine ⟨?_, (hA_basic z).1⟩
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, ?_⟩
            simp [other, e]
          · have hf1 : (f e).1 = z := congrArg Prod.fst hfk.symm
            left
            refine ⟨(hA_basic i).1, ?_⟩
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, ?_⟩
            simp [other, e, hne]
        · have heU : (z, i) ∈ U := by
            simp only [U, Finset.mem_filter, mem_finset_product, Finset.mem_univ, true_and]
            exact ⟨hgt, hiz, hzi⟩
          let e : { p : Fin n × Fin n // p ∈ U } := ⟨(z, i), heU⟩
          have hm := hf_mem e
          simp only [t, slots, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
          rcases hm with ⟨k, _, hfk⟩ | ⟨k, _, hfk⟩
          · have hf1 : (f e).1 = z := congrArg Prod.fst hfk.symm
            left
            refine ⟨(hA_basic i).1, ?_⟩
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, ?_⟩
            simp [other, e]
          · have hf1 : (f e).1 = i := congrArg Prod.fst hfk.symm
            right
            refine ⟨?_, (hA_basic z).1⟩
            apply Finset.mem_insert_of_mem
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩, ?_⟩
            simp [other, e, hne.symm]
  have hA_card : ∀ i : Fin n, 1 ≤ (A i).card ∧ (A i).card ≤ 2 ^ (d i) := by
    intro i
    refine ⟨Finset.card_pos.mpr ⟨i, (hA_basic i).1⟩, ?_⟩
    have hEof_le : (Eof i).card ≤ cap i := by
      have hcard_r : (Finset.range (cap i)).card = cap i := Finset.card_range (cap i)
      rw [← hcard_r]
      refine Finset.card_le_card_of_injOn (fun e => (f e).2) ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Eof, Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_coe, Finset.mem_range]
        have hm := hf_mem e
        simp only [t, slots, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
        rcases hm with ⟨k, hk, hfk⟩ | ⟨k, hk, hfk⟩
        · have h1 : e.1.1 = i := by rw [← he, ← hfk]
          have h2 : (f e).2 = k := congrArg Prod.snd hfk.symm
          rw [h2, ← h1]; exact hk
        · have h1 : e.1.2 = i := by rw [← he, ← hfk]
          have h2 : (f e).2 = k := congrArg Prod.snd hfk.symm
          rw [h2, ← h1]; exact hk
      · intro e1 he1 e2 he2 h2eq
        simp only [Finset.mem_coe, Eof, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        exact hf_inj (Prod.ext (he1.trans he2.symm) h2eq)
    have h1 : (A i).card ≤ (F i ∪ (Eof i).image (other i)).card + 1 := Finset.card_insert_le _ _
    have h2 : (F i ∪ (Eof i).image (other i)).card ≤ (F i).card + ((Eof i).image (other i)).card :=
      Finset.card_union_le _ _
    have h3 : ((Eof i).image (other i)).card ≤ (Eof i).card := Finset.card_image_le
    have h4 : (F i).card + cap i = 2 ^ (d i) - 1 := hFcap i
    have h5 : 1 ≤ 2 ^ (d i) := Nat.one_le_two_pow
    omega
  exact ⟨A, hA_basic, hfits, supplies_of_card_le A d hA_card⟩

end PEqualNP.Outside.L_lib_1911_aux

theorem PEqualNP.Outside.L_lib_1911 :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let supplies := fun (D : Bool → Fin n → Nat) (M : Bool → Fin n → Finset (Fin n)) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        (∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
          level w < level (2*n+j)) ∧
        ∀ b i, ∃ w < 2*n+C.size, level w ≤ D b i ∧ ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun z : Fin (2*n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  ∀ (P : Bool → Fin n → Finset (Fin n)) (d : Fin n → Nat),
    let F := fun i => ((P false i ∪ P true i).erase i)
    (∃ A : Fin n → Finset (Fin n), (∀ i, i ∈ A i ∧ F i ⊆ A i) ∧
      fits (fun _ => A) ∧ supplies (fun _ => d) (fun _ => A)) ↔
    ∀ S : Finset (Fin n),
      S.sum (fun i => (F i).card) +
        ((S.product S).filter (fun ij => ij.1 < ij.2 ∧ ij.2 ∉ F ij.1 ∧ ij.1 ∉ F ij.2)).card
        ≤ S.sum (fun i => 2^(d i)-1) := by
  intro n _ fits supplies P d F
  constructor
  · rintro ⟨A, hA, hfits, hsup⟩
    exact PEqualNP.Outside.L_lib_1911_aux.forward_dir F d
      (fun i hi => (Finset.mem_erase.mp hi).1 rfl) A hA hfits hsup
  · intro hHall
    exact PEqualNP.Outside.L_lib_1911_aux.backward_dir F d hHall
