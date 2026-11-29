import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1942_aux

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
  List.ofFn (fun h : Fin m => decide (h = l))

private lemma unitVec_length (m : Nat) (l : Fin m) : (unitVec m l).length = m := by
  simp [unitVec]

private lemma unitVec_getD (m : Nat) (l : Fin m) (w : Nat) (hw : w < m) :
    (unitVec m l).getD w false = decide (w = l.val) := by
  simp only [unitVec, List.getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some, Fin.ext_iff]

private def Fits (n : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def Makes (n : Nat) (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) : Prop :=
  ReadsBack (2 * n) C ∧
  (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
  ∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
    (C.wires (unitVec (2 * n) l)).getD w false =
      decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))

private def Shallow (n : Nat) (C : Circuit) (h : Nat) : Prop :=
  ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
    ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (gateAt C j).inputs, level w < level (2 * n + j)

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

private lemma pos_mem_targetSupp (n : Nat) (i : Fin n) (S : Finset (Fin n)) :
    (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ targetSupp n i S ↔ i ∈ S := by
  simp only [targetSupp, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, heq⟩
    have hv := congrArg Fin.val heq
    dsimp only at hv
    by_cases hji : j = i
    · rwa [← hji]
    · simp only [hji, ↓reduceIte] at hv; omega
  · intro hi
    exact ⟨i, hi, by simp⟩

private lemma other_pos_notMem_targetSupp (n : Nat) (i i' : Fin n) (hne : i' ≠ i)
    (S : Finset (Fin n)) :
    (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ targetSupp n i S := by
  simp only [targetSupp, Finset.mem_image]
  rintro ⟨j, _, heq⟩
  have hv := congrArg Fin.val heq
  dsimp only at hv
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte] at hv
    exact hne (Fin.ext (by omega))
  · simp only [hji, ↓reduceIte] at hv
    omega

private lemma wireSupp_eq_targetSupp {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hmakes : Makes n M C) (b : Bool) (i : Fin n) :
    ∃ w < 2 * n + C.size, wireSupp (2 * n) C w = targetSupp n i (M b i) := by
  rcases hmakes.2.2 b i with ⟨w, hw, hev⟩
  refine ⟨w, hw, ?_⟩
  ext l
  simp only [wireSupp, targetSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  rw [hev l, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hlv⟩
    exact ⟨j, hj, Fin.ext hlv.symm⟩
  · rintro ⟨j, hj, hlj⟩
    exact ⟨j, hj, by rw [← hlj]⟩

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

private structure Built (m H : Nat) where
  gates : List Gate
  lvl : Nat → Nat
  supp : Nat → Finset (Fin m)
  hRB : ReadsBack m { gates := gates, output := 0 }
  hOr2 : ∀ g ∈ gates, g.op = GateOp.or ∧ g.inputs.length = 2
  hLvl0 : ∀ w < m, lvl w = 0
  hSupp0 : ∀ w (hw : w < m), supp w = {⟨w, hw⟩}
  hLvlLe : ∀ j < gates.length, lvl (m + j) ≤ H
  hLvlG : ∀ j < gates.length, ∀ w ∈ (gateAt { gates := gates, output := 0 } j).inputs, lvl w < lvl (m + j)
  hEval : ∀ w < m + gates.length, ∀ l : Fin m,
    (({ gates := gates, output := 0 } : Circuit).wires (unitVec m l)).getD w false = decide (l ∈ supp w)

private def Built.init (m H : Nat) : Built m H where
  gates := []
  lvl := fun _ => 0
  supp := fun w => if hw : w < m then {⟨w, hw⟩} else ∅
  hRB := fun j hj => by simp at hj
  hOr2 := fun _ hg => by simp at hg
  hLvl0 := fun _ _ => rfl
  hSupp0 := fun w hw => by simp only [hw, ↓reduceDIte]
  hLvlLe := fun j hj => by simp at hj
  hLvlG := fun j hj => by simp at hj
  hEval := fun w hw l => by
    simp only [List.length_nil, Nat.add_zero] at hw
    simp only [Circuit.wires, List.foldl_nil, unitVec_getD m l w hw, hw, ↓reduceDIte,
      Finset.mem_singleton, Fin.ext_iff, eq_comm]

private def Built.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) : Built m H where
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
  hLvlLe := by
    intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < B.gates.length
    · have hne : m + j ≠ m + B.gates.length := by omega
      simp only [hne, ↓reduceIte]
      exact B.hLvlLe j hlt
    · have hjeq : j = B.gates.length := by omega
      subst hjeq
      simp only [↓reduceIte]
      omega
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

private def Extends {m H : Nat} (B1 B2 : Built m H) : Prop :=
  B1.gates.length ≤ B2.gates.length ∧
  ∀ w < m + B1.gates.length, B2.lvl w = B1.lvl w ∧ B2.supp w = B1.supp w

private lemma Extends.refl {m H : Nat} (B : Built m H) : Extends B B :=
  ⟨le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

private lemma Extends.trans {m H : Nat} {B1 B2 B3 : Built m H}
    (h12 : Extends B1 B2) (h23 : Extends B2 B3) : Extends B1 B3 :=
  ⟨le_trans h12.1 h23.1, fun w hw => by
    have h1 := h12.2 w hw
    have hle := h12.1
    have h2 := h23.2 w (by omega)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

private lemma Extends.pushOr {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    Extends B (B.pushOr u v hu hv hlu hlv) := by
  refine ⟨by simp [Built.pushOr], fun w hw => ?_⟩
  have hne : w ≠ m + B.gates.length := by omega
  simp [Built.pushOr, hne]

private lemma pushOr_len {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).gates.length = B.gates.length + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_lvl {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).lvl (m + B.gates.length) = max (B.lvl u) (B.lvl v) + 1 := by
  simp [Built.pushOr]

private lemma pushOr_new_supp {m H : Nat} (B : Built m H) (u v : Nat)
    (hu : u < m + B.gates.length) (hv : v < m + B.gates.length)
    (hlu : B.lvl u < H) (hlv : B.lvl v < H) :
    (B.pushOr u v hu hv hlu hlv).supp (m + B.gates.length) = B.supp u ∪ B.supp v := by
  simp [Built.pushOr]

private lemma buildTreeWires {m H : Nat} : ∀ (k : Nat) (base : Nat), base + k ≤ H →
    ∀ (B : Built m H) (L : List Nat),
      1 ≤ L.length → L.length ≤ 2 ^ k →
      (∀ w ∈ L, w < m + B.gates.length ∧ B.lvl w ≤ base) →
      ∃ (B' : Built m H) (w : Nat),
        Extends B B' ∧
        B'.gates.length + 1 ≤ B.gates.length + L.length ∧
        w < m + B'.gates.length ∧
        B'.lvl w ≤ base + k ∧
        B'.supp w = L.toFinset.biUnion B.supp := by
  intro k
  induction k with
  | zero =>
      intro base _ B L hne hle hL
      have hlen1 : L.length = 1 := by simp only [Nat.pow_zero] at hle; omega
      cases L with
      | nil => simp at hne
      | cons a t =>
          cases t with
          | nil =>
              have ha := hL a (by simp)
              refine ⟨B, a, Extends.refl B, by simp, ha.1, by omega, by simp⟩
          | cons _ _ => simp at hlen1
  | succ k ih =>
      intro base hbase B L hne hle hL
      by_cases hle' : L.length ≤ 2 ^ k
      · rcases ih base (by omega) B L hne hle' hL with ⟨B', w, hE, hSz, hw, hlvl, hsupp⟩
        exact ⟨B', w, hE, hSz, hw, by omega, hsupp⟩
      · have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        let L1 := L.take (2 ^ k)
        let L2 := L.drop (2 ^ k)
        have hL1_len : L1.length = 2 ^ k := List.length_take_of_le (by omega)
        have hL2_len : L2.length = L.length - 2 ^ k := List.length_drop
        have hL1_mem : ∀ w ∈ L1, w ∈ L := fun w hw => List.mem_of_mem_take hw
        have hL2_mem : ∀ w ∈ L2, w ∈ L := fun w hw => List.mem_of_mem_drop hw
        rcases ih base (by omega) B L1 (by omega) (by omega) (fun w hw => hL w (hL1_mem w hw)) with
          ⟨B1, w1, hE1, hSz1, hw1, hlvl1, hsupp1⟩
        rcases ih base (by omega) B1 L2 (by omega) (by omega) (fun w hw => by
          have h0 := hL w (hL2_mem w hw)
          exact ⟨by have := hE1.1; omega, by rw [(hE1.2 w h0.1).1]; exact h0.2⟩) with
          ⟨B2, w2, hE2, hSz2, hw2, hlvl2, hsupp2⟩
        have hw1' : w1 < m + B2.gates.length := by have := hE2.1; omega
        have hlu : B2.lvl w1 < H := by rw [(hE2.2 w1 hw1).1]; omega
        have hlv : B2.lvl w2 < H := by omega
        let B3 := B2.pushOr w1 w2 hw1' hw2 hlu hlv
        have hE3 : Extends B2 B3 := Extends.pushOr B2 _ _ _ _ _ _
        have hLen3 : B3.gates.length = B2.gates.length + 1 := pushOr_len B2 _ _ _ _ _ _
        refine ⟨B3, m + B2.gates.length, (hE1.trans hE2).trans hE3, by omega, by omega, ?_, ?_⟩
        · dsimp [B3]; rw [pushOr_new_lvl, (hE2.2 w1 hw1).1]; omega
        · dsimp [B3]; rw [pushOr_new_supp, (hE2.2 w1 hw1).2, hsupp1, hsupp2]
          have hcongr2 : L2.toFinset.biUnion B1.supp = L2.toFinset.biUnion B.supp := by
            refine Finset.biUnion_congr rfl (fun w hw => ?_)
            have h0 := hL w (hL2_mem w (List.mem_toFinset.mp hw))
            exact (hE1.2 w h0.1).2
          rw [hcongr2]
          ext x
          simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
          constructor
          · rintro (⟨w, hw, hx⟩ | ⟨w, hw, hx⟩)
            · exact ⟨w, hL1_mem w hw, hx⟩
            · exact ⟨w, hL2_mem w hw, hx⟩
          · rintro ⟨w, hw, hx⟩
            have hmem : w ∈ L1 ++ L2 := by rw [List.take_append_drop]; exact hw
            rcases List.mem_append.mp hmem with hw1 | hw2
            · left; exact ⟨w, hw1, hx⟩
            · right; exact ⟨w, hw2, hx⟩

private lemma exists_depth_h_circuit {n h : Nat} (M : Bool → Fin n → Finset (Fin n))
    (hself : ∀ b i, i ∈ M b i) (hcard : ∀ b i, (M b i).card ≤ 2 ^ h) :
    ∃ C : Circuit, Makes n M C ∧ Shallow n C h := by
  have hbuild_side : ∀ (b : Bool) (B0 : Built (2 * n) h) (r : Nat), r ≤ n →
      ∃ (B' : Built (2 * n) h) (W : ∀ i : Fin n, i.val < r → Nat),
        Extends B0 B' ∧
        ∀ i (hi : i.val < r),
          W i hi < 2 * n + B'.gates.length ∧
          B'.supp (W i hi) = targetSupp n i (M b i) := by
    intro b B0 r
    induction r with
    | zero =>
        intro _
        exact ⟨B0, fun _ hi => False.elim (Nat.not_lt_zero _ hi), Extends.refl B0,
          fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ r0 ih =>
        intro hr0
        rcases ih (by omega) with ⟨B1, W1, hE1, hSp1⟩
        let i0 : Fin n := ⟨r0, by omega⟩
        let S0 : Finset (Fin (2 * n)) := targetSupp n i0 (M b i0)
        let L : List Nat := S0.toList.map Fin.val
        have hL_len : L.length = (M b i0).card := by
          dsimp [L, S0]; rw [List.length_map, Finset.length_toList, card_targetSupp]
        have hL_pos : 1 ≤ L.length := by
          rw [hL_len]; exact Finset.card_pos.mpr ⟨i0, hself b i0⟩
        have hL_le : L.length ≤ 2 ^ h := by rw [hL_len]; exact hcard b i0
        have hL_ok : ∀ w ∈ L, w < 2 * n + B1.gates.length ∧ B1.lvl w ≤ 0 := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
          exact ⟨by have := l.isLt; omega, by rw [B1.hLvl0 _ l.isLt]⟩
        rcases buildTreeWires h 0 (by omega) B1 L hL_pos hL_le hL_ok with
          ⟨B2, w0, hE12, _, hw0, _, hsupp0⟩
        have hsupp0' : B2.supp w0 = targetSupp n i0 (M b i0) := by
          rw [hsupp0]
          ext l
          simp only [Finset.mem_biUnion, List.mem_toFinset, L, S0, List.mem_map, Finset.mem_toList]
          constructor
          · rintro ⟨w, ⟨l', hl', rfl⟩, hl⟩
            rw [B1.hSupp0 _ l'.isLt, Finset.mem_singleton] at hl
            rwa [hl]
          · intro hl
            refine ⟨l.val, ⟨l, hl, rfl⟩, ?_⟩
            rw [B1.hSupp0 _ l.isLt]; simp
        let W2 : ∀ i : Fin n, i.val < r0 + 1 → Nat := fun i hi =>
          if hlt : i.val < r0 then W1 i hlt else w0
        refine ⟨B2, W2, hE1.trans hE12, fun i hi => ?_⟩
        by_cases hlt : i.val < r0
        · simp only [W2, hlt, ↓reduceDIte]
          have h1 := hSp1 i hlt
          refine ⟨by have := hE12.1; omega, ?_⟩
          rw [(hE12.2 _ h1.1).2]; exact h1.2
        · simp only [W2, hlt, ↓reduceDIte]
          have heq : i = i0 := Fin.ext (by dsimp [i0]; omega)
          subst heq
          exact ⟨hw0, hsupp0'⟩
  rcases hbuild_side false (Built.init (2 * n) h) n (le_refl n) with ⟨B1, Wf, _, hSpF⟩
  rcases hbuild_side true B1 n (le_refl n) with ⟨B2, Wt, hE12, hSpT⟩
  let C : Circuit := { gates := B2.gates, output := 0 }
  refine ⟨C, ⟨B2.hRB, B2.hOr2, fun b i => ?_⟩,
    ⟨B2.lvl, B2.hLvl0, fun j hj => ⟨B2.hLvlLe j hj, B2.hLvlG j hj⟩⟩⟩
  cases b
  · have hi := hSpF i i.isLt
    have hw : Wf i i.isLt < 2 * n + B2.gates.length := by have := hE12.1; omega
    refine ⟨Wf i i.isLt, hw, fun l => ?_⟩
    rw [B2.hEval (Wf i i.isLt) hw l, (hE12.2 _ hi.1).2, hi.2]
    simp only [targetSupp, Finset.mem_image]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩
  · have hi := hSpT i i.isLt
    refine ⟨Wt i i.isLt, hi.1, fun l => ?_⟩
    rw [B2.hEval (Wt i i.isLt) hi.1 l, hi.2]
    simp only [targetSupp, Finset.mem_image]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, hlj⟩; exact ⟨j, hj, by rw [← hlj]⟩
    · rintro ⟨j, hj, hlv⟩; exact ⟨j, hj, Fin.ext hlv.symm⟩

private def Pairs (m : Nat) : Finset (Fin m × Fin m) :=
  (Finset.univ.product Finset.univ).filter (fun p => p.1 < p.2)

private lemma mem_pairs {m : Nat} (p : Fin m × Fin m) :
    p ∈ Pairs m ↔ p.1 < p.2 := by
  rcases p with ⟨a, b⟩
  simp [Pairs]

private lemma card_pairs (m : Nat) : (Pairs m).card = m.choose 2 := by
  induction m with
  | zero => simp [Pairs]
  | succ m ih =>
      have hsplit : Pairs (m + 1) =
          (Pairs m).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
          (Finset.univ : Finset (Fin m)).image (fun a => (a.castSucc, Fin.last m)) := by
        ext ⟨a, b⟩
        simp only [mem_pairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · intro hlt
          by_cases hbm : b.val < m
          · left
            refine ⟨(⟨a.val, by omega⟩, ⟨b.val, hbm⟩), ?_, ?_, ?_⟩
            · exact hlt
            · exact Fin.ext rfl
            · exact Fin.ext rfl
          · right
            have hbeq : b = Fin.last m := Fin.ext (by have := b.isLt; dsimp [Fin.last]; omega)
            have ham : a.val < m := by
              have : a.val < b.val := hlt
              have := b.isLt; omega
            exact ⟨⟨a.val, ham⟩, Fin.ext rfl, hbeq.symm⟩
        · rintro (⟨⟨a1, b1⟩, hlt, rfl, rfl⟩ | ⟨a1, rfl, rfl⟩)
          · exact hlt
          · exact a1.isLt
      have hdisj : Disjoint ((Pairs m).image (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin m)).image (fun a => (a.castSucc, Fin.last m))) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a1, b1⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨a2, _, heq⟩
        have hb : b1.castSucc = Fin.last m := (Prod.mk.inj heq).2.symm
        have hv := congrArg Fin.val hb
        have := b1.isLt; dsimp [Fin.last] at hv; omega
      have hinj1 : Function.Injective (fun p : Fin m × Fin m => (p.1.castSucc, p.2.castSucc)) := by
        intro p1 p2 h
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1)) (Fin.ext (by simpa using congrArg Fin.val h2))
      have hinj2 : Function.Injective (fun a : Fin m => (a.castSucc, Fin.last m)) := by
        intro a1 a2 h
        exact Fin.ext (by simpa using congrArg Fin.val (Prod.mk.inj h).1)
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, ih, Finset.card_univ, Fintype.card_fin]
      rw [show (m + 1).choose 2 = m.choose 1 + m.choose 2 from Nat.choose_succ_succ m 1, Nat.choose_one_right]
      omega

private lemma card_pairs_filter_mem {m : Nat} (S : Finset (Fin m)) :
    ((Pairs m).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard 2 S]
  have himg : ((Pairs m).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).image (fun p => ({p.1, p.2} : Finset (Fin m))) =
      S.powersetCard 2 := by
    ext T
    simp only [Finset.mem_image, Finset.mem_filter, mem_pairs, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hne : a ≠ b := ne_of_lt hab
        rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    · rintro ⟨hsub, hcard⟩
      rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
      have hx : x ∈ S := hsub (by simp)
      have hy : y ∈ S := hsub (by simp)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(x, y), ⟨hlt, hx, hy⟩, rfl⟩
      · refine ⟨(y, x), ⟨hgt, hy, hx⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [← himg]
  refine (Finset.card_image_of_injOn (fun p1 h1 p2 h2 heq => ?_)).symm
  have hp1 : p1.1 < p1.2 := (mem_pairs p1).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
  have hp2 : p2.1 < p2.2 := (mem_pairs p2).mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1
  have hmem1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
  have hmem2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin m)) := by rw [← heq]; simp
  have hmem3 : p2.1 ∈ ({p1.1, p1.2} : Finset (Fin m)) := by rw [heq]; simp
  have hmem4 : p2.2 ∈ ({p1.1, p1.2} : Finset (Fin m)) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3 hmem4
  have hlt1 : p1.1.val < p1.2.val := hp1
  have hlt2 : p2.1.val < p2.2.val := hp2
  rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
  · exfalso; rw [h11, h21] at hlt1; omega
  · exact Prod.ext h11 h22
  · exfalso; rw [h12, h21] at hlt1; omega
  · exfalso; rw [h12, h22] at hlt1; omega

private def Valid (n h d : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ Fits n M ∧ ∃ C, Makes n M C ∧ Shallow n C h

private def Lost (n : Nat) (M B : Bool → Fin n → Finset (Fin n)) : Nat :=
  Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card + (M true i \ B true i).card)

private lemma valid_regular {n h d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M) :
    (∀ b i, ((M b i).erase i).card = d) ∧
    (∀ b i, (M b i).card = d + 1) ∧
    (∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) ∧
    (∀ z : Fin n, (Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i)).card = d) := by
  have hself : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  have hle : ∀ b i, ((M b i).erase i).card ≤ d := by
    intro b i
    rw [Finset.card_erase_of_mem (hself b i)]
    have := (hV.1 b i).2
    omega
  let offP : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)
  have hoff_card : offP.card = 2 * n * d := by
    have hbij : (Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i)).image
        (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) = offP := by
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase,
        offP, Finset.mem_filter, Finset.mem_product, and_self, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i1, j1⟩, ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
      · intro hne; exact ⟨⟨i, j⟩, ⟨hne.symm, trivial⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    rw [Finset.card_sigma _ _]
    have heach : ∀ i : Fin n, (Finset.univ.erase i).card = 2 * d := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hcov : ∀ p ∈ offP,
      1 ≤ (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
          (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0) := by
    intro ⟨i, z⟩ hp
    have hne : i ≠ z := (Finset.mem_filter.mp hp).2
    have hfit := (fits_iff_or M i z hne).mp (hV.2.1 i z hne)
    rcases hfit with ⟨_, hiz⟩ | ⟨hzi, _⟩
    · have hm : i ∈ (M true z).erase z := Finset.mem_erase.mpr ⟨hne, hiz⟩
      simp only [hm, ↓reduceIte]; split_ifs <;> omega
    · have hm : z ∈ (M false i).erase i := Finset.mem_erase.mpr ⟨hne.symm, hzi⟩
      simp only [hm, ↓reduceIte]; split_ifs <;> omega
  have hsum_f : offP.sum (fun p => if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) =
      Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) := by
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.sigma (fun i : Fin n => (M false i).erase i)).image
        (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) =
        offP.filter (fun p => p.2 ∈ (M false p.1).erase p.1) := by
      ext ⟨i, z⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        offP, Finset.mem_product, and_self, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i1, z1⟩, ⟨hne, hz⟩, rfl, rfl⟩; exact ⟨hne.symm, hne, hz⟩
      · rintro ⟨_, hne, hz⟩; exact ⟨⟨i, z⟩, ⟨hne, hz⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    exact Finset.card_sigma _ _
  have hsum_t : offP.sum (fun p => if p.1 ∈ (M true p.2).erase p.2 then 1 else 0) =
      Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) := by
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.sigma (fun z : Fin n => (M true z).erase z)).image
        (fun x : (_ : Fin n) × Fin n => (x.2, x.1)) =
        offP.filter (fun p => p.1 ∈ (M true p.2).erase p.2) := by
      ext ⟨i, z⟩
      simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        offP, Finset.mem_product, and_self, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨z1, i1⟩, ⟨hne, hi⟩, rfl, rfl⟩; exact ⟨hne, hne, hi⟩
      · rintro ⟨_, hne, hi⟩; exact ⟨⟨z, i⟩, ⟨hne, hi⟩, rfl, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun x1 x2 h => by
      cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl)]
    exact Finset.card_sigma _ _
  have hsum_le_f : Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) ≤ n * d := by
    calc Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card)
        ≤ Finset.univ.sum (fun _ : Fin n => d) := Finset.sum_le_sum (fun i _ => hle false i)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_le_t : Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) ≤ n * d := by
    calc Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card)
        ≤ Finset.univ.sum (fun _ : Fin n => d) := Finset.sum_le_sum (fun z _ => hle true z)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_ge : offP.card ≤
      Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) +
      Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) := by
    rw [← hsum_f, ← hsum_t, ← Finset.sum_add_distrib]
    calc offP.card = offP.sum (fun _ => 1) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ offP.sum (fun p => (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
            (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) := Finset.sum_le_sum hcov
  have hsum_eq_f : Finset.univ.sum (fun i : Fin n => ((M false i).erase i).card) = n * d := by
    have : 2 * n * d = n * d + n * d := by ring
    omega
  have hsum_eq_t : Finset.univ.sum (fun z : Fin n => ((M true z).erase z).card) = n * d := by
    have : 2 * n * d = n * d + n * d := by ring
    omega
  have hreg_er : ∀ b i, ((M b i).erase i).card = d := by
    intro b i
    cases b
    · have hsum_diff : Finset.univ.sum (fun j : Fin n => d - ((M false j).erase j).card) = 0 := by
        have hadd : Finset.univ.sum (fun j : Fin n => ((M false j).erase j).card) +
            Finset.univ.sum (fun j : Fin n => d - ((M false j).erase j).card) =
            Finset.univ.sum (fun _ : Fin n => d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := hle false j; omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        omega
      have h0 := (Finset.sum_eq_zero_iff.mp hsum_diff) i (Finset.mem_univ i)
      have := hle false i; omega
    · have hsum_diff : Finset.univ.sum (fun j : Fin n => d - ((M true j).erase j).card) = 0 := by
        have hadd : Finset.univ.sum (fun j : Fin n => ((M true j).erase j).card) +
            Finset.univ.sum (fun j : Fin n => d - ((M true j).erase j).card) =
            Finset.univ.sum (fun _ : Fin n => d) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have := hle true j; omega
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hadd
        omega
      have h0 := (Finset.sum_eq_zero_iff.mp hsum_diff) i (Finset.mem_univ i)
      have := hle true i; omega
  have hreg_card : ∀ b i, (M b i).card = d + 1 := by
    intro b i
    have h1 := hreg_er b i
    rw [Finset.card_erase_of_mem (hself b i)] at h1
    have hpos : 1 ≤ (M b i).card := Finset.card_pos.mpr ⟨i, hself b i⟩
    omega
  have hcomp : ∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z) := by
    have hsum_exc : offP.sum (fun p =>
        ((if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
         (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) - 1) = 0 := by
      have hadd : offP.sum (fun _ => 1) + offP.sum (fun p =>
          ((if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
           (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) - 1) =
          offP.sum (fun p => (if p.2 ∈ (M false p.1).erase p.1 then 1 else 0) +
           (if p.1 ∈ (M true p.2).erase p.2 then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have := hcov p hp; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_f, hsum_t] at hadd
      have : 2 * n * d = n * d + n * d := by ring
      omega
    intro i z hne
    have hp : (i, z) ∈ offP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
    have h0 := (Finset.sum_eq_zero_iff.mp hsum_exc) (i, z) hp
    have h1 := hcov (i, z) hp
    dsimp only at h0 h1
    by_cases hf : z ∈ (M false i).erase i <;> by_cases ht : i ∈ (M true z).erase z
    · simp only [hf, ht, ↓reduceIte] at h0; omega
    · constructor
      · intro _ hmem; exact ht (Finset.mem_erase.mpr ⟨hne, hmem⟩)
      · intro _; exact (Finset.mem_erase.mp hf).2
    · constructor
      · intro hmem; exact False.elim (hf (Finset.mem_erase.mpr ⟨hne.symm, hmem⟩))
      · intro hnot; exact False.elim (hnot (Finset.mem_erase.mp ht).2)
    · simp only [hf, ht, ↓reduceIte] at h1; omega
  have hindeg : ∀ z : Fin n, (Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i)).card = d := by
    intro z
    have heq : Finset.univ.filter (fun i : Fin n => z ∈ (M false i).erase i) =
        (Finset.univ.erase z) \ ((M true z).erase z) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hiz : i = z
      · subst hiz; simp
      · have hc := hcomp i z hiz
        simp only [ne_eq, hiz, Ne.symm hiz, not_false_eq_true, true_and]
        exact hc
    rw [heq]
    have hsub : (M true z).erase z ⊆ Finset.univ.erase z := by
      intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin, hreg_er true z]
    omega
  exact ⟨hreg_er, hreg_card, hcomp, hindeg⟩

private def swBank {n : Nat} (M : Bool → Fin n → Finset (Fin n))
    (p : Fin n × Fin n) (j1 j2 : Fin n) : Bool → Fin n → Finset (Fin n) :=
  fun b u =>
    match b with
    | false =>
        if u = p.1 then insert j2 ((M false p.1).erase j1)
        else if u = p.2 then insert j1 ((M false p.2).erase j2)
        else M false u
    | true =>
        if u = j1 then insert p.1 ((M true j1).erase p.2)
        else if u = j2 then insert p.2 ((M true j2).erase p.1)
        else M true u

private lemma sdiff_insert_erase {α : Type} [DecidableEq α] (S : Finset α) (a b : α)
    (ha : a ∈ S) (hb : b ∉ S) (hab : a ≠ b) :
    S \ insert b (S.erase a) = {a} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hxS, hnot⟩
    by_contra hxa
    exact hnot (Or.inr ⟨hxa, hxS⟩)
  · rintro rfl
    refine ⟨ha, ?_⟩
    rintro (rfl | ⟨hne, _⟩)
    · exact hab rfl
    · exact hne rfl

private lemma card_insert_erase_eq {α : Type} [DecidableEq α] (S : Finset α) (a b : α)
    (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  have hb_not : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hb_not, Finset.card_erase_of_mem ha]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private lemma doubly_regular_of_near_card {n h d t : Nat}
    (hh : 2 ≤ h) (hd : d = 2 ^ h - 1) (ht : t = (d - 1) / 2) (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hV : Valid n h d M)
    {F : Finset (Bool → Fin n → Finset (Fin n))}
    (hnear : ∀ B, B ∈ F ↔ Valid n h d B ∧ Lost n M B = 4)
    (hFcard : F.card = n.choose 2 * t * (t + 1)) :
    ∀ u v : Fin n, u ≠ v → ((M false u).erase u ∩ (M false v).erase v).card = t := by
  classical
  have h2h_ge4 : 4 ≤ 2 ^ h := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have h2h_even : 2 ∣ 2 ^ h := by
    have heq : h = (h - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    exact dvd_mul_left 2 _
  have hd_odd : d = 2 * t + 1 := by
    rcases h2h_even with ⟨q, hq⟩
    have : d - 1 = 2 * (q - 1) := by omega
    have hdiv : (d - 1) / 2 = q - 1 := by rw [this, Nat.mul_div_right _ (by omega)]
    omega
  have hd_pow : d + 1 = 2 ^ h := by omega
  rcases valid_regular hn hV with ⟨hreg_er, hreg_card, hcomp, hindeg⟩
  have hself : ∀ b i, i ∈ M b i := fun b i => (hV.1 b i).1
  let A : Fin n → Finset (Fin n) := fun i => (M false i).erase i
  let D1 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.1 \ A p.2).erase p.2
  let D2 : Fin n × Fin n → Finset (Fin n) := fun p => (A p.2 \ A p.1).erase p.1
  let T : Finset ((_ : Fin n × Fin n) × (Fin n × Fin n)) :=
    (Pairs n).sigma (fun p => D1 p ×ˢ D2 p)
  let sw : ((_ : Fin n × Fin n) × (Fin n × Fin n)) → (Bool → Fin n → Finset (Fin n)) :=
    fun x => swBank M x.1 x.2.1 x.2.2
  have hsw_mem : ∀ x ∈ T, sw x ∈ F := by
    rintro ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ hx
    simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, D1, D2, Finset.mem_erase,
      Finset.mem_sdiff, A] at hx
    rcases hx with ⟨hi12, ⟨hj1_ne2, ⟨hj1_ne1, hj1_M1⟩, hj1_notA2⟩, ⟨hj2_ne1, ⟨hj2_ne2, hj2_M2⟩, hj2_notA1⟩⟩
    have hi_ne : i1 ≠ i2 := ne_of_lt hi12
    have hj1_notM2 : j1 ∉ M false i2 := fun h => hj1_notA2 ⟨hj1_ne2, h⟩
    have hj2_notM1 : j2 ∉ M false i1 := fun h => hj2_notA1 ⟨hj2_ne1, h⟩
    have hj12_ne : j1 ≠ j2 := fun h => hj2_notM1 (h ▸ hj1_M1)
    have hi1_notT1 : i1 ∉ M true j1 := (hcomp i1 j1 hj1_ne1.symm).mp hj1_M1
    have hi2_inT1 : i2 ∈ M true j1 := by
      by_contra h; exact hj1_notM2 ((hcomp i2 j1 hj1_ne2.symm).mpr h)
    have hi2_notT2 : i2 ∉ M true j2 := (hcomp i2 j2 hj2_ne2.symm).mp hj2_M2
    have hi1_inT2 : i1 ∈ M true j2 := by
      by_contra h; exact hj2_notM1 ((hcomp i1 j2 hj2_ne1.symm).mpr h)
    let B := swBank M (i1, i2) j1 j2
    have hB_self : ∀ b u, u ∈ B b u := by
      intro b u
      cases b
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne1.symm, hself false u⟩)
        · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne2.symm, hself false u⟩)
        · exact hself false u
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj1_ne2, hself true u⟩)
        · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hj2_ne1, hself true u⟩)
        · exact hself true u
    have hB_card : ∀ b u, (B b u).card = d + 1 := by
      intro b u
      cases b
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; rw [card_insert_erase_eq _ _ _ hj1_M1 hj2_notM1, hreg_card false u]
        · subst h2; rw [card_insert_erase_eq _ _ _ hj2_M2 hj1_notM2, hreg_card false u]
        · exact hreg_card false u
      · dsimp only [B, swBank]
        split_ifs with h1 h2
        · subst h1; rw [card_insert_erase_eq _ _ _ hi2_inT1 hi1_notT1, hreg_card true u]
        · subst h2; rw [card_insert_erase_eq _ _ _ hi1_inT2 hi2_notT2, hreg_card true u]
        · exact hreg_card true u
    have hB_comp : ∀ u v : Fin n, u ≠ v → (v ∈ B false u ↔ u ∉ B true v) := by
      intro u v huv
      dsimp only [B, swBank]
      by_cases hu1 : u = i1
      · subst hu1
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_erase]
        by_cases hv1 : v = j1
        · subst hv1; simp [hi_ne, hj12_ne]
        · by_cases hv2 : v = j2
          · subst hv2; simp [hi_ne, hj12_ne.symm]
          · simp only [ne_eq, hv1, hv2, ↓reduceIte, false_or, not_false_eq_true, true_and]
            exact hcomp u v huv
      · by_cases hu2 : u = i2
        · subst hu2
          simp only [hu1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          by_cases hv1 : v = j1
          · subst hv1; simp [hi_ne.symm, hj12_ne]
          · by_cases hv2 : v = j2
            · subst hv2; simp [hi_ne.symm, hj12_ne.symm]
            · simp only [ne_eq, hv1, hv2, ↓reduceIte, false_or, not_false_eq_true, true_and]
              exact hcomp u v huv
        · simp only [hu1, hu2, ↓reduceIte]
          by_cases hv1 : v = j1
          · subst hv1
            simp only [ne_eq, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, hu1, hu2, false_or,
              not_false_eq_true, true_and]
            exact hcomp u v huv
          · by_cases hv2 : v = j2
            · subst hv2
              simp only [ne_eq, hv1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, hu1, hu2, false_or,
                not_false_eq_true, true_and]
              exact hcomp u v huv
            · simp only [hv1, hv2, ↓reduceIte]
              exact hcomp u v huv
    have hB_fits : Fits n B := by
      intro u v huv
      rw [fits_iff_or B u v huv]
      by_cases hmem : v ∈ B false u
      · right; exact ⟨hmem, hB_self true v⟩
      · left
        have huT : u ∈ B true v := by
          by_contra hnot; exact hmem ((hB_comp u v huv).mpr hnot)
        exact ⟨hB_self false u, huT⟩
    have hB_circ : ∃ C, Makes n B C ∧ Shallow n C h :=
      exists_depth_h_circuit B hB_self (fun b u => by rw [hB_card b u, hd_pow])
    have hB_lost : Lost n M B = 4 := by
      dsimp only [Lost]
      rw [Finset.sum_add_distrib]
      have hsf : Finset.univ.sum (fun u : Fin n => (M false u \ B false u).card) = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
        have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i2⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i1) _ hi2_mem]
        have h1 : M false i1 \ B false i1 = {j1} := by
          dsimp only [B, swBank]; simp only [↓reduceIte]
          exact sdiff_insert_erase (M false i1) j1 j2 hj1_M1 hj2_notM1 hj12_ne
        have h2 : M false i2 \ B false i2 = {j2} := by
          dsimp only [B, swBank]; simp only [hi_ne.symm, ↓reduceIte]
          exact sdiff_insert_erase (M false i2) j2 j1 hj2_M2 hj1_notM2 hj12_ne.symm
        have hrest : ((Finset.univ.erase i1).erase i2).sum (fun u => (M false u \ B false u).card) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          have hu2 : u ≠ i2 := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          dsimp only [B, swBank]; simp [hu1, hu2]
        rw [h1, h2, hrest, Finset.card_singleton, Finset.card_singleton]
        norm_num
      have hst : Finset.univ.sum (fun u : Fin n => (M true u \ B true u).card) = 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j1)]
        have hj2_mem : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj12_ne.symm, Finset.mem_univ j2⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase j1) _ hj2_mem]
        have h1 : M true j1 \ B true j1 = {i2} := by
          dsimp only [B, swBank]; simp only [↓reduceIte]
          exact sdiff_insert_erase (M true j1) i2 i1 hi2_inT1 hi1_notT1 hi_ne.symm
        have h2 : M true j2 \ B true j2 = {i1} := by
          dsimp only [B, swBank]; simp only [hj12_ne.symm, ↓reduceIte]
          exact sdiff_insert_erase (M true j2) i1 i2 hi1_inT2 hi2_notT2 hi_ne
        have hrest : ((Finset.univ.erase j1).erase j2).sum (fun u => (M true u \ B true u).card) = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          have hu2 : u ≠ j2 := (Finset.mem_erase.mp hu).1
          have hu1 : u ≠ j1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          dsimp only [B, swBank]; simp [hu1, hu2]
        rw [h1, h2, hrest, Finset.card_singleton, Finset.card_singleton]
        norm_num
      omega
    exact (hnear B).mpr ⟨⟨fun b u => ⟨hB_self b u, le_of_eq (hB_card b u)⟩, hB_fits, hB_circ⟩, hB_lost⟩
  have hsw_inj : Set.InjOn sw (T : Set ((_ : Fin n × Fin n) × (Fin n × Fin n))) := by
    rintro ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ hx ⟨⟨i1', i2'⟩, ⟨j1', j2'⟩⟩ hy heq
    have hmemx := Finset.mem_coe.mp hx
    have hmemy := Finset.mem_coe.mp hy
    simp only [T, Finset.mem_sigma, mem_pairs, Finset.mem_product, D1, D2, Finset.mem_erase,
      Finset.mem_sdiff, A] at hmemx hmemy
    rcases hmemx with ⟨hi12, ⟨hj1_ne2, ⟨hj1_ne1, hj1_M1⟩, hj1_notA2⟩, ⟨hj2_ne1, ⟨hj2_ne2, hj2_M2⟩, hj2_notA1⟩⟩
    rcases hmemy with ⟨hi12', ⟨hj1'_ne2, ⟨hj1'_ne1, hj1'_M1⟩, hj1'_notA2⟩, ⟨hj2'_ne1, ⟨hj2'_ne2, hj2'_M2⟩, hj2'_notA1⟩⟩
    have hi_ne : i1 ≠ i2 := ne_of_lt hi12
    have hi'_ne : i1' ≠ i2' := ne_of_lt hi12'
    have hj1_notM2 : j1 ∉ M false i2 := fun h => hj1_notA2 ⟨hj1_ne2, h⟩
    have hj2_notM1 : j2 ∉ M false i1 := fun h => hj2_notA1 ⟨hj2_ne1, h⟩
    have hj12_ne : j1 ≠ j2 := fun h => hj2_notM1 (h ▸ hj1_M1)
    have hj1'_notM2 : j1' ∉ M false i2' := fun h => hj1'_notA2 ⟨hj1'_ne2, h⟩
    have hj2'_notM1 : j2' ∉ M false i1' := fun h => hj2'_notA1 ⟨hj2'_ne1, h⟩
    have hj12'_ne : j1' ≠ j2' := fun h => hj2'_notM1 (h ▸ hj1'_M1)
    have hdiff_set : ∀ (a1 a2 b1 b2 : Fin n), a1 ≠ a2 → b1 ∈ M false a1 → b2 ∉ M false a1 →
        b2 ∈ M false a2 → b1 ∉ M false a2 → b1 ≠ b2 →
        Finset.univ.filter (fun u : Fin n => swBank M (a1, a2) b1 b2 false u ≠ M false u) = {a1, a2} := by
      intro a1 a2 b1 b2 ha hb1 hb2n hb2 hb1n hbne
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        apply hne
        dsimp only [swBank]; simp [hnot.1, hnot.2]
      · rintro (rfl | rfl)
        · intro heq1
          have : b1 ∈ swBank M (u, a2) b1 b2 false u := by rw [heq1]; exact hb1
          dsimp only [swBank] at this; simp [hbne] at this
        · intro heq2
          have : b2 ∈ swBank M (a1, u) b1 b2 false u := by rw [heq2]; exact hb2
          dsimp only [swBank] at this; simp [ha.symm, hbne.symm] at this
    have hset_eq : ({i1, i2} : Finset (Fin n)) = {i1', i2'} := by
      rw [← hdiff_set i1 i2 j1 j2 hi_ne hj1_M1 hj2_notM1 hj2_M2 hj1_notM2 hj12_ne,
          ← hdiff_set i1' i2' j1' j2' hi'_ne hj1'_M1 hj2'_notM1 hj2'_M2 hj1'_notM2 hj12'_ne]
      have hsw_f : swBank M (i1, i2) j1 j2 false = swBank M (i1', i2') j1' j2' false := congrFun heq false
      rw [hsw_f]
    have hmem1 : i1 ∈ ({i1', i2'} : Finset (Fin n)) := by rw [← hset_eq]; simp
    have hmem2 : i2 ∈ ({i1', i2'} : Finset (Fin n)) := by rw [← hset_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have hlt1 : i1.val < i2.val := hi12
    have hlt2 : i1'.val < i2'.val := hi12'
    have hpeq : i1 = i1' ∧ i2 = i2' := by
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exfalso; rw [h11, h21] at hlt1; omega
      · exact ⟨h11, h22⟩
      · exfalso; rw [h12, h21] at hlt1; omega
      · exfalso; rw [h12, h22] at hlt1; omega
    rcases hpeq with ⟨rfl, rfl⟩
    have hj1eq : j1 = j1' := by
      have h1 : ({j1} : Finset (Fin n)) = M false i1 \ swBank M (i1, i2) j1 j2 false i1 := by
        dsimp only [swBank]; simp only [↓reduceIte]
        exact (sdiff_insert_erase (M false i1) j1 j2 hj1_M1 hj2_notM1 hj12_ne).symm
      have h2 : ({j1'} : Finset (Fin n)) = M false i1 \ swBank M (i1, i2) j1' j2' false i1 := by
        dsimp only [swBank]; simp only [↓reduceIte]
        exact (sdiff_insert_erase (M false i1) j1' j2' hj1'_M1 hj2'_notM1 hj12'_ne).symm
      have hsw_i1 : swBank M (i1, i2) j1 j2 false i1 = swBank M (i1, i2) j1' j2' false i1 :=
        congrFun (congrFun heq false) i1
      have hsing : ({j1} : Finset (Fin n)) = {j1'} := by rw [h1, h2, hsw_i1]
      exact Finset.singleton_injective hsing
    have hj2eq : j2 = j2' := by
      have h1 : ({j2} : Finset (Fin n)) = M false i2 \ swBank M (i1, i2) j1 j2 false i2 := by
        dsimp only [swBank]; simp only [hi_ne.symm, ↓reduceIte]
        exact (sdiff_insert_erase (M false i2) j2 j1 hj2_M2 hj1_notM2 hj12_ne.symm).symm
      have h2 : ({j2'} : Finset (Fin n)) = M false i2 \ swBank M (i1, i2) j1' j2' false i2 := by
        dsimp only [swBank]; simp only [hi_ne.symm, ↓reduceIte]
        exact (sdiff_insert_erase (M false i2) j2' j1' hj2'_M2 hj1'_notM2 hj12'_ne.symm).symm
      have hsw_i2 : swBank M (i1, i2) j1 j2 false i2 = swBank M (i1, i2) j1' j2' false i2 :=
        congrFun (congrFun heq false) i2
      have hsing : ({j2} : Finset (Fin n)) = {j2'} := by rw [h1, h2, hsw_i2]
      exact Finset.singleton_injective hsing
    subst hj1eq; subst hj2eq; rfl
  have hT_le_F : (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) ≤ F.card := by
    have hTcard : T.card = (Pairs n).sum (fun p => (D1 p).card * (D2 p).card) := by
      dsimp only [T]
      rw [Finset.card_sigma _ _]
      refine Finset.sum_congr rfl (fun p _ => Finset.card_product _ _)
    rw [← hTcard]
    have hsub : T.image sw ⊆ F := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨x, hx, rfl⟩
      exact hsw_mem x hx
    rw [← Finset.card_image_of_injOn hsw_inj]
    exact Finset.card_le_card hsub
  let c : Fin n × Fin n → Nat := fun p => (A p.1 ∩ A p.2).card
  let e1 : Fin n × Fin n → Nat := fun p => if p.2 ∈ A p.1 then 1 else 0
  let e2 : Fin n × Fin n → Nat := fun p => if p.1 ∈ A p.2 then 1 else 0
  have hD1_card : ∀ p ∈ Pairs n, (D1 p).card + c p + e1 p = d := by
    intro p _
    have hsdiff : (A p.1 \ A p.2).card + (A p.1 ∩ A p.2).card = (A p.1).card :=
      Finset.card_sdiff_add_card_inter (A p.1) (A p.2)
    have hA1 : (A p.1).card = d := hreg_er false p.1
    dsimp only [D1, c, e1]
    by_cases hmem : p.2 ∈ A p.1
    · have hmem_sd : p.2 ∈ A p.1 \ A p.2 := Finset.mem_sdiff.mpr ⟨hmem, by simp [A]⟩
      rw [Finset.card_erase_of_mem hmem_sd]
      have hpos : 1 ≤ (A p.1 \ A p.2).card := Finset.card_pos.mpr ⟨p.2, hmem_sd⟩
      simp only [hmem, ↓reduceIte]; omega
    · have hnot_sd : p.2 ∉ A p.1 \ A p.2 := fun h => hmem (Finset.mem_sdiff.mp h).1
      rw [Finset.erase_eq_of_notMem hnot_sd]
      simp only [hmem, ↓reduceIte]; omega
  have hD2_card : ∀ p ∈ Pairs n, (D2 p).card + c p + e2 p = d := by
    intro p _
    have hsdiff : (A p.2 \ A p.1).card + (A p.2 ∩ A p.1).card = (A p.2).card :=
      Finset.card_sdiff_add_card_inter (A p.2) (A p.1)
    rw [Finset.inter_comm] at hsdiff
    have hA2 : (A p.2).card = d := hreg_er false p.2
    dsimp only [D2, c, e2]
    by_cases hmem : p.1 ∈ A p.2
    · have hmem_sd : p.1 ∈ A p.2 \ A p.1 := Finset.mem_sdiff.mpr ⟨hmem, by simp [A]⟩
      rw [Finset.card_erase_of_mem hmem_sd]
      have hpos : 1 ≤ (A p.2 \ A p.1).card := Finset.card_pos.mpr ⟨p.1, hmem_sd⟩
      simp only [hmem, ↓reduceIte]; omega
    · have hnot_sd : p.1 ∉ A p.2 \ A p.1 := fun h => hmem (Finset.mem_sdiff.mp h).1
      rw [Finset.erase_eq_of_notMem hnot_sd]
      simp only [hmem, ↓reduceIte]; omega
  have hsum_c : (Pairs n).sum c = n * d.choose 2 := by
    have hrew : ∀ p : Fin n × Fin n, c p =
        Finset.univ.sum (fun w : Fin n => if w ∈ A p.1 ∧ w ∈ A p.2 then 1 else 0) := by
      intro p
      dsimp only [c]
      rw [← Finset.card_filter]
      congr 1
      ext w; simp [Finset.mem_inter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    have heach : ∀ w : Fin n,
        (Pairs n).sum (fun p => if w ∈ A p.1 ∧ w ∈ A p.2 then 1 else 0) = d.choose 2 := by
      intro w
      rw [← Finset.card_filter]
      let InW := Finset.univ.filter (fun u : Fin n => w ∈ A u)
      have hfeq : (Pairs n).filter (fun p => w ∈ A p.1 ∧ w ∈ A p.2) =
          (Pairs n).filter (fun p => p.1 ∈ InW ∧ p.2 ∈ InW) := by
        ext p; simp [InW]
      rw [hfeq, card_pairs_filter_mem, hindeg w]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_e : (Pairs n).sum (fun p => e1 p + e2 p) = n * d := by
    rw [Finset.sum_add_distrib]
    have h1 : (Pairs n).sum e1 = ((Pairs n).filter (fun p => p.2 ∈ A p.1)).card := by
      dsimp only [e1]; rw [Finset.card_filter]
    have h2 : (Pairs n).sum e2 = ((Pairs n).filter (fun p => p.1 ∈ A p.2)).card := by
      dsimp only [e2]; rw [Finset.card_filter]
    rw [h1, h2]
    let S1 := (Pairs n).filter (fun p => p.2 ∈ A p.1)
    let S2 := ((Pairs n).filter (fun p => p.1 ∈ A p.2)).image Prod.swap
    have hS2_card : S2.card = ((Pairs n).filter (fun p => p.1 ∈ A p.2)).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      have hlt1 : u < v := (mem_pairs (u, v)).mp (Finset.mem_filter.mp h1).1
      rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, hsw⟩
      have hlt2 : a < b := (mem_pairs (a, b)).mp (Finset.mem_filter.mp hab).1
      have hu : b = u := (Prod.mk.inj hsw).1
      have hv : a = v := (Prod.mk.inj hsw).2
      have h1v : u.val < v.val := hlt1
      have h2v : a.val < b.val := hlt2
      subst hu; subst hv; omega
    have hunion : S1 ∪ S2 = (Finset.univ.sigma A).image (fun x : (_ : Fin n) × Fin n => (x.1, x.2)) := by
      ext ⟨u, v⟩
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, mem_pairs, Finset.mem_image,
        Finset.mem_sigma, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro (⟨_, hv⟩ | ⟨⟨a, b⟩, ⟨_, ha⟩, hsw⟩)
        · exact ⟨⟨u, v⟩, hv, rfl, rfl⟩
        · have hu : b = u := (Prod.mk.inj hsw).1
          have hv : a = v := (Prod.mk.inj hsw).2
          subst hu; subst hv
          exact ⟨⟨b, a⟩, ha, rfl, rfl⟩
      · rintro ⟨⟨u', v'⟩, hvA, rfl, rfl⟩
        have hne : u' ≠ v' := (Finset.mem_erase.mp hvA).1.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨hlt, hvA⟩
        · right; exact ⟨(v', u'), ⟨hgt, hvA⟩, rfl⟩
    rw [← hS2_card, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_image_of_injective _ (fun x1 x2 h => by
        cases x1; cases x2; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2; subst h1; subst h2; rfl),
      Finset.card_sigma _ _]
    have heach : ∀ u : Fin n, (A u).card = d := hreg_er false
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hch_n : n.choose 2 = n * d := by
    have h := Nat.choose_two_right n
    have heq : n - 1 = 2 * d := by omega
    rw [heq] at h
    have hmul : n * (2 * d) = (n * d) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by omega)] at h
    exact h
  have h2ch_d : 2 * d.choose 2 = d * (d - 1) := by
    have h := Nat.choose_two_right d
    have heq : d - 1 = 2 * t := by omega
    have hd1 : d * (d - 1) = 2 * (d * t) := by rw [heq]; ring
    rw [heq] at h
    have hmul : d * (2 * t) = (d * t) * 2 := by ring
    rw [hmul, Nat.mul_div_cancel _ (by omega)] at h
    omega
  let y : Fin n × Fin n → ℤ := fun p => ((D1 p).card : ℤ) + ((D2 p).card : ℤ)
  let δ : Fin n × Fin n → ℤ := fun p => (e1 p : ℤ) - (e2 p : ℤ)
  have hprod_id : ∀ p ∈ Pairs n, (4 : ℤ) * ((D1 p).card : ℤ) * ((D2 p).card : ℤ) = (y p) ^ 2 - (δ p) ^ 2 := by
    intro p hp
    have h1 := hD1_card p hp
    have h2 := hD2_card p hp
    have h1z : ((D1 p).card : ℤ) + (c p : ℤ) + (e1 p : ℤ) = (d : ℤ) := by exact_mod_cast h1
    have h2z : ((D2 p).card : ℤ) + (c p : ℤ) + (e2 p : ℤ) = (d : ℤ) := by exact_mod_cast h2
    have hdiff : ((D1 p).card : ℤ) - ((D2 p).card : ℤ) = -(δ p) := by dsimp only [δ]; linarith
    dsimp only [y]
    nlinarith
  have hsum_y : (Pairs n).sum y = (n.choose 2 : ℤ) * (d : ℤ) := by
    have hy_eq : ∀ p ∈ Pairs n, y p = (2 * (d : ℤ)) - 2 * (c p : ℤ) - ((e1 p : ℤ) + (e2 p : ℤ)) := by
      intro p hp
      have h1z : ((D1 p).card : ℤ) + (c p : ℤ) + (e1 p : ℤ) = (d : ℤ) := by exact_mod_cast hD1_card p hp
      have h2z : ((D2 p).card : ℤ) + (c p : ℤ) + (e2 p : ℤ) = (d : ℤ) := by exact_mod_cast hD2_card p hp
      dsimp only [y]; linarith
    rw [Finset.sum_congr rfl hy_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, card_pairs, nsmul_eq_mul, ← Finset.mul_sum]
    have hcz : (Pairs n).sum (fun p => (c p : ℤ)) = (n : ℤ) * (d.choose 2 : ℤ) := by
      have : (((Pairs n).sum c : Nat) : ℤ) = ((n * d.choose 2 : Nat) : ℤ) := by exact_mod_cast hsum_c
      push_cast at this; exact this
    have hez : (Pairs n).sum (fun p => (e1 p : ℤ) + (e2 p : ℤ)) = (n : ℤ) * (d : ℤ) := by
      have : (((Pairs n).sum (fun p => e1 p + e2 p) : Nat) : ℤ) = ((n * d : Nat) : ℤ) := by exact_mod_cast hsum_e
      push_cast at this; exact this
    rw [hcz, hez]
    have hchnz : (n.choose 2 : ℤ) = (n : ℤ) * (d : ℤ) := by exact_mod_cast hch_n
    have h2chdz : (2 : ℤ) * (d.choose 2 : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
      have hcast : ((2 * d.choose 2 : Nat) : ℤ) = ((d * (d - 1) : Nat) : ℤ) := by exact_mod_cast h2ch_d
      push_cast at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
      exact hcast
    rw [hchnz]
    linear_combination -(n : ℤ) * h2chdz
  have hδ_le1 : ∀ p : Fin n × Fin n, 0 ≤ 1 - (δ p) ^ 2 := by
    intro p
    dsimp only [δ, e1, e2]
    split_ifs <;> norm_num
  have hvar_nonneg : ∀ p ∈ Pairs n, 0 ≤ (y p - (d : ℤ)) ^ 2 + (1 - (δ p) ^ 2) :=
    fun p _ => add_nonneg (sq_nonneg _) (hδ_le1 p)
  have hvar_sum_le : (Pairs n).sum (fun p => (y p - (d : ℤ)) ^ 2 + (1 - (δ p) ^ 2)) ≤ 0 := by
    have hstep : ∀ p ∈ Pairs n, (y p - (d : ℤ)) ^ 2 + (1 - (δ p) ^ 2) =
        (4 : ℤ) * ((D1 p).card : ℤ) * ((D2 p).card : ℤ) - 2 * (d : ℤ) * y p + ((d : ℤ) ^ 2 + 1) := by
      intro p hp
      rw [hprod_id p hp]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, card_pairs, nsmul_eq_mul, hsum_y]
    have hT_z : (Pairs n).sum (fun p => (4 : ℤ) * ((D1 p).card : ℤ) * ((D2 p).card : ℤ)) ≤
        4 * (F.card : ℤ) := by
      have hmul : (Pairs n).sum (fun p => (4 : ℤ) * ((D1 p).card : ℤ) * ((D2 p).card : ℤ)) =
          4 * ((Pairs n).sum (fun p => (D1 p).card * (D2 p).card) : ℤ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => by ring)
      rw [hmul]
      have hcast : ((Pairs n).sum (fun p => (D1 p).card * (D2 p).card) : ℤ) ≤ (F.card : ℤ) := by
        exact_mod_cast hT_le_F
      linarith
    have hFz : (F.card : ℤ) = (n.choose 2 : ℤ) * (t : ℤ) * ((t : ℤ) + 1) := by
      have : (F.card : ℤ) = ((n.choose 2 * t * (t + 1) : Nat) : ℤ) := by exact_mod_cast hFcard
      push_cast at this; exact this
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hd_odd
    rw [hFz] at hT_z
    have hdiff : (4 : ℤ) * ((n.choose 2 : ℤ) * (t : ℤ) * ((t : ℤ) + 1)) -
        2 * (d : ℤ) * ((n.choose 2 : ℤ) * (d : ℤ)) + (n.choose 2 : ℤ) * ((d : ℤ) ^ 2 + 1) = 0 := by
      rw [hdz]; ring
    linarith
  have hvar_sum_eq : (Pairs n).sum (fun p => (y p - (d : ℤ)) ^ 2 + (1 - (δ p) ^ 2)) = 0 :=
    le_antisymm hvar_sum_le (Finset.sum_nonneg hvar_nonneg)
  have hzero_each := (Finset.sum_eq_zero_iff_of_nonneg hvar_nonneg).mp hvar_sum_eq
  have hpair_c : ∀ p ∈ Pairs n, c p = t := by
    intro p hp
    have h0 := hzero_each p hp
    have hsq0 : (y p - (d : ℤ)) ^ 2 = 0 := by linarith [sq_nonneg (y p - (d : ℤ)), hδ_le1 p]
    have hδ0 : 1 - (δ p) ^ 2 = 0 := by linarith [sq_nonneg (y p - (d : ℤ)), hδ_le1 p]
    have hy_eq : y p = (d : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have he_sum : e1 p + e2 p = 1 := by
      dsimp only [δ, e1, e2] at hδ0 ⊢
      split_ifs at hδ0 ⊢ <;> omega
    have h1z : ((D1 p).card : ℤ) + (c p : ℤ) + (e1 p : ℤ) = (d : ℤ) := by exact_mod_cast hD1_card p hp
    have h2z : ((D2 p).card : ℤ) + (c p : ℤ) + (e2 p : ℤ) = (d : ℤ) := by exact_mod_cast hD2_card p hp
    have hez : (e1 p : ℤ) + (e2 p : ℤ) = 1 := by exact_mod_cast he_sum
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hd_odd
    dsimp only [y] at hy_eq
    have hcz : (c p : ℤ) = (t : ℤ) := by linarith
    exact_mod_cast hcz
  intro u v huv
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact hpair_c (u, v) ((mem_pairs (u, v)).mpr hlt)
  · rw [Finset.inter_comm]
    exact hpair_c (v, u) ((mem_pairs (v, u)).mpr hgt)

private lemma cauchy_schwarz_int {α : Type} (S : Finset α) (f : α → ℤ) :
    (S.sum f) ^ 2 ≤ (S.card : ℤ) * S.sum (fun x => (f x) ^ 2) := by
  have hnonneg : (0 : ℤ) ≤ S.sum (fun x => S.sum (fun y => (f x - f y) ^ 2)) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
  have hexp : S.sum (fun x => S.sum (fun y => (f x - f y) ^ 2)) =
      2 * (S.card : ℤ) * S.sum (fun x => (f x) ^ 2) - 2 * (S.sum f) ^ 2 := by
    have hinner : ∀ x : α, S.sum (fun y => (f x - f y) ^ 2) =
        (S.card : ℤ) * (f x) ^ 2 - 2 * f x * S.sum f + S.sum (fun y => (f y) ^ 2) := by
      intro x
      have h1 : ∀ y : α, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := fun y => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 : S.sum (fun y => 2 * f x * f y) = 2 * f x * S.sum f := by rw [← Finset.mul_sum]
      rw [h2]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h3 : S.sum (fun x => 2 * f x * S.sum f) = 2 * (S.sum f) ^ 2 := by
      have h4 : ∀ x : α, 2 * f x * S.sum f = (2 * S.sum f) * f x := fun x => by ring
      simp_rw [h4]
      rw [← Finset.mul_sum]
      ring
    rw [h3]; ring
  linarith

private lemma biclique_bound {n d t : Nat} (hd : d = 2 * t + 1) (hn : n = 2 * d + 1)
    (A : Fin n → Finset (Fin n))
    (hdeg : ∀ i : Fin n, (A i).card = d)
    (hinter : ∀ u v : Fin n, u ≠ v → (A u ∩ A v).card = t)
    (I J : Finset (Fin n)) (hIJ : ∀ i ∈ I, J ⊆ A i) :
    (I.card + 1) * (J.card + 1) ≤ n + 1 := by
  classical
  by_cases hI0 : I.card = 0
  · have hJle : J.card ≤ n := by
      calc J.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hI0]; omega
  · have hIpos : 1 ≤ I.card := by omega
    let a : ℤ := I.card
    let b : ℤ := J.card
    let v : Fin n → ℤ := fun x => ((I.filter (fun i => x ∈ A i)).card : ℤ)
    have hsum_v : Finset.univ.sum v = a * (d : ℤ) := by
      have hrew : ∀ x : Fin n, v x = I.sum (fun i => if x ∈ A i then (1 : ℤ) else 0) := by
        intro x; dsimp only [v]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have heach : ∀ i ∈ I, Finset.univ.sum (fun x : Fin n => if x ∈ A i then (1 : ℤ) else 0) = (d : ℤ) := by
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : Finset.univ.filter (fun x : Fin n => x ∈ A i) = A i := by ext x; simp
        rw [hf, hdeg i]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hsum_v2 : Finset.univ.sum (fun x => (v x) ^ 2) = a * (d : ℤ) + a * (a - 1) * (t : ℤ) := by
      have hrew : ∀ x : Fin n, (v x) ^ 2 =
          I.sum (fun i => I.sum (fun j => if x ∈ A i ∧ x ∈ A j then (1 : ℤ) else 0)) := by
        intro x
        have hv1 : v x = I.sum (fun i => if x ∈ A i then (1 : ℤ) else 0) := by
          dsimp only [v]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hv1, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hswap : ∀ i ∈ I, Finset.univ.sum (fun x : Fin n =>
          I.sum (fun j => if x ∈ A i ∧ x ∈ A j then (1 : ℤ) else 0)) =
          (d : ℤ) + (a - 1) * (t : ℤ) := by
        intro i hi
        rw [Finset.sum_comm]
        rw [← Finset.add_sum_erase I _ hi]
        have hdiag : Finset.univ.sum (fun x : Fin n => if x ∈ A i ∧ x ∈ A i then (1 : ℤ) else 0) = (d : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hf : Finset.univ.filter (fun x : Fin n => x ∈ A i ∧ x ∈ A i) = A i := by ext x; simp
          rw [hf, hdeg i]
        have hoff : ∀ j ∈ I.erase i,
            Finset.univ.sum (fun x : Fin n => if x ∈ A i ∧ x ∈ A j then (1 : ℤ) else 0) = (t : ℤ) := by
          intro j hj
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hf : Finset.univ.filter (fun x : Fin n => x ∈ A i ∧ x ∈ A j) = A i ∩ A j := by ext x; simp
          rw [hf, hinter i j hne]
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
        rw [Nat.cast_sub hIpos, Nat.cast_one]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul]
      ring
    have hv_on_J : ∀ x ∈ J, v x = a := by
      intro x hx
      dsimp only [v, a]
      have hf : I.filter (fun i => x ∈ A i) = I := by
        ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hi; exact hIJ i hi hx
      rw [hf]
    let R : Finset (Fin n) := Finset.univ \ J
    have hdisj : Disjoint R J := Finset.sdiff_disjoint
    have hunion : R ∪ J = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ J)
    have hR_card : (R.card : ℤ) = (n : ℤ) - b := by
      have h1 : R.card + J.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have h1z : (R.card : ℤ) + b = (n : ℤ) := by dsimp only [b]; exact_mod_cast h1
      linarith
    have hsum_R : R.sum v = a * ((d : ℤ) - b) := by
      have h1 : R.sum v + J.sum v = Finset.univ.sum v := by
        rw [← Finset.sum_union hdisj, hunion]
      have hJ : J.sum v = b * a := by
        rw [Finset.sum_congr rfl hv_on_J, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hsum_R2 : R.sum (fun x => (v x) ^ 2) = a * (d : ℤ) + a * (a - 1) * (t : ℤ) - b * a ^ 2 := by
      have h1 : R.sum (fun x => (v x) ^ 2) + J.sum (fun x => (v x) ^ 2) = Finset.univ.sum (fun x => (v x) ^ 2) := by
        rw [← Finset.sum_union hdisj, hunion]
      have hJ : J.sum (fun x => (v x) ^ 2) = b * a ^ 2 := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [hv_on_J x hx]), Finset.sum_const, nsmul_eq_mul]
      linarith
    have hcs := cauchy_schwarz_int R v
    rw [hsum_R, hsum_R2, hR_card] at hcs
    have hdz : (d : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast hd
    have hnz : (n : ℤ) = 2 * (d : ℤ) + 1 := by exact_mod_cast hn
    have hfac : a * ((t : ℤ) + 1) * ((a + 1) * (b + 1) - ((n : ℤ) + 1)) =
        (a * ((d : ℤ) - b)) ^ 2 - ((n : ℤ) - b) * (a * (d : ℤ) + a * (a - 1) * (t : ℤ) - b * a ^ 2) := by
      rw [hnz, hdz]; ring
    have hprod_le : a * ((t : ℤ) + 1) * ((a + 1) * (b + 1) - ((n : ℤ) + 1)) ≤ 0 := by linarith
    have hapos : (0 : ℤ) < a * ((t : ℤ) + 1) := mul_pos (by dsimp only [a]; omega) (by positivity)
    have hle_z : (a + 1) * (b + 1) ≤ (n : ℤ) + 1 := by
      by_contra hgt
      have hpos : (0 : ℤ) < (a + 1) * (b + 1) - ((n : ℤ) + 1) := by linarith
      have := mul_pos hapos hpos
      linarith
    have hcast : (((I.card + 1) * (J.card + 1) : Nat) : ℤ) ≤ ((n + 1 : Nat) : ℤ) := by
      push_cast; exact hle_z
    exact_mod_cast hcast

private lemma full_level_decomp {m : Nat} (C : Circuit)
    (hRB : ReadsBack m C)
    (hOr2 : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat)
    (hL0 : ∀ w < m, level w = 0)
    (hLG : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (m + j))
    (w : Nat) (hw : w < m + C.size) (k : Nat)
    (hcard : (wireSupp m C w).card = 2 ^ k) (hlvl : level w ≤ k) :
    ∀ r : Nat, r ≤ k →
      ∃ S : Finset Nat,
        S.card = 2 ^ r ∧
        (∀ u ∈ S, u < m + C.size ∧ level u = k - r ∧ (wireSupp m C u).card = 2 ^ (k - r)) ∧
        S.biUnion (wireSupp m C) = wireSupp m C w ∧
        (∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 → Disjoint (wireSupp m C u1) (wireSupp m C u2)) := by
  classical
  have hLw_eq : level w = k := by
    have hle := card_wireSupp_le_pow_level C hRB hOr2 level hL0 hLG w hw
    rw [hcard] at hle
    have hkl : k ≤ level w := by
      by_contra hlt
      have h1 : 2 ^ level w < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    omega
  intro r
  induction r with
  | zero =>
      intro _
      refine ⟨{w}, by simp, fun u hu => ?_, by simp, fun u1 h1 u2 h2 hne => ?_⟩
      · rw [Finset.mem_singleton] at hu; subst hu
        exact ⟨hw, by omega, by simpa using hcard⟩
      · rw [Finset.mem_singleton] at h1 h2; subst h1; subst h2; exact False.elim (hne rfl)
  | succ r ih =>
      intro hrk
      rcases ih (by omega) with ⟨S, hScard, hSok, hSunion, hSdisj⟩
      have hstep : ∀ u : Nat, u < m + C.size → level u = k - r → (wireSupp m C u).card = 2 ^ (k - r) →
          ∃ a b : Nat, a < m + C.size ∧ b < m + C.size ∧
            level a = k - (r + 1) ∧ level b = k - (r + 1) ∧
            (wireSupp m C a).card = 2 ^ (k - (r + 1)) ∧ (wireSupp m C b).card = 2 ^ (k - (r + 1)) ∧
            wireSupp m C u = wireSupp m C a ∪ wireSupp m C b ∧
            Disjoint (wireSupp m C a) (wireSupp m C b) ∧ a ≠ b := by
        intro u hu hlu hcu
        have hu_ge : m ≤ u := by
          by_contra hlt
          have := hL0 u (by omega); omega
        let j := u - m
        have hj : j < C.size := by omega
        have huj : m + j = u := by omega
        rcases wireSupp_gate m C hRB hOr2 j hj with ⟨a, b, hab, ha, hb, hsupp⟩
        rw [huj] at hsupp
        have hla : level a < k - r := by
          have := hLG j hj a (by rw [hab]; simp); rw [huj] at this; omega
        have hlb : level b < k - r := by
          have := hLG j hj b (by rw [hab]; simp); rw [huj] at this; omega
        have hca_le : (wireSupp m C a).card ≤ 2 ^ (level a) :=
          card_wireSupp_le_pow_level C hRB hOr2 level hL0 hLG a (by omega)
        have hcb_le : (wireSupp m C b).card ≤ 2 ^ (level b) :=
          card_wireSupp_le_pow_level C hRB hOr2 level hL0 hLG b (by omega)
        have hpa : 2 ^ (level a) ≤ 2 ^ (k - (r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpb : 2 ^ (level b) ≤ 2 ^ (k - (r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ (k - (r + 1)) + 2 ^ (k - (r + 1)) = 2 ^ (k - r) := by
          have heq : k - r = (k - (r + 1)) + 1 := by omega
          conv_rhs => rw [heq, Nat.pow_succ]
          omega
        have hun_le : (wireSupp m C u).card ≤ (wireSupp m C a).card + (wireSupp m C b).card := by
          rw [hsupp]; exact Finset.card_union_le _ _
        have hca_eq : (wireSupp m C a).card = 2 ^ (k - (r + 1)) := by omega
        have hcb_eq : (wireSupp m C b).card = 2 ^ (k - (r + 1)) := by omega
        have hla_eq : level a = k - (r + 1) := by
          by_contra hne
          have : 2 ^ (level a) < 2 ^ (k - (r + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hlb_eq : level b = k - (r + 1) := by
          by_contra hne
          have : 2 ^ (level b) < 2 ^ (k - (r + 1)) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        have hdisj : Disjoint (wireSupp m C a) (wireSupp m C b) := by
          have hci := Finset.card_union_add_card_inter (wireSupp m C a) (wireSupp m C b)
          rw [← hsupp, hcu, hca_eq, hcb_eq] at hci
          have hinter0 : (wireSupp m C a ∩ wireSupp m C b).card = 0 := by omega
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
        have hab_ne : a ≠ b := by
          intro heq; subst heq
          have hpos : 0 < (wireSupp m C a).card := by rw [hca_eq]; exact Nat.two_pow_pos _
          rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
          exact Finset.disjoint_left.mp hdisj hx hx
        exact ⟨a, b, by omega, by omega, hla_eq, hlb_eq, hca_eq, hcb_eq, hsupp, hdisj, hab_ne⟩
      let pairOf : Nat → Finset Nat := fun u =>
        if hu : u < m + C.size ∧ level u = k - r ∧ (wireSupp m C u).card = 2 ^ (k - r) then
          {(hstep u hu.1 hu.2.1 hu.2.2).choose, (hstep u hu.1 hu.2.1 hu.2.2).choose_spec.choose}
        else ∅
      have hpair_props : ∀ u ∈ S,
          (pairOf u).card = 2 ∧
          (∀ v ∈ pairOf u, v < m + C.size ∧ level v = k - (r + 1) ∧ (wireSupp m C v).card = 2 ^ (k - (r + 1))) ∧
          (pairOf u).biUnion (wireSupp m C) = wireSupp m C u ∧
          (∀ v1 ∈ pairOf u, ∀ v2 ∈ pairOf u, v1 ≠ v2 → Disjoint (wireSupp m C v1) (wireSupp m C v2)) := by
        intro u hu
        have hok := hSok u hu
        have hspec := (hstep u hok.1 hok.2.1 hok.2.2).choose_spec.choose_spec
        let a := (hstep u hok.1 hok.2.1 hok.2.2).choose
        let b := (hstep u hok.1 hok.2.1 hok.2.2).choose_spec.choose
        have hp_eq : pairOf u = {a, b} := by dsimp only [pairOf, a, b]; simp only [hok, and_self, ↓reduceDIte]
        rw [hp_eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hspec.2.2.2.2.2.2.2.2),
            Finset.card_singleton]
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.2.1⟩
          · exact ⟨hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.1⟩
        · rw [Finset.biUnion_insert, Finset.singleton_biUnion, hspec.2.2.2.2.2.2.1]
        · intro v1 h1 v2 h2 hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact False.elim (hne rfl)
          · exact hspec.2.2.2.2.2.2.2.1
          · exact hspec.2.2.2.2.2.2.2.1.symm
          · exact False.elim (hne rfl)
      have hpair_disj : ∀ u1 ∈ S, ∀ u2 ∈ S, u1 ≠ u2 → Disjoint (pairOf u1) (pairOf u2) := by
        intro u1 h1 u2 h2 hne
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hp1 := hpair_props u1 h1
        have hp2 := hpair_props u2 h2
        have hpos : 0 < (wireSupp m C v).card := by
          rw [(hp1.2.1 v hv1).2.2]; exact Nat.two_pow_pos _
        rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
        have hx1 : x ∈ wireSupp m C u1 := by
          rw [← hp1.2.2.1]; exact Finset.mem_biUnion.mpr ⟨v, hv1, hx⟩
        have hx2 : x ∈ wireSupp m C u2 := by
          rw [← hp2.2.2.1]; exact Finset.mem_biUnion.mpr ⟨v, hv2, hx⟩
        exact Finset.disjoint_left.mp (hSdisj u1 h1 u2 h2 hne) hx1 hx2
      let S' := S.biUnion pairOf
      refine ⟨S', ?_, ?_, ?_, ?_⟩
      · dsimp only [S']
        rw [Finset.card_biUnion (fun u1 h1 u2 h2 hne => hpair_disj u1 h1 u2 h2 hne)]
        rw [Finset.sum_congr rfl (fun u hu => (hpair_props u hu).1), Finset.sum_const, hScard,
          smul_eq_mul, Nat.pow_succ]
      · intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
        exact (hpair_props u hu).2.1 v hvu
      · dsimp only [S']
        rw [Finset.biUnion_biUnion]
        rw [Finset.biUnion_congr rfl (fun u hu => (hpair_props u hu).2.2.1)]
        exact hSunion
      · intro v1 hv1 v2 hv2 hne
        rcases Finset.mem_biUnion.mp hv1 with ⟨u1, hu1, hvu1⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨u2, hu2, hvu2⟩
        by_cases hu : u1 = u2
        · subst hu
          exact (hpair_props u1 hu1).2.2.2 v1 hvu1 v2 hvu2 hne
        · have hd := hSdisj u1 hu1 u2 hu2 hu
          have hsub1 : wireSupp m C v1 ⊆ wireSupp m C u1 := by
            rw [← (hpair_props u1 hu1).2.2.1]
            exact Finset.subset_biUnion_of_mem _ hvu1
          have hsub2 : wireSupp m C v2 ⊆ wireSupp m C u2 := by
            rw [← (hpair_props u2 hu2).2.2.1]
            exact Finset.subset_biUnion_of_mem _ hvu2
          exact Finset.disjoint_left.mpr (fun x hx1 hx2 => Finset.disjoint_left.mp hd (hsub1 hx1) (hsub2 hx2))

private lemma circuit_size_lower {n h d : Nat} (hh : 2 ≤ h) (hd : d = 2 ^ h - 1) (hn : n = 2 * d + 1)
    (M : Bool → Fin n → Finset (Fin n))
    (hself : ∀ i, i ∈ M false i)
    (hcard : ∀ i, (M false i).card = 2 ^ h)
    (hbic : ∀ I J : Finset (Fin n), (∀ i ∈ I, J ⊆ (M false i).erase i) → (I.card + 1) * (J.card + 1) ≤ n + 1)
    (C : Circuit) (hm : Makes n M C) (hs : Shallow n C h) :
    n * h + 2 ^ h * (h - 2) + 2 ≤ C.size := by
  classical
  rcases hs with ⟨level, hL0, hLG⟩
  have h2h_ge4 : 4 ≤ 2 ^ h := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have hn_eq : n + 1 = 2 ^ (h + 1) := by
    have : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; ring
    omega
  have hw_ex : ∀ i : Fin n, ∃ w < 2 * n + C.size,
      wireSupp (2 * n) C w = targetSupp n i (M false i) ∧ level w ≤ h := by
    intro i
    rcases wireSupp_eq_targetSupp M C hm false i with ⟨w, hw, hws⟩
    refine ⟨w, hw, hws, ?_⟩
    by_cases hlt : w < 2 * n
    · rw [hL0 w hlt]; omega
    · have hj : w - 2 * n < C.size := by omega
      have heq : 2 * n + (w - 2 * n) = w := by omega
      rw [← heq]; exact (hLG (w - 2 * n) hj).1
  choose wOut hwOut_lt hwOut_supp hwOut_lvl using hw_ex
  let Pos : Nat → Finset Nat := fun ℓ =>
    (Finset.range C.size).filter (fun g =>
      level (2 * n + g) = ℓ ∧
      ∃ i : Fin n, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + g) ∧
        ∀ i' : Fin n, i' ≠ i → (⟨2 * i'.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C (2 * n + g))
  let Neg : Nat → Finset Nat := fun ℓ =>
    (Finset.range C.size).filter (fun g =>
      level (2 * n + g) = ℓ ∧
      ∀ i : Fin n, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C (2 * n + g))
  have hPos_card : ∀ ℓ : Nat, 1 ≤ ℓ → ℓ ≤ h → n ≤ (Pos ℓ).card := by
    intro ℓ hℓ1 hℓh
    have hex_g : ∀ i : Fin n, ∃ g ∈ Pos ℓ,
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + g) := by
      intro i
      have hwc : (wireSupp (2 * n) C (wOut i)).card = 2 ^ h := by
        rw [hwOut_supp i, card_targetSupp, hcard i]
      rcases full_level_decomp C hm.1 hm.2.1 level hL0 (fun j hj => (hLG j hj).2)
        (wOut i) (hwOut_lt i) h hwc (hwOut_lvl i) (h - ℓ) (by omega) with ⟨S, _, hSok, hSunion, _⟩
      have hp_mem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ S.biUnion (wireSupp (2 * n) C) := by
        rw [hSunion, hwOut_supp i]
        exact (pos_mem_targetSupp n i (M false i)).mpr (hself i)
      rcases Finset.mem_biUnion.mp hp_mem with ⟨u, huS, hpu⟩
      have hu_ok := hSok u huS
      have hlu : level u = ℓ := by omega
      have hu_ge : 2 * n ≤ u := by
        by_contra hlt; have := hL0 u (by omega); omega
      let g := u - 2 * n
      have hgu : 2 * n + g = u := by omega
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [hgu]; exact hlu, i,
        by rw [hgu]; exact hpu, fun i' hi' hmem' => ?_⟩, by rw [hgu]; exact hpu⟩
      have hsub : wireSupp (2 * n) C u ⊆ targetSupp n i (M false i) := by
        rw [← hwOut_supp i, ← hSunion]; exact Finset.subset_biUnion_of_mem _ huS
      rw [hgu] at hmem'
      exact other_pos_notMem_targetSupp n i i' hi' (M false i) (hsub hmem')
    choose gOf hgOf_mem hgOf_pos using hex_g
    have hinj : Function.Injective gOf := by
      intro i1 i2 heq
      by_contra hne
      have hm1 := (Finset.mem_filter.mp (hgOf_mem i1)).2.2
      rcases hm1 with ⟨i0, hi0_in, hi0_out⟩
      have h1 : i1 = i0 := by
        by_contra hne1; exact hi0_out i1 hne1 (hgOf_pos i1)
      have h2 : i2 = i0 := by
        by_contra hne2; exact hi0_out i2 hne2 (heq ▸ hgOf_pos i2)
      exact hne (h1.trans h2.symm)
    have hsub : Finset.univ.image gOf ⊆ Pos ℓ := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
      exact hgOf_mem i
    calc n = (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.image gOf).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Pos ℓ).card := Finset.card_le_card hsub
  let negIdx : Nat → Finset (Fin n) := fun g =>
    Finset.univ.filter (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ wireSupp (2 * n) C (2 * n + g))
  have hNeg_card : ∀ ℓ : Nat, 1 ≤ ℓ → ℓ ≤ h - 1 → 2 ^ h ≤ (Neg ℓ).card := by
    intro ℓ hℓ1 hℓh
    have hex_N : ∀ i : Fin n, ∃ Ni : Finset Nat,
        Ni ⊆ Neg ℓ ∧ Ni.card = 2 ^ (h - ℓ) - 1 ∧
        ∀ g ∈ Ni, (negIdx g).card = 2 ^ ℓ ∧ negIdx g ⊆ (M false i).erase i := by
      intro i
      have hwc : (wireSupp (2 * n) C (wOut i)).card = 2 ^ h := by
        rw [hwOut_supp i, card_targetSupp, hcard i]
      rcases full_level_decomp C hm.1 hm.2.1 level hL0 (fun j hj => (hLG j hj).2)
        (wOut i) (hwOut_lt i) h hwc (hwOut_lvl i) (h - ℓ) (by omega) with ⟨S, hScard, hSok, hSunion, hSdisj⟩
      have hp_mem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ S.biUnion (wireSupp (2 * n) C) := by
        rw [hSunion, hwOut_supp i]
        exact (pos_mem_targetSupp n i (M false i)).mpr (hself i)
      rcases Finset.mem_biUnion.mp hp_mem with ⟨upos, huposS, hp_upos⟩
      let Ni := (S.erase upos).image (fun u => u - 2 * n)
      refine ⟨Ni, ?_, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_image.mp hg with ⟨u, hu_er, rfl⟩
        have huS : u ∈ S := Finset.mem_of_mem_erase hu_er
        have hune : u ≠ upos := (Finset.mem_erase.mp hu_er).1
        have hu_ok := hSok u huS
        have hlu : level u = ℓ := by omega
        have hu_ge : 2 * n ≤ u := by
          by_contra hlt; have := hL0 u (by omega); omega
        have hgu : 2 * n + (u - 2 * n) = u := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [hgu]; exact hlu, fun i' hmem' => ?_⟩
        rw [hgu] at hmem'
        by_cases hi' : i' = i
        · subst hi'
          exact Finset.disjoint_left.mp (hSdisj u huS upos huposS hune) hmem' hp_upos
        · have hsub : wireSupp (2 * n) C u ⊆ targetSupp n i (M false i) := by
            rw [← hwOut_supp i, ← hSunion]; exact Finset.subset_biUnion_of_mem _ huS
          exact other_pos_notMem_targetSupp n i i' hi' (M false i) (hsub hmem')
      · dsimp only [Ni]
        rw [Finset.card_image_of_injOn (fun u1 h1 u2 h2 heq => by
          have hu1 : 2 * n ≤ u1 := by
            by_contra hlt; have hok := hSok u1 (Finset.mem_of_mem_erase (Finset.mem_coe.mp h1))
            have := hL0 u1 (by omega); omega
          have hu2 : 2 * n ≤ u2 := by
            by_contra hlt; have hok := hSok u2 (Finset.mem_of_mem_erase (Finset.mem_coe.mp h2))
            have := hL0 u2 (by omega); omega
          omega)]
        rw [Finset.card_erase_of_mem huposS, hScard]
      · intro g hg
        rcases Finset.mem_image.mp hg with ⟨u, hu_er, rfl⟩
        have huS : u ∈ S := Finset.mem_of_mem_erase hu_er
        have hune : u ≠ upos := (Finset.mem_erase.mp hu_er).1
        have hu_ok := hSok u huS
        have hu_ge : 2 * n ≤ u := by
          by_contra hlt; have := hL0 u (by omega); omega
        have hgu : 2 * n + (u - 2 * n) = u := by omega
        have hsub_u : wireSupp (2 * n) C u ⊆ targetSupp n i (M false i) := by
          rw [← hwOut_supp i, ← hSunion]; exact Finset.subset_biUnion_of_mem _ huS
        have hnot_p : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∉ wireSupp (2 * n) C u :=
          fun h => Finset.disjoint_left.mp (hSdisj u huS upos huposS hune) h hp_upos
        have hbij : (negIdx (u - 2 * n)).image (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) =
            wireSupp (2 * n) C u := by
          ext l
          simp only [Finset.mem_image, negIdx, Finset.mem_filter, Finset.mem_univ, true_and, hgu]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hl
            have hlt : l ∈ targetSupp n i (M false i) := hsub_u hl
            rcases Finset.mem_image.mp hlt with ⟨j, _, rfl⟩
            by_cases hji : j = i
            · subst hji
              exfalso; apply hnot_p
              have : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) =
                  ⟨2 * j.val + (if j = j then 1 else 0), by simp; omega⟩ := by
                apply Fin.ext; simp
              rw [this]; exact hl
            · refine ⟨j, ?_, by apply Fin.ext; simp [hji]⟩
              have : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) =
                  ⟨2 * j.val + (if j = i then 1 else 0), by split_ifs <;> omega⟩ := by
                apply Fin.ext; simp [hji]
              rw [this]; exact hl
        have hcard_g : (negIdx (u - 2 * n)).card = 2 ^ ℓ := by
          have hinj2 : Function.Injective (fun j : Fin n => (⟨2 * j.val, by omega⟩ : Fin (2 * n))) := by
            intro j1 j2 h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
          rw [← Finset.card_image_of_injective _ hinj2, hbij, hu_ok.2.2]
          congr 1; omega
        have hsub_M : negIdx (u - 2 * n) ⊆ (M false i).erase i := by
          intro j hj
          simp only [negIdx, Finset.mem_filter, Finset.mem_univ, true_and, hgu] at hj
          have hlt : (⟨2 * j.val, by omega⟩ : Fin (2 * n)) ∈ targetSupp n i (M false i) := hsub_u hj
          rcases Finset.mem_image.mp hlt with ⟨j', hj'M, heq⟩
          have hv := congrArg Fin.val heq; dsimp only at hv
          by_cases hji : j' = i
          · subst hji; simp only [↓reduceIte] at hv; omega
          · simp only [hji, ↓reduceIte] at hv
            have hjj' : j = j' := Fin.ext (by omega)
            subst hjj'
            exact Finset.mem_erase.mpr ⟨hji, hj'M⟩
        exact ⟨hcard_g, hsub_M⟩
    choose Nof hN_sub hN_card hN_prop using hex_N
    let Iof : Nat → Finset (Fin n) := fun g => Finset.univ.filter (fun i : Fin n => g ∈ Nof i)
    have hI_bound : ∀ g ∈ Neg ℓ, (Iof g).card ≤ 2 * (2 ^ (h - ℓ) - 1) := by
      intro g _
      by_cases hne : (Iof g).Nonempty
      · rcases hne with ⟨i0, hi0⟩
        have hg0 : g ∈ Nof i0 := (Finset.mem_filter.mp hi0).2
        have hJcard : (negIdx g).card = 2 ^ ℓ := (hN_prop i0 g hg0).1
        have hsub_all : ∀ i ∈ Iof g, negIdx g ⊆ (M false i).erase i := fun i hi =>
          (hN_prop i g (Finset.mem_filter.mp hi).2).2
        have hb := hbic (Iof g) (negIdx g) hsub_all
        rw [hJcard, hn_eq] at hb
        have hpow_mul : 2 ^ (h + 1) = 2 ^ (h - ℓ + 1) * 2 ^ ℓ := by
          rw [← Nat.pow_add]; congr 1; omega
        have hlt_mul : ((Iof g).card + 1) * (2 ^ ℓ + 1) < 2 ^ (h - ℓ + 1) * (2 ^ ℓ + 1) := by
          have hpos : 0 < 2 ^ (h - ℓ + 1) := Nat.two_pow_pos _
          have hexp : 2 ^ (h - ℓ + 1) * (2 ^ ℓ + 1) = 2 ^ (h - ℓ + 1) * 2 ^ ℓ + 2 ^ (h - ℓ + 1) := by ring
          omega
        have hlt_card : (Iof g).card + 1 < 2 ^ (h - ℓ + 1) :=
          lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le _)
        have h2mul : 2 ^ (h - ℓ + 1) = 2 * 2 ^ (h - ℓ) := by rw [Nat.pow_succ]; ring
        have h2pos : 1 ≤ 2 ^ (h - ℓ) := Nat.one_le_two_pow
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hdc : Finset.univ.sum (fun i : Fin n => (Nof i).card) = (Neg ℓ).sum (fun g => (Iof g).card) := by
      have h1 : ∀ i : Fin n, (Nof i).card = (Neg ℓ).sum (fun g => if g ∈ Nof i then 1 else 0) := by
        intro i
        rw [← Finset.card_filter]
        congr 1
        ext g; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hN_sub i h, h⟩, fun h => h.2⟩
      have h2 : ∀ g : Nat, (Iof g).card = Finset.univ.sum (fun i : Fin n => if g ∈ Nof i then 1 else 0) := by
        intro g; dsimp only [Iof]; rw [Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have hmul_le : n * (2 ^ (h - ℓ) - 1) ≤ (Neg ℓ).card * (2 * (2 ^ (h - ℓ) - 1)) := by
      have hlhs : Finset.univ.sum (fun i : Fin n => (Nof i).card) = n * (2 ^ (h - ℓ) - 1) := by
        simp_rw [hN_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hrhs : (Neg ℓ).sum (fun g => (Iof g).card) ≤ (Neg ℓ).card * (2 * (2 ^ (h - ℓ) - 1)) := by
        calc (Neg ℓ).sum (fun g => (Iof g).card)
            ≤ (Neg ℓ).sum (fun _ => 2 * (2 ^ (h - ℓ) - 1)) := Finset.sum_le_sum hI_bound
          _ = (Neg ℓ).card * (2 * (2 ^ (h - ℓ) - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hfactor_pos : 0 < 2 ^ (h - ℓ) - 1 := by
      have : 2 ^ 1 ≤ 2 ^ (h - ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmul_le' : n * (2 ^ (h - ℓ) - 1) ≤ (2 * (Neg ℓ).card) * (2 ^ (h - ℓ) - 1) := by
      have : (Neg ℓ).card * (2 * (2 ^ (h - ℓ) - 1)) = (2 * (Neg ℓ).card) * (2 ^ (h - ℓ) - 1) := by ring
      omega
    have hn_le : n ≤ 2 * (Neg ℓ).card := Nat.le_of_mul_le_mul_right hmul_le' hfactor_pos
    have h2h1 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; ring
    omega
  let allPos := (Finset.Icc 1 h).biUnion Pos
  let allNeg := (Finset.Icc 1 (h - 1)).biUnion Neg
  have hallPos_card : n * h ≤ allPos.card := by
    dsimp only [allPos]
    rw [Finset.card_biUnion]
    · calc n * h = (Finset.Icc 1 h).card * n := by rw [Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
        _ = (Finset.Icc 1 h).sum (fun _ => n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.Icc 1 h).sum (fun ℓ => (Pos ℓ).card) := Finset.sum_le_sum (fun ℓ hℓ => by
            have := Finset.mem_Icc.mp hℓ; exact hPos_card ℓ this.1 this.2)
    · intro l1 _ l2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g h1 h2
      have he1 := (Finset.mem_filter.mp h1).2.1
      have he2 := (Finset.mem_filter.mp h2).2.1
      exact hne (he1.symm.trans he2)
  have hallNeg_card : (h - 1) * 2 ^ h ≤ allNeg.card := by
    dsimp only [allNeg]
    rw [Finset.card_biUnion]
    · calc (h - 1) * 2 ^ h = (Finset.Icc 1 (h - 1)).card * 2 ^ h := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        _ = (Finset.Icc 1 (h - 1)).sum (fun _ => 2 ^ h) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Finset.Icc 1 (h - 1)).sum (fun ℓ => (Neg ℓ).card) := Finset.sum_le_sum (fun ℓ hℓ => by
            have := Finset.mem_Icc.mp hℓ; exact hNeg_card ℓ this.1 this.2)
    · intro l1 _ l2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g h1 h2
      have he1 := (Finset.mem_filter.mp h1).2.1
      have he2 := (Finset.mem_filter.mp h2).2.1
      exact hne (he1.symm.trans he2)
  have hdisj_pn : Disjoint allPos allNeg := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨l1, _, hg1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨l2, _, hg2⟩
    rcases (Finset.mem_filter.mp hg1).2.2 with ⟨i, hi_in, _⟩
    exact (Finset.mem_filter.mp hg2).2.2 i hi_in
  have hsub_range : allPos ∪ allNeg ⊆ Finset.range C.size := by
    intro g hg
    rw [Finset.mem_union] at hg
    rcases hg with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hg1⟩
      exact (Finset.mem_filter.mp hg1).1
    · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hg2⟩
      exact (Finset.mem_filter.mp hg2).1
  have htot : allPos.card + allNeg.card ≤ C.size := by
    rw [← Finset.card_union_of_disjoint hdisj_pn]
    exact le_trans (Finset.card_le_card hsub_range) (by rw [Finset.card_range])
  have hsplit : (h - 1) * 2 ^ h = 2 ^ h * (h - 2) + 2 ^ h := by
    have heq : h - 1 = (h - 2) + 1 := by omega
    rw [heq]; ring
  omega

private lemma main_theorem {n h : Nat} (_hn1 : 1 ≤ n) (hh : 2 ≤ h)
    (hn : n = 2 * (2 ^ h - 1) + 1)
    (M : Bool → Fin n → Finset (Fin n)) (hV : Valid n h (2 ^ h - 1) M)
    (F : Finset (Bool → Fin n → Finset (Fin n)))
    (hnear : ∀ B, B ∈ F ↔ Valid n h (2 ^ h - 1) B ∧ Lost n M B = 4)
    (hFcard : F.card = n.choose 2 * ((2 ^ h - 1 - 1) / 2) * (((2 ^ h - 1 - 1) / 2) + 1)) :
    (∀ I J : Finset (Fin n), (∀ i ∈ I, J ⊆ (M false i).erase i) →
      (I.card + 1) * (J.card + 1) ≤ n + 1) ∧
    ∀ C, Makes n M C → Shallow n C h → n * h + 2 ^ h * (h - 2) + 2 ≤ C.size := by
  let d := 2 ^ h - 1
  let t := (d - 1) / 2
  have h2h_ge4 : 4 ≤ 2 ^ h := by
    have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    simpa using this
  have h2h_even : 2 ∣ 2 ^ h := by
    have heq : h = (h - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    exact dvd_mul_left 2 _
  have hd_odd : d = 2 * t + 1 := by
    rcases h2h_even with ⟨q, hq⟩
    have h1 : d - 1 = 2 * (q - 1) := by dsimp [d]; omega
    have hdiv : (d - 1) / 2 = q - 1 := by rw [h1, Nat.mul_div_right _ (by omega)]
    dsimp [t, d] at hdiv ⊢; omega
  rcases valid_regular hn hV with ⟨hreg_er, hreg_card, _, _⟩
  have hinter := doubly_regular_of_near_card hh (rfl : d = 2 ^ h - 1) (rfl : t = (d - 1) / 2) hn hV hnear hFcard
  have hbic : ∀ I J : Finset (Fin n), (∀ i ∈ I, J ⊆ (M false i).erase i) →
      (I.card + 1) * (J.card + 1) ≤ n + 1 :=
    fun I J hIJ => biclique_bound hd_odd hn (fun i => (M false i).erase i) (hreg_er false) hinter I J hIJ
  refine ⟨hbic, fun C hm hs => ?_⟩
  exact circuit_size_lower hh (rfl : d = 2 ^ h - 1) hn M (fun i => (hV.1 false i).1)
    (fun i => by rw [hreg_card false i]; omega) hbic C hm hs

end PEqualNP.Outside.L_lib_1942_aux

theorem PEqualNP.Outside.L_lib_1942 :
∀ n : Nat, 1 ≤ n →
  let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
    ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
  let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
  let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
    ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
  ∀ h : Nat, 2 ≤ h →
    let d := 2^h-1
    let t := (d-1)/2
    n = 2*d+1 →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    ∀ M, valid M → ∀ F, near M F → F.card = (n.choose 2)*t*(t+1) →
      (∀ I J : Finset (Fin n), (∀ i ∈ I, J ⊆ (M false i).erase i) →
        (I.card+1)*(J.card+1) ≤ n+1) ∧
      ∀ C, makes M C → shallow C h → n*h + 2^h*(h-2) + 2 ≤ C.size := by
  intro n hn1 fits makes shallow h hh d t hn valid lost near M hV F hnear hFcard
  exact PEqualNP.Outside.L_lib_1942_aux.main_theorem hn1 hh hn M hV F hnear hFcard
