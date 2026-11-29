import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1599

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover
open Classical

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

private lemma foldl_stepWire_length (gs : List Gate) (x : List Bool) :
    (gs.foldl stepWire x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [stepWire]
    omega

private lemma foldl_stepWire_getD_lt (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl stepWire x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hw' : w < (stepWire x g).length := by
      simp [stepWire]
      omega
    rw [ih _ hw']
    simp only [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private lemma wires_getD_input (C : Circuit) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false := by
  rw [wires_eq_foldl]
  exact foldl_stepWire_getD_lt C.gates x w hw

private lemma wires_getD_gate (C : Circuit) (x : List Bool)
    (hRB : ReadsBack x.length C) (k : ℕ) (hk : k < C.gates.length) :
    (C.wires x).getD (x.length + k) false =
      (gateAt C k).op.eval ((gateAt C k).inputs.map fun u => (C.wires x).getD u false) := by
  set g : Gate := C.gates[k]
  have hsplit : C.gates = C.gates.take k ++ g :: C.gates.drop (k + 1) := by
    have h1 := List.take_append_drop k C.gates
    have h2 : C.gates.drop k = g :: C.gates.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [← h2, h1]
  have hgate : gateAt C k = g := by
    simp [gateAt, g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  set w0 : List Bool := (C.gates.take k).foldl stepWire x
  have hw0_len : w0.length = x.length + k := by
    rw [foldl_stepWire_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hwires : C.wires x = (C.gates.drop (k + 1)).foldl stepWire (stepWire w0 g) := by
    rw [wires_eq_foldl]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hprefix : ∀ u < x.length + k, (C.wires x).getD u false = w0.getD u false := by
    intro u hu
    rw [hwires]
    have hu1 : u < (stepWire w0 g).length := by
      simp [stepWire, hw0_len]; omega
    rw [foldl_stepWire_getD_lt _ _ _ hu1]
    have hu0 : u < w0.length := by omega
    simp only [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hu0]
  have hlen1 : x.length + k < (stepWire w0 g).length := by
    simp [stepWire, hw0_len]
  conv_lhs => rw [hwires, foldl_stepWire_getD_lt _ _ _ hlen1]
  dsimp only [stepWire]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hw0_len, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some, hgate]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hlt : u < x.length + k := by
    have := hRB k hk u
    rw [hgate] at this
    exact this hu
  exact (hprefix u hlt).symm

private lemma wires_getD_prefix (gs1 gs2 : List Gate) (x : List Bool)
    (w : ℕ) (hw : w < x.length + gs1.length) :
    ((gs1 ++ gs2).foldl stepWire x).getD w false = (gs1.foldl stepWire x).getD w false := by
  rw [List.foldl_append]
  apply foldl_stepWire_getD_lt
  rw [foldl_stepWire_length]
  exact hw

private def oneHot (m : ℕ) (i : Fin m) : List Bool :=
  List.ofFn (fun u : Fin m => decide (u = i))

private lemma oneHot_length (m : ℕ) (i : Fin m) : (oneHot m i).length = m := by
  simp [oneHot]

private lemma oneHot_getD (m : ℕ) (i : Fin m) (w : ℕ) (hw : w < m) :
    (oneHot m i).getD w false = decide (⟨w, hw⟩ = i) := by
  simp [oneHot, List.getD_eq_getElem?_getD, hw]

private noncomputable def supp (m : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => (C.wires (oneHot m i)).getD w false = true)

private lemma mem_supp_iff (m : ℕ) (C : Circuit) (w : ℕ) (i : Fin m) :
    i ∈ supp m C w ↔ (C.wires (oneHot m i)).getD w false = true := by
  simp [supp]

private lemma supp_input (m : ℕ) (C : Circuit) (w : ℕ) (hw : w < m) :
    supp m C w = {⟨w, hw⟩} := by
  ext i
  rw [mem_supp_iff, Finset.mem_singleton]
  have hlen : w < (oneHot m i).length := by rw [oneHot_length]; exact hw
  rw [wires_getD_input C (oneHot m i) w hlen, oneHot_getD m i w hw]
  simp [eq_comm]

private lemma supp_gate (m : ℕ) (C : Circuit) (hRB : ReadsBack m C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2)
    (k : ℕ) (hk : k < C.gates.length) :
    supp m C (m + k) = (gateAt C k).inputs.toFinset.biUnion (supp m C) := by
  have hgate : gateAt C k = C.gates[k] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hmem : gateAt C k ∈ C.gates := by
    rw [hgate]; exact List.getElem_mem hk
  have hop : (gateAt C k).op = GateOp.or := (hOr _ hmem).1
  ext i
  rw [mem_supp_iff, Finset.mem_biUnion]
  have hRB' : ReadsBack (oneHot m i).length C := by rw [oneHot_length]; exact hRB
  have hval := wires_getD_gate C (oneHot m i) hRB' k hk
  rw [oneHot_length] at hval
  rw [hval, hop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, List.mem_toFinset, mem_supp_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, htrue⟩
    exact ⟨u, hu, htrue⟩
  · rintro ⟨u, hu, htrue⟩
    exact ⟨true, ⟨u, hu, htrue⟩, rfl⟩

private lemma supp_eq_iff_eval (m : ℕ) (C : Circuit) (w : ℕ) (A : Finset (Fin m)) :
    supp m C w = A ↔
      ∀ i : Fin m, ({C with output := w} : Circuit).eval (oneHot m i) = decide (i ∈ A) := by
  constructor
  · intro h i
    have hi : i ∈ supp m C w ↔ i ∈ A := by rw [h]
    rw [mem_supp_iff] at hi
    change (C.wires (oneHot m i)).getD w false = decide (i ∈ A)
    by_cases hA : i ∈ A
    · rw [hi.mpr hA, decide_eq_true hA]
    · rw [decide_eq_false hA]
      cases hcv : (C.wires (oneHot m i)).getD w false
      · rfl
      · exact absurd (hi.mp hcv) hA
  · intro h
    ext i
    rw [mem_supp_iff]
    have hi := h i
    change (C.wires (oneHot m i)).getD w false = decide (i ∈ A) at hi
    rw [hi, decide_eq_true_eq]

private def Step (m : ℕ) (C : Circuit) (u v : ℕ) : Prop :=
  ∃ k < C.gates.length, v = m + k ∧ u ∈ (gateAt C k).inputs

private def Reaches (m : ℕ) (C : Circuit) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (Step m C) u v

private lemma supp_subset_of_reaches (m : ℕ) (C : Circuit) (hRB : ReadsBack m C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2)
    {u v : ℕ} (h : Reaches m C u v) : supp m C u ⊆ supp m C v := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih =>
    rcases hstep with ⟨k, hk, rfl, hu⟩
    refine Finset.Subset.trans ih ?_
    rw [supp_gate m C hRB hOr k hk]
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hu, hi⟩

private lemma frontier_expand (m : ℕ) (C : Circuit) (hRB : ReadsBack m C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2)
    (Gpriv : Finset ℕ) (hGsub : Gpriv ⊆ Finset.range C.size) (wOut : ℕ) :
    ∀ (B : ℕ) (F : Finset ℕ),
      (∀ u ∈ F, u < m + C.size ∧ Reaches m C u wOut) →
      (∀ u ∈ F, ∀ k, u = m + k → k ∈ Gpriv → k < B) →
      ∃ F' : Finset ℕ,
        (∀ u ∈ F', u < m + C.size ∧ Reaches m C u wOut) ∧
        (∀ u ∈ F', ∀ k, u = m + k → k ∉ Gpriv) ∧
        F'.biUnion (supp m C) = F.biUnion (supp m C) ∧
        F'.card ≤ F.card + (Gpriv.filter (· < B)).card := by
  intro B
  induction B with
  | zero =>
    intro F hF hB
    refine ⟨F, hF, ?_, rfl, by simp⟩
    intro u hu k huk hkG
    have := hB u hu k huk hkG
    omega
  | succ B ih =>
    intro F hF hB
    by_cases hcase : m + B ∈ F ∧ B ∈ Gpriv
    · rcases hcase with ⟨hmB_mem, hB_G⟩
      have hB_lt : B < C.gates.length := by
        have := hGsub hB_G
        simpa [Circuit.size] using this
      set g := gateAt C B
      set F1 : Finset ℕ := (F.erase (m + B)) ∪ g.inputs.toFinset
      have hF1_reach : ∀ u ∈ F1, u < m + C.size ∧ Reaches m C u wOut := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · exact hF u (Finset.mem_of_mem_erase hu1)
        · have hu_in : u ∈ g.inputs := List.mem_toFinset.mp hu2
          have hu_lt : u < m + B := hRB B hB_lt u hu_in
          have hstep : Step m C u (m + B) := ⟨B, hB_lt, rfl, hu_in⟩
          have hreach_mB : Reaches m C (m + B) wOut := (hF (m + B) hmB_mem).2
          exact ⟨by simp [Circuit.size]; omega, Relation.ReflTransGen.head hstep hreach_mB⟩
      have hF1_lt : ∀ u ∈ F1, ∀ k, u = m + k → k ∈ Gpriv → k < B := by
        intro u hu k huk hkG
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · have hne : u ≠ m + B := (Finset.mem_erase.mp hu1).1
          have hlt := hB u (Finset.mem_of_mem_erase hu1) k huk hkG
          omega
        · have hu_in : u ∈ g.inputs := List.mem_toFinset.mp hu2
          have hu_lt : u < m + B := hRB B hB_lt u hu_in
          omega
      have hF1_union : F1.biUnion (supp m C) = F.biUnion (supp m C) := by
        have hF_eq : F = insert (m + B) (F.erase (m + B)) := (Finset.insert_erase hmB_mem).symm
        calc F1.biUnion (supp m C)
            = (F.erase (m + B)).biUnion (supp m C) ∪ g.inputs.toFinset.biUnion (supp m C) :=
              Finset.union_biUnion
          _ = (F.erase (m + B)).biUnion (supp m C) ∪ supp m C (m + B) := by
              rw [supp_gate m C hRB hOr B hB_lt]
          _ = supp m C (m + B) ∪ (F.erase (m + B)).biUnion (supp m C) := Finset.union_comm _ _
          _ = (insert (m + B) (F.erase (m + B))).biUnion (supp m C) := (Finset.biUnion_insert).symm
          _ = F.biUnion (supp m C) := by rw [← hF_eq]
      have hg_mem : g ∈ C.gates := by
        have hge : gateAt C B = C.gates[B] := by
          simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hB_lt]
        rw [show g = C.gates[B] from hge]
        exact List.getElem_mem hB_lt
      have hg_len : g.inputs.length ≤ 2 := (hOr g hg_mem).2
      have hF1_card : F1.card ≤ F.card + 1 := by
        have h1 : F1.card ≤ (F.erase (m + B)).card + g.inputs.toFinset.card := Finset.card_union_le _ _
        have h2 : (F.erase (m + B)).card = F.card - 1 := Finset.card_erase_of_mem hmB_mem
        have h3 : g.inputs.toFinset.card ≤ g.inputs.length := List.toFinset_card_le _
        have h4 : 1 ≤ F.card := Finset.card_pos.mpr ⟨m + B, hmB_mem⟩
        omega
      have hfilt : (Gpriv.filter (· < B + 1)).card = (Gpriv.filter (· < B)).card + 1 := by
        have heq : Gpriv.filter (· < B + 1) = insert B (Gpriv.filter (· < B)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
            · exact Or.inr ⟨hx, h⟩
            · exact Or.inl rfl
          · rintro (hxB | ⟨hx, hlt⟩)
            · rw [hxB]; exact ⟨hB_G, Nat.lt_succ_self B⟩
            · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        rw [heq, Finset.card_insert_of_notMem]
        simp
      rcases ih F1 hF1_reach hF1_lt with ⟨F', h1, h2, h3, h4⟩
      refine ⟨F', h1, h2, h3.trans hF1_union, ?_⟩
      omega
    · have hB' : ∀ u ∈ F, ∀ k, u = m + k → k ∈ Gpriv → k < B := by
        intro u hu k huk hkG
        have hlt := hB u hu k huk hkG
        have hne : k ≠ B := by
          intro hEq
          subst hEq
          exact hcase ⟨huk ▸ hu, hkG⟩
        omega
      rcases ih F hF hB' with ⟨F', h1, h2, h3, h4⟩
      have hsub : Gpriv.filter (· < B) ⊆ Gpriv.filter (· < B + 1) := by
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, Nat.lt_succ_of_lt hx.2⟩
      exact ⟨F', h1, h2, h3, le_trans h4 (Nat.add_le_add_left (Finset.card_le_card hsub) _)⟩

private lemma fwd {m n : ℕ} (S : Fin n → Finset (Fin m))
    (hInter : ∀ j l : Fin n, j ≠ l → ((S j) ∩ (S l)).card ≤ 2)
    (s : ℕ) (C : Circuit) (hSize : C.size ≤ s)
    (hRB : ReadsBack m C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2)
    (hComp : ∀ j : Fin n, (S j).Nonempty → ∃ w < m + C.size, ∀ i : Fin m,
      ({C with output := w} : Circuit).eval
        (List.ofFn (fun u : Fin m => decide (u = i))) = decide (i ∈ S j)) :
    ∃ M : Fin n → Finset (Finset (Fin m)),
      (∀ j : Fin n, (∀ p ∈ M j, p.card = 2 ∧ p ⊆ S j) ∧
        ∀ p ∈ M j, ∀ q ∈ M j, p ≠ q → Disjoint p q) ∧
      ((Finset.univ : Finset (Fin n)).biUnion M).card +
        (∑ j, ((S j).card - (M j).card - 1)) ≤ s := by
  have hwOut : ∀ j : Fin n, (S j).Nonempty → ∃ w < m + C.size, supp m C w = S j := by
    intro j hj
    rcases hComp j hj with ⟨w, hw, hev⟩
    exact ⟨w, hw, (supp_eq_iff_eval m C w (S j)).mpr hev⟩
  let wOut : ∀ j : Fin n, (S j).Nonempty → ℕ := fun j hj => Classical.choose (hwOut j hj)
  have hwOut_lt : ∀ j (hj : (S j).Nonempty), wOut j hj < m + C.size :=
    fun j hj => (Classical.choose_spec (hwOut j hj)).1
  have hwOut_supp : ∀ j (hj : (S j).Nonempty), supp m C (wOut j hj) = S j :=
    fun j hj => (Classical.choose_spec (hwOut j hj)).2
  let outs : ℕ → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun j : Fin n => ∃ hj : (S j).Nonempty, Reaches m C (m + k) (wOut j hj))
  let Gshared : Finset ℕ :=
    (Finset.range C.size).filter (fun k => 2 ≤ (outs k).card ∧ 2 ≤ (supp m C (m + k)).card)
  let Gpriv : Fin n → Finset ℕ := fun j =>
    (Finset.range C.size).filter (fun k => outs k = {j})
  let Pshared : Finset (Finset (Fin m)) := Gshared.image (fun k => supp m C (m + k))
  have hshared_le2 : ∀ k, 2 ≤ (outs k).card → (supp m C (m + k)).card ≤ 2 := by
    intro k hk2
    rcases Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hk2) with ⟨j, hj, l, hl, hne⟩
    simp only [outs, Finset.mem_filter, Finset.mem_univ, true_and] at hj hl
    rcases hj with ⟨hjNe, hrj⟩
    rcases hl with ⟨hlNe, hrl⟩
    have hsub : supp m C (m + k) ⊆ S j ∩ S l := by
      intro i hi
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [← hwOut_supp j hjNe]; exact supp_subset_of_reaches m C hRB hOr hrj hi
      · rw [← hwOut_supp l hlNe]; exact supp_subset_of_reaches m C hRB hOr hrl hi
    exact le_trans (Finset.card_le_card hsub) (hInter j l hne)
  have hGcard : Gshared.card + ∑ j : Fin n, (Gpriv j).card ≤ C.size := by
    have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) Gpriv := by
      intro j _ l _ hne
      show Disjoint (Gpriv j) (Gpriv l)
      rw [Finset.disjoint_left]
      intro k hkj hkl
      simp only [Gpriv, Finset.mem_filter] at hkj hkl
      have : ({j} : Finset (Fin n)) = {l} := hkj.2.symm.trans hkl.2
      exact hne (Finset.singleton_injective this)
    have hdisj : Disjoint Gshared (Finset.univ.biUnion Gpriv) := by
      rw [Finset.disjoint_left]
      intro k hkS hkP
      rcases Finset.mem_biUnion.mp hkP with ⟨j, _, hkj⟩
      simp only [Gshared, Finset.mem_filter] at hkS
      simp only [Gpriv, Finset.mem_filter] at hkj
      have hcard1 : (outs k).card = 1 := by rw [hkj.2]; simp
      omega
    have hsub : Gshared ∪ Finset.univ.biUnion Gpriv ⊆ Finset.range C.size := by
      intro k hk
      rcases Finset.mem_union.mp hk with hkS | hkP
      · exact (Finset.mem_filter.mp hkS).1
      · rcases Finset.mem_biUnion.mp hkP with ⟨j, _, hkj⟩
        exact (Finset.mem_filter.mp hkj).1
    calc Gshared.card + ∑ j : Fin n, (Gpriv j).card
        = Gshared.card + (Finset.univ.biUnion Gpriv).card := by
          rw [Finset.card_biUnion (fun a ha b hb hne => hpw ha hb hne)]
      _ = (Gshared ∪ Finset.univ.biUnion Gpriv).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range C.size).card := Finset.card_le_card hsub
      _ = C.size := Finset.card_range C.size
  have hMatchJ : ∀ j : Fin n, ∃ Mj : Finset (Finset (Fin m)),
      (∀ p ∈ Mj, p.card = 2 ∧ p ⊆ S j ∧ p ∈ Pshared) ∧
      (∀ p ∈ Mj, ∀ q ∈ Mj, p ≠ q → Disjoint p q) ∧
      (S j).card - Mj.card - 1 ≤ (Gpriv j).card := by
    intro j
    by_cases hjNe : (S j).Nonempty
    · have hGsub : Gpriv j ⊆ Finset.range C.size := Finset.filter_subset _ _
      have hF0 : ∀ u ∈ ({wOut j hjNe} : Finset ℕ), u < m + C.size ∧ Reaches m C u (wOut j hjNe) := by
        intro u hu
        rw [Finset.mem_singleton.mp hu]
        exact ⟨hwOut_lt j hjNe, Relation.ReflTransGen.refl⟩
      have hB0 : ∀ u ∈ ({wOut j hjNe} : Finset ℕ), ∀ k, u = m + k → k ∈ Gpriv j → k < C.size := by
        intro u _ k _ hkG
        exact Finset.mem_range.mp (hGsub hkG)
      rcases frontier_expand m C hRB hOr (Gpriv j) hGsub (wOut j hjNe) C.size {wOut j hjNe} hF0 hB0 with
        ⟨F', hF'reach, hF'notpriv, hF'union, hF'card⟩
      have hF'biU : F'.biUnion (supp m C) = S j := by
        rw [hF'union, Finset.singleton_biUnion, hwOut_supp j hjNe]
      have hF'card_le : F'.card ≤ 1 + (Gpriv j).card := by
        have hsub : (Gpriv j).filter (· < C.size) ⊆ Gpriv j := Finset.filter_subset _ _
        have h1 : ({wOut j hjNe} : Finset ℕ).card = 1 := Finset.card_singleton _
        have h2 := Finset.card_le_card hsub
        omega
      have hF'starter : ∀ u ∈ F', (supp m C u).card ≤ 2 ∧
          ((supp m C u).card = 2 → supp m C u ∈ Pshared) := by
        intro u hu
        rcases hF'reach u hu with ⟨hu_lt, hu_reach⟩
        by_cases hum : u < m
        · rw [supp_input m C u hum]
          constructor
          · simp
          · intro h2; simp at h2
        · have hk_lt : u - m < C.size := by omega
          have hu_eq : u = m + (u - m) := by omega
          have hnotpriv : u - m ∉ Gpriv j := hF'notpriv u hu (u - m) hu_eq
          have hj_in : j ∈ outs (u - m) := by
            simp only [outs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hjNe, hu_eq ▸ hu_reach⟩
          have hne_sing : outs (u - m) ≠ {j} := by
            intro heq
            exact hnotpriv (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, heq⟩)
          have houts_ge2 : 2 ≤ (outs (u - m)).card := by
            have h1 : 1 ≤ (outs (u - m)).card := Finset.card_pos.mpr ⟨j, hj_in⟩
            by_contra hlt2
            have hcard1 : (outs (u - m)).card = 1 := by omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
            have hxj : j = x := Finset.mem_singleton.mp (hx ▸ hj_in)
            exact hne_sing (hx.trans (by rw [hxj]))
          rw [hu_eq]
          refine ⟨hshared_le2 (u - m) houts_ge2, ?_⟩
          intro h2
          exact Finset.mem_image.mpr
            ⟨u - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, houts_ge2, by omega⟩, rfl⟩
      have hpick : ∀ i : Fin m, i ∈ S j → ∃ u ∈ F', i ∈ supp m C u := by
        intro i hi
        rw [← hF'biU] at hi
        exact Finset.mem_biUnion.mp hi
      let f : Fin m → ℕ := fun i =>
        if hi : i ∈ S j then Classical.choose (hpick i hi) else 0
      have hf_mem : ∀ i ∈ S j, f i ∈ F' := by
        intro i hi
        simp only [f, dite_cond_eq_true (eq_true hi)]
        exact (Classical.choose_spec (hpick i hi)).1
      have hf_supp : ∀ i ∈ S j, i ∈ supp m C (f i) := by
        intro i hi
        simp only [f, dite_cond_eq_true (eq_true hi)]
        exact (Classical.choose_spec (hpick i hi)).2
      let fib : ℕ → Finset (Fin m) := fun u => (S j).filter (fun i => f i = u)
      let Fused : Finset ℕ := (S j).image f
      have hFused_sub : Fused ⊆ F' := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        exact hf_mem i hi
      have hfib_sub_S : ∀ u, fib u ⊆ S j := fun u => Finset.filter_subset _ _
      have hfib_sub_supp : ∀ u, fib u ⊆ supp m C u := by
        intro u i hi
        rcases Finset.mem_filter.mp hi with ⟨hiS, rfl⟩
        exact hf_supp i hiS
      have hfib_pos : ∀ u ∈ Fused, 1 ≤ (fib u).card := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      have hfib_le2 : ∀ u ∈ Fused, (fib u).card ≤ 2 := by
        intro u hu
        exact le_trans (Finset.card_le_card (hfib_sub_supp u)) (hF'starter u (hFused_sub hu)).1
      let U2 : Finset ℕ := Fused.filter (fun u => (fib u).card = 2)
      let U1 : Finset ℕ := Fused.filter (fun u => (fib u).card = 1)
      let Mj : Finset (Finset (Fin m)) := U2.image fib
      have hfib_disj : ∀ u v, u ≠ v → Disjoint (fib u) (fib v) := by
        intro u v hne
        rw [Finset.disjoint_left]
        intro i hiu hiv
        have hu1 := (Finset.mem_filter.mp hiu).2
        have hv1 := (Finset.mem_filter.mp hiv).2
        exact hne (hu1.symm.trans hv1)
      have hfib_inj : Set.InjOn fib U2 := by
        intro u hu v hv heq
        by_contra hne
        have hdisj := hfib_disj u v hne
        rw [heq] at hdisj
        have hpos : 0 < (fib v).card := by
          have := (Finset.mem_filter.mp hv).2; omega
        rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
        exact (Finset.disjoint_left.mp hdisj hi) hi
      have hMj_card : Mj.card = U2.card := Finset.card_image_of_injOn hfib_inj
      have hU_part : Fused = U2 ∪ U1 := by
        ext u
        simp only [U2, U1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu
          have h1 := hfib_pos u hu
          have h2 := hfib_le2 u hu
          rcases Nat.le_or_eq_of_le_succ h2 with hle1 | heq2
          · exact Or.inr ⟨hu, le_antisymm hle1 h1⟩
          · exact Or.inl ⟨hu, heq2⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hU_disj : Disjoint U2 U1 := by
        rw [Finset.disjoint_left]
        intro u hu2 hu1
        have h2 := (Finset.mem_filter.mp hu2).2
        have h1 := (Finset.mem_filter.mp hu1).2
        omega
      have hFused_card : Fused.card = U2.card + U1.card := by
        rw [hU_part, Finset.card_union_of_disjoint hU_disj]
      have hS_card : (S j).card = 2 * U2.card + U1.card := by
        have hsum : (S j).card = ∑ u ∈ Fused, (fib u).card := by
          have hfib_part := Finset.card_eq_sum_card_fiberwise (f := f) (s := S j) (t := Fused)
            (fun i hi => Finset.mem_image_of_mem f hi)
          exact hfib_part
        rw [hsum, hU_part, Finset.sum_union hU_disj]
        have hsum2 : ∑ u ∈ U2, (fib u).card = 2 * U2.card := by
          have := Finset.sum_congr rfl (fun u (hu : u ∈ U2) => (Finset.mem_filter.mp hu).2)
          rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum1 : ∑ u ∈ U1, (fib u).card = U1.card := by
          have := Finset.sum_congr rfl (fun u (hu : u ∈ U1) => (Finset.mem_filter.mp hu).2)
          rw [this, Finset.sum_const, smul_eq_mul, mul_one]
        rw [hsum2, hsum1]
      refine ⟨Mj, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huF, hcard2⟩
        have huF' := hFused_sub huF
        have hsupp_le2 := (hF'starter u huF').1
        have hfib_eq : fib u = supp m C u :=
          Finset.eq_of_subset_of_card_le (hfib_sub_supp u) (by omega)
        refine ⟨hcard2, hfib_sub_S u, ?_⟩
        rw [hfib_eq]
        exact (hF'starter u huF').2 (by rw [← hfib_eq]; exact hcard2)
      · intro p hp q hq hne
        rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨v, _, rfl⟩
        exact hfib_disj u v (fun h => hne (by rw [h]))
      · have hle : Fused.card ≤ F'.card := Finset.card_le_card hFused_sub
        omega
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro p hp; simp at hp
      · intro p hp; simp at hp
      · have hempty : S j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hjNe
        simp [hempty]
  let M : Fin n → Finset (Finset (Fin m)) := fun j => Classical.choose (hMatchJ j)
  have hM1 : ∀ j, ∀ p ∈ M j, p.card = 2 ∧ p ⊆ S j ∧ p ∈ Pshared :=
    fun j => (Classical.choose_spec (hMatchJ j)).1
  have hM2 : ∀ j, ∀ p ∈ M j, ∀ q ∈ M j, p ≠ q → Disjoint p q :=
    fun j => (Classical.choose_spec (hMatchJ j)).2.1
  have hM3 : ∀ j, (S j).card - (M j).card - 1 ≤ (Gpriv j).card :=
    fun j => (Classical.choose_spec (hMatchJ j)).2.2
  refine ⟨M, ?_, ?_⟩
  · intro j
    exact ⟨fun p hp => ⟨(hM1 j p hp).1, (hM1 j p hp).2.1⟩, hM2 j⟩
  · have hUsub : (Finset.univ : Finset (Fin n)).biUnion M ⊆ Pshared := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      exact (hM1 j p hpj).2.2
    have hPcard : Pshared.card ≤ Gshared.card := Finset.card_image_le
    have hSum : ∑ j : Fin n, ((S j).card - (M j).card - 1) ≤ ∑ j : Fin n, (Gpriv j).card :=
      Finset.sum_le_sum (fun j _ => hM3 j)
    have hUcard : ((Finset.univ : Finset (Fin n)).biUnion M).card ≤ Gshared.card :=
      le_trans (Finset.card_le_card hUsub) hPcard
    omega

private noncomputable def pairGate {m : ℕ} (p : Finset (Fin m)) : Gate :=
  if h : p.card = 2 then
    let a := Classical.choose (Finset.card_eq_two.mp h)
    let b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))
    ⟨GateOp.or, [a.val, b.val]⟩
  else ⟨GateOp.or, []⟩

private lemma pairGate_spec {m : ℕ} (p : Finset (Fin m)) (hp : p.card = 2) :
    (pairGate p).op = GateOp.or ∧ (pairGate p).inputs.length = 2 ∧
    (∀ u ∈ (pairGate p).inputs, u < m) ∧
    ∃ a b : Fin m, (pairGate p).inputs = [a.val, b.val] ∧ p = {a, b} := by
  dsimp only [pairGate]
  rw [dite_cond_eq_true (eq_true hp)]
  set a := Classical.choose (Finset.card_eq_two.mp hp)
  set b := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp hp))
  have hab : a ≠ b ∧ p = {a, b} :=
    Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp hp))
  refine ⟨rfl, by simp, ?_, a, b, rfl, hab.2⟩
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact a.isLt
  · exact b.isLt

private def orChainAux (base : ℕ) (acc : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], acc)
  | w :: rest =>
    let res := orChainAux (base + 1) base rest
    (⟨GateOp.or, [acc, w]⟩ :: res.1, res.2)

private lemma orChainAux_len (base acc : ℕ) (ws : List ℕ) :
    (orChainAux base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons w rest ih =>
    simp only [orChainAux, List.length_cons]
    rw [ih]

private lemma orChainAux_out_lt (base acc : ℕ) (ws : List ℕ) (hacc : acc < base) :
    (orChainAux base acc ws).2 < base + ws.length := by
  induction ws generalizing base acc with
  | nil => simpa [orChainAux] using hacc
  | cons w rest ih =>
    simp only [orChainAux, List.length_cons]
    have h := ih (base + 1) base (Nat.lt_succ_self base)
    omega

private lemma orChainAux_or (base acc : ℕ) (ws : List ℕ) :
    ∀ g ∈ (orChainAux base acc ws).1, g.op = GateOp.or ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base acc with
  | nil => intro g hg; simp [orChainAux] at hg
  | cons w rest ih =>
    intro g hg
    simp only [orChainAux, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl, by simp⟩
    · exact ih (base + 1) base g hg

private lemma orChainAux_rb (base acc : ℕ) (ws : List ℕ)
    (hacc : acc < base) (hws : ∀ w ∈ ws, w < base) :
    ∀ t (ht : t < (orChainAux base acc ws).1.length),
      ∀ u ∈ ((orChainAux base acc ws).1[t]).inputs, u < base + t := by
  induction ws generalizing base acc with
  | nil => intro t ht; simp [orChainAux] at ht
  | cons w rest ih =>
    intro t ht u hu
    cases t with
    | zero =>
      simp only [orChainAux, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · omega
      · have := hws u (by simp); omega
    | succ t' =>
      simp only [orChainAux, List.getElem_cons_succ] at hu
      have ht' : t' < (orChainAux (base + 1) base rest).1.length := by
        simp only [orChainAux, List.length_cons] at ht; omega
      have hrest : ∀ x ∈ rest, x < base + 1 := fun x hx =>
        Nat.lt_succ_of_lt (hws x (List.mem_cons_of_mem _ hx))
      have h := ih (base + 1) base (Nat.lt_succ_self base) hrest t' ht' u hu
      omega

private lemma list_getElem_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2)
    (i : ℕ) (h1 : i < l1.length) (h2 : i < l2.length) : l1[i] = l2[i] := by
  subst h; rfl

private lemma orChainAux_supp (m : ℕ) (C : Circuit) (hRB : ReadsBack m C)
    (hOr : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2)
    (pref suf : List Gate) (acc : ℕ) (ws : List ℕ)
    (hC : C.gates = pref ++ (orChainAux (m + pref.length) acc ws).1 ++ suf) :
    supp m C (orChainAux (m + pref.length) acc ws).2 =
      supp m C acc ∪ ws.toFinset.biUnion (supp m C) := by
  induction ws generalizing pref acc with
  | nil => simp [orChainAux]
  | cons w rest ih =>
    simp only [orChainAux]
    set g0 : Gate := ⟨GateOp.or, [acc, w]⟩
    have hC' : C.gates = (pref ++ [g0]) ++
        (orChainAux (m + (pref ++ [g0]).length) (m + pref.length) rest).1 ++ suf := by
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
        List.nil_append, ← Nat.add_assoc]
      simpa [orChainAux, List.append_assoc] using hC
    have hrec := ih (pref ++ [g0]) (m + pref.length) hC'
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc] at hrec
    rw [hrec]
    have hk_lt : pref.length < C.gates.length := by
      rw [hC]; simp [orChainAux]
    have hgate : gateAt C pref.length = g0 := by
      have hget : C.gates[pref.length] = g0 := by
        rw [list_getElem_eq_of_eq hC pref.length hk_lt (by rw [← hC]; exact hk_lt)]
        simp [orChainAux, g0]
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, hget]
    have hsupp0 : supp m C (m + pref.length) = supp m C acc ∪ supp m C w := by
      rw [supp_gate m C hRB hOr pref.length hk_lt, hgate]
      simp [g0]
    rw [hsupp0]
    simp [Finset.union_assoc]

private lemma bwd {m n : ℕ} (S : Fin n → Finset (Fin m)) (s : ℕ)
    (M : Fin n → Finset (Finset (Fin m)))
    (hM : ∀ j : Fin n, (∀ p ∈ M j, p.card = 2 ∧ p ⊆ S j) ∧
      ∀ p ∈ M j, ∀ q ∈ M j, p ≠ q → Disjoint p q)
    (hCost : ((Finset.univ : Finset (Fin n)).biUnion M).card +
      (∑ j, ((S j).card - (M j).card - 1)) ≤ s) :
    ∃ C : Circuit, C.size ≤ s ∧
      ReadsBack m C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ∀ j : Fin n, (S j).Nonempty → ∃ w < m + C.size, ∀ i : Fin m,
        ({C with output := w} : Circuit).eval
          (List.ofFn (fun u : Fin m => decide (u = i))) = decide (i ∈ S j) := by
  set P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin n)).biUnion M
  set PList : List (Finset (Fin m)) := P.toList
  have hPList_len : PList.length = P.card := Finset.length_toList P
  set baseGates : List Gate := PList.map pairGate
  have hbase_len : baseGates.length = P.card := by simp [baseGates, hPList_len]
  have hP_card2 : ∀ p ∈ P, p.card = 2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact (hM j).1 p hpj |>.1
  have hstarters : ∀ j : Fin n, (S j).Nonempty →
      ∃ (ws : List ℕ), ws ≠ [] ∧ ws.length = (S j).card - (M j).card ∧
        (∀ w ∈ ws, w < m + P.card) ∧
        (∀ C : Circuit, ReadsBack m C → (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
          (∃ suf, C.gates = baseGates ++ suf) → ws.toFinset.biUnion (supp m C) = S j) := by
    intro j hjNe
    set cov : Finset (Fin m) := (M j).biUnion id
    have hcov_sub : cov ⊆ S j := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨p, hp, hip⟩
      exact (hM j).1 p hp |>.2 hip
    have hcov_card : cov.card = 2 * (M j).card := by
      change ((M j).biUnion (fun p => p)).card = 2 * (M j).card
      rw [Finset.card_biUnion (fun p hp q hq hne => (hM j).2 p hp q hq hne)]
      have := Finset.sum_congr rfl (fun p hp => (hM j).1 p hp |>.1)
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2M_le : 2 * (M j).card ≤ (S j).card := by
      rw [← hcov_card]; exact Finset.card_le_card hcov_sub
    set rem : Finset (Fin m) := S j \ cov
    have hrem_card : rem.card = (S j).card - 2 * (M j).card := by
      rw [Finset.card_sdiff_of_subset hcov_sub, hcov_card]
    set wsM : List ℕ := (M j).toList.map (fun p => m + PList.idxOf p)
    set wsR : List ℕ := rem.toList.map (fun u => u.val)
    set ws : List ℕ := wsM ++ wsR
    have hws_len : ws.length = (S j).card - (M j).card := by
      simp only [ws, wsM, wsR, List.length_append, List.length_map, Finset.length_toList]
      omega
    have hws_ne : ws ≠ [] := by
      intro hnil
      have hlen0 : ws.length = 0 := by rw [hnil]; rfl
      have hSpos : 0 < (S j).card := Finset.card_pos.mpr hjNe
      omega
    have hws_lt : ∀ w ∈ ws, w < m + P.card := by
      intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      · rcases List.mem_map.mp hw1 with ⟨p, hp, rfl⟩
        have hpM : p ∈ M j := (Finset.mem_toList).mp hp
        have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hpM⟩
        have hpL : p ∈ PList := (Finset.mem_toList).mpr hpP
        have hidx : PList.idxOf p < PList.length := List.idxOf_lt_length_of_mem hpL
        omega
      · rcases List.mem_map.mp hw2 with ⟨u, _, rfl⟩
        omega
    refine ⟨ws, hws_ne, hws_len, hws_lt, ?_⟩
    intro C hRB hOr ⟨suf, hCsuf⟩
    have hpair_supp : ∀ p ∈ M j, supp m C (m + PList.idxOf p) = p := by
      intro p hpM
      have hpP : p ∈ P := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hpM⟩
      have hpL : p ∈ PList := (Finset.mem_toList).mpr hpP
      have hidx : PList.idxOf p < PList.length := List.idxOf_lt_length_of_mem hpL
      have hgetP : PList[PList.idxOf p] = p := List.getElem_idxOf hidx
      have hk_lt : PList.idxOf p < C.gates.length := by
        rw [hCsuf]; simp [baseGates]; omega
      have hgate : gateAt C (PList.idxOf p) = pairGate p := by
        have h1 : C.gates[PList.idxOf p] = pairGate p := by
          rw [list_getElem_eq_of_eq hCsuf (PList.idxOf p) hk_lt (by rw [← hCsuf]; exact hk_lt),
            List.getElem_append_left (by simp [baseGates]; omega)]
          simp [baseGates, hgetP]
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, h1]
      rcases pairGate_spec p ((hM j).1 p hpM).1 with ⟨_, _, _, a, b, hins, hpab⟩
      rw [supp_gate m C hRB hOr (PList.idxOf p) hk_lt, hgate, hins]
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert, Finset.biUnion_empty,
        Finset.union_empty]
      rw [supp_input m C a.val a.isLt, supp_input m C b.val b.isLt]
      ext x
      rw [hpab]
      simp
    ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, hi⟩
      rcases List.mem_append.mp hw with hw1 | hw2
      · rcases List.mem_map.mp hw1 with ⟨p, hp, rfl⟩
        have hpM : p ∈ M j := (Finset.mem_toList).mp hp
        rw [hpair_supp p hpM] at hi
        exact ((hM j).1 p hpM).2 hi
      · rcases List.mem_map.mp hw2 with ⟨u, hu, rfl⟩
        rw [supp_input m C u.val u.isLt, Finset.mem_singleton] at hi
        have huR : u ∈ rem := (Finset.mem_toList).mp hu
        rw [hi]
        exact (Finset.mem_sdiff.mp huR).1
    · intro hiS
      by_cases hic : i ∈ cov
      · rcases Finset.mem_biUnion.mp hic with ⟨p, hpM, hip⟩
        refine ⟨m + PList.idxOf p, List.mem_append_left _ (List.mem_map.mpr ⟨p, (Finset.mem_toList).mpr hpM, rfl⟩), ?_⟩
        rw [hpair_supp p hpM]
        exact hip
      · have hiR : i ∈ rem := Finset.mem_sdiff.mpr ⟨hiS, hic⟩
        refine ⟨i.val, List.mem_append_right _ (List.mem_map.mpr ⟨i, (Finset.mem_toList).mpr hiR, rfl⟩), ?_⟩
        rw [supp_input m C i.val i.isLt]
        simp
  have hbuild : ∀ (L : List (Fin n)),
      ∃ (gs : List Gate),
        gs.length = P.card + (L.map (fun j => (S j).card - (M j).card - 1)).sum ∧
        (∃ suf, gs = baseGates ++ suf) ∧
        (∀ k (hk : k < gs.length), ∀ u ∈ (gs[k]).inputs, u < m + k) ∧
        (∀ g ∈ gs, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
        (∀ j ∈ L, (S j).Nonempty →
          ∃ w < m + gs.length, ∀ C : Circuit, ReadsBack m C →
            (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) →
            (∃ suf, C.gates = gs ++ suf) → supp m C w = S j) := by
    intro L
    induction L with
    | nil =>
      refine ⟨baseGates, by simp [hbase_len], ⟨[], by simp⟩, ?_, ?_, ?_⟩
      · intro k hk u hu
        have hkP : k < PList.length := by simpa [baseGates] using hk
        have hget : baseGates[k] = pairGate PList[k] := by simp [baseGates]
        rw [hget] at hu
        have hp2 : PList[k].card = 2 := hP_card2 PList[k] ((Finset.mem_toList).mp (List.getElem_mem hkP))
        have hlt := (pairGate_spec PList[k] hp2).2.2.1 u hu
        omega
      · intro g hg
        rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        have hp2 : p.card = 2 := hP_card2 p ((Finset.mem_toList).mp hp)
        have hsp := pairGate_spec p hp2
        exact ⟨hsp.1, by omega⟩
      · intro j hj; simp at hj
    | cons j tl ih =>
      rcases ih with ⟨gs, hlen, ⟨suf0, hbase_eq⟩, hrb, hor, hcomp⟩
      by_cases hjNe : (S j).Nonempty
      · rcases hstarters j hjNe with ⟨ws, hws_ne, hws_len, hws_lt, hws_supp⟩
        cases hws_eq : ws with
        | nil => exact absurd hws_eq hws_ne
        | cons acc rest =>
          have hacc_lt : acc < m + gs.length := by
            have h1 := hws_lt acc (by rw [hws_eq]; exact List.mem_cons_self ..)
            omega
          have hrest_lt : ∀ w ∈ rest, w < m + gs.length := by
            intro w hw
            have h1 := hws_lt w (by rw [hws_eq]; exact List.mem_cons_of_mem _ hw)
            omega
          set res := orChainAux (m + gs.length) acc rest
          set gs' := gs ++ res.1
          have hrest_len : rest.length = (S j).card - (M j).card - 1 := by
            have : (acc :: rest).length = (S j).card - (M j).card := by rw [← hws_eq]; exact hws_len
            simp only [List.length_cons] at this
            omega
          have hres_len : res.1.length = (S j).card - (M j).card - 1 := by
            rw [orChainAux_len, hrest_len]
          refine ⟨gs', ?_, ?_, ?_, ?_, ?_⟩
          · simp only [gs', List.length_append, List.map_cons, List.sum_cons]
            omega
          · exact ⟨suf0 ++ res.1, by simp [gs', hbase_eq, List.append_assoc]⟩
          · intro k hk u hu
            by_cases hkg : k < gs.length
            · rw [List.getElem_append_left hkg] at hu
              exact hrb k hkg u hu
            · have ht : k - gs.length < res.1.length := by
                simp only [gs', List.length_append] at hk; omega
              rw [List.getElem_append_right (by omega)] at hu
              have h := orChainAux_rb (m + gs.length) acc rest hacc_lt hrest_lt (k - gs.length) ht u hu
              omega
          · intro g hg
            rcases List.mem_append.mp hg with hg1 | hg2
            · exact hor g hg1
            · exact orChainAux_or (m + gs.length) acc rest g hg2
          · intro j' hj' hj'Ne
            rcases List.mem_cons.mp hj' with rfl | hj'tl
            · refine ⟨res.2, ?_, ?_⟩
              · have hlt := orChainAux_out_lt (m + gs.length) acc rest hacc_lt
                change (orChainAux (m + gs.length) acc rest).2 <
                  m + (gs ++ (orChainAux (m + gs.length) acc rest).1).length
                rw [List.length_append, orChainAux_len]
                omega
              · intro C hRBC hOrC ⟨sufC, hCsufC⟩
                have hCeq : C.gates = gs ++ res.1 ++ sufC := by simpa [gs', List.append_assoc] using hCsufC
                rw [orChainAux_supp m C hRBC hOrC gs sufC acc rest hCeq]
                have hbaseC : ∃ sufB, C.gates = baseGates ++ sufB :=
                  ⟨suf0 ++ res.1 ++ sufC, by simp [hCeq, hbase_eq, List.append_assoc]⟩
                have hwsS := hws_supp C hRBC hOrC hbaseC
                rw [hws_eq] at hwsS
                simpa using hwsS
            · rcases hcomp j' hj'tl hj'Ne with ⟨w, hw, hwS⟩
              refine ⟨w, by simp only [gs', List.length_append]; omega, ?_⟩
              intro C hRBC hOrC ⟨sufC, hCsufC⟩
              exact hwS C hRBC hOrC ⟨res.1 ++ sufC, by simpa [gs', List.append_assoc] using hCsufC⟩
      · have hempty : S j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hjNe
        have hzero : (S j).card - (M j).card - 1 = 0 := by simp [hempty]
        refine ⟨gs, ?_, ⟨suf0, hbase_eq⟩, hrb, hor, ?_⟩
        · simp only [List.map_cons, List.sum_cons, hzero]
          omega
        · intro j' hj' hj'Ne
          rcases List.mem_cons.mp hj' with rfl | hj'tl
          · exact absurd hj'Ne hjNe
          · exact hcomp j' hj'tl hj'Ne
  rcases hbuild (List.finRange n) with ⟨gs, hlen, _, hrb, hor, hcomp⟩
  let C : Circuit := { gates := gs, output := 0 }
  have hsum_eq : ((List.finRange n).map (fun j => (S j).card - (M j).card - 1)).sum =
      ∑ j : Fin n, ((S j).card - (M j).card - 1) :=
    (Fin.sum_univ_def _).symm
  refine ⟨C, ?_, ?_, hor, ?_⟩
  · change gs.length ≤ s
    rw [hlen, hsum_eq]
    exact hCost
  · intro k hk u hu
    have hgate : gateAt C k = gs[k] := by
      simp [C, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hgate] at hu
    exact hrb k hk u hu
  · intro j hjNe
    rcases hcomp j (List.mem_finRange j) hjNe with ⟨w, hw, hwS⟩
    refine ⟨w, hw, ?_⟩
    have hRBC : ReadsBack m C := by
      intro k hk u hu
      have hgate : gateAt C k = gs[k] := by
        simp [C, gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [hgate] at hu
      exact hrb k hk u hu
    have hsupp := hwS C hRBC hor ⟨[], by simp [C]⟩
    exact (supp_eq_iff_eval m C w (S j)).mp hsupp

private lemma main_iff (m n : ℕ) (S : Fin n → Finset (Fin m))
    (hInter : ∀ j l : Fin n, j ≠ l → ((S j) ∩ (S l)).card ≤ 2) (s : ℕ) :
    (∃ C : Circuit, C.size ≤ s ∧
      ReadsBack m C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2) ∧
      ∀ j : Fin n, (S j).Nonempty → ∃ w < m + C.size, ∀ i : Fin m,
        ({C with output := w} : Circuit).eval
          (List.ofFn (fun u : Fin m => decide (u = i))) = decide (i ∈ S j)) ↔
    ∃ M : Fin n → Finset (Finset (Fin m)),
      (∀ j : Fin n, (∀ p ∈ M j, p.card = 2 ∧ p ⊆ S j) ∧
        ∀ p ∈ M j, ∀ q ∈ M j, p ≠ q → Disjoint p q) ∧
      ((Finset.univ : Finset (Fin n)).biUnion M).card +
        (∑ j, ((S j).card - (M j).card - 1)) ≤ s := by
  constructor
  · rintro ⟨C, hSize, hRB, hOr, hComp⟩
    exact fwd S hInter s C hSize hRB hOr hComp
  · rintro ⟨M, hM, hCost⟩
    exact bwd S s M hM hCost

end PEqualNP.Outside.L_lib_1599

theorem PEqualNP.Outside.L_lib_1599 : (
let fits := fun {m n : Nat} (S : Fin n → Finset (Fin m)) (s : Nat) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ s ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack m C ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ j : Fin n, (S j).Nonempty → ∃ w < m + C.size, ∀ i : Fin m,
      ({C with output := w} : PEqualNP.CircuitLowerBounds.Circuit).eval
        (List.ofFn (fun u : Fin m => decide (u = i))) = decide (i ∈ S j)
∀ (m n : Nat) (S : Fin n → Finset (Fin m)),
  (∀ j l : Fin n, j ≠ l → ((S j) ∩ (S l)).card ≤ 2) →
  ∀ s : Nat, fits S s ↔
    ∃ M : Fin n → Finset (Finset (Fin m)),
      (∀ j : Fin n, (∀ p ∈ M j, p.card = 2 ∧ p ⊆ S j) ∧
        ∀ p ∈ M j, ∀ q ∈ M j, p ≠ q → Disjoint p q) ∧
      ((Finset.univ : Finset (Fin n)).biUnion M).card +
        (∑ j, ((S j).card - (M j).card - 1)) ≤ s) := by
  intro fits m n S hInter s
  exact PEqualNP.Outside.L_lib_1599.main_iff m n S hInter s
