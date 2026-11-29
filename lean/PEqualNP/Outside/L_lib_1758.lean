import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1758_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wiresFrom (gs : List Gate) (acc : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc

lemma wires_eq_wiresFrom (C : Circuit) (x : List Bool) :
    C.wires x = wiresFrom C.gates x := rfl

lemma wiresFrom_length (gs : List Gate) (acc : List Bool) :
    (wiresFrom gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [wiresFrom]
  | cons g rest ih =>
    simp only [wiresFrom, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

lemma wiresFrom_append (gs1 gs2 : List Gate) (acc : List Bool) :
    wiresFrom (gs1 ++ gs2) acc = wiresFrom gs2 (wiresFrom gs1 acc) := by
  simp [wiresFrom, List.foldl_append]

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right_self {α : Type*} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  simp [List.getD_eq_getElem?_getD]

lemma wiresFrom_getD_lt (gs : List Gate) (acc : List Bool) {w : Nat} (hw : w < acc.length) :
    (wiresFrom gs acc).getD w false = acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [wiresFrom, List.foldl_cons] at ih ⊢
    have hw' : w < (acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]).length := by
      simp; omega
    rw [ih _ hw', getD_append_left _ _ _ _ hw]

lemma wiresFrom_getD_or (gs : List Gate) (acc : List Bool) (j : Nat) (hj : j < gs.length)
    (a b : Nat) (hop : gs[j].op = GateOp.or) (hinp : gs[j].inputs = [a, b])
    (ha : a < acc.length + j) (hb : b < acc.length + j) :
    (wiresFrom gs acc).getD (acc.length + j) false =
      ((wiresFrom gs acc).getD a false || (wiresFrom gs acc).getD b false) := by
  induction gs generalizing acc j with
  | nil => simp at hj
  | cons g rest ih =>
    set v := g.op.eval (g.inputs.map fun i => acc.getD i false)
    have hstep : wiresFrom (g :: rest) acc = wiresFrom rest (acc ++ [v]) := rfl
    rw [hstep]
    cases j with
    | zero =>
      simp only [Nat.add_zero] at ha hb ⊢
      have hlen : acc.length < (acc ++ [v]).length := by simp
      have ha' : a < (acc ++ [v]).length := by simp; omega
      have hb' : b < (acc ++ [v]).length := by simp; omega
      rw [wiresFrom_getD_lt rest (acc ++ [v]) hlen]
      rw [wiresFrom_getD_lt rest (acc ++ [v]) ha']
      rw [wiresFrom_getD_lt rest (acc ++ [v]) hb']
      rw [getD_append_right_self, getD_append_left _ _ _ _ ha, getD_append_left _ _ _ _ hb]
      simp only [List.getElem_cons_zero] at hop hinp
      simp [v, hop, hinp, GateOp.eval]
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hop' : rest[j'].op = GateOp.or := by simpa using hop
      have hinp' : rest[j'].inputs = [a, b] := by simpa using hinp
      have hidx : acc.length + (j' + 1) = (acc ++ [v]).length + j' := by simp; omega
      have ha' : a < (acc ++ [v]).length + j' := by simp; omega
      have hb' : b < (acc ++ [v]).length + j' := by simp; omega
      rw [hidx]
      exact ih (acc ++ [v]) j' hj' hop' hinp' ha' hb'

def unitVec (N : Nat) (l : Fin N) : List Bool :=
  List.ofFn (fun h : Fin N => decide (h = l))

lemma unitVec_length (N : Nat) (l : Fin N) : (unitVec N l).length = N := by
  simp [unitVec]

lemma unitVec_getD (N : Nat) (l : Fin N) (w : Nat) (hw : w < N) :
    (unitVec N l).getD w false = decide (⟨w, hw⟩ = l) := by
  simp [unitVec, List.getD_eq_getElem?_getD, hw]

def supp (N : Nat) (D : Circuit) (w : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun l => (D.wires (unitVec N l)).getD w false = true)

lemma wire_eq_decide_supp (N : Nat) (D : Circuit) (w : Nat) (l : Fin N) :
    (D.wires (unitVec N l)).getD w false = decide (l ∈ supp N D w) := by
  simp [supp]

lemma supp_input (N : Nat) (D : Circuit) (w : Nat) (hw : w < N) :
    supp N D w = {⟨w, hw⟩} := by
  ext l
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [wires_eq_wiresFrom, wiresFrom_getD_lt _ _ (by rw [unitVec_length]; exact hw),
    unitVec_getD N l w hw]
  simp [eq_comm]

lemma gate_or_inputs_pair (g : Gate) (h : g.op = GateOp.or ∧ g.inputs.length = 2) :
    ∃ a b, g.inputs = [a, b] := by
  rcases h with ⟨_, hlen⟩
  match hi : g.inputs with
  | [a, b] => exact ⟨a, b, rfl⟩
  | [] => simp [hi] at hlen
  | [_] => simp [hi] at hlen
  | _ :: _ :: _ :: _ => simp [hi] at hlen

lemma gateAt_eq_getElem (D : Circuit) (j : Nat) (hj : j < D.gates.length) :
    NestedCover.gateAt D j = D.gates[j] := by
  simp [NestedCover.gateAt, List.getD_eq_getElem?_getD, hj]

lemma supp_gate (N : Nat) (D : Circuit) (j : Nat) (hj : j < D.gates.length)
    (a b : Nat) (hop : D.gates[j].op = GateOp.or) (hinp : D.gates[j].inputs = [a, b])
    (ha : a < N + j) (hb : b < N + j) :
    supp N D (N + j) = supp N D a ∪ supp N D b := by
  ext l
  simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (unitVec N l).length = N := unitVec_length N l
  rw [wires_eq_wiresFrom]
  have h := wiresFrom_getD_or D.gates (unitVec N l) j hj a b hop hinp
    (by rw [hlen]; exact ha) (by rw [hlen]; exact hb)
  rw [hlen] at h
  rw [h, Bool.or_eq_true]

def enc (k : Nat) (j : Fin k) (b : Bool) : Fin (2 * k) :=
  ⟨2 * j.val + if b then 1 else 0, by cases b <;> dsimp <;> omega⟩

lemma enc_inj {k : Nat} {j1 j2 : Fin k} {b1 b2 : Bool}
    (h : enc k j1 b1 = enc k j2 b2) : j1 = j2 ∧ b1 = b2 := by
  have hv : (enc k j1 b1).val = (enc k j2 b2).val := congrArg Fin.val h
  simp only [enc] at hv
  cases b1 <;> cases b2 <;> simp at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

def lift {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A : Finset (Fin k)) :
    Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun l : Fin (2 * k) =>
    ∃ j ∈ A, l.val = 2 * j.val + (if code i j then 1 else 0))

lemma mem_lift {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A : Finset (Fin k))
    (l : Fin (2 * k)) :
    l ∈ lift code i A ↔ ∃ j ∈ A, l = enc k j (code i j) := by
  simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, enc]

lemma lift_eq_image {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A : Finset (Fin k)) :
    lift code i A = A.image (fun j => enc k j (code i j)) := by
  ext l
  simp [mem_lift, eq_comm]

lemma lift_card {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A : Finset (Fin k)) :
    (lift code i A).card = A.card := by
  rw [lift_eq_image]
  apply Finset.card_image_of_injective
  intro j1 j2 h
  exact (enc_inj h).1

lemma lift_union {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A B : Finset (Fin k)) :
    lift code i (A ∪ B) = lift code i A ∪ lift code i B := by
  simp [lift_eq_image, Finset.image_union]

lemma lift_singleton {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (j : Fin k) :
    lift code i {j} = {enc k j (code i j)} := by
  simp [lift_eq_image]

lemma lift_subset_iff {k n : Nat} (code : Fin n → Fin k → Bool) (i : Fin n) (A B : Finset (Fin k)) :
    lift code i A ⊆ lift code i B ↔ A ⊆ B := by
  constructor
  · intro h j hj
    have hm : enc k j (code i j) ∈ lift code i B := h ((mem_lift code i A _).2 ⟨j, hj, rfl⟩)
    rcases (mem_lift code i B _).1 hm with ⟨j', hj', heq⟩
    have := (enc_inj heq).1
    subst this
    exact hj'
  · intro h l hl
    rcases (mem_lift code i A l).1 hl with ⟨j, hj, rfl⟩
    exact (mem_lift code i B _).2 ⟨j, h hj, rfl⟩

lemma lift_not_subset_of_ne {k n : Nat} (code : Fin n → Fin k → Bool)
    (keep : Bool → Fin n → Finset (Fin k))
    (hfits : ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j)
    {i z : Fin n} (hne : i ≠ z) (b c : Bool) :
    ¬ (lift code i (keep b i) ⊆ lift code z (keep c z)) := by
  intro hsub
  cases b with
  | false =>
    rcases hfits i z hne with ⟨j, hji, _, hcode⟩
    have hm : enc k j (code i j) ∈ lift code z (keep c z) :=
      hsub ((mem_lift code i (keep false i) _).2 ⟨j, hji, rfl⟩)
    rcases (mem_lift code z (keep c z) _).1 hm with ⟨j', _, heq⟩
    rcases enc_inj heq with ⟨rfl, hc⟩
    exact hcode hc
  | true =>
    rcases hfits z i hne.symm with ⟨j, _, hji, hcode⟩
    have hm : enc k j (code i j) ∈ lift code z (keep c z) :=
      hsub ((mem_lift code i (keep true i) _).2 ⟨j, hji, rfl⟩)
    rcases (mem_lift code z (keep c z) _).1 hm with ⟨j', _, heq⟩
    rcases enc_inj heq with ⟨rfl, hc⟩
    exact hcode hc.symm

def DirectDep (N : Nat) (D : Circuit) (u v : Nat) : Prop :=
  ∃ j : Nat, ∃ hj : j < D.gates.length, v = N + j ∧ u ∈ (D.gates[j]).inputs

def Anc (N : Nat) (D : Circuit) : Nat → Nat → Prop :=
  Relation.ReflTransGen (DirectDep N D)

lemma supp_mono_of_direct (N : Nat) (D : Circuit)
    (hR : NestedCover.ReadsBack N D)
    (hG : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {u v : Nat} (h : DirectDep N D u v) :
    supp N D u ⊆ supp N D v := by
  rcases h with ⟨j, hj, rfl, hu⟩
  have hg := hG D.gates[j] (List.getElem_mem hj)
  rcases gate_or_inputs_pair D.gates[j] hg with ⟨a, b, hab⟩
  have hRa : a < N + j := by
    have := hR j hj a
    rw [gateAt_eq_getElem D j hj, hab] at this
    exact this (by simp)
  have hRb : b < N + j := by
    have := hR j hj b
    rw [gateAt_eq_getElem D j hj, hab] at this
    exact this (by simp)
  rw [supp_gate N D j hj a b hg.1 hab hRa hRb]
  rw [hab] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma supp_mono_of_anc (N : Nat) (D : Circuit)
    (hR : NestedCover.ReadsBack N D)
    (hG : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    {u v : Nat} (h : Anc N D u v) :
    supp N D u ⊆ supp N D v := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans (supp_mono_of_direct N D hR hG hstep)

lemma idxOf_lt_of_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {r : Nat} (hr : r < l.length) {x : Nat} (hx : x ∈ l) (hlt : x < l[r]) :
    l.idxOf x < r := by
  have hidx_lt : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  have hget : l[l.idxOf x] = x := List.getElem_idxOf hidx_lt
  by_contra hge
  have hle : r ≤ l.idxOf x := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with heq | hgt
  · subst heq
    omega
  · have hlt2 : l[r] < l[l.idxOf x] := List.pairwise_iff_getElem.1 hp r (l.idxOf x) hr hidx_lt hgt
    omega

lemma idxOf_getElem_of_nodup {l : List Nat} (hnd : l.Nodup) {r : Nat} (hr : r < l.length) :
    l.idxOf l[r] = r := by
  have hidx_lt : l.idxOf l[r] < l.length := List.idxOf_lt_length_iff.2 (List.getElem_mem hr)
  have hget : l[l.idxOf l[r]] = l[r] := List.getElem_idxOf hidx_lt
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

lemma trim_circuit (N : Nat) (D : Circuit)
    (hR : NestedCover.ReadsBack N D)
    (hG : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (keptGates : Finset Nat)
    (hsub : keptGates ⊆ Finset.range D.gates.length)
    (hclosed : ∀ j ∈ keptGates, ∀ hj : j < D.gates.length,
      ∀ u ∈ (D.gates[j]).inputs, u < N ∨ u - N ∈ keptGates) :
    ∃ D' : Circuit, ∃ remap : Nat → Nat,
      D'.size = keptGates.card ∧
      NestedCover.ReadsBack N D' ∧
      (∀ g ∈ D'.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ w < N, remap w = w ∧ supp N D' w = supp N D w) ∧
      (∀ j ∈ keptGates, remap (N + j) < N + D'.size ∧ supp N D' (remap (N + j)) = supp N D (N + j)) := by
  classical
  let keptList : List Nat := keptGates.sort (· ≤ ·)
  have hlen : keptList.length = keptGates.card := Finset.length_sort (· ≤ ·)
  have hmem : ∀ j, j ∈ keptList ↔ j ∈ keptGates := fun j => Finset.mem_sort (· ≤ ·)
  have hnd : keptList.Nodup := keptGates.sort_nodup (· ≤ ·)
  have hpw_le : keptList.Pairwise (· ≤ ·) := Finset.pairwise_sort keptGates (· ≤ ·)
  have hpw : keptList.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : keptList[i] ≠ keptList[j] := fun heq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).1 heq)
    omega
  let remap : Nat → Nat := fun w => if w < N then w else N + keptList.idxOf (w - N)
  let D' : Circuit := ⟨keptList.map (fun j => ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap⟩), 0⟩
  have hD'len : D'.gates.length = keptList.length := by simp [D']
  have hD'size : D'.size = keptGates.card := by simp [Circuit.size, hD'len, hlen]
  have hD'G : ∀ g ∈ D'.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    simp only [D', List.mem_map] at hg
    rcases hg with ⟨j, hjmem, rfl⟩
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub ((hmem j).1 hjmem))
    have hgj := hG D.gates[j] (List.getElem_mem hjlt)
    refine ⟨rfl, ?_⟩
    rw [List.length_map, gateAt_eq_getElem D j hjlt]
    exact hgj.2
  have hremap_lt : ∀ r (hr : r < keptList.length),
      ∀ u ∈ (D.gates[keptList[r]]'(Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr))))).inputs,
        remap u < N + r := by
    intro r hr u hu
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
    have hu_lt : u < N + j := by
      have := hR j hjlt u
      rw [gateAt_eq_getElem D j hjlt] at this
      exact this hu
    by_cases huN : u < N
    · simp only [remap, if_pos huN]
      omega
    · simp only [remap, if_neg huN]
      have hcl := hclosed j hjmem hjlt u hu
      have hu_in : u - N ∈ keptGates := by
        rcases hcl with h1 | h2
        · exact absurd h1 huN
        · exact h2
      have hidx : keptList.idxOf (u - N) < r :=
        idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
      omega
  have hD'R : NestedCover.ReadsBack N D' := by
    intro r hr v hv
    have hr' : r < keptList.length := by rwa [hD'len] at hr
    rw [gateAt_eq_getElem D' r hr] at hv
    have hget : D'.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D keptList[r]).inputs.map remap⟩ := by
      simp [D']
    rw [hget] at hv
    simp only [List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    have hjlt : keptList[r] < D.gates.length := Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr')))
    rw [gateAt_eq_getElem D keptList[r] hjlt] at hu
    exact hremap_lt r hr' u hu
  have hsupp_in : ∀ w < N, remap w = w ∧ supp N D' w = supp N D w := by
    intro w hw
    exact ⟨if_pos hw, by rw [supp_input N D' w hw, supp_input N D w hw]⟩
  have hsupp_gate : ∀ r (hr : r < keptList.length),
      supp N D' (N + r) = supp N D (N + keptList[r]) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      set j := keptList[r]
      have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
      have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
      have hgj := hG D.gates[j] (List.getElem_mem hjlt)
      rcases gate_or_inputs_pair D.gates[j] hgj with ⟨a, b, hab⟩
      have ha_lt : a < N + j := by
        have := hR j hjlt a
        rw [gateAt_eq_getElem D j hjlt, hab] at this
        exact this (by simp)
      have hb_lt : b < N + j := by
        have := hR j hjlt b
        rw [gateAt_eq_getElem D j hjlt, hab] at this
        exact this (by simp)
      have hr' : r < D'.gates.length := by rwa [hD'len]
      have hget : D'.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap⟩ := by
        simp [D', j]
      have hinp' : D'.gates[r].inputs = [remap a, remap b] := by
        rw [hget, gateAt_eq_getElem D j hjlt, hab]
        simp
      have hop' : D'.gates[r].op = GateOp.or := by rw [hget]
      have hra : remap a < N + r := hremap_lt r hr a (by rw [hab]; simp)
      have hrb : remap b < N + r := hremap_lt r hr b (by rw [hab]; simp)
      rw [supp_gate N D' r hr' (remap a) (remap b) hop' hinp' hra hrb]
      rw [supp_gate N D j hjlt a b hgj.1 hab ha_lt hb_lt]
      have h_eq : ∀ u, u ∈ (D.gates[j]).inputs → supp N D' (remap u) = supp N D u := by
        intro u hu
        by_cases huN : u < N
        · rw [(hsupp_in u huN).1]
          exact (hsupp_in u huN).2
        · have hcl := hclosed j hjmem hjlt u hu
          have hu_in : u - N ∈ keptGates := by
            rcases hcl with h1 | h2
            · exact absurd h1 huN
            · exact h2
          have hu_lt : u < N + j := by
            have := hR j hjlt u
            rw [gateAt_eq_getElem D j hjlt] at this
            exact this hu
          have hidx_lt_r : keptList.idxOf (u - N) < r :=
            idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
          have hidx_len : keptList.idxOf (u - N) < keptList.length := lt_trans hidx_lt_r hr
          have hgetu : keptList[keptList.idxOf (u - N)] = u - N := List.getElem_idxOf hidx_len
          simp only [remap, if_neg huN]
          rw [ih (keptList.idxOf (u - N)) hidx_lt_r hidx_len, hgetu]
          have : N + (u - N) = u := by omega
          rw [this]
      rw [h_eq a (by rw [hab]; simp), h_eq b (by rw [hab]; simp)]
  refine ⟨D', remap, hD'size, hD'R, hD'G, hsupp_in, ?_⟩
  intro j hj
  have hjlist : j ∈ keptList := (hmem j).2 hj
  have hidx_lt : keptList.idxOf j < keptList.length := List.idxOf_lt_length_iff.2 hjlist
  have hget : keptList[keptList.idxOf j] = j := List.getElem_idxOf hidx_lt
  have hrem : remap (N + j) = N + keptList.idxOf j := by
    have hnot : ¬ (N + j < N) := by omega
    simp [remap, hnot]
  rw [hrem]
  refine ⟨by simp [Circuit.size, hD'len]; omega, ?_⟩
  rw [hsupp_gate (keptList.idxOf j) hidx_lt, hget]

lemma append_or_gates (N : Nat) (D : Circuit)
    (hR : NestedCover.ReadsBack N D)
    (hG : ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (extra : List (Nat × Nat))
    (hex : ∀ p ∈ extra, p.1 < N + D.size ∧ p.2 < N + D.size) :
    let Dnew : Circuit := ⟨D.gates ++ extra.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩), 0⟩
    Dnew.size = D.size + extra.length ∧
    NestedCover.ReadsBack N Dnew ∧
    (∀ g ∈ Dnew.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    (∀ w < N + D.size, supp N Dnew w = supp N D w) ∧
    (∀ idx (hidx : idx < extra.length),
      supp N Dnew (N + D.size + idx) = supp N D (extra[idx]).1 ∪ supp N D (extra[idx]).2) := by
  intro Dnew
  have hsz : Dnew.size = D.size + extra.length := by
    simp [Dnew, Circuit.size]
  have hGnew : ∀ g ∈ Dnew.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    simp only [Dnew, List.mem_append, List.mem_map] at hg
    rcases hg with h1 | ⟨p, _, rfl⟩
    · exact hG g h1
    · exact ⟨rfl, rfl⟩
  have hRnew : NestedCover.ReadsBack N Dnew := by
    intro j hj i hi
    rw [gateAt_eq_getElem Dnew j hj] at hi
    by_cases hjD : j < D.gates.length
    · have hget : Dnew.gates[j] = D.gates[j] := by
        simp [Dnew, List.getElem_append_left hjD]
      rw [hget] at hi
      have := hR j hjD i
      rw [gateAt_eq_getElem D j hjD] at this
      exact this hi
    · have hidx : j - D.gates.length < extra.length := by
        simp [Dnew] at hj; omega
      have hget : Dnew.gates[j] = ⟨GateOp.or, [(extra[j - D.gates.length]).1, (extra[j - D.gates.length]).2]⟩ := by
        have h1 : Dnew.gates[j] = (extra.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩))[j - D.gates.length]'(by simp; exact hidx) := by
          simp [Dnew, List.getElem_append_right (Nat.le_of_not_lt hjD)]
        rw [h1]
        simp
      rw [hget] at hi
      have hp := hex extra[j - D.gates.length] (List.getElem_mem hidx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [Circuit.size] at hp
      rcases hi with rfl | rfl <;> omega
  have hsupp_old : ∀ w < N + D.size, supp N Dnew w = supp N D w := by
    intro w hw
    ext l
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wires_eq_wiresFrom, wires_eq_wiresFrom]
    simp only [Dnew]
    rw [wiresFrom_append]
    have hw' : w < (wiresFrom D.gates (unitVec N l)).length := by
      rw [wiresFrom_length, unitVec_length]
      simpa [Circuit.size] using hw
    rw [wiresFrom_getD_lt _ _ hw']
  refine ⟨hsz, hRnew, hGnew, hsupp_old, ?_⟩
  intro idx hidx
  have hj : D.size + idx < Dnew.gates.length := by
    simp [Dnew, Circuit.size]; omega
  have hget : Dnew.gates[D.size + idx] = ⟨GateOp.or, [(extra[idx]).1, (extra[idx]).2]⟩ := by
    have hle : D.gates.length ≤ D.size + idx := by simp [Circuit.size]
    have h1 : Dnew.gates[D.size + idx] =
        (extra.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩))[(D.size + idx) - D.gates.length]'(by simp [Circuit.size]; exact hidx) := by
      simp [Dnew, List.getElem_append_right hle]
    rw [h1]
    have hsub : D.size + idx - D.gates.length = idx := by simp [Circuit.size]
    simp [hsub]
  have hp := hex extra[idx] (List.getElem_mem hidx)
  have ha : (extra[idx]).1 < N + (D.size + idx) := by omega
  have hb : (extra[idx]).2 < N + (D.size + idx) := by omega
  have hadd : N + D.size + idx = N + (D.size + idx) := by omega
  rw [hadd, supp_gate N Dnew (D.size + idx) hj (extra[idx]).1 (extra[idx]).2
    (by rw [hget]) (by rw [hget]) ha hb]
  rw [hsupp_old _ hp.1, hsupp_old _ hp.2]

inductive Mode where
  | inS
  | subFT
  | subTF
  | exclF
  | exclT
  | hard
  deriving DecidableEq

noncomputable def classify {k n : Nat} (keep : Bool → Fin n → Finset (Fin k))
    (S : Finset (Fin n)) (i : Fin n) : Mode := by
  classical
  exact if i ∈ S then Mode.inS
    else if keep false i ⊆ keep true i then Mode.subFT
    else if keep true i ⊆ keep false i then Mode.subTF
    else if (keep false i \ keep true i).card = 1 then Mode.exclF
    else if (keep true i \ keep false i).card = 1 then Mode.exclT
    else Mode.hard

lemma classify_eq_hard_iff {k n : Nat} (keep : Bool → Fin n → Finset (Fin k))
    (S : Finset (Fin n)) (i : Fin n) :
    classify keep S i = Mode.hard ↔
      i ∉ S ∧ 2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card := by
  classical
  simp only [classify]
  split_ifs with h1 h2 h3 h4 h5
  · simp [h1]
  · simp only [reduceCtorEq, false_iff, not_and, not_le]
    intro _
    have h0 : (keep false i \ keep true i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h2
    omega
  · simp only [reduceCtorEq, false_iff, not_and, not_le]
    intro _ _
    have h0 : (keep true i \ keep false i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h3
    omega
  · simp only [reduceCtorEq, false_iff, not_and, not_le]
    intro _
    omega
  · simp only [reduceCtorEq, false_iff, not_and, not_le]
    intro _ _
    omega
  · simp only [true_iff]
    have hp1 : 0 < (keep false i \ keep true i).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]; exact h2
    have hp2 : 0 < (keep true i \ keep false i).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]; exact h3
    exact ⟨h1, by omega, by omega⟩

end PEqualNP.Outside.L_lib_1758_aux

theorem PEqualNP.Outside.L_lib_1758 : let decoder := fun (q d : Nat) (targets : Finset (Finset (Fin (2*q)))) =>
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit, D.size ≤ d ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*q) D ∧
    (∀ g ∈ D.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ T ∈ targets, ∃ w < 2*q+D.size, ∀ l : Fin (2*q),
      (D.wires (List.ofFn (fun h : Fin (2*q) => decide (h = l)))).getD w false = decide (l ∈ T)
∀ k n d : Nat, ∀ code : Fin n → Fin k → Bool,
  let bank := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    Finset.univ.image (fun entry : Bool × Fin n =>
      Finset.univ.filter (fun l : Fin (2*k) => ∃ j ∈ keep entry.1 entry.2,
        l.val = 2*j.val + (if code entry.2 j then 1 else 0)))
  let fits := fun (keep : Bool → Fin n → Finset (Fin k)) =>
    ∀ i z, i ≠ z → ∃ j ∈ keep false i, j ∈ keep true z ∧ code i j ≠ code z j
  ∀ (keep : Bool → Fin n → Finset (Fin k)) (S : Finset (Fin n)) (side : Fin n → Bool),
    fits keep → decoder k d (bank keep) →
    (∀ b i, 2 ≤ (keep b i).card) →
    (∀ i ∈ S, ¬ keep false i ⊆ keep true i ∧ ¬ keep true i ⊆ keep false i) →
    (∀ i ∈ S, ∀ z ∈ S, i ≠ z → ∃ j ∈ keep (side i) i,
      j ∈ keep (side z) z ∧ code i j ≠ code z j) →
    let hard := Finset.univ.filter (fun i : Fin n => i ∉ S ∧
      2 ≤ (keep false i \ keep true i).card ∧ 2 ≤ (keep true i \ keep false i).card)
    let m := fun i => if i ∈ S then keep (side i) i else keep false i ∪ keep true i
    fits (fun _ => m) ∧ ∃ e : Nat, decoder k e (bank (fun _ => m)) ∧ e + S.card ≤ d + hard.card := by
  classical
  intro decoder k n d code bank fits keep S side hfits hdec hcard hinc hSfits hard m
  dsimp only [decoder, bank, fits] at hfits hdec ⊢
  open PEqualNP.Outside.L_lib_1758_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
  constructor
  · intro i z hne
    by_cases hi : i ∈ S <;> by_cases hz : z ∈ S
    · simp only [m, if_pos hi, if_pos hz]
      exact hSfits i hi z hz hne
    · simp only [m, if_pos hi, if_neg hz]
      cases hsi : side i
      · rcases hfits i z hne with ⟨j, hj1, hj2, hne_c⟩
        exact ⟨j, hj1, Finset.mem_union_right _ hj2, hne_c⟩
      · rcases hfits z i hne.symm with ⟨j, hj1, hj2, hne_c⟩
        exact ⟨j, hj2, Finset.mem_union_left _ hj1, hne_c.symm⟩
    · simp only [m, if_neg hi, if_pos hz]
      cases hsz : side z
      · rcases hfits z i hne.symm with ⟨j, hj1, hj2, hne_c⟩
        exact ⟨j, Finset.mem_union_right _ hj2, hj1, hne_c.symm⟩
      · rcases hfits i z hne with ⟨j, hj1, hj2, hne_c⟩
        exact ⟨j, Finset.mem_union_left _ hj1, hj2, hne_c⟩
    · simp only [m, if_neg hi, if_neg hz]
      rcases hfits i z hne with ⟨j, hj1, hj2, hne_c⟩
      exact ⟨j, Finset.mem_union_left _ hj1, Finset.mem_union_right _ hj2, hne_c⟩
  · rcases hdec with ⟨D, hDsize, hDR, hDG, hDcov⟩
    have hw_ex : ∀ (b : Bool) (i : Fin n), ∃ w < 2 * k + D.size, supp (2 * k) D w = lift code i (keep b i) := by
      intro b i
      have hmem : lift code i (keep b i) ∈ Finset.univ.image (fun entry : Bool × Fin n =>
          Finset.univ.filter (fun l : Fin (2 * k) => ∃ j ∈ keep entry.1 entry.2,
            l.val = 2 * j.val + (if code entry.2 j then 1 else 0))) := by
        exact Finset.mem_image.2 ⟨(b, i), Finset.mem_univ _, rfl⟩
      rcases hDcov _ hmem with ⟨w, hw, hval⟩
      refine ⟨w, hw, ?_⟩
      ext l
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      have hl := hval l
      change (D.wires (unitVec (2 * k) l)).getD w false = decide (l ∈ lift code i (keep b i)) at hl
      rw [hl]
      simp
    let w0 : Bool → Fin n → Nat := fun b i => Classical.choose (hw_ex b i)
    have hw0_lt : ∀ b i, w0 b i < 2 * k + D.size := fun b i => (Classical.choose_spec (hw_ex b i)).1
    have hw0_supp : ∀ b i, supp (2 * k) D (w0 b i) = lift code i (keep b i) :=
      fun b i => (Classical.choose_spec (hw_ex b i)).2
    have hw0_ge : ∀ b i, 2 * k ≤ w0 b i := by
      intro b i
      by_contra hlt
      have h1 : (supp (2 * k) D (w0 b i)).card = 1 := by
        rw [supp_input (2 * k) D (w0 b i) (Nat.lt_of_not_le hlt)]
        simp
      rw [hw0_supp b i, lift_card] at h1
      have h2 := hcard b i
      omega
    let needPair : Bool × Fin n → Bool := fun p =>
      match classify keep S p.2 with
      | Mode.inS => decide (p.1 = side p.2)
      | Mode.subFT => decide (p.1 = true)
      | Mode.subTF => decide (p.1 = false)
      | Mode.exclF => decide (p.1 = true)
      | Mode.exclT => decide (p.1 = false)
      | Mode.hard => true
    let neededPairs : Finset (Bool × Fin n) := Finset.univ.filter (fun p => needPair p = true)
    let neededWires : Finset Nat := neededPairs.image (fun p => w0 p.1 p.2)
    let keptGates : Finset Nat :=
      (Finset.range D.gates.length).filter (fun j => ∃ w ∈ neededWires, Anc (2 * k) D (2 * k + j) w)
    have hkept_sub : keptGates ⊆ Finset.range D.gates.length := Finset.filter_subset _ _
    have hkept_closed : ∀ j ∈ keptGates, ∀ hj : j < D.gates.length,
        ∀ u ∈ (D.gates[j]).inputs, u < 2 * k ∨ u - 2 * k ∈ keptGates := by
      intro j hjmem hjlt u hu
      by_cases huN : u < 2 * k
      · exact Or.inl huN
      · right
        have hu_lt : u < 2 * k + j := by
          have := hDR j hjlt u
          rw [gateAt_eq_getElem D j hjlt] at this
          exact this hu
        have huj : u - 2 * k < D.gates.length := by omega
        have hdir : DirectDep (2 * k) D (2 * k + (u - 2 * k)) (2 * k + j) := by
          refine ⟨j, hjlt, rfl, ?_⟩
          have : 2 * k + (u - 2 * k) = u := by omega
          rwa [this]
        rcases (Finset.mem_filter.1 hjmem).2 with ⟨w, hw, hanc⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 huj, w, hw, Relation.ReflTransGen.head hdir hanc⟩
    have hneed_in_kept : ∀ p ∈ neededPairs, w0 p.1 p.2 - 2 * k ∈ keptGates := by
      intro p hp
      have hge := hw0_ge p.1 p.2
      have hlt := hw0_lt p.1 p.2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simp [Circuit.size] at hlt; omega),
        w0 p.1 p.2, Finset.mem_image.2 ⟨p, hp, rfl⟩, ?_⟩
      have heq : 2 * k + (w0 p.1 p.2 - 2 * k) = w0 p.1 p.2 := by omega
      rw [heq]
      exact Relation.ReflTransGen.refl
    let oneExcl : Finset (Fin n) :=
      Finset.univ.filter (fun i => classify keep S i = Mode.exclF ∨ classify keep S i = Mode.exclT)
    let dropSide : Fin n → Bool := fun i =>
      match classify keep S i with
      | Mode.inS => !(side i)
      | Mode.exclF => false
      | _ => true
    have hdrop_not_sub : ∀ i ∈ S ∪ oneExcl,
        ¬ (keep (dropSide i) i ⊆ keep (!(dropSide i)) i) ∧
        (∀ c : Bool, (c, i) ∈ neededPairs → c = !(dropSide i)) := by
      intro i hi
      rcases Finset.mem_union.1 hi with hiS | hiE
      · have hcl : classify keep S i = Mode.inS := by
          simp [classify, hiS]
        have hd : dropSide i = !(side i) := by simp [dropSide, hcl]
        have hd' : (!dropSide i) = side i := by rw [hd, Bool.not_not]
        constructor
        · rw [hd', hd]
          cases side i
          · exact (hinc i hiS).2
          · exact (hinc i hiS).1
        · intro c hc
          simp only [neededPairs, Finset.mem_filter, Finset.mem_univ, true_and, needPair, hcl,
            decide_eq_true_eq] at hc
          rw [hc, ← hd']
      · have hcl := (Finset.mem_filter.1 hiE).2
        rcases hcl with hF | hT
        · have hd : dropSide i = false := by simp [dropSide, hF]
          have hnot : ¬ keep false i ⊆ keep true i := by
            intro hsub
            have : classify keep S i = Mode.inS ∨ classify keep S i = Mode.subFT := by
              simp only [classify]
              split_ifs with h1
              · exact Or.inl rfl
              · exact Or.inr rfl
            rw [hF] at this
            simp at this
          refine ⟨by simpa [hd] using hnot, ?_⟩
          intro c hc
          simp only [neededPairs, Finset.mem_filter, Finset.mem_univ, true_and, needPair, hF,
            decide_eq_true_eq] at hc
          simp [hc, hd]
        · have hd : dropSide i = true := by simp [dropSide, hT]
          have hnot : ¬ keep true i ⊆ keep false i := by
            intro hsub
            have : classify keep S i = Mode.inS ∨ classify keep S i = Mode.subFT ∨ classify keep S i = Mode.subTF := by
              simp only [classify]
              split_ifs with h1 h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            rw [hT] at this
            simp at this
          refine ⟨by simpa [hd] using hnot, ?_⟩
          intro c hc
          simp only [neededPairs, Finset.mem_filter, Finset.mem_univ, true_and, needPair, hT,
            decide_eq_true_eq] at hc
          simp [hc, hd]
    let dropIdx : Fin n → Nat := fun i => w0 (dropSide i) i - 2 * k
    let dropped : Finset Nat := (S ∪ oneExcl).image dropIdx
    have hdrop_sub : dropped ⊆ Finset.range D.gates.length := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      have hlt := hw0_lt (dropSide i) i
      have hge := hw0_ge (dropSide i) i
      simp only [Circuit.size] at hlt
      exact Finset.mem_range.2 (by dsimp only [dropIdx]; omega)
    have hdrop_disj : Disjoint dropped keptGates := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.1 hx1 with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.1 hx2).2 with ⟨w, hw, hanc⟩
      rcases Finset.mem_image.1 hw with ⟨⟨c, z⟩, hcz, rfl⟩
      have hge := hw0_ge (dropSide i) i
      have hadd : 2 * k + dropIdx i = w0 (dropSide i) i := by simp only [dropIdx]; omega
      rw [hadd] at hanc
      have hsub := supp_mono_of_anc (2 * k) D hDR hDG hanc
      rw [hw0_supp, hw0_supp] at hsub
      by_cases hiz : i = z
      · subst hiz
        have hspec := hdrop_not_sub i hi
        have hc : c = !(dropSide i) := hspec.2 c hcz
        rw [hc] at hsub
        exact hspec.1 ((lift_subset_iff code i _ _).1 hsub)
      · exact lift_not_subset_of_ne code keep hfits hiz (dropSide i) c hsub
    have hdrop_inj : Set.InjOn dropIdx (↑(S ∪ oneExcl) : Set (Fin n)) := by
      intro i _ z _ heq
      by_contra hne
      have hgei := hw0_ge (dropSide i) i
      have hgez := hw0_ge (dropSide z) z
      have hw_eq : w0 (dropSide i) i = w0 (dropSide z) z := by
        simp only [dropIdx] at heq; omega
      have hsub : lift code i (keep (dropSide i) i) ⊆ lift code z (keep (dropSide z) z) := by
        rw [← hw0_supp, ← hw0_supp, hw_eq]
      exact lift_not_subset_of_ne code keep hfits hne (dropSide i) (dropSide z) hsub
    have hdisj_SE : Disjoint S oneExcl := by
      rw [Finset.disjoint_left]
      intro i hiS hiE
      have hcl : classify keep S i = Mode.inS := by simp [classify, hiS]
      have h2 := (Finset.mem_filter.1 hiE).2
      rw [hcl] at h2
      simp at h2
    have hcard_bound : keptGates.card + S.card + oneExcl.card ≤ D.size := by
      have h1 : (dropped ∪ keptGates).card ≤ (Finset.range D.gates.length).card :=
        Finset.card_le_card (Finset.union_subset hdrop_sub hkept_sub)
      rw [Finset.card_union_of_disjoint hdrop_disj, Finset.card_range] at h1
      have h2 : dropped.card = (S ∪ oneExcl).card := Finset.card_image_of_injOn hdrop_inj
      rw [Finset.card_union_of_disjoint hdisj_SE] at h2
      simp only [Circuit.size]
      omega
    rcases trim_circuit (2 * k) D hDR hDG keptGates hkept_sub hkept_closed with
      ⟨D', remap, hD'size, hD'R, hD'G, hsupp_in, hsupp_kept⟩
    have hneed_rem : ∀ p ∈ neededPairs,
        remap (w0 p.1 p.2) < 2 * k + D'.size ∧
        supp (2 * k) D' (remap (w0 p.1 p.2)) = lift code p.2 (keep p.1 p.2) := by
      intro p hp
      have hge := hw0_ge p.1 p.2
      have hmemk := hneed_in_kept p hp
      have h := hsupp_kept (w0 p.1 p.2 - 2 * k) hmemk
      have hadd : 2 * k + (w0 p.1 p.2 - 2 * k) = w0 p.1 p.2 := by omega
      rw [hadd] at h
      rw [h.2, hw0_supp]
      exact ⟨h.1, rfl⟩
    let extraSet : Finset (Fin n) := oneExcl ∪ hard
    have hdisj_EH : Disjoint oneExcl hard := by
      rw [Finset.disjoint_left]
      intro i hiE hiH
      have hH : classify keep S i = Mode.hard :=
        (classify_eq_hard_iff keep S i).2 (Finset.mem_filter.1 hiH).2
      have h2 := (Finset.mem_filter.1 hiE).2
      rw [hH] at h2
      simp at h2
    let extraList : List (Fin n) := extraSet.toList
    have hextra_len : extraList.length = oneExcl.card + hard.card := by
      simp [extraList, extraSet, Finset.card_union_of_disjoint hdisj_EH]
    have hpickF : ∀ i, classify keep S i = Mode.exclF → ∃ j : Fin k, keep false i \ keep true i = {j} := by
      intro i hF
      have hcard1 : (keep false i \ keep true i).card = 1 := by
        simp only [classify] at hF
        split_ifs at hF with h1 h2 h3 h4 h5
        exact h4
      exact Finset.card_eq_one.1 hcard1
    have hpickT : ∀ i, classify keep S i = Mode.exclT → ∃ j : Fin k, keep true i \ keep false i = {j} := by
      intro i hT
      have hcard1 : (keep true i \ keep false i).card = 1 := by
        simp only [classify] at hT
        split_ifs at hT with h1 h2 h3 h4 h5
        exact h5
      exact Finset.card_eq_one.1 hcard1
    let gateOf : Fin n → Nat × Nat := fun i =>
      if hF : classify keep S i = Mode.exclF then
        let j := Classical.choose (hpickF i hF)
        (remap (w0 true i), (enc k j (code i j)).val)
      else if hT : classify keep S i = Mode.exclT then
        let j := Classical.choose (hpickT i hT)
        (remap (w0 false i), (enc k j (code i j)).val)
      else
        (remap (w0 false i), remap (w0 true i))
    let extraGates : List (Nat × Nat) := extraList.map gateOf
    have hextra_ok : ∀ p ∈ extraGates, p.1 < 2 * k + D'.size ∧ p.2 < 2 * k + D'.size := by
      intro p hp
      rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
      have hi' : i ∈ oneExcl ∪ hard := Finset.mem_toList.1 hi
      simp only [gateOf]
      split_ifs with hF hT
      · have hpT : (true, i) ∈ neededPairs := by
          simp [neededPairs, needPair, hF]
        exact ⟨(hneed_rem _ hpT).1, lt_of_lt_of_le (enc k _ _).isLt (Nat.le_add_right _ _)⟩
      · have hpF : (false, i) ∈ neededPairs := by
          simp [neededPairs, needPair, hT]
        exact ⟨(hneed_rem _ hpF).1, lt_of_lt_of_le (enc k _ _).isLt (Nat.le_add_right _ _)⟩
      · have hH : classify keep S i = Mode.hard := by
          rcases Finset.mem_union.1 hi' with hE | hHd
          · rcases (Finset.mem_filter.1 hE).2 with h1 | h2
            · exact absurd h1 hF
            · exact absurd h2 hT
          · exact (classify_eq_hard_iff keep S i).2 (Finset.mem_filter.1 hHd).2
        have hpF : (false, i) ∈ neededPairs := by simp [neededPairs, needPair, hH]
        have hpT : (true, i) ∈ neededPairs := by simp [neededPairs, needPair, hH]
        exact ⟨(hneed_rem _ hpF).1, (hneed_rem _ hpT).1⟩
    have hApp := append_or_gates (2 * k) D' hD'R hD'G extraGates hextra_ok
    set Dnew : Circuit := ⟨D'.gates ++ extraGates.map (fun p => ⟨GateOp.or, [p.1, p.2]⟩), 0⟩
    rcases hApp with ⟨hNewSize, hNewR, hNewG, hNewOld, hNewExtra⟩
    refine ⟨Dnew.size, ⟨Dnew, le_refl _, hNewR, hNewG, ?_⟩, ?_⟩
    · intro T hT
      rcases Finset.mem_image.1 hT with ⟨⟨_, i⟩, _, rfl⟩
      change ∃ w < 2 * k + Dnew.size, ∀ l : Fin (2 * k),
        (Dnew.wires (unitVec (2 * k) l)).getD w false = decide (l ∈ lift code i (m i))
      suffices h : ∃ w < 2 * k + Dnew.size, supp (2 * k) Dnew w = lift code i (m i) by
        rcases h with ⟨w, hw, hsupp⟩
        refine ⟨w, hw, fun l => ?_⟩
        rw [wire_eq_decide_supp, hsupp]
      cases hcl : classify keep S i
      · have hiS : i ∈ S := by
          by_contra hnot
          simp only [classify, if_neg hnot] at hcl
          split_ifs at hcl <;> simp at hcl
        have hp : (side i, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        have hr := hneed_rem _ hp
        dsimp only at hr
        refine ⟨remap (w0 (side i) i), by omega, ?_⟩
        rw [hNewOld _ hr.1, hr.2]
        simp [m, hiS]
      · have hnotS : i ∉ S := by
          intro h; simp [classify, h] at hcl
        have hsub : keep false i ⊆ keep true i := by
          simp only [classify, if_neg hnotS] at hcl
          split_ifs at hcl with h1 <;> simp at hcl
          exact h1
        have hp : (true, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        have hr := hneed_rem _ hp
        dsimp only at hr
        refine ⟨remap (w0 true i), by omega, ?_⟩
        rw [hNewOld _ hr.1, hr.2]
        simp [m, hnotS, Finset.union_eq_right.2 hsub]
      · have hnotS : i ∉ S := by
          intro h; simp [classify, h] at hcl
        have hsub : keep true i ⊆ keep false i := by
          simp only [classify, if_neg hnotS] at hcl
          split_ifs at hcl with h1 h2 <;> simp at hcl
          exact h2
        have hp : (false, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        have hr := hneed_rem _ hp
        dsimp only at hr
        refine ⟨remap (w0 false i), by omega, ?_⟩
        rw [hNewOld _ hr.1, hr.2]
        simp [m, hnotS, Finset.union_eq_left.2 hsub]
      · have hnotS : i ∉ S := by
          intro h; simp [classify, h] at hcl
        have hiE : i ∈ extraSet := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl hcl⟩)
        have hiL : i ∈ extraList := Finset.mem_toList.2 hiE
        let idx := extraList.idxOf i
        have hidx : idx < extraList.length := List.idxOf_lt_length_iff.2 hiL
        have hidx' : idx < extraGates.length := by simp [extraGates, hidx]
        have hget : extraList[idx] = i := List.getElem_idxOf hidx
        refine ⟨2 * k + D'.size + idx, by rw [hNewSize]; omega, ?_⟩
        rw [hNewExtra idx hidx']
        have hgetg : extraGates[idx] = gateOf i := by simp [extraGates, hget]
        rw [hgetg]
        simp only [gateOf, dif_pos hcl]
        set j := Classical.choose (hpickF i hcl)
        have hj : keep false i \ keep true i = {j} := Classical.choose_spec (hpickF i hcl)
        have hpT : (true, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        rw [(hneed_rem _ hpT).2, (hsupp_in _ (enc k j (code i j)).isLt).2,
          supp_input (2 * k) D _ (enc k j (code i j)).isLt]
        have hfin : (⟨(enc k j (code i j)).val, (enc k j (code i j)).isLt⟩ : Fin (2 * k)) =
            enc k j (code i j) := Fin.eta _ _
        rw [hfin, ← lift_singleton code i j, ← lift_union]
        have hun : keep true i ∪ {j} = keep false i ∪ keep true i := by
          rw [← hj, Finset.union_comm, Finset.sdiff_union_self_eq_union]
        rw [hun]
        simp [m, hnotS]
      · have hnotS : i ∉ S := by
          intro h; simp [classify, h] at hcl
        have hiE : i ∈ extraSet := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hcl⟩)
        have hiL : i ∈ extraList := Finset.mem_toList.2 hiE
        let idx := extraList.idxOf i
        have hidx : idx < extraList.length := List.idxOf_lt_length_iff.2 hiL
        have hidx' : idx < extraGates.length := by simp [extraGates, hidx]
        have hget : extraList[idx] = i := List.getElem_idxOf hidx
        refine ⟨2 * k + D'.size + idx, by rw [hNewSize]; omega, ?_⟩
        rw [hNewExtra idx hidx']
        have hgetg : extraGates[idx] = gateOf i := by simp [extraGates, hget]
        rw [hgetg]
        have hneF : classify keep S i ≠ Mode.exclF := by rw [hcl]; simp
        simp only [gateOf, dif_neg hneF, dif_pos hcl]
        set j := Classical.choose (hpickT i hcl)
        have hj : keep true i \ keep false i = {j} := Classical.choose_spec (hpickT i hcl)
        have hpF : (false, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        rw [(hneed_rem _ hpF).2, (hsupp_in _ (enc k j (code i j)).isLt).2,
          supp_input (2 * k) D _ (enc k j (code i j)).isLt]
        have hfin : (⟨(enc k j (code i j)).val, (enc k j (code i j)).isLt⟩ : Fin (2 * k)) =
            enc k j (code i j) := Fin.eta _ _
        rw [hfin, ← lift_singleton code i j, ← lift_union]
        have hun : keep false i ∪ {j} = keep false i ∪ keep true i := by
          rw [← hj, Finset.union_comm, Finset.sdiff_union_self_eq_union, Finset.union_comm]
        rw [hun]
        simp [m, hnotS]
      · have hH : i ∈ hard := Finset.mem_filter.2 ⟨Finset.mem_univ _, (classify_eq_hard_iff keep S i).1 hcl⟩
        have hnotS : i ∉ S := (Finset.mem_filter.1 hH).2.1
        have hiE : i ∈ extraSet := Finset.mem_union_right _ hH
        have hiL : i ∈ extraList := Finset.mem_toList.2 hiE
        let idx := extraList.idxOf i
        have hidx : idx < extraList.length := List.idxOf_lt_length_iff.2 hiL
        have hidx' : idx < extraGates.length := by simp [extraGates, hidx]
        have hget : extraList[idx] = i := List.getElem_idxOf hidx
        refine ⟨2 * k + D'.size + idx, by rw [hNewSize]; omega, ?_⟩
        rw [hNewExtra idx hidx']
        have hgetg : extraGates[idx] = gateOf i := by simp [extraGates, hget]
        rw [hgetg]
        have hneF : classify keep S i ≠ Mode.exclF := by rw [hcl]; simp
        have hneT : classify keep S i ≠ Mode.exclT := by rw [hcl]; simp
        simp only [gateOf, dif_neg hneF, dif_neg hneT]
        have hpF : (false, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        have hpT : (true, i) ∈ neededPairs := by simp [neededPairs, needPair, hcl]
        rw [(hneed_rem _ hpF).2, (hneed_rem _ hpT).2, ← lift_union]
        simp [m, hnotS]
    · have hex_len : extraGates.length = oneExcl.card + hard.card := by
        simp [extraGates, hextra_len]
      omega
