import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1743_aux

open PEqualNP.CircuitLowerBounds

noncomputable section
open Classical

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWires x := rfl

lemma foldl_stepWires_length (gs : List Gate) :
    ∀ x : List Bool, (gs.foldl stepWires x).length = x.length + gs.length := by
  induction gs with
  | nil =>
    intro x
    simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons,
      List.length_nil]
    omega

lemma foldl_stepWires_getD_lt (gs : List Gate) :
    ∀ (x : List Bool) (v : Nat), v < x.length →
      (gs.foldl stepWires x).getD v false = x.getD v false := by
  induction gs with
  | nil =>
    intro x v _
    rfl
  | cons g gs ih =>
    intro x v hv
    simp only [List.foldl_cons]
    have hv' : v < (stepWires x g).length := by
      simp only [stepWires, List.length_append, List.length_singleton]
      omega
    rw [ih (stepWires x g) v hv']
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  foldl_stepWires_length C.gates x

lemma wires_getD_lt (C : Circuit) (x : List Bool) (v : Nat) (hv : v < x.length) :
    (C.wires x).getD v false = x.getD v false :=
  foldl_stepWires_getD_lt C.gates x v hv

lemma wires_getD_ge (C : Circuit) (x : List Bool) (v : Nat) (hv : x.length + C.size ≤ v) :
    (C.wires x).getD v false = false := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : (C.wires x).length ≤ v := by rw [wires_length]; exact hv
  rw [List.getElem?_eq_none hlen]
  rfl

lemma wires_getD_gate (C : Circuit) (x : List Bool) (p : Nat) (hp : p < C.gates.length) :
    (C.wires x).getD (x.length + p) false =
      (C.gates[p]).op.eval ((C.gates[p]).inputs.map (fun v =>
        if v < x.length + p then (C.wires x).getD v false else false)) := by
  have hsplit : C.gates = C.gates.take p ++ (C.gates[p] :: C.gates.drop (p + 1)) := by
    have h1 := (List.take_append_drop p C.gates).symm
    have h2 : C.gates.drop p = C.gates[p] :: C.gates.drop (p + 1) :=
      List.drop_eq_getElem_cons hp
    rw [h2] at h1
    exact h1
  set gs₁ := C.gates.take p
  set g := C.gates[p]
  set gs₂ := C.gates.drop (p + 1)
  set w₁ := gs₁.foldl stepWires x
  have hw₁_len : w₁.length = x.length + p := by
    rw [foldl_stepWires_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  have hwires : C.wires x = gs₂.foldl stepWires (stepWires w₁ g) := by
    rw [wires_eq_foldl, hsplit, List.foldl_append, List.foldl_cons]
  have hlt_step : x.length + p < (stepWires w₁ g).length := by
    simp only [stepWires, List.length_append, List.length_singleton, hw₁_len]
    omega
  rw [hwires, foldl_stepWires_getD_lt gs₂ (stepWires w₁ g) (x.length + p) hlt_step]
  have hlast : (stepWires w₁ g).getD (x.length + p) false =
      g.op.eval (g.inputs.map (fun v => w₁.getD v false)) := by
    simp only [stepWires, List.getD_eq_getElem?_getD, ← hw₁_len,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hv : v < x.length + p
  · simp only [hv, ↓reduceIte]
    have hpref : (gs₂.foldl stepWires (stepWires w₁ g)).getD v false = w₁.getD v false := by
      have hv1 : v < w₁.length := by rw [hw₁_len]; exact hv
      have hv2 : v < (stepWires w₁ g).length := by
        simp only [stepWires, List.length_append, List.length_singleton]
        omega
      rw [foldl_stepWires_getD_lt gs₂ (stepWires w₁ g) v hv2]
      simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hv1]
    rw [hpref]
  · simp only [hv, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hw₁_len]; omega)]
    rfl

def IsOr2 (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length ≤ 2

def unitVec (k : Nat) (i : Fin (2 * k)) : List Bool :=
  List.ofFn (fun h : Fin (2 * k) => decide (h = i))

lemma unitVec_length (k : Nat) (i : Fin (2 * k)) : (unitVec k i).length = 2 * k := by
  simp [unitVec]

def supp (k : Nat) (C : Circuit) (w : Nat) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) => (C.wires (unitVec k i)).getD w false = true)

lemma mem_supp_iff (k : Nat) (C : Circuit) (w : Nat) (i : Fin (2 * k)) :
    i ∈ supp k C w ↔ (C.wires (unitVec k i)).getD w false = true := by
  simp [supp]

lemma supp_input (k : Nat) (C : Circuit) (w : Nat) (hw : w < 2 * k) :
    supp k C w = {⟨w, hw⟩} := by
  ext i
  rw [mem_supp_iff, Finset.mem_singleton]
  have hlen : w < (unitVec k i).length := by rw [unitVec_length]; exact hw
  rw [wires_getD_lt C (unitVec k i) w hlen]
  simp only [unitVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, ↓reduceDIte,
    Option.getD_some, decide_eq_true_eq]
  constructor
  · intro h; exact h.symm
  · intro h; exact h.symm

lemma supp_ge (k : Nat) (C : Circuit) (w : Nat) (hw : 2 * k + C.size ≤ w) :
    supp k C w = ∅ := by
  ext i
  simp only [mem_supp_iff, Finset.notMem_empty, iff_false]
  have hlen : (unitVec k i).length + C.size ≤ w := by rw [unitVec_length]; exact hw
  rw [wires_getD_ge C (unitVec k i) w hlen]
  decide

lemma mem_supp_gate_or (k : Nat) (C : Circuit) (hC : IsOr2 C) (p : Nat) (hp : p < C.size)
    (i : Fin (2 * k)) :
    i ∈ supp k C (2 * k + p) ↔
      ∃ v ∈ (C.gates[p]).inputs, v < 2 * k + p ∧ i ∈ supp k C v := by
  rw [mem_supp_iff]
  have hlen : (unitVec k i).length = 2 * k := unitVec_length k i
  have hgate := wires_getD_gate C (unitVec k i) p hp
  rw [hlen] at hgate
  rw [hgate]
  have hop : (C.gates[p]).op = GateOp.or := (hC (C.gates[p]) (List.getElem_mem hp)).1
  rw [hop]
  simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
  constructor
  · rintro ⟨v, hv_mem, hv_val⟩
    by_cases hv_lt : v < 2 * k + p
    · simp only [hv_lt, ↓reduceIte] at hv_val
      exact ⟨v, hv_mem, hv_lt, (mem_supp_iff k C v i).mpr hv_val⟩
    · simp only [hv_lt, ↓reduceIte] at hv_val
      exact absurd hv_val (by decide)
  · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
    refine ⟨v, hv_mem, ?_⟩
    simp only [hv_lt, ↓reduceIte]
    exact (mem_supp_iff k C v i).mp hv_supp

lemma supp_gate_cases (k : Nat) (C : Circuit) (hC : IsOr2 C) (p : Nat) (hp : p < C.size) :
    supp k C (2 * k + p) = ∅ ∨
    (∃ v < 2 * k + p, supp k C (2 * k + p) = supp k C v) ∨
    (∃ v₁ < 2 * k + p, ∃ v₂ < 2 * k + p, supp k C (2 * k + p) = supp k C v₁ ∪ supp k C v₂) := by
  have hlen : (C.gates[p]).inputs.length ≤ 2 := (hC (C.gates[p]) (List.getElem_mem hp)).2
  cases hinp : (C.gates[p]).inputs with
  | nil =>
    left
    ext i
    rw [mem_supp_gate_or k C hC p hp i, hinp]
    simp
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases ha : a < 2 * k + p
      · right; left
        refine ⟨a, ha, ?_⟩
        ext i
        rw [mem_supp_gate_or k C hC p hp i, hinp]
        simp [ha]
      · left
        ext i
        rw [mem_supp_gate_or k C hC p hp i, hinp]
        simp [ha]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        by_cases ha : a < 2 * k + p <;> by_cases hb : b < 2 * k + p
        · right; right
          refine ⟨a, ha, b, hb, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · right; left
          refine ⟨a, ha, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · right; left
          refine ⟨b, hb, ?_⟩
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
        · left
          ext i
          rw [mem_supp_gate_or k C hC p hp i, hinp]
          simp [ha, hb]
      | cons c rest3 =>
        rw [hinp] at hlen
        simp at hlen

def word (k : Nat) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) =>
    (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) = true)

def coord {k : Nat} (i : Fin (2 * k)) : Fin k :=
  ⟨i.val / 2, by omega⟩

def lit (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) : Fin (2 * k) :=
  ⟨2 * j.val + if Nat.testBit x.val j.val then 1 else 0, by
    have := j.isLt
    split_ifs <;> omega⟩

lemma coord_lit (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) :
    coord (lit k x j) = j := by
  apply Fin.ext
  simp only [coord, lit]
  split_ifs <;> omega

lemma lit_injective (k : Nat) (x : Fin (2 ^ k)) : Function.Injective (lit k x) := by
  intro j₁ j₂ h
  have := congrArg coord h
  rw [coord_lit, coord_lit] at this
  exact this

lemma lit_mem_word (k : Nat) (x : Fin (2 ^ k)) (j : Fin k) :
    lit k x j ∈ word k x := by
  simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, lit]
  by_cases h : Nat.testBit x.val j.val = true
  · simp only [h, ↓reduceIte]
    have h1 : (2 * j.val + 1) / 2 = j.val := by omega
    have h2 : (2 * j.val + 1) % 2 = 1 := by omega
    simp [h1, h2, h]
  · have hf : Nat.testBit x.val j.val = false := Bool.eq_false_iff.mpr h
    simp only [h, ↓reduceIte]
    have h1 : (2 * j.val + 0) / 2 = j.val := by omega
    have h2 : (2 * j.val + 0) % 2 = 0 := by omega
    simp [h1, h2, hf]

lemma mem_word_iff_eq_lit (k : Nat) (x : Fin (2 ^ k)) (i : Fin (2 * k)) :
    i ∈ word k x ↔ i = lit k x (coord i) := by
  constructor
  · intro hi
    simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi
    apply Fin.ext
    simp only [lit, coord]
    by_cases hb : Nat.testBit x.val (i.val / 2) = true
    · rw [hb] at hi
      have hmod1 : i.val % 2 = 1 := by
        by_contra hne
        simp [hne] at hi
      simp only [hb, ↓reduceIte]
      omega
    · have hbf : Nat.testBit x.val (i.val / 2) = false := Bool.eq_false_iff.mpr hb
      rw [hbf] at hi
      have hmod : i.val % 2 ≠ 1 := by
        intro hm
        simp [hm] at hi
      have hmod0 : i.val % 2 = 0 := by omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      omega
  · intro hi
    rw [hi]
    exact lit_mem_word k x (coord i)

lemma word_eq_image_lit (k : Nat) (x : Fin (2 ^ k)) :
    word k x = Finset.univ.image (lit k x) := by
  ext i
  rw [mem_word_iff_eq_lit, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨coord i, Finset.mem_univ _, hi.symm⟩
  · rintro ⟨j, _, rfl⟩
    rw [coord_lit]

lemma card_word (k : Nat) (x : Fin (2 ^ k)) : (word k x).card = k := by
  rw [word_eq_image_lit, Finset.card_image_of_injective _ (lit_injective k x), Finset.card_univ,
    Fintype.card_fin]

lemma word_injective (k : Nat) : Function.Injective (word k) := by
  intro x y hxy
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hmem : lit k x ⟨j, hj⟩ ∈ word k y := by
      rw [← hxy]
      exact lit_mem_word k x ⟨j, hj⟩
    rw [mem_word_iff_eq_lit, coord_lit] at hmem
    have hval := congrArg Fin.val hmem
    simp only [lit] at hval
    cases hx : Nat.testBit x.val j <;> cases hy : Nat.testBit y.val j <;> simp [hx, hy] at hval ⊢
  · have hkj : k ≤ j := by omega
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hkj
    have hx := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow)
    have hy := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hpow)
    rw [hx, hy]

lemma word_subset_eq {k : Nat} {x y : Fin (2 ^ k)} (h : word k x ⊆ word k y) : x = y := by
  apply word_injective k
  apply Finset.eq_of_subset_of_card_le h
  rw [card_word, card_word]

lemma supp_eq_word_iff (k : Nat) (C : Circuit) (w : Nat) (x : Fin (2 ^ k)) :
    supp k C w = word k x ↔
      ∀ i : Fin (2 * k), (C.wires (unitVec k i)).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) := by
  constructor
  · intro h i
    have hmem : i ∈ supp k C w ↔ i ∈ word k x := by rw [h]
    simp only [mem_supp_iff, word, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hb1 : (C.wires (unitVec k i)).getD w false <;>
      cases hb2 : (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1)) <;>
      simp_all
  · intro h
    ext i
    simp only [mem_supp_iff, word, Finset.mem_filter, Finset.mem_univ, true_and, h i]

lemma wire_of_supp_eq_word {k : Nat} (hk : 2 ≤ k) {C : Circuit} {w : Nat} {x : Fin (2 ^ k)}
    (hw : supp k C w = word k x) :
    2 * k ≤ w ∧ w < 2 * k + C.size := by
  have hcard : (supp k C w).card = k := by rw [hw, card_word]
  constructor
  · by_contra hlt
    push Not at hlt
    rw [supp_input k C w hlt, Finset.card_singleton] at hcard
    omega
  · by_contra hge
    push Not at hge
    rw [supp_ge k C w hge, Finset.card_empty] at hcard
    omega

lemma coord_injOn_word (k : Nat) (x : Fin (2 ^ k)) :
    Set.InjOn (coord (k := k)) (word k x : Set (Fin (2 * k))) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.mem_coe, mem_word_iff_eq_lit] at hi₁ hi₂
  rw [hi₁, hi₂, heq]

lemma card_image_coord_of_subset_word {k : Nat} {U : Finset (Fin (2 * k))} {x : Fin (2 ^ k)}
    (hU : U ⊆ word k x) : (U.image coord).card = U.card := by
  apply Finset.card_image_of_injOn
  intro i₁ hi₁ i₂ hi₂ heq
  exact coord_injOn_word k x (hU hi₁) (hU hi₂) heq

lemma testBit_eq_of_subset_word {k : Nat} {U : Finset (Fin (2 * k))} {x y : Fin (2 ^ k)}
    (hx : U ⊆ word k x) (hy : U ⊆ word k y) :
    ∀ j ∈ U.image coord, Nat.testBit y.val j.val = Nat.testBit x.val j.val := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, hiU, rfl⟩
  have hix := (mem_word_iff_eq_lit k x i).mp (hx hiU)
  have hiy := (mem_word_iff_eq_lit k y i).mp (hy hiU)
  have hval := congrArg Fin.val (hix.symm.trans hiy)
  simp only [lit, coord] at hval ⊢
  cases h1 : Nat.testBit x.val (i.val / 2) <;> cases h2 : Nat.testBit y.val (i.val / 2) <;>
    simp [h1, h2] at hval ⊢

lemma two_pow_le_size_of_dec {k : Nat} (hk : 2 ≤ k) {C : Circuit}
    (hdec : ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x) :
    2 ^ k ≤ C.size := by
  have hex : ∀ x : Fin (2 ^ k), ∃ p : Fin C.size, supp k C (2 * k + p.val) = word k x := by
    intro x
    rcases hdec x with ⟨w, hw⟩
    have hbounds := wire_of_supp_eq_word hk hw
    refine ⟨⟨w - 2 * k, by omega⟩, ?_⟩
    simpa [Nat.add_sub_cancel' hbounds.1] using hw
  let phi : Fin (2 ^ k) → Fin C.size := fun x => Classical.choose (hex x)
  have hphi : ∀ x, supp k C (2 * k + (phi x).val) = word k x :=
    fun x => Classical.choose_spec (hex x)
  have hinj : Function.Injective phi := by
    intro x y h
    apply word_injective k
    rw [← hphi x, ← hphi y, h]
  have hcard := Fintype.card_le_of_injective phi hinj
  simpa only [Fintype.card_fin] using hcard

lemma prune_circuit {k : Nat} (C₀ : Circuit) (hC₀ : IsOr2 C₀)
    (Keep : Finset (Fin C₀.size))
    (hdown : ∀ p ∈ Keep, ∀ v ∈ (C₀.gates[p.val]).inputs, v < 2 * k + p.val →
      v < 2 * k ∨ ∃ q ∈ Keep, v = 2 * k + q.val) :
    ∃ C : Circuit, C.size = Keep.card ∧ IsOr2 C ∧
      ∀ p ∈ Keep, ∃ idx : Fin C.size, supp k C (2 * k + idx.val) = supp k C₀ (2 * k + p.val) := by
  let keptList : List (Fin C₀.size) := (List.finRange C₀.size).filter (fun p => decide (p ∈ Keep))
  have hmem_kept : ∀ p : Fin C₀.size, p ∈ keptList ↔ p ∈ Keep := by
    intro p
    simp [keptList]
  have hpw : keptList.Pairwise (· < ·) := by
    have h1 : (List.finRange C₀.size).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [Fin.lt_def, hij]
    exact h1.filter _
  have hnodup : keptList.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hlen_kept : keptList.length = Keep.card := by
    have h1 : keptList.toFinset = Keep := by
      ext p
      simp [hmem_kept]
    rw [← h1, List.toFinset_card_of_nodup hnodup]
  have hmono : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      i < j → keptList[i] < keptList[j] := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have hinj_get : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      keptList[i] = keptList[j] → i = j := by
    intro i j hi hj h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hmono i j hi hj hlt) h
    · exact ne_of_gt (hmono j i hj hi hgt) h
  have hlt_iff : ∀ (i j : Nat) (hi : i < keptList.length) (hj : j < keptList.length),
      keptList[i] < keptList[j] → i < j := by
    intro i j hi hj hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hmono j i hj hi hgt)
  let remap : Nat → Nat := fun v =>
    if v < 2 * k then v
    else if h : ∃ idx : Fin keptList.length, 2 * k + (keptList[idx.val]).val = v then
      2 * k + (Classical.choose h).val
    else 2 * k + keptList.length
  have hremap_lt : ∀ v, v < 2 * k → remap v = v := by
    intro v hv
    simp [remap, hv]
  have hremap_gate : ∀ (j : Nat) (hj : j < keptList.length),
      remap (2 * k + (keptList[j]).val) = 2 * k + j := by
    intro j hj
    have hnot : ¬ (2 * k + (keptList[j]).val < 2 * k) := by omega
    have hex : ∃ idx : Fin keptList.length,
        2 * k + (keptList[idx.val]).val = 2 * k + (keptList[j]).val := ⟨⟨j, hj⟩, rfl⟩
    simp only [remap, hnot, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hval : (keptList[(Classical.choose hex).val]).val = (keptList[j]).val := by omega
    have hfin : keptList[(Classical.choose hex).val] = keptList[j] := Fin.ext hval
    have heq := hinj_get (Classical.choose hex).val j (Classical.choose hex).isLt hj hfin
    rw [heq]
  let mkGate : Fin C₀.size → Gate := fun p =>
    ⟨GateOp.or, ((C₀.gates[p.val]).inputs.filter (fun v => decide (v < 2 * k + p.val))).map remap⟩
  let C : Circuit := ⟨keptList.map mkGate, 0⟩
  have hC_size : C.size = keptList.length := by
    dsimp only [C, Circuit.size]
    exact List.length_map _
  have hC_or2 : IsOr2 C := by
    intro g hg
    simp only [C, List.mem_map] at hg
    rcases hg with ⟨p, _, rfl⟩
    refine ⟨rfl, ?_⟩
    simp only [mkGate, List.length_map]
    exact le_trans (List.length_filter_le _ _) (hC₀ (C₀.gates[p.val]) (List.getElem_mem p.isLt)).2
  have hsupp_eq : ∀ (idx : Nat) (hidx : idx < keptList.length),
      supp k C (2 * k + idx) = supp k C₀ (2 * k + (keptList[idx]).val) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      set p := keptList[idx]
      have hp_keep : p ∈ Keep := (hmem_kept p).mp (List.getElem_mem hidx)
      have hidx_C : idx < C.size := by rw [hC_size]; exact hidx
      ext i
      rw [mem_supp_gate_or k C hC_or2 idx hidx_C i,
        mem_supp_gate_or k C₀ hC₀ p.val p.isLt i]
      have hgate_C : (C.gates[idx]).inputs =
          ((C₀.gates[p.val]).inputs.filter (fun v => decide (v < 2 * k + p.val))).map remap := by
        have h1 : (keptList.map mkGate)[idx]'(by rw [List.length_map]; exact hidx) =
            mkGate keptList[idx] := List.getElem_map _
        exact congrArg Gate.inputs h1
      rw [hgate_C]
      constructor
      · rintro ⟨w, hw_mem, _, hw_supp⟩
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hw_mem
        rcases hw_mem with ⟨v, ⟨hv_mem, hv_lt⟩, rfl⟩
        refine ⟨v, hv_mem, hv_lt, ?_⟩
        rcases hdown p hp_keep v hv_mem hv_lt with hv_in | ⟨q, hq_keep, rfl⟩
        · rw [hremap_lt v hv_in, supp_input k C v hv_in] at hw_supp
          rw [supp_input k C₀ v hv_in]
          exact hw_supp
        · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
          rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
          have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
          rw [← hqj] at hw_supp ⊢
          rw [hremap_gate j hj, ih j hj_lt hj] at hw_supp
          exact hw_supp
      · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
        refine ⟨remap v, ?_, ?_, ?_⟩
        · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨v, ⟨hv_mem, hv_lt⟩, rfl⟩
        · rcases hdown p hp_keep v hv_mem hv_lt with hv_in | ⟨q, hq_keep, rfl⟩
          · rw [hremap_lt v hv_in]
            omega
          · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
            rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
            have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
            rw [← hqj, hremap_gate j hj]
            omega
        · rcases hdown p hp_keep v hv_mem hv_lt with hv_in | ⟨q, hq_keep, rfl⟩
          · rw [hremap_lt v hv_in, supp_input k C v hv_in]
            rw [supp_input k C₀ v hv_in] at hv_supp
            exact hv_supp
          · have hq_mem : q ∈ keptList := (hmem_kept q).mpr hq_keep
            rcases List.mem_iff_getElem.mp hq_mem with ⟨j, hj, hqj⟩
            have hj_lt : j < idx := hlt_iff j idx hj hidx (by rw [hqj]; change q.val < p.val; omega)
            rw [← hqj] at hv_supp ⊢
            rw [hremap_gate j hj, ih j hj_lt hj]
            exact hv_supp
  refine ⟨C, by rw [hC_size, hlen_kept], hC_or2, ?_⟩
  intro p hp
  have hp_mem : p ∈ keptList := (hmem_kept p).mpr hp
  rcases List.mem_iff_getElem.mp hp_mem with ⟨idx, hidx, hp_eq⟩
  refine ⟨⟨idx, by rw [hC_size]; exact hidx⟩, ?_⟩
  rw [hsupp_eq idx hidx, hp_eq]

lemma upper_bound {k u : Nat} (hk : 2 ≤ k)
    (hdec : ∃ C : Circuit, C.size ≤ u ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x)
    (S : Finset (Fin (2 ^ k))) {d : Nat} (hd : S.card + (u - 2 ^ k) ≤ d) :
    ∃ C : Circuit, C.size ≤ d ∧ IsOr2 C ∧
      ∀ x ∈ S, ∃ w : Nat, supp k C w = word k x := by
  rcases hdec with ⟨C₀, hC₀_le, hC₀_or2, hC₀_comp⟩
  have h2k_le : 2 ^ k ≤ C₀.size := two_pow_le_size_of_dec hk hC₀_comp
  have hex : ∀ x : Fin (2 ^ k), ∃ p : Fin C₀.size, supp k C₀ (2 * k + p.val) = word k x := by
    intro x
    rcases hC₀_comp x with ⟨w, hw⟩
    have hbounds := wire_of_supp_eq_word hk hw
    refine ⟨⟨w - 2 * k, by omega⟩, ?_⟩
    simpa [Nat.add_sub_cancel' hbounds.1] using hw
  let out : Fin (2 ^ k) → Fin C₀.size := fun x => Classical.choose (hex x)
  have hout : ∀ x, supp k C₀ (2 * k + (out x).val) = word k x :=
    fun x => Classical.choose_spec (hex x)
  have hout_inj : Function.Injective out := by
    intro x y h
    apply word_injective k
    rw [← hout x, ← hout y, h]
  let Keep : Finset (Fin C₀.size) :=
    Finset.univ.filter (fun p : Fin C₀.size => ¬ ∃ x : Fin (2 ^ k), x ∉ S ∧ word k x ⊆ supp k C₀ (2 * k + p.val))
  have hdown : ∀ p ∈ Keep, ∀ v ∈ (C₀.gates[p.val]).inputs, v < 2 * k + p.val →
      v < 2 * k ∨ ∃ q ∈ Keep, v = 2 * k + q.val := by
    intro p hp v hv_mem hv_lt
    by_cases hv_in : v < 2 * k
    · exact Or.inl hv_in
    · right
      let q : Fin C₀.size := ⟨v - 2 * k, by omega⟩
      have hv_eq : v = 2 * k + q.val := by dsimp [q]; omega
      refine ⟨q, ?_, hv_eq⟩
      simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rintro ⟨x, hxS, hsub⟩
      apply hp
      refine ⟨x, hxS, ?_⟩
      intro i hi
      rw [mem_supp_gate_or k C₀ hC₀_or2 p.val p.isLt i]
      exact ⟨v, hv_mem, hv_lt, by rw [hv_eq]; exact hsub hi⟩
  have hkeep_S : ∀ x ∈ S, out x ∈ Keep := by
    intro x hxS
    simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨y, hyS, hsub⟩
    rw [hout x] at hsub
    have heq : y = x := word_subset_eq hsub
    exact hyS (heq ▸ hxS)
  let Drop : Finset (Fin C₀.size) := (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)).image out
  have hdisj : Disjoint Keep Drop := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Drop, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    rcases hp2 with ⟨x, hxS, rfl⟩
    simp only [Keep, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
    exact hp1 ⟨x, hxS, by rw [hout x]⟩
  have hdrop_card : Drop.card = 2 ^ k - S.card := by
    rw [Finset.card_image_of_injective _ hout_inj]
    have hunion : S ∪ Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hdisjS : Disjoint S (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 hx1
    have hsum : S.card + (Finset.univ.filter (fun x : Fin (2 ^ k) => x ∉ S)).card = 2 ^ k := by
      rw [← Finset.card_union_of_disjoint hdisjS, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hkeep_card : Keep.card ≤ S.card + (u - 2 ^ k) := by
    have hsum : Keep.card + Drop.card ≤ C₀.size := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (Keep ∪ Drop).card ≤ (Finset.univ : Finset (Fin C₀.size)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = C₀.size := by simp
    have hScard : S.card ≤ 2 ^ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ k := by simp
    omega
  rcases prune_circuit C₀ hC₀_or2 Keep hdown with ⟨C, hC_size, hC_or2, hC_supp⟩
  refine ⟨C, by omega, hC_or2, ?_⟩
  intro x hxS
  rcases hC_supp (out x) (hkeep_S x hxS) with ⟨idx, hidx⟩
  exact ⟨2 * k + idx.val, hidx.trans (hout x)⟩

def ofBits : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, f =>
    ⟨2 * (ofBits k (fun j => f j.succ)).val + if f 0 then 1 else 0, by
      have h := (ofBits k (fun j => f j.succ)).isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

lemma testBit_ofBits : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
    Nat.testBit (ofBits k f).val j.val = f j
  | 0, _, j => Fin.elim0 j
  | k + 1, f, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [ofBits, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [ofBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : (2 * (ofBits k (fun i => f i.succ)).val + if f 0 then 1 else 0) / 2 =
          (ofBits k (fun i => f i.succ)).val := by
        split_ifs <;> omega
      rw [hdiv]
      exact testBit_ofBits k (fun i => f i.succ) j'

def shiftWire (n off v : Nat) : Nat :=
  if v < n then v else v + off

def shiftGate (n off : Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shiftWire n off)⟩

lemma isOr2_append {C₁ C₂ : Circuit} (h₁ : IsOr2 C₁) (h₂ : IsOr2 C₂) (n off : Nat) :
    IsOr2 ⟨C₁.gates ++ C₂.gates.map (shiftGate n off), 0⟩ := by
  intro g hg
  simp only [List.mem_append, List.mem_map] at hg
  rcases hg with hg₁ | ⟨g₂, hg₂, rfl⟩
  · exact h₁ g hg₁
  · rcases h₂ g₂ hg₂ with ⟨hop, hlen⟩
    exact ⟨hop, by simp [shiftGate, hlen]⟩

lemma supp_append_left (k : Nat) (C₁ : Circuit) (extra : List Gate)
    (w : Nat) (hw : w < 2 * k + C₁.size) :
    supp k ⟨C₁.gates ++ extra, 0⟩ w = supp k C₁ w := by
  ext i
  simp only [mem_supp_iff, wires_eq_foldl, List.foldl_append]
  have hlen : w < (C₁.gates.foldl stepWires (unitVec k i)).length := by
    rw [foldl_stepWires_length, unitVec_length]
    exact hw
  rw [foldl_stepWires_getD_lt extra _ w hlen]

lemma supp_append_right (k : Nat) (C₁ C₂ : Circuit) (hC₁ : IsOr2 C₁) (hC₂ : IsOr2 C₂)
    (w : Nat) (hw : w < 2 * k + C₂.size) :
    supp k ⟨C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size), 0⟩
      (shiftWire (2 * k) C₁.size w) = supp k C₂ w := by
  set C := (⟨C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size), 0⟩ : Circuit)
  have hC_or2 : IsOr2 C := isOr2_append hC₁ hC₂ (2 * k) C₁.size
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < 2 * k
    · simp only [shiftWire, hlt, ↓reduceIte]
      rw [supp_input k C w hlt, supp_input k C₂ w hlt]
    · simp only [shiftWire, hlt, ↓reduceIte]
      set p := w - 2 * k
      have hw_eq : w = 2 * k + p := by omega
      have hp : p < C₂.size := by omega
      have hpC : C₁.size + p < C.size := by
        change C₁.gates.length + p < (C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size)).length
        rw [List.length_append, List.length_map]
        have hp' : p < C₂.gates.length := hp
        omega
      have hidx_eq : w + C₁.size = 2 * k + (C₁.size + p) := by omega
      rw [hidx_eq, hw_eq]
      ext i
      rw [mem_supp_gate_or k C hC_or2 (C₁.size + p) hpC i,
        mem_supp_gate_or k C₂ hC₂ p hp i]
      have hgate_C : (C.gates[C₁.size + p]).inputs =
          (C₂.gates[p]).inputs.map (shiftWire (2 * k) C₁.size) := by
        have h1 : (C₁.gates ++ C₂.gates.map (shiftGate (2 * k) C₁.size))[C₁.gates.length + p]'(by
            rw [List.length_append, List.length_map]
            have hp' : p < C₂.gates.length := hp
            omega) = shiftGate (2 * k) C₁.size (C₂.gates[p]'hp) := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, List.getElem_map]
          rfl
        exact congrArg Gate.inputs h1
      rw [hgate_C]
      constructor
      · rintro ⟨u, hu_mem, hu_lt, hu_supp⟩
        simp only [List.mem_map] at hu_mem
        rcases hu_mem with ⟨v, hv_mem, rfl⟩
        have hv_lt : v < 2 * k + p := by
          unfold shiftWire at hu_lt
          split_ifs at hu_lt <;> omega
        refine ⟨v, hv_mem, hv_lt, ?_⟩
        rw [ih v (by omega) (by omega)] at hu_supp
        exact hu_supp
      · rintro ⟨v, hv_mem, hv_lt, hv_supp⟩
        refine ⟨shiftWire (2 * k) C₁.size v, List.mem_map.mpr ⟨v, hv_mem, rfl⟩, ?_, ?_⟩
        · unfold shiftWire
          split_ifs <;> omega
        · rw [ih v (by omega) (by omega)]
          exact hv_supp

inductive BTree (k : Nat) where
  | leaf (j : Fin k) : BTree k
  | node (left right : BTree k) : BTree k

def BTree.coords {k : Nat} : BTree k → Finset (Fin k)
  | BTree.leaf j => {j}
  | BTree.node l r => l.coords ∪ r.coords

def BTree.valid {k : Nat} : BTree k → Prop
  | BTree.leaf _ => True
  | BTree.node l r => l.valid ∧ r.valid ∧ Disjoint l.coords r.coords

def BTree.totalCost {k : Nat} : BTree k → Nat
  | BTree.leaf _ => 0
  | BTree.node l r => l.totalCost + r.totalCost + 2 ^ (l.coords ∪ r.coords).card

def BTree.properCost {k : Nat} : BTree k → Nat
  | BTree.leaf _ => 0
  | BTree.node l r => l.totalCost + r.totalCost

def wordOn {k : Nat} (A : Finset (Fin k)) (x : Fin (2 ^ k)) : Finset (Fin (2 * k)) :=
  A.image (lit k x)

lemma wordOn_univ (k : Nat) (x : Fin (2 ^ k)) : wordOn Finset.univ x = word k x :=
  (word_eq_image_lit k x).symm

lemma wordOn_union {k : Nat} (A B : Finset (Fin k)) (x : Fin (2 ^ k)) :
    wordOn (A ∪ B) x = wordOn A x ∪ wordOn B x :=
  Finset.image_union A B

lemma wordOn_congr {k : Nat} (A : Finset (Fin k)) {x y : Fin (2 ^ k)}
    (h : ∀ j ∈ A, Nat.testBit x.val j.val = Nat.testBit y.val j.val) :
    wordOn A x = wordOn A y := by
  unfold wordOn
  apply Finset.image_congr
  intro j hj
  apply Fin.ext
  simp only [lit, h j hj]

lemma exists_circuit_of_btree {k : Nat} (T : BTree k) (hT : T.valid) :
    ∃ C : Circuit, C.size = T.totalCost ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w < 2 * k + C.size, supp k C w = wordOn T.coords x := by
  induction T with
  | leaf j =>
    refine ⟨⟨[], 0⟩, rfl, (fun _ hg => nomatch hg), ?_⟩
    intro x
    refine ⟨(lit k x j).val, by simp [Circuit.size], ?_⟩
    rw [supp_input k ⟨[], 0⟩ (lit k x j).val (lit k x j).isLt]
    simp [BTree.coords, wordOn]
  | node l r ihl ihr =>
    rcases hT with ⟨hl_val, hr_val, _⟩
    rcases ihl hl_val with ⟨Cl, hCl_sz, hCl_or2, hCl_comp⟩
    rcases ihr hr_val with ⟨Cr, hCr_sz, hCr_or2, hCr_comp⟩
    let Cpre : Circuit := ⟨Cl.gates ++ Cr.gates.map (shiftGate (2 * k) Cl.size), 0⟩
    have hCpre_sz : Cpre.size = Cl.size + Cr.size := by
      simp [Cpre, Circuit.size]
    have hCpre_or2 : IsOr2 Cpre := isOr2_append hCl_or2 hCr_or2 (2 * k) Cl.size
    let wl : Fin (2 ^ k) → Nat := fun x => Classical.choose (hCl_comp x)
    have hwl_lt : ∀ x, wl x < 2 * k + Cl.size := fun x => (Classical.choose_spec (hCl_comp x)).1
    have hwl_supp : ∀ x, supp k Cpre (wl x) = wordOn l.coords x := by
      intro x
      rw [supp_append_left k Cl _ (wl x) (hwl_lt x)]
      exact (Classical.choose_spec (hCl_comp x)).2
    let wr : Fin (2 ^ k) → Nat := fun x => shiftWire (2 * k) Cl.size (Classical.choose (hCr_comp x))
    have hwr_lt : ∀ x, wr x < 2 * k + Cpre.size := by
      intro x
      have h := (Classical.choose_spec (hCr_comp x)).1
      dsimp only [wr, shiftWire]
      rw [hCpre_sz]
      split_ifs <;> omega
    have hwr_supp : ∀ x, supp k Cpre (wr x) = wordOn r.coords x := by
      intro x
      have h := (Classical.choose_spec (hCr_comp x)).1
      rw [supp_append_right k Cl Cr hCl_or2 hCr_or2 _ h]
      exact (Classical.choose_spec (hCr_comp x)).2
    set A := l.coords ∪ r.coords
    set a := A.card
    let eA : {j : Fin k // j ∈ A} ≃ Fin a :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
    let xOfMask : Fin (2 ^ a) → Fin (2 ^ k) := fun mask =>
      ofBits k (fun j => if h : j ∈ A then Nat.testBit mask.val (eA ⟨j, h⟩).val else false)
    let newGates : List Gate :=
      (List.finRange (2 ^ a)).map (fun mask => ⟨GateOp.or, [wl (xOfMask mask), wr (xOfMask mask)]⟩)
    let C : Circuit := ⟨Cpre.gates ++ newGates, 0⟩
    have hC_sz : C.size = BTree.totalCost (BTree.node l r) := by
      have h1 : C.size = Cpre.size + newGates.length := by
        simp only [C, Circuit.size, List.length_append]
      rw [h1, hCpre_sz, hCl_sz, hCr_sz]
      simp [newGates, BTree.totalCost, a, A]
    have hC_or2 : IsOr2 C := by
      intro g hg
      simp only [C, List.mem_append, newGates, List.mem_map] at hg
      rcases hg with hg1 | ⟨mask, _, rfl⟩
      · exact hCpre_or2 g hg1
      · exact ⟨rfl, by simp⟩
    refine ⟨C, hC_sz, hC_or2, ?_⟩
    intro x
    let mask : Fin (2 ^ a) := ofBits a (fun idx => Nat.testBit x.val (eA.symm idx).1.val)
    have hagree : ∀ j ∈ A, Nat.testBit (xOfMask mask).val j.val = Nat.testBit x.val j.val := by
      intro j hj
      dsimp only [xOfMask]
      rw [testBit_ofBits]
      simp only [hj, ↓reduceDIte]
      dsimp only [mask]
      rw [testBit_ofBits, eA.symm_apply_apply]
    have hpos : Cpre.size + mask.val < C.size := by
      simp only [C, Circuit.size, List.length_append, newGates, List.length_map,
        List.length_finRange]
      have := mask.isLt
      omega
    refine ⟨2 * k + (Cpre.size + mask.val), by omega, ?_⟩
    have hgate_C : (C.gates[Cpre.size + mask.val]).inputs =
        [wl (xOfMask mask), wr (xOfMask mask)] := by
      have hpos' : Cpre.gates.length + mask.val < (Cpre.gates ++ newGates).length := hpos
      have h1 : (Cpre.gates ++ newGates)[Cpre.gates.length + mask.val]'hpos' =
          ⟨GateOp.or, [wl (xOfMask mask), wr (xOfMask mask)]⟩ := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp [newGates]
      exact congrArg Gate.inputs h1
    have hwl_lt' : wl (xOfMask mask) < 2 * k + Cpre.size := by
      have := hwl_lt (xOfMask mask)
      rw [hCpre_sz]
      omega
    have hwr_lt' : wr (xOfMask mask) < 2 * k + Cpre.size := hwr_lt (xOfMask mask)
    have hsupp_gate : supp k C (2 * k + (Cpre.size + mask.val)) =
        supp k Cpre (wl (xOfMask mask)) ∪ supp k Cpre (wr (xOfMask mask)) := by
      ext i
      rw [mem_supp_gate_or k C hC_or2 (Cpre.size + mask.val) hpos i, hgate_C, Finset.mem_union]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hl_lt : wl (xOfMask mask) < 2 * k + (Cpre.size + mask.val) := by omega
      have hr_lt : wr (xOfMask mask) < 2 * k + (Cpre.size + mask.val) := by omega
      rw [supp_append_left k Cpre newGates (wl (xOfMask mask)) hwl_lt',
        supp_append_left k Cpre newGates (wr (xOfMask mask)) hwr_lt']
      simp [hl_lt, hr_lt]
    rw [hsupp_gate, hwl_supp, hwr_supp]
    have hl_eq : wordOn l.coords (xOfMask mask) = wordOn l.coords x :=
      wordOn_congr l.coords (fun j hj => hagree j (Finset.mem_union_left r.coords hj))
    have hr_eq : wordOn r.coords (xOfMask mask) = wordOn r.coords x :=
      wordOn_congr r.coords (fun j hj => hagree j (Finset.mem_union_right l.coords hj))
    rw [hl_eq, hr_eq, ← wordOn_union]
    rfl

lemma properCost_ge_of_min {k u : Nat} (hk : 2 ≤ k)
    (hmin : ∀ s, (∃ C : Circuit, C.size ≤ s ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x) → u ≤ s)
    (T : BTree k) (hT_val : T.valid) (hT_univ : T.coords = Finset.univ) :
    u - 2 ^ k ≤ T.properCost := by
  rcases exists_circuit_of_btree T hT_val with ⟨C, hC_sz, hC_or2, hC_comp⟩
  have hu_le : u ≤ T.totalCost := by
    apply hmin T.totalCost
    refine ⟨C, le_of_eq hC_sz, hC_or2, ?_⟩
    intro x
    rcases hC_comp x with ⟨w, _, hw⟩
    rw [hT_univ, wordOn_univ] at hw
    exact ⟨w, hw⟩
  cases T with
  | leaf j =>
    have hcard : ({j} : Finset (Fin k)).card = (Finset.univ : Finset (Fin k)).card :=
      congrArg Finset.card hT_univ
    simp at hcard
    omega
  | node l r =>
    have hcard : (l.coords ∪ r.coords).card = k := by
      have : (l.coords ∪ r.coords) = Finset.univ := hT_univ
      rw [this, Finset.card_univ, Fintype.card_fin]
    simp only [BTree.totalCost, BTree.properCost, hcard] at hu_le ⊢
    omega

inductive LTree (k s : Nat) where
  | leaf (j : Fin k) : LTree k s
  | node (p : Fin s) (left right : LTree k s) : LTree k s

def LTree.toBTree {k s : Nat} : LTree k s → BTree k
  | LTree.leaf j => BTree.leaf j
  | LTree.node _ l r => BTree.node l.toBTree r.toBTree

def LTree.coords {k s : Nat} (T : LTree k s) : Finset (Fin k) :=
  T.toBTree.coords

def LTree.validFor {k : Nat} (C : Circuit) (x : Fin (2 ^ k)) : Nat → LTree k C.size → Prop
  | w, LTree.leaf j => lit k x j ∈ supp k C w
  | w, LTree.node p l r =>
    2 * k + p.val ≤ w ∧
    supp k C (2 * k + p.val) ⊆ word k x ∧
    Disjoint l.coords r.coords ∧
    (∀ j ∈ l.coords ∪ r.coords, lit k x j ∈ supp k C (2 * k + p.val)) ∧
    ∃ w₁ < 2 * k + p.val, ∃ w₂ < 2 * k + p.val,
      l.validFor C x w₁ ∧ r.validFor C x w₂

lemma LTree.validFor_toBTree_valid {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size}, T.validFor C x w → T.toBTree.valid
  | _, LTree.leaf _, _ => trivial
  | _, LTree.node _ l r, ⟨_, _, hdisj, _, _, _, _, _, hl, hr⟩ =>
    ⟨LTree.validFor_toBTree_valid hl, LTree.validFor_toBTree_valid hr, hdisj⟩

def LTree.gateCost {k s : Nat} (p : Fin s) : LTree k s → Nat
  | LTree.leaf _ => 0
  | LTree.node q l r =>
    (if q = p then 2 ^ (l.coords ∪ r.coords).card else 0) + l.gateCost p + r.gateCost p

lemma LTree.sum_gateCost {k s : Nat} (T : LTree k s) :
    Finset.univ.sum (fun p : Fin s => T.gateCost p) = T.toBTree.totalCost := by
  induction T with
  | leaf j =>
    simp [LTree.gateCost, LTree.toBTree, BTree.totalCost]
  | node q l r ihl ihr =>
    simp only [LTree.gateCost, LTree.toBTree, BTree.totalCost, Finset.sum_add_distrib, ihl, ihr,
      LTree.coords]
    have hsingle : Finset.univ.sum (fun p : Fin s =>
        if q = p then 2 ^ (l.toBTree.coords ∪ r.toBTree.coords).card else 0) =
        2 ^ (l.toBTree.coords ∪ r.toBTree.coords).card := by
      simp
    rw [hsingle]
    omega

lemma LTree.gateCost_eq_zero_of_gt {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size} {p : Fin C.size},
      T.validFor C x w → w < 2 * k + p.val → T.gateCost p = 0
  | _, LTree.leaf _, _, _, _ => rfl
  | w, LTree.node q l r, p, ⟨hqw, _, _, _, w₁, hw₁, w₂, hw₂, hl, hr⟩, hwp => by
    have hne : q ≠ p := by
      intro h
      subst h
      omega
    have hl0 : l.gateCost p = 0 := LTree.gateCost_eq_zero_of_gt hl (by omega)
    have hr0 : r.gateCost p = 0 := LTree.gateCost_eq_zero_of_gt hr (by omega)
    simp [LTree.gateCost, hne, hl0, hr0]

lemma two_pow_add_le {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have h2b : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
  rw [pow_add]
  nlinarith

lemma LTree.coords_nonempty {k s : Nat} : ∀ T : LTree k s, T.coords.Nonempty
  | LTree.leaf j => ⟨j, Finset.mem_singleton_self j⟩
  | LTree.node _ l _ =>
    let ⟨j, hj⟩ := l.coords_nonempty
    ⟨j, Finset.mem_union_left _ hj⟩

lemma LTree.gateCost_bound {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} :
    ∀ {w : Nat} {T : LTree k C.size} (p : Fin C.size),
      T.validFor C x w → 0 < T.gateCost p →
        2 * k + p.val ≤ w ∧
        supp k C (2 * k + p.val) ⊆ word k x ∧
        1 ≤ (T.coords ∩ (supp k C (2 * k + p.val)).image coord).card ∧
        T.gateCost p ≤ 2 ^ (T.coords ∩ (supp k C (2 * k + p.val)).image coord).card
  | _, LTree.leaf _, _, _, hpos => by simp [LTree.gateCost] at hpos
  | w, LTree.node q l r, p, ⟨hqw, hqsub, hdisj, hqcov, w₁, hw₁, w₂, hw₂, hl, hr⟩, hpos => by
    by_cases hqp : q = p
    · subst hqp
      have hl0 : l.gateCost q = 0 := LTree.gateCost_eq_zero_of_gt hl hw₁
      have hr0 : r.gateCost q = 0 := LTree.gateCost_eq_zero_of_gt hr hw₂
      have hcost : (LTree.node q l r).gateCost q = 2 ^ (l.coords ∪ r.coords).card := by
        simp [LTree.gateCost, hl0, hr0]
      have hsub_coords : l.coords ∪ r.coords ⊆ (supp k C (2 * k + q.val)).image coord := by
        intro j hj
        rw [Finset.mem_image]
        exact ⟨lit k x j, hqcov j hj, coord_lit k x j⟩
      have hinter : (LTree.node q l r).coords ∩ (supp k C (2 * k + q.val)).image coord =
          l.coords ∪ r.coords := by
        change (l.coords ∪ r.coords) ∩ _ = l.coords ∪ r.coords
        exact Finset.inter_eq_left.mpr hsub_coords
      have hne : (l.coords ∪ r.coords).Nonempty := by
        rcases l.coords_nonempty with ⟨j, hj⟩
        exact ⟨j, Finset.mem_union_left _ hj⟩
      refine ⟨hqw, hqsub, ?_, ?_⟩
      · rw [hinter]
        exact Finset.Nonempty.card_pos hne
      · rw [hcost, hinter]
    · have hcost : (LTree.node q l r).gateCost p = l.gateCost p + r.gateCost p := by
        simp [LTree.gateCost, hqp]
      set U := (supp k C (2 * k + p.val)).image coord
      have hcard_inter :
          ((LTree.node q l r).coords ∩ U).card = (l.coords ∩ U).card + (r.coords ∩ U).card := by
        change ((l.coords ∪ r.coords) ∩ U).card = _
        rw [Finset.union_inter_distrib_right]
        apply Finset.card_union_of_disjoint
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
      by_cases hlpos : 0 < l.gateCost p <;> by_cases hrpos : 0 < r.gateCost p
      · rcases LTree.gateCost_bound p hl hlpos with ⟨hp1, hsub, hm1, hb1⟩
        rcases LTree.gateCost_bound p hr hrpos with ⟨_, _, hm2, hb2⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm1 (Nat.le_add_right _ _)
        · rw [hcost, hcard_inter]
          exact le_trans (Nat.add_le_add hb1 hb2) (two_pow_add_le hm1 hm2)
      · have hr0 : r.gateCost p = 0 := by omega
        rcases LTree.gateCost_bound p hl hlpos with ⟨hp1, hsub, hm1, hb1⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm1 (Nat.le_add_right _ _)
        · rw [hcost, hr0, Nat.add_zero, hcard_inter]
          exact le_trans hb1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
      · have hl0 : l.gateCost p = 0 := by omega
        rcases LTree.gateCost_bound p hr hrpos with ⟨hp2, hsub, hm2, hb2⟩
        refine ⟨by omega, hsub, ?_, ?_⟩
        · rw [hcard_inter]
          exact le_trans hm2 (Nat.le_add_left _ _)
        · rw [hcost, hl0, Nat.zero_add, hcard_inter]
          exact le_trans hb2 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      · omega

lemma LTree.validFor_mono {k : Nat} {C : Circuit} {x : Fin (2 ^ k)} {w₁ w₂ : Nat}
    {T : LTree k C.size} (h : T.validFor C x w₁) (hle : w₁ ≤ w₂)
    (hsub : supp k C w₁ ⊆ supp k C w₂) : T.validFor C x w₂ := by
  cases T with
  | leaf j => exact hsub h
  | node p l r =>
    rcases h with ⟨hpw, hpsub, hdisj, hcov, hrest⟩
    exact ⟨le_trans hpw hle, hpsub, hdisj, hcov, hrest⟩

lemma trace_ltree {k : Nat} {C : Circuit} (hC : IsOr2 C) (x : Fin (2 ^ k)) :
    ∀ (w : Nat) (A : Finset (Fin k)), A.Nonempty →
      supp k C w ⊆ word k x → (∀ j ∈ A, lit k x j ∈ supp k C w) →
      ∃ T : LTree k C.size, T.coords = A ∧ T.validFor C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro A hAne hsub hcov
    by_cases hcard1 : A.card ≤ 1
    · have hcard : A.card = 1 := le_antisymm hcard1 (Finset.Nonempty.card_pos hAne)
      rcases Finset.card_eq_one.mp hcard with ⟨j, rfl⟩
      refine ⟨LTree.leaf j, rfl, hcov j (Finset.mem_singleton_self j)⟩
    · have hcard2 : 2 ≤ A.card := by omega
      have hsupp_ge2 : 2 ≤ (supp k C w).card := by
        have himg : A.image (lit k x) ⊆ supp k C w := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
          exact hcov j hj
        have hlen := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ (lit_injective k x)] at hlen
        omega
      have hw_ge : 2 * k ≤ w := by
        by_contra hlt
        push Not at hlt
        rw [supp_input k C w hlt, Finset.card_singleton] at hsupp_ge2
        omega
      have hw_lt : w < 2 * k + C.size := by
        by_contra hge
        push Not at hge
        rw [supp_ge k C w hge, Finset.card_empty] at hsupp_ge2
        omega
      let p : Fin C.size := ⟨w - 2 * k, by omega⟩
      have hw_eq : w = 2 * k + p.val := by dsimp [p]; omega
      rw [hw_eq] at hsupp_ge2 hsub hcov
      rcases supp_gate_cases k C hC p.val p.isLt with hemp | ⟨v, hv, heq⟩ | ⟨v₁, hv₁, v₂, hv₂, heq⟩
      · rw [hemp, Finset.card_empty] at hsupp_ge2
        omega
      · have hsub_v : supp k C v ⊆ word k x := by rw [← heq]; exact hsub
        have hcov_v : ∀ j ∈ A, lit k x j ∈ supp k C v := by rw [← heq]; exact hcov
        rcases ih v (by omega) A hAne hsub_v hcov_v with ⟨T, hTA, hTval⟩
        refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by rw [hw_eq, heq])⟩
      · by_cases h1 : ∀ j ∈ A, lit k x j ∈ supp k C v₁
        · have hsub1 : supp k C v₁ ⊆ word k x :=
            fun i hi => hsub (by rw [heq]; exact Finset.mem_union_left _ hi)
          rcases ih v₁ (by omega) A hAne hsub1 h1 with ⟨T, hTA, hTval⟩
          refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by
            rw [hw_eq, heq]; exact Finset.subset_union_left)⟩
        · by_cases h2 : ∀ j ∈ A, lit k x j ∈ supp k C v₂
          · have hsub2 : supp k C v₂ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_right _ hi)
            rcases ih v₂ (by omega) A hAne hsub2 h2 with ⟨T, hTA, hTval⟩
            refine ⟨T, hTA, LTree.validFor_mono hTval (by omega) (by
              rw [hw_eq, heq]; exact Finset.subset_union_right)⟩
          · let A₁ := A.filter (fun j => lit k x j ∈ supp k C v₁)
            let A₂ := A.filter (fun j => lit k x j ∉ supp k C v₁)
            have hA₁_ne : A₁.Nonempty := by
              push Not at h2
              rcases h2 with ⟨j, hjA, hj2⟩
              have hjU : lit k x j ∈ supp k C v₁ ∪ supp k C v₂ := by rw [← heq]; exact hcov j hjA
              rcases Finset.mem_union.mp hjU with hj1 | hj2'
              · exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hj1⟩⟩
              · exact absurd hj2' hj2
            have hA₂_ne : A₂.Nonempty := by
              push Not at h1
              rcases h1 with ⟨j, hjA, hj1⟩
              exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hj1⟩⟩
            have hA_union : A₁ ∪ A₂ = A := by
              ext j
              simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
              by_cases hj : lit k x j ∈ supp k C v₁ <;> simp [hj]
            have hA_disj : Disjoint A₁ A₂ := by
              rw [Finset.disjoint_left]
              intro j h1' h2'
              exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2
            have hsub1 : supp k C v₁ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_left _ hi)
            have hsub2 : supp k C v₂ ⊆ word k x :=
              fun i hi => hsub (by rw [heq]; exact Finset.mem_union_right _ hi)
            have hcov1 : ∀ j ∈ A₁, lit k x j ∈ supp k C v₁ :=
              fun j hj => (Finset.mem_filter.mp hj).2
            have hcov2 : ∀ j ∈ A₂, lit k x j ∈ supp k C v₂ := by
              intro j hj
              rcases Finset.mem_filter.mp hj with ⟨hjA, hj1⟩
              have hjU : lit k x j ∈ supp k C v₁ ∪ supp k C v₂ := by rw [← heq]; exact hcov j hjA
              rcases Finset.mem_union.mp hjU with hj1' | hj2'
              · exact absurd hj1' hj1
              · exact hj2'
            rcases ih v₁ (by omega) A₁ hA₁_ne hsub1 hcov1 with ⟨T₁, hT₁A, hT₁val⟩
            rcases ih v₂ (by omega) A₂ hA₂_ne hsub2 hcov2 with ⟨T₂, hT₂A, hT₂val⟩
            refine ⟨LTree.node p T₁ T₂, ?_, ?_⟩
            · change T₁.coords ∪ T₂.coords = A
              rw [hT₁A, hT₂A, hA_union]
            · refine ⟨by omega, hsub, ?_, ?_, v₁, hv₁, v₂, hv₂, hT₁val, hT₂val⟩
              · rw [hT₁A, hT₂A]; exact hA_disj
              · intro j hj
                rw [hT₁A, hT₂A, hA_union] at hj
                exact hcov j hj

lemma lower_bound {k t u : Nat} (hk : 2 ≤ k) (hmin : ∀ s, (∃ C : Circuit, C.size ≤ s ∧ IsOr2 C ∧
      ∀ x : Fin (2 ^ k), ∃ w : Nat, supp k C w = word k x) → u ≤ s)
    (hu_le : u ≤ 2 ^ k + 2 ^ t)
    (S : Finset (Fin (2 ^ k))) (m : Nat) (sample : Fin m → Fin (2 ^ k)) (hm : 0 < m)
    (hsample_S : ∀ i, sample i ∈ S)
    (hunif : ∀ (J : Finset (Fin k)) (x : Fin (2 ^ k)), J.card ≤ t →
      2 ^ J.card * (Finset.univ.filter (fun i : Fin m =>
        ∀ j ∈ J, Nat.testBit (sample i).val j.val = Nat.testBit x.val j.val)).card = m)
    {C : Circuit} (hC_or2 : IsOr2 C)
    (hC_S : ∀ x ∈ S, ∃ w : Nat, supp k C w = word k x) :
    S.card + (u - 2 ^ k) ≤ C.size := by
  have hex_out : ∀ x ∈ S, ∃ p : Nat, p < C.size ∧ supp k C (2 * k + p) = word k x := by
    intro x hxS
    rcases hC_S x hxS with ⟨w, hw⟩
    have hb := wire_of_supp_eq_word hk hw
    exact ⟨w - 2 * k, by omega, by simpa [Nat.add_sub_cancel' hb.1] using hw⟩
  let outVal : ∀ x : Fin (2 ^ k), x ∈ S → Nat :=
    fun x hx => Nat.find (hex_out x hx)
  have hout_lt : ∀ x (hx : x ∈ S), outVal x hx < C.size :=
    fun x hx => (Nat.find_spec (hex_out x hx)).1
  have hout_supp : ∀ x (hx : x ∈ S), supp k C (2 * k + outVal x hx) = word k x :=
    fun x hx => (Nat.find_spec (hex_out x hx)).2
  have hout_min : ∀ x (hx : x ∈ S) (p : Nat), p < outVal x hx → supp k C (2 * k + p) ≠ word k x := by
    intro x hx p hp heq
    exact Nat.find_min (hex_out x hx) hp ⟨lt_trans hp (hout_lt x hx), heq⟩
  let outFin : ∀ x : {x : Fin (2 ^ k) // x ∈ S}, Fin C.size :=
    fun x => ⟨outVal x.1 x.2, hout_lt x.1 x.2⟩
  have hout_inj : Function.Injective outFin := by
    intro x y h
    apply Subtype.ext
    apply word_injective k
    have hv : outVal x.1 x.2 = outVal y.1 y.2 := congrArg Fin.val h
    rw [← hout_supp x.1 x.2, ← hout_supp y.1 y.2, hv]
  let OutSet : Finset (Fin C.size) := Finset.univ.image outFin
  have hOut_card : OutSet.card = S.card := by
    rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, Fintype.card_coe]
  let Helpers : Finset (Fin C.size) := Finset.univ \ OutSet
  have hdisj_OH : Disjoint OutSet Helpers := Finset.disjoint_sdiff
  have hunion_OH : OutSet ∪ Helpers = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hC_split : S.card + Helpers.card = C.size := by
    rw [← hOut_card, ← Finset.card_union_of_disjoint hdisj_OH, hunion_OH, Finset.card_univ,
      Fintype.card_fin]
  have hcharge_ex : ∀ x (hx : x ∈ S), ∃ ch : Fin C.size → Nat,
      u - 2 ^ k ≤ Helpers.sum ch ∧
      ∀ p ∈ Helpers, 0 < ch p →
        supp k C (2 * k + p.val) ⊆ word k x ∧
        ch p ≤ 2 ^ min (supp k C (2 * k + p.val)).card t := by
    intro x hxS
    have hcov : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        lit k x j ∈ supp k C (2 * k + outVal x hxS) := by
      intro j _
      rw [hout_supp x hxS]
      exact lit_mem_word k x j
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases trace_ltree hC_or2 x (2 * k + outVal x hxS) Finset.univ huniv_ne
      (by rw [hout_supp x hxS]) hcov with ⟨T, hT_univ, hT_val⟩
    have hproper_ge : u - 2 ^ k ≤ T.toBTree.properCost :=
      properCost_ge_of_min hk hmin T.toBTree (LTree.validFor_toBTree_valid hT_val) hT_univ
    cases T with
    | leaf j =>
      have hc : ({j} : Finset (Fin k)).card = (Finset.univ : Finset (Fin k)).card :=
        congrArg Finset.card hT_univ
      simp at hc
      omega
    | node p_root L R =>
      rcases hT_val with ⟨hproot_le, hproot_sub, hLR_disj, hproot_cov, w₁, hw₁, w₂, hw₂, hL_val, hR_val⟩
      have hproot_eq : p_root.val = outVal x hxS := by
        have hsupp_eq : supp k C (2 * k + p_root.val) = word k x := by
          apply Finset.Subset.antisymm hproot_sub
          intro i hi
          rw [mem_word_iff_eq_lit] at hi
          rw [hi]
          apply hproot_cov (coord i)
          have : L.coords ∪ R.coords = Finset.univ := hT_univ
          rw [this]
          exact Finset.mem_univ _
        by_contra hne
        have hlt : p_root.val < outVal x hxS := by omega
        exact hout_min x hxS p_root.val hlt hsupp_eq
      let rawCh : Fin C.size → Nat := fun p => L.gateCost p + R.gateCost p
      have hraw_prop : ∀ p : Fin C.size, 0 < rawCh p →
          p ∈ Helpers ∧
          supp k C (2 * k + p.val) ⊆ word k x ∧
          rawCh p ≤ 2 ^ (supp k C (2 * k + p.val)).card := by
        intro p hpos
        have hbound_LR : 2 * k + p.val < 2 * k + outVal x hxS ∧
            supp k C (2 * k + p.val) ⊆ word k x ∧
            rawCh p ≤ 2 ^ (supp k C (2 * k + p.val)).card := by
          set U := (supp k C (2 * k + p.val)).image coord
          have hcard_disj :
              (L.coords ∩ U).card + (R.coords ∩ U).card ≤ U.card := by
            rw [← Finset.card_union_of_disjoint
              (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hLR_disj)]
            exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          by_cases hLp : 0 < L.gateCost p <;> by_cases hRp : 0 < R.gateCost p
          · rcases LTree.gateCost_bound p hL_val hLp with ⟨hp1, hsub, hm1, hb1⟩
            rcases LTree.gateCost_bound p hR_val hRp with ⟨_, _, hm2, hb2⟩
            have hUcard : U.card = (supp k C (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = L.gateCost p + R.gateCost p := rfl
              _ ≤ 2 ^ (L.coords ∩ U).card + 2 ^ (R.coords ∩ U).card := Nat.add_le_add hb1 hb2
              _ ≤ 2 ^ ((L.coords ∩ U).card + (R.coords ∩ U).card) := two_pow_add_le hm1 hm2
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) hcard_disj
              _ = 2 ^ (supp k C (2 * k + p.val)).card := by rw [hUcard]
          · have hR0 : R.gateCost p = 0 := by omega
            rcases LTree.gateCost_bound p hL_val hLp with ⟨hp1, hsub, _, hb1⟩
            have hUcard : U.card = (supp k C (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = L.gateCost p := by simp [rawCh, hR0]
              _ ≤ 2 ^ (L.coords ∩ U).card := hb1
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 2 ^ (supp k C (2 * k + p.val)).card := by rw [hUcard]
          · have hL0 : L.gateCost p = 0 := by omega
            rcases LTree.gateCost_bound p hR_val hRp with ⟨hp2, hsub, _, hb2⟩
            have hUcard : U.card = (supp k C (2 * k + p.val)).card :=
              card_image_coord_of_subset_word hsub
            refine ⟨by omega, hsub, ?_⟩
            calc rawCh p = R.gateCost p := by simp [rawCh, hL0]
              _ ≤ 2 ^ (R.coords ∩ U).card := hb2
              _ ≤ 2 ^ U.card := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 2 ^ (supp k C (2 * k + p.val)).card := by rw [hUcard]
          · exfalso; dsimp only [rawCh] at hpos; omega
        rcases hbound_LR with ⟨hp_lt, hpsub, hple⟩
        have hp_help : p ∈ Helpers := by
          simp only [Helpers, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hp_out
          simp only [OutSet, Finset.mem_image, Finset.mem_univ, true_and] at hp_out
          rcases hp_out with ⟨⟨y, hyS⟩, hy_eq⟩
          have hy_val : outVal y hyS = p.val := congrArg Fin.val hy_eq
          have hsub_y : word k y ⊆ word k x := by
            rw [← hout_supp y hyS, hy_val]
            exact hpsub
          have hyx : y = x := word_subset_eq hsub_y
          subst hyx
          have : outVal y hyS = outVal y hxS := rfl
          omega
        exact ⟨hp_help, hpsub, hple⟩
      by_cases hbig : ∃ p : Fin C.size, 0 < rawCh p ∧ t ≤ (supp k C (2 * k + p.val)).card
      · rcases hbig with ⟨p₀, hp₀_pos, hp₀_big⟩
        rcases hraw_prop p₀ hp₀_pos with ⟨hp₀_help, hp₀_sub, _⟩
        refine ⟨fun p => if p = p₀ then 2 ^ t else 0, ?_, ?_⟩
        · rw [Finset.sum_ite_eq']
          simp only [hp₀_help, ↓reduceIte]
          exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hu_le)
        · intro p _ hch
          by_cases hpp₀ : p = p₀
          · subst hpp₀
            simp only [↓reduceIte, Nat.min_eq_right hp₀_big]
            exact ⟨hp₀_sub, le_refl _⟩
          · simp [hpp₀] at hch
      · push Not at hbig
        refine ⟨rawCh, ?_, ?_⟩
        · have hsum_all : Helpers.sum rawCh = Finset.univ.sum rawCh := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro p _ hp_not
            by_contra hne
            exact hp_not (hraw_prop p (Nat.pos_of_ne_zero hne)).1
          rw [hsum_all]
          have hsum_LR : Finset.univ.sum rawCh = (LTree.node p_root L R).toBTree.properCost := by
            simp only [rawCh, Finset.sum_add_distrib, LTree.sum_gateCost, LTree.toBTree,
              BTree.properCost]
          rw [hsum_LR]
          exact hproper_ge
        · intro p _ hpos
          rcases hraw_prop p hpos with ⟨_, hpsub, hple⟩
          have hlt : (supp k C (2 * k + p.val)).card < t := hbig p hpos
          rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
          exact ⟨hpsub, hple⟩
  let ch : Fin m → Fin C.size → Nat :=
    fun i => Classical.choose (hcharge_ex (sample i) (hsample_S i))
  have hch_sum : ∀ i : Fin m, u - 2 ^ k ≤ Helpers.sum (ch i) :=
    fun i => (Classical.choose_spec (hcharge_ex (sample i) (hsample_S i))).1
  have hch_pt : ∀ (i : Fin m) (p : Fin C.size), p ∈ Helpers → 0 < ch i p →
      supp k C (2 * k + p.val) ⊆ word k (sample i) ∧
      ch i p ≤ 2 ^ min (supp k C (2 * k + p.val)).card t :=
    fun i p hp hpos => (Classical.choose_spec (hcharge_ex (sample i) (hsample_S i))).2 p hp hpos
  have hcol_bound : ∀ p ∈ Helpers, Finset.univ.sum (fun i : Fin m => ch i p) ≤ m := by
    intro p hp
    let Act := Finset.univ.filter (fun i : Fin m => 0 < ch i p)
    by_cases hAct : Act.Nonempty
    · rcases hAct with ⟨i₀, hi₀⟩
      have hi₀_pos : 0 < ch i₀ p := (Finset.mem_filter.mp hi₀).2
      have hsub0 : supp k C (2 * k + p.val) ⊆ word k (sample i₀) :=
        (hch_pt i₀ p hp hi₀_pos).1
      set s := (supp k C (2 * k + p.val)).card
      set r := min s t
      have hr_le_card : r ≤ ((supp k C (2 * k + p.val)).image coord).card := by
        rw [card_image_coord_of_subset_word hsub0]
        exact Nat.min_le_left s t
      rcases Finset.exists_subset_card_eq hr_le_card with ⟨J, hJ_sub, hJ_card⟩
      have hAct_sub : Act ⊆ Finset.univ.filter (fun i : Fin m =>
          ∀ j ∈ J, Nat.testBit (sample i).val j.val = Nat.testBit (sample i₀).val j.val) := by
        intro i hi
        have hi_pos : 0 < ch i p := (Finset.mem_filter.mp hi).2
        have hsub_i : supp k C (2 * k + p.val) ⊆ word k (sample i) :=
          (hch_pt i p hp hi_pos).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hjJ
        exact testBit_eq_of_subset_word hsub0 hsub_i j (hJ_sub hjJ)
      have hAct_card : 2 ^ r * Act.card ≤ m := by
        have hun := hunif J (sample i₀) (by rw [hJ_card]; exact Nat.min_le_right s t)
        rw [hJ_card] at hun
        calc 2 ^ r * Act.card
            ≤ 2 ^ r * (Finset.univ.filter (fun i : Fin m =>
                ∀ j ∈ J, Nat.testBit (sample i).val j.val = Nat.testBit (sample i₀).val j.val)).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hAct_sub)
          _ = m := hun
      have hsum_act : Finset.univ.sum (fun i : Fin m => ch i p) = Act.sum (fun i => ch i p) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi_not
        simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
        omega
      calc Finset.univ.sum (fun i : Fin m => ch i p)
          = Act.sum (fun i => ch i p) := hsum_act
        _ ≤ Act.sum (fun _ => 2 ^ r) := by
            apply Finset.sum_le_sum
            intro i hi
            exact (hch_pt i p hp (Finset.mem_filter.mp hi).2).2
        _ = Act.card * 2 ^ r := by simp
        _ = 2 ^ r * Act.card := by ring
        _ ≤ m := hAct_card
    · have hall0 : ∀ i : Fin m, ch i p = 0 := by
        intro i
        by_contra hne
        exact hAct ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩⟩
      simp [hall0]
  have hdouble : m * (u - 2 ^ k) ≤ Helpers.card * m := by
    calc m * (u - 2 ^ k)
        = Finset.univ.sum (fun _ : Fin m => u - 2 ^ k) := by simp
      _ ≤ Finset.univ.sum (fun i : Fin m => Helpers.sum (ch i)) :=
          Finset.sum_le_sum (fun i _ => hch_sum i)
      _ = Helpers.sum (fun p => Finset.univ.sum (fun i : Fin m => ch i p)) :=
          Finset.sum_comm
      _ ≤ Helpers.sum (fun _ => m) := Finset.sum_le_sum hcol_bound
      _ = Helpers.card * m := by simp
  have hhelp_ge : u - 2 ^ k ≤ Helpers.card := by
    have : (u - 2 ^ k) * m ≤ Helpers.card * m := by linarith
    exact Nat.le_of_mul_le_mul_right this hm
  omega

end

end PEqualNP.Outside.L_lib_1743_aux

theorem PEqualNP.Outside.L_lib_1743 :
let dec := fun (r budget : ℕ) =>
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ budget ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin (2 ^ r), ∃ w : ℕ, ∀ i : Fin (2 * r),
      (C.wires (List.ofFn (fun h : Fin (2 * r) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))
∀ k t u : Nat, 2 ≤ k → t < k → dec k u → (∀ s, dec k s → u ≤ s) →
  u ≤ 2^k + 2^t →
  ∀ (S : Finset (Fin (2^k))) (m : Nat) (sample : Fin m → Fin (2^k)), 0 < m →
  (∀ i, sample i ∈ S) →
  (∀ (J : Finset (Fin k)) (x : Fin (2^k)), J.card ≤ t →
    2^J.card * (Finset.univ.filter (fun i : Fin m =>
      ∀ j ∈ J, Nat.testBit (sample i).val j.val = Nat.testBit x.val j.val)).card = m) →
  ∀ d : Nat, (∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ d ∧
    (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length ≤ 2) ∧
    ∀ x ∈ S, ∃ w : Nat, ∀ i : Fin (2*k),
      (C.wires (List.ofFn (fun h : Fin (2*k) => decide (h = i)))).getD w false =
        (Nat.testBit x.val (i.val / 2) == decide (i.val % 2 = 1))) ↔
    S.card + (u - 2^k) ≤ d := by
  intro dec k t u hk _ht hdec hmin hu S m sample hm hsample hunif d
  have hdec_iff : ∀ s, dec k s ↔
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, C.size ≤ s ∧
        PEqualNP.Outside.L_lib_1743_aux.IsOr2 C ∧
        ∀ x : Fin (2 ^ k), ∃ w : Nat, PEqualNP.Outside.L_lib_1743_aux.supp k C w =
          PEqualNP.Outside.L_lib_1743_aux.word k x := by
    intro s
    dsimp only [dec]
    constructor
    · rintro ⟨C, hsz, hor, hcomp⟩
      refine ⟨C, hsz, hor, fun x => ?_⟩
      rcases hcomp x with ⟨w, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_1743_aux.supp_eq_word_iff k C w x).mpr hw⟩
    · rintro ⟨C, hsz, hor, hcomp⟩
      refine ⟨C, hsz, hor, fun x => ?_⟩
      rcases hcomp x with ⟨w, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_1743_aux.supp_eq_word_iff k C w x).mp hw⟩
  constructor
  · rintro ⟨C, hsz, hor, hcomp⟩
    have hcomp' : ∀ x ∈ S, ∃ w : Nat,
        PEqualNP.Outside.L_lib_1743_aux.supp k C w = PEqualNP.Outside.L_lib_1743_aux.word k x := by
      intro x hx
      rcases hcomp x hx with ⟨w, hw⟩
      exact ⟨w, (PEqualNP.Outside.L_lib_1743_aux.supp_eq_word_iff k C w x).mpr hw⟩
    have hlow := PEqualNP.Outside.L_lib_1743_aux.lower_bound hk
      (fun s hs => hmin s ((hdec_iff s).mpr hs)) hu S m sample hm hsample hunif hor hcomp'
    exact le_trans hlow hsz
  · intro hd
    rcases PEqualNP.Outside.L_lib_1743_aux.upper_bound hk ((hdec_iff u).mp hdec) S hd with
      ⟨C, hsz, hor, hcomp⟩
    refine ⟨C, hsz, hor, fun x hx => ?_⟩
    rcases hcomp x hx with ⟨w, hw⟩
    exact ⟨w, (PEqualNP.Outside.L_lib_1743_aux.supp_eq_word_iff k C w x).mp hw⟩
