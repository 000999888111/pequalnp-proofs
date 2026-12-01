import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117515

open PEqualNP.CircuitLowerBounds

def edges : List ℕ := [0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7]

def targetFn (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def witnessGates : List Gate :=
  [ ⟨.or, [0, 1]⟩
  , ⟨.or, [8, 2]⟩
  , ⟨.or, [9, 3]⟩
  , ⟨.and, [6, 10]⟩
  , ⟨.or, [4, 5]⟩
  , ⟨.or, [12, 6]⟩
  , ⟨.or, [9, 13]⟩
  , ⟨.and, [7, 14]⟩
  , ⟨.or, [11, 15]⟩
  ]

lemma witness_valid :
    ∀ g ∈ witnessGates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

def bitsToFn (m : Fin 256) : Fin 8 → Bool :=
  fun i => (m.val >>> i.val) % 2 == 1

def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 256 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0) + (if b7 then 128 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide⟩

def fnToBits (x : Fin 8 → Bool) : Fin 256 :=
  pack8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma bitsToFn_pack8 :
    ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8),
      bitsToFn (pack8 b0 b1 b2 b3 b4 b5 b6 b7) i =
        match i.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  decide +kernel

lemma bitsToFn_fnToBits (x : Fin 8 → Bool) : bitsToFn (fnToBits x) = x := by
  funext i
  rw [fnToBits, bitsToFn_pack8]
  fin_cases i <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma witness_eval_bits :
    ∀ m : Fin 256, Circuit.eval ⟨witnessGates, 16⟩ (List.ofFn (bitsToFn m)) = targetFn (bitsToFn m) := by
  decide +kernel

lemma witness_eval (x : Fin 8 → Bool) :
    Circuit.eval ⟨witnessGates, 16⟩ (List.ofFn x) = targetFn x := by
  have h := witness_eval_bits (fnToBits x)
  rwa [bitsToFn_fnToBits] at h

def wiresPrefix (gates : List Gate) (k : ℕ) (x : List Bool) : List Bool :=
  (gates.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresPrefix_length (gates : List Gate) (k : ℕ) (x : List Bool) :
    (wiresPrefix gates k x).length = x.length + min k gates.length := by
  unfold wiresPrefix
  have h : ∀ (gs : List Gate) (init : List Bool),
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init).length =
      init.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro init; simp
    | cons g gs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  rw [h, List.length_take]

lemma wiresPrefix_full (gates : List Gate) (o : ℕ) (x : List Bool) :
    wiresPrefix gates gates.length x = Circuit.wires ⟨gates, o⟩ x := by
  simp [wiresPrefix, Circuit.wires]

lemma wiresPrefix_succ (gates : List Gate) (k : ℕ) (hk : k < gates.length) (x : List Bool) :
    wiresPrefix gates (k + 1) x =
      wiresPrefix gates k x ++
        [(gates[k]).op.eval ((gates[k]).inputs.map fun i => (wiresPrefix gates k x).getD i false)] := by
  unfold wiresPrefix
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma wiresPrefix_getD_lt (gates : List Gate) (k : ℕ) (x : List Bool) (w : ℕ)
    (hw : w < x.length + min k gates.length) :
    (wiresPrefix gates k x).getD w false = (wiresPrefix gates gates.length x).getD w false := by
  have hstep : ∀ m, k ≤ m → m ≤ gates.length →
      (wiresPrefix gates k x).getD w false = (wiresPrefix gates m x).getD w false := by
    intro m hkm hm
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ m ih =>
      by_cases hkeq : k = m + 1
      · subst hkeq; rfl
      · have hkm' : k ≤ m := by omega
        have hm' : m < gates.length := by omega
        rw [ih hkm' (by omega), wiresPrefix_succ gates m hm' x]
        have hlen : w < (wiresPrefix gates m x).length := by
          rw [wiresPrefix_length]; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
  by_cases hkg : k ≤ gates.length
  · exact hstep gates.length hkg le_rfl
  · have htake : gates.take k = gates.take gates.length := by
      rw [List.take_of_length_le (by omega), List.take_length]
    simp [wiresPrefix, htake]

def wireVal (gates : List Gate) (x : Fin 8 → Bool) (w : ℕ) : Bool :=
  (wiresPrefix gates gates.length (List.ofFn x)).getD w false

lemma wireVal_input (gates : List Gate) (x : Fin 8 → Bool) (w : ℕ) (hw : w < 8) :
    wireVal gates x w = x ⟨w, hw⟩ := by
  unfold wireVal
  have h0 := wiresPrefix_getD_lt gates 0 (List.ofFn x) w (by simp [hw])
  rw [← h0]
  simp only [wiresPrefix, List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hw, ↓reduceDIte, Option.getD_some]

lemma wireVal_gate (gates : List Gate) (x : Fin 8 → Bool) (k : ℕ) (hk : k < gates.length) :
    wireVal gates x (8 + k) =
      (gates[k]).op.eval ((gates[k]).inputs.map fun i =>
        if i < 8 + k then wireVal gates x i else false) := by
  unfold wireVal
  have h1 := wiresPrefix_getD_lt gates (k + 1) (List.ofFn x) (8 + k) (by simp; omega)
  rw [← h1, wiresPrefix_succ gates k hk (List.ofFn x)]
  have hlen : (wiresPrefix gates k (List.ofFn x)).length = 8 + k := by
    rw [wiresPrefix_length]; simp; omega
  have hget : (wiresPrefix gates k (List.ofFn x) ++
      [(gates[k]).op.eval ((gates[k]).inputs.map fun i => (wiresPrefix gates k (List.ofFn x)).getD i false)]).getD (8 + k) false =
      (gates[k]).op.eval ((gates[k]).inputs.map fun i => (wiresPrefix gates k (List.ofFn x)).getD i false) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
    rfl
  rw [hget]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < 8 + k
  · simp only [hi, ↓reduceIte]
    exact wiresPrefix_getD_lt gates k (List.ofFn x) i (by simp; omega)
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
    rfl

lemma wireVal_ge (gates : List Gate) (x : Fin 8 → Bool) (w : ℕ) (hw : 8 + gates.length ≤ w) :
    wireVal gates x w = false := by
  unfold wireVal
  have hlen : (wiresPrefix gates gates.length (List.ofFn x)).length = 8 + gates.length := by
    rw [wiresPrefix_length]; simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
  rfl

def effInputs (gates : List Gate) (k : ℕ) : List ℕ :=
  match gates[k]? with
  | none => []
  | some g =>
    match g.op with
    | .not =>
      match g.inputs with
      | [] => []
      | u :: _ => if u < 8 + k then [u] else []
    | _ => g.inputs.filter (fun u => u < 8 + k)

lemma effInputs_lt (gates : List Gate) (k u : ℕ) (hu : u ∈ effInputs gates k) : u < 8 + k := by
  unfold effInputs at hu
  cases hg : gates[k]? with
  | none => simp [hg] at hu
  | some g =>
    simp only [hg] at hu
    cases hop : g.op <;> simp only [hop] at hu
    · simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
    · simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
    · cases hin : g.inputs with
      | nil => simp [hin] at hu
      | cons a rest =>
        simp only [hin] at hu
        split_ifs at hu with hlt
        · simp at hu; subst hu; exact hlt
        · simp at hu
    · simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2
    · simp only [List.mem_filter, decide_eq_true_eq] at hu; exact hu.2

lemma effInputs_card_le_one_not (gates : List Gate) (k : ℕ) (hk : k < gates.length)
    (hnot : (gates[k]).op = .not) :
    (effInputs gates k).toFinset.card ≤ 1 := by
  simp only [effInputs, List.getElem?_eq_getElem hk, hnot]
  cases hin : (gates[k]).inputs with
  | nil => simp
  | cons a rest =>
    dsimp only
    split_ifs <;> simp

lemma effInputs_card_le_two (gates : List Gate) (k : ℕ) (hk : k < gates.length)
    (hfan : (gates[k]).inputs.length ≤ 2) :
    (effInputs gates k).toFinset.card ≤ 2 := by
  simp only [effInputs, List.getElem?_eq_getElem hk]
  cases hop : (gates[k]).op
  · calc ((gates[k]).inputs.filter (fun u => u < 8 + k)).toFinset.card
        ≤ ((gates[k]).inputs.filter (fun u => u < 8 + k)).length := List.toFinset_card_le _
      _ ≤ (gates[k]).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hfan
  · calc ((gates[k]).inputs.filter (fun u => u < 8 + k)).toFinset.card
        ≤ ((gates[k]).inputs.filter (fun u => u < 8 + k)).length := List.toFinset_card_le _
      _ ≤ (gates[k]).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hfan
  · cases (gates[k]).inputs with
    | nil => simp
    | cons a rest =>
      dsimp only
      split_ifs <;> simp
  · calc ((gates[k]).inputs.filter (fun u => u < 8 + k)).toFinset.card
        ≤ ((gates[k]).inputs.filter (fun u => u < 8 + k)).length := List.toFinset_card_le _
      _ ≤ (gates[k]).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hfan
  · calc ((gates[k]).inputs.filter (fun u => u < 8 + k)).toFinset.card
        ≤ ((gates[k]).inputs.filter (fun u => u < 8 + k)).length := List.toFinset_card_le _
      _ ≤ (gates[k]).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hfan

lemma wireVal_gate_congr (gates : List Gate) (x y : Fin 8 → Bool) (k : ℕ) (hk : k < gates.length)
    (hagree : ∀ u ∈ effInputs gates k, wireVal gates x u = wireVal gates y u) :
    wireVal gates x (8 + k) = wireVal gates y (8 + k) := by
  rw [wireVal_gate gates x k hk, wireVal_gate gates y k hk]
  cases hop : (gates[k]).op
  · congr 1
    apply List.map_congr_left
    intro u hu
    split_ifs with hlt
    · apply hagree
      simp [effInputs, List.getElem?_eq_getElem hk, hop, hu, hlt]
    · rfl
  · congr 1
    apply List.map_congr_left
    intro u hu
    split_ifs with hlt
    · apply hagree
      simp [effInputs, List.getElem?_eq_getElem hk, hop, hu, hlt]
    · rfl
  · simp only [GateOp.eval]
    cases hin : (gates[k]).inputs with
    | nil => rfl
    | cons a rest =>
      simp only [List.map_cons, List.headD_cons]
      split_ifs with hlt
      · congr 1
        apply hagree
        simp [effInputs, List.getElem?_eq_getElem hk, hop, hin, hlt]
      · rfl
  · congr 1
    apply List.map_congr_left
    intro u hu
    split_ifs with hlt
    · apply hagree
      simp [effInputs, List.getElem?_eq_getElem hk, hop, hu, hlt]
    · rfl
  · congr 1
    apply List.map_congr_left
    intro u hu
    split_ifs with hlt
    · apply hagree
      simp [effInputs, List.getElem?_eq_getElem hk, hop, hu, hlt]
    · rfl

def expand (gates : List Gate) : ℕ → Finset ℕ → Finset ℕ
  | 0, W => W
  | k + 1, W =>
    if 8 + k ∈ W then
      expand gates k ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
    else
      expand gates k W

lemma expand_union (gates : List Gate) (k : ℕ) (A B : Finset ℕ) :
    expand gates k (A ∪ B) = expand gates k A ∪ expand gates k B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih =>
    simp only [expand]
    by_cases hA : 8 + k ∈ A <;> by_cases hB : 8 + k ∈ B
    · have hAB : 8 + k ∈ A ∪ B := Finset.mem_union_left B hA
      simp only [hA, hB, hAB, ↓reduceIte]
      rw [← ih]
      congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
      tauto
    · have hAB : 8 + k ∈ A ∪ B := Finset.mem_union_left B hA
      simp only [hA, hB, hAB, ↓reduceIte]
      rw [← ih]
      congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
      constructor
      · rintro (⟨hne, hu | hu⟩ | hu)
        · exact Or.inl (Or.inl ⟨hne, hu⟩)
        · exact Or.inr hu
        · exact Or.inl (Or.inr hu)
      · rintro ((⟨hne, hu⟩ | hu) | hu)
        · exact Or.inl ⟨hne, Or.inl hu⟩
        · exact Or.inr hu
        · refine Or.inl ⟨?_, Or.inr hu⟩
          rintro rfl; exact hB hu
    · have hAB : 8 + k ∈ A ∪ B := Finset.mem_union_right A hB
      simp only [hA, hB, hAB, ↓reduceIte]
      rw [← ih]
      congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
      constructor
      · rintro (⟨hne, hu | hu⟩ | hu)
        · exact Or.inl hu
        · exact Or.inr (Or.inl ⟨hne, hu⟩)
        · exact Or.inr (Or.inr hu)
      · rintro (hu | (⟨hne, hu⟩ | hu))
        · refine Or.inl ⟨?_, Or.inl hu⟩
          rintro rfl; exact hA hu
        · exact Or.inl ⟨hne, Or.inr hu⟩
        · exact Or.inr hu
    · have hAB : 8 + k ∉ A ∪ B := by simp [hA, hB]
      simp only [hA, hB, hAB, ↓reduceIte]
      exact ih A B

lemma expand_lt (gates : List Gate) (k : ℕ) (W : Finset ℕ) (hW : ∀ w ∈ W, w < 8 + k) :
    ∀ u ∈ expand gates k W, u < 8 := by
  induction k generalizing W with
  | zero => exact hW
  | succ k ih =>
    simp only [expand]
    split_ifs with hmem
    · apply ih
      intro u hu
      simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
      rcases hu with ⟨hne, hu⟩ | hu
      · have := hW u hu; omega
      · exact effInputs_lt gates k u hu
    · apply ih
      intro u hu
      have := hW u hu
      have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
      omega

lemma expand_agree (gates : List Gate) (k : ℕ) (hk : k ≤ gates.length)
    (x y : Fin 8 → Bool) (W : Finset ℕ) (hW : ∀ w ∈ W, w < 8 + k)
    (hxy : ∀ i : Fin 8, i.val ∈ expand gates k W → x i = y i) :
    ∀ w ∈ W, wireVal gates x w = wireVal gates y w := by
  induction k generalizing W with
  | zero =>
    intro w hw
    have hlt : w < 8 := hW w hw
    rw [wireVal_input gates x w hlt, wireVal_input gates y w hlt]
    exact hxy ⟨w, hlt⟩ hw
  | succ k ih =>
    simp only [expand] at hxy
    by_cases hmem : 8 + k ∈ W
    · simp only [hmem, ↓reduceIte] at hxy
      have hW' : ∀ u ∈ (W.erase (8 + k)) ∪ (effInputs gates k).toFinset, u < 8 + k := by
        intro u hu
        simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
        rcases hu with ⟨hne, hu⟩ | hu
        · have := hW u hu; omega
        · exact effInputs_lt gates k u hu
      have hprev := ih (by omega) _ hW' hxy
      intro w hw
      by_cases hwk : w = 8 + k
      · subst hwk
        apply wireVal_gate_congr gates x y k (by omega)
        intro u hu
        exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr hu))
      · exact hprev w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwk, hw⟩))
    · simp only [hmem, ↓reduceIte] at hxy
      have hW' : ∀ u ∈ W, u < 8 + k := by
        intro u hu
        have := hW u hu
        have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
        omega
      exact ih (by omega) W hW' hxy

def isNotVal : GateOp → ℕ
  | .not => 0
  | _ => 1

lemma isNotVal_eq_zero (op : GateOp) (h : op = .not) : isNotVal op = 0 := by
  subst h; rfl

lemma isNotVal_eq_one (op : GateOp) (h : op ≠ .not) : isNotVal op = 1 := by
  cases op <;> simp [isNotVal] at *

lemma isNotVal_le_one (op : GateOp) : isNotVal op ≤ 1 := by
  cases op <;> simp [isNotVal]

def binCount (gates : List Gate) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    binCount gates k + (match gates[k]? with | some g => isNotVal g.op | none => 0)

lemma binCount_le_sub_one (gates : List Gate) (p : Fin gates.length)
    (hnot : (gates.get p).op = .not) :
    binCount gates gates.length ≤ gates.length - 1 := by
  have h : ∀ k ≤ gates.length, binCount gates k ≤ k - (if p.val < k then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp [binCount]
    | succ k ih =>
      simp only [binCount]
      rw [List.getElem?_eq_getElem (show k < gates.length by omega)]
      dsimp only
      have hih := ih (by omega)
      by_cases hpk : p.val = k
      · have hnp : (gates[k]'(by omega)).op = .not := by
          have : gates.get p = gates[k]'(by omega) := by simp [List.get_eq_getElem, hpk]
          rw [← this]; exact hnot
        rw [isNotVal_eq_zero _ hnp]
        split_ifs at hih ⊢ <;> omega
      · have hle1 := isNotVal_le_one (gates[k]'(by omega)).op
        split_ifs at hih ⊢ <;> omega
  have hfull := h gates.length le_rfl
  simp only [p.isLt, ↓reduceIte] at hfull
  exact hfull

lemma expand_card_le (gates : List Gate)
    (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (k : ℕ) (hk : k ≤ gates.length) (W : Finset ℕ) :
    (expand gates k W).card ≤ W.card + binCount gates k := by
  induction k generalizing W with
  | zero => simp [expand, binCount]
  | succ k ih =>
    simp only [expand, binCount]
    rw [List.getElem?_eq_getElem (show k < gates.length by omega)]
    dsimp only
    by_cases hmem : 8 + k ∈ W
    · simp only [hmem, ↓reduceIte]
      have hih := ih (by omega) ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
      have hcard_erase : (W.erase (8 + k)).card = W.card - 1 := Finset.card_erase_of_mem hmem
      have hWpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨8 + k, hmem⟩
      by_cases hnot : (gates[k]'(by omega)).op = .not
      · rw [isNotVal_eq_zero _ hnot]
        have heff : (effInputs gates k).toFinset.card ≤ 1 :=
          effInputs_card_le_one_not gates k (by omega) hnot
        have hunion := Finset.card_union_le (W.erase (8 + k)) (effInputs gates k).toFinset
        omega
      · rw [isNotVal_eq_one _ hnot]
        have heff : (effInputs gates k).toFinset.card ≤ 2 :=
          effInputs_card_le_two gates k (by omega) (hfan _ (List.getElem_mem (by omega)))
        have hunion := Finset.card_union_le (W.erase (8 + k)) (effInputs gates k).toFinset
        omega
    · simp only [hmem, ↓reduceIte]
      have hih := ih (by omega) W
      omega

def setGate (gates : List Gate) (p : ℕ) (g' : Gate) : List Gate :=
  gates.set p g'

lemma setGate_length (gates : List Gate) (p : ℕ) (g' : Gate) :
    (setGate gates p g').length = gates.length := List.length_set

lemma setGate_monotone (gates : List Gate) (p : Fin gates.length) (g' : Gate)
    (hvalid : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hone : ∀ i j : Fin gates.length, (gates.get i).op = .not → (gates.get j).op = .not → i = j)
    (hnot : (gates.get p).op = .not)
    (hg' : (g'.op = .and ∨ g'.op = .or) ∧ g'.inputs.length ≤ 2) :
    ∀ g ∈ setGate gates p.val g', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  rw [setGate, List.mem_iff_getElem] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  rw [List.length_set] at hi
  by_cases hip : i = p.val
  · subst hip
    rw [List.getElem_set_self]
    exact hg'
  · rw [List.getElem_set_ne (Ne.symm hip)]
    have hv := hvalid gates[i] (List.getElem_mem hi)
    refine ⟨?_, hv.2⟩
    rcases hv.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have heq := hone ⟨i, hi⟩ p (by simpa [List.get_eq_getElem] using h) hnot
      exact hip (congrArg Fin.val heq)

lemma wireVal_setGate_eq_of_const (gates : List Gate) (p : Fin gates.length) (c : Bool)
    (hconst : ∀ x : Fin 8 → Bool, wireVal gates x (8 + p.val) = c)
    (x : Fin 8 → Bool) :
    let g' : Gate := if c then ⟨.and, []⟩ else ⟨.or, []⟩
    ∀ w : ℕ, wireVal (setGate gates p.val g') x w = wireVal gates x w := by
  intro g' w
  have hmain : ∀ k ≤ gates.length, ∀ u < 8 + k,
      wireVal (setGate gates p.val g') x u = wireVal gates x u := by
    intro k hk
    induction k with
    | zero =>
      intro u hu
      rw [wireVal_input _ x u hu, wireVal_input _ x u hu]
    | succ k ih =>
      intro u hu
      by_cases huk : u < 8 + k
      · exact ih (by omega) u huk
      · have hueq : u = 8 + k := by omega
        subst hueq
        have hk' : k < gates.length := by omega
        have hk'' : k < (setGate gates p.val g').length := by rw [setGate_length]; exact hk'
        by_cases hkp : k = p.val
        · subst hkp
          rw [wireVal_gate (setGate gates p.val g') x p.val hk'', hconst x]
          have hget : (setGate gates p.val g')[p.val] = g' := by
            simp [setGate]
          rw [hget]
          cases c <;> rfl
        · rw [wireVal_gate (setGate gates p.val g') x k hk'', wireVal_gate gates x k hk']
          have hget : (setGate gates p.val g')[k] = gates[k] := by
            simp [setGate, List.getElem_set_ne (Ne.symm hkp)]
          rw [hget]
          congr 1
          apply List.map_congr_left
          intro i _
          split_ifs with hlt
          · exact ih (by omega) i hlt
          · rfl
  by_cases hw : w < 8 + gates.length
  · exact hmain gates.length le_rfl w hw
  · rw [wireVal_ge _ x w (by rw [setGate_length]; omega), wireVal_ge _ x w (by omega)]

def frontier (gates : List Gate) (m : ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, W => W
  | k + 1, W =>
    if k + 1 ≤ m then W
    else if 8 + k ∈ W then
      frontier gates m k ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
    else
      frontier gates m k W

lemma expand_eq_expand_frontier (gates : List Gate) (m k : ℕ) (hmk : m ≤ k) (W : Finset ℕ) :
    expand gates k W = expand gates m (frontier gates m k W) := by
  induction k generalizing W with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    by_cases hle : k + 1 ≤ m
    · have heq : m = k + 1 := by omega
      subst heq
      simp [frontier]
    · simp only [frontier, hle, ↓reduceIte, expand]
      split_ifs <;> exact ih (by omega) _

lemma frontier_lt (gates : List Gate) (m k : ℕ) (hmk : m ≤ k) (W : Finset ℕ)
    (hW : ∀ w ∈ W, w < 8 + k) :
    ∀ w ∈ frontier gates m k W, w < 8 + m := by
  induction k generalizing W with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact hW
  | succ k ih =>
    by_cases hle : k + 1 ≤ m
    · have heq : m = k + 1 := by omega
      subst heq; simpa [frontier] using hW
    · simp only [frontier, hle, ↓reduceIte]
      split_ifs with hmem
      · apply ih (by omega)
        intro u hu
        simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
        rcases hu with ⟨hne, hu⟩ | hu
        · have := hW u hu; omega
        · exact effInputs_lt gates k u hu
      · apply ih (by omega)
        intro u hu
        have := hW u hu
        have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
        omega

lemma frontier_card_le (gates : List Gate) (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ gates.length) (W : Finset ℕ) :
    (frontier gates m k W).card + binCount gates m ≤ W.card + binCount gates k := by
  induction k generalizing W with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp [frontier]
  | succ k ih =>
    by_cases hle : k + 1 ≤ m
    · have heq : m = k + 1 := by omega
      subst heq; simp [frontier]
    · simp only [frontier, hle, ↓reduceIte, binCount]
      rw [List.getElem?_eq_getElem (show k < gates.length by omega)]
      dsimp only
      by_cases hmem : 8 + k ∈ W
      · simp only [hmem, ↓reduceIte]
        have hih := ih (by omega) (by omega) ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
        have hcard_erase : (W.erase (8 + k)).card = W.card - 1 := Finset.card_erase_of_mem hmem
        have hWpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨8 + k, hmem⟩
        by_cases hnot : (gates[k]'(by omega)).op = .not
        · rw [isNotVal_eq_zero _ hnot]
          have heff := effInputs_card_le_one_not gates k (by omega) hnot
          have hunion := Finset.card_union_le (W.erase (8 + k)) (effInputs gates k).toFinset
          omega
        · rw [isNotVal_eq_one _ hnot]
          have heff := effInputs_card_le_two gates k (by omega) (hfan _ (List.getElem_mem (by omega)))
          have hunion := Finset.card_union_le (W.erase (8 + k)) (effInputs gates k).toFinset
          omega
      · simp only [hmem, ↓reduceIte]
        have hih := ih (by omega) (by omega) W
        omega

lemma frontier_setGate_eq (gates : List Gate) (p : Fin gates.length) (g' : Gate)
    (k : ℕ) (hpk : p.val + 1 ≤ k) (hk : k ≤ gates.length)
    (x : Fin 8 → Bool) (W : Finset ℕ) (hW : ∀ w ∈ W, w < 8 + k)
    (hnotmem : 8 + p.val ∉ frontier gates (p.val + 1) k W) :
    ∀ w ∈ W, wireVal (setGate gates p.val g') x w = wireVal gates x w := by
  have hbelow : ∀ u < 8 + p.val, wireVal (setGate gates p.val g') x u = wireVal gates x u := by
    have hrec : ∀ m ≤ p.val, ∀ u < 8 + m, wireVal (setGate gates p.val g') x u = wireVal gates x u := by
      intro m hm
      induction m with
      | zero =>
        intro u hu
        rw [wireVal_input _ x u hu, wireVal_input _ x u hu]
      | succ m ih =>
        intro u hu
        by_cases hum : u < 8 + m
        · exact ih (by omega) u hum
        · have hueq : u = 8 + m := by omega
          subst hueq
          have hm1 : m < gates.length := by omega
          have hm2 : m < (setGate gates p.val g').length := by rw [setGate_length]; exact hm1
          rw [wireVal_gate (setGate gates p.val g') x m hm2, wireVal_gate gates x m hm1]
          have hget : (setGate gates p.val g')[m] = gates[m] := by
            simp [setGate, List.getElem_set_ne (show p.val ≠ m by omega)]
          rw [hget]
          congr 1
          apply List.map_congr_left
          intro i _
          split_ifs with hlt
          · exact ih (by omega) i hlt
          · rfl
    exact hrec p.val le_rfl
  induction k generalizing W with
  | zero => omega
  | succ k ih =>
    by_cases hle : k + 1 ≤ p.val + 1
    · have heq : k = p.val := by omega
      subst heq
      simp only [frontier, le_rfl, ↓reduceIte] at hnotmem
      intro w hw
      have hlt := hW w hw
      have hne : w ≠ 8 + p.val := by rintro rfl; exact hnotmem hw
      exact hbelow w (by omega)
    · simp only [frontier, hle, ↓reduceIte] at hnotmem
      by_cases hmem : 8 + k ∈ W
      · simp only [hmem, ↓reduceIte] at hnotmem
        have hW' : ∀ u ∈ (W.erase (8 + k)) ∪ (effInputs gates k).toFinset, u < 8 + k := by
          intro u hu
          simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
          rcases hu with ⟨hne, hu⟩ | hu
          · have := hW u hu; omega
          · exact effInputs_lt gates k u hu
        have hprev := ih (by omega) (by omega) _ hW' hnotmem
        intro w hw
        by_cases hwk : w = 8 + k
        · subst hwk
          have hk1 : k < gates.length := by omega
          have hk2 : k < (setGate gates p.val g').length := by rw [setGate_length]; exact hk1
          rw [wireVal_gate (setGate gates p.val g') x k hk2, wireVal_gate gates x k hk1]
          have hget : (setGate gates p.val g')[k] = gates[k] := by
            simp [setGate, List.getElem_set_ne (show p.val ≠ k by omega)]
          rw [hget]
          cases hop : (gates[k]).op
          · congr 1
            apply List.map_congr_left
            intro u hu
            split_ifs with hlt
            · exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr
                (by simp [effInputs, List.getElem?_eq_getElem hk1, hop, hu, hlt])))
            · rfl
          · congr 1
            apply List.map_congr_left
            intro u hu
            split_ifs with hlt
            · exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr
                (by simp [effInputs, List.getElem?_eq_getElem hk1, hop, hu, hlt])))
            · rfl
          · simp only [GateOp.eval]
            cases hin : (gates[k]).inputs with
            | nil => rfl
            | cons a rest =>
              simp only [List.map_cons, List.headD_cons]
              split_ifs with hlt
              · congr 1
                exact hprev a (Finset.mem_union_right _ (List.mem_toFinset.mpr
                  (by simp [effInputs, List.getElem?_eq_getElem hk1, hop, hin, hlt])))
              · rfl
          · congr 1
            apply List.map_congr_left
            intro u hu
            split_ifs with hlt
            · exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr
                (by simp [effInputs, List.getElem?_eq_getElem hk1, hop, hu, hlt])))
            · rfl
          · congr 1
            apply List.map_congr_left
            intro u hu
            split_ifs with hlt
            · exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr
                (by simp [effInputs, List.getElem?_eq_getElem hk1, hop, hu, hlt])))
            · rfl
        · exact hprev w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwk, hw⟩))
      · simp only [hmem, ↓reduceIte] at hnotmem
        have hW' : ∀ u ∈ W, u < 8 + k := by
          intro u hu
          have := hW u hu
          have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
          omega
        exact ih (by omega) (by omega) W hW' hnotmem

lemma tight_disjoint (gates : List Gate)
    (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (k : ℕ) (hk : k ≤ gates.length)
    (hmono : ∀ j < k, ∀ hjl : j < gates.length, (gates[j]).op ≠ .not)
    (W : Finset ℕ) (hW : ∀ w ∈ W, w < 8 + k)
    (htight : (expand gates k W).card = W.card + binCount gates k) :
    ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → Disjoint (expand gates k {w1}) (expand gates k {w2}) := by
  induction k generalizing W with
  | zero =>
    intro w1 _ w2 _ hne
    simp [expand, hne]
  | succ k ih =>
    have hnotk : (gates[k]'(by omega)).op ≠ .not := hmono k (by omega) (by omega)
    have hbin : binCount gates (k + 1) = binCount gates k + 1 := by
      simp only [binCount]
      rw [List.getElem?_eq_getElem (show k < gates.length by omega)]
      dsimp only
      rw [isNotVal_eq_one _ hnotk]
    rw [hbin] at htight
    have hmem : 8 + k ∈ W := by
      by_contra hnm
      simp only [expand, hnm, ↓reduceIte] at htight
      have hle := expand_card_le gates hfan k (by omega) W
      omega
    simp only [expand, hmem, ↓reduceIte] at htight
    let E := (effInputs gates k).toFinset
    let W' := W.erase (8 + k) ∪ E
    have hcard_erase : (W.erase (8 + k)).card = W.card - 1 := Finset.card_erase_of_mem hmem
    have hWpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨8 + k, hmem⟩
    have hEcard : E.card ≤ 2 := effInputs_card_le_two gates k (by omega) (hfan _ (List.getElem_mem (by omega)))
    have hle1 := expand_card_le gates hfan k (by omega) W'
    have hle2 := Finset.card_union_le (W.erase (8 + k)) E
    have hW'card : W'.card = W.card + 1 := by
      dsimp only [W'] at hle1 ⊢
      dsimp only [E] at hle1 hle2 hEcard ⊢
      omega
    have htight' : (expand gates k W').card = W'.card + binCount gates k := by
      dsimp only [W', E] at hle1 hW'card ⊢
      omega
    have hdisjE : Disjoint (W.erase (8 + k)) E := by
      have hadd := Finset.card_union_add_card_inter (W.erase (8 + k)) E
      have hinter : (W.erase (8 + k) ∩ E).card = 0 := by
        dsimp only [W'] at hW'card
        omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
    have hW'lt : ∀ u ∈ W', u < 8 + k := by
      intro u hu
      simp only [W', E, Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
      rcases hu with ⟨hne, hu⟩ | hu
      · have := hW u hu; omega
      · exact effInputs_lt gates k u hu
    have hih := ih (by omega) (fun j hj hjl => hmono j (by omega) hjl) W' hW'lt htight'
    have hexp_self : expand gates (k + 1) {8 + k} = expand gates k E := by
      simp [expand, E]
    have hexp_ne : ∀ w ≠ 8 + k, expand gates (k + 1) {w} = expand gates k {w} := by
      intro w hne
      have hnm : 8 + k ∉ ({w} : Finset ℕ) := by simp [Ne.symm hne]
      simp [expand, hnm]
    have hdisj_E_of_mem : ∀ w ∈ W.erase (8 + k), Disjoint (expand gates k E) (expand gates k {w}) := by
      intro w hw
      have hdisj_u : ∀ u ∈ E, Disjoint (expand gates k {u}) (expand gates k {w}) := by
        intro u hu
        have huw : u ≠ w := by
          intro heq; subst heq
          exact Finset.disjoint_left.mp hdisjE hw hu
        exact hih u (Finset.mem_union_right _ hu) w (Finset.mem_union_left _ hw) huw
      have hEunion : expand gates k E = E.biUnion (fun u => expand gates k {u}) := by
        induction E using Finset.induction_on with
        | empty =>
          have hempty : ∀ m, expand gates m ∅ = ∅ := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => simp [expand, ihm]
          simp [hempty]
        | @insert a s ha ihs =>
          rw [Finset.biUnion_insert, Finset.insert_eq, expand_union, ihs]
      rw [hEunion, Finset.disjoint_biUnion_left]
      exact hdisj_u
    intro w1 hw1 w2 hw2 hne
    by_cases h1 : w1 = 8 + k
    · subst h1
      rw [hexp_self, hexp_ne w2 (Ne.symm hne)]
      exact hdisj_E_of_mem w2 (Finset.mem_erase.mpr ⟨Ne.symm hne, hw2⟩)
    · by_cases h2 : w2 = 8 + k
      · subst h2
        rw [hexp_ne w1 h1, hexp_self]
        exact (hdisj_E_of_mem w1 (Finset.mem_erase.mpr ⟨h1, hw1⟩)).symm
      · rw [hexp_ne w1 h1, hexp_ne w2 h2]
        exact hih w1 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1, hw1⟩))
          w2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2, hw2⟩)) hne

lemma gateOp_mono (op : GateOp) (hop : op = .and ∨ op = .or) (l1 l2 : List Bool)
    (hlen : l1.length = l2.length)
    (hle : ∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i] = true → l2[i] = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h1 b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact hle i (by omega) hi (h1 l1[i] (List.getElem_mem (by omega)))
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rw [List.mem_iff_getElem] at hb
    obtain ⟨i, hi, hbi⟩ := hb
    exact ⟨l2[i]'(by omega), List.getElem_mem (by omega), hle i hi (by omega) hbi⟩

lemma mono_prefix (gates : List Gate) (p : ℕ) (hp : p ≤ gates.length)
    (hmono : ∀ j < p, ∀ hjl : j < gates.length, (gates[j]).op = .and ∨ (gates[j]).op = .or)
    (x y : Fin 8 → Bool) (hxy : ∀ i : Fin 8, x i = true → y i = true) :
    ∀ w < 8 + p, wireVal gates x w = true → wireVal gates y w = true := by
  induction p with
  | zero =>
    intro w hw h1
    rw [wireVal_input gates x w hw] at h1
    rw [wireVal_input gates y w hw]
    exact hxy ⟨w, hw⟩ h1
  | succ p ih =>
    intro w hw h1
    by_cases hwp : w < 8 + p
    · exact ih (by omega) (fun j hj hjl => hmono j (by omega) hjl) w hwp h1
    · have hweq : w = 8 + p := by omega
      subst hweq
      rw [wireVal_gate gates x p (by omega)] at h1
      rw [wireVal_gate gates y p (by omega)]
      exact gateOp_mono (gates[p]'(by omega)).op (hmono p (by omega) (by omega)) _ _
        (by simp)
        (by
          intro i hi1 hi2 hv
          simp only [List.getElem_map] at hv ⊢
          split_ifs at hv ⊢ with hlt
          exact ih (by omega) (fun j hj hjl => hmono j (by omega) hjl) _ hlt hv)
        h1

lemma mono_suffix_frontier (gates : List Gate) (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ gates.length)
    (hmono : ∀ j, m ≤ j → j < k → ∀ hjl : j < gates.length, (gates[j]).op = .and ∨ (gates[j]).op = .or)
    (x y : Fin 8 → Bool) (W : Finset ℕ) (hW : ∀ w ∈ W, w < 8 + k)
    (hfront : ∀ w ∈ frontier gates m k W, wireVal gates x w = true → wireVal gates y w = true) :
    ∀ w ∈ W, wireVal gates x w = true → wireVal gates y w = true := by
  induction k generalizing W with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simpa [frontier] using hfront
  | succ k ih =>
    by_cases hle : k + 1 ≤ m
    · have heq : m = k + 1 := by omega
      subst heq; simpa [frontier] using hfront
    · simp only [frontier, hle, ↓reduceIte] at hfront
      by_cases hmem : 8 + k ∈ W
      · simp only [hmem, ↓reduceIte] at hfront
        have hW' : ∀ u ∈ (W.erase (8 + k)) ∪ (effInputs gates k).toFinset, u < 8 + k := by
          intro u hu
          simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset] at hu
          rcases hu with ⟨hne, hu⟩ | hu
          · have := hW u hu; omega
          · exact effInputs_lt gates k u hu
        have hprev := ih (by omega) (by omega) (fun j hj1 hj2 hjl => hmono j hj1 (by omega) hjl) _ hW' hfront
        intro w hw hv
        by_cases hwk : w = 8 + k
        · subst hwk
          have hop := hmono k (by omega) (by omega) (by omega)
          rw [wireVal_gate gates x k (by omega)] at hv
          rw [wireVal_gate gates y k (by omega)]
          exact gateOp_mono (gates[k]'(by omega)).op hop _ _
            (by simp)
            (by
              intro i hi1 hi2 hvi
              simp only [List.getElem_map] at hvi ⊢
              split_ifs at hvi ⊢ with hlt
              apply hprev _ _ hvi
              apply Finset.mem_union_right
              rw [List.mem_toFinset]
              unfold effInputs
              rw [List.getElem?_eq_getElem (by omega)]
              rcases hop with h | h <;> simp [h, hlt, List.getElem_mem])
            hv
        · exact hprev w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwk, hw⟩)) hv
      · simp only [hmem, ↓reduceIte] at hfront
        have hW' : ∀ u ∈ W, u < 8 + k := by
          intro u hu
          have := hW u hu
          have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
          omega
        exact ih (by omega) (by omega) (fun j hj1 hj2 hjl => hmono j hj1 (by omega) hjl) W hW' hfront

def neighbor : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨6, by omega⟩
  | ⟨1, _⟩ => ⟨6, by omega⟩
  | ⟨2, _⟩ => ⟨6, by omega⟩
  | ⟨3, _⟩ => ⟨6, by omega⟩
  | ⟨4, _⟩ => ⟨7, by omega⟩
  | ⟨5, _⟩ => ⟨7, by omega⟩
  | ⟨6, _⟩ => ⟨0, by omega⟩
  | ⟨7, _⟩ => ⟨0, by omega⟩

lemma essential_witness :
    ∀ i : Fin 8,
      targetFn (fun k => decide (k = neighbor i)) = false ∧
      targetFn (fun k => decide (k = i ∨ k = neighbor i)) = true := by
  decide +kernel

theorem main_proof :
    ∀ (gates : List Gate) (o : ℕ),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → i = j) →
      (∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = targetFn x) →
      ∃ (gates' : List Gate) (o' : ℕ),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = targetFn x := by
  intro gates o hvalid hone heval
  by_cases hlen : 9 ≤ gates.length
  · exact ⟨witnessGates, 16, witness_valid, by simpa [witnessGates] using hlen, witness_eval⟩
  · push Not at hlen
    by_cases hhasnot : ∃ p : Fin gates.length, (gates.get p).op = .not
    · obtain ⟨p, hnotp⟩ := hhasnot
      have hfan : ∀ g ∈ gates, g.inputs.length ≤ 2 := fun g hg => (hvalid g hg).2
      have ho : o < 8 + gates.length := by
        by_contra hge
        have h0 := heval (fun k => decide (k = (0 : Fin 8) ∨ k = neighbor 0))
        have hfalse : Circuit.eval ⟨gates, o⟩ (List.ofFn (fun k => decide (k = (0 : Fin 8) ∨ k = neighbor 0))) = false := by
          unfold Circuit.eval
          rw [← wiresPrefix_full]
          exact wireVal_ge gates _ o (by omega)
        have htrue := (essential_witness 0).2
        rw [hfalse, htrue] at h0
        exact Bool.false_ne_true h0
      have heval_wire : ∀ x : Fin 8 → Bool, wireVal gates x o = targetFn x := by
        intro x
        unfold wireVal
        rw [wiresPrefix_full gates o (List.ofFn x)]
        exact heval x
      let Wp := frontier gates (p.val + 1) gates.length {o}
      by_cases hpin : 8 + p.val ∉ Wp
      · refine ⟨setGate gates p.val ⟨.or, []⟩, o,
          setGate_monotone gates p ⟨.or, []⟩ hvalid hone hnotp (by simp),
          by rw [setGate_length], ?_⟩
        intro x
        unfold Circuit.eval
        rw [← wiresPrefix_full]
        change wireVal (setGate gates p.val ⟨.or, []⟩) x o = targetFn x
        rw [frontier_setGate_eq gates p ⟨.or, []⟩ gates.length p.isLt le_rfl x {o}
          (by intro w hw; simp at hw; subst hw; exact ho) hpin o (by simp)]
        exact heval_wire x
      · push Not at hpin
        have hall : ∀ i : Fin 8, i.val ∈ expand gates gates.length {o} := by
          intro i
          by_contra hni
          let x : Fin 8 → Bool := fun k => decide (k = neighbor i)
          let y : Fin 8 → Bool := fun k => decide (k = i ∨ k = neighbor i)
          have hxy : ∀ j : Fin 8, j.val ∈ expand gates gates.length {o} → x j = y j := by
            intro j hj
            have hne : j ≠ i := by rintro rfl; exact hni hj
            simp [x, y, hne]
          have heq := expand_agree gates gates.length le_rfl x y {o}
            (by intro w hw; simp at hw; subst hw; exact ho) hxy o (by simp)
          rw [heval_wire x, heval_wire y] at heq
          have hwit := essential_witness i
          rw [hwit.1, hwit.2] at heq
          exact Bool.false_ne_true heq
        have hcard8 : 8 ≤ (expand gates gates.length {o}).card := by
          have hsub : (Finset.range 8) ⊆ expand gates gates.length {o} := by
            intro m hm
            rw [Finset.mem_range] at hm
            exact hall ⟨m, hm⟩
          simpa using Finset.card_le_card hsub
        have hbin_le : binCount gates gates.length ≤ 7 := by
          have := binCount_le_sub_one gates p hnotp
          omega
        have hexp_le : (expand gates gates.length {o}).card ≤ 1 + binCount gates gates.length := by
          simpa using expand_card_le gates hfan gates.length le_rfl {o}
        have hfront_eq : expand gates gates.length {o} = expand gates (p.val + 1) Wp :=
          expand_eq_expand_frontier gates (p.val + 1) gates.length p.isLt {o}
        have hfront_card := frontier_card_le gates hfan (p.val + 1) gates.length p.isLt le_rfl {o}
        have hstep_p : expand gates (p.val + 1) Wp =
            expand gates p.val (Wp.erase (8 + p.val) ∪ (effInputs gates p.val).toFinset) := by
          simp [expand, hpin]
        have hpget : (gates[p.val]'p.isLt).op = .not := by
          simpa [List.get_eq_getElem] using hnotp
        have hbin_p : binCount gates (p.val + 1) = binCount gates p.val := by
          simp only [binCount, List.getElem?_eq_getElem p.isLt]
          rw [isNotVal_eq_zero _ hpget, Nat.add_zero]
        by_cases heff0 : (effInputs gates p.val).toFinset = ∅
        · have hconst : ∀ x : Fin 8 → Bool, wireVal gates x (8 + p.val) = true := by
            intro x
            rw [wireVal_gate gates x p.val p.isLt, hpget]
            simp only [GateOp.eval]
            cases hin : (gates[p.val]'p.isLt).inputs with
            | nil => rfl
            | cons a rest =>
              simp only [List.map_cons, List.headD_cons]
              split_ifs with hlt
              · exfalso
                have ha : a ∈ (effInputs gates p.val).toFinset := by
                  simp [effInputs, hpget, hin, hlt]
                rw [heff0] at ha
                exact Finset.notMem_empty a ha
              · rfl
          refine ⟨setGate gates p.val ⟨.and, []⟩, o,
            setGate_monotone gates p ⟨.and, []⟩ hvalid hone hnotp (by simp),
            by rw [setGate_length], ?_⟩
          intro x
          unfold Circuit.eval
          rw [← wiresPrefix_full]
          change wireVal (setGate gates p.val ⟨.and, []⟩) x o = targetFn x
          have hset := wireVal_setGate_eq_of_const gates p true hconst x o
          simp only [↓reduceIte] at hset
          rw [hset]
          exact heval_wire x
        · have heff_le1 := effInputs_card_le_one_not gates p.val p.isLt hpget
          have heff_pos : 0 < (effInputs gates p.val).toFinset.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr heff0)
          have heff_eq1 : (effInputs gates p.val).toFinset.card = 1 := by omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp heff_eq1
          have hu_lt : u < 8 + p.val := effInputs_lt gates p.val u (by
            have : u ∈ (effInputs gates p.val).toFinset := by rw [hu_eq]; simp
            exact List.mem_toFinset.mp this)
          let W' := Wp.erase (8 + p.val) ∪ {u}
          have hW'eq : Wp.erase (8 + p.val) ∪ (effInputs gates p.val).toFinset = W' := by
            simp [W', hu_eq]
          have hW'card_le : W'.card ≤ Wp.card := by
            have hun := Finset.card_union_le (Wp.erase (8 + p.val)) {u}
            have he := Finset.card_erase_of_mem hpin
            have hpos : 1 ≤ Wp.card := Finset.one_le_card.mpr ⟨8 + p.val, hpin⟩
            simp only [Finset.card_singleton] at hun
            dsimp only [W']
            omega
          have hexpW'_le := expand_card_le gates hfan p.val (by omega) W'
          rw [hfront_eq, hstep_p, hW'eq] at hcard8 hexp_le
          simp only [Finset.card_singleton] at hfront_card
          have hfront_card' : Wp.card + binCount gates p.val ≤ 1 + binCount gates gates.length := by
            rw [← hbin_p]; exact hfront_card
          have htight_W' : (expand gates p.val W').card = W'.card + binCount gates p.val := by omega
          have hu_notmem : u ∉ Wp.erase (8 + p.val) := by
            intro hum
            have hW'sub : W' = Wp.erase (8 + p.val) := Finset.union_eq_left.mpr (by simp [hum])
            have he := Finset.card_erase_of_mem hpin
            have hpos : 1 ≤ Wp.card := Finset.one_le_card.mpr ⟨8 + p.val, hpin⟩
            have hW'eq_card : W'.card = Wp.card - 1 := by rw [hW'sub, he]
            omega
          by_cases hSu0 : expand gates p.val {u} = ∅
          · have hu_const : ∀ x : Fin 8 → Bool, wireVal gates x u = wireVal gates (fun _ => false) u := by
              intro x
              apply expand_agree gates p.val (by omega) x (fun _ => false) {u}
                (by intro w hw; simp at hw; subst hw; exact hu_lt)
                (by intro i hi; rw [hSu0] at hi; exact absurd hi (Finset.notMem_empty _))
                u (by simp)
            have hp_val : ∀ x : Fin 8 → Bool, wireVal gates x (8 + p.val) = !(wireVal gates x u) := by
              intro x
              rw [wireVal_gate gates x p.val p.isLt, hpget]
              simp only [GateOp.eval]
              cases hin : (gates[p.val]'p.isLt).inputs with
              | nil =>
                exfalso
                have : (effInputs gates p.val).toFinset = ∅ := by
                  simp [effInputs, hpget, hin]
                exact heff0 this
              | cons a rest =>
                simp only [List.map_cons, List.headD_cons]
                split_ifs with hlt
                · have ha : a ∈ (effInputs gates p.val).toFinset := by
                    simp [effInputs, hpget, hin, hlt]
                  rw [hu_eq, Finset.mem_singleton] at ha
                  subst ha; rfl
                · exfalso
                  have : (effInputs gates p.val).toFinset = ∅ := by
                    simp [effInputs, hpget, hin, hlt]
                  exact heff0 this
            let c := !(wireVal gates (fun _ => false) u)
            have hconst : ∀ x : Fin 8 → Bool, wireVal gates x (8 + p.val) = c := by
              intro x; rw [hp_val x, hu_const x]
            let g' : Gate := if c then ⟨.and, []⟩ else ⟨.or, []⟩
            have hg' : (g'.op = .and ∨ g'.op = .or) ∧ g'.inputs.length ≤ 2 := by
              dsimp only [g']
              cases c <;> simp
            refine ⟨setGate gates p.val g', o,
              setGate_monotone gates p g' hvalid hone hnotp hg',
              by rw [setGate_length], ?_⟩
            intro x
            unfold Circuit.eval
            rw [← wiresPrefix_full]
            change wireVal (setGate gates p.val g') x o = targetFn x
            rw [wireVal_setGate_eq_of_const gates p c hconst x o]
            exact heval_wire x
          · exfalso
            obtain ⟨iVal, hiVal⟩ := Finset.nonempty_iff_ne_empty.mpr hSu0
            have hiLt : iVal < 8 := expand_lt gates p.val {u}
              (by intro w hw; simp at hw; subst hw; exact hu_lt) iVal hiVal
            let i : Fin 8 := ⟨iVal, hiLt⟩
            have hmono_lt : ∀ j < p.val, ∀ hjl : j < gates.length, (gates[j]).op ≠ .not := by
              intro j hj hjl hnj
              have heq := hone ⟨j, hjl⟩ p (by simpa [List.get_eq_getElem] using hnj) hnotp
              have : j = p.val := congrArg Fin.val heq
              omega
            have hWplt : ∀ w ∈ Wp, w < 8 + (p.val + 1) :=
              frontier_lt gates (p.val + 1) gates.length p.isLt {o}
                (by intro w hw; simp at hw; subst hw; exact ho)
            have hW'lt : ∀ w ∈ W', w < 8 + p.val := by
              intro w hw
              simp only [W', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hw
              rcases hw with ⟨hne, hw⟩ | rfl
              · have := hWplt w hw; omega
              · exact hu_lt
            have hdisj := tight_disjoint gates hfan p.val (by omega) hmono_lt W' hW'lt htight_W'
            let x : Fin 8 → Bool := fun k => decide (k = neighbor i)
            let y : Fin 8 → Bool := fun k => decide (k = i ∨ k = neighbor i)
            have hxy_le : ∀ k : Fin 8, x k = true → y k = true := by
              intro k hk
              simp only [x, y, decide_eq_true_eq] at hk ⊢
              exact Or.inr hk
            have hmono_pre : ∀ j < p.val, ∀ hjl : j < gates.length,
                (gates[j]).op = .and ∨ (gates[j]).op = .or := by
              intro j hj hjl
              rcases (hvalid _ (List.getElem_mem hjl)).1 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h (hmono_lt j hj hjl)
            have hu_mono : wireVal gates x u = true → wireVal gates y u = true :=
              mono_prefix gates p.val (by omega) hmono_pre x y hxy_le u hu_lt
            have hp_val : ∀ z : Fin 8 → Bool, wireVal gates z (8 + p.val) = !(wireVal gates z u) := by
              intro z
              rw [wireVal_gate gates z p.val p.isLt, hpget]
              simp only [GateOp.eval]
              cases hin : (gates[p.val]'p.isLt).inputs with
              | nil =>
                exfalso
                have : (effInputs gates p.val).toFinset = ∅ := by
                  simp [effInputs, hpget, hin]
                exact heff0 this
              | cons a rest =>
                simp only [List.map_cons, List.headD_cons]
                split_ifs with hlt
                · have ha : a ∈ (effInputs gates p.val).toFinset := by
                    simp [effInputs, hpget, hin, hlt]
                  rw [hu_eq, Finset.mem_singleton] at ha
                  subst ha; rfl
                · exfalso
                  have : (effInputs gates p.val).toFinset = ∅ := by
                    simp [effInputs, hpget, hin, hlt]
                  exact heff0 this
            have hp_anti : wireVal gates y (8 + p.val) = true → wireVal gates x (8 + p.val) = true := by
              rw [hp_val y, hp_val x]
              cases hxu : wireVal gates x u <;> cases hyu : wireVal gates y u <;> simp
              exact absurd (hu_mono hxu) (by simp [hyu])
            have hWp_anti : ∀ w ∈ Wp, wireVal gates y w = true → wireVal gates x w = true := by
              intro w hw
              by_cases hwp : w = 8 + p.val
              · subst hwp; exact hp_anti
              · have hwm : w ∈ Wp.erase (8 + p.val) := Finset.mem_erase.mpr ⟨hwp, hw⟩
                have hne_uw : u ≠ w := by rintro rfl; exact hu_notmem hwm
                have hd := hdisj u (Finset.mem_union_right _ (by simp)) w (Finset.mem_union_left _ hwm) hne_uw
                have hniw : iVal ∉ expand gates p.val {w} := Finset.disjoint_left.mp hd hiVal
                have hweq : wireVal gates y w = wireVal gates x w := by
                  apply expand_agree gates p.val (by omega) y x {w}
                    (by intro z hz; simp at hz; subst hz; exact hW'lt z (Finset.mem_union_left _ hwm))
                    (by
                      intro k hk
                      have hki : k ≠ i := by
                        intro heq; subst heq; exact hniw hk
                      simp [x, y, hki])
                    w (by simp)
                rw [hweq]; exact id
            have hmono_suf : ∀ j, p.val + 1 ≤ j → j < gates.length → ∀ hjl : j < gates.length,
                (gates[j]).op = .and ∨ (gates[j]).op = .or := by
              intro j hj1 hj2 hjl
              rcases (hvalid _ (List.getElem_mem hjl)).1 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exfalso
                have heq := hone ⟨j, hjl⟩ p (by simpa [List.get_eq_getElem] using h) hnotp
                have : j = p.val := congrArg Fin.val heq
                omega
            have ho_anti := mono_suffix_frontier gates (p.val + 1) gates.length p.isLt le_rfl
              hmono_suf y x {o} (by intro w hw; simp at hw; subst hw; exact ho) hWp_anti o (by simp)
            rw [heval_wire y, heval_wire x] at ho_anti
            have hwit := essential_witness i
            have hcontra := ho_anti hwit.2
            rw [hwit.1] at hcontra
            exact Bool.false_ne_true hcontra
    · push Not at hhasnot
      refine ⟨gates, o, ?_, le_rfl, heval⟩
      intro g hg
      rw [List.mem_iff_getElem] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      have hv := hvalid gates[i] (List.getElem_mem hi)
      refine ⟨?_, hv.2⟩
      rcases hv.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (by simpa [List.get_eq_getElem] using hhasnot ⟨i, hi⟩)

end PEqualNP.Outside.L_meta_117515

theorem PEqualNP.Outside.L_meta_117515 :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_117515.main_proof
