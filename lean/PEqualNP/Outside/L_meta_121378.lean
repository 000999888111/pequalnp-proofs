import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121378

open PEqualNP.CircuitLowerBounds

def edges : List ℕ :=
  [0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7]

def targetFn (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def witnessGates : List Gate :=
  [ ⟨.or, [0, 1]⟩
  , ⟨.or, [2, 3]⟩
  , ⟨.or, [8, 9]⟩
  , ⟨.or, [4, 5]⟩
  , ⟨.or, [6, 7]⟩
  , ⟨.or, [11, 12]⟩
  , ⟨.and, [10, 13]⟩
  ]

lemma witness_valid :
    ∀ g ∈ witnessGates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witnessGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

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
    ∀ m : Fin 256, Circuit.eval ⟨witnessGates, 14⟩ (List.ofFn (bitsToFn m)) = targetFn (bitsToFn m) := by
  decide +kernel

lemma witness_eval (x : Fin 8 → Bool) :
    Circuit.eval ⟨witnessGates, 14⟩ (List.ofFn x) = targetFn x := by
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
  | some g => g.inputs.filter (fun u => u < 8 + k)

lemma effInputs_lt (gates : List Gate) (k u : ℕ) (hu : u ∈ effInputs gates k) : u < 8 + k := by
  unfold effInputs at hu
  cases hg : gates[k]? with
  | none => simp [hg] at hu
  | some g =>
    simp only [hg, List.mem_filter, decide_eq_true_eq] at hu
    exact hu.2

lemma effInputs_card_le_two (gates : List Gate) (k : ℕ) (hk : k < gates.length)
    (hfan : (gates[k]).inputs.length ≤ 2) :
    (effInputs gates k).toFinset.card ≤ 2 := by
  simp only [effInputs, List.getElem?_eq_getElem hk]
  calc ((gates[k]).inputs.filter (fun u => u < 8 + k)).toFinset.card
      ≤ ((gates[k]).inputs.filter (fun u => u < 8 + k)).length := List.toFinset_card_le _
    _ ≤ (gates[k]).inputs.length := List.length_filter_le _ _
    _ ≤ 2 := hfan

def expand (gates : List Gate) : ℕ → Finset ℕ → Finset ℕ
  | 0, W => W
  | k + 1, W =>
    if 8 + k ∈ W then
      expand gates k ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
    else
      expand gates k W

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
        rw [wireVal_gate gates x k (by omega), wireVal_gate gates y k (by omega)]
        congr 1
        apply List.map_congr_left
        intro u hu
        split_ifs with hlt
        · exact hprev u (Finset.mem_union_right _ (List.mem_toFinset.mpr
            (by simp [effInputs, List.getElem?_eq_getElem (show k < gates.length by omega), hu, hlt])))
        · rfl
      · exact hprev w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwk, hw⟩))
    · simp only [hmem, ↓reduceIte] at hxy
      have hW' : ∀ u ∈ W, u < 8 + k := by
        intro u hu
        have := hW u hu
        have hne : u ≠ 8 + k := by rintro rfl; exact hmem hu
        omega
      exact ih (by omega) W hW' hxy

lemma expand_card_le (gates : List Gate)
    (hfan : ∀ g ∈ gates, g.inputs.length ≤ 2)
    (k : ℕ) (hk : k ≤ gates.length) (W : Finset ℕ) :
    (expand gates k W).card ≤ W.card + k := by
  induction k generalizing W with
  | zero => simp [expand]
  | succ k ih =>
    simp only [expand]
    by_cases hmem : 8 + k ∈ W
    · simp only [hmem, ↓reduceIte]
      have hih := ih (by omega) ((W.erase (8 + k)) ∪ (effInputs gates k).toFinset)
      have hcard_erase : (W.erase (8 + k)).card = W.card - 1 := Finset.card_erase_of_mem hmem
      have hWpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨8 + k, hmem⟩
      have heff := effInputs_card_le_two gates k (by omega) (hfan _ (List.getElem_mem (by omega)))
      have hunion := Finset.card_union_le (W.erase (8 + k)) (effInputs gates k).toFinset
      omega
    · simp only [hmem, ↓reduceIte]
      have hih := ih (by omega) W
      omega

def neighbor : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨4, by omega⟩
  | ⟨1, _⟩ => ⟨4, by omega⟩
  | ⟨2, _⟩ => ⟨4, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩
  | ⟨5, _⟩ => ⟨0, by omega⟩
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
  intro gates o hvalid _ heval
  by_cases hlen : 7 ≤ gates.length
  · exact ⟨witnessGates, 14, witness_valid, by simpa [witnessGates] using hlen, witness_eval⟩
  · exfalso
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
    have hle := expand_card_le gates hfan gates.length le_rfl {o}
    simp only [Finset.card_singleton] at hle
    omega

end PEqualNP.Outside.L_meta_121378

theorem PEqualNP.Outside.L_meta_121378 :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 3, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_121378.main_proof
