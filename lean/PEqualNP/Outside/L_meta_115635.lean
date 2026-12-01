import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115635

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def inpVec {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn fun k => !x k

def wireVal {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (inpVec x)).getD w false

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def prefixWires {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : ℕ) : List Bool :=
  (C.gates.take k).foldl gateStep (inpVec x)

def parityBool {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide ((List.ofFn x).count true % 2 = 1)

def ComputesParity (n : ℕ) (C : Circuit) (b : Bool) : Prop :=
  ∀ x : Fin n → Bool, wireVal C x C.output = xor (parityBool x) b

def sumInputIdx (C : Circuit) : ℕ :=
  (C.gates.map fun g => g.inputs.sum).sum

def SizeMin (n : ℕ) (C : Circuit) : Prop :=
  ∀ C' : Circuit, Monotone2 C' → (∃ b' : Bool, ComputesParity n C' b') → C.size ≤ C'.size

def LexMin (n : ℕ) (C : Circuit) : Prop :=
  SizeMin n C ∧
  (∀ C' : Circuit, Monotone2 C' → (∃ b' : Bool, ComputesParity n C' b') →
    C'.size = C.size → sumInputIdx C ≤ sumInputIdx C')

def inBoundUses (n : ℕ) (C : Circuit) (g : ℕ) : List ℕ :=
  (C.gates.getD g ⟨GateOp.or, []⟩).inputs.filter fun u => decide (u < 2 * n + g)

def outdeg (n : ℕ) (C : Circuit) (u : ℕ) : ℕ :=
  (Finset.range C.size).sum fun g => (inBoundUses n C g).count u

def firstUser (n : ℕ) (C : Circuit) (u : ℕ) : ℕ :=
  match (List.range C.size).find? fun g => decide (u ∈ inBoundUses n C g) with
  | some g => 2 * n + g
  | none => 2 * n + C.size

def insertBit {n : ℕ} (k : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth k c y

def dropFin {n : ℕ} (k t : Fin (n + 1)) (hne : t ≠ k) : Fin n :=
  if h : t.val < k.val then ⟨t.val, by omega⟩
  else ⟨t.val - 1, by
    have ht := t.isLt
    have hk := k.isLt
    have hnv : t.val ≠ k.val := fun heq => hne (Fin.ext heq)
    omega⟩

lemma insertBit_self {n : ℕ} (k : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    insertBit k c y k = c := by
  simp [insertBit]

lemma insertBit_dropFin {n : ℕ} (k t : Fin (n + 1)) (hne : t ≠ k) (c : Bool) (y : Fin n → Bool) :
    insertBit k c y t = y (dropFin k t hne) := by
  unfold insertBit dropFin
  by_cases h : t.val < k.val
  · simp only [h, ↓reduceDIte]
    have hsu : k.succAbove ⟨t.val, by omega⟩ = t := by
      ext
      simp [Fin.succAbove, Fin.lt_def, h]
    conv_lhs => rw [← hsu]
    rw [Fin.insertNth_apply_succAbove]
  · simp only [h, ↓reduceDIte]
    have hnv : t.val ≠ k.val := fun heq => hne (Fin.ext heq)
    have hgt : k.val < t.val := by omega
    have hsu : k.succAbove ⟨t.val - 1, by have := t.isLt; omega⟩ = t := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs with hlt <;> simp <;> omega
    conv_lhs => rw [← hsu]
    rw [Fin.insertNth_apply_succAbove]

lemma inpVec_length {n : ℕ} (x : Fin n → Bool) : (inpVec x).length = 2 * n := by
  simp [inpVec]
  omega

lemma foldl_gateStep_length (gs : List Gate) (w : List Bool) :
    (gs.foldl gateStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp [List.foldl, gateStep, ih]
    omega

lemma foldl_gateStep_getD_prefix (gs : List Gate) (w : List Bool) (u : ℕ) (hu : u < w.length) :
    (gs.foldl gateStep w).getD u false = w.getD u false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hu' : u < (gateStep w g).length := by
      simp [gateStep]
      omega
    rw [List.foldl_cons, ih (gateStep w g) hu']
    simp only [gateStep, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hu]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

lemma prefixWires_length {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k ≤ C.size) :
    (prefixWires C x k).length = 2 * n + k := by
  unfold prefixWires Circuit.size at *
  rw [foldl_gateStep_length, inpVec_length, List.length_take, Nat.min_eq_left hk]

lemma wireVal_eq_prefixWires {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k w : ℕ)
    (hk : k ≤ C.size) (hw : w < 2 * n + k) :
    wireVal C x w = (prefixWires C x k).getD w false := by
  unfold wireVal prefixWires
  rw [wires_eq_foldl]
  have hsp : C.gates = C.gates.take k ++ C.gates.drop k := (List.take_append_drop k C.gates).symm
  conv_lhs => rw [hsp, List.foldl_append]
  have hlen : w < ((C.gates.take k).foldl gateStep (inpVec x)).length := by
    have hpl := prefixWires_length C x k hk
    unfold prefixWires at hpl
    omega
  exact foldl_gateStep_getD_prefix (C.gates.drop k) _ w hlen

lemma wireVal_pos_lit {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : Fin n) :
    wireVal C x k.val = x k := by
  have hk : k.val < 2 * n + 0 := by omega
  rw [wireVal_eq_prefixWires C x 0 k.val (Nat.zero_le _) hk]
  simp [prefixWires, inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_left, k.isLt]

lemma wireVal_neg_lit {n : ℕ} (C : Circuit) (x : Fin n → Bool) (k : Fin n) :
    wireVal C x (n + k.val) = !x k := by
  have hk : n + k.val < 2 * n + 0 := by omega
  rw [wireVal_eq_prefixWires C x 0 (n + k.val) (Nat.zero_le _) hk]
  simp only [prefixWires, List.take_zero, List.foldl_nil, inpVec, List.getD_eq_getElem?_getD]
  have hge : (List.ofFn x).length ≤ n + k.val := by simp
  rw [List.getElem?_append_right hge]
  simp [k.isLt]

lemma wireVal_oob {n : ℕ} (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : 2 * n + C.size ≤ w) :
    wireVal C x w = false := by
  unfold wireVal
  rw [wires_eq_foldl]
  have hlen : (C.gates.foldl gateStep (inpVec x)).length ≤ w := by
    rw [foldl_gateStep_length, inpVec_length]
    exact hw
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

lemma wireVal_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) (g : ℕ) (hg : g < C.size) :
    wireVal C x (2 * n + g) =
      (C.gates.getD g ⟨GateOp.or, []⟩).op.eval
        ((C.gates.getD g ⟨GateOp.or, []⟩).inputs.map fun u =>
          if u < 2 * n + g then wireVal C x u else false) := by
  have h1 : g + 1 ≤ C.size := hg
  have h2 : 2 * n + g < 2 * n + (g + 1) := by omega
  rw [wireVal_eq_prefixWires C x (g + 1) (2 * n + g) h1 h2]
  have htk : C.gates.take (g + 1) = C.gates.take g ++ [C.gates[g]'hg] := by
    rw [List.take_succ_eq_append_getElem hg]
  have hpw : prefixWires C x (g + 1) = gateStep (prefixWires C x g) (C.gates[g]'hg) := by
    unfold prefixWires
    rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hpw]
  have hlen : (prefixWires C x g).length = 2 * n + g :=
    prefixWires_length C x g (Nat.le_of_lt hg)
  have hget : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  rw [hget]
  dsimp only [gateStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro u _
  by_cases hu : u < 2 * n + g
  · simp only [hu, ↓reduceIte]
    exact (wireVal_eq_prefixWires C x g u (Nat.le_of_lt hg) hu).symm
  · simp only [hu, ↓reduceIte]
    have hge : (prefixWires C x g).length ≤ u := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl

lemma wireVal_append_prefix {n : ℕ} (gs1 gs2 : List Gate) (out1 out2 : ℕ) (x : Fin n → Bool)
    (w : ℕ) (hw : w < 2 * n + gs1.length) :
    wireVal ⟨gs1 ++ gs2, out2⟩ x w = wireVal ⟨gs1, out1⟩ x w := by
  unfold wireVal
  rw [wires_eq_foldl, wires_eq_foldl]
  dsimp only
  rw [List.foldl_append]
  have hlen : w < (gs1.foldl gateStep (inpVec x)).length := by
    rw [foldl_gateStep_length, inpVec_length]
    exact hw
  exact foldl_gateStep_getD_prefix gs2 _ w hlen

lemma gateOp_eval_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (l1 l2 : List Bool) (hlen : l1.length = l2.length)
    (hle : ∀ t : ℕ, (ht1 : t < l1.length) → l1[t]'ht1 = true → l2[t]'(hlen ▸ ht1) = true) :
    op.eval l1 = true → op.eval l2 = true := by
  rcases hop with rfl | rfl
  · intro h1
    simp only [GateOp.eval, List.all_eq_true, id_eq] at h1 ⊢
    intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht, rfl⟩
    have ht1 : t < l1.length := hlen ▸ ht
    exact hle t ht1 (h1 (l1[t]'ht1) (List.getElem_mem ht1))
  · intro h1
    simp only [GateOp.eval, List.any_eq_true, id_eq] at h1 ⊢
    rcases h1 with ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht1, hval⟩
    exact ⟨l2[t]'(hlen ▸ ht1), List.getElem_mem (hlen ▸ ht1), hle t ht1 hval⟩

lemma monotone_of_barrier {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (a b : Fin n → Bool) (S : ℕ → Prop)
    (hlit : ∀ u : ℕ, u < 2 * n → S u → wireVal C a u = true → wireVal C b u = true)
    (hgate : ∀ g : ℕ, g < C.size → S (2 * n + g) →
      (wireVal C a (2 * n + g) = true → wireVal C b (2 * n + g) = true) ∨
      (∀ u ∈ inBoundUses n C g, S u)) :
    ∀ w : ℕ, S w → wireVal C a w = true → wireVal C b w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hSw hwa
    by_cases hlt : w < 2 * n
    · exact hlit w hlt hSw hwa
    · by_cases hlt2 : w < 2 * n + C.size
      · set g := w - 2 * n
        have hg : g < C.size := by omega
        have hw_eq : w = 2 * n + g := by omega
        rw [hw_eq] at hSw hwa ⊢
        rcases hgate g hg hSw with hdirect | hall
        · exact hdirect hwa
        · rw [wireVal_gate C a g hg] at hwa
          rw [wireVal_gate C b g hg]
          have hmem : C.gates.getD g ⟨GateOp.or, []⟩ ∈ C.gates := by
            have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
            rw [this]
            exact List.getElem_mem hg
          have hop := (hMon _ hmem).1
          refine gateOp_eval_mono _ hop _ _ (by simp) ?_ hwa
          intro t ht1 h1
          simp only [List.getElem_map] at h1 ⊢
          set u := (C.gates.getD g ⟨GateOp.or, []⟩).inputs[t]'(by simpa using ht1)
          by_cases hu : u < 2 * n + g
          · simp only [hu, ↓reduceIte] at h1 ⊢
            have hu_mem : u ∈ inBoundUses n C g := by
              unfold inBoundUses
              rw [List.mem_filter]
              exact ⟨List.getElem_mem _, by simp [hu]⟩
            exact ih u (by omega) (hall u hu_mem) h1
          · simp only [hu, ↓reduceIte] at h1
            exact Bool.false_ne_true h1 |>.elim
      · rw [wireVal_oob C a w (by omega)] at hwa
        exact Bool.false_ne_true hwa |>.elim

lemma parityBool_update {n : ℕ} (x : Fin n → Bool) (k : Fin n) (c : Bool) :
    parityBool (Function.update x k c) = xor (parityBool x) (xor (x k) c) := by
  unfold parityBool
  have h1 : (List.ofFn (Function.update x k c)).count true =
      (Finset.univ.filter fun t : Fin n => Function.update x k c t = true).card := by
    rw [List.count_ofFn]
  have h2 : (List.ofFn x).count true =
      (Finset.univ.filter fun t : Fin n => x t = true).card := by
    rw [List.count_ofFn]
  rw [h1, h2]
  set S1 := Finset.univ.filter fun t : Fin n => Function.update x k c t = true
  set S2 := Finset.univ.filter fun t : Fin n => x t = true
  have hrest : S1.erase k = S2.erase k := by
    ext t
    simp only [S1, S2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases htk : t = k
    · simp [htk]
    · simp [htk]
  have hc1 : S1.card = (S1.erase k).card + if c = true then 1 else 0 := by
    by_cases hc : c = true
    · have hk : k ∈ S1 := by simp [S1, hc]
      simp [hc, Finset.card_erase_add_one hk]
    · have hk : k ∉ S1 := by simp [S1, hc]
      simp [hc, Finset.erase_eq_of_notMem hk]
  have hc2 : S2.card = (S2.erase k).card + if x k = true then 1 else 0 := by
    by_cases hxk : x k = true
    · have hk : k ∈ S2 := by simp [S2, hxk]
      simp [hxk, Finset.card_erase_add_one hk]
    · have hk : k ∉ S2 := by simp [S2, hxk]
      simp [hxk, Finset.erase_eq_of_notMem hk]
  rw [hrest] at hc1
  cases hxk : x k <;> cases hc : c
  · simp only [hxk, hc, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
    rw [hc1, hc2]; simp
  · simp only [hxk, hc, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
    rw [hc1, hc2]; simp only [Bool.xor_true, Bool.xor_false]
    have : ((S2.erase k).card + 1) % 2 = 1 ↔ ¬ (S2.erase k).card % 2 = 1 := by omega
    by_cases hp : (S2.erase k).card % 2 = 1 <;> simp [this, hp]
  · simp only [hxk, hc, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
    rw [hc1, hc2]; simp only [Bool.xor_false, Bool.xor_true]
    have : ((S2.erase k).card + 1) % 2 = 1 ↔ ¬ (S2.erase k).card % 2 = 1 := by omega
    by_cases hp : (S2.erase k).card % 2 = 1 <;> simp [this, hp]
  · simp only [hxk, hc, ↓reduceIte] at hc1 hc2 ⊢
    rw [hc1, hc2]; simp

lemma parityBool_insertBit {n : ℕ} (k : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    parityBool (insertBit k c y) = xor (parityBool y) c := by
  unfold parityBool
  have h1 : (List.ofFn (insertBit k c y)).count true =
      (Finset.univ.filter fun t : Fin (n + 1) => insertBit k c y t = true).card := by
    rw [List.count_ofFn]
  have h2 : (List.ofFn y).count true =
      (Finset.univ.filter fun t : Fin n => y t = true).card := by
    rw [List.count_ofFn]
  rw [h1, h2]
  set S1 := Finset.univ.filter fun t : Fin (n + 1) => insertBit k c y t = true
  set S2 := Finset.univ.filter fun t : Fin n => y t = true
  have himg : S1.erase k = S2.image (Fin.succAbove k) := by
    ext t
    simp only [S1, S2, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨hne, ht⟩
      refine ⟨dropFin k t hne, ?_, ?_⟩
      · rw [← insertBit_dropFin k t hne c y]; exact ht
      · unfold dropFin
        by_cases hlt : t.val < k.val
        · simp only [hlt, ↓reduceDIte]
          ext; simp [Fin.succAbove, Fin.lt_def, hlt]
        · simp only [hlt, ↓reduceDIte]
          have hnv : t.val ≠ k.val := fun heq => hne (Fin.ext heq)
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
          split_ifs with h2' <;> simp <;> omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Fin.succAbove_ne k j, ?_⟩
      unfold insertBit
      rw [Fin.insertNth_apply_succAbove]
      exact hj
  have hcard_er : (S1.erase k).card = S2.card := by
    rw [himg, Finset.card_image_of_injective S2 (Fin.succAbove_right_injective)]
  have hc1 : S1.card = S2.card + if c = true then 1 else 0 := by
    rw [← hcard_er]
    by_cases hc : c = true
    · have hk : k ∈ S1 := by simp [S1, insertBit_self, hc]
      simp [hc, Finset.card_erase_add_one hk]
    · have hk : k ∉ S1 := by simp [S1, insertBit_self, hc]
      simp [hc, Finset.erase_eq_of_notMem hk]
  cases hc : c
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
    rw [hc1]; simp
  · simp only [hc, ↓reduceIte] at hc1 ⊢
    rw [hc1]; simp only [Bool.xor_true]
    have : (S2.card + 1) % 2 = 1 ↔ ¬ S2.card % 2 = 1 := by omega
    by_cases hp : S2.card % 2 = 1 <;> simp [this, hp]

lemma parity_not_const {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (b : Bool)
    (hComp : ComputesParity n C b) (v : Bool) :
    ∃ x : Fin n → Bool, wireVal C x C.output ≠ v := by
  let x0 : Fin n → Bool := fun _ => false
  let k0 : Fin n := ⟨0, by omega⟩
  by_cases h0 : wireVal C x0 C.output = v
  · refine ⟨Function.update x0 k0 true, ?_⟩
    rw [hComp, parityBool_update]
    have hcomp0 := hComp x0
    rw [h0] at hcomp0
    simp only [x0, Bool.false_xor] at hcomp0 ⊢
    cases hv : v <;> cases hb : b <;> cases hp : parityBool (fun _ : Fin n => false) <;>
      simp [hv, hb, hp] at hcomp0 ⊢
  · exact ⟨x0, h0⟩

lemma outdeg_pos_lit_ge_one {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (k : Fin n) :
    1 ≤ outdeg n C k.val := by
  by_contra h0
  have hz : outdeg n C k.val = 0 := by omega
  have hbar : ∀ a : Fin n → Bool, a k = false →
      ∀ w : ℕ, w ≠ k.val → wireVal C (Function.update a k true) w = true → wireVal C a w = true := by
    intro a hak
    apply monotone_of_barrier C hMon (Function.update a k true) a (fun w => w ≠ k.val)
    · intro u hu hne hwa
      by_cases hlt : u < n
      · rw [wireVal_pos_lit C _ ⟨u, hlt⟩] at hwa
        rw [wireVal_pos_lit C _ ⟨u, hlt⟩]
        have hku : (⟨u, hlt⟩ : Fin n) ≠ k := fun heq => hne (congrArg Fin.val heq)
        rw [Function.update_of_ne hku] at hwa
        exact hwa
      · set r := u - n
        have hr : r < n := by omega
        have hu_eq : u = n + r := by omega
        rw [hu_eq] at hwa ⊢
        rw [wireVal_neg_lit C _ ⟨r, hr⟩] at hwa
        rw [wireVal_neg_lit C _ ⟨r, hr⟩]
        by_cases hrk : (⟨r, hr⟩ : Fin n) = k
        · rw [hrk, Function.update_self] at hwa; simp at hwa
        · rw [Function.update_of_ne hrk] at hwa; exact hwa
    · intro g hg _
      right
      intro u hu heq
      rw [heq] at hu
      have hpos : 0 < (inBoundUses n C g).count k.val := List.count_pos_iff.mpr hu
      have hle : (inBoundUses n C g).count k.val ≤ outdeg n C k.val := by
        unfold outdeg
        exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count k.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg)
      omega
  let m : Fin n := if hk0 : k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hmk : m ≠ k := by
    dsimp only [m]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    · simp only [hk0, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  have hout : C.output ≠ k.val := by
    intro heq
    have h1 := hComp (fun _ => false)
    have h2 := hComp (Function.update (fun _ => false) m true)
    rw [heq, wireVal_pos_lit] at h1 h2
    rw [Function.update_of_ne (Ne.symm hmk)] at h2
    rw [parityBool_update] at h2
    simp only [Bool.false_xor] at h1 h2
    cases hb : b <;> cases hp : parityBool (fun _ : Fin n => false) <;> simp [hb, hp] at h1 h2
  let a0 : Fin n → Bool := fun _ => false
  let a1 : Fin n → Bool := Function.update a0 m true
  have ha0k : a0 k = false := rfl
  have ha1k : a1 k = false := by simp [a1, a0, Ne.symm hmk]
  by_cases h0f : wireVal C a0 C.output = false
  · have hup : wireVal C (Function.update a0 k true) C.output = true := by
      rw [hComp, parityBool_update]
      have h0c := hComp a0
      rw [h0f] at h0c
      simp only [ha0k, Bool.false_xor] at h0c ⊢
      cases hb : b <;> cases hp : parityBool a0 <;> simp [hb, hp] at h0c ⊢
    have hc := hbar a0 ha0k C.output hout hup
    rw [h0f] at hc
    exact Bool.false_ne_true hc
  · have h0t : wireVal C a0 C.output = true := Bool.eq_true_of_not_eq_false h0f
    have h1f : wireVal C a1 C.output = false := by
      rw [hComp, parityBool_update]
      have h0c := hComp a0
      rw [h0t] at h0c
      simp only [a0, Bool.false_xor] at h0c ⊢
      cases hb : b <;> cases hp : parityBool (fun _ : Fin n => false) <;> simp [hb, hp] at h0c ⊢
    have hup : wireVal C (Function.update a1 k true) C.output = true := by
      rw [hComp, parityBool_update]
      have h1c := hComp a1
      rw [h1f] at h1c
      simp only [ha1k, Bool.false_xor] at h1c ⊢
      cases hb : b <;> cases hp : parityBool a1 <;> simp [hb, hp] at h1c ⊢
    have hc := hbar a1 ha1k C.output hout hup
    rw [h1f] at hc
    exact Bool.false_ne_true hc

lemma outdeg_neg_lit_ge_one {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (k : Fin n) :
    1 ≤ outdeg n C (n + k.val) := by
  by_contra h0
  have hz : outdeg n C (n + k.val) = 0 := by omega
  have hbar : ∀ a : Fin n → Bool, a k = false →
      ∀ w : ℕ, w ≠ n + k.val → wireVal C a w = true → wireVal C (Function.update a k true) w = true := by
    intro a hak
    apply monotone_of_barrier C hMon a (Function.update a k true) (fun w => w ≠ n + k.val)
    · intro u hu hne hwa
      by_cases hlt : u < n
      · rw [wireVal_pos_lit C _ ⟨u, hlt⟩] at hwa
        rw [wireVal_pos_lit C _ ⟨u, hlt⟩]
        by_cases huk : (⟨u, hlt⟩ : Fin n) = k
        · rw [huk, hak] at hwa; exact Bool.false_ne_true hwa |>.elim
        · rw [Function.update_of_ne huk]; exact hwa
      · set r := u - n
        have hr : r < n := by omega
        have hu_eq : u = n + r := by omega
        rw [hu_eq] at hne hwa ⊢
        rw [wireVal_neg_lit C _ ⟨r, hr⟩] at hwa
        rw [wireVal_neg_lit C _ ⟨r, hr⟩]
        have hrk : (⟨r, hr⟩ : Fin n) ≠ k := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        rw [Function.update_of_ne hrk]; exact hwa
    · intro g hg _
      right
      intro u hu heq
      rw [heq] at hu
      have hpos : 0 < (inBoundUses n C g).count (n + k.val) := List.count_pos_iff.mpr hu
      have hle : (inBoundUses n C g).count (n + k.val) ≤ outdeg n C (n + k.val) := by
        unfold outdeg
        exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count (n + k.val))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg)
      omega
  let m : Fin n := if hk0 : k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hmk : m ≠ k := by
    dsimp only [m]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega
    · simp only [hk0, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; simp at this; omega
  have hout : C.output ≠ n + k.val := by
    intro heq
    have h1 := hComp (fun _ => false)
    have h2 := hComp (Function.update (fun _ => false) m true)
    rw [heq, wireVal_neg_lit] at h1 h2
    rw [Function.update_of_ne (Ne.symm hmk)] at h2
    rw [parityBool_update] at h2
    simp only [Bool.false_xor] at h1 h2
    cases hb : b <;> cases hp : parityBool (fun _ : Fin n => false) <;> simp [hb, hp] at h1 h2
  let a0 : Fin n → Bool := fun _ => false
  let a1 : Fin n → Bool := Function.update a0 m true
  have ha0k : a0 k = false := rfl
  have ha1k : a1 k = false := by simp [a1, a0, Ne.symm hmk]
  by_cases h0t : wireVal C a0 C.output = true
  · have hup : wireVal C (Function.update a0 k true) C.output = false := by
      rw [hComp, parityBool_update]
      have h0c := hComp a0
      rw [h0t] at h0c
      simp only [ha0k, Bool.false_xor] at h0c ⊢
      cases hb : b <;> cases hp : parityBool a0 <;> simp [hb, hp] at h0c ⊢
    have hc := hbar a0 ha0k C.output hout h0t
    rw [hup] at hc
    exact Bool.false_ne_true hc
  · have h0f : wireVal C a0 C.output = false := Bool.eq_false_iff.mpr h0t
    have h1t : wireVal C a1 C.output = true := by
      rw [hComp, parityBool_update]
      have h0c := hComp a0
      rw [h0f] at h0c
      simp only [a0, Bool.false_xor] at h0c ⊢
      cases hb : b <;> cases hp : parityBool (fun _ : Fin n => false) <;> simp [hb, hp] at h0c ⊢
    have hup : wireVal C (Function.update a1 k true) C.output = false := by
      rw [hComp, parityBool_update]
      have h1c := hComp a1
      rw [h1t] at h1c
      simp only [ha1k, Bool.false_xor] at h1c ⊢
      cases hb : b <;> cases hp : parityBool a1 <;> simp [hb, hp] at h1c ⊢
    have hc := hbar a1 ha1k C.output hout h1t
    rw [hup] at hc
    exact Bool.false_ne_true hc

lemma sum_count_eq_length (L : List ℕ) (S : Finset ℕ) (hS : ∀ u ∈ L, u ∈ S) :
    S.sum (fun u => L.count u) = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ S := hS a (List.mem_cons_self ..)
    have ht : ∀ u ∈ t, u ∈ S := fun u hu => hS u (List.mem_cons_of_mem a hu)
    simp only [List.count_cons, Finset.sum_add_distrib, List.length_cons]
    rw [ih ht]
    have h1 : S.sum (fun u => if a == u then 1 else 0) = 1 := by
      have hconv : S.sum (fun u => if a == u then 1 else 0) = S.sum (fun u => if a = u then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : a = u <;> simp [h]
      rw [hconv, Finset.sum_ite_eq]
      simp only [ha, ↓reduceIte]
    rw [h1]

lemma dag_sum_bound (n : ℕ) (C : Circuit) (hMon : Monotone2 C) :
    (Finset.range (2 * n + C.size)).sum (outdeg n C) ≤ 2 * C.size := by
  unfold outdeg
  rw [Finset.sum_comm]
  have hle : ∀ g ∈ Finset.range C.size,
      (Finset.range (2 * n + C.size)).sum (fun u => (inBoundUses n C g).count u) ≤ 2 := by
    intro g hg
    rw [Finset.mem_range] at hg
    have hsub : ∀ u ∈ inBoundUses n C g, u ∈ Finset.range (2 * n + C.size) := by
      intro u hu
      unfold inBoundUses at hu
      rw [List.mem_filter] at hu
      have hlt : u < 2 * n + g := of_decide_eq_true hu.2
      exact Finset.mem_range.mpr (by omega)
    rw [sum_count_eq_length (inBoundUses n C g) (Finset.range (2 * n + C.size)) hsub]
    have hflt : (inBoundUses n C g).length ≤ (C.gates.getD g ⟨GateOp.or, []⟩).inputs.length :=
      List.length_filter_le _ _
    have hmem : C.gates.getD g ⟨GateOp.or, []⟩ ∈ C.gates := by
      have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
      rw [this]
      exact List.getElem_mem hg
    have hm := (hMon _ hmem).2
    omega
  calc
    (Finset.range C.size).sum (fun g => (Finset.range (2 * n + C.size)).sum (fun u => (inBoundUses n C g).count u))
        ≤ (Finset.range C.size).sum (fun _ => 2) := Finset.sum_le_sum hle
    _ = 2 * C.size := by simp [Nat.mul_comm]

lemma firstUser_spec (n : ℕ) (C : Circuit) (u : ℕ) (h1 : outdeg n C u = 1) :
    ∃ g : ℕ, g < C.size ∧ firstUser n C u = 2 * n + g ∧ u < 2 * n + g ∧
      u ∈ inBoundUses n C g ∧ (inBoundUses n C g).count u = 1 ∧
      ∀ g' : ℕ, g' < C.size → u ∈ inBoundUses n C g' → g' = g := by
  have hne0 : (Finset.range C.size).sum (fun g => (inBoundUses n C g).count u) ≠ 0 := by
    unfold outdeg at h1
    omega
  obtain ⟨g, hg_mem, hcnt_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  rw [Finset.mem_range] at hg_mem
  have hpos : 0 < (inBoundUses n C g).count u := Nat.pos_of_ne_zero hcnt_ne
  have hu_mem : u ∈ inBoundUses n C g := List.count_pos_iff.mp hpos
  have hu_lt : u < 2 * n + g := by
    unfold inBoundUses at hu_mem
    rw [List.mem_filter] at hu_mem
    exact of_decide_eq_true hu_mem.2
  have hcnt_le : (inBoundUses n C g).count u ≤ 1 := by
    rw [← h1]
    unfold outdeg
    exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg_mem)
  have hcnt_eq : (inBoundUses n C g).count u = 1 := by omega
  have huniq : ∀ g' : ℕ, g' < C.size → u ∈ inBoundUses n C g' → g' = g := by
    intro g' hg' hu'
    by_contra hne
    have hpos' : 0 < (inBoundUses n C g').count u := List.count_pos_iff.mpr hu'
    have hsub : ({g, g'} : Finset ℕ) ⊆ Finset.range C.size := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> assumption
    have hsum : ({g, g'} : Finset ℕ).sum (fun x => (inBoundUses n C x).count u) ≤ outdeg n C u := by
      unfold outdeg
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne)] at hsum
    omega
  have hfu : firstUser n C u = 2 * n + g := by
    unfold firstUser
    cases hfind : (List.range C.size).find? (fun g' => decide (u ∈ inBoundUses n C g')) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind g (List.mem_range.mpr hg_mem)
      simp [hu_mem] at hnone
    | some g0 =>
      have hg0_mem : g0 ∈ List.range C.size := List.mem_of_find?_eq_some hfind
      have hg0_pred : decide (u ∈ inBoundUses n C g0) = true :=
        List.find?_some (p := fun g' => decide (u ∈ inBoundUses n C g')) hfind
      have hg0_eq : g0 = g := huniq g0 (List.mem_range.mp hg0_mem) (of_decide_eq_true hg0_pred)
      rw [hg0_eq]
  exact ⟨g, hg_mem, hfu, hu_lt, hu_mem, hcnt_eq, huniq⟩

def evalSym {m : ℕ} (C : Circuit) (y : Fin m → Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr u => wireVal C y u

def isAndOp : GateOp → Bool
  | GateOp.and => true
  | _ => false

def simpGate (op : GateOp) (ins : List (Bool ⊕ ℕ)) (nextWire : ℕ) :
    (Bool ⊕ ℕ) × Option Gate :=
  match ins with
  | [] => (Sum.inl (isAndOp op), none)
  | [s1] => (s1, none)
  | [s1, s2] =>
    match s1, s2 with
    | Sum.inl b, s =>
      match op with
      | GateOp.and => if b then (s, none) else (Sum.inl false, none)
      | _ => if b then (Sum.inl true, none) else (s, none)
    | s, Sum.inl b =>
      match op with
      | GateOp.and => if b then (s, none) else (Sum.inl false, none)
      | _ => if b then (Sum.inl true, none) else (s, none)
    | Sum.inr u1, Sum.inr u2 =>
      if u1 = u2 then (Sum.inr u1, none)
      else (Sum.inr nextWire, some ⟨op, [u1, u2]⟩)
  | _ => (Sum.inl false, none)

def simpStep (n m : ℕ) (C : Circuit) (override : ℕ → Option (Bool ⊕ ℕ))
    (g : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) : List (Bool ⊕ ℕ) × List Gate :=
  let st := acc.1
  let gs := acc.2
  match override g with
  | some (Sum.inl b) => (st ++ [Sum.inl b], gs)
  | some (Sum.inr u) =>
    let v := if u < 2 * n + g then st.getD u (Sum.inl false) else Sum.inl false
    (st ++ [v], gs)
  | none =>
    let gt := C.gates.getD g ⟨GateOp.or, []⟩
    let ins := gt.inputs.map fun u =>
      if u < 2 * n + g then st.getD u (Sum.inl false) else Sum.inl false
    let res := simpGate gt.op ins (2 * m + gs.length)
    match res.2 with
    | none => (st ++ [res.1], gs)
    | some newGt => (st ++ [res.1], gs ++ [newGt])

def simpPrefix (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) : ℕ → List (Bool ⊕ ℕ) × List Gate
  | 0 => (init, [])
  | k + 1 => simpStep n m C override k (simpPrefix n m C init override k)

lemma simpStep_st_length (n m : ℕ) (C : Circuit) (override : ℕ → Option (Bool ⊕ ℕ))
    (g : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (simpStep n m C override g acc).1.length = acc.1.length + 1 := by
  unfold simpStep
  cases override g with
  | some v =>
    cases v <;> simp
  | none =>
    dsimp only
    cases (simpGate _ _ _).2 <;> simp

lemma simpPrefix_st_length (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (hinit : init.length = 2 * n) (k : ℕ) :
    (simpPrefix n m C init override k).1.length = 2 * n + k := by
  induction k with
  | zero => simp [simpPrefix, hinit]
  | succ k ih =>
    simp only [simpPrefix, simpStep_st_length, ih]
    omega

lemma simpStep_st_prefix (n m : ℕ) (C : Circuit) (override : ℕ → Option (Bool ⊕ ℕ))
    (g : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) (w : ℕ) (hw : w < acc.1.length) :
    (simpStep n m C override g acc).1.getD w (Sum.inl false) = acc.1.getD w (Sum.inl false) := by
  unfold simpStep
  cases override g with
  | some v =>
    cases v <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]
  | none =>
    dsimp only
    cases (simpGate _ _ _).2 <;> simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

lemma simpPrefix_st_mono (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (hinit : init.length = 2 * n)
    (k1 k2 : ℕ) (hle : k1 ≤ k2) (w : ℕ) (hw : w < 2 * n + k1) :
    (simpPrefix n m C init override k2).1.getD w (Sum.inl false) =
      (simpPrefix n m C init override k1).1.getD w (Sum.inl false) := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; rfl
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; rfl
    · have hle' : k1 ≤ k2 := by omega
      have hlen : w < (simpPrefix n m C init override k2).1.length := by
        rw [simpPrefix_st_length n m C init override hinit k2]; omega
      rw [simpPrefix, simpStep_st_prefix n m C override k2 _ w hlen, ih hle']

lemma simpStep_gs_eq (n m : ℕ) (C : Circuit) (override : ℕ → Option (Bool ⊕ ℕ))
    (g : ℕ) (acc : List (Bool ⊕ ℕ) × List Gate) :
    (simpStep n m C override g acc).2 = acc.2 ∨
    ∃ newGt : Gate, (simpStep n m C override g acc).2 = acc.2 ++ [newGt] := by
  unfold simpStep
  cases override g with
  | some v => cases v <;> exact Or.inl rfl
  | none =>
    dsimp only
    cases h : (simpGate _ _ _).2 with
    | none => exact Or.inl rfl
    | some newGt => exact Or.inr ⟨newGt, rfl⟩

lemma simpPrefix_gs_prefix (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (k1 k2 : ℕ) (hle : k1 ≤ k2) :
    ∃ rest : List Gate, (simpPrefix n m C init override k2).2 =
      (simpPrefix n m C init override k1).2 ++ rest := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; exact ⟨[], by simp⟩
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; exact ⟨[], by simp⟩
    · obtain ⟨rest, hrest⟩ := ih (by omega)
      rcases simpStep_gs_eq n m C override k2 (simpPrefix n m C init override k2) with hsame | ⟨ng, hadd⟩
      · exact ⟨rest, by rw [simpPrefix, hsame, hrest]⟩
      · exact ⟨rest ++ [ng], by rw [simpPrefix, hadd, hrest, List.append_assoc]⟩

def isElim (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (g : ℕ) : Bool :=
  decide ((simpPrefix n m C init override (g + 1)).2.length =
    (simpPrefix n m C init override g).2.length)

lemma simpPrefix_size_add_elim (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (k : ℕ) :
    (simpPrefix n m C init override k).2.length +
      (Finset.range k).sum (fun g => if isElim n m C init override g then 1 else 0) = k := by
  induction k with
  | zero => simp [simpPrefix]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases simpStep_gs_eq n m C override k (simpPrefix n m C init override k) with hsame | ⟨ng, hadd⟩
    · have hlen : (simpPrefix n m C init override (k + 1)).2.length =
          (simpPrefix n m C init override k).2.length := by
        rw [simpPrefix, hsame]
      have hel : isElim n m C init override k = true := by simp [isElim, hlen]
      rw [hlen, hel]
      simp only [↓reduceIte]
      omega
    · have hlen : (simpPrefix n m C init override (k + 1)).2.length =
          (simpPrefix n m C init override k).2.length + 1 := by
        rw [simpPrefix, hadd, List.length_append, List.length_singleton]
      have hel : isElim n m C init override k = false := by
        simp only [isElim, decide_eq_false_iff_not]; omega
      rw [hlen, hel]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

lemma simpPrefix_size_le_of_elim_set (n m : ℕ) (C : Circuit) (init : List (Bool ⊕ ℕ))
    (override : ℕ → Option (Bool ⊕ ℕ)) (E : Finset ℕ)
    (hE_sub : ∀ g ∈ E, g < C.size)
    (hE_elim : ∀ g ∈ E, isElim n m C init override g = true) :
    (simpPrefix n m C init override C.size).2.length + E.card ≤ C.size := by
  have htot := simpPrefix_size_add_elim n m C init override C.size
  have hsub : E ⊆ Finset.range C.size := fun g hg => Finset.mem_range.mpr (hE_sub g hg)
  have hsum : E.card ≤ (Finset.range C.size).sum (fun g => if isElim n m C init override g then 1 else 0) := by
    have h1 : E.card = E.sum (fun g => if isElim n m C init override g then 1 else 0) := by
      have : E.sum (fun g => if isElim n m C init override g then 1 else 0) = E.sum (fun _ => 1) := by
        apply Finset.sum_congr rfl
        intro g hg
        simp [hE_elim g hg]
      rw [this]; simp
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  omega

lemma simpGate_sound {m : ℕ} (gs : List Gate) (y : Fin m → Bool)
    (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (ins : List (Bool ⊕ ℕ)) (hlen : ins.length ≤ 2)
    (hbd : ∀ u : ℕ, Sum.inr u ∈ ins → u < 2 * m + gs.length) :
    let res := simpGate op ins (2 * m + gs.length)
    (∀ u : ℕ, res.1 = Sum.inr u → u < 2 * m + (match res.2 with | none => gs.length | some _ => gs.length + 1)) ∧
    (∀ ng : Gate, res.2 = some ng → ng.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ ng.inputs.length ≤ 2) ∧
    evalSym ⟨match res.2 with | none => gs | some ng => gs ++ [ng], 0⟩ y res.1 =
      op.eval (ins.map (evalSym ⟨gs, 0⟩ y)) := by
  cases ins with
  | nil =>
    dsimp only [simpGate]
    refine ⟨(by intro u hu; cases hu), (by intro ng hng; cases hng), ?_⟩
    rcases hop with rfl | rfl <;> simp [evalSym, GateOp.eval, isAndOp]
  | cons s1 rest =>
    cases rest with
    | nil =>
      dsimp only [simpGate]
      refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
      · intro u hu; exact hbd u (by simp [hu])
      · rcases hop with rfl | rfl <;> simp [evalSym, GateOp.eval]
    | cons s2 rest2 =>
      cases rest2 with
      | cons s3 rest3 => simp at hlen
      | nil =>
        cases s1 with
        | inl b1 =>
          dsimp only [simpGate]
          rcases hop with rfl | rfl
          · cases b1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨(by intro u hu; cases hu), (by intro ng hng; cases hng), ?_⟩
              simp [evalSym, GateOp.eval]
            · simp only [↓reduceIte]
              refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
              · intro u hu; exact hbd u (by simp [hu])
              · simp [evalSym, GateOp.eval]
          · cases b1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
              · intro u hu; exact hbd u (by simp [hu])
              · simp [evalSym, GateOp.eval]
            · simp only [↓reduceIte]
              refine ⟨(by intro u hu; cases hu), (by intro ng hng; cases hng), ?_⟩
              simp [evalSym, GateOp.eval]
        | inr u1 =>
          cases s2 with
          | inl b2 =>
            dsimp only [simpGate]
            rcases hop with rfl | rfl
            · cases b2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨(by intro u hu; cases hu), (by intro ng hng; cases hng), ?_⟩
                simp [evalSym, GateOp.eval]
              · simp only [↓reduceIte]
                refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
                · intro u hu; exact hbd u (by simp [hu])
                · simp [evalSym, GateOp.eval]
            · cases b2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
                · intro u hu; exact hbd u (by simp [hu])
                · simp [evalSym, GateOp.eval]
              · simp only [↓reduceIte]
                refine ⟨(by intro u hu; cases hu), (by intro ng hng; cases hng), ?_⟩
                simp [evalSym, GateOp.eval]
          | inr u2 =>
            dsimp only [simpGate]
            by_cases heq : u1 = u2
            · simp only [heq, ↓reduceIte]
              refine ⟨?_, (by intro ng hng; cases hng), ?_⟩
              · intro u hu; exact hbd u (by simp [heq, hu])
              · rcases hop with rfl | rfl <;> simp [evalSym, GateOp.eval]
            · simp only [heq, ↓reduceIte]
              have hu1 : u1 < 2 * m + gs.length := hbd u1 (by simp)
              have hu2 : u2 < 2 * m + gs.length := hbd u2 (by simp)
              refine ⟨?_, ?_, ?_⟩
              · intro u hu
                cases hu
                exact Nat.lt_succ_self (2 * m + gs.length)
              · intro ng hng
                cases hng
                exact ⟨hop, by simp⟩
              · dsimp only [evalSym]
                let ng : Gate := ⟨op, [u1, u2]⟩
                have hg_lt : gs.length < (⟨gs ++ [ng], 0⟩ : Circuit).size := by
                  simp [Circuit.size]
                change wireVal ⟨gs ++ [ng], 0⟩ y (2 * m + gs.length) =
                  op.eval (List.map (evalSym ⟨gs, 0⟩ y) [Sum.inr u1, Sum.inr u2])
                rw [wireVal_gate ⟨gs ++ [ng], 0⟩ y gs.length hg_lt]
                have hget : (gs ++ [ng]).getD gs.length ⟨GateOp.or, []⟩ = ng := by
                  simp [List.getD_eq_getElem?_getD]
                rw [hget]
                simp only [ng, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte]
                rw [wireVal_append_prefix gs [ng] 0 0 y u1 hu1]
                rw [wireVal_append_prefix gs [ng] 0 0 y u2 hu2]
                rfl

lemma simpPrefix_sound {n m : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (init : List (Bool ⊕ ℕ)) (hinit_len : init.length = 2 * n)
    (hinit_bd : ∀ w : ℕ, w < 2 * n → ∀ u : ℕ, init.getD w (Sum.inl false) = Sum.inr u → u < 2 * m)
    (override : ℕ → Option (Bool ⊕ ℕ))
    (embed : (Fin m → Bool) → (Fin n → Bool))
    (hinit_val : ∀ y : Fin m → Bool, ∀ w : ℕ, w < 2 * n →
      evalSym ⟨[], 0⟩ y (init.getD w (Sum.inl false)) = wireVal C (embed y) w)
    (hov_val : ∀ g : ℕ, g < C.size → ∀ v : Bool ⊕ ℕ, override g = some v →
      (∀ u : ℕ, v = Sum.inr u → u < 2 * n + g) ∧
      ∀ y : Fin m → Bool,
        (match v with | Sum.inl b => b | Sum.inr u => wireVal C (embed y) u) =
          wireVal C (embed y) (2 * n + g)) :
    ∀ k : ℕ, k ≤ C.size →
      let st := (simpPrefix n m C init override k).1
      let gs := (simpPrefix n m C init override k).2
      Monotone2 ⟨gs, 0⟩ ∧
      (∀ w : ℕ, w < 2 * n + k → ∀ u : ℕ, st.getD w (Sum.inl false) = Sum.inr u → u < 2 * m + gs.length) ∧
      (∀ y : Fin m → Bool, ∀ w : ℕ, w < 2 * n + k →
        evalSym ⟨gs, 0⟩ y (st.getD w (Sum.inl false)) = wireVal C (embed y) w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by intro g hg; simp [simpPrefix] at hg, ?_, ?_⟩
    · intro w hw u hu
      simpa [simpPrefix] using hinit_bd w hw u hu
    · intro y w hw
      simpa [simpPrefix] using hinit_val y w hw
  | succ k ih =>
    intro hk
    obtain ⟨hMonK, hbdK, hvalK⟩ := ih (by omega)
    set stK := (simpPrefix n m C init override k).1
    set gsK := (simpPrefix n m C init override k).2
    have hstK_len : stK.length = 2 * n + k := simpPrefix_st_length n m C init override hinit_len k
    have hk_lt : k < C.size := by omega
    dsimp only [simpPrefix, simpStep]
    cases hov : override k with
    | some v =>
      obtain ⟨hv_lt, hv_val⟩ := hov_val k hk_lt v hov
      cases v with
      | inl b =>
        dsimp only
        refine ⟨hMonK, ?_, ?_⟩
        · intro w hw u hu
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < (simpPrefix n m C init override k).1.length := by
              rw [simpPrefix_st_length n m C init override hinit_len k]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
            exact hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : (simpPrefix n m C init override k).1.length ≤ 2 * n + k := by
              rw [simpPrefix_st_length n m C init override hinit_len k]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
            simp [simpPrefix_st_length n m C init override hinit_len k] at hu
        · intro y w hw
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < (simpPrefix n m C init override k).1.length := by
              rw [simpPrefix_st_length n m C init override hinit_len k]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
            exact hvalK y w hw_lt
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : (simpPrefix n m C init override k).1.length ≤ 2 * n + k := by
              rw [simpPrefix_st_length n m C init override hinit_len k]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
            simp only [simpPrefix_st_length n m C init override hinit_len k,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, evalSym]
            exact hv_val y
      | inr u0 =>
        dsimp only
        have hu0_lt : u0 < 2 * n + k := hv_lt u0 rfl
        refine ⟨hMonK, ?_, ?_⟩
        · intro w hw u hu
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < (simpPrefix n m C init override k).1.length := by
              rw [simpPrefix_st_length n m C init override hinit_len k]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
            exact hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : (simpPrefix n m C init override k).1.length ≤ 2 * n + k := by
              rw [simpPrefix_st_length n m C init override hinit_len k]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
            simp only [simpPrefix_st_length n m C init override hinit_len k,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hu0_lt, ↓reduceIte] at hu
            exact hbdK u0 hu0_lt u hu
        · intro y w hw
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < (simpPrefix n m C init override k).1.length := by
              rw [simpPrefix_st_length n m C init override hinit_len k]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
            exact hvalK y w hw_lt
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : (simpPrefix n m C init override k).1.length ≤ 2 * n + k := by
              rw [simpPrefix_st_length n m C init override hinit_len k]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
            simp only [simpPrefix_st_length n m C init override hinit_len k,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hu0_lt, ↓reduceIte]
            rw [hvalK y u0 hu0_lt]
            exact hv_val y
    | none =>
      dsimp only
      set gt := C.gates.getD k ⟨GateOp.or, []⟩
      have hgt_mem : gt ∈ C.gates := by
        have : gt = C.gates[k]'hk_lt := by
          simp [gt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
        rw [this]
        exact List.getElem_mem hk_lt
      have hgt_mon := hMon gt hgt_mem
      set ins := gt.inputs.map fun u => if u < 2 * n + k then stK.getD u (Sum.inl false) else Sum.inl false
      have hins_len : ins.length ≤ 2 := by simp [ins, hgt_mon.2]
      have hins_bd : ∀ u : ℕ, Sum.inr u ∈ ins → u < 2 * m + gsK.length := by
        intro u hu
        simp only [ins, List.mem_map] at hu
        rcases hu with ⟨z, _, hz⟩
        by_cases hzl : z < 2 * n + k
        · simp only [hzl, ↓reduceIte] at hz
          exact hbdK z hzl u hz
        · simp only [hzl, ↓reduceIte] at hz
          cases hz
      have hsg := fun y => simpGate_sound gsK y gt.op hgt_mon.1 ins hins_len hins_bd
      cases hres : (simpGate gt.op ins (2 * m + gsK.length)).2 with
      | none =>
        dsimp only
        refine ⟨hMonK, ?_, ?_⟩
        · intro w hw u hu
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < stK.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
            exact hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : stK.length ≤ 2 * n + k := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
            simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hu
            have h1 := (hsg (fun _ => false)).1 u hu
            rw [hres] at h1
            exact h1
        · intro y w hw
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < stK.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
            exact hvalK y w hw_lt
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : stK.length ≤ 2 * n + k := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
            simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have h3 := (hsg y).2.2
            rw [hres] at h3
            rw [h3, wireVal_gate C (embed y) k hk_lt]
            change gt.op.eval (ins.map (evalSym ⟨gsK, 0⟩ y)) =
              gt.op.eval (gt.inputs.map fun u => if u < 2 * n + k then wireVal C (embed y) u else false)
            congr 1
            simp only [ins, List.map_map]
            apply List.map_congr_left
            intro u _
            dsimp only [Function.comp_apply]
            by_cases hul : u < 2 * n + k
            · simp only [hul, ↓reduceIte]
              exact hvalK y u hul
            · simp only [hul, ↓reduceIte, evalSym]
      | some ng =>
        dsimp only
        have hng_mon : ng.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ ng.inputs.length ≤ 2 :=
          (hsg (fun _ => false)).2.1 ng hres
        refine ⟨?_, ?_, ?_⟩
        · intro g' hg'
          simp only [List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hg' | rfl
          · exact hMonK g' hg'
          · exact hng_mon
        · intro w hw u hu
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < stK.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
            have hlt_u := hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
            dsimp only [gsK] at hlt_u
            simp only [List.length_append, List.length_singleton]; omega
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : stK.length ≤ 2 * n + k := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
            simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hu
            have h1 := (hsg (fun _ => false)).1 u hu
            rw [hres] at h1
            simp only [List.length_append, List.length_singleton]; exact h1
        · intro y w hw
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < stK.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
            have hval := hvalK y w hw_lt
            change evalSym ⟨gsK ++ [ng], 0⟩ y (stK.getD w (Sum.inl false)) = wireVal C (embed y) w
            cases hstw : stK.getD w (Sum.inl false) with
            | inl b =>
              rw [hstw] at hval; exact hval
            | inr u =>
              have hu_lt := hbdK w hw_lt u hstw
              rw [hstw] at hval
              dsimp only [evalSym] at hval ⊢
              rw [wireVal_append_prefix gsK [ng] 0 0 y u hu_lt]
              exact hval
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : stK.length ≤ 2 * n + k := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
            simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have h3 := (hsg y).2.2
            rw [hres] at h3
            rw [h3, wireVal_gate C (embed y) k hk_lt]
            change gt.op.eval (ins.map (evalSym ⟨gsK, 0⟩ y)) =
              gt.op.eval (gt.inputs.map fun u => if u < 2 * n + k then wireVal C (embed y) u else false)
            congr 1
            simp only [ins, List.map_map]
            apply List.map_congr_left
            intro u _
            dsimp only [Function.comp_apply]
            by_cases hul : u < 2 * n + k
            · simp only [hul, ↓reduceIte]
              exact hvalK y u hul
            · simp only [hul, ↓reduceIte, evalSym]

def idInit (n : ℕ) : List (Bool ⊕ ℕ) :=
  (List.range (2 * n)).map Sum.inr

lemma idInit_length (n : ℕ) : (idInit n).length = 2 * n := by
  simp [idInit]

lemma idInit_getD (n w : ℕ) (hw : w < 2 * n) :
    (idInit n).getD w (Sum.inl false) = Sum.inr w := by
  simp [idInit, List.getD_eq_getElem?_getD, hw]

lemma not_equiv_const_or_earlier {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (g0 : ℕ) (hg0 : g0 < C.size) (v : Bool ⊕ ℕ)
    (hv_lt : ∀ u : ℕ, v = Sum.inr u → u < 2 * n + g0)
    (hv_eq : ∀ x : Fin n → Bool, evalSym C x v = wireVal C x (2 * n + g0)) :
    False := by
  let ov : ℕ → Option (Bool ⊕ ℕ) := fun g => if g = g0 then some v else none
  have hsound := simpPrefix_sound C hMon (idInit n) (idInit_length n)
    (fun w hw u hu => by rw [idInit_getD n w hw] at hu; cases hu; exact hw)
    ov id
    (fun x w hw => by rw [idInit_getD n w hw]; dsimp only [evalSym, id_eq]
                      by_cases hln : w < n
                      · rw [wireVal_pos_lit ⟨[], 0⟩ x ⟨w, hln⟩, wireVal_pos_lit C x ⟨w, hln⟩]
                      · set r := w - n
                        have hr : r < n := by omega
                        have hweq : w = n + r := by omega
                        rw [hweq, wireVal_neg_lit ⟨[], 0⟩ x ⟨r, hr⟩, wireVal_neg_lit C x ⟨r, hr⟩])
    (fun g _ v' hv' => by
      dsimp only [ov] at hv'
      by_cases heq : g = g0
      · subst heq; simp only [↓reduceIte, Option.some.injEq] at hv'; cases hv'
        refine ⟨hv_lt, fun y => ?_⟩
        cases v with
        | inl c => exact hv_eq y
        | inr u => exact hv_eq y
      · simp [heq] at hv')
    C.size (le_refl _)
  obtain ⟨hMon', _, hval'⟩ := hsound
  set st := (simpPrefix n n C (idInit n) ov C.size).1
  set gs := (simpPrefix n n C (idInit n) ov C.size).2
  have hout_lt : C.output < 2 * n + C.size := by
    by_contra hge
    obtain ⟨x, hx⟩ := parity_not_const hn C b hComp false
    rw [wireVal_oob C x C.output (by omega)] at hx
    exact hx rfl
  have hout_sym : ∃ u : ℕ, st.getD C.output (Sum.inl false) = Sum.inr u := by
    cases hst : st.getD C.output (Sum.inl false) with
    | inl c =>
      exfalso
      obtain ⟨x, hx⟩ := parity_not_const hn C b hComp c
      have hv := hval' x C.output hout_lt
      rw [hst] at hv
      exact hx hv.symm
    | inr u => exact ⟨u, rfl⟩
  obtain ⟨out', hout'⟩ := hout_sym
  let C' : Circuit := ⟨gs, out'⟩
  have hComp' : ComputesParity n C' b := by
    intro x
    have hv := hval' x C.output hout_lt
    rw [hout'] at hv
    dsimp only [evalSym] at hv
    change wireVal C' x out' = xor (parityBool x) b
    have heq : wireVal C' x out' = wireVal ⟨gs, 0⟩ x out' := rfl
    rw [heq, hv]
    exact hComp x
  have hel : isElim n n C (idInit n) ov g0 = true := by
    simp only [isElim, simpPrefix, simpStep, ov, ↓reduceIte]
    cases v <;> simp
  have hsz := simpPrefix_size_le_of_elim_set n n C (idInit n) ov {g0}
    (by intro g hg; simp at hg; subst hg; exact hg0)
    (by intro g hg; simp at hg; subst hg; exact hel)
  have hle := hMin C' hMon' ⟨b, hComp'⟩
  change C.size ≤ (simpPrefix n n C (idInit n) ov C.size).2.length at hle
  simp only [Finset.card_singleton] at hsz
  omega

lemma strict_binary_of_min {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (g : ℕ) (hg : g < C.size) :
    ∃ u1 u2 : ℕ, (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2] ∧
      u1 < 2 * n + g ∧ u2 < 2 * n + g ∧ u1 ≠ u2 := by
  set gt := C.gates.getD g ⟨GateOp.or, []⟩
  have hgt_mem : gt ∈ C.gates := by
    have : gt = C.gates[g]'hg := by
      simp [gt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rw [this]
    exact List.getElem_mem hg
  have hgt_mon := hMon gt hgt_mem
  cases hinp : gt.inputs with
  | nil =>
    exfalso
    apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
      (Sum.inl (isAndOp gt.op)) (by intro u hu; cases hu)
    intro x
    rw [wireVal_gate C x g hg]
    change isAndOp gt.op = gt.op.eval (gt.inputs.map _)
    rw [hinp]
    rcases hgt_mon.1 with hop | hop <;> (rw [hop]; simp [GateOp.eval, isAndOp])
  | cons u1 rest =>
    cases rest with
    | nil =>
      exfalso
      by_cases hu1 : u1 < 2 * n + g
      · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
          (Sum.inr u1) (by intro u hu; cases hu; exact hu1)
        intro x
        rw [wireVal_gate C x g hg]
        change wireVal C x u1 = gt.op.eval (gt.inputs.map _)
        rw [hinp]
        rcases hgt_mon.1 with hop | hop <;> (rw [hop]; simp [GateOp.eval, hu1])
      · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
          (Sum.inl false) (by intro u hu; cases hu)
        intro x
        rw [wireVal_gate C x g hg]
        change false = gt.op.eval (gt.inputs.map _)
        rw [hinp]
        rcases hgt_mon.1 with hop | hop <;> (rw [hop]; simp [GateOp.eval, hu1])
    | cons u2 rest2 =>
      cases rest2 with
      | cons u3 rest3 =>
        have hlen := hgt_mon.2; rw [hinp] at hlen; simp at hlen
      | nil =>
        have hu1 : u1 < 2 * n + g := by
          by_contra hge
          rcases hgt_mon.1 with hop | hop
          · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
              (Sum.inl false) (by intro u hu; cases hu)
            intro x
            rw [wireVal_gate C x g hg]
            change false = gt.op.eval (gt.inputs.map _)
            rw [hinp, hop]; simp [GateOp.eval, hge]
          · by_cases hu2 : u2 < 2 * n + g
            · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
                (Sum.inr u2) (by intro u hu; cases hu; exact hu2)
              intro x
              rw [wireVal_gate C x g hg]
              change wireVal C x u2 = gt.op.eval (gt.inputs.map _)
              rw [hinp, hop]; simp [GateOp.eval, hge, hu2]
            · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
                (Sum.inl false) (by intro u hu; cases hu)
              intro x
              rw [wireVal_gate C x g hg]
              change false = gt.op.eval (gt.inputs.map _)
              rw [hinp, hop]; simp [GateOp.eval, hge, hu2]
        have hu2 : u2 < 2 * n + g := by
          by_contra hge
          rcases hgt_mon.1 with hop | hop
          · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
              (Sum.inl false) (by intro u hu; cases hu)
            intro x
            rw [wireVal_gate C x g hg]
            change false = gt.op.eval (gt.inputs.map _)
            rw [hinp, hop]; simp [GateOp.eval, hge]
          · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
              (Sum.inr u1) (by intro u hu; cases hu; exact hu1)
            intro x
            rw [wireVal_gate C x g hg]
            change wireVal C x u1 = gt.op.eval (gt.inputs.map _)
            rw [hinp, hop]; simp [GateOp.eval, hu1, hge]
        have hne : u1 ≠ u2 := by
          intro heq
          subst heq
          apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg
            (Sum.inr u1) (by intro u hu; cases hu; exact hu1)
          intro x
          rw [wireVal_gate C x g hg]
          change wireVal C x u1 = gt.op.eval (gt.inputs.map _)
          rw [hinp]
          rcases hgt_mon.1 with hop | hop <;> (rw [hop]; simp [GateOp.eval, hu1])
        exact ⟨u1, u2, rfl, hu1, hu2, hne⟩

lemma outdeg_gate_ge_one_of_min {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (g : ℕ) (hg : g < C.size) (hne : 2 * n + g ≠ C.output) :
    1 ≤ outdeg n C (2 * n + g) := by
  by_contra h0
  have hdead : outdeg n C (2 * n + g) = 0 := by omega
  let ov : ℕ → Option (Bool ⊕ ℕ) := fun g' => if g' = g then some (Sum.inl false) else none
  have hval_all : ∀ k : ℕ, k ≤ C.size →
      let st := (simpPrefix n n C (idInit n) ov k).1
      let gs := (simpPrefix n n C (idInit n) ov k).2
      Monotone2 ⟨gs, 0⟩ ∧
      (∀ w : ℕ, w < 2 * n + k → ∀ u : ℕ, st.getD w (Sum.inl false) = Sum.inr u → u < 2 * n + gs.length) ∧
      (∀ x : Fin n → Bool, ∀ w : ℕ, w < 2 * n + k → w ≠ 2 * n + g →
        evalSym ⟨gs, 0⟩ x (st.getD w (Sum.inl false)) = wireVal C x w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by intro g' hg'; simp [simpPrefix] at hg', ?_, ?_⟩
      · intro w hw u hu
        rw [simpPrefix, idInit_getD n w hw] at hu; cases hu; exact hw
      · intro x w hw _
        rw [simpPrefix, idInit_getD n w hw]; dsimp only [evalSym]
        by_cases hln : w < n
        · rw [wireVal_pos_lit ⟨[], 0⟩ x ⟨w, hln⟩, wireVal_pos_lit C x ⟨w, hln⟩]
        · set r := w - n
          have hr : r < n := by omega
          have hweq : w = n + r := by omega
          rw [hweq, wireVal_neg_lit ⟨[], 0⟩ x ⟨r, hr⟩, wireVal_neg_lit C x ⟨r, hr⟩]
    | succ k ih =>
      intro hk
      obtain ⟨hMonK, hbdK, hvalK⟩ := ih (by omega)
      set stK := (simpPrefix n n C (idInit n) ov k).1
      set gsK := (simpPrefix n n C (idInit n) ov k).2
      have hstK_len : stK.length = 2 * n + k := simpPrefix_st_length n n C (idInit n) ov (idInit_length n) k
      have hk_lt : k < C.size := by omega
      dsimp only [simpPrefix, simpStep]
      by_cases hkg : k = g
      · subst hkg
        simp only [ov, ↓reduceIte]
        refine ⟨hMonK, ?_, ?_⟩
        · intro w hw u hu
          by_cases hw_lt : w < 2 * n + k
          · have hlt' : w < (simpPrefix n n C (idInit n) ov k).1.length := by
              rw [simpPrefix_st_length n n C (idInit n) ov (idInit_length n) k]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
            exact hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
          · have hweq : w = 2 * n + k := by omega
            subst hweq
            have hge' : (simpPrefix n n C (idInit n) ov k).1.length ≤ 2 * n + k := by
              rw [simpPrefix_st_length n n C (idInit n) ov (idInit_length n) k]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
            simp [simpPrefix_st_length n n C (idInit n) ov (idInit_length n) k] at hu
        · intro x w hw hne_w
          have hw_lt : w < 2 * n + k := by omega
          have hlt' : w < (simpPrefix n n C (idInit n) ov k).1.length := by
              rw [simpPrefix_st_length n n C (idInit n) ov (idInit_length n) k]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
          exact hvalK x w hw_lt hne_w
      · simp only [ov, hkg, ↓reduceIte]
        set gt := C.gates.getD k ⟨GateOp.or, []⟩
        have hgt_mem : gt ∈ C.gates := by
          have : gt = C.gates[k]'hk_lt := by
            simp [gt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
          rw [this]
          exact List.getElem_mem hk_lt
        have hgt_mon := hMon gt hgt_mem
        set ins := gt.inputs.map fun u => if u < 2 * n + k then stK.getD u (Sum.inl false) else Sum.inl false
        have hins_len : ins.length ≤ 2 := by simp [ins, hgt_mon.2]
        have hins_bd : ∀ u : ℕ, Sum.inr u ∈ ins → u < 2 * n + gsK.length := by
          intro u hu
          simp only [ins, List.mem_map] at hu
          rcases hu with ⟨z, _, hz⟩
          by_cases hzl : z < 2 * n + k
          · simp only [hzl, ↓reduceIte] at hz
            exact hbdK z hzl u hz
          · simp only [hzl, ↓reduceIte] at hz; cases hz
        have hno_g : ∀ u ∈ gt.inputs, u < 2 * n + k → u ≠ 2 * n + g := by
          intro u hu hul heq
          have hmem_ib : 2 * n + g ∈ inBoundUses n C k := by
            unfold inBoundUses
            rw [List.mem_filter]
            exact ⟨heq ▸ hu, by simp [heq ▸ hul]⟩
          have hpos : 0 < (inBoundUses n C k).count (2 * n + g) := List.count_pos_iff.mpr hmem_ib
          have hle : (inBoundUses n C k).count (2 * n + g) ≤ outdeg n C (2 * n + g) := by
            unfold outdeg
            exact Finset.single_le_sum (f := fun g' => (inBoundUses n C g').count (2 * n + g))
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk_lt)
          omega
        have hsg := fun x => simpGate_sound gsK x gt.op hgt_mon.1 ins hins_len hins_bd
        cases hres : (simpGate gt.op ins (2 * n + gsK.length)).2 with
        | none =>
          dsimp only
          refine ⟨hMonK, ?_, ?_⟩
          · intro w hw u hu
            by_cases hw_lt : w < 2 * n + k
            · have hlt' : w < stK.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
              exact hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
            · have hweq : w = 2 * n + k := by omega
              subst hweq
              have hge' : stK.length ≤ 2 * n + k := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
              simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hu
              have h1 := (hsg (fun _ => false)).1 u hu
              rw [hres] at h1; exact h1
          · intro x w hw hne_w
            by_cases hw_lt : w < 2 * n + k
            · have hlt' : w < stK.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
              exact hvalK x w hw_lt hne_w
            · have hweq : w = 2 * n + k := by omega
              subst hweq
              have hge' : stK.length ≤ 2 * n + k := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
              simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have h3 := (hsg x).2.2
              rw [hres] at h3
              rw [h3, wireVal_gate C x k hk_lt]
              change gt.op.eval (ins.map (evalSym ⟨gsK, 0⟩ x)) =
                gt.op.eval (gt.inputs.map fun u => if u < 2 * n + k then wireVal C x u else false)
              congr 1
              simp only [ins, List.map_map]
              apply List.map_congr_left
              intro u hu
              dsimp only [Function.comp_apply]
              by_cases hul : u < 2 * n + k
              · simp only [hul, ↓reduceIte]
                exact hvalK x u hul (hno_g u hu hul)
              · simp only [hul, ↓reduceIte, evalSym]
        | some ng =>
          dsimp only
          have hng_mon := (hsg (fun _ => false)).2.1 ng hres
          refine ⟨?_, ?_, ?_⟩
          · intro g' hg'
            simp only [List.mem_append, List.mem_singleton] at hg'
            rcases hg' with hg' | rfl
            · exact hMonK g' hg'
            · exact hng_mon
          · intro w hw u hu
            by_cases hw_lt : w < 2 * n + k
            · have hlt' : w < stK.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'] at hu
              have hlt_u := hbdK w hw_lt u (by simpa [List.getD_eq_getElem?_getD] using hu)
              rw [List.length_append, List.length_singleton]
              exact Nat.lt_succ_of_lt hlt_u
            · have hweq : w = 2 * n + k := by omega
              subst hweq
              have hge' : stK.length ≤ 2 * n + k := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge'] at hu
              simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hu
              have h1 := (hsg (fun _ => false)).1 u hu
              rw [hres] at h1
              simp only [List.length_append, List.length_singleton]; exact h1
          · intro x w hw hne_w
            by_cases hw_lt : w < 2 * n + k
            · have hlt' : w < stK.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
              have hval := hvalK x w hw_lt hne_w
              change evalSym ⟨gsK ++ [ng], 0⟩ x (stK.getD w (Sum.inl false)) = wireVal C x w
              cases hstw : stK.getD w (Sum.inl false) with
              | inl c =>
                rw [hstw] at hval; exact hval
              | inr u =>
                have hu_lt := hbdK w hw_lt u hstw
                rw [hstw] at hval
                dsimp only [evalSym] at hval ⊢
                rw [wireVal_append_prefix gsK [ng] 0 0 x u hu_lt]
                exact hval
            · have hweq : w = 2 * n + k := by omega
              subst hweq
              have hge' : stK.length ≤ 2 * n + k := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge']
              simp only [hstK_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have h3 := (hsg x).2.2
              rw [hres] at h3
              rw [h3, wireVal_gate C x k hk_lt]
              change gt.op.eval (ins.map (evalSym ⟨gsK, 0⟩ x)) =
                gt.op.eval (gt.inputs.map fun u => if u < 2 * n + k then wireVal C x u else false)
              congr 1
              simp only [ins, List.map_map]
              apply List.map_congr_left
              intro u hu
              dsimp only [Function.comp_apply]
              by_cases hul : u < 2 * n + k
              · simp only [hul, ↓reduceIte]
                exact hvalK x u hul (hno_g u hu hul)
              · simp only [hul, ↓reduceIte, evalSym]
  obtain ⟨hMon', _, hval'⟩ := hval_all C.size (le_refl _)
  set st := (simpPrefix n n C (idInit n) ov C.size).1
  set gs := (simpPrefix n n C (idInit n) ov C.size).2
  have hout_lt : C.output < 2 * n + C.size := by
    by_contra hge
    obtain ⟨x, hx⟩ := parity_not_const hn C b hComp false
    rw [wireVal_oob C x C.output (by omega)] at hx
    exact hx rfl
  have hout_sym : ∃ u : ℕ, st.getD C.output (Sum.inl false) = Sum.inr u := by
    cases hst : st.getD C.output (Sum.inl false) with
    | inl c =>
      exfalso
      obtain ⟨x, hx⟩ := parity_not_const hn C b hComp c
      have hv := hval' x C.output hout_lt (Ne.symm hne)
      rw [hst] at hv
      exact hx hv.symm
    | inr u => exact ⟨u, rfl⟩
  obtain ⟨out', hout'⟩ := hout_sym
  let C' : Circuit := ⟨gs, out'⟩
  have hComp' : ComputesParity n C' b := by
    intro x
    have hv := hval' x C.output hout_lt (Ne.symm hne)
    rw [hout'] at hv
    dsimp only [evalSym] at hv
    have heq : wireVal C' x out' = wireVal ⟨gs, 0⟩ x out' := rfl
    rw [heq, hv]
    exact hComp x
  have hel : isElim n n C (idInit n) ov g = true := by
    simp [isElim, simpPrefix, simpStep, ov]
  have hsz := simpPrefix_size_le_of_elim_set n n C (idInit n) ov {g}
    (by intro g' hg'; simp at hg'; subst hg'; exact hg)
    (by intro g' hg'; simp at hg'; subst hg'; exact hel)
  have hle := hMin C' hMon' ⟨b, hComp'⟩
  change C.size ≤ (simpPrefix n n C (idInit n) ov C.size).2.length at hle
  simp only [Finset.card_singleton] at hsz
  omega

lemma base_case_n2 (C : Circuit) (hMon : Monotone2 C) (b : Bool)
    (hComp : ComputesParity 2 C b) (hMin : SizeMin 2 C) :
    3 ≤ C.size := by
  have hdag : (Finset.range (4 + C.size)).sum (outdeg 2 C) ≤ 2 * C.size := dag_sum_bound 2 C hMon
  have hlit : 4 ≤ ∑ x ∈ Finset.range 4, outdeg 2 C x := by
    have h0 : 1 ≤ outdeg 2 C 0 := outdeg_pos_lit_ge_one (by omega) C hMon b hComp ⟨0, by omega⟩
    have h1 : 1 ≤ outdeg 2 C 1 := outdeg_pos_lit_ge_one (by omega) C hMon b hComp ⟨1, by omega⟩
    have h2 : 1 ≤ outdeg 2 C 2 := outdeg_neg_lit_ge_one (by omega) C hMon b hComp ⟨0, by omega⟩
    have h3 : 1 ≤ outdeg 2 C 3 := outdeg_neg_lit_ge_one (by omega) C hMon b hComp ⟨1, by omega⟩
    have hsum : ∑ x ∈ Finset.range 4, outdeg 2 C x =
        outdeg 2 C 0 + outdeg 2 C 1 + outdeg 2 C 2 + outdeg 2 C 3 := by
      simp [Finset.sum_range_succ]
    omega
  rw [Finset.sum_range_add] at hdag
  by_contra hlt
  have hsz2 : C.size = 2 := by omega
  have hgates0 : ∑ g ∈ Finset.range C.size, outdeg 2 C (4 + g) = 0 := by omega
  have h0_dead : outdeg 2 C 4 = 0 := by
    rw [hsz2] at hgates0; simp [Finset.sum_range_succ] at hgates0; omega
  have h1_dead : outdeg 2 C 5 = 0 := by
    rw [hsz2] at hgates0; simp [Finset.sum_range_succ] at hgates0; omega
  by_cases ho : 4 = C.output
  · have hge : 1 ≤ outdeg 2 C 5 := outdeg_gate_ge_one_of_min (by omega) C hMon b hComp hMin 1 (by omega) (by omega)
    omega
  · have hge : 1 ≤ outdeg 2 C 4 := outdeg_gate_ge_one_of_min (by omega) C hMon b hComp hMin 0 (by omega) ho
    omega

def setGate (C : Circuit) (h : ℕ) (gnew : Gate) : Circuit :=
  ⟨C.gates.set h gnew, C.output⟩

lemma sum_set_lt (L : List Gate) (h : ℕ) (gnew : Gate) (hh : h < L.length)
    (hlt : gnew.inputs.sum < (L.getD h ⟨GateOp.or, []⟩).inputs.sum) :
    ((L.set h gnew).map fun g => g.inputs.sum).sum < (L.map fun g => g.inputs.sum).sum := by
  induction L generalizing h with
  | nil => simp at hh
  | cons a t ih =>
    cases h with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      simp only [List.getD_cons_zero] at hlt
      omega
    | succ h =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      simp only [List.length_cons] at hh
      simp only [List.getD_cons_succ] at hlt
      have := ih h (by omega) hlt
      omega

lemma setGate_monotone (C : Circuit) (hMon : Monotone2 C) (h : ℕ) (gnew : Gate)
    (hnew : gnew.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gnew.inputs.length ≤ 2) :
    Monotone2 (setGate C h gnew) := by
  intro g hg
  unfold setGate at hg
  rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
  rw [List.getElem_set]
  split_ifs with heq
  · exact hnew
  · have hidx' : idx < C.gates.length := by simpa using hidx
    exact hMon _ (List.getElem_mem hidx')

lemma lexMin_no_smaller_gate {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : LexMin n C)
    (h : ℕ) (hh : h < C.size) (gnew : Gate)
    (hnew_mon : gnew.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gnew.inputs.length ≤ 2)
    (hlt : gnew.inputs.sum < (C.gates.getD h ⟨GateOp.or, []⟩).inputs.sum)
    (heval : ∀ x : Fin n → Bool,
      gnew.op.eval (gnew.inputs.map fun u => if u < 2 * n + h then wireVal C x u else false) =
        wireVal C x (2 * n + h)) :
    False := by
  let C' := setGate C h gnew
  have hsz : C'.size = C.size := by simp [C', setGate, Circuit.size]
  have hMon' : Monotone2 C' := setGate_monotone C hMon h gnew hnew_mon
  have hval : ∀ x : Fin n → Bool, ∀ w : ℕ, wireVal C' x w = wireVal C x w := by
    intro x w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hlt2n : w < 2 * n
      · by_cases hln : w < n
        · rw [wireVal_pos_lit C' x ⟨w, hln⟩, wireVal_pos_lit C x ⟨w, hln⟩]
        · set r := w - n
          have hr : r < n := by omega
          have hweq : w = n + r := by omega
          rw [hweq, wireVal_neg_lit C' x ⟨r, hr⟩, wireVal_neg_lit C x ⟨r, hr⟩]
      · by_cases hlt_tot : w < 2 * n + C.size
        · set g := w - 2 * n
          have hg : g < C.size := by omega
          have hg' : g < C'.size := by omega
          have hweq : w = 2 * n + g := by omega
          rw [hweq, wireVal_gate C' x g hg']
          have hget : C'.gates.getD g ⟨GateOp.or, []⟩ =
              if g = h then gnew else C.gates.getD g ⟨GateOp.or, []⟩ := by
            have h1 : (C.gates.set h gnew).getD g ⟨GateOp.or, []⟩ =
                (C.gates.set h gnew)[g]'(by simpa [Circuit.size] using hg) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [Circuit.size] using hg : g < (C.gates.set h gnew).length)]
            have h2 : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hg : g < C.gates.length)]
            dsimp only [C', setGate]
            rw [h1, h2]
            by_cases heq : g = h
            · subst heq; simp only [List.getElem_set_self, ↓reduceIte]
            · simp only [heq, ↓reduceIte]
              exact List.getElem_set_ne (Ne.symm heq) _
          rw [hget]
          by_cases heq : g = h
          · subst heq
            simp only [↓reduceIte]
            have hmap : (gnew.inputs.map fun u => if u < 2 * n + g then wireVal C' x u else false) =
                (gnew.inputs.map fun u => if u < 2 * n + g then wireVal C x u else false) := by
              apply List.map_congr_left
              intro u _
              by_cases hu : u < 2 * n + g
              · simp only [hu, ↓reduceIte]; exact ih u (by omega)
              · simp only [hu, ↓reduceIte]
            rw [hmap]
            exact heval x
          · simp only [heq, ↓reduceIte]
            rw [wireVal_gate C x g hg]
            congr 1
            apply List.map_congr_left
            intro u _
            by_cases hu : u < 2 * n + g
            · simp only [hu, ↓reduceIte]; exact ih u (by omega)
            · simp only [hu, ↓reduceIte]
        · rw [wireVal_oob C' x w (by omega), wireVal_oob C x w (by omega)]
  have hComp' : ComputesParity n C' b := by
    intro x
    change wireVal C' x C.output = xor (parityBool x) b
    rw [hval x C.output]
    exact hComp x
  have hsig : sumInputIdx C' < sumInputIdx C := sum_set_lt C.gates h gnew hh hlt
  have hle := hMin.2 C' hMon' ⟨b, hComp'⟩ hsz
  omega

lemma lemma3_no_D_to_D {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : LexMin n C)
    (k : Fin n) (g h : ℕ) (hg : g < C.size) (hh : h < C.size)
    (hg_in : k.val ∈ inBoundUses n C g ∨ n + k.val ∈ inBoundUses n C g)
    (hh_in : k.val ∈ inBoundUses n C h ∨ n + k.val ∈ inBoundUses n C h)
    (hgh : 2 * n + g ∈ inBoundUses n C h) :
    False := by
  obtain ⟨u1, u2, hginp, hu1_lt, hu2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 g hg
  obtain ⟨v1, v2, hhinp, hv1_lt, hv2_lt, hv_ne⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 h hh
  have hgt_g : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    exact (hMon _ (this ▸ List.getElem_mem hg)).1
  have hgt_h : (C.gates.getD h ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD h ⟨GateOp.or, []⟩ = C.gates[h]'hh := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    exact (hMon _ (this ▸ List.getElem_mem hh)).1
  have hg_val : ∀ x : Fin n → Bool, wireVal C x (2 * n + g) =
      (C.gates.getD g ⟨GateOp.or, []⟩).op.eval [wireVal C x u1, wireVal C x u2] := by
    intro x
    rw [wireVal_gate C x g hg, hginp]
    simp [hu1_lt, hu2_lt]
  have hh_val : ∀ x : Fin n → Bool, wireVal C x (2 * n + h) =
      (C.gates.getD h ⟨GateOp.or, []⟩).op.eval [wireVal C x v1, wireVal C x v2] := by
    intro x
    rw [wireVal_gate C x h hh, hhinp]
    simp [hv1_lt, hv2_lt]
  have hg_has : ∃ l1 u : ℕ, (l1 = k.val ∨ l1 = n + k.val) ∧ u < 2 * n + g ∧
      (∀ x : Fin n → Bool, wireVal C x (2 * n + g) =
        (C.gates.getD g ⟨GateOp.or, []⟩).op.eval [wireVal C x l1, wireVal C x u]) := by
    have hmem : ∀ z, z ∈ inBoundUses n C g → z = u1 ∨ z = u2 := by
      intro z hz; unfold inBoundUses at hz; rw [hginp, List.mem_filter] at hz; simpa using hz.1
    rcases hg_in with h1 | h1
    · rcases hmem _ h1 with rfl | rfl
      · exact ⟨k.val, u2, Or.inl rfl, hu2_lt, hg_val⟩
      · refine ⟨k.val, u1, Or.inl rfl, hu1_lt, fun x => ?_⟩
        rw [hg_val x]; rcases hgt_g with hop | hop <;> (rw [hop]; simp [GateOp.eval])
        · cases wireVal C x u1 <;> cases wireVal C x k.val <;> rfl
        · cases wireVal C x u1 <;> cases wireVal C x k.val <;> rfl
    · rcases hmem _ h1 with rfl | rfl
      · exact ⟨n + k.val, u2, Or.inr rfl, hu2_lt, hg_val⟩
      · refine ⟨n + k.val, u1, Or.inr rfl, hu1_lt, fun x => ?_⟩
        rw [hg_val x]; rcases hgt_g with hop | hop <;> (rw [hop]; simp [GateOp.eval])
        · cases wireVal C x u1 <;> cases wireVal C x (n + k.val) <;> rfl
        · cases wireVal C x u1 <;> cases wireVal C x (n + k.val) <;> rfl
  obtain ⟨l1, u, hl1, hu_lt, hge⟩ := hg_has
  have hmem_h : ∀ z, z ∈ inBoundUses n C h → z = v1 ∨ z = v2 := by
    intro z hz; unfold inBoundUses at hz; rw [hhinp, List.mem_filter] at hz; simpa using hz.1
  have hgh_lt : 2 * n + g < 2 * n + h := by
    unfold inBoundUses at hgh; rw [List.mem_filter] at hgh; exact of_decide_eq_true hgh.2
  have hh_has : ∃ l2 : ℕ, (l2 = k.val ∨ l2 = n + k.val) ∧ l2 < 2 * n + h ∧
      (∀ x : Fin n → Bool, wireVal C x (2 * n + h) =
        (C.gates.getD h ⟨GateOp.or, []⟩).op.eval [wireVal C x (2 * n + g), wireVal C x l2]) ∧
      (v1 + v2 = (2 * n + g) + l2) := by
    rcases hmem_h _ hgh with hgv1 | hgv2
    · rcases hh_in with h2 | h2
      · rcases hmem_h _ h2 with h21 | h22
        · omega
        · refine ⟨k.val, Or.inl rfl, by omega, fun x => ?_, by omega⟩
          rw [hh_val x, hgv1, h22]
      · rcases hmem_h _ h2 with h21 | h22
        · omega
        · refine ⟨n + k.val, Or.inr rfl, by omega, fun x => ?_, by omega⟩
          rw [hh_val x, hgv1, h22]
    · rcases hh_in with h2 | h2
      · rcases hmem_h _ h2 with h21 | h22
        · refine ⟨k.val, Or.inl rfl, by omega, fun x => ?_, by omega⟩
          rw [hh_val x, hgv2, h21]
          rcases hgt_h with hop | hop <;> (rw [hop]; simp [GateOp.eval])
          · cases wireVal C x v1 <;> cases wireVal C x v2 <;> rfl
          · cases wireVal C x v1 <;> cases wireVal C x v2 <;> rfl
        · omega
      · rcases hmem_h _ h2 with h21 | h22
        · refine ⟨n + k.val, Or.inr rfl, by omega, fun x => ?_, by omega⟩
          rw [hh_val x, hgv2, h21]
          rcases hgt_h with hop | hop <;> (rw [hop]; simp [GateOp.eval])
          · cases wireVal C x v1 <;> cases wireVal C x v2 <;> rfl
          · cases wireVal C x v1 <;> cases wireVal C x v2 <;> rfl
        · omega
  obtain ⟨l2, hl2, hl2_lt, hhe, hsum_v⟩ := hh_has
  have hsum_h : (C.gates.getD h ⟨GateOp.or, []⟩).inputs.sum = (2 * n + g) + l2 := by
    rw [hhinp]; simp [hsum_v]
  rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl <;>
  rcases hgt_g with hopg | hopg <;> rcases hgt_h with hoph | hoph
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (2 * n + g))
      (by intro z hz; cases hz; exact hgh_lt)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr k.val)
      (by intro z hz; cases hz; omega)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr k.val)
      (by intro z hz; cases hz; omega)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (2 * n + g))
      (by intro z hz; cases hz; exact hgh_lt)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit]
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inl false)
      (by intro z hz; cases hz)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit, wireVal_neg_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.or, [u, n + k.val]⟩
      ⟨Or.inr rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x; rw [hhe x, hge x, hopg, hoph]
    simp only [wireVal_pos_lit, wireVal_neg_lit, GateOp.eval, List.map_cons, List.map_nil,
      show u < 2 * n + h by omega, show n + k.val < 2 * n + h by omega,
      ↓reduceIte, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.and, [u, n + k.val]⟩
      ⟨Or.inl rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x; rw [hhe x, hge x, hopg, hoph]
    simp only [wireVal_pos_lit, wireVal_neg_lit, GateOp.eval, List.map_cons, List.map_nil,
      show u < 2 * n + h by omega, show n + k.val < 2 * n + h by omega,
      ↓reduceIte, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inl true)
      (by intro z hz; cases hz)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit, wireVal_neg_lit]
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inl false)
      (by intro z hz; cases hz)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit, wireVal_neg_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.or, [u, k.val]⟩
      ⟨Or.inr rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x; rw [hhe x, hge x, hopg, hoph]
    simp only [wireVal_pos_lit, wireVal_neg_lit, GateOp.eval, List.map_cons, List.map_nil,
      show u < 2 * n + h by omega, show k.val < 2 * n + h by omega,
      ↓reduceIte, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.and, [u, k.val]⟩
      ⟨Or.inl rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x; rw [hhe x, hge x, hopg, hoph]
    simp only [wireVal_pos_lit, wireVal_neg_lit, GateOp.eval, List.map_cons, List.map_nil,
      show u < 2 * n + h by omega, show k.val < 2 * n + h by omega,
      ↓reduceIte, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inl true)
      (by intro z hz; cases hz)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_pos_lit, wireVal_neg_lit]
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (2 * n + g))
      (by intro z hz; cases hz; exact hgh_lt)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_neg_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (n + k.val))
      (by intro z hz; cases hz; omega)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_neg_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (n + k.val))
      (by intro z hz; cases hz; omega)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_neg_lit]
    simp only [GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin.1 h hh (Sum.inr (2 * n + g))
      (by intro z hz; cases hz; exact hgh_lt)
    intro x; dsimp only [evalSym]; rw [hhe x, hge x, hopg, hoph, wireVal_neg_lit]
    simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
    cases x k <;> cases wireVal C x u <;> rfl

lemma lemma4_strong_no_mixed_merge {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : LexMin n C)
    (k : Fin n) (ga gb h : ℕ) (hga : ga < C.size) (hgb : gb < C.size) (hh : h < C.size)
    (hga_op : (C.gates.getD ga ⟨GateOp.or, []⟩).op = GateOp.and)
    (hga_in : k.val ∈ inBoundUses n C ga)
    (hgb_op : (C.gates.getD gb ⟨GateOp.or, []⟩).op = GateOp.or)
    (hgb_in : n + k.val ∈ inBoundUses n C gb)
    (hha : 2 * n + ga ∈ inBoundUses n C h)
    (hhb : 2 * n + gb ∈ inBoundUses n C h) :
    False := by
  obtain ⟨u1, u2, hgainp, hu1_lt, hu2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 ga hga
  obtain ⟨w1, w2, hgbinp, hw1_lt, hw2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 gb hgb
  obtain ⟨v1, v2, hhinp, hv1_lt, hv2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 h hh
  have hgt_h : (C.gates.getD h ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD h ⟨GateOp.or, []⟩ = C.gates[h]'hh := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    exact (hMon _ (this ▸ List.getElem_mem hh)).1
  have hga_ne_gb : ga ≠ gb := by
    intro heq; subst heq; rw [hga_op] at hgb_op; cases hgb_op
  have hu_ex : ∃ u : ℕ, u < 2 * n + ga ∧
      ∀ x : Fin n → Bool, wireVal C x (2 * n + ga) = (x k && wireVal C x u) := by
    unfold inBoundUses at hga_in; rw [hgainp, List.mem_filter] at hga_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hga_in
    rcases hga_in.1 with rfl | rfl
    · refine ⟨u2, hu2_lt, fun x => ?_⟩
      rw [wireVal_gate C x ga hga, hgainp, hga_op]; simp [GateOp.eval, hu1_lt, hu2_lt, wireVal_pos_lit]
    · refine ⟨u1, hu1_lt, fun x => ?_⟩
      rw [wireVal_gate C x ga hga, hgainp, hga_op]
      simp [GateOp.eval, hu1_lt, hu2_lt, wireVal_pos_lit, Bool.and_comm]
  have hw_ex : ∃ w : ℕ, w < 2 * n + gb ∧
      ∀ x : Fin n → Bool, wireVal C x (2 * n + gb) = (!x k || wireVal C x w) := by
    unfold inBoundUses at hgb_in; rw [hgbinp, List.mem_filter] at hgb_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgb_in
    rcases hgb_in.1 with rfl | rfl
    · refine ⟨w2, hw2_lt, fun x => ?_⟩
      rw [wireVal_gate C x gb hgb, hgbinp, hgb_op]; simp [GateOp.eval, hw1_lt, hw2_lt, wireVal_neg_lit]
    · refine ⟨w1, hw1_lt, fun x => ?_⟩
      rw [wireVal_gate C x gb hgb, hgbinp, hgb_op]
      simp [GateOp.eval, hw1_lt, hw2_lt, wireVal_neg_lit, Bool.or_comm]
  obtain ⟨u, hu_lt, hga_val⟩ := hu_ex
  obtain ⟨w, hw_lt, hgb_val⟩ := hw_ex
  have hmem_h : ∀ z, z ∈ inBoundUses n C h → z = v1 ∨ z = v2 := by
    intro z hz; unfold inBoundUses at hz; rw [hhinp, List.mem_filter] at hz; simpa using hz.1
  have hha_lt : 2 * n + ga < 2 * n + h := by
    unfold inBoundUses at hha; rw [List.mem_filter] at hha; exact of_decide_eq_true hha.2
  have hhb_lt : 2 * n + gb < 2 * n + h := by
    unfold inBoundUses at hhb; rw [List.mem_filter] at hhb; exact of_decide_eq_true hhb.2
  have hhv : (v1 = 2 * n + ga ∧ v2 = 2 * n + gb) ∨ (v1 = 2 * n + gb ∧ v2 = 2 * n + ga) := by
    rcases hmem_h _ hha with h1 | h1 <;> rcases hmem_h _ hhb with h2 | h2
    · omega
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · omega
  have hsum_h : (C.gates.getD h ⟨GateOp.or, []⟩).inputs.sum = (2 * n + ga) + (2 * n + gb) := by
    rw [hhinp]; rcases hhv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  have hh_val : ∀ x : Fin n → Bool, wireVal C x (2 * n + h) =
      (C.gates.getD h ⟨GateOp.or, []⟩).op.eval [wireVal C x (2 * n + ga), wireVal C x (2 * n + gb)] := by
    intro x
    rw [wireVal_gate C x h hh, hhinp]
    rcases hhv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hv1_lt, hv2_lt]
    · simp only [List.map_cons, List.map_nil, hv1_lt, hv2_lt, ↓reduceIte]
      rcases hgt_h with hop | hop <;> (rw [hop]; simp [GateOp.eval])
      · cases wireVal C x (2 * n + gb) <;> cases wireVal C x (2 * n + ga) <;> rfl
      · cases wireVal C x (2 * n + gb) <;> cases wireVal C x (2 * n + ga) <;> rfl
  rcases hgt_h with hoph | hoph
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.and, [2 * n + ga, w]⟩
      ⟨Or.inl rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x
    rw [hh_val x, hoph, hga_val x, hgb_val x]
    simp [GateOp.eval, hha_lt, show w < 2 * n + h by omega, hga_val x]
    cases x k <;> cases wireVal C x u <;> cases wireVal C x w <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.or, [u, 2 * n + gb]⟩
      ⟨Or.inr rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x
    rw [hh_val x, hoph, hga_val x, hgb_val x]
    simp [GateOp.eval, hhb_lt, show u < 2 * n + h by omega, hgb_val x]
    cases x k <;> cases wireVal C x u <;> cases wireVal C x w <;> rfl

lemma lemma4_strong_no_mixed_merge_dual {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : LexMin n C)
    (k : Fin n) (ga gb h : ℕ) (hga : ga < C.size) (hgb : gb < C.size) (hh : h < C.size)
    (hga_op : (C.gates.getD ga ⟨GateOp.or, []⟩).op = GateOp.or)
    (hga_in : k.val ∈ inBoundUses n C ga)
    (hgb_op : (C.gates.getD gb ⟨GateOp.or, []⟩).op = GateOp.and)
    (hgb_in : n + k.val ∈ inBoundUses n C gb)
    (hha : 2 * n + ga ∈ inBoundUses n C h)
    (hhb : 2 * n + gb ∈ inBoundUses n C h) :
    False := by
  obtain ⟨u1, u2, hgainp, hu1_lt, hu2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 ga hga
  obtain ⟨w1, w2, hgbinp, hw1_lt, hw2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 gb hgb
  obtain ⟨v1, v2, hhinp, hv1_lt, hv2_lt, _⟩ := strict_binary_of_min hn C hMon b hComp hMin.1 h hh
  have hgt_h : (C.gates.getD h ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD h ⟨GateOp.or, []⟩ = C.gates[h]'hh := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    exact (hMon _ (this ▸ List.getElem_mem hh)).1
  have hga_ne_gb : ga ≠ gb := by
    intro heq; subst heq; rw [hga_op] at hgb_op; cases hgb_op
  have hu_ex : ∃ u : ℕ, u < 2 * n + ga ∧
      ∀ x : Fin n → Bool, wireVal C x (2 * n + ga) = (x k || wireVal C x u) := by
    unfold inBoundUses at hga_in; rw [hgainp, List.mem_filter] at hga_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hga_in
    rcases hga_in.1 with rfl | rfl
    · refine ⟨u2, hu2_lt, fun x => ?_⟩
      rw [wireVal_gate C x ga hga, hgainp, hga_op]; simp [GateOp.eval, hu1_lt, hu2_lt, wireVal_pos_lit]
    · refine ⟨u1, hu1_lt, fun x => ?_⟩
      rw [wireVal_gate C x ga hga, hgainp, hga_op]
      simp [GateOp.eval, hu1_lt, hu2_lt, wireVal_pos_lit, Bool.or_comm]
  have hw_ex : ∃ w : ℕ, w < 2 * n + gb ∧
      ∀ x : Fin n → Bool, wireVal C x (2 * n + gb) = (!x k && wireVal C x w) := by
    unfold inBoundUses at hgb_in; rw [hgbinp, List.mem_filter] at hgb_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgb_in
    rcases hgb_in.1 with rfl | rfl
    · refine ⟨w2, hw2_lt, fun x => ?_⟩
      rw [wireVal_gate C x gb hgb, hgbinp, hgb_op]; simp [GateOp.eval, hw1_lt, hw2_lt, wireVal_neg_lit]
    · refine ⟨w1, hw1_lt, fun x => ?_⟩
      rw [wireVal_gate C x gb hgb, hgbinp, hgb_op]
      simp [GateOp.eval, hw1_lt, hw2_lt, wireVal_neg_lit, Bool.and_comm]
  obtain ⟨u, hu_lt, hga_val⟩ := hu_ex
  obtain ⟨w, hw_lt, hgb_val⟩ := hw_ex
  have hmem_h : ∀ z, z ∈ inBoundUses n C h → z = v1 ∨ z = v2 := by
    intro z hz; unfold inBoundUses at hz; rw [hhinp, List.mem_filter] at hz; simpa using hz.1
  have hha_lt : 2 * n + ga < 2 * n + h := by
    unfold inBoundUses at hha; rw [List.mem_filter] at hha; exact of_decide_eq_true hha.2
  have hhb_lt : 2 * n + gb < 2 * n + h := by
    unfold inBoundUses at hhb; rw [List.mem_filter] at hhb; exact of_decide_eq_true hhb.2
  have hhv : (v1 = 2 * n + ga ∧ v2 = 2 * n + gb) ∨ (v1 = 2 * n + gb ∧ v2 = 2 * n + ga) := by
    rcases hmem_h _ hha with h1 | h1 <;> rcases hmem_h _ hhb with h2 | h2
    · omega
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · omega
  have hsum_h : (C.gates.getD h ⟨GateOp.or, []⟩).inputs.sum = (2 * n + ga) + (2 * n + gb) := by
    rw [hhinp]; rcases hhv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  have hh_val : ∀ x : Fin n → Bool, wireVal C x (2 * n + h) =
      (C.gates.getD h ⟨GateOp.or, []⟩).op.eval [wireVal C x (2 * n + ga), wireVal C x (2 * n + gb)] := by
    intro x
    rw [wireVal_gate C x h hh, hhinp]
    rcases hhv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hv1_lt, hv2_lt]
    · simp only [List.map_cons, List.map_nil, hv1_lt, hv2_lt, ↓reduceIte]
      rcases hgt_h with hop | hop <;> (rw [hop]; simp [GateOp.eval])
      · cases wireVal C x (2 * n + gb) <;> cases wireVal C x (2 * n + ga) <;> rfl
      · cases wireVal C x (2 * n + gb) <;> cases wireVal C x (2 * n + ga) <;> rfl
  rcases hgt_h with hoph | hoph
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.and, [u, 2 * n + gb]⟩
      ⟨Or.inl rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x
    rw [hh_val x, hoph, hga_val x, hgb_val x]
    simp [GateOp.eval, hhb_lt, show u < 2 * n + h by omega, hgb_val x]
    cases x k <;> cases wireVal C x u <;> cases wireVal C x w <;> rfl
  · apply lexMin_no_smaller_gate C hMon b hComp hMin h hh ⟨GateOp.or, [2 * n + ga, w]⟩
      ⟨Or.inr rfl, by simp⟩ (by rw [hsum_h]; simp; omega)
    intro x
    rw [hh_val x, hoph, hga_val x, hgb_val x]
    simp [GateOp.eval, hha_lt, show w < 2 * n + h by omega, hga_val x]
    cases x k <;> cases wireVal C x u <;> cases wireVal C x w <;> rfl

def restrictInit (n : ℕ) (k : Fin (n + 1)) (c : Bool) : List (Bool ⊕ ℕ) :=
  (List.finRange (n + 1)).map (fun t =>
    if h : t = k then Sum.inl c else Sum.inr (dropFin k t h).val) ++
  (List.finRange (n + 1)).map (fun t =>
    if h : t = k then Sum.inl (!c) else Sum.inr (n + (dropFin k t h).val))

lemma restrictInit_length (n : ℕ) (k : Fin (n + 1)) (c : Bool) :
    (restrictInit n k c).length = 2 * (n + 1) := by
  simp [restrictInit]
  omega

lemma restrictInit_getD_pos (n : ℕ) (k t : Fin (n + 1)) (c : Bool) :
    (restrictInit n k c).getD t.val (Sum.inl false) =
      if h : t = k then Sum.inl c else Sum.inr (dropFin k t h).val := by
  unfold restrictInit
  rw [List.getD_eq_getElem?_getD]
  have hlt : t.val < ((List.finRange (n + 1)).map (fun t =>
      if h : t = k then Sum.inl c else Sum.inr (dropFin k t h).val)).length := by
    simp [t.isLt]
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

lemma restrictInit_getD_neg (n : ℕ) (k t : Fin (n + 1)) (c : Bool) :
    (restrictInit n k c).getD ((n + 1) + t.val) (Sum.inl false) =
      if h : t = k then Sum.inl (!c) else Sum.inr (n + (dropFin k t h).val) := by
  unfold restrictInit
  rw [List.getD_eq_getElem?_getD]
  have hlen1 : ((List.finRange (n + 1)).map (fun t =>
      if h : t = k then Sum.inl c else Sum.inr (dropFin k t h).val)).length = n + 1 := by simp
  rw [List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left]
  have hlt : t.val < ((List.finRange (n + 1)).map (fun t =>
      if h : t = k then Sum.inl (!c) else Sum.inr (n + (dropFin k t h).val))).length := by
    simp [t.isLt]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
  rfl

lemma restrictInit_bd (n : ℕ) (k : Fin (n + 1)) (c : Bool)
    (w : ℕ) (hw : w < 2 * (n + 1)) (u : ℕ)
    (hu : (restrictInit n k c).getD w (Sum.inl false) = Sum.inr u) :
    u < 2 * n := by
  by_cases hlt : w < n + 1
  · have heq := restrictInit_getD_pos n k ⟨w, hlt⟩ c
    dsimp only at heq
    rw [heq] at hu
    by_cases htk : (⟨w, hlt⟩ : Fin (n + 1)) = k
    · simp [htk] at hu
    · simp only [htk, ↓reduceDIte, Sum.inr.injEq] at hu
      have := (dropFin k ⟨w, hlt⟩ htk).isLt
      omega
  · set r := w - (n + 1)
    have hr : r < n + 1 := by omega
    have hweq : w = (n + 1) + r := by omega
    rw [hweq] at hu
    have heq := restrictInit_getD_neg n k ⟨r, hr⟩ c
    dsimp only at heq
    rw [heq] at hu
    by_cases hrk : (⟨r, hr⟩ : Fin (n + 1)) = k
    · simp [hrk] at hu
    · simp only [hrk, ↓reduceDIte, Sum.inr.injEq] at hu
      have := (dropFin k ⟨r, hr⟩ hrk).isLt
      omega

lemma restrictInit_val (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (y : Fin n → Bool) (w : ℕ) (hw : w < 2 * (n + 1)) :
    evalSym ⟨[], 0⟩ y ((restrictInit n k c).getD w (Sum.inl false)) =
      wireVal C (insertBit k c y) w := by
  by_cases hlt : w < n + 1
  · have heq := restrictInit_getD_pos n k ⟨w, hlt⟩ c
    dsimp only at heq
    rw [heq, wireVal_pos_lit C (insertBit k c y) ⟨w, hlt⟩]
    by_cases htk : (⟨w, hlt⟩ : Fin (n + 1)) = k
    · simp only [htk, ↓reduceDIte, evalSym, insertBit_self]
    · simp only [htk, ↓reduceDIte, evalSym]
      rw [wireVal_pos_lit ⟨[], 0⟩ y (dropFin k ⟨w, hlt⟩ htk), insertBit_dropFin k ⟨w, hlt⟩ htk c y]
  · set r := w - (n + 1)
    have hr : r < n + 1 := by omega
    have hweq : w = (n + 1) + r := by omega
    rw [hweq]
    have heq := restrictInit_getD_neg n k ⟨r, hr⟩ c
    dsimp only at heq
    rw [heq, wireVal_neg_lit C (insertBit k c y) ⟨r, hr⟩]
    by_cases hrk : (⟨r, hr⟩ : Fin (n + 1)) = k
    · simp only [hrk, ↓reduceDIte, evalSym, insertBit_self]
    · simp only [hrk, ↓reduceDIte, evalSym]
      rw [wireVal_neg_lit ⟨[], 0⟩ y (dropFin k ⟨r, hr⟩ hrk), insertBit_dropFin k ⟨r, hr⟩ hrk c y]

def resState (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool) (w : ℕ) : Bool ⊕ ℕ :=
  (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) C.size).1.getD w (Sum.inl false)

lemma resState_eq_prefix (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (step w : ℕ) (hstep : step ≤ C.size) (hw : w < 2 * (n + 1) + step) :
    (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) step).1.getD w (Sum.inl false) =
      resState n C k c w :=
  (simpPrefix_st_mono (n + 1) n C (restrictInit n k c) (fun _ => none)
    (restrictInit_length n k c) step C.size hstep w hw).symm

lemma restrict_circuit_exists {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (k : Fin (n + 1)) (c : Bool) :
    ∃ C' : Circuit, Monotone2 C' ∧ ComputesParity n C' (xor b c) ∧
      C'.gates = (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) C.size).2 ∧
      ∀ E : Finset ℕ, (∀ g ∈ E, g < C.size) →
        (∀ g ∈ E, isElim (n + 1) n C (restrictInit n k c) (fun _ => none) g = true) →
        C'.size + E.card ≤ C.size := by
  have hsound := simpPrefix_sound C hMon (restrictInit n k c) (restrictInit_length n k c)
    (restrictInit_bd n k c) (fun _ => none) (insertBit k c) (restrictInit_val n C k c)
    (fun _ _ _ h => by cases h) C.size (le_refl _)
  obtain ⟨hMon', _, hval'⟩ := hsound
  set st := (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) C.size).1
  set gs := (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) C.size).2
  have hout_lt : C.output < 2 * (n + 1) + C.size := by
    by_contra hge
    obtain ⟨x, hx⟩ := parity_not_const (by omega) C b hComp false
    rw [wireVal_oob C x C.output (by omega)] at hx
    exact hx rfl
  have hout_sym : ∃ u : ℕ, st.getD C.output (Sum.inl false) = Sum.inr u := by
    cases hst : st.getD C.output (Sum.inl false) with
    | inl v =>
      exfalso
      let y0 : Fin n → Bool := fun _ => false
      let j0 : Fin n := ⟨0, by omega⟩
      have hv0 := hval' y0 C.output hout_lt
      have hv1 := hval' (Function.update y0 j0 true) C.output hout_lt
      rw [hst] at hv0 hv1
      dsimp only [evalSym] at hv0 hv1
      rw [hComp, parityBool_insertBit] at hv0 hv1
      rw [parityBool_update] at hv1
      simp only [y0, Bool.false_xor] at hv0 hv1
      rw [hv0] at hv1
      cases b <;> cases c <;> cases parityBool (fun _ : Fin n => false) <;> simp at hv1
    | inr u => exact ⟨u, rfl⟩
  obtain ⟨out', hout'⟩ := hout_sym
  refine ⟨⟨gs, out'⟩, hMon', ?_, rfl, ?_⟩
  · intro y
    have hv := hval' y C.output hout_lt
    rw [hout'] at hv
    dsimp only [evalSym] at hv
    have heq : wireVal ⟨gs, out'⟩ y out' = wireVal ⟨gs, 0⟩ y out' := rfl
    rw [heq, hv, hComp, parityBool_insertBit]
    cases parityBool y <;> cases b <;> cases c <;> rfl
  · intro E hE_sub hE_elim
    exact simpPrefix_size_le_of_elim_set (n + 1) n C (restrictInit n k c) (fun _ => none) E hE_sub hE_elim

lemma resState_gate_eval (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (g : ℕ) (hg : g < C.size) (u1 u2 : ℕ)
    (hinp : (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1) + g) (hu2 : u2 < 2 * (n + 1) + g) :
    let gsG := (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) g).2
    let res := simpGate (C.gates.getD g ⟨GateOp.or, []⟩).op [resState n C k c u1, resState n C k c u2] (2 * n + gsG.length)
    resState n C k c (2 * (n + 1) + g) = res.1 ∧
    (res.2 = none → isElim (n + 1) n C (restrictInit n k c) (fun _ => none) g = true) := by
  have hst_len : (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) g).1.length = 2 * (n + 1) + g :=
    simpPrefix_st_length (n + 1) n C (restrictInit n k c) (fun _ => none) (restrictInit_length n k c) g
  have h1 := resState_eq_prefix n C k c g u1 (Nat.le_of_lt hg) hu1
  have h2 := resState_eq_prefix n C k c g u2 (Nat.le_of_lt hg) hu2
  have hg_st : resState n C k c (2 * (n + 1) + g) =
      (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) (g + 1)).1.getD (2 * (n + 1) + g) (Sum.inl false) :=
    (resState_eq_prefix n C k c (g + 1) (2 * (n + 1) + g) hg (by omega)).symm
  have hins : ((C.gates.getD g ⟨GateOp.or, []⟩).inputs.map fun u =>
      if u < 2 * (n + 1) + g then
        (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) g).1.getD u (Sum.inl false)
      else Sum.inl false) = [resState n C k c u1, resState n C k c u2] := by
    rw [hinp]
    simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte, h1, h2]
  constructor
  · rw [hg_st]
    dsimp only [simpPrefix, simpStep]
    rw [hins]
    cases hres : (simpGate (C.gates.getD g ⟨GateOp.or, []⟩).op
        [resState n C k c u1, resState n C k c u2]
        (2 * n + (simpPrefix (n + 1) n C (restrictInit n k c) (fun _ => none) g).2.length)).2 with
    | none =>
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hst_len]
    | some ng =>
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hst_len]
  · intro hnone
    simp only [isElim, simpPrefix, simpStep, hins, hnone, decide_true]

lemma isElim_of_const_in (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (g : ℕ) (hg : g < C.size) (u1 u2 : ℕ)
    (hinp : (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1) + g) (hu2 : u2 < 2 * (n + 1) + g)
    (hconst : (∃ b0, resState n C k c u1 = Sum.inl b0) ∨ (∃ b0, resState n C k c u2 = Sum.inl b0)) :
    isElim (n + 1) n C (restrictInit n k c) (fun _ => none) g = true := by
  have hev := (resState_gate_eval n C k c g hg u1 u2 hinp hu1 hu2).2
  apply hev
  rcases hconst with ⟨b0, hb⟩ | ⟨b0, hb⟩
  · rw [hb]
    unfold simpGate
    cases (C.gates.getD g ⟨GateOp.or, []⟩).op <;> cases b0 <;> rfl
  · rw [hb]
    unfold simpGate
    cases resState n C k c u1 with
    | inl b1 => cases b1 <;> cases (C.gates.getD g ⟨GateOp.or, []⟩).op <;> cases b0 <;> rfl
    | inr _ => cases (C.gates.getD g ⟨GateOp.or, []⟩).op <;> cases b0 <;> rfl

lemma resState_and_false (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (g : ℕ) (hg : g < C.size) (u1 u2 : ℕ)
    (hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and)
    (hinp : (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1) + g) (hu2 : u2 < 2 * (n + 1) + g)
    (hf : resState n C k c u1 = Sum.inl false ∨ resState n C k c u2 = Sum.inl false) :
    resState n C k c (2 * (n + 1) + g) = Sum.inl false := by
  have hev := (resState_gate_eval n C k c g hg u1 u2 hinp hu1 hu2).1
  rw [hev, hop]
  rcases hf with h1 | h2
  · rw [h1]; rfl
  · rw [h2]; cases resState n C k c u1 with
    | inl b => cases b <;> rfl
    | inr u => rfl

lemma resState_or_true (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (g : ℕ) (hg : g < C.size) (u1 u2 : ℕ)
    (hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or)
    (hinp : (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1) + g) (hu2 : u2 < 2 * (n + 1) + g)
    (ht : resState n C k c u1 = Sum.inl true ∨ resState n C k c u2 = Sum.inl true) :
    resState n C k c (2 * (n + 1) + g) = Sum.inl true := by
  have hev := (resState_gate_eval n C k c g hg u1 u2 hinp hu1 hu2).1
  rw [hev, hop]
  rcases ht with h1 | h2
  · rw [h1]; rfl
  · rw [h2]; cases resState n C k c u1 with
    | inl b => cases b <;> rfl
    | inr u => rfl

lemma resState_both_const (n : ℕ) (C : Circuit) (k : Fin (n + 1)) (c : Bool)
    (g : ℕ) (hg : g < C.size) (u1 u2 : ℕ)
    (hop : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (hinp : (C.gates.getD g ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1) + g) (hu2 : u2 < 2 * (n + 1) + g)
    (b0 : Bool) (h1 : resState n C k c u1 = Sum.inl b0) (h2 : resState n C k c u2 = Sum.inl b0) :
    resState n C k c (2 * (n + 1) + g) = Sum.inl b0 := by
  have hev := (resState_gate_eval n C k c g hg u1 u2 hinp hu1 hu2).1
  rw [hev, h1, h2]
  rcases hop with h | h <;> rw [h] <;> cases b0 <;> rfl

def varOf (m u : ℕ) : ℕ :=
  if u < m then u else u - m

lemma no_opp_lits_in_gate {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (g : ℕ) (hg : g < C.size) (k : Fin n)
    (hp : k.val ∈ inBoundUses n C g) (hn' : n + k.val ∈ inBoundUses n C g) :
    False := by
  obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min hn C hMon b hComp hMin g hg
  have hgt_op : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    exact (hMon _ (this ▸ List.getElem_mem hg)).1
  have hmem : ∀ z, z ∈ inBoundUses n C g → z = u1 ∨ z = u2 := by
    intro z hz; unfold inBoundUses at hz; rw [hinp, List.mem_filter] at hz; simpa using hz.1
  have hcases : (u1 = k.val ∧ u2 = n + k.val) ∨ (u1 = n + k.val ∧ u2 = k.val) := by
    rcases hmem _ hp with h1 | h1 <;> rcases hmem _ hn' with h2 | h2
    · omega
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · omega
  rcases hgt_op with hop | hop
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg (Sum.inl false)
      (by intro u hu; cases hu)
    intro x
    rw [wireVal_gate C x g hg, hinp, hop]
    dsimp only [evalSym]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte, wireVal_pos_lit, wireVal_neg_lit,
        GateOp.eval, List.all_cons, List.all_nil, id_eq]; cases x k <;> rfl
    · simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte, wireVal_pos_lit, wireVal_neg_lit,
        GateOp.eval, List.all_cons, List.all_nil, id_eq]; cases x k <;> rfl
  · apply not_equiv_const_or_earlier hn C hMon b hComp hMin g hg (Sum.inl true)
      (by intro u hu; cases hu)
    intro x
    rw [wireVal_gate C x g hg, hinp, hop]
    dsimp only [evalSym]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte, wireVal_pos_lit, wireVal_neg_lit,
        GateOp.eval, List.any_cons, List.any_nil, id_eq]; cases x k <;> rfl
    · simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte, wireVal_pos_lit, wireVal_neg_lit,
        GateOp.eval, List.any_cons, List.any_nil, id_eq]; cases x k <;> rfl

lemma lemma2_no_fanout1_two_lit {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : SizeMin (n + 1) C)
    (g0 : ℕ) (hg0 : g0 < C.size) (u1 u2 : ℕ)
    (hinp : (C.gates.getD g0 ⟨GateOp.or, []⟩).inputs = [u1, u2])
    (hu1 : u1 < 2 * (n + 1)) (hu2 : u2 < 2 * (n + 1))
    (hdiff : varOf (n + 1) u1 ≠ varOf (n + 1) u2) :
    2 ≤ outdeg (n + 1) C u1 := by
  by_contra hlt2
  have hu1_ge1 : 1 ≤ outdeg (n + 1) C u1 := by
    by_cases hln : u1 < n + 1
    · exact outdeg_pos_lit_ge_one (by omega) C hMon b hComp ⟨u1, hln⟩
    · have hr : u1 - (n + 1) < n + 1 := by omega
      have hweq : u1 = (n + 1) + (u1 - (n + 1)) := by omega
      rw [hweq]
      exact outdeg_neg_lit_ge_one (by omega) C hMon b hComp ⟨u1 - (n + 1), hr⟩
  have hu1_eq1 : outdeg (n + 1) C u1 = 1 := by omega
  obtain ⟨g0', _, _, _, _, _, huniq⟩ := firstUser_spec (n + 1) C u1 hu1_eq1
  have hu1_in : u1 ∈ inBoundUses (n + 1) C g0 := by
    unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [show u1 < 2 * (n + 1) + g0 by omega]⟩
  have hg0_eq : g0 = g0' := huniq g0 hg0 hu1_in
  have hgt_op : (C.gates.getD g0 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD g0 ⟨GateOp.or, []⟩ = C.gates[g0]'hg0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg0]
    exact (hMon _ (this ▸ List.getElem_mem hg0)).1
  let k1 : Fin (n + 1) := ⟨varOf (n + 1) u1, by unfold varOf; split_ifs <;> omega⟩
  let k2 : Fin (n + 1) := ⟨varOf (n + 1) u2, by unfold varOf; split_ifs <;> omega⟩
  have hk12 : k1 ≠ k2 := fun heq => hdiff (congrArg Fin.val heq)
  let ctrl : Bool := if isAndOp (C.gates.getD g0 ⟨GateOp.or, []⟩).op then false else true
  let c : Bool := if u2 < n + 1 then ctrl else !ctrl
  let u1' : ℕ := if u1 < n + 1 then (dropFin k2 k1 hk12).val else n + (dropFin k2 k1 hk12).val
  have hu1'_lt : u1' < 2 * n := by
    dsimp only [u1']
    split_ifs
    · have := (dropFin k2 k1 hk12).isLt; omega
    · have := (dropFin k2 k1 hk12).isLt; omega
  have hu2_st : resState n C k2 c u2 = Sum.inl ctrl := by
    rw [← resState_eq_prefix n C k2 c 0 u2 (Nat.zero_le _) (by omega), simpPrefix]
    by_cases h2n : u2 < n + 1
    · have heq : u2 = k2.val := by simp [k2, varOf, h2n]
      rw [heq, restrictInit_getD_pos n k2 k2 c]
      simp [c, h2n]
    · have heq : u2 = (n + 1) + k2.val := by simp [k2, varOf, h2n]; omega
      rw [heq, restrictInit_getD_neg n k2 k2 c]
      simp [c, h2n]
  have hg0_st : resState n C k2 c (2 * (n + 1) + g0) = Sum.inl ctrl := by
    rcases hgt_op with hop | hop
    · have hcf : ctrl = false := by dsimp only [ctrl]; rw [hop]; rfl
      rw [hcf] at hu2_st ⊢
      exact resState_and_false n C k2 c g0 hg0 u1 u2 hop hinp (by omega) (by omega) (Or.inr hu2_st)
    · have hct : ctrl = true := by dsimp only [ctrl]; rw [hop]; rfl
      rw [hct] at hu2_st ⊢
      exact resState_or_true n C k2 c g0 hg0 u1 u2 hop hinp (by omega) (by omega) (Or.inr hu2_st)
  have hno_u1' : ∀ step : ℕ, step ≤ C.size →
      let st := (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).1
      let gs := (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).2
      (∀ w : ℕ, w < 2 * (n + 1) + step → w ≠ u1 → st.getD w (Sum.inl false) ≠ Sum.inr u1') ∧
      (∀ ng ∈ gs, u1' ∉ ng.inputs) := by
    intro step
    induction step with
    | zero =>
      intro _
      refine ⟨?_, by intro ng hng; simp [simpPrefix] at hng⟩
      intro w hw hne heq
      dsimp only [simpPrefix] at heq
      by_cases hwn : w < n + 1
      · have hpos := restrictInit_getD_pos n k2 ⟨w, hwn⟩ c
        dsimp only at hpos; rw [hpos] at heq
        by_cases hwk2 : (⟨w, hwn⟩ : Fin (n + 1)) = k2
        · simp [hwk2] at heq
        · simp only [hwk2, ↓reduceDIte, Sum.inr.injEq] at heq
          dsimp only [u1'] at heq
          by_cases hu1n : u1 < n + 1
          · simp only [hu1n, ↓reduceIte] at heq
            have hdrop_eq : dropFin k2 ⟨w, hwn⟩ hwk2 = dropFin k2 k1 hk12 := Fin.ext heq
            have hsu1 : k2.succAbove (dropFin k2 ⟨w, hwn⟩ hwk2) = ⟨w, hwn⟩ := by
              unfold dropFin
              by_cases hlt : w < k2.val
              · simp only [hlt, ↓reduceDIte]; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
              · simp only [hlt, ↓reduceDIte]
                have hnv : w ≠ k2.val := fun h => hwk2 (Fin.ext h)
                ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp <;> omega
            have hsu2 : k2.succAbove (dropFin k2 k1 hk12) = k1 := by
              unfold dropFin
              by_cases hlt : k1.val < k2.val
              · simp only [hlt, ↓reduceDIte]; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
              · simp only [hlt, ↓reduceDIte]
                have hnv : k1.val ≠ k2.val := fun h => hk12 (Fin.ext h)
                ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp <;> omega
            have hw_k1 : (⟨w, hwn⟩ : Fin (n + 1)) = k1 := by rw [← hsu1, hdrop_eq, hsu2]
            have hval := congrArg Fin.val hw_k1
            simp [k1, varOf, hu1n] at hval
            exact hne hval
          · simp only [hu1n, ↓reduceIte] at heq
            have := (dropFin k2 ⟨w, hwn⟩ hwk2).isLt
            omega
      · set r := w - (n + 1)
        have hr : r < n + 1 := by omega
        have hweq : w = (n + 1) + r := by omega
        rw [hweq] at heq
        have hneg := restrictInit_getD_neg n k2 ⟨r, hr⟩ c
        dsimp only at hneg; rw [hneg] at heq
        by_cases hrk2 : (⟨r, hr⟩ : Fin (n + 1)) = k2
        · simp [hrk2] at heq
        · simp only [hrk2, ↓reduceDIte, Sum.inr.injEq] at heq
          dsimp only [u1'] at heq
          by_cases hu1n : u1 < n + 1
          · simp only [hu1n, ↓reduceIte] at heq
            have := (dropFin k2 k1 hk12).isLt
            omega
          · simp only [hu1n, ↓reduceIte] at heq
            have hdrop_eq : dropFin k2 ⟨r, hr⟩ hrk2 = dropFin k2 k1 hk12 := Fin.ext (by omega)
            have hsu1 : k2.succAbove (dropFin k2 ⟨r, hr⟩ hrk2) = ⟨r, hr⟩ := by
              unfold dropFin
              by_cases hlt : r < k2.val
              · simp only [hlt, ↓reduceDIte]; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
              · simp only [hlt, ↓reduceDIte]
                have hnv : r ≠ k2.val := fun h => hrk2 (Fin.ext h)
                ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp <;> omega
            have hsu2 : k2.succAbove (dropFin k2 k1 hk12) = k1 := by
              unfold dropFin
              by_cases hlt : k1.val < k2.val
              · simp only [hlt, ↓reduceDIte]; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
              · simp only [hlt, ↓reduceDIte]
                have hnv : k1.val ≠ k2.val := fun h => hk12 (Fin.ext h)
                ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp <;> omega
            have hr_k1 : (⟨r, hr⟩ : Fin (n + 1)) = k1 := by rw [← hsu1, hdrop_eq, hsu2]
            have hval := congrArg Fin.val hr_k1
            simp [k1, varOf, hu1n] at hval
            omega
    | succ step ih =>
      intro hstep
      obtain ⟨ih_st, ih_gs⟩ := ih (by omega)
      have hstep_lt : step < C.size := by omega
      obtain ⟨a1, a2, hainp, ha1, ha2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin step hstep_lt
      have hst_len : (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).1.length = 2 * (n + 1) + step :=
        simpPrefix_st_length (n + 1) n C (restrictInit n k2 c) (fun _ => none) (restrictInit_length n k2 c) step
      by_cases hsg0 : step = g0
      · subst hsg0
        have hev := resState_gate_eval n C k2 c step hstep_lt u1 u2 hinp (by omega) (by omega)
        have hres_none : (simpGate (C.gates.getD step ⟨GateOp.or, []⟩).op
            [resState n C k2 c u1, resState n C k2 c u2]
            (2 * n + (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).2.length)).2 = none := by
          rw [hu2_st]
          unfold simpGate
          cases resState n C k2 c u1 with
          | inl b1 => cases b1 <;> cases (C.gates.getD step ⟨GateOp.or, []⟩).op <;> cases ctrl <;> rfl
          | inr _ => cases (C.gates.getD step ⟨GateOp.or, []⟩).op <;> cases ctrl <;> rfl
        have hgs_eq : (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) (step + 1)).2 =
            (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).2 := by
          dsimp only [simpPrefix, simpStep]
          have h1 := resState_eq_prefix n C k2 c step u1 (Nat.le_of_lt hstep_lt) (by omega)
          have h2 := resState_eq_prefix n C k2 c step u2 (Nat.le_of_lt hstep_lt) (by omega)
          rw [hinp]
          simp only [List.map_cons, List.map_nil, show u1 < 2 * (n + 1) + step by omega,
            show u2 < 2 * (n + 1) + step by omega, ↓reduceIte, h1, h2, hres_none]
        refine ⟨?_, fun ng hng => ih_gs ng (hgs_eq ▸ hng)⟩
        intro w hw hne
        by_cases hlt : w < 2 * (n + 1) + step
        · rw [simpPrefix, simpStep_st_prefix (n + 1) n C (fun _ => none) step _ w (by omega)]
          exact ih_st w hlt hne
        · have hweq : w = 2 * (n + 1) + step := by omega
          subst hweq
          rw [resState_eq_prefix n C k2 c (step + 1) (2 * (n + 1) + step) hstep (by omega), hg0_st]
          intro h; cases h
      · have ha1_ne : a1 ≠ u1 := by
          intro heq
          have ha1_in : u1 ∈ inBoundUses (n + 1) C step := by
            unfold inBoundUses; rw [hainp, List.mem_filter]; exact ⟨by simp [heq], by simp [heq ▸ ha1]⟩
          have := huniq step hstep_lt ha1_in
          omega
        have ha2_ne : a2 ≠ u1 := by
          intro heq
          have ha2_in : u1 ∈ inBoundUses (n + 1) C step := by
            unfold inBoundUses; rw [hainp, List.mem_filter]; exact ⟨by simp [heq], by simp [heq ▸ ha2]⟩
          have := huniq step hstep_lt ha2_in
          omega
        have hs1_ne : (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).1.getD a1 (Sum.inl false) ≠ Sum.inr u1' :=
          ih_st a1 ha1 ha1_ne
        have hs2_ne : (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).1.getD a2 (Sum.inl false) ≠ Sum.inr u1' :=
          ih_st a2 ha2 ha2_ne
        set stS := (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).1
        set gsS := (simpPrefix (n + 1) n C (restrictInit n k2 c) (fun _ => none) step).2
        set s1 := stS.getD a1 (Sum.inl false)
        set s2 := stS.getD a2 (Sum.inl false)
        set res := simpGate (C.gates.getD step ⟨GateOp.or, []⟩).op [s1, s2] (2 * n + gsS.length)
        have hres1_ne : res.1 ≠ Sum.inr u1' := by
          dsimp only [res, simpGate]
          cases hs1 : s1 with
          | inl b1 =>
            cases (C.gates.getD step ⟨GateOp.or, []⟩).op <;> cases b1 <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;>
              first | exact hs2_ne | (intro h; cases h)
          | inr v1 =>
            cases hs2 : s2 with
            | inl b2 =>
              cases (C.gates.getD step ⟨GateOp.or, []⟩).op <;> cases b2 <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                first | (intro h; exact hs1_ne (by rw [hs1, h])) | (intro h; cases h)
            | inr v2 =>
              by_cases hv : v1 = v2
              · simp only [hv, ↓reduceIte]; intro h; exact hs1_ne (by rw [hs1, hv, h])
              · simp only [hv, ↓reduceIte]; intro h; injection h with heq; omega
        have hres2_ne : ∀ ng : Gate, res.2 = some ng → u1' ∉ ng.inputs := by
          intro ng hng
          dsimp only [res, simpGate] at hng
          cases hs1 : s1 with
          | inl b1 =>
            rw [hs1] at hng
            cases hop : (C.gates.getD step ⟨GateOp.or, []⟩).op <;> rw [hop] at hng <;>
              cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hng <;> cases hng
          | inr v1 =>
            rw [hs1] at hng
            cases hs2 : s2 with
            | inl b2 =>
              rw [hs2] at hng
              cases hop : (C.gates.getD step ⟨GateOp.or, []⟩).op <;> rw [hop] at hng <;>
                cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hng <;> cases hng
            | inr v2 =>
              rw [hs2] at hng
              by_cases hv : v1 = v2
              · simp [hv] at hng
              · simp only [hv, ↓reduceIte, Option.some.injEq] at hng
                rw [← hng]
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                exact ⟨fun h => hs1_ne (by rw [hs1, h]), fun h => hs2_ne (by rw [hs2, h])⟩
        have hins_eq : ((C.gates.getD step ⟨GateOp.or, []⟩).inputs.map fun u =>
            if u < 2 * (n + 1) + step then stS.getD u (Sum.inl false) else Sum.inl false) = [s1, s2] := by
          rw [hainp]; simp [ha1, ha2, s1, s2]
        refine ⟨?_, ?_⟩
        · intro w hw hne
          by_cases hlt : w < 2 * (n + 1) + step
          · rw [simpPrefix, simpStep_st_prefix (n + 1) n C (fun _ => none) step _ w (by rw [hst_len]; exact hlt)]
            exact ih_st w hlt hne
          · have hweq : w = 2 * (n + 1) + step := by omega
            subst hweq
            dsimp only [simpPrefix, simpStep]
            rw [hins_eq]
            change ((match res.2 with | none => (stS ++ [res.1], gsS) | some ng => (stS ++ [res.1], gsS ++ [ng])).1).getD
                (2 * (n + 1) + step) (Sum.inl false) ≠ Sum.inr u1'
            have hst_len' : stS.length = 2 * (n + 1) + step := hst_len
            cases res.2 with
            | none =>
              dsimp only
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              simp [hst_len', hres1_ne]
            | some ng =>
              dsimp only
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              simp [hst_len', hres1_ne]
        · intro ng hng
          dsimp only [simpPrefix, simpStep] at hng
          rw [hins_eq] at hng
          change ng ∈ (match res.2 with | none => (stS ++ [res.1], gsS) | some ng' => (stS ++ [res.1], gsS ++ [ng'])).2 at hng
          cases h2 : res.2 with
          | none => rw [h2] at hng; exact ih_gs ng hng
          | some ng' =>
            rw [h2] at hng
            simp only [List.mem_append, List.mem_singleton] at hng
            rcases hng with h1' | rfl
            · exact ih_gs ng h1'
            · exact hres2_ne ng h2
  obtain ⟨C', hMon', hComp', hC'_gs, _⟩ := restrict_circuit_exists (by omega) C hMon b hComp k2 c
  have hno_C' : ∀ ng ∈ C'.gates, u1' ∉ ng.inputs := by
    rw [hC'_gs]
    exact (hno_u1' C.size (le_refl _)).2
  have hout0 : outdeg n C' u1' = 0 := by
    unfold outdeg
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_range] at hg
    rw [List.count_eq_zero]
    intro hmem
    unfold inBoundUses at hmem
    rw [List.mem_filter] at hmem
    have hgt_mem : C'.gates.getD g ⟨GateOp.or, []⟩ ∈ C'.gates := by
      have : C'.gates.getD g ⟨GateOp.or, []⟩ = C'.gates[g]'hg := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
      exact this ▸ List.getElem_mem hg
    exact hno_C' _ hgt_mem hmem.1
  by_cases hu1n : u1 < n + 1
  · have hpos := outdeg_pos_lit_ge_one hn C' hMon' (xor b c) hComp' (dropFin k2 k1 hk12)
    have hq : u1' = (dropFin k2 k1 hk12).val := by simp [u1', hu1n]
    rw [hq] at hout0; omega
  · have hneg := outdeg_neg_lit_ge_one hn C' hMon' (xor b c) hComp' (dropFin k2 k1 hk12)
    have hq : u1' = n + (dropFin k2 k1 hk12).val := by simp [u1', hu1n]
    rw [hq] at hout0; omega

lemma lemma5_const_feed {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (k : Fin n) (h h' : ℕ) (hh : h < C.size) (hh' : h' < C.size)
    (c0 val0 : Bool) (hconst : ∀ x : Fin n → Bool, x k = c0 → wireVal C x (2 * n + h) = val0)
    (hfeed : 2 * n + h ∈ inBoundUses n C h')
    (l : ℕ) (hl : l = k.val ∨ l = n + k.val) (hl_in : l ∈ inBoundUses n C h') :
    let lval := if l = k.val then c0 else !c0
    ((C.gates.getD h' ⟨GateOp.or, []⟩).op = GateOp.and ∧ val0 = true ∧ lval = false) ∨
    ((C.gates.getD h' ⟨GateOp.or, []⟩).op = GateOp.or ∧ val0 = false ∧ lval = true) := by
  obtain ⟨v1, v2, hinp, hv1, hv2, _⟩ := strict_binary_of_min hn C hMon b hComp hMin h' hh'
  have hgt_op : (C.gates.getD h' ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C.gates.getD h' ⟨GateOp.or, []⟩ = C.gates[h']'hh' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh']
    exact (hMon _ (this ▸ List.getElem_mem hh')).1
  have hmem : ∀ z, z ∈ inBoundUses n C h' → z = v1 ∨ z = v2 := by
    intro z hz; unfold inBoundUses at hz; rw [hinp, List.mem_filter] at hz; simpa using hz.1
  have hfeed_lt : 2 * n + h < 2 * n + h' := by
    unfold inBoundUses at hfeed; rw [List.mem_filter] at hfeed; exact of_decide_eq_true hfeed.2
  have hl_lt : l < 2 * n + h' := by
    unfold inBoundUses at hl_in; rw [List.mem_filter] at hl_in; exact of_decide_eq_true hl_in.2
  have hhv : (v1 = 2 * n + h ∧ v2 = l) ∨ (v1 = l ∧ v2 = 2 * n + h) := by
    rcases hmem _ hfeed with h1 | h1 <;> rcases hmem _ hl_in with h2 | h2
    · exfalso; rcases hl with rfl | rfl <;> omega
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exfalso; rcases hl with rfl | rfl <;> omega
  have hval_h' : ∀ x : Fin n → Bool, wireVal C x (2 * n + h') =
      (C.gates.getD h' ⟨GateOp.or, []⟩).op.eval [wireVal C x (2 * n + h), wireVal C x l] := by
    intro x
    rw [wireVal_gate C x h' hh', hinp]
    rcases hhv with ⟨hv1e, hv2e⟩ | ⟨hv1e, hv2e⟩
    · simp only [List.map_cons, List.map_nil, hv1e, hv2e, hfeed_lt, hl_lt, ↓reduceIte]
    · simp only [List.map_cons, List.map_nil, hv1e, hv2e, hfeed_lt, hl_lt, ↓reduceIte]
      rcases hgt_op with hop | hop <;> (rw [hop]; simp [GateOp.eval])
      · cases wireVal C x (2 * n + h) <;> cases wireVal C x l <;> rfl
      · cases wireVal C x (2 * n + h) <;> cases wireVal C x l <;> rfl
  have hl_eval : ∀ x : Fin n → Bool, wireVal C x l = if l = k.val then x k else !x k := by
    intro x
    rcases hl with rfl | rfl
    · simp only [↓reduceIte, wireVal_pos_lit]
    · have hne : n + k.val ≠ k.val := by omega
      simp only [hne, ↓reduceIte, wireVal_neg_lit]
  dsimp only
  rcases hgt_op with hop | hop
  · cases hval0 : val0 <;> cases hlval : (if l = k.val then c0 else !c0)
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inr (2 * n + h))
        (by intro u hu; cases hu; exact hfeed_lt)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0, hxk, hlval]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl1 : (if l = k.val then x k else !x k) = true := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl1]; cases wireVal C x (2 * n + h) <;> rfl
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inl false)
        (by intro u hu; cases hu)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl0 : (if l = k.val then x k else !x k) = false := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl0]; cases wireVal C x (2 * n + h) <;> rfl
    · exact Or.inl ⟨hop, rfl, rfl⟩
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inr l)
        (by intro u hu; cases hu; exact hl_lt)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.all_cons, List.all_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0, hxk, hlval]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl0 : (if l = k.val then x k else !x k) = false := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl0]; cases wireVal C x (2 * n + h) <;> rfl
  · cases hval0 : val0 <;> cases hlval : (if l = k.val then c0 else !c0)
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inr l)
        (by intro u hu; cases hu; exact hl_lt)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0, hxk, hlval]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl1 : (if l = k.val then x k else !x k) = true := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl1]; cases wireVal C x (2 * n + h) <;> rfl
    · exact Or.inr ⟨hop, rfl, rfl⟩
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inl true)
        (by intro u hu; cases hu)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl1 : (if l = k.val then x k else !x k) = true := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl1]; cases wireVal C x (2 * n + h) <;> rfl
    · exfalso
      apply not_equiv_const_or_earlier hn C hMon b hComp hMin h' hh' (Sum.inr (2 * n + h))
        (by intro u hu; cases hu; exact hfeed_lt)
      intro x; dsimp only [evalSym]; rw [hval_h' x, hop, hl_eval x]
      simp only [GateOp.eval, List.any_cons, List.any_nil, id_eq]
      by_cases hxk : x k = c0
      · have hh0 := hconst x hxk; rw [hval0] at hh0; rw [hh0, hxk, hlval]; rfl
      · have hxk' : x k = !c0 := by cases hxk1 : x k <;> cases c0 <;> simp [hxk1] at hxk ⊢
        have hl0 : (if l = k.val then x k else !x k) = false := by
          rw [hxk']; by_cases hlk : l = k.val <;> (simp only [hlk, ↓reduceIte] at hlval ⊢; cases c0 <;> simp at hlval ⊢)
        rw [hl0]; cases wireVal C x (2 * n + h) <;> rfl

lemma exists_child_of_const_under_bit {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : SizeMin (n + 1) C)
    (k : Fin (n + 1)) (c0 val0 : Bool) (g : ℕ) (hg : g < C.size)
    (hconst : ∀ x : Fin (n + 1) → Bool, x k = c0 → wireVal C x (2 * (n + 1) + g) = val0) :
    ∃ h : ℕ, h < C.size ∧ 2 * (n + 1) + g ∈ inBoundUses (n + 1) C h := by
  have hne_out : 2 * (n + 1) + g ≠ C.output := by
    intro heq
    let y0 : Fin n → Bool := fun _ => false
    let j0 : Fin n := ⟨0, by omega⟩
    have h0 := hconst (insertBit k c0 y0) (insertBit_self k c0 y0)
    have h1 := hconst (insertBit k c0 (Function.update y0 j0 true)) (insertBit_self k c0 _)
    rw [heq, hComp, parityBool_insertBit] at h0 h1
    rw [parityBool_update] at h1
    simp only [y0, Bool.false_xor] at h0 h1
    rw [← h0] at h1
    cases b <;> cases c0 <;> cases parityBool (fun _ : Fin n => false) <;> simp at h1
  have hpos := outdeg_gate_ge_one_of_min (by omega) C hMon b hComp hMin g hg hne_out
  have hne0 : (Finset.range C.size).sum (fun h => (inBoundUses (n + 1) C h).count (2 * (n + 1) + g)) ≠ 0 := by
    unfold outdeg at hpos; omega
  obtain ⟨h, hh_mem, hcnt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  exact ⟨h, Finset.mem_range.mp hh_mem, List.count_pos_iff.mp (Nat.pos_of_ne_zero hcnt)⟩

lemma case1_extra_kill {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : LexMin (n + 1) C)
    (k : Fin (n + 1)) (c0 : Bool) :
    let D := (Finset.range C.size).filter fun g =>
      k.val ∈ inBoundUses (n + 1) C g ∨ (n + 1) + k.val ∈ inBoundUses (n + 1) C g
    let S := D.filter fun g =>
      (k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = !c0) ∨
      ((n + 1) + k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = c0)
    2 ≤ S.card →
    ∃ C' : Circuit, ∃ b' : Bool, Monotone2 C' ∧ ComputesParity n C' b' ∧ C'.size + (D.card + 2) ≤ C.size := by
  classical
  intro D S hS2
  obtain ⟨C', hMon', hComp', _, hsz_bound⟩ := restrict_circuit_exists hn C hMon b hComp k c0
  have hpos_st : resState n C k c0 k.val = Sum.inl c0 := by
    rw [← resState_eq_prefix n C k c0 0 k.val (Nat.zero_le _) (by omega), simpPrefix,
      restrictInit_getD_pos n k k c0]; simp
  have hneg_st : resState n C k c0 ((n + 1) + k.val) = Sum.inl (!c0) := by
    rw [← resState_eq_prefix n C k c0 0 ((n + 1) + k.val) (Nat.zero_le _) (by omega), simpPrefix,
      restrictInit_getD_neg n k k c0]; simp
  have hD_elim : ∀ g ∈ D, isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) g = true := by
    intro g hg
    have hg_lt : g < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
    have hg_in := (Finset.mem_filter.mp hg).2
    obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 g hg_lt
    apply isElim_of_const_in n C k c0 g hg_lt u1 u2 hinp hu1 hu2
    have hmem : ∀ z, z ∈ inBoundUses (n + 1) C g → z = u1 ∨ z = u2 := by
      intro z hz; unfold inBoundUses at hz; rw [hinp, List.mem_filter] at hz; simpa using hz.1
    rcases hg_in with h1 | h1
    · rcases hmem _ h1 with rfl | rfl
      · exact Or.inl ⟨c0, hpos_st⟩
      · exact Or.inr ⟨c0, hpos_st⟩
    · rcases hmem _ h1 with rfl | rfl
      · exact Or.inl ⟨!c0, hneg_st⟩
      · exact Or.inr ⟨!c0, hneg_st⟩
  set SA := D.filter fun g =>
    k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = !c0
  set SB := D.filter fun g =>
    (n + 1) + k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = c0
  have hS_eq : S = SA ∪ SB := by
    ext g; simp only [S, SA, SB, Finset.mem_union, Finset.mem_filter]; tauto
  have hgt_op_of_lt : ∀ g : ℕ, g < C.size → (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    intro g hg
    have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    exact (hMon _ (this ▸ List.getElem_mem hg)).1
  have hop_eq_of_isAnd : ∀ g : ℕ, g < C.size →
      (isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = true → (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and) ∧
      (isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = false → (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or) := by
    intro g hg
    rcases hgt_op_of_lt g hg with h | h <;> rw [h] <;> simp [isAndOp]
  have hSA_props : ∀ g ∈ SA, g < C.size ∧ resState n C k c0 (2 * (n + 1) + g) = Sum.inl c0 ∧
      (∀ x : Fin (n + 1) → Bool, x k = c0 → wireVal C x (2 * (n + 1) + g) = c0) := by
    intro g hg
    have hgD := (Finset.mem_filter.mp hg).1
    have hg_lt : g < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hgD).1
    obtain ⟨hin, his⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 g hg_lt
    have hmem : k.val = u1 ∨ k.val = u2 := by
      unfold inBoundUses at hin; rw [hinp, List.mem_filter] at hin; simpa using hin.1
    refine ⟨hg_lt, ?_, ?_⟩
    · cases c0
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and := (hop_eq_of_isAnd g hg_lt).1 his
        exact resState_and_false n C k false g hg_lt u1 u2 hop hinp hu1 hu2
          (by rcases hmem with rfl | rfl; exact Or.inl hpos_st; exact Or.inr hpos_st)
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or := (hop_eq_of_isAnd g hg_lt).2 his
        exact resState_or_true n C k true g hg_lt u1 u2 hop hinp hu1 hu2
          (by rcases hmem with rfl | rfl; exact Or.inl hpos_st; exact Or.inr hpos_st)
    · intro x hxk
      rw [wireVal_gate C x g hg_lt, hinp]
      cases c0
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and := (hop_eq_of_isAnd g hg_lt).1 his
        rw [hop]
        simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
          GateOp.eval, List.all_cons, List.all_nil, id_eq]
        rcases hmem with rfl | rfl <;> rw [wireVal_pos_lit, hxk] <;> simp
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or := (hop_eq_of_isAnd g hg_lt).2 his
        rw [hop]
        simp only [List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
          GateOp.eval, List.any_cons, List.any_nil, id_eq]
        rcases hmem with rfl | rfl <;> rw [wireVal_pos_lit, hxk] <;> simp
  have hSB_props : ∀ g ∈ SB, g < C.size ∧ resState n C k c0 (2 * (n + 1) + g) = Sum.inl (!c0) ∧
      (∀ x : Fin (n + 1) → Bool, x k = c0 → wireVal C x (2 * (n + 1) + g) = !c0) := by
    intro g hg
    have hgD := (Finset.mem_filter.mp hg).1
    have hg_lt : g < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hgD).1
    obtain ⟨hin, his⟩ := (Finset.mem_filter.mp hg).2
    obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 g hg_lt
    have hmem : (n + 1) + k.val = u1 ∨ (n + 1) + k.val = u2 := by
      unfold inBoundUses at hin; rw [hinp, List.mem_filter] at hin; simpa using hin.1
    refine ⟨hg_lt, ?_, ?_⟩
    · cases c0
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or := (hop_eq_of_isAnd g hg_lt).2 his
        exact resState_or_true n C k false g hg_lt u1 u2 hop hinp hu1 hu2
          (by rcases hmem with rfl | rfl; exact Or.inl hneg_st; exact Or.inr hneg_st)
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and := (hop_eq_of_isAnd g hg_lt).1 his
        exact resState_and_false n C k true g hg_lt u1 u2 hop hinp hu1 hu2
          (by rcases hmem with rfl | rfl; exact Or.inl hneg_st; exact Or.inr hneg_st)
    · intro x hxk
      rw [wireVal_gate C x g hg_lt, hinp]
      cases c0
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.or := (hop_eq_of_isAnd g hg_lt).2 his
        rw [hop]
        simp only [Bool.not_false, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
          GateOp.eval, List.any_cons, List.any_nil, id_eq]
        rcases hmem with rfl | rfl <;> rw [wireVal_neg_lit, hxk] <;> simp
      · have hop : (C.gates.getD g ⟨GateOp.or, []⟩).op = GateOp.and := (hop_eq_of_isAnd g hg_lt).1 his
        rw [hop]
        simp only [Bool.not_true, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
          GateOp.eval, List.all_cons, List.all_nil, id_eq]
        rcases hmem with rfl | rfl <;> rw [wireVal_neg_lit, hxk] <;> simp
  have hextra : ∃ h1 h2 : ℕ, h1 < C.size ∧ h2 < C.size ∧ h1 ≠ h2 ∧ h1 ∉ D ∧ h2 ∉ D ∧
      isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h1 = true ∧
      isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h2 = true := by
    by_cases hA_ne : SA.Nonempty
    · by_cases hB_ne : SB.Nonempty
      · obtain ⟨ga, hga⟩ := hA_ne
        obtain ⟨gb, hgb⟩ := hB_ne
        obtain ⟨hga_lt, hga_st, hga_c⟩ := hSA_props ga hga
        obtain ⟨hgb_lt, hgb_st, hgb_c⟩ := hSB_props gb hgb
        obtain ⟨ha, hha_lt, hha_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 c0 ga hga_lt hga_c
        obtain ⟨hb, hhb_lt, hhb_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 (!c0) gb hgb_lt hgb_c
        have hha_notD : ha ∉ D := by
          intro hD
          exact lemma3_no_D_to_D (by omega) C hMon b hComp hMin k ga ha hga_lt hha_lt
            (Finset.mem_filter.mp (Finset.mem_filter.mp hga).1).2 (Finset.mem_filter.mp hD).2 hha_in
        have hhb_notD : hb ∉ D := by
          intro hD
          exact lemma3_no_D_to_D (by omega) C hMon b hComp hMin k gb hb hgb_lt hhb_lt
            (Finset.mem_filter.mp (Finset.mem_filter.mp hgb).1).2 (Finset.mem_filter.mp hD).2 hhb_in
        have hne_ab : ha ≠ hb := by
          intro heq; subst heq
          obtain ⟨hga_in, hga_is⟩ := (Finset.mem_filter.mp hga).2
          obtain ⟨hgb_in, hgb_is⟩ := (Finset.mem_filter.mp hgb).2
          cases c0
          · have hga_op := (hop_eq_of_isAnd ga hga_lt).1 hga_is
            have hgb_op := (hop_eq_of_isAnd gb hgb_lt).2 hgb_is
            exact lemma4_strong_no_mixed_merge (by omega) C hMon b hComp hMin k ga gb ha
              hga_lt hgb_lt hha_lt hga_op hga_in hgb_op hgb_in hha_in hhb_in
          · have hga_op := (hop_eq_of_isAnd ga hga_lt).2 hga_is
            have hgb_op := (hop_eq_of_isAnd gb hgb_lt).1 hgb_is
            exact lemma4_strong_no_mixed_merge_dual (by omega) C hMon b hComp hMin k ga gb ha
              hga_lt hgb_lt hha_lt hga_op hga_in hgb_op hgb_in hha_in hhb_in
        have hel_a : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) ha = true := by
          obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 ha hha_lt
          apply isElim_of_const_in n C k c0 ha hha_lt u1 u2 hinp hu1 hu2
          unfold inBoundUses at hha_in; rw [hinp, List.mem_filter] at hha_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hha_in
          rcases hha_in.1 with rfl | rfl
          · exact Or.inl ⟨c0, hga_st⟩
          · exact Or.inr ⟨c0, hga_st⟩
        have hel_b : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) hb = true := by
          obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 hb hhb_lt
          apply isElim_of_const_in n C k c0 hb hhb_lt u1 u2 hinp hu1 hu2
          unfold inBoundUses at hhb_in; rw [hinp, List.mem_filter] at hhb_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hhb_in
          rcases hhb_in.1 with rfl | rfl
          · exact Or.inl ⟨!c0, hgb_st⟩
          · exact Or.inr ⟨!c0, hgb_st⟩
        exact ⟨ha, hb, hha_lt, hhb_lt, hne_ab, hha_notD, hhb_notD, hel_a, hel_b⟩
      · have hB_empty : SB = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB_ne
        have hSA2 : 2 ≤ SA.card := by rw [hS_eq, hB_empty, Finset.union_empty] at hS2; exact hS2
        obtain ⟨g1, hg1, g2, hg2, hg12⟩ := Finset.one_lt_card.mp (by omega : 1 < SA.card)
        obtain ⟨hg1_lt, hg1_st, hg1_c⟩ := hSA_props g1 hg1
        obtain ⟨hg2_lt, hg2_st, hg2_c⟩ := hSA_props g2 hg2
        obtain ⟨h1, hh1_lt, hh1_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 c0 g1 hg1_lt hg1_c
        obtain ⟨h2, hh2_lt, hh2_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 c0 g2 hg2_lt hg2_c
        have hh1_notD : h1 ∉ D := fun hD =>
          lemma3_no_D_to_D (by omega) C hMon b hComp hMin k g1 h1 hg1_lt hh1_lt
            (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2 (Finset.mem_filter.mp hD).2 hh1_in
        have hh2_notD : h2 ∉ D := fun hD =>
          lemma3_no_D_to_D (by omega) C hMon b hComp hMin k g2 h2 hg2_lt hh2_lt
            (Finset.mem_filter.mp (Finset.mem_filter.mp hg2).1).2 (Finset.mem_filter.mp hD).2 hh2_in
        have hel_1 : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h1 = true := by
          obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h1 hh1_lt
          apply isElim_of_const_in n C k c0 h1 hh1_lt u1 u2 hinp hu1 hu2
          unfold inBoundUses at hh1_in; rw [hinp, List.mem_filter] at hh1_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh1_in
          rcases hh1_in.1 with rfl | rfl
          · exact Or.inl ⟨c0, hg1_st⟩
          · exact Or.inr ⟨c0, hg1_st⟩
        by_cases hne12 : h1 ≠ h2
        · have hel_2 : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h2 = true := by
            obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h2 hh2_lt
            apply isElim_of_const_in n C k c0 h2 hh2_lt u1 u2 hinp hu1 hu2
            unfold inBoundUses at hh2_in; rw [hinp, List.mem_filter] at hh2_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hh2_in
            rcases hh2_in.1 with rfl | rfl
            · exact Or.inl ⟨c0, hg2_st⟩
            · exact Or.inr ⟨c0, hg2_st⟩
          exact ⟨h1, h2, hh1_lt, hh2_lt, hne12, hh1_notD, hh2_notD, hel_1, hel_2⟩
        · push_neg at hne12; subst hne12
          obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h1 hh1_lt
          have hgt_op : (C.gates.getD h1 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
            have : C.gates.getD h1 ⟨GateOp.or, []⟩ = C.gates[h1]'hh1_lt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh1_lt]
            exact (hMon _ (this ▸ List.getElem_mem hh1_lt)).1
          have hmem : ∀ z, z ∈ inBoundUses (n + 1) C h1 → z = u1 ∨ z = u2 := by
            intro z hz; unfold inBoundUses at hz; rw [hinp, List.mem_filter] at hz; simpa using hz.1
          have hu12 : (u1 = 2 * (n + 1) + g1 ∧ u2 = 2 * (n + 1) + g2) ∨ (u1 = 2 * (n + 1) + g2 ∧ u2 = 2 * (n + 1) + g1) := by
            rcases hmem _ hh1_in with h1' | h1' <;> rcases hmem _ hh2_in with h2' | h2'
            · omega
            · exact Or.inl ⟨h1'.symm, h2'.symm⟩
            · exact Or.inr ⟨h2'.symm, h1'.symm⟩
            · omega
          have hh1_st : resState n C k c0 (2 * (n + 1) + h1) = Sum.inl c0 := by
            apply resState_both_const n C k c0 h1 hh1_lt u1 u2 hgt_op hinp hu1 hu2 c0
            · rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hg1_st; exact hg2_st
            · rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hg2_st; exact hg1_st
          have hh1_c : ∀ x : Fin (n + 1) → Bool, x k = c0 → wireVal C x (2 * (n + 1) + h1) = c0 := by
            intro x hxk
            rw [wireVal_gate C x h1 hh1_lt, hinp]
            rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hgt_op with hop | hop <;>
            (rw [hop]; simp [GateOp.eval, hu1, hu2, hg1_c x hxk, hg2_c x hxk])
          obtain ⟨h', hh'_lt, hh'_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 c0 h1 hh1_lt hh1_c
          have hh'_ne : h1 ≠ h' := by
            unfold inBoundUses at hh'_in; rw [List.mem_filter] at hh'_in
            have := of_decide_eq_true hh'_in.2; omega
          have hh'_notD : h' ∉ D := by
            intro hD
            have hDin := (Finset.mem_filter.mp hD).2
            rcases hDin with hlp | hln
            · have h5 := lemma5_const_feed (by omega) C hMon b hComp hMin.1 k h1 h' hh1_lt hh'_lt
                c0 c0 hh1_c hh'_in k.val (Or.inl rfl) hlp
              simp only [↓reduceIte] at h5
              rcases h5 with ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩ <;> rw [h1'] at h2' <;> cases h2'
            · have h5 := lemma5_const_feed (by omega) C hMon b hComp hMin.1 k h1 h' hh1_lt hh'_lt
                c0 c0 hh1_c hh'_in ((n + 1) + k.val) (Or.inr rfl) hln
              have hne_l : (n + 1) + k.val ≠ k.val := by omega
              simp only [hne_l, ↓reduceIte] at h5
              have hh'_SB : h' ∈ SB := by
                apply Finset.mem_filter.mpr
                refine ⟨hD, hln, ?_⟩
                rcases h5 with ⟨hop, hc1, _⟩ | ⟨hop, hc0, _⟩
                · rw [hop, hc1]; rfl
                · rw [hop, hc0]; rfl
              rw [hB_empty] at hh'_SB
              exact Finset.notMem_empty h' hh'_SB
          have hel_' : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h' = true := by
            obtain ⟨w1, w2, hwinp, hw1, hw2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h' hh'_lt
            apply isElim_of_const_in n C k c0 h' hh'_lt w1 w2 hwinp hw1 hw2
            unfold inBoundUses at hh'_in; rw [hwinp, List.mem_filter] at hh'_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'_in
            rcases hh'_in.1 with rfl | rfl
            · exact Or.inl ⟨c0, hh1_st⟩
            · exact Or.inr ⟨c0, hh1_st⟩
          exact ⟨h1, h', hh1_lt, hh'_lt, hh'_ne, hh1_notD, hh'_notD, hel_1, hel_'⟩
    · have hA_empty : SA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA_ne
      have hSB2 : 2 ≤ SB.card := by rw [hS_eq, hA_empty, Finset.empty_union] at hS2; exact hS2
      obtain ⟨g1, hg1, g2, hg2, hg12⟩ := Finset.one_lt_card.mp (by omega : 1 < SB.card)
      obtain ⟨hg1_lt, hg1_st, hg1_c⟩ := hSB_props g1 hg1
      obtain ⟨hg2_lt, hg2_st, hg2_c⟩ := hSB_props g2 hg2
      obtain ⟨h1, hh1_lt, hh1_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 (!c0) g1 hg1_lt hg1_c
      obtain ⟨h2, hh2_lt, hh2_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 (!c0) g2 hg2_lt hg2_c
      have hh1_notD : h1 ∉ D := fun hD =>
        lemma3_no_D_to_D (by omega) C hMon b hComp hMin k g1 h1 hg1_lt hh1_lt
          (Finset.mem_filter.mp (Finset.mem_filter.mp hg1).1).2 (Finset.mem_filter.mp hD).2 hh1_in
      have hh2_notD : h2 ∉ D := fun hD =>
        lemma3_no_D_to_D (by omega) C hMon b hComp hMin k g2 h2 hg2_lt hh2_lt
          (Finset.mem_filter.mp (Finset.mem_filter.mp hg2).1).2 (Finset.mem_filter.mp hD).2 hh2_in
      have hel_1 : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h1 = true := by
        obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h1 hh1_lt
        apply isElim_of_const_in n C k c0 h1 hh1_lt u1 u2 hinp hu1 hu2
        unfold inBoundUses at hh1_in; rw [hinp, List.mem_filter] at hh1_in
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh1_in
        rcases hh1_in.1 with rfl | rfl
        · exact Or.inl ⟨!c0, hg1_st⟩
        · exact Or.inr ⟨!c0, hg1_st⟩
      by_cases hne12 : h1 ≠ h2
      · have hel_2 : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h2 = true := by
          obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h2 hh2_lt
          apply isElim_of_const_in n C k c0 h2 hh2_lt u1 u2 hinp hu1 hu2
          unfold inBoundUses at hh2_in; rw [hinp, List.mem_filter] at hh2_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh2_in
          rcases hh2_in.1 with rfl | rfl
          · exact Or.inl ⟨!c0, hg2_st⟩
          · exact Or.inr ⟨!c0, hg2_st⟩
        exact ⟨h1, h2, hh1_lt, hh2_lt, hne12, hh1_notD, hh2_notD, hel_1, hel_2⟩
      · push_neg at hne12; subst hne12
        obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h1 hh1_lt
        have hgt_op : (C.gates.getD h1 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
          have : C.gates.getD h1 ⟨GateOp.or, []⟩ = C.gates[h1]'hh1_lt := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh1_lt]
          exact (hMon _ (this ▸ List.getElem_mem hh1_lt)).1
        have hmem : ∀ z, z ∈ inBoundUses (n + 1) C h1 → z = u1 ∨ z = u2 := by
          intro z hz; unfold inBoundUses at hz; rw [hinp, List.mem_filter] at hz; simpa using hz.1
        have hu12 : (u1 = 2 * (n + 1) + g1 ∧ u2 = 2 * (n + 1) + g2) ∨ (u1 = 2 * (n + 1) + g2 ∧ u2 = 2 * (n + 1) + g1) := by
          rcases hmem _ hh1_in with h1' | h1' <;> rcases hmem _ hh2_in with h2' | h2'
          · omega
          · exact Or.inl ⟨h1'.symm, h2'.symm⟩
          · exact Or.inr ⟨h2'.symm, h1'.symm⟩
          · omega
        have hh1_st : resState n C k c0 (2 * (n + 1) + h1) = Sum.inl (!c0) := by
          apply resState_both_const n C k c0 h1 hh1_lt u1 u2 hgt_op hinp hu1 hu2 (!c0)
          · rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hg1_st; exact hg2_st
          · rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hg2_st; exact hg1_st
        have hh1_c : ∀ x : Fin (n + 1) → Bool, x k = c0 → wireVal C x (2 * (n + 1) + h1) = !c0 := by
          intro x hxk
          rw [wireVal_gate C x h1 hh1_lt, hinp]
          rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hgt_op with hop | hop <;>
          (rw [hop]; simp [GateOp.eval, hu1, hu2, hg1_c x hxk, hg2_c x hxk])
        obtain ⟨h', hh'_lt, hh'_in⟩ := exists_child_of_const_under_bit hn C hMon b hComp hMin.1 k c0 (!c0) h1 hh1_lt hh1_c
        have hh'_ne : h1 ≠ h' := by
          unfold inBoundUses at hh'_in; rw [List.mem_filter] at hh'_in
          have := of_decide_eq_true hh'_in.2; omega
        have hh'_notD : h' ∉ D := by
          intro hD
          have hDin := (Finset.mem_filter.mp hD).2
          rcases hDin with hlp | hln
          · have h5 := lemma5_const_feed (by omega) C hMon b hComp hMin.1 k h1 h' hh1_lt hh'_lt
              c0 (!c0) hh1_c hh'_in k.val (Or.inl rfl) hlp
            simp only [↓reduceIte] at h5
            have hh'_SA : h' ∈ SA := by
              apply Finset.mem_filter.mpr
              refine ⟨hD, hlp, ?_⟩
              rcases h5 with ⟨hop, _, hc0⟩ | ⟨hop, _, hc1⟩
              · rw [hop, hc0]; rfl
              · rw [hop, hc1]; rfl
            rw [hA_empty] at hh'_SA
            exact Finset.notMem_empty h' hh'_SA
          · have h5 := lemma5_const_feed (by omega) C hMon b hComp hMin.1 k h1 h' hh1_lt hh'_lt
              c0 (!c0) hh1_c hh'_in ((n + 1) + k.val) (Or.inr rfl) hln
            have hne_l : (n + 1) + k.val ≠ k.val := by omega
            simp only [hne_l, ↓reduceIte] at h5
            rcases h5 with ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩ <;> rw [h1'] at h2' <;> cases h2'
        have hel_' : isElim (n + 1) n C (restrictInit n k c0) (fun _ => none) h' = true := by
          obtain ⟨w1, w2, hwinp, hw1, hw2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 h' hh'_lt
          apply isElim_of_const_in n C k c0 h' hh'_lt w1 w2 hwinp hw1 hw2
          unfold inBoundUses at hh'_in; rw [hwinp, List.mem_filter] at hh'_in
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'_in
          rcases hh'_in.1 with rfl | rfl
          · exact Or.inl ⟨!c0, hh1_st⟩
          · exact Or.inr ⟨!c0, hh1_st⟩
        exact ⟨h1, h', hh1_lt, hh'_lt, hh'_ne, hh1_notD, hh'_notD, hel_1, hel_'⟩
  obtain ⟨h1, h2, hh1_lt, hh2_lt, hne12, hh1_notD, hh2_notD, hel1, hel2⟩ := hextra
  set E := insert h1 (insert h2 D)
  have hE_card : E.card = D.card + 2 := by
    have h1_not : h1 ∉ insert h2 D := by simp [hne12, hh1_notD]
    rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem hh2_notD]
  have hsz := hsz_bound E
    (fun g hg => by
      simp only [E, Finset.mem_insert] at hg
      rcases hg with rfl | rfl | hgD
      · exact hh1_lt
      · exact hh2_lt
      · exact Finset.mem_range.mp (Finset.mem_filter.mp hgD).1)
    (fun g hg => by
      simp only [E, Finset.mem_insert] at hg
      rcases hg with rfl | rfl | hgD
      · exact hel1
      · exact hel2
      · exact hD_elim g hgD)
  rw [hE_card] at hsz
  exact ⟨C', xor b c0, hMon', hComp', hsz⟩

lemma deg_eq_D_card {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C) (k : Fin n) :
    let D := (Finset.range C.size).filter fun g =>
      k.val ∈ inBoundUses n C g ∨ n + k.val ∈ inBoundUses n C g
    D.card = outdeg n C k.val + outdeg n C (n + k.val) := by
  classical
  intro D
  have hcnt : ∀ g ∈ Finset.range C.size,
      (inBoundUses n C g).count k.val + (inBoundUses n C g).count (n + k.val) =
        if g ∈ D then 1 else 0 := by
    intro g hg
    have hg_lt : g < C.size := Finset.mem_range.mp hg
    obtain ⟨u1, u2, hinp, hu1, hu2, hne⟩ := strict_binary_of_min hn C hMon b hComp hMin g hg_lt
    have hib : inBoundUses n C g = [u1, u2] := by
      unfold inBoundUses; rw [hinp]; simp [hu1, hu2]
    have hcp : (inBoundUses n C g).count k.val ≤ 1 := by
      rw [hib]; simp only [List.count_cons, List.count_nil]; by_cases h1 : u1 = k.val <;> by_cases h2 : u2 = k.val <;> simp [h1, h2] <;> omega
    have hcn : (inBoundUses n C g).count (n + k.val) ≤ 1 := by
      rw [hib]; simp only [List.count_cons, List.count_nil]; by_cases h1 : u1 = n + k.val <;> by_cases h2 : u2 = n + k.val <;> simp [h1, h2] <;> omega
    by_cases hgD : g ∈ D
    · simp only [hgD, ↓reduceIte]
      rcases (Finset.mem_filter.mp hgD).2 with hp | hn'
      · have hnotn : n + k.val ∉ inBoundUses n C g := fun h => no_opp_lits_in_gate hn C hMon b hComp hMin g hg_lt k hp h
        have hp1 : 0 < (inBoundUses n C g).count k.val := List.count_pos_iff.mpr hp
        have hn0 : (inBoundUses n C g).count (n + k.val) = 0 := List.count_eq_zero.mpr hnotn
        omega
      · have hnotp : k.val ∉ inBoundUses n C g := fun h => no_opp_lits_in_gate hn C hMon b hComp hMin g hg_lt k h hn'
        have hn1 : 0 < (inBoundUses n C g).count (n + k.val) := List.count_pos_iff.mpr hn'
        have hp0 : (inBoundUses n C g).count k.val = 0 := List.count_eq_zero.mpr hnotp
        omega
    · simp only [hgD, ↓reduceIte]
      have hnot : ¬ (k.val ∈ inBoundUses n C g ∨ n + k.val ∈ inBoundUses n C g) :=
        fun h => hgD (Finset.mem_filter.mpr ⟨hg, h⟩)
      push_neg at hnot
      rw [List.count_eq_zero.mpr hnot.1, List.count_eq_zero.mpr hnot.2]
  unfold outdeg
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hcnt]
  have hsub : D ⊆ Finset.range C.size := Finset.filter_subset _ _
  simp only [Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  simp

lemma case1_elim_of_deg {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : LexMin (n + 1) C)
    (k : Fin (n + 1)) (m : ℕ) (hm : 3 ≤ m)
    (hdeg : m ≤ outdeg (n + 1) C k.val + outdeg (n + 1) C ((n + 1) + k.val)) :
    ∃ C' : Circuit, ∃ b' : Bool, Monotone2 C' ∧ ComputesParity n C' b' ∧ C'.size + (m + 2) ≤ C.size := by
  classical
  set D := (Finset.range C.size).filter fun g =>
    k.val ∈ inBoundUses (n + 1) C g ∨ (n + 1) + k.val ∈ inBoundUses (n + 1) C g
  set S0 := D.filter fun g =>
    (k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = !false) ∨
    ((n + 1) + k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = false)
  set S1 := D.filter fun g =>
    (k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = !true) ∨
    ((n + 1) + k.val ∈ inBoundUses (n + 1) C g ∧ isAndOp (C.gates.getD g ⟨GateOp.or, []⟩).op = true)
  have hD_card : D.card = outdeg (n + 1) C k.val + outdeg (n + 1) C ((n + 1) + k.val) :=
    deg_eq_D_card (by omega) C hMon b hComp hMin.1 k
  have hcov : D ⊆ S0 ∪ S1 := by
    intro g hg
    have hg_lt : g < C.size := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
    have hgt_op : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
      have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_lt]
      exact (hMon _ (this ▸ List.getElem_mem hg_lt)).1
    rw [Finset.mem_union]
    rcases (Finset.mem_filter.mp hg).2 with hp | hn' <;> rcases hgt_op with hop | hop
    · exact Or.inl (Finset.mem_filter.mpr ⟨hg, Or.inl ⟨hp, by rw [hop]; rfl⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hg, Or.inl ⟨hp, by rw [hop]; rfl⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hg, Or.inr ⟨hn', by rw [hop]; rfl⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hg, Or.inr ⟨hn', by rw [hop]; rfl⟩⟩)
  have hsum : D.card ≤ S0.card + S1.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le S0 S1)
  by_cases h0 : 2 ≤ S0.card
  · obtain ⟨C', b', hMon', hComp', hsz⟩ := case1_extra_kill hn C hMon b hComp hMin k false h0
    change C'.size + (D.card + 2) ≤ C.size at hsz
    exact ⟨C', b', hMon', hComp', by omega⟩
  · have h1 : 2 ≤ S1.card := by omega
    obtain ⟨C', b', hMon', hComp', hsz⟩ := case1_extra_kill hn C hMon b hComp hMin k true h1
    change C'.size + (D.card + 2) ≤ C.size at hsz
    exact ⟨C', b', hMon', hComp', by omega⟩

lemma any_n_ge3_elim_ge5 {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : LexMin (n + 1) C) :
    ∃ C' : Circuit, ∃ b' : Bool, Monotone2 C' ∧ ComputesParity n C' b' ∧ C'.size + 5 ≤ C.size := by
  have hsz_pos : 1 ≤ C.size := by
    have hdag := dag_sum_bound (n + 1) C hMon
    have h0 : 1 ≤ outdeg (n + 1) C 0 := outdeg_pos_lit_ge_one (by omega) C hMon b hComp ⟨0, by omega⟩
    have hle : outdeg (n + 1) C 0 ≤ (Finset.range (2 * (n + 1) + C.size)).sum (outdeg (n + 1) C) :=
      Finset.single_le_sum (f := outdeg (n + 1) C) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  obtain ⟨u1, u2, hinp, hu1, hu2, hne12⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin.1 0 (by omega)
  have hu1_lit : u1 < 2 * (n + 1) := by omega
  have hu2_lit : u2 < 2 * (n + 1) := by omega
  have hdiff : varOf (n + 1) u1 ≠ varOf (n + 1) u2 := by
    intro heq
    let k0 : Fin (n + 1) := ⟨varOf (n + 1) u1, by unfold varOf; split_ifs <;> omega⟩
    have hcases : (u1 = k0.val ∧ u2 = (n + 1) + k0.val) ∨ (u1 = (n + 1) + k0.val ∧ u2 = k0.val) := by
      have hk0v : k0.val = varOf (n + 1) u1 := rfl
      unfold varOf at heq hk0v
      by_cases h1 : u1 < n + 1 <;> by_cases h2 : u2 < n + 1 <;> simp only [h1, h2, ↓reduceIte] at heq hk0v
      · omega
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · omega
    have hib_p : k0.val ∈ inBoundUses (n + 1) C 0 := by
      unfold inBoundUses; rw [hinp, List.mem_filter]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [← h1]; simp, decide_eq_true (by omega)⟩
      · exact ⟨by rw [← h2]; simp, decide_eq_true (by omega)⟩
    have hib_n : (n + 1) + k0.val ∈ inBoundUses (n + 1) C 0 := by
      unfold inBoundUses; rw [hinp, List.mem_filter]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [← h2]; simp, decide_eq_true (by omega)⟩
      · exact ⟨by rw [← h1]; simp, decide_eq_true (by omega)⟩
    exact no_opp_lits_in_gate (by omega) C hMon b hComp hMin.1 0 (by omega) k0 hib_p hib_n
  have hu1_ge2 := lemma2_no_fanout1_two_lit hn C hMon b hComp hMin.1 0 (by omega) u1 u2 hinp hu1_lit hu2_lit hdiff
  let k1 : Fin (n + 1) := ⟨varOf (n + 1) u1, by unfold varOf; split_ifs <;> omega⟩
  have hdeg3 : 3 ≤ outdeg (n + 1) C k1.val + outdeg (n + 1) C ((n + 1) + k1.val) := by
    by_cases h1 : u1 < n + 1
    · have hk1 : k1.val = u1 := by simp [k1, varOf, h1]
      have hneg := outdeg_neg_lit_ge_one (by omega) C hMon b hComp k1
      rw [← hk1] at hu1_ge2; omega
    · have hk1 : (n + 1) + k1.val = u1 := by simp [k1, varOf, h1]; omega
      have hpos := outdeg_pos_lit_ge_one (by omega) C hMon b hComp k1
      rw [← hk1] at hu1_ge2; omega
  exact case1_elim_of_deg (by omega) C hMon b hComp hMin k1 3 (le_refl 3) hdeg3

def flipWire (n : ℕ) (mask : Fin n → Bool) (u : ℕ) : ℕ :=
  if h1 : u < n then
    if mask ⟨u, h1⟩ then n + u else u
  else if h2 : u < 2 * n then
    if mask ⟨u - n, by omega⟩ then u - n else u
  else u

def flipCircuit (n : ℕ) (mask : Fin n → Bool) (C : Circuit) : Circuit :=
  ⟨C.gates.map fun g => ⟨g.op, g.inputs.map (flipWire n mask)⟩, flipWire n mask C.output⟩

lemma flipWire_invol (n : ℕ) (mask : Fin n → Bool) (u : ℕ) :
    flipWire n mask (flipWire n mask u) = u := by
  by_cases h1 : u < n
  · by_cases hm : mask ⟨u, h1⟩ = true
    · have hstep : flipWire n mask u = n + u := by unfold flipWire; simp [h1, hm]
      rw [hstep]
      unfold flipWire
      simp only [show ¬ n + u < n by omega, show n + u < 2 * n by omega, ↓reduceDIte]
      have heq : (⟨n + u - n, by omega⟩ : Fin n) = ⟨u, h1⟩ := by ext; simp
      rw [heq, hm]; simp
    · have hstep : flipWire n mask u = u := by unfold flipWire; simp [h1, hm]
      rw [hstep, hstep]
  · by_cases h2 : u < 2 * n
    · by_cases hm : mask ⟨u - n, by omega⟩ = true
      · have hstep : flipWire n mask u = u - n := by unfold flipWire; simp [h1, h2, hm]
        rw [hstep]
        unfold flipWire
        simp only [show u - n < n by omega, ↓reduceDIte]
        rw [hm]; simp; omega
      · have hstep : flipWire n mask u = u := by unfold flipWire; simp [h1, h2, hm]
        rw [hstep, hstep]
    · have hstep : flipWire n mask u = u := by unfold flipWire; simp [h1, h2]
      rw [hstep, hstep]

lemma flipWire_lt_gate (n : ℕ) (mask : Fin n → Bool) (g u : ℕ) :
    flipWire n mask u < 2 * n + g ↔ u < 2 * n + g := by
  unfold flipWire
  by_cases h1 : u < n
  · simp only [h1, ↓reduceDIte]; split_ifs <;> omega
  · by_cases h2 : u < 2 * n
    · simp only [h1, h2, ↓reduceDIte]; split_ifs <;> omega
    · simp only [h1, h2, ↓reduceDIte]

lemma flipCircuit_size (n : ℕ) (mask : Fin n → Bool) (C : Circuit) :
    (flipCircuit n mask C).size = C.size := by
  simp [flipCircuit, Circuit.size]

lemma flipCircuit_monotone (n : ℕ) (mask : Fin n → Bool) (C : Circuit) (hMon : Monotone2 C) :
    Monotone2 (flipCircuit n mask C) := by
  intro g hg
  unfold flipCircuit at hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨g0, hg0, rfl⟩
  have hm := hMon g0 hg0
  exact ⟨hm.1, by simp [hm.2]⟩

lemma flipCircuit_wireVal {n : ℕ} (mask : Fin n → Bool) (C : Circuit) (x : Fin n → Bool) :
    ∀ w : ℕ, wireVal (flipCircuit n mask C) x w =
      wireVal C (fun k => xor (x k) (mask k)) (flipWire n mask w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h1 : w < n
    · rw [wireVal_pos_lit _ x ⟨w, h1⟩]
      unfold flipWire
      simp only [h1, ↓reduceDIte]
      cases hm : mask ⟨w, h1⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [wireVal_pos_lit C _ ⟨w, h1⟩]; simp [hm]
      · simp only [↓reduceIte]
        rw [wireVal_neg_lit C _ ⟨w, h1⟩]; simp [hm]
    · by_cases h2 : w < 2 * n
      · set r := w - n
        have hr : r < n := by omega
        have hweq : w = n + r := by omega
        rw [hweq, wireVal_neg_lit _ x ⟨r, hr⟩]
        unfold flipWire
        simp only [show ¬ n + r < n by omega, show n + r < 2 * n by omega, ↓reduceDIte]
        have heq : (⟨n + r - n, by omega⟩ : Fin n) = ⟨r, hr⟩ := by ext; simp
        rw [heq]
        cases hm : mask ⟨r, hr⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [wireVal_neg_lit C _ ⟨r, hr⟩]; simp [hm]
        · simp only [↓reduceIte]
          have hsub : n + r - n = r := by omega
          rw [hsub, wireVal_pos_lit C _ ⟨r, hr⟩]; simp [hm]
      · by_cases h3 : w < 2 * n + C.size
        · set g := w - 2 * n
          have hg : g < C.size := by omega
          have hweq : w = 2 * n + g := by omega
          have hfw : flipWire n mask w = 2 * n + g := by
            unfold flipWire; simp only [h1, h2, ↓reduceDIte]; exact hweq
          rw [hfw, hweq, wireVal_gate (flipCircuit n mask C) x g (by rw [flipCircuit_size]; exact hg),
            wireVal_gate C _ g hg]
          have hget : (flipCircuit n mask C).gates.getD g ⟨GateOp.or, []⟩ =
              ⟨(C.gates.getD g ⟨GateOp.or, []⟩).op, (C.gates.getD g ⟨GateOp.or, []⟩).inputs.map (flipWire n mask)⟩ := by
            unfold flipCircuit
            have hlt1 : g < (C.gates.map fun gt => Gate.mk gt.op (gt.inputs.map (flipWire n mask))).length := by
              simpa [Circuit.size] using hg
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some,
              List.getElem_map]
            have hgetC : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
            rw [hgetC]; rfl
          rw [hget]
          simp only [List.map_map]
          congr 1
          apply List.map_congr_left
          intro u _
          dsimp only [Function.comp_apply]
          by_cases hu : u < 2 * n + g
          · have hfu : flipWire n mask u < 2 * n + g := (flipWire_lt_gate n mask g u).mpr hu
            simp only [hu, hfu, ↓reduceIte]
            rw [ih (flipWire n mask u) (by omega), flipWire_invol]
          · have hfu : ¬ flipWire n mask u < 2 * n + g := fun h => hu ((flipWire_lt_gate n mask g u).mp h)
            simp only [hu, hfu, ↓reduceIte]
        · have hfw : flipWire n mask w = w := by unfold flipWire; simp [h1, h2]
          rw [hfw, wireVal_oob (flipCircuit n mask C) x w (by rw [flipCircuit_size]; omega),
            wireVal_oob C _ w (by omega)]

lemma parityBool_xor_mask {n : ℕ} (mask : Fin n → Bool) (x : Fin n → Bool) :
    parityBool (fun k => xor (x k) (mask k)) = xor (parityBool x) (parityBool mask) := by
  have h : ∀ S : Finset (Fin n),
      parityBool (fun k => if k ∈ S then xor (x k) (mask k) else x k) =
        xor (parityBool x) (parityBool (fun k => if k ∈ S then mask k else false)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : parityBool (fun _ : Fin n => false) = false := by
        unfold parityBool
        have : (List.ofFn (fun _ : Fin n => false)).count true = 0 := by
          rw [List.count_ofFn]; simp
        rw [this]; decide
      simp [h0]
    | @insert a S ha ih =>
      have hfn1 : (fun k => if k ∈ insert a S then xor (x k) (mask k) else x k) =
          Function.update (fun k => if k ∈ S then xor (x k) (mask k) else x k) a (xor (x a) (mask a)) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp
        · simp [hka]
      have hfn2 : (fun k => if k ∈ insert a S then mask k else false) =
          Function.update (fun k => if k ∈ S then mask k else false) a (mask a) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp
        · simp [hka]
      rw [hfn1, hfn2, parityBool_update, parityBool_update, ih]
      simp only [ha, ↓reduceIte]
      cases parityBool x <;> cases parityBool (fun k => if k ∈ S then mask k else false) <;>
        cases x a <;> cases mask a <;> rfl
  have := h Finset.univ
  simpa using this

lemma flipCircuit_computes {n : ℕ} (mask : Fin n → Bool) (C : Circuit) (b : Bool)
    (hComp : ComputesParity n C b) :
    ComputesParity n (flipCircuit n mask C) (xor b (parityBool mask)) := by
  intro x
  change wireVal (flipCircuit n mask C) x (flipWire n mask C.output) = _
  rw [flipCircuit_wireVal mask C x (flipWire n mask C.output), flipWire_invol, hComp, parityBool_xor_mask]
  cases parityBool x <;> cases parityBool mask <;> cases b <;> rfl

lemma flipCircuit_sizeMin {n : ℕ} (mask : Fin n → Bool) (C : Circuit) (hMin : SizeMin n C) :
    SizeMin n (flipCircuit n mask C) := by
  intro C' hMon' ⟨b', hComp'⟩
  have h1 := flipCircuit_monotone n mask C' hMon'
  have h2 := flipCircuit_computes mask C' b' hComp'
  have hle := hMin (flipCircuit n mask C') h1 ⟨_, h2⟩
  rw [flipCircuit_size] at hle
  rw [flipCircuit_size]
  exact hle

lemma flipCircuit_outdeg {n : ℕ} (mask : Fin n → Bool) (C : Circuit) (u : ℕ) :
    outdeg n (flipCircuit n mask C) u = outdeg n C (flipWire n mask u) := by
  unfold outdeg
  rw [flipCircuit_size]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.mem_range] at hg
  have hget : (flipCircuit n mask C).gates.getD g ⟨GateOp.or, []⟩ =
      ⟨(C.gates.getD g ⟨GateOp.or, []⟩).op, (C.gates.getD g ⟨GateOp.or, []⟩).inputs.map (flipWire n mask)⟩ := by
    unfold flipCircuit
    have hlt1 : g < (C.gates.map fun gt => Gate.mk gt.op (gt.inputs.map (flipWire n mask))).length := by
      simpa [Circuit.size] using hg
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some, List.getElem_map]
    have hgetC : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rw [hgetC]; rfl
  unfold inBoundUses
  rw [hget]
  have hflt : ((C.gates.getD g ⟨GateOp.or, []⟩).inputs.map (flipWire n mask)).filter (fun z => decide (z < 2 * n + g)) =
      ((C.gates.getD g ⟨GateOp.or, []⟩).inputs.filter (fun z => decide (z < 2 * n + g))).map (flipWire n mask) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro z _
    simp [flipWire_lt_gate]
  rw [hflt]
  have hcnt : ∀ L : List ℕ, (L.map (flipWire n mask)).count u = L.count (flipWire n mask u) := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.count_cons, ih]
      congr 1
      by_cases h : flipWire n mask a = u
      · have h' : a = flipWire n mask u := by rw [← h, flipWire_invol]
        rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
      · have h' : a ≠ flipWire n mask u := fun heq => h (by rw [heq, flipWire_invol])
        rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  exact hcnt _

def unitVec {n : ℕ} (k : Fin n) : Fin n → Bool :=
  fun t => decide (t = k)

def oneMinus {n : ℕ} (k : Fin n) : Fin n → Bool :=
  fun t => decide (t ≠ k)

def coneSet {n : ℕ} (C : Circuit) (x : Fin n → Bool) (target : Bool) : ℕ → Finset ℕ
  | w =>
    if hw : 2 * n ≤ w ∧ w < 2 * n + C.size then
      if wireVal C x w = target then
        let g := w - 2 * n
        let ins := inBoundUses n C g
        insert g (ins.foldr (fun u acc =>
          if hu : u < w then coneSet C x target u ∪ acc else acc) ∅)
      else ∅
    else ∅
termination_by w => w

lemma coneSet_mem_props {n : ℕ} (C : Circuit) (x : Fin n → Bool) (target : Bool) :
    ∀ w g : ℕ, g ∈ coneSet C x target w →
      g < C.size ∧ 2 * n + g ≤ w ∧ wireVal C x (2 * n + g) = target := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro g hg
    rw [coneSet] at hg
    by_cases hw : 2 * n ≤ w ∧ w < 2 * n + C.size
    · simp only [hw, and_self, ↓reduceDIte] at hg
      by_cases hv : wireVal C x w = target
      · simp only [hv, ↓reduceIte, Finset.mem_insert] at hg
        rcases hg with rfl | hfold
        · exact ⟨by omega, by omega, by rwa [show 2 * n + (w - 2 * n) = w by omega]⟩
        · have hfold_mem : ∀ L : List ℕ, g ∈ L.foldr (fun u acc =>
              if hu : u < w then coneSet C x target u ∪ acc else acc) ∅ →
              ∃ u ∈ L, u < w ∧ g ∈ coneSet C x target u := by
            intro L
            induction L with
            | nil => simp
            | cons a t iht =>
              intro hmem
              simp only [List.foldr_cons] at hmem
              by_cases ha : a < w
              · simp only [ha, ↓reduceDIte, Finset.mem_union] at hmem
                rcases hmem with h1 | h2
                · exact ⟨a, List.mem_cons_self .., ha, h1⟩
                · obtain ⟨u, hu, hult, hgu⟩ := iht h2
                  exact ⟨u, List.mem_cons_of_mem a hu, hult, hgu⟩
              · simp only [ha, ↓reduceDIte] at hmem
                obtain ⟨u, hu, hult, hgu⟩ := iht hmem
                exact ⟨u, List.mem_cons_of_mem a hu, hult, hgu⟩
          obtain ⟨u, _, hult, hgu⟩ := hfold_mem _ hfold
          obtain ⟨h1, h2, h3⟩ := ih u hult g hgu
          exact ⟨h1, by omega, h3⟩
      · simp [hv] at hg
    · simp [hw] at hg

lemma coneSet_card_lt_of_in {n : ℕ} (C : Circuit) (x : Fin n → Bool) (target : Bool)
    (g u : ℕ) (hg : g < C.size) (hv : wireVal C x (2 * n + g) = target)
    (hu : u ∈ inBoundUses n C g) :
    (coneSet C x target u).card + 1 ≤ (coneSet C x target (2 * n + g)).card := by
  have hu_lt : u < 2 * n + g := by
    unfold inBoundUses at hu; rw [List.mem_filter] at hu; exact of_decide_eq_true hu.2
  have hsub : coneSet C x target u ⊆ coneSet C x target (2 * n + g) := by
    intro g' hg'
    rw [coneSet]
    have hbd : 2 * n ≤ 2 * n + g ∧ 2 * n + g < 2 * n + C.size := by omega
    simp only [hbd, and_self, ↓reduceDIte, hv, ↓reduceIte]
    rw [Finset.mem_insert]
    right
    have hfold_sub : ∀ L : List ℕ, u ∈ L →
        g' ∈ L.foldr (fun z acc => if hz : z < 2 * n + g then coneSet C x target z ∪ acc else acc) ∅ := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons a t ih =>
        simp only [List.foldr_cons]
        rw [List.mem_cons] at hL
        rcases hL with rfl | ht
        · simp only [hu_lt, ↓reduceDIte, Finset.mem_union]; exact Or.inl hg'
        · by_cases ha : a < 2 * n + g
          · simp only [ha, ↓reduceDIte, Finset.mem_union]; exact Or.inr (ih ht)
          · simp only [ha, ↓reduceDIte]; exact ih ht
    have hsub_eq : 2 * n + g - 2 * n = g := by omega
    rw [hsub_eq]
    exact hfold_sub (inBoundUses n C g) hu
  have hg_in : g ∈ coneSet C x target (2 * n + g) := by
    rw [coneSet]
    have hbd : 2 * n ≤ 2 * n + g ∧ 2 * n + g < 2 * n + C.size := by omega
    simp only [hbd, and_self, ↓reduceDIte, hv, ↓reduceIte]
    have hsub_eq : 2 * n + g - 2 * n = g := by omega
    rw [hsub_eq]
    exact Finset.mem_insert_self ..
  have hg_not : g ∉ coneSet C x target u := by
    intro hmem
    have h2 := (coneSet_mem_props C x target u g hmem).2.1
    omega
  have hssub : insert g (coneSet C x target u) ⊆ coneSet C x target (2 * n + g) :=
    Finset.insert_subset hg_in hsub
  have hcard := Finset.card_le_card hssub
  rw [Finset.card_insert_of_notMem hg_not] at hcard
  exact hcard

lemma coneSet_pigeonhole {n : ℕ} (hn : 1 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity n C b) (hMin : SizeMin n C)
    (h0 : ℕ) (hh0 : h0 < C.size)
    (hno_neg : ∀ g : ℕ, g < h0 → ∀ m : Fin n, n + m.val ∉ inBoundUses n C g)
    (k0 : Fin n) (target : Bool) :
    ∀ d w : ℕ, w < 2 * n + h0 → (w < n ∨ 2 * n ≤ w) →
      (Finset.univ.filter fun m : Fin n =>
        m ≠ k0 ∧
        wireVal C (if target then unitVec m else oneMinus m) w = target ∧
        (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ d).card ≤ 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro w hw hnotneg
    rcases hnotneg with hw_lt | hw_ge
    · have hsub : (Finset.univ.filter fun m : Fin n =>
          m ≠ k0 ∧
          wireVal C (if target then unitVec m else oneMinus m) w = target ∧
          (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ 0) ⊆ {⟨w, hw_lt⟩} := by
        intro m hm
        have hval := (Finset.mem_filter.mp hm).2.2.1
        rw [wireVal_pos_lit C _ ⟨w, hw_lt⟩] at hval
        simp only [Finset.mem_singleton]
        cases target
        · simp only [Bool.false_eq_true, ↓reduceIte, oneMinus, decide_eq_false_iff_not, not_not] at hval
          exact hval.symm
        · simp only [↓reduceIte, unitVec, decide_eq_true_eq] at hval
          exact hval.symm
      calc
        _ ≤ ({⟨w, hw_lt⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 2 ^ 0 := by simp
    · have hemp : (Finset.univ.filter fun m : Fin n =>
          m ≠ k0 ∧
          wireVal C (if target then unitVec m else oneMinus m) w = target ∧
          (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ 0) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, hval, hcard0⟩
        have hg_in : w - 2 * n ∈ coneSet C (if target then unitVec m else oneMinus m) target w := by
          rw [coneSet]
          simp only [show 2 * n ≤ w ∧ w < 2 * n + C.size by omega, ↓reduceDIte, hval, ↓reduceIte]
          exact Finset.mem_insert_self ..
        have hpos := Finset.card_pos.mpr ⟨_, hg_in⟩
        omega
      rw [hemp]; simp
  | succ d ih =>
    intro w hw hnotneg
    rcases hnotneg with hw_lt | hw_ge
    · have hsub : (Finset.univ.filter fun m : Fin n =>
          m ≠ k0 ∧
          wireVal C (if target then unitVec m else oneMinus m) w = target ∧
          (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ d + 1) ⊆ {⟨w, hw_lt⟩} := by
        intro m hm
        have hval := (Finset.mem_filter.mp hm).2.2.1
        rw [wireVal_pos_lit C _ ⟨w, hw_lt⟩] at hval
        simp only [Finset.mem_singleton]
        cases target
        · simp only [Bool.false_eq_true, ↓reduceIte, oneMinus, decide_eq_false_iff_not, not_not] at hval
          exact hval.symm
        · simp only [↓reduceIte, unitVec, decide_eq_true_eq] at hval
          exact hval.symm
      calc
        _ ≤ ({⟨w, hw_lt⟩} : Finset (Fin n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    · set g := w - 2 * n
      have hg_h0 : g < h0 := by omega
      have hg_sz : g < C.size := by omega
      have hweq : w = 2 * n + g := by omega
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min hn C hMon b hComp hMin g hg_sz
      have hgt_op : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg_sz := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_sz]
        exact (hMon _ (this ▸ List.getElem_mem hg_sz)).1
      have hu1_in : u1 ∈ inBoundUses n C g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu1]⟩
      have hu2_in : u2 ∈ inBoundUses n C g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu2]⟩
      have hu1_nn : u1 < n ∨ 2 * n ≤ u1 := by
        by_contra hneg
        push_neg at hneg
        have hr : u1 - n < n := by omega
        have heq : u1 = n + (u1 - n) := by omega
        exact hno_neg g hg_h0 ⟨u1 - n, hr⟩ (heq ▸ hu1_in)
      have hu2_nn : u2 < n ∨ 2 * n ≤ u2 := by
        by_contra hneg
        push_neg at hneg
        have hr : u2 - n < n := by omega
        have heq : u2 = n + (u2 - n) := by omega
        exact hno_neg g hg_h0 ⟨u2 - n, hr⟩ (heq ▸ hu2_in)
      set F1 := Finset.univ.filter fun m : Fin n =>
        m ≠ k0 ∧
        wireVal C (if target then unitVec m else oneMinus m) u1 = target ∧
        (coneSet C (if target then unitVec m else oneMinus m) target u1).card ≤ d
      set F2 := Finset.univ.filter fun m : Fin n =>
        m ≠ k0 ∧
        wireVal C (if target then unitVec m else oneMinus m) u2 = target ∧
        (coneSet C (if target then unitVec m else oneMinus m) target u2).card ≤ d
      have hsub : (Finset.univ.filter fun m : Fin n =>
          m ≠ k0 ∧
          wireVal C (if target then unitVec m else oneMinus m) w = target ∧
          (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ d + 1) ⊆ F1 ∪ F2 := by
        intro m hm
        obtain ⟨hmk, hval, hcard⟩ := (Finset.mem_filter.mp hm).2
        set xm := if target then unitVec m else oneMinus m
        have hstep1 := coneSet_card_lt_of_in C xm target g u1 hg_sz (hweq ▸ hval) hu1_in
        have hstep2 := coneSet_card_lt_of_in C xm target g u2 hg_sz (hweq ▸ hval) hu2_in
        have hval_gate : wireVal C xm (2 * n + g) = target := hweq ▸ hval
        rw [wireVal_gate C xm g hg_sz, hinp] at hval_gate
        have hor : wireVal C xm u1 = target ∨ wireVal C xm u2 = target := by
          rcases hgt_op with hop | hop <;> (rw [hop] at hval_gate; simp [GateOp.eval, hu1, hu2] at hval_gate)
          · cases target <;> cases h1 : wireVal C xm u1 <;> cases h2 : wireVal C xm u2 <;> simp [h1, h2] at hval_gate ⊢
          · cases target <;> cases h1 : wireVal C xm u1 <;> cases h2 : wireVal C xm u2 <;> simp [h1, h2] at hval_gate ⊢
        rw [Finset.mem_union]
        rcases hor with h1 | h2
        · left; refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, h1, ?_⟩
          have hs1 : (coneSet C (if target then unitVec m else oneMinus m) target u1).card + 1 ≤
              (coneSet C (if target then unitVec m else oneMinus m) target w).card := by
            rw [hweq]; exact hstep1
          have hcard' : (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ d + 1 := hcard
          omega
        · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, h2, ?_⟩
          have hs2 : (coneSet C (if target then unitVec m else oneMinus m) target u2).card + 1 ≤
              (coneSet C (if target then unitVec m else oneMinus m) target w).card := by
            rw [hweq]; exact hstep2
          have hcard' : (coneSet C (if target then unitVec m else oneMinus m) target w).card ≤ d + 1 := hcard
          omega
      have h1 := ih u1 (by omega) hu1_nn
      have h2 := ih u2 (by omega) hu2_nn
      calc
        _ ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
        _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
        _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add h1 h2
        _ = 2 ^ (d + 1) := by ring

lemma resState_monotone_collapse {n : ℕ} (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : SizeMin (n + 1) C)
    (h0 : ℕ) (hh0 : h0 < C.size)
    (hno_neg : ∀ g : ℕ, g < h0 → ∀ m : Fin (n + 1), (n + 1) + m.val ∉ inBoundUses (n + 1) C g)
    (m : Fin (n + 1)) (target : Bool) :
    ∀ w : ℕ, w < 2 * (n + 1) + h0 → (w < n + 1 ∨ 2 * (n + 1) ≤ w) →
      wireVal C (if target then unitVec m else oneMinus m) w = target →
      resState n C m target w = Sum.inl target := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hnn hval
    rcases hnn with hlt | hge
    · rw [wireVal_pos_lit C _ ⟨w, hlt⟩] at hval
      have heq : (⟨w, hlt⟩ : Fin (n + 1)) = m := by
        cases target
        · simp only [Bool.false_eq_true, ↓reduceIte, oneMinus, decide_eq_false_iff_not, not_not] at hval; exact hval
        · simp only [↓reduceIte, unitVec, decide_eq_true_eq] at hval; exact hval
      have hw_eq : w = m.val := congrArg Fin.val heq
      rw [hw_eq, ← resState_eq_prefix n C m target 0 m.val (Nat.zero_le _) (by omega), simpPrefix,
        restrictInit_getD_pos n m m target]
      simp
    · set g := w - 2 * (n + 1)
      have hg_h0 : g < h0 := by omega
      have hg_sz : g < C.size := by omega
      have hweq : w = 2 * (n + 1) + g := by omega
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C hMon b hComp hMin g hg_sz
      have hgt_op : (C.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have : C.gates.getD g ⟨GateOp.or, []⟩ = C.gates[g]'hg_sz := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_sz]
        exact (hMon _ (this ▸ List.getElem_mem hg_sz)).1
      have hu1_in : u1 ∈ inBoundUses (n + 1) C g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu1]⟩
      have hu2_in : u2 ∈ inBoundUses (n + 1) C g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu2]⟩
      have hu1_nn : u1 < n + 1 ∨ 2 * (n + 1) ≤ u1 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u1 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u1 - (n + 1)) = u1 by omega]; exact hu1_in)
      have hu2_nn : u2 < n + 1 ∨ 2 * (n + 1) ≤ u2 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u2 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u2 - (n + 1)) = u2 by omega]; exact hu2_in)
      rw [hweq, wireVal_gate C _ g hg_sz, hinp] at hval
      rw [hweq]
      cases target
      · simp only [Bool.false_eq_true, ↓reduceIte] at hval
        rcases hgt_op with hop | hop
        · rw [hop] at hval
          simp only [GateOp.eval, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
            List.all_cons, List.all_nil, id_eq] at hval
          have hor : wireVal C (oneMinus m) u1 = false ∨ wireVal C (oneMinus m) u2 = false := by
            cases h1 : wireVal C (oneMinus m) u1 <;> cases h2 : wireVal C (oneMinus m) u2 <;>
            simp [h1, h2] at hval ⊢
          apply resState_and_false n C m false g hg_sz u1 u2 hop hinp hu1 hu2
          rcases hor with h1 | h2
          · exact Or.inl (ih u1 (by omega) (by omega) hu1_nn h1)
          · exact Or.inr (ih u2 (by omega) (by omega) hu2_nn h2)
        · rw [hop] at hval
          simp only [GateOp.eval, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
            List.any_cons, List.any_nil, id_eq] at hval
          have hand : wireVal C (oneMinus m) u1 = false ∧ wireVal C (oneMinus m) u2 = false := by
            cases h1 : wireVal C (oneMinus m) u1 <;> cases h2 : wireVal C (oneMinus m) u2 <;>
            simp [h1, h2] at hval ⊢
          exact resState_both_const n C m false g hg_sz u1 u2 (Or.inr hop) hinp hu1 hu2 false
            (ih u1 (by omega) (by omega) hu1_nn hand.1)
            (ih u2 (by omega) (by omega) hu2_nn hand.2)
      · simp only [↓reduceIte] at hval
        rcases hgt_op with hop | hop
        · rw [hop] at hval
          simp only [GateOp.eval, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
            List.all_cons, List.all_nil, id_eq] at hval
          have hand : wireVal C (unitVec m) u1 = true ∧ wireVal C (unitVec m) u2 = true := by
            cases h1 : wireVal C (unitVec m) u1 <;> cases h2 : wireVal C (unitVec m) u2 <;>
            simp [h1, h2] at hval ⊢
          exact resState_both_const n C m true g hg_sz u1 u2 (Or.inl hop) hinp hu1 hu2 true
            (ih u1 (by omega) (by omega) hu1_nn hand.1)
            (ih u2 (by omega) (by omega) hu2_nn hand.2)
        · rw [hop] at hval
          simp only [GateOp.eval, List.map_cons, List.map_nil, hu1, hu2, ↓reduceIte,
            List.any_cons, List.any_nil, id_eq] at hval
          have hor : wireVal C (unitVec m) u1 = true ∨ wireVal C (unitVec m) u2 = true := by
            cases h1 : wireVal C (unitVec m) u1 <;> cases h2 : wireVal C (unitVec m) u2 <;>
            simp [h1, h2] at hval ⊢
          apply resState_or_true n C m true g hg_sz u1 u2 hop hinp hu1 hu2
          rcases hor with h1 | h2
          · exact Or.inl (ih u1 (by omega) (by omega) hu1_nn h1)
          · exact Or.inr (ih u2 (by omega) (by omega) hu2_nn h2)

lemma case2_elim_ge_six {n : ℕ} (hn : 9 ≤ n) (C : Circuit) (hMon : Monotone2 C)
    (b : Bool) (hComp : ComputesParity (n + 1) C b) (hMin : SizeMin (n + 1) C)
    (hdeg3 : ∀ k : Fin (n + 1), outdeg (n + 1) C k.val + outdeg (n + 1) C ((n + 1) + k.val) ≤ 3) :
    ∃ C' : Circuit, ∃ b' : Bool, Monotone2 C' ∧ ComputesParity n C' b' ∧ C'.size + 6 ≤ C.size := by
  classical
  let mask : Fin (n + 1) → Bool := fun k => decide (outdeg (n + 1) C ((n + 1) + k.val) ≠ 1)
  let C1 := flipCircuit (n + 1) mask C
  let b1 := xor b (parityBool mask)
  have hC1_sz : C1.size = C.size := flipCircuit_size (n + 1) mask C
  have hC1_mon : Monotone2 C1 := flipCircuit_monotone (n + 1) mask C hMon
  have hC1_comp : ComputesParity (n + 1) C1 b1 := flipCircuit_computes mask C b hComp
  have hC1_min : SizeMin (n + 1) C1 := flipCircuit_sizeMin mask C hMin
  have hneg1 : ∀ k : Fin (n + 1), outdeg (n + 1) C1 ((n + 1) + k.val) = 1 := by
    intro k
    rw [flipCircuit_outdeg]
    have hpos := outdeg_pos_lit_ge_one (by omega) C hMon b hComp k
    have hneg := outdeg_neg_lit_ge_one (by omega) C hMon b hComp k
    have hle := hdeg3 k
    unfold flipWire
    simp only [show ¬ (n + 1) + k.val < n + 1 by omega, show (n + 1) + k.val < 2 * (n + 1) by omega, ↓reduceDIte]
    have hsub : (⟨(n + 1) + k.val - (n + 1), by omega⟩ : Fin (n + 1)) = k := by ext; simp
    rw [hsub]
    dsimp only [mask]
    by_cases h1 : outdeg (n + 1) C ((n + 1) + k.val) = 1
    · have hm : decide (outdeg (n + 1) C ((n + 1) + k.val) ≠ 1) = false := decide_eq_false (not_not.mpr h1)
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact h1
    · have hm : decide (outdeg (n + 1) C ((n + 1) + k.val) ≠ 1) = true := decide_eq_true h1
      simp only [hm, ↓reduceIte]
      have hsub2 : (n + 1) + k.val - (n + 1) = k.val := by omega
      rw [hsub2]
      omega
  let gOf : Fin (n + 1) → ℕ := fun k => firstUser (n + 1) C1 ((n + 1) + k.val) - 2 * (n + 1)
  have hgOf_spec : ∀ k : Fin (n + 1), gOf k < C1.size ∧
      firstUser (n + 1) C1 ((n + 1) + k.val) = 2 * (n + 1) + gOf k ∧
      (n + 1) + k.val ∈ inBoundUses (n + 1) C1 (gOf k) ∧
      ∀ g' : ℕ, g' < C1.size → (n + 1) + k.val ∈ inBoundUses (n + 1) C1 g' → g' = gOf k := by
    intro k
    obtain ⟨g, hg, hfu, _, hmem, _, huniq⟩ := firstUser_spec (n + 1) C1 ((n + 1) + k.val) (hneg1 k)
    have hgeq : gOf k = g := by dsimp only [gOf]; rw [hfu]; omega
    rw [hgeq]
    exact ⟨hg, hfu, hmem, huniq⟩
  have hgOf_other : ∀ k : Fin (n + 1), ∃ v : ℕ, 2 * (n + 1) ≤ v ∧ v < 2 * (n + 1) + gOf k ∧
      ((C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).inputs = [(n + 1) + k.val, v] ∨
       (C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).inputs = [v, (n + 1) + k.val]) := by
    intro k
    obtain ⟨hg, _, hmem, _⟩ := hgOf_spec k
    obtain ⟨u1, u2, hinp, hu1, hu2, hne⟩ := strict_binary_of_min (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf k) hg
    have hcases : ((n + 1) + k.val = u1 ∧ u2 < 2 * (n + 1) + gOf k) ∨
        ((n + 1) + k.val = u2 ∧ u1 < 2 * (n + 1) + gOf k) := by
      unfold inBoundUses at hmem; rw [hinp, List.mem_filter] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with h1 | h2
      · exact Or.inl ⟨h1, hu2⟩
      · exact Or.inr ⟨h2, hu1⟩
    rcases hcases with ⟨h1, hu2_lt⟩ | ⟨h2, hu1_lt⟩
    · refine ⟨u2, ?_, hu2_lt, Or.inl (by rw [hinp, h1])⟩
      by_contra hlt2n
      push_neg at hlt2n
      have hdiff : varOf (n + 1) ((n + 1) + k.val) ≠ varOf (n + 1) u2 := by
        intro heq
        have hv1 : varOf (n + 1) ((n + 1) + k.val) = k.val := by
          unfold varOf; simp only [show ¬ (n + 1) + k.val < n + 1 by omega, ↓reduceIte]; omega
        rw [hv1] at heq
        by_cases h2n : u2 < n + 1
        · have hu2k : u2 = k.val := by unfold varOf at heq; simp only [h2n, ↓reduceIte] at heq; exact heq.symm
          have hp : k.val ∈ inBoundUses (n + 1) C1 (gOf k) := by
            unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp [hu2k], by simp [hu2k ▸ hu2]⟩
          exact no_opp_lits_in_gate (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf k) hg k hp hmem
        · unfold varOf at heq; simp only [h2n, ↓reduceIte] at heq; omega
      have hge2 := lemma2_no_fanout1_two_lit (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf k) hg
        ((n + 1) + k.val) u2 (by rw [hinp, h1]) (by omega) hlt2n hdiff
      have := hneg1 k; omega
    · refine ⟨u1, ?_, hu1_lt, Or.inr (by rw [hinp, h2])⟩
      by_contra hlt2n
      push_neg at hlt2n
      have hdiff : varOf (n + 1) ((n + 1) + k.val) ≠ varOf (n + 1) u1 := by
        intro heq
        have hv1 : varOf (n + 1) ((n + 1) + k.val) = k.val := by
          unfold varOf; simp only [show ¬ (n + 1) + k.val < n + 1 by omega, ↓reduceIte]; omega
        rw [hv1] at heq
        by_cases h1n : u1 < n + 1
        · have hu1k : u1 = k.val := by unfold varOf at heq; simp only [h1n, ↓reduceIte] at heq; exact heq.symm
          have hp : k.val ∈ inBoundUses (n + 1) C1 (gOf k) := by
            unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp [hu1k], by simp [hu1k ▸ hu1]⟩
          exact no_opp_lits_in_gate (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf k) hg k hp hmem
        · unfold varOf at heq; simp only [h1n, ↓reduceIte] at heq; omega
      have hinp_swap : (C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).inputs = [u1, (n + 1) + k.val] := by rw [hinp, h2]
      have hge2 := lemma2_no_fanout1_two_lit (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf k) hg
        u1 ((n + 1) + k.val) hinp_swap hlt2n (by omega) (Ne.symm hdiff)
      have hne_u1 : outdeg (n + 1) C1 ((n + 1) + k.val) ≥ 2 := by
        have hgt_op : (C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
          have : C1.gates.getD (gOf k) ⟨GateOp.or, []⟩ = C1.gates[gOf k]'hg := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
          exact (hC1_mon _ (this ▸ List.getElem_mem hg)).1
        let C1s : Circuit := setGate C1 (gOf k) ⟨(C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).op, [(n + 1) + k.val, u1]⟩
        have hC1s_sz : C1s.size = C1.size := by simp [C1s, setGate, Circuit.size]
        have hC1s_mon : Monotone2 C1s := setGate_monotone C1 hC1_mon (gOf k) _ ⟨hgt_op, by simp⟩
        have hC1s_val : ∀ (x : Fin (n + 1) → Bool) (w : ℕ), wireVal C1s x w = wireVal C1 x w := by
          intro x w
          induction w using Nat.strong_induction_on with
          | ind w ih =>
            by_cases hlt : w < 2 * (n + 1)
            · by_cases hln : w < n + 1
              · rw [wireVal_pos_lit C1s x ⟨w, hln⟩, wireVal_pos_lit C1 x ⟨w, hln⟩]
              · set r := w - (n + 1)
                have hr : r < n + 1 := by omega
                have hweq : w = (n + 1) + r := by omega
                rw [hweq, wireVal_neg_lit C1s x ⟨r, hr⟩, wireVal_neg_lit C1 x ⟨r, hr⟩]
            · by_cases hlt2 : w < 2 * (n + 1) + C1.size
              · set g := w - 2 * (n + 1)
                have hg' : g < C1.size := by omega
                have hweq : w = 2 * (n + 1) + g := by omega
                rw [hweq, wireVal_gate C1s x g (by omega), wireVal_gate C1 x g hg']
                have hg's : g < C1s.gates.length := by simpa [C1s, setGate, Circuit.size] using hg'
                have hget : C1s.gates.getD g ⟨GateOp.or, []⟩ =
                    if g = gOf k then ⟨(C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).op, [(n + 1) + k.val, u1]⟩
                    else C1.gates.getD g ⟨GateOp.or, []⟩ := by
                  have h1' : C1s.gates.getD g ⟨GateOp.or, []⟩ = C1s.gates[g]'hg's := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg's]
                  have h2' : C1.gates.getD g ⟨GateOp.or, []⟩ = C1.gates[g]'hg' := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hg' : g < C1.gates.length)]
                  dsimp only [C1s, setGate] at h1' ⊢
                  rw [h1', h2']
                  by_cases heq : g = gOf k
                  · simp only [heq, List.getElem_set_self, ↓reduceIte]
                  · simp only [heq, ↓reduceIte]
                    exact List.getElem_set_ne (Ne.symm heq) _
                rw [hget]
                by_cases heq : g = gOf k
                · simp only [heq, ↓reduceIte, hinp_swap, List.map_cons, List.map_nil,
                    show (n + 1) + k.val < 2 * (n + 1) + gOf k by omega, hu1_lt]
                  rw [ih ((n + 1) + k.val) (by omega), ih u1 (by omega)]
                  rcases hgt_op with hop | hop <;> (rw [hop]; simp [GateOp.eval])
                  · cases wireVal C1 x ((n + 1) + k.val) <;> cases wireVal C1 x u1 <;> rfl
                  · cases wireVal C1 x ((n + 1) + k.val) <;> cases wireVal C1 x u1 <;> rfl
                · simp only [heq, ↓reduceIte]
                  congr 1
                  apply List.map_congr_left
                  intro z _
                  by_cases hz : z < 2 * (n + 1) + g
                  · simp only [hz, ↓reduceIte]; exact ih z (by omega)
                  · simp only [hz, ↓reduceIte]
              · rw [wireVal_oob C1s x w (by omega), wireVal_oob C1 x w (by omega)]
        have hC1s_comp : ComputesParity (n + 1) C1s b1 := by
          intro x; change wireVal C1s x C1.output = _; rw [hC1s_val]; exact hC1_comp x
        have hC1s_min : SizeMin (n + 1) C1s := fun C' hM hC => by rw [hC1s_sz]; exact hC1_min C' hM hC
        have hgs : gOf k < C1s.gates.length := by simpa [C1s, setGate, Circuit.size] using hg
        have hC1s_inp : (C1s.gates.getD (gOf k) ⟨GateOp.or, []⟩).inputs = [(n + 1) + k.val, u1] := by
          have h1' : C1s.gates.getD (gOf k) ⟨GateOp.or, []⟩ = C1s.gates[gOf k]'hgs := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgs]
          rw [h1']
          change ((C1.gates.set (gOf k) ⟨(C1.gates.getD (gOf k) ⟨GateOp.or, []⟩).op, [(n + 1) + k.val, u1]⟩)[gOf k]'(by simpa [Circuit.size] using hg)).inputs = _
          simp only [List.getElem_set_self]
        have hge2' := lemma2_no_fanout1_two_lit (by omega) C1s hC1s_mon b1 hC1s_comp hC1s_min (gOf k) (by omega)
          ((n + 1) + k.val) u1 hC1s_inp (by omega) hlt2n hdiff
        have houd_eq : outdeg (n + 1) C1s ((n + 1) + k.val) = outdeg (n + 1) C1 ((n + 1) + k.val) := by
          unfold outdeg; rw [hC1s_sz]
          apply Finset.sum_congr rfl
          intro g hg'
          rw [Finset.mem_range] at hg'
          by_cases heq : g = gOf k
          · subst heq
            unfold inBoundUses
            rw [hC1s_inp, hinp_swap]
            simp only [List.filter_cons, List.filter_nil, show (n + 1) + k.val < 2 * (n + 1) + gOf k by omega,
              hu1_lt, decide_true, ↓reduceIte, List.count_cons, List.count_nil]
            omega
          · unfold inBoundUses
            have hg's2 : g < C1s.gates.length := by simpa [C1s, setGate, Circuit.size] using hg'
            have hget : C1s.gates.getD g ⟨GateOp.or, []⟩ = C1.gates.getD g ⟨GateOp.or, []⟩ := by
              have h1' : C1s.gates.getD g ⟨GateOp.or, []⟩ = C1s.gates[g]'hg's2 := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg's2]
              have h2' : C1.gates.getD g ⟨GateOp.or, []⟩ = C1.gates[g]'hg' := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hg' : g < C1.gates.length)]
              dsimp only [C1s, setGate] at h1' ⊢
              rw [h1', h2']
              exact List.getElem_set_ne (Ne.symm heq) _
            rw [hget]
        omega
      have := hneg1 k; omega
  have hgOf_inj : Function.Injective gOf := by
    intro k1 k2 heq
    by_contra hne
    obtain ⟨v, hv_ge, _, hv_inp⟩ := hgOf_other k1
    have hmem2 := (hgOf_spec k2).2.2.1
    rw [← heq] at hmem2
    unfold inBoundUses at hmem2
    rcases hv_inp with h1 | h1 <;> rw [h1, List.mem_filter] at hmem2 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
    · rcases hmem2.1 with h | h
      · exact hne (Fin.ext (by omega))
      · omega
    · rcases hmem2.1 with h | h
      · omega
      · exact hne (Fin.ext (by omega))
  obtain ⟨k0, _, hk0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1))) gOf
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set h0 := gOf k0
  obtain ⟨hh0_lt, _, hh0_mem, hh0_uniq⟩ := hgOf_spec k0
  obtain ⟨v0, hv0_ge, hv0_lt, hv0_inp⟩ := hgOf_other k0
  have hno_neg : ∀ g : ℕ, g < h0 → ∀ m : Fin (n + 1), (n + 1) + m.val ∉ inBoundUses (n + 1) C1 g := by
    intro g hg m hmem
    have hge := hk0_min m (Finset.mem_univ m)
    have heq := (hgOf_spec m).2.2.2 g (by omega) hmem
    omega
  have hmono_lt : ∀ a b' : Fin (n + 1) → Bool, (∀ t, a t = true → b' t = true) →
      ∀ w : ℕ, w < 2 * (n + 1) + h0 → (w < n + 1 ∨ 2 * (n + 1) ≤ w) →
        wireVal C1 a w = true → wireVal C1 b' w = true := by
    intro a b' hab w hw hnn
    have hbar : ∀ z : ℕ, (z < 2 * (n + 1) + h0 ∧ (z < n + 1 ∨ 2 * (n + 1) ≤ z)) →
        wireVal C1 a z = true → wireVal C1 b' z = true := by
      apply monotone_of_barrier C1 hC1_mon a b' (fun z => z < 2 * (n + 1) + h0 ∧ (z < n + 1 ∨ 2 * (n + 1) ≤ z))
      · intro u hu hS hwa
        have hln : u < n + 1 := by omega
        rw [wireVal_pos_lit C1 a ⟨u, hln⟩] at hwa
        rw [wireVal_pos_lit C1 b' ⟨u, hln⟩]
        exact hab ⟨u, hln⟩ hwa
      · intro g hg hS
        right
        intro u hu
        have hu_lt : u < 2 * (n + 1) + g := by
          unfold inBoundUses at hu; rw [List.mem_filter] at hu; exact of_decide_eq_true hu.2
        refine ⟨by omega, ?_⟩
        by_contra hneg; push_neg at hneg
        exact hno_neg g (by omega) ⟨u - (n + 1), by omega⟩ (by rw [show (n + 1) + (u - (n + 1)) = u by omega]; exact hu)
    exact hbar w ⟨hw, hnn⟩
  have hh0_lt' : h0 < C1.size := hh0_lt
  have hgt0_op : (C1.gates.getD h0 ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
    have : C1.gates.getD h0 ⟨GateOp.or, []⟩ = C1.gates[h0]'hh0_lt' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh0_lt']
    exact (hC1_mon _ (this ▸ List.getElem_mem hh0_lt')).1
  have hsep_barrier : ∀ x : Fin (n + 1) → Bool, x k0 = false →
      wireVal C1 x C1.output = true →
      (wireVal C1 x (2 * (n + 1) + h0) = true → wireVal C1 (Function.update x k0 true) (2 * (n + 1) + h0) = true) →
      False := by
    intro x hxk0 hxt hdir
    have hxf : wireVal C1 (Function.update x k0 true) C1.output = false := by
      rw [hC1_comp, parityBool_update]
      have hc := hC1_comp x; rw [hxt] at hc
      simp only [hxk0, Bool.false_xor] at hc ⊢
      generalize b1 = bv at hc ⊢
      cases bv <;> cases hp : parityBool x <;> simp [hp] at hc ⊢
    have hbar : ∀ w : ℕ, w ≠ (n + 1) + k0.val →
        wireVal C1 x w = true → wireVal C1 (Function.update x k0 true) w = true := by
      apply monotone_of_barrier C1 hC1_mon x (Function.update x k0 true) (fun w => w ≠ (n + 1) + k0.val)
      · intro u hu hne hwa
        by_cases hln : u < n + 1
        · rw [wireVal_pos_lit C1 _ ⟨u, hln⟩] at hwa
          rw [wireVal_pos_lit C1 _ ⟨u, hln⟩]
          by_cases huk : (⟨u, hln⟩ : Fin (n + 1)) = k0
          · rw [huk, hxk0] at hwa; cases hwa
          · rw [Function.update_of_ne huk]; exact hwa
        · set r := u - (n + 1)
          have hr : r < n + 1 := by omega
          have hueq : u = (n + 1) + r := by omega
          rw [hueq] at hne hwa ⊢
          rw [wireVal_neg_lit C1 _ ⟨r, hr⟩] at hwa
          rw [wireVal_neg_lit C1 _ ⟨r, hr⟩]
          have hrk : (⟨r, hr⟩ : Fin (n + 1)) ≠ k0 := fun h => hne (by have := congrArg Fin.val h; dsimp only at this; omega)
          rw [Function.update_of_ne hrk]; exact hwa
      · intro g hg _
        by_cases hgh0 : g = h0
        · left; rw [hgh0]; exact hdir
        · right
          intro u hu heq
          rw [heq] at hu
          exact hgh0 (hh0_uniq g hg hu)
    have hout_ne : C1.output ≠ (n + 1) + k0.val := by
      intro heq
      let m0 : Fin (n + 1) := if k0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hm0 : m0 ≠ k0 := by
        dsimp only [m0]; split_ifs with hk0 <;> (intro h; have := congrArg Fin.val h; simp at this; omega)
      have h1 := hC1_comp (fun _ => false)
      have h2 := hC1_comp (Function.update (fun _ => false) m0 true)
      rw [heq, wireVal_neg_lit] at h1 h2
      rw [Function.update_of_ne (Ne.symm hm0), parityBool_update] at h2
      simp only [Bool.false_xor] at h1 h2
      generalize b1 = bv at h1 h2
      cases bv <;> cases hp : parityBool (fun _ : Fin (n + 1) => false) <;> simp [hp] at h1 h2
    have hcontra := hbar C1.output hout_ne hxt
    rw [hxf] at hcontra
    exact Bool.false_ne_true hcontra
  have hv0_lt' : v0 < 2 * (n + 1) + h0 := hv0_lt
  have hgate0_val : ∀ x : Fin (n + 1) → Bool, wireVal C1 x (2 * (n + 1) + h0) =
      (C1.gates.getD h0 ⟨GateOp.or, []⟩).op.eval [!x k0, wireVal C1 x v0] := by
    intro x
    rw [wireVal_gate C1 x h0 hh0_lt]
    rcases hv0_inp with hinp | hinp
    · rw [hinp]
      simp only [List.map_cons, List.map_nil, show (n + 1) + k0.val < 2 * (n + 1) + h0 by omega,
        hv0_lt', ↓reduceIte, wireVal_neg_lit]
    · rw [hinp]
      simp only [List.map_cons, List.map_nil, show (n + 1) + k0.val < 2 * (n + 1) + h0 by omega,
        hv0_lt', ↓reduceIte, wireVal_neg_lit]
      rcases hgt0_op with hop | hop <;> (rw [hop]; simp [GateOp.eval])
      · cases wireVal C1 x v0 <;> cases x k0 <;> rfl
      · cases wireVal C1 x v0 <;> cases x k0 <;> rfl
  rcases hgt0_op with hop | hop
  · have hv0_of_t : ∀ x : Fin (n + 1) → Bool, x k0 = false → wireVal C1 x C1.output = true →
        wireVal C1 x v0 = true := by
      intro x hxk0 hxt
      cases hv : wireVal C1 x v0
      · exfalso
        apply hsep_barrier x hxk0 hxt
        intro h1
        rw [hgate0_val x, hop, hv] at h1
        simp [GateOp.eval] at h1
      · rfl
    have hv0_zero : wireVal C1 (fun _ : Fin (n + 1) => false) v0 = false := by
      cases hv : wireVal C1 (fun _ : Fin (n + 1) => false) v0
      · rfl
      · exfalso
        have hv_all : ∀ x : Fin (n + 1) → Bool, wireVal C1 x v0 = true := fun x =>
          hmono_lt (fun _ => false) x (by intro t h; cases h) v0 hv0_lt (Or.inr hv0_ge) hv
        apply not_equiv_const_or_earlier (by omega) C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt
          (Sum.inr ((n + 1) + k0.val)) (by intro u hu; cases hu; omega)
        intro x; dsimp only [evalSym]; rw [hgate0_val x, hop, hv_all x, wireVal_neg_lit]
        simp [GateOp.eval]
    have hzero_f : wireVal C1 (fun _ : Fin (n + 1) => false) C1.output = false := by
      cases hz : wireVal C1 (fun _ : Fin (n + 1) => false) C1.output
      · rfl
      · exfalso
        have ht := hv0_of_t (fun _ => false) rfl hz
        rw [hv0_zero] at ht; cases ht
    have hv0_unit : ∀ m : Fin (n + 1), m ≠ k0 → wireVal C1 (unitVec m) v0 = true := by
      intro m hmk
      apply hv0_of_t (unitVec m) (by simp [unitVec, Ne.symm hmk])
      have hu_eq : unitVec m = Function.update (fun _ : Fin (n + 1) => false) m true := by
        funext t; by_cases h : t = m <;> simp [unitVec, h]
      rw [hu_eq, hC1_comp, parityBool_update]
      have h0c := hC1_comp (fun _ => false); rw [hzero_f] at h0c
      cases hb : b1 <;> cases hp : parityBool (fun _ : Fin (n + 1) => false) <;> simp [hb, hp] at h0c ⊢
    have hpig := coneSet_pigeonhole (by omega) C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg k0 true 3 v0 hv0_lt (Or.inr hv0_ge)
    set small := Finset.univ.filter fun m : Fin (n + 1) =>
      m ≠ k0 ∧ wireVal C1 (unitVec m) v0 = true ∧ (coneSet C1 (unitVec m) true v0).card ≤ 3
    have hsmall_le : small.card ≤ 8 := by simpa [small] using hpig
    have hall_card : (Finset.univ.erase k0 : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_fin]; omega
    have hlt_card : small.card < (Finset.univ.erase k0 : Finset (Fin (n + 1))).card := by omega
    obtain ⟨m, hm_er, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hmk : m ≠ k0 := (Finset.mem_erase.mp hm_er).1
    have hcone_ge4 : 4 ≤ (coneSet C1 (unitVec m) true v0).card := by
      by_contra hlt4
      exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, hv0_unit m hmk, by omega⟩)
    obtain ⟨C', hMon', hComp', _, hsz_bound⟩ := restrict_circuit_exists (by omega) C1 hC1_mon b1 hC1_comp m true
    set S := coneSet C1 (unitVec m) true v0
    set E := insert (gOf m) (insert h0 S)
    have hS_lt_h0 : ∀ g ∈ S, g < h0 := by
      intro g hg
      have hle := (coneSet_mem_props C1 (unitVec m) true v0 g hg).2.1
      omega
    have hh0_lt_gm : h0 < gOf m := by
      have hle := hk0_min m (Finset.mem_univ m)
      have hne : gOf m ≠ h0 := fun heq => hmk (hgOf_inj heq)
      omega
    have hE_card : E.card = S.card + 2 := by
      have hh0_notS : h0 ∉ S := fun h => by have := hS_lt_h0 h0 h; omega
      have hgm_not : gOf m ∉ insert h0 S := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, fun h => by have := hS_lt_h0 (gOf m) h; omega⟩
      rw [Finset.card_insert_of_notMem hgm_not, Finset.card_insert_of_notMem hh0_notS]
    have hS_elim : ∀ g ∈ S, isElim (n + 1) n C1 (restrictInit n m true) (fun _ => none) g = true := by
      intro g hg
      obtain ⟨hg_sz, hg_le, hg_val⟩ := coneSet_mem_props C1 (unitVec m) true v0 g hg
      have hg_h0 : g < h0 := by omega
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C1 hC1_mon b1 hC1_comp hC1_min g hg_sz
      have hgt_op : (C1.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have : C1.gates.getD g ⟨GateOp.or, []⟩ = C1.gates[g]'hg_sz := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_sz]
        exact (hC1_mon _ (this ▸ List.getElem_mem hg_sz)).1
      have hu1_in : u1 ∈ inBoundUses (n + 1) C1 g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu1]⟩
      have hu2_in : u2 ∈ inBoundUses (n + 1) C1 g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu2]⟩
      have hu1_nn : u1 < n + 1 ∨ 2 * (n + 1) ≤ u1 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u1 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u1 - (n + 1)) = u1 by omega]; exact hu1_in)
      have hu2_nn : u2 < n + 1 ∨ 2 * (n + 1) ≤ u2 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u2 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u2 - (n + 1)) = u2 by omega]; exact hu2_in)
      rw [wireVal_gate C1 (unitVec m) g hg_sz, hinp] at hg_val
      have hor : wireVal C1 (unitVec m) u1 = true ∨ wireVal C1 (unitVec m) u2 = true := by
        rcases hgt_op with hopg | hopg <;> (rw [hopg] at hg_val; simp [GateOp.eval, hu1, hu2] at hg_val)
        · exact Or.inl hg_val.1
        · exact hg_val
      apply isElim_of_const_in n C1 m true g hg_sz u1 u2 hinp hu1 hu2
      rcases hor with h1 | h2
      · exact Or.inl ⟨true, resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m true u1 (by omega) hu1_nn h1⟩
      · exact Or.inr ⟨true, resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m true u2 (by omega) hu2_nn h2⟩
    have hh0_elim : isElim (n + 1) n C1 (restrictInit n m true) (fun _ => none) h0 = true := by
      have hv0_st := resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m true v0 hv0_lt (Or.inr hv0_ge) (hv0_unit m hmk)
      rcases hv0_inp with hinp | hinp
      · exact isElim_of_const_in n C1 m true h0 hh0_lt ((n + 1) + k0.val) v0 hinp (by omega) hv0_lt (Or.inr ⟨true, hv0_st⟩)
      · exact isElim_of_const_in n C1 m true h0 hh0_lt v0 ((n + 1) + k0.val) hinp hv0_lt (by omega) (Or.inl ⟨true, hv0_st⟩)
    have hgm_elim : isElim (n + 1) n C1 (restrictInit n m true) (fun _ => none) (gOf m) = true := by
      obtain ⟨hgm_lt, _, hgm_mem, _⟩ := hgOf_spec m
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf m) hgm_lt
      have hneg_st : resState n C1 m true ((n + 1) + m.val) = Sum.inl false := by
        rw [← resState_eq_prefix n C1 m true 0 ((n + 1) + m.val) (Nat.zero_le _) (by omega), simpPrefix,
          restrictInit_getD_neg n m m true]; simp
      apply isElim_of_const_in n C1 m true (gOf m) hgm_lt u1 u2 hinp hu1 hu2
      unfold inBoundUses at hgm_mem; rw [hinp, List.mem_filter] at hgm_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm_mem
      rcases hgm_mem.1 with rfl | rfl
      · exact Or.inl ⟨false, hneg_st⟩
      · exact Or.inr ⟨false, hneg_st⟩
    have hsz := hsz_bound E
      (fun g hg => by
        simp only [E, Finset.mem_insert] at hg
        rcases hg with rfl | rfl | hgS
        · exact (hgOf_spec m).1
        · exact hh0_lt
        · exact (coneSet_mem_props C1 (unitVec m) true v0 g hgS).1)
      (fun g hg => by
        simp only [E, Finset.mem_insert] at hg
        rcases hg with rfl | rfl | hgS
        · exact hgm_elim
        · exact hh0_elim
        · exact hS_elim g hgS)
    rw [hE_card, hC1_sz] at hsz
    exact ⟨C', xor b1 true, hMon', hComp', by omega⟩
  · have hv0_of_t : ∀ x : Fin (n + 1) → Bool, x k0 = false → wireVal C1 x C1.output = true →
        wireVal C1 (Function.update x k0 true) v0 = false := by
      intro x hxk0 hxt
      cases hv : wireVal C1 (Function.update x k0 true) v0
      · rfl
      · exfalso
        apply hsep_barrier x hxk0 hxt
        intro _
        rw [hgate0_val (Function.update x k0 true), hop, hv]
        simp [GateOp.eval]
    have hv0_one : wireVal C1 (fun _ : Fin (n + 1) => true) v0 = true := by
      cases hv : wireVal C1 (fun _ : Fin (n + 1) => true) v0
      · exfalso
        have hv_all : ∀ x : Fin (n + 1) → Bool, wireVal C1 x v0 = false := by
          intro x
          cases hx : wireVal C1 x v0
          · rfl
          · exfalso
            have ht := hmono_lt x (fun _ => true) (by intro _ _; rfl) v0 hv0_lt (Or.inr hv0_ge) hx
            rw [hv] at ht; cases ht
        apply not_equiv_const_or_earlier (by omega) C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt
          (Sum.inr ((n + 1) + k0.val)) (by intro u hu; cases hu; omega)
        intro x; dsimp only [evalSym]; rw [hgate0_val x, hop, hv_all x, wireVal_neg_lit]
        simp [GateOp.eval]
      · rfl
    have honeMinus_k0_f : wireVal C1 (oneMinus k0) C1.output = false := by
      cases hz : wireVal C1 (oneMinus k0) C1.output
      · rfl
      · exfalso
        have hf := hv0_of_t (oneMinus k0) (by simp [oneMinus]) hz
        have hup : Function.update (oneMinus k0) k0 true = fun _ => true := by
          funext t; by_cases h : t = k0 <;> simp [oneMinus, h]
        rw [hup, hv0_one] at hf; cases hf
    have hv0_oneMinus : ∀ m : Fin (n + 1), m ≠ k0 → wireVal C1 (oneMinus m) v0 = false := by
      intro m hmk
      let twoM : Fin (n + 1) → Bool := Function.update (oneMinus k0) m false
      have htwoM_k0 : twoM k0 = false := by simp [twoM, oneMinus, Ne.symm hmk]
      have htwoM_t : wireVal C1 twoM C1.output = true := by
        rw [hC1_comp, parityBool_update]
        have h0c := hC1_comp (oneMinus k0); rw [honeMinus_k0_f] at h0c
        have h1m : oneMinus k0 m = true := by simp [oneMinus, hmk]
        rw [h1m]
        cases hb : b1 <;> cases hp : parityBool (oneMinus k0) <;> simp [hb, hp] at h0c ⊢
      have hup : Function.update twoM k0 true = oneMinus m := by
        funext t
        by_cases htk : t = k0
        · subst htk; simp [oneMinus, Ne.symm hmk]
        · by_cases htm : t = m
          · subst htm; simp [twoM, oneMinus, htk]
          · simp [twoM, oneMinus, htk, htm]
      rw [← hup]
      exact hv0_of_t twoM htwoM_k0 htwoM_t
    have hpig := coneSet_pigeonhole (by omega) C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg k0 false 3 v0 hv0_lt (Or.inr hv0_ge)
    set small := Finset.univ.filter fun m : Fin (n + 1) =>
      m ≠ k0 ∧ wireVal C1 (oneMinus m) v0 = false ∧ (coneSet C1 (oneMinus m) false v0).card ≤ 3
    have hsmall_le : small.card ≤ 8 := by simpa [small] using hpig
    have hall_card : (Finset.univ.erase k0 : Finset (Fin (n + 1))).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_fin]; omega
    have hlt_card : small.card < (Finset.univ.erase k0 : Finset (Fin (n + 1))).card := by omega
    obtain ⟨m, hm_er, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
    have hmk : m ≠ k0 := (Finset.mem_erase.mp hm_er).1
    have hcone_ge4 : 4 ≤ (coneSet C1 (oneMinus m) false v0).card := by
      by_contra hlt4
      exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmk, hv0_oneMinus m hmk, by omega⟩)
    obtain ⟨C', hMon', hComp', _, hsz_bound⟩ := restrict_circuit_exists (by omega) C1 hC1_mon b1 hC1_comp m false
    set S := coneSet C1 (oneMinus m) false v0
    set E := insert (gOf m) (insert h0 S)
    have hS_lt_h0 : ∀ g ∈ S, g < h0 := by
      intro g hg
      have hle := (coneSet_mem_props C1 (oneMinus m) false v0 g hg).2.1
      omega
    have hh0_lt_gm : h0 < gOf m := by
      have hle := hk0_min m (Finset.mem_univ m)
      have hne : gOf m ≠ h0 := fun heq => hmk (hgOf_inj heq)
      omega
    have hE_card : E.card = S.card + 2 := by
      have hh0_notS : h0 ∉ S := fun h => by have := hS_lt_h0 h0 h; omega
      have hgm_not : gOf m ∉ insert h0 S := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨by omega, fun h => by have := hS_lt_h0 (gOf m) h; omega⟩
      rw [Finset.card_insert_of_notMem hgm_not, Finset.card_insert_of_notMem hh0_notS]
    have hS_elim : ∀ g ∈ S, isElim (n + 1) n C1 (restrictInit n m false) (fun _ => none) g = true := by
      intro g hg
      obtain ⟨hg_sz, hg_le, hg_val⟩ := coneSet_mem_props C1 (oneMinus m) false v0 g hg
      have hg_h0 : g < h0 := by omega
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C1 hC1_mon b1 hC1_comp hC1_min g hg_sz
      have hgt_op : (C1.gates.getD g ⟨GateOp.or, []⟩).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
        have : C1.gates.getD g ⟨GateOp.or, []⟩ = C1.gates[g]'hg_sz := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg_sz]
        exact (hC1_mon _ (this ▸ List.getElem_mem hg_sz)).1
      have hu1_in : u1 ∈ inBoundUses (n + 1) C1 g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu1]⟩
      have hu2_in : u2 ∈ inBoundUses (n + 1) C1 g := by
        unfold inBoundUses; rw [hinp, List.mem_filter]; exact ⟨by simp, by simp [hu2]⟩
      have hu1_nn : u1 < n + 1 ∨ 2 * (n + 1) ≤ u1 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u1 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u1 - (n + 1)) = u1 by omega]; exact hu1_in)
      have hu2_nn : u2 < n + 1 ∨ 2 * (n + 1) ≤ u2 := by
        by_contra hneg; push_neg at hneg
        exact hno_neg g hg_h0 ⟨u2 - (n + 1), by omega⟩ (by rw [show (n + 1) + (u2 - (n + 1)) = u2 by omega]; exact hu2_in)
      rw [wireVal_gate C1 (oneMinus m) g hg_sz, hinp] at hg_val
      have hor : wireVal C1 (oneMinus m) u1 = false ∨ wireVal C1 (oneMinus m) u2 = false := by
        rcases hgt_op with hopg | hopg <;> (rw [hopg] at hg_val; simp [GateOp.eval, hu1, hu2] at hg_val)
        · cases h1 : wireVal C1 (oneMinus m) u1 <;> cases h2 : wireVal C1 (oneMinus m) u2 <;> simp [h1, h2] at hg_val ⊢
        · exact Or.inl hg_val.1
      apply isElim_of_const_in n C1 m false g hg_sz u1 u2 hinp hu1 hu2
      rcases hor with h1 | h2
      · exact Or.inl ⟨false, resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m false u1 (by omega) hu1_nn h1⟩
      · exact Or.inr ⟨false, resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m false u2 (by omega) hu2_nn h2⟩
    have hh0_elim : isElim (n + 1) n C1 (restrictInit n m false) (fun _ => none) h0 = true := by
      have hv0_st := resState_monotone_collapse C1 hC1_mon b1 hC1_comp hC1_min h0 hh0_lt hno_neg m false v0 hv0_lt (Or.inr hv0_ge) (hv0_oneMinus m hmk)
      rcases hv0_inp with hinp | hinp
      · exact isElim_of_const_in n C1 m false h0 hh0_lt ((n + 1) + k0.val) v0 hinp (by omega) hv0_lt (Or.inr ⟨false, hv0_st⟩)
      · exact isElim_of_const_in n C1 m false h0 hh0_lt v0 ((n + 1) + k0.val) hinp hv0_lt (by omega) (Or.inl ⟨false, hv0_st⟩)
    have hgm_elim : isElim (n + 1) n C1 (restrictInit n m false) (fun _ => none) (gOf m) = true := by
      obtain ⟨hgm_lt, _, hgm_mem, _⟩ := hgOf_spec m
      obtain ⟨u1, u2, hinp, hu1, hu2, _⟩ := strict_binary_of_min (by omega) C1 hC1_mon b1 hC1_comp hC1_min (gOf m) hgm_lt
      have hneg_st : resState n C1 m false ((n + 1) + m.val) = Sum.inl true := by
        rw [← resState_eq_prefix n C1 m false 0 ((n + 1) + m.val) (Nat.zero_le _) (by omega), simpPrefix,
          restrictInit_getD_neg n m m false]; simp
      apply isElim_of_const_in n C1 m false (gOf m) hgm_lt u1 u2 hinp hu1 hu2
      unfold inBoundUses at hgm_mem; rw [hinp, List.mem_filter] at hgm_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgm_mem
      rcases hgm_mem.1 with rfl | rfl
      · exact Or.inl ⟨true, hneg_st⟩
      · exact Or.inr ⟨true, hneg_st⟩
    have hsz := hsz_bound E
      (fun g hg => by
        simp only [E, Finset.mem_insert] at hg
        rcases hg with rfl | rfl | hgS
        · exact (hgOf_spec m).1
        · exact hh0_lt
        · exact (coneSet_mem_props C1 (oneMinus m) false v0 g hgS).1)
      (fun g hg => by
        simp only [E, Finset.mem_insert] at hg
        rcases hg with rfl | rfl | hgS
        · exact hgm_elim
        · exact hh0_elim
        · exact hS_elim g hgS)
    rw [hE_card, hC1_sz] at hsz
    exact ⟨C', xor b1 false, hMon', hComp', by omega⟩

lemma exists_lexMin {n : ℕ} (C0 : Circuit) (hMon0 : Monotone2 C0) (b0 : Bool)
    (hComp0 : ComputesParity n C0 b0) :
    ∃ C : Circuit, ∃ b : Bool, C.size ≤ C0.size ∧ Monotone2 C ∧ ComputesParity n C b ∧ LexMin n C := by
  classical
  have hP1 : ∃ s : ℕ, ∃ C : Circuit, C.size = s ∧ Monotone2 C ∧ ∃ b : Bool, ComputesParity n C b :=
    ⟨C0.size, C0, rfl, hMon0, b0, hComp0⟩
  set sMin := Nat.find hP1
  obtain ⟨C1, hC1sz, hMon1, b1, hComp1⟩ := Nat.find_spec hP1
  have hsMin_le : sMin ≤ C0.size := Nat.find_min' hP1 ⟨C0, rfl, hMon0, b0, hComp0⟩
  have hP2 : ∃ sig : ℕ, ∃ C : Circuit, C.size = sMin ∧ sumInputIdx C = sig ∧
      Monotone2 C ∧ ∃ b : Bool, ComputesParity n C b :=
    ⟨sumInputIdx C1, C1, hC1sz, rfl, hMon1, b1, hComp1⟩
  obtain ⟨C, hCsz, hCsig, hMon, b, hComp⟩ := Nat.find_spec hP2
  refine ⟨C, b, by omega, hMon, hComp, ?_, ?_⟩
  · intro C' hMon' hComp'
    rw [hCsz]
    exact Nat.find_min' hP1 ⟨C', rfl, hMon', hComp'⟩
  · intro C' hMon' hComp' hsz'
    rw [hCsig]
    exact Nat.find_min' hP2 ⟨C', by omega, rfl, hMon', hComp'⟩

lemma parity_lower_bound : ∀ n : ℕ, 2 ≤ n →
    ∀ C : Circuit, Monotone2 C → ∀ b : Bool, ComputesParity n C b →
      (if n ≤ 9 then 5 * n - 7 else 6 * n - 16) ≤ C.size := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro hn C0 hMon0 b0 hComp0
    obtain ⟨C, b, hCle, hMon, hComp, hMin⟩ := exists_lexMin C0 hMon0 b0 hComp0
    by_cases hm1 : m = 1
    · subst hm1
      have h2 := base_case_n2 C hMon b hComp hMin.1
      simp only [show 1 + 1 ≤ 9 by omega, ↓reduceIte]
      omega
    · have hm2 : 2 ≤ m := by omega
      by_cases hm8 : m ≤ 8
      · obtain ⟨C', b', hMon', hComp', hsz⟩ := any_n_ge3_elim_ge5 hm2 C hMon b hComp hMin
        have hih := ih hm2 C' hMon' b' hComp'
        simp only [show m ≤ 9 by omega, show m + 1 ≤ 9 by omega, ↓reduceIte] at hih ⊢
        omega
      · have hm9 : 9 ≤ m := by omega
        by_cases hhas4 : ∃ k : Fin (m + 1), 4 ≤ outdeg (m + 1) C k.val + outdeg (m + 1) C ((m + 1) + k.val)
        · obtain ⟨k, hk4⟩ := hhas4
          obtain ⟨C', b', hMon', hComp', hsz⟩ := case1_elim_of_deg (by omega) C hMon b hComp hMin k 4 (by omega) hk4
          have hih := ih hm2 C' hMon' b' hComp'
          by_cases hm9eq : m = 9
          · subst hm9eq
            simp only [show 9 ≤ 9 by omega, show ¬ 9 + 1 ≤ 9 by omega, ↓reduceIte] at hih ⊢
            omega
          · simp only [show ¬ m ≤ 9 by omega, show ¬ m + 1 ≤ 9 by omega, ↓reduceIte] at hih ⊢
            omega
        · push_neg at hhas4
          have hle3 : ∀ k : Fin (m + 1), outdeg (m + 1) C k.val + outdeg (m + 1) C ((m + 1) + k.val) ≤ 3 :=
            fun k => by have := hhas4 k; omega
          obtain ⟨C', b', hMon', hComp', hsz⟩ := case2_elim_ge_six hm9 C hMon b hComp hMin.1 hle3
          have hih := ih hm2 C' hMon' b' hComp'
          by_cases hm9eq : m = 9
          · subst hm9eq
            simp only [show 9 ≤ 9 by omega, show ¬ 9 + 1 ≤ 9 by omega, ↓reduceIte] at hih ⊢
            omega
          · simp only [show ¬ m ≤ 9 by omega, show ¬ m + 1 ≤ 9 by omega, ↓reduceIte] at hih ⊢
            omega

end PEqualNP.Outside.L_meta_115635

theorem PEqualNP.Outside.L_meta_115635 : ∀ n : ℕ, 9 ≤ n → ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 * n - 17 ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x ++ List.ofFn fun k => !x k) = decide ((List.ofFn x).count true % 2 = 1) := by
  intro n hn hex
  rcases hex with ⟨C, hMon, hsz, heval⟩
  have hComp : PEqualNP.Outside.L_meta_115635.ComputesParity n C false := by
    intro x
    have h1 := heval x
    simpa [PEqualNP.Outside.L_meta_115635.wireVal, PEqualNP.Outside.L_meta_115635.inpVec,
      PEqualNP.Outside.L_meta_115635.parityBool, PEqualNP.CircuitLowerBounds.Circuit.eval] using h1
  have hlb := PEqualNP.Outside.L_meta_115635.parity_lower_bound n (by omega) C hMon false hComp
  by_cases hn9 : n = 9
  · subst hn9
    simp only [show 9 ≤ 9 by omega, ↓reduceIte] at hlb
    omega
  · simp only [show ¬ n ≤ 9 by omega, ↓reduceIte] at hlb
    omega
