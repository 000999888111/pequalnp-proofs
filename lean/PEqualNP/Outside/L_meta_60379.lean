import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_60379_aux

open PEqualNP.CircuitLowerBounds

def TT : ℕ := 6
def FULL : ℕ := 2 ^ TT - 1
def U : ℕ := 2 ^ TT
def tgts : List ℕ := [10, 34, 46]
def c0 : List ℕ := [62, 60, 56, 48, 32, 0, 63]
def X (t : Fin 6) : List Bool := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]

def colEval : GateOp → List ℕ → ℕ
  | .and, L => L.foldr (· &&& ·) FULL
  | .or, L => L.foldr (· ||| ·) 0
  | .not, L => FULL ^^^ L.headD 0
  | _, _ => 0

def colStep (c : List ℕ) (g : Gate) : List ℕ := c ++ [colEval g.op (g.inputs.map fun i => c.getD i 0)]

def wStep (w : List Bool) (g : Gate) : List Bool := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def maskOf (l : List ℕ) : ℕ := l.foldl (fun m v => m ||| 2 ^ v) 0

def opsOf (S : ℕ) : List ℕ := (List.range U).filter fun v => S.testBit v

def pairsAO (os : List ℕ) : List ℕ := os.flatMap fun a => (os.filter fun b => decide (a ≤ b)).flatMap fun b => [a &&& b, a ||| b]

def succAO (S : ℕ) : ℕ := maskOf (pairsAO (opsOf S)) ||| 2 ^ FULL ||| 2 ^ 0

def succN (S : ℕ) : ℕ := maskOf ((opsOf S).map fun a => FULL ^^^ a) ||| 2 ^ FULL

def miss (S : ℕ) : List ℕ := tgts.filter fun m => !S.testBit m

def bad (g : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun S _ => !(miss S).isEmpty)
    (fun g ih S k => !(miss S).isEmpty && (decide (g + 1 < (miss S).length) ||
      ((List.range U).all (fun v => !(succAO S).testBit v || S.testBit v || ih (S ||| 2 ^ v) k) &&
       (k == 0 || (List.range U).all (fun v => !(succN S).testBit v || S.testBit v || ih (S ||| 2 ^ v) (k - 1)))))) g

theorem bad_zero (S k : ℕ) : bad 0 S k = !(miss S).isEmpty := rfl

theorem bad_succ (g S k : ℕ) : bad (g + 1) S k = (!(miss S).isEmpty && (decide (g + 1 < (miss S).length) ||
      ((List.range U).all (fun v => !(succAO S).testBit v || S.testBit v || bad g (S ||| 2 ^ v) k) &&
       (k == 0 || (List.range U).all (fun v => !(succN S).testBit v || S.testBit v || bad g (S ||| 2 ^ v) (k - 1)))))) := rfl

theorem bad_nonempty (g S k : ℕ) (h : bad g S k = true) : (miss S).isEmpty = false := by
  cases g with
  | zero => rw [bad_zero] at h; simpa using h
  | succ g => rw [bad_succ] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem monoK : ∀ (g S k : ℕ), bad g S (k + 1) = true → bad g S k = true := by
  intro g
  induction g with
  | zero => intro S k h; exact h
  | succ g ih =>
    intro S k h
    rw [bad_succ] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | ⟨hA, hB⟩
    · exact Or.inl h2
    · refine Or.inr ⟨fun v hv => ?_, ?_⟩
      · rcases hA v hv with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (ih _ _ h3)
      · rcases k with _ | k
        · exact Or.inl rfl
        · right
          intro v hv
          rcases hB.resolve_left (by omega) v hv with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (ih _ _ (by simpa using h3))

theorem monoG : ∀ (g S k : ℕ), bad (g + 1) S k = true → bad g S k = true := by
  intro g
  induction g with
  | zero => intro S k h; rw [bad_zero]; have := bad_nonempty _ _ _ h; simp [this]
  | succ g ih =>
    intro S k h
    rw [bad_succ] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | ⟨hA, hB⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨fun v hv => ?_, ?_⟩
      · rcases hA v hv with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (ih _ _ h3)
      · rcases hB with hB | hB
        · exact Or.inl hB
        · right
          intro v hv
          rcases hB v hv with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (ih _ _ h3)

theorem maskOf_aux (l : List ℕ) : ∀ (m v : ℕ),
    (l.foldl (fun m v => m ||| 2 ^ v) m).testBit v = (m.testBit v || decide (v ∈ l)) := by
  induction l with
  | nil => intro m v; simp
  | cons a l ih =>
    intro m v
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : v = a
    · subst h; simp
    · simp [h, Ne.symm h]

theorem maskOf_spec (l : List ℕ) (v : ℕ) : (maskOf l).testBit v = true ↔ v ∈ l := by
  unfold maskOf; rw [maskOf_aux]; simp

theorem getD_snoc {α : Type} (l : List α) (b d : α) (i : ℕ) :
    (l ++ [b]).getD i d = if i < l.length then l.getD i d else if i = l.length then b else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    rfl

def OpOk (x : Gate) : Prop := x.op = .and ∨ x.op = .or ∨ x.op = .not

theorem full_bit (t : ℕ) (ht : t < TT) : FULL.testBit t = true := by
  unfold FULL; rw [Nat.testBit_two_pow_sub_one]; simpa using ht

theorem colEval_bit (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not) (t : ℕ) (ht : t < TT)
    (L : List ℕ) (f : ℕ → Bool) (h : ℕ → ℕ) (hfh : ∀ i, f i = (h i).testBit t) :
    op.eval (L.map f) = (colEval op (L.map h)).testBit t := by
  rcases hop with rfl | rfl | rfl
  · induction L with
    | nil => simp [GateOp.eval, colEval, full_bit t ht]
    | cons a L ih =>
      simp only [GateOp.eval, colEval, List.map_cons, List.all_cons, List.foldr_cons, Nat.testBit_and, id] at ih ⊢
      rw [ih, hfh]
  · induction L with
    | nil => simp [GateOp.eval, colEval]
    | cons a L ih =>
      simp only [GateOp.eval, colEval, List.map_cons, List.any_cons, List.foldr_cons, Nat.testBit_or, id] at ih ⊢
      rw [ih, hfh]
  · cases L with
    | nil => simp [GateOp.eval, colEval, full_bit t ht]
    | cons a L => simp [GateOp.eval, colEval, Nat.testBit_xor, full_bit t ht, hfh]

theorem colEval_lt (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not) (L : List ℕ)
    (hL : ∀ a ∈ L, a < U) : colEval op L < U := by
  have hF : FULL < U := by decide
  rcases hop with rfl | rfl | rfl
  · simp only [colEval]
    induction L with
    | nil => exact hF
    | cons a L ih => exact lt_of_le_of_lt Nat.and_le_right (ih (fun b hb => hL b (by simp [hb])))
  · simp only [colEval]
    induction L with
    | nil => decide
    | cons a L ih =>
      exact Nat.or_lt_two_pow (hL a (by simp)) (ih (fun b hb => hL b (by simp [hb])))
  · simp only [colEval]
    have : L.headD 0 < U := by
      cases L with
      | nil => decide
      | cons a L => exact hL a (by simp)
    exact Nat.xor_lt_two_pow hF this

theorem sem (gs : List Gate) : ∀ (ws : Fin 6 → List Bool) (c : List ℕ), (∀ x ∈ gs, OpOk x) →
    (∀ t, (ws t).length = c.length) → (∀ t i, (ws t).getD i false = (c.getD i 0).testBit t.val) →
    ∀ t i, (gs.foldl wStep (ws t)).getD i false = ((gs.foldl colStep c).getD i 0).testBit t.val := by
  induction gs with
  | nil => intro ws c _ _ h; exact h
  | cons x gs ih =>
    intro ws c hok hlen hrel
    simp only [List.foldl_cons]
    refine ih (fun t => wStep (ws t) x) (colStep c x) (fun y hy => hok y (by simp [hy])) ?_ ?_
    · intro t; simp [wStep, colStep, hlen t]
    · intro t i
      simp only [wStep, colStep, getD_snoc, hlen t]
      split_ifs with h1 h2
      · exact hrel t i
      · exact colEval_bit x.op (hok x (by simp)) t.val (by have := t.isLt; unfold TT; omega) x.inputs _ _
          (fun i => hrel t i)
      · simp

theorem len_col (gs : List Gate) : ∀ c : List ℕ, (gs.foldl colStep c).length = c.length + gs.length := by
  induction gs with
  | nil => intro c; simp
  | cons x gs ih => intro c; rw [List.foldl_cons, ih]; simp [colStep]; omega

theorem ext_col (gs : List Gate) : ∀ c : List ℕ, ∃ e, gs.foldl colStep c = c ++ e ∧ e.length = gs.length := by
  induction gs with
  | nil => intro c; exact ⟨[], by simp, rfl⟩
  | cons x gs ih =>
    intro c
    obtain ⟨e, he, hl⟩ := ih (colStep c x)
    refine ⟨colEval x.op (x.inputs.map fun i => c.getD i 0) :: e, ?_, by simp [hl]⟩
    rw [List.foldl_cons, he]; simp [colStep]

theorem bound_col (gs : List Gate) : ∀ c : List ℕ, (∀ x ∈ gs, OpOk x) → (∀ v ∈ c, v < U) →
    ∀ v ∈ gs.foldl colStep c, v < U := by
  induction gs with
  | nil => intro c _ h; exact h
  | cons x gs ih =>
    intro c hok hc
    rw [List.foldl_cons]
    refine ih _ (fun y hy => hok y (by simp [hy])) ?_
    intro v hv
    simp only [colStep, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hc v hv
    · apply colEval_lt x.op (hok x (by simp))
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      by_cases hi : i < c.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hc _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem and_full (a : ℕ) (ha : a < U) : a &&& FULL = a := by
  unfold FULL; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt ha

theorem opsOf_mem {S a : ℕ} (h : a ∈ opsOf S) : a < U ∧ S.testBit a = true := by
  simpa [opsOf] using h

theorem succAO_spec (S : ℕ) (op : GateOp) (hop : op = .and ∨ op = .or) (L : List ℕ)
    (hL : ∀ a ∈ L, a ∈ opsOf S) (hl : L.length ≤ 2) (hv : S.testBit (colEval op L) = false) :
    (succAO S).testBit (colEval op L) = true := by
  have bit : ∀ w, (succAO S).testBit w = true ↔ (w ∈ pairsAO (opsOf S) ∨ FULL = w) ∨ 0 = w := by
    intro w
    simp only [succAO, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, maskOf_spec]
  rw [bit]
  match L, hl, hL with
  | [], _, _ => rcases hop with rfl | rfl <;> simp [colEval]
  | [a], _, h =>
    exfalso
    have ha := opsOf_mem (h a (by simp))
    rcases hop with rfl | rfl <;> simp [colEval, and_full a ha.1, ha.2] at hv
  | [a, b], _, h =>
    left; left
    have ha := h a (by simp)
    have hb := h b (by simp)
    simp only [pairsAO, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    rcases le_total a b with hab | hab
    · refine ⟨a, ha, b, ⟨hb, hab⟩, ?_⟩
      rcases hop with rfl | rfl <;> simp [colEval, and_full b (opsOf_mem hb).1]
    · refine ⟨b, hb, a, ⟨ha, hab⟩, ?_⟩
      rcases hop with rfl | rfl <;> simp [colEval, and_full b (opsOf_mem hb).1, Nat.land_comm, Nat.lor_comm]
  | _ :: _ :: _ :: _, hl, _ => simp at hl

theorem succN_spec (S : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a ∈ opsOf S) :
    (succN S).testBit (colEval .not L) = true := by
  simp only [succN, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, maskOf_spec,
    decide_eq_true_eq, List.mem_map]
  cases L with
  | nil => right; simp [colEval]
  | cons a L => left; exact ⟨a, hL a (by simp), by simp [colEval]⟩

theorem tgts_nodup : tgts.Nodup := by decide

theorem sound (gs : List Gate) : ∀ (c : List ℕ) (S g k : ℕ),
    (∀ v, S.testBit v = true ↔ v ∈ c) → (∀ v ∈ c, v < U) →
    (∀ x ∈ gs, OpOk x ∧ x.inputs.length ≤ 2) →
    (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < c.length + j) →
    gs.length ≤ g → PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ k →
    bad g S k = true → ∃ m ∈ tgts, m ∉ gs.foldl colStep c := by
  induction gs with
  | nil =>
    intro c S g k hS _ _ _ _ _ hb
    have h := bad_nonempty g S k hb
    rw [List.isEmpty_eq_false_iff_exists_mem] at h
    obtain ⟨m, hm⟩ := h
    simp only [miss, List.mem_filter, Bool.not_eq_true'] at hm
    refine ⟨m, hm.1, fun hc => ?_⟩
    have := (hS m).2 hc
    simp [hm.2] at this
  | cons x gs ih =>
    intro c S g k hS hc hok hR hg hk hb
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
    by_contra hcon
    push Not at hcon
    have hb0 := hb
    rw [bad_succ] at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at hb
    obtain ⟨e, he, hel⟩ := ext_col (x :: gs) c
    rcases hb.2 with hpr | ⟨hA, hB⟩
    ·
      have hsub : miss S ⊆ e := by
        intro m hm
        simp only [miss, List.mem_filter, Bool.not_eq_true'] at hm
        have h1 := hcon m hm.1
        rw [he, List.mem_append] at h1
        rcases h1 with h1 | h1
        · have := (hS m).2 h1; simp [hm.2] at this
        · exact h1
      have hle := (List.subperm_of_subset (tgts_nodup.filter _) hsub).length_le
      simp only [List.length_cons] at hel hg
      unfold miss at hpr
      omega
    · have hx := hok x (by simp)
      have hin : ∀ i ∈ x.inputs, i < c.length := by
        intro i hi; have := hR 0 (by simp) i (by simpa using hi); simpa using this
      set L := x.inputs.map fun i => c.getD i 0 with hLdef
      have hLops : ∀ a ∈ L, a ∈ opsOf S := by
        intro a ha
        rw [hLdef, List.mem_map] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        have hi' := hin i hi
        rw [List.getD_eq_getElem _ _ hi']
        simp only [opsOf, List.mem_filter, List.mem_range]
        exact ⟨hc _ (List.getElem_mem hi'), (hS _).2 (List.getElem_mem hi')⟩
      have hlenL : L.length ≤ 2 := by rw [hLdef, List.length_map]; exact hx.2
      set v := colEval x.op L with hvdef
      have hvU : v < U := colEval_lt x.op hx.1 L (fun a ha => by
        have := hLops a ha; simp only [opsOf, List.mem_filter, List.mem_range] at this; exact this.1)
      have hvr : v ∈ List.range U := List.mem_range.2 hvU
      have hfold : (x :: gs).foldl colStep c = gs.foldl colStep (c ++ [v]) := rfl
      have hc' : ∀ w ∈ c ++ [v], w < U := by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hc w hw
        · exact hvU
      have hok' : ∀ y ∈ gs, OpOk y ∧ y.inputs.length ≤ 2 := fun y hy => hok y (by simp [hy])
      have hR' : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < (c ++ [v]).length + j := by
        intro j hj i hi
        have := hR (j + 1) (by simp; omega) i (by simpa using hi)
        simp; omega
      have hg' : gs.length ≤ g := by simp at hg; omega

      have hS_new : ∀ w, (S ||| 2 ^ v).testBit w = true ↔ w ∈ c ++ [v] := by
        intro w
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_append, List.mem_singleton, hS]
        constructor <;> rintro (h | h) <;> first | exact Or.inl h | exact Or.inr h.symm
      have hS_old : S.testBit v = true → ∀ w, S.testBit w = true ↔ w ∈ c ++ [v] := by
        intro hv w
        simp only [List.mem_append, List.mem_singleton, hS]
        constructor
        · exact Or.inl
        · rintro (h | rfl)
          · exact h
          · exact (hS _).1 hv
      have fin : ∀ S' k', (∀ w, S'.testBit w = true ↔ w ∈ c ++ [v]) →
          PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ k' → bad g S' k' = true → False := by
        intro S' k' h1 h2 h3
        obtain ⟨m, hm, hnm⟩ := ih (c ++ [v]) S' g k' h1 hc' hok' hR' hg' h2 h3
        exact hnm (hfold ▸ hcon m hm)
      have hkk : ∀ k', PEqualNP.NotBracket.notCount ⟨x :: gs, 0⟩ ≤ k' → x.op ≠ .not →
          PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ k' := by
        intro k' h hn; simpa [PEqualNP.NotBracket.notCount, List.filter_cons, hn] using h
      have hkn : x.op = .not → PEqualNP.NotBracket.notCount ⟨gs, 0⟩ + 1 ≤ k := by
        intro hn; simpa [PEqualNP.NotBracket.notCount, List.filter_cons, hn] using hk
      by_cases hvS : S.testBit v = true
      · rcases hx.1 with hop | hop | hop
        · exact fin S k (hS_old hvS) (hkk k hk (by rw [hop]; intro h; cases h)) (monoG _ _ _ hb0)
        · exact fin S k (hS_old hvS) (hkk k hk (by rw [hop]; intro h; cases h)) (monoG _ _ _ hb0)
        · have hk1 := hkn hop
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact fin S k (hS_old hvS) (by omega) (monoK _ _ _ (monoG _ _ _ hb0))
      · have hvF : S.testBit v = false := by simpa using hvS
        rcases hx.1 with hop | hop | hop
        · have hm : (succAO S).testBit v = true := succAO_spec S x.op (Or.inl hop) L hLops hlenL hvF
          rcases hA v hvr with (h | h) | h
          · simp [hm] at h
          · simp [hvF] at h
          · exact fin _ k hS_new (hkk k hk (by rw [hop]; intro h; cases h)) h
        · have hm : (succAO S).testBit v = true := succAO_spec S x.op (Or.inr hop) L hLops hlenL hvF
          rcases hA v hvr with (h | h) | h
          · simp [hm] at h
          · simp [hvF] at h
          · exact fin _ k hS_new (hkk k hk (by rw [hop]; intro h; cases h)) h
        · have hk1 := hkn hop
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hm : (succN S).testBit v = true := by rw [hvdef, hop]; exact succN_spec S L hLops
          have hB' := hB.resolve_left (by omega)
          rcases hB' v hvr with (h | h) | h
          · simp [hm] at h
          · simp [hvF] at h
          · exact fin _ k hS_new (by omega) (by simpa using h)

theorem X_len (t : Fin 6) : (X t).length = c0.length := by simp [X, c0]

theorem X_rel : ∀ (t : Fin 6) (i : ℕ), (X t).getD i false = (c0.getD i 0).testBit t.val := by
  have key : ∀ (t : Fin 6) (i : Fin 7), (X t).getD i.val false = (c0.getD i.val 0).testBit t.val := by
    decide
  intro t i
  by_cases hi : i < 7
  · exact key t ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (by rw [X_len]; simp [c0]; omega),
      List.getD_eq_default _ _ (by simp [c0]; omega)]
    simp

theorem bad_split (g S k : ℕ) (A B : List (ℕ × ℕ)) (h0 : (miss S).isEmpty = false)
    (hA : ((List.range U).all fun v => !(succAO S).testBit v || S.testBit v ||
      A.any fun p => p.1 == v && p.2 == (S ||| 2 ^ v)) = true)
    (hA' : ∀ p ∈ A, bad g p.2 k = true)
    (hB : k = 0 ∨ (((List.range U).all fun v => !(succN S).testBit v || S.testBit v ||
      B.any fun p => p.1 == v && p.2 == (S ||| 2 ^ v)) = true ∧ ∀ p ∈ B, bad g p.2 (k - 1) = true)) :
    bad (g + 1) S k = true := by
  rw [bad_succ]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.any_eq_true] at hA hB ⊢
  refine ⟨by simp [h0], Or.inr ⟨fun v hv => ?_, ?_⟩⟩
  · rcases hA v hv with h | ⟨p, hp, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (h2 ▸ hA' p hp)
  · rcases hB with hB | ⟨hB1, hB2⟩
    · exact Or.inl hB
    · refine Or.inr fun v hv => ?_
      rcases hB1 v hv with h | ⟨p, hp, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (h2 ▸ hB2 p hp)

theorem nd_1 : bad 5 15060318641788551171 1 = true := by decide +kernel

theorem nd_2 : bad 5 15060881583152037891 1 = true := by decide +kernel

theorem nd_3 : bad 5 15204433821274472451 1 = true := by decide +kernel

theorem nd_4 : bad 5 17366161642412310531 1 = true := by decide +kernel

theorem nd_5 : bad 5 15060318633198616587 0 = true := by decide +kernel

theorem nd_6 : bad 5 15060318633198616707 0 = true := by decide +kernel

theorem nd_8 : bad 4 15060318633198649603 0 = true := by decide +kernel

theorem nd_9 : bad 4 15060318633198653443 0 = true := by decide +kernel

theorem nd_10 : bad 4 15060318633198665731 0 = true := by decide +kernel

theorem nd_11 : bad 4 15060318641788583939 0 = true := by decide +kernel

theorem nd_12 : bad 4 15060459370687004675 0 = true := by decide +kernel

theorem nd_13 : bad 4 15060881583152070659 0 = true := by decide +kernel

theorem nd_14 : bad 4 15204433821274505219 0 = true := by decide +kernel

theorem nd_15 : bad 4 17366161642412343299 0 = true := by decide +kernel

theorem nd_7 : bad 5 15060318633198649347 0 = true :=
  bad_split 4 15060318633198649347 0 [(8, 15060318633198649603), (12, 15060318633198653443), (14, 15060318633198665731), (33, 15060318641788583939), (47, 15060459370687004675), (49, 15060881583152070659), (57, 15204433821274505219), (61, 17366161642412343299)] [] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_8, nd_9, nd_10, nd_11, nd_12, nd_13, nd_14, nd_15])
    (Or.inl rfl)

theorem nd_16 : bad 5 15060318635346100227 0 = true := by decide +kernel

theorem nd_0 : bad 6 15060318633198616579 1 = true :=
  bad_split 5 15060318633198616579 1 [(33, 15060318641788551171), (49, 15060881583152037891), (57, 15204433821274472451), (61, 17366161642412310531)] [(3, 15060318633198616587), (7, 15060318633198616707), (15, 15060318633198649347), (31, 15060318635346100227)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_1, nd_2, nd_3, nd_4])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_5, nd_6, nd_7, nd_16])⟩)

theorem nd_20 : bad 3 15060318684738224141 1 = true := by decide +kernel

theorem nd_21 : bad 3 15061444550285328397 1 = true := by decide +kernel

theorem nd_22 : bad 3 15062570450192171021 1 = true := by decide +kernel

theorem nd_23 : bad 3 15348549026530197517 1 = true := by decide +kernel

theorem nd_24 : bad 3 15636779402681909261 1 = true := by decide +kernel

theorem nd_25 : bad 3 15060318650378485775 0 = true := by decide +kernel

theorem nd_26 : bad 3 15060318650378485901 0 = true := by decide +kernel

theorem nd_27 : bad 3 15060318650378518541 0 = true := by decide +kernel

theorem nd_28 : bad 3 15060318650915356685 0 = true := by decide +kernel

theorem nd_29 : bad 3 15060318652525969421 0 = true := by decide +kernel

theorem nd_30 : bad 3 17366161659592179725 0 = true := by decide +kernel

theorem nd_19 : bad 4 15060318650378485773 1 = true :=
  bad_split 3 15060318650378485773 1 [(35, 15060318684738224141), (50, 15061444550285328397), (51, 15062570450192171021), (58, 15348549026530197517), (59, 15636779402681909261)] [(1, 15060318650378485775), (7, 15060318650378485901), (15, 15060318650378518541), (29, 15060318650915356685), (31, 15060318652525969421), (61, 17366161659592179725)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_20, nd_21, nd_22, nd_23, nd_24])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_25, nd_26, nd_27, nd_28, nd_29, nd_30])⟩)

theorem nd_31 : bad 4 15060318667558354957 1 = true := by decide +kernel

theorem nd_32 : bad 4 15061444533105459213 1 = true := by decide +kernel

theorem nd_33 : bad 4 15062570433012301837 1 = true := by decide +kernel

theorem nd_34 : bad 4 15348549009350328333 1 = true := by decide +kernel

theorem nd_35 : bad 4 15636779385502040077 1 = true := by decide +kernel

theorem nd_36 : bad 4 15060318633198616591 0 = true := by decide +kernel

theorem nd_37 : bad 4 15060318633198616717 0 = true := by decide +kernel

theorem nd_38 : bad 4 15060318633198649357 0 = true := by decide +kernel

theorem nd_39 : bad 4 15060318635346100237 0 = true := by decide +kernel

theorem nd_40 : bad 4 17366161642412310541 0 = true := by decide +kernel

theorem nd_18 : bad 5 15060318633198616589 1 = true :=
  bad_split 4 15060318633198616589 1 [(34, 15060318650378485773), (35, 15060318667558354957), (50, 15061444533105459213), (51, 15062570433012301837), (58, 15348549009350328333), (59, 15636779385502040077)] [(1, 15060318633198616591), (7, 15060318633198616717), (15, 15060318633198649357), (31, 15060318635346100237), (61, 17366161642412310541)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_19, nd_31, nd_32, nd_33, nd_34, nd_35])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_36, nd_37, nd_38, nd_39, nd_40])⟩)

theorem nd_43 : bad 3 15061444584645066761 1 = true := by decide +kernel

theorem nd_44 : bad 3 15062570484551909385 1 = true := by decide +kernel

theorem nd_45 : bad 3 15348549060889935881 1 = true := by decide +kernel

theorem nd_46 : bad 3 15636779437041647625 1 = true := by decide +kernel

theorem nd_47 : bad 3 15060318684738224139 0 = true := by decide +kernel

theorem nd_48 : bad 3 15060318684738224265 0 = true := by decide +kernel

theorem nd_49 : bad 3 15060318684738256905 0 = true := by decide +kernel

theorem nd_50 : bad 3 15060318685006659593 0 = true := by decide +kernel

theorem nd_51 : bad 3 15060318685275095049 0 = true := by decide +kernel

theorem nd_52 : bad 3 15060318686885707785 0 = true := by decide +kernel

theorem nd_42 : bad 4 15060318684738224137 1 = true :=
  bad_split 3 15060318684738224137 1 [(2, 15060318684738224141), (50, 15061444584645066761), (51, 15062570484551909385), (58, 15348549060889935881), (59, 15636779437041647625)] [(1, 15060318684738224139), (7, 15060318684738224265), (15, 15060318684738256905), (28, 15060318685006659593), (29, 15060318685275095049), (31, 15060318686885707785)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_20, nd_43, nd_44, nd_45, nd_46])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_47, nd_48, nd_49, nd_50, nd_51, nd_52])⟩)

theorem nd_53 : bad 4 15062570467372040201 1 = true := by decide +kernel

theorem nd_54 : bad 4 15636779419861778441 1 = true := by decide +kernel

theorem nd_55 : bad 4 15060318667558354955 0 = true := by decide +kernel

theorem nd_56 : bad 4 15060318667558355081 0 = true := by decide +kernel

theorem nd_57 : bad 4 15060318667558387721 0 = true := by decide +kernel

theorem nd_58 : bad 4 15060318667826790409 0 = true := by decide +kernel

theorem nd_59 : bad 4 15060318669705838601 0 = true := by decide +kernel

theorem nd_41 : bad 5 15060318667558354953 1 = true :=
  bad_split 4 15060318667558354953 1 [(2, 15060318667558354957), (34, 15060318684738224137), (51, 15062570467372040201), (59, 15636779419861778441)] [(1, 15060318667558354955), (7, 15060318667558355081), (15, 15060318667558387721), (28, 15060318667826790409), (31, 15060318669705838601)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_31, nd_42, nd_53, nd_54])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_55, nd_56, nd_57, nd_58, nd_59])⟩)

theorem nd_61 : bad 4 15063696332919144457 1 = true := by decide +kernel

theorem nd_62 : bad 4 15639031185315725321 1 = true := by decide +kernel

theorem nd_63 : bad 4 15062570433012301835 0 = true := by decide +kernel

theorem nd_64 : bad 4 15062570433012301961 0 = true := by decide +kernel

theorem nd_65 : bad 4 15062570433012305929 0 = true := by decide +kernel

theorem nd_66 : bad 4 15062570433012334601 0 = true := by decide +kernel

theorem nd_67 : bad 4 15062570435159785481 0 = true := by decide +kernel

theorem nd_60 : bad 5 15062570433012301833 1 = true :=
  bad_split 4 15062570433012301833 1 [(2, 15062570433012301837), (35, 15062570467372040201), (50, 15063696332919144457), (59, 15639031185315725321)] [(1, 15062570433012301835), (7, 15062570433012301961), (12, 15062570433012305929), (15, 15062570433012334601), (31, 15062570435159785481)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_33, nd_53, nd_61, nd_62])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_63, nd_64, nd_65, nd_66, nd_67])⟩)

theorem nd_69 : bad 4 15925009761653751817 1 = true := by decide +kernel

theorem nd_70 : bad 4 15636779385502040075 0 = true := by decide +kernel

theorem nd_71 : bad 4 15636779385502040089 0 = true := by decide +kernel

theorem nd_72 : bad 4 15636779385502040201 0 = true := by decide +kernel

theorem nd_73 : bad 4 15636779385502072841 0 = true := by decide +kernel

theorem nd_74 : bad 4 15636779387649523721 0 = true := by decide +kernel

theorem nd_68 : bad 5 15636779385502040073 1 = true :=
  bad_split 4 15636779385502040073 1 [(2, 15636779385502040077), (35, 15636779419861778441), (51, 15639031185315725321), (58, 15925009761653751817)] [(1, 15636779385502040075), (4, 15636779385502040089), (7, 15636779385502040201), (15, 15636779385502072841), (31, 15636779387649523721)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_35, nd_54, nd_62, nd_69])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_70, nd_71, nd_72, nd_73, nd_74])⟩)

theorem nd_76 : bad 4 15060318633198616729 0 = true := by decide +kernel

theorem nd_77 : bad 4 15060318633198616777 0 = true := by decide +kernel

theorem nd_78 : bad 4 15060319182954430601 0 = true := by decide +kernel

theorem nd_79 : bad 4 15096347430217580681 0 = true := by decide +kernel

theorem nd_75 : bad 5 15060318633198616713 0 = true :=
  bad_split 4 15060318633198616713 0 [(2, 15060318633198616717), (4, 15060318633198616729), (6, 15060318633198616777), (35, 15060318667558355081), (39, 15060319182954430601), (51, 15062570433012301961), (55, 15096347430217580681), (59, 15636779385502040201)] [] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_37, nd_76, nd_77, nd_56, nd_78, nd_64, nd_79, nd_72])
    (Or.inl rfl)

theorem nd_81 : bad 4 15060318633198649609 0 = true := by decide +kernel

theorem nd_82 : bad 4 15060318633198653449 0 = true := by decide +kernel

theorem nd_83 : bad 4 15060318633198665737 0 = true := by decide +kernel

theorem nd_84 : bad 4 15060459370687004681 0 = true := by decide +kernel

theorem nd_80 : bad 5 15060318633198649353 0 = true :=
  bad_split 4 15060318633198649353 0 [(2, 15060318633198649357), (8, 15060318633198649609), (12, 15060318633198653449), (14, 15060318633198665737), (35, 15060318667558387721), (47, 15060459370687004681), (51, 15062570433012334601), (59, 15636779385502072841)] [] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_38, nd_81, nd_82, nd_83, nd_57, nd_84, nd_66, nd_73])
    (Or.inl rfl)

theorem nd_86 : bad 4 15060318635346165769 0 = true := by decide +kernel

theorem nd_87 : bad 4 15060318635362877449 0 = true := by decide +kernel

theorem nd_88 : bad 4 15060318635614535689 0 = true := by decide +kernel

theorem nd_89 : bad 4 15060318636419842057 0 = true := by decide +kernel

theorem nd_85 : bad 5 15060318635346100233 0 = true :=
  bad_split 4 15060318635346100233 0 [(2, 15060318635346100237), (16, 15060318635346165769), (24, 15060318635362877449), (28, 15060318635614535689), (30, 15060318636419842057), (35, 15060318669705838601), (51, 15062570435159785481), (59, 15636779387649523721)] [] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_39, nd_86, nd_87, nd_88, nd_89, nd_59, nd_67, nd_74])
    (Or.inl rfl)

theorem nd_17 : bad 6 15060318633198616585 1 = true :=
  bad_split 5 15060318633198616585 1 [(2, 15060318633198616589), (35, 15060318667558354953), (51, 15062570433012301833), (59, 15636779385502040073)] [(1, 15060318633198616587), (7, 15060318633198616713), (15, 15060318633198649353), (31, 15060318635346100233)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_18, nd_41, nd_60, nd_68])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_5, nd_75, nd_80, nd_85])⟩)

theorem nd_92 : bad 4 15060318633198616785 1 = true := by decide +kernel

theorem nd_93 : bad 4 15060318701918093457 1 = true := by decide +kernel

theorem nd_94 : bad 4 15060319182954430609 1 = true := by decide +kernel

theorem nd_95 : bad 4 15064822232825987217 1 = true := by decide +kernel

theorem nd_96 : bad 4 15096347430217580689 1 = true := by decide +kernel

theorem nd_97 : bad 4 15060318633198616723 0 = true := by decide +kernel

theorem nd_98 : bad 4 15060318633198649489 0 = true := by decide +kernel

theorem nd_99 : bad 4 15060318635346100369 0 = true := by decide +kernel

theorem nd_100 : bad 4 15636779385502040209 0 = true := by decide +kernel

theorem nd_91 : bad 5 15060318633198616721 1 = true :=
  bad_split 4 15060318633198616721 1 [(6, 15060318633198616785), (36, 15060318701918093457), (39, 15060319182954430609), (52, 15064822232825987217), (55, 15096347430217580689)] [(1, 15060318633198616723), (3, 15060318633198616729), (15, 15060318633198649489), (31, 15060318635346100369), (59, 15636779385502040209)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_92, nd_93, nd_94, nd_95, nd_96])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_97, nd_76, nd_98, nd_99, nd_100])⟩)

theorem nd_102 : bad 4 15060318908076523713 1 = true := by decide +kernel

theorem nd_103 : bad 4 15060319182954430657 1 = true := by decide +kernel

theorem nd_104 : bad 4 15078333031708098753 1 = true := by decide +kernel

theorem nd_105 : bad 4 15096347430217580737 1 = true := by decide +kernel

theorem nd_106 : bad 4 15060318633198616771 0 = true := by decide +kernel

theorem nd_107 : bad 4 15060318633198649537 0 = true := by decide +kernel

theorem nd_108 : bad 4 15060318635346100417 0 = true := by decide +kernel

theorem nd_109 : bad 4 15204433821274472641 0 = true := by decide +kernel

theorem nd_101 : bad 5 15060318633198616769 1 = true :=
  bad_split 4 15060318633198616769 1 [(4, 15060318633198616785), (38, 15060318908076523713), (39, 15060319182954430657), (54, 15078333031708098753), (55, 15096347430217580737)] [(1, 15060318633198616771), (3, 15060318633198616777), (15, 15060318633198649537), (31, 15060318635346100417), (57, 15204433821274472641)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_92, nd_102, nd_103, nd_104, nd_105])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_106, nd_77, nd_107, nd_108, nd_109])⟩)

theorem nd_111 : bad 4 15060319251673907329 1 = true := by decide +kernel

theorem nd_112 : bad 4 15060319457832337537 1 = true := by decide +kernel

theorem nd_113 : bad 4 15096347979973394561 1 = true := by decide +kernel

theorem nd_114 : bad 4 15060319182954430595 0 = true := by decide +kernel

theorem nd_115 : bad 4 15060319182954463361 0 = true := by decide +kernel

theorem nd_116 : bad 4 15060319182971207809 0 = true := by decide +kernel

theorem nd_117 : bad 4 15060319185101914241 0 = true := by decide +kernel

theorem nd_110 : bad 5 15060319182954430593 1 = true :=
  bad_split 4 15060319182954430593 1 [(4, 15060319182954430609), (6, 15060319182954430657), (36, 15060319251673907329), (38, 15060319457832337537), (55, 15096347979973394561)] [(1, 15060319182954430595), (3, 15060319182954430601), (15, 15060319182954463361), (24, 15060319182971207809), (31, 15060319185101914241)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_94, nd_103, nd_111, nd_112, nd_113])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_114, nd_78, nd_115, nd_116, nd_117])⟩)

theorem nd_119 : bad 4 15100851029844951169 1 = true := by decide +kernel

theorem nd_120 : bad 4 15114361828727062657 1 = true := by decide +kernel

theorem nd_121 : bad 4 15096347430217580675 0 = true := by decide +kernel

theorem nd_122 : bad 4 15096347430217580929 0 = true := by decide +kernel

theorem nd_123 : bad 4 15096347430217613441 0 = true := by decide +kernel

theorem nd_124 : bad 4 15096347432365064321 0 = true := by decide +kernel

theorem nd_118 : bad 5 15096347430217580673 1 = true :=
  bad_split 4 15096347430217580673 1 [(4, 15096347430217580689), (6, 15096347430217580737), (39, 15096347979973394561), (52, 15100851029844951169), (54, 15114361828727062657)] [(1, 15096347430217580675), (3, 15096347430217580681), (8, 15096347430217580929), (15, 15096347430217613441), (31, 15096347432365064321)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_96, nd_105, nd_113, nd_119, nd_120])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_121, nd_79, nd_122, nd_123, nd_124])⟩)

theorem nd_126 : bad 4 15060318633198649729 0 = true := by decide +kernel

theorem nd_127 : bad 4 15060318633198653569 0 = true := by decide +kernel

theorem nd_128 : bad 4 15060318633198665857 0 = true := by decide +kernel

theorem nd_129 : bad 4 15060459370687004801 0 = true := by decide +kernel

theorem nd_125 : bad 5 15060318633198649473 0 = true :=
  bad_split 4 15060318633198649473 0 [(4, 15060318633198649489), (6, 15060318633198649537), (8, 15060318633198649729), (12, 15060318633198653569), (14, 15060318633198665857), (39, 15060319182954463361), (47, 15060459370687004801), (55, 15096347430217613441)] [] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_98, nd_107, nd_126, nd_127, nd_128, nd_115, nd_129, nd_123])
    (Or.inl rfl)

theorem nd_130 : bad 5 15060318635346100353 0 = true := by decide +kernel

theorem nd_90 : bad 6 15060318633198616705 1 = true :=
  bad_split 5 15060318633198616705 1 [(4, 15060318633198616721), (6, 15060318633198616769), (39, 15060319182954430593), (55, 15096347430217580673)] [(1, 15060318633198616707), (3, 15060318633198616713), (15, 15060318633198649473), (31, 15060318635346100353)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_91, nd_101, nd_110, nd_118])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_6, nd_75, nd_125, nd_130])⟩)

theorem nd_133 : bad 4 15060318633198653697 1 = true := by decide +kernel

theorem nd_134 : bad 4 15060318633198665985 1 = true := by decide +kernel

theorem nd_135 : bad 4 15060319732710277377 1 = true := by decide +kernel

theorem nd_136 : bad 4 15060459370687004929 1 = true := by decide +kernel

theorem nd_137 : bad 4 15060318635346133249 0 = true := by decide +kernel

theorem nd_138 : bad 4 15096347430217613569 0 = true := by decide +kernel

theorem nd_132 : bad 5 15060318633198649601 1 = true :=
  bad_split 4 15060318633198649601 1 [(12, 15060318633198653697), (14, 15060318633198665985), (40, 15060319732710277377), (47, 15060459370687004929)] [(1, 15060318633198649603), (3, 15060318633198649609), (7, 15060318633198649729), (31, 15060318635346133249), (55, 15096347430217613569)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_133, nd_134, nd_135, nd_136])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_8, nd_81, nd_126, nd_137, nd_138])⟩)

theorem nd_140 : bad 4 15060318633198669825 1 = true := by decide +kernel

theorem nd_141 : bad 4 15060336225384697857 1 = true := by decide +kernel

theorem nd_142 : bad 4 15060459370687008769 1 = true := by decide +kernel

theorem nd_143 : bad 4 15060318635346137089 0 = true := by decide +kernel

theorem nd_144 : bad 4 15062570433012338689 0 = true := by decide +kernel

theorem nd_139 : bad 5 15060318633198653441 1 = true :=
  bad_split 4 15060318633198653441 1 [(8, 15060318633198653697), (14, 15060318633198669825), (44, 15060336225384697857), (47, 15060459370687008769)] [(1, 15060318633198653443), (3, 15060318633198653449), (7, 15060318633198653569), (31, 15060318635346137089), (51, 15062570433012338689)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_133, nd_140, nd_141, nd_142])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_9, nd_82, nd_127, nd_143, nd_144])⟩)

theorem nd_147 : bad 3 15060389001942843649 1 = true := by decide +kernel

theorem nd_148 : bad 3 15060389001942847489 1 = true := by decide +kernel

theorem nd_149 : bad 3 15060390101454471169 1 = true := by decide +kernel

theorem nd_150 : bad 3 15060406594128887809 1 = true := by decide +kernel

theorem nd_151 : bad 3 15060529739431198721 1 = true := by decide +kernel

theorem nd_152 : bad 3 15060389001942843395 0 = true := by decide +kernel

theorem nd_153 : bad 3 15060389001942843401 0 = true := by decide +kernel

theorem nd_154 : bad 3 15060389001942843521 0 = true := by decide +kernel

theorem nd_155 : bad 3 15060389001942974465 0 = true := by decide +kernel

theorem nd_156 : bad 3 15060389004090327041 0 = true := by decide +kernel

theorem nd_157 : bad 3 15060951951896264705 0 = true := by decide +kernel

theorem nd_146 : bad 4 15060389001942843393 1 = true :=
  bad_split 3 15060389001942843393 1 [(8, 15060389001942843649), (12, 15060389001942847489), (40, 15060390101454471169), (44, 15060406594128887809), (47, 15060529739431198721)] [(1, 15060389001942843395), (3, 15060389001942843401), (7, 15060389001942843521), (17, 15060389001942974465), (31, 15060389004090327041), (49, 15060951951896264705)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_147, nd_148, nd_149, nd_150, nd_151])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_152, nd_153, nd_154, nd_155, nd_156, nd_157])⟩)

theorem nd_158 : bad 4 15060459370687021057 1 = true := by decide +kernel

theorem nd_159 : bad 4 15060318635346149377 0 = true := by decide +kernel

theorem nd_160 : bad 4 15060881583152087041 0 = true := by decide +kernel

theorem nd_145 : bad 5 15060318633198665729 1 = true :=
  bad_split 4 15060318633198665729 1 [(8, 15060318633198665985), (12, 15060318633198669825), (46, 15060389001942843393), (47, 15060459370687021057)] [(1, 15060318633198665731), (3, 15060318633198665737), (7, 15060318633198665857), (31, 15060318635346149377), (49, 15060881583152087041)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_134, nd_140, nd_146, nd_158])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_10, nd_83, nd_128, nd_159, nd_160])⟩)

theorem nd_162 : bad 4 15060460470198632449 1 = true := by decide +kernel

theorem nd_163 : bad 4 15060476962873049089 1 = true := by decide +kernel

theorem nd_165 : bad 3 15060529739431182593 1 = true := by decide +kernel

theorem nd_166 : bad 3 15060529739431186433 1 = true := by decide +kernel

theorem nd_167 : bad 3 15060530838942810113 1 = true := by decide +kernel

theorem nd_168 : bad 3 15060547331617226753 1 = true := by decide +kernel

theorem nd_169 : bad 3 15060529739431182339 0 = true := by decide +kernel

theorem nd_170 : bad 3 15060529739431182345 0 = true := by decide +kernel

theorem nd_171 : bad 3 15060529739431182465 0 = true := by decide +kernel

theorem nd_172 : bad 3 15060529739431247873 0 = true := by decide +kernel

theorem nd_173 : bad 3 15060529739431313409 0 = true := by decide +kernel

theorem nd_174 : bad 3 15060529741578665985 0 = true := by decide +kernel

theorem nd_164 : bad 4 15060529739431182337 1 = true :=
  bad_split 3 15060529739431182337 1 [(8, 15060529739431182593), (12, 15060529739431186433), (14, 15060529739431198721), (40, 15060530838942810113), (44, 15060547331617226753)] [(1, 15060529739431182339), (3, 15060529739431182345), (7, 15060529739431182465), (16, 15060529739431247873), (17, 15060529739431313409), (31, 15060529741578665985)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_165, nd_166, nd_151, nd_167, nd_168])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_169, nd_170, nd_171, nd_172, nd_173, nd_174])⟩)

theorem nd_175 : bad 4 15060459370687070209 0 = true := by decide +kernel

theorem nd_176 : bad 4 15060459372834488321 0 = true := by decide +kernel

theorem nd_161 : bad 5 15060459370687004673 1 = true :=
  bad_split 4 15060459370687004673 1 [(8, 15060459370687004929), (12, 15060459370687008769), (14, 15060459370687021057), (40, 15060460470198632449), (44, 15060476962873049089), (46, 15060529739431182337)] [(1, 15060459370687004675), (3, 15060459370687004681), (7, 15060459370687004801), (16, 15060459370687070209), (31, 15060459372834488321)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [nd_136, nd_142, nd_158, nd_162, nd_163, nd_164])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_12, nd_84, nd_129, nd_175, nd_176])⟩)

theorem nd_177 : bad 5 15060318635346132993 0 = true := by decide +kernel

theorem nd_131 : bad 6 15060318633198649345 1 = true :=
  bad_split 5 15060318633198649345 1 [(8, 15060318633198649601), (12, 15060318633198653441), (14, 15060318633198665729), (47, 15060459370687004673)] [(1, 15060318633198649347), (3, 15060318633198649353), (7, 15060318633198649473), (31, 15060318635346132993)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_132, nd_139, nd_145, nd_161])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_7, nd_80, nd_125, nd_177])⟩)

theorem nd_179 : bad 5 15060318635346165761 1 = true := by decide +kernel

theorem nd_180 : bad 5 15060318635362877441 1 = true := by decide +kernel

theorem nd_181 : bad 5 15060318635614535681 1 = true := by decide +kernel

theorem nd_182 : bad 5 15060318636419842049 1 = true := by decide +kernel

theorem nd_178 : bad 6 15060318635346100225 1 = true :=
  bad_split 5 15060318635346100225 1 [(16, 15060318635346165761), (24, 15060318635362877441), (28, 15060318635614535681), (30, 15060318636419842049)] [(1, 15060318635346100227), (3, 15060318635346100233), (7, 15060318635346100353), (15, 15060318635346132993)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_179, nd_180, nd_181, nd_182])
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [nd_16, nd_85, nd_130, nd_177])⟩)

theorem check : bad 7 (maskOf c0) 2 = true :=
  bad_split 6 (maskOf c0) 2 [] [(1, 15060318633198616579), (3, 15060318633198616585), (7, 15060318633198616705), (15, 15060318633198649345), (31, 15060318635346100225)] (by decide +kernel) (by decide +kernel)
    (fun p hp => by simp at hp)
    (Or.inr ⟨by decide +kernel, (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      exacts [nd_0, nd_17, nd_90, nd_131, nd_178])⟩)

theorem final (D : Circuit) (hF : PEqualNP.MetaComplexity.FanInTwo D)
    (hR : PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D) (hN : PEqualNP.NotBracket.notCount D ≤ 2)
    (hS : D.size ≤ 7)
    (hcov : ∀ m ∈ tgts, ∃ i < 7 + D.size, ∀ t : Fin 6, (D.wires (X t)).getD i false = m.testBit t.val) :
    False := by
  have hok : ∀ x ∈ D.gates, OpOk x ∧ x.inputs.length ≤ 2 := by
    intro x hx
    have := hF x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have hc0 : ∀ v ∈ c0, v < U := by decide
  obtain ⟨m, hm, hnm⟩ := sound D.gates c0 (maskOf c0) 7 2 (maskOf_spec c0) hc0 hok
    (fun j hj i hi => hR j hj i hi) hS hN check
  obtain ⟨i, hi, hw⟩ := hcov m hm
  apply hnm
  have hlen : i < (D.gates.foldl colStep c0).length := by
    rw [len_col]; simpa [c0, Circuit.size] using hi
  have hsem := sem D.gates X c0 (fun x hx => (hok x hx).1) X_len X_rel
  have hmU : m < U := (show ∀ m ∈ tgts, m < U by decide) m hm
  have hval : (D.gates.foldl colStep c0).getD i 0 = m := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 6
    · have := hw ⟨j, hj⟩
      rw [← this]
      exact (hsem ⟨j, hj⟩ i).symm
    · have hb := bound_col D.gates c0 (fun x hx => (hok x hx).1) hc0 ((D.gates.foldl colStep c0).getD i 0)
        (by rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen)
      have hp : U ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by unfold TT; omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  rw [← hval, List.getD_eq_getElem _ _ hlen]
  exact List.getElem_mem hlen

end PEqualNP.Outside.L_meta_60379_aux

theorem PEqualNP.Outside.L_meta_60379 :
    (¬ (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
       PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
       PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
       ∀ t : Fin 6,
         let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
         let w := D.wires xs
         w.getD p.val false = (10 : Nat).testBit t.val ∧
         w.getD q.val false = (34 : Nat).testBit t.val ∧
         w.getD r.val false = (46 : Nat).testBit t.val)) := by
  rintro ⟨D, p, q, r, hF, hR, hN0, hS0, hall⟩
  have hN : PEqualNP.NotBracket.notCount D ≤ 2 := by omega
  have hS : D.size ≤ 7 := by omega
  apply PEqualNP.Outside.L_meta_60379_aux.final D hF hR hN hS
  intro m hm
  simp only [PEqualNP.Outside.L_meta_60379_aux.tgts, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨p.val, p.isLt, fun t => (hall t).1⟩
  · exact ⟨q.val, q.isLt, fun t => (hall t).2.1⟩
  · exact ⟨r.val, r.isLt, fun t => (hall t).2.2⟩
