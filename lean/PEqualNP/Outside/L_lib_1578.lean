import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1578

open PEqualNP.CircuitLowerBounds

def inp {n : ℕ} (x : Fin n → Bool) : List Bool := List.ofFn x ++ [false, true]

def wr (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

def val {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) : Bool :=
  (wr gs (inp x)).getD i false

def F2 (gs : List Gate) : Prop :=
  ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

def RB (n : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < n + 2 + j

def binCost : Gate → ℕ
  | ⟨GateOp.and, [_, _]⟩ => 1
  | ⟨GateOp.or, [_, _]⟩ => 1
  | _ => 0

def M2 (gs : List Gate) : Prop :=
  ∀ g ∈ gs, ∃ a b, g = ⟨GateOp.and, [a, b]⟩ ∨ g = ⟨GateOp.or, [a, b]⟩

def isAnd : Gate → Bool
  | ⟨GateOp.and, _⟩ => true
  | _ => false

def isOr : Gate → Bool
  | ⟨GateOp.or, _⟩ => true
  | _ => false

def TermW (n : ℕ) (gs : List Gate) (w : ℕ) : Prop :=
  ∃ A : Finset (Fin n), ∀ x : Fin n → Bool, (val gs x w = true ↔ ∀ i ∈ A, x i = true)

def QQ (n : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, isAnd (gs.getD j ⟨GateOp.or, []⟩) = true → TermW n gs (n + 2 + j)

lemma wr_length (gs : List Gate) (w : List Bool) : (wr gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wr]
  | cons g gs ih =>
    have := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    simp only [wr, List.foldl_cons] at this ⊢
    rw [this]
    simp
    omega

lemma wr_append (gs : List Gate) (g : Gate) (w : List Bool) :
    wr (gs ++ [g]) w = wr gs w ++ [g.op.eval (g.inputs.map fun i => (wr gs w).getD i false)] := by
  simp [wr, List.foldl_append]

lemma inp_length {n : ℕ} (x : Fin n → Bool) : (inp x).length = n + 2 := by
  simp [inp]

lemma val_append_lt {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) (i : ℕ)
    (hi : i < n + 2 + gs.length) : val (gs ++ [g]) x i = val gs x i := by
  unfold val
  rw [wr_append]
  have : i < (wr gs (inp x)).length := by rw [wr_length, inp_length]; exact hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]

lemma val_append_eq {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) :
    val (gs ++ [g]) x (n + 2 + gs.length) = g.op.eval (g.inputs.map (val gs x)) := by
  unfold val
  rw [wr_append]
  have : (wr gs (inp x)).length = n + 2 + gs.length := by rw [wr_length, inp_length]
  simp [List.getD_eq_getElem?_getD, ← this]

lemma val_ge {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ)
    (hi : n + 2 + gs.length ≤ i) : val gs x i = false := by
  unfold val
  have : (wr gs (inp x)).length ≤ i := by rw [wr_length, inp_length]; exact hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

lemma val_nil_lt {n : ℕ} (x : Fin n → Bool) (i : Fin n) : val [] x i.val = x i := by
  simp [val, wr, inp, List.getD_eq_getElem?_getD, List.getElem?_append_left]

lemma val_nil_n {n : ℕ} (x : Fin n → Bool) : val [] x n = false := by
  simp [val, wr, inp, List.getD_eq_getElem?_getD]

lemma val_nil_n1 {n : ℕ} (x : Fin n → Bool) : val [] x (n + 1) = true := by
  simp [val, wr, inp, List.getD_eq_getElem?_getD]

lemma RB_append {n : ℕ} {gs : List Gate} {g : Gate} (h : RB n (gs ++ [g])) :
    RB n gs ∧ ∀ i ∈ g.inputs, i < n + 2 + gs.length := by
  constructor
  · intro j hj i hi
    have := h j (by simp; omega) i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] at this hi ⊢
    exact this hi
  · intro i hi
    have := h gs.length (by simp) i
    simp only [List.getD_eq_getElem?_getD] at this
    simp at this
    exact this hi

lemma RB_snoc {n : ℕ} {gs : List Gate} {g : Gate} (h : RB n gs)
    (hg : ∀ i ∈ g.inputs, i < n + 2 + gs.length) : RB n (gs ++ [g]) := by
  intro j hj i hi
  simp at hj
  rcases Nat.lt_or_eq_of_le hj with hj' | rfl
  · have := h j hj' i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj'] at this hi ⊢
    exact this hi
  · simp only [List.getD_eq_getElem?_getD] at hi
    simp at hi
    exact hg i hi

lemma F2_append {gs : List Gate} {g : Gate} (h : F2 (gs ++ [g])) :
    F2 gs ∧ (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 :=
  ⟨fun g' hg' => h g' (by simp [hg']), h g (by simp)⟩

lemma M2_append {gs : List Gate} {g : Gate} (h : M2 (gs ++ [g])) :
    M2 gs ∧ ∃ a b, g = ⟨GateOp.and, [a, b]⟩ ∨ g = ⟨GateOp.or, [a, b]⟩ :=
  ⟨fun g' hg' => h g' (by simp [hg']), h g (by simp)⟩

def ha_P (e : (ℕ → Bool) → Bool) (ins : List ℕ) (c : ℕ) (u1 u0 : ℕ → Bool)
    (T : Finset Bool) : Prop :=
  ∃ K : Finset (ℕ × Bool), (∀ k ∈ K, k.1 ∈ ins) ∧ K.card ≤ T.card + c ∧
    ∀ ub, (ub = u1 ∨ ub = u0) → e ub ∈ T →
      ∀ u : ℕ → Bool, (∀ k ∈ K, ub k.1 = k.2 → u k.1 = k.2) → e u = e ub

lemma ha_const (e : (ℕ → Bool) → Bool) (he : ∀ u v, e u = e v) (ins : List ℕ) (c : ℕ)
    (u1 u0 : ℕ → Bool) (T : Finset Bool) : ha_P e ins c u1 u0 T := by
  refine ⟨∅, by simp, by simp, ?_⟩
  intro ub _ _ u _
  exact he u ub

lemma ha_un (e : (ℕ → Bool) → Bool) (a : ℕ) (r : Bool) (he : ∀ u, e u = xor (u a) r)
    (ins : List ℕ) (ha : a ∈ ins) (c : ℕ) (u1 u0 : ℕ → Bool) (T : Finset Bool) :
    ha_P e ins c u1 u0 T := by
  classical
  refine ⟨T.image (fun s => (a, xor s r)), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    exact ha
  · exact le_trans Finset.card_image_le (Nat.le_add_right _ _)
  · intro ub _ hT u H
    have hk : (a, ub a) ∈ T.image (fun s => (a, xor s r)) := by
      refine Finset.mem_image.mpr ⟨e ub, hT, ?_⟩
      rw [he ub]
      simp
    have := H (a, ub a) hk rfl
    simp only at this
    rw [he u, he ub, this]

lemma ha_bin (e : (ℕ → Bool) → Bool) (a b : ℕ) (s : Bool)
    (he : ∀ u, e u = s ↔ (u a = s ∧ u b = s))
    (ins : List ℕ) (ha : a ∈ ins) (hb : b ∈ ins) (u1 u0 : ℕ → Bool) (T : Finset Bool) :
    ha_P e ins 1 u1 u0 T := by
  classical
  let wi : (ℕ → Bool) → ℕ := fun ub => if ub a = s then b else a
  have hwi : ∀ ub, e ub ≠ s → ub (wi ub) = !s := by
    intro ub h
    have h' := fun hh => h ((he ub).mpr hh)
    by_cases h1 : ub a = s
    · have h2 : ub b ≠ s := fun h2 => h' ⟨h1, h2⟩
      simp only [wi, h1, ite_true]
      cases hx : ub b <;> cases s <;> simp_all
    · simp only [wi, h1, ite_false]
      cases hx : ub a <;> cases s <;> simp_all
  have hwi2 : ∀ ub (u : ℕ → Bool), u (wi ub) = (!s) → e u ≠ s := by
    intro ub u h hh
    obtain ⟨h1, h2⟩ := (he u).mp hh
    by_cases h3 : ub a = s
    · simp only [wi, h3, ite_true] at h
      rw [h2] at h
      cases s <;> simp at h
    · simp only [wi, h3, ite_false] at h
      rw [h1] at h
      cases s <;> simp at h
  have hwim : ∀ ub, wi ub ∈ ins := by
    intro ub
    by_cases h3 : ub a = s
    · simp only [wi, h3, ite_true]
      exact hb
    · simp only [wi, h3, ite_false]
      exact ha
  let A : Finset (ℕ × Bool) := if s ∈ T ∧ (e u1 = s ∨ e u0 = s) then {(a, s), (b, s)} else ∅
  let B1 : Finset (ℕ × Bool) := if (!s) ∈ T ∧ e u1 ≠ s then {(wi u1, !s)} else ∅
  let B0 : Finset (ℕ × Bool) := if (!s) ∈ T ∧ e u0 ≠ s then {(wi u0, !s)} else ∅
  have hA : A.card ≤ if s ∈ T ∧ (e u1 = s ∨ e u0 = s) then 2 else 0 := by
    simp only [A]
    split_ifs
    · exact Finset.card_le_two
    · simp
  have hB1 : B1.card ≤ if (!s) ∈ T ∧ e u1 ≠ s then 1 else 0 := by
    simp only [B1]
    split_ifs <;> simp
  have hB0 : B0.card ≤ if (!s) ∈ T ∧ e u0 ≠ s then 1 else 0 := by
    simp only [B0]
    split_ifs <;> simp
  have hT1 : s ∈ T → 1 ≤ T.card := fun h => Finset.card_pos.mpr ⟨s, h⟩
  have hT1' : (!s) ∈ T → 1 ≤ T.card := fun h => Finset.card_pos.mpr ⟨_, h⟩
  have hT2 : s ∈ T → (!s) ∈ T → 2 ≤ T.card := by
    intro h1 h2
    have hsub : ({s, !s} : Finset Bool) ⊆ T := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h1
      · exact h2
    have hc : ({s, !s} : Finset Bool).card = 2 := by
      cases s <;> rfl
    have := Finset.card_le_card hsub
    omega
  refine ⟨A ∪ B1 ∪ B0, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_union] at hk
    rcases hk with (hk | hk) | hk
    · simp only [A] at hk
      split_ifs at hk
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact ha
        · exact hb
      · simp at hk
    · simp only [B1] at hk
      split_ifs at hk
      · rw [Finset.mem_singleton.mp hk]
        exact hwim u1
      · simp at hk
    · simp only [B0] at hk
      split_ifs at hk
      · rw [Finset.mem_singleton.mp hk]
        exact hwim u0
      · simp at hk
  · have h1 : (A ∪ B1 ∪ B0).card ≤ A.card + B1.card + B0.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    by_cases hs : s ∈ T <;> by_cases hn : (!s) ∈ T <;> by_cases h3 : e u1 = s <;>
      by_cases h4 : e u0 = s <;>
      simp only [hs, hn, h3, h4, and_true, and_false, or_true, or_false,
        ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
        at hA hB1 hB0 <;>
      first
        | omega
        | (have := hT1 hs; omega)
        | (have := hT1' hn; omega)
        | (have := hT2 hs hn; omega)
  · intro ub hub hT u H
    by_cases h : e ub = s
    · have hcond : s ∈ T ∧ (e u1 = s ∨ e u0 = s) := by
        refine ⟨h ▸ hT, ?_⟩
        rcases hub with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h
      have hmem : ∀ k, k = (a, s) ∨ k = (b, s) → k ∈ A ∪ B1 ∪ B0 := by
        intro k hk
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        rw [show A = {(a, s), (b, s)} from ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hk
      obtain ⟨h1, h2⟩ := (he ub).mp h
      have e1 := H (a, s) (hmem _ (Or.inl rfl)) h1
      have e2 := H (b, s) (hmem _ (Or.inr rfl)) h2
      rw [h]
      exact (he u).mpr ⟨e1, e2⟩
    · have hval : e ub = !s := by
        cases hx : e ub <;> cases s <;> simp_all
      have hmem : (wi ub, !s) ∈ A ∪ B1 ∪ B0 := by
        rcases hub with rfl | rfl
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          have hc : (!s) ∈ T ∧ e ub ≠ s := ⟨hval ▸ hT, h⟩
          rw [show B1 = {(wi ub, !s)} from ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact Finset.mem_singleton_self _
        · apply Finset.mem_union_right
          have hc : (!s) ∈ T ∧ e ub ≠ s := ⟨hval ▸ hT, h⟩
          rw [show B0 = {(wi ub, !s)} from ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact Finset.mem_singleton_self _
      have e1 := H _ hmem (hwi ub h)
      have e2 := hwi2 ub u e1
      rw [hval]
      cases hx : e u <;> cases s <;> simp_all

lemma ha_gate (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : g.inputs.length ≤ 2) (u1 u0 : ℕ → Bool) (T : Finset Bool) :
    ha_P (fun u => g.op.eval (g.inputs.map u)) g.inputs (binCost g) u1 u0 T := by
  obtain ⟨op, ins⟩ := g
  simp only at hop hlen ⊢
  rcases hop with rfl | rfl | rfl
  · match ins, hlen with
    | [], _ => exact ha_const _ (fun u v => rfl) _ _ _ _ _
    | [a], _ =>
      exact ha_un _ a false (fun u => by simp [GateOp.eval]) _ (by simp) _ _ _ _
    | [a, b], _ =>
      exact ha_bin _ a b true (fun u => by simp [GateOp.eval]) _ (by simp) (by simp) _ _ _
    | _ :: _ :: _ :: _, h => simp at h
  · match ins, hlen with
    | [], _ => exact ha_const _ (fun u v => rfl) _ _ _ _ _
    | [a], _ =>
      exact ha_un _ a false (fun u => by simp [GateOp.eval]) _ (by simp) _ _ _ _
    | [a, b], _ =>
      exact ha_bin _ a b false (fun u => by simp [GateOp.eval]) _ (by simp) (by simp) _ _ _
    | _ :: _ :: _ :: _, h => simp at h
  · match ins, hlen with
    | [], _ => exact ha_const _ (fun u v => rfl) _ _ _ _ _
    | a :: l, _ =>
      exact ha_un _ a true (fun u => by simp [GateOp.eval]) _ (by simp) _ _ _ _

lemma sgn_main (n : ℕ) (gs : List Gate) (hF : F2 gs) (hR : RB n gs) :
    ∀ D : Finset (ℕ × Bool), (∀ d ∈ D, d.1 < n + 2 + gs.length) →
    ∃ L : Finset (Fin n × Bool), L.card ≤ D.card + (gs.map binCost).sum ∧
      ∀ (b : Bool) (x : Fin n → Bool), (∀ i, (i, b) ∈ L → x i = b) →
        ∀ d ∈ D, val gs (fun _ : Fin n => b) d.1 = d.2 → val gs x d.1 = d.2 := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro D hD
    refine ⟨Finset.univ.filter (fun p : Fin n × Bool => (p.1.val, p.2) ∈ D), ?_, ?_⟩
    · apply le_trans _ (Nat.le_add_right _ _)
      apply Finset.card_le_card_of_injOn (fun p : Fin n × Bool => (p.1.val, p.2))
      · intro p hp
        exact (Finset.mem_filter.mp hp).2
      · rintro ⟨i, s⟩ _ ⟨j, t⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) h.2
    · rintro b x hx ⟨w, s⟩ hd hv
      have hw := hD _ hd
      simp only [List.length_nil] at hw hv ⊢
      by_cases h : w < n
      · have e1 := val_nil_lt x ⟨w, h⟩
        have e2 := val_nil_lt (fun _ : Fin n => b) ⟨w, h⟩
        simp only at e1 e2
        rw [e2] at hv
        rw [e1, ← hv]
        apply hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only
        rw [hv]
        exact hd
      · have h2 : w = n ∨ w = n + 1 := by omega
        rcases h2 with rfl | rfl
        · rw [val_nil_n] at hv ⊢
          exact hv
        · rw [val_nil_n1] at hv ⊢
          exact hv
  | append_singleton gs g ih =>
    obtain ⟨hF', hop, hlen⟩ := F2_append hF
    obtain ⟨hR', hin⟩ := RB_append hR
    intro D hD
    obtain ⟨K, hK1, hK2, hK3⟩ := ha_gate g hop hlen (val gs (fun _ : Fin n => true))
      (val gs (fun _ : Fin n => false))
      ((D.filter (fun d => d.1 = n + 2 + gs.length)).image Prod.snd)
    obtain ⟨L, hL, hsem⟩ := ih hF' hR' (D.filter (fun d => ¬ d.1 = n + 2 + gs.length) ∪ K) (by
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · have h1 := hD d (Finset.mem_filter.mp hd).1
        have h2 := (Finset.mem_filter.mp hd).2
        simp only [List.length_append, List.length_singleton] at h1
        omega
      · exact hin _ (hK1 d hd))
    refine ⟨L, ?_, ?_⟩
    · have h1 := Finset.card_union_le (D.filter (fun d => ¬ d.1 = n + 2 + gs.length)) K
      have h2 := Finset.card_filter_add_card_filter_not (s := D)
        (fun d => d.1 = n + 2 + gs.length)
      have h3 : ((D.filter (fun d => d.1 = n + 2 + gs.length)).image Prod.snd).card ≤
          (D.filter (fun d => d.1 = n + 2 + gs.length)).card := Finset.card_image_le
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
    · intro b x hx d hd hv
      by_cases h : d.1 = n + 2 + gs.length
      · rw [h, val_append_eq] at hv ⊢
        have hub : val gs (fun _ : Fin n => b) = val gs (fun _ : Fin n => true) ∨
            val gs (fun _ : Fin n => b) = val gs (fun _ : Fin n => false) := by
          cases b
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hT : g.op.eval (g.inputs.map (val gs (fun _ : Fin n => b))) ∈
            (D.filter (fun d => d.1 = n + 2 + gs.length)).image Prod.snd := by
          rw [hv]
          exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, h⟩, rfl⟩
        have := hK3 _ hub hT (val gs x) (fun k hk =>
          hsem b x hx k (Finset.mem_union_right _ hk))
        simp only at this
        rw [this]
        exact hv
      · have h1 := hD d hd
        simp only [List.length_append, List.length_singleton] at h1
        have h2 : d.1 < n + 2 + gs.length := by omega
        rw [val_append_lt _ _ _ _ h2] at hv ⊢
        exact hsem b x hx d (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h⟩)) hv

lemma mono_val (n : ℕ) (gs : List Gate) (hM : M2 gs) (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) (w : ℕ) :
    val gs x w = true → val gs y w = true := by
  induction gs using List.reverseRecOn generalizing w with
  | nil =>
    intro h
    rcases lt_or_ge w n with hw | hw
    · have h1 := val_nil_lt x ⟨w, hw⟩
      have h2 := val_nil_lt y ⟨w, hw⟩
      simp only at h1 h2
      rw [h2]
      rw [h1] at h
      exact hxy _ h
    · rcases eq_or_lt_of_le hw with rfl | hw1
      · rw [val_nil_n] at h
        simp at h
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hw1) with rfl | hw2
        · exact val_nil_n1 y
        · rw [val_ge [] x w (by simp; omega)] at h
          simp at h
  | append_singleton gs g ih =>
    obtain ⟨hM', a, b, hg⟩ := M2_append hM
    intro h
    rcases lt_trichotomy w (n + 2 + gs.length) with hw | rfl | hw
    · rw [val_append_lt _ _ _ _ hw] at h ⊢
      exact ih hM' w h
    · rw [val_append_eq] at h ⊢
      rcases hg with rfl | rfl
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, id] at h ⊢
        exact ⟨ih hM' a h.1, ih hM' b h.2⟩
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true, id] at h ⊢
        exact h.imp (ih hM' a) (ih hM' b)
    · rw [val_ge _ x w (by simp; omega)] at h
      simp at h

lemma hd_and {n : ℕ} (gs : List Gate) (a b : ℕ) (x : Fin n → Bool) :
    val (gs ++ [⟨GateOp.and, [a, b]⟩]) x (n + 2 + gs.length) = (val gs x a && val gs x b) := by
  rw [val_append_eq]
  simp [GateOp.eval]

lemma hd_or {n : ℕ} (gs : List Gate) (a b : ℕ) (x : Fin n → Bool) :
    val (gs ++ [⟨GateOp.or, [a, b]⟩]) x (n + 2 + gs.length) = (val gs x a || val gs x b) := by
  rw [val_append_eq]
  simp [GateOp.eval]

lemma hd_kids {n : ℕ} {gs : List Gate} {g : Gate} {a b : ℕ}
    (hin : ∀ i ∈ g.inputs, i < n + 2 + gs.length)
    (hg : g = ⟨GateOp.and, [a, b]⟩ ∨ g = ⟨GateOp.or, [a, b]⟩) :
    a < n + 2 + gs.length ∧ b < n + 2 + gs.length := by
  rcases hg with rfl | rfl
  · exact ⟨hin a (by simp), hin b (by simp)⟩
  · exact ⟨hin a (by simp), hin b (by simp)⟩

lemma neg_main (n : ℕ) (gs : List Gate) (hM : M2 gs) (hR : RB n gs) :
    ∀ N : Finset ℕ, (∀ q ∈ N, q < n + 2 + gs.length) →
    ∃ B : Finset (Fin n), B.card ≤ N.card + gs.countP isOr ∧
      ∀ q ∈ N, val gs (fun _ : Fin n => false) q = false →
        ∀ x : Fin n → Bool, (∀ i ∈ B, x i = false) → val gs x q = false := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro N hN
    refine ⟨Finset.univ.filter (fun i : Fin n => i.val ∈ N), ?_, ?_⟩
    · simp only [List.countP_nil, Nat.add_zero]
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      apply Finset.card_le_card
      intro q hq
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      exact hi
    · intro q hq h0 x hx
      rcases lt_or_ge q n with hw | hw
      · have h1 := val_nil_lt x ⟨q, hw⟩
        simp only at h1
        rw [h1]
        exact hx _ (by simp [hq])
      · have h2 := hN q hq
        simp only [List.length_nil] at h2
        have h3 : q = n ∨ q = n + 1 := by omega
        rcases h3 with rfl | rfl
        · exact val_nil_n x
        · rw [val_nil_n1] at h0
          simp at h0
  | append_singleton gs g ih =>
    obtain ⟨hM', a, b, hg⟩ := M2_append hM
    obtain ⟨hR', hin⟩ := RB_append hR
    have ih := ih hM' hR'
    obtain ⟨ha, hb⟩ := hd_kids hin hg
    intro N hN
    have hN' : ∀ q ∈ N, q ≠ n + 2 + gs.length → q < n + 2 + gs.length := by
      intro q hq hne
      have := hN q hq
      simp only [List.length_append, List.length_singleton] at this
      omega
    by_cases hw : (n + 2 + gs.length) ∈ N
    swap
    · obtain ⟨B, hB, hs⟩ := ih N (fun q hq => hN' q hq (by
        rintro rfl
        exact hw hq))
      refine ⟨B, by rw [List.countP_append]; omega, ?_⟩
      intro q hq h0 x hx
      have hq' : q < n + 2 + gs.length := hN' q hq (by
        rintro rfl
        exact hw hq)
      rw [val_append_lt _ _ _ _ hq'] at h0 ⊢
      exact hs q hq h0 x hx
    · have hpos : 0 < N.card := Finset.card_pos.mpr ⟨_, hw⟩
      have her : (N.erase (n + 2 + gs.length)).card = N.card - 1 := Finset.card_erase_of_mem hw
      rcases hg with rfl | rfl
      · obtain ⟨a', ha', hch⟩ : ∃ a', a' < n + 2 + gs.length ∧
            ((val gs (fun _ : Fin n => false) a && val gs (fun _ : Fin n => false) b) = false →
              val gs (fun _ : Fin n => false) a' = false ∧ ∀ x : Fin n → Bool,
                val gs x a' = false → (val gs x a && val gs x b) = false) := by
          by_cases hz : val gs (fun _ : Fin n => false) a = false
          · exact ⟨a, ha, fun _ => ⟨hz, fun x hx => by simp [hx]⟩⟩
          · refine ⟨b, hb, fun h => ⟨?_, fun x hx => by simp [hx]⟩⟩
            simp only [Bool.not_eq_false] at hz
            simpa [hz] using h
        obtain ⟨B, hB, hs⟩ := ih (insert a' (N.erase (n + 2 + gs.length))) (by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact ha'
          · exact hN' q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        have hci := Finset.card_insert_le a' (N.erase (n + 2 + gs.length))
        refine ⟨B, ?_, ?_⟩
        · rw [List.countP_append]
          omega
        · intro q hq h0 x hx
          by_cases hqw : q = n + 2 + gs.length
          · subst hqw
            rw [hd_and] at h0 ⊢
            obtain ⟨h1, h2⟩ := hch h0
            exact h2 x (hs a' (Finset.mem_insert_self _ _) h1 x hx)
          · have hq' := hN' q hq hqw
            rw [val_append_lt _ _ _ _ hq'] at h0 ⊢
            exact hs q (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqw, hq⟩)) h0 x hx
      · obtain ⟨B, hB, hs⟩ := ih (insert a (insert b (N.erase (n + 2 + gs.length)))) (by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact ha
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact hb
            · exact hN' q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        have hci := Finset.card_insert_le a (insert b (N.erase (n + 2 + gs.length)))
        have hci2 := Finset.card_insert_le b (N.erase (n + 2 + gs.length))
        have hcnt : List.countP isOr [(⟨GateOp.or, [a, b]⟩ : Gate)] = 1 := by
          simp [isOr]
        refine ⟨B, ?_, ?_⟩
        · rw [List.countP_append, hcnt]
          omega
        · intro q hq h0 x hx
          by_cases hqw : q = n + 2 + gs.length
          · subst hqw
            rw [hd_or] at h0 ⊢
            rw [Bool.or_eq_false_iff] at h0 ⊢
            exact ⟨hs a (Finset.mem_insert_self _ _) h0.1 x hx,
              hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h0.2 x hx⟩
          · have hq' := hN' q hq hqw
            rw [val_append_lt _ _ _ _ hq'] at h0 ⊢
            exact hs q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hqw, hq⟩))) h0 x hx

def hb_S (n : ℕ) (gs : List Gate) (P : Finset ℕ) (α : ℕ → Finset (Fin n)) : Prop :=
  (∀ p ∈ P, val gs (fun _ : Fin n => true) p = true →
    ∀ x : Fin n → Bool, (∀ i ∈ α p, x i = true) → val gs x p = true) ∧
  (P.biUnion α).card ≤ P.card + gs.countP isAnd ∧
  ((P.biUnion α).card = P.card + gs.countP isAnd →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (α p) (α q)) ∧
    (∀ p ∈ P, val gs (fun _ : Fin n => true) p = true) ∧
    ((∀ p ∈ P, ∀ x : Fin n → Bool, val gs x p = true → ∀ i ∈ α p, x i = true) →
      QQ n gs))

lemma hb_qq_snoc (n : ℕ) (gs : List Gate) (g : Gate) (hQ : QQ n gs)
    (hT : isAnd g = true → TermW n (gs ++ [g]) (n + 2 + gs.length)) : QQ n (gs ++ [g]) := by
  intro j hj hA
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj'] at hA
    obtain ⟨A, hA'⟩ := hQ j hj' (by simpa only [List.getD_eq_getElem?_getD] using hA)
    exact ⟨A, fun x => by rw [val_append_lt gs g x _ (by omega)]; exact hA' x⟩
  · simp only [List.getD_eq_getElem?_getD] at hA
    simp at hA
    exact hT hA

lemma hb_count_ge (gs : List Gate) (g : Gate) :
    gs.countP isAnd ≤ (gs ++ [g]).countP isAnd := by
  simp [List.countP_append]

lemma hb_count_and (gs : List Gate) (g : Gate) (h : isAnd g = true) :
    (gs ++ [g]).countP isAnd = gs.countP isAnd + 1 := by
  simp [List.countP_append, h]

lemma hb_count_or (gs : List Gate) (g : Gate) (h : isAnd g = false) :
    (gs ++ [g]).countP isAnd = gs.countP isAnd := by
  simp [List.countP_append, h]

lemma hb_union_update (n : ℕ) (P : Finset ℕ) (w : ℕ) (hw : w ∈ P) (α : ℕ → Finset (Fin n))
    (B : Finset (Fin n)) :
    P.biUnion (Function.update α w B) = B ∪ (P.erase w).biUnion α := by
  conv_lhs => rw [← Finset.insert_erase hw]
  rw [Finset.biUnion_insert, Function.update_self]
  congr 1
  exact Finset.biUnion_congr rfl
    (fun p hp => Function.update_of_ne (Finset.ne_of_mem_erase hp) _ _)

lemma hb_case1 (n : ℕ) (gs : List Gate) (g : Gate) (a b : ℕ)
    (hg : g = ⟨GateOp.and, [a, b]⟩ ∨ g = ⟨GateOp.or, [a, b]⟩) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p < n + 2 + gs.length) (α : ℕ → Finset (Fin n)) (h : hb_S n gs P α) :
    hb_S n (gs ++ [g]) P α := by
  obtain ⟨h1, h2, h3⟩ := h
  have hge := hb_count_ge gs g
  refine ⟨?_, by omega, ?_⟩
  · intro p hp hv x hx
    rw [val_append_lt gs g _ p (hP p hp)] at hv ⊢
    exact h1 p hp hv x hx
  · intro heq
    rcases hg with rfl | rfl
    · have := hb_count_and gs ⟨GateOp.and, [a, b]⟩ rfl
      omega
    · have hc := hb_count_or gs ⟨GateOp.or, [a, b]⟩ rfl
      obtain ⟨d, t, q⟩ := h3 (by omega)
      refine ⟨d, ?_, ?_⟩
      · intro p hp
        rw [val_append_lt gs _ _ p (hP p hp)]
        exact t p hp
      · intro K
        apply hb_qq_snoc
        · apply q
          intro p hp x hv
          exact K p hp x (by rw [val_append_lt gs _ _ p (hP p hp)]; exact hv)
        · intro hA
          simp [isAnd] at hA

lemma hb_case2 (n : ℕ) (gs : List Gate) (g : Gate) (P : Finset ℕ)
    (hw : n + 2 + gs.length ∈ P) (hP : ∀ p ∈ P, p ≤ n + 2 + gs.length)
    (hf : val (gs ++ [g]) (fun _ : Fin n => true) (n + 2 + gs.length) = false)
    (α : ℕ → Finset (Fin n)) (h : hb_S n gs (P.erase (n + 2 + gs.length)) α) :
    hb_S n (gs ++ [g]) P (Function.update α (n + 2 + gs.length) ∅) := by
  obtain ⟨h1, h2, _⟩ := h
  have hU := hb_union_update n P _ hw α ∅
  rw [Finset.empty_union] at hU
  have hc := Finset.card_erase_add_one hw
  have hge := hb_count_ge gs g
  refine ⟨?_, by rw [hU]; omega, fun heq => by rw [hU] at heq; omega⟩
  intro p hp hv x hx
  by_cases hpw : p = n + 2 + gs.length
  · subst hpw
    rw [hf] at hv
    exact absurd hv (by simp)
  · have hlt : p < n + 2 + gs.length := lt_of_le_of_ne (hP p hp) hpw
    rw [val_append_lt gs g _ p hlt] at hv ⊢
    rw [Function.update_of_ne hpw] at hx
    exact h1 p (Finset.mem_erase.mpr ⟨hpw, hp⟩) hv x hx

lemma hb_case3 (n : ℕ) (gs : List Gate) (g : Gate) (P : Finset ℕ) (c : ℕ)
    (hw : n + 2 + gs.length ∈ P) (hP : ∀ p ∈ P, p ≤ n + 2 + gs.length)
    (hor : isAnd g = false)
    (hT : val gs (fun _ : Fin n => true) c = true)
    (himp : ∀ x : Fin n → Bool, val gs x c = true →
      val (gs ++ [g]) x (n + 2 + gs.length) = true)
    (α : ℕ → Finset (Fin n))
    (h : hb_S n gs (insert c (P.erase (n + 2 + gs.length))) α) :
    hb_S n (gs ++ [g]) P (Function.update α (n + 2 + gs.length) (α c)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hU : P.biUnion (Function.update α (n + 2 + gs.length) (α c)) =
      (insert c (P.erase (n + 2 + gs.length))).biUnion α := by
    rw [hb_union_update n P _ hw, Finset.biUnion_insert]
  have hc := Finset.card_erase_add_one hw
  have hi := Finset.card_insert_le c (P.erase (n + 2 + gs.length))
  have hcnt := hb_count_or gs g hor
  have hold : ∀ p ∈ P, p ≠ n + 2 + gs.length →
      p ∈ insert c (P.erase (n + 2 + gs.length)) ∧ p < n + 2 + gs.length ∧
      Function.update α (n + 2 + gs.length) (α c) p = α p := by
    intro p hp hpw
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpw, hp⟩),
      lt_of_le_of_ne (hP p hp) hpw, Function.update_of_ne hpw _ _⟩
  refine ⟨?_, by rw [hU, hcnt]; omega, ?_⟩
  · intro p hp hv x hx
    by_cases hpw : p = n + 2 + gs.length
    · subst hpw
      rw [Function.update_self] at hx
      exact himp x (h1 c (Finset.mem_insert_self _ _) hT x hx)
    · obtain ⟨m, hlt, he⟩ := hold p hp hpw
      rw [val_append_lt gs g _ p hlt] at hv ⊢
      rw [he] at hx
      exact h1 p m hv x hx
  · intro heq
    rw [hU, hcnt] at heq
    have hcard : (insert c (P.erase (n + 2 + gs.length))).card = P.card := by omega
    have hc' : c ∉ P.erase (n + 2 + gs.length) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard
      omega
    obtain ⟨d, t, q⟩ := h3 (by omega)
    have mc : c ∈ insert c (P.erase (n + 2 + gs.length)) := Finset.mem_insert_self _ _
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q' hq hpq
      by_cases hpw : p = n + 2 + gs.length
      · subst hpw
        obtain ⟨m, _, he⟩ := hold q' hq (Ne.symm hpq)
        rw [Function.update_self, he]
        refine d c mc q' m ?_
        intro e
        apply hc'
        rw [e]
        exact Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
      · obtain ⟨m, _, he⟩ := hold p hp hpw
        by_cases hqw : q' = n + 2 + gs.length
        · subst hqw
          rw [Function.update_self, he]
          refine (d c mc p m ?_).symm
          intro e
          apply hc'
          rw [e]
          exact Finset.mem_erase.mpr ⟨hpw, hp⟩
        · obtain ⟨m', _, he'⟩ := hold q' hq hqw
          rw [he, he']
          exact d p m q' m' hpq
    · intro p hp
      by_cases hpw : p = n + 2 + gs.length
      · subst hpw
        exact himp _ hT
      · obtain ⟨m, hlt, _⟩ := hold p hp hpw
        rw [val_append_lt gs g _ p hlt]
        exact t p m
    · intro K
      apply hb_qq_snoc
      · apply q
        intro p hp x hv
        rcases Finset.mem_insert.mp hp with hpc | hp'
        · rw [hpc] at hv ⊢
          have := K _ hw x (himp x hv)
          rwa [Function.update_self] at this
        · have hpw := Finset.ne_of_mem_erase hp'
          have hpP := Finset.mem_of_mem_erase hp'
          obtain ⟨_, hlt, he⟩ := hold p hpP hpw
          have := K p hpP x (by rw [val_append_lt gs g x p hlt]; exact hv)
          rwa [he] at this
      · intro hA
        rw [hor] at hA
        exact absurd hA (by simp)

lemma hb_key (n : ℕ) (gs : List Gate) (hM : M2 gs) (A B : Finset (Fin n)) (a b : ℕ)
    (hd : Disjoint A B)
    (hb : ∀ x : Fin n → Bool, (∀ i ∈ B, x i = true) → val gs x b = true)
    (hK : ∀ x : Fin n → Bool, val gs x a = true → val gs x b = true → ∀ i ∈ A, x i = true)
    (x : Fin n → Bool) (hv : val gs x a = true) : ∀ i ∈ A, x i = true := by
  intro i hi
  by_contra hx
  have hya := mono_val n gs hM x (Function.update (fun _ => true) i false) (by
    intro j hj
    have : j ≠ i := by
      rintro rfl
      exact hx hj
    simp [Function.update_of_ne this]) a hv
  have hyb := hb (Function.update (fun _ => true) i false) (by
    intro j hj
    have : j ≠ i := by
      rintro rfl
      exact Finset.disjoint_left.mp hd hi hj
    simp [Function.update_of_ne this])
  have := hK _ hya hyb i hi
  simp at this

lemma hb_case4 (n : ℕ) (gs : List Gate) (a b : ℕ) (P : Finset ℕ) (hM : M2 gs)
    (hw : n + 2 + gs.length ∈ P) (hP : ∀ p ∈ P, p ≤ n + 2 + gs.length)
    (hTa : val gs (fun _ : Fin n => true) a = true)
    (hTb : val gs (fun _ : Fin n => true) b = true)
    (α : ℕ → Finset (Fin n))
    (h : hb_S n gs (insert a (insert b (P.erase (n + 2 + gs.length)))) α) :
    hb_S n (gs ++ [⟨GateOp.and, [a, b]⟩]) P
      (Function.update α (n + 2 + gs.length) (α a ∪ α b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hand : ∀ x : Fin n → Bool, val (gs ++ [⟨GateOp.and, [a, b]⟩]) x (n + 2 + gs.length) =
      (val gs x a && val gs x b) := by
    intro x
    rw [val_append_eq]
    simp [GateOp.eval]
  have hU : P.biUnion (Function.update α (n + 2 + gs.length) (α a ∪ α b)) =
      (insert a (insert b (P.erase (n + 2 + gs.length)))).biUnion α := by
    rw [hb_union_update n P _ hw, Finset.biUnion_insert, Finset.biUnion_insert,
      Finset.union_assoc]
  have hc := Finset.card_erase_add_one hw
  have hi1 := Finset.card_insert_le a (insert b (P.erase (n + 2 + gs.length)))
  have hi2 := Finset.card_insert_le b (P.erase (n + 2 + gs.length))
  have hcnt := hb_count_and gs ⟨GateOp.and, [a, b]⟩ rfl
  have hold : ∀ p ∈ P, p ≠ n + 2 + gs.length →
      p ∈ insert a (insert b (P.erase (n + 2 + gs.length))) ∧ p < n + 2 + gs.length ∧
      Function.update α (n + 2 + gs.length) (α a ∪ α b) p = α p := by
    intro p hp hpw
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpw, hp⟩)),
      lt_of_le_of_ne (hP p hp) hpw, Function.update_of_ne hpw _ _⟩
  have ma : a ∈ insert a (insert b (P.erase (n + 2 + gs.length))) := Finset.mem_insert_self _ _
  have mb : b ∈ insert a (insert b (P.erase (n + 2 + gs.length))) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcert : ∀ x : Fin n → Bool, (∀ i ∈ α a ∪ α b, x i = true) →
      val (gs ++ [⟨GateOp.and, [a, b]⟩]) x (n + 2 + gs.length) = true := by
    intro x hx
    rw [hand, h1 a ma hTa x (fun i hi => hx i (Finset.mem_union_left _ hi)),
      h1 b mb hTb x (fun i hi => hx i (Finset.mem_union_right _ hi))]
    rfl
  refine ⟨?_, by rw [hU, hcnt]; omega, ?_⟩
  · intro p hp hv x hx
    by_cases hpw : p = n + 2 + gs.length
    · subst hpw
      rw [Function.update_self] at hx
      exact hcert x hx
    · obtain ⟨m, hlt, he⟩ := hold p hp hpw
      rw [val_append_lt gs _ _ p hlt] at hv ⊢
      rw [he] at hx
      exact h1 p m hv x hx
  · intro heq
    rw [hU, hcnt] at heq
    have hcard : (insert a (insert b (P.erase (n + 2 + gs.length)))).card = P.card + 1 := by
      omega
    have ha' : a ∉ insert b (P.erase (n + 2 + gs.length)) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard
      omega
    have hb' : b ∉ P.erase (n + 2 + gs.length) := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hcard
      have := Finset.card_insert_le a (P.erase (n + 2 + gs.length))
      omega
    have hab : a ≠ b := by
      intro e
      apply ha'
      rw [e]
      exact Finset.mem_insert_self _ _
    obtain ⟨d, t, q⟩ := h3 (by omega)
    have hdab := d a ma b mb hab
    have hdw : ∀ p ∈ P, p ≠ n + 2 + gs.length → Disjoint (α a ∪ α b) (α p) := by
      intro p hp hpw
      obtain ⟨m, _, _⟩ := hold p hp hpw
      have hpe : p ∈ P.erase (n + 2 + gs.length) := Finset.mem_erase.mpr ⟨hpw, hp⟩
      refine Finset.disjoint_union_left.mpr ⟨d a ma p m ?_, d b mb p m ?_⟩
      · intro e
        apply ha'
        rw [e]
        exact Finset.mem_insert_of_mem hpe
      · intro e
        apply hb'
        rw [e]
        exact hpe
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q' hq hpq
      by_cases hpw : p = n + 2 + gs.length
      · subst hpw
        obtain ⟨m, _, he⟩ := hold q' hq (Ne.symm hpq)
        rw [Function.update_self, he]
        exact hdw q' hq (Ne.symm hpq)
      · obtain ⟨m, _, he⟩ := hold p hp hpw
        by_cases hqw : q' = n + 2 + gs.length
        · subst hqw
          rw [Function.update_self, he]
          exact (hdw p hp hpw).symm
        · obtain ⟨m', _, he'⟩ := hold q' hq hqw
          rw [he, he']
          exact d p m q' m' hpq
    · intro p hp
      by_cases hpw : p = n + 2 + gs.length
      · subst hpw
        rw [hand, hTa, hTb]
        rfl
      · obtain ⟨m, hlt, _⟩ := hold p hp hpw
        rw [val_append_lt gs _ _ p hlt]
        exact t p m
    · intro K
      have Kw : ∀ x : Fin n → Bool,
          val (gs ++ [⟨GateOp.and, [a, b]⟩]) x (n + 2 + gs.length) = true →
          ∀ i ∈ α a ∪ α b, x i = true := by
        intro x hv
        have := K _ hw x hv
        rwa [Function.update_self] at this
      apply hb_qq_snoc
      · apply q
        intro p hp x hv
        rcases Finset.mem_insert.mp hp with hpa | hp2
        · rw [hpa] at hv ⊢
          refine hb_key n gs hM (α a) (α b) a b hdab (h1 b mb hTb) ?_ x hv
          intro y hya hyb i hi
          exact Kw y (by rw [hand, hya, hyb]; rfl) i (Finset.mem_union_left _ hi)
        · rcases Finset.mem_insert.mp hp2 with hpb | hp'
          · rw [hpb] at hv ⊢
            refine hb_key n gs hM (α b) (α a) b a hdab.symm (h1 a ma hTa) ?_ x hv
            intro y hyb hya i hi
            exact Kw y (by rw [hand, hya, hyb]; rfl) i (Finset.mem_union_right _ hi)
          · have hpw := Finset.ne_of_mem_erase hp'
            have hpP := Finset.mem_of_mem_erase hp'
            obtain ⟨_, hlt, he⟩ := hold p hpP hpw
            have := K p hpP x (by rw [val_append_lt gs _ x p hlt]; exact hv)
            rwa [he] at this
      · intro _
        exact ⟨α a ∪ α b, fun x => ⟨Kw x, hcert x⟩⟩

def hb_a0 (n : ℕ) (p : ℕ) : Finset (Fin n) := if h : p < n then {⟨p, h⟩} else ∅

lemma hb_a0_card (n p : ℕ) : (hb_a0 n p).card ≤ 1 := by
  unfold hb_a0
  split <;> simp

lemma hb_a0_union (n : ℕ) (P : Finset ℕ) : (P.biUnion (hb_a0 n)).card ≤ P.card := by
  calc (P.biUnion (hb_a0 n)).card ≤ ∑ p ∈ P, (hb_a0 n p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, 1 := Finset.sum_le_sum (fun p _ => hb_a0_card n p)
    _ = P.card := by simp

lemma hb_base (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p < n + 2) :
    hb_S n [] P (hb_a0 n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hv x hx
    by_cases h : p < n
    · have := val_nil_lt x ⟨p, h⟩
      simp only at this
      rw [this]
      apply hx
      simp [hb_a0, h]
    · have := hP p hp
      have : p = n ∨ p = n + 1 := by omega
      rcases this with rfl | rfl
      · rw [val_nil_n] at hv
        exact absurd hv (by simp)
      · exact val_nil_n1 x
  · simpa using hb_a0_union n P
  · intro heq
    simp only [List.countP_nil, add_zero] at heq
    have hlt : ∀ p ∈ P, p < n := by
      intro p hp
      by_contra h
      have he : hb_a0 n p = ∅ := by simp [hb_a0, h]
      have hU : P.biUnion (hb_a0 n) = (P.erase p).biUnion (hb_a0 n) := by
        conv_lhs => rw [← Finset.insert_erase hp]
        rw [Finset.biUnion_insert, he, Finset.empty_union]
      have := hb_a0_union n (P.erase p)
      have := Finset.card_erase_add_one hp
      rw [hU] at heq
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq hpq
      simp [hb_a0, hlt p hp, hlt q hq, hpq]
    · intro p hp
      have := val_nil_lt (fun _ : Fin n => true) ⟨p, hlt p hp⟩
      simpa using this
    · intro _ j hj
      simp at hj

lemma hb_all (n : ℕ) (gs : List Gate) : M2 gs → RB n gs →
    ∀ P : Finset ℕ, (∀ p ∈ P, p < n + 2 + gs.length) →
    ∃ α : ℕ → Finset (Fin n), hb_S n gs P α := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ P hP
    exact ⟨_, hb_base n P (by simpa using hP)⟩
  | append_singleton gs g ih =>
    intro hM hR P hP
    obtain ⟨hM', a, b, hg⟩ := M2_append hM
    obtain ⟨hR', hin⟩ := RB_append hR
    have hP' : ∀ p ∈ P, p ≤ n + 2 + gs.length := by
      intro p hp
      have := hP p hp
      simp only [List.length_append, List.length_singleton] at this
      omega
    have ha : a < n + 2 + gs.length := hin a (by rcases hg with rfl | rfl <;> simp)
    have hb : b < n + 2 + gs.length := hin b (by rcases hg with rfl | rfl <;> simp)
    by_cases hw : n + 2 + gs.length ∈ P
    swap
    · have hlt : ∀ p ∈ P, p < n + 2 + gs.length := by
        intro p hp
        refine lt_of_le_of_ne (hP' p hp) ?_
        intro e
        apply hw
        rw [← e]
        exact hp
      obtain ⟨α, h⟩ := ih hM' hR' P hlt
      exact ⟨α, hb_case1 n gs g a b hg P hlt α h⟩
    · have hE : ∀ p ∈ P.erase (n + 2 + gs.length), p < n + 2 + gs.length := fun p hp =>
        lt_of_le_of_ne (hP' p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
      cases hv : val (gs ++ [g]) (fun _ : Fin n => true) (n + 2 + gs.length) with
      | false =>
        obtain ⟨α, h⟩ := ih hM' hR' (P.erase (n + 2 + gs.length)) hE
        exact ⟨_, hb_case2 n gs g P hw hP' hv α h⟩
      | true =>
        rcases hg with rfl | rfl
        · rw [val_append_eq] at hv
          simp [GateOp.eval] at hv
          obtain ⟨α, h⟩ := ih hM' hR' (insert a (insert b (P.erase (n + 2 + gs.length)))) (by
            intro p hp
            simp only [Finset.mem_insert] at hp
            rcases hp with hp | hp | hp
            · rw [hp]
              exact ha
            · rw [hp]
              exact hb
            · exact hE p hp)
          exact ⟨_, hb_case4 n gs a b P hM' hw hP' hv.1 hv.2 α h⟩
        · rw [val_append_eq] at hv
          simp [GateOp.eval] at hv
          rcases hv with hc | hc
          · obtain ⟨α, h⟩ := ih hM' hR' (insert a (P.erase (n + 2 + gs.length))) (by
              intro p hp
              simp only [Finset.mem_insert] at hp
              rcases hp with hp | hp
              · rw [hp]
                exact ha
              · exact hE p hp)
            exact ⟨_, hb_case3 n gs _ P a hw hP' rfl hc (fun x hx => by
              rw [val_append_eq]
              simp [GateOp.eval, hx]) α h⟩
          · obtain ⟨α, h⟩ := ih hM' hR' (insert b (P.erase (n + 2 + gs.length))) (by
              intro p hp
              simp only [Finset.mem_insert] at hp
              rcases hp with hp | hp
              · rw [hp]
                exact hb
              · exact hE p hp)
            exact ⟨_, hb_case3 n gs _ P b hw hP' rfl hc (fun x hx => by
              rw [val_append_eq]
              simp [GateOp.eval, hx]) α h⟩

lemma pos_main (n : ℕ) (gs : List Gate) (hM : M2 gs) (hR : RB n gs) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p < n + 2 + gs.length) →
    ∃ α : ℕ → Finset (Fin n),
      (∀ p ∈ P, val gs (fun _ : Fin n => true) p = true →
        ∀ x : Fin n → Bool, (∀ i ∈ α p, x i = true) → val gs x p = true) ∧
      (P.biUnion α).card ≤ P.card + gs.countP isAnd ∧
      ((P.biUnion α).card = P.card + gs.countP isAnd →
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (α p) (α q)) ∧
        (∀ p ∈ P, val gs (fun _ : Fin n => true) p = true) ∧
        ((∀ p ∈ P, ∀ x : Fin n → Bool, val gs x p = true → ∀ i ∈ α p, x i = true) →
          QQ n gs)) := by
  intro P hP
  obtain ⟨α, h⟩ := hb_all n gs hM hR P hP
  exact ⟨α, h⟩

lemma hd_QQ {n : ℕ} {gs : List Gate} {g : Gate} (h : QQ n (gs ++ [g])) :
    QQ n gs ∧ (isAnd g = true → TermW n (gs ++ [g]) (n + 2 + gs.length)) := by
  constructor
  · intro j hj hand
    have h1 := h j (by simp; omega) (by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] using hand)
    obtain ⟨A, hA⟩ := h1
    refine ⟨A, fun x => ?_⟩
    rw [← val_append_lt gs g x _ (by omega)]
    exact hA x
  · intro hand
    exact h gs.length (by simp) (by simpa [List.getD_eq_getElem?_getD] using hand)

lemma or_main (n : ℕ) (gs : List Gate) (hM : M2 gs) (hR : RB n gs) (hQ : QQ n gs) :
    ∀ W : Finset ℕ, (∀ w ∈ W, w < n + 2 + gs.length) →
    ∃ T : Finset (Finset (Fin n)), T.card ≤ W.card + gs.countP isOr ∧
      ∀ x : Fin n → Bool,
        ((∃ w ∈ W, val gs x w = true) ↔ ∃ A ∈ T, ∀ i ∈ A, x i = true) := by
  classical
  induction gs using List.reverseRecOn with
  | nil =>
    intro W hW
    refine ⟨(W.filter (fun i => i ≠ n)).image
      (fun i => if h : i < n then {(⟨i, h⟩ : Fin n)} else ∅), ?_, ?_⟩
    · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Nat.le_add_right _ _))
    · intro x
      constructor
      · rintro ⟨w, hw, hv⟩
        have hwn : w ≠ n := by
          rintro rfl
          rw [val_nil_n] at hv
          simp at hv
        refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, hwn⟩), ?_⟩
        by_cases hlt : w < n
        · simp only [hlt, ↓reduceDIte]
          intro i hi
          rw [Finset.mem_singleton.mp hi, ← val_nil_lt x ⟨w, hlt⟩]
          exact hv
        · simp only [hlt, ↓reduceDIte]
          simp
      · rintro ⟨A, hA, hall⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hw, hwn⟩ := Finset.mem_filter.mp hw
        refine ⟨w, hw, ?_⟩
        by_cases hlt : w < n
        · simp only [hlt, ↓reduceDIte] at hall
          have := val_nil_lt x ⟨w, hlt⟩
          simp only at this
          rw [this]
          exact hall _ (Finset.mem_singleton_self _)
        · have h2 := hW w hw
          simp only [List.length_nil] at h2
          have h3 : w = n + 1 := by omega
          rw [h3]
          exact val_nil_n1 x
  | append_singleton gs g ih =>
    obtain ⟨hM', a, b, hg⟩ := M2_append hM
    obtain ⟨hR', hin⟩ := RB_append hR
    obtain ⟨hQ', hT⟩ := hd_QQ hQ
    have ih := ih hM' hR' hQ'
    obtain ⟨ha, hb⟩ := hd_kids hin hg
    intro W hW
    have hW' : ∀ q ∈ W, q ≠ n + 2 + gs.length → q < n + 2 + gs.length := by
      intro q hq hne
      have := hW q hq
      simp only [List.length_append, List.length_singleton] at this
      omega
    by_cases hw : (n + 2 + gs.length) ∈ W
    swap
    · obtain ⟨T, hTc, hs⟩ := ih W (fun q hq => hW' q hq (by
        rintro rfl
        exact hw hq))
      refine ⟨T, by rw [List.countP_append]; omega, ?_⟩
      intro x
      rw [← hs x]
      constructor
      · rintro ⟨q, hq, hv⟩
        rw [val_append_lt _ _ _ _ (hW' q hq (by
          rintro rfl
          exact hw hq))] at hv
        exact ⟨q, hq, hv⟩
      · rintro ⟨q, hq, hv⟩
        refine ⟨q, hq, ?_⟩
        rw [val_append_lt _ _ _ _ (hW' q hq (by
          rintro rfl
          exact hw hq))]
        exact hv
    · have hpos : 0 < W.card := Finset.card_pos.mpr ⟨_, hw⟩
      have her : (W.erase (n + 2 + gs.length)).card = W.card - 1 := Finset.card_erase_of_mem hw
      rcases hg with rfl | rfl
      · obtain ⟨A0, hA0⟩ := hT (by simp [isAnd])
        obtain ⟨T, hTc, hs⟩ := ih (W.erase (n + 2 + gs.length)) (by
          intro q hq
          exact hW' q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        have hci := Finset.card_insert_le A0 T
        refine ⟨insert A0 T, ?_, ?_⟩
        · rw [List.countP_append]
          omega
        · intro x
          constructor
          · rintro ⟨q, hq, hv⟩
            by_cases hqw : q = n + 2 + gs.length
            · subst hqw
              exact ⟨A0, Finset.mem_insert_self _ _, (hA0 x).mp hv⟩
            · rw [val_append_lt _ _ _ _ (hW' q hq hqw)] at hv
              obtain ⟨A, hA, hall⟩ := (hs x).mp ⟨q, Finset.mem_erase.mpr ⟨hqw, hq⟩, hv⟩
              exact ⟨A, Finset.mem_insert_of_mem hA, hall⟩
          · rintro ⟨A, hA, hall⟩
            rcases Finset.mem_insert.mp hA with rfl | hA
            · exact ⟨_, hw, (hA0 x).mpr hall⟩
            · obtain ⟨q, hq, hv⟩ := (hs x).mpr ⟨A, hA, hall⟩
              refine ⟨q, Finset.mem_of_mem_erase hq, ?_⟩
              rw [val_append_lt _ _ _ _ (hW' q (Finset.mem_of_mem_erase hq)
                (Finset.ne_of_mem_erase hq))]
              exact hv
      · obtain ⟨T, hTc, hs⟩ := ih (insert a (insert b (W.erase (n + 2 + gs.length)))) (by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact ha
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact hb
            · exact hW' q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        have hci := Finset.card_insert_le a (insert b (W.erase (n + 2 + gs.length)))
        have hci2 := Finset.card_insert_le b (W.erase (n + 2 + gs.length))
        have hcnt : List.countP isOr [(⟨GateOp.or, [a, b]⟩ : Gate)] = 1 := by
          simp [isOr]
        refine ⟨T, ?_, ?_⟩
        · rw [List.countP_append, hcnt]
          omega
        · intro x
          rw [← hs x]
          constructor
          · rintro ⟨q, hq, hv⟩
            by_cases hqw : q = n + 2 + gs.length
            · subst hqw
              rw [hd_or, Bool.or_eq_true] at hv
              rcases hv with hv | hv
              · exact ⟨a, Finset.mem_insert_self _ _, hv⟩
              · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hv⟩
            · rw [val_append_lt _ _ _ _ (hW' q hq hqw)] at hv
              exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hqw, hq⟩)), hv⟩
          · rintro ⟨q, hq, hv⟩
            rcases Finset.mem_insert.mp hq with rfl | hq
            · refine ⟨_, hw, ?_⟩
              rw [hd_or, hv]
              rfl
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · refine ⟨_, hw, ?_⟩
                rw [hd_or, hv]
                simp
              · refine ⟨q, Finset.mem_of_mem_erase hq, ?_⟩
                rw [val_append_lt _ _ _ _ (hW' q (Finset.mem_of_mem_erase hq)
                  (Finset.ne_of_mem_erase hq))]
                exact hv

lemma dnf_final (n : ℕ) (g : (Fin n → Bool) → Bool) (c : ℕ)
    (hc : ∀ S : Finset (Fin n),
      (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = g (fun _ => false)) → c ≤ S.card)
    (hnc : ∃ x y, g x ≠ g y) (T : Finset (Finset (Fin n))) (hcard : T.card ≤ c)
    (hg : ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ T, ∀ i ∈ A, x i = true)) :
    T.Nonempty ∧ (∀ A ∈ T, A.Nonempty) ∧ (∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) := by
  classical
  obtain ⟨x0, y0, hxy⟩ := hnc
  have hTne : T.Nonempty := by
    by_contra hT
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    have h1 : ∀ x, g x = false := fun x => by
      have := hg x
      simpa using this
    exact hxy ((h1 x0).trans (h1 y0).symm)
  have hAne : ∀ A ∈ T, A.Nonempty := by
    intro A hA
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    have h1 : ∀ x, g x = true := fun x => (hg x).mpr ⟨∅, hA, by simp⟩
    exact hxy ((h1 x0).trans (h1 y0).symm)
  refine ⟨hTne, hAne, ?_⟩
  intro A hA B hB hAB
  rw [Finset.disjoint_left]
  intro j hjA hjB
  have hr : ∀ A' : Finset (Fin n), ∃ r : Fin n, A' ∈ T → r ∈ A' := by
    intro A'
    by_cases h : A' ∈ T
    · obtain ⟨r, hr⟩ := hAne A' h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨j, fun h' => absurd h' h⟩
  choose r hr using hr
  have hz : g (fun _ => false) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    obtain ⟨A', hA', hall⟩ := (hg _).mp h
    obtain ⟨i, hi⟩ := hAne A' hA'
    have := hall i hi
    simp at this
  have hS := hc (insert j (((T.erase A).erase B).image r)) (by
    intro x hx
    rw [hz]
    by_contra h
    simp only [Bool.not_eq_false] at h
    obtain ⟨A', hA', hall⟩ := (hg x).mp h
    by_cases h1 : A' = A
    · subst h1
      have := hx j (by simp)
      rw [hall j hjA] at this
      simp at this
    · by_cases h2 : A' = B
      · subst h2
        have := hx j (by simp)
        rw [hall j hjB] at this
        simp at this
      · have := hx (r A') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (by
          simp [h1, h2, hA'])))
        rw [hall _ (hr A' hA')] at this
        simp at this)
  have h3 := Finset.card_insert_le j (((T.erase A).erase B).image r)
  have h3' := Finset.card_image_le (s := (T.erase A).erase B) (f := r)
  have h4 : ((T.erase A).erase B).card = T.card - 1 - 1 := by
    rw [Finset.card_erase_of_mem (by simp [hB, Ne.symm hAB]), Finset.card_erase_of_mem hA]
  have h5 : 1 < T.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
  omega

lemma cert_ge (n : ℕ) (g : (Fin n → Bool) → Bool) (E : Finset (Finset (Fin n)))
    (hA : ∀ A ∈ E, A.Nonempty) (hd : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B)
    (hg : ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ E, ∀ j ∈ A, x j = true))
    (S : Finset (Fin n))
    (hS : ∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = g (fun _ => false)) :
    E.card ≤ S.card := by
  classical
  have hg0 : g (fun _ => false) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨A, hA', hall⟩ := (hg _).mp h
    obtain ⟨j, hj⟩ := hA A hA'
    simpa using hall j hj
  have hex : ∀ A ∈ E, ∃ i, i ∈ S ∧ i ∈ A := by
    intro A hAE
    by_contra hno
    have h1 := hS (fun j => decide (j ∈ A)) (by
      intro i hi
      have hiA : i ∉ A := fun hiA => hno ⟨i, hi, hiA⟩
      simpa using hiA)
    have h2 : g (fun j => decide (j ∈ A)) = true :=
      (hg _).mpr ⟨A, hAE, by
        intro j hj
        simpa using hj⟩
    rw [h1, hg0] at h2
    exact Bool.false_ne_true h2
  rcases E.eq_empty_or_nonempty with rfl | ⟨A0, hA0⟩
  · simp
  obtain ⟨i0, _⟩ := hA A0 hA0
  have : Nonempty (Fin n) := ⟨i0⟩
  choose! f hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro A hA'
    exact (hf A hA').1
  · intro A hA' B hB hAB
    by_contra hne
    have hdis := hd A hA' B hB hne
    have hmB := (hf B hB).2
    rw [← hAB] at hmB
    exact Finset.disjoint_left.mp hdis (hf A hA').2 hmB

def hc_C (n : ℕ) (gs : List Gate) (h : (Fin n → Bool) → Bool) : Prop :=
  ∃ w, w < n + 2 + gs.length ∧ ∀ x : Fin n → Bool, val gs x w = h x

def hc_G (n : ℕ) (gs : List Gate) : Prop := F2 gs ∧ RB n gs

def hc_pAll {n : ℕ} (A : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun x => decide (∀ j ∈ A, x j = true)

def hc_pOr {n : ℕ} (E : Finset (Finset (Fin n))) : (Fin n → Bool) → Bool :=
  fun x => decide (∃ A ∈ E, ∀ j ∈ A, x j = true)

lemma hc_congr {n : ℕ} {gs : List Gate} {h h' : (Fin n → Bool) → Bool} (hc : hc_C n gs h)
    (he : ∀ x, h x = h' x) : hc_C n gs h' := by
  obtain ⟨w, hw, hv⟩ := hc
  exact ⟨w, hw, fun x => (hv x).trans (he x)⟩

lemma hc_snoc_mono {n : ℕ} (gs : List Gate) (g : Gate) {h : (Fin n → Bool) → Bool}
    (hc : hc_C n gs h) : hc_C n (gs ++ [g]) h := by
  obtain ⟨w, hw, hv⟩ := hc
  refine ⟨w, ?_, fun x => ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [val_append_lt gs g x w hw]
    exact hv x

lemma hc_F2_snoc {gs : List Gate} {g : Gate} (h : F2 gs)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    F2 (gs ++ [g]) := by
  intro g' hg'
  rcases List.mem_append.mp hg' with h1 | h1
  · exact h g' h1
  · rw [List.mem_singleton.mp h1]
    exact hg

lemma hc_and {n : ℕ} {gs : List Gate} {h1 h2 : (Fin n → Bool) → Bool} (hG : hc_G n gs)
    (c1 : hc_C n gs h1) (c2 : hc_C n gs h2) :
    ∃ gs', hc_G n gs' ∧ gs'.length = gs.length + 1 ∧ (∀ h, hc_C n gs h → hc_C n gs' h) ∧
      hc_C n gs' (fun x => h1 x && h2 x) := by
  obtain ⟨w1, hw1, hv1⟩ := c1
  obtain ⟨w2, hw2, hv2⟩ := c2
  refine ⟨gs ++ [⟨GateOp.and, [w1, w2]⟩], ⟨hc_F2_snoc hG.1 (by simp), RB_snoc hG.2 ?_⟩, by simp,
    fun h hc => hc_snoc_mono gs _ hc, n + 2 + gs.length, by simp, fun x => ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> assumption
  · rw [val_append_eq]
    simp [GateOp.eval, hv1, hv2]

lemma hc_or {n : ℕ} {gs : List Gate} {h1 h2 : (Fin n → Bool) → Bool} (hG : hc_G n gs)
    (c1 : hc_C n gs h1) (c2 : hc_C n gs h2) :
    ∃ gs', hc_G n gs' ∧ gs'.length = gs.length + 1 ∧ (∀ h, hc_C n gs h → hc_C n gs' h) ∧
      hc_C n gs' (fun x => h1 x || h2 x) := by
  obtain ⟨w1, hw1, hv1⟩ := c1
  obtain ⟨w2, hw2, hv2⟩ := c2
  refine ⟨gs ++ [⟨GateOp.or, [w1, w2]⟩], ⟨hc_F2_snoc hG.1 (by simp), RB_snoc hG.2 ?_⟩, by simp,
    fun h hc => hc_snoc_mono gs _ hc, n + 2 + gs.length, by simp, fun x => ?_⟩
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> assumption
  · rw [val_append_eq]
    simp [GateOp.eval, hv1, hv2]

lemma hc_prod {n : ℕ} {gs : List Gate} (hG : hc_G n gs)
    (hlit : ∀ i : Fin n, hc_C n gs (fun x => x i)) (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∃ gs', hc_G n gs' ∧ gs'.length + 1 = gs.length + A.card ∧
      (∀ h, hc_C n gs h → hc_C n gs' h) ∧ hc_C n gs' (hc_pAll A) := by
  classical
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨gs, hG, by simp, fun h hc => hc, hc_congr (hlit a) ?_⟩
    intro x
    simp [hc_pAll]
  | cons a s has hs ih =>
    obtain ⟨gs1, hG1, hl1, hm1, hc1⟩ := ih
    obtain ⟨gs2, hG2, hl2, hm2, hc2⟩ := hc_and hG1 (hm1 _ (hlit a)) hc1
    refine ⟨gs2, hG2, ?_, fun h hc => hm2 h (hm1 h hc), hc_congr hc2 ?_⟩
    · rw [Finset.card_cons]
      omega
    · intro x
      rw [Bool.eq_iff_iff]
      simp [hc_pAll]

lemma hc_loop {n : ℕ} (E : Finset (Finset (Fin n))) :
    (∀ A ∈ E, A.Nonempty) → (∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B) →
    E = ∅ ∨ ∃ gs, hc_G n gs ∧ gs.length + 2 = (E.biUnion id).card + E.card ∧
      (∀ i : Fin n, hc_C n gs (fun x => x i)) ∧ hc_C n gs (hc_pAll (E.biUnion id)) ∧
      hc_C n gs (hc_pOr E) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _ _; exact Or.inl rfl
  | insert A E hAE ih =>
    intro hne hd
    right
    have hneE : ∀ B ∈ E, B.Nonempty := fun B hB => hne B (Finset.mem_insert_of_mem hB)
    have hdE : ∀ B ∈ E, ∀ B' ∈ E, B ≠ B' → Disjoint B B' := fun B hB B' hB' =>
      hd B (Finset.mem_insert_of_mem hB) B' (Finset.mem_insert_of_mem hB')
    have hAne := hne A (Finset.mem_insert_self A E)
    have hdisj : Disjoint A (E.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro B hB
      apply hd A (Finset.mem_insert_self A E) B (Finset.mem_insert_of_mem hB)
      rintro rfl
      exact hAE hB
    have hcard : ((insert A E).biUnion id).card = A.card + (E.biUnion id).card := by
      rw [Finset.biUnion_insert]
      exact Finset.card_union_of_disjoint hdisj
    rcases ih hneE hdE with rfl | ⟨gs1, hG1, hl1, hlit1, hcA1, hcO1⟩
    · have hG0 : hc_G n [] := ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩
      have hlit0 : ∀ i : Fin n, hc_C n [] (fun x => x i) := fun i =>
        ⟨i.val, by have := i.isLt; omega, fun x => val_nil_lt x i⟩
      obtain ⟨gs, hG, hl, hm, hc⟩ := hc_prod hG0 hlit0 A hAne
      refine ⟨gs, hG, ?_, fun i => hm _ (hlit0 i), hc_congr hc ?_, hc_congr hc ?_⟩
      · simp at hl ⊢
        omega
      · intro x
        simp [hc_pAll]
      · intro x
        simp [hc_pAll, hc_pOr]
    · obtain ⟨gs2, hG2, hl2, hm2, hc2⟩ := hc_prod hG1 hlit1 A hAne
      obtain ⟨gs3, hG3, hl3, hm3, hc3⟩ := hc_and hG2 hc2 (hm2 _ hcA1)
      obtain ⟨gs4, hG4, hl4, hm4, hc4⟩ := hc_or hG3 (hm3 _ hc2) (hm3 _ (hm2 _ hcO1))
      refine ⟨gs4, hG4, ?_, fun i => hm4 _ (hm3 _ (hm2 _ (hlit1 i))),
        hc_congr (hm4 _ hc3) ?_, hc_congr hc4 ?_⟩
      · rw [hcard, Finset.card_insert_of_notMem hAE]
        omega
      · intro x
        rw [Bool.eq_iff_iff]
        simp [hc_pAll]
        constructor
        · rintro ⟨h1, h2⟩ j (hj | ⟨B, hB, hj⟩)
          · exact h1 j hj
          · exact h2 j B hB hj
        · intro h
          exact ⟨fun j hj => h j (Or.inl hj), fun j B hB hj => h j (Or.inr ⟨B, hB, hj⟩)⟩
      · intro x
        rw [Bool.eq_iff_iff]
        simp [hc_pAll, hc_pOr]

lemma hc_extend {n : ℕ} {gs : List Gate} (hG : hc_G n gs)
    (hlit : ∀ i : Fin n, hc_C n gs (fun x => x i)) (U : Finset (Fin n))
    (hU : hc_C n gs (hc_pAll U)) (W : Finset (Fin n)) :
    ∃ gs', hc_G n gs' ∧ gs'.length ≤ gs.length + W.card ∧
      (∀ h, hc_C n gs h → hc_C n gs' h) ∧ hc_C n gs' (hc_pAll (U ∪ W)) := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨gs, hG, by simp, fun h hc => hc, by simpa using hU⟩
  | insert a W haW ih =>
    obtain ⟨gs1, hG1, hl1, hm1, hc1⟩ := ih
    obtain ⟨gs2, hG2, hl2, hm2, hc2⟩ := hc_and hG1 (hm1 _ (hlit a)) hc1
    refine ⟨gs2, hG2, ?_, fun h hc => hm2 h (hm1 h hc), hc_congr hc2 ?_⟩
    · rw [Finset.card_insert_of_notMem haW]
      omega
    · intro x
      rw [Bool.eq_iff_iff]
      simp only [hc_pAll, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union,
        Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩ j (hj | rfl | hj)
        · exact h2 j (Or.inl hj)
        · exact h1
        · exact h2 j (Or.inr hj)
      · intro h
        exact ⟨h a (Or.inr (Or.inl rfl)), fun j hj => h j (hj.imp id Or.inr)⟩

lemma build_main (n : ℕ) (g : (Fin n → Bool) → Bool) (E : Finset (Finset (Fin n)))
    (hne : E.Nonempty) (hA : ∀ A ∈ E, A.Nonempty)
    (hd : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B)
    (hg : ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ E, ∀ j ∈ A, x j = true)) :
    ∃ gs : List Gate, F2 gs ∧ RB n gs ∧ gs.length + 2 ≤ n + E.card ∧
      ∃ f t, f < n + 2 + gs.length ∧ t < n + 2 + gs.length ∧
        ∀ x : Fin n → Bool, val gs x f = (List.ofFn x).all id ∧ val gs x t = g x := by
  classical
  rcases hc_loop E hA hd with rfl | ⟨gs1, hG1, hl1, hlit1, hcA1, hcO1⟩
  · simp at hne
  obtain ⟨gs, hG, hl, hm, hc⟩ :=
    hc_extend hG1 hlit1 (E.biUnion id) hcA1 (Finset.univ \ E.biUnion id)
  obtain ⟨f, hf, hvf⟩ := hc
  obtain ⟨t, ht, hvt⟩ := hm _ hcO1
  have hcard : (E.biUnion id).card + (Finset.univ \ E.biUnion id).card = n := by
    rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  refine ⟨gs, hG.1, hG.2, by omega, f, t, hf, ht, fun x => ⟨?_, ?_⟩⟩
  · rw [hvf, Bool.eq_iff_iff]
    simp [hc_pAll, List.all_eq_true, List.mem_ofFn]
  · rw [hvt, Bool.eq_iff_iff, hg x]
    simp [hc_pOr]

lemma all_ofFn {n : ℕ} (x : Fin n → Bool) : (List.ofFn x).all id = true ↔ ∀ i, x i = true := by
  simp [List.all_eq_true, List.mem_ofFn]

lemma lower_core (n : ℕ) (g : (Fin n → Bool) → Bool) (gs : List Gate) (hF : F2 gs)
    (hR : RB n gs) (f t : ℕ) (hf : f < n + 2 + gs.length) (ht : t < n + 2 + gs.length)
    (hvf : ∀ x : Fin n → Bool, val gs x f = (List.ofFn x).all id)
    (hvt : ∀ x : Fin n → Bool, val gs x t = g x) (c : ℕ)
    (hc : ∀ S : Finset (Fin n),
      (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = g (fun _ => false)) → c ≤ S.card) :
    n + c ≤ 2 + (gs.map binCost).sum := by
  classical
  obtain ⟨L, hL, hsem⟩ := sgn_main n gs hF hR {(f, true), (t, g (fun _ => false))} (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hf
    · exact ht)
  have hD : ({(f, true), (t, g (fun _ => false))} : Finset (ℕ × Bool)).card ≤ 2 :=
    Finset.card_le_two
  have hpos : ∀ i : Fin n, (i, true) ∈ L := by
    intro i
    by_contra hi
    have h1 := hsem true (Function.update (fun _ => true) i false) (by
      intro j hj
      have : j ≠ i := by
        rintro rfl
        exact hi hj
      simp [Function.update_of_ne this]) (f, true) (by simp) (by
        show val gs (fun _ => true) f = true
        rw [hvf, all_ofFn]
        intro _
        rfl)
    simp only at h1
    rw [hvf, all_ofFn] at h1
    have := h1 i
    simp at this
  let S : Finset (Fin n) := Finset.univ.filter (fun i => (i, false) ∈ L)
  have hS : c ≤ S.card := by
    apply hc
    intro x hx
    have h1 := hsem false x (by
      intro i hi
      exact hx i (by simp [S, hi])) (t, g (fun _ => false)) (by simp) (hvt _)
    simp only at h1
    rw [hvt] at h1
    exact h1
  have hcard : n + S.card ≤ L.card := by
    have hsub : (Finset.univ.image (fun i : Fin n => (i, true))) ∪
        (S.image (fun i : Fin n => (i, false))) ⊆ L := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hpos i
      · simpa [S] using hi
    have hdisj : Disjoint (Finset.univ.image (fun i : Fin n => (i, true)))
        (S.image (fun i : Fin n => (i, false))) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, _, hj⟩ := hq
      simp at hj
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h),
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)] at this
    simpa using this
  omega

lemma binCost_le (g : Gate) : binCost g ≤ 1 := by
  unfold binCost
  split <;> simp

lemma binCost_one (g : Gate) (h : binCost g = 1) :
    ∃ a b, g = ⟨GateOp.and, [a, b]⟩ ∨ g = ⟨GateOp.or, [a, b]⟩ := by
  unfold binCost at h
  split at h
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩
  · simp at h

lemma binCost_not (g : Gate) (h : g.op = GateOp.not) : binCost g = 0 := by
  obtain ⟨op, ins⟩ := g
  simp only at h
  subst h
  rfl

lemma bin_sum_le (gs : List Gate) : (gs.map binCost).sum ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have := binCost_le g
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma bin_sum_not (gs : List Gate) (o : ℕ) :
    (gs.map binCost).sum + PEqualNP.NotBracket.notCount ⟨gs, o⟩ ≤ gs.length := by
  unfold PEqualNP.NotBracket.notCount
  simp only
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h1 := binCost_le g
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    by_cases h : g.op = GateOp.not
    · have h2 := binCost_not g h
      simp only [h, decide_true, ite_true, List.length_cons]
      omega
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      omega

lemma bin_sum_M2 (gs : List Gate) (h : (gs.map binCost).sum = gs.length) : M2 gs := by
  induction gs with
  | nil => intro g hg; simp at hg
  | cons g gs ih =>
    have h1 := binCost_le g
    have h2 := bin_sum_le gs
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h
    intro g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact binCost_one _ (by omega)
    · exact ih (by omega) g' hg'

lemma count_M2 (gs : List Gate) (h : M2 gs) : gs.countP isAnd + gs.countP isOr = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨a, b, hg | hg⟩ := h g (by simp)
    · subst hg
      simp [List.countP_cons, isAnd, isOr]
      omega
    · subst hg
      simp [List.countP_cons, isAnd, isOr]
      omega

lemma tight_main (n : ℕ) (g : (Fin n → Bool) → Bool) (gs : List Gate) (hF : F2 gs)
    (hR : RB n gs) (f t : ℕ) (hf : f < n + 2 + gs.length) (ht : t < n + 2 + gs.length)
    (hvf : ∀ x : Fin n → Bool, val gs x f = (List.ofFn x).all id)
    (hvt : ∀ x : Fin n → Bool, val gs x t = g x) (c : ℕ)
    (hc : ∀ S : Finset (Fin n),
      (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = g (fun _ => false)) → c ≤ S.card)
    (hc1 : 1 ≤ c) (hn1 : 1 ≤ n)
    (hnc : ∃ x y, g x ≠ g y) (hsize : gs.length ≤ n + c - 2) :
    ∃ E : Finset (Finset (Fin n)), E.Nonempty ∧ (∀ A ∈ E, A.Nonempty) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B) ∧
      ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ E, ∀ j ∈ A, x j = true) := by
  classical
  have h1 := lower_core n g gs hF hR f t hf ht hvf hvt c hc
  have h2 := bin_sum_le gs
  have hM : M2 gs := bin_sum_M2 gs (by omega)
  have hcnt := count_M2 gs hM
  have hg0 : g (fun _ => false) = false := by
    by_contra h0
    simp only [Bool.not_eq_false] at h0
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : g x = true := by
      rw [← hvt] at h0 ⊢
      exact mono_val n gs hM _ x (fun i hi => by simp at hi) t h0
    have hy : g y = true := by
      rw [← hvt] at h0 ⊢
      exact mono_val n gs hM _ y (fun i hi => by simp at hi) t h0
    exact hxy (hx.trans hy.symm)
  obtain ⟨B, hB, hBsem⟩ := neg_main n gs hM hR {t} (by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact ht)
  have hcB : c ≤ B.card := by
    apply hc
    intro x hx
    have := hBsem t (by simp) (by rw [hvt]; exact hg0) x hx
    rw [hvt] at this
    rw [this, hg0]
  obtain ⟨α, hcert, hle, htight⟩ := pos_main n gs hM hR {f} (by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact hf)
  have hones : val gs (fun _ : Fin n => true) f = true := by
    rw [hvf, all_ofFn]
    intro _
    rfl
  have hall : ∀ i : Fin n, i ∈ α f := by
    intro i
    by_contra hi
    have h3 := hcert f (by simp) hones (Function.update (fun _ => true) i false) (by
      intro j hj
      have : j ≠ i := by
        rintro rfl
        exact hi hj
      simp [Function.update_of_ne this])
    rw [hvf, all_ofFn] at h3
    have := h3 i
    simp at this
  have hαn : (α f).card = n := by
    have : α f = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this]
    simp
  simp only [Finset.singleton_biUnion, Finset.card_singleton] at hle htight
  simp only [Finset.card_singleton] at hB
  obtain ⟨_, _, hQ⟩ := htight (by omega)
  have hQQ : QQ n gs := by
    apply hQ
    intro p hp x hx i _
    rw [Finset.mem_singleton.mp hp, hvf, all_ofFn] at hx
    exact hx i
  obtain ⟨T, hT, hTsem⟩ := or_main n gs hM hR hQQ {t} (by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact ht)
  simp only [Finset.card_singleton] at hT
  have hg : ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ T, ∀ i ∈ A, x i = true) := by
    intro x
    rw [← hTsem x]
    simp [hvt]
  obtain ⟨e1, e2, e3⟩ := dnf_final n g c hc hnc T (by omega) hg
  exact ⟨T, e1, e2, e3, hg⟩

end PEqualNP.Outside.L_lib_1578

theorem PEqualNP.Outside.L_lib_1578 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (g : (Fin n → Bool) → Bool), (∃ x y, g x ≠ g y) →
  let zero := fun _ : Fin n => false
  let cert := fun S : Finset (Fin n) => ∀ x : Fin n → Bool,
    (∀ i ∈ S, x i = false) → g x = g zero
  let c := sInf {v : Nat | ∃ S : Finset (Fin n), cert S ∧ S.card = v}
  let computes := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C ∧
    ∃ f t : Fin (n+2+C.size), ∀ x : Fin n → Bool,
      let values := C.wires (List.ofFn x ++ [false,true])
      values.getD f.val false = (List.ofFn x).all id ∧ values.getD t.val false = g x
  (∀ C, computes C → n+c-2+PEqualNP.NotBracket.notCount C ≤ C.size) ∧
  ((∃ C, computes C ∧ C.size ≤ n+c-2) ↔
    ∃ E : Finset (Finset (Fin n)), E.Nonempty ∧ (∀ A ∈ E, A.Nonempty) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B) ∧
      ∀ x : Fin n → Bool, g x = decide (∃ A ∈ E, ∀ j ∈ A, x j = true))) := by
  intro n g hnc zero cert c computes
  have hmem : c ∈ {v : Nat | ∃ S : Finset (Fin n), cert S ∧ S.card = v} := by
    apply Nat.sInf_mem
    refine ⟨n, Finset.univ, ?_, by simp⟩
    intro x hx
    have : x = zero := funext (fun i => hx i (Finset.mem_univ i))
    rw [this]
  have hc : ∀ S : Finset (Fin n),
      (∀ x : Fin n → Bool, (∀ i ∈ S, x i = false) → g x = g (fun _ => false)) → c ≤ S.card :=
    fun S hS => Nat.sInf_le ⟨S, hS, rfl⟩
  have hc1 : 1 ≤ c := by
    obtain ⟨S, hS, hcard⟩ := hmem
    by_contra h0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((hS x (by simp)).trans (hS y (by simp)).symm)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (congrArg g (Subsingleton.elim x y))
  have conv : ∀ C, computes C → PEqualNP.Outside.L_lib_1578.F2 C.gates ∧ PEqualNP.Outside.L_lib_1578.RB n C.gates ∧
      ∃ f t, f < n + 2 + C.gates.length ∧ t < n + 2 + C.gates.length ∧
        ∀ x : Fin n → Bool, PEqualNP.Outside.L_lib_1578.val C.gates x f = (List.ofFn x).all id ∧ PEqualNP.Outside.L_lib_1578.val C.gates x t = g x := by
    rintro C ⟨hF, hR, f, t, hft⟩
    refine ⟨?_, hR, f.val, t.val, f.isLt, t.isLt, hft⟩
    intro g' hg'
    have := hF g' hg'
    simpa [Set.mem_insert_iff] using this
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨hF, hR, f, t, hf, ht, hv⟩ := conv C hC
    have h1 := PEqualNP.Outside.L_lib_1578.lower_core n g C.gates hF hR f t hf ht (fun x => (hv x).1) (fun x => (hv x).2) c hc
    have h2 := PEqualNP.Outside.L_lib_1578.bin_sum_not C.gates C.output
    show n + c - 2 + PEqualNP.NotBracket.notCount C ≤ C.gates.length
    have : (⟨C.gates, C.output⟩ : PEqualNP.CircuitLowerBounds.Circuit) = C := rfl
    rw [this] at h2
    omega
  · rintro ⟨C, hC, hsize⟩
    obtain ⟨hF, hR, f, t, hf, ht, hv⟩ := conv C hC
    obtain ⟨E, e1, e2, e3, e4⟩ := PEqualNP.Outside.L_lib_1578.tight_main n g C.gates hF hR f t hf ht (fun x => (hv x).1)
      (fun x => (hv x).2) c hc hc1 hn1 hnc hsize
    refine ⟨E, e1, e2, e3, ?_⟩
    intro x
    rw [Bool.eq_iff_iff, e4 x]
    simp
  · rintro ⟨E, e1, e2, e3, e4⟩
    have hg : ∀ x : Fin n → Bool, (g x = true ↔ ∃ A ∈ E, ∀ j ∈ A, x j = true) := by
      intro x
      rw [e4 x]
      simp
    obtain ⟨gs, hF, hR, hlen, f, t, hf, ht, hv⟩ := PEqualNP.Outside.L_lib_1578.build_main n g E e1 e2 e3 hg
    obtain ⟨S, hS, hcard⟩ := hmem
    have hEc : E.card ≤ c := by
      rw [← hcard]
      exact PEqualNP.Outside.L_lib_1578.cert_ge n g E e2 e3 hg S hS
    refine ⟨⟨gs, 0⟩, ⟨?_, hR, ⟨f, hf⟩, ⟨t, ht⟩, hv⟩, ?_⟩
    · intro g' hg'
      have := hF g' hg'
      simpa [Set.mem_insert_iff] using this
    · show gs.length ≤ n + c - 2
      omega
