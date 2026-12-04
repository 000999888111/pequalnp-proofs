import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136686

-- Gate elimination from L-meta-10824 (following L-meta-9380), Apache-2.0.
-- b94909b080d5672322943bbc9107581ebd8f1ba8:lean/PEqualNP/Outside/L_meta_10824.lean
-- The helper qualifiers are localized to this theorem.
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w
theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]
theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp
theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]
theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]
def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
variable {n : ℕ}
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅
theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]
theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _
def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L
def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}
def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false
theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj
theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card
theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega
theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g
theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]
def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)
theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega
theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]
inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)
def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false
def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m
def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)
def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)
def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)
def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)
theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)
def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc
theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp
theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)
theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp
theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)
theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega
theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega
theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h
theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj
def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false
theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2
def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]
theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩
theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp
theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj
theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]
theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]
theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega
theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]
theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp
def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false
theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩
theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]
theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def CleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])
def CleanL (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (p : ℕ) (g : Gate), gs[p]? = some g → CleanGate (m + p) g
theorem CleanGate.nok {m : ℕ} {g : Gate} (h : CleanGate m g) : NOk g := by
  rcases h with ⟨h1, j, _, h2⟩ | ⟨h1 | h1, j, k, _, _, h2⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inr rfl)
    · rw [h2]; simp
    · intro _; rw [h2]; simp
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inl rfl
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; exact Or.inr (Or.inl rfl)
    · rw [h2]; simp
    · intro h; rw [h1] at h; cases h
theorem CleanGate.lt {m : ℕ} {g : Gate} (h : CleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  intro a ha
  rcases h with ⟨_, j, hj, h2⟩ | ⟨_, j, k, hj, hk, h2⟩
  · rw [h2] at ha
    simp at ha
    subst ha; exact hj
  · rw [h2] at ha
    simp at ha
    rcases ha with rfl | rfl
    · exact hj
    · exact hk
theorem clean_nok (m : ℕ) (gs : List Gate) (h : CleanL m gs) : ∀ g ∈ gs, NOk g := by
  intro g hg
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hg
  exact (h p g hp).nok
theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat) (hv : ∀ s ∈ ins, s.Valid m) :
    ∀ g ∈ (simplify op m ins).1, CleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    refine Or.inr ⟨Or.inl rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    refine Or.inr ⟨Or.inr rfl, _, _, ?_, ?_, rfl⟩
    · exact hv _ List.mem_cons_self
    · exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    refine Or.inl ⟨rfl, _, ?_, rfl⟩
    exact hv _ List.mem_cons_self
  · simp at hg
  · simp at hg
theorem toList_getElem? {α : Type} (o : Option α) (k : ℕ) (a : α)
    (h : o.toList[k]? = some a) : k = 0 ∧ a ∈ o := by
  cases o with
  | none => simp at h
  | some b =>
    cases k with
    | zero => simp at h; simp [h]
    | succ k => simp at h
theorem clean_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro w acc _ _ h; exact h
  | cons g gs ih =>
    intro w acc hok hinv hcl
    have hinv' : Inv n y (wiresFrom [g] w) (elimStep n acc g) :=
      inv_elim n y hy [g] w acc (fun g' hg' => hok g' (by simp at hg'; simp [hg'])) hinv
    refine ih _ (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')) hinv' ?_
    intro p g' hp
    have hp' : (acc.2 ++ (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)[p]? = some g' := hp
    by_cases hlt : p < acc.2.length
    · rw [List.getElem?_append_left hlt] at hp'
      exact hcl p g' hp'
    · rw [List.getElem?_append_right (by omega)] at hp'
      obtain ⟨h0, hmem⟩ := toList_getElem? _ _ _ hp'
      have hpl : p = acc.2.length := by omega
      rw [hpl]
      exact simplify_clean _ _ _ (fun s hs => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        exact (hinv.2 a).1) g' hmem
def HasClean (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), CleanL n gs ∧ gs.length ≤ s ∧
    ∀ x : Fin n → Bool, (wiresFrom gs (List.ofFn x)).getD o false = f x
def idStats (n : ℕ) : List Stat := List.ofFn (fun i : Fin n => Stat.wire i)
theorem inv_id (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (idStats n, []) := by
  refine ⟨by simp [idStats], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [idStats, hlt, Stat.Valid, Stat.val, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [idStats]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
theorem clean_of (n : ℕ) (f : (Fin n → Bool) → Bool) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) : HasClean n f s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  have hok : ∀ g ∈ C.gates, Ok g := ok
  set acc := elim n C.gates (idStats n, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ hok (inv_id n y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y)) = f y := by
    intro y
    rw [((hinv y).2 C.output).2, ← hev y]; rfl
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    refine ⟨acc.2, j, ?_, ?_, ?_⟩
    · exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) C.gates _ _ hok
        (inv_id n _) (by intro p g hp; simp at hp)
    · have := elim_len n C.gates (idStats n, [])
      rw [← hacc] at this
      simp only [List.length_nil, zero_add] at this
      omega
    · intro y
      have := hval y
      rw [hst] at this
      exact this
theorem getD_ofFn {α : Type} (m : ℕ) (F : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn F).getD j d = F j := by
  simp
def statAt (n : ℕ) (i : Fin (n + 1)) (b : Bool) : List Stat :=
  List.ofFn (Fin.insertNth i (Stat.const b) (fun k : Fin n => Stat.wire k) : Fin (n + 1) → Stat)
theorem statAt_length (n : ℕ) (i : Fin (n + 1)) (b : Bool) : (statAt n i b).length = n + 1 := by
  simp [statAt]
theorem statAt_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) :
    (statAt n i b).getD i (Stat.const false) = Stat.const b := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_same]
theorem statAt_above (n : ℕ) (i : Fin (n + 1)) (b : Bool) (k : Fin n) :
    (statAt n i b).getD (i.succAbove k) (Stat.const false) = Stat.wire k := by
  rw [statAt, getD_ofFn, Fin.insertNth_apply_succAbove]
theorem inv_at (n : ℕ) (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool))
      (statAt n i b, []) := by
  refine ⟨by simp [statAt], ?_⟩
  have key : ∀ j : Fin (n + 1),
      ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [statAt_at, getD_ofFn, Fin.insertNth_apply_same]
      exact ⟨trivial, rfl⟩
    · rw [statAt_above, getD_ofFn, Fin.insertNth_apply_succAbove]
      refine ⟨?_, ?_⟩
      · show (k : ℕ) < n + 0
        have := k.isLt
        omega
      · show (List.ofFn y).getD k false = y k
        exact getD_ofFn n y false k
  intro j
  by_cases hlt : j < n + 1
  · exact key ⟨j, hlt⟩
  · show ((statAt n i b).getD j (Stat.const false)).Valid (n + 0) ∧
      ((statAt n i b).getD j (Stat.const false)).val (List.ofFn y)
        = (List.ofFn (Fin.insertNth i b y : Fin (n + 1) → Bool)).getD j false
    rw [List.getD_eq_default _ _ (by rw [statAt_length]; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩
def stF (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Stat :=
  (elim n gs (statAt n i b, [])).1.getD a (Stat.const false)
theorem stF_self (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) :
    stF n gs i b i = Stat.const b := by
  show (elim n gs (statAt n i b, [])).1.getD i (Stat.const false) = _
  rw [elim_getD n i _ gs _ (by
    show (i : ℕ) < (statAt n i b).length
    rw [statAt_length]; exact i.isLt)]
  exact statAt_at n i b
theorem split_at {α : Type} : ∀ (l : List α) (p : ℕ) (g : α), l[p]? = some g →
    ∃ pre post, l = pre ++ g :: post ∧ pre.length = p := by
  intro l
  induction l with
  | nil => intro p g h; simp at h
  | cons x l ih =>
    intro p g h
    cases p with
    | zero =>
      simp at h
      subst h
      exact ⟨[], l, rfl, rfl⟩
    | succ p =>
      simp at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih p g h
      exact ⟨x :: pre, post, rfl, rfl⟩
theorem elim_split_getD (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a ≤ acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elimStep n (elim n pre acc) g).1.getD a d := by
  rw [elim_append, elim_cons, elim_getD n a d post _ (by
    show a < ((elim n pre acc).1 ++ [_]).length
    rw [List.length_append, elim_fst_len, List.length_singleton]; omega)]
theorem elim_split_getD_lt (n : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (acc : List Stat × List Gate) (a : ℕ) (d : Stat) (h : a < acc.1.length + pre.length) :
    (elim n (pre ++ g :: post) acc).1.getD a d = (elim n pre acc).1.getD a d := by
  rw [elim_split_getD n pre g post acc a d (le_of_lt h)]
  show ((elim n pre acc).1 ++ [_]).getD a d = _
  exact getD_snoc_ne _ _ _ _ (by rw [elim_fst_len]; omega)
theorem const_of_read (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hg : NOk g) (a : ℕ) (ha : a ∈ g.inputs)
    (hlt : a < acc.1.length + p)
    (hc : (elim n gs acc).1.getD a (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elim n gs acc).1.getD (acc.1.length + p) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  rw [elim_split_getD_lt n pre g post acc a _ hlt] at hc
  obtain ⟨c, hc'⟩ := elimStep_const n (elim n pre acc) g hg a ha hc
  refine ⟨c, ?_⟩
  rw [elim_split_getD n pre g post acc _ _ (le_refl _)]
  rw [elim_fst_len] at hc'
  exact hc'
theorem elim_count (n : ℕ) (acc : List Stat × List Gate) : ∀ gs : List Gate,
    (∀ g ∈ gs, NOk g) → ∀ S : Finset ℕ,
    (∀ p ∈ S, ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, a < acc.1.length + p ∧
        ∃ c, (elim n gs acc).1.getD a (Stat.const false) = Stat.const c) →
      (elim n gs acc).2.length + S.card ≤ acc.2.length + gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ S hS
    have hE : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨g, hg, _⟩ := hS p hp
      simp at hg
    subst hE
    simp [elim]
  | append_singleton gs g ih =>
    intro hok S hS
    have hstep : elim n (gs ++ [g]) acc = elimStep n (elim n gs acc) g := by
      rw [elim_append]; rfl
    have hpre : ∀ (a : ℕ) (d : Stat), a < acc.1.length + gs.length →
        (elim n (gs ++ [g]) acc).1.getD a d = (elim n gs acc).1.getD a d :=
      fun a d h => elim_split_getD_lt n gs g [] acc a d h
    have hok' : ∀ g' ∈ gs, NOk g' := fun g' h => hok g' (List.mem_append_left _ h)
    have ih' := ih hok' (S.erase gs.length) (by
      intro p hp
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.1 hp
      obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS p hpS
      have hpl : p < gs.length := by
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hg'
        rw [List.length_append, List.length_singleton] at h1
        omega
      rw [List.getElem?_append_left hpl] at hg'
      rw [hpre a _ (by omega)] at hc
      exact ⟨g', hg', a, ha, hlt, c, hc⟩)
    rw [hstep, List.length_append, List.length_singleton]
    by_cases hin : gs.length ∈ S
    · obtain ⟨g', hg', a, ha, hlt, c, hc⟩ := hS _ hin
      have hgg : g' = g := by
        rw [List.getElem?_concat_length] at hg'
        exact (Option.some.inj hg').symm
      subst hgg
      rw [hpre a _ hlt] at hc
      have h2 := elimStep_none n (elim n gs acc) g' (hok g' (by simp)) a ha c hc
      have hcard := Finset.card_erase_of_mem hin
      have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hin⟩
      omega
    · have h2 : (elimStep n (elim n gs acc) g).2.length ≤ (elim n gs acc).2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + (elim n gs acc).2.length)
          (g.inputs.map fun i => (elim n gs acc).1.getD i (Stat.const false))).1
        omega
      rw [Finset.erase_eq_of_notMem hin] at ih'
      omega
theorem supp_B (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) : ∀ gs : List Gate,
    (∀ p g, gs[p]? = some g → ¬ B (m + p) → ∀ a ∈ g.inputs, ¬ B a) →
    ∀ j, ¬ B j → i ∉ (suppsFrom gs (inputSupps m)).getD j ∅ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j hj
    show i ∉ (inputSupps m).getD j ∅
    by_cases hlt : j < m
    · rw [inputSupps_getD m j hlt, Finset.mem_singleton]
      intro e
      apply hj
      have e' : (i : ℕ) = j := congrArg Fin.val e
      rw [← e']; exact hi
    · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp
  | append_singleton gs g ih =>
    intro h j hj
    have ih' := ih (fun p g' hp => h p g' (by
      obtain ⟨hpl, _⟩ := List.getElem?_eq_some_iff.1 hp
      rw [List.getElem?_append_left hpl]; exact hp))
    have hs : suppsFrom (gs ++ [g]) (inputSupps m) = suppsFrom gs (inputSupps m)
        ++ [gateSupp (suppsFrom gs (inputSupps m)) g] := by
      rw [suppsFrom_append]; rfl
    have hl : (suppsFrom gs (inputSupps m)).length = m + gs.length := by
      rw [length_suppsFrom]; simp [inputSupps]
    rw [hs]
    by_cases hjl : j = m + gs.length
    · subst hjl
      rw [getD_snoc_len _ _ _ _ hl]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp _ g _).1 hmem
      exact ih' a (h gs.length g List.getElem?_concat_length hj a ha) hia
    · rw [getD_snoc_ne _ _ _ _ (by rw [hl]; exact hjl)]
      exact ih' j hj
theorem exists_reader (m : ℕ) (i : Fin m) (B : ℕ → Prop) (hi : B i) (gs : List Gate) (o : ℕ)
    (ho : ¬ B o) (hdep : i ∈ (suppsFrom gs (inputSupps m)).getD o ∅) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (m + p) ∧ ∃ a ∈ g.inputs, B a := by
  by_contra hno
  exact supp_B m i B hi gs
    (fun p g hp hB a ha hBa => hno ⟨p, g, hp, hB, a, ha, hBa⟩) o ho hdep
def RC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (p : ℕ) : Prop :=
  ∃ g, gs[p]? = some g ∧ ∃ a ∈ g.inputs, ∃ c, stF n gs i b a = Stat.const c
end Maj.Helpers
namespace Maj.Helpers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def vl {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) : Bool :=
  (wiresFrom gs (List.ofFn u)).getD j false
theorem vl_input {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (j : ℕ) (h : j < k) :
    vl gs u j = u ⟨j, h⟩ := by
  unfold vl
  rw [getD_wiresFrom gs _ j (by simpa using h)]
  exact getD_ofFn k u false ⟨j, h⟩
theorem vl_gate {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) :
    vl gs u (k + p) = g.op.eval (g.inputs.map (vl gs u)) := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hwl : (wiresFrom pre (List.ofFn u)).length = k + pre.length := by
    rw [length_wiresFrom]; simp
  have e : wiresFrom (pre ++ g :: post) (List.ofFn u)
      = wiresFrom post (wiresFrom pre (List.ofFn u) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have full : ∀ j, j < k + pre.length →
      (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false
        = (wiresFrom pre (List.ofFn u)).getD j false := by
    intro j hj
    rw [e, getD_wiresFrom _ _ j (by simp [hwl]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
      = g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn u)).getD i false) := by
    rw [e, getD_wiresFrom _ _ _ (by simp [hwl]), getD_snoc_len _ _ _ _ hwl]
  show (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD (k + pre.length) false
    = g.op.eval (g.inputs.map fun j => (wiresFrom (pre ++ g :: post) (List.ofFn u)).getD j false)
  rw [top]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact (full a (hlt a ha)).symm
theorem vl_congr {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool) (p : ℕ)
    (g : Gate) (hp : gs[p]? = some g) (h : ∀ a ∈ g.inputs, vl gs u a = vl gs u' a) :
    vl gs u (k + p) = vl gs u' (k + p) := by
  rw [vl_gate gs hcl u p g hp, vl_gate gs hcl u' p g hp]
  congr 1
  exact List.map_congr_left h
theorem vl_abs {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (w : ℕ)
    (hw : w ∈ g.inputs) (hv : vl gs u w = fixBit g) : vl gs u (k + p) = fixBit g := by
  rw [vl_gate gs hcl u p g hp]
  rcases hop with h | h
  · have hf : fixBit g = false := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).all id = false
    rw [List.all_eq_false]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
  · have hf : fixBit g = true := by simp [fixBit, h]
    rw [hf] at hv ⊢
    rw [h]
    show (g.inputs.map (vl gs u)).any id = true
    rw [List.any_eq_true]
    exact ⟨vl gs u w, List.mem_map.2 ⟨w, hw, rfl⟩, by simp [hv]⟩
theorem agree_B {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u u' : Fin k → Bool)
    (B : ℕ → Prop) (L : ℕ) (hin : ∀ j, j < k → ¬ B j → vl gs u j = vl gs u' j)
    (hstep : ∀ p g, gs[p]? = some g → k + p < L → ¬ B (k + p) → (∃ a ∈ g.inputs, B a) →
      (∀ j, j < k + p → ¬ B j → vl gs u j = vl gs u' j) → vl gs u (k + p) = vl gs u' (k + p)) :
    ∀ j, j < L → ¬ B j → vl gs u j = vl gs u' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjL hB
    by_cases hjk : j < k
    · exact hin j hjk hB
    · obtain ⟨p, rfl⟩ : ∃ p, j = k + p := ⟨j - k, by omega⟩
      cases hp : gs[p]? with
      | none =>
        have hlen : gs.length ≤ p := List.getElem?_eq_none_iff.1 hp
        have h1 : ∀ v : Fin k → Bool, vl gs v (k + p) = false := by
          intro v
          unfold vl
          exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
        rw [h1, h1]
      | some g =>
        by_cases hr : ∃ a ∈ g.inputs, B a
        · exact hstep p g hp hjL hB hr (fun j' hj' hB' => ih j' hj' (by omega) hB')
        · exact vl_congr gs hcl u u' p g hp (fun a ha =>
            ih a ((hcl p g hp).lt a ha) (by have := (hcl p g hp).lt a ha; omega)
              (fun hBa => hr ⟨a, ha, hBa⟩))
theorem takes {k : ℕ} (gs : List Gate)
    (hM1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin k → Bool, vl gs u (k + p) = c)
    (w : ℕ) (hw : w < k + gs.length) (c : Bool) : ∃ u : Fin k → Bool, vl gs u w = c := by
  by_cases hwk : w < k
  · exact ⟨fun _ => c, by rw [vl_input gs _ w hwk]⟩
  · obtain ⟨p, rfl⟩ : ∃ p, w = k + p := ⟨w - k, by omega⟩
    have hpl : p < gs.length := by omega
    by_contra hno
    apply hM1 p gs[p] (List.getElem?_eq_getElem hpl) (!c)
    intro u
    have h := fun h => hno ⟨u, h⟩
    revert h
    cases vl gs u (k + p) <;> cases c <;> simp
theorem gate_eq {gs : List Gate} {p q : ℕ} {g g' : Gate} (h : gs[p]? = some g)
    (h' : gs[q]? = some g') (e : p = q) : g = g' := by
  subst e
  rw [h] at h'
  exact Option.some.inj h'
theorem two_inputs {m : ℕ} {g : Gate} (hg : CleanGate m g) (a b w : ℕ) (ha : a ∈ g.inputs)
    (hb : b ∈ g.inputs) (hab : a ≠ b) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
  rcases hg with ⟨_, j, _, hin⟩ | ⟨_, j, k, _, _, hin⟩ <;> rw [hin] at ha hb hw <;>
    simp at ha hb hw <;> omega
theorem drop_core (k : ℕ) (pre : List Gate) (g : Gate) (post : List Gate)
    (hcl : CleanL k (pre ++ g :: post)) (o : ℕ) (S : Stat)
    (hS : ∀ y : Fin k → Bool, S.Valid (k + (elim k pre (idStats k, [])).2.length) ∧
      S.val (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y))
        = vl (pre ++ g :: post) y (k + pre.length))
    (hnc : ∃ y y' : Fin k → Bool, vl (pre ++ g :: post) y o ≠ vl (pre ++ g :: post) y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ (pre ++ g :: post).length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl (pre ++ g :: post) y o := by
  have hok : ∀ g' ∈ pre ++ g :: post, Ok g' := fun g' hg' => (clean_nok _ _ hcl g' hg').1
  have hokpre : ∀ g' ∈ pre, Ok g' := fun g' h => hok g' (List.mem_append_left _ h)
  have hokpost : ∀ g' ∈ post, Ok g' :=
    fun g' h => hok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have inv1 : ∀ y : Fin k → Bool, Inv k (List.ofFn y) (wiresFrom pre (List.ofFn y))
      (elim k pre (idStats k, [])) :=
    fun y => inv_elim k _ (by simp) pre _ _ hokpre (inv_id k y)
  have hwl : ∀ y : Fin k → Bool, (wiresFrom pre (List.ofFn y)).length = k + pre.length := by
    intro y; rw [length_wiresFrom]; simp
  have hfull : ∀ y : Fin k → Bool, wiresFrom (pre ++ g :: post) (List.ofFn y)
      = wiresFrom post (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)]) := by
    intro y; rw [wiresFrom_append]; rfl
  have hgv : ∀ y : Fin k → Bool, vl (pre ++ g :: post) y (k + pre.length)
      = g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false) := by
    intro y
    show (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD (k + pre.length) false = _
    rw [hfull, getD_wiresFrom _ _ _ (by simp [hwl y]), getD_snoc_len _ _ _ _ (hwl y)]
  have inv2 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom pre (List.ofFn y) ++
        [g.op.eval (g.inputs.map fun a => (wiresFrom pre (List.ofFn y)).getD a false)])
      ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2) := by
    intro y
    obtain ⟨hl, hi⟩ := inv1 y
    refine ⟨by simp [hl], ?_⟩
    intro a
    show (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).Valid
        (k + (elim k pre (idStats k, [])).2.length) ∧
      (((elim k pre (idStats k, [])).1 ++ [S]).getD a (Stat.const false)).val
        (wiresFrom (elim k pre (idStats k, [])).2 (List.ofFn y)) = _
    by_cases hal : a = (elim k pre (idStats k, [])).1.length
    · rw [hal, getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨(hS y).1, by rw [(hS y).2, hgv]⟩
    · rw [getD_snoc_ne _ _ _ _ hal, getD_snoc_ne _ _ _ _ (by omega)]
      exact hi a
  have inv3 : ∀ y : Fin k → Bool, Inv k (List.ofFn y)
      (wiresFrom (pre ++ g :: post) (List.ofFn y))
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)) := by
    intro y
    rw [hfull]
    exact inv_elim k _ (by simp) post _ _ hokpost (inv2 y)
  have hc1 : CleanL k (elim k pre (idStats k, [])).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) pre _ _ hokpre (inv_id k _)
      (by intro p g' hp; simp at hp)
  have hc3 : CleanL k
      (elim k post ((elim k pre (idStats k, [])).1 ++ [S], (elim k pre (idStats k, [])).2)).2 :=
    clean_elim k (List.ofFn fun _ : Fin k => false) (by simp) post _ _ hokpost (inv2 _) hc1
  have hlen : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).2.length + 1 ≤ (pre ++ g :: post).length := by
    have h1 : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).2.length
        ≤ (elim k pre (idStats k, [])).2.length + post.length := elim_len k post _
    have h2 : (elim k pre (idStats k, [])).2.length ≤ 0 + pre.length :=
      elim_len k pre (idStats k, [])
    simp only [List.length_append, List.length_cons]
    omega
  have hval : ∀ y : Fin k → Bool,
      ((elim k post ((elim k pre (idStats k, [])).1 ++ [S],
        (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false)).val
        (wiresFrom (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
          (elim k pre (idStats k, [])).2)).2 (List.ofFn y))
      = vl (pre ++ g :: post) y o := fun y => ((inv3 y).2 o).2
  cases hst : (elim k post ((elim k pre (idStats k, [])).1 ++ [S],
      (elim k pre (idStats k, [])).2)).1.getD o (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]
    rfl
  | wire j =>
    refine ⟨_, j, hc3, hlen, ?_⟩
    intro y
    have h := hval y
    rw [hst] at h
    exact h
theorem drop_alias (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p j : ℕ) (hp : p < gs.length)
    (hj : j < k + p) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = vl gs y j)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  apply drop_core k pre g post hcl o ((elim k pre (idStats k, [])).1.getD j (Stat.const false))
    ?_ hnc
  intro y
  have hokpre : ∀ g' ∈ pre, Ok g' :=
    fun g' h => (clean_nok _ _ hcl g' (List.mem_append_left _ h)).1
  have inv1 := inv_elim k (List.ofFn y) (by simp) pre _ _ hokpre (inv_id k y)
  refine ⟨(inv1.2 j).1, ?_⟩
  rw [(inv1.2 j).2, heq y]
  show (wiresFrom pre (List.ofFn y)).getD j false
    = (wiresFrom (pre ++ g :: post) (List.ofFn y)).getD j false
  rw [wiresFrom_append, getD_wiresFrom (g :: post) (wiresFrom pre (List.ofFn y)) j
    (by rw [length_wiresFrom]; simp; omega)]
theorem drop_const (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (c : Bool)
    (hp : p < gs.length) (heq : ∀ y : Fin k → Bool, vl gs y (k + p) = c)
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hg
  exact drop_core k pre g post hcl o (Stat.const c) (fun y => ⟨trivial, (heq y).symm⟩) hnc
abbrev ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth i b y
def passG (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) : List Gate :=
  (elim n gs (statAt n i b, [])).2
def IsC (n : ℕ) (gs : List Gate) (i : Fin (n + 1)) (b : Bool) (a : ℕ) : Prop :=
  ∃ c, stF n gs i b a = Stat.const c
theorem inv_stF (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (y : Fin n → Bool) :
    Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (ins i b y))) (elim n gs (statAt n i b, [])) :=
  inv_elim n _ (by simp) gs _ _ (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b y)
theorem st_val_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j : ℕ) (c : Bool) (h : stF n gs i b j = Stat.const c) (y : Fin n → Bool) :
    vl gs (ins i b y) j = c := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.const c from h] at h1
  exact h1.symm
theorem st_val_wire (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (j q : ℕ) (h : stF n gs i b j = Stat.wire q) (y : Fin n → Bool) :
    vl gs (ins i b y) j = vl (passG n gs i b) y q := by
  have h1 := ((inv_stF n gs hcl i b y).2 j).2
  rw [show (elim n gs (statAt n i b, [])).1.getD j (Stat.const false) = Stat.wire q from h] at h1
  exact h1.symm
theorem st_gate (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ t, stF n gs i b (n + 1 + p)
      = (simplify g.op (n + t) (g.inputs.map (stF n gs i b))).2 := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  refine ⟨(elim n pre (statAt n i b, [])).2.length, ?_⟩
  have e1 : stF n (pre ++ g :: post) i b (n + 1 + pre.length)
      = (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false) :=
    elim_split_getD n pre g post _ _ _ (by rw [hL])
  have e2 : (elimStep n (elim n pre (statAt n i b, [])) g).1.getD (n + 1 + pre.length)
        (Stat.const false)
      = (simplify g.op (n + (elim n pre (statAt n i b, [])).2.length)
          (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))).2 :=
    getD_snoc_len _ _ _ _ (by rw [elim_fst_len, hL])
  have e3 : (g.inputs.map fun a => (elim n pre (statAt n i b, [])).1.getD a (Stat.const false))
      = g.inputs.map (stF n (pre ++ g :: post) i b) :=
    List.map_congr_left (fun a ha =>
      (elim_split_getD_lt n pre g post _ a _ (by rw [hL]; exact hlt a ha)).symm)
  rw [e1, e2, e3]
theorem simp_allconst (op : GateOp) (t : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (h : ∀ s ∈ ins, ∃ c, s = Stat.const c) : ∃ c, (simplify op t ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      obtain ⟨c', rfl⟩ := h d (by simp)
      exact ⟨_, rfl⟩
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨c, rfl⟩ := h a (by simp)
      exact ⟨_, rfl⟩
theorem simp_fresh (g : Gate) (m : ℕ) (hg : CleanGate m g) (t : ℕ) (F : ℕ → Stat)
    (h : ∀ a ∈ g.inputs, ∀ c, F a ≠ Stat.const c) :
    (simplify g.op t (g.inputs.map F)).2 = Stat.wire t := by
  rcases hg with ⟨hop, j, _, hin⟩ | ⟨hop | hop, j, k, _, _, hin⟩
  · have h1 := h j (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q => simp [simplify, simpNot, hF]
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpAnd, hF, hF']
  · have h1 := h j (by rw [hin]; simp)
    have h2 := h k (by rw [hin]; simp)
    rw [hop, hin]
    cases hF : F j with
    | const c => exact absurd hF (h1 c)
    | wire q =>
      cases hF' : F k with
      | const c => exact absurd hF' (h2 c)
      | wire q' => simp [simplify, simpOr, hF, hF']
theorem st_allconst (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, IsC n gs i b a) : IsC n gs i b (n + 1 + p) := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  have hn := (hcl p g hp).nok
  obtain ⟨c, hc⟩ := simp_allconst g.op (n + t) (g.inputs.map (stF n gs i b)) hn.1.1
    (by simpa using hn.1.2) (by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
      exact h a ha)
  exact ⟨c, by rw [ht]; exact hc⟩
theorem st_fresh (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (h : ∀ a ∈ g.inputs, ∀ c, stF n gs i b a ≠ Stat.const c) :
    ∃ q, n ≤ q ∧ stF n gs i b (n + 1 + p) = Stat.wire q := by
  obtain ⟨t, ht⟩ := st_gate n gs hcl i b p g hp
  exact ⟨n + t, by omega, by rw [ht]; exact simp_fresh g _ (hcl p g hp) _ _ h⟩
theorem rc_of_const (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (hc : IsC n gs i b (n + 1 + p)) :
    RC n gs i b p := by
  by_contra hno
  obtain ⟨q, _, hq⟩ := st_fresh n gs hcl i b p g hp
    (fun a ha c' hc' => hno ⟨g, hp, a, ha, c', hc'⟩)
  obtain ⟨c, hc⟩ := hc
  rw [hq] at hc
  cases hc
theorem const_read (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs)
    (hc : stF n gs i b a = Stat.const (fixBit g)) : IsC n gs i b (n + 1 + p) := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have h := const_of_read n gs (statAt n i b, []) p g hp ((hcl p g hp).nok) a ha
    (by rw [hL]; exact (hcl p g hp).lt a ha) hc
  rw [hL] at h
  exact h
theorem st_shape (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (b : Bool)
    (p : ℕ) (g : Gate) (hp : gs[p]? = some g) (a : ℕ) (ha : a ∈ g.inputs) (c : Bool)
    (hc : stF n gs i b a = Stat.const c) (hn : ∀ c', stF n gs i b (n + 1 + p) ≠ Stat.const c') :
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ c ≠ fixBit g ∧
      ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
  have hw : ∃ w ∈ g.inputs, ∀ c', stF n gs i b w ≠ Stat.const c' := by
    by_contra hno
    obtain ⟨c', hc'⟩ := st_allconst n gs hcl i b p g hp (fun a' ha' => by
      by_contra h'
      exact hno ⟨a', ha', fun c' hc' => h' ⟨c', hc'⟩⟩)
    exact hn c' hc'
  refine ⟨?_, ?_, hw⟩
  · rcases hcl p g hp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · exfalso
      obtain ⟨w, hw1, hw2⟩ := hw
      have e1 : w = j := by rw [hin] at hw1; simpa using hw1
      have e2 : a = j := by rw [hin] at ha; simpa using ha
      exact hw2 c (by rw [e1, ← e2]; exact hc)
    · exact hop
  · intro e
    obtain ⟨c', hc'⟩ := const_read n gs hcl i b p g hp a ha (by rw [← e]; exact hc)
    exact hn c' hc'
theorem four_count (n : ℕ) (gs : List Gate) (hcl : CleanL (n + 1) gs) (i : Fin (n + 1))
    (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    (passG n gs i b).length + 4 ≤ gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) {p1, p2, p3, p4} (by
    intro p hp
    have hR : RC n gs i b p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨g, hg, a, ha, c, hc⟩ := hR
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rw [hcard] at hcount
  simpa [passG] using hcount
def Red (n : ℕ) (gs : List Gate) (o : ℕ) : Prop :=
  ∃ (i : Fin (n + 1)) (b : Bool) (gs' : List Gate) (o' : ℕ), CleanL n gs' ∧
    gs'.length + 4 ≤ gs.length ∧ ∀ y : Fin n → Bool, vl gs' y o' = vl gs (ins i b y) o
structure Min (n : ℕ) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL (n + 1) gs
  hdep : ∀ (i : Fin (n + 1)) (u : Fin (n + 1) → Bool),
    vl gs (Function.update u i (!u i)) o ≠ vl gs u o
  hnc : ∀ (i : Fin (n + 1)) (b : Bool), ∃ y y' : Fin n → Bool,
    vl gs (ins i b y) o ≠ vl gs (ins i b y') o
  m1 : ∀ p g, gs[p]? = some g → ∀ c, ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = c
  m2 : ∀ p g, gs[p]? = some g → ∀ j, j < n + 1 + p →
    ¬ ∀ u : Fin (n + 1) → Bool, vl gs u (n + 1 + p) = vl gs u j
  nored : ¬ Red n gs o
section S1
variable {n : ℕ} {gs : List Gate} {o : ℕ}
theorem Min.out (M : Min n gs o) (i : Fin (n + 1)) (b c : Bool) :
    stF n gs i b o ≠ Stat.const c := by
  intro h
  obtain ⟨y, y', hne⟩ := M.hnc i b
  exact hne ((st_val_const n gs M.hcl i b o c h y).trans
    (st_val_const n gs M.hcl i b o c h y').symm)
theorem Min.pass (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) :
    ∃ j, CleanL n (passG n gs i b) ∧
      ∀ y : Fin n → Bool, vl (passG n gs i b) y j = vl gs (ins i b y) o := by
  cases hst : stF n gs i b o with
  | const c => exact absurd hst (M.out i b c)
  | wire j =>
    refine ⟨j, ?_, fun y => (st_val_wire n gs M.hcl i b o j hst y).symm⟩
    exact clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
      (fun g hg => (clean_nok _ gs M.hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
theorem Min.nf4 (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2)
    (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    False := by
  obtain ⟨j, hc, he⟩ := M.pass i b
  exact M.nored ⟨i, b, _, j, hc,
    four_count n gs M.hcl i b p1 p2 p3 p4 h12 h13 h14 h23 h24 h34 h1 h2 h3 h4, he⟩
theorem Min.reader (M : Min n gs o) (i : Fin (n + 1)) (B : ℕ → Prop) (hi : B i) (ho : ¬ B o) :
    ∃ p g, gs[p]? = some g ∧ ¬ B (n + 1 + p) ∧ ∃ a ∈ g.inputs, B a := by
  apply exists_reader (n + 1) i B hi gs o ho
  by_contra hns
  refine M.hdep i (fun _ => false) ?_
  exact (agree_wiresFrom (Function.update (fun _ => false) i (!false)) (fun _ => false) gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ i := fun e => hns (e ▸ hk)
      simp [Function.update_of_ne this])
theorem Min.cb (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (B : ℕ → Prop) (hi : B i)
    (hB : ∀ a, B a → IsC n gs i b a) :
    ∃ h1 h2, h1 ≠ h2 ∧ ¬ B (n + 1 + h1) ∧ ¬ B (n + 1 + h2) ∧ RC n gs i b h1 ∧ RC n gs i b h2 := by
  have ho : ¬ B o := fun h => by
    obtain ⟨c, hc⟩ := hB o h
    exact M.out i b c hc
  obtain ⟨h1, g1, hg1, hB1, a1, ha1, hBa1⟩ := M.reader i B hi ho
  have r1 : RC n gs i b h1 := ⟨g1, hg1, a1, ha1, hB a1 hBa1⟩
  by_cases hex : ∃ h2 g2, h2 ≠ h1 ∧ gs[h2]? = some g2 ∧ ¬ B (n + 1 + h2) ∧ ∃ a ∈ g2.inputs, B a
  · obtain ⟨h2, g2, hne, hg2, hB2, a2, ha2, hBa2⟩ := hex
    exact ⟨h1, h2, Ne.symm hne, hB1, hB2, r1, ⟨g2, hg2, a2, ha2, hB a2 hBa2⟩⟩
  by_cases hc1 : IsC n gs i b (n + 1 + h1)
  · obtain ⟨h2, g2, hg2, hB2, a2, ha2, hBa2⟩ := M.reader i (fun a => B a ∨ a = n + 1 + h1)
      (Or.inl hi) (fun h => h.elim ho (fun e => by
        obtain ⟨c, hc⟩ := hc1
        exact M.out i b c (by rw [e]; exact hc)))
    have hB2' : ¬ (B (n + 1 + h2) ∨ n + 1 + h2 = n + 1 + h1) := hB2
    have hBa2' : B a2 ∨ a2 = n + 1 + h1 := hBa2
    refine ⟨h1, h2, fun e => hB2' (Or.inr (by rw [e])), hB1, fun h => hB2' (Or.inl h), r1,
      g2, hg2, a2, ha2, ?_⟩
    rcases hBa2' with h | h
    · exact hB a2 h
    · rw [h]; exact hc1
  · exfalso
    obtain ⟨c1, hc1'⟩ := hB a1 hBa1
    obtain ⟨hop, _, w, hw, hwn⟩ := st_shape n gs M.hcl i b h1 g1 hg1 a1 ha1 c1 hc1'
      (fun c' h => hc1 ⟨c', h⟩)
    have hBw : ¬ B w := fun h => by
      obtain ⟨c, hc⟩ := hB w h
      exact hwn c hc
    have hwlt : w < n + 1 + h1 := (M.hcl h1 g1 hg1).lt w hw
    have hl1 : h1 < gs.length := (List.getElem?_eq_some_iff.1 hg1).1
    obtain ⟨u, hu⟩ := takes gs M.m1 w (by omega) (fixBit g1)
    apply M.hdep i u
    refine agree_B gs M.hcl _ _ B (o + 1) ?_ ?_ o (by omega) ho
    · intro j hj hBj
      rw [vl_input gs _ j hj, vl_input gs _ j hj]
      exact Function.update_of_ne
        (fun e => hBj (by rw [show j = (i : ℕ) from congrArg Fin.val e]; exact hi)) _ _
    · intro p g hp _ hBp hr hear
      obtain ⟨a, ha, hBa⟩ := hr
      have hp1 : p = h1 := by
        by_contra hne
        exact hex ⟨p, g, hne, hp, hBp, a, ha, hBa⟩
      rw [hp1] at hear ⊢
      rw [vl_abs gs M.hcl _ h1 g1 hg1 hop w hw (by rw [hear w hwlt hBw]; exact hu),
        vl_abs gs M.hcl u h1 g1 hg1 hop w hw hu]
theorem Min.one_const (M : Min n gs o) (i : Fin (n + 1)) (b : Bool) (p q : ℕ) (hpq : p ≠ q)
    (gp gq : Gate) (hp : gs[p]? = some gp) (hq : gs[q]? = some gq)
    (cp : IsC n gs i b (n + 1 + p)) (cq : IsC n gs i b (n + 1 + q)) : False := by
  obtain ⟨h1, h2, h12, hB1, hB2, r1, r2⟩ := M.cb i b
    (fun a => a = (i : ℕ) ∨ a = n + 1 + p ∨ a = n + 1 + q) (Or.inl rfl) (by
      intro a ha
      rcases ha with e | e | e
      · rw [e]; exact ⟨b, stF_self n gs i b⟩
      · rw [e]; exact cp
      · rw [e]; exact cq)
  have hB1' : ¬ (n + 1 + h1 = (i : ℕ) ∨ n + 1 + h1 = n + 1 + p ∨ n + 1 + h1 = n + 1 + q) := hB1
  have hB2' : ¬ (n + 1 + h2 = (i : ℕ) ∨ n + 1 + h2 = n + 1 + p ∨ n + 1 + h2 = n + 1 + q) := hB2
  exact M.nf4 i b p q h1 h2 hpq (fun e => hB1' (Or.inr (Or.inl (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inl (by rw [e])))) (fun e => hB1' (Or.inr (Or.inr (by rw [e]))))
    (fun e => hB2' (Or.inr (Or.inr (by rw [e])))) h12
    (rc_of_const n gs M.hcl i b p gp hp cp) (rc_of_const n gs M.hcl i b q gq hq cq) r1 r2
theorem Min.reader_const (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (hr : (i : ℕ) ∈ g.inputs) : IsC n gs i (fixBit g) (n + 1 + p) :=
  const_read n gs M.hcl i _ p g hp i hr (stF_self n gs i _)
theorem Min.no_not (M : Min n gs o) (i : Fin (n + 1)) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hop : g.op = GateOp.not) (hr : (i : ℕ) ∈ g.inputs) : False := by
  have hin : g.inputs = [(i : ℕ)] := by
    rcases M.hcl p g hp with ⟨_, j, _, hin⟩ | ⟨h, _⟩
    · rw [hin] at hr
      have e : (i : ℕ) = j := by simpa using hr
      rw [hin, e]
    · rcases h with h | h <;> rw [hop] at h <;> cases h
  have hN : ∀ b, IsC n gs i b (n + 1 + p) := fun b =>
    st_allconst n gs M.hcl i b p g hp (fun a ha => by
      rw [hin] at ha
      have e : a = (i : ℕ) := by simpa using ha
      rw [e]; exact ⟨b, stF_self n gs i b⟩)
  have hNv : ∀ b, stF n gs i b (n + 1 + p) = Stat.const (!b) := by
    intro b
    obtain ⟨c, hc⟩ := hN b
    have h1 := st_val_const n gs M.hcl i b (n + 1 + p) c hc (fun _ => false)
    have h2 : vl gs (ins i b fun _ => false) (i : ℕ) = b := by
      rw [vl_input gs _ i i.isLt]; simp [ins]
    have h3 : c = !b := by
      rw [← h1, vl_gate gs M.hcl _ p g hp, hop, hin]
      simp [GateOp.eval, h2]
    rw [hc, h3]
  have ho : ¬ (o = (i : ℕ) ∨ o = n + 1 + p) := by
    intro h
    rcases h with e | e
    · exact M.out i false false (by rw [e]; exact stF_self n gs i false)
    · exact M.out i false _ (by rw [e]; exact hNv false)
  obtain ⟨q, gq, hq, hBq, a, ha, hBa⟩ :=
    M.reader i (fun a => a = (i : ℕ) ∨ a = n + 1 + p) (Or.inl rfl) ho
  have hBq' : ¬ (n + 1 + q = (i : ℕ) ∨ n + 1 + q = n + 1 + p) := hBq
  have hBa' : a = (i : ℕ) ∨ a = n + 1 + p := hBa
  have hpq : p ≠ q := fun e => hBq' (Or.inr (by rw [e]))
  have hcq : ∃ b, IsC n gs i b (n + 1 + q) := by
    rcases hBa' with e | e
    · exact ⟨fixBit gq, M.reader_const i q gq hq (e ▸ ha)⟩
    · refine ⟨!fixBit gq, const_read n gs M.hcl i _ q gq hq (n + 1 + p) (e ▸ ha) ?_⟩
      rw [hNv]; simp
  obtain ⟨b0, hb0⟩ := hcq
  exact M.one_const i b0 p q hpq g gq hp hq (hN b0) hb0
theorem Min.forced (M : Min n gs o) (X : Fin (n + 1)) (p q : ℕ) (gp : Gate)
    (hp : gs[p]? = some gp) (hXp : (X : ℕ) ∈ gp.inputs)
    (hR : ∀ p' g', gs[p']? = some g' → (X : ℕ) ∈ g'.inputs → p' = p ∨ p' = q)
    (hqo : o ≠ n + 1 + q) (u : Fin (n + 1) → Bool)
    (hq : vl gs (Function.update u X (!u X)) (n + 1 + q) = vl gs u (n + 1 + q) ∨
      ∀ (p' : ℕ) (g' : Gate), gs[p']? = some g' → (n + 1 + q) ∉ g'.inputs) :
    vl gs u (n + 1 + p) = u X := by
  by_contra hne
  have hX : vl gs u X = u X := vl_input gs u X X.isLt
  have hX' : vl gs (Function.update u X (!u X)) X = !u X := by
    rw [vl_input gs _ X X.isLt]; simp
  have key : vl gs (Function.update u X (!u X)) (n + 1 + p) = vl gs u (n + 1 + p) := by
    rcases M.hcl p gp hp with ⟨hopn, _⟩ | ⟨hop, j, k, _, _, hin⟩
    · exact (M.no_not X p gp hp hopn hXp).elim
    · have e1 : ∀ v : Fin (n + 1) → Bool,
          vl gs v (n + 1 + p) = gp.op.eval [vl gs v j, vl gs v k] := by
        intro v
        rw [vl_gate gs M.hcl v p gp hp, hin]
        rfl
      rw [e1 u] at hne
      rw [e1 u, e1 (Function.update u X (!u X))]
      have hjk : (X : ℕ) = j ∨ (X : ℕ) = k := by rw [hin] at hXp; simpa using hXp
      rcases hjk with e | e
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) k = w'
        generalize vl gs u k = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
      · rw [← e, hX] at hne
        rw [← e, hX', hX]
        revert hne
        generalize vl gs (Function.update u X (!u X)) j = w'
        generalize vl gs u j = w
        generalize u X = x
        rcases hop with hop | hop <;> rw [hop] <;> cases x <;> cases w <;> cases w' <;>
          simp [GateOp.eval]
  apply M.hdep X u
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ) ∨ a = n + 1 + q) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ) ∨ j = n + 1 + q) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (Or.inl (congrArg Fin.val e))) _ _
  · intro p' g' hp' _ hB' hr hear
    have hB'' : ¬ (n + 1 + p' = (X : ℕ) ∨ n + 1 + p' = n + 1 + q) := hB'
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) ∨ a = n + 1 + q := hBa
    by_cases hx : (X : ℕ) ∈ g'.inputs
    · rcases hR p' g' hp' hx with e | e
      · rw [e]; exact key
      · exact absurd (Or.inr (by rw [e])) hB''
    · rcases hq with hq | hq
      · apply vl_congr gs M.hcl _ _ p' g' hp'
        intro a' ha'
        by_cases e1 : a' = n + 1 + q
        · rw [e1]; exact hq
        · exact hear a' ((M.hcl p' g' hp').lt a' ha')
            (fun hb => (hb : a' = (X : ℕ) ∨ a' = n + 1 + q).elim (fun e => hx (e ▸ ha')) e1)
      · rcases hBa' with e | e
        · exact absurd (e ▸ ha) hx
        · exact absurd (e ▸ ha) (hq p' g' hp')
  · exact fun (h : o = (X : ℕ) ∨ o = n + 1 + q) => h.elim
      (fun e => M.out X false false (by rw [e]; exact stF_self n gs X false)) hqo
theorem Min.second (M : Min n gs o) (X Y : Fin (n + 1)) (hXY : X ≠ Y) (pG : ℕ) (gG : Gate)
    (hG : gs[pG]? = some gG) (hop : gG.op = GateOp.and ∨ gG.op = GateOp.or)
    (hY : (Y : ℕ) ∈ gG.inputs) :
    ∃ r gr, r ≠ pG ∧ gs[r]? = some gr ∧ (X : ℕ) ∈ gr.inputs := by
  by_contra hno
  have hu : ∀ v : Fin (n + 1) → Bool, v Y = fixBit gG → vl gs v (n + 1 + pG) = fixBit gG :=
    fun v hv => vl_abs gs M.hcl v pG gG hG hop Y hY (by rw [vl_input gs v Y Y.isLt]; exact hv)
  apply M.hdep X (fun _ => fixBit gG)
  refine agree_B gs M.hcl _ _ (fun a => a = (X : ℕ)) (o + 1) ?_ ?_ o (by omega) ?_
  · intro j hj hBj
    have hBj' : ¬ (j = (X : ℕ)) := hBj
    rw [vl_input gs _ j hj, vl_input gs _ j hj]
    exact Function.update_of_ne (fun e => hBj' (congrArg Fin.val e)) _ _
  · intro p g hp _ _ hr _
    obtain ⟨a, ha, hBa⟩ := hr
    have hBa' : a = (X : ℕ) := hBa
    have hpG : p = pG := by
      by_contra hne
      exact hno ⟨p, g, hne, hp, hBa' ▸ ha⟩
    rw [hpG]
    rw [hu _ (by rw [Function.update_of_ne hXY.symm]), hu _ rfl]
  · exact fun (e : o = (X : ℕ)) => M.out X false false (by rw [e]; exact stF_self n gs X false)
end S1
end Maj.Helpers
namespace Maj.Helpers.PermInputs
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m
def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩
def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false
theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)
theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this
theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega
theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]
end Maj.Helpers.PermInputs
namespace Maj.Helpers.Forest
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.PermInputs
theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool)
    (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) (s + 1) := relabel_size (⇑σ) f _ h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by
      simp [hσ, Equiv.swap_apply_right]
    rw [this]
    exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  have h' := PEqualNP.Outside.L_meta_136686.Maj.Helpers.gate_elim n _ b s hdep' hnc' hg
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''
end Maj.Helpers.Forest
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.PermInputs
def Dep {m : ℕ} (f : (Fin m → Bool) → Bool) (p : Fin m) : Prop :=
  ∃ x : Fin m → Bool, f (Function.update x p (!x p)) ≠ f x
abbrev set2 {m : ℕ} (x : Fin m → Bool) (p : Fin m) (a : Bool) (q : Fin m) (b : Bool) :
    Fin m → Bool :=
  Function.update (Function.update x p a) q b
def PairFunnel {m : ℕ} (f : (Fin m → Bool) → Bool) (p q : Fin m) : Prop :=
  ∃ a b : Bool, ∀ x : Fin m → Bool,
    f (set2 x p (!a) q b) = f (set2 x p a q (!b)) ∧
    f (set2 x p a q (!b)) = f (set2 x p (!a) q (!b))
def Drop {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (b : Bool) (k s : ℕ) : Prop :=
  ∃ s' : ℕ, s' + k ≤ s ∧ HasCircuitSize m (fun x => f (Function.update x y b)) s'
def Pays {m : ℕ} (f : (Fin m → Bool) → Bool) (y : Fin m) (s : ℕ) : Prop :=
  (Drop f y false 3 s ∧ Drop f y true 3 s) ∨ (Drop f y false 4 s ∧ Drop f y true 2 s) ∨
    (Drop f y false 2 s ∧ Drop f y true 4 s)
structure Least (m : ℕ) (f : (Fin m → Bool) → Bool) (gs : List Gate) (o : ℕ) : Prop where
  hcl : CleanL m gs
  hev : ∀ x : Fin m → Bool, vl gs x o = f x
  hmin : ∀ (gs' : List Gate) (o' : ℕ), CleanL m gs' → (∀ x : Fin m → Bool, vl gs' x o' = f x) →
    gs.length ≤ gs'.length
def Reads (gs : List Gate) (p w : ℕ) : Prop := ∃ g, gs[p]? = some g ∧ w ∈ g.inputs
theorem Drop.mono {m : ℕ} {f : (Fin m → Bool) → Bool} {y : Fin m} {b : Bool} {k s k' s' : ℕ}
    (h : Drop f y b k s) (hk : k' ≤ k) (hs : s ≤ s') : Drop f y b k' s' := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, by omega, hc⟩
theorem has_of_clean (k : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL k gs) :
    HasCircuitSize k (fun y => vl gs y o) gs.length := by
  refine ⟨⟨gs, o⟩, ?_, le_refl _, fun y => rfl⟩
  intro g hg
  exact (clean_nok k gs hcl g hg).1
theorem reads_lt {k : ℕ} {gs : List Gate} (hcl : CleanL k gs) {q w : ℕ} (h : Reads gs q w) :
    w < k + q := by
  obtain ⟨g, hg, hw⟩ := h
  exact (hcl q g hg).lt w hw
theorem reads_len {gs : List Gate} {q w : ℕ} (h : Reads gs q w) : q < gs.length := by
  obtain ⟨g, hg, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hg).1
theorem vl_beyond {k : ℕ} (gs : List Gate) (u : Fin k → Bool) (w : ℕ) (h : k + gs.length ≤ w) :
    vl gs u w = false := by
  unfold vl
  exact List.getD_eq_default _ _ (by rw [length_wiresFrom]; simp; omega)
theorem vl_not {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (u : Fin k → Bool) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (j : ℕ) (hop : g.op = GateOp.not) (hin : g.inputs = [j]) :
    vl gs u (k + q) = !vl gs u j := by
  rw [vl_gate gs hcl u q g hq, hop, hin]
  rfl
theorem exists_least (m : ℕ) (f : (Fin m → Bool) → Bool) (s : ℕ)
    (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (h : HasCircuitSize m f s) :
    ∃ (gs : List Gate) (o : ℕ), Least m f gs o ∧ gs.length ≤ s := by
  classical
  have hc := clean_of m f s hnc h
  have hex : ∃ t, HasClean m f t := ⟨s, hc⟩
  obtain ⟨gs, o, hcl, hsz, hev⟩ := Nat.find_spec hex
  have hfs : Nat.find hex ≤ s := Nat.find_min' hex hc
  refine ⟨gs, o, ⟨hcl, hev, ?_⟩, by omega⟩
  intro gs' o' hc' he'
  have := Nat.find_min' hex ⟨gs', o', hc', le_refl _, he'⟩
  omega
theorem drop_dead (k : ℕ) (gs : List Gate) (hcl : CleanL k gs) (o p : ℕ) (hp : p < gs.length)
    (ho : o ≠ k + p) (hno : ∀ q, ¬ Reads gs q (k + p))
    (hnc : ∃ y y' : Fin k → Bool, vl gs y o ≠ vl gs y' o) :
    ∃ gs' o', CleanL k gs' ∧ gs'.length + 1 ≤ gs.length ∧
      ∀ y : Fin k → Bool, vl gs' y o' = vl gs y o := by
  obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hp⟩
  have hpos : 0 < k + p := by
    rcases hcl p g hg with ⟨_, j, hj, _⟩ | ⟨_, j, _, hj, _, _⟩ <;> omega
  let g0 : Gate := ⟨GateOp.and, [0, 0]⟩
  let gs' := gs.set p g0
  have hlen : gs'.length = gs.length := by simp [gs']
  have hget_p : gs'[p]? = some g0 := by simp [gs', hp]
  have hget_ne : ∀ r, r ≠ p → gs'[r]? = gs[r]? := by
    intro r hr
    simp [gs', Ne.symm hr]
  have hcl' : CleanL k gs' := by
    intro r g' hr'
    by_cases hrp : r = p
    · subst hrp
      rw [hget_p] at hr'
      cases hr'
      exact Or.inr ⟨Or.inl rfl, 0, 0, hpos, hpos, rfl⟩
    · rw [hget_ne r hrp] at hr'
      exact hcl r g' hr'
  have hagree : ∀ y : Fin k → Bool, ∀ w, w ≠ k + p → vl gs' y w = vl gs y w := by
    intro y w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hwk : w < k
      · rw [vl_input gs' y w hwk, vl_input gs y w hwk]
      · obtain ⟨r, rfl⟩ : ∃ r, w = k + r := ⟨w - k, by omega⟩
        have hrp : r ≠ p := fun e => hw (by rw [e])
        cases hr : gs[r]? with
        | none =>
          have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
          rw [vl_beyond gs' y _ (by omega), vl_beyond gs y _ (by omega)]
        | some g' =>
          have hr' : gs'[r]? = some g' := by rw [hget_ne r hrp]; exact hr
          rw [vl_gate gs' hcl' y r g' hr', vl_gate gs hcl y r g' hr]
          congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hno r ⟨g', hr, e ▸ ha⟩)
  have halias : ∀ y : Fin k → Bool, vl gs' y (k + p) = vl gs' y 0 := by
    intro y
    rw [vl_gate gs' hcl' y p g0 hget_p]
    simp [g0, GateOp.eval]
  have hnc' : ∃ y y' : Fin k → Bool, vl gs' y o ≠ vl gs' y' o := by
    obtain ⟨y, y', h⟩ := hnc
    exact ⟨y, y', by rw [hagree y o ho, hagree y' o ho]; exact h⟩
  obtain ⟨gs'', o'', hc'', hl'', he''⟩ :=
    drop_alias k gs' hcl' o p 0 (by omega) hpos halias hnc'
  exact ⟨gs'', o'', hc'', by omega, fun y => by rw [he'' y, hagree y o ho]⟩
section S2
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.ncv (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) :
    ∃ y y' : Fin m → Bool, vl gs y o ≠ vl gs y' o := by
  obtain ⟨x, y, h⟩ := hnc
  exact ⟨x, y, by rw [L.hev, L.hev]; exact h⟩
theorem Least.lower (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (s : ℕ)
    (h : HasCircuitSize m f s) : gs.length ≤ s := by
  obtain ⟨gs', o', hc', hl', he'⟩ := clean_of m f s hnc h
  have := L.hmin gs' o' hc' he'
  omega
theorem Least.no_const (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (c : Bool) : ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = c := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_const m gs L.hcl o p c hp hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.no_alias (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (j : ℕ) (hj : j < m + p) :
    ¬ ∀ u : Fin m → Bool, vl gs u (m + p) = vl gs u j := by
  intro hall
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_alias m gs L.hcl o p j hp hj hall (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
theorem Least.live (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p : ℕ)
    (hp : p < gs.length) (ho : o ≠ m + p) : ∃ q, p < q ∧ Reads gs q (m + p) := by
  by_contra hno
  have hno' : ∀ q, ¬ Reads gs q (m + p) := by
    intro q hq
    by_cases hpq : p < q
    · exact hno ⟨q, hpq, hq⟩
    · have := reads_lt L.hcl hq
      omega
  obtain ⟨gs', o', hc', hl', he'⟩ := drop_dead m gs L.hcl o p hp ho hno' (L.ncv hnc)
  have := L.hmin gs' o' hc' (fun x => by rw [he' x]; exact L.hev x)
  omega
end S2
theorem upd_ins {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin (n + 1) → Bool) :
    Function.update x i b = ins i b (Fin.removeNth i x) :=
  (Fin.insertNth_removeNth i b x).symm
theorem restr_const {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b c : Bool) (h : stF n gs i b o = Stat.const c) (x : Fin (n + 1) → Bool) :
    f (Function.update x i b) = c := by
  rw [upd_ins, ← hev]
  exact st_val_const n gs hcl i b o c h _
theorem save (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o : ℕ)
    (hcl : CleanL (n + 1) gs) (hev : ∀ x : Fin (n + 1) → Bool, vl gs x o = f x)
    (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length := by
  have hL : (statAt n i b, ([] : List Gate)).1.length = n + 1 := statAt_length n i b
  have hcount := elim_count n (statAt n i b, []) gs (clean_nok _ gs hcl) S (by
    intro p hp
    obtain ⟨g, hg, a, ha, c, hc⟩ := hS p hp
    refine ⟨g, hg, a, ha, ?_, c, hc⟩
    rw [hL]
    exact (hcl p g hg).lt a ha)
  simp only [List.length_nil, zero_add] at hcount
  cases hst : stF n gs i b o with
  | const c =>
    exfalso
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy ((restr_const hcl hev i b c hst x).trans (restr_const hcl hev i b c hst y).symm)
  | wire j =>
    have hc : CleanL n (passG n gs i b) :=
      clean_elim n (List.ofFn fun _ : Fin n => false) (by simp) gs _ _
        (fun g hg => (clean_nok _ gs hcl g hg).1) (inv_at n i b _) (by intro p g hp; simp at hp)
    have h2 := relabel_size (Fin.succAbove i) _ _ (has_of_clean n (passG n gs i b) j hc)
    have e : (fun x : Fin (n + 1) → Bool => f (Function.update x i b))
        = fun x => vl (passG n gs i b) (x ∘ Fin.succAbove i) j := by
      funext x
      rw [upd_ins, ← hev, st_val_wire n gs hcl i b o j hst]
      rfl
    refine ⟨(passG n gs i b).length, hcount, ?_⟩
    rw [e]
    exact h2
section S3
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.save (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (S : Finset ℕ) (hS : ∀ p ∈ S, RC n gs i b p) : Drop f i b S.card gs.length :=
  PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers.save n f gs o L.hcl L.hev i b hnc S hS
theorem Least.save2 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 : ℕ) (h12 : p1 ≠ p2) (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) :
    Drop f i b 2 gs.length := by
  have := L.save i b hnc {p1, p2} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption)
  rwa [Finset.card_pair h12] at this
theorem Least.save3 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) :
    Drop f i b 3 gs.length := by
  have := L.save i b hnc {p1, p2, p3} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_eq_three.2 ⟨p1, p2, p3, h12, h13, h23, rfl⟩] at this
theorem Least.save4 (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p1 p2 p3 p4 : ℕ) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (h1 : RC n gs i b p1) (h2 : RC n gs i b p2) (h3 : RC n gs i b p3) (h4 : RC n gs i b p4) :
    Drop f i b 4 gs.length := by
  have := L.save i b hnc {p1, p2, p3, p4} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  have hcard : ({p1, p2, p3, p4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_eq_three.2 ⟨p2, p3, p4, h23, h24, h34, rfl⟩]
  rwa [hcard] at this
theorem rc_input {gs : List Gate} {q : ℕ} {i : Fin (n + 1)} (b : Bool) (h : Reads gs q i) :
    RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  exact ⟨g, hg, i, hin, b, stF_self n gs i b⟩
theorem rc_of_reads {gs : List Gate} {q w : ℕ} {i : Fin (n + 1)} {b : Bool} (h : Reads gs q w)
    (hc : IsC n gs i b w) : RC n gs i b q := by
  obtain ⟨g, hg, hin⟩ := h
  obtain ⟨c, hc⟩ := hc
  exact ⟨g, hg, w, hin, c, hc⟩
theorem Least.next (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p : ℕ) (hp : p < gs.length) (hc : IsC n gs i b (n + 1 + p)) :
    ∃ q, p < q ∧ Reads gs q (n + 1 + p) ∧ RC n gs i b q := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  have ho : o ≠ n + 1 + p := by
    intro e
    obtain ⟨c, hc'⟩ := hc
    obtain ⟨x, y, hxy⟩ := hnc
    rw [← e] at hc'
    exact hxy ((restr_const L.hcl L.hev i b c hc' x).trans (restr_const L.hcl L.hev i b c hc' y).symm)
  obtain ⟨q, hpq, hr⟩ := L.live hfnc p hp ho
  exact ⟨q, hpq, hr, rc_of_reads hr hc⟩
end S3
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
theorem gate_cases {k : ℕ} (gs : List Gate) (hcl : CleanL k gs) (q : ℕ) (g : Gate)
    (hq : gs[q]? = some g) (a : ℕ) (ha : a ∈ g.inputs) :
    (g.op = GateOp.not ∧ g.inputs = [a] ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = !vl gs u a) ∨
    ∃ w, (g.inputs = [a, w] ∨ g.inputs = [w, a]) ∧
      ((g.op = GateOp.and ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a && vl gs u w)) ∨
       (g.op = GateOp.or ∧ ∀ u : Fin k → Bool, vl gs u (k + q) = (vl gs u a || vl gs u w))) := by
  rcases hcl q g hq with ⟨hop, j, _, hin⟩ | ⟨hop, j, j', _, _, hin⟩
  · left
    have e : a = j := by rw [hin] at ha; simpa using ha
    subst e
    exact ⟨hop, hin, fun u => vl_not gs hcl u q g hq a hop hin⟩
  · right
    have e : a = j ∨ a = j' := by rw [hin] at ha; simpa using ha
    rcases e with e | e
    · subst e
      refine ⟨j', Or.inl hin, ?_⟩
      rcases hop with hop | hop
      · exact Or.inl ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
      · exact Or.inr ⟨hop, fun u => by rw [vl_gate gs hcl u q g hq, hop, hin]; simp [GateOp.eval]⟩
    · subst e
      refine ⟨j, Or.inr hin, ?_⟩
      rcases hop with hop | hop
      · refine Or.inl ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id,
          Bool.and_true]
        exact Bool.and_comm _ _
      · refine Or.inr ⟨hop, fun u => ?_⟩
        rw [vl_gate gs hcl u q g hq, hop, hin]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
          Bool.or_false]
        exact Bool.or_comm _ _
section S4
variable {m : ℕ} {f : (Fin m → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem Least.no_tri (L : Least m f gs o) (hnc : ∃ x y : Fin m → Bool, f x ≠ f y) (p q a : ℕ)
    (hpa : Reads gs p a) (hqa : Reads gs q a) (hqp : Reads gs q (m + p)) : False := by
  obtain ⟨gp, hgp, hap⟩ := hpa
  obtain ⟨gq, hgq, haq⟩ := hqa
  obtain ⟨gq', hgq', hpq⟩ := hqp
  have e : gq' = gq := by rw [hgq] at hgq'; exact (Option.some.inj hgq').symm
  subst e
  have hlt_a : a < m + p := (L.hcl p gp hgp).lt a hap
  have hlt_p : m + p < m + q := (L.hcl q gq' hgq).lt _ hpq
  have hqlen : q < gs.length := (List.getElem?_eq_some_iff.1 hgq).1
  rcases gate_cases gs L.hcl q gq' hgq a haq with ⟨_, hin, _⟩ | ⟨w, hin, hq⟩
  · rw [hin] at hpq
    simp at hpq
    omega
  · have hw : w = m + p := by
      rcases hin with hin | hin <;> rw [hin] at hpq <;> simp at hpq <;> omega
    subst hw
    rcases gate_cases gs L.hcl p gp hgp a hap with ⟨_, _, hp⟩ | ⟨w', _, hp⟩
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩
      · exact L.no_const hnc q hqlen false (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
      · exact L.no_const hnc q hqlen true (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> rfl)
    · rcases hq with ⟨_, hq⟩ | ⟨_, hq⟩ <;> rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen a (by omega) (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
      · exact L.no_alias hnc q hqlen (m + p) hlt_p (fun u => by
          rw [hq u, hp u]; cases vl gs u a <;> cases vl gs u w' <;> rfl)
end S4
section S5
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
theorem isC_reader (hcl : CleanL (n + 1) gs) (i : Fin (n + 1)) (p : ℕ) (gp : Gate)
    (hgp : gs[p]? = some gp) (hip : (i : ℕ) ∈ gp.inputs) (b : Bool)
    (h : gp.op = GateOp.not ∨ b = fixBit gp) : IsC n gs i b (n + 1 + p) := by
  rcases h with h | rfl
  · apply st_allconst n gs hcl i b p gp hgp
    intro a ha
    rcases hcl p gp hgp with ⟨_, j, _, hin⟩ | ⟨hop, _⟩
    · rw [hin] at ha hip
      simp at ha hip
      rw [ha, ← hip]
      exact ⟨b, stF_self n gs i b⟩
    · rcases hop with hop | hop <;> rw [hop] at h <;> cases h
  · exact const_read n gs hcl i _ p gp hgp i hip (stF_self n gs i _)
theorem Least.third (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hc : IsC n gs i b (n + 1 + p)) : Drop f i b 3 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J, hJp, hJr, hJrc⟩ := L.next i b hnc p (reads_len hp) hc
  have hJq : J ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J i hp hq hJr
  exact L.save3 i b hnc p q J hpq (by omega) (Ne.symm hJq) (rc_input b hp) (rc_input b hq) hJrc
theorem Least.fourth (L : Least (n + 1) f gs o) (i : Fin (n + 1)) (b : Bool)
    (hnc : ∃ x y : Fin (n + 1) → Bool, f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i)
    (hcp : IsC n gs i b (n + 1 + p)) (hcq : IsC n gs i b (n + 1 + q)) :
    Drop f i b 4 gs.length := by
  have hfnc : ∃ x y : Fin (n + 1) → Bool, f x ≠ f y := by
    obtain ⟨x, y, h⟩ := hnc
    exact ⟨_, _, h⟩
  obtain ⟨J1, h1p, h1r, h1rc⟩ := L.next i b hnc p (reads_len hp) hcp
  obtain ⟨J2, h2q, h2r, h2rc⟩ := L.next i b hnc q (reads_len hq) hcq
  have h1q : J1 ≠ q := by
    rintro rfl
    exact L.no_tri hfnc p J1 i hp hq h1r
  have h2p : J2 ≠ p := by
    rintro rfl
    exact L.no_tri hfnc q J2 i hq hp h2r
  by_cases h12 : J1 = J2
  · have h2r' : Reads gs J1 (n + 1 + q) := by rw [h12]; exact h2r
    have h2q' : q < J1 := by rw [h12]; exact h2q
    obtain ⟨gJ, hgJ, hinp⟩ := h1r
    obtain ⟨gJ', hgJ', hinq⟩ := h2r'
    have e : gJ' = gJ := gate_eq hgJ' hgJ rfl
    subst e
    have hcJ : IsC n gs i b (n + 1 + J1) := st_allconst n gs L.hcl i b J1 gJ' hgJ (fun a ha => by
      rcases two_inputs (L.hcl J1 gJ' hgJ) (n + 1 + p) (n + 1 + q) a hinp hinq (by omega) ha
        with e | e
      · rw [e]; exact hcp
      · rw [e]; exact hcq)
    obtain ⟨K, hKJ, _, hKrc⟩ := L.next i b hnc J1 (List.getElem?_eq_some_iff.1 hgJ).1 hcJ
    exact L.save4 i b hnc p q J1 K hpq (by omega) (by omega) (Ne.symm h1q) (by omega) (by omega)
      (rc_input b hp) (rc_input b hq) h1rc hKrc
  · exact L.save4 i b hnc p q J1 J2 hpq (by omega) (Ne.symm h2p) (Ne.symm h1q) (by omega) h12
      (rc_input b hp) (rc_input b hq) h1rc h2rc
theorem Least.two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p i) (hq : Reads gs q i) : Pays f i gs.length := by
  obtain ⟨gp, hgp, hip⟩ := hp
  obtain ⟨gq, hgq, hiq⟩ := hq
  have hp : Reads gs p i := ⟨gp, hgp, hip⟩
  have hq : Reads gs q i := ⟨gq, hgq, hiq⟩
  have cp := isC_reader L.hcl i p gp hgp hip
  have cq := isC_reader L.hcl i q gq hgq hiq
  by_cases hnp : gp.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) p q hpq hp hq (cp false (Or.inl hnp)),
      L.third i true (hnc true) p q hpq hp hq (cp true (Or.inl hnp))⟩
  by_cases hnq : gq.op = GateOp.not
  · exact Or.inl ⟨L.third i false (hnc false) q p (Ne.symm hpq) hq hp (cq false (Or.inl hnq)),
      L.third i true (hnc true) q p (Ne.symm hpq) hq hp (cq true (Or.inl hnq))⟩
  by_cases hfb : fixBit gp = fixBit gq
  · cases hc : fixBit gp
    · exact Or.inr (Or.inl ⟨L.fourth i false (hnc false) p q hpq hp hq
        (cp false (Or.inr hc.symm)) (cq false (Or.inr (by rw [← hfb, hc]))),
        L.save2 i true (hnc true) p q hpq (rc_input true hp) (rc_input true hq)⟩)
    · exact Or.inr (Or.inr ⟨L.save2 i false (hnc false) p q hpq (rc_input false hp)
        (rc_input false hq), L.fourth i true (hnc true) p q hpq hp hq
        (cp true (Or.inr hc.symm)) (cq true (Or.inr (by rw [← hfb, hc])))⟩)
  · have key : ∀ b, Drop f i b 3 gs.length := by
      intro b
      by_cases hb : b = fixBit gp
      · exact L.third i b (hnc b) p q hpq hp hq (cp b (Or.inr hb))
      · have hb' : b = fixBit gq := by
          revert hb hfb
          cases b <;> cases fixBit gp <;> cases fixBit gq <;> simp
        exact L.third i b (hnc b) q p (Ne.symm hpq) hq hp (cq b (Or.inr hb'))
    exact Or.inl ⟨key false, key true⟩
theorem Least.not_two_readers (L : Least (n + 1) f gs o) (i : Fin (n + 1))
    (hnc : ∀ b : Bool, ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x i b) ≠ f (Function.update y i b))
    (r : ℕ) (g : Gate) (hr : gs[r]? = some g) (hop : g.op = GateOp.not)
    (hin : (i : ℕ) ∈ g.inputs) (p q : ℕ) (hpq : p ≠ q) (hp : Reads gs p (n + 1 + r))
    (hq : Reads gs q (n + 1 + r)) : Drop f i false 3 gs.length ∧ Drop f i true 3 gs.length := by
  have key : ∀ b, Drop f i b 3 gs.length := by
    intro b
    have hc := isC_reader L.hcl i r g hr hin b (Or.inl hop)
    have hpr := reads_lt L.hcl hp
    have hqr := reads_lt L.hcl hq
    exact L.save3 i b (hnc b) r p q (by omega) (by omega) hpq (rc_input b ⟨g, hr, hin⟩)
      (rc_of_reads hp hc) (rc_of_reads hq hc)
  exact ⟨key false, key true⟩
end S5
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
theorem set2_p {m : ℕ} (x : Fin m → Bool) {p q : Fin m} (h : p ≠ q) (a b : Bool) :
    set2 x p a q b p = a := by
  simp [set2, Function.update_of_ne h]
theorem set2_q {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) :
    set2 x p a q b q = b := by
  simp [set2]
theorem set2_o {m : ℕ} (x : Fin m → Bool) (p q : Fin m) (a b : Bool) (i : Fin m) (hp : i ≠ p)
    (hq : i ≠ q) : set2 x p a q b i = x i := by
  simp [set2, Function.update_of_ne hp, Function.update_of_ne hq]
section S6
variable {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {gs : List Gate} {o : ℕ}
end S6
end Maj.Helpers.Readers
namespace Maj.Helpers.Readers
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
end Maj.Helpers.Readers
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
def rd (N p a w : ℕ) : ℕ := if w < N + p then w else if w = N + p then a else w - 1
def rdel (N p a : ℕ) (gs : List Gate) : List Gate :=
  gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (rd N p a)⟩
def TailOK (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (j : ℕ) : Prop :=
  ∃ g, gs[j]? = some g ∧ (g.op = GateOp.not ∨
    (g.op = GateOp.or ∧ ∀ x : Fin N → Bool, vl gs x (N + j) = true → F x = true))
def TailGE (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (t : ℕ) : Prop :=
  t ≤ gs.length ∧ ∀ j, gs.length ≤ j + t → j < gs.length → TailOK N F gs j
def StmtLift : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p l h : ℕ) (g : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) →
    gs[p]? = some g → g.op = GateOp.or → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    (∀ x : Fin N → Bool, vl gs x h = true → F x = true) →
    Least N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (N + (gs.length - 1)) ∧
    (¬ TailOK N F gs p → ∀ t, TailGE N F gs t →
      TailGE N F (rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩]) (t + 1))
def StmtXMove : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o p p' l q h : ℕ) (g g' : Gate),
    Least N F gs o → (∃ x y : Fin N → Bool, F x ≠ F y) → p < p' →
    gs[p]? = some g → g.op = GateOp.and → (g.inputs = [l, h] ∨ g.inputs = [h, l]) →
    gs[p']? = some g' → g'.op = GateOp.and → (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    ∃ (gs' : List Gate) (o' : ℕ), Least N F gs' o' ∧
      ∀ t, TailGE N F gs t → TailGE N F gs' (t + 2)
def StmtExch : Prop :=
  ∀ (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) (o h : ℕ) (T : Finset ℕ),
    CleanL N gs → (∀ x : Fin N → Bool, vl gs x o = F x) → (∃ x y : Fin N → Bool, F x ≠ F y) →
    (∀ x : Fin N → Bool, vl gs x h = false → F x = true) →
    (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (N + r)) →
    ∃ (gs' : List Gate) (o' : ℕ), CleanL N gs' ∧ (∀ x : Fin N → Bool, vl gs' x o' = F x) ∧
      gs'.length + T.card ≤ gs.length + 2
def zeroOn {N : ℕ} (D : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool :=
  fun i => if i ∈ D then false else x i
structure DeepHyp {N : ℕ} (F : (Fin N → Bool) → Bool) (D : Finset (Fin N)) : Prop where
  nc : ∀ y ∈ D, ∀ b : Bool, ∃ x x' : Fin N → Bool,
    F (Function.update x y b) ≠ F (Function.update x' y b)
  nf : ∀ y ∈ D, ∀ y' ∈ D, y ≠ y' → ¬ PairFunnel F y y'
  win : ∀ y ∈ D, ∀ x : Fin N → Bool, F (zeroOn D x) = false →
    ∃ x' : Fin N → Bool, (∀ i, i ∉ D → x' i = x i) ∧ x' y = false ∧ F x' = false ∧
      F (Function.update x' y true) = true
  mono : ∀ x : Fin N → Bool, F (zeroOn D x) = true → F x = true
  zero : F (fun _ => false) = false
def IsLit (N : ℕ) (gs : List Gate) (y : Fin N) (l : ℕ) : Prop :=
  l = (y : ℕ) ∨ ∃ pn, l = N + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩
def DFree {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (h : ℕ) : Prop :=
  ∀ y ∈ D, y ∉ (suppsFrom gs (inputSupps N)).getD h ∅
def OneReader {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) : Prop :=
  (∀ y ∈ D, ∀ p q : ℕ, Reads gs p (y : ℕ) → Reads gs q (y : ℕ) → p = q) ∧
  (∀ y ∈ D, ∀ pn : ℕ, gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ →
    ∀ p q : ℕ, Reads gs p (N + pn) → Reads gs q (N + pn) → p = q)
def Front {N : ℕ} (D : Finset (Fin N)) (gs : List Gate) (p : ℕ) (g : Gate) (y : Fin N)
    (l h : ℕ) : Prop :=
  gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    (g.inputs = [l, h] ∨ g.inputs = [h, l]) ∧ y ∈ D ∧ IsLit N gs y l ∧ DFree D gs h
def StmtFront : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o : ℕ), DeepHyp F D → D.Nonempty → Least (n + 1) F gs o → OneReader D gs →
    ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧ o ≠ n + 1 + p
def StmtWin : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    (g.op = GateOp.or → ∀ x : Fin (n + 1) → Bool, vl gs x h = true → F x = true) ∧
    (g.op = GateOp.and →
      (∀ x : Fin (n + 1) → Bool, vl gs x h = false → F x = true) ∧ n + 1 ≤ h)
def StmtTwo : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (gs : List Gate)
    (o p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ),
    DeepHyp F D → Least (n + 1) F gs o → OneReader D gs → Front D gs p g y l h →
    g.op = GateOp.and → (∃ r, r ≠ p ∧ Reads gs r h) →
    ∃ (r : ℕ) (g' : Gate) (q : ℕ), r ≠ p ∧ gs[r]? = some g' ∧ g'.op = GateOp.and ∧
      (g'.inputs = [q, h] ∨ g'.inputs = [h, q]) ∧
      ∀ t, Reads gs t h → t = p ∨ t = r
def StmtAnd : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ) (g : Gate)
    (y : Fin (n + 1)),
    Least (n + 1) F gs o →
    (∀ b : Bool, ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b)) →
    Dep F y → gs[p]? = some g → g.op = GateOp.and →
    (g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) → IsLit (n + 1) gs y l →
    ph < gs.length → (∀ t, Reads gs t (n + 1 + ph) → t = p) →
    o ≠ n + 1 + p → o ≠ n + 1 + ph →
    (l = (y : ℕ) → Drop F y false 3 gs.length) ∧
    (l ≠ (y : ℕ) → Drop F y true 4 gs.length)
def StmtExt : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧ gs.length ≤ s ∧
      (¬ OneReader D gs ∨
        ∃ (p : ℕ) (g : Gate) (y : Fin (n + 1)) (l h : ℕ), Front D gs p g y l h ∧
          g.op = GateOp.and ∧ n + 1 ≤ h ∧ o ≠ n + 1 + p ∧ ∀ t, Reads gs t h → t = p)
def StmtML : Prop :=
  ∀ (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (D : Finset (Fin (n + 1))) (s : ℕ),
    DeepHyp F D → D.Nonempty → HasCircuitSize (n + 1) F s →
    ∃ y ∈ D,
      (∃ s' : ℕ, s' + 3 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => F (Function.update x y false)) s') ∨
      (∃ s' : ℕ, s' + 4 ≤ s ∧
        HasCircuitSize (n + 1) (fun x => F (Function.update x y true)) s')
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem rdel_length (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) :
    (rdel N p a gs).length + 1 = gs.length := by
  simp [rdel]; omega
theorem rdel_get_lt (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : j < p) :
    (rdel N p a gs)[j]? = gs[j]? := by
  unfold rdel
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj]
theorem rdel_get_ge (N p a : ℕ) (gs : List Gate) (hp : p < gs.length) (j : ℕ) (hj : p ≤ j) :
    (rdel N p a gs)[j]? =
      (gs[j + 1]?).map fun g => (⟨g.op, g.inputs.map (rd N p a)⟩ : Gate) := by
  unfold rdel
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, List.getElem?_map, List.getElem?_drop]
  congr 2
  omega
theorem vl_append_lt {N : ℕ} (gs gs' : List Gate) (x : Fin N → Bool) (w : ℕ)
    (hw : w < N + gs.length) : vl (gs ++ gs') x w = vl gs x w := by
  unfold vl
  rw [wiresFrom_append, getD_wiresFrom _ _ w (by rw [length_wiresFrom]; simp; omega)]
theorem rd_lt (N p a w : ℕ) (hw : w < N + p) : rd N p a w = w := by
  simp [rd, hw]
theorem rd_eq (N p a : ℕ) : rd N p a (N + p) = a := by
  simp [rd]
theorem rd_gt (N p a w : ℕ) (hw : N + p < w) : rd N p a w = w - 1 := by
  unfold rd
  split_ifs <;> omega
theorem rdel_clean (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) : CleanL N (rdel N p a gs) := by
  intro j g hj
  by_cases hjp : j < p
  · rw [rdel_get_lt N p a gs hp j hjp] at hj
    exact hcl j g hj
  · rw [rdel_get_ge N p a gs hp j (by omega)] at hj
    obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hj
    have hc := hcl (j + 1) g0 hg0
    have hmap : ∀ i, i < N + (j + 1) → rd N p a i < N + j := by
      intro i hi
      unfold rd
      split_ifs <;> omega
    rcases hc with ⟨h1, i, hi, h2⟩ | ⟨h1, i, k, hi, hk, h2⟩
    · exact Or.inl ⟨h1, rd N p a i, hmap i hi, by simp [h2]⟩
    · exact Or.inr ⟨h1, rd N p a i, rd N p a k, hmap i hi, hmap k hk, by simp [h2]⟩
theorem rdel_prefix (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) :
    ∀ w : ℕ, w < N + p → vl (rdel N p a gs) x w = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [vl_input _ x w hwN, vl_input _ x w hwN]
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < p := by omega
      obtain ⟨g, hg⟩ : ∃ g, gs[j]? = some g := ⟨gs[j], List.getElem?_eq_getElem (by omega)⟩
      have hg' : (rdel N p a gs)[j]? = some g := by rw [rdel_get_lt N p a gs hp j hj, hg]
      rw [vl_gate _ hcl' x j g hg', vl_gate _ hcl x j g hg]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih i ((hcl j g hg).lt i hi) (by have := (hcl j g hg).lt i hi; omega)
theorem rdel_all (N p a : ℕ) (gs : List Gate) (hcl : CleanL N gs) (hp : p < gs.length)
    (ha : a < N + p) (x : Fin N → Bool) (hx : vl gs x (N + p) = vl gs x a) :
    ∀ w : ℕ, vl (rdel N p a gs) x (rd N p a w) = vl gs x w := by
  have hcl' := rdel_clean N p a gs hcl hp ha
  have hlen := rdel_length N p a gs hp
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases lt_trichotomy w (N + p) with hw | rfl | hw
    · rw [rd_lt N p a w hw]
      exact rdel_prefix N p a gs hcl hp ha x w hw
    · rw [rd_eq, hx]
      exact rdel_prefix N p a gs hcl hp ha x a ha
    · rw [rd_gt N p a w hw]
      obtain ⟨j, rfl⟩ : ∃ j, w = N + (j + 1) := ⟨w - N - 1, by omega⟩
      have e : N + (j + 1) - 1 = N + j := by omega
      rw [e]
      by_cases hjl : j + 1 < gs.length
      · obtain ⟨g, hg⟩ : ∃ g, gs[j + 1]? = some g := ⟨gs[j + 1], List.getElem?_eq_getElem hjl⟩
        have hg' : (rdel N p a gs)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
          rw [rdel_get_ge N p a gs hp j (by omega), hg]; rfl
        rw [vl_gate _ hcl' x j _ hg', vl_gate _ hcl x (j + 1) g hg]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        exact ih i ((hcl (j + 1) g hg).lt i hi)
      · rw [vl_beyond _ x _ (by omega), vl_beyond _ x _ (by omega)]
theorem TailGE.zero (N : ℕ) (F : (Fin N → Bool) → Bool) (gs : List Gate) : TailGE N F gs 0 :=
  ⟨Nat.zero_le _, fun j h1 h2 => absurd h2 (by omega)⟩
theorem TailGE.mono {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t t' : ℕ}
    (h : TailGE N F gs t) (ht : t' ≤ t) : TailGE N F gs t' :=
  ⟨le_trans ht h.1, fun j h1 h2 => h.2 j (by omega) h2⟩
theorem TailGE.le {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t : ℕ}
    (h : TailGE N F gs t) : t ≤ gs.length := h.1
theorem TailGE.lt_of_not {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {t p : ℕ}
    (h : TailGE N F gs t) (hp : p < gs.length) (hn : ¬ TailOK N F gs p) : p + t < gs.length := by
  by_contra hc
  exact hn (h.2 p (by omega) hp)
theorem tailGE_rdel_app (N : ℕ) (F : (Fin N → Bool) → Bool) (gs new : List Gate) (p a t : ℕ)
    (S : (Fin N → Bool) → Prop) (hcl : CleanL N gs) (hp : p < gs.length) (ha : a < N + p)
    (ht : TailGE N F gs t) (hpt : p + t < gs.length)
    (hS : ∀ x, S x → vl gs x (N + p) = vl gs x a) (hF : ∀ x, ¬ S x → F x = true)
    (hnew : ∀ i, i < new.length → TailOK N F (rdel N p a gs ++ new) (gs.length - 1 + i)) :
    TailGE N F (rdel N p a gs ++ new) (t + new.length) := by
  have hlen := rdel_length N p a gs hp
  have hl' : (rdel N p a gs ++ new).length = gs.length - 1 + new.length := by
    simp; omega
  refine ⟨by rw [hl']; omega, ?_⟩
  intro j h1 h2
  rw [hl'] at h1 h2
  by_cases hj : gs.length - 1 ≤ j
  · have := hnew (j - (gs.length - 1)) (by omega)
    rwa [show gs.length - 1 + (j - (gs.length - 1)) = j by omega] at this
  · have hok := ht.2 (j + 1) (by omega) (by omega)
    obtain ⟨g, hg, hop⟩ := hok
    have hj' : (rdel N p a gs ++ new)[j]? = some ⟨g.op, g.inputs.map (rd N p a)⟩ := by
      rw [List.getElem?_append_left (by omega), rdel_get_ge N p a gs hp j (by omega), hg]; rfl
    refine ⟨_, hj', ?_⟩
    rcases hop with hop | ⟨hop, hbel⟩
    · exact Or.inl hop
    · refine Or.inr ⟨hop, fun x hx => ?_⟩
      by_cases hSx : S x
      · apply hbel x
        rw [← rdel_all N p a gs hcl hp ha x (hS x hSx) (N + (j + 1)),
          rd_gt N p a _ (by omega), show N + (j + 1) - 1 = N + j by omega,
          ← vl_append_lt (rdel N p a gs) new x (N + j) (by omega)]
        exact hx
      · exact hF x hSx
theorem least_of {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs0 : List Gate} {o o0 : ℕ}
    (h0 : Least N F gs0 o0) (hcl : CleanL N gs) (hev : ∀ x, vl gs x o = F x)
    (hle : gs.length ≤ gs0.length) : Least N F gs o :=
  ⟨hcl, hev, fun gs' o' hc he => le_trans hle (h0.hmin gs' o' hc he)⟩
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem deepHyp_nc {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) (hne : D.Nonempty) : ∃ x y : Fin N → Bool, F x ≠ F y := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, x', h⟩ := hD.nc y hy false
  exact ⟨_, _, h⟩
theorem deepHyp_dep {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)}
    (hD : DeepHyp F D) {y : Fin N} (hy : y ∈ D) : Dep F y := by
  have h0 : F (zeroOn D (fun _ => false)) = false := by
    have : zeroOn D (fun _ : Fin N => false) = fun _ => false := by
      funext i; simp [zeroOn]
    rw [this]; exact hD.zero
  obtain ⟨x', -, hx'y, hF, hF'⟩ := hD.win y hy _ h0
  refine ⟨x', ?_⟩
  rw [hx'y, hF, show (!false) = true from rfl, hF']
  simp
theorem least_len {N : ℕ} {F : (Fin N → Bool) → Bool} {gs gs' : List Gate} {o o' : ℕ}
    (L : Least N F gs o) (L' : Least N F gs' o') : gs.length = gs'.length :=
  le_antisymm (L.hmin gs' o' L'.hcl L'.hev) (L'.hmin gs o L.hcl L.hev)
theorem vl_bin {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) :
    (g.op = GateOp.or → vl gs x (N + p) = (vl gs x l || vl gs x h)) ∧
    (g.op = GateOp.and → vl gs x (N + p) = (vl gs x l && vl gs x h)) := by
  rw [vl_gate gs hcl x p g hg]
  constructor <;> intro hop <;> rw [hop] <;>
    rcases hin with e | e <;> rw [e] <;> simp [GateOp.eval, Bool.or_comm, Bool.and_comm]
theorem not_tailOK_or {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))}
    {gs : List Gate} {o p : ℕ} {g : Gate} {y : Fin (n + 1)} {l h : ℕ}
    (hD : DeepHyp F D) (L : Least (n + 1) F gs o) (hf : Front D gs p g y l h)
    (hop : g.op = GateOp.or) : ¬ TailOK (n + 1) F gs p := by
  obtain ⟨hg, -, hin, hy, hlit, -⟩ := hf
  rintro ⟨g', hg', hop' | ⟨-, hbel⟩⟩
  · rw [hg] at hg'; cases hg'; rw [hop] at hop'; cases hop'
  · rw [hg] at hg'; cases hg'
    have key : ∀ b : Bool, (∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = true) → False := by
      intro b hb
      obtain ⟨x, x', hne⟩ := hD.nc y hy b
      have : ∀ z : Fin (n + 1) → Bool, F (Function.update z y b) = true := by
        intro z
        apply hbel
        rw [(vl_bin gs L.hcl _ p l h g hg hin).1 hop, hb _ (by simp)]
        rfl
      exact hne (by rw [this, this])
    rcases hlit with rfl | ⟨pn, rfl, hpn⟩
    · apply key true
      intro x hx
      rw [vl_input gs x y y.isLt]
      simpa using hx
    · apply key false
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn y rfl rfl, vl_input gs x y y.isLt]
      simpa using hx
theorem stmtExt (hLift : StmtLift) (hX : StmtXMove) (hFront : StmtFront) (hWin : StmtWin)
    (hTwo : StmtTwo) : StmtExt := by
  classical
  intro n F D s hD hne hs
  have hnc := deepHyp_nc hD hne
  obtain ⟨gs0, o0, L0, hl0⟩ := exists_least (n + 1) F s hnc hs
  let P : ℕ → Prop := fun t => ∃ (gs : List Gate) (o : ℕ), Least (n + 1) F gs o ∧
    TailGE (n + 1) F gs t
  have hP0 : P 0 := ⟨gs0, o0, L0, TailGE.zero _ _ _⟩
  have hbound : ∀ t, P t → t ≤ gs0.length := by
    rintro t ⟨gs, o, L, ht⟩
    exact (least_len L L0) ▸ ht.le
  set M := Nat.findGreatest P gs0.length with hM
  obtain ⟨gs, o, L, ht⟩ : P M := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ t, P t → t ≤ M := fun t h => Nat.le_findGreatest (hbound t h) h
  refine ⟨gs, o, L, by rw [least_len L L0]; exact hl0, ?_⟩
  by_contra hstop
  push Not at hstop
  obtain ⟨hone, hnoand⟩ := hstop
  obtain ⟨p, g, y, l, h, hf, hop⟩ := hFront n F D gs o hD hne L hone
  have hw := hWin n F D gs o p g y l h hD L hone hf
  obtain ⟨hg, hor, hin, -, -, -⟩ := id hf
  rcases hor with hand | hor
  ·
    obtain ⟨hbel, hhN⟩ := hw.2 hand
    obtain ⟨t, htr, htp⟩ := hnoand p g y l h hf hand hhN hop
    obtain ⟨r, g', q, hrp, hg', hand', hin', -⟩ :=
      hTwo n F D gs o p g y l h hD L hone hf hand ⟨t, htp, htr⟩
    obtain ⟨gs', o', L', ht'⟩ : P (M + 2) := by
      rcases lt_or_gt_of_ne hrp with hlt | hlt
      · obtain ⟨gs', o', L', ht'⟩ :=
          hX (n + 1) F gs o r p q l h g' g L hnc hlt hg' hand' hin' hg hand hin hbel
        exact ⟨gs', o', L', ht' M ht⟩
      · obtain ⟨gs', o', L', ht'⟩ :=
          hX (n + 1) F gs o p r l q h g g' L hnc hlt hg hand hin hg' hand' hin' hbel
        exact ⟨gs', o', L', ht' M ht⟩
    have := hmax _ ⟨gs', o', L', ht'⟩
    omega
  ·
    have hbel := hw.1 hor
    obtain ⟨L', ht'⟩ := hLift (n + 1) F gs o p l h g L hnc hg hor hin hbel
    have := hmax _ ⟨_, _, L', ht' (not_tailOK_or hD L hf hor) M ht⟩
    omega
theorem stmtML (hAnd : StmtAnd) (hExt : StmtExt) : StmtML := by
  intro n F D s hD hne hs
  have hnc := deepHyp_nc hD hne
  obtain ⟨gs, o, L, hls, halt⟩ := hExt n F D s hD hne hs
  rcases halt with hone | ⟨p, g, y, l, h, hf, hand, hhN, hop, honly⟩
  · simp only [OneReader, not_and_or] at hone
    push Not at hone
    rcases hone with ⟨y, hy, p, q, hp, hq, hpq⟩ | ⟨y, hy, pn, hpn, p, q, hp, hq, hpq⟩
    · refine ⟨y, hy, ?_⟩
      rcases L.two_readers y (hD.nc y hy) p q hpq hp hq with
        ⟨h3, -⟩ | ⟨h4, -⟩ | ⟨-, h4⟩
      · exact Or.inl (h3.mono le_rfl hls)
      · exact Or.inl (h4.mono (by omega) hls)
      · exact Or.inr (h4.mono le_rfl hls)
    · refine ⟨y, hy, Or.inl ?_⟩
      exact (L.not_two_readers y (hD.nc y hy) pn _ hpn rfl (by simp) p q hpq hp hq).1.mono
        le_rfl hls
  · obtain ⟨hg, -, hin, hy, hlit, hfree⟩ := hf
    refine ⟨y, hy, ?_⟩
    have hrd : Reads gs p h := ⟨g, hg, by rcases hin with e | e <;> rw [e] <;> simp⟩
    have hhlt := reads_lt L.hcl hrd
    have hplt := reads_len hrd
    have hdep := deepHyp_dep hD hy
    have hoh : o ≠ h := by
      rintro rfl
      obtain ⟨x, hx⟩ := hdep
      apply hx
      rw [← L.hev, ← L.hev]
      exact (agree_wiresFrom (Function.update x y (!x y)) x gs _ _ _
        (agree_inputs _ _)).2.2 o (by
          intro k hk
          have : k ≠ y := fun e => hfree y hy (e ▸ hk)
          simp [Function.update_of_ne this])
    obtain ⟨ph, rfl⟩ : ∃ ph, h = n + 1 + ph := ⟨h - (n + 1), by omega⟩
    have hA := hAnd n F gs o p ph l g y L (hD.nc y hy) hdep hg hand hin hlit (by omega)
      honly hop hoh
    by_cases hl : l = (y : ℕ)
    · exact Or.inl ((hA.1 hl).mono le_rfl hls)
    · exact Or.inr ((hA.2 hl).mono le_rfl hls)
end Maj.EdgeFn
namespace Maj.Helpers.TableSearch
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds
def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))
def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l
def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))
end Maj.Helpers.TableSearch
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
end Maj.Exchange
namespace Maj.Exchange
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
theorem elim_prefix (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    ∃ t : List Gate, (elim n gs acc).2 = acc.2 ++ t := by
  induction gs with
  | nil => intro acc; exact ⟨[], by simp [elim]⟩
  | cons g gs ih =>
    intro acc
    obtain ⟨t, ht⟩ := ih (elimStep n acc g)
    refine ⟨(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList ++ t, ?_⟩
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ht]
    simp [elimStep]
theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length →
    (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (elim n gs acc).2.length + gs.countP (fun g => g.inputs.contains k)
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons, List.countP_cons]
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have hct : g.inputs.contains k = true := by simpa using hkg
      simp only [hct, ↓reduceIte]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      have hct : g.inputs.contains k = false := by simpa using hkg
      simp only [hct, Bool.false_eq_true, ↓reduceIte]
      omega
def startStats (m h : ℕ) : List Stat :=
  (List.range m).map fun i => if i = h then Stat.const true else Stat.wire i
theorem startStats_getD (m h i : ℕ) :
    (startStats m h).getD i (Stat.const false) =
      if i < m then (if i = h then Stat.const true else Stat.wire i) else Stat.const false := by
  unfold startStats
  by_cases hi : i < m
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hi]
theorem inv_start (n h : ℕ) (pre : List Gate) (y : List Bool) (hy : y.length = n)
    (hh : (wiresFrom pre y).getD h false = true) :
    Inv n y (wiresFrom pre y) (startStats (n + pre.length) h, pre) := by
  have lw : (wiresFrom pre y).length = n + pre.length := by rw [length_wiresFrom, hy]
  refine ⟨by simp [startStats, lw], ?_⟩
  intro i
  rw [startStats_getD]
  by_cases hi : i < n + pre.length
  · by_cases hih : i = h
    · subst hih; simp only [hi, ite_true]; exact ⟨trivial, hh.symm⟩
    · simp only [hi, hih, ite_true, ite_false]; exact ⟨hi, rfl⟩
  · simp only [hi, ite_false]
    exact ⟨trivial, by rw [List.getD_eq_default _ _ (by omega)]; rfl⟩
end Maj.Exchange
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem exch_startStats_length (m h : ℕ) : (Exchange.startStats m h).length = m := by
  simp [Exchange.startStats]
theorem exch_clean_take (N k : ℕ) (gs : List Gate) (hcl : CleanL N gs) :
    CleanL N (gs.take k) := by
  intro p g hp
  rw [List.getElem?_take] at hp
  by_cases hpk : p < k
  · rw [if_pos hpk] at hp; exact hcl p g hp
  · rw [if_neg hpk] at hp; cases hp
theorem exch_const_reader (N : ℕ) (post : List Gate) (acc : List Stat × List Gate)
    (hok : ∀ g ∈ post, NOk g) (h q : ℕ) (g : Gate) (hq : post[q]? = some g)
    (hop : g.op = GateOp.or ∨ g.op = GateOp.not) (hh : h ∈ g.inputs) (hlt : h < acc.1.length)
    (hst : acc.1.getD h (Stat.const false) = Stat.const true) :
    ∃ c, (elim N post acc).1.getD (acc.1.length + q) (Stat.const false) = Stat.const c := by
  obtain ⟨pre, post', rfl, rfl⟩ := split_at post q g hq
  rw [elim_split_getD N pre g post' acc _ _ (le_refl _)]
  have hgok : NOk g := hok g (by simp)
  have hl : (elim N pre acc).1.length = acc.1.length + pre.length := elim_fst_len N pre acc
  simp only [elimStep]
  rw [getD_snoc_len _ _ _ _ hl]
  apply simplify_const _ _ _ hgok.1.1 (by simpa using hgok.1.2)
    (fun h' => by simpa using hgok.2 h') true
  · intro h'; rcases hop with h2 | h2 <;> rw [h2] at h' <;> cases h'
  · intro _; rfl
  · refine List.mem_map.2 ⟨h, hh, ?_⟩
    rw [elim_getD N h _ pre acc hlt]; exact hst
theorem stmtExch : StmtExch := by
  intro N F gs o h T hcl hev hnc hcov hT
  have hyl : ∀ x : Fin N → Bool, (List.ofFn x).length = N := by simp
  have hnotT : ¬ ∀ x : Fin N → Bool, F x = true := by
    intro hT'
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (by rw [hT' x, hT' y])
  have hex : ∃ x0 : Fin N → Bool, vl gs x0 h = true := by
    by_contra hne
    push Not at hne
    exact hnotT fun x => hcov x (by simpa using hne x)
  obtain ⟨x0, hx0⟩ := hex
  have hhs : h < N + gs.length := by
    by_contra hlt
    rw [vl_beyond gs x0 h (by omega)] at hx0
    cases hx0
  set k := h + 1 - N with hk
  have hks : k ≤ gs.length := by omega
  have hhk : h < N + k := by omega
  set pre := gs.take k with hpre
  set post := gs.drop k with hpost
  have hlpre : pre.length = k := by simp [hpre]; omega
  have hlpost : post.length = gs.length - k := by simp [hpost]
  have hnok : ∀ g ∈ gs, NOk g := clean_nok N gs hcl
  have hnokpost : ∀ g ∈ post, NOk g := fun g hg => hnok g (List.mem_of_mem_drop hg)
  have hclpre : CleanL N pre := exch_clean_take N k gs hcl
  have hwg : ∀ y : List Bool, wiresFrom gs y = wiresFrom post (wiresFrom pre y) := by
    intro y
    rw [← wiresFrom_append, hpre, hpost, List.take_append_drop]
  have hwh : ∀ x : Fin N → Bool, vl gs x h = (wiresFrom pre (List.ofFn x)).getD h false := by
    intro x
    show (wiresFrom gs (List.ofFn x)).getD h false = _
    rw [hwg, getD_wiresFrom _ _ _ (by rw [length_wiresFrom, hyl, hlpre]; exact hhk)]
  set acc0 : List Stat × List Gate := (Exchange.startStats (N + pre.length) h, pre) with hacc0
  have hl0 : acc0.1.length = N + k := by
    rw [hacc0, exch_startStats_length, hlpre]
  set acc := elim N post acc0 with hacc
  have hinv : ∀ x : Fin N → Bool, vl gs x h = true →
      Inv N (List.ofFn x) (wiresFrom gs (List.ofFn x)) acc := by
    intro x hx
    rw [hwg, hacc]
    exact inv_elim N _ (hyl x) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x) (by rw [← hwh]; exact hx))
  obtain ⟨tl, htl⟩ := Exchange.elim_prefix N post acc0
  rw [← hacc] at htl
  have hLk : acc.2.length = k + tl.length := by rw [htl]; simp [hacc0, hlpre]
  have hclacc : CleanL N acc.2 :=
    clean_elim N (List.ofFn x0) (hyl x0) post _ _ (fun g hg => (hnokpost g hg).1)
      (Exchange.inv_start N h pre _ (hyl x0) (by rw [← hwh]; exact hx0)) hclpre
  have hsth0 : acc0.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc0, Exchange.startStats_getD]; simp [hlpre, hhk]
  have hsth : acc.1.getD h (Stat.const false) = Stat.const true := by
    rw [hacc, elim_getD N h _ post acc0 (by omega)]; exact hsth0
  have hTk : ∀ t ∈ T, k ≤ t := by
    intro t ht
    rcases hT t ht with hr | ⟨r, g, _, _, hrh, htr⟩
    · have := reads_lt hcl hr; omega
    · have := reads_lt hcl hrh; have := reads_lt hcl htr; omega
  have hcount := Helpers.elim_count N acc0 post hnokpost (T.image fun t => t - k) (by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    have htk := hTk t ht
    have hpt : post[t - k]? = gs[t]? := by
      rw [hpost, List.getElem?_drop]; congr 1; omega
    rcases hT t ht with ⟨g, hg, hhg⟩ | ⟨r, g', hg', hop, hrh, ⟨g, hg, hrg⟩⟩
    · refine ⟨g, by rw [hpt]; exact hg, h, hhg, ?_, true, ?_⟩
      · have := (hcl t g hg).lt h hhg; omega
      · rw [← hacc]; exact hsth
    · refine ⟨g, by rw [hpt]; exact hg, N + r, hrg, ?_, ?_⟩
      · have := (hcl t g hg).lt _ hrg; omega
      · have hrk : k ≤ r := by have := reads_lt hcl hrh; omega
        obtain ⟨g'', hg'', hhg''⟩ := hrh
        rw [hg'] at hg''
        cases hg''
        have hpr : post[r - k]? = some g' := by
          rw [hpost, List.getElem?_drop]
          have e : k + (r - k) = r := by omega
          rw [e]; exact hg'
        obtain ⟨c, hc⟩ := exch_const_reader N post acc0 hnokpost h (r - k) g' hpr hop hhg''
          (by omega) hsth0
        refine ⟨c, ?_⟩
        have e : acc0.1.length + (r - k) = N + r := by omega
        rw [e] at hc; exact hc)
  have hcard : (T.image fun t => t - k).card = T.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have := hTk a ha; have := hTk b hb
    simp only at hab; omega
  rw [hcard, ← hacc] at hcount
  have hsize : acc.2.length + T.card ≤ gs.length := by
    have : acc0.2.length = k := by simp [hacc0, hlpre]
    omega
  have hwhA : ∀ x : Fin N → Bool, (wiresFrom acc.2 (List.ofFn x)).getD h false = vl gs x h := by
    intro x
    rw [htl, wiresFrom_append, hwh, getD_wiresFrom _ _ _ (by
      rw [length_wiresFrom, hyl]; simp [hacc0, hlpre]; exact hhk)]
  have hval : ∀ x : Fin N → Bool, vl gs x h = true →
      (acc.1.getD o (Stat.const false)).val (wiresFrom acc.2 (List.ofFn x)) = F x := by
    intro x hx
    rw [((hinv x hx).2 o).2, ← hev x]; rfl
  have hvalid : (acc.1.getD o (Stat.const false)).Valid (N + acc.2.length) :=
    ((hinv x0 hx0).2 o).1
  cases hst : acc.1.getD o (Stat.const false) with
  | const c =>
    cases c with
    | true =>
      exfalso
      apply hnotT
      intro x
      by_cases hx : vl gs x h = true
      · rw [← hval x hx, hst]; rfl
      · exact hcov x (by simpa using hx)
    | false =>
      refine ⟨pre ++ [⟨GateOp.not, [h]⟩], N + k, ?_, ?_, ?_⟩
      · intro p g hp
        by_cases hlt : p < pre.length
        · rw [List.getElem?_append_left hlt] at hp; exact hclpre p g hp
        · rw [List.getElem?_append_right (by omega)] at hp
          have hp0 : p - pre.length = 0 := by
            by_contra hne
            rw [List.getElem?_singleton, if_neg hne] at hp; cases hp
          rw [hp0, List.getElem?_singleton, if_pos rfl] at hp
          cases hp
          have hpl : p = k := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · intro x
        show (wiresFrom (pre ++ [⟨GateOp.not, [h]⟩]) (List.ofFn x)).getD (N + k) false = _
        rw [wiresFrom_append]
        have hl : (wiresFrom pre (List.ofFn x)).length = N + k := by
          rw [length_wiresFrom, hyl, hlpre]
        show ((wiresFrom pre (List.ofFn x)) ++ [GateOp.not.eval
          ([h].map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]).getD (N + k) false = _
        rw [getD_snoc_len _ _ _ _ hl]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
        rw [← hwh]
        by_cases hx : vl gs x h = true
        · rw [hx, ← hval x hx, hst]; rfl
        · rw [hcov x (by simpa using hx)]; simpa using hx
      · simp only [List.length_append, List.length_cons, List.length_nil, hlpre]
        omega
  | wire j =>
    rw [hst] at hvalid
    have hj : j < N + acc.2.length := hvalid
    set L := acc.2.length with hL
    refine ⟨acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩], N + L + 1, ?_, ?_, ?_⟩
    · intro p g hp
      by_cases hlt : p < L
      · rw [List.getElem?_append_left hlt] at hp; exact hclacc p g hp
      · rw [List.getElem?_append_right (by omega)] at hp
        by_cases h0 : p - L = 0
        · rw [h0] at hp
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          have hpl : p = L := by omega
          rw [hpl]
          exact Or.inl ⟨rfl, h, by omega, rfl⟩
        · by_cases h1 : p - L = 1
          · rw [h1] at hp
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hp
            subst hp
            have hpl : p = L + 1 := by omega
            rw [hpl]
            exact Or.inr ⟨Or.inr rfl, j, N + L, by omega, by omega, rfl⟩
          · obtain ⟨d, hd⟩ : ∃ d, p - L = d + 2 := ⟨p - L - 2, by omega⟩
            rw [hd] at hp
            simp at hp
    · intro x
      show (wiresFrom (acc.2 ++ [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [j, N + L]⟩])
        (List.ofFn x)).getD (N + L + 1) false = _
      rw [wiresFrom_append]
      set W := wiresFrom acc.2 (List.ofFn x) with hW
      have hl : W.length = N + L := by rw [hW, length_wiresFrom, hyl]
      set W' := W ++ [GateOp.not.eval ([h].map fun i => W.getD i false)] with hW'
      have hl' : W'.length = N + L + 1 := by simp [hW', hl]
      show (W' ++ [GateOp.or.eval ([j, N + L].map fun i => W'.getD i false)]).getD
        (N + L + 1) false = _
      rw [getD_snoc_len _ _ _ _ hl']
      have e1 : W'.getD j false = W.getD j false := List.getD_append _ _ _ _ (by omega)
      have e2 : W'.getD (N + L) false = !(W.getD h false) := by
        rw [hW', getD_snoc_len _ _ _ _ hl]; simp [GateOp.eval]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
        id, Bool.or_false, e1, e2]
      rw [hW, hwhA]
      by_cases hx : vl gs x h = true
      · rw [hx, ← hval x hx, hst]; simp [Stat.val]
      · have hx' : vl gs x h = false := by simpa using hx
        rw [hcov x hx', hx']; simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem out_lt_of_nc {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hev : ∀ x, vl gs x o = F x) (hnc : ∃ x y : Fin N → Bool, F x ≠ F y) :
    o < N + gs.length := by
  by_contra hc
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  rw [← hev x, ← hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
theorem stmtLift : StmtLift := by
  intro N F gs o p l h g hle hnc hg hop hin hbel
  have hcl := hle.hcl
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hlen := rdel_length N p l gs hp
  have ho := out_lt_of_nc hle.hev hnc
  have hlh : l < N + p ∧ h < N + p := by
    rcases hcl p g hg with ⟨h1, _⟩ | ⟨_, j, k, hj, hk, h2⟩
    · rw [hop] at h1; cases h1
    · rcases hin with e | e <;> rw [e] at h2 <;> simp at h2 <;> omega
  obtain ⟨hl, hh⟩ := hlh
  have hS : ∀ x : Fin N → Bool, vl gs x h = false → vl gs x (N + p) = vl gs x l := by
    intro x hx
    rw [vl_gate _ hcl x p g hg, hop]
    rcases hin with e | e <;> rw [e] <;> simp [hx, GateOp.eval]
  have hro : rd N p l o < N + (gs.length - 1) := by
    unfold rd; split_ifs <;> omega
  set gs2 := rdel N p l gs ++ [⟨GateOp.or, [rd N p l o, h]⟩] with hgs2
  have hcl' := rdel_clean N p l gs hcl hp hl
  have hcl2 : CleanL N gs2 := by
    intro j g' hj
    by_cases hj' : j < (rdel N p l gs).length
    · rw [hgs2, List.getElem?_append_left hj'] at hj
      exact hcl' j g' hj
    · rw [hgs2, List.getElem?_append_right (by omega)] at hj
      obtain ⟨e1, e2⟩ := List.getElem?_eq_some_iff.1 hj
      simp at e1
      have ej : j = (rdel N p l gs).length := by omega
      subst ej
      simp at e2
      subst e2
      exact Or.inr ⟨Or.inr rfl, rd N p l o, h, by omega, by omega, rfl⟩
  have hlast : (gs2)[gs.length - 1]? = some ⟨GateOp.or, [rd N p l o, h]⟩ := by
    rw [hgs2, List.getElem?_append_right (by omega)]
    rw [show gs.length - 1 - (rdel N p l gs).length = 0 by omega]; rfl
  have hval : ∀ x : Fin N → Bool, vl gs2 x (N + (gs.length - 1)) = F x := by
    intro x
    rw [vl_gate _ hcl2 x _ _ hlast]
    have e1 : vl gs2 x (rd N p l o) = vl (rdel N p l gs) x (rd N p l o) :=
      vl_append_lt _ _ x _ (by omega)
    have e2 : vl gs2 x h = vl gs x h := by
      rw [vl_append_lt _ _ x _ (by omega), rdel_prefix N p l gs hcl hp hl x h hh]
    simp only [List.map, GateOp.eval, e1, e2]
    cases hx : vl gs x h
    · rw [rdel_all N p l gs hcl hp hl x (hS x hx) o, hle.hev x]; simp
    · rw [hbel x hx]; simp
  refine ⟨least_of hle hcl2 hval (by simp [hgs2]; omega), ?_⟩
  intro hnt t ht
  have hpt := ht.lt_of_not hp hnt
  have := tailGE_rdel_app N F gs [⟨GateOp.or, [rd N p l o, h]⟩] p l t
    (fun x : Fin N → Bool => vl gs x h = false) hcl hp hl ht hpt hS
    (fun x hx => hbel x (by simpa using hx)) ?_
  · simpa using this
  · intro i hi
    simp at hi
    subst hi
    refine ⟨_, by simpa using hlast, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
    rw [← hval x]; simpa using hx
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem not_tailOK_and {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {j : ℕ} {g : Gate}
    (hg : gs[j]? = some g) (hop : g.op = GateOp.and) : ¬ TailOK N F gs j := by
  rintro ⟨g0, hg0, h | ⟨h, _⟩⟩ <;>
  · rw [hg] at hg0
    cases hg0
    rw [hop] at h
    cases h
theorem vl_and_true {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (x : Fin N → Bool) (p l h : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, h] ∨ g.inputs = [h, l]) (hx : vl gs x h = true) :
    vl gs x (N + p) = vl gs x l := by
  rw [vl_gate gs hcl x p g hg, hop]
  rcases hin with hi | hi <;> rw [hi] <;> simp [GateOp.eval, hx]
theorem stmtXMove : StmtXMove := by
  intro N F gs o p p' l q h g g' hL hnc hpp hg hop hin hg' hop' hin' hbel
  have hcl := hL.hcl
  have hp's : p' < gs.length := (List.getElem?_eq_some_iff.1 hg').1
  have hl : l < N + p := (hcl p g hg).lt l (by rcases hin with hi | hi <;> simp [hi])
  have hh : h < N + p := (hcl p g hg).lt h (by rcases hin with hi | hi <;> simp [hi])
  have hq : q < N + p' := (hcl p' g' hg').lt q (by rcases hin' with hi | hi <;> simp [hi])
  have ho : o < N + gs.length := by
    by_contra hc
    obtain ⟨x, y, hxy⟩ := hnc
    apply hxy
    rw [← hL.hev x, ← hL.hev y, vl_beyond _ x o (by omega), vl_beyond _ y o (by omega)]
  have hcl1 := rdel_clean N p' q gs hcl hp's hq
  have hlen1 := rdel_length N p' q gs hp's
  have hp1 : p < (rdel N p' q gs).length := by omega
  have hg1 : (rdel N p' q gs)[p]? = some g := by rw [rdel_get_lt N p' q gs hp's p hpp, hg]
  have hcl2 := rdel_clean N p l (rdel N p' q gs) hcl1 hp1 hl
  have hlen2 := rdel_length N p l (rdel N p' q gs) hp1
  have ho2 : rd N p l (rd N p' q o) < N + (rdel N p l (rdel N p' q gs)).length := by
    unfold rd
    split_ifs <;> omega
  have hh2 : h < N + (rdel N p l (rdel N p' q gs)).length := by omega
  have hgood : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p l (rdel N p' q gs)) x (rd N p l (rd N p' q o)) = F x ∧
      vl (rdel N p l (rdel N p' q gs)) x h = true := by
    intro x hx
    have hx1 := vl_and_true gs hcl x p' q h g' hg' hop' hin' hx
    have hx2 : vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
      rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
        rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
      exact vl_and_true gs hcl x p l h g hg hop hin hx
    refine ⟨?_, ?_⟩
    · rw [rdel_all N p l _ hcl1 hp1 hl x hx2, rdel_all N p' q gs hcl hp's hq x hx1, hL.hev x]
    · rw [rdel_prefix N p l _ hcl1 hp1 hl x h hh,
        rdel_prefix N p' q gs hcl hp's hq x h (by omega), hx]
  set gs2 := rdel N p l (rdel N p' q gs) with hgs2
  set o2 := rd N p l (rd N p' q o) with ho2def
  set new : List Gate := [⟨GateOp.not, [h]⟩, ⟨GateOp.or, [o2, N + gs2.length]⟩] with hnew
  have hget0 : (gs2 ++ new)[gs2.length]? = some ⟨GateOp.not, [h]⟩ := by simp [hnew]
  have hget1 : (gs2 ++ new)[gs2.length + 1]? = some ⟨GateOp.or, [o2, N + gs2.length]⟩ := by
    simp [hnew]
  have hclA : CleanL N (gs2 ++ new) := by
    intro j g0 hj
    by_cases hj2 : j < gs2.length
    · rw [List.getElem?_append_left hj2] at hj
      exact hcl2 j g0 hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hjl : j - gs2.length < 2 := by
        have := (List.getElem?_eq_some_iff.1 hj).1
        simpa [hnew] using this
      rcases (by omega : j - gs2.length = 0 ∨ j - gs2.length = 1) with e | e
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inl ⟨rfl, h, by omega, rfl⟩
      · rw [e] at hj
        simp [hnew] at hj
        subst hj
        exact Or.inr ⟨Or.inr rfl, o2, N + gs2.length, by omega, by omega, rfl⟩
  have hvtop : ∀ x : Fin N → Bool, vl (gs2 ++ new) x (N + (gs2.length + 1)) = F x := by
    intro x
    have h0 : vl (gs2 ++ new) x (N + gs2.length) = !vl gs2 x h := by
      rw [vl_gate _ hclA x _ _ hget0]
      simp [GateOp.eval, vl_append_lt gs2 new x h hh2]
    rw [vl_gate _ hclA x _ _ hget1]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id,
      Bool.or_false]
    rw [h0, vl_append_lt gs2 new x o2 ho2]
    by_cases hx : vl gs x h = true
    · obtain ⟨e1, e2⟩ := hgood x hx
      rw [e1, e2]
      simp
    · have hF := hbel x (by simpa using hx)
      have e2 : vl gs2 x h = vl gs x h := by
        rw [hgs2, rdel_prefix N p l _ hcl1 hp1 hl x h hh,
          rdel_prefix N p' q gs hcl hp's hq x h (by omega)]
      rw [hF, e2]
      simp [hx]
  have hlenA : (gs2 ++ new).length = gs.length := by simp [hnew]; omega
  refine ⟨gs2 ++ new, N + (gs2.length + 1),
    least_of hL hclA hvtop (le_of_eq hlenA), ?_⟩
  intro t ht
  have hpt' : p' + t < gs.length := ht.lt_of_not hp's (not_tailOK_and hg' hop')
  have hF : ∀ x : Fin N → Bool, ¬ (vl gs x h = true) → F x = true :=
    fun x hx => hbel x (by simpa using hx)
  have ht1 : TailGE N F (rdel N p' q gs) t := by
    have := tailGE_rdel_app N F gs [] p' q t (fun x => vl gs x h = true) hcl hp's hq ht hpt'
      (fun x hx => vl_and_true gs hcl x p' q h g' hg' hop' hin' hx) hF
      (fun i hi => absurd hi (by simp))
    simpa using this
  have hS2 : ∀ x : Fin N → Bool, vl gs x h = true →
      vl (rdel N p' q gs) x (N + p) = vl (rdel N p' q gs) x l := by
    intro x hx
    rw [rdel_prefix N p' q gs hcl hp's hq x (N + p) (by omega),
      rdel_prefix N p' q gs hcl hp's hq x l (by omega)]
    exact vl_and_true gs hcl x p l h g hg hop hin hx
  have hlen2' : gs2.length = (rdel N p' q gs).length - 1 := by omega
  have := tailGE_rdel_app N F (rdel N p' q gs) new p l t (fun x => vl gs x h = true) hcl1 hp1 hl
    ht1 (by omega) hS2 hF (by
      intro i hi
      have hi2 : i < 2 := by simpa [hnew] using hi
      rw [← hlen2']
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_, by simpa using hget0, Or.inl rfl⟩
      · refine ⟨_, hget1, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
        rw [show N + (gs2.length + 1) = N + (gs2.length + 1) from rfl, hvtop x] at hx
        exact hx)
  simpa [hnew] using this
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
def andSwap (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) : List Gate :=
  gs.set ph ⟨GateOp.not, [(y : ℕ)]⟩
theorem andSwap_length (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) :
    (andSwap gs ph y).length = gs.length := by
  simp [andSwap]
theorem andSwap_get_ne (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (r : ℕ) (hr : r ≠ ph) :
    (andSwap gs ph y)[r]? = gs[r]? := by
  simp [andSwap, Ne.symm hr]
theorem andSwap_get_eq (gs : List Gate) (ph : ℕ) {N : ℕ} (y : Fin N) (hph : ph < gs.length) :
    (andSwap gs ph y)[ph]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
  simp [andSwap, hph]
theorem andSwap_clean {N : ℕ} (gs : List Gate) (ph : ℕ) (y : Fin N) (hcl : CleanL N gs)
    (hph : ph < gs.length) : CleanL N (andSwap gs ph y) := by
  intro r g' hr'
  by_cases hrp : r = ph
  · subst hrp
    rw [andSwap_get_eq gs r y hph] at hr'
    cases hr'
    exact Or.inl ⟨rfl, y, by omega, rfl⟩
  · rw [andSwap_get_ne gs ph y r hrp] at hr'
    exact hcl r g' hr'
theorem andSwap_agree {N : ℕ} (gs : List Gate) (hcl : CleanL N gs) (p ph l : ℕ) (g : Gate)
    (y : Fin N) (hph : ph < gs.length) (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, N + ph] ∨ g.inputs = [N + ph, l]) (hlne : l ≠ N + ph)
    (hone : ∀ t, Reads gs t (N + ph) → t = p) (x : Fin N → Bool) (hlx : vl gs x l = false) :
    ∀ w, w ≠ N + ph → vl (andSwap gs ph y) x w = vl gs x w := by
  have hcl' := andSwap_clean gs ph y hcl hph
  have hlen := andSwap_length gs ph y
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwk : w < N
    · rw [vl_input _ x w hwk, vl_input gs x w hwk]
    · obtain ⟨r, rfl⟩ : ∃ r, w = N + r := ⟨w - N, by omega⟩
      have hrp : r ≠ ph := fun e => hw (by rw [e])
      cases hr : gs[r]? with
      | none =>
        have hl : gs.length ≤ r := List.getElem?_eq_none_iff.1 hr
        rw [vl_beyond _ x _ (by omega), vl_beyond gs x _ (by omega)]
      | some g' =>
        have hr' : (andSwap gs ph y)[r]? = some g' := by
          rw [andSwap_get_ne gs ph y r hrp]; exact hr
        rw [vl_gate _ hcl' x r g' hr', vl_gate gs hcl x r g' hr]
        by_cases hrp' : r = p
        · subst hrp'
          rw [hgp] at hr
          cases hr
          have hllt : l < N + r := (hcl r g hgp).lt l (by rcases hin with h | h <;> simp [h])
          have hl' : vl (andSwap gs ph y) x l = false := by rw [ih l hllt hlne]; exact hlx
          rw [hop]
          rcases hin with h | h <;> rw [h] <;> simp [GateOp.eval, hl', hlx]
        · congr 1
          apply List.map_congr_left
          intro a ha
          have hlt := (hcl r g' hr).lt a ha
          exact ih a hlt (fun e => hrp' (hone r ⟨g', hr, e ▸ ha⟩))
theorem andUpd_self {N : ℕ} (x : Fin N → Bool) (y : Fin N) (b : Bool) :
    Function.update x y b y = b := Function.update_self y b x
theorem and_core (n : ℕ) (F : (Fin (n + 1) → Bool) → Bool) (gs : List Gate) (o p ph l : ℕ)
    (g : Gate) (y : Fin (n + 1)) (L : Least (n + 1) F gs o) (b : Bool)
    (hnc : ∃ x x' : Fin (n + 1) → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (hgp : gs[p]? = some g) (hop : g.op = GateOp.and)
    (hin : g.inputs = [l, n + 1 + ph] ∨ g.inputs = [n + 1 + ph, l]) (hlne : l ≠ n + 1 + ph)
    (hph : ph < gs.length) (hone : ∀ t, Reads gs t (n + 1 + ph) → t = p)
    (ho2 : o ≠ n + 1 + ph)
    (hlx : ∀ x : Fin (n + 1) → Bool, x y = b → vl gs x l = false)
    (S : Finset ℕ) (hS : ∀ q ∈ S, RC n (andSwap gs ph y) y b q) :
    Drop F y b S.card gs.length := by
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hag : ∀ x : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o = F (Function.update x y b) := by
    intro x
    rw [andSwap_agree gs L.hcl p ph l g y hph hgp hop hin hlne hone _
      (hlx _ (andUpd_self x y b)) o ho2, L.hev]
  have hnc' : ∃ x x' : Fin (n + 1) → Bool,
      vl (andSwap gs ph y) (Function.update x y b) o
        ≠ vl (andSwap gs ph y) (Function.update x' y b) o := by
    obtain ⟨x, x', h⟩ := hnc
    exact ⟨x, x', by rw [hag, hag]; exact h⟩
  obtain ⟨s', hs', hc⟩ := save n (fun x => vl (andSwap gs ph y) x o) (andSwap gs ph y) o hcl'
    (fun _ => rfl) y b hnc' S hS
  refine ⟨s', by rw [andSwap_length] at hs'; exact hs', ?_⟩
  have e : (fun x : Fin (n + 1) → Bool => F (Function.update x y b))
      = fun x => (fun x => vl (andSwap gs ph y) x o) (Function.update x y b) := by
    funext x
    exact (hag x).symm
  rw [e]
  exact hc
theorem stmtAnd : StmtAnd := by
  intro n F gs o p ph l g y L hnc _hdep hgp hop hin hlit hph hone ho1 ho2
  have hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', h⟩ := hnc false
    exact ⟨_, _, h⟩
  have hlmem : l ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hhmem : n + 1 + ph ∈ g.inputs := by rcases hin with h | h <;> simp [h]
  have hp : p < gs.length := (List.getElem?_eq_some_iff.1 hgp).1
  have hphp : n + 1 + ph < n + 1 + p := (L.hcl p g hgp).lt _ hhmem
  have hllt : l < n + 1 + p := (L.hcl p g hgp).lt _ hlmem
  have hlne : l ≠ n + 1 + ph := by
    intro e
    apply L.no_alias hfnc p hp (n + 1 + ph) hphp
    intro u
    rw [vl_gate gs L.hcl u p g hgp, hop]
    rcases hin with h | h <;> rw [h, ← e] <;> simp [GateOp.eval]
  have hcl' := andSwap_clean gs ph y L.hcl hph
  have hgp' : (andSwap gs ph y)[p]? = some g := by
    rw [andSwap_get_ne gs ph y p (by omega)]; exact hgp
  obtain ⟨S, hpS, hSr⟩ := L.live hfnc p hp ho1
  have hSr' : Reads (andSwap gs ph y) S (n + 1 + p) := by
    obtain ⟨g', hg', hm⟩ := hSr
    exact ⟨g', by rw [andSwap_get_ne gs ph y S (by omega)]; exact hg', hm⟩
  have hphR : Reads (andSwap gs ph y) ph y := ⟨_, andSwap_get_eq gs ph y hph, by simp⟩
  have hpR : Reads (andSwap gs ph y) p l := ⟨g, hgp', hlmem⟩
  refine ⟨fun hly => ?_, fun hly => ?_⟩
  ·
    subst hly
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = false → vl gs x y = false := by
      intro x hx
      rw [vl_input gs x y y.isLt]
      exact hx
    have hcp : IsC n (andSwap gs ph y) y false (n + 1 + p) :=
      isC_reader hcl' y p g hgp' hlmem false (Or.inr (by simp [fixBit, hop]))
    have h3 := and_core n F gs o p ph y g y L false (hnc false) hgp hop hin hlne hph hone ho2 hlx
      {ph, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact rc_input false hphR
        · exact rc_input false hpR
        · exact rc_of_reads hSr' hcp)
    rwa [Finset.card_eq_three.2 ⟨ph, p, S, by omega, by omega, by omega, rfl⟩] at h3
  ·
    rcases hlit with e | ⟨pn, rfl, hpn⟩
    · exact absurd e hly
    have hpnp : pn < p := by omega
    have hpnph : pn ≠ ph := fun e => hlne (by rw [e])
    have hpn' : (andSwap gs ph y)[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩ := by
      rw [andSwap_get_ne gs ph y pn hpnph]; exact hpn
    have hlx : ∀ x : Fin (n + 1) → Bool, x y = true → vl gs x (n + 1 + pn) = false := by
      intro x hx
      rw [vl_not gs L.hcl x pn _ hpn (y : ℕ) rfl rfl, vl_input gs x y y.isLt]
      simp [hx]
    have hpnR : Reads (andSwap gs ph y) pn y := ⟨_, hpn', by simp⟩
    obtain ⟨c, hc⟩ := isC_reader hcl' y pn _ hpn' (by simp) true (Or.inl rfl)
    have hc0 : c = false := by
      have h1 := st_val_const n _ hcl' y true _ c hc (fun _ => false)
      rw [vl_not _ hcl' _ pn _ hpn' (y : ℕ) rfl rfl, vl_input _ _ y y.isLt] at h1
      simp [ins] at h1
      exact h1
    subst hc0
    have hcp : IsC n (andSwap gs ph y) y true (n + 1 + p) :=
      const_read n _ hcl' y true p g hgp' (n + 1 + pn) hlmem (by simp [hc, fixBit, hop])
    have h4 := and_core n F gs o p ph (n + 1 + pn) g y L true (hnc true) hgp hop hin hlne hph
      hone ho2 hlx {ph, pn, p, S} (by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact rc_input true hphR
        · exact rc_input true hpnR
        · exact rc_of_reads hpR ⟨false, hc⟩
        · exact rc_of_reads hSr' hcp)
    have hcard : ({ph, pn, p, S} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_eq_three.2 ⟨pn, p, S, by omega, by omega, by omega, rfl⟩]
    rwa [hcard] at h4
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem vl_dfree {N : ℕ} {D : Finset (Fin N)} {gs : List Gate} {h : ℕ} (hD : DFree D gs h)
    (u u' : Fin N → Bool) (hu : ∀ i, i ∉ D → u i = u' i) : vl gs u h = vl gs u' h := by
  unfold vl
  exact (agree_wiresFrom u u' gs _ _ _ (agree_inputs _ _)).2.2 h (fun i hi =>
    hu i (fun hiD => hD i hiD hi))
theorem out_ne_lit {N : ℕ} {F : (Fin N → Bool) → Bool} {gs : List Gate} {o : ℕ}
    (hcl : CleanL N gs) (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (y : Fin N)
    (hnc : ∀ b : Bool, ∃ x x' : Fin N → Bool,
      F (Function.update x y b) ≠ F (Function.update x' y b))
    (l : ℕ) (hl : IsLit N gs y l) : o ≠ l := by
  intro e
  subst e
  obtain ⟨x, x', hne⟩ := hnc false
  apply hne
  rw [← hev, ← hev]
  rcases hl with e | ⟨pn, e, hpn⟩
  · rw [e, vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
  · rw [e, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl, vl_not gs hcl _ pn _ hpn (y : ℕ) rfl rfl,
      vl_input _ _ _ y.isLt, vl_input _ _ _ y.isLt]
    simp
theorem win_core {N : ℕ} {F : (Fin N → Bool) → Bool} {D : Finset (Fin N)} {gs : List Gate}
    {o p : ℕ} {g : Gate} {y : Fin N} {l h : ℕ} (H : DeepHyp F D) (hcl : CleanL N gs)
    (hev : ∀ x : Fin N → Bool, vl gs x o = F x) (hO : OneReader D gs)
    (hF : Front D gs p g y l h) : ∀ x : Fin N → Bool, vl gs x h = fixBit g → F x = true := by
  obtain ⟨hp, hop, hin, hy, hl, hD⟩ := hF
  intro x hx
  cases hFx : F x with
  | true => rfl
  | false =>
  exfalso
  have hz : F (zeroOn D x) = false := by
    cases e : F (zeroOn D x) with
    | false => rfl
    | true => rw [H.mono x e] at hFx; cases hFx
  obtain ⟨x', hx'D, _, hF0, hF1⟩ := H.win y hy x hz
  have hagr : ∀ i, i ∉ D → x i = Function.update x' y true i := by
    intro i hi
    have hiy : i ≠ y := fun e => hi (e ▸ hy)
    rw [Function.update_of_ne hiy, hx'D i hi]
  have hagr' : ∀ i, i ∉ D → x i = x' i := fun i hi => (hx'D i hi).symm
  have hlmem : l ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hhmem : h ∈ g.inputs := by rcases hin with e | e <;> simp [e]
  have hc1 : vl gs x' (N + p) = fixBit g :=
    vl_abs gs hcl x' p g hp hop h hhmem (by rw [← vl_dfree hD x x' hagr']; exact hx)
  have hc2 : vl gs (Function.update x' y true) (N + p) = fixBit g :=
    vl_abs gs hcl _ p g hp hop h hhmem (by rw [← vl_dfree hD x _ hagr]; exact hx)
  have hol : o ≠ l := out_ne_lit hcl hev y (H.nc y hy) l hl
  have hoy : o ≠ (y : ℕ) := out_ne_lit hcl hev y (H.nc y hy) y (Or.inl rfl)
  have key := agree_B gs hcl x' (Function.update x' y true) (fun j => j = (y : ℕ) ∨ j = l)
    (o + 1)
    (by
      intro j hj hB
      rw [vl_input _ _ _ hj, vl_input _ _ _ hj]
      have hne : (⟨j, hj⟩ : Fin N) ≠ y := fun e => hB (Or.inl (by rw [← e]))
      rw [Function.update_of_ne hne])
    (by
      intro q g' hq _ hBq hBa _
      obtain ⟨a, ha, hBa⟩ := hBa
      have hreads : Reads gs q a := ⟨g', hq, ha⟩
      have hqp : q = p := by
        rcases hl with el | ⟨pn, el, hpn⟩
        · have hay : a = (y : ℕ) := by
            rcases hBa with e | e
            · exact e
            · rw [e, el]
          exact hO.1 y hy q p (hay ▸ hreads) ⟨g, hp, el ▸ hlmem⟩
        · rcases hBa with e | e
          · exfalso
            have hq' := hO.1 y hy q pn (e ▸ hreads) ⟨_, hpn, by simp⟩
            apply hBq
            right
            rw [el, hq']
          · exact hO.2 y hy pn hpn q p (by rw [← el, ← e]; exact hreads)
              ⟨g, hp, el ▸ hlmem⟩
      rw [hqp, hc1, hc2])
    o (by omega) (by rintro (e | e) <;> contradiction)
  rw [hev, hev, hF0, hF1] at key
  cases key
theorem stmtWin : StmtWin := by
  intro n F D gs o p g y l h H L hO hF
  have core := win_core H L.hcl L.hev hO hF
  refine ⟨fun e x hx => core x (by simp [fixBit, e, hx]),
    fun e => ⟨fun x hx => core x (by simp [fixBit, e, hx]), ?_⟩⟩
  by_contra hge
  have hlt : h < n + 1 := by omega
  have h0 := core (fun _ => false) (by rw [vl_input _ _ _ hlt]; simp [fixBit, e])
  rw [H.zero] at h0
  cases h0
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem vl_update_of_not_supp {N : ℕ} (gs : List Gate) (h : ℕ) (y : Fin N)
    (hy : y ∉ (suppsFrom gs (inputSupps N)).getD h ∅) (x : Fin N → Bool) (b : Bool) :
    vl gs (Function.update x y b) h = vl gs x h := by
  have A := agree_wiresFrom (Function.update x y b) x gs _ _ _
    (agree_inputs (Function.update x y b) x)
  refine A.2.2 h ?_
  intro i hi
  have hiy : i ≠ y := fun e => hy (e ▸ hi)
  exact Function.update_of_ne hiy b x
theorem stmtTwo : StmtExch → StmtWin → StmtTwo := by
  intro hEx hWin n F D gs o p g y l h hD L hOne hF hand hsec
  obtain ⟨hgp, _, hin, hyD, hlit, hfree⟩ := hF
  have hcl := L.hcl
  have hnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
    obtain ⟨x, x', hx⟩ := hD.nc y hyD false
    exact ⟨_, _, hx⟩
  obtain ⟨-, hW⟩ := hWin n F D gs o p g y l h hD L hOne ⟨hgp, Or.inl hand, hin, hyD, hlit, hfree⟩
  obtain ⟨hcov, hhN⟩ := hW hand
  have hT : ∀ T : Finset ℕ, (∀ t ∈ T, Reads gs t h ∨ ∃ (r : ℕ) (g : Gate), gs[r]? = some g ∧
      (g.op = GateOp.or ∨ g.op = GateOp.not) ∧ Reads gs r h ∧ Reads gs t (n + 1 + r)) →
      T.card ≤ 2 := by
    intro T hTm
    obtain ⟨gs', o', hc', he', hlen⟩ := hEx (n + 1) F gs o h T hcl L.hev hnc hcov hTm
    have := L.hmin gs' o' hc' he'
    omega
  have hpread : Reads gs p h := ⟨g, hgp, by rcases hin with e | e <;> rw [e] <;> simp⟩
  obtain ⟨r, hrp, hrr⟩ := hsec
  have hall : ∀ t, Reads gs t h → t = p ∨ t = r := by
    intro t ht
    by_contra hne
    push_neg at hne
    have := hT {p, r, t} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl hpread
      · exact Or.inl hrr
      · exact Or.inl ht)
    rw [Finset.card_insert_of_notMem (by simp [hrp.symm, hne.1.symm]),
      Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton] at this
    omega
  obtain ⟨gr, hgr, hhr⟩ := hrr
  have hrlen : r < gs.length := (List.getElem?_eq_some_iff.1 hgr).1
  have hhlt : h < n + 1 + r := reads_lt hcl ⟨gr, hgr, hhr⟩
  rcases hcl r gr hgr with ⟨hnot, j, _, hjin⟩ | ⟨hop, j, k, _, _, hjk⟩
  ·
    exfalso
    have hj : j = h := by rw [hjin] at hhr; simp at hhr; exact hhr.symm
    rw [hj] at hjin
    by_cases ho : o = n + 1 + r
    ·
      have h0 : F (zeroOn D (fun _ => false)) = false := by
        have : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
          funext i; simp [zeroOn]
        rw [this]; exact hD.zero
      obtain ⟨x', _, hx'y, hFx', hFx''⟩ := hD.win y hyD _ h0
      have e1 := L.hev x'
      have e2 := L.hev (Function.update x' y true)
      rw [ho, vl_not gs hcl _ r gr hgr h hnot hjin] at e1 e2
      rw [vl_update_of_not_supp gs h y (hfree y hyD) x' true] at e2
      have : F x' = F (Function.update x' y true) := by rw [← e1, ← e2]
      rw [this, hFx''] at hFx'
      exact Bool.noConfusion hFx'
    · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
      have htp : t ≠ p := by
        rintro rfl
        obtain ⟨g2, hg2, hmem⟩ := htr
        have := gate_eq hgp hg2 rfl
        subst this
        have hm : n + 1 + r = l ∨ n + 1 + r = h := by
          rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
        rcases hm with e | e
        · rcases hlit with e' | ⟨pn, e', hpn⟩
          · have := y.isLt; omega
          · have hrpn : r = pn := by omega
            subst hrpn
            have := gate_eq hgr hpn rfl
            rw [this] at hjin
            simp at hjin
            have := y.isLt; omega
        · omega
      have := hT {p, r, t} (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl hpread
        · exact Or.inl ⟨gr, hgr, hhr⟩
        · exact Or.inr ⟨r, gr, hgr, Or.inr hnot, ⟨gr, hgr, hhr⟩, htr⟩)
      rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
      omega
  · rcases hop with hop | hop
    ·
      refine ⟨r, gr, (if j = h then k else j), hrp, hgr, hop, ?_, hall⟩
      rw [hjk] at hhr ⊢
      by_cases hjh : j = h
      · subst hjh; right; simp
      · left
        simp at hhr ⊢
        omega
    ·
      exfalso
      by_cases ho : o = n + 1 + r
      ·
        apply hnc.elim
        intro x hx
        obtain ⟨x', hxx'⟩ := hx
        have key : ∀ z : Fin (n + 1) → Bool, F z = true := by
          intro z
          cases hz : vl gs z h
          · exact hcov z hz
          · rw [← L.hev z, ho, vl_gate gs hcl z r gr hgr, hop, hjk]
            rw [hjk] at hhr
            simp at hhr
            rcases hhr with e | e <;> subst e <;> simp [GateOp.eval, hz]
        exact hxx' (by rw [key x, key x'])
      · obtain ⟨t, hrt, htr⟩ := L.live hnc r hrlen ho
        have htp : t ≠ p := by
          rintro rfl
          obtain ⟨g2, hg2, hmem⟩ := htr
          have := gate_eq hgp hg2 rfl
          subst this
          have hm : n + 1 + r = l ∨ n + 1 + r = h := by
            rcases hin with e | e <;> rw [e] at hmem <;> simp at hmem <;> omega
          rcases hm with e | e
          · rcases hlit with e' | ⟨pn, e', hpn⟩
            · have := y.isLt; omega
            · have hrpn : r = pn := by omega
              subst hrpn
              have := gate_eq hgr hpn rfl
              rw [this] at hop
              exact GateOp.noConfusion hop
          · omega
        have := hT {p, r, t} (by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Or.inl hpread
          · exact Or.inl ⟨gr, hgr, hhr⟩
          · exact Or.inr ⟨r, gr, hgr, Or.inl hop, ⟨gr, hgr, hhr⟩, htr⟩)
        rw [Finset.card_insert_of_notMem (by simp [hrp.symm, htp.symm]),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
        omega
end Maj.EdgeFn
namespace Maj.EdgeFn
open PEqualNP.MetaComplexity
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
theorem front_suppsFrom_prefix {m : ℕ} (gs : List Gate) :
    ∀ L : List (Finset (Fin m)), ∃ T, suppsFrom gs L = L ++ T := by
  induction gs with
  | nil => intro L; exact ⟨[], by simp [suppsFrom]⟩
  | cons g gs ih =>
    intro L
    obtain ⟨T, hT⟩ := ih (L ++ [gateSupp L g])
    exact ⟨[gateSupp L g] ++ T, by
      show suppsFrom gs (L ++ [gateSupp L g]) = _
      rw [hT, List.append_assoc]⟩
theorem front_supp_input {m : ℕ} (gs : List Gate) (i : ℕ) (hi : i < m) :
    (suppsFrom gs (inputSupps m)).getD i ∅ = {(⟨i, hi⟩ : Fin m)} := by
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix gs (inputSupps m)
  rw [hT, List.getD_append _ _ _ _ (by simp [inputSupps]; exact hi)]
  simp [inputSupps, hi]
theorem front_supp_beyond {m : ℕ} (gs : List Gate) (w : ℕ) (hw : m + gs.length ≤ w) :
    (suppsFrom gs (inputSupps m)).getD w ∅ = ∅ :=
  List.getD_eq_default _ _ (by rw [length_suppsFrom]; simp [inputSupps]; omega)
theorem front_supp_gate {m : ℕ} (gs : List Gate) (hcl : CleanL m gs) (p : ℕ) (g : Gate)
    (hp : gs[p]? = some g) (i : Fin m) :
    i ∈ (suppsFrom gs (inputSupps m)).getD (m + p) ∅ ↔
      ∃ a ∈ g.inputs, i ∈ (suppsFrom gs (inputSupps m)).getD a ∅ := by
  have hlt := (hcl p g hp).lt
  obtain ⟨pre, post, rfl, rfl⟩ := split_at gs p g hp
  set L0 := suppsFrom pre (inputSupps m) with hL0
  have hl0 : L0.length = m + pre.length := by rw [hL0, length_suppsFrom]; simp [inputSupps]
  have e : suppsFrom (pre ++ g :: post) (inputSupps m)
      = suppsFrom post (L0 ++ [gateSupp L0 g]) := by
    rw [suppsFrom_append]; rfl
  obtain ⟨T, hT⟩ := front_suppsFrom_prefix post (L0 ++ [gateSupp L0 g])
  have full : ∀ j, j < m + pre.length →
      (suppsFrom (pre ++ g :: post) (inputSupps m)).getD j ∅ = L0.getD j ∅ := by
    intro j hj
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]; omega), getD_snoc_ne _ _ _ _ (by omega)]
  have top : (suppsFrom (pre ++ g :: post) (inputSupps m)).getD (m + pre.length) ∅
      = gateSupp L0 g := by
    rw [e, hT, List.getD_append _ _ _ _ (by simp [hl0]), ← hl0, getD_snoc_eq]
  rw [top, mem_gateSupp]
  constructor
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [full a (hlt a ha)]; exact hia⟩
  · rintro ⟨a, ha, hia⟩
    exact ⟨a, ha, by rw [← full a (hlt a ha)]; exact hia⟩
section S7
variable {n : ℕ} {F : (Fin (n + 1) → Bool) → Bool} {D : Finset (Fin (n + 1))} {gs : List Gate}
  {o : ℕ}
theorem front_nlit (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool) :
    ¬ ∀ u, F u = xor (u y) c := by
  intro h
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  apply hx
  rw [h, h]
  simp
theorem front_fnc (DH : DeepHyp F D) {y : Fin (n + 1)} (hy : y ∈ D) :
    ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x' := by
  obtain ⟨x, x', hx⟩ := DH.nc y hy false
  exact ⟨_, _, hx⟩
theorem front_dep (DH : DeepHyp F D) (L : Least (n + 1) F gs o) {y : Fin (n + 1)} (hy : y ∈ D) :
    y ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅ := by
  have hz : zeroOn D (fun _ : Fin (n + 1) => false) = fun _ => false := by
    funext i; simp [zeroOn]
  obtain ⟨x', -, -, hF0, hF1⟩ := DH.win y hy (fun _ => false) (by rw [hz]; exact DH.zero)
  by_contra hno
  have hag := (agree_wiresFrom (Function.update x' y true) x' gs _ _ _
    (agree_inputs _ _)).2.2 o (by
      intro k hk
      have : k ≠ y := fun e => hno (e ▸ hk)
      simp [Function.update_of_ne this])
  have e : F (Function.update x' y true) = F x' := by
    rw [← L.hev, ← L.hev]
    exact hag
  rw [hF0, hF1] at e
  cases e
theorem front_dlit (L : Least (n + 1) F gs o) (hfnc : ∃ x x' : Fin (n + 1) → Bool, F x ≠ F x')
    (p0 : ℕ) (hmin : ∀ r < p0, ∀ g, gs[r]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) →
      ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅) :
    ∀ w, w < n + 1 + p0 → (∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD w ∅) →
      ∃ y ∈ D, ∃ c : Bool, (∀ u, vl gs u w = xor (u y) c) ∧
        (w = y ∨ ∃ pn, pn < p0 ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rintro hw ⟨i, hi, his⟩
    by_cases hwn : w < n + 1
    · rw [front_supp_input gs w hwn, Finset.mem_singleton] at his
      subst his
      exact ⟨⟨w, hwn⟩, hi, false, fun u => by rw [vl_input gs u w hwn]; simp, Or.inl rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, w = n + 1 + r := ⟨w - (n + 1), by omega⟩
      cases hg : gs[r]? with
      | none =>
        have hlen : gs.length ≤ r := List.getElem?_eq_none_iff.1 hg
        rw [front_supp_beyond gs _ (by omega)] at his
        simp at his
      | some g =>
        have hrl : r < gs.length := (List.getElem?_eq_some_iff.1 hg).1
        rcases L.hcl r g hg with ⟨hop, j, hj, hin⟩ | ⟨hop, _⟩
        · obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl r g hg i).1 his
          rw [hin, List.mem_singleton] at ha
          subst ha
          obtain ⟨y, hy, c, hv, hs⟩ := ih a (by omega) (by omega) ⟨i, hi, hia⟩
          rcases hs with e | ⟨pn, hpn, e, hgpn⟩
          · have hge : g = ⟨GateOp.not, [(y : ℕ)]⟩ := by
              cases g
              simp only at hop hin
              rw [hop, hin, e]
            refine ⟨y, hy, !c, fun u => ?_, Or.inr ⟨r, by omega, rfl, by rw [← hge]; exact hg⟩⟩
            rw [vl_not gs L.hcl u r g hg a hop hin, hv]
            cases u y <;> cases c <;> rfl
          · exfalso
            have hpl : pn < gs.length := (List.getElem?_eq_some_iff.1 hgpn).1
            refine L.no_alias hfnc r hrl y (by have := y.isLt; omega) (fun u => ?_)
            rw [vl_not gs L.hcl u r g hg a hop hin, e,
              vl_not gs L.hcl u pn _ hgpn (y : ℕ) rfl rfl, vl_input gs u y y.isLt]
            simp
        · exact absurd his (hmin r (by omega) g hg hop i hi)
theorem front_out (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (p : ℕ) (g : Gate)
    (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (l : ℕ)
    (hl : l ∈ g.inputs) {y : Fin (n + 1)} (hy : y ∈ D) (c : Bool)
    (hv : ∀ u, vl gs u l = xor (u y) c) : o ≠ n + 1 + p := by
  intro e
  obtain ⟨x, x', hx⟩ := DH.nc y hy (xor (fixBit g) c)
  have hc : ∀ z : Fin (n + 1) → Bool, F (Function.update z y (xor (fixBit g) c)) = fixBit g := by
    intro z
    rw [← L.hev, e]
    refine vl_abs gs L.hcl _ p g hg hop l hl ?_
    rw [hv]
    simp
  exact hx (by rw [hc, hc])
theorem front_two (DH : DeepHyp F D) (L : Least (n + 1) F gs o) (OR : OneReader D gs) (p : ℕ)
    (g : Gate) (hg : gs[p]? = some g) (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (j k : ℕ)
    (hin : g.inputs = [j, k]) (hj : j < n + 1 + p) (hk : k < n + 1 + p)
    (yj : Fin (n + 1)) (hyj : yj ∈ D) (cj : Bool) (hvj : ∀ u, vl gs u j = xor (u yj) cj)
    (hsj : j = yj ∨ ∃ pn, pn < p ∧ j = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yj : ℕ)]⟩)
    (yk : Fin (n + 1)) (hyk : yk ∈ D) (ck : Bool) (hvk : ∀ u, vl gs u k = xor (u yk) ck)
    (hsk : k = yk ∨ ∃ pn, pn < p ∧ k = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(yk : ℕ)]⟩) :
    False := by
  have hfnc := front_fnc DH hyj
  have htl : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  have hRj : Reads gs p j := ⟨g, hg, by rw [hin]; simp⟩
  have hRk : Reads gs p k := ⟨g, hg, by rw [hin]; simp⟩
  have hopnd : ∀ (w : ℕ) (v : Fin (n + 1)), v ∈ D → Reads gs p w →
      (w = v ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(v : ℕ)]⟩) →
      ∀ p' a, (a = (v : ℕ) ∨ a = w) → Reads gs p' a → n + 1 + p' ≠ w → p' = p := by
    intro w v hv hw hs p' a ha hr hne
    rcases hs with e | ⟨r, _, er, hg'⟩
    · have ha' : a = v := by
        rcases ha with ha | ha
        · exact ha
        · rw [ha, e]
      rw [ha'] at hr
      exact OR.1 v hv p' p hr (by rw [← e]; exact hw)
    · have hrv : Reads gs r v := ⟨_, hg', by simp⟩
      rcases ha with ha | ha
      · rw [ha] at hr
        have := OR.1 v hv p' r hr hrv
        exact (hne (by rw [this, er])).elim
      · rw [ha, er] at hr
        rw [er] at hw
        exact OR.2 v hv r hg' p' p hr hw
  have hvjk : yj ≠ yk := by
    intro e
    have hjk : j ≠ k := by
      intro e'
      subst e'
      exact L.no_alias hfnc p htl j hj (fun u => by
        rw [vl_gate gs L.hcl u p g hg, hin]
        rcases hop with h | h <;> rw [h] <;> simp [GateOp.eval])
    rcases hsj with ej | ⟨r1, hr1, ej, hg1⟩ <;> rcases hsk with ek | ⟨r2, hr2, ek, hg2⟩
    · exact hjk (by rw [ej, ek, e])
    · have := OR.1 yj hyj p r2 (by rw [← ej]; exact hRj) ⟨_, hg2, by rw [← e]; simp⟩
      omega
    · have := OR.1 yk hyk p r1 (by rw [← ek]; exact hRk) ⟨_, hg1, by rw [e]; simp⟩
      omega
    · have := OR.1 yj hyj r1 r2 ⟨_, hg1, by simp⟩ ⟨_, hg2, by rw [← e]; simp⟩
      exact hjk (by rw [ej, ek, this])
  have KC : ∀ u u' : Fin (n + 1) → Bool, (∀ i, i ≠ yj → i ≠ yk → u i = u' i) →
      vl gs u (n + 1 + p) = vl gs u' (n + 1 + p) → F u = F u' := by
    intro u u' hagr hgv
    rw [← L.hev, ← L.hev]
    refine agree_B gs L.hcl u u' (fun a => a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) (o + 1)
      ?_ ?_ o (by omega) ?_
    · intro a ha hBa
      have hBa' : ¬ (a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k) := hBa
      rw [vl_input gs u a ha, vl_input gs u' a ha]
      apply hagr
      · intro e
        exact hBa' (Or.inl (congrArg Fin.val e))
      · intro e
        exact hBa' (Or.inr (Or.inl (congrArg Fin.val e)))
    · intro p' g' hp' _ hB' hr _
      have hB'' : ¬ (n + 1 + p' = (yj : ℕ) ∨ n + 1 + p' = (yk : ℕ) ∨ n + 1 + p' = j ∨
          n + 1 + p' = k) := hB'
      obtain ⟨a, ha, hBa⟩ := hr
      have hBa' : a = (yj : ℕ) ∨ a = (yk : ℕ) ∨ a = j ∨ a = k := hBa
      have hR : Reads gs p' a := ⟨g', hp', ha⟩
      have hpt : p' = p := by
        rcases hBa' with e | e | e | e
        · exact hopnd j yj hyj hRj hsj p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inl e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
        · exact hopnd j yj hyj hRj hsj p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inl e'))))
        · exact hopnd k yk hyk hRk hsk p' a (Or.inr e) hR
            (fun e' => hB'' (Or.inr (Or.inr (Or.inr e'))))
      rw [hpt]
      exact hgv
    · intro hB
      have hB' : o = (yj : ℕ) ∨ o = (yk : ℕ) ∨ o = j ∨ o = k := hB
      rcases hB' with e | e | e | e
      · exact front_nlit DH hyj false (fun x => by
          rw [← L.hev, e, vl_input gs x yj yj.isLt]; simp)
      · exact front_nlit DH hyk false (fun x => by
          rw [← L.hev, e, vl_input gs x yk yk.isLt]; simp)
      · exact front_nlit DH hyj cj (fun x => by rw [← L.hev, e, hvj])
      · exact front_nlit DH hyk ck (fun x => by rw [← L.hev, e, hvk])
  have hag : ∀ (x : Fin (n + 1) → Bool) (a b a' b' : Bool), ∀ i, i ≠ yj → i ≠ yk →
      set2 x yj a yk b i = set2 x yj a' yk b' i := by
    intro x a b a' b' i e1 e2
    rw [set2_o x yj yk a b i e1 e2, set2_o x yj yk a' b' i e1 e2]
  have hval : ∀ (x : Fin (n + 1) → Bool) (a b : Bool),
      vl gs (set2 x yj a yk b) (n + 1 + p) = g.op.eval [xor a cj, xor b ck] := by
    intro x a b
    rw [vl_gate gs L.hcl _ p g hg, hin]
    simp only [List.map_cons, List.map_nil]
    rw [hvj, hvk, set2_p x hvjk, set2_q x]
  apply DH.nf yj hyj yk hyk hvjk
  rcases hop with hop | hop
  · refine ⟨!cj, !ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
  · refine ⟨cj, ck, fun x => ⟨KC _ _ (hag x _ _ _ _) ?_, KC _ _ (hag x _ _ _ _) ?_⟩⟩ <;>
      rw [hval, hval, hop] <;> cases cj <;> cases ck <;> rfl
end S7
theorem stmtFront : StmtFront := by
  intro n F D gs o DH hD L OR
  classical
  obtain ⟨y0, hy0⟩ := hD
  have hfnc := front_fnc DH hy0
  by_cases hex : ∃ p g, gs[p]? = some g ∧ (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + p) ∅
  · obtain ⟨g, hg, hop, i, hi, his⟩ := Nat.find_spec hex
    set p := Nat.find hex with hpdef
    have hmin : ∀ r < p, ∀ g', gs[r]? = some g' → (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r hr g' hg' hop' i hi his => Nat.find_min hex hr ⟨g', hg', hop', i, hi, his⟩
    rcases L.hcl p g hg with ⟨hop2, _⟩ | ⟨_, j, k, hj, hk, hin⟩
    · rcases hop with h | h <;> rw [h] at hop2 <;> cases hop2
    obtain ⟨a, ha, hia⟩ := (front_supp_gate gs L.hcl p g hg i).1 his
    rw [hin] at ha
    have hlitof : ∀ (w : ℕ) (y : Fin (n + 1)),
        (w = y ∨ ∃ pn, pn < p ∧ w = n + 1 + pn ∧ gs[pn]? = some ⟨GateOp.not, [(y : ℕ)]⟩) →
        IsLit (n + 1) gs y w := by
      rintro w y (e | ⟨pn, _, e, hpn⟩)
      · exact Or.inl e
      · exact Or.inr ⟨pn, e, hpn⟩
    by_cases mj : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD j ∅ <;>
      by_cases mk : ∃ i ∈ D, i ∈ (suppsFrom gs (inputSupps (n + 1))).getD k ∅
    · exfalso
      obtain ⟨yj, hyj, cj, hvj, hsj⟩ := front_dlit L hfnc p hmin j hj mj
      obtain ⟨yk, hyk, ck, hvk, hsk⟩ := front_dlit L hfnc p hmin k hk mk
      exact front_two DH L OR p g hg hop j k hin hj hk yj hyj cj hvj hsj yk hyk ck hvk hsk
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin j hj mj
      refine ⟨p, g, y, j, k, ⟨hg, hop, Or.inl hin, hy, hlitof j y hs,
        fun y' hy' hm => mk ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop j (by rw [hin]; simp) hy c hv⟩
    · obtain ⟨y, hy, c, hv, hs⟩ := front_dlit L hfnc p hmin k hk mk
      refine ⟨p, g, y, k, j, ⟨hg, hop, Or.inr hin, hy, hlitof k y hs,
        fun y' hy' hm => mj ⟨y', hy', hm⟩⟩,
        front_out DH L p g hg hop k (by rw [hin]; simp) hy c hv⟩
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact mj ⟨i, hi, hia⟩
      · exact mk ⟨i, hi, hia⟩
  · exfalso
    have hmin : ∀ r < gs.length, ∀ g', gs[r]? = some g' →
        (g'.op = GateOp.and ∨ g'.op = GateOp.or) →
        ∀ i ∈ D, i ∉ (suppsFrom gs (inputSupps (n + 1))).getD (n + 1 + r) ∅ :=
      fun r _ g' hg' hop' i hi his => hex ⟨r, g', hg', hop', i, hi, his⟩
    by_cases hol : o < n + 1 + gs.length
    · obtain ⟨y, hy, c, hv, _⟩ := front_dlit L hfnc gs.length hmin o hol
        ⟨y0, hy0, front_dep DH L hy0⟩
      exact front_nlit DH hy c (fun u => by rw [← L.hev, hv])
    · obtain ⟨x, x', hxx⟩ := hfnc
      apply hxx
      rw [← L.hev, ← L.hev, vl_beyond gs x o (by omega), vl_beyond gs x' o (by omega)]
end Maj.EdgeFn
namespace Maj
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_136686.Maj.Helpers
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.PermInputs
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Forest
open PEqualNP.Outside.L_meta_136686.Maj.Helpers.Readers
open PEqualNP.Outside.L_meta_136686.Maj.EdgeFn
theorem stmtML_final : StmtML :=
  stmtML stmtAnd (stmtExt stmtLift stmtXMove stmtFront stmtWin (stmtTwo stmtExch stmtWin))
end Maj

namespace CoreCertificate
-- Exact seven-input certificate and two-gate restriction from L-meta-8457, Apache-2.0.
-- b94909b080d5672322943bbc9107581ebd8f1ba8:lean/PEqualNP/Outside/L_meta_8457.lean
abbrev Q:=Bool
abbrev K:=Nat×Nat
abbrev J:=List K
abbrev V:=List (Nat×Nat×Nat×Nat)
abbrev M:=List Nat
abbrev I:=List Q
abbrev F (n:Nat):=Fin n->Q
abbrev Z (n:Nat):=F n->Q
abbrev X (n:Nat):=List (Z n×Nat)
open Nat (land lor xor shiftRight shiftLeft add sub mul div mod beq ble blt)
lemma jV:(false=true)=False:=Bool.false_eq_true
lemma jW {b:Q}:(true&&b)=b:=Bool.true_and b
lemma jX {a b:Q}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma jY {a b:Q}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma jZ:(!false)=true:=Bool.not_false
lemma kt {b:Q}:((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma kA {α:Type _} (l1 l2 l3:List α):(l1++l2)++l3=l1++(l2++l3):=List.append_assoc l1 l2 l3
lemma kB {α β:Type _} {f : α->β}{a : α}{l:List α}:(a::l).map f=f a::l.map f:=List.map_cons
lemma kC {α:Type _} {a b : α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma kD {α:Type _} {a : α}{l:List α}:(a::l).length=l.length+1:=List.length_cons
lemma kE {α:Type _} {l1 l2:List α}:(l1++l2).length=l1.length+l2.length:=List.length_append
lemma kF {α:Type _} {a : α}{l:List α}:(a::l).reverse=l.reverse++[a]:=List.reverse_cons
lemma kG {α β:Type _} {f : α->β->β}{b : β}{a : α}{l:List α}:(a::l).foldr f b=f a (l.foldr f b):=List.foldr_cons
lemma kH {α:Type _} {p : α->Q}{l:List α}:l.all p=true↔∀x∈l,p x=true:=List.all_eq_true
lemma kJ {α:Type _} {p : α->Q}{l:List α}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma kK {n i:Nat}:(2 ^ n - 1).testBit i=decide (i < n):=by simp[Nat.testBit_two_pow_sub_one]
lemma kL {x y:Nat}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma kM {x y i:Nat}:(x|||y).testBit i=(x.testBit i||y.testBit i):=by simp[Nat.testBit_or]
lemma kN {x y i:Nat}:(x&&&y).testBit i=(x.testBit i&&y.testBit i):=by simp[Nat.testBit_and]
lemma kP {x y i:Nat}:(x^^^y).testBit i=(x.testBit i ^^ y.testBit i):=by simp[Nat.testBit_xor]
lemma kQ {x k i:Nat}:(x >>> k).testBit i=x.testBit (k+i):=by simp[Nat.testBit_shiftRight]
lemma kR {x y:Nat}:Nat.lor x y=x|||y:=Nat.lor_eq
lemma kS {x y:Nat}:Nat.land x y=x&&&y:=Nat.land_eq
lemma kT {x y:Nat}:Nat.xor x y=x^^^y:=Nat.xor_eq
lemma kU {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma kV {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀a,β a}{a b : α}{v : β a}(h:b≠a):Function.update f a v b=f b:=Function.update_of_ne h v f
lemma kW {α:Type _} [DecidableEq α] {β : α->Sort _} {f:∀a,β a}{a : α}{v : β a}:Function.update f a v a=v:=Function.update_self a v f
lemma kX {α β:Type _} {f : α->β}{l1 l2:List α}:(l1++l2).map f=l1.map f++l2.map f:=List.map_append
lemma kY {α β:Type _} (f : α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma hU {α:Type _} {l:List α}:l++[]=l:=List.append_nil l
lemma kZ {α:Type _} {a : α}{l1 l2:List α}:(a::l1)++l2=a::(l1++l2):=List.cons_append
lemma mE {α:Type _} {a : α} {l₁ l₂:List α}:(l₁++a::l₂).Perm (a::(l₁++l₂)):=List.perm_middle
lemma mF (a b:Nat):a+b=b+a:=Nat.add_comm a b
lemma mG (a b d:Nat):a+b+d=a+(b+d):=Nat.add_assoc a b d
lemma mH {a:Nat}:a+0=a:=Nat.add_zero a
lemma mJ (a:Nat):0<=a:=Nat.zero_le a
lemma hV {a:Q}:(a&&true)=a:=Bool.and_true a
lemma mK {a:Q}:(a ^^ true)=!a:=Bool.bne_true a
lemma mL (n:Nat):0 < 2 ^ n:=Nat.two_pow_pos n
lemma mM {α β:Type _} {f : α->β}{b : β}{l:List α}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma hW {α β γ:Type _} {g : β->γ}{f : α->β}{l:List α}:(l.map f).map g=l.map (g ∘ f):=List.map_map
lemma mN {α β γ:Type _} (f : β->γ)(g : α->β):f ∘ g=fun x=>f (g x):=Function.comp_def f g
lemma mP {α:Type _} (l:List α):l.Perm l:=List.Perm.refl l
lemma mQ {α:Type _} (l:List α)(d : α){i:Nat}(h:l.length<=i):l.getD i d=d:=List.getD_eq_default l d h
lemma mR {α:Type _} (x : α){l1 l2:List α}(h:l1.Perm l2):(x::l1).Perm (x::l2):=List.Perm.cons x h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev G:=Gate
abbrev U:=List G
open Sum
open Function (update Bijective Injective bijective_id)
open List (ofFn range finRange)
open Fin (last snoc)
open Prod (fst)
abbrev nV:=HasCircuitSize
lemma jN {a:Nat}{l:M}:(a::l).sum=a+l.sum:=List.sum_cons
lemma jP {A:Type _}{a:A}{l:List A}:a∈a::l:=List.mem_cons_self
lemma jQ {A:Type _}{l:List A}:l.take l.length=l:=List.take_length
lemma jR {a b:Nat}(h:a<=b):min a b=a:=Nat.min_eq_left h
lemma jS {b:Q}:(b||false)=b:=Bool.or_false b
lemma jT {b:Q}:(false&&b)=false:=Bool.false_and b
lemma jU {b:Q}:(b=false)↔¬b=true:=Bool.eq_false_iff
lemma hX {A:Type _}{a:A}(b:A){l:List A}(h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma mS {A B:Type _}{f:A->B}:([]:List A).map f=[]:=List.map_nil
lemma mT {A:Type _}{l:List A}:[]++l=l:=List.nil_append l
lemma mU {A:Type _}{l1 l2:List A}:(l1++l2).reverse=l2.reverse++l1.reverse:=List.reverse_append
lemma mV {A:Type _}:([]:List A).reverse=[]:=List.reverse_nil
lemma mW {A:Type _}{a:A}{l:List A}:[a]++l=a::l:=List.singleton_append
lemma mX {A:Type _}{l1 l2:List A}{i:Nat}(h:i < l1.length):(l1++l2)[i]?=l1[i]?:=List.getElem?_append_left h
lemma mY {A:Type _}{l1 l2:List A}{i:Nat}(h:l1.length<=i):(l1++l2)[i]?=l2[i - l1.length]?:=List.getElem?_append_right h
lemma mZ {A:Type _}{l:List A}{i:Nat}(h:l.length<=i):l[i]?=none:=List.getElem?_eq_none h
lemma nA {a b:Nat}:(ble a b=true)=(a<=b):=Nat.ble_eq
lemma nB {a b:Nat}:(blt a b=true)=(a < b):=Nat.blt_eq
lemma nC {a b:Nat}:(beq a b=true)=(a=b):=Nat.beq_eq
lemma nD {a:Nat}:beq a a=true:=Nat.beq_refl a
lemma nE {a b:Q}:((a||b)=false)↔(a=false/\b=false):=Bool.or_eq_false_iff
lemma nF {a b:Q}:((a&&b)=false)↔(a=false\/b=false):=Bool.and_eq_false_iff
lemma nG {a b c:Q}:((a||b)||c)=(a||(b||c)):=Bool.or_assoc a b c
lemma nH:(!true)=false:=Bool.not_true
lemma nJ {b:Q}:(b&&false)=false:=Bool.and_false b
lemma nK {b:Q}:(false||b)=b:=Bool.false_or b
lemma nL {b:Q}:((!b)=false)=(b=true):=Bool.not_eq_false' b
lemma nM {i:Nat}:(0:Nat).testBit i=false:=Nat.zero_testBit i
lemma nN {a b i:Nat}:(a <<< b).testBit i=(decide (b<=i)&&a.testBit (i - b)):=by simp[Nat.testBit_shiftLeft]
lemma nP (n:Nat):n+1≠0:=Nat.succ_ne_zero n
lemma nQ {a b:Nat}(h:b<=a):a - b+b=a:=Nat.sub_add_cancel h
lemma nR (a b:Nat):a+b - b=a:=Nat.add_sub_cancel a b
lemma nS {p:Prop}(h:¬p->False):p:=Classical.byContradiction h
lemma nT {n i:Nat}:n.testBit i=decide (n / 2 ^ i % 2=1):=Nat.testBit_eq_decide_div_mod_eq
lemma nW {i j:Nat}:(2 ^ i).testBit j=decide (i=j):=Nat.testBit_two_pow
lemma hY {i:Nat}:(2 ^ i).testBit i=true:=Nat.testBit_two_pow_self
lemma hZ {x i:Nat}(h:x < 2 ^ i):x.testBit i=false:=Nat.testBit_eq_false_of_lt h
lemma jA {a b c:Nat}(h:0 < a)(hbc:b<=c):a ^ b<=a ^ c:=Nat.pow_le_pow_right h hbc
lemma jB {x n:Nat}(h:∀i ≥ n,x.testBit i=false):x < 2 ^ n:=Nat.lt_pow_two_of_testBit x h
lemma nX {a b:Nat}:add a b=a+b:=Nat.add_eq
lemma nY {a b:Nat}:sub a b=a - b:=Nat.sub_eq
lemma jC {A:Type _}{a:A}:¬a∈([]:List A):=List.not_mem_nil
lemma jD {A:Type _}{a:A}{l1 l2:List A}:a∈l1++l2↔a∈l1\/a∈l2:=List.mem_append
lemma jE {A:Type _}{n:Nat}{f:Fin n->A}{a:A}:a∈List.ofFn f↔∃i,f i=a:=List.mem_ofFn
lemma jF {n i:Nat}:i∈List.range n↔i < n:=List.mem_range
lemma jG {n:Nat}(i:Fin n):i∈List.finRange n:=List.mem_finRange i
lemma nZ {n:Nat}:(List.range n).length=n:=List.length_range
lemma pA {A:Type _}(l:List A):l.map id=l:=List.map_id l
lemma jH {A B:Type _}{f g:A->B}{l:List A}(h:∀a∈l,f a=g a):l.map f=l.map g:=List.map_congr_left h
lemma jJ {A:Type _}{l:List A}{i:Nat}{a:A}:l[i]?=some a↔∃h:i < l.length,l[i]=a:=List.getElem?_eq_some_iff
lemma jK {A:Type _}{l:List A}{i:Nat}(h:i < l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma jL {A:Type _}(l:List A)(d:A){i:Nat}(h:i < l.length):l.getD i d=l[i]:=List.getD_eq_getElem l d h
lemma pB {A:Type _}{i:Nat}{l:List A}:(l.take i).length=min i l.length:=List.length_take
lemma pC {A:Type _}:([]:List A).length=0:=List.length_nil
abbrev u6 (n:Nat):=(Fin n->Bool)->Bool
def q3 (gs:U)(w:I):I:=
 gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) w
lemma zd (gs gs':U) (w:I):q3 (gs++gs') w=q3 gs' (q3 gs w):=by simp[q3,List.foldl_append]
lemma y1 (gs:U):∀w:I,∃t:I,q3 gs w=w++t/\t.length=gs.length:=by
 induction gs with
 | nil=>intro w;exact⟨[],by simp[q3],rfl⟩
 | cons g gs ih =>
  intro w;obtain⟨t,b,c⟩:=ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]);refine⟨g.op.eval (g.inputs.map fun i=>w.getD i false)::t,?_,by simp[c]⟩
  have:q3 (g::gs) w
   = q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw[this,b];simp
lemma qu (gs:U)(w:I):(q3 gs w).length=w.length+gs.length:=by obtain⟨t,b,c⟩:=y1 gs w;rw[b];simp[c]
lemma ve (gs:U)(w:I)(i:Nat)(h:i < w.length):(q3 gs w).getD i false=w.getD i false:=by obtain⟨t,b,_⟩:=y1 gs w;rw[b,List.getD_append _ _ _ _ h]
def Ok (g:G):Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma q8 {α:Type} (L:List α)(S d : α)(j:Nat)(h:j≠L.length):(L++[S]).getD j d=L.getD j d:=by
 by_cases b:j < L.length
 . exact List.getD_append _ _ _ _ b
 . rw[mQ _ _ (by simp;omega),mQ _ _ (by omega)]
lemma z0 {α:Type} (L:List α)(S d : α):(L++[S]).getD L.length d=S:=by simp
lemma z2 {α:Type} (L:List α)(S d : α)(k:Nat)(h:L.length=k):(L++[S]).getD k d=S:=by subst h;simp
def yb {n:Nat} (L:List (Finset (Fin n))) (g:G):Finset (Fin n):=
 (g.inputs.map fun a=>L.getD a ∅).foldr (· ∪ ·) ∅
lemma q71 {n:Nat}(l:M) (F:Nat->Finset (Fin n)) (i:Fin n):i∈(l.map F).foldr (· ∪ ·) ∅↔∃a∈l,i∈F a:=by
 induction l with
 | nil=>simp
 | cons b l ih=>simp[ih]
lemma kf {n:Nat} (L:List (Finset (Fin n))) (g:G)(i:Fin n):i∈yb L g↔∃a∈g.inputs,i∈L.getD a ∅:=
 q71 _ _ _
def zb {n:Nat}(gs:U) (L:List (Finset (Fin n))):List (Finset (Fin n)):=
 gs.foldl (fun L g=>L++[yb L g]) L
def qr (n:Nat):List (Finset (Fin n)):=ofFn fun i:Fin n=>{i}
def rc {n:Nat}(x y:F n) (L:List (Finset (Fin n))) (w w':I):Prop:=
 L.length=w.length/\w.length=w'.length /\
  ∀j:Nat,(∀i∈L.getD j ∅,x i=y i)->w.getD j false=w'.getD j false
lemma k6 {n:Nat}(x y:F n)(gs:U):∀(L:List (Finset (Fin n))) (w w':I),rc x y L w w'->rc x y (zb gs L) (q3 gs w) (q3 gs w'):=by
 induction gs with
 | nil=>intro L w w' h;exact h
 | cons g gs ih =>
  intro L w w' h;obtain⟨c,d,e⟩:=h;apply ih (L++[yb L g])
    (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)])
    (w'++[g.op.eval (g.inputs.map fun i=>w'.getD i false)])
  refine⟨by simp[c],by simp[d],?_⟩
  intro j b;by_cases s:j=L.length
  . subst s;rw[z0] at b;rw[c,z0,d,z0]
    congr 1
    apply jH
    intro a t;exact e a (fun i hi=>b i ((kf L g i).2 ⟨a,t,hi⟩))
  . rw[q8 _ _ _ _ s] at b;rw[q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
    exact e j b
lemma j4 {n:Nat}(x y:F n):rc x y (qr n) (ofFn x) (ofFn y):=by
 refine⟨by simp[qr],by simp,?_⟩
 intro j c;by_cases b:j < n
 . have d:x ⟨j,b⟩=y ⟨j,b⟩:=c _ (by simp[qr,b]);simp[b,d]
 . rw[mQ _ _ (by simp;omega),mQ _ _ (by simp;omega)]
def lv {n:Nat}(t:Nat) (L:List (Finset (Fin n))):Prop:=
 ∀W:Finset Nat,(W.biUnion fun j=>L.getD j ∅).card<=t+W.card
lemma wh {n:Nat}:lv 0 (qr n):=by
 intro W;refine le_trans Finset.card_biUnion_le ?_
 rw[zero_add,Finset.card_eq_sum_ones]
 apply Finset.sum_le_sum
 intro j _;by_cases b:j < n
 . simp[qr,b]
 . rw[mQ _ _ (by simp[qr];omega)];simp
lemma pu {n:Nat}(t:Nat) (L:List (Finset (Fin n))) (g:G)(s:g.inputs.length<=2)(h:lv t L):lv (t+1) (L++[yb L g]):=by
 intro W;by_cases c:L.length∈W
 . have u:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
      ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j=>L.getD j ∅):=by
    intro i hi;rw[Finset.mem_biUnion] at hi ⊢;obtain⟨j,v,b⟩:=hi;by_cases d:j=L.length
    . subst d;rw[z0] at b;obtain⟨a,x,y⟩:=(kf L g i).1 b;exact⟨a,Finset.mem_union_right _ (List.mem_toFinset.2 x),y⟩
    . rw[q8 _ _ _ _ d] at b;exact⟨j,Finset.mem_union_left _ (Finset.mem_erase.2 ⟨d,v⟩),b⟩
   have hc1:(W.erase L.length ∪ g.inputs.toFinset).card<=(W.card - 1)+2:=by
    refine le_trans (Finset.card_union_le _ _) ?_
    rw[Finset.card_erase_of_mem c]
    exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) s) _
   have hWpos:1<=W.card:=Finset.card_pos.2 ⟨_,c⟩
   have:=h (W.erase L.length ∪ g.inputs.toFinset)
   have:=Finset.card_le_card u
   omega
 . have z:(W.biUnion fun j=>(L++[yb L g]).getD j ∅)
      = (W.biUnion fun j=>L.getD j ∅):=by
    apply Finset.biUnion_congr rfl
    intro j hj;exact q8 _ _ _ _ (fun e=>c (e ▸ hj))
   rw[z]
   have:=h W
   omega
lemma xr {n:Nat}(gs:U):∀(t:Nat) (L:List (Finset (Fin n))),(∀g∈gs,Ok g)->lv t L->lv (t+gs.length) (zb gs L):=by
 induction gs with
 | nil=>intro t L _ h;exact h
 | cons g gs ih =>
  intro t L b h
  have:=ih (t+1) (L++[yb L g]) (fun g' c' => b g' (hX _ c'))
   (pu t L g (b g jP).2 h)
  rw[kD,show t+(gs.length+1)=t+1+gs.length by omega]
  exact this
lemma xt (n:Nat) (f:(F n)->Q) (T:Finset (Fin n)) (d:∀i∈T,∃x:F n,f (update x i (!x i))≠f x) (s:Nat)(h:nV n f s):T.card<=s+1:=by
 obtain⟨C,ok,b,hev⟩:=h;have b':C.gates.length<=s:=b;set S:=(zb C.gates (qr n)).getD C.output ∅ with g
 have j:T ⊆ S:=by
  intro i t;by_contra hi;obtain⟨x,u⟩:=d i t;apply u
  have v:=(k6 (update x i (!x i)) x C.gates _ _ _ (j4 _ _)).2.2 C.output (by
   intro k y
   have:k≠i:=fun e=>hi (e ▸ y)
   simp[kV this])
  rw[<- hev,<- hev]
  exact v
 have c:=xr C.gates 0 (qr n) ok wh {C.output};simp only[Finset.singleton_biUnion,Finset.card_singleton,zero_add] at c;rw[<- g] at c
 have:=Finset.card_le_card j
 omega
def vg (g:G):G:=
 match g.op with
 | GateOp.not=>⟨GateOp.not,g.inputs.take 1⟩
 | _=>g
lemma xz (g:G)(F:Nat->Q):(vg g).op.eval ((vg g).inputs.map F)=g.op.eval (g.inputs.map F):=by
 obtain⟨op,inputs⟩:=g;cases op<;>simp only[vg]
 cases inputs<;>simp[GateOp.eval]
def mc (g:G):Prop:=Ok g/\(g.op=GateOp.not->g.inputs.length<=1)
lemma q45 (g:G)(h:Ok g):mc (vg g):=by
 obtain⟨op,inputs⟩:=g;obtain⟨b,hlen⟩:=h;rcases b with h|h|h
 . have:op=GateOp.and:=h
   subst this;exact⟨⟨Or.inl rfl,hlen⟩,by simp[vg]⟩
 . have:op=GateOp.or:=h
   subst this;exact⟨⟨Or.inr (Or.inl rfl),hlen⟩,by simp[vg]⟩
 . have:op=GateOp.not:=h
   subst this;refine⟨⟨Or.inr (Or.inr rfl),?_⟩,fun _ => ?_⟩<;>simp[vg]<;>omega
lemma jd (gs:U):∀w:I,q3 (gs.map vg) w=q3 gs w:=by
 induction gs with
 | nil=>intro w;rfl
 | cons g gs ih =>
  intro w;have s1:q3 ((g::gs).map vg) w=q3 (gs.map vg)
   (w++[(vg g).op.eval ((vg g).inputs.map fun i=>w.getD i false)]):=rfl
  have b:q3 (g::gs) w
   = q3 gs (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]):=rfl
  rw[s1,b,xz,ih]
abbrev o1:=Sum Bool Nat
def ze (w:I):o1->Q
 | inl c=>c
 | inr j=>w.getD j false
def qn (m:Nat):o1->Prop
 | inl _=>True
 | inr j=>j < m
def wr (m:Nat):List o1->Option G×o1
 | []=>(none,inl true)
 | inl c::_=>(none,inl (!c))
 | inr j::_=>(some ⟨GateOp.not,[j]⟩,inr m)
def ko (m:Nat):List o1->Option G×o1
 | []=>(none,inl true)
 | [inl c]=>(none,inl c)
 | [inr j]=>(none,inr j)
 | [inl c,inl d]=>(none,inl (c&&d))
 | [inl c,inr j]=>(none,bif c then inr j else inl false)
 | [inr j,inl c]=>(none,bif c then inr j else inl false)
 | [inr j,inr k]=>(some ⟨GateOp.and,[j,k]⟩,inr m)
 | _=>(none,inl false)
def ji (m:Nat):List o1->Option G×o1
 | []=>(none,inl false)
 | [inl c]=>(none,inl c)
 | [inr j]=>(none,inr j)
 | [inl c,inl d]=>(none,inl (c||d))
 | [inl c,inr j]=>(none,bif c then inl true else inr j)
 | [inr j,inl c]=>(none,bif c then inl true else inr j)
 | [inr j,inr k]=>(some ⟨GateOp.or,[j,k]⟩,inr m)
 | _=>(none,inl false)
def qg (op:GateOp)(m:Nat)(b:List o1):Option G×o1:=
 match op with
 | GateOp.and=>ko m b
 | GateOp.or=>ji m b
 | GateOp.not=>wr m b
 | _=>(none,inl false)
def cs (m:Nat)(g:G):Prop:=
 (g.op=GateOp.not/\∃j,j < m/\g.inputs=[j]) \/
 ((g.op=GateOp.and\/g.op=GateOp.or)/\∃j k,j < m/\k < m/\g.inputs=[j,k])
lemma j2 {m:Nat}{g:G}(h:cs m g):∀a∈g.inputs,a < m:=by
 rcases h with ⟨_,j,d,c⟩|⟨_,j,k,d,hk,c⟩
 . intro a b;simp[c] at b;omega
 . intro a b;simp[c] at b;rcases b with rfl|rfl<;>omega
def yq (n:Nat)(gs:U):Prop:=
 ∀p g,gs[p]?=some g->cs (n+p) g
lemma xc (op:GateOp)(m:Nat)(e:List o1):∀g∈(qg op m e).1,Ok g:=by
 intro g d;cases op<;>simp only[qg] at d
 . rcases e with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp[ko] at d<;>(subst d;simp[Ok])
 . rcases e with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp[ji] at d<;>(subst d;simp[Ok])
 . rcases e with _|⟨a,l⟩<;>(try cases a) <;>
    simp[wr] at d<;>(subst d;simp[Ok])
 . simp at d
 . simp at d
lemma q80 (op:GateOp)(m:Nat)(e:List o1)(h:∀s∈e,qn m s):∀g∈(qg op m e).1,cs m g:=by
 intro g d;cases op<;>simp only[qg] at d
 . rcases e with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp[ko] at d
   subst d;exact Or.inr ⟨Or.inl rfl,_,_,h (inr _) (by simp),h (inr _) (by simp),rfl⟩
 . rcases e with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp[ji] at d
   subst d;exact Or.inr ⟨Or.inr rfl,_,_,h (inr _) (by simp),h (inr _) (by simp),rfl⟩
 . rcases e with _|⟨a,l⟩<;>(try cases a)<;>simp[wr] at d
   subst d;exact Or.inl ⟨rfl,_,h (inr _) (by simp),rfl⟩
 . simp at d
 . simp at d
lemma jh (op:GateOp)(m:Nat)(e:List o1)(h:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)(hlen:e.length<=2)(i:op=GateOp.not->e.length<=1)(g:∃c,inl c∈e):(qg op m e).1=none:=by
 obtain⟨c,g⟩:=g;rcases h with rfl|rfl|rfl
 . rcases e with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp_all [qg,ko]
 . rcases e with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩<;>(try cases a)<;>(try cases b) <;>
    simp_all [qg,ji]
 . have:=i rfl
   rcases e with _|⟨a,_|⟨b,l⟩⟩<;>(try cases a)<;>simp_all [qg,wr]
lemma kn (op:GateOp)(h:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)(w:I)(g:List o1)(hlen:g.length<=2)(hv:∀s∈g,qn w.length s):qn (w.length+(qg op w.length g).1.toList.length) (qg op w.length g).2/\ze (q3 (qg op w.length g).1.toList w) (qg op w.length g).2=op.eval (g.map (ze w)):=by
 rcases h with rfl|rfl|rfl
 . rcases g with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩
   . simp[qg,ko,qn,ze,GateOp.eval]
   . cases a<;>simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e) <;>
      simp_all [qg,ko,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases g with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩
   . simp[qg,ji,qn,ze,GateOp.eval]
   . cases a<;>simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . cases a<;>cases b<;>(try rename_i c e;cases c)<;>(try cases e) <;>
      simp_all [qg,ji,qn,ze,GateOp.eval,q3]
   . simp at hlen
 . rcases g with _|⟨a,l⟩
   . simp[qg,wr,qn,ze,GateOp.eval]
   . cases a<;>simp_all [qg,wr,qn,ze,GateOp.eval,q3]
def qa (n:Nat)(b:List o1×U)(g:G):List o1×U:=
 (b.1++[(qg g.op (n+b.2.length)
   (g.inputs.map fun i=>b.1.getD i (inl false))).2],
  b.2++(qg g.op (n+b.2.length)
   (g.inputs.map fun i=>b.1.getD i (inl false))).1.toList)
def u4 (n:Nat)(gs:U)(b:List o1×U):List o1×U:=
 gs.foldl (qa n) b
lemma k4 (n:Nat)(g:G)(gs:U)(b:List o1×U):u4 n (g::gs) b=u4 n gs (qa n b g):=rfl
lemma jz (n:Nat)(b c:U)(d:List o1×U):u4 n (b++c) d=u4 n c (u4 n b d):=by simp[u4,List.foldl_append]
lemma nh (n:Nat)(gs:U):∀b:List o1×U,(u4 n gs b).1.length=b.1.length+gs.length:=by
 induction gs with
 | nil=>intro b;rfl
 | cons g gs ih =>
  intro b;rw[k4,ih]
  simp only[qa,kE,kD,pC];omega
lemma wy (n k:Nat)(d:o1)(gs:U):∀b:List o1×U,k < b.1.length->(u4 n gs b).1.getD k d=b.1.getD k d:=by
 induction gs with
 | nil=>intro b _;rfl
 | cons g gs ih =>
  intro b hk;rw[k4,ih (qa n b g) (by simp[qa];omega)]
  exact q8 _ _ _ _ (by omega)
lemma y2 {α:Type} (o:Option α):o.toList.length<=1:=by cases o<;>simp
lemma bq (n:Nat)(gs:U):∀b:List o1×U,(∀g∈b.2,Ok g)->∀g∈(u4 n gs b).2,Ok g:=by
 induction gs with
 | nil=>intro b h;exact h
 | cons g gs ih =>
  intro b h;apply ih (qa n b g)
  intro g' d';rcases jD.1 d' with c|c
  . exact h g' c
  . exact xc _ _ _ g' (by simpa using c)
lemma fs (n:Nat)(gs:U):∀b:List o1×U,(u4 n gs b).2.length<=b.2.length+gs.length:=by
 induction gs with
 | nil=>intro b;simp[u4]
 | cons g gs ih =>
  intro b;have h1:=ih (qa n b g);have h2:(qa n b g).2.length<=b.2.length+1:=by
   simp only[qa,kE]
   have:=y2 (qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1
   omega
  rw[k4,kD];omega
lemma zt (n k:Nat)(gs:U):∀b:List o1×U,(∀g∈gs,mc g)->k < b.1.length->(∃c,b.1.getD k (inl false)=inl c)->(∃g∈gs,k∈g.inputs)->(u4 n gs b).2.length+1<=b.2.length+gs.length:=by
 induction gs with
 | nil=>intro b _ _ _ h;obtain⟨g,e,_⟩:=h;simp at e
 | cons g gs ih =>
  intro b u j d s;rw[k4,kD]
  by_cases v:k∈g.inputs
  . obtain⟨c,d⟩:=d;have t:=u g jP;have x:(qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1=none:=by
     apply jh
     . exact t.1.1
     . simpa using t.1.2
     . intro h;simpa using t.2 h
     . exact⟨c,mM.2 ⟨k,v,d⟩⟩
    have y:(qa n b g).2.length=b.2.length:=by
     show (b.2++(qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1.toList).length=_
     rw[x];simp
    have:=fs n gs (qa n b g)
    omega
  . have s':∃g'∈gs,k∈g'.inputs:=by
     obtain⟨g',e',j'⟩:=s;rcases kC.1 e' with rfl|h
     . exact absurd j' v
     . exact⟨g',h,j'⟩
    have h1:=ih (qa n b g) (fun g' e' => u g' (hX _ e'))
     (by simp[qa];omega)
     (by
       obtain⟨c,d⟩:=d;refine⟨c,?_⟩
       simp only[qa];rw[q8 _ _ _ _ (by omega)];exact d)
     s'
    have y:(qa n b g).2.length<=b.2.length+1:=by
     simp only[qa,kE]
     have:=y2 (qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1
     omega
    omega
lemma km {m m' : Nat} (h:m<=m'):∀s:o1,qn m s->qn m' s
 | inl _,_=>trivial
 | inr _,hj=>lt_of_lt_of_le hj h
lemma jg (w t:I):∀s:o1,qn w.length s ->
  ze (w++t) s=ze w s
 | inl _,_=>rfl
 | inr _,hj=>List.getD_append _ _ _ _ hj
def tu (n:Nat)(y:I)(w:I)(b:List o1×U):Prop:=
 b.1.length=w.length/\∀i:Nat,
  qn (n+b.2.length) (b.1.getD i (inl false)) /\
  ze (q3 b.2 y) (b.1.getD i (inl false))=w.getD i false
lemma j7 (n:Nat)(y:I)(hy:y.length=n)(gs:U):∀(w:I)(b:List o1×U),(∀g∈gs,Ok g)->tu n y w b->tu n y (q3 gs w) (u4 n gs b):=by
 induction gs with
 | nil=>intro w b _ h;exact h
 | cons g gs ih =>
  intro w b j h;apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n b g)
    (fun g' hg' => j g' (hX _ hg'))
  obtain⟨u,hi⟩:=h;set w':=q3 b.2 y with hw'
  have d':w'.length=n+b.2.length:=(by rw[hw',qu,hy]);set e:=g.inputs.map fun i=>b.1.getD i (inl false) with v
  have x:=j g jP;have c:=kn g.op x.1 w' e (by simpa[v] using x.2)
    (by
     intro s c;obtain⟨a,_,rfl⟩:=mM.1 c;rw[d'];exact (hi a).1)
  rw[d'] at c;set r:=qg g.op (n+b.2.length) e with hr
  have h0:e.map (ze w')=g.inputs.map fun i=>w.getD i false:=by
    rw[v,hW]
    apply jH
    intro a _;exact (hi a).2
  have h1:q3 (b.2++r.1.toList) y=q3 r.1.toList w':=(by rw[zd]);obtain⟨t,ht,_⟩:=y1 r.1.toList w';refine⟨by simp[qa,u],?_⟩
  intro i
  show qn (n+(b.2++r.1.toList).length) ((b.1++[r.2]).getD i (inl false)) /\
    ze (q3 (b.2++r.1.toList) y) ((b.1++[r.2]).getD i (inl false))=_
  rw[h1,kE,<- mG]
  by_cases z:i=b.1.length
  . subst z;rw[z0,u,z0]
    exact⟨c.1,by rw[c.2,h0]⟩
  . rw[q8 _ _ _ _ z,q8 _ _ _ _ (by omega)]
    refine⟨km (by omega) _ (hi i).1,?_⟩
    rw[ht,jg _ _ _ (by rw[d'];exact (hi i).1)]
    exact (hi i).2
lemma rn (n:Nat)(gs:U):∀b:List o1×U,(∀g∈gs,Ok g)->(∀i,qn (n+b.2.length) (b.1.getD i (inl false)))->yq n b.2->yq n (u4 n gs b).2:=by
 induction gs with
 | nil=>intro b _ _ e;exact e
 | cons g gs ih =>
  intro b j h e;have v:=ih (qa n b g) (fun g' x' => j g' (hX _ x'));apply v
  . intro i;set y:=g.inputs.map fun i=>b.1.getD i (inl false) with z
    have t:=j g jP;have d:=kn g.op t.1 (List.replicate (n+b.2.length) false) y
      (by simpa[z] using t.2)
      (by
       intro s d;obtain⟨a,_,rfl⟩:=mM.1 d;simpa using h a)
    simp only[List.length_replicate] at d
    show qn (n+(b.2++_).length) ((b.1++[_]).getD i (inl false))
    rw[kE,<- mG]
    by_cases u:i=b.1.length
    . subst u;rw[z0];exact d.1
    . rw[q8 _ _ _ _ u];exact km (by omega) _ (h i)
  . intro p g' c;simp only[qa] at c;by_cases h0:p < b.2.length
    . rw[mX h0] at c;exact e p g' c
    . rw[mY (by omega)] at c;set r:=qg g.op (n+b.2.length)
       (g.inputs.map fun i=>b.1.getD i (inl false)) with hr
      cases ho:r.1 with
      | none=>simp[ho] at c
      | some g0 =>
       rw[ho] at c;have h1:p - b.2.length=0:=by
        have:=(jJ.1 c).1
        simp at this;omega
       have h2:p=b.2.length:=(by omega);rw[h1] at c;simp at c;subst c;rw[h2]
       exact q80 g.op (n+b.2.length) _ (by
        intro s d;obtain⟨a,_,rfl⟩:=mM.1 d;exact h a) g0 (by rw[<- hr,ho];rfl)
def qd (n:Nat)(b:Q):List o1:=
 ofFn (fun i:Fin n=>inr (i:Nat))++[inl b]
lemma kp (n:Nat)(b:Q):(qd n b).getD n (inl false)=inl b:=
 z2 _ _ _ _ (by simp)
lemma iy (n:Nat)(b:Q)(y:F n):tu n (ofFn y) (ofFn y++[b]) (qd n b,[]):=by
 refine⟨by simp[qd],?_⟩
 intro i;have c:(ofFn (fun i:Fin n=>(inr (i:Nat):o1))).length=n:=by simp
 have d:(ofFn y).length=n:=by simp
 by_cases e:i=n
 . subst e;simp only[qd];rw[z2 _ _ _ _ c,z2 _ _ _ _ d]
   exact⟨trivial,rfl⟩
 . simp only[qd];rw[q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
   by_cases g:i < n
   . simp[g,qn,ze,q3]
   . rw[mQ _ _ (by omega),mQ _ _ (by omega)]
     exact⟨trivial,rfl⟩
lemma js (n:Nat)(y:F n)(b:Q):ofFn (snoc y b:Fin (n+1)->Q)=ofFn y++[b]:=by
 rw[List.ofFn_succ']
 simp
lemma jr (n:Nat)(gs:U):∀L:List (Finset (Fin (n+1))),(∀g∈gs,n ∉ g.inputs)->(∀j:Nat,j≠n->last n ∉ L.getD j ∅)->∀j:Nat,j≠n->last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih =>
  intro L b h;apply ih (L++[yb L g]) (fun g' d' => b g' (hX _ d'))
  intro j i;by_cases c:j=L.length
  . subst c;rw[z0]
    intro s;obtain⟨a,t,u⟩:=(kf L g _).1 s;exact h a (fun e=>b g jP (e ▸ t)) u
  . rw[q8 _ _ _ _ c];exact h j i
lemma q74 (m j:Nat)(h:j < m):(qr m).getD j ∅={⟨j,h⟩}:=by simp[qr,h]
lemma yi (n:Nat):∀j:Nat,j≠n->last n ∉ (qr (n+1)).getD j ∅:=by
 intro j c;by_cases b:j < n+1
 . have e:(qr (n+1)).getD j ∅={⟨j,b⟩}:=q74 (n+1) j b;rw[e,Finset.mem_singleton]
   intro e';exact c (by have:=congrArg Fin.val e';simpa using this.symm)
 . rw[mQ _ _ (by simp[qr];omega)];simp
lemma xu (n:Nat) (f:(Fin (n+1)->Q)->Q) (b:Q)(s:Nat) (h4:∃x:Fin (n+1)->Q,f (update x (last n) (!x (last n)))≠f x) (h5:∃y y':F n,f (snoc y b)≠f (snoc y' b)) (h:nV (n+1) f s):∃s',s'+1<=s/\nV n (fun y:F n=>f (snoc y b)) s':=by
 obtain⟨C,ok,h0,hev⟩:=h;have h0':C.gates.length<=s:=h0;set gs:=C.gates.map vg with h1
 have h2:∀g∈gs,mc g:=by intro g t;obtain⟨g0,h6,rfl⟩:=mM.1 t;exact q45 g0 (ok g0 h6)
 have u:∀x:Fin (n+1)->Q,(q3 gs (ofFn x)).getD C.output false=f x:=by intro x;rw[h1,jd,<- hev x];rfl
 set d:=u4 n gs (qd n b,[]) with h3
 have h7:∀y:F n,
   tu n (ofFn y) (q3 gs (ofFn (snoc y b:Fin (n+1)->Q))) d:=by
  intro y;rw[js]
  exact j7 n _ (by simp) gs _ _ (fun g t=>(h2 g t).1) (iy n b y)
 have v:∀y:F n,
   ze (q3 d.2 (ofFn y)) (d.1.getD C.output (inl false))
     = f (snoc y b):=by
  intro y;rw[((h7 y).2 C.output).2,u]
 cases i:d.1.getD C.output (inl false) with
 | inl c =>
  exfalso;obtain⟨y,y',h8⟩:=h5;apply h8
  rw[<- v y,<- v y',i];rfl
 | inr j =>
  have hlen:d.2.length+1<=s:=by
   by_cases z:∃g∈gs,n∈g.inputs
   . have:=zt n n gs (qd n b,[]) h2 (by simp[qd])
      ⟨b,z2 _ _ _ _ (by simp)⟩ z
     rw[<- h3] at this;have hl:gs.length=C.gates.length:=by simp[h1]
     simp only[pC,zero_add] at this;omega
   . exfalso
     push Not at z
     have h9:C.output≠n:=(by intro e;rw[e,h3,wy n n _ gs _ (by simp[qd])] at i;have hb:(qd n b).getD n (inl false)=inl b:=z2 _ _ _ _ (by simp);rw[show ((qd n b,([]:U))).1=qd n b from rfl,hb] at i;cases i);obtain⟨x,hx⟩:=h4;apply hx
     have x2:=jr n gs (qr (n+1)) z (yi n) C.output h9;have x3:=(k6 (update x (last n) (!x (last n))) x gs _ _ _ (j4 _ _)).2.2 C.output (by
       intro k hk
       have:k≠last n:=fun e=>x2 (e ▸ hk)
       simp[kV this])
     rw[<- u,<- u]
     exact x3
  refine⟨d.2.length,hlen,⟨d.2,j⟩,bq n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=v y
  rw[i] at this;exact this
lemma q79 (op:GateOp)(m:Nat)(g:List o1)(h:op=GateOp.and\/op=GateOp.or\/op=GateOp.not)(hlen:g.length<=2)(i:op=GateOp.not->g.length<=1)(b:Q)(j:op=GateOp.and->b=false)(s:op=GateOp.or->b=true)(hc:inl b∈g):∃c,(qg op m g).2=inl c:=by
 rcases h with rfl|rfl|rfl
 . have:=j rfl
   subst this;rcases g with _|⟨a,_|⟨d,_|⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d) <;>
    simp_all [qg,ko]
 . have:=s rfl
   subst this;rcases g with _|⟨a,_|⟨d,_|⟨e,l⟩⟩⟩<;>(try cases a)<;>(try cases d) <;>
    simp_all [qg,ji]
 . have:=i rfl
   rcases g with _|⟨a,_|⟨d,l⟩⟩<;>(try cases a)<;>simp_all [qg,wr]
lemma vs (n:Nat)(b:List o1×U)(g:G)(d:mc g)(k:Nat)(e:k∈g.inputs)(c:Q) (j:b.1.getD k (inl false)=inl c):(qa n b g).2.length=b.2.length:=by
 have s:(qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1=none:=by
  apply jh
  . exact d.1.1
  . simpa using d.1.2
  . intro h;simpa using d.2 h
  . exact⟨c,mM.2 ⟨k,e,j⟩⟩
 show (b.2++(qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1.toList).length=_
 rw[s];simp
def wl (g:G):Q:=
 match g.op with
 | GateOp.or=>true
 | _=>false
lemma q90 (n:Nat)(b:List o1×U)(g:G)(d:mc g)(k:Nat)(j:k∈g.inputs) (s:b.1.getD k (inl false)=inl (wl g)):∃c,(qa n b g).1.getD b.1.length (inl false)=inl c:=by
 have e:(qa n b g).1.getD b.1.length (inl false)
    = (qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).2:=z0 _ _ _
 rw[e]
 apply q79 _ _ _ d.1.1 (by simpa using d.1.2) (fun h=>by simpa using d.2 h)
   (wl g)
 . intro h;simp[wl,h]
 . intro h;simp[wl,h]
 . exact mM.2 ⟨k,j,s⟩
lemma q53 {n:Nat}(b c:U) (L:List (Finset (Fin n))):zb (b++c) L=zb c (zb b L):=by simp[zb,List.foldl_append]
lemma q54 {n:Nat}(gs:U):∀L:List (Finset (Fin n)),(zb gs L).length=L.length+gs.length:=by
 induction gs with
 | nil=>intro L;rfl
 | cons g gs ih =>
  intro L;have h:zb (g::gs) L=zb gs (L++[yb L g]):=rfl;rw[h,ih]
  simp only[kE,kD,pC];omega
lemma xn (n:Nat)(D:Nat->Prop)(gs:U):∀L:List (Finset (Fin (n+1))),(∀g∈gs,∀a∈g.inputs,¬D a)->(∀j:Nat,¬D j->last n ∉ L.getD j ∅)->∀j:Nat,¬D j->last n ∉ (zb gs L).getD j ∅:=by
 induction gs with
 | nil=>intro L _ h;exact h
 | cons g gs ih =>
  intro L b h;apply ih (L++[yb L g]) (fun g' d' => b g' (hX _ d'))
  intro j e;by_cases c:j=L.length
  . subst c;rw[z0]
    intro i;obtain⟨a,s,t⟩:=(kf L g _).1 i;exact h a (b g jP a s) t
  . rw[q8 _ _ _ _ c];exact h j e
lemma vw (n:Nat)(gs:U)(v:∀g∈gs,mc g)(o:Nat) (x:last n∈(zb gs (qr (n+1))).getD o ∅) (h6:∀b c,(u4 n gs (qd n b,[])).1.getD o (inl false)≠inl c):∃b,(u4 n gs (qd n b,[])).2.length+2<=gs.length:=by
 have h7:o≠n:=by
   intro e;apply h6 false false
   rw[e,wy n n _ gs _ (by simp[qd])]
   exact kp n false
 by_cases y:∃g∈gs,n∈g.inputs
 swap
 . exfalso
   push Not at y
   exact jr n gs (qr (n+1)) y (yi n) o h7 x
 obtain⟨g,s,h8⟩:=y;obtain⟨d,i,rfl⟩:=List.append_of_mem s;have h9:mc g:=v g s;have a2:∀g'∈d,mc g':=fun g' h=>v g' (List.mem_append_left _ h)
 have x2:∀g'∈i,mc g':=fun g' h=>v g' (List.mem_append_right _ (hX _ h))
 have u:∀b,u4 n (d++g::i) (qd n b,[])
     = u4 n i (qa n (u4 n d (qd n b,[])) g):=
   fun b=>by rw[jz,k4]
 have z:∀b,(u4 n d (qd n b,[])).1.getD n (inl false)=inl b:=by
   intro b;rw[wy n n _ d _ (by simp[qd])]
   exact kp n b
 have h0:∀b,(u4 n d (qd n b,[])).1.length=n+1+d.length:=by
   intro b;rw[nh]
   simp[qd]
 have x3:∀b,(u4 n d (qd n b,[])).2.length<=0+d.length:=fun b=>fs n d (qd n b,[])
 have h4:=fun b=>vs n (u4 n d (qd n b,[])) g h9 n h8 b (z b)
 have h5:∀b,(qa n (u4 n d (qd n b,[])) g).1.length
     = n+1+d.length+1:=by
   intro b;simp[qa,h0 b]
 have b0:∀b,(qa n (u4 n d (qd n b,[])) g).1.getD n (inl false)
     = inl b:=by
   intro b
   show ((u4 n d (qd n b,[])).1++[_]).getD n _=_
   rw[q8 _ _ _ _ (by rw[h0 b];omega)]
   exact z b
 have hF:=fun b=>fs n i (qa n (u4 n d (qd n b,[])) g)
 have hlen:(d++g::i).length=d.length+i.length+1:=by simp only[kE,kD];omega
 by_cases h1:∃g'∈d,n∈g'.inputs
 . refine⟨false,?_⟩
   have a1:(u4 n d (qd n false,[])).2.length+1<=0+d.length:=
     zt n n d (qd n false,[]) a2 (by simp[qd])
       ⟨false,kp n false⟩ h1
   have:=hF false
   have:=h4 false
   rw[u,hlen]
   omega
 by_cases h2:∃g'∈i,n∈g'.inputs
 . refine⟨false,?_⟩
   have a1:=zt n n i (qa n (u4 n d (qd n false,[])) g) x2
     (by rw[h5];omega) ⟨false,b0 false⟩ h2
   have:=x3 false
   have:=h4 false
   rw[u,hlen]
   omega
 obtain⟨c,hc⟩:=q90 n (u4 n d (qd n (wl g),[])) g h9 n h8
   (z (wl g))
 rw[h0 (wl g)] at hc;refine⟨wl g,?_⟩
 by_cases h3:∃g'∈i,(n+1+d.length)∈g'.inputs
 . have a1:=zt n (n+1+d.length) i
     (qa n (u4 n d (qd n (wl g),[])) g) x2
     (by rw[h5];omega) ⟨c,hc⟩ h3
   have:=x3 (wl g)
   have:=h4 (wl g)
   rw[u,hlen]
   omega
 . exfalso;have b1:o≠n+1+d.length:=by
     intro e;apply h6 (wl g) c
     rw[u,e,wy n _ _ i _ (by rw[h5];omega)]
     exact hc
   push Not at h1 h2 h3
   have hs:zb (d++g::i) (qr (n+1))
       = zb i (zb d (qr (n+1))++[yb (zb d (qr (n+1))) g]):=by
     rw[q53];rfl
   rw[hs] at x;have hL:=jr n d (qr (n+1)) h1 (yi n);have b3:(zb d (qr (n+1))).length=n+1+d.length:=by
     rw[q54]
     simp[qr]
   refine xn n (fun j=>j=n\/j=n+1+d.length) i _ ?_ ?_ o
     (by simp[h7,b1]) x
   . intro g' s' a ha hD;rcases hD with rfl|rfl
     . exact h2 g' s' ha
     . exact h3 g' s' ha
   . intro j t;have t':j≠n/\j≠n+1+d.length:=by
       constructor
       . exact fun e=>t (Or.inl e)
       . exact fun e=>t (Or.inr e)
     rw[q8 _ _ _ _ (by rw[b3];exact t'.2)]
     exact hL j t'.1
lemma xv (n:Nat) (f:(Fin (n+1)->Q)->Q) (s:Nat) (h2:∃x:Fin (n+1)->Q,f (update x (last n) (!x (last n)))≠f x) (h3:∀b:Q,∃y y':F n,f (snoc y b)≠f (snoc y' b)) (h:nV (n+1) f s):∃(b:Q) (s' : Nat),s'+2<=s/\nV n (fun y:F n=>f (snoc y b)) s':=by
 obtain⟨C,ok,v,hev⟩:=h;have v':C.gates.length<=s:=v;set gs:=C.gates.map vg with z
 have hl:gs.length=C.gates.length:=by simp[z]
 have h0:∀g∈gs,mc g:=by intro g i;obtain⟨g0,h4,rfl⟩:=mM.1 i;exact q45 g0 (ok g0 h4)
 have t:∀x:Fin (n+1)->Q,(q3 gs (ofFn x)).getD C.output false=f x:=by intro x;rw[z,jd,<- hev x];rfl
 have h5:∀(b:Q) (y:F n),
   tu n (ofFn y) (q3 gs (ofFn (snoc y b:Fin (n+1)->Q)))
    (u4 n gs (qd n b,[])):=by
  intro b y;rw[js]
  exact j7 n _ (by simp) gs _ _ (fun g i=>(h0 g i).1) (iy n b y)
 have u:∀(b:Q) (y:F n),
   ze (q3 (u4 n gs (qd n b,[])).2 (ofFn y))
    ((u4 n gs (qd n b,[])).1.getD C.output (inl false))=f (snoc y b):=by
  intro b y;rw[((h5 b y).2 C.output).2,t]
 have h1:∀b c,
   (u4 n gs (qd n b,[])).1.getD C.output (inl false)≠inl c:=by
  intro b c d;obtain⟨y,y',h6⟩:=h3 b;apply h6
  rw[<- u b y,<- u b y',d];rfl
 have h7:last n∈(zb gs (qr (n+1))).getD C.output ∅:=by
  by_contra h8;obtain⟨x,hx⟩:=h2;apply hx
  have h9:=(k6 (update x (last n) (!x (last n))) x gs _ _ _ (j4 _ _)).2.2 C.output (by
    intro k hk
    have:k≠last n:=fun e=>h8 (e ▸ hk)
    simp[kV this])
  rw[<- t,<- t]
  exact h9
 obtain⟨b,hb⟩:=vw n gs h0 C.output h7 h1;cases d:(u4 n gs (qd n b,[])).1.getD C.output (inl false) with
 | inl c=>exact absurd d (h1 b c)
 | inr j =>
  refine⟨b,(u4 n gs (qd n b,[])).2.length,by omega,⟨(u4 n gs (qd n b,[])).2,j⟩,bq n gs _ (by simp),le_refl _,?_⟩
  intro y
  have:=u b y
  rw[d] at this;exact this
def sb (n m:Nat) (π:Fin n->Fin m) (w:Nat):Nat:=
 if h:w < n then (π ⟨w,h⟩ : Nat) else w - n+m
def jt (n m:Nat) (π:Fin n->Fin m) (g:G):G:=
 ⟨g.op,g.inputs.map (sb n m π)⟩
def iv (n m:Nat) (π:Fin n->Fin m) (C:Circuit):Circuit:=
 ⟨C.gates.map (jt n m π),sb n m π C.output⟩
def mu (w:I)(g:G):I:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def ls (n m:Nat) (π:Fin n->Fin m) (W W':I):Prop:=
 n<=W.length/\W'.length+n=W.length+m /\
  ∀w:Nat,W'.getD (sb n m π w) false=W.getD w false
lemma qt (n m:Nat) (π:Fin n->Fin m) (W W':I) (g:G)(h:ls n m π W W'):ls n m π (mu W g) (mu W' (jt n m π g)):=by
 obtain⟨h1,h2,c⟩:=h;have d:(jt n m π g).op.eval
    ((jt n m π g).inputs.map fun i=>W'.getD i false)
    = g.op.eval (g.inputs.map fun i=>W.getD i false):=by
   simp only[jt,hW];congr 1
   apply jH
   intro a _;exact c a
 refine⟨by simp[mu];omega,by simp[mu];omega,?_⟩
 intro w;simp only[mu,d];rcases Nat.lt_trichotomy w W.length with b|b|b
 . have e:sb n m π w < W'.length:=by
    unfold sb
    split
    . have:=(π ⟨w,by assumption⟩).2;omega
    . omega
   rw[List.getD_append _ _ _ _ e,List.getD_append _ _ _ _ b]
   exact c w
 . have j:sb n m π w=W'.length:=by
    unfold sb
    split
    . omega
    . omega
   rw[j,b,z0,z0]
 . have hge:W'.length+1<=sb n m π w:=by
    unfold sb
    split
    . omega
    . omega
   rw[mQ _ _ (by simp;omega),mQ _ _ (by simp;omega)]
lemma qh (n m:Nat) (π:Fin n->Fin m) (gs:U):∀W W':I,ls n m π W W'->ls n m π (gs.foldl mu W) ((gs.map (jt n m π)).foldl mu W'):=by
 induction gs with
 | nil=>intro W W' h;exact h
 | cons g gs ih=>intro W W' h;exact ih _ _ (qt n m π W W' g h)
lemma qj (n m:Nat) (π:Fin n->Fin m) (x:F m):ls n m π (ofFn (x ∘ π)) (ofFn x):=by
 refine⟨by simp,by simp;omega,?_⟩
 intro w;unfold sb
 split
 . rename_i b
   rw[jL _ _ (by simp),jL _ _ (by simpa using b)]
   simp
 . rename_i b
   rw[mQ _ _ (by simp),mQ _ _ (by simp;omega)]
lemma yn {n m:Nat} (π:Fin n->Fin m) (h:(F n)->Q) (s:Nat)(c:nV n h s):nV m (fun x=>h (x ∘ π)) s:=by
 obtain⟨C,ok,d,hev⟩:=c;refine⟨iv n m π C,?_,?_,?_⟩
 . intro g e;obtain⟨g0,b,rfl⟩:=mM.1 e;exact⟨(ok g0 b).1,by simpa[jt] using (ok g0 b).2⟩
 . simpa[iv,Circuit.size] using d
 . intro x
   show _=h (x ∘ π)
   rw[<- hev (x ∘ π)]
   have:=(qh n m π C.gates _ _ (qj n m π x)).2.2 C.output
   exact this
lemma ks (n:Nat) (p:Fin (n+1)) (x:Fin (n+1)->Q) (b:Q):(snoc (fun j:Fin n=>x (Equiv.swap p (last n) j.castSucc)) b :Fin (n+1)->Q) ∘ (Equiv.swap p (last n))=update x p b:=by
 funext j;simp only[Function.comp_apply];by_cases c:j=p
 . subst c;rw[Equiv.swap_apply_left,Fin.snoc_last,kW]
 . have g:Equiv.swap p (last n) j≠last n:=by
    intro e;apply c
    have:=congrArg (Equiv.swap p (last n)) e
    rwa[Equiv.swap_apply_self,Equiv.swap_apply_right] at this
   obtain⟨t,d⟩:=Fin.exists_castSucc_eq.2 g;rw[<- d,Fin.snoc_castSucc,d,Equiv.swap_apply_self,kV c]
lemma q70 (n:Nat) (f:(Fin (n+1)->Q)->Q) (p:Fin (n+1)) (b:Q)(s:Nat) (c:∃x:Fin (n+1)->Q,f (update x p (!x p))≠f x) (d:∃x y:Fin (n+1)->Q,f (update x p b)≠f (update y p b)) (h:nV (n+1) f s):∃s' : Nat,s'+1<=s/\nV (n+1) (fun x=>f (update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (last n) with hσ
 have g:nV (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h;have i:∀x:Fin (n+1)->Q,(x ∘ σ) ∘ σ=x:=by intro x;funext j;simp[hσ,Equiv.swap_apply_self]
 have t : σ.symm (last n)=p:=by rw[hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have c':∃x:Fin (n+1)->Q,
   (fun x=>f (x ∘ σ)) (update x (last n) (!x (last n)))
    ≠ (fun x=>f (x ∘ σ)) x:=by
  obtain⟨x0,u⟩:=c;refine⟨x0 ∘ σ,?_⟩
  simp only;rw[Function.update_comp_equiv,t,i]
  have:(x0 ∘ ⇑σ) (last n)=x0 p:=by simp[hσ,Equiv.swap_apply_right]
  rw[this];exact u
 have d':∃y y':F n,
   (fun x=>f (x ∘ σ)) (snoc y b)≠(fun x=>f (x ∘ σ)) (snoc y' b):=by
  obtain⟨x,y,v⟩:=d;refine⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only;rw[ks,ks]
  exact v
 obtain⟨s',z,h'⟩:=xu n _ b s c' d' g;refine⟨s',z,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h';have e:(fun x:Fin (n+1)->Q =>
   (fun y:F n=>(fun x=>f (x ∘ σ)) (snoc y b))
    (x ∘ fun j:Fin n => σ j.castSucc))
   = fun x=>f (update x p b):=by
  funext x;simp only;exact congrArg f (ks n p x b)
 rw[e] at h'';exact h''
lemma xk (n:Nat) (f:(Fin (n+1)->Q)->Q) (p:Fin (n+1)) (s:Nat) (c:∃x:Fin (n+1)->Q,f (update x p (!x p))≠f x) (d:∀b:Q,∃x y:Fin (n+1)->Q,f (update x p b)≠f (update y p b)) (h:nV (n+1) f s):∃(b:Q) (s' : Nat),s'+2<=s/\nV (n+1) (fun x=>f (update x p b)) s':=by
 set σ:Equiv.Perm (Fin (n+1)):=Equiv.swap p (last n) with hσ
 have g:nV (n+1) (fun x=>f (x ∘ σ)) s:=yn (⇑σ) f s h;have i:∀x:Fin (n+1)->Q,(x ∘ σ) ∘ σ=x:=by intro x;funext j;simp[hσ,Equiv.swap_apply_self]
 have t : σ.symm (last n)=p:=by rw[hσ,Equiv.symm_swap,Equiv.swap_apply_right]
 have c':∃x:Fin (n+1)->Q,
   (fun x=>f (x ∘ σ)) (update x (last n) (!x (last n)))
    ≠ (fun x=>f (x ∘ σ)) x:=by
  obtain⟨x0,u⟩:=c;refine⟨x0 ∘ σ,?_⟩
  simp only;rw[Function.update_comp_equiv,t,i]
  have:(x0 ∘ ⇑σ) (last n)=x0 p:=by simp[hσ,Equiv.swap_apply_right]
  rw[this];exact u
 have d':∀b:Q,∃y y':F n,
   (fun x=>f (x ∘ σ)) (snoc y b)≠(fun x=>f (x ∘ σ)) (snoc y' b):=by
  intro b;obtain⟨x,y,v⟩:=d b;refine⟨fun j=>x (σ j.castSucc),fun j=>y (σ j.castSucc),?_⟩
  simp only;rw[ks,ks]
  exact v
 obtain⟨b,s',z,h'⟩:=xv n _ s c' d' g;refine⟨b,s',z,?_⟩
 have h'':=yn (fun j:Fin n => σ j.castSucc) _ s' h';have e:(fun x:Fin (n+1)->Q =>
   (fun y:F n=>(fun x=>f (x ∘ σ)) (snoc y b))
    (x ∘ fun j:Fin n => σ j.castSucc))
   = fun x=>f (update x p b):=by
  funext x;simp only;exact congrArg f (ks n p x b)
 rw[e] at h'';exact h''
def e5 (gs:U)(n:Nat)(a:Nat):Z n:=
 fun x=>(q3 gs (ofFn x)).getD a false
lemma vx (gs:U)(n:Nat)(i:Fin n):e5 gs n i=fun x=>x i:=by
 funext x;unfold e5;rw[ve _ _ _ (by simp)]
 simp
lemma ra {α:Type} (gs:List α)(p:Nat)(g : α)(b:gs[p]?=some g):∃pre post,gs=pre++g::post/\pre.length=p:=by
 have c:p < gs.length:=(jJ.1 b).1;have d:gs[p]=g:=(jJ.1 b).2;refine⟨gs.take p,gs.drop (p+1),?_,by simp;omega⟩
 have e:gs=gs.take p++gs.drop p:=(List.take_append_drop p gs).symm;have h:gs.drop p=gs[p]::gs.drop (p+1):=List.drop_eq_getElem_cons c;exact e.trans (by rw[h,d])
lemma dn (n:Nat)(gs:U)(p:Nat)(g:G)(e:gs[p]?=some g)(h:∀a∈g.inputs,a < n+p)(x:F n):e5 gs n (n+p) x=g.op.eval (g.inputs.map fun a=>e5 gs n a x):=by
 obtain⟨b,c,rfl,hlen⟩:=ra gs p g e;unfold e5;have j:q3 (b++g::c) (ofFn x)=q3 c
   (q3 b (ofFn x)++[g.op.eval (g.inputs.map fun i=>(q3 b (ofFn x)).getD i false)]):=by
  rw[zd];rfl
 have d:(q3 b (ofFn x)).length=n+p:=by rw[qu];simp[hlen]
 rw[j,ve _ _ _ (by simp[d]),z2 _ _ _ _ d]
 congr 1
 apply jH
 intro a s;have hal:=h a s;have t:=ve c (q3 b (ofFn x)++[g.op.eval (g.inputs.map fun i=>(q3 b (ofFn x)).getD i false)]) a
    (by simp[d];omega)
 rw[t,List.getD_append _ _ _ _ (by omega)]
def vi (n:Nat):List o1:=ofFn fun i:Fin n=>inr (i:Nat)
lemma wj (n:Nat)(y:F n):tu n (ofFn y) (ofFn y) (vi n,[]):=by
 refine⟨by simp[vi],?_⟩
 intro i;by_cases b:i < n
 . simp[vi,b,qn,ze,q3]
 . rw[mQ _ _ (by simp[vi];omega),mQ _ _ (by simp;omega)]
   exact⟨trivial,rfl⟩
lemma q48 (n:Nat)(f:Z n)(s:Nat)(u:∃y y':F n,f y≠f y')(h:nV n f s):∃gs o,yq n gs/\gs.length<=s/\o < n+gs.length/\∀x,e5 gs n o x=f x:=by
 obtain⟨C,ok,v,hev⟩:=h;have v':C.gates.length<=s:=v;set b:=u4 n C.gates (vi n,[]) with h0
 have e:∀y:F n,tu n (ofFn y) (q3 C.gates (ofFn y)) b:=fun y=>j7 n _ (by simp) C.gates _ _ ok (wj n y)
 have hcl:yq n b.2:=by
  apply rn n C.gates (vi n,[]) ok
  . intro i;by_cases h3:i < n
    . simp[vi,h3,qn]
    . rw[mQ _ _ (by simp[vi];omega)];trivial
  . intro p g hp;simp at hp
 have hlen:b.2.length<=s:=by
  have:=fs n C.gates (vi n,[])
  rw[<- h0] at this;simp only[pC,zero_add] at this;omega
 cases t:b.1.getD C.output (inl false) with
 | inl c =>
  exfalso;obtain⟨y,y',h4⟩:=u;apply h4
  have d:=((e y).2 C.output).2;have z:=((e y').2 C.output).2;rw[t] at d z;have h1:(q3 C.gates (ofFn y)).getD C.output false=f y:=hev y;have h2:(q3 C.gates (ofFn y')).getD C.output false=f y':=hev y';rw[<- h1,<- h2,<- d,<- z];rfl
 | inr j =>
  have hj:j < n+b.2.length:=by
    obtain⟨y,_,_⟩:=u
    have:=((e y).2 C.output).1
    rw[t] at this;exact this
  refine⟨b.2,j,hcl,hlen,hj,?_⟩
  intro x;have d:=((e x).2 C.output).2;rw[t] at d;exact d.trans (hev x)
def qk {α:Type} (b:Q)(x : α)(c:List α):List α:=
 if b then x::c else c
def Run {α:Type} (inv : α->α)(meet join : α->α->α)(y : α)(t:Nat)(d:List α):Prop:=
 ∀P:Nat->List α->Prop,P 0 [y] ->
  (∀{s xs zs},List.Perm xs zs->P s xs->P s zs) ->
  (∀{s a r} (neg save:Q),P s ((if neg then inv a else a)::qk save a r) ->
   P (s+1) (a::r)) ->
  (∀{s a b r} (c ka kb:Q),
   P s ((if c then meet a b else join a b)::qk ka a (qk kb b r)) ->
   P (s+1) (a::b::r))->P t d
lemma Run.done {α inv meet join y}: @Run α inv meet join y 0 [y]:=fun _ d _ _ _=>d
lemma Run.perm {α inv meet join y s xs zs} (p:List.Perm xs zs)(h : @Run α inv meet join y s xs):Run inv meet join y s zs:=
 fun P d q u b=>q p (h P d q u b)
lemma Run.one {α inv meet join y s a r} (c e:Q) (h : @Run α inv meet join y s ((if c then inv a else a)::qk e a r)):Run inv meet join y (s+1) (a::r):=fun P d q u b=>u c e (h P d q u b)
lemma Run.two {α inv meet join y s a b r} (c e g:Q) (h : @Run α inv meet join y s ((if c then meet a b else join a b)::qk e a (qk g b r))):Run inv meet join y (s+1) (a::b::r):=fun P d q u v=>v c e g (h P d q u v)
lemma Run.fold {α inv meet join y} {P:∀t ws,@Run α inv meet join y t ws->Prop}(done:P 0 [y] Run.done) (perm:∀{s xs zs} (d:List.Perm xs zs)(h:Run inv meet join y s xs),P s xs h->P s zs (Run.perm d h)) (one:∀{s a r} (e g:Q) (h:Run inv meet join y s ((if e then inv a else a)::qk g a r)),P _ _ h->P _ _ (Run.one e g h)) (two:∀{s a b r} (c i j:Q) (h:Run inv meet join y s ((if c then meet a b else join a b)::qk i a (qk j b r))),P _ _ h->P _ _ (Run.two c i j h)) {t ws} (h:Run inv meet join y t ws):P t ws h:=by
 have u:=h (fun s xs => ∃h':Run inv meet join y s xs,P s xs h')
  ⟨Run.done,done⟩
  (fun d ⟨h',ih⟩ => ⟨Run.perm d h',perm d h' ih⟩)
  (fun n k ⟨h',ih⟩ => ⟨Run.one n k h',one n k h' ih⟩)
  (fun c a b ⟨h',ih⟩ => ⟨Run.two c a b h',two c a b h' ih⟩)
 exact u.elim fun _ d=>d
lemma wd {α β:Type} (e : α->β)(b:Q)(x : α)(c:List α):(qk b x c).map e=qk b (e x) (c.map e):=by cases b<;>simp[qk]
lemma wa {α:Type} (b:Q)(x a : α)(c:List α):a∈qk b x c↔(b=true/\a=x)\/a∈c:=by cases b<;>simp[qk]
lemma fq {α:Type} (b:Q)(x : α)(c:List α)(h:c.Nodup)(d:x ∉ c):(qk b x c).Nodup:=by
 cases b
 . simpa[qk] using h
 . simpa[qk] using And.intro d h
lemma Run.map {α β:Type} (e : α->β){inv : α->α}{meet join : α->α->α} {inv' : β->β} {meet' join' : β->β->β} (hi:∀a,e (inv a)=inv' (e a)) (g:∀a b,e (meet a b)=meet' (e a) (e b)) (i:∀a b,e (join a b)=join' (e a) (e b)) {y : α}{s:Nat}{d:List α}(h:Run inv meet join y s d):Run inv' meet' join' (e y) s (d.map e):=by
 induction h using Run.fold with
 | done=>exact Run.done
 | perm j _ ih=>exact Run.perm (j.map e) ih
 | @one s a rest neg save _ ih =>
  have c:((if neg then inv a else a)::qk save a rest).map e
    = (if neg then inv' (e a) else e a)::qk save (e a) (rest.map e):=by
   cases neg<;>simp[wd,hi]
  rw[c] at ih;exact Run.one neg save ih
 | @two s a b rest conj ka kb _ ih =>
  have c:((if conj then meet a b else join a b)::qk ka a (qk kb b rest)).map e
    = (if conj then meet' (e a) (e b) else join' (e a) (e b))
     :: qk ka (e a) (qk kb (e b) (rest.map e)):=by
   cases conj<;>simp[wd,g,i]
  rw[c] at ih;exact Run.two conj ka kb ih
def wn (n:Nat)(gs:U)(o a:Nat):Prop:=
 ∀P:Nat->Prop,P o ->
  (∀q g,gs[q]?=some g->P (n+q)->∀u∈g.inputs,P u)->P a
lemma pe (n:Nat)(gs:U)(o:Nat):wn n gs o o:=
 fun _ ho _=>ho
lemma ph {n:Nat}{gs:U}{o q u:Nat}{g:G}(b:gs[q]?=some g) (c:wn n gs o (n+q)) (d:u∈g.inputs):wn n gs o u:=
 fun P ho hs=>hs q g b (c P ho hs) u d
lemma q66 {n:Nat}{gs:U}{o a:Nat}(h:wn n gs o a):a=o\/∃q g,gs[q]?=some g/\a∈g.inputs/\wn n gs o (n+q):=by
 apply h (fun x=>x=o\/∃q g,gs[q]?=some g/\x∈g.inputs/\wn n gs o (n+q))
 . exact Or.inl rfl
 . intro q g b c u d;refine Or.inr ⟨q,g,b,d,?_⟩
   rcases c with rfl|⟨q',g',b',e',i'⟩
   . exact pe n gs (n+q)
   . exact ph b' i' e'
def a6 (n:Nat)(gs:U)(o p a:Nat):Prop:=
 a=o\/∃q,p<=q/\∃g,gs[q]?=some g/\a∈g.inputs/\wn n gs o (n+q)
open Classical in
noncomputable def u0 (gs:U)(n o p:Nat):M:=
 (range (n+p)).filter (fun a=>decide (a6 n gs o p a))
lemma qw (gs:U)(n o p a:Nat):a∈u0 gs n o p↔a < n+p/\a6 n gs o p a:=by simp[u0]
lemma vy (gs:U)(n o p:Nat):(u0 gs n o p).Nodup:=
 List.Nodup.filter _ List.nodup_range
abbrev hC {n:Nat}:u6 n->u6 n:=fun a x=>!a x
abbrev hE {n:Nat}:u6 n->u6 n->u6 n:=fun a b x=>a x&&b x
abbrev hG {n:Nat}:u6 n->u6 n->u6 n:=fun a b x=>a x||b x
lemma pb (n:Nat)(gs:U)(o:Nat)(hcl:yq n gs)(p:Nat)(g:G)(b:gs[p]?=some g) (i:wn n gs o (n+p)) (a:Nat):a∈u0 gs n o (p+1)↔a=n+p\/(a∈u0 gs n o p/\(a∈g.inputs->a6 n gs o (p+1) a)):=by
 rw[qw,qw]
 constructor
 . rintro ⟨j,e⟩
   by_cases s:a=n+p
   . exact Or.inl s
   . refine Or.inr ⟨⟨by omega,?_⟩,fun _=>e⟩
     rcases e with h|⟨q,t,g',b',c,d⟩
     . exact Or.inl h
     . exact Or.inr ⟨q,by omega,g',b',c,d⟩
 . rintro (rfl|⟨⟨j,e⟩,u⟩)
   . refine⟨by omega,?_⟩
     rcases q66 i with h|⟨q,g',b',c,d⟩
     . exact Or.inl h
     . refine Or.inr ⟨q,?_,g',b',c,d⟩
       have:=j2 (hcl q g' b') _ c
       omega
   . refine⟨by omega,?_⟩
     rcases e with h|⟨q,t,g',b',c,d⟩
     . exact Or.inl h
     . by_cases v:q=p
       . subst v;rw[b] at b';cases b'
         exact u c
       . exact Or.inr ⟨q,by omega,g',b',c,d⟩
def d9 {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)):Z n:=
 fun x=>A.any (fun a=>x a)||E.any (fun e=>x e.1&&x e.2)
def j9 {α:Type} [BEq α]:List α->List α->List α
 | [],acc=>acc.reverse
 | a::t,acc=>if acc.contains a then j9 t acc else j9 t (a::acc)
def rd {α:Type} [BEq α] (l:List α):List α:=j9 l []
lemma ww {α:Type} [DecidableEq α]:∀(l b:List α) (x : α),
  x∈j9 l b↔x∈l\/x∈b
 | [],b,x=>by simp[j9]
 | a::t,b,x=>by
  simp only[j9]
  by_cases h:b.contains a=true
  . simp only[h,↓reduceIte,ww,kC]
    have e:a∈b:=by simpa using h
    constructor
    . rintro (c|d)
      . exact Or.inl (Or.inr c)
      . exact Or.inr d
    . rintro ((rfl|c)|d)
      . exact Or.inr e
      . exact Or.inl c
      . exact Or.inr d
  . simp only[h,jV,↓reduceIte,ww,kC]
    tauto
lemma nm {α:Type} [DecidableEq α] (l:List α)(x : α):x∈rd l↔x∈l:=by simpa[rd] using ww l [] x
def tq {n:Nat} (A:List (Fin n)) (p:Fin n):List (Fin n):=
 A.filter (·!=p)
def i7 {n:Nat} (E:List (Fin n×Fin n)) (p:Fin n):List (Fin n×Fin n):=
 E.filter (fun e=>e.1!=p&&e.2!=p)
def rr {n:Nat} (E:List (Fin n×Fin n)) (p:Fin n):List (Fin n):=
 E.filterMap (fun e=>if e.1==p then some e.2 else if e.2==p then some e.1 else none)
def n6 {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n):List (Fin n):=
 rd (A++rr E p)
def tp {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n):List (Fin n×Fin n):=
 let A1:=n6 A E p
 E.filter (fun e=>e.1!=p&&e.2!=p&&!A1.contains e.1&&!A1.contains e.2)
def k1 {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n):Q:=
 A.contains p ||
  (E.all (fun e=>e.1!=e.2) &&
   E.any (fun e=>(e.1==p&&!A.contains e.2)||(e.2==p&&!A.contains e.1)))
def og {n k:Nat} (E:List (Fin n×Fin n)) (Eb:List (Fin k×Fin k)) (π:Fin n->Fin k):Q:=
 E.all (fun e=>Eb.any (fun e' => (π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1))) &&
 Eb.all (fun e' => E.any (fun e=>(π e.1==e'.1&&π e.2==e'.2)||(π e.1==e'.2&&π e.2==e'.1)))
lemma vq {n:Nat} (A:List (Fin n)) (b:A.Nodup):∀s:Nat,nV n (d9 A []) s->A.length - 1<=s:=by
 intro s h;have c:=xt n (d9 A []) A.toFinset (by
  intro i hi;have d:i∈A:=List.mem_toFinset.1 hi;refine⟨fun _=>false,?_⟩
  have e:d9 A [] (fun _=>false)=false:=(by simp[d9]);have g:d9 A [] (update (fun _=>false) i true)=true:=(by simp only[d9,List.any_nil,jS,kJ];exact⟨i,d,by simp⟩);simpa[e,g]) s h
 rw[List.toFinset_card_of_nodup b] at c;omega
lemma fp {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (h:(!A.isEmpty||!E.isEmpty)=true):∃x y:F n,d9 A E x≠d9 A E y:=by
 refine⟨fun _=>false,fun _=>true,?_⟩
 have b:d9 A E (fun _=>false)=false:=by simp[d9]
 have c:d9 A E (fun _=>true)=true:=by
  cases A with
  | cons a t=>simp[d9]
  | nil =>
   cases E with
   | nil=>simp at h
   | cons e t=>simp[d9]
 rw[b,c];decide
lemma rg {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n)(h:k1 A E p=true):∃x:F n,d9 A E (update x p (!x p))≠d9 A E x:=by
 simp only[k1,jX,jY,List.contains_eq_mem,decide_eq_true_eq,kH,kJ,bne_iff_ne,beq_iff_eq,kt,decide_eq_false_iff_not] at h;rcases h with z|⟨g,⟨e,j,⟨rfl,s⟩|⟨rfl,s⟩⟩⟩
 . refine⟨fun _=>false,?_⟩
   have c:d9 A E (fun _=>false)=false:=(by simp[d9]);have b:d9 A E (update (fun _=>false) p true)=true:=(by simp only[d9,jX,kJ];exact Or.inl ⟨p,z,by simp⟩);simpa[c,b]
 . have d:e.1≠e.2:=g e j;refine⟨fun i=>decide (i=e.2),?_⟩
   have c:d9 A E (fun i=>decide (i=e.2))=false:=by
    simp only[d9,nE,List.any_eq_false,decide_eq_true_eq,jY];refine⟨fun a t u=>s (u ▸ t),fun e' v' => ?_⟩
    intro ⟨b,y⟩
    exact g e' v' (b.trans y.symm)
   have b:d9 A E (update (fun i=>decide (i=e.2)) e.1 (!decide (e.1=e.2)))=true:=by
    simp only[d9,jX,kJ,jY];refine Or.inr ⟨e,j,?_,?_⟩
    . simp[d]
    . simp[kV (Ne.symm d)]
   rw[c,b];decide
 . have d:e.1≠e.2:=g e j;refine⟨fun i=>decide (i=e.1),?_⟩
   have c:d9 A E (fun i=>decide (i=e.1))=false:=by
    simp only[d9,nE,List.any_eq_false,decide_eq_true_eq,jY];refine⟨fun a t u=>s (u ▸ t),fun e' v' => ?_⟩
    intro ⟨b,y⟩
    exact g e' v' (b.trans y.symm)
   have b:d9 A E (update (fun i=>decide (i=e.1)) e.2 (!decide (e.2=e.1)))=true:=by
    simp only[d9,jX,kJ,jY];refine Or.inr ⟨e,j,?_,?_⟩
    . simp[kV d]
    . simp[Ne.symm d]
   rw[c,b];decide
lemma zo {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n):(fun x=>d9 A E (update x p false))=d9 (tq A p) (i7 E p):=by
 funext x;apply Bool.eq_iff_iff.2
 simp only[d9,tq,i7,jX,kJ,List.mem_filter,jY,bne_iff_ne];constructor
 . rintro (⟨a,j,i⟩|⟨e,s,b,c⟩)
   . by_cases d:a=p
     . subst d;simp at i
     . exact Or.inl ⟨a,⟨j,d⟩,by simpa[kV d] using i⟩
   . by_cases g:e.1=p
     . rw[g,kW] at b;cases b
     . by_cases h:e.2=p
       . rw[h,kW] at c;cases c
       . exact Or.inr ⟨e,⟨s,g,h⟩,
          by simpa[kV g] using b,
          by simpa[kV h] using c⟩
 . rintro (⟨a,⟨j,d⟩,i⟩|⟨e,⟨s,g,h⟩,b,c⟩)
   . exact Or.inl ⟨a,j,by simpa[kV d] using i⟩
   . exact Or.inr ⟨e,s,
       by simpa[kV g] using b,
       by simpa[kV h] using c⟩
lemma rm {n:Nat} (E:List (Fin n×Fin n)) (p q:Fin n):q∈rr E p↔∃e∈E,(e.1=p/\e.2=q)\/(e.1≠p/\e.2=p/\e.1=q):=by
 simp only[rr,List.mem_filterMap,beq_iff_eq];constructor
 . rintro ⟨e,c,h⟩
   split_ifs at h with b d
   . cases h;exact⟨e,c,Or.inl ⟨b,rfl⟩⟩
   . cases h;exact⟨e,c,Or.inr ⟨b,d,rfl⟩⟩
 . rintro ⟨e,c,⟨b,d⟩|⟨b,d,g⟩⟩
   . exact⟨e,c,by rw[if_pos b,d]⟩
   . exact⟨e,c,by rw[if_neg b,if_pos d,g]⟩
lemma kx {n:Nat} (A:List (Fin n)) (E:List (Fin n×Fin n)) (p:Fin n)(h3 : !A.contains p=true) (h4:E.all (fun e=>e.1!=e.2)=true):(fun x=>d9 A E (update x p true))=d9 (n6 A E p) (tp A E p):=by
 have y:p ∉ A:=by simpa[List.contains_eq_mem] using h3
 have z:∀e∈E,e.1≠e.2:=by simpa[kH,bne_iff_ne] using h4
 funext x;apply Bool.eq_iff_iff.2
 simp only[d9,tp,jX,kJ,jY,List.mem_filter,bne_iff_ne,kt,List.contains_eq_mem,decide_eq_false_iff_not];constructor
 . rintro (⟨a,i,j⟩|⟨e,b,g,s⟩)
   . have v:a≠p:=fun h=>y (h ▸ i)
     refine Or.inl ⟨a,?_,by simpa[kV v] using j⟩
     rw[n6,nm];exact List.mem_append_left _ i
   . by_cases d:e.1=p
     . have c:e.2≠p:=fun h=>z e b (d.trans h.symm)
       refine Or.inl ⟨e.2,?_,by simpa[kV c] using s⟩
       rw[n6,nm];exact List.mem_append_right _ ((rm E p e.2).2 ⟨e,b,Or.inl ⟨d,rfl⟩⟩)
     . by_cases c:e.2=p
       . refine Or.inl ⟨e.1,?_,by simpa[kV d] using g⟩
         rw[n6,nm];exact List.mem_append_right _ ((rm E p e.1).2 ⟨e,b,Or.inr ⟨d,c,rfl⟩⟩)
       . have t:x e.1=true:=(by simpa[kV d] using g);have u:x e.2=true:=(by simpa[kV c] using s);by_cases m1:e.1∈n6 A E p
         . exact Or.inl ⟨e.1,m1,t⟩
         . by_cases m2:e.2∈n6 A E p
           . exact Or.inl ⟨e.2,m2,u⟩
           . exact Or.inr ⟨e,⟨b,⟨⟨d,c⟩,m1⟩,m2⟩,t,u⟩
 . rintro (⟨a,i,j⟩|⟨e,⟨b,⟨⟨d,c⟩,_⟩,_⟩,t,u⟩)
   . rw[n6,nm,jD] at i;rcases i with h0|h5
     . have v:a≠p:=fun h=>y (h ▸ h0)
       exact Or.inl ⟨a,h0,by simpa[kV v] using j⟩
     . obtain⟨e,b,⟨g,rfl⟩|⟨g,s,rfl⟩⟩:=(rm E p a).1 h5
       . have c:e.2≠p:=fun h=>z e b (g.trans h.symm)
         exact Or.inr ⟨e,b,by simp[g],by simpa[kV c] using j⟩
       . exact Or.inr ⟨e,b,by simpa[kV g] using j,by simp[s]⟩
   . exact Or.inr ⟨e,b,
       by simpa[kV d] using t,
       by simpa[kV c] using u⟩
lemma px {n:Nat} (A:List (Fin (n+1))) (E:List (Fin (n+1)×Fin (n+1))) (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1)×Fin (n+1))) (k:Nat)(d:k1 A E p=true)(e:A'=tq A p)(g:E'=i7 E p) (b:(!A'.isEmpty||!E'.isEmpty)=true) (i:∀s,nV (n+1) (d9 A' E') s->k<=s):∀s,nV (n+1) (d9 A E) s->k+1<=s:=by
 intro s h;have c:(fun x=>d9 A E (update x p false))=d9 A' E':=by rw[e,g];exact zo A E p
 have b':∃x y,d9 A E (update x p false)≠d9 A E (update y p false):=by obtain⟨x,y,j⟩:=fp A' E' b;exact⟨x,y,by simpa[congrFun c] using j⟩
 obtain⟨s',hs',h'⟩:=q70 n (d9 A E) p false s (rg A E p d) b' h;rw[c] at h'
 have:=i s' h'
 omega
lemma py {n:Nat} (A:List (Fin (n+1))) (E:List (Fin (n+1)×Fin (n+1))) (p:Fin (n+1)) (A':List (Fin (n+1))) (E':List (Fin (n+1)×Fin (n+1))) (k:Nat)(d:k1 A E p=true)(g : !A.contains p=true) (i:E.all (fun e=>e.1!=e.2)=true) (j:A'=n6 A E p)(t:E'=tp A E p) (b:(!A'.isEmpty||!E'.isEmpty)=true) (u:∀s,nV (n+1) (d9 A' E') s->k<=s):∀s,nV (n+1) (d9 A E) s->k+1<=s:=by
 intro s h;have c:(fun x=>d9 A E (update x p true))=d9 A' E':=by rw[j,t];exact kx A E p g i
 have b':∃x y,d9 A E (update x p true)≠d9 A E (update y p true):=by obtain⟨x,y,v⟩:=fp A' E' b;exact⟨x,y,by simpa[congrFun c] using v⟩
 obtain⟨s',hs',h'⟩:=q70 n (d9 A E) p true s (rg A E p d) b' h;rw[c] at h'
 have:=u s' h'
 omega
lemma wu {n:Nat} (A:List (Fin (n+1))) (E:List (Fin (n+1)×Fin (n+1))) (p:Fin (n+1)) (A0:List (Fin (n+1))) (E0:List (Fin (n+1)×Fin (n+1))) (A1:List (Fin (n+1))) (E1:List (Fin (n+1)×Fin (n+1))) (k:Nat)(i:k1 A E p=true)(j : !A.contains p=true) (t:E.all (fun e=>e.1!=e.2)=true) (u:A0=tq A p)(v:E0=i7 E p)(z:A1=n6 A E p)(h0:E1=tp A E p) (h1:(!A0.isEmpty||!E0.isEmpty)=true) (h2:(!A1.isEmpty||!E1.isEmpty)=true) (h3:∀s,nV (n+1) (d9 A0 E0) s->k<=s) (h4:∀s,nV (n+1) (d9 A1 E1) s->k<=s):∀s,nV (n+1) (d9 A E) s->k+2<=s:=by
 intro s h;have d:(fun x=>d9 A E (update x p false))=d9 A0 E0:=by rw[u,v];exact zo A E p
 have g:(fun x=>d9 A E (update x p true))=d9 A1 E1:=by rw[z,h0];exact kx A E p j t
 have h5:∀b:Q,∃x y,d9 A E (update x p b)≠d9 A E (update y p b):=by
  intro b;cases b with
  | false=>obtain⟨x,y,c⟩:=fp A0 E0 h1;exact⟨x,y,by simpa[congrFun d] using c⟩
  | true=>obtain⟨x,y,c⟩:=fp A1 E1 h2;exact⟨x,y,by simpa[congrFun g] using c⟩
 obtain⟨b,s',hs',h'⟩:=xk n (d9 A E) p s (rg A E p i) h5 h;cases b with
 | false=>rw[d] at h';have:=h3 s' h';omega
 | true=>rw[g] at h';have:=h4 s' h';omega
lemma pp {n k:Nat} (E:List (Fin n×Fin n)) (Eb:List (Fin k×Fin k)) (π:Fin n->Fin k) (h:og E Eb π=true):(fun y:F k=>d9 [] E (y ∘ π))=d9 [] Eb:=by
 simp only[og,jY,kH,kJ,jX,beq_iff_eq] at h;obtain⟨i,j⟩:=h;funext y;apply Bool.eq_iff_iff.2
 simp only[d9,List.any_nil,nK,kJ,jY,Function.comp_apply];constructor
 . rintro ⟨e,c,d,g⟩
   obtain⟨e',c',⟨a,b⟩|⟨a,b⟩⟩:=i e c
   . exact⟨e',c',a ▸ d,b ▸ g⟩
   . exact⟨e',c',b ▸ g,a ▸ d⟩
 . rintro ⟨e',c',d,g⟩
   obtain⟨e,c,⟨a,b⟩|⟨a,b⟩⟩:=j e' c'
   . exact⟨e,c,a.symm ▸ d,b.symm ▸ g⟩
   . exact⟨e,c,a.symm ▸ g,b.symm ▸ d⟩
lemma pv {n k e5:Nat} (E:List (Fin n×Fin n)) (Eb:List (Fin k×Fin k)) (π:Fin n->Fin k) (b:og E Eb π=true) (c:∀s:Nat,nV k (d9 [] Eb) s->e5<=s):∀s:Nat,nV n (d9 [] E) s->e5<=s:=by intro s h;have h':=yn π (d9 [] E) s h;rw[pp E Eb π b] at h';exact c s h'
lemma oy {α inv meet join y s xs} (h : @Run α inv meet join y s xs):xs.length<=s+1:=by
 induction h using Run.fold with
 | done=>simp
 | perm b _ ih=>rwa[<- b.length_eq]
 | one neg save h ih=>cases save<;>simp_all [qk]<;>omega
 | two conj ka kb h ih=>cases ka<;>cases kb<;>simp_all [qk]<;>omega
lemma us {m:Nat}{g:G}(h:cs m g):mc g:=by
 rcases h with ⟨c,j,_,d⟩|⟨c,j,k,_,_,d⟩
 . exact⟨⟨by simp[c],by simp[d]⟩,fun _=>by simp[d]⟩
 . refine⟨⟨?_,by simp[d]⟩,fun e => ?_⟩
   . rcases c with b|b<;>simp[b]
   . rcases c with b|b<;>rw[b] at e<;>cases e
lemma ja {n:Nat}{gs:U}(h:yq n gs):∀g∈gs,mc g:=by intro g b;obtain⟨p,c,rfl⟩:=List.getElem_of_mem b;exact us (h p gs[p] (jK c))
lemma wq {n:Nat}{gs:U}(h:yq n gs)(p:Nat):yq n (gs.take p):=by
 intro q g b;have c:q < (gs.take p).length:=(jJ.1 b).1;have d:q < p:=by simp at c;omega
 rw[List.getElem?_take_of_lt d] at b;exact h q g b
def fm (R:Nat->Prop)(n:Nat)(y:I)(w:I)(b:List o1×U):Prop:=
 b.1.length=w.length /\
 (∀i:Nat,qn (n+b.2.length) (b.1.getD i (inl false))) /\
 (∀i:Nat,R i->ze (q3 b.2 y) (b.1.getD i (inl false))=w.getD i false)
lemma vu (R:Nat->Prop)(n:Nat)(y:I)(hy:y.length=n)(gs:U):∀(w:I)(b:List o1×U),(∀g∈gs,Ok g)->(∀q g,gs[q]?=some g->R (b.1.length+q)->∀a∈g.inputs,R a)->fm R n y w b->fm R n y (q3 gs w) (u4 n gs b):=by
 induction gs with
 | nil=>intro w b _ _ h;exact h
 | cons g gs ih =>
  intro w b v x h;apply ih (w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) (qa n b g)
    (fun g' hg' => v g' (hX _ hg'))
  . intro q g' hq z a e;have hlen:(qa n b g).1.length=b.1.length+1:=by simp[qa]
    rw[hlen] at z;exact x (q+1) g' (by simpa using hq) (by simpa[mG,mF 1 q] using z) a e
  . obtain⟨hl,j,he⟩:=h;set w':=q3 b.2 y with hw'
    have u':w'.length=n+b.2.length:=(by rw[hw',qu,hy]);set h0:=g.inputs.map fun i=>b.1.getD i (inl false) with h1
    have h2:=v g jP;have c:=kn g.op h2.1 w' h0 (by simpa[h1] using h2.2)
      (by
        intro s c;obtain⟨a,_,rfl⟩:=mM.1 c;rw[u'];exact j a)
    rw[u'] at c;set r:=qg g.op (n+b.2.length) h0 with hr
    have h3:q3 (b.2++r.1.toList) y=q3 r.1.toList w':=(by rw[zd]);obtain⟨t,ht,_⟩:=y1 r.1.toList w';refine⟨by simp[qa,hl],?_,?_⟩
    . intro i
      show qn (n+(b.2++r.1.toList).length) ((b.1++[r.2]).getD i (inl false))
      rw[kE,<- mG]
      by_cases d:i=b.1.length
      . subst d;rw[z0];exact c.1
      . rw[q8 _ _ _ _ d];exact km (by omega) _ (j i)
    . intro i hi
      show ze (q3 (b.2++r.1.toList) y) ((b.1++[r.2]).getD i (inl false))=_
      rw[h3]
      by_cases d:i=b.1.length
      . subst d;rw[z0,hl,z0,c.2]
        congr 1
        rw[h1,hW]
        apply jH
        intro a e;exact he a (x 0 g rfl (by simpa using hi) a e)
      . rw[q8 _ _ _ _ d,q8 _ _ _ _ (by omega)]
        rw[ht,jg _ _ _ (by rw[u'];exact j i)]
        exact he i hi
lemma y7 (n:Nat)(f:Z n)(b d:U)(g:G)(o:Nat) (hcl:yq n (b++g::d)) (ho:o < n+(b++g::d).length) (hev:∀x,e5 (b++g::d) n o x=f x) (h9:∃y y':F n,f y≠f y')(st:o1) (b0:qn (n+b.length) st) (b1:(∀x,ze (q3 b (ofFn x)) st=e5 (b++g::d) n (n+b.length) x)\/¬wn n (b++g::d) o (n+b.length)):∃gs' o',yq n gs'/\gs'.length<=b.length+d.length/\o' < n+gs'.length/\∀x,e5 gs' n o' x=f x:=by
 set gs:=b++g::d with h2
 set p:=b.length with hp
 set h:List o1×U:=(vi (n+p)++[st],b) with t
 set s:=u4 n d h with b3
 have h3:∀g'∈d,Ok g':=fun g' hg' =>
  (ja hcl g' (List.mem_append_right _ (hX _ hg'))).1
 have c2:yq n b:=by
  have:b=gs.take p:=by simp[h2,hp]
  rw[this];exact wq hcl p
 have h4:∀i,qn (n+h.2.length) (h.1.getD i (inl false)):=by
  intro i;simp only[t,hp];by_cases h5:i=n+b.length
  . subst h5;rw[z2 _ _ _ _ (by simp[vi])];exact b0
  . rw[q8 _ _ _ _ (by simp[vi];omega)]
    by_cases u:i < n+b.length
    . simp[vi,u,qn]
    . rw[mQ _ _ (by simp[vi];omega)];trivial
 have hcl':yq n s.2:=rn n d h h3 h4 c2;have hlen':s.2.length<=b.length+d.length:=by simpa[b3,t] using fs n d h
 have h0:∀x:F n,
    qn (n+s.2.length) (s.1.getD o (inl false)) /\
    ze (q3 s.2 (ofFn x)) (s.1.getD o (inl false))=f x:=by
  intro x;have h6:q3 gs (ofFn x)=q3 d (q3 (b++[g]) (ofFn x)):=by
    have:gs=(b++[g])++d:=by simp[h2]
    rw[this,zd]
  have x2:(q3 (b++[g]) (ofFn x)).length=n+p+1:=(by rw[qu];simp[hp];omega);have x3:∀i < n+p,(q3 (b++[g]) (ofFn x)).getD i false =
      (q3 b (ofFn x)).getD i false:=by
    intro i hi;rw[zd,ve _ _ _ (by rw[qu];simp;omega)]
  rcases b1 with c3|d1
  . have h7:tu n (ofFn x) (q3 (b++[g]) (ofFn x)) h:=by
      refine⟨by simp[t,vi,x2],?_⟩
      intro i;refine⟨h4 i,?_⟩
      simp only[t];by_cases h5:i=n+p
      . subst h5;rw[z2 _ _ _ _ (by simp[vi])]
        have v:=c3 x;unfold e5 at v;rw[h6,ve _ _ _ (by omega)] at v;exact v
      . rw[q8 _ _ _ _ (by simp[vi];omega)]
        by_cases u:i < n+p
        . simp only[vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,u,↓reduceDIte,Option.getD_some,ze];exact (x3 i u).symm
        . rw[mQ _ _ (by simp[vi];omega),mQ _ _ (by omega)];rfl
    have z:=j7 n (ofFn x) (by simp) d _ h h3 h7;rw[<- h6] at z;have v:=z.2 o;exact⟨v.1,v.2.trans (hev x)⟩
  . have h7:fm (wn n gs o) n (ofFn x) (q3 (b++[g]) (ofFn x)) h:=by
      refine⟨by simp[t,vi,x2],h4,?_⟩
      intro i hi;simp only[t];have a1:i≠n+p:=fun e=>d1 (e ▸ hi)
      rw[q8 _ _ _ _ (by simp[vi];omega)]
      by_cases u:i < n+p
      . simp only[vi,List.getD_eq_getElem?_getD,List.getElem?_ofFn,u,↓reduceDIte,Option.getD_some,ze];exact (x3 i u).symm
      . rw[mQ _ _ (by simp[vi];omega),mQ _ _ (by omega)];rfl
    have hR:∀q g',d[q]?=some g'->wn n gs o (h.1.length+q)->∀a∈g'.inputs,wn n gs o a:=by
      intro q g' hq a2 a ha;have d2:gs[p+1+q]?=some g':=by
        have:gs=(b++[g])++d:=by simp[h2]
        rw[this,mY (by simp[hp])]
        simpa[hp,Nat.add_sub_cancel_left] using hq
      have e0:h.1.length=n+p+1:=(by simp[t,vi]);rw[e0] at a2;exact ph d2 (by simpa[mG] using a2) ha
    have z:=vu (wn n gs o) n (ofFn x) (by simp) d _ h h3 hR h7;rw[<- h6] at z;exact⟨z.2.1 o,(z.2.2 o (pe n gs o)).trans (hev x)⟩
 cases h8:s.1.getD o (inl false) with
 | inl c =>
  exfalso;obtain⟨y,y',a1⟩:=h9;apply a1
  have e1:=(h0 y).2;have e2:=(h0 y').2;rw[h8] at e1 e2;exact e1.symm.trans e2
 | inr j =>
  obtain⟨y,_,_⟩:=h9;have hj:=(h0 y).1;rw[h8] at hj;refine⟨s.2,j,hcl',hlen',hj,?_⟩
  intro x;have e:=(h0 x).2;rw[h8] at e;exact e
structure gY (n:Nat) (f:Z n) (gs:U) (o:Nat):Prop where
 gP:yq n gs
 ho:o < n+gs.length
 gQ:∀x,e5 gs n o x=f x
 gR:∀p < gs.length,wn n gs o (n+p)
 gS:∀p < gs.length,∀c:Q,e5 gs n (n+p)≠fun _=>c
 gT:∀p < gs.length,∀u < n+p,e5 gs n (n+p)≠e5 gs n u
open Classical in
lemma ng (n:Nat)(f:Z n)(s:Nat)(b:∃y y':F n,f y≠f y')(h:nV n f s):∃gs o,gY n f gs o/\gs.length<=s:=by
 have v:∃k,∃gs o,yq n gs/\gs.length=k/\o < n+gs.length/\∀x,e5 gs n o x=f x:=by obtain⟨gs,o,hcl,hlen,ho,hev⟩:=q48 n f s b h;exact⟨gs.length,gs,o,hcl,rfl,ho,hev⟩
 set k:=Nat.find v with hk
 obtain⟨gs,o,hcl,hlen,ho,hev⟩:=Nat.find_spec v;have hle:k<=s:=by obtain⟨sg,o0,h0,h1,ho0,h2⟩:=q48 n f s b h;exact le_trans (Nat.find_min' v ⟨sg,o0,h0,rfl,ho0,h2⟩) h1
 have z:∀gs' o',yq n gs'->o' < n+gs'.length->(∀x,e5 gs' n o' x=f x)->gs.length<=gs'.length:=by
   intro gs' o' hcl' ho' hev';rw[hlen]
   exact Nat.find_min' v ⟨gs',o',hcl',rfl,ho',hev'⟩
 refine⟨gs,o,⟨hcl,ho,hev,?_,?_,?_⟩,by omega⟩
 . intro p d;by_contra h3;obtain⟨g0,e⟩:∃g0,gs[p]?=some g0:=⟨gs[p],jK d⟩;obtain⟨g,i,j,t⟩:=ra gs p g0 e;subst t;subst j;obtain⟨gs',o',hcl',hlen',ho',hev'⟩:=y7 n f g i g0 o hcl ho hev b (inl false) trivial (Or.inr h3)
   have:=z gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p d c h4;obtain⟨g0,e⟩:∃g0,gs[p]?=some g0:=⟨gs[p],jK d⟩;obtain⟨g,i,j,t⟩:=ra gs p g0 e;subst t;subst j;obtain⟨gs',o',hcl',hlen',ho',hev'⟩:=
    y7 n f g i g0 o hcl ho hev b (inl c) trivial
     (Or.inl fun x=>by rw[h4];rfl)
   have:=z gs' o' hcl' ho' hev'
   simp at this;omega
 . intro p d u hu h5;obtain⟨g0,e⟩:∃g0,gs[p]?=some g0:=⟨gs[p],jK d⟩;obtain⟨g,i,j,t⟩:=ra gs p g0 e;subst t;subst j;obtain⟨gs',o',hcl',hlen',ho',hev'⟩:=
    y7 n f g i g0 o hcl ho hev b (inr u) hu
     (Or.inl fun x=>by
      rw[h5];unfold e5;rw[zd,ve _ _ _ (by rw[qu];simp;omega)];rfl)
   have:=z gs' o' hcl' ho' hev'
   simp at this;omega
def wf (n:Nat)(v:Fin n):List o1:=
 ofFn fun i:Fin n=>if i=v then inl false else inr (i:Nat)
lemma jq (n:Nat)(v:Fin n)(x:F n):tu n (ofFn x) (ofFn (update x v false)) (wf n v,[]):=by
 refine⟨by simp[wf],?_⟩
 intro i;by_cases b:i < n
 . by_cases c:(⟨i,b⟩:Fin n)=v
   . subst c;simp[wf,b,qn,ze]
   . simp[wf,b,c,qn,ze,q3,kV c]
 . rw[mQ _ _ (by simp[wf];omega),mQ _ _ (by simp;omega)]
   exact⟨trivial,rfl⟩
lemma wz (n:Nat)(f:Z n)(gs:U)(o:Nat)(v:Fin n)(B:Nat)(hcl:yq n gs)(hev:∀x,e5 gs n o x=f x) (i:∃x y:F n,f (update x v false)≠f (update y v false)) (t:∀s',nV n (fun x=>f (update x v false)) s'->B<=s'):(∀c,(u4 n gs (wf n v,[])).1.getD o (inl false)≠inl c)/\B<=(u4 n gs (wf n v,[])).2.length:=by
 set b:=u4 n gs (wf n v,[]) with hacc
 have u:∀x,tu n (ofFn x) (q3 gs (ofFn (update x v false))) b:=fun x=>j7 n _ (by simp) gs _ _ (fun g z=>(ja hcl g z).1) (jq n v x)
 have d:∀x,ze (q3 b.2 (ofFn x)) (b.1.getD o (inl false))
   = f (update x v false):=fun x=>((u x).2 o).2.trans (hev _)
 have e:∀c,b.1.getD o (inl false)≠inl c:=by
  intro c hc;obtain⟨x,y,h0⟩:=i;apply h0
  rw[<- d x,<- d y,hc];rfl
 refine⟨e,?_⟩
 cases h:b.1.getD o (inl false) with
 | inl c=>exact absurd h (e c)
 | inr j =>
  apply t b.2.length
  refine⟨⟨b.2,j⟩,bq n gs _ (by simp),le_refl _,?_⟩
  intro x;have:=d x;rw[h] at this;exact this
lemma k3 (n u w:Nat)(gs:U):∀b:List o1×U,(∀g∈gs,mc g)->u < b.1.length->w < b.1.length->(∃cu,b.1.getD u (inl false)=inl cu)->(∃cw,b.1.getD w (inl false)=inl cw)->(∃g₁∈gs,u∈g₁.inputs)->(∃g₂∈gs,w∈g₂.inputs)->(∀g∈gs,¬(u∈g.inputs/\w∈g.inputs))->(u4 n gs b).2.length+2<=b.2.length+gs.length:=by
 induction gs with
 | nil=>intro b _ _ _ _ _ y _ _;obtain⟨g,c,_⟩:=y;simp at c
 | cons g gs ih =>
  intro b h5 s t d e v x h6;rw[k4,kD]
  have h7:mc g:=h5 g jP;have h4:∀g'∈gs,mc g':=fun g' c' => h5 g' (hX _ c')
  by_cases z:u∈g.inputs
  . have h3:w ∉ g.inputs:=fun h=>h6 g jP ⟨z,h⟩
    obtain⟨cu,d⟩:=d;have h0:=vs n b g h7 u z cu d;have x':∃g'∈gs,w∈g'.inputs:=by
      obtain⟨g',c',t'⟩:=x;rcases kC.1 c' with rfl|j
      . exact absurd t' h3
      . exact⟨g',j,t'⟩
    have y:=zt n w gs (qa n b g) h4 (by simp[qa];omega)
      (by obtain⟨cw,e⟩:=e;exact⟨cw,by simp only[qa];rw[q8 _ _ _ _ (by omega)];exact e⟩)
      x'
    omega
  . by_cases h3:w∈g.inputs
    . obtain⟨cw,e⟩:=e;have h0:=vs n b g h7 w h3 cw e;have v':∃g'∈gs,u∈g'.inputs:=by
        obtain⟨g',c',s'⟩:=v;rcases kC.1 c' with rfl|j
        . exact absurd s' z
        . exact⟨g',j,s'⟩
      have y:=zt n u gs (qa n b g) h4 (by simp[qa];omega)
        (by obtain⟨cu,d⟩:=d;exact⟨cu,by simp only[qa];rw[q8 _ _ _ _ (by omega)];exact d⟩)
        v'
      omega
    . have v':∃g'∈gs,u∈g'.inputs:=by
        obtain⟨g',c',s'⟩:=v;rcases kC.1 c' with rfl|j
        . exact absurd s' z
        . exact⟨g',j,s'⟩
      have x':∃g'∈gs,w∈g'.inputs:=by
        obtain⟨g',c',t'⟩:=x;rcases kC.1 c' with rfl|j
        . exact absurd t' h3
        . exact⟨g',j,t'⟩
      have y:=ih (qa n b g) h4 (by simp[qa];omega) (by simp[qa];omega)
        (by obtain⟨cu,d⟩:=d;exact⟨cu,by simp only[qa];rw[q8 _ _ _ _ (by omega)];exact d⟩)
        (by obtain⟨cw,e⟩:=e;exact⟨cw,by simp only[qa];rw[q8 _ _ _ _ (by omega)];exact e⟩)
        v' x' (fun g' c' => h6 g' (hX _ c'))
      have h2:(qa n b g).2.length<=b.2.length+1:=by
        simp only[qa,kE]
        have:=y2 (qg g.op (n+b.2.length) (g.inputs.map fun i=>b.1.getD i (inl false))).1
        omega
      omega
inductive gV {α:Type} (inv : α->α) (meet join : α->α->α) (zero one goal : α):
  Nat->List (α×Nat)->Prop where
 | done (tg:Nat):gV inv meet join zero one goal 0 [(goal,tg)]
 | perm {s xs zs}:List.Perm xs zs ->
   gV inv meet join zero one goal s xs ->
   gV inv meet join zero one goal s zs
 | uNot {s a ta r} (save:Q):
   ta≠1->ta≠2->(ta=3->save=false) ->
   inv a≠zero->inv a≠one->inv a≠a->(∀x∈r,x.1≠inv a) ->
   gV inv meet join zero one goal s
    ((inv a,if ta=3 then 2 else 0)::qk save (a,0) r) ->
   gV inv meet join zero one goal (s+1) ((a,ta)::r)
 | bOr {s a ta b tb r} (ka kb:Q):
   ta≠2->tb≠2->(ta=1->ka=false)->(tb=1->kb=false) ->
   join a b≠zero->join a b≠one ->
   join a b≠a->join a b≠b->(∀x∈r,x.1≠join a b) ->
   gV inv meet join zero one goal s
    ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)) ->
   gV inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
 | bAnd {s a ta b tb r} (ka kb:Q):
   ta≠1->tb≠1->(ta≠0->ka=false)->(tb≠0->kb=false) ->
   meet a b≠zero->meet a b≠one ->
   meet a b≠a->meet a b≠b->(∀x∈r,x.1≠meet a b) ->
   gV inv meet join zero one goal s
    ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)) ->
   gV inv meet join zero one goal (s+1) ((a,ta)::(b,tb)::r)
lemma gV.toRun {α:Type} {inv : α->α}{meet join : α->α->α}{zero one c : α}{s:Nat}{d:List (α×Nat)}(h:gV inv meet join zero one c s d):Run inv meet join c s (d.map fst):=by
 induction h with
 | done _=>exact Run.done
 | perm g _ ih=>exact Run.perm (g.map fst) ih
 | @uNot s a ta r save _ _ _ _ _ _ _ _ ih =>
  have e:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fst)
    = (if true then inv a else a)::qk save a (r.map fst):=by
   cases save<;>simp[qk]
  rw[e] at ih;exact Run.one true save ih
 | @bOr s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fst)
    = (if false then meet a b else join a b)::qk ka a (qk kb b (r.map fst)):=by
   cases ka<;>cases kb<;>simp[qk]
  rw[e] at ih;exact Run.two false ka kb ih
 | @bAnd s a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fst)
    = (if true then meet a b else join a b)::qk ka a (qk kb b (r.map fst)):=by
   cases ka<;>cases kb<;>simp[qk]
  rw[e] at ih;exact Run.two true ka kb ih
lemma gV.len_le {α:Type} {inv : α->α}{meet join : α->α->α}{zero one c : α}{s:Nat}{b:List (α×Nat)}(h:gV inv meet join zero one c s b):b.length<=s+1:=by
 have:=oy h.toRun
 simpa using this
lemma gV.map {α β:Type} (e : α->β)(c:Injective e){inv : α->α}{meet join : α->α->α}{zero one i : α} {inv' : β->β} {meet' join' : β->β->β} {zero' one' i' : β} (h0:e zero=zero')(h1:e one=one')(hg:e i=i') (hi:∀a,e (inv a)=inv' (e a)) (d:∀a b,e (meet a b)=meet' (e a) (e b)) (g:∀a b,e (join a b)=join' (e a) (e b)) {s:Nat}{ws:List (α×Nat)}(h:gV inv meet join zero one i s ws):gV inv' meet' join' zero' one' i' s (ws.map fun p=>(e p.1,p.2)):=by
 induction h with
 | done tg=>rw[<- hg];exact gV.done tg
 | perm hp _ ih=>exact gV.perm (hp.map _) ih
 | @uNot s a ta r save j t u v z h2 h3 _ ih =>
  have e1:(((inv a,if ta=3 then 2 else 0)::qk save (a,0) r).map fun p=>(e p.1,p.2))
     = (inv' (e a),if ta=3 then 2 else 0)::qk save (e a,0) (r.map fun p=>(e p.1,p.2)):=by
    cases save<;>simp[qk,hi]
  rw[e1] at ih;refine gV.uNot save j t u ?_ ?_ ?_ ?_ ih
  . rw[<- hi,<- h0];exact fun h=>v (c h)
  . rw[<- hi,<- h1];exact fun h=>z (c h)
  . rw[<- hi];exact fun h=>h2 (c h)
  . intro x hx;obtain⟨y,hy,rfl⟩:=mM.1 hx;rw[<- hi];exact fun h=>h3 y hy (c h)
 | @bOr s a ta b tb r ka kb j t u h4 v z h2 h5 h3 _ ih =>
  have e1:(((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fun p=>(e p.1,p.2))
     = (join' (e a) (e b),0)::qk ka (e a,if ta=3 then 1 else 0) (qk kb (e b,if tb=3 then 1 else 0) (r.map fun p=>(e p.1,p.2))):=by
    cases ka<;>cases kb<;>simp[qk,g]
  rw[e1] at ih;refine gV.bOr ka kb j t u h4 ?_ ?_ ?_ ?_ ?_ ih
  . rw[<- g,<- h0];exact fun h=>v (c h)
  . rw[<- g,<- h1];exact fun h=>z (c h)
  . rw[<- g];exact fun h=>h2 (c h)
  . rw[<- g];exact fun h=>h5 (c h)
  . intro x hx;obtain⟨y,hy,rfl⟩:=mM.1 hx;rw[<- g];exact fun h=>h3 y hy (c h)
 | @bAnd s a ta b tb r ka kb j t u h4 v z h2 h5 h3 _ ih =>
  have e1:(((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fun p=>(e p.1,p.2))
     = (meet' (e a) (e b),if ta=3\/tb=3 then 1 else 0)::qk ka (e a,0) (qk kb (e b,0) (r.map fun p=>(e p.1,p.2))):=by
    cases ka<;>cases kb<;>simp[qk,d]
  rw[e1] at ih;refine gV.bAnd ka kb j t u h4 ?_ ?_ ?_ ?_ ?_ ih
  . rw[<- d,<- h0];exact fun h=>v (c h)
  . rw[<- d,<- h1];exact fun h=>z (c h)
  . rw[<- d];exact fun h=>h2 (c h)
  . rw[<- d];exact fun h=>h5 (c h)
  . intro x hx;obtain⟨y,hy,rfl⟩:=mM.1 hx;rw[<- d];exact fun h=>h3 y hy (c h)
def v3 (n:Nat)(gs:U)(v:Fin n)(p:Nat):List o1×U:=
 u4 n (gs.take p) (wf n v,[])
lemma vb (n:Nat)(gs:U)(v:Fin n)(p:Nat)(b:p<=gs.length):(v3 n gs v p).1.length=n+p:=by
 unfold v3;rw[nh]
 simp[wf,pB,jR b]
lemma rb (n:Nat)(gs:U)(v:Fin n)(p:Nat)(g:G)(b:gs[p]?=some g):v3 n gs v (p+1)=qa n (v3 n gs v p) g:=by
 unfold v3;have c:p < gs.length:=(jJ.1 b).1;have d:gs[p]=g:=(jJ.1 b).2;rw[List.take_succ_eq_append_getElem c,d,jz,k4]
 rfl
lemma zj (n:Nat)(gs:U)(v:Fin n)(p:Nat):u4 n (gs.drop p) (v3 n gs v p)=u4 n gs (wf n v,[]):=by unfold v3;rw[<- jz,List.take_append_drop]
def yf (n:Nat)(gs:U)(f:Z n)(p a tg:Nat):Prop:=
 match tg with
 | 0=>True
 | 1 => ∃v:Fin n,
  (∃x y,f (update x v false)≠f (update y v false)) /\
  (v3 n gs v p).1.getD a (inl false)=inl false /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+1
 | 2 => ∃v:Fin n,
  (∃x y,f (update x v false)≠f (update y v false)) /\
  (v3 n gs v p).1.getD a (inl false)=inl true /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+1
 | 3 => ∃v:Fin n,
  (∃x y,f (update x v false)≠f (update y v false)) /\
  (v3 n gs v p).1.getD a (inl false)=inl false /\
  (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+2
 | _=>False
lemma q12 {n:Nat}{gs:U}{f:Z n}{p a tg:Nat}(h:yf n gs f p a tg):tg<=3:=by
 match tg with
 | 0 | 1 | 2 | 3=>omega
 | _+4=>exact False.elim h
lemma vv {n:Nat}{gs:U}{f:Z n}{p a tg:Nat}{g:G}(j:gs[p]?=some g)(ha:a < n+p)(h:yf n gs f p a tg):yf n gs f (p+1) a tg:=by
 have u:p < gs.length:=(jJ.1 j).1;have x:gs[p]=g:=(jJ.1 j).2;have y:gs.drop p=g::gs.drop (p+1):=by rw[List.drop_eq_getElem_cons u,x]
 have s:∀v c B,
    (v3 n gs v p).1.getD a (inl false)=inl c ->
    (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+B ->
    (v3 n gs v (p+1)).1.getD a (inl false)=inl c /\
    (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length <=
     (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
  intro v c B b d;have t:=rb n gs v p g j;have hfl:=vb n gs v p (by omega);constructor
  . rw[t];simp only[qa];rw[q8 _ _ _ _ (by omega)];exact b
  . have z:u4 n (gs.drop (p+1)) (v3 n gs v (p+1))=u4 n (gs.drop p) (v3 n gs v p):=(by rw[zj,zj]);have hlen2:(v3 n gs v (p+1)).2.length<=(v3 n gs v p).2.length+1:=by
     rw[t];simp only[qa,kE]
     have:=y2 (qg g.op (n+(v3 n gs v p).2.length) (g.inputs.map fun i=>(v3 n gs v p).1.getD i (inl false))).1
     omega
    have hdl:(gs.drop p).length=(gs.drop (p+1)).length+1:=(by rw[y];simp);rw[z];omega
 match tg with
 | 0=>trivial
 | 1=>obtain⟨v,e,b,d⟩:=h;exact⟨v,e,s v false 1 b d⟩
 | 2=>obtain⟨v,e,b,d⟩:=h;exact⟨v,e,s v true 1 b d⟩
 | 3=>obtain⟨v,e,b,d⟩:=h;exact⟨v,e,s v false 2 b d⟩
 | _+4=>exact False.elim h
lemma zr {n:Nat}{gs:U}{o p u:Nat}{f:Z n}{v:Fin n}{c:Q}(d:gY n f gs o)(j:p<=gs.length)(s:u∈u0 gs n o p) (t:∃x y,f (update x v false)≠f (update y v false)) (z:(v3 n gs v p).1.getD u (inl false)=inl c):∃g'∈gs.drop p,u∈g'.inputs:=by
 have⟨hlt,hl⟩:=(qw gs n o p u).1 s;rcases hl with rfl|⟨q,hq,g',b',h0,_⟩
 . exfalso;have hfl:=vb n gs v p j;have h1:(u4 n gs (wf n v,[])).1.getD u (inl false)=inl c:=by rw[<- zj n gs v p,wy n u _ _ _ (by omega)];exact z
   have e:∀x,tu n (ofFn x) (q3 gs (ofFn (update x v false))) (u4 n gs (wf n v,[])):=fun x=>j7 n _ (by simp) gs _ _ (fun g b=>(ja d.gP g b).1) (jq n v x)
   obtain⟨x,y,h2⟩:=t;apply h2
   have h:=((e x).2 u).2.trans (d.gQ _);have i:=((e y).2 u).2.trans (d.gQ _);rw[h1] at h i;exact h.symm.trans i
 . have hqlt:q < gs.length:=(jJ.1 b').1;have h3:gs[q]=g':=(jJ.1 b').2;refine⟨g',?_,h0⟩
   have:g'=(gs.drop p)[q - p]'(by simp;omega):=by rw[List.getElem_drop];simp[show p+(q - p)=q by omega,h3]
   rw[this]
   exact List.getElem_mem _
lemma q21 {n:Nat}{gs:U}{o p j:Nat}{f:Z n}(v:gY n f gs o)(hp:p < gs.length) (i:∀x,e5 gs n (n+p) x=!(e5 gs n j x)):∀g'∈gs.drop (p+1),¬(j∈g'.inputs/\(n+p)∈g'.inputs):=by
 intro g' hg' ⟨d,h⟩;obtain⟨r,hr,rfl⟩:=List.getElem_of_mem hg';have y:p+1+r < gs.length:=by simp at hr;omega
 have h5:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop;rw[h5] at d h;set q:=p+1+r with hq
 have h2:gs[q]?=some gs[q]:=jK y;have h3:=v.gP q gs[q] h2;have h4:=dn n gs q gs[q] h2 (j2 h3);have s:j≠n+p:=by intro e;have z:=i (fun _=>false);rw[e] at z;cases hv:e5 gs n (n+p) (fun _=>false)<;>rw[hv] at z<;>cases z
 rcases h3 with ⟨_,a,_,t⟩|⟨u,a,b,_,_,t⟩
 . rw[t] at d h;simp at d h;exact s (d.trans h.symm)
 . rw[t] at d h;simp at d h;rcases u with u|u
   . apply v.gS q y false
     funext x;rw[h4 x,u,t];simp only[kB,mS,GateOp.eval];rcases d with rfl|rfl<;>rcases h with c|c
     . exact absurd c.symm s
     . rw[<- c,i x];cases e5 gs n j x<;>rfl
     . rw[<- c,i x];cases e5 gs n j x<;>rfl
     . exact absurd c.symm s
   . apply v.gS q y true
     funext x;rw[h4 x,u,t];simp only[kB,mS,GateOp.eval];rcases d with rfl|rfl<;>rcases h with c|c
     . exact absurd c.symm s
     . rw[<- c,i x];cases e5 gs n j x<;>rfl
     . rw[<- c,i x];cases e5 gs n j x<;>rfl
     . exact absurd c.symm s
lemma q22 {n:Nat}{gs:U}{o p j k:Nat}{f:Z n}(u:gY n f gs o)(hp:p < gs.length)(hjlt:j < n+p) (s:∀x,e5 gs n (n+p) x=(e5 gs n j x&&e5 gs n k x)):∀g'∈gs.drop (p+1),¬(j∈g'.inputs/\(n+p)∈g'.inputs):=by
 intro g' hg' ⟨d,e⟩;obtain⟨r,hr,rfl⟩:=List.getElem_of_mem hg';have v:p+1+r < gs.length:=by simp at hr;omega
 have h2:(gs.drop (p+1))[r]=gs[p+1+r]:=List.getElem_drop;rw[h2] at d e;set q:=p+1+r with hq
 have y:gs[q]?=some gs[q]:=jK v;have z:=u.gP q gs[q] y;have h0:=dn n gs q gs[q] y (j2 z);have t:j≠n+p:=by omega
 rcases z with ⟨_,a,_,h⟩|⟨i,a,b,_,_,h⟩
 . rw[h] at d e;simp at d e;omega
 . rw[h] at d e;simp at d e;rcases i with i|i
   . apply u.gT q v (n+p) (by omega)
     funext x;rw[h0 x,i,h];simp only[kB,mS,GateOp.eval];rcases d with rfl|rfl<;>rcases e with c|c
     . exact absurd c.symm t
     . rw[<- c,s x];cases e5 gs n j x<;>cases e5 gs n k x<;>rfl
     . rw[<- c,s x];cases e5 gs n j x<;>cases e5 gs n k x<;>rfl
     . exact absurd c.symm t
   . apply u.gT q v j (by omega)
     funext x;rw[h0 x,i,h];simp only[kB,mS,GateOp.eval];rcases d with rfl|rfl<;>rcases e with c|c
     . exact absurd c.symm t
     . rw[<- c,s x];cases e5 gs n j x<;>cases e5 gs n k x<;>rfl
     . rw[<- c,s x];cases e5 gs n j x<;>cases e5 gs n k x<;>rfl
     . exact absurd c.symm t
lemma it {n:Nat}{gs:U}(hcl:yq n gs)(p:Nat):∀g∈gs.drop p,mc g:=fun g hg=>ja hcl g (List.mem_of_mem_drop hg)
open Classical in
lemma kc (n:Nat)(f:Z n)(gs:U)(o:Nat)(hm:gY n f gs o):∀d p,p+d=gs.length->∀tg:Nat->Nat,(∀a∈u0 gs n o p,yf n gs f p a (tg a))->gV (hC (n:=n)) hE hG (fun _=>false) (fun _=>true) f d ((u0 gs n o p).map fun a=>(e5 gs n a,tg a)):=by
 intro d;induction d with
 | zero =>
  intro p hp tg _;have aP:[o].Perm (u0 gs n o p):=by
   refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (vy _ _ _ _)).2 ?_
   intro a;rw[qw,List.mem_singleton]
   constructor
   . rintro rfl;exact⟨by have:=hm.ho;omega,Or.inl rfl⟩
   . rintro ⟨_,h|⟨q,hq,g',hg',_,_⟩⟩
     . exact h
     . have:=(jJ.1 hg').1;omega
  have hf:e5 gs n o=f:=funext hm.gQ;have t:([(f,tg o)]).Perm ((u0 gs n o p).map fun a=>(e5 gs n a,tg a)):=(by rw[<- hf];exact aP.map (fun a=>(e5 gs n a,tg a)));exact gV.perm t (gV.done (tg o))
 | succ d ih =>
  intro p hp tg h6;have b0:p < gs.length:=by omega
  obtain⟨g,hg⟩:∃g,gs[p]?=some g:=⟨gs[p],jK b0⟩;have hr:wn n gs o (n+p):=hm.gR p b0;have b1:=pb n gs o hm.gP p g hg hr;have t1:∀a∈g.inputs,a∈u0 gs n o p:=fun a ha =>
   (qw _ _ _ _ _).2 ⟨j2 (hm.gP p g hg) a ha,Or.inr ⟨p,le_rfl,g,hg,ha,hr⟩⟩
  have b3:∀a∈u0 gs n o p,a≠n+p:=fun a ha =>
   Nat.ne_of_lt ((qw _ _ _ _ _).1 ha).1
  have j1:=dn n gs p g hg (j2 (hm.gP p g hg));have e2:=vy gs n o p;have v2:gs.drop p=g::gs.drop (p+1):=(by rw[List.drop_eq_getElem_cons b0];have aQ:gs[p]=g:=(jJ.1 hg).2;rw[aQ]);have w0:mc g:=us (hm.gP p g hg);have hb:=it hm.gP (p+1);have aA:e5 gs n (n+p)≠fun _=>false:=hm.gS p b0 false
  have aB:e5 gs n (n+p)≠fun _=>true:=hm.gS p b0 true
  have c2:∀a∈u0 gs n o p,e5 gs n a≠e5 gs n (n+p):=fun a ha e =>
   hm.gT p b0 a ((qw _ _ _ _ _).1 ha).1 e.symm
  rcases hm.gP p g hg with ⟨x2,j,hj,h5⟩|⟨x2,j,k,hj,hk,h5⟩
  .
   have h7:j∈u0 gs n o p:=t1 j (by simp[h5]);have h8:e5 gs n (n+p)=hC (e5 gs n j):=(by funext x;rw[j1 x,x2,h5];simp[GateOp.eval]);have m2:∀v c B,
       (∃x y,f (update x v false)≠f (update y v false)) ->
       (v3 n gs v p).1.getD j (inl false)=inl c ->
       (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+B ->
       2<=B /\
       (v3 n gs v (p+1)).1.getD (n+p) (inl false)=inl (!c) /\
       (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
         (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
       (a6 n gs o (p+1) j->3<=B):=by
     intro v c B i s z;have a1:=rb n gs v p g hg;have ht:=vb n gs v p (by omega);have aJ:=vb n gs v (p+1) (by omega);have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by rw[a1];exact vs n _ g w0 j (by simp[h5]) c s
     have he:(v3 n gs v (p+1)).1.getD (n+p) (inl false)=inl (!c):=by
       rw[a1];simp only[qa];rw[z2 _ _ _ _ ht,x2,h5]
       simp only[kB,mS,s,qg,wr]
     have hv:u4 n (gs.drop (p+1)) (v3 n gs v (p+1))=u4 n (gs.drop p) (v3 n gs v p):=(by rw[zj,zj]);have aK:(gs.drop p).length=(gs.drop (p+1)).length+1:=(by rw[v2];simp);have hn:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
         (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
       rw[hv,h0];omega
     have hy:n+p∈u0 gs n o (p+1):=(b1 (n+p)).2 (Or.inl rfl);have hc:=zr hm (by omega) hy i he;have m3:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hb
       (by omega) ⟨!c,he⟩ hc
     refine⟨by omega,he,hn,?_⟩
     intro c3;have aS:j∈u0 gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,c3⟩;have aL:(v3 n gs v (p+1)).1.getD j (inl false)=inl c:=by rw[a1];simp only[qa];rw[q8 _ _ _ _ (by omega)];exact s
     have aT:=zr hm (by omega) aS i aL;have aC:=q21 hm b0 (fun x=>congrFun h8 x);have aU:=k3 n j (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
       hb (by omega) (by omega) ⟨c,aL⟩ ⟨!c,he⟩ aT hc aC
     omega
   have aV:tg j≠1:=by
     intro t;have b:=h6 j h7;rw[t] at b;obtain⟨v,i,s,z⟩:=b
     have:=(m2 v false 1 i s z).1;omega
   have aW:tg j≠2:=by
     intro h2;have b:=h6 j h7;rw[h2] at b;obtain⟨v,i,s,z⟩:=b
     have:=(m2 v true 1 i s z).1;omega
   have aX:tg j=3->decide (a6 n gs o (p+1) j)=false:=by
     intro h3;simp only[decide_eq_false_iff_not];intro c3;have b:=h6 j h7;rw[h3] at b;obtain⟨v,i,s,z⟩:=b
     have:=(m2 v false 2 i s z).2.2.2 c3;omega
   set tg' : Nat->Nat:=fun a =>
     if a=n+p then (if tg j=3 then 2 else 0)
     else if a=j then 0
     else tg a
   have h6':∀a∈u0 gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
     intro a ha;simp only[tg'];by_cases a2:a=n+p
     . subst a2;simp only[↓reduceIte];by_cases h3:tg j=3
       . simp only[h3,↓reduceIte];have b:=h6 j h7;rw[h3] at b;obtain⟨v,i,s,z⟩:=b;obtain⟨_,he,hn,_⟩:=m2 v false 2 i s z;exact⟨v,i,he,by omega⟩
       . simp only[h3,↓reduceIte];trivial
     . simp only[a2,↓reduceIte];by_cases h9:a=j
       . simp only[h9,↓reduceIte];trivial
       . simp only[h9,↓reduceIte];have d1:a∈u0 gs n o p:=by
           rcases (b1 a).1 ha with rfl|⟨t,_⟩
           . exact absurd rfl a2
           . exact t
         exact vv hg ((qw _ _ _ _ _).1 d1).1 (h6 a d1)
   have IH:=ih (p+1) (by omega) tg' h6';have p0:(u0 gs n o p).Perm (j::(u0 gs n o p).erase j):=List.perm_cons_erase h7;have p1:((u0 gs n o p).erase j).Nodup:=e2.erase j;have r2:(u0 gs n o (p+1)).Perm
       ((n+p)::qk (decide (a6 n gs o (p+1) j)) j ((u0 gs n o p).erase j)):=by
     refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
     . refine List.nodup_cons.2 ⟨?_,fq _ _ _ p1 (by simp[e2.mem_erase_iff])⟩
       rw[wa];rintro (⟨_,h⟩|h)
       . exact b3 j h7 h.symm
       . exact b3 _ (List.mem_of_mem_erase h) rfl
     . intro a;rw[b1 a,kC,wa,e2.mem_erase_iff,h5,List.mem_singleton]
       simp only[decide_eq_true_eq];constructor
       . rintro (h|⟨t,h2⟩)
         . exact Or.inl h
         . by_cases h9:a=j
           . exact Or.inr (Or.inl ⟨h9 ▸ h2 h9,h9⟩)
           . exact Or.inr (Or.inr ⟨h9,t⟩)
       . rintro (h|⟨t,rfl⟩|⟨t,h2⟩)
         . exact Or.inl h
         . exact Or.inr ⟨h7,fun _=>t⟩
         . exact Or.inr ⟨h2,fun h=>absurd h t⟩
   have hz:((u0 gs n o p).erase j).map (fun a=>(e5 gs n a,tg' a)) =
       ((u0 gs n o p).erase j).map (fun a=>(e5 gs n a,tg a)):=by
     apply jH
     intro a ha;have t:a≠j:=(e2.mem_erase_iff.1 ha).1;have h2:a≠n+p:=b3 a (List.mem_of_mem_erase ha);simp[tg',t,h2]
   have xi:(qk (decide (a6 n gs o (p+1) j)) j ((u0 gs n o p).erase j)).map (fun a=>(e5 gs n a,tg' a)) =
       qk (decide (a6 n gs o (p+1) j)) (e5 gs n j,0) (((u0 gs n o p).erase j).map fun a=>(e5 gs n a,tg a)):=by
     rw[wd,hz]
     have xs:j≠n+p:=(by omega);simp[tg',xs]
   have IH':=gV.perm (r2.map fun a=>(e5 gs n a,tg' a)) IH;rw[kB,xi,h8] at IH';have f2:tg' (n+p)=(if tg j=3 then 2 else 0):=(by simp[tg']);rw[f2] at IH';refine gV.perm (p0.map fun a=>(e5 gs n a,tg a)).symm ?_
   refine gV.uNot (decide (a6 n gs o (p+1) j)) aV aW aX
     (h8 ▸ aA) (h8 ▸ aB) (fun e=>c2 j h7 (h8 ▸ e.symm)) ?_ IH'
   intro x hx;obtain⟨a,ha,rfl⟩:=mM.1 hx;exact h8 ▸ c2 a (List.mem_of_mem_erase ha)
  .
   have aD:j≠k:=by
     intro e;subst e;apply hm.gT p b0 j hj
     funext x;rw[j1 x,h5]
     rcases x2 with x2|x2<;>rw[x2]<;>simp[GateOp.eval]
   have h7:=t1 j (by simp[h5]);have x3:=t1 k (by simp[h5]);have aY:k∈(u0 gs n o p).erase j:=(e2.mem_erase_iff).2 ⟨fun e=>aD e.symm,x3⟩;have p1:((u0 gs n o p).erase j).Nodup:=e2.erase j;have aZ:(((u0 gs n o p).erase j).erase k).Nodup:=p1.erase k;have p0:(u0 gs n o p).Perm (j::k::((u0 gs n o p).erase j).erase k):=(List.perm_cons_erase h7).trans ((List.perm_cons_erase aY).cons j);have d2:∀a,a∈((u0 gs n o p).erase j).erase k↔a≠k/\a≠j/\a∈u0 gs n o p:=(by intro a;rw[p1.mem_erase_iff,e2.mem_erase_iff]);have r2:(u0 gs n o (p+1)).Perm
       ((n+p)::qk (decide (a6 n gs o (p+1) j)) j (qk (decide (a6 n gs o (p+1) k)) k (((u0 gs n o p).erase j).erase k))):=by
     refine (List.perm_ext_iff_of_nodup (vy _ _ _ _) ?_).2 ?_
     . refine List.nodup_cons.2 ⟨?_,fq _ _ _ (fq _ _ _ aZ ?_) ?_⟩
       . rw[wa,wa]
         rintro (⟨_,h⟩|⟨_,h⟩|h)
         . exact b3 j h7 h.symm
         . exact b3 k x3 h.symm
         . exact b3 _ ((d2 _).1 h).2.2 rfl
       . rw[d2];simp
       . rw[wa,d2]
         rintro (⟨_,h⟩|h)
         . exact aD h
         . exact h.2.1 rfl
     . intro a;rw[b1 a,kC,wa,wa,d2 a]
       simp only[decide_eq_true_eq,h5,kC,jC,or_false];constructor
       . rintro (h|⟨t,h2⟩)
         . exact Or.inl h
         . by_cases h9:a=j
           . exact Or.inr (Or.inl ⟨h9 ▸ h2 (Or.inl h9),h9⟩)
           . by_cases hd:a=k
             . exact Or.inr (Or.inr (Or.inl ⟨hd ▸ h2 (Or.inr hd),hd⟩))
             . exact Or.inr (Or.inr (Or.inr ⟨hd,h9,t⟩))
       . rintro (h|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,h2,h3⟩)
         . exact Or.inl h
         . exact Or.inr ⟨h7,fun _=>t⟩
         . exact Or.inr ⟨x3,fun _=>t⟩
         . exact Or.inr ⟨h3,fun h=>by rcases h with h|h<;>contradiction⟩
   rcases x2 with x2|x2
   .
     have h8:e5 gs n (n+p)=hE (e5 gs n j) (e5 gs n k):=(by funext x;rw[j1 x,x2,h5];simp[GateOp.eval]);have e0:∀(u w_other:Nat) (hu:u∈g.inputs) (r3:u < n+p)
         (hval_u:∀x,e5 gs n (n+p) x=(e5 gs n u x&&e5 gs n w_other x))
         (v:Fin n) (c:Q) (B:Nat),
         (∃x y,f (update x v false)≠f (update y v false)) ->
         (v3 n gs v p).1.getD u (inl false)=inl c ->
         (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+B ->
         (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
         (c=false->2<=B/\(v3 n gs v (p+1)).1.getD (n+p) (inl false)=inl false/\(a6 n gs o (p+1) u->3<=B)) /\
         (c=true->a6 n gs o (p+1) u->2<=B):=by
       intro u wo hu r3 bA v c B i s z;have a1:=rb n gs v p g hg;have ht:=vb n gs v p (by omega);have aJ:=vb n gs v (p+1) (by omega);have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by rw[a1];exact vs n _ g w0 u hu c s
       have hv:u4 n (gs.drop (p+1)) (v3 n gs v (p+1))=u4 n (gs.drop p) (v3 n gs v p):=(by rw[zj,zj]);have aK:(gs.drop p).length=(gs.drop (p+1)).length+1:=(by rw[v2];simp);have hn:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
         rw[hv,h0];omega
       have e1:(v3 n gs v (p+1)).1.getD u (inl false)=inl c:=(by rw[a1];simp only[qa];rw[q8 _ _ _ _ (by omega)];exact s);refine⟨hn,?_,?_⟩
       . intro aE;subst aE;have r4:(v3 n gs v (p+1)).1.getD (n+p) (inl false)=inl false:=by
           rw[a1];simp only[qa];rw[z2 _ _ _ _ ht,x2,h5]
           rw[h5] at hu;simp only[kC,jC,or_false] at hu;rcases hu with rfl|rfl
           . simp only[kB,mS,s,qg];cases (v3 n gs v p).1.getD k (inl false)<;>simp[ko]
           . simp only[kB,mS,s,qg];cases (v3 n gs v p).1.getD j (inl false)<;>simp[ko]
         have hy:n+p∈u0 gs n o (p+1):=(b1 (n+p)).2 (Or.inl rfl);have hc:=zr hm (by omega) hy i r4;have m3:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hb
           (by omega) ⟨false,r4⟩ hc
         refine⟨by omega,r4,?_⟩
         intro g0;have g1:u∈u0 gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,g0⟩;have g2:=zr hm (by omega) g1 i e1;have aC:=q22 hm b0 r3 bA;have aU:=k3 n u (n+p) (gs.drop (p+1)) (v3 n gs v (p+1))
           hb (by omega) (by omega) ⟨false,e1⟩ ⟨false,r4⟩ g2 hc aC
         omega
       . intro aF g0;subst aF;have g1:u∈u0 gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,g0⟩;have g2:=zr hm (by omega) g1 i e1;have m3:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hb
           (by omega) ⟨true,e1⟩ g2
         omega
     have g3:∀x,e5 gs n (n+p) x=(e5 gs n j x&&e5 gs n k x):=fun x=>congrFun h8 x
     have r5:∀x,e5 gs n (n+p) x=(e5 gs n k x&&e5 gs n j x):=fun x=>by
       rw[g3 x,Bool.and_comm]
     have s2:tg j≠1:=by
       intro t;have b:=h6 j h7;rw[t] at b;obtain⟨v,i,s,z⟩:=b
       have:=(e0 j k (by simp[h5]) hj g3 v false 1 i s z).2.1 rfl
       omega
     have s6:tg k≠1:=by
       intro t;have b:=h6 k x3;rw[t] at b;obtain⟨v,i,s,z⟩:=b
       have:=(e0 k j (by simp[h5]) hk r5 v false 1 i s z).2.1 rfl
       omega
     have bB:tg j=1\/tg j=2\/tg j=3->decide (a6 n gs o (p+1) j)=false:=by
       intro aG;simp only[decide_eq_false_iff_not];intro c3;rcases aG with t|h2|h3
       . exact s2 t
       . have b:=h6 j h7;rw[h2] at b;obtain⟨v,i,s,z⟩:=b
         have:=(e0 j k (by simp[h5]) hj g3 v true 1 i s z).2.2 rfl c3;omega
       . have b:=h6 j h7;rw[h3] at b;obtain⟨v,i,s,z⟩:=b
         have:=((e0 j k (by simp[h5]) hj g3 v false 2 i s z).2.1 rfl).2.2 c3;omega
     have bC:tg k=1\/tg k=2\/tg k=3->decide (a6 n gs o (p+1) k)=false:=by
       intro aG;simp only[decide_eq_false_iff_not];intro t0;rcases aG with t|h2|h3
       . exact s6 t
       . have b:=h6 k x3;rw[h2] at b;obtain⟨v,i,s,z⟩:=b
         have:=(e0 k j (by simp[h5]) hk r5 v true 1 i s z).2.2 rfl t0;omega
       . have b:=h6 k x3;rw[h3] at b;obtain⟨v,i,s,z⟩:=b
         have:=((e0 k j (by simp[h5]) hk r5 v false 2 i s z).2.1 rfl).2.2 t0;omega
     set tg' : Nat->Nat:=fun a =>
       if a=n+p then (if tg j=3\/tg k=3 then 1 else 0)
       else if a=j\/a=k then 0
       else tg a
     have h6':∀a∈u0 gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
       intro a ha;simp only[tg'];by_cases a2:a=n+p
       . subst a2;simp only[↓reduceIte];by_cases h3:tg j=3\/tg k=3
         . simp only[h3,↓reduceIte];rcases h3 with g4|j0
           . have b:=h6 j h7;rw[g4] at b;obtain⟨v,i,s,z⟩:=b;have hh:=e0 j k (by simp[h5]) hj g3 v false 2 i s z;exact⟨v,i,(hh.2.1 rfl).2.1,by omega⟩
           . have b:=h6 k x3;rw[j0] at b;obtain⟨v,i,s,z⟩:=b;have hh:=e0 k j (by simp[h5]) hk r5 v false 2 i s z;exact⟨v,i,(hh.2.1 rfl).2.1,by omega⟩
         . simp only[h3,↓reduceIte];trivial
       . simp only[a2,↓reduceIte];by_cases aM:a=j\/a=k
         . simp only[aM,↓reduceIte];trivial
         . simp only[aM,↓reduceIte];have d1:a∈u0 gs n o p:=by
             rcases (b1 a).1 ha with rfl|⟨t,_⟩
             . exact absurd rfl a2
             . exact t
           exact vv hg ((qw _ _ _ _ _).1 d1).1 (h6 a d1)
     have IH:=ih (p+1) (by omega) tg' h6';have hz:(((u0 gs n o p).erase j).erase k).map (fun a=>(e5 gs n a,tg' a)) =
         (((u0 gs n o p).erase j).erase k).map (fun a=>(e5 gs n a,tg a)):=by
       apply jH
       intro a ha;have⟨t,h2,h3⟩:=(d2 a).1 ha;have h4:a≠n+p:=b3 a h3;simp[tg',t,h2,h4]
     have xi:(qk (decide (a6 n gs o (p+1) j)) j (qk (decide (a6 n gs o (p+1) k)) k (((u0 gs n o p).erase j).erase k))).map
           (fun a=>(e5 gs n a,tg' a)) =
         qk (decide (a6 n gs o (p+1) j)) (e5 gs n j,0)
           (qk (decide (a6 n gs o (p+1) k)) (e5 gs n k,0) ((((u0 gs n o p).erase j).erase k).map fun a=>(e5 gs n a,tg a))):=by
       rw[wd,wd,hz]
       have xs:j≠n+p:=(by omega);have aH:k≠n+p:=(by omega);simp[tg',xs,aH]
     have IH':=gV.perm (r2.map fun a=>(e5 gs n a,tg' a)) IH;rw[kB,xi,h8] at IH';have f2:tg' (n+p)=(if tg j=3\/tg k=3 then 1 else 0):=(by simp[tg']);rw[f2] at IH';have hjle3:=q12 (h6 j h7);have hkle3:=q12 (h6 k x3);refine gV.perm (p0.map fun a=>(e5 gs n a,tg a)).symm ?_
     refine gV.bAnd (decide (a6 n gs o (p+1) j)) (decide (a6 n gs o (p+1) k))
       s2 s6 (fun h=>bB (by omega)) (fun h=>bC (by omega))
       (h8 ▸ aA) (h8 ▸ aB)
       (fun e=>c2 j h7 (h8 ▸ e.symm)) (fun e=>c2 k x3 (h8 ▸ e.symm)) ?_ IH'
     intro x hx;obtain⟨a,ha,rfl⟩:=mM.1 hx;exact h8 ▸ c2 a ((d2 a).1 ha).2.2
   .
     have h8:e5 gs n (n+p)=hG (e5 gs n j) (e5 gs n k):=(by funext x;rw[j1 x,x2,h5];simp[GateOp.eval]);have hs:∀(u:Nat) (hu:u∈g.inputs) (r3:u < n+p)
         (v:Fin n) (c:Q) (B:Nat),
         (∃x y,f (update x v false)≠f (update y v false)) ->
         (v3 n gs v p).1.getD u (inl false)=inl c ->
         (v3 n gs v p).2.length+(gs.drop p).length<=(u4 n (gs.drop p) (v3 n gs v p)).2.length+B ->
         (v3 n gs v (p+1)).1.getD u (inl false)=inl c /\
         (v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B /\
         (c=true->2<=B) /\
         (c=false->a6 n gs o (p+1) u->2<=B):=by
       intro u hu r3 v c B i s z;have a1:=rb n gs v p g hg;have ht:=vb n gs v p (by omega);have aJ:=vb n gs v (p+1) (by omega);have h0:(v3 n gs v (p+1)).2.length=(v3 n gs v p).2.length:=by rw[a1];exact vs n _ g w0 u hu c s
       have hv:u4 n (gs.drop (p+1)) (v3 n gs v (p+1))=u4 n (gs.drop p) (v3 n gs v p):=(by rw[zj,zj]);have aK:(gs.drop p).length=(gs.drop (p+1)).length+1:=(by rw[v2];simp);have hn:(v3 n gs v (p+1)).2.length+(gs.drop (p+1)).length+1 <=
           (u4 n (gs.drop (p+1)) (v3 n gs v (p+1))).2.length+B:=by
         rw[hv,h0];omega
       have e1:(v3 n gs v (p+1)).1.getD u (inl false)=inl c:=(by rw[a1];simp only[qa];rw[q8 _ _ _ _ (by omega)];exact s);refine⟨e1,hn,?_,?_⟩
       . intro aF;subst aF;have aN:(v3 n gs v (p+1)).1.getD (n+p) (inl false)=inl true:=by
           rw[a1];simp only[qa];rw[z2 _ _ _ _ ht,x2,h5]
           rw[h5] at hu;simp only[kC,jC,or_false] at hu;rcases hu with rfl|rfl
           . simp only[kB,mS,s,qg];cases (v3 n gs v p).1.getD k (inl false)<;>simp[ji]
           . simp only[kB,mS,s,qg];cases (v3 n gs v p).1.getD j (inl false)<;>simp[ji]
         have hy:n+p∈u0 gs n o (p+1):=(b1 (n+p)).2 (Or.inl rfl);have hc:=zr hm (by omega) hy i aN;have m3:=zt n (n+p) (gs.drop (p+1)) (v3 n gs v (p+1)) hb
           (by omega) ⟨true,aN⟩ hc
         omega
       . intro aE g0;subst aE;have g1:u∈u0 gs n o (p+1):=(qw _ _ _ _ _).2 ⟨by omega,g0⟩;have g2:=zr hm (by omega) g1 i e1;have m3:=zt n u (gs.drop (p+1)) (v3 n gs v (p+1)) hb
           (by omega) ⟨false,e1⟩ g2
         omega
     have bD:tg j≠2:=by
       intro h2;have b:=h6 j h7;rw[h2] at b;obtain⟨v,i,s,z⟩:=b
       have:=(hs j (by simp[h5]) hj v true 1 i s z).2.2.1 rfl;omega
     have bE:tg k≠2:=by
       intro h2;have b:=h6 k x3;rw[h2] at b;obtain⟨v,i,s,z⟩:=b
       have:=(hs k (by simp[h5]) hk v true 1 i s z).2.2.1 rfl;omega
     have s2:tg j=1->decide (a6 n gs o (p+1) j)=false:=by
       intro t;simp only[decide_eq_false_iff_not];intro c3;have b:=h6 j h7;rw[t] at b;obtain⟨v,i,s,z⟩:=b
       have:=(hs j (by simp[h5]) hj v false 1 i s z).2.2.2 rfl c3;omega
     have s6:tg k=1->decide (a6 n gs o (p+1) k)=false:=by
       intro t;simp only[decide_eq_false_iff_not];intro t0;have b:=h6 k x3;rw[t] at b;obtain⟨v,i,s,z⟩:=b
       have:=(hs k (by simp[h5]) hk v false 1 i s z).2.2.2 rfl t0;omega
     set tg' : Nat->Nat:=fun a =>
       if a=n+p then 0
       else if a=j then (if tg j=3 then 1 else 0)
       else if a=k then (if tg k=3 then 1 else 0)
       else tg a
     have h6':∀a∈u0 gs n o (p+1),yf n gs f (p+1) a (tg' a):=by
       intro a ha;simp only[tg'];by_cases a2:a=n+p
       . simp[a2,yf]
       . simp only[a2,↓reduceIte];by_cases h9:a=j
         . rw[h9];simp only[↓reduceIte];by_cases g4:tg j=3
           . simp only[g4,↓reduceIte];have b:=h6 j h7;rw[g4] at b;obtain⟨v,i,s,z⟩:=b;have hh:=hs j (by simp[h5]) hj v false 2 i s z;exact⟨v,i,hh.1,by omega⟩
           . simp only[g4,↓reduceIte];trivial
         . simp only[h9,↓reduceIte];by_cases hd:a=k
           . rw[hd];simp only[↓reduceIte];by_cases j0:tg k=3
             . simp only[j0,↓reduceIte];have b:=h6 k x3;rw[j0] at b;obtain⟨v,i,s,z⟩:=b;have hh:=hs k (by simp[h5]) hk v false 2 i s z;exact⟨v,i,hh.1,by omega⟩
             . simp only[j0,↓reduceIte];trivial
           . simp only[hd,↓reduceIte];have d1:a∈u0 gs n o p:=by
               rcases (b1 a).1 ha with rfl|⟨t,_⟩
               . exact absurd rfl a2
               . exact t
             exact vv hg ((qw _ _ _ _ _).1 d1).1 (h6 a d1)
     have IH:=ih (p+1) (by omega) tg' h6';have hz:(((u0 gs n o p).erase j).erase k).map (fun a=>(e5 gs n a,tg' a)) =
         (((u0 gs n o p).erase j).erase k).map (fun a=>(e5 gs n a,tg a)):=by
       apply jH
       intro a ha;have⟨t,h2,h3⟩:=(d2 a).1 ha;have h4:a≠n+p:=b3 a h3;simp[tg',t,h2,h4]
     have xi:(qk (decide (a6 n gs o (p+1) j)) j (qk (decide (a6 n gs o (p+1) k)) k (((u0 gs n o p).erase j).erase k))).map
           (fun a=>(e5 gs n a,tg' a)) =
         qk (decide (a6 n gs o (p+1) j)) (e5 gs n j,if tg j=3 then 1 else 0)
           (qk (decide (a6 n gs o (p+1) k)) (e5 gs n k,if tg k=3 then 1 else 0) ((((u0 gs n o p).erase j).erase k).map fun a=>(e5 gs n a,tg a))):=by
       rw[wd,wd,hz]
       have xs:j≠n+p:=(by omega);have aH:k≠n+p:=(by omega);have bF:k≠j:=fun e=>aD e.symm
       simp[tg',xs,aH,bF]
     have IH':=gV.perm (r2.map fun a=>(e5 gs n a,tg' a)) IH;rw[kB,xi,h8] at IH';have f2:tg' (n+p)=0:=(by simp[tg']);rw[f2] at IH';refine gV.perm (p0.map fun a=>(e5 gs n a,tg a)).symm ?_
     refine gV.bOr (decide (a6 n gs o (p+1) j)) (decide (a6 n gs o (p+1) k))
       bD bE s2 s6
       (h8 ▸ aA) (h8 ▸ aB)
       (fun e=>c2 j h7 (h8 ▸ e.symm)) (fun e=>c2 k x3 (h8 ▸ e.symm)) ?_ IH'
     intro x hx;obtain⟨a,ha,rfl⟩:=mM.1 hx;exact h8 ▸ c2 a ((d2 a).1 ha).2.2
lemma rh {n:Nat}{gs:U}{o:Nat}{f:Z n}(hev:∀x,e5 gs n o x=f x)(v:Fin n) (z:∃x:F n,f (update x v (!x v))≠f x):(v:Nat)∈u0 gs n o 0:=by
 rw[qw]
 refine⟨by omega,?_⟩
 by_contra j;have h0:¬wn n gs o (v:Nat):=by
  intro b;rcases q66 b with h1|⟨q,g,hg,h2,h3⟩
  . exact j (Or.inl h1)
  . exact j (Or.inr ⟨q,mJ q,g,hg,h2,h3⟩)
 obtain⟨x,s⟩:=z;apply s
 rw[<- hev,<- hev]
 have h4:∀(p:Nat),∀i < n+p,wn n gs o i ->
    (q3 (gs.take p) (ofFn (update x v (!x v)))).getD i false =
    (q3 (gs.take p) (ofFn x)).getD i false:=by
  intro p;induction p with
  | zero =>
    intro i hi b;simp only[List.take_zero,q3,List.foldl_nil];have c:i < n:=by omega
    have h5:(⟨i,c⟩:Fin n)≠v:=fun e=>h0 (by simpa[<- e] using b)
    simp[c,kV h5]
  | succ p ih =>
    intro i hi b;by_cases t:p < gs.length
    . have d:gs.take (p+1)=gs.take p++[gs[p]]:=List.take_succ_eq_append_getElem t;rw[d,zd,zd]
      have h6:(q3 (gs.take p) (ofFn (update x v (!x v)))).length=n+p:=(by rw[qu];simp[pB,jR (by omega:p<=gs.length)]);have h7:(q3 (gs.take p) (ofFn x)).length=n+p:=(by rw[qu];simp[pB,jR (by omega:p<=gs.length)]);by_cases h8:i=n+p
      . subst h8
        show (q3 (gs.take p) _++[_]).getD (n+p) false=(q3 (gs.take p) _++[_]).getD (n+p) false
        rw[z2 _ _ _ _ h6,z2 _ _ _ _ h7]
        congr 1
        apply jH
        intro a ha;have h9:wn n gs o a:=ph (jK t) b ha;by_cases x2:a < n+p
        . exact ih a x2 h9
        . rw[mQ _ _ (by omega),mQ _ _ (by omega)]
      . show (q3 (gs.take p) _++[_]).getD i false=(q3 (gs.take p) _++[_]).getD i false
        rw[q8 _ _ _ _ (by omega),q8 _ _ _ _ (by omega)]
        exact ih i (by omega) b
    . have d:gs.take (p+1)=gs.take p:=(by rw[List.take_of_length_le (by omega),List.take_of_length_le (by omega)]);rw[d]
      by_cases c:i < n+p
      . exact ih i c b
      . have hl1:(q3 (gs.take p) (ofFn (update x v (!x v)))).length=n+gs.length:=(by rw[qu,List.take_of_length_le (by omega)];simp);have hl2:(q3 (gs.take p) (ofFn x)).length=n+gs.length:=(by rw[qu,List.take_of_length_le (by omega)];simp);rw[mQ _ _ (by omega),mQ _ _ (by omega)]
 have x3:o < n+gs.length:=by
  by_contra hge;have u:∀y:F n,e5 gs n o y=false:=fun y =>
    mQ _ _ (by rw[qu];simp;omega)
  exact s (by rw[<- hev,<- hev,u,u])
 have h:=h4 gs.length o x3 (pe n gs o);rw[jQ] at h;exact h
open Classical in
lemma q88 {n:Nat}(f:Z n)(d:Nat)(c:Fin n->Nat)(h4:∃y y':F n,f y≠f y') (h5:∀v:Fin n,∃x:F n,f (update x v (!x v))≠f x) (h6:∀v:Fin n,c v=0\/(c v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->d - 1<=s')\/(c v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->d - 2<=s')) (s:Nat)(hs:s<=d)(hc:nV n f s):∃s',s'<=d/\gV (hC (n:=n)) hE hG (fun _=>false) (fun _=>true) f s' (ofFn fun i:Fin n=>((fun x:F n=>x i),c i)):=by
 obtain⟨gs,o,e,hlen⟩:=ng n f s h4 hc;have u:u0 gs n o 0=range n:=by
  have z:=(List.filter_sublist (l:=range (n+0)) (p:=fun a=>decide (a6 n gs o 0 a)));simp only[mH] at z;refine List.Sublist.eq_of_length z ?_
  have h7:(range n).Perm (u0 gs n o 0):=by
    refine (List.perm_ext_iff_of_nodup List.nodup_range (vy gs n o 0)).2 ?_
    intro a;rw[jF]
    constructor
    . intro b;exact rh e.gQ ⟨a,b⟩ (h5 ⟨a,b⟩)
    . intro b;exact by simpa using ((qw gs n o 0 a).1 b).1
  exact h7.length_eq.symm
 set tg:Nat->Nat:=fun a=>if h:a < n then c ⟨a,h⟩ else 0
 have h8:∀a∈u0 gs n o 0,yf n gs f 0 a (tg a):=by
  intro a b;rw[u,jF] at b;have h9:tg a=c ⟨a,b⟩:=by simp[tg,b]
  rw[h9]
  rcases h6 ⟨a,b⟩ with h0|⟨h1,g,j⟩|⟨h3,g,j⟩
  . rw[h0];trivial
  . rw[h1]
    have x2:=(wz n f gs o ⟨a,b⟩ (d - 1) e.gP e.gQ g j).2;refine⟨⟨a,b⟩,g,?_,?_⟩
    . simp[v3,u4,wf,b]
    . simp only[v3,List.take_zero,List.drop_zero,pC,zero_add];have t:u4 n [] (wf n ⟨a,b⟩,[])=(wf n ⟨a,b⟩,[]):=rfl;rw[t];simp only[pC,zero_add];omega
  . rw[h3]
    have x2:=(wz n f gs o ⟨a,b⟩ (d - 2) e.gP e.gQ g j).2;refine⟨⟨a,b⟩,g,?_,?_⟩
    . simp[v3,u4,wf,b]
    . simp only[v3,List.take_zero,List.drop_zero,pC,zero_add];have t:u4 n [] (wf n ⟨a,b⟩,[])=(wf n ⟨a,b⟩,[]):=rfl;rw[t];simp only[pC,zero_add];omega
 have x3:=kc n f gs o e gs.length 0 (by omega) tg h8;refine⟨gs.length,by omega,?_⟩
 have a1:(u0 gs n o 0).map (fun a=>(e5 gs n a,tg a)) =
    ofFn fun i:Fin n=>((fun x:F n=>x i),c i):=by
  rw[u]
  apply List.ext_getElem
  . simp
  . intro i h1 h2;have hi:i < n:=by simpa using h2
    simp only[List.getElem_map,List.getElem_range,List.getElem_ofFn];exact Prod.ext (vx gs n ⟨i,hi⟩) (by simp[tg,hi])
 rw[<- a1]
 exact x3
def zm {α:Type} (x:Nat)(f:Nat->α): α:=
 match x with
 | 0=>f 0
 | n+1=>f (Nat.succ n)
lemma v5 {α:Type} (x:Nat)(f:Nat->α):zm x f=f x:=by cases x<;>rfl
structure Cfg where
 k:Nat
 fE:Nat
 fF:Nat
 fH:Nat
 fJ:Nat
 fK:Nat
 fL:Nat
 fM:Nat
 m0:Nat
 fN:Nat
 fP:Nat
 m1:Nat
 fQ:Nat
 fR:Nat
 fS:Nat
def pa (b:Nat×Nat×Nat×Nat)(w:Nat):Nat:=
 let (d,m01,m10,mEq):=b
 lor (lor (land w mEq) (shiftRight (land w m01) d))
  (shiftLeft (land w m10) d)
def ym:V->Nat->Nat
 | [],w=>w
 | sw::rest,w=>ym rest (pa sw w)
def bn (sh:Nat):J->J
 | []=>[]
 | (w,tg)::rest=>zm (shiftRight w sh) fun v=>(v,tg)::bn sh rest
def wx (g:V):J->J
 | []=>[]
 | (w,tg)::rest=>zm (ym g w) fun v=>(v,tg)::wx g rest
def M128:Nat:=0x9e3779b97f4a7c15f39cc0605cedc835
def pj:Nat:=0x517cc1b727220a95b3650d1e9a87c3f1
def pk:Nat:=0xbf58476d1ce4e5b994d049bb133111eb
def pm:Nat:=0x2545f4914f6cdd1d6c62272e07bb0142
def pn (b w tg:Nat):Nat:=
 let s:=match tg with
  | 0=>b
  | 1=>xor b pj
  | 2=>xor b pk
  | _=>xor b pm
 zm (xor (xor w (shiftRight w 61)) s) fun x =>
 shiftRight (mul x (xor x M128)) 104
def ir (salt:Nat):Nat->J->Nat
 | acc,[]=>acc
 | acc,(w,tg)::rest=>zm (add acc (pn salt w tg)) fun acc' => ir salt acc' rest
def gz (salt:Nat)(ws:J):Nat:=land (ir salt 0 ws) 0xFFFFFF
def cj (T i:Nat):Nat:=land (shiftRight T (mul 24 i)) 0xFFFFFF
def au (T i:Nat):Nat:=land (shiftRight T (mul 32 i)) 0xFFFFFFFF
def av (T h:Nat):Nat->Nat->Nat->Nat
 | 0,lo,_=>lo
 | fuel+1,lo,hi =>
  if ble (add lo 2) hi then
   zm (div (add lo hi) 2) fun mid =>
   if ble (cj T mid) h then av T h fuel mid hi else av T h fuel lo mid
  else lo
def ar (NN FL HT:Nat->Nat)(s h:Nat):Nat:=
 let n:=NN s
 if beq n 0 then 999999
 else
  let b:=HT s
  zm (av b h (FL s) 0 n) fun j =>
  if beq (cj b j) h then j else 999999
def ce (a b:K):Q:=beq a.1 b.1&&beq a.2 b.2
def jy (x:K):J->Option (J)
 | []=>none
 | a::rest =>
  if ce x a then some rest
  else match jy x rest with
   | none=>none
   | some r=>some (a::r)
def jk:J->J->Q
 | [],[]=>true
 | a::as,bs=>match jy a bs with
  | none=>false
  | some bs' => jk as bs'
 | _,_=>false
def fy (a b:K):Q:=
 if beq a.1 b.1 then blt a.2 b.2 else blt a.1 b.1
def ly (x:K):J->J
 | []=>[x]
 | a::rest=>if fy x a then x::a::rest else a::ly x rest
def bu:J->J
 | []=>[]
 | a::rest=>ly a (bu rest)
def iz:J->J->Q
 | [],_=>false
 | _,[]=>false
 | a::as,b::bs =>
  if ce a b then iz as bs else fy a b
def ij (g:V)(b:J):J:=
 let b':=bu (wx g b)
 if iz b' b then b' else b
def fr:List (V)->J->J
 | [],ws=>ws
 | g::rest,ws=>fr rest (ij g ws)
def cn (b:List (V)) (c:J):J:=
 let s0:=bu c
 match b with
 | []=>s0
 | [g]=>ij g s0
 | _=>fr b (fr b s0)
def qi (m0 d:Nat):Nat:=
 zm (land d m0) fun a =>
 zm (land (shiftRight d 1) m0) fun b =>
 zm (land (shiftRight d 2) m0) fun c =>
 zm (xor m0 (land (shiftRight d 3) m0)) fun nd =>
 zm (xor m0 (land (shiftRight d 4) m0)) fun ne =>
 zm (xor m0 (land (shiftRight d 5) m0)) fun nf =>
 sub (add (add (land nd b) (land nd c)) (add (land a ne) (land a nf)))
  (land (land a nd) (land (lor b c) (lor ne nf)))
def yg (sh1 m1 m12 w:Nat):Nat:=
 zm (shiftRight w sh1) fun w0 =>
 zm (land w0 m1) fun a =>
 zm (land (shiftRight w0 1) m1) fun b =>
 zm (land (shiftRight w0 2) m1) fun c =>
 zm (land (shiftRight w0 3) m1) fun d =>
 zm (land (shiftRight w0 4) m1) fun e =>
 zm (land (shiftRight w0 5) m1) fun f =>
 zm (xor m1 d) fun nd =>
 zm (xor m1 e) fun ne =>
 zm (xor m1 f) fun nf =>
 zm (xor m1 a) fun na =>
 zm (xor m1 b) fun nb =>
 zm (xor m1 c) fun nc =>
 zm (sub (add (add (land nd b) (land nd c)) (add (land a ne) (land a nf)))
  (land (land a nd) (land (lor b c) (lor ne nf)))) fun v1 =>
 zm (sub (add (add (land d nb) (land d nc)) (add (land na e) (land na f)))
  (land (land na d) (land (lor nb nc) (lor e f)))) fun v2 =>
 zm (lor v1 v2) fun u =>
 zm (land u m12) fun hi =>
 lor hi (lor (lor (land v1 (shiftRight v1 1)) (land v2 (shiftRight v2 1)))
   (land (land u m1) (xor m1 (shiftRight hi 1))))
def qb (c:Cfg)(b d:Nat):Q:=
 beq (land (add (add b d) c.fN) c.fP) c.fP
def z3 (c:Cfg)(b:Nat):Q:=
 beq (land (add b c.fR) c.fS) c.fS
def ik (b:Nat):Nat->Nat->K
 | 0,j=>(0,j)
 | fuel+1,j =>
  let t:=div (mul (add j 1) j) 2
  if ble t b then ik b fuel (add j 1)
  else (sub b (div (mul j (sub j 1)) 2),j)
def jw:Nat->J->K
 | _,[]=>(0,0)
 | 0,a::_=>a
 | k+1,_::rest=>jw k rest
def cg:Nat->J->J
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::cg k rest
def re (all1v g:Nat)(d:J):J:=
 if ble g 32 then
  zm (sub g 1) fun c =>
  zm (shiftRight c 1) fun i =>
  let u:=beq (land c 1) 1
  let (a,ta):=jw i d
  let e:=if beq ta 3 then 2 else 0
  zm (xor a all1v) fun w =>
  let r:=cg i d
  if u then (w,e)::(a,0)::r else (w,e)::r
 else
  zm (sub g 33) fun rem =>
  let s:=beq (land rem 1) 1
  let t:=beq (land (shiftRight rem 1) 1) 1
  let v:=beq (land (shiftRight rem 2) 1) 1
  let (i,j):=ik (shiftRight rem 3) 16 1
  let (a,ta):=jw i d
  let (b,tb):=jw j d
  let r:=cg i (cg j d)
  if v then
   let e:=if beq ta 3||beq tb 3 then 1 else 0
   zm (land a b) fun w =>
   let r1:=if s then (b,0)::r else r
   let h:=if t then (a,0)::r1 else r1
   (w,e)::h
  else
   zm (lor a b) fun w =>
   let r1:=if s then (b,if beq tb 3 then 1 else 0)::r else r
   let h:=if t then (a,if beq ta 3 then 1 else 0)::r1 else r1
   (w,0)::h
def cx (all1v:Nat) (xs:J) (PT:Nat->Nat):Nat->Nat->Nat->J
 | 0,_,_=>xs
 | d+1,s,j =>
  zm (au (PT s) j) fun e =>
  zm (land e 1023) fun code =>
  if beq code 0 then xs
  else zm (land (shiftRight e 10) 8191) fun pidx =>
   re all1v code (cx all1v xs PT d (add s 1) pidx)
def c8 (all1v b:Nat)(c:J)(PT:Nat->Nat)(s j:Nat):J:=
 cx all1v c PT (sub b s) s j
def uh (shTT c:Nat)(Rtt:Nat->Nat->J)(NN FL HT:Nat->Nat)(s:Nat)(d:J):Q:=
 let b:=bn shTT d
 zm (gz c b) fun h =>
 zm (ar NN FL HT s h) fun j =>
 !(beq j 999999)&&jk b (Rtt s j)
def p5 (shTT c:Nat)(e:V)(Rtt:Nat->Nat->J)(NN FL HT:Nat->Nat)(s:Nat)(g:J):Q:=
 let b:=bn shTT g
 zm (gz c b) fun h0 =>
 zm (ar NN FL HT s h0) fun j0 =>
 if !(beq j0 999999)&&jk b (Rtt s j0) then true
 else
  let d:=wx e b
  zm (gz c d) fun h1 =>
  zm (ar NN FL HT s h1) fun j1 =>
  !(beq j1 999999)&&jk d (Rtt s j1)
def vm (salt:Nat) (Rtt:Nat->Nat->J) (NN FL HT:Nat->Nat)
  (s:Nat):List (V)->J->Q
 | [],ztt =>
  zm (gz salt ztt) fun h =>
  zm (ar NN FL HT s h) fun j =>
  !(beq j 999999)&&jk ztt (Rtt s j)
 | g::rest,ztt =>
  zm (gz salt ztt) fun h =>
  zm (ar NN FL HT s h) fun j =>
  if !(beq j 999999)&&jk ztt (Rtt s j) then true
  else vm salt Rtt NN FL HT s rest (wx g ztt)
def i9 (shTT b:Nat) (c:List (V)) (Rtt:Nat->Nat->J)(NN FL HT:Nat->Nat)(s:Nat)(d:J):Q:=
 vm b Rtt NN FL HT s c (bn shTT d)
def f8 (shTT c:Nat) (d:List (V)) (e:Nat->V)(Rtt:Nat->Nat->J)(NN FL HT PT:Nat->Nat)(s:Nat)(g:J):Q:=
 let b:=cn d (bn shTT g)
 zm (gz c b) fun h =>
 zm (ar NN FL HT s h) fun j =>
 if beq j 999999 then false
 else
  zm (shiftRight (au (PT s) j) 23) fun aidx =>
  jk b (wx (e aidx) (Rtt s j))
structure WF where
 w:Nat
 tg:Nat
 lo:Nat
 hi:Nat
 cv:Nat
 uv:Nat
 a0:Nat
 v0:Nat
 v1:Nat
 sC:Nat
 sU:Nat
 s0:Nat
 s1:Nat
def e4 (c:Cfg):J->Nat×Nat×Nat×Nat×List WF
 | []=>(0,0,0,0,[])
 | (w,tg)::rest =>
  let (sC,sU,s0,s1,rs):=e4 c rest
  zm (land w c.fL) fun lo =>
  zm (land (shiftRight w c.k) c.fL) fun hi =>
  zm (xor lo hi) fun cv =>
  zm (land cv hi) fun uv =>
  zm (land (shiftRight w c.fE) c.fM) fun a0 =>
  zm (qi c.m0 a0) fun v0 =>
  zm (yg c.fF c.m1 c.fQ w) fun v1 =>
  zm (lor uv sU) fun nU =>
  (lor cv sC,nU,add v0 s0,add v1 s1,
   ⟨w,tg,lo,hi,cv,uv,a0,v0,v1,sC,sU,s0,s1⟩::rs)
def p4 (z:Nat):J->Q
 | []=>false
 | (w,_)::rest=>beq w z||p4 z rest
def x5 (c:Cfg)(b:J)(w:Nat):Q:=
 beq w 0||beq w c.fJ||p4 w b
def k5 (c:Cfg)(d e i g j s:Nat)(t:Q)(u v:Unit->Nat)(b:Unit->Q):Q:=
 if blt (add d 1) e then true
 else if beq d 0 then b ()
 else if !(beq i c.fL) then true
 else if ble e 11 then
  let h:=sub (add d 1) e
  if beq h 0 then
   if !(beq g c.fL) then true
   else if !(qb c j (u ())) then true
   else b ()
  else if beq h 1 then
   if beq g c.fL then b ()
   else if t then true
   else if z3 c (add s (v ())) then b ()
   else true
  else b ()
 else b ()
def k9 (pre:J):List WF->J
 | []=>pre
 | x::xs=>(x.w,x.tg)::k9 pre xs
def v7 (c:Cfg)(d e:Nat)(h8:J)(x:J->Q)(h9 isOr:Q)(v:Nat)(a:WF)(y:Nat)(b:WF)(h0:Nat)(g h i j:Nat)(h1 h2:Q)(h3:J)(h4:List WF):Q:=
 zm (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
 zm (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
 zm (xor zlo zhi) fun cz =>
 zm (land cz zhi) fun uz =>
 let s:Unit->Nat:=fun ()=>qi c.m0 (if isOr then lor a.a0 b.a0 else land a.a0 b.a0)
 let h5:Unit->Nat:=fun ()=>if isOr then lor a.w b.w else land a.w b.w
 let t:Unit->Nat:=fun ()=>yg c.fF c.m1 c.fQ (h5 ())
 let u (extra:J):Q:=
  zm (h5 ()) fun z =>
  if x5 c h8 z then true
  else if beq d 0 then
   match (z,v)::extra++k9 h3 h4 with
   | [(w,_)]=>if beq w c.fK then x [(w,v)] else true
   | _=>true
  else x ((z,v)::extra++k9 h3 h4)
 let x2:=k5 c d (sub e 1) (lor cz g) (lor uz h) i j h9 s t (fun ()=>u [])
 if !x2 then false
 else if blt (add d 1) e then true
 else
  let h6:=if h2 then
   k5 c d e (lor cz (lor b.cv g)) (lor uz (lor b.uv h)) (add i b.v0) (add j b.v1) false s t (fun ()=>u [(b.w,h0)])
   else true
  let h7:=if h6&&h1 then
   k5 c d e (lor cz (lor a.cv g)) (lor uz (lor a.uv h)) (add i a.v0) (add j a.v1) false s t (fun ()=>u [(a.w,y)])
   else h6
  if h7&&h1&&h2&&ble (add e 1) (add d 1) then
   k5 c d (add e 1) (lor cz (lor a.cv (lor b.cv g))) (lor uz (lor a.uv (lor b.uv h)))
    (add i (add a.v0 b.v0)) (add j (add a.v1 b.v1)) false s t (fun ()=>u [(a.w,y),(b.w,h0)])
  else h7
def b8 (c:Cfg)(b e sl:Nat)(h0:J)(g:J->Q)(forG:Q)(a:WF)(h i j s:Nat)(t:J)(u:List WF):Q:=
 if (if forG then beq a.tg 0||beq a.tg 3 else !(beq a.tg 1)&&!(beq a.tg 2)) then
  zm a.cv fun cz =>
  zm (land a.cv a.lo) fun uz =>
  let d:=if beq a.tg 3 then 2 else 0
  let v:Unit->Nat:=fun ()=>qi c.m0 (xor a.a0 c.fM)
  let x:Unit->Nat:=fun ()=>a.v1
  let y (extra:J):Q:=
   zm (xor a.w c.fJ) fun z =>
   if x5 c h0 z then true
   else if beq b 0 then
    match (z,d)::extra++k9 t u with
    | [(w,_)]=>if beq w c.fK then g [(w,d)] else true
    | _=>true
   else g ((z,d)::extra++k9 t u)
  let h1:=k5 c b e (lor cz h) (lor uz i) j s false v x (fun ()=>y [])
  if !h1 then false
  else if (if forG then beq a.tg 0 else !(beq a.tg 3))&&ble 2 sl then
   k5 c b (add e 1) (lor cz (lor a.cv h)) (lor uz (lor a.uv i))
    (add j a.v0) (add s a.v1) false v x (fun ()=>y [(a.w,0)])
  else true
 else true
def b7 (nf:WF->Nat->Nat->Nat->Nat->J->List WF->Q)
  (preC preU preV0 preV1:Nat) (pre:J):List WF->Q
 | []=>true
 | a::suf =>
  nf a (lor preC a.sC) (lor preU a.sU) (add preV0 a.s0) (add preV1 a.s1) pre suf &&
  b7 nf (lor preC a.cv) (lor preU a.uv) (add preV0 a.v0) (add preV1 a.v1) ((a.w,a.tg)::pre) suf
def k2 (c:Cfg)(d e:Nat)(g:J)(h:J->Q)(i:Q)(a b:WF)(j s t u:Nat)(v:J)(x:List WF):Q:=
 let y:=
  if !(beq a.tg 2)&&!(beq b.tg 2) then
   v7 c d e g h i true 0 a (cond (beq a.tg 3) 1 0) b (cond (beq b.tg 3) 1 0)
    j s t u (!(beq a.tg 1)) (!(beq b.tg 1)) v x
  else true
 if !y then false
 else if !(beq a.tg 1)&&!(beq b.tg 1) then
  v7 c d e g h i false (cond (beq a.tg 3||beq b.tg 3) 1 0) a 0 b 0
   j s t u (beq a.tg 0) (beq b.tg 0) v x
 else true
def t9 (pf:WF->WF->Nat->Nat->Nat->Nat->J->List WF->Q)
  (a:WF) (pmC pmU pmV0 pmV1:Nat) (pre:J):List WF->Q
 | []=>true
 | b::suf =>
  pf a b (lor pmC b.sC) (lor pmU b.sU) (add pmV0 b.s0) (add pmV1 b.s1) pre suf &&
  t9 pf a (lor pmC b.cv) (lor pmU b.uv) (add pmV0 b.v0) (add pmV1 b.v1) ((b.w,b.tg)::pre) suf
def a4 (pf:WF->WF->Nat->Nat->Nat->Nat->J->List WF->Q)
  (preC preU preV0 preV1:Nat) (pre:J):List WF->Q
 | []=>true
 | a::suf =>
  t9 pf a preC preU preV0 preV1 pre suf &&
  a4 pf (lor preC a.cv) (lor preU a.uv) (add preV0 a.v0) (add preV1 a.v1) ((a.w,a.tg)::pre) suf
def b9 (c:Cfg) (totV0:Nat):List WF->Q
 | []=>false
 | a::rest=>qb c totV0 a.v0||b9 c totV0 rest
def x8 (forG isOr:Q)(ta b:Nat):Q:=
 if isOr then
  if forG then !(beq ta 2)&&!(beq b 2)&&!(beq ta 7)&&!(beq b 7) &&
   !((beq ta 4&&beq b 6)||(beq ta 6&&beq b 4))
  else !(beq ta 2)&&!(beq b 2)
 else
  if forG then !(beq ta 1)&&!(beq b 1)&&!(beq ta 4)&&!(beq b 4)&&!(beq ta 8)&&!(beq b 8) &&
   !((beq ta 6&&!(beq b 7))||(beq b 6&&!(beq ta 7)))
  else !(beq ta 1)&&!(beq b 1)
def sq (forG isOr:Q)(ta b:Nat):Nat:=
 if isOr then (if forG then cond (beq ta 4||beq b 4) 7 0 else 0)
 else (if forG then cond (beq ta 6||beq b 6) 8 (cond (beq ta 3||beq b 3) 1 0)
  else cond (beq ta 3||beq b 3) 1 0)
def sz (c:Cfg)(d:J)(e:J->Q)(forG:Q)(a b:WF)(g:Nat)(h:J)(i:List WF):Q:=
 let j:=
  if x8 forG true a.tg b.tg then
   zm (lor a.lo b.lo) fun zlo =>
   zm (lor a.hi b.hi) fun zhi =>
   if beq (lor (land (xor zlo zhi) zhi) g) c.fL then
    zm (lor a.w b.w) fun z =>
    if x5 c d z then true
    else e ((z,sq forG true a.tg b.tg)::k9 h i)
   else true
  else true
 if !j then false
 else if x8 forG false a.tg b.tg then
  zm (land a.lo b.lo) fun zlo =>
  zm (land a.hi b.hi) fun zhi =>
  if beq (lor (land (xor zlo zhi) zhi) g) c.fL then
   zm (land a.w b.w) fun z =>
   if x5 c d z then true
   else e ((z,sq forG false a.tg b.tg)::k9 h i)
  else true
 else true
def d0 (c:Cfg) (allWs:J) (onS:J->Q) (forG:Q)
  (a:WF) (pmU:Nat) (pre:J):List WF->Q
 | []=>true
 | b::suf =>
  zm (lor pmU b.sU) fun rU =>
  sz c allWs onS forG a b rU pre suf &&
  zm (lor pmU b.uv) fun nU =>
  d0 c allWs onS forG a nU ((b.w,b.tg)::pre) suf
def d5 (c:Cfg) (allWs:J) (onS:J->Q) (forG:Q)
  (preU:Nat) (pre:J):List WF->Q
 | []=>true
 | a::suf =>
  d0 c allWs onS forG a preU pre suf &&
  zm (lor preU a.uv) fun nU =>
  d5 c allWs onS forG nU ((a.w,a.tg)::pre) suf
def uq (c:Cfg)(i:J->Q)(e:Nat)(d:J):Q:=
 let b:=d.length
 let g:=sub (add e 2) b
 let (_,totU,totV0,totV1,wfs):=e4 c d
 let h:=ble b 11&&beq g 1&&!(z3 c totV1)
 if (ble b 11&&beq g 0||h)&&!(beq totU c.fL) then true
 else if h&&ble b 10&&!(beq e 0)&&!(zm totV0 fun fn=>b9 c fn wfs) then
  d5 c d i false 0 [] wfs
 else
  (if ble 1 g&&!h then b7 (b8 c e b g d i false) 0 0 0 0 [] wfs else true) &&
  a4 (k2 c e b d i h) 0 0 0 0 [] wfs
def m7 (c:Cfg):Nat->J->Q
 | 0,ws=>match ws with | [(w,_)]=>!(beq w c.fK) | _=>true
 | ns+1,ws=>uq c (fun _=>false) ns ws
def bar (c:Cfg) (findFn:Nat->J->Q) (R:Nat->Nat->J):Nat->Nat->Q
 | 0,i=>match R 0 i with | [(w,_)]=>!(beq w c.fK) | _=>true
 | ns+1,i =>
  uq c (fun nxt =>
   if findFn ns nxt then true
   else if beq ns 0 then false
   else m7 c ns nxt) ns (R (ns+1) i)
def jM (f:Nat->Q):Nat->Nat->Q
 | 0,_=>true
 | n+1,i=>f i&&jM f n (add i 1)
def q1 (n r:Nat):F n:=fun i=>r.testBit i.val
def ur {n:Nat}(x:F n):Nat:=
 (finRange n).foldr (fun i acc=>if x i then acc|||(1 <<< i.val) else acc) 0
lemma qp {m:Nat}(hm:m≠0):(1:Nat).testBit m=false:=by
 cases m with
 | zero=>contradiction
 | succ k=>simp[Nat.testBit_succ]
lemma z7 {x m:Nat}(h:x.testBit m=true):(x / 2 ^ m) % 2=1:=by rw[nT] at h;exact of_decide_eq_true h
lemma z5 {x m:Nat}(h:x.testBit m=false):(x / 2 ^ m) % 2=0:=by
 rw[nT] at h
 have:=of_decide_eq_false h
 omega
lemma zg {x m:Nat}(h:x.testBit m=true):2 ^ m<=x:=by
 have b:=z7 h;have c:1<=x / 2 ^ m:=by generalize x / 2 ^ m=q at b ⊢;omega
 have h3:=Nat.mul_le_mul_right (2 ^ m) c;have h4:=Nat.div_mul_le_self x (2 ^ m);omega
lemma vz {y m:Nat}(h:y.testBit m=false):y % 2 ^ (m+1) < 2 ^ m:=by
 have b:(y / 2 ^ m) % 2=0:=z5 h;have c:y % 2 ^ (m+1) / 2 ^ m=(y / 2 ^ m) % 2:=by rw[Nat.pow_succ,Nat.mod_mul_right_div_self]
 have d:y % 2 ^ (m+1) / 2 ^ m=0:=by rw[c,b]
 exact (Nat.div_eq_zero_iff.1 d).resolve_left (Nat.ne_of_gt (mL m))
lemma vk {y m:Nat}(h:y.testBit m=false)(k:Nat):(y+2 ^ m).testBit k=if k=m then true else y.testBit k:=by
 by_cases c:k=m
 . subst c;have h0:=z5 h;rw[nT,Nat.add_div_right _ (mL k)]
   simp;omega
 . simp only[c,↓reduceIte];by_cases d:k < m
   . have e:2 ^ m=2 ^ k*2 ^ (m - k):=(by rw[<- Nat.pow_add,Nat.add_sub_cancel' (le_of_lt d)]);have b:1<=m - k:=(by omega);have hev:2 ^ (m - k) % 2=0:=(by obtain⟨q,g⟩:=Nat.exists_eq_add_of_le' b;rw[g,Nat.pow_succ];omega);rw[nT,nT,e,Nat.mul_comm (2 ^ k),Nat.add_mul_div_right _ _ (mL k)]
     have:(y / 2 ^ k+2 ^ (m - k)) % 2=(y / 2 ^ k) % 2:=by omega
     rw[this]
   . have b:m+1<=k:=(by omega);have i:y % 2 ^ (m+1)+2 ^ m < 2 ^ (m+1):=(by have hltm:=vz h;have hpw:2 ^ (m+1)=2 ^ m*2:=Nat.pow_succ 2 m;omega);have j:(y+2 ^ m) / 2 ^ (m+1)=y / 2 ^ (m+1):=by
      have s:y=2 ^ (m+1)*(y / 2 ^ (m+1))+y % 2 ^ (m+1):=(Nat.div_add_mod y (2 ^ (m+1))).symm;conv_lhs=>rw[s,mG]
      rw[Nat.mul_add_div (mL (m+1)),Nat.div_eq_of_lt i,mH]
     have t:2 ^ k=2 ^ (m+1)*2 ^ (k - (m+1)):=(by rw[<- Nat.pow_add,Nat.add_sub_cancel' b]);rw[nT,nT,t,<- Nat.div_div_eq_div_mul,<- Nat.div_div_eq_div_mul,j]
lemma qs {y m:Nat}(h:y.testBit m=false):y+2 ^ m=y^^^2 ^ m:=by
 apply kL;intro k;rw[vk h,kP,nW]
 by_cases b:k=m
 . subst b;simp[h]
 . simp[b,Ne.symm b]
lemma jl {n:Nat}(x:F n)(k:Nat):(ur x).testBit k=if h:k < n then x ⟨k,h⟩ else false:=by
 have s:∀(l:List (Fin n)),l.Nodup ->
   (l.foldr (fun i acc=>if x i then acc|||(1 <<< i.val) else acc) 0).testBit k =
   if h:k < n then (if ⟨k,h⟩∈l then x ⟨k,h⟩ else false) else false:=by
  intro l u;induction l with
  | nil=>simp
  | cons a t ih =>
   obtain⟨v,y⟩:=List.nodup_cons.1 u;simp only[kG];have g:=ih y;by_cases d:x a=true
   . simp only[d,↓reduceIte,kM,nN,g];by_cases b:k < n
     . simp only[b,↓reduceDIte,kC];by_cases c:(⟨k,b⟩:Fin n)=a
       . subst c;simp[d]
       . have z:k≠a.val:=fun e=>c (Fin.ext e)
         have h0:(decide (a.val<=k)&&(1:Nat).testBit (k - a.val))=false:=by
          cases j:decide (a.val<=k)
          . simp
          . have j':a.val<=k:=of_decide_eq_true j;simp[qp (by omega:k - a.val≠0)]
         simp[c,h0]
     . have z:a.val < k:=(by omega);simp[b,qp (by omega:k - a.val≠0)]
   . simp only[d,jV,↓reduceIte,g];by_cases b:k < n
     . simp only[b,↓reduceDIte,kC];by_cases c:(⟨k,b⟩:Fin n)=a
       . rw[c];simp[v,d]
       . simp[c]
     . simp[b]
 have h:=s (finRange n) (List.nodup_finRange n);simpa[ur,jG] using h
lemma vf {n:Nat}(x:F n):ur x < 2 ^ n:=by
 apply jB
 intro k hk;rw[jl]
 simp[show ¬k < n by omega]
lemma q57 {n:Nat}(x:F n):q1 n (ur x)=x:=by funext i;simp[q1,jl,i.isLt]
def s8 {n:Nat}(b:M)(f:Z n):Nat:=
 b.foldr (fun r acc=>acc*2+if f (q1 n r) then 1 else 0) 0
def u9 (n:Nat)(f:Z n):Nat:=s8 (range (2 ^ n)) f
lemma z8 {n:Nat}(c:M)(f:Z n)(i:Nat):(s8 c f).testBit i=match c[i]? with | some r=>f (q1 n r) | none=>false:=by
 induction c generalizing i with
 | nil=>simp[s8]
 | cons r b ih =>
  have d:s8 (r::b) f=s8 b f*2+if f (q1 n r) then 1 else 0:=rfl
  rw[d]
  cases i with
  | zero=>cases h:f (q1 n r)<;>simp[h,Nat.testBit_zero]
  | succ k =>
   rw[Nat.testBit_succ]
   have e:(s8 b f*2+if f (q1 n r) then 1 else 0) / 2=s8 b f:=(by cases h:f (q1 n r)<;>simp only[h,↓reduceIte,jV]<;>omega);rw[e]
   exact ih k
lemma im {n:Nat}(b:M):s8 (n:=n) b (fun _=>false)=0:=by apply kL;intro i;rw[z8];cases b[i]?<;>simp
lemma rf {n:Nat}(b:M):s8 (n:=n) b (fun _=>true)=2 ^ b.length - 1:=by
 apply kL;intro i;rw[z8,kK]
 by_cases hi:i < b.length
 . rw[jK hi];simp[hi]
 . rw[mZ (by omega)];simp[hi]
lemma ix {n:Nat}(b:M)(f:Z n):s8 b (hC f)=xor (s8 b f) (2 ^ b.length - 1):=by
 apply kL;intro i;rw[kT,kP,z8,z8,kK]
 by_cases hi:i < b.length
 . rw[jK hi];simp[hi,hC]
 . rw[mZ (by omega)];simp[hi]
lemma xh {n:Nat}(b:M)(f g:Z n):s8 b (hE f g)=land (s8 b f) (s8 b g):=by
 apply kL;intro i;rw[kS,kN,z8,z8,z8]
 cases b[i]?<;>simp[hE]
lemma xg {n:Nat}(b:M)(f g:Z n):s8 b (hG f g)=lor (s8 b f) (s8 b g):=by
 apply kL;intro i;rw[kR,kM,z8,z8,z8]
 cases b[i]?<;>simp[hG]
lemma vr {n:Nat}(f:Z n)(r:Nat):(u9 n f).testBit r=if r < 2 ^ n then f (q1 n r) else false:=by
 unfold u9;rw[z8]
 by_cases b:r < 2 ^ n
 . rw[jK (by simp[b])];simp[b]
 . rw[mZ (by simp;omega)];simp[b]
lemma yc {n:Nat}:Injective (u9 n):=by intro f g h;funext x;have b:=congrArg (fun m=>m.testBit (ur x)) h;rw[vr,vr] at b;simp only[vf x,↓reduceIte,q57] at b;exact b
lemma cy {n:Nat}(b:M)(f:Z n):shiftRight (s8 (b++range (2 ^ n)) f) b.length=u9 n f:=by
 apply kL;intro i;change ((s8 (b++range (2 ^ n)) f) >>> b.length).testBit i=(u9 n f).testBit i;rw[Nat.shiftRight_eq_div_pow,Nat.testBit_div_two_pow,z8,vr]
 rw[mY (by omega),nR]
 by_cases hi:i < 2 ^ n
 . rw[jK (by simp[hi])];simp[hi]
 . rw[mZ (by simp;omega)];simp[hi]
lemma nz {n:Nat}(b:M):Injective (s8 (n:=n) (b++range (2 ^ n))):=by
 intro f g h;apply yc
 rw[<- cy b f,<- cy b g,h]
def yh {n:Nat}(i j:Fin n)(x:F n):F n:=
 fun k=>x (if k=i then j else if k=j then i else k)
lemma yd {n:Nat}(i j:Fin n)(x:F n):yh i j (yh i j x)=x:=by
 funext k;unfold yh;by_cases c:k=i
 . rw[c];by_cases b:j=i<;>simp[b]
 . by_cases b:k=j
   . rw[b];simp[Ne.symm c]
   . simp[c,b]
def yu (i j r:Nat):Nat:=
 let b:=r.testBit i
 let c:=r.testBit j
 if b==c then r else xor r (lor (1 <<< i) (1 <<< j))
lemma wk {n i j r:Nat}(hi:i < n)(hj:j < n)(b:r < 2 ^ n):yu i j r < 2 ^ n:=by
 unfold yu;dsimp only
 split
 . exact b
 . apply jB
   intro k c;rw[kT,kP,kR,kM,nN,nN]
   have d:r.testBit k=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le b (jA (by omega) c));simp[d,qp (by omega:k - i≠0),qp (by omega:k - j≠0)]
lemma z9 {n i j r:Nat}(hi:i < n)(g:j < n):q1 n (yu i j r)=yh ⟨i,hi⟩ ⟨j,g⟩ (q1 n r):=by
 funext k;simp only[q1,yh,yu];by_cases d:r.testBit i=r.testBit j
 . simp only[d,beq_self_eq_true,↓reduceIte];by_cases b:k=⟨i,hi⟩
   . rw[b];simp[d]
   . by_cases c:k=⟨j,g⟩
     . rw[c];split<;>simp[d]
     . simp[b,c]
 . have v:(r.testBit i==r.testBit j)=false:=beq_false_of_ne d;simp only[v,jV,↓reduceIte,kT,kP,kR,kM,nN];by_cases b:k=⟨i,hi⟩
   . subst b;simp only[↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero];cases h:r.testBit i<;>cases s:r.testBit j<;>simp_all
   . by_cases c:k=⟨j,g⟩
     . subst c;simp only[b,↓reduceIte,Nat.le_refl,decide_true,Nat.sub_self,Nat.testBit_one_zero];cases h:r.testBit i<;>cases s:r.testBit j<;>simp_all
     . have h:k.val≠i:=fun e=>b (Fin.ext e)
       have s:k.val≠j:=fun e=>c (Fin.ext e)
       have t:∀m,k.val≠m->(decide (m<=k.val)&&(1:Nat).testBit (k.val - m))=false:=by
        intro m hne;cases u:decide (m<=k.val)
        . simp
        . have u':m<=k.val:=of_decide_eq_true u;simp[qp (by omega:k.val - m≠0)]
       simp[b,c,t i h,t j s]
def w9 (n i j:Nat):Nat×Nat×Nat×Nat:=
 let d:=2 ^ j - 2 ^ i
 let N:=2 ^ n
 let b:=(range N).foldr (fun x acc=>acc*2+if !(x.testBit i)&&x.testBit j then 1 else 0) 0
 let c:=(range N).foldr (fun x acc=>acc*2+if x.testBit i&&!(x.testBit j) then 1 else 0) 0
 let e:=(range N).foldr (fun x acc=>acc*2+if x.testBit i==x.testBit j then 1 else 0) 0
 (d,b,c,e)
lemma jx (N:Nat)(P:Nat->Q)(r:Nat):((range N).foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r=if r < N then P r else false:=by
 have c:∀(l:M) (r:Nat),
    (l.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0).testBit r =
    match l[r]? with | some x=>P x | none=>false:=by
   intro l;induction l with
   | nil=>intro r;simp
   | cons a t ih =>
    intro r;simp only[kG];cases r with
    | zero=>cases h:P a<;>simp[h,Nat.testBit_zero]
    | succ k =>
     rw[Nat.testBit_succ]
     have d:((t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0)*2+if P a then 1 else 0) / 2
       = t.foldr (fun x acc=>acc*2+if P x then 1 else 0) 0:=by
      cases P a<;>simp only[↓reduceIte,jV]<;>omega
     rw[d];exact ih k
 rw[c]
 by_cases b:r < N
 . rw[jK (by simp[b])];simp[b]
 . rw[mZ (by simp;omega)];simp[b]
lemma j3 {n i j:Nat}(h6:i < j)(s:j < n)(g:Z n):pa (w9 n i j) (u9 n g)=u9 n (fun x=>g (yh ⟨i,by omega⟩ ⟨j,s⟩ x)):=by
 have hi:i < n:=by omega
 have hpow:2 ^ i < 2 ^ j:=Nat.pow_lt_pow_right (by omega) h6;have hc:∀x m,x.testBit m=true->x - 2 ^ m+2 ^ m=x/\(x - 2 ^ m).testBit m=false:=by
   intro x m hm;have h:2 ^ m<=x:=zg hm;refine⟨nQ h,?_⟩
   rw[nT]
   have hd:(x - 2 ^ m) / 2 ^ m=x / 2 ^ m - 1:=(by have u:x=(x - 2 ^ m)+2 ^ m:=(nQ h).symm;have t:((x - 2 ^ m)+2 ^ m) / 2 ^ m=(x - 2 ^ m) / 2 ^ m+1:=Nat.add_div_right (x - 2 ^ m) (mL m);rw[<- u] at t;rw[t];simp);have c3:=z7 hm;rw[hd];simp;generalize x / 2 ^ m=q at c3 ⊢;omega
 have hw:∀(a b:Nat),a < b->b < n->∀x < 2 ^ n,
     (x.testBit a=false->x.testBit b=true->x - (2 ^ b - 2 ^ a)=yu a b x) /\
     (x.testBit a=true->x.testBit b=false->x+(2 ^ b - 2 ^ a)=yu a b x):=by
   intro a b d1 hbn x _;have he:2 ^ a < 2 ^ b:=Nat.pow_lt_pow_right (by omega) d1;have b0:∀(m k:Nat),(decide (m<=k)&&(1:Nat).testBit (k - m))=decide (m=k):=by
     intro m k;by_cases d2:m=k
     . subst d2;simp
     . cases h:decide (m<=k)
       . simp[d2]
       . have h':m<=k:=of_decide_eq_true h;simp[d2,qp (by omega:k - m≠0)]
   constructor
   . intro hf hg;have⟨h4,h7⟩:=hc x b hg;have hx:(x - 2 ^ b).testBit a=false:=by have t:=qs h7;rw[h4] at t;have h5:=congrArg (fun z=>z.testBit a) t;rw[kP,nW,hf] at h5;have hy:b≠a:=(by omega);simp[hy] at h5;exact h5
     have t:x - (2 ^ b - 2 ^ a)=(x - 2 ^ b)+2 ^ a:=by
       conv_lhs=>rw[<- h4]
       rw[Nat.add_sub_assoc (Nat.sub_le _ _),Nat.sub_sub_self (le_of_lt he)]
     rw[t]
     apply kL;intro k;have u:x=(x - 2 ^ b)^^^2 ^ b:=by rw[<- qs h7,h4]
     have h3:(x - 2 ^ b)+2 ^ a=(x - 2 ^ b)^^^2 ^ a:=qs hx;unfold yu;dsimp only;simp only[hf,hg];change ((x - 2 ^ b)+2 ^ a).testBit k=(xor x (lor (1 <<< a) (1 <<< b))).testBit k;rw[h3]
     conv_rhs=>rw[u]
     rw[kT,kR,kP,kP,kP,kM,nN,nN,nW,nW,b0 a k,b0 b k]
     by_cases h8:a=k<;>by_cases h9:b=k<;>try omega
     . subst h8;simp[show b≠a by omega]
     . subst h9;simp[show a≠b by omega]
     . simp[h8,h9]
   . intro hh hj;have⟨h4,h7⟩:=hc x a hh;have xi:(x - 2 ^ a).testBit b=false:=by have t:=qs h7;rw[h4] at t;have h5:=congrArg (fun z=>z.testBit b) t;rw[kP,nW,hj] at h5;have d1':a≠b:=(by omega);simp[d1'] at h5;exact h5
     have t:x+(2 ^ b - 2 ^ a)=(x - 2 ^ a)+2 ^ b:=by
       conv_lhs=>rw[<- h4]
       rw[mG,Nat.add_sub_cancel' (le_of_lt he)]
     rw[t]
     apply kL;intro k;have u:x=(x - 2 ^ a)^^^2 ^ a:=by rw[<- qs h7,h4]
     have h3:(x - 2 ^ a)+2 ^ b=(x - 2 ^ a)^^^2 ^ b:=qs xi;unfold yu;dsimp only;simp only[hh,hj];change ((x - 2 ^ a)+2 ^ b).testBit k=(xor x (lor (1 <<< a) (1 <<< b))).testBit k;rw[h3]
     conv_rhs=>rw[u]
     rw[kT,kR,kP,kP,kP,kM,nN,nN,nW,nW,b0 a k,b0 b k]
     by_cases h8:a=k<;>by_cases h9:b=k<;>try omega
     . subst h8;simp[show b≠a by omega]
     . subst h9;simp[show a≠b by omega]
     . simp[h8,h9]
 have hn:(2 ^ (j - i) - 1) % 2=1:=by have hp:1<=j - i:=(by omega);have hev:2 ^ (j - i) % 2=0:=(by obtain⟨m,hm⟩:=Nat.exists_eq_add_of_le' hp;rw[hm,Nat.pow_succ];omega);have xs:2<=2 ^ (j - i):=(by have:=jA (by omega:0 < 2) hp;simpa using this);omega
 have hs:∀r,(r+(2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r;have b1:2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by rw[Nat.mul_sub,Nat.mul_one,<- Nat.pow_add,Nat.add_sub_cancel' (le_of_lt h6)]
   have u:(r+(2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i+(2 ^ (j - i) - 1):=(by rw[b1,Nat.mul_comm,Nat.add_mul_div_right _ _ (mL i)]);rw[nT,nT,u]
   generalize r / 2 ^ i=q;generalize 2 ^ (j - i) - 1=c at hn ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have e0:∀r,2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=!(r.testBit i):=by
   intro r h;have b1:2 ^ j - 2 ^ i=2 ^ i*(2 ^ (j - i) - 1):=by rw[Nat.mul_sub,Nat.mul_one,<- Nat.pow_add,Nat.add_sub_cancel' (le_of_lt h6)]
   have u:(r - (2 ^ j - 2 ^ i)) / 2 ^ i=r / 2 ^ i - (2 ^ (j - i) - 1):=by
     have t:r=(r - (2 ^ j - 2 ^ i))+(2 ^ j - 2 ^ i):=(nQ h).symm;have h3:((r - (2 ^ j - 2 ^ i))+2 ^ i*(2 ^ (j - i) - 1)) / 2 ^ i
         = (r - (2 ^ j - 2 ^ i)) / 2 ^ i+(2 ^ (j - i) - 1):=by
       rw[Nat.mul_comm (2 ^ i),Nat.add_mul_div_right _ _ (mL i)]
     rw[<- b1,<- t] at h3;rw[h3,nR]
   have b3:2 ^ (j - i) - 1<=r / 2 ^ i:=(by rw[b1] at h;exact (Nat.le_div_iff_mul_le (mL i)).2 (by rw[Nat.mul_comm];exact h));rw[nT,nT,u]
   generalize r / 2 ^ i=q at b3 ⊢;generalize 2 ^ (j - i) - 1=c at hn b3 ⊢
   cases hq:decide (q % 2=1)
   . have:q % 2=0:=by have:=of_decide_eq_false hq;omega
     simp;omega
   . have:q % 2=1:=of_decide_eq_true hq
     simp;omega
 have f2:∀(x d k:Nat),(shiftLeft x d).testBit k=(decide (d<=k)&&x.testBit (k - d)):=by intro x d k;change (x <<< d).testBit k=_;rw[nN]
 apply kL
 intro r;unfold pa w9;simp only[kR,kS,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,kM,kN,Nat.testBit_div_two_pow,f2,jx,vr];by_cases hr:r < 2 ^ n
 . simp only[hr,↓reduceIte];have ht:=hw i j h6 s r hr;cases v:r.testBit i<;>cases y:r.testBit j
   .
     have g0:yh ⟨i,hi⟩ ⟨j,s⟩ (q1 n r)=q1 n r:=(by rw[<- z9 hi s];unfold yu;simp[v,y]);rw[g0]
     have g1:(r+(2 ^ j - 2 ^ i)).testBit i=true:=(by rw[hs,v];rfl);have x2:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=true:=(by intro h;rw[e0 r h,v];rfl);have e1:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
       intro h;have u:(r - (2 ^ j - 2 ^ i))+2 ^ j=r+2 ^ i:=by omega
       have b3:1<=r / 2 ^ j:=by
         have g2:r / 2 ^ j≠0:=by
          intro hz;have hu:r < 2 ^ j:=(Nat.div_eq_zero_iff.1 hz).resolve_left (Nat.ne_of_gt (mL j));have x3:r - (2 ^ j - 2 ^ i) < 2 ^ i:=by omega
          have g3:(r - (2 ^ j - 2 ^ i)).testBit i=false:=Nat.testBit_lt_two_pow x3
          have:=x2 h;rw[g3] at this;cases this
         generalize r / 2 ^ j=q at g2 ⊢;omega
       have g4:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=r / 2 ^ j - 1:=by
         have t:(r+2 ^ i) / 2 ^ j=r / 2 ^ j:=by
          have j0:r % 2 ^ j+2 ^ i < 2 ^ j:=by
           have hm0:(r % 2 ^ j).testBit i=false:=(by rw[Nat.testBit_mod_two_pow];simp[h6,v]);have j1:r % 2 ^ j < 2 ^ j:=Nat.mod_lt r (mL j);apply jB;intro k hk;rw[vk hm0]
           have m2:k≠i:=(by omega);simp only[m2,↓reduceIte];exact Nat.testBit_lt_two_pow (lt_of_lt_of_le j1 (jA (by omega) hk))
          have hv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm;conv_lhs=>rw[hv,mG]
          rw[Nat.mul_add_div (mL j),Nat.div_eq_of_lt j0,mH]
         have h3:((r - (2 ^ j - 2 ^ i))+2 ^ j) / 2 ^ j=(r - (2 ^ j - 2 ^ i)) / 2 ^ j+1:=Nat.add_div_right _ (mL j);rw[u,t] at h3;omega
       have m3:=z5 y;rw[nT,g4];simp
       generalize r / 2 ^ j=q at b3 m3 ⊢;omega
     have a1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&(if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=(by split<;>simp[g1]);have a2:(decide (2 ^ j - 2 ^ i<=r)&&((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&(if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases h:2 ^ j - 2 ^ i<=r
       . simp[h,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,e1 h]
       . simp[h]
     rw[a1,a2];simp
   .
     have p0:2 ^ j<=r:=zg y;have h:2 ^ j - 2 ^ i<=r:=le_trans (Nat.sub_le _ _) p0;have h0:r - (2 ^ j - 2 ^ i)=yu i j r:=ht.1 v y;have e2:r - (2 ^ j - 2 ^ i) < 2 ^ n:=(by omega);have ha:(r - (2 ^ j - 2 ^ i)).testBit i=true:=by
       rw[h0];have:=congrFun (z9 hi s (r:=r)) ⟨i,hi⟩
       simpa[q1,yh,y] using this
     have hb:(r - (2 ^ j - 2 ^ i)).testBit j=false:=by
       rw[h0];have:=congrFun (z9 hi s (r:=r)) ⟨j,s⟩
       simpa[q1,yh,show (⟨j,s⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,v] using this
     have p1:(r+(2 ^ j - 2 ^ i)).testBit i=true:=(by rw[hs,v];rfl);have a1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&(if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=(by split<;>simp[p1]);rw[a1]
     simp[h,e2,ha,hb]
     rw[h0,z9 hi s]
   .
     have h0:r+(2 ^ j - 2 ^ i)=yu i j r:=ht.2 v y;have e2:r+(2 ^ j - 2 ^ i) < 2 ^ n:=(by rw[h0];exact wk hi s hr);have ha:(r+(2 ^ j - 2 ^ i)).testBit i=false:=by
       rw[h0];have:=congrFun (z9 hi s (r:=r)) ⟨i,hi⟩
       simpa[q1,yh,y] using this
     have hb:(r+(2 ^ j - 2 ^ i)).testBit j=true:=by
       rw[h0];have:=congrFun (z9 hi s (r:=r)) ⟨j,s⟩
       simpa[q1,yh,show (⟨j,s⟩:Fin n)≠⟨i,hi⟩ by intro e;have:=congrArg Fin.val e;simp at this;omega,v] using this
     have x2:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=(by intro h;rw[e0 r h,v];rfl);have a2:(decide (2 ^ j - 2 ^ i<=r)&&((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&(if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases h:2 ^ j - 2 ^ i<=r
       . simp[h,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,x2 h]
       . simp[h]
     rw[a2]
     simp[e2,ha,hb]
     rw[h0,z9 hi s]
   .
     have r2:yh ⟨i,hi⟩ ⟨j,s⟩ (q1 n r)=q1 n r:=(by rw[<- z9 hi s];unfold yu;simp[v,y]);rw[r2]
     have r3:(r+(2 ^ j - 2 ^ i)).testBit j=false:=by
       have hle_i:2 ^ i<=r:=zg v;have r4:(r - 2 ^ i) / 2 ^ j=r / 2 ^ j:=(by have c3:(r % 2 ^ j).testBit i=true:=(by rw[Nat.testBit_mod_two_pow];simp[h6,v]);have hmod_i:2 ^ i<=r % 2 ^ j:=zg c3;have hv:r=2 ^ j*(r / 2 ^ j)+r % 2 ^ j:=(Nat.div_add_mod r (2 ^ j)).symm;have r5:r - 2 ^ i=2 ^ j*(r / 2 ^ j)+(r % 2 ^ j - 2 ^ i):=(by omega);have hu:r % 2 ^ j - 2 ^ i < 2 ^ j:=lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt r (mL j));rw[r5,Nat.mul_add_div (mL j),Nat.div_eq_of_lt hu,mH]);have u:r+(2 ^ j - 2 ^ i)=(r - 2 ^ i)+2 ^ j:=(by omega);rw[nT,u,Nat.add_div_right _ (mL j),r4]
       have hr1:=z7 y;simp;omega
     have x2:2 ^ j - 2 ^ i<=r->(r - (2 ^ j - 2 ^ i)).testBit i=false:=(by intro h;rw[e0 r h,v];rfl);have a1:((if r+(2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r+(2 ^ j - 2 ^ i))) else false)&&(if r+(2 ^ j - 2 ^ i) < 2 ^ n then !((r+(2 ^ j - 2 ^ i)).testBit i)&&(r+(2 ^ j - 2 ^ i)).testBit j else false))=false:=(by split<;>simp[r3]);have a2:(decide (2 ^ j - 2 ^ i<=r)&&((if r - (2 ^ j - 2 ^ i) < 2 ^ n then g (q1 n (r - (2 ^ j - 2 ^ i))) else false)&&(if r - (2 ^ j - 2 ^ i) < 2 ^ n then (r - (2 ^ j - 2 ^ i)).testBit i&&!((r - (2 ^ j - 2 ^ i)).testBit j) else false)))=false:=by
       by_cases h:2 ^ j - 2 ^ i<=r
       . simp[h,show r - (2 ^ j - 2 ^ i) < 2 ^ n by omega,x2 h]
       . simp[h]
     rw[a1,a2];simp
 .
   have c2:¬(r+(2 ^ j - 2 ^ i) < 2 ^ n):=(by omega);simp only[hr,c2,↓reduceIte,nJ,nK];by_cases h:2 ^ j - 2 ^ i<=r
   . by_cases x3:r - (2 ^ j - 2 ^ i) < 2 ^ n
     . have e1:(r - (2 ^ j - 2 ^ i)).testBit j=true:=by
         have hge_q:2 ^ (n - j) - 1<=(r - (2 ^ j - 2 ^ i)) / 2 ^ j:=(by have u:2 ^ j*(2 ^ (n - j) - 1)=2 ^ n - 2 ^ j:=(by rw[Nat.mul_sub,Nat.mul_one,<- Nat.pow_add,Nat.add_sub_cancel' (le_of_lt s)]);have t:2 ^ n - 2 ^ j<=r - (2 ^ j - 2 ^ i):=le_trans (Nat.sub_le_sub_left (Nat.sub_le _ _) _) (Nat.sub_le_sub_right (by omega:2 ^ n<=r) _);exact (Nat.le_div_iff_mul_le (mL j)).2 (by rw[Nat.mul_comm,u];exact t));have hlt_q:(r - (2 ^ j - 2 ^ i)) / 2 ^ j < 2 ^ (n - j):=(by have u:2 ^ n=2 ^ j*2 ^ (n - j):=(by rw[<- Nat.pow_add,Nat.add_sub_cancel' (le_of_lt s)]);exact (Nat.div_lt_iff_lt_mul (mL j)).2 (by rw[Nat.mul_comm,<- u];exact x3));have s2:(r - (2 ^ j - 2 ^ i)) / 2 ^ j=2 ^ (n - j) - 1:=(by omega);rw[nT,s2]
         have c2' : 1<=n - j:=(by omega);have hev:2 ^ (n - j) % 2=0:=(by obtain⟨m,hm⟩:=Nat.exists_eq_add_of_le' c2';rw[hm,Nat.pow_succ];omega);have xs:2<=2 ^ (n - j):=(by have:=jA (by omega:0 < 2) c2';simpa using this);simp;omega
       simp[h,x3,e1]
     . simp[h,x3]
   . simp[h]
def mw (n:Nat)(b:J):V:=
 b.map fun p=>w9 n p.1 p.2
def kq (n:Nat)(b:J):Q:=
 b.all fun p=>decide (p.1 < p.2)&&decide (p.2 < n)
def zc {n:Nat}:J->(F n)->(F n)
 | [],x=>x
 | (i,j)::rest,x =>
  if h:i < n/\j < n then yh ⟨i,h.1⟩ ⟨j,h.2⟩ (zc rest x)
  else zc rest x
lemma wv {n:Nat}(c:J)(x:F n):zc c.reverse (zc c x)=x:=by
 have d:∀(a b:J) (y:F n),
    zc (a++b) y=zc a (zc b y):=by
  intro a;induction a with
  | nil=>intro b y;rfl
  | cons p t ih =>
    intro b y;rcases p with ⟨i,j⟩
    simp only[kZ,zc];split<;>rw[ih]
 induction c generalizing x with
 | nil=>rfl
 | cons p t ih =>
  rcases p with ⟨i,j⟩
  simp only[kF,d,zc]
  split
  . rename_i h
    rw[yd,ih]
  . exact ih x
lemma jm {n:Nat}(b:J)(c:kq n b=true)(g:Z n):ym (mw n b) (u9 n g)=u9 n (fun x=>g (zc b x)):=by
 induction b generalizing g with
 | nil=>rfl
 | cons p d ih =>
  rcases p with ⟨i,j⟩
  simp only[kq,List.all_cons,jY,decide_eq_true_eq] at c;obtain⟨⟨e,h⟩,s⟩:=c;change ym (w9 n i j::mw n d) (u9 n g)=_;simp only[ym];rw[j3 e h g,ih s]
  congr 1;funext x;have hlt:i < n/\j < n:=by omega
  simp only[zc]
  split
  . rfl
  . contradiction
def vh {n:Nat}(f:Z n)(b:V):Prop:=
 ∃π:(F n)->(F n),
  Bijective π/\(∀x,f (π x)=f x) /\
  ∀g:Z n,ym b (u9 n g)=u9 n (fun x=>g (π x))
lemma kw {n:Nat}(f:Z n)(b:J)(c:kq n b=true) (d:ym (mw n b) (u9 n f)=u9 n f):vh f (mw n b):=by
 refine⟨zc b,?_,?_,fun g=>jm b c g⟩
 . constructor
   . intro x y h
     have:=congrArg (zc b.reverse) h
     simpa[wv] using this
   . intro y;refine⟨zc b.reverse y,?_⟩
     have:=wv b.reverse y
     simpa using this
 . intro x;rw[jm b c f] at d;exact congrFun (yc d) x
lemma xm {n:Nat}(f:Z n):vh f []:=
 ⟨id,bijective_id,fun _=>rfl,fun _=>rfl⟩
lemma wp {n:Nat}{f:Z n}{s:Nat}{b:X n} (π:(F n)->(F n)) (c:Bijective π) (d:∀x,f (π x)=f x) (h:gV (hC (n:=n)) hE hG (fun _=>false) (fun _=>true) f s b):gV (hC (n:=n)) hE hG (fun _=>false) (fun _=>true) f s (b.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 let φ:Z n->Z n:=fun g x=>g (π x)
 have hφ:Injective φ:=by intro g1 g2 e;funext y;obtain⟨x,rfl⟩:=c.2 y;exact congrFun e x
 exact @gV.map (Z n) (Z n) φ hφ
  hC hE hG (fun _=>false) (fun _=>true) f
  hC hE hG (fun _=>false) (fun _=>true) f
  rfl rfl (funext d) (fun _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) s b h
def z6 (x i:Nat):Nat:=(x / 64 ^ i) % 64
lemma qf (i:Nat):64 ^ i=2 ^ (6*i):=by rw[show (64:Nat)=2 ^ 6 by decide,<- Nat.pow_mul]
lemma qo (x i k:Nat):(z6 x i).testBit k=if k < 6 then x.testBit (6*i+k) else false:=by
 unfold z6;rw[qf,show (64:Nat)=2 ^ 6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
 by_cases b:k < 6
 . simp[b,mF]
 . simp[b]
lemma wg {x y:Nat}(h:∀i,z6 x i=z6 y i):x=y:=by apply kL;intro k;have b:=congrArg (fun z=>z.testBit (k % 6)) (h (k / 6));have c:k % 6 < 6:=Nat.mod_lt k (by decide);rw[qo,qo] at b;simp only[c,↓reduceIte,Nat.div_add_mod] at b;exact b
lemma z1 (x i:Nat):z6 (x / 64) i=z6 x (i+1):=by unfold z6;rw[Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (64 ^ i) 64]
lemma q24:∀{x y:Nat},(∀i,z6 y i<=z6 x i)->y<=x:=by
 intro x y h;induction hn:x+y using Nat.strong_induction_on generalizing x y with
 | _ n ih =>
  have h0:y % 64<=x % 64:=(by simpa[z6] using h 0);by_cases hq:x / 64+y / 64 < x+y
  . have hdiv:y / 64<=x / 64:=ih (x / 64+y / 64) (by omega) (fun i=>by rw[z1,z1];exact h (i+1)) rfl;omega
  . omega
lemma iq {x y:Nat}(h:∀j,z6 x j+z6 y j < 64)(i:Nat):z6 (x+y) i=z6 x i+z6 y i:=by
 induction i generalizing x y with
 | zero=>have b:x % 64+y % 64 < 64:=(by simpa[z6] using h 0);simp only[z6,Nat.pow_zero,Nat.div_one];omega
 | succ i ih =>
  have b:x % 64+y % 64 < 64:=(by simpa[z6] using h 0);have c:(x+y) / 64=x / 64+y / 64:=(by omega);rw[<- z1,c,<- z1,<- z1]
  exact ih (fun j=>by rw[z1,z1];exact h (j+1))
lemma pz {x y:Nat}(h:∀j,z6 y j<=z6 x j)(i:Nat):z6 (x - y) i=z6 x i - z6 y i:=by
 induction i generalizing x y with
 | zero=>have b:y % 64<=x % 64:=(by simpa[z6] using h 0);have c:y<=x:=q24 h;simp only[z6,Nat.pow_zero,Nat.div_one];omega
 | succ i ih =>
  have b:y % 64<=x % 64:=(by simpa[z6] using h 0);have c:y<=x:=q24 h;have d:(x - y) / 64=x / 64 - y / 64:=(by omega);rw[<- z1,d,<- z1,<- z1]
  exact ih (fun j=>by rw[z1,z1];exact h (j+1))
lemma v9 (x y i:Nat):z6 (land x y) i=land (z6 x i) (z6 y i):=by
 apply kL;intro k;rw[kS,kS,kN,qo,qo,qo]
 by_cases b:k < 6<;>simp[b,kN]
lemma wb (x y i:Nat):z6 (lor x y) i=lor (z6 x i) (z6 y i):=by
 apply kL;intro k;rw[kR,kR,kM,qo,qo,qo]
 by_cases b:k < 6<;>simp[b,kM]
lemma rj (x y i:Nat):z6 (xor x y) i=xor (z6 x i) (z6 y i):=by
 apply kL;intro k;rw[kT,kT,kP,qo,qo,qo]
 by_cases b:k < 6<;>simp[b,kP]
def qe (m e5:Nat):Nat:=
 match m with
 | 0=>0
 | m'+1=>e5+64*qe m' e5
lemma v0 (m e5 i:Nat)(hv:e5 < 64):z6 (qe m e5) i=if i < m then e5 else 0:=by
 induction m generalizing i with
 | zero=>simp[qe,z6]
 | succ m ih =>
  cases i with
  | zero=>simp only[qe,z6,Nat.pow_zero,Nat.div_one,Nat.zero_lt_succ,↓reduceIte];omega
  | succ k =>
   rw[<- z1]
   have b:qe (m+1) e5 / 64=qe m e5:=(by simp only[qe];omega);rw[b,ih k]
   by_cases h:k < m<;>simp[h,show k+1 < m+1↔k < m by omega]
def v6 (a b c d e f:Q):Nat:=
 let g:=!d;let h:=!e;let i:=!f
 (if g&&b then 1 else 0)+(if g&&c then 1 else 0) +
 (if a&&h then 1 else 0)+(if a&&i then 1 else 0) -
 (if (a&&g)&&((b||c)&&(h||i)) then 1 else 0)
def zq (a b c d e f:Q):Nat:=
 max (v6 a b c d e f) (v6 (!a) (!b) (!c) (!d) (!e) (!f))
lemma xp:v6 true true true false false false=3:=by decide
lemma yr:∀a b c d e f:Q,v6 a b c d e f<=3:=by decide
lemma q52:∀a b c d e f:Q,zq a b c d e f<=3:=by decide
lemma k7:∀a b c d e f:Q,v6 a b c d e f<=zq a b c d e f:=by decide
lemma jp:∀a b c d e f:Q,zq (!a) (!b) (!c) (!d) (!e) (!f)=zq a b c d e f:=by decide
lemma w4:∀a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Q,v6 (a1||a2) (b1||b2) (c1||c2) (d1||d2) (e1||e2) (f1||f2)<=v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma kl:∀a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2:Q,v6 (a1&&a2) (b1&&b2) (c1&&c2) (d1&&d2) (e1&&e2) (f1&&f2)<=v6 a1 b1 c1 d1 e1 f1+v6 a2 b2 c2 d2 e2 f2:=by decide
lemma q14 (b c c1 d e f1 g b2 h i j s:Q):zq (b||g) (c||b2) (c1||h) (d||i) (e||j) (f1||s)<=zq b c c1 d e f1+zq g b2 h i j s:=by unfold zq;have h1:=w4 b c c1 d e f1 g b2 h i j s;have h2:=kl (!b) (!c) (!c1) (!d) (!e) (!f1) (!g) (!b2) (!h) (!i) (!j) (!s);simp only[Bool.not_or];omega
lemma je (b c c1 d e f1 g b2 h i j s:Q):zq (b&&g) (c&&b2) (c1&&h) (d&&i) (e&&j) (f1&&s)<=zq b c c1 d e f1+zq g b2 h i j s:=by unfold zq;have h1:=kl b c c1 d e f1 g b2 h i j s;have h2:=w4 (!b) (!c) (!c1) (!d) (!e) (!f1) (!g) (!b2) (!h) (!i) (!j) (!s);simp only[Bool.not_and];omega
lemma wc (w s m i:Nat):z6 (land (shiftRight w s) (qe m 1)) i=if i < m then (if w.testBit (6*i+s) then 1 else 0) else 0:=by
 rw[v9,v0 m 1 i (by decide)]
 by_cases hi:i < m
 . simp only[hi,↓reduceIte];apply kL;intro k;rw[kS,kN,qo]
   cases k with
   | zero =>
    simp only[Nat.zero_lt_succ,↓reduceIte,mH,Nat.testBit_one_zero,hV];change (w >>> s).testBit (6*i)=_;rw[kQ,mF s (6*i)]
    cases h:w.testBit (6*i+s)<;>simp[h]
   | succ k' =>
    rw[qp (by omega),nJ]
    cases w.testBit (6*i+s)<;>simp[qp (by omega:k'+1≠0)]
 . simp[hi,kS]
lemma yy (m d i:Nat):z6 (qi (qe m 1) d) i=if i < m then v6 (d.testBit (6*i)) (d.testBit (6*i+1)) (d.testBit (6*i+2)) (d.testBit (6*i+3)) (d.testBit (6*i+4)) (d.testBit (6*i+5)) else 0:=by
 unfold qi;simp only[v5];have y:∀s j,z6 (land (shiftRight d s) (qe m 1)) j =
     if j < m then (if d.testBit (6*j+s) then 1 else 0) else 0:=fun s j=>wc d s m j
 have h3:∀j,z6 (land d (qe m 1)) j =
     if j < m then (if d.testBit (6*j) then 1 else 0) else 0:=fun j=>by
   have:=y 0 j;simpa using this
 have x:∀s j,z6 (xor (qe m 1) (land (shiftRight d s) (qe m 1))) j =
     if j < m then (if !(d.testBit (6*j+s)) then 1 else 0) else 0:=by
   intro s j;rw[rj,v0 m 1 j (by decide),y s j]
   by_cases e:j < m
   . simp only[e,↓reduceIte];cases d.testBit (6*j+s)<;>decide
   . simp[e]
 set a:=land d (qe m 1);set b:=land (shiftRight d 1) (qe m 1);set c:=land (shiftRight d 2) (qe m 1);set g:=xor (qe m 1) (land (shiftRight d 3) (qe m 1));set h:=xor (qe m 1) (land (shiftRight d 4) (qe m 1));set t:=xor (qe m 1) (land (shiftRight d 5) (qe m 1));have z:∀u v:Q,
     land (if u then 1 else 0) (if v then 1 else 0)=if u&&v then 1 else 0:=by
   intro u v;cases u<;>cases v<;>decide
 have h8:∀u v:Q,
     lor (if u then 1 else 0) (if v then 1 else 0)=if u||v then 1 else 0:=by
   intro u v;cases u<;>cases v<;>decide
 have hL:∀j,z6 (land g b) j=if j < m then (if !(d.testBit (6*j+3))&&d.testBit (6*j+1) then 1 else 0) else 0:=by
   intro j;rw[v9,x 3 j,y 1 j];by_cases e:j < m
   . simp only[e,↓reduceIte];exact z _ _
   . simp[e]
 have h0:∀j,z6 (land g c) j=if j < m then (if !(d.testBit (6*j+3))&&d.testBit (6*j+2) then 1 else 0) else 0:=by
   intro j;rw[v9,x 3 j,y 2 j];by_cases e:j < m
   . simp only[e,↓reduceIte];exact z _ _
   . simp[e]
 have h1:∀j,z6 (land a h) j=if j < m then (if d.testBit (6*j)&&!(d.testBit (6*j+4)) then 1 else 0) else 0:=by
   intro j;rw[v9,h3 j,x 4 j];by_cases e:j < m
   . simp only[e,↓reduceIte];exact z _ _
   . simp[e]
 have h2:∀j,z6 (land a t) j=if j < m then (if d.testBit (6*j)&&!(d.testBit (6*j+5)) then 1 else 0) else 0:=by
   intro j;rw[v9,h3 j,x 5 j];by_cases e:j < m
   . simp only[e,↓reduceIte];exact z _ _
   . simp[e]
 have h4:∀j,z6 (land (land a g) (land (lor b c) (lor h t))) j =
     if j < m then (if (d.testBit (6*j)&&!(d.testBit (6*j+3)))&&((d.testBit (6*j+1)||d.testBit (6*j+2))&&(!(d.testBit (6*j+4))||!(d.testBit (6*j+5)))) then 1 else 0) else 0:=by
   intro j;rw[v9 (land a g),v9 a g,v9 (lor b c),wb b c,wb h t,h3 j,x 3 j,y 1 j,y 2 j,x 4 j,x 5 j]
   by_cases e:j < m
   . simp only[e,↓reduceIte,z,h8]
   . simp[e]
 have h5:∀j,z6 (add (land g b) (land g c)) j =
     z6 (land g b) j+z6 (land g c) j:=fun j =>
   iq (fun l=>by rw[hL l,h0 l];by_cases hl:l < m<;>simp[hl]<;>split<;>split<;>omega) j
 have h6:∀j,z6 (add (land a h) (land a t)) j =
     z6 (land a h) j+z6 (land a t) j:=fun j =>
   iq (fun l=>by rw[h1 l,h2 l];by_cases hl:l < m<;>simp[hl]<;>split<;>split<;>omega) j
 have h7:∀j,z6 (add (add (land g b) (land g c)) (add (land a h) (land a t))) j =
     z6 (land g b) j+z6 (land g c) j+(z6 (land a h) j+z6 (land a t) j):=by
   intro j;have h9:∀l,z6 (add (land g b) (land g c)) l+z6 (add (land a h) (land a t)) l < 64:=by
     intro l;rw[h5 l,h6 l,hL l,h0 l,h1 l,h2 l]
     by_cases hl:l < m<;>simp[hl]<;>split<;>split<;>split<;>split<;>omega
   change z6 (_+_) j=_;rw[iq h9 j,h5 j,h6 j]
 have x2:∀j,z6 (land (land a g) (land (lor b c) (lor h t))) j <=
     z6 (add (add (land g b) (land g c)) (add (land a h) (land a t))) j:=by
   intro j;rw[h7 j,h4 j,hL j,h0 j,h1 j,h2 j]
   by_cases e:j < m
   . simp only[e,↓reduceIte];cases d.testBit (6*j)<;>cases d.testBit (6*j+1)<;>cases d.testBit (6*j+2) <;>
      cases d.testBit (6*j+3)<;>cases d.testBit (6*j+4)<;>cases d.testBit (6*j+5)<;>decide
   . simp[e]
 change z6 (_ - _) i=_;rw[pz x2 i,h7 i,h4 i,hL i,h0 i,h1 i,h2 i]
 by_cases hi:i < m
 . simp only[hi,↓reduceIte,v6];omega
 . simp[hi]
lemma q51:∀v1 b:Nat,v1<=3->b<=3 ->
  let u:=lor v1 b
  let hi:=land u 2
  lor hi (lor (lor (land v1 (shiftRight v1 1)) (land b (shiftRight b 1)))
   (land (land u 1) (xor 1 (shiftRight hi 1))))=max v1 b:=by
 intro v1 b h1 h2
 interval_cases v1<;>interval_cases b<;>decide
lemma ya {v:Nat}(d:∀j,z6 v j<=3)(i:Nat):z6 (land v (shiftRight v 1)) i=land (z6 v i) (shiftRight (z6 v i) 1):=by
 apply kL;intro k;rw[kS,kS,kN,qo,qo]
 by_cases c:k < 6
 . simp only[c,↓reduceIte,kN];change (v.testBit (6*i+k)&&(v >>> 1).testBit (6*i+k)) =
     (v.testBit (6*i+k)&&((z6 v i) >>> 1).testBit k)
   rw[kQ,kQ,qo]
   by_cases hk5:k < 5
   . have e:1+k < 6:=(by omega);simp only[e,↓reduceIte]
     have:1+(6*i+k)=6*i+(1+k):=by omega
     rw[this]
   . have g:k=5:=(by omega);subst g;have h:z6 v i < 4:=(by have:=d i;omega);have b:(z6 v i).testBit 5=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le h (by decide));rw[qo] at b;simp only[show 5 < 6 by decide,↓reduceIte] at b;simp[b]
 . simp[c]
lemma jv {hi:Nat}(c:∀j,z6 hi j=0\/z6 hi j=2)(i:Nat):z6 (land (shiftRight hi 1) (qe m 1)) i=if i < m then shiftRight (z6 hi i) 1 else 0:=by
 rw[v9,v0 m 1 i (by decide)]
 by_cases b:i < m
 . simp only[b,↓reduceIte];apply kL;intro k;rw[kS,kN,qo]
   cases k with
   | zero =>
    simp only[Nat.zero_lt_succ,↓reduceIte,mH,Nat.testBit_one_zero,hV];change (hi >>> 1).testBit (6*i)=((z6 hi i) >>> 1).testBit 0;rw[kQ,kQ,qo]
    simp[mF]
   | succ k' =>
    rw[qp (by omega),nJ]
    rcases c i with d|e
    . rw[d];simp
    . rw[e];change false=((2 >>> 1:Nat).testBit (k'+1));simp[qp (by omega:k'+1≠0)]
 . simp[b,kS]
lemma kh (sh1 m w i:Nat):z6 (yg sh1 (qe m 1) (qe m 2) w) i=if i < m then zq (w.testBit (sh1+6*i)) (w.testBit (sh1+6*i+1)) (w.testBit (sh1+6*i+2)) (w.testBit (sh1+6*i+3)) (w.testBit (sh1+6*i+4)) (w.testBit (sh1+6*i+5)) else 0:=by
 unfold yg;simp only[v5];set g:=shiftRight w sh1;have h9:∀k,g.testBit k=w.testBit (sh1+k):=fun k=>by
   change (w >>> sh1).testBit k=_;rw[kQ,mF]
 set a:=land g (qe m 1);set b:=land (shiftRight g 1) (qe m 1);set c:=land (shiftRight g 2) (qe m 1);set d:=land (shiftRight g 3) (qe m 1);set e:=land (shiftRight g 4) (qe m 1);set f:=land (shiftRight g 5) (qe m 1);set nd:=xor (qe m 1) d;set ne:=xor (qe m 1) e;set nf:=xor (qe m 1) f;set na:=xor (qe m 1) a;set nb:=xor (qe m 1) b;set nc:=xor (qe m 1) c;set v1:=sub (add (add (land nd b) (land nd c)) (add (land a ne) (land a nf)))
         (land (land a nd) (land (lor b c) (lor ne nf)))
 set h:=sub (add (add (land d nb) (land d nc)) (add (land na e) (land na f)))
         (land (land na d) (land (lor nb nc) (lor e f)))
 have x2:v1=qi (qe m 1) g:=by unfold qi;simp only[v5];rfl
 have h0:∀j,z6 v1 j=if j < m then
     v6 (g.testBit (6*j)) (g.testBit (6*j+1)) (g.testBit (6*j+2))
        (g.testBit (6*j+3)) (g.testBit (6*j+4)) (g.testBit (6*j+5)) else 0:=by
   intro j;rw[x2,yy]
 have x3:h=qi (qe m 1) (xor g (2 ^ (6*m) - 1)):=by
   have v:∀s,s < 6->land (shiftRight (xor g (2 ^ (6*m) - 1)) s) (qe m 1) =
       xor (qe m 1) (land (shiftRight g s) (qe m 1)):=by
     intro s hs;apply wg;intro j;rw[wc,rj,v0 m 1 j (by decide),wc]
     by_cases t:j < m
     . have a1:6*j+s < 6*m:=(by omega);simp only[t,↓reduceIte,kT,kP,kK,a1,decide_true];cases g.testBit (6*j+s)<;>decide
     . simp[t]
   have a2:land (xor g (2 ^ (6*m) - 1)) (qe m 1) =
       xor (qe m 1) (land g (qe m 1)):=by
     have:=v 0 (by decide);simpa using this
   have h3:∀x,xor (qe m 1) (xor (qe m 1) x)=x:=by
     intro x;apply kL;intro k;rw[kT,kT,kP,kP]
     cases (qe m 1).testBit k<;>cases x.testBit k<;>decide
   unfold qi;simp only[v5];rw[a2,v 1 (by decide),v 2 (by decide),v 3 (by decide),v 4 (by decide),v 5 (by decide),h3,h3,h3]
 have h4:∀j,z6 h j=if j < m then
     v6 (!(g.testBit (6*j))) (!(g.testBit (6*j+1))) (!(g.testBit (6*j+2)))
        (!(g.testBit (6*j+3))) (!(g.testBit (6*j+4))) (!(g.testBit (6*j+5))) else 0:=by
   intro j;rw[x3,yy]
   by_cases t:j < m
   . simp only[t,↓reduceIte,kT,kP,kK];simp only[show 6*j < 6*m by omega,show 6*j+1 < 6*m by omega,show 6*j+2 < 6*m by omega,show 6*j+3 < 6*m by omega,show 6*j+4 < 6*m by omega,show 6*j+5 < 6*m by omega,decide_true,mK]
   . simp[t]
 have h5:∀j,z6 v1 j<=3:=fun j=>by
   rw[h0 j];split;exact yr _ _ _ _ _ _;omega
 have h6:∀j,z6 h j<=3:=fun j=>by
   rw[h4 j];split;exact yr _ _ _ _ _ _;omega
 set u:=lor v1 h;set hi:=land u (qe m 2);have h7:∀j,z6 hi j=if j < m then land (lor (z6 v1 j) (z6 h j)) 2 else 0:=by
   intro j;rw[v9,wb,v0 m 2 j (by decide)]
   by_cases t:j < m<;>simp[t,kS]
 have b0:∀j,z6 hi j=0\/z6 hi j=2:=by
   intro j;rw[h7 j]
   split
   . have h1:=h5 j;have h2:=h6 j;generalize z6 v1 j=x at h1;generalize z6 h j=y at h2
     interval_cases x<;>interval_cases y<;>decide
   . left;rfl
 have b1:z6 (land (land u (qe m 1)) (xor (qe m 1) (shiftRight hi 1))) i =
     if i < m then land (land (lor (z6 v1 i) (z6 h i)) 1) (xor 1 (shiftRight (z6 hi i) 1)) else 0:=by
   have b3:land (land u (qe m 1)) (xor (qe m 1) (shiftRight hi 1)) =
       land (land u (qe m 1)) (xor (qe m 1) (land (shiftRight hi 1) (qe m 1))):=by
     apply kL;intro k;simp only[kS,kT,kN,kP];cases (qe m 1).testBit k<;>simp
   rw[b3,v9,v9,wb,rj,v0 m 1 i (by decide),jv (m:=m) b0 i]
   by_cases z:i < m<;>simp[z,kS]
 rw[wb,wb,wb,ya h5 i,ya h6 i,b1,h7 i]
 by_cases z:i < m
 . simp only[z,↓reduceIte];have h8:=q51 (z6 v1 i) (z6 h i) (h5 i) (h6 i);simp only at h8;rw[h8,h0 i,h4 i]
   simp only[z,↓reduceIte,h9,zq];have c2:sh1+(6*i+1)=sh1+6*i+1:=by omega
   have c3:sh1+(6*i+2)=sh1+6*i+2:=(by omega);have d1:sh1+(6*i+3)=sh1+6*i+3:=(by omega);have d2:sh1+(6*i+4)=sh1+6*i+4:=(by omega);have e0:sh1+(6*i+5)=sh1+6*i+5:=(by omega);rw[c2,c3,d1,d2,e0]
 . simp only[z,↓reduceIte,h0 i,h4 i];decide
lemma q47 {α:Type} (f : α->Nat)(m:Nat) (e:∀x i,z6 (f x) i<=(if i < m then 3 else 0)) (b:List α)(hlen:b.length<=11)(i:Nat):z6 (b.foldr (fun x acc=>add (f x) acc) 0) i=(b.map fun x=>z6 (f x) i).sum/\(b.map fun x=>z6 (f x) i).sum<=if i < m then 3*b.length else 0:=by
 induction b generalizing i with
 | nil=>simp[z6]
 | cons a t ih =>
  simp only[kD] at hlen;have g:∀j,z6 (t.foldr (fun x acc=>add (f x) acc) 0) j =
     (t.map fun x=>z6 (f x) j).sum /\
     (t.map fun x=>z6 (f x) j).sum<=if j < m then 3*t.length else 0:=
    fun j=>ih (by omega) j
  have h:∀j,z6 (f a) j+z6 (t.foldr (fun x acc=>add (f x) acc) 0) j < 64:=by
    intro j;have s:=e a j;have⟨c,d⟩:=g j;rw[c]
    by_cases u:j < m<;>simp only[u,↓reduceIte] at s d<;>omega
  simp only[kG,kB,jN,kD];have v:=iq h i;have y:=e a i;have⟨c,d⟩:=g i;refine⟨?_,?_⟩
  . change z6 (_+_) i=_;rw[v,c]
  . by_cases hi:i < m<;>simp only[hi,↓reduceIte] at y d ⊢<;>omega
lemma ky (S m:Nat)(c:∀i,z6 S i<=if i < m then 33 else 0)(d:∀i < m,3<=z6 S i):beq (land (add S (qe m 29)) (qe m 32)) (qe m 32)=true:=by
 rw[nC]
 apply wg;intro i;have e:∀j,z6 S j+z6 (qe m 29) j < 64:=by
   intro j;rw[v0 m 29 j (by decide)]
   have b:=c j;by_cases g:j < m<;>simp only[g,↓reduceIte] at b ⊢<;>omega
 rw[v9]
 change land (z6 (S+qe m 29) i) (z6 (qe m 32) i)=z6 (qe m 32) i;rw[iq e i,v0 m 29 i (by decide),v0 m 32 i (by decide)]
 by_cases hi:i < m
 . simp only[hi,↓reduceIte];have b:=c i;simp only[hi,↓reduceIte] at b;have hge:=d i hi;have h:32<=z6 S i+29:=by omega
   have s:z6 S i+29 < 64:=(by omega);generalize z6 S i+29=v at h s
   interval_cases v<;>decide
 . simp[hi,kS]
def j5 (n c:Nat):Nat->Nat->M
 | 0,_=>[]
 | m+1,idx =>
  let b:=if ble n 7 then 7 else 8
  let d:=if ble n 7 then 127 else 255
  land (shiftRight c (mul b idx)) d::j5 n c m (add idx 1)
lemma q32 (n c m b:Nat):(j5 n c m b).length=m:=by
 induction m generalizing b with
 | zero=>rfl
 | succ m ih=>simp[j5,ih]
def ee (n b shTT:Nat):M:=j5 n b shTT 0
def e8 (n b shTT:Nat):M:=ee n b shTT++range (2 ^ n)
lemma jj (n b shTT:Nat):(ee n b shTT).length=shTT:=
 q32 n b shTT 0
lemma zl (n b shTT:Nat):(e8 n b shTT).length=shTT+2 ^ n:=by simp[e8,jj]
structure gX (n:Nat) (f:Z n) (rp:Nat) (c:Cfg):Prop where
 fT:c.fE=2*c.k
 fU:c.fE<=c.fF
 fV:c.fF<=c.fH
 fW:(c.fF - c.fE) % 6=0
 fX:(c.fH - c.fF) % 6=0
 fY:c.fJ=2 ^ (c.fH+2 ^ n) - 1
 fZ:c.fK=s8 (e8 n rp c.fH) f
 gA:c.fL=2 ^ c.k - 1
 gB:c.fM=2 ^ (6*((c.fF - c.fE) / 6)) - 1
 gC:c.m0=qe ((c.fF - c.fE) / 6) 1
 gD:c.fN=qe ((c.fF - c.fE) / 6) 29
 gE:c.fP=qe ((c.fF - c.fE) / 6) 32
 gF:c.m1=qe ((c.fH - c.fF) / 6) 1
 gH:c.fQ=qe ((c.fH - c.fF) / 6) 2
 gJ:c.fR=qe ((c.fH - c.fF) / 6) 29
 gK:c.fS=qe ((c.fH - c.fF) / 6) 32
 gL:∀i < c.k,
  f (q1 n ((e8 n rp c.fH).getD i 0))=false /\
  f (q1 n ((e8 n rp c.fH).getD (c.k+i) 0))=true
 gM:∀i < (c.fF - c.fE) / 6,
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i+1) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i+2) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i+3) 0))=false /\
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i+4) 0))=false /\
  f (q1 n ((e8 n rp c.fH).getD (c.fE+6*i+5) 0))=false
 gN:∀i < (c.fH - c.fF) / 6,
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i+1) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i+2) 0))=true /\
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i+3) 0))=false /\
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i+4) 0))=false /\
  f (q1 n ((e8 n rp c.fH).getD (c.fF+6*i+5) 0))=false
def w3 (n:Nat)(f:Z n)(e:Nat)(c:Cfg):Q:=
 let d:=(c.fF - c.fE) / 6
 let b:=(c.fH - c.fF) / 6
 beq c.fE (2*c.k) &&
 ble c.fE c.fF &&
 ble c.fF c.fH &&
 beq ((c.fF - c.fE) % 6) 0 &&
 beq ((c.fH - c.fF) % 6) 0 &&
 beq c.fJ (2 ^ (c.fH+2 ^ n) - 1) &&
 beq c.fK (s8 (e8 n e c.fH) f) &&
 beq c.fL (2 ^ c.k - 1) &&
 beq c.fM (2 ^ (6*d) - 1) &&
 beq c.m0 (qe d 1) &&
 beq c.fN (qe d 29) &&
 beq c.fP (qe d 32) &&
 beq c.m1 (qe b 1) &&
 beq c.fQ (qe b 2) &&
 beq c.fR (qe b 29) &&
 beq c.fS (qe b 32) &&
 beq (land c.fK c.fL) 0 &&
 beq (land (shiftRight c.fK c.k) c.fL) c.fL &&
 beq (land (shiftRight c.fK c.fE) c.fM) (qe d 7) &&
 beq (land (shiftRight c.fK c.fF) (2 ^ (6*b) - 1)) (qe b 7)
lemma qm {n:Nat}(b:M)(f:Z n){c:Nat}(h:c < b.length):(s8 b f).testBit c=f (q1 n (b.getD c 0)):=by rw[z8,jK h,jL _ _ h]
lemma jn (n:Nat)(f:Z n)(d:Nat)(c:Cfg)(h:w3 n f d c=true):gX n f d c:=by
 unfold w3 at h;simp only[jY,nC,nA] at h;rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,x⟩,t⟩,y⟩,hm0⟩,h9⟩,x2⟩,x3⟩,a1⟩,a2⟩,b0⟩,b1⟩,b3⟩,c2⟩,c3⟩
 have hlen:(e8 n d c.fH).length=c.fH+2 ^ n:=zl n d c.fH;have u:∀v < c.fH,c.fK.testBit v=f (q1 n ((e8 n d c.fH).getD v 0)):=by intro v d1;rw[x,qm _ _ (by rw[hlen];exact Nat.lt_add_right (2 ^ n) d1)]
 have h0:∀(e m:Nat),e+6*m<=c.fH ->
     land (shiftRight c.fK e) (2 ^ (6*m) - 1)=qe m 7 ->
     ∀i < m,
      f (q1 n ((e8 n d c.fH).getD (e+6*i) 0))=true /\
      f (q1 n ((e8 n d c.fH).getD (e+6*i+1) 0))=true /\
      f (q1 n ((e8 n d c.fH).getD (e+6*i+2) 0))=true /\
      f (q1 n ((e8 n d c.fH).getD (e+6*i+3) 0))=false /\
      f (q1 n ((e8 n d c.fH).getD (e+6*i+4) 0))=false /\
      f (q1 n ((e8 n d c.fH).getD (e+6*i+5) 0))=false:=by
   intro e m hbound d2 i hi;have j:∀g < 6,f (q1 n ((e8 n d c.fH).getD (e+6*i+g) 0))=(7:Nat).testBit g:=by
     intro g e0;have b:=congrArg (fun z=>z6 z i) d2;rw[v0 m 7 i (by decide)] at b;simp only[hi,↓reduceIte] at b;have s:=congrArg (fun z=>z.testBit g) b;rw[qo] at s;simp only[e0,↓reduceIte,kS,kN,kK,show 6*i+g < 6*m by omega,decide_true,hV] at s;change (c.fK >>> e).testBit (6*i+g)=_ at s;rw[kQ,<- mG] at s;rw[<- u (e+6*i+g) (by omega)]
     exact s
   exact⟨by simpa using j 0 (by decide),j 1 (by decide),j 2 (by decide),j 3 (by decide),j 4 (by decide),j 5 (by decide)⟩
 refine⟨h3,h4,h5,h6,h7,h8,x,t,y,hm0,h9,x2,x3,a1,a2,b0,?_,?_,?_⟩
 . intro i hi;constructor
   . have b:=congrArg (fun z=>z.testBit i) b1;rw[kS,kN,t,kK,kU] at b;simp only[hi,decide_true,hV] at b;rw[<- u i (by omega)];exact b
   . have b:=congrArg (fun z=>z.testBit i) b3;rw[kS,kN,t,kK] at b;simp only[hi,decide_true,hV] at b;change (c.fK >>> c.k).testBit i=true at b;rw[kQ] at b;rw[<- u (c.k+i) (by omega)];exact b
 . apply h0 c.fE ((c.fF - c.fE) / 6) (by omega)
   rw[<- y];exact c2
 . apply h0 c.fF ((c.fH - c.fF) / 6) (by omega) c3
def gW {α:Type} (b:List (α×Nat)):Prop:=∀p∈b,p.2<=3
lemma gW.perm {α:Type} {b c:List (α×Nat)}(d:b.Perm c)(h:gW b):gW c:=
 fun p hm=>h p (d.symm.subset hm)
lemma gV.inv_zero {α:Type} {inv : α->α}{meet join : α->α->α}{zero one c : α}{d:List (α×Nat)}(h:gV inv meet join zero one c 0 d):∃tg,d=[(c,tg)]:=by
 generalize b:(0:Nat)=s at h
 induction h with
 | done tg=>exact⟨tg,rfl⟩
 | perm e _ ih=>obtain⟨tg,rfl⟩:=ih b;exact⟨tg,List.perm_singleton.1 e.symm⟩
 | uNot _ _ _ _ _ _ _ _ _=>cases b
 | bOr _ _ _ _ _ _ _ _ _ _ _ _=>cases b
 | bAnd _ _ _ _ _ _ _ _ _ _ _ _=>cases b
lemma gV.inv_succ {α:Type} {inv : α->α}{meet join : α->α->α}{zero one x2 : α}{s:Nat}{ws:List (α×Nat)} (h:gV inv meet join zero one x2 (s+1) ws):(∃a ta r d,ws.Perm ((a,ta)::r)/\ta≠1/\ta≠2/\(ta=3->d=false)/\inv a≠zero/\inv a≠one/\inv a≠a/\(∀x∈r,x.1≠inv a)/\gV inv meet join zero one x2 s ((inv a,if ta=3 then 2 else 0)::qk d (a,0) r))\/(∃a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\ta≠2/\tb≠2/\(ta=1->ka=false)/\(tb=1->kb=false)/\join a b≠zero/\join a b≠one/\join a b≠a/\join a b≠b/\(∀x∈r,x.1≠join a b)/\gV inv meet join zero one x2 s ((join a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)))\/(∃a ta b tb r ka kb,ws.Perm ((a,ta)::(b,tb)::r)/\ta≠1/\tb≠1/\(ta≠0->ka=false)/\(tb≠0->kb=false)/\meet a b≠zero/\meet a b≠one/\meet a b≠a/\meet a b≠b/\(∀x∈r,x.1≠meet a b)/\gV inv meet join zero one x2 s ((meet a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r))):=by
 generalize e:s+1=s' at h
 induction h with
 | done _=>cases e
 | perm c _ ih =>
  rcases ih e with ⟨a,ta,r,d,c',g⟩|⟨a,ta,b,tb,r,ka,kb,c',g⟩|⟨a,ta,b,tb,r,ka,kb,c',g⟩
  . exact Or.inl ⟨a,ta,r,d,c.symm.trans c',g⟩
  . exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,c.symm.trans c',g⟩)
  . exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,c.symm.trans c',g⟩)
 | @uNot s0 a ta r d i j t u v y z h0 _ =>
  cases e
  exact Or.inl ⟨a,ta,r,d,mP _,i,j,t,u,v,y,z,h0⟩
 | @bOr s0 a ta b tb r ka kb i j t u v y z h8 h9 h0 _ =>
  cases e
  exact Or.inr (Or.inl ⟨a,ta,b,tb,r,ka,kb,mP _,i,j,t,u,v,y,z,h8,h9,h0⟩)
 | @bAnd s0 a ta b tb r ka kb i j t u v y z h8 h9 h0 _ =>
  cases e
  exact Or.inr (Or.inr ⟨a,ta,b,tb,r,ka,kb,mP _,i,j,t,u,v,y,z,h8,h9,h0⟩)
lemma pc {α:Type} {d:List α}{a : α}{r:List α} (e:d.Perm (a::r)):∃b c,d=b++a::c/\r.Perm (b++c):=by
 have h:a∈d:=e.symm.subset (by simp);obtain⟨b,c,g⟩:=List.append_of_mem h;refine⟨b,c,g,?_⟩
 rw[g] at e;exact (List.perm_cons a).1 (e.symm.trans mE)
lemma lx {α:Type} {h:List α}{a b : α}{r:List α} (u:h.Perm (a::b::r)):(∃d c e,h=d++a::c++b::e/\r.Perm (d++c++e))\/(∃d c e,h=d++b::c++a::e/\r.Perm (d++c++e)):=by
 obtain⟨p1,s1,j,g⟩:=pc u;have v:b∈p1++s1:=g.subset (by simp);rcases jD.1 v with x|y
 . obtain⟨d,c,s⟩:=List.append_of_mem x;right;refine⟨d,c,s1,by rw[j,s,kA,kZ],?_⟩
   rw[s,kA] at g;have i:(d++b::(c++s1)).Perm (b::(d++(c++s1))):=mE;have z:=(List.perm_cons b).1 (g.trans i);simpa[kA] using z
 . obtain⟨c,e,t⟩:=List.append_of_mem y;left;refine⟨p1,c,e,by simp[j,t,kA],?_⟩
   rw[t] at g;have i:((p1++c)++b::e).Perm (b::((p1++c)++e)):=mE;rw[<- kA] at g;exact (List.perm_cons b).1 (g.trans i)
lemma z4 {α:Type} (k:Q)(a : α)(r:List α)(x : α):x∈qk k a r↔(k=true/\x=a)\/x∈r:=by cases k<;>simp[qk]
abbrev aR (n b:Nat)(c:Cfg):=e8 n b c.fH
abbrev TR {n:Nat}(f:u6 n):=gV (hC (n:=n)) hE hG (fun _=>false) (fun _=>true) f
lemma TR.toRun {n s:Nat}{f:Z n}{c:X n}(h:TR f s c):Run (hC (n:=n)) hE hG f s (c.map fst):=by
 induction h with
 | done _=>exact Run.done
 | perm d _ ih=>exact Run.perm (d.map fst) ih
 | @uNot _ a ta r save _ _ _ _ _ _ _ _ ih =>
  have e:(((hC a,if ta=3 then 2 else 0)::qk save (a,0) r).map fst) =
    (if true then hC a else a)::qk save a (r.map fst):=by cases save<;>simp[qk]
  rw[e] at ih;exact Run.one true save ih
 | @bOr _ a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((hG a b,0)::qk ka (a,if ta=3 then 1 else 0) (qk kb (b,if tb=3 then 1 else 0) r)).map fst) =
    (if false then hE a b else hG a b)::qk ka a (qk kb b (r.map fst)):=by
   cases ka<;>cases kb<;>simp[qk]
  rw[e] at ih;exact Run.two false ka kb ih
 | @bAnd _ a ta b tb r ka kb _ _ _ _ _ _ _ _ _ _ ih =>
  have e:(((hE a b,if ta=3\/tb=3 then 1 else 0)::qk ka (a,0) (qk kb (b,0) r)).map fst) =
    (if true then hE a b else hG a b)::qk ka a (qk kb b (r.map fst)):=by
   cases ka<;>cases kb<;>simp[qk]
  rw[e] at ih;exact Run.two true ka kb ih
lemma sx {n:Nat}{f:Z n}{c:List (Z n)} (d:Run (hC (n:=n)) hE hG f 0 c):c=[f]:=by
 generalize b:0=s at d
 induction d using Run.fold with
 | done=>rfl
 | perm e _ ih=>exact List.perm_singleton.1 ((ih b) ▸ e.symm)
 | one _ _ _ _=>cases b
 | two _ _ _ _ _=>cases b
lemma ux {n:Nat}{f:Z n}{s:Nat}{j:List (Z n)} (t:Run (hC (n:=n)) hE hG f s j) {x y:F n} (hsep:f x≠f y):∃g∈j,g x≠g y:=by
 induction t using Run.fold with
 | done=>exact⟨f,by simp,hsep⟩
 | perm u _ ih=>obtain⟨g,c,d⟩:=ih;exact⟨g,u.mem_iff.1 c,d⟩
 | @one _ a r neg save _ ih =>
  obtain⟨g,c,d⟩:=ih;rcases kC.1 c with rfl|c
  . refine⟨a,by simp,fun v=>d ?_⟩;cases neg<;>simp[hC,v]
  . rcases (z4 _ _ _ _).1 c with ⟨_,e⟩|c
    . exact⟨g,by simp[e],d⟩
    . exact⟨g,hX _ c,d⟩
 | @two _ a b r conj ka kb _ ih =>
  obtain⟨g,c,d⟩:=ih;rcases kC.1 c with rfl|c
  . by_cases h:a x≠a y
    . exact⟨a,by simp,h⟩
    . by_cases i:b x≠b y
      . exact⟨b,hX _ (by simp),i⟩
      . push Not at h i;exfalso;apply d;cases conj<;>simp[hE,hG,h,i]
  . rcases (z4 _ _ _ _).1 c with ⟨_,e⟩|z
    . exact⟨g,by simp[e],d⟩
    . rcases (z4 _ _ _ _).1 z with ⟨_,h0⟩|h1
      . exact⟨g,hX _ (by simp[h0]),d⟩
      . exact⟨g,hX _ (hX _ h1),d⟩
lemma su {n:Nat}{a b:Z n}{r:List (Z n)}{e i j:Q}{u v:F n} (h:∃g∈(if e then hE a b else hG a b)::qk i a (qk j b r),g u=false/\g v=true):∃g∈a::b::r,g u=false/\g v=true:=by
 obtain⟨g,s,c,d⟩:=h;rcases kC.1 s with rfl|t
 . cases e
   . simp only[jV,↓reduceIte,hG,nE,jX] at c d;rcases d with x|y
     . exact⟨a,by simp,c.1,x⟩
     . exact⟨b,by simp,c.2,y⟩
   . simp only[↓reduceIte,hE,nF,jY] at c d;rcases c with z|h0
     . exact⟨a,by simp,z,d.1⟩
     . exact⟨b,by simp,h0,d.2⟩
 . rcases (z4 _ _ _ _).1 t with ⟨_,h1⟩|h2
   . exact⟨g,by simp[h1],c,d⟩
   . rcases (z4 _ _ _ _).1 h2 with ⟨_,h3⟩|h4
     . exact⟨g,by simp[h3],c,d⟩
     . exact⟨g,by simp[h4],c,d⟩
lemma sv {n:Nat}{f:Z n}{s:Nat}{d:List (Z n)} (j:Run (hC (n:=n)) hE hG f s d) (hlen:d.length=s+1):∀u v:F n,f u=false->f v=true->∃g∈d,g u=false/\g v=true:=by
 induction j using Run.fold with
 | done=>intro u v b c;exact⟨f,by simp,b,c⟩
 | perm i _ ih=>intro u v b c;obtain⟨g,t,x,y⟩:=ih (by rw[i.length_eq];exact hlen) u v b c;exact⟨g,i.mem_iff.1 t,x,y⟩
 | one neg save e _=>have h:=oy e;cases save<;>simp[qk] at hlen h<;>omega
 | two conj ka kb e ih =>
  have h:=oy e;cases ka<;>cases kb<;>simp[qk] at hlen h<;>try omega
  intro u v b c;exact su (ih (by simp[qk];omega) u v b c)
lemma dm {n:Nat}{f:Z n}{s:Nat}{c:List (Z n)} (j:Run (hC (n:=n)) hE hG f s c) (hlen:c.length=s+1) (r0 r1 r2 r3 r4 r5:F n) (h0:f r0=true) (h1:f r1=true) (h2:f r2=true) (h3:f r3=false) (h4:f r4=false) (h5:f r5=false):3<=(c.map fun g=>v6 (g r0) (g r1) (g r2) (g r3) (g r4) (g r5)).sum:=by
 induction j using Run.fold with
 | done=>simp[h0,h1,h2,h3,h4,h5,xp]
 | perm h _ ih=>rw[<- (h.map _).sum_eq];exact ih (by rw[h.length_eq];exact hlen)
 | one neg save d _=>have e:=oy d;cases save<;>simp[qk] at hlen e<;>omega
 | @two s a b r conj ka kb d ih =>
  have e:=oy d;cases ka<;>cases kb<;>simp[qk] at hlen e<;>try omega
  have i:=ih (by simp[qk];omega);cases conj
  . simp only[qk,jV,↓reduceIte,kB,jN,hG] at i ⊢
    have:=w4 (a r0) (a r1) (a r2) (a r3) (a r4) (a r5) (b r0) (b r1) (b r2) (b r3) (b r4) (b r5);omega
  . simp only[qk,jV,↓reduceIte,kB,jN,hE] at i ⊢
    have:=kl (a r0) (a r1) (a r2) (a r3) (a r4) (a r5) (b r0) (b r1) (b r2) (b r3) (b r4) (b r5);omega
lemma aj {n:Nat}{f:Z n}{s:Nat}{ws:List (Z n)} (hr:Run (hC (n:=n)) hE hG f s ws) (hlen:ws.length=s):(∀u v:F n,f u=false->f v=true->∃g∈ws,g u=false/\g v=true)\/(∀r0 r1 c d e h:F n,f r0=true->f r1=true->f c=true->f d=false->f e=false->f h=false->3<=(ws.map fun g=>zq (g r0) (g r1) (g c) (g d) (g e) (g h)).sum):=by
 induction hr using Run.fold with
 | done=>simp at hlen
 | perm hp _ ih =>
  rcases ih (by rw[hp.length_eq];exact hlen) with h7|h8
  . left;intro u v y j;obtain⟨g,hm,i,z⟩:=h7 u v y j;exact⟨g,hp.mem_iff.1 hm,i,z⟩
  . right;intro r0 r1 c d e h h0 i z h3 h4 h5;rw[<- (hp.map _).sum_eq];exact h8 r0 r1 c d e h h0 i z h3 h4 h5
 | @one s a r neg save h6 _ =>
  have h9:=oy h6;cases save
  . right;intro r0 r1 c d e h h0 i z h3 h4 h5;have j:=dm h6 (by simp[qk] at hlen ⊢;omega) r0 r1 c d e h h0 i z h3 h4 h5;have x2:∀l:List (Z n),
        (l.map fun g=>v6 (g r0) (g r1) (g c) (g d) (g e) (g h)).sum <=
        (l.map fun g=>zq (g r0) (g r1) (g c) (g d) (g e) (g h)).sum:=by
      intro l;induction l with
      | nil=>simp
      | cons x t iht=>simp only[kB,jN];have:=k7 (x r0) (x r1) (x c) (x d) (x e) (x h);omega
    have hs:=le_trans j (x2 _);cases neg<;>simp only[qk,jV,↓reduceIte,kB,jN,hC,jp] at hs ⊢<;>exact hs
  . simp[qk] at hlen h9;omega
 | @two s a b r conj ka kb h6 ih =>
  have h9:=oy h6;cases ka<;>cases kb
  . rcases ih (by simp[qk] at hlen ⊢;omega) with h7|h8
    . left;intro u v y j;exact su (h7 u v y j)
    . right;intro r0 r1 c d e h h0 i z h3 h4 h5;have i:=h8 r0 r1 c d e h h0 i z h3 h4 h5;cases conj
      . simp only[qk,jV,↓reduceIte,kB,jN,hG] at i ⊢
        have:=q14 (a r0) (a r1) (a c) (a d) (a e) (a h) (b r0) (b r1) (b c) (b d) (b e) (b h);omega
      . simp only[qk,jV,↓reduceIte,kB,jN,hE] at i ⊢
        have:=je (a r0) (a r1) (a c) (a d) (a e) (a h) (b r0) (b r1) (b c) (b d) (b e) (b h);omega
  . left;intro u v y j;exact su (sv h6 (by simp[qk] at hlen ⊢;omega) u v y j)
  . left;intro u v y j;exact su (sv h6 (by simp[qk] at hlen ⊢;omega) u v y j)
  . simp[qk] at hlen h9;omega
lemma qz {a b:Nat}(h:a=b):beq a b=true:=Eq.mpr nC h
lemma q0 (a:Nat):beq a a=true:=Eq.mpr nC rfl
lemma q2 {a b:Nat}(h:a≠b):beq a b=false:=by
 cases c:beq a b
 . rfl
 . exact absurd (Eq.mp nC c) h
lemma y3 {a b:Nat}(h:beq a b=false):a≠b:=
 fun e=>by subst e;rw[q0] at h;cases h
lemma zh {a b:Nat}:(beq a b=false)↔a≠b:=
 ⟨y3,q2⟩
lemma q4 {b e:Q}(h:e=true):(if b=true then true else e)=true:=by cases b<;>simp[h]
lemma q5 {b e:Q}(h:b=true):(if b=true then true else e)=true:=by rw[h];rfl
lemma v8 (a b:Nat):add a b=a+b:=rfl
def e6 {n:Nat}(b:M)(c:X n):J:=
 c.map fun p=>(s8 b p.1,p.2)
abbrev eW {n:Nat}(b:Nat)(c:Cfg) (d:List (u6 n×Nat)):=e6 (aR n b c) d
abbrev eL {n:Nat}(b:Nat)(c:Cfg)(g:u6 n):=s8 (aR n b c) g
def u2 (n:Nat)(b:X n):J:=
 b.map fun p=>(u9 n p.1,p.2)
lemma qy {n:Nat}(b:M)(p:Z n×Nat)(c:X n):e6 b (p::c)=(s8 b p.1,p.2)::e6 b c:=rfl
lemma pd {n:Nat}(p:Z n×Nat)(b:X n):u2 n (p::b)=(u9 n p.1,p.2)::u2 n b:=rfl
lemma qc {n:Nat}(c:M)(a b:Z n):s8 c (hG a b)=lor (s8 c a) (s8 c b):=xg c a b
lemma q9 {n:Nat}(c:M)(a b:Z n):s8 c (hE a b)=land (s8 c a) (s8 c b):=xh c a b
lemma jf {n:Nat}(b:M)(a:Z n):s8 b (hC a)=xor (s8 b a) (2 ^ b.length - 1):=ix b a
lemma qv {n:Nat}{f:Z n}{b:Nat}{c:Cfg}(d:gX n f b c)(a:Z n):eL b c (hC a)=xor (eL b c a) c.fJ:=by unfold eL;rw[ix,zl,<- d.fY]
def wi (c:Cfg)(w:Nat):Nat:=land w c.fL
def tx (c:Cfg)(w:Nat):Nat:=land (shiftRight w c.k) c.fL
def wC (c:Cfg)(w:Nat):Nat:=xor (wi c w) (tx c w)
def wU (c:Cfg)(w:Nat):Nat:=land (wC c w) (tx c w)
def sc (c:Cfg)(w:Nat):Nat:=land (shiftRight w c.fE) c.fM
def th (c:Cfg)(w:Nat):Nat:=qi c.m0 (sc c w)
def dg (c:Cfg)(w:Nat):Nat:=yg c.fF c.m1 c.fQ w
def yx (c:Cfg)(b:J):Nat:=b.foldr (fun p acc=>lor (wC c p.1) acc) 0
def v4 (c:Cfg)(b:J):Nat:=b.foldr (fun p acc=>lor (wU c p.1) acc) 0
def zf (c:Cfg)(b:J):Nat:=b.foldr (fun p acc=>add (th c p.1) acc) 0
def va (c:Cfg)(b:J):Nat:=b.foldr (fun p acc=>add (dg c p.1) acc) 0
lemma qq (a b d:Nat):lor (lor a b) d=lor a (lor b d):=by apply kL;intro i;simp[kR,kM,nG]
lemma q7 (a b:Nat):lor a b=lor b a:=by apply kL;intro i;simp[kR,kM,Bool.or_comm]
lemma q46 (a:Nat):lor 0 a=a:=by apply kL;intro i;simp[kR,kM]
lemma yp (c:Cfg)(p:K)(b:J):yx c (p::b)=lor (wC c p.1) (yx c b):=rfl
lemma vo (c:Cfg)(p:K)(b:J):v4 c (p::b)=lor (wU c p.1) (v4 c b):=rfl
lemma k0 (c:Cfg)(p:K)(b:J):zf c (p::b)=add (th c p.1) (zf c b):=rfl
lemma w1 (c:Cfg)(p:K)(b:J):va c (p::b)=add (dg c p.1) (va c b):=rfl
lemma vc (c:Cfg)(b d:J):yx c (b++d)=lor (yx c b) (yx c d):=by induction b with|nil=>simp[yx,q46]|cons a t ih=>simp only[kZ,yx,kG] at ih ⊢;rw[ih,qq]
lemma zu (c:Cfg)(b d:J):v4 c (b++d)=lor (v4 c b) (v4 c d):=by induction b with|nil=>simp[v4,q46]|cons a t ih=>simp only[kZ,v4,kG] at ih ⊢;rw[ih,qq]
lemma zy (c:Cfg)(b d:J):zf c (b++d)=add (zf c b) (zf c d):=by induction b with|nil=>simp[zf,v8]|cons a t ih=>simp only[kZ,zf,kG,v8] at ih ⊢;omega
lemma y6 (c:Cfg)(b d:J):va c (b++d)=add (va c b) (va c d):=by induction b with|nil=>simp[va,v8]|cons a t ih=>simp only[kZ,va,kG,v8] at ih ⊢;omega
lemma xe (c:Cfg)(b:J)(i:Nat):(yx c b).testBit i=b.any (fun p=>(wC c p.1).testBit i):=by
 induction b with
 | nil=>simp[yx]
 | cons _ _ ih=>simp only[yx,kG,kR,kM,List.any_cons] at ih ⊢;rw[ih]
lemma xf (c:Cfg)(b:J)(i:Nat):(v4 c b).testBit i=b.any (fun p=>(wU c p.1).testBit i):=by
 induction b with
 | nil=>simp[v4]
 | cons _ _ ih=>simp only[v4,kG,kR,kM,List.any_cons] at ih ⊢;rw[ih]
lemma zw {n:Nat}{f:Z n}{b:Nat}{c:Cfg}(d:gX n f b c)(w i:Nat):(wi c w).testBit i=if i < c.k then w.testBit i else false:=by
 unfold wi;rw[kS,kN,d.gA,kK]
 by_cases hi:i < c.k<;>simp[hi]
lemma vl {n:Nat}{f:Z n}{b:Nat}{c:Cfg}(d:gX n f b c)(w i:Nat):(tx c w).testBit i=if i < c.k then w.testBit (c.k+i) else false:=by
 unfold tx;rw[kS,kN,d.gA,kK]
 change ((w >>> c.k).testBit i&&decide (i < c.k))=_;rw[kQ];by_cases hi:i < c.k<;>simp[hi]
lemma vp {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(w i:Nat):(wC c w).testBit i=if i < c.k then (w.testBit i ^^ w.testBit (c.k+i)) else false:=by
 unfold wC;rw[kT,kP,zw b,vl b]
 by_cases hi:i < c.k<;>simp[hi]
lemma vd {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(w i:Nat):(wU c w).testBit i=if i < c.k then (!(w.testBit i)&&w.testBit (c.k+i)) else false:=by
 unfold wU;rw[kS,kN,vp b,vl b]
 by_cases hi:i < c.k
 . simp only[hi,↓reduceIte];cases w.testBit i<;>cases w.testBit (c.k+i)<;>decide
 . simp[hi]
lemma cm {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(a:Nat):wC c (xor a c.fJ)=wC c a:=by
 have h2n:=mL n;have hk_le:2*c.k<=c.fH+2 ^ n:=by have:=b.fT;have:=b.fU;have:=b.fV;omega
 apply kL;intro i;rw[vp b,vp b]
 by_cases hi:i < c.k
 . simp only[hi,↓reduceIte,kT,kP,b.fY,kK,show i < c.fH+2 ^ n by omega,show c.k+i < c.fH+2 ^ n by omega,decide_true,mK];cases a.testBit i<;>cases a.testBit (c.k+i)<;>decide
 . simp[hi]
lemma cq {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(a:Nat):wU c (xor a c.fJ)=land (wC c a) (wi c a):=by
 have h2n:=mL n;have hk_le:2*c.k<=c.fH+2 ^ n:=by have:=b.fT;have:=b.fU;have:=b.fV;omega
 apply kL;intro i;rw[vd b,kS,kN,vp b,zw b]
 by_cases hi:i < c.k
 . simp only[hi,↓reduceIte,kT,kP,b.fY,kK,show i < c.fH+2 ^ n by omega,show c.k+i < c.fH+2 ^ n by omega,decide_true,mK];cases a.testBit i<;>cases a.testBit (c.k+i)<;>decide
 . simp[hi]
lemma iw {n:Nat}{f:Z n}{e:Nat}{c:Cfg}(d:gX n f e c)(a b:Nat):wC c (lor a b)=xor (lor (wi c a) (wi c b)) (lor (tx c a) (tx c b)):=by
 apply kL;intro i;rw[vp d,kT,kR,kR,kR,kP,kM,kM,kM,kM,zw d,zw d,vl d,vl d]
 by_cases hi:i < c.k<;>simp[hi]
lemma kd {n:Nat}{f:Z n}{e:Nat}{c:Cfg}(d:gX n f e c)(a b:Nat):wC c (land a b)=xor (land (wi c a) (wi c b)) (land (tx c a) (tx c b)):=by
 apply kL;intro i;rw[vp d,kT,kS,kS,kS,kP,kN,kN,kN,kN,zw d,zw d,vl d,vl d]
 by_cases hi:i < c.k<;>simp[hi]
lemma cp {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(a:Nat):sc c (xor a c.fJ)=xor (sc c a) c.fM:=by
 have h2n:=mL n;have hbound:c.fE+6*((c.fF - c.fE) / 6)<=c.fH+2 ^ n:=by have:=b.fU;have:=b.fV;have:=b.fW;omega
 apply kL;intro i;unfold sc;simp only[kS,kT,kN,kP,b.gB,kK];change (((a^^^c.fJ) >>> c.fE).testBit i&&decide (i < 6*((c.fF - c.fE) / 6))) =
   (((a >>> c.fE).testBit i&&decide (i < 6*((c.fF - c.fE) / 6))) ^^ decide (i < 6*((c.fF - c.fE) / 6)))
 rw[kQ,kQ,kP,b.fY,kK]
 by_cases hi:i < 6*((c.fF - c.fE) / 6)
 . simp[hi,show c.fE+i < c.fH+2 ^ n by omega]
 . simp[hi]
lemma pq (c:Cfg)(a b:Nat):sc c (lor a b)=lor (sc c a) (sc c b):=by
 apply kL;intro i;unfold sc;simp only[kS,kR,kN,kM];change (((a|||b) >>> c.fE).testBit i&&c.fM.testBit i) =
  (((a >>> c.fE).testBit i&&c.fM.testBit i)||((b >>> c.fE).testBit i&&c.fM.testBit i))
 rw[kQ,kQ,kQ,kM]
 cases a.testBit (c.fE+i)<;>cases b.testBit (c.fE+i)<;>cases c.fM.testBit i<;>decide
lemma we (c:Cfg)(a b:Nat):sc c (land a b)=land (sc c a) (sc c b):=by
 apply kL;intro i;unfold sc;simp only[kS,kN];change (((a&&&b) >>> c.fE).testBit i&&c.fM.testBit i) =
  (((a >>> c.fE).testBit i&&c.fM.testBit i)&&((b >>> c.fE).testBit i&&c.fM.testBit i))
 rw[kQ,kQ,kQ,kN]
 cases a.testBit (c.fE+i)<;>cases b.testBit (c.fE+i)<;>cases c.fM.testBit i<;>decide
lemma ck {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c)(a:Nat):dg c (xor a c.fJ)=dg c a:=by
 have h2n:=mL n;have hbound:c.fF+6*((c.fH - c.fF) / 6)<=c.fH+2 ^ n:=by have:=b.fV;have:=b.fX;omega
 apply wg;intro i;unfold dg;rw[b.gF,b.gH,kh,kh]
 by_cases hi:i < (c.fH - c.fF) / 6
 . simp only[hi,↓reduceIte,kT,kP,b.fY,kK,show c.fF+6*i < c.fH+2 ^ n by omega,show c.fF+6*i+1 < c.fH+2 ^ n by omega,show c.fF+6*i+2 < c.fH+2 ^ n by omega,show c.fF+6*i+3 < c.fH+2 ^ n by omega,show c.fF+6*i+4 < c.fH+2 ^ n by omega,show c.fF+6*i+5 < c.fH+2 ^ n by omega,decide_true,mK,jp]
 . simp[hi]
lemma zz {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c){e:X n}(j:∀u v:F n,f u=false->f v=true->∃p∈e,p.1 u≠p.1 v):yx c (eW d c e)=c.fL:=by
 have h2n:=mL n;have hlen:=zl n d c.fH;have hk_le:2*c.k<=c.fH:=by have:=b.fT;have:=b.fU;have:=b.fV;omega
 apply kL;intro i;rw[xe,b.gA,kK]
 by_cases hi:i < c.k
 . simp only[hi,decide_true,kJ];obtain⟨s,t⟩:=b.gL i hi;obtain⟨p,x,hne⟩:=j _ _ s t;refine⟨(eL d c p.1,p.2),mM.2 ⟨p,x,rfl⟩,?_⟩
   rw[vp b,if_pos hi,qm _ _ (by rw[hlen];omega),qm _ _ (by rw[hlen];omega)]
   cases h1:p.1 (q1 n ((aR n d c).getD i 0)) <;>
    cases h2:p.1 (q1 n ((aR n d c).getD (c.k+i) 0))<;>simp_all
 . simp only[hi,decide_false];rw[jU];intro h;obtain⟨q,_,g⟩:=kJ.1 h;rw[vp b,if_neg hi] at g;cases g
lemma q6 {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(b:gX n f d c){e:X n}(j:∀u v:F n,f u=false->f v=true->∃p∈e,p.1 u=false/\p.1 v=true):v4 c (eW d c e)=c.fL:=by
 have h2n:=mL n;have hlen:=zl n d c.fH;have hk_le:2*c.k<=c.fH:=by have:=b.fT;have:=b.fU;have:=b.fV;omega
 apply kL;intro i;rw[xf,b.gA,kK]
 by_cases hi:i < c.k
 . simp only[hi,decide_true,kJ];obtain⟨s,t⟩:=b.gL i hi;obtain⟨p,x,y,z⟩:=j _ _ s t;refine⟨(eL d c p.1,p.2),mM.2 ⟨p,x,rfl⟩,?_⟩
   rw[vd b,if_pos hi,qm _ _ (by rw[hlen];omega),qm _ _ (by rw[hlen];omega),y,z];rfl
 . simp only[hi,decide_false];rw[jU];intro h;obtain⟨q,_,g⟩:=kJ.1 h;rw[vd b,if_neg hi] at g;cases g
lemma xx {n:Nat} {f:Z n} {b:Nat} {c:Cfg} (h:gX n f b c) (g:Z n) (i:Nat):
   z6 (th c (eL b c g)) i =
    if i < (c.fF - c.fE) / 6 then
     let d:=aR n b c
     v6 (g (q1 n (d.getD (c.fE+6*i) 0)))
      (g (q1 n (d.getD (c.fE+6*i+1) 0)))
      (g (q1 n (d.getD (c.fE+6*i+2) 0)))
      (g (q1 n (d.getD (c.fE+6*i+3) 0)))
      (g (q1 n (d.getD (c.fE+6*i+4) 0)))
      (g (q1 n (d.getD (c.fE+6*i+5) 0)))
    else 0:=by
 have h2n:=mL n
 have hlen:=zl n b c.fH
 have hbound:c.fE+6*((c.fF - c.fE) / 6)<=c.fH:=by
   have:=h.fU;have:=h.fV;have:=h.fW;omega
 unfold th;rw[h.gC,yy]
 by_cases hi:i < (c.fF - c.fE) / 6
 . simp only[hi,↓reduceIte]
   have e:∀j < 6,(sc c (eL b c g)).testBit (6*i+j) =
     g (q1 n ((aR n b c).getD (c.fE+6*i+j) 0)):=by
    intro j hoff;unfold sc
    rw[kS,kN,h.gB,kK]
    simp only[show 6*i+j < 6*((c.fF - c.fE) / 6) by omega,decide_true,hV]
    change ((eL b c g) >>> c.fE).testBit (6*i+j)=_
    rw[kQ,<- mG,qm _ _ (by rw[hlen];omega)]
   rw[show 6*i=6*i+0 by omega,e 0 (by decide),e 1 (by decide),e 2 (by decide),
     e 3 (by decide),e 4 (by decide),e 5 (by decide)]
   simp only[mH]
 . simp[hi]
lemma xy {n:Nat} {f:Z n} {d:Nat} {c:Cfg} (e:gX n f d c) (g:Z n) (i:Nat):
   z6 (dg c (eL d c g)) i =
    if i < (c.fH - c.fF) / 6 then
     let b:=aR n d c
     zq (g (q1 n (b.getD (c.fF+6*i) 0)))
      (g (q1 n (b.getD (c.fF+6*i+1) 0)))
      (g (q1 n (b.getD (c.fF+6*i+2) 0)))
      (g (q1 n (b.getD (c.fF+6*i+3) 0)))
      (g (q1 n (b.getD (c.fF+6*i+4) 0)))
      (g (q1 n (b.getD (c.fF+6*i+5) 0)))
    else 0:=by
 have h2n:=mL n
 have hlen:=zl n d c.fH
 have hbound:c.fF+6*((c.fH - c.fF) / 6)<=c.fH:=by
   have:=e.fV;have:=e.fX;omega
 unfold dg;rw[e.gF,e.gH,kh]
 by_cases hi:i < (c.fH - c.fF) / 6
 . simp only[hi,↓reduceIte]
   rw[qm _ _ (by rw[hlen];omega),qm _ _ (by rw[hlen];omega),
     qm _ _ (by rw[hlen];omega),qm _ _ (by rw[hlen];omega),
     qm _ _ (by rw[hlen];omega),qm _ _ (by rw[hlen];omega)]
 . simp[hi]
lemma vt {n:Nat}{f:Z n}{j:Nat}{c:Cfg}(e:gX n f j c){d:X n}(hlen:d.length<=11) (t:∀r0 r1 r2 r3 r4 r5:F n,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->3<=(d.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):z3 c (va c (eW j c d))=true:=by
 set b:=aR n j c;set m:=(c.fH - c.fF) / 6;unfold z3;rw[e.gJ,e.gK]
 have u:∀(p:K) (i:Nat),z6 (dg c p.1) i<=if i < m then 3 else 0:=by intro p i;unfold dg;rw[e.gF,e.gH,kh];split;exact q52 _ _ _ _ _ _;omega
 have s:=fun i=>q47 (fun p:K=>dg c p.1) m u (e6 b d) (by rw[e6,kY];omega) i
 apply ky _ m
 . intro i;have⟨g,h⟩:=s i;change z6 ((e6 b d).foldr (fun p acc=>add (dg c p.1) acc) 0) i<=_;have v:(e6 b d).length=d.length:=kY _;rw[g];rw[v] at h;by_cases hi:i < m<;>simp only[hi,↓reduceIte] at h ⊢<;>omega
 . intro i hi;have⟨g,_⟩:=s i;change 3<=z6 ((e6 b d).foldr (fun p acc=>add (dg c p.1) acc) 0) i;rw[g]
   have x:((e6 b d).map fun p=>z6 (dg c p.1) i) =
     d.map fun p =>
      zq (p.1 (q1 n (b.getD (c.fF+6*i) 0)))
       (p.1 (q1 n (b.getD (c.fF+6*i+1) 0)))
       (p.1 (q1 n (b.getD (c.fF+6*i+2) 0)))
       (p.1 (q1 n (b.getD (c.fF+6*i+3) 0)))
       (p.1 (q1 n (b.getD (c.fF+6*i+4) 0)))
       (p.1 (q1 n (b.getD (c.fF+6*i+5) 0))):=by
    simp only[e6,hW];apply jH
    intro p _;dsimp only[Function.comp];rw[xy e p.1 i,if_pos hi]
   rw[x]
   obtain⟨y,g',h',z',h4',h5'⟩:=e.gN i hi;exact t _ _ _ _ _ _ y g' h' z' h4' h5'
def ki {n:Nat}:Nat->X n->Z n×Nat
 | _,[]=>((fun _=>false),0)
 | 0,a::_=>a
 | k+1,_::rest=>ki k rest
def yl {n:Nat}:Nat->X n->X n
 | _,[]=>[]
 | 0,_::rest=>rest
 | k+1,a::rest=>a::yl k rest
def bt {n:Nat}(h:Nat)(d:X n):X n:=
 if ble h 32 then
  let c:=sub h 1;let i:=shiftRight c 1;let v:=beq (land c 1) 1
  let (a,ta):=ki i d;let e:=if beq ta 3 then 2 else 0
  let w:=hC a;let r:=yl i d
  if v then (w,e)::(a,0)::r else (w,e)::r
 else
  let g:=sub h 33
  let t:=beq (land g 1) 1
  let u:=beq (land (shiftRight g 1) 1) 1
  let x:=beq (land (shiftRight g 2) 1) 1
  let (i,j):=ik (shiftRight g 3) 16 1
  let (a,ta):=ki i d;let (b,tb):=ki j d
  let r:=yl i (yl j d)
  if x then
   let e:=if beq ta 3||beq tb 3 then 1 else 0
   let r1:=if t then (b,0)::r else r
   let s:=if u then (a,0)::r1 else r1
   (hE a b,e)::s
  else
   let r1:=if t then (b,if beq tb 3 then 1 else 0)::r else r
   let s:=if u then (a,if beq ta 3 then 1 else 0)::r1 else r1
   (hG a b,0)::s
def ip {n:Nat} (b:X n) (PT:Nat->Nat):Nat->Nat->Nat->X n
 | 0,_,_=>b
 | d+1,s,j =>
  let e:=au (PT s) j;let c:=land e 1023
  if beq c 0 then b
  else bt c (ip b PT d (add s 1) (land (shiftRight e 10) 8191))
def ts {n:Nat}(b:Nat)(c:X n)(PT:Nat->Nat)(s j:Nat):X n:=
 ip c PT (sub b s) s j
lemma nk {n:Nat}(c:M)(i:Nat)(b:X n):jw i (e6 c b)=(s8 c (ki i b).1,(ki i b).2):=by
 induction i generalizing b with
 | zero=>cases b with | nil=>simp[jw,ki,e6,im] | cons _ _=>rfl
 | succ k ih=>cases b with | nil=>simp[jw,ki,e6,im] | cons _ t=>exact ih t
lemma nj {n:Nat}(c:M)(i:Nat)(b:X n):cg i (e6 c b)=e6 c (yl i b):=by
 induction i generalizing b with
 | zero=>cases b<;>rfl
 | succ k ih=>cases b with | nil=>rfl | cons p t=>simp only[qy,cg,yl,ih]
lemma xa {n:Nat}(c:M)(b:Nat)(d:X n):re (2 ^ c.length - 1) b (e6 c d)=e6 c (bt b d):=by
 unfold re bt;simp only[v5]
 split
 . simp only[nk,nj];split<;>simp[e6,jf]
 . simp only[nk,nj]
   split
   . cases beq (land (sub b 33) 1) 1<;>cases beq (land (shiftRight (sub b 33) 1) 1) 1<;>simp[e6,q9]
   . cases beq (land (sub b 33) 1) 1<;>cases beq (land (shiftRight (sub b 33) 1) 1) 1<;>simp[e6,qc]
lemma xq {n:Nat}(b:M)(c:X n)(PT:Nat->Nat)(d s j:Nat):cx (2 ^ b.length - 1) (e6 b c) PT d s j=e6 b (ip c PT d s j):=by
 induction d generalizing s j with
 | zero=>rfl
 | succ d ih=>simp only[cx,ip,v5];split;rfl;rw[ih,xa]
lemma ke {n:Nat}(b:M)(c:Nat)(d:X n)(PT:Nat->Nat)(s j:Nat):c8 (2 ^ b.length - 1) c (e6 b d) PT s j=e6 b (ts c d PT s j):=
 xq b d PT (sub c s) s j
lemma xd {n:Nat}(b:Nat)(c:X n)(PT:Nat->Nat)(s j:Nat):c8 (2 ^ (2 ^ n) - 1) b (u2 n c) PT s j=u2 n (ts b c PT s j):=by have hlen:(range (2 ^ n)).length=2 ^ n:=nZ;simpa[u2,e6,u9,hlen] using ke (range (2 ^ n)) b c PT s j
lemma wm {n:Nat}(i:Nat)(b:X n):(yl i b).Sublist b:=by
 induction i generalizing b with
 | zero=>cases b with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons a (List.Sublist.refl t)
 | succ k ih=>cases b with | nil=>exact List.Sublist.slnil | cons a t=>exact List.Sublist.cons_cons a (ih t)
lemma vj {α:Type} (b:Q)(x : α×Nat) (l:List (α×Nat)) (e:x.2<=3)(c:gW l):gW (if b then x::l else l):=by
 intro p d;cases b
 . exact c p d
 . rcases kC.1 d with rfl|h'
   . exact e
   . exact c p h'
lemma vn {α:Type} (x : α×Nat) (l:List (α×Nat)) (b:x.2<=3)(c:gW l):gW (x::l):=by intro p d;rcases kC.1 d with rfl|h';exact b;exact c p h'
lemma q43 {n:Nat}(g:Nat){b:X n}(h:gW b):gW (bt g b):=by
 unfold bt;have c:∀i,gW (yl i b):=fun i p d=>h p ((wm i b).subset d)
 have e:∀i j,gW (yl i (yl j b)):=fun i j p d=>c j p ((wm i _).subset d)
 split
 . dsimp only;split
   . exact vn _ _ (by split<;>omega) (vn _ _ (by omega) (c _))
   . exact vn _ _ (by split<;>omega) (c _)
 . dsimp only;split
   . exact vn _ _ (by split<;>omega)
      (vj _ _ _ (by omega) (vj _ _ _ (by omega) (e _ _)))
   . exact vn _ _ (by omega)
      (vj _ _ _ (by split<;>omega) (vj _ _ _ (by split<;>omega) (e _ _)))
lemma q59 {n:Nat}(b:Nat){c:X n}(h:gW c)(PT:Nat->Nat)(s j:Nat):gW (ts b c PT s j):=by
 unfold ts;generalize sub b s=d
 induction d generalizing s j with
 | zero=>exact h
 | succ d ih=>simp only[ip];split;exact h;exact q43 _ (ih _ _)
lemma pt (T h b lo hi:Nat)(c:lo < hi):av T h b lo hi < hi:=by
 induction b generalizing lo hi with
 | zero=>exact c
 | succ b ih =>
  simp only[av,v5];split
  . rename_i d;have d':lo+2<=hi:=Eq.mp nA d;have e:div (add lo hi) 2=(lo+hi) / 2:=rfl;have g:div (add lo hi) 2 < hi:=by rw[e];omega
    have i:lo < div (add lo hi) 2:=by rw[e];omega
    split;exact ih _ hi g;exact lt_trans (ih lo _ i) g
  . exact c
lemma j8 (NN FL HT:Nat->Nat)(s h:Nat)(b:ar NN FL HT s h≠999999):ar NN FL HT s h < NN s:=by
 unfold ar at b ⊢;simp only[v5] at b ⊢;cases c:beq (NN s) 0
 . rw[c] at b;simp only[jV,↓reduceIte] at b ⊢;have d:0 < NN s:=by have:=y3 c;omega
   cases e:beq (cj (HT s) (av (HT s) h (FL s) 0 (NN s))) h
   . rw[e] at b;simp only[jV,↓reduceIte] at b;exact absurd rfl b
   . simp only[↓reduceIte];exact pt (HT s) h (FL s) 0 (NN s) d
 . rw[c] at b;exact absurd rfl b
lemma qx (a b:K):ce a b=true↔a=b:=by rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩;simp[ce,nC]
lemma xj (x:K) (b b':J) (h:jy x b=some b'):b.Perm (x::b'):=by
 induction b generalizing b' with
 | nil=>simp[jy] at h
 | cons a t ih =>
  simp only[jy] at h;split at h
  . rename_i d;cases h;rw[(qx x a).1 d]
  . cases c:jy x t with
    | none=>rw[c] at h;cases h
    | some r=>rw[c] at h;cases h;exact (mR a (ih r c)).trans (List.Perm.swap x a r)
lemma y5 (c b:J)(h:jk c b=true):c.Perm b:=by
 induction c generalizing b with
 | nil=>cases b with | nil=>exact List.Perm.nil | cons _ _=>simp[jk] at h
 | cons a t ih =>
  simp only[jk] at h;cases d:jy a b with
  | none=>rw[d] at h;cases h
  | some b' => rw[d] at h;exact (mR a (ih b' h)).trans (xj a b b' d).symm
lemma xw (x:K)(b:J):(ly x b).Perm (x::b):=by induction b with|nil=>exact mP _|cons a t ih=>simp only[ly];split;exact mP _;exact (mR a ih).trans (List.Perm.swap x a t)
lemma q64 (b:J):(bu b).Perm b:=by induction b with|nil=>exact List.Perm.nil|cons a t ih=>exact (xw a (bu t)).trans (mR a ih)
lemma kg {n:Nat}(b shTT:Nat)(c:X n):bn shTT (e6 (e8 n b shTT) c)=u2 n c:=by
 induction c with
 | nil=>rfl
 | cons p t ih =>
  rcases p with ⟨g,tg⟩;simp only[qy,pd,bn,v5,ih]
  have d:=cy (n:=n) (ee n b shTT) g;rw[jj n b shTT] at d;rw[e8,d]
lemma yk {n:Nat}{f:Z n}{g:V}(c:vh f g)(b:X n):∃π:(F n)->(F n),Bijective π/\(∀x,f (π x)=f x)/\wx g (u2 n b)=u2 n (b.map fun p=>((fun x=>p.1 (π x)),p.2)):=by
 obtain⟨π,d,e,i⟩:=c;refine⟨π,d,e,?_⟩
 induction b with|nil=>rfl|cons p t ih=>rcases p with ⟨h,tg⟩;simp only[pd,kB,wx,v5,i,ih]
lemma yv {α β:Type} {f : α->β} (d:Injective f):
  ∀{c b:List α},(c.map f).Perm (b.map f)->c.Perm b
 | [],b,hp=>by cases b with | nil=>exact List.Perm.nil | cons _ _=>exact absurd hp.length_eq (by simp)
 | x::c,b,hp=>by
  have e:f x∈b.map f:=hp.subset (by simp)
  obtain⟨y,hy,g⟩:=mM.1 e
  have h:y=x:=d g;subst h
  obtain⟨l1,l2,rfl⟩:=List.append_of_mem hy
  have i:(f y::c.map f).Perm (f y::(l1++l2).map f):=
   hp.trans (by simpa[kX] using (mE (a:=f y) (l₁:=l1.map f) (l₂:=l2.map f)))
  exact (mR y (yv d (List.Perm.cons_inv i))).trans mE.symm
lemma zv {n:Nat}(c d:X n):(u2 n c).Perm (u2 n d)↔c.Perm d:=by
 constructor
 . intro b;have g:Injective (fun p:Z n×Nat=>(u9 n p.1,p.2)):=fun ⟨_,_⟩ ⟨_,_⟩ e=>by
    simp only[Prod.mk.injEq] at e;exact Prod.ext (yc e.1) e.2
   exact yv g b
 . exact fun b=>b.map _
lemma q19 {n:Nat}{f:Z n}{g:V}(h:vh f g)(c:J)(b:X n) (d:c.Perm (u2 n b)):∃π:(F n)->(F n),Bijective π/\(∀x,f (π x)=f x)/\(ij g c).Perm (u2 n (b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold ij;dsimp only;split
 . obtain⟨π,i,j,s⟩:=yk h b;refine⟨π,i,j,?_⟩
   have e:∀l,wx g l=l.map (fun p=>(ym g p.1,p.2)):=fun l=>by
    induction l with|nil=>rfl|cons p t ih=>simp[wx,v5,ih]
   have u:(wx g c).Perm (wx g (u2 n b)):=(by rw[e,e];exact d.map _);exact (q64 _).trans (u.trans (by rw[s]))
 . exact⟨id,bijective_id,fun _=>rfl,by simpa using d⟩
lemma q20 {n:Nat}{f:Z n} (d:List (V)) (e:∀g∈d,vh f g)(b:J)(c:X n) (h:b.Perm (u2 n c)):∃π:(F n)->(F n),Bijective π/\(∀x,f (π x)=f x)/\(fr d b).Perm (u2 n (c.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 induction d generalizing b c with
 | nil=>exact⟨id,bijective_id,fun _=>rfl,by simpa[fr] using h⟩
 | cons g rest ih=>obtain⟨π1,i,j,s⟩:=q19 (e g (by simp)) b c h;obtain⟨π2,t,u,v⟩:=ih (fun g' y=>e g' (hX g y)) (ij g b) _ s;exact⟨π1 ∘ π2,i.comp t,fun x=>by simp[j,u],by simpa[fr,hW,mN] using v⟩
lemma xb {n:Nat}{f:Z n} (c:List (V)) (d:∀g∈c,vh f g)(b:X n):∃π:(F n)->(F n),Bijective π/\(∀x,f (π x)=f x)/\(cn c (u2 n b)).Perm (u2 n (b.map fun p=>((fun x=>p.1 (π x)),p.2))):=by
 unfold cn;have e:=q64 (u2 n b);cases c with
 | nil=>exact⟨id,bijective_id,fun _=>rfl,by simpa using e⟩
 | cons g i =>
  cases i with
  | nil=>exact q19 (d g (by simp)) _ b e
  | cons g2 h=>obtain⟨π1,j,s,t⟩:=q20 (g::g2::h) d _ b e;obtain⟨π2,u,v,y⟩:=q20 (g::g2::h) d _ _ t;exact⟨π1 ∘ π2,j.comp u,fun x=>by simp[s,v],by simpa[hW,mN] using y⟩
def w2 {n:Nat}(f:Z n)(b:M)(NN:Nat->Nat)(R_bfn:Nat->Nat->X n)(c:Nat->J->Q):Prop:=
 ∀s zs_b,c s (e6 b zs_b)=true ->
  ∃j < NN s,∃π:(F n)->(F n),
   Bijective π/\(∀x,f (π x)=f x) /\
   (zs_b.map fun p=>((fun x=>p.1 (π x)),p.2)).Perm (R_bfn s j)
lemma q87 {n:Nat}(f:Z n)(c shTT d:Nat)(NN FL HT:Nat->Nat)(R_bfn:Nat->Nat->X n)(Rtt:Nat->Nat->J) (e:∀s j,Rtt s j=u2 n (R_bfn s j)):w2 f (e8 n c shTT) NN R_bfn (uh shTT d Rtt NN FL HT):=by
 intro s g h;unfold uh at h;simp only[v5,kg,jY,kt,zh] at h;obtain⟨i,b⟩:=h;rw[e] at b;exact⟨_,j8 NN FL HT s _ i,id,bijective_id,fun _=>rfl,
  by simpa using (zv g (R_bfn s _)).1 (y5 _ _ b)⟩
lemma q86 {n:Nat}(f:Z n)(t shTT u:Nat)(d:V)(v:vh f d)(NN FL HT:Nat->Nat)(R_bfn:Nat->Nat->X n)(Rtt:Nat->Nat->J) (e:∀s j,Rtt s j=u2 n (R_bfn s j)):w2 f (e8 n t shTT) NN R_bfn (p5 shTT u d Rtt NN FL HT):=by
 intro s g h;unfold p5 at h;simp only[v5,kg] at h
 split at h
 . rename_i i;simp only[jY,kt,zh] at i;obtain⟨c,b⟩:=i;rw[e] at b;exact⟨_,j8 NN FL HT s _ c,id,bijective_id,fun _=>rfl,
    by simpa using (zv g (R_bfn s _)).1 (y5 _ _ b)⟩
 . simp only[jY,kt,zh] at h;obtain⟨c,b⟩:=h;obtain⟨π,x,y,z⟩:=yk v g;rw[z] at c b;rw[e] at b;exact⟨_,j8 NN FL HT s _ c,π,x,y,(zv _ _).1 (y5 _ _ b)⟩
lemma q37 {n:Nat}(f:Z n)(y shTT i:Nat) (d:List (V)) (z:∀g∈d,vh f g)(NN FL HT:Nat->Nat)(R_bfn:Nat->Nat->X n)(Rtt:Nat->Nat->J) (t:∀s j,Rtt s j=u2 n (R_bfn s j)):w2 f (e8 n y shTT) NN R_bfn (i9 shTT i d Rtt NN FL HT):=by
 have h1:∀p:List (V),(∀g∈p,vh f g)->∀s (b:X n),
   vm i Rtt NN FL HT s p (u2 n b)=true ->
   ∃j < NN s,∃π:(F n)->(F n),Bijective π/\(∀x,f (π x)=f x) /\
     (b.map fun q=>((fun x=>q.1 (π x)),q.2)).Perm (R_bfn s j):=by
  intro p;induction p with
  | nil =>
   intro _ s b h;simp only[vm,v5,jY,kt,zh] at h;obtain⟨e,c⟩:=h;rw[t] at c;exact⟨_,j8 NN FL HT s _ e,id,bijective_id,fun _=>rfl,
     by simpa using (zv b (R_bfn s _)).1 (y5 _ _ c)⟩
  | cons g rest ih =>
   intro u s b h;simp only[vm,v5] at h
   split at h
   . rename_i v;simp only[jY,kt,zh] at v;obtain⟨e,c⟩:=v;rw[t] at c;exact⟨_,j8 NN FL HT s _ e,id,bijective_id,fun _=>rfl,
      by simpa using (zv b (R_bfn s _)).1 (y5 _ _ c)⟩
   . obtain⟨π1,h2,h3,h4⟩:=yk (u g (by simp)) b;rw[h4] at h;obtain⟨j,hj,π2,h5,h6,h7⟩:=ih (fun g' hm=>u g' (hX g hm)) s _ h;exact⟨j,hj,π1 ∘ π2,h2.comp h5,fun x=>by simp[h3,h6],by simpa[hW,mN] using h7⟩
 intro s b h;unfold i9 at h;rw[kg] at h;exact h1 d z s b h
lemma q55 {n:Nat}(f:Z n)(u shTT d:Nat) (b:List (V)) (v:∀g∈b,vh f g)(e:Nat->V) (y:∀k,vh f (e k)) (NN FL HT PT:Nat->Nat)(R_bfn:Nat->Nat->X n)(Rtt:Nat->Nat->J) (z:∀s j,Rtt s j=u2 n (R_bfn s j)):w2 f (e8 n u shTT) NN R_bfn (f8 shTT d b e Rtt NN FL HT PT):=by
 intro s i h;unfold f8 at h;simp only[v5,kg] at h
 split at h;. cases h
 . rename_i h0
   have h1:=y3 (jU.2 h0);set j:=ar NN FL HT s (gz d (cn b (u2 n i)));have hj:j < NN s:=j8 NN FL HT s _ h1;set h2:=shiftRight (au (PT s) j) 23;obtain⟨π1,h3,h4,h5⟩:=xb b v i;obtain⟨π2,h6,h7,h8⟩:=yk (y h2) (R_bfn s j);rw[z,h8] at h;have h9:=(zv _ _).1 (h5.symm.trans (y5 _ _ h));obtain⟨π2_inv,x2,c⟩:=Function.bijective_iff_has_inverse.1 h6;have x3:Bijective π2_inv:=Function.bijective_iff_has_inverse.2 ⟨π2,c,x2⟩;have a1:∀x,f (π2_inv x)=f x:=fun x=>by have:=h7 (π2_inv x);rw[c x] at this;exact this.symm
   refine⟨j,hj,π1 ∘ π2_inv,h3.comp x3,fun x=>by simp[h4,a1],?_⟩
   have t:=h9.map (fun p:Z n×Nat=>((fun x=>p.1 (π2_inv x)),p.2));have a2:(((R_bfn s j).map fun p=>((fun x=>p.1 (π2 x)),p.2)).map fun p=>((fun x=>p.1 (π2_inv x)),p.2))=R_bfn s j:=by
    rw[hW]
    have b0:((fun p:Z n×Nat=>((fun x=>p.1 (π2_inv x)),p.2)) ∘ fun p:Z n×Nat=>((fun x=>p.1 (π2 x)),p.2))=id:=(by funext ⟨g,tg⟩;simp only[mN,id];congr 1;funext x;exact congrArg g (c x));rw[b0,pA]
   rw[a2] at t;simpa[hW,mN] using t
lemma hH (P:Nat->Q)(c b:Nat)(h:jM P c b=true):∀i,b<=i->i < b+c->P i=true:=by
 induction c generalizing b with
 | zero=>intro i d e;omega
 | succ m ih =>
  simp only[jM,jY] at h;intro i d e;by_cases g:i=b
  . subst g;exact h.1
  . exact ih (b+1) h.2 i (by omega) (by omega)
def k8 (c:Cfg)(w tg sC sU s0 s1:Nat):WF:=
 ⟨w,tg,wi c w,tx c w,wC c w,wU c w,sc c w,th c w,dg c w,sC,sU,s0,s1⟩
lemma dd (c:Cfg)(w tg sC sU s0 s1:Nat):(k8 c w tg sC sU s0 s1).tg=tg:=rfl
def ov {n:Nat}(f:Z n)(b:X n):Prop:=
 ∀r0 r1 r2 r3 r4 r5:F n,f r0=true->f r1=true->f r2=true ->
  f r3=false->f r4=false->f r5=false ->
  3<=(b.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum
lemma n9 (c:Cfg) (b:J):
  let t:=e4 c b
  t.1=yx c b/\t.2.1=v4 c b/\t.2.2.1=zf c b/\t.2.2.2.1=va c b:=by
 induction b with
 | nil=>simp[e4,yx,v4,zf,va]
 | cons p d ih =>
  rcases p with ⟨w,tg⟩;obtain⟨e,g,h,i⟩:=ih;dsimp only;unfold e4
  rw[show e4 c d=(yx c d,v4 c d,zf c d,va c d,(e4 c d).2.2.2.2) from
   Prod.ext e (Prod.ext g (Prod.ext h (Prod.ext i rfl)))]
  simp only[v5,yp,vo,k0,w1,wC,wU,wi,tx,th,sc,dg,and_self]
lemma o4 (c:Cfg)(w tg:Nat)(b:J):(e4 c ((w,tg)::b)).2.2.2.2=k8 c w tg (yx c b) (v4 c b) (zf c b) (va c b)::(e4 c b).2.2.2.2:=by
 obtain⟨d,e,g,h⟩:=n9 c b;conv_lhs=>unfold e4
 rw[show e4 c b=(yx c b,v4 c b,zf c b,va c b,(e4 c b).2.2.2.2) from Prod.ext d (Prod.ext e (Prod.ext g (Prod.ext h rfl)))]
 simp only[v5,k8,wi,tx,wC,wU,sc,th,dg]
lemma d8 (c:Cfg)(d b:J):k9 d (e4 c b).2.2.2.2=b++d:=by
 induction b with
 | nil=>rfl
 | cons p rest ih=>rcases p with ⟨w,tg⟩;rw[o4,k9,ih];rfl
lemma ek (z:Nat)(b:J):p4 z b=false↔∀p∈b,p.1≠z:=by
 induction b with
 | nil=>simp[p4]
 | cons a t ih=>rcases a with ⟨w,tg⟩;simp only[p4,nE,zh,ih,kC,forall_eq_or_imp]
lemma oq {n b:Nat}{c:Cfg}{g:Z n}{d:X n}(h:∀p∈d,p.1≠g):p4 (eL b c g) (eW b c d)=false:=by
 rw[ek];intro p i;rcases mM.1 i with ⟨q,j,rfl⟩
 exact fun e=>h q j (nz (ee n b c.fH) e)
lemma ad {n b:Nat}{c:Cfg}{g:Z n}(d:g≠fun _=>false):eL b c g≠0:=by intro e;rw[<- im (n:=n) (aR n b c)] at e;exact d (nz (ee n b c.fH) e)
lemma mn {n b:Nat}{f:Z n}{c:Cfg}(d:gX n f b c){g:Z n}(h:g≠fun _=>true):eL b c g≠c.fJ:=by intro e;have hlen:=zl n b c.fH;rw[d.fY,<- hlen,<- rf (n:=n) (aR n b c)] at e;exact h (nz (ee n b c.fH) e)
lemma f4 {n b:Nat}{f:Z n}{c:Cfg}(e:gX n f b c){g:Z n}{d:X n}(h:g≠fun _=>false)(i:g≠fun _=>true)(j:∀p∈d,p.1≠g):x5 c (eW b c d) (eL b c g)=false:=by unfold x5;simp[q2 (ad h),q2 (mn e i),oq j]
lemma bk {n e:Nat}{f:Z n}{c:Cfg}(d:gX n f e c)(a b:Nat):wU c (lor a b)=land (wC c (lor a b)) (lor (tx c a) (tx c b)):=by
 unfold wU;congr 1;apply kL;intro i;rw[vl d,kR,kM,kR,kM,vl d,vl d]
 by_cases hi:i < c.k<;>simp[hi]
lemma ag {n e:Nat}{f:Z n}{c:Cfg}(d:gX n f e c)(a b:Nat):wU c (land a b)=land (wC c (land a b)) (land (tx c a) (tx c b)):=by
 unfold wU;congr 1;apply kL;intro i;rw[vl d,kS,kN,kS,kN,vl d,vl d]
 by_cases hi:i < c.k<;>simp[hi]
lemma ox {n j:Nat}{f:Z n}{c:Cfg}(e:gX n f j c){d:X n}(hlen:d.length<=11) (t:∀r0 r1 r2 r3 r4 r5:F n,f r0=true->f r1=true->f r2=true->f r3=false->f r4=false->f r5=false->3<=(d.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum):qb c (zf c (eW j c d)) 0=true:=by
 set b:=aR n j c;set m:=(c.fF - c.fE) / 6;unfold qb;simp only[v8,mH];rw[e.gD,e.gE]
 have u:∀(p:K) (i:Nat),z6 (th c p.1) i<=if i < m then 3 else 0:=by intro p i;unfold th;rw[e.gC,yy];split;exact yr _ _ _ _ _ _;omega
 have s:=fun i=>q47 (fun p:K=>th c p.1) m u (e6 b d) (by rw[e6,kY];omega) i
 apply ky _ m
 . intro i;have⟨g,h⟩:=s i;change z6 ((e6 b d).foldr (fun p acc=>add (th c p.1) acc) 0) i<=_;have v:(e6 b d).length=d.length:=kY _;rw[g];rw[v] at h;by_cases hi:i < m<;>simp only[hi,↓reduceIte] at h ⊢<;>omega
 . intro i hi;have⟨g,_⟩:=s i;change 3<=z6 ((e6 b d).foldr (fun p acc=>add (th c p.1) acc) 0) i;rw[g]
   have x:((e6 b d).map fun p=>z6 (th c p.1) i) =
     d.map fun p =>
      v6 (p.1 (q1 n (b.getD (c.fE+6*i) 0))) (p.1 (q1 n (b.getD (c.fE+6*i+1) 0)))
       (p.1 (q1 n (b.getD (c.fE+6*i+2) 0))) (p.1 (q1 n (b.getD (c.fE+6*i+3) 0)))
       (p.1 (q1 n (b.getD (c.fE+6*i+4) 0))) (p.1 (q1 n (b.getD (c.fE+6*i+5) 0))):=by
    simp only[e6,hW];apply jH
    intro p _;dsimp only[Function.comp];rw[xx e p.1 i,if_pos hi]
   rw[x];obtain⟨y,g',h',z',h4',h5'⟩:=e.gM i hi;exact t _ _ _ _ _ _ y g' h' z' h4' h5'
lemma tj (c:Cfg)(a b:Nat) (h:qb c (add b a) 0=true):qb c a b=true:=by
 unfold qb at h ⊢;have d:add (add a b) c.fN=add (add (add b a) 0) c.fN:=by simp only[v8];omega
 rw[d];exact h
lemma sp {n d:Nat}{f:Z n}{c:Cfg}(e:gX n f d c){s:Nat}{b:X n} (h:Run (hC (n:=n)) hE hG f s (b.map fst)) (heq:b.length=s+1):v4 c (eW d c b)=c.fL:=
 q6 e fun u v hu hv=>by
  obtain⟨g,hg,h1,h2⟩:=sv h (by simp[heq]) u v hu hv
  obtain⟨p,hp,rfl⟩:=mM.1 hg;exact⟨p,hp,h1,h2⟩
lemma aq {n d:Nat}{f:Z n}{c:Cfg}(e:gX n f d c){s:Nat}{b:X n} (g:Run (hC (n:=n)) hE hG f s (b.map fst)) (hlen11:b.length<=11) (heq:b.length=s+1):qb c (zf c (eW d c b)) 0=true:=
 ox e hlen11 fun r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5=>by
  have:=dm g (by simp[heq]) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5;rwa[hW] at this
lemma ue {n h:Nat}{f:Z n}{c:Cfg}(i:gX n f h c){s:Nat}{b:X n} (j:Run (hC (n:=n)) hE hG f s (b.map fst)) (heq:b.length=s):v4 c (eW h c b)=c.fL\/ov f b:=by
 rcases aj j (by simp[heq]) with t|x
 . left;exact q6 i fun u v d e=>by
    obtain⟨g,y,z,hb⟩:=t u v d e;obtain⟨p,hp,rfl⟩:=mM.1 y;exact⟨p,hp,z,hb⟩
 . right;intro r0 r1 r2 r3 r4 r5 h0 d e h3 h4 h5
   have:=x r0 r1 r2 r3 r4 r5 h0 d e h3 h4 h5;rwa[hW] at this
lemma y4 {n:Nat}{f:Z n}{h:Nat}{g r:X n}{a:Z n}{ta zt:Nat} (i:g.Perm ((a,ta)::r)) (hlen:g.length=h+1) (u:Run (hC (n:=n)) hE hG f h (((hC a,zt)::r).map fst)):ov f g:=by
 have v:∀(l:X n) (r0 r1 b c d e:F n),
   (l.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 b) (p.1 c) (p.1 d) (p.1 e)).sum <=
   (l.map fun p=>zq (p.1 r0) (p.1 r1) (p.1 b) (p.1 c) (p.1 d) (p.1 e)).sum:=by
  intro l r0 r1 b c d e;induction l with
  | nil=>simp
  | cons x t iht=>simp only[kB,jN];have:=k7 (x.1 r0) (x.1 r1) (x.1 b) (x.1 c) (x.1 d) (x.1 e);omega
 intro r0 r1 b c d e y z h2 h3 h4 h5;have j:=dm u (by have:=i.length_eq;simp at this ⊢;omega) r0 r1 b c d e y z h2 h3 h4 h5;rw[hW] at j;have s:=le_trans j (v _ r0 r1 b c d e);simp only[kB,jN,hC,jp] at s;rw[(i.map _).sum_eq];exact s
lemma i4 {n:Nat}{f:Z n}{isOr:Q}{i r:X n}{a b:Z n}{ta j s:Nat} (t:i.Perm ((a,ta)::(b,j)::r)) (u:ov f ((if isOr then hG a b else hE a b,s)::r)):ov f i:=by
 intro r0 r1 c d e g v h x y z h5;have h:=u r0 r1 c d e g v h x y z h5;rw[(t.map _).sum_eq];simp only[kB,jN] at h ⊢;cases isOr
 . simp only[jV,↓reduceIte,hE] at h
   have:=je (a r0) (a r1) (a c) (a d) (a e) (a g) (b r0) (b r1) (b c) (b d) (b e) (b g);omega
 . simp only[↓reduceIte,hG] at h
   have:=q14 (a r0) (a r1) (a c) (a d) (a e) (a g) (b r0) (b r1) (b c) (b d) (b e) (b g);omega
lemma p3 {n e:Nat}{f:Z n}{c:Cfg}(g:gX n f e c){d:Nat}{b:X n} (i:Run (hC (n:=n)) hE hG f (d+1) (b.map fst)):((ble b.length 11&&beq (sub (add d 2) b.length) 0||ble b.length 11&&beq (sub (add d 2) b.length) 1&&!(z3 c (va c (eW e c b))))&&!(beq (v4 c (eW e c b)) c.fL))=false:=by
 have hlen_le:b.length<=d+2:=by have:=oy i;simpa using this
 rw[jU];intro h;simp only[jY,jX,kt,zh,nA,nC,nY,nX] at h;obtain⟨h1|⟨⟨t,hsub1⟩,j⟩,s⟩:=h
 . exact s (sp g i (by omega))
 . rcases ue g i (by omega) with u|v
   . exact s u
   . rw[vt g t v] at j;cases j
lemma o3 {n e:Nat}{f:Z n}{c:Cfg}(i:gX n f e c){d b h1 t x h2:Nat}{y:Q}{z h3:Unit->Nat}{h7:Unit->Q}{z_b:Z n}{z_t:Nat}{rem_b:X n}(hlen_eq:b=rem_b.length+1) (x2:h1=yx c (eW e c ((z_b,z_t)::rem_b))) (h8:t=v4 c (eW e c ((z_b,z_t)::rem_b))) (x3:add (z ()) x=zf c (eW e c ((z_b,z_t)::rem_b))) (a1:add h2 (h3 ())=va c (eW e c ((z_b,z_t)::rem_b))) (a2:y=true->¬ov f ((z_b,z_t)::rem_b)) (j:Run (hC (n:=n)) hE hG f d (((z_b,z_t)::rem_b).map fst)) (hinc:k5 c d b h1 t x h2 y z h3 h7=true):h7 ()=true:=by
 have hlen_le:rem_b.length+1<=d+1:=by have:=oy j;simpa using this
 unfold k5 at hinc;have b0:blt (add d 1) b=false:=by rw[jU];intro h;rw[nB] at h;change d+1 < b at h;omega
 simp only[b0,jV,↓reduceIte] at hinc;cases d with
 | zero=>simp only[nD,↓reduceIte] at hinc;exact hinc
 | succ s' =>
  have b1:beq (s'+1) 0=false:=q2 (nP s');have b3:h1=c.fL:=x2.trans (zz i fun u v hu hv=>by
    obtain⟨g,hg,c2⟩:=ux j (show f u≠f v by rw[hu,hv];decide);obtain⟨p,hp,rfl⟩:=mM.1 hg;exact⟨p,hp,c2⟩)
  simp only[b1,b3,nD,nH,jV,↓reduceIte] at hinc;cases h4:ble b 11
  . simp only[h4,jV,↓reduceIte] at hinc;exact hinc
  . simp only[h4,↓reduceIte] at hinc;have h9:((z_b,z_t)::rem_b).length<=11:=by rw[nA] at h4;simp;omega
    by_cases h5:sub (add (s'+1) 1) b=0
    . have h0:((z_b,z_t)::rem_b).length=(s'+1)+1:=(by change (s'+1)+1 - b=0 at h5;simp;omega);have c3' : t=c.fL:=h8.trans (sp i j h0);have d1' : qb c x (z ())=true:=tj c x (z ()) (x3.symm ▸ aq i j h9 h0);simp only[qz h5,c3',nD,nH,jV,↓reduceIte,d1'] at hinc;exact hinc
    . simp only[q2 h5,jV,↓reduceIte] at hinc;by_cases h6' : sub (add (s'+1) 1) b=1
      . have h0:((z_b,z_t)::rem_b).length=s'+1:=(by change (s'+1)+1 - b=1 at h6';simp;omega);simp only[qz h6',↓reduceIte] at hinc;rcases ue i j h0 with hu|hs
        . simp only[h8.trans hu,nD,↓reduceIte] at hinc;exact hinc
        . have d2:y=false:=(by cases h:y;rfl;exact absurd hs (a2 h));have e0:z3 c (add h2 (h3 ()))=true:=a1.symm ▸ vt i h9 hs;by_cases e1:beq t c.fL=true<;>simp only[e1,d2,jV,↓reduceIte,e0] at hinc<;>exact hinc
      . simp only[q2 h6',jV,↓reduceIte] at hinc;exact hinc
lemma o7 {b c:Q} (h:(if !b then false else c)=true):b=true/\c=true:=by cases b<;>simp_all
lemma eu (b b2 c c1 d e:Q)
  (h:(let g:=if b2 then c1 else true
   let i:=if g&&b then d else g
   if i&&b&&b2&&c then e else i)=true):
  (b2=true->c1=true)/\(b=true->d=true)/\(b=true->b2=true->c=true->e=true):=by
 cases b<;>cases b2<;>cases c<;>cases c1<;>cases d<;>cases e<;>simp_all
lemma o6 {n b:Nat}{f:Z n}{c:Cfg}(i:gX n f b c){e:Nat}{j:X n}{g:J->Q}{z_b:Z n}{d:Nat}{rem_b:X n}(t:z_b≠fun _=>false)(u:z_b≠fun _=>true)(v:∀p∈j,p.1≠z_b) (x:Run (hC (n:=n)) hE hG f e (((z_b,d)::rem_b).map fst)) (hrun:(if x5 c (eW b c j) (eL b c z_b) then true else if beq e 0 then match eW b c ((z_b,d)::rem_b) with | [(w,_)]=>if beq w c.fK then g [(w,d)] else true | _=>true else g (eW b c ((z_b,d)::rem_b)))=true):g (eW b c ((z_b,d)::rem_b))=true:=by
 rw[f4 i t u v] at hrun;simp only[jV,↓reduceIte] at hrun;cases e with
 | zero =>
  have h:=sx x;cases rem_b with
  | nil =>
   simp only[kB,mS,List.cons.injEq] at h;rcases h with ⟨rfl,_⟩
   simp only[nD,↓reduceIte,eW,e6,kB,mS,i.fZ] at hrun ⊢;exact hrun
  | cons _ _=>simp at h
 | succ s' => simp only[q2 (nP s'),jV,↓reduceIte] at hrun;exact hrun
lemma ey {α : Type _} {c d:Q}{z a b : α} {r r' : List α} (h:r.Perm r'):(z::qk c a (qk d b r)).Perm (z::qk c a (qk d b r')):=
 mR z (by cases c<;>cases d<;>simp[qk,h,mR])
lemma i0 {α : Type _} {c d:Q}{z a b : α} {r r' : List α} (h:r.Perm r'):(z::qk c a (qk d b r)).Perm (z::qk d b (qk c a r')):=
 mR z (by
  cases c<;>cases d<;>simp only[qk,↓reduceIte,jV]
  . exact h
  . exact mR b h
  . exact mR a h
  . exact (List.Perm.swap b a r).trans (mR b (mR a h)))
lemma o2 {α : Type _} (b c:List α):(b++c).Perm (c++b.reverse):=
 List.perm_append_comm.trans (List.Perm.append_left c (List.reverse_perm b).symm)
lemma bv {α : Type _} (c d e:List α)(a b : α):(c++a::d++b::e).Perm (a::b::(c++d++e)):=
 ((mE (l₁:=c++a::d) (a:=b) (l₂:=e)).trans
  (mR b (by simpa[kA] using mE (l₁:=c) (a:=a) (l₂:=d++e)))).trans
  (List.Perm.swap a b _)
lemma y0 {n b:Nat}{c:Cfg}(l:X n):(eW b c l).reverse=eW b c l.reverse:=by simp[eW,e6,List.map_reverse]
lemma es {n b:Nat}{c:Cfg}(d e:X n):eW b c d++eW b c e=eW b c (d++e):=by simp[eW,e6,kX]
lemma er {n b:Nat}{c:Cfg}(d e:X n):(eW b c e).reverse++(eW b c d).reverse=eW b c (d++e).reverse:=by rw[mU,y0,y0,es]
lemma s5 {n b:Nat}{c:Cfg}(d e g:X n):eW b c g++(eW b c e).reverse++(eW b c d).reverse=eW b c (g++(d++e).reverse):=by rw[kA,er,es]
lemma s3 {α : Type _} {g c d e:List α}{a b : α}(h:g=c++a::d++b::e):g.Perm (a::b::(e++(c++d).reverse)):=by rw[h];exact (bv c d e _ _).trans (mR _ (mR _ (o2 (c++d) e)))
lemma l4 {a b:Nat}(h:b<=a):blt a b=false:=by rw[jU];intro c;rw[nB] at c;omega
lemma t4 {n b:Nat}{c:Cfg}(g:Z n)(t:Nat)(l:X n):eW b c ((g,t)::l)=(eL b c g,t)::eW b c l:=rfl
lemma mq (a b x y:Nat):cond (beq a b) x y=(if a=b then x else y):=by by_cases h:a=b<;>simp[h,q2]
lemma b6 (a b k x y:Nat):cond (beq a k||beq b k) x y=(if a=k\/b=k then x else y):=by by_cases c:a=k<;>by_cases d:b=k<;>simp[c,d,q2]
lemma uu (c:Cfg)(d:Nat)(b:J) (h:b9 c d (e4 c b).2.2.2.2=false):∀p∈b,qb c d (th c p.1)=false:=by
 induction b with
 | nil=>simp
 | cons x t ih =>
  rcases x with ⟨w,tg⟩
  rw[o4,b9,nE] at h;intro p e;rcases kC.1 e with rfl|g;exact h.1;exact ih h.2 p g
lemma uc {n g:Nat}{f:Z n}{c:Cfg}(y:gX n f g c){t:Nat}{isOr:Q}{e j:X n}{b d h:Z n}{ta z u s:Nat} (v:e.Perm ((b,ta)::(d,z)::j)) (hlen10:e.length<=10)(hlen:e.length=t+1) (hr:Run (hC (n:=n)) hE hG f t (((if isOr then hG b d else hE b d,u)::(h,s)::j).map fst)) (hqb:qb c (zf c (eW g c e)) (th c (eL g c h))=false):False:=by
 have h6:((if isOr then hG b d else hE b d,u)::(h,s)::j).length=t+1:=by have:=v.length_eq;simp at this ⊢;omega
 have h7:((h,s)::e).length<=11:=by simp;omega
 have x:qb c (zf c (eW g c ((h,s)::e))) 0=true:=
  ox y h7 fun r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5=>by
   have i:=dm hr (by simpa using h6) r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5;rw[hW] at i;simp only[kB,jN,mN] at i ⊢;change 3<=_+(_+(j.map fun p=>v6 (p.1 r0) (p.1 r1) (p.1 r2) (p.1 r3) (p.1 r4) (p.1 r5)).sum) at i;rw[(v.map _).sum_eq];simp only[kB,jN];cases isOr
   . simp only[jV,↓reduceIte,hE] at i
     have:=kl (b r0) (b r1) (b r2) (b r3) (b r4) (b r5) (d r0) (d r1) (d r2) (d r3) (d r4) (d r5)
     omega
   . simp only[↓reduceIte,hG] at i
     have:=w4 (b r0) (b r1) (b r2) (b r3) (b r4) (b r5) (d r0) (d r1) (d r2) (d r3) (d r4) (d r5)
     omega
 rw[t4,k0] at x
 have:=tj c (zf c (eW g c e)) (th c (eL g c h)) x
 rw[hqb] at this;cases this
lemma p8 (c:Cfg)(s:J)(t:J->Q)(forG:Q)(u:WF)(e g d:J)(b i:Nat) (h:d0 c s t forG u (v4 c e) e (e4 c (g++(b,i)::d)).2.2.2.2=true):sz c s t forG u (k8 c b i (yx c d) (v4 c d) (zf c d) (va c d)) (v4 c (d++g.reverse++e)) (g.reverse++e) (e4 c d).2.2.2.2=true:=by
 induction g generalizing e with
 | nil=>simp only[mT,mV,hU,o4] at h ⊢;unfold d0 at h;simp only[v5] at h;have v:=(Eq.mp (jY) h).1;rwa[show (k8 c b i (yx c d) (v4 c d) (zf c d) (va c d)).sU=v4 c d from rfl,show lor (v4 c e) (v4 c d)=v4 c (d++e) by rw[zu,q7]] at v
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;simp only[kZ,o4] at h
  unfold d0 at h;simp only[v5] at h;have j:=(Eq.mp (jY) h).2;dsimp only[k8] at j;rw[show lor (v4 c e) (wU c w)=v4 c ((w,tg)::e) by rw[vo,q7]] at j;simpa[kF,kA] using ih ((w,tg)::e) j
lemma et (c:Cfg)(t:J)(u:J->Q)(forG:Q)(e j g d:J)(a ta b i:Nat) (h:d5 c t u forG (v4 c e) e (e4 c (j++(a,ta)::g++(b,i)::d)).2.2.2.2=true):sz c t u forG (k8 c a ta (yx c (g++(b,i)::d)) (v4 c (g++(b,i)::d)) (zf c (g++(b,i)::d)) (va c (g++(b,i)::d))) (k8 c b i (yx c d) (v4 c d) (zf c d) (va c d)) (v4 c (d++g.reverse++j.reverse++e)) (g.reverse++j.reverse++e) (e4 c d).2.2.2.2=true:=by
 induction j generalizing e with
 | nil=>simp only[mT,mV,hU,kZ,o4] at h ⊢;unfold d5 at h;exact p8 c t u forG _ e g d b i (Eq.mp (jY) h).1
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;simp only[kZ,o4] at h
  unfold d5 at h;have s:=(Eq.mp (jY) h).2;simp only[v5] at s;dsimp only[k8] at s;rw[show lor (v4 c e) (wU c w)=v4 c ((w,tg)::e) by rw[vo,q7]] at s;simpa[kF,kA] using ih ((w,tg)::e) s
lemma c9 {n b:Nat}{f:Z n}{c:Cfg}(h:gX n f b c){y:Nat}{isOr forG ka kb:Q}{g i j s:X n}{h9:J->Q}{d e:Z n}{ta u z x3 a1:Nat} (h4:g=i++(d,ta)::j++(e,u)::s) (h5:(ble g.length 11&&beq (sub (add y 2) g.length) 1&&!(z3 c (va c (eW b c g)))&&ble g.length 10&&!(beq y 0)&&!(b9 c (zf c (eW b c g)) (e4 c (eW b c g)).2.2.2.2))=true) (h6:x8 forG isOr ta u=true)(h7:z=sq forG isOr ta u) (h0:(if isOr then hG d e else hE d e)≠fun _=>false) (h1:(if isOr then hG d e else hE d e)≠fun _=>true) (h8:∀p∈g,p.1≠if isOr then hG d e else hE d e) (t:Run (hC (n:=n)) hE hG f y (((if isOr then hG d e else hE d e,z)::qk ka (d,x3) (qk kb (e,a1) (s++(i++j).reverse))).map fst)) (hchk:d5 c (eW b c g) h9 forG 0 [] (e4 c (eW b c g)).2.2.2.2=true):h9 (eW b c ((if isOr then hG d e else hE d e,z)::qk ka (d,x3) (qk kb (e,a1) (s++(i++j).reverse))))=true:=by
 have h5':=h5;simp only[jY,kt,nA,nC,nY,nX] at h5';obtain⟨⟨⟨⟨⟨c3,hsub1⟩,a2⟩,b0⟩,_⟩,d1⟩:=h5';have b1:g.length=y+1:=by have x2:=oy t;have hp:=(s3 h4).length_eq;cases ka<;>cases kb<;>simp[qk] at x2 hp<;>omega
 have d2:¬ov f g:=fun hs=>by rw[vt h c3 hs] at a2;cases a2
 have v:=s3 h4;have b3:∀p∈g,qb c (zf c (eW b c g)) (th c (eL b c p.1))=false:=fun p hp' =>
   uu c _ _ d1 (eL b c p.1,p.2) (mM.2 ⟨p,hp',rfl⟩)
 cases ka<;>cases kb
 . simp only[qk,jV,↓reduceIte] at t ⊢;have e0:eW b c g=eW b c i++(eL b c d,ta)::eW b c j++(eL b c e,u)::eW b c s:=by rw[h4];simp[eW,e6,kA]
   have c2:=et c (eW b c g) h9 forG [] (eW b c i) (eW b c j) (eW b c s)
     (eL b c d) ta (eL b c e) u (by rw[<- e0];exact hchk)
   unfold sz at c2;have⟨h2,h3⟩:=o7 c2;have e1:((if isOr then hG d e else hE d e,z)::(s++(i++j).reverse)).length=y:=by have:=congrArg List.length h4;simp at this ⊢;omega
   have x:v4 c (eW b c ((if isOr then hG d e else hE d e,z)::(s++(i++j).reverse)))=c.fL:=by rcases ue h t e1 with x|hs;exact x;exact absurd (i4 v hs) d2
   cases isOr
   . simp only[jV,↓reduceIte] at h6 h7 h0 h1 h8 x ⊢;dsimp only[k8] at h3;simp only[v5,h6,↓reduceIte,hU] at h3;rw[s5,er,<- kd h,<- ag h,show land (eL b c d) (eL b c e)=eL b c (hE d e) from (q9 _ d e).symm,show lor (wU c (eL b c (hE d e))) (v4 c (eW b c (s++(i++j).reverse)))=c.fL from x,f4 h h0 h1 h8,d8,es,<- h7] at h3;simp only[nD,jV,↓reduceIte] at h3;exact h3
   . simp only[↓reduceIte] at h6 h7 h0 h1 h8 x ⊢;dsimp only[k8] at h2;simp only[v5,h6,↓reduceIte,hU] at h2;rw[s5,er,<- iw h,<- bk h,show lor (eL b c d) (eL b c e)=eL b c (hG d e) from (qc _ d e).symm,show lor (wU c (eL b c (hG d e))) (v4 c (eW b c (s++(i++j).reverse)))=c.fL from x,f4 h h0 h1 h8,d8,es,<- h7] at h2;simp only[nD,jV,↓reduceIte] at h2;exact h2
 . simp only[qk,jV,↓reduceIte] at t;exact (uc h (isOr:=isOr) v b0 b1 t (b3 (e,u) (v.symm.subset (by simp)))).elim
 . simp only[qk,jV,↓reduceIte] at t;exact (uc h (isOr:=isOr) v b0 b1 t (b3 (d,ta) (v.symm.subset (by simp)))).elim
 . have x2:=oy t;have hp:=v.length_eq;simp[qk] at x2 hp;omega
lemma g8 {n b:Nat}{f:Z n}{c:Cfg}(i:gX n f b c){s t:Nat}{a1 pre_b suf_b:X n}{a2:J->Q}{b0 isOr:Q}{u ta tb x y:Nat}{d e:Z n}{ka kb b1 b3:Q}{rC rU c2 c3 e0 e1 e2 ha hb hd he hf:Nat}(hlen:t=pre_b.length+suf_b.length+2)(d1:ka=true->b1=true)(d2:kb=true->b3=true) (h3:rC=yx c (eW b c (suf_b++pre_b))) (h5:rU=v4 c (eW b c (suf_b++pre_b))) (h6:c2=zf c (eW b c (suf_b++pre_b))) (h7:c3=va c (eW b c (suf_b++pre_b))) (hg:b0=true->¬ov f ((if isOr then hG d e else hE d e,u)::(suf_b++pre_b))) (h0:(if isOr then hG d e else hE d e)≠fun _=>false) (h1:(if isOr then hG d e else hE d e)≠fun _=>true) (h8:∀p∈a1,p.1≠if isOr then hG d e else hE d e) (g:Run (hC (n:=n)) hE hG f s (((if isOr then hG d e else hE d e,u)::qk ka (d,x) (qk kb (e,y) (suf_b++pre_b))).map fst)) (h4:v7 c s t (eW b c a1) a2 b0 isOr u (k8 c (eL b c d) ta e0 e1 e2 ha) x (k8 c (eL b c e) tb hb hd he hf) y rC rU c2 c3 b1 b3 (eW b c pre_b) (e4 c (eW b c suf_b)).2.2.2.2=true):a2 (eW b c ((if isOr then hG d e else hE d e,u)::qk ka (d,x) (qk kb (e,y) (suf_b++pre_b))))=true:=by
 set z_b:=if isOr then hG d e else hE d e
 have v:(if isOr=true then lor (eL b c d) (eL b c e) else land (eL b c d) (eL b c e))=eL b c z_b:=by cases isOr<;>simp[z_b,eL,qc,q9]
 have hh:xor (if isOr=true then lor (wi c (eL b c d)) (wi c (eL b c e)) else land (wi c (eL b c d)) (wi c (eL b c e)))
     (if isOr=true then lor (tx c (eL b c d)) (tx c (eL b c e)) else land (tx c (eL b c d)) (tx c (eL b c e)))=wC c (eL b c z_b):=by
   cases isOr<;>simp only[↓reduceIte,jV,z_b]
   . rw[show eL b c (hE d e)=land (eL b c d) (eL b c e) from q9 _ d e,kd i]
   . rw[show eL b c (hG d e)=lor (eL b c d) (eL b c e) from qc _ d e,iw i]
 have hj:land (wC c (eL b c z_b))
     (if isOr=true then lor (tx c (eL b c d)) (tx c (eL b c e)) else land (tx c (eL b c d)) (tx c (eL b c e)))=wU c (eL b c z_b):=by
   cases isOr<;>simp only[↓reduceIte,jV,z_b]
   . rw[show eL b c (hE d e)=land (eL b c d) (eL b c e) from q9 _ d e,ag i]
   . rw[show eL b c (hG d e)=lor (eL b c d) (eL b c e) from qc _ d e,bk i]
 have h9:qi c.m0 (if isOr=true then lor (sc c (eL b c d)) (sc c (eL b c e)) else land (sc c (eL b c d)) (sc c (eL b c e)))=th c (eL b c z_b):=by
   cases isOr<;>simp only[↓reduceIte,jV,z_b,th]
   . rw[show eL b c (hE d e)=land (eL b c d) (eL b c e) from q9 _ d e,we]
   . rw[show eL b c (hG d e)=lor (eL b c d) (eL b c e) from qc _ d e,pq]
 have x2:k9 (eW b c pre_b) (e4 c (eW b c suf_b)).2.2.2.2=eW b c (suf_b++pre_b):=by rw[d8,es]
 unfold v7 at h4;dsimp only[k8] at h4;simp only[v5] at h4;rw[hh,hj] at h4;have⟨hk,z⟩:=o7 h4;have x3:(qk ka (d,x) (qk kb (e,y) (suf_b++pre_b))).length+1<=s+1:=by have:=oy g;simpa using this
 cases ka<;>cases kb
 . simp only[qk,jV,↓reduceIte] at g ⊢;have j:=o3 i (rem_b:=suf_b++pre_b) (z_b:=z_b) (z_t:=u)
     (by simp;omega) (by rw[h3];rfl) (by rw[h5];rfl)
     (by rw[h9,h6];rfl) (by rw[v,h7];simp only[eW,e6,eL,kB,w1,dg,v8];omega) hg g hk
   rw[v,x2] at j;simp only[mW] at j;exact o6 i h0 h1 h8 g j
 . have h2:blt (add s 1) t=false:=l4 (by simp[qk] at x3;change t<=s+1;omega);simp only[h2,jV,↓reduceIte] at z;have hm:=(eu _ _ _ _ _ _ z).1 (d2 rfl);simp only[qk,jV,↓reduceIte] at g ⊢;have j:=o3 i (rem_b:=(e,y)::(suf_b++pre_b)) (z_b:=z_b) (z_t:=u)
     (by simp;omega) (by rw[h3];rfl) (by rw[h5];rfl)
     (by rw[h9,h6];simp only[eW,e6,eL,kB,k0,v8];omega)
     (by rw[v,h7];simp only[eW,e6,eL,kB,w1,dg,v8];omega) (fun h=>by cases h) g hm
   rw[v,x2] at j;exact o6 i h0 h1 h8 g j
 . have h2:blt (add s 1) t=false:=l4 (by simp[qk] at x3;change t<=s+1;omega);simp only[h2,jV,↓reduceIte] at z;have hn:=(eu _ _ _ _ _ _ z).2.1 (d1 rfl);simp only[qk,jV,↓reduceIte] at g ⊢;have j:=o3 i (rem_b:=(d,x)::(suf_b++pre_b)) (z_b:=z_b) (z_t:=u)
     (by simp;omega) (by rw[h3];rfl) (by rw[h5];rfl)
     (by rw[h9,h6];simp only[eW,e6,eL,kB,k0,v8];omega)
     (by rw[v,h7];simp only[eW,e6,eL,kB,w1,dg,v8];omega) (fun h=>by cases h) g hn
   rw[v,x2] at j;exact o6 i h0 h1 h8 g j
 . have h2:blt (add s 1) t=false:=l4 (by simp[qk] at x3;change t<=s+1;omega);have hp:ble (add t 1) (add s 1)=true:=(by rw[nA];simp[qk] at x3;change t+1<=s+1;omega);simp only[h2,jV,↓reduceIte] at z;have hq:=(eu _ _ _ _ _ _ z).2.2 (d1 rfl) (d2 rfl) hp;simp only[qk,↓reduceIte] at g ⊢;have j:=o3 i (rem_b:=(d,x)::(e,y)::(suf_b++pre_b)) (z_b:=z_b) (z_t:=u)
     (by simp;omega) (by rw[h3];rfl) (by rw[h5];rfl)
     (by rw[h9,h6];simp only[eW,e6,eL,kB,k0,v8];omega)
     (by rw[v,h7];simp only[eW,e6,eL,kB,w1,dg,v8];omega) (fun h=>by cases h) g hq
   rw[v,x2] at j;exact o6 i h0 h1 h8 g j
lemma n7 (c:Cfg)(i:WF->Nat->Nat->Nat->Nat->J->List WF->Q)(b e d:J)(a ta:Nat) (h:b7 i (yx c b) (v4 c b) (zf c b) (va c b) b (e4 c (e++(a,ta)::d)).2.2.2.2=true):i (k8 c a ta (yx c d) (v4 c d) (zf c d) (va c d)) (yx c (d++e.reverse++b)) (v4 c (d++e.reverse++b)) (zf c (d++e.reverse++b)) (va c (d++e.reverse++b)) (e.reverse++b) (e4 c d).2.2.2.2=true:=by
 induction e generalizing b with
 | nil =>
  simp only[mT,mV,hU,o4] at h ⊢;unfold b7 at h;have j:=(Eq.mp (jY) h).1;dsimp only[k8] at j ⊢;rw[vc,zu,zy,y6,q7 (yx c d),q7 (v4 c d)]
  simp only[v8] at j ⊢;rwa[mF (zf c d),mF (va c d)]
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;simp only[kZ,o4] at h
  unfold b7 at h;have g:=(Eq.mp (jY) h).2;dsimp only[k8] at g;rw[show lor (yx c b) (wC c w)=yx c ((w,tg)::b) by rw[yp,q7],show lor (v4 c b) (wU c w)=v4 c ((w,tg)::b) by rw[vo,q7],show add (zf c b) (th c w)=zf c ((w,tg)::b) by rw[k0];simp only[v8];omega,show add (va c b) (dg c w)=va c ((w,tg)::b) by rw[w1];simp only[v8];omega] at g;simpa[kF,kA] using ih ((w,tg)::b) g
lemma p7 (c:Cfg)(j:WF->WF->Nat->Nat->Nat->Nat->J->List WF->Q)(s:WF)(d g e:J)(b t:Nat) (h:t9 j s (yx c d) (v4 c d) (zf c d) (va c d) d (e4 c (g++(b,t)::e)).2.2.2.2=true):j s (k8 c b t (yx c e) (v4 c e) (zf c e) (va c e)) (yx c (e++g.reverse++d)) (v4 c (e++g.reverse++d)) (zf c (e++g.reverse++d)) (va c (e++g.reverse++d)) (g.reverse++d) (e4 c e).2.2.2.2=true:=by
 induction g generalizing d with
 | nil =>
  simp only[mT,mV,hU,o4] at h ⊢;unfold t9 at h;have u:=(Eq.mp (jY) h).1;dsimp only[k8] at u ⊢;rw[vc,zu,zy,y6,q7 (yx c e),q7 (v4 c e)]
  simp only[v8] at u ⊢;rwa[mF (zf c e),mF (va c e)]
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;simp only[kZ,o4] at h
  unfold t9 at h;have i:=(Eq.mp (jY) h).2;dsimp only[k8] at i;rw[show lor (yx c d) (wC c w)=yx c ((w,tg)::d) by rw[yp,q7],show lor (v4 c d) (wU c w)=v4 c ((w,tg)::d) by rw[vo,q7],show add (zf c d) (th c w)=zf c ((w,tg)::d) by rw[k0];simp only[v8];omega,show add (va c d) (dg c w)=va c ((w,tg)::d) by rw[w1];simp only[v8];omega] at i;simpa[kF,kA] using ih ((w,tg)::d) i
lemma d4 (c:Cfg)(s:WF->WF->Nat->Nat->Nat->Nat->J->List WF->Q)(d i g e:J)(a ta b j:Nat) (h:a4 s (yx c d) (v4 c d) (zf c d) (va c d) d (e4 c (i++(a,ta)::g++(b,j)::e)).2.2.2.2=true):s (k8 c a ta (yx c (g++(b,j)::e)) (v4 c (g++(b,j)::e)) (zf c (g++(b,j)::e)) (va c (g++(b,j)::e))) (k8 c b j (yx c e) (v4 c e) (zf c e) (va c e)) (yx c (e++g.reverse++i.reverse++d)) (v4 c (e++g.reverse++i.reverse++d)) (zf c (e++g.reverse++i.reverse++d)) (va c (e++g.reverse++i.reverse++d)) (g.reverse++i.reverse++d) (e4 c e).2.2.2.2=true:=by
 induction i generalizing d with
 | nil=>simp only[mT,mV,hU,kZ,o4] at h ⊢;unfold a4 at h;exact p7 c s _ d g e b j (Eq.mp (jY) h).1
 | cons p rest ih =>
  rcases p with ⟨w,tg⟩;simp only[kZ,o4] at h
  unfold a4 at h;have t:=(Eq.mp (jY) h).2;dsimp only[k8] at t;rw[show lor (yx c d) (wC c w)=yx c ((w,tg)::d) by rw[yp,q7],show lor (v4 c d) (wU c w)=v4 c ((w,tg)::d) by rw[vo,q7],show add (zf c d) (th c w)=zf c ((w,tg)::d) by rw[k0];simp only[v8];omega,show add (va c d) (dg c w)=va c ((w,tg)::d) by rw[w1];simp only[v8];omega] at t;simpa[kF,kA] using ih ((w,tg)::d) t
lemma ua {n d:Nat}{f:Z n}{c:Cfg}(t:gX n f d c){z:Nat}{b0:J->Q}{g:X n} (h4:uq c b0 z (eW d c g)=true) (hf:TR f (z+1) g):∃nxt_b,TR f z nxt_b/\b0 (eW d c nxt_b)=true:=by
 have hd:=n9 c (eW d c g);have hz:(eW d c g).length=g.length:=kY _;unfold uq at h4;rw[show e4 c (eW d c g)=(yx c (eW d c g),v4 c (eW d c g),zf c (eW d c g),va c (eW d c g),(e4 c (eW d c g)).2.2.2.2) from Prod.ext hd.1 (Prod.ext hd.2.1 (Prod.ext hd.2.2.1 (Prod.ext hd.2.2.2 rfl)))] at h4;dsimp only at h4;rw[hz,p3 t hf.toRun] at h4;simp only[jV,↓reduceIte,v5] at h4;set b1:=ble g.length 11&&beq (sub (add z 2) g.length) 1&&!(z3 c (va c (eW d c g)));have hg:b1=true->¬ov f g:=fun h6 hs=>by
   simp only[b1,jY,kt,nA] at h6;rw[vt t h6.1.1 hs] at h6;cases h6.2
 set he:=b1&&ble g.length 10&&!(beq z 0) &&
   !(b9 c (zf c (eW d c g)) (e4 c (eW d c g)).2.2.2.2)
 rcases hf.inv_succ with
   ⟨a,ta,r,d1,hp,b3,c2,xi,h0,v',d2,e0,s⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hp,c2,e1,h9,x2,h0,v',d2,hh,e0,s⟩ |
   ⟨a,ta,b,tb,r,ka,kb,hp,b3,e2,h9,x2,h0,v',d2,hh,e0,s⟩
 . have hq:b1=false:=by
     rw[jU];intro h6;have xs:g.length=z+1:=by have hle:=hf.len_le;simp only[b1,jY,nC,nY,nX] at h6;omega
     cases d1
     . simp only[qk,jV,↓reduceIte] at s;exact hg h6 (y4 hp xs s.toRun)
     . have f2:=s.len_le;have g0:=hp.length_eq;simp[qk] at f2 g0;omega
   have g1:he=false:=(by simp only[he,hq,jT]);simp only[g1,jV,↓reduceIte,jY] at h4;have hr:=h4.1;obtain⟨i,j,y,x3⟩:=pc hp;have s' : TR f z ((hC a,if ta=3 then 2 else 0)::qk d1 (a,0) (j++i.reverse)):=gV.perm (mR _ (by cases d1<;>simp[qk,x3.trans (o2 i j)])) s;have ht:=s'.len_le;have hu:g.length=i.length+j.length+1:=(by have:=congrArg List.length y;simp at this;omega);have g2:ble 1 (sub (add z 2) g.length)=true:=(by rw[nA];change 1<=z+2 - g.length;cases d1<;>simp[qk] at ht<;>omega);simp only[g2,hq,jZ,jW,↓reduceIte] at hr;have ha:eW d c g=eW d c i++(eL d c a,ta)::eW d c j:=(by rw[y];simp[eW,e6]);have h7:=n7 c (b8 c z g.length (sub (add z 2) g.length) (eW d c g) b0 false)
     [] (eW d c i) (eW d c j) (eL d c a) ta (by rw[<- ha];exact hr)
   unfold b8 at h7;dsimp only[k8] at h7;have h5:∀p∈g,p.1≠hC a:=fun p hb=>by
     rcases kC.1 (hp.subset hb) with rfl|g3;exact d2.symm;exact e0 p g3
   simp only[jV,q2 b3,q2 c2,jZ,jW,↓reduceIte,v5,hU] at h7;have⟨g4,hv⟩:=o7 h7;have a1:eW d c j++(eW d c i).reverse=eW d c (j++i.reverse):=by rw[y0,es]
   have hw:k9 (eW d c i).reverse (e4 c (eW d c j)).2.2.2.2=eW d c (j++i.reverse):=(by rw[d8,a1]);cases d1
   . simp only[qk,jV,↓reduceIte] at s';have h8:=o3 t (rem_b:=j++i.reverse) (z_b:=hC a) (z_t:=if ta=3 then 2 else 0)
       (by rw[hu];simp;omega)
       (by rw[a1,t4,yp,qv t,cm t]) (by rw[a1,t4,vo,qv t,cq t])
       (by rw[a1,t4,k0,th,qv t,cp t])
       (by rw[a1,t4,w1,qv t,ck t];simp only[v8];omega) (fun h=>by cases h) s'.toRun g4
     rw[<- qv t,hw] at h8;simp only[mW] at h8;by_cases h3:ta=3
     . subst h3;simp only[nD,↓reduceIte] at h8 s';exact⟨_,s',o6 t h0 v' h5 s'.toRun h8⟩
     . simp only[q2 h3,jV,h3,↓reduceIte] at h8 s';exact⟨_,s',o6 t h0 v' h5 s'.toRun h8⟩
   . have hj:ta≠3:=fun e=>by have:=xi e;cases this
     have j0:ble 2 (sub (add z 2) g.length)=true:=(by rw[nA];change 2<=z+2 - g.length;simp[qk] at ht;omega);simp only[q2 hj,jZ,j0,jW,↓reduceIte] at hv;simp only[qk,hj,↓reduceIte] at s';have h8:=o3 t (rem_b:=(a,0)::(j++i.reverse)) (z_b:=hC a) (z_t:=0)
       (by rw[hu];simp;omega)
       (by rw[a1,t4,t4,yp,yp,qv t,cm t]) (by rw[a1,t4,t4,vo,vo,qv t,cq t])
       (by rw[a1];simp only[t4,k0,th,qv t,cp t,v8];omega)
       (by rw[a1];simp only[t4,w1,qv t,ck t,v8];omega) (fun h=>by cases h) s'.toRun hv
     rw[<- qv t,hw] at h8;simp only[q2 hj,jV,↓reduceIte] at h8;exact⟨_,s',o6 t h0 v' h5 s'.toRun h8⟩
 . have hx:∀(a' : Z n) (ta' : Nat) (b' : Z n) (tb' : Nat) (ka' kb' : Q) (i u j:X n),
       g=i++(a',ta')::u++(b',tb')::j->ta'≠2->tb'≠2->(ta'=1->ka'=false)->(tb'=1->kb'=false) ->
       hG a' b'≠(fun _=>false)->hG a' b'≠(fun _=>true)->(∀p∈g,p.1≠hG a' b') ->
       TR f z ((hG a' b',0)::qk ka' (a',if ta'=3 then 1 else 0) (qk kb' (b',if tb'=3 then 1 else 0) (j++(i++u).reverse))) ->
       ∃nxt_b,TR f z nxt_b/\b0 (eW d c nxt_b)=true:=by
     intro a' ta' b' tb' ka' kb' i u j y c2' e1' h9' x2' h0' v'' h5 s';cases c3:he
     . simp only[c3,jV,↓reduceIte,jY] at h4;have ha:eW d c g=eW d c i++(eL d c a',ta')::eW d c u++(eL d c b',tb')::eW d c j:=by rw[y];simp[eW,e6,kA]
       have h7:=d4 c (k2 c z g.length (eW d c g) b0 b1)
        [] (eW d c i) (eW d c u) (eW d c j) (eL d c a') ta' (eL d c b') tb' (by rw[<- ha];exact h4.2)
       unfold k2 at h7;have hk:=(o7 h7).1;simp only[dd,q2 c2',q2 e1',jZ,jW,↓reduceIte,hU,mq] at hk;rw[er] at hk;refine⟨_,s',g8 t (isOr:=true) (pre_b:=(i++u).reverse) (suf_b:=j) (by rw[y];simp;omega) (fun h=>by rw[q2 (fun e=>by have:=h9' e;rw[h] at this;cases this)];rfl) (fun h=>by rw[q2 (fun e=>by have:=x2' e;rw[h] at this;cases this)];rfl) (by rw[s5]) (by rw[s5]) (by rw[s5]) (by rw[s5]) (fun h6 hs=>hg h6 (i4 (s3 y) hs)) h0' v'' h5 s'.toRun hk⟩
     . simp only[c3,↓reduceIte] at h4;exact⟨_,s',c9 t (isOr:=true) (forG:=false) y c3 (by simp[x8,q2 c2',q2 e1']) rfl h0' v'' h5 s'.toRun h4⟩
   have h5:∀p∈g,p.1≠hG a b:=fun p hb=>by
     rcases kC.1 (hp.subset hb) with rfl|v'';exact d2.symm
     rcases kC.1 v'' with rfl|h2';exact hh.symm;exact e0 p h2'
   rcases lx hp with ⟨i,u,j,y,x3⟩|⟨i,u,j,y,x3⟩
   . exact hx a ta b tb ka kb i u j y c2 e1 h9 x2 h0 v' h5
       (gV.perm (ey (x3.trans (o2 (i++u) j))) s)
   . have a2:hG b a=hG a b:=(by funext x;exact Bool.or_comm _ _);exact hx b tb a ta kb ka i u j y e1 c2 x2 h9 (a2 ▸ h0) (a2 ▸ v')
       (fun p hp' => a2 ▸ h5 p hp')
       (a2 ▸ gV.perm (i0 (x3.trans (o2 (i++u) j))) s)
 . have hy:∀(a' : Z n) (ta' : Nat) (b' : Z n) (tb' : Nat) (ka' kb' : Q) (i u j:X n),
       g=i++(a',ta')::u++(b',tb')::j->ta'≠1->tb'≠1->(ta'≠0->ka'=false)->(tb'≠0->kb'=false) ->
       hE a' b'≠(fun _=>false)->hE a' b'≠(fun _=>true)->(∀p∈g,p.1≠hE a' b') ->
       TR f z ((hE a' b',if ta'=3\/tb'=3 then 1 else 0)::qk ka' (a',0) (qk kb' (b',0) (j++(i++u).reverse))) ->
       ∃nxt_b,TR f z nxt_b/\b0 (eW d c nxt_b)=true:=by
     intro a' ta' b' tb' ka' kb' i u j y b3' e2' h9' x2' h0' v'' h5 s';cases c3:he
     . simp only[c3,jV,↓reduceIte,jY] at h4;have ha:eW d c g=eW d c i++(eL d c a',ta')::eW d c u++(eL d c b',tb')::eW d c j:=by rw[y];simp[eW,e6,kA]
       have h7:=d4 c (k2 c z g.length (eW d c g) b0 b1)
        [] (eW d c i) (eW d c u) (eW d c j) (eL d c a') ta' (eL d c b') tb' (by rw[<- ha];exact h4.2)
       unfold k2 at h7;have hm:=(o7 h7).2;simp only[dd,q2 b3',q2 e2',jZ,jW,↓reduceIte,hU,b6] at hm;rw[er] at hm;refine⟨_,s',g8 t (isOr:=false) (pre_b:=(i++u).reverse) (suf_b:=j) (by rw[y];simp;omega) (fun h=>qz (nS fun hn=>by have:=h9' hn;rw[h] at this;cases this)) (fun h=>qz (nS fun hn=>by have:=x2' hn;rw[h] at this;cases this)) (by rw[s5]) (by rw[s5]) (by rw[s5]) (by rw[s5]) (fun h6 hs=>hg h6 (i4 (s3 y) hs)) h0' v'' h5 s'.toRun hm⟩
     . simp only[c3,↓reduceIte] at h4;exact⟨_,s',c9 t (isOr:=false) (forG:=false) y c3 (by simp[x8,q2 b3',q2 e2']) (by simp[sq,b6]) h0' v'' h5 s'.toRun h4⟩
   have h5:∀p∈g,p.1≠hE a b:=fun p hb=>by
     rcases kC.1 (hp.subset hb) with rfl|v'';exact d2.symm
     rcases kC.1 v'' with rfl|h2';exact hh.symm;exact e0 p h2'
   rcases lx hp with ⟨i,u,j,y,x3⟩|⟨i,u,j,y,x3⟩
   . exact hy a ta b tb ka kb i u j y b3 e2 h9 x2 h0 v' h5
       (gV.perm (ey (x3.trans (o2 (i++u) j))) s)
   . have a2:hE b a=hE a b:=(by funext x;exact Bool.and_comm _ _);have j1:(if tb=3\/ta=3 then 1 else 0)=(if ta=3\/tb=3 then 1 else 0):=(by by_cases v'' : ta=3<;>by_cases h2'' : tb=3<;>simp[v'',h2'']);exact hy b tb a ta kb ka i u j y e2 b3 x2 h9 (a2 ▸ h0) (a2 ▸ v')
       (fun p hp' => a2 ▸ h5 p hp')
       (a2 ▸ j1 ▸ gV.perm (i0 (x3.trans (o2 (i++u) j))) s)
lemma f9 {n d:Nat}{f:Z n}{c:Cfg}(e:gX n f d c){s:Nat}{g:X n} (b:m7 c s (eW d c g)=true) (h:TR f s g):False:=by
 cases s with
 | zero=>obtain⟨tg,rfl⟩:=h.inv_zero;simp only[m7,eW,e6,kB,mS,e.fZ,nD] at b;cases b
 | succ ns=>obtain⟨_,_,i⟩:=ua e b h;cases i
lemma iu {n:Nat}{f:Z n}{d:Nat}{c:Cfg}(h:gX n f d c)(e:Nat)(_hcap:e<=11)(NN:Nat->Nat)(R_bfn:Nat->Nat->X n)(R:Nat->Nat->J) (v:∀s j,R s j=eW d c (R_bfn s j)) (_hTags:∀s j,gW (R_bfn s j)) (t:Nat->J->Q) (h0:w2 f (aR n d c) NN R_bfn t) (x:∀s≤ e,∀i < NN s,bar c t R s i=true):∀s≤ e,∀i < NN s,¬TR f s (R_bfn s i):=by
 intro s;induction s with
 | zero=>intro _ i hi u;have b:=x 0 (mJ e) i hi;obtain⟨tg,h1⟩:=u.inv_zero;simp only[bar,v,h1,eW,e6,kB,mS,h.fZ,nD] at b;cases b
 | succ ns ih =>
  intro hs i hi u;have h2:=ih (by omega);have b:=x (ns+1) hs i hi;simp only[bar,v8,v] at b;obtain⟨y,z,g⟩:=ua h b u;cases hf:t ns (eW d c y)
  . simp only[hf,jV,↓reduceIte] at g;cases ns with
    | zero=>simp at g
    | succ s' => simp only[q2 (nP s'),jV,↓reduceIte] at g;exact f9 h g z
  . obtain⟨j,hj,π,h3,h4,h5⟩:=h0 ns y hf;exact h2 j hj (gV.perm h5 (wp π h3 h4 z))
def d6 (n:Nat) (f:Z n):List (V)->List (J)->Q
 | [],[]=>true
 | sw::sws,ps::pss =>
  kq n ps&&(mw n ps==sw)&&(ym sw (u9 n f)==u9 n f)&&d6 n f sws pss
 | _,_=>false
lemma ye (n:Nat)(f:Z n) (b:List (V)) (c:List (J)) (h:d6 n f b c=true):∀sw∈b,vh f sw:=by
 induction b generalizing c with
 | nil=>intro _ e;cases e
 | cons sw sws ih =>
  cases c with
  | nil=>simp[d6] at h
  | cons ps i =>
   simp only[d6,jY,beq_iff_eq] at h;obtain⟨⟨⟨j,s⟩,d⟩,t⟩:=h;intro g u;rcases kC.1 u with rfl|v
   . rw[<- s] at d ⊢;exact kw f ps j d
   . exact ih i t g v
def dw (n:Nat)(f:Z n)(b:Nat->V) (c:List (J)):Q:=
 (range c.length).all fun i =>
  let d:=c.getD i []
  kq n d&&(mw n d==b i)&&(ym (b i) (u9 n f)==u9 n f)
lemma q58 (n:Nat)(f:Z n)(c:Nat->V) (b:List (J)) (h:dw n f c b=true)(g:∀i≥ b.length,c i=[]):∀i,vh f (c i):=by
 intro i;by_cases hi:i < b.length
 . have d:=kH.1 h i (jF.2 hi);simp only[jY,beq_iff_eq] at d;obtain⟨⟨j,s⟩,e⟩:=d;rw[<- s] at e ⊢;exact kw f (b.getD i []) j e
 . rw[g i (by omega)];exact xm f
def w8 (n:Nat)(f:Z n):Q:=
 let t:=u9 n f;!(beq t 0)&&!(beq t (2 ^ (2 ^ n) - 1))
lemma ju (n:Nat)(f:Z n)(h:w8 n f=true):∃y y':F n,f y≠f y':=by
 unfold w8 at h;simp only[jY,kt,zh] at h;obtain⟨d,e⟩:=h;have g:∃r < 2 ^ n,f (q1 n r)=true:=by by_contra b;push Not at b;apply d;apply kL;intro r;rw[vr,kU];split;exact jU.2 (b r ‹_›);rfl
 have i:∃r < 2 ^ n,f (q1 n r)=false:=by
  by_contra b;push Not at b;apply e;apply kL;intro r;rw[vr,kK];split
  . rename_i c;have:f (q1 n r)=true:=by cases j:f (q1 n r);exact absurd j (b r c);rfl
    simp[c,this]
  . rename_i c;simp[c]
 obtain⟨r1,_,s⟩:=g;obtain⟨r0,_,t⟩:=i;exact⟨q1 n r1,q1 n r0,by rw[s,t];decide⟩
def q77 (n:Nat)(f:Z n):Q:=
 (finRange n).all fun v =>
  (range (2 ^ n)).any fun r=>let x:=q1 n r;f (update x v (!x v))!=f x
lemma q44 (n:Nat)(f:Z n)(h:q77 n f=true):∀v:Fin n,∃x:F n,f (update x v (!x v))≠f x:=by intro v;have b:=kH.1 h v (jG v);obtain⟨r,_,c⟩:=kJ.1 b;exact⟨q1 n r,bne_iff_ne.1 c⟩
def jc (c:Cfg)(d:Nat->J->Q)(b:J)(s0:Nat):Q:=
 d s0 b||(!(beq s0 0)&&m7 c s0 b)
def r9 (n b:Nat)(f:Z n)(d:Nat)(c:Cfg)(e:Fin n->Nat)(g j:J)(s:Nat->J->Q):Q:=
 let t:=aR n d c
 let h:=ofFn fun i:Fin n=>((fun x:F n=>x i),e i)
 ble b 11&&w3 n f d c&&w8 n f&&q77 n f &&
 ((finRange n).all fun i=>ble (e i) 3) &&
 (g==e6 t h)&&(j==u2 n h) &&
 ((range (b+1)).all fun s0=>blt (add s0 1) n||jc c s g s0)
lemma x4 {n b:Nat}(f:Z n)(e:Nat)(c:Cfg)(d:Fin n->Nat)(g h8:J)(NN PT:Nat->Nat)(h:Nat->J->Q)(z:r9 n b f e c d g h8 h=true) (h3:w2 f (aR n e c) NN (ts b (ofFn fun i:Fin n=>((fun x:F n=>x i),d i)) PT) h) (h9:∀s≤ b,∀i < NN s,bar c h (c8 c.fJ b g PT) s i=true) (x2:∀v:Fin n,d v=0\/(d v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 1<=s')\/(d v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 2<=s')):∀t:Nat,nV n f t->b+1<=t:=by
 unfold r9 at z;simp only[jY,nA,beq_iff_eq] at z;rcases z with ⟨⟨⟨⟨⟨⟨⟨x3,a1⟩,a2⟩,b0⟩,b1⟩,h0⟩,hxstt⟩,b3⟩
 have hc:=jn n f e c a1;have c2:=ju n f a2;have c3:=q44 n f b0;set u:X n:=ofFn fun i:Fin n=>((fun x:F n=>x i),d i)
 have d1:gW u:=fun p hp=>by
   rw[jE] at hp;obtain⟨i,rfl⟩:=hp;exact Eq.mp nA (kH.1 b1 i (jG i))
 have d2:=zl n e c.fH;have hR:∀s j,c8 c.fJ b g PT s j=eW e c (ts b u PT s j):=fun s j=>by
   rw[h0,hc.fY,<- d2,ke]
 have e0:=iu hc b x3 NN (ts b u PT) (c8 c.fJ b g PT) hR
   (fun s j=>q59 b d1 PT s j) h h3 h9
 intro t e1;by_contra hlt;have e2:t<=b:=by omega
 obtain⟨s0,ha,h1⟩:=q88 f b d c2 c3 x2 t e2 e1;have h4:=kH.1 b3 s0 (jF.2 (by omega));simp only[jX] at h4;rcases h4 with hb|h2
 . have hlt_n:s0+1 < n:=(by simpa[nB,v8] using hb);have htr_len:n<=s0+1:=(by simpa using h1.len_le);omega
 . unfold jc at h2;simp only[jX] at h2;rcases h2 with h5|h6
   . rw[h0] at h5;obtain⟨j,hj,π,hd,he,hf⟩:=h3 s0 u h5;exact e0 s0 ha j hj (gV.perm hf (wp π hd he h1))
   . simp only[jY,kt,zh] at h6;obtain⟨_,h7⟩:=h6;rw[h0] at h7;exact f9 hc h7 h1
lemma b5 {n d b:Nat}(g:d=2 ^ 2 ^ n - 1)(c:X n)(e:J)(h:e=u2 n c)(PT:Nat->Nat)(s j:Nat):c8 d b e PT s j=u2 n (ts b c PT s j):=by rw[g,h];exact xd b c PT s j
lemma s9 {P:Nat->Nat->Q}{b:Nat}{NN:Nat->Nat} (h:(range (b+1)).all (fun s=>jM (P s) (NN s) 0)=true):∀s≤ b,∀i < NN s,P s i=true:=fun s hs i hi =>
 hH (P s) (NN s) 0 (kH.1 h s (jF.2 (by omega))) i (mJ _) (by omega)
lemma y8 {n:Nat}(f g:Z n) (h:beq (u9 n f) (u9 n g)=true):f=g:=
 yc (Eq.mp nC h)
lemma mf {n b g:Nat}(f:Z n)(h j:Nat)(c:Cfg)(d:Fin n->Nat)(u e:J)(NN FL HT PT:Nat->Nat)(z:g=2 ^ 2 ^ n - 1) (h0:e=u2 n (ofFn fun i:Fin n=>((fun x:F n=>x i),d i))) (h1:r9 n b f h c d u e (uh c.fH j (c8 g b e PT) NN FL HT)=true) (h2:∀s≤ b,∀i < NN s,bar c (uh c.fH j (c8 g b e PT) NN FL HT) (c8 c.fJ b u PT) s i=true) (h3:∀v:Fin n,d v=0\/(d v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 1<=s')\/(d v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 2<=s')):∀t:Nat,nV n f t->b+1<=t:=
 x4 f h c d u e NN PT _ h1
  (q87 f h c.fH j NN FL HT _ _ (b5 z _ e h0 PT)) h2 h3
lemma tk {n b h:Nat}(f:Z n)(j u:Nat)(c:Cfg)(d:Fin n->Nat)(z e:J)(g:V)(h0:J)(NN FL HT PT:Nat->Nat)(h1:h=2 ^ 2 ^ n - 1) (h2:e=u2 n (ofFn fun i:Fin n=>((fun x:F n=>x i),d i))) (h3:d6 n f [g] [h0]=true) (h4:r9 n b f j c d z e (p5 c.fH u g (c8 h b e PT) NN FL HT)=true) (h5:∀s≤ b,∀i < NN s,bar c (p5 c.fH u g (c8 h b e PT) NN FL HT) (c8 c.fJ b z PT) s i=true) (h6:∀v:Fin n,d v=0\/(d v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 1<=s')\/(d v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 2<=s')):∀t:Nat,nV n f t->b+1<=t:=
 x4 f j c d z e NN PT _ h4
  (q86 f j c.fH u g (ye n f [g] [h0] h3 g (by simp))
   NN FL HT _ _ (b5 h1 _ e h2 PT)) h5 h6
lemma dp {n b j:Nat}(f:Z n)(u z:Nat)(c:Cfg)(d:Fin n->Nat)(xs e:J) (h0 h:List (V)) (h1:List (J)) (NN FL HT PT:Nat->Nat)(h2:j=2 ^ 2 ^ n - 1) (h3:e=u2 n (ofFn fun i:Fin n=>((fun x:F n=>x i),d i))) (h4:d6 n f h0 h1=true) (h5:h.all (fun g=>h0.contains g)=true) (h6:r9 n b f u c d xs e (i9 c.fH z h (c8 j b e PT) NN FL HT)=true) (h7:∀s≤ b,∀i < NN s,bar c (i9 c.fH z h (c8 j b e PT) NN FL HT) (c8 c.fJ b xs PT) s i=true) (h8:∀v:Fin n,d v=0\/(d v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 1<=s')\/(d v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 2<=s')):∀t:Nat,nV n f t->b+1<=t:=by
 have hg:=ye n f h0 h1 h4;have hp:∀g∈h,vh f g:=fun g h9 =>
  hg g (List.contains_iff_mem.1 (kH.1 h5 g h9))
 exact x4 f u c d xs e NN PT _ h6
  (q37 f u c.fH z h hp NN FL HT _ _ (b5 h2 _ e h3 PT)) h7 h8
lemma uy {n b j:Nat}(f:Z n)(u z:Nat)(c:Cfg)(d:Fin n->Nat)(xs e:J) (h:List (V)) (h1:List (J)) (g:Nat->V) (h0:List (J)) (NN FL HT PT:Nat->Nat)(h2:j=2 ^ 2 ^ n - 1) (h3:e=u2 n (ofFn fun i:Fin n=>((fun x:F n=>x i),d i))) (h4:d6 n f h h1=true)(h5:dw n f g h0=true)(h6:∀i≥ h0.length,g i=[]) (h7:r9 n b f u c d xs e (f8 c.fH z h g (c8 j b e PT) NN FL HT PT)=true) (h8:∀s≤ b,∀i < NN s,bar c (f8 c.fH z h g (c8 j b e PT) NN FL HT PT) (c8 c.fJ b xs PT) s i=true) (h9:∀v:Fin n,d v=0\/(d v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 1<=s')\/(d v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV n (fun x=>f (update x v false)) s'->b - 2<=s')):∀t:Nat,nV n f t->b+1<=t:=
 x4 f u c d xs e NN PT _ h7
  (q55 f u c.fH z h (ye n f h h1 h4)
   g (q58 n f g h0 h5 h6) NN FL HT PT _ _ (b5 h2 _ e h3 PT)) h8 h9
structure hA where
 k:Nat
 E:List (Fin k×Fin k)
 lb:Nat
def c4 (c:List hA):Prop:=
 ∀b∈c,∀s:Nat,nV b.k (d9 [] b.E) s->b.lb<=s
def lz {n:Nat}:List (Fin n)->Q
 | []=>true
 | a::t=>!t.contains a&&lz t
lemma q83 {n:Nat} (l:List (Fin n)) (h:lz l=true):l.Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a t ih=>simp only[lz,jY,kt] at h;exact List.nodup_cons.2 ⟨by simpa[List.contains_eq_mem] using h.1,ih h.2⟩
inductive hB (n:Nat) where
 | emp
 | base (idx:Nat) (π:M)
 | f0 (p:Fin n) (t:hB n)
 | f1 (p:Fin n) (t:hB n)
 | b2 (p:Fin n) (t0 t1:hB n)
def t6 (d:List hA) (n:Nat)
  (A:List (Fin (n+1))) (E:List (Fin (n+1)×Fin (n+1))) (c:Nat):hB (n+1)->Q
 | hB.emp=>E.isEmpty&&lz A&&ble c (A.length - 1)
 | hB.base idx π =>
  match d[idx]? with
  | none=>false
  | some b =>
   if h:0 < b.k then
    A.isEmpty&&ble c b.lb &&
    og E b.E (fun i=>⟨π.getD i.1 0 % b.k,Nat.mod_lt _ h⟩)
   else false
 | hB.f0 p t =>
  let A':=tq A p;let E':=i7 E p
  k1 A E p&&(!A'.isEmpty||!E'.isEmpty)&&t6 d n A' E' (c - 1) t
 | hB.f1 p t =>
  let A':=n6 A E p;let E':=tp A E p
  k1 A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2) &&
   (!A'.isEmpty||!E'.isEmpty)&&t6 d n A' E' (c - 1) t
 | hB.b2 p t0 t1 =>
  let A0:=tq A p;let E0:=i7 E p
  let A1:=n6 A E p;let E1:=tp A E p
  k1 A E p&&!A.contains p&&E.all (fun e=>e.1!=e.2) &&
   (!A0.isEmpty||!E0.isEmpty)&&(!A1.isEmpty||!E1.isEmpty) &&
   t6 d n A0 E0 (c - 2) t0&&t6 d n A1 E1 (c - 2) t1
lemma p9 (g:List hA)(h3:c4 g){n:Nat} (t:hB (n+1)) (A:List (Fin (n+1))) (E:List (Fin (n+1)×Fin (n+1))) (d:Nat)(h:t6 g n A E d t=true):∀s:Nat,nV (n+1) (d9 A E) s->d<=s:=by
 induction t generalizing A E d with
 | emp =>
  simp only[t6,jY,List.isEmpty_iff] at h;rcases h with ⟨⟨rfl,h4⟩,u⟩
  intro s c;have j:=vq A (q83 A h4) s c;have h2:d<=A.length - 1:=Eq.mp nA u;omega
 | base idx π =>
  unfold t6 at h;cases v:g[idx]? with
  | none=>rw[v] at h;cases h
  | some b =>
   rw[v] at h;dsimp only at h
   split at h
   . rename_i hk
     simp only[jY,List.isEmpty_iff] at h;rcases h with ⟨⟨rfl,u⟩,h5⟩
     have h6:b∈g:=List.mem_of_getElem? v;intro s c;have j:=pv E b.E (fun i=>⟨π.getD i.1 0 % b.k,Nat.mod_lt _ hk⟩) h5 (h3 b h6) s c;have h2:d<=b.lb:=Eq.mp nA u;omega
   . cases h
 | f0 p t ih =>
  simp only[t6,jY] at h;rcases h with ⟨⟨e,x⟩,y⟩
  intro s c;have j:=px A E p (tq A p) (i7 E p) (d - 1) e rfl rfl x (ih _ _ _ y) s c;omega
 | f1 p t ih =>
  simp only[t6,jY] at h;rcases h with ⟨⟨⟨⟨e,z⟩,h0⟩,x⟩,y⟩
  intro s c;have j:=py A E p (n6 A E p) (tp A E p) (d - 1) e z h0 rfl rfl x (ih _ _ _ y) s c;omega
 | b2 p t0 t1 ih0 ih1 =>
  simp only[t6,jY] at h;rcases h with ⟨⟨⟨⟨⟨⟨e,z⟩,h0⟩,h7⟩,h8⟩,h9⟩,x2⟩
  intro s c;have j:=wu A E p (tq A p) (i7 E p) (n6 A E p) (tp A E p) (d - 2)
   e z h0 rfl rfl rfl rfl h7 h8 (ih0 _ _ _ h9) (ih1 _ _ _ x2) s c;omega
def bc (b:List hA)(n c:Nat) (E:List (Fin (n+1)×Fin (n+1))) (e:Fin (n+1)->Nat) (g:List (hB (n+1))):Q:=
 (finRange (n+1)).all fun v =>
  let tg:=e v
  let E0:=i7 E v
  let d:=g.getD v.1 hB.emp
  beq tg 0 ||
  (beq tg 1&&!E0.isEmpty&&t6 b n [] E0 (c - 1) d) ||
  (beq tg 3&&!E0.isEmpty&&t6 b n [] E0 (c - 2) d)
lemma l0 (e:List hA)(z:c4 e){n c:Nat} (f:u6 (n+1)) (E:List (Fin (n+1)×Fin (n+1))) (g:Fin (n+1)->Nat) (h2:List (hB (n+1))) (hf:beq (u9 (n+1) f) (u9 (n+1) (d9 [] E))=true) (h:bc e n c E g h2=true):∀v:Fin (n+1),g v=0\/(g v=1/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV (n+1) (fun x=>f (update x v false)) s'->c - 1<=s')\/(g v=3/\(∃x y,f (update x v false)≠f (update y v false))/\∀s',nV (n+1) (fun x=>f (update x v false)) s'->c - 2<=s'):=by
 have i:f=d9 [] E:=y8 _ _ hf;intro v;have hv:=kH.1 h v (jG v);simp only[jX,jY] at hv;rcases hv with (h0|⟨⟨h1,j⟩,t⟩)|⟨⟨h3,j⟩,t⟩
 . exact Or.inl (Eq.mp nC h0)
 . refine Or.inr (Or.inl ⟨Eq.mp nC h1,?_,?_⟩)
   . have b:(fun x=>f (update x v false))=d9 [] (i7 E v):=(by rw[i];exact zo [] E v);obtain⟨x,y,u⟩:=fp [] (i7 E v) (by simp[j]);exact⟨x,y,by simpa[congrFun b] using u⟩
   . intro s' d';have b:(fun x=>f (update x v false))=d9 [] (i7 E v):=by rw[i];exact zo [] E v
     rw[b] at d';exact p9 e z _ [] (i7 E v) (c - 1) t s' d'
 . refine Or.inr (Or.inr ⟨Eq.mp nC h3,?_,?_⟩)
   . have b:(fun x=>f (update x v false))=d9 [] (i7 E v):=(by rw[i];exact zo [] E v);obtain⟨x,y,u⟩:=fp [] (i7 E v) (by simp[j]);exact⟨x,y,by simpa[congrFun b] using u⟩
   . intro s' d';have b:(fun x=>f (update x v false))=d9 [] (i7 E v):=by rw[i];exact zo [] E v
     rw[b] at d';exact p9 e z _ [] (i7 E v) (c - 2) t s' d'
lemma g9 (b:hA)(c:List hA) (d:∀s:Nat,nV b.k (d9 [] b.E) s->b.lb<=s) (e:c4 c):c4 (b::c):=fun x hx=>by
 rcases kC.1 hx with rfl|g;exact d;exact e x g
lemma dz {k lb:Nat}(f:Z k) (E:List (Fin k×Fin k)) (b:beq (u9 k f) (u9 k (d9 [] E))=true) (h:∀s:Nat,nV k f s->lb<=s):∀s:Nat,nV k (d9 [] E) s->lb<=s:=by rw[<- y8 _ _ b];exact h
def a1t3:=0xff
def a1t5:=0xffffffff
def l5:=0xffffffffffffffff
def lr:=0xffffffffffffffffffffffffffffffff
def fn:=0xaaaaaaaaaaaaaaaa
def tv1:=0xcccccccccccccccc
def tv2:=0xf0f0f0f0f0f0f0f0
def tv3:=0xff00ff00ff00ff00
def tv4:=0xffff0000ffff0000
def tv5:=0xffffffff00000000
def tv6:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def tv7:=0xcccccccccccccccccccccccccccccccc
def tv8:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def tv9:=0xff00ff00ff00ff00ff00ff00ff00ff00
def ib:=0xffff0000ffff0000ffff0000ffff0000
def ia:=0xffffffff00000000ffffffff00000000
def fz:=0xffffffffffffffff0000000000000000
def sw0:Nat×Nat×Nat×Nat:=(2,0x30,0xc,0xc3)
def sw1:Nat×Nat×Nat×Nat:=(1,0x44,0x22,0x99)
def sw2:Nat×Nat×Nat×Nat:=(4,0xf000f00,0xf000f0,0xf00ff00f)
def sw3:Nat×Nat×Nat×Nat:=(14,0x33330000,0xcccc,0xcccc3333)
def sw4:Nat×Nat×Nat×Nat:=(12,0xf0f0000,0xf0f0,0xf0f00f0f)
def sw5:Nat×Nat×Nat×Nat:=(1,0x44444444,0x22222222,0x99999999)
def ca:Nat×Nat×Nat×Nat:=(16,0xffff00000000,0xffff0000,0xffff00000000ffff)
def sf:Nat×Nat×Nat×Nat:=(2,0x3030303030303030,0xc0c0c0c0c0c0c0c,0xc3c3c3c3c3c3c3c3)
def ny:Nat×Nat×Nat×Nat:=(8,0xff000000ff0000,0xff000000ff00,0xff0000ffff0000ff)
def nx:Nat×Nat×Nat×Nat:=(1,0x4444444444444444,0x2222222222222222,0x9999999999999999)
def se:Nat×Nat×Nat×Nat:=(28,0xf0f0f0f00000000,0xf0f0f0f0,0xf0f0f0f00f0f0f0f)
def dk:Nat×Nat×Nat×Nat:=(7,0x5500550055005500,0xaa00aa00aa00aa,0xaa55aa55aa55aa55)
def sd:Nat×Nat×Nat×Nat:=(14,0x3333000033330000,0xcccc0000cccc,0xcccc3333cccc3333)
def nw:Nat×Nat×Nat×Nat:=(12,0xf0f00000f0f0000,0xf0f00000f0f0,0xf0f00f0ff0f00f0f)
def nv:Nat×Nat×Nat×Nat:=(30,0x3333333300000000,0xcccccccc,0xcccccccc33333333)
def nu:Nat×Nat×Nat×Nat:=(7,0x55005500550055005500550055005500,0xaa00aa00aa00aa00aa00aa00aa00aa,0xaa55aa55aa55aa55aa55aa55aa55aa55)
def nt:Nat×Nat×Nat×Nat:=(60,0xf0f0f0f0f0f0f0f0000000000000000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f)
def nr:Nat×Nat×Nat×Nat:=(30,0x33333333000000003333333300000000,0xcccccccc00000000cccccccc,0xcccccccc33333333cccccccc33333333)
def be:=0x9e3779b97f4a7c15f39cc0605cedc835
def mk1:=0x3fffffffff
def mk2:=0x1ff
def mk3:=0x3f
def mk4:=0x1
def zp:=0x1d
def zk:=0x20
def mk7:=0x2
def mk8:=0xffffffffffffffffffffffffffffffffffffffffff
def mk9:=0x3ffffffffffff
def lk:=0x3fffffff
def lf:=0x1041041
def ld:=0x1d75d75d
def lc:=0x20820820
def mk25:=0xffffffffffffffffff
def mk27:=0x1041041041041
def mk28:=0x1d75d75d75d75d
def mk29:=0x20820820820820
def rt:=0x3fffffffffffffffffffffffff
def mk34:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk35:=0xffffffffffffffffffffff
def la:=0x1041
def kz:=0x2082
def kv:=0x1d75d
def ku:=0x20820
def mk40:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mk41:=0x41041041041041041
def mk42:=0x75d75d75d75d75d75d
def zx:=0x820820820820820820
def kr:=0x1041041041041041041041041
def kk:=0x1d75d75d75d75d75d75d75d75d
def kj:=0x20820820820820820820820820
def zn:=0x7fffffffffffffffffffffffffffffffffff
def za:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def yz:=0x41041041041041
def yw:=0x82082082082082
def yt:=0x75d75d75d75d75d
def yj:=0x820820820820820
def lj:=0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def lh:=0x1ffffffffffffffffffffffffffffffffffffff
def lg:=0x2082082082082
def E0:List (Fin 3×Fin 3):=[(0,1),(0,2),(1,2)]
abbrev f0:=d9 [] E0
def r0:=0x101081828304042060a0c1850c18286061418404041010804202
def x0:=[(0x2a934f2e54,0),(0x332596daa1,0),(0x3c0e39f50a,0)]
def xt0:=[(0xaa,0),(0xcc,0),(0xf0,0)]
def c0:Cfg:=⟨9,18,24,30,mk1,0x3a071ffe00,mk2,mk3,mk4,zp,zk,mk4,mk7,zp,zk⟩
def N0:Nat->Nat
 | 3=>1
 | _=>0
def L0:Nat->Nat
 | 3=>0
 | _=>0
def H0:Nat->Nat
 | 3=>0x790df1
 | _=>0
def P0:Nat->Nat
 | 3=>0x0
 | _=>0
def gc:=[sw0]
def rx:=[sw1]
def sg:=[gc,rx]
def pa0:=[gc,rx,gc,rx,gc]
lemma lq:(range 4).all (fun s=>jM ((bar c0 (i9 c0.fH be pa0 (c8 a1t3 3 xt0 P0) N0 L0 H0) (c8 c0.fJ 3 x0 P0)) s) (N0 s) 0)=true:=by decide +kernel
lemma lb0:∀t,nV 3 f0 t->4<=t:=dp f0 r0 be c0 (fun _=>0) x0 xt0 sg pa0 [[(1,2)],[(0,1)]] N0 L0 H0 P0 rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (s9 lq) (fun _=>Or.inl rfl)
def E1:List (Fin 5×Fin 5):=[(0,1),(0,4),(1,2),(2,3),(3,4)]
abbrev f1:=d9 [] E1
def r1:=0x404a162a0c8080a446180404a110c0c404246030c20045180644282123018622606060644c0c0c0c8981818191303030322606060668c982a44e1a30346161c346062c2c3860654991160ca142850a122448912142850a142448912242850a1428a1220281284880508485091008a090a100942440502
def x1:=[(0xaaaaaaaa4cc5404ea8c6318ac446fc0007feb111a0,0),(0xcccccccc9408ca29318c631c119fac1ff80104640b,0),(0xf0f0f0f038a293025318c630a7fb43e0003e2982d0,0),(0xff00ff0001302530c6318c673ee40800ffc1c03902,0),(0xffff00003a530c940c6318c7f90873ff00000e421c,0)]
def xt1:=[(0xaaaaaaaa,0),(0xcccccccc,0),(0xf0f0f0f0,0),(0xff00ff00,0),(0xffff0000,0)]
def c1:Cfg:=⟨50,100,130,136,mk8,0xffeaf8c81c71c71c7ffffffffffffc000000000000,mk9,lk,lf,ld,lc,mk4,mk7,zp,zk⟩
def N1:Nat->Nat
 | 5=>1
 | 6=>1
 | _=>0
def L1:Nat->Nat
 | 5=>0
 | 6=>0
 | _=>0
def H1:Nat->Nat
 | 5=>0x6ed0be
 | 6=>0x6ed0be
 | _=>0
def P1:Nat->Nat
 | 5=>0x0
 | 6=>0x0
 | _=>0
def gs1:=[[sw2,sw3],[sw4,sw5]]
def au1:Nat->V
 | 0=>[]
 | _=>[]
def ap1:List (J):=[[]]
lemma lp:(range 7).all (fun s=>jM ((bar c1 (f8 c1.fH be gs1 au1 (c8 a1t5 6 xt1 P1) N1 L1 H1 P1) (c8 c1.fJ 6 x1 P1)) s) (N1 s) 0)=true:=by decide +kernel
lemma lb1:∀t,nV 5 f1 t->7<=t:=uy f1 r1 be c1 (fun _=>0) x1 xt1 gs1 [[(2,3),(1,4)],[(2,4),(0,1)]] au1 ap1 N1 L1 H1 P1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 1<=i from hi) with ⟨k,rfl⟩;rw[mF];rfl) (by decide +kernel) (s9 lp) (fun _=>Or.inl rfl)
def E6:List (Fin 6×Fin 6):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]
abbrev f6:=d9 [] E6
def r6:=0x804106061500822c4ca820090b1464820202141861804506061501014a093040208b012a1121481828360a090612141b050483090a0d828241848506c14120c2428360a090612141b050483090a0de3868c582c54a1a3262c0d1258a94a832253252a383054c8cf1a2c4c90e0c0d2a33a64a8d162428348912244891222448912244890a142850a14270e1c3870e1c2244891224488a142850a1428e18284480c1421222428050248890a0220512122281014884e18284480c08052223860a0c1420202
def x6:=[(0xaaaaaaaaaaaaaaaa4ce38e4c02930e1c3870e1c4082d9447ff0003f80fe004082d944400,0),(0xcccccccccccccccc3804d338a0253264c993264093426ffd0901fc00001fc09342600109,0),(0xf0f0f0f0f0f0f0f094002594000e142850a142a92083fa9ab2fe0007f0002920800a9ab2,0),(0xff00ff00ff00ff00013000a0c4c0489122448931c2fc4310dc000007f01ff1c2004310dc,0),(0xffff0000ffff000000e940013300a142850a143e3f0883e0e0000007ffe03e000883e0e0,0),(0xffffffff00000000025380025978c183060c183ffcf30c0300fffff80000003cf30c0300,0)]
def xt6:=[(fn,0),(tv1,0),(tv2,0),(tv3,0),(tv4,0),(tv5,0)]
def c6:Cfg:=⟨88,176,206,224,mk34,0xffffffe8eeeceae81c71c71c71c7ffffffffffffffffffffff0000000000000000000000,mk35,lk,lf,ld,lc,la,kz,kv,ku⟩
def N6:Nat->Nat
 | 6=>1
 | 7=>14
 | 8=>1
 | _=>0
def L6:Nat->Nat
 | 6=>0
 | 7=>4
 | 8=>0
 | _=>0
def H6:Nat->Nat
 | 6=>0x3a0f39
 | 7=>0xfebd69fa694af58505f36e68e0d75cb6bc27974b798d306b4aeee2418be33aef8a3a85243a0f39001f92
 | 8=>0x3a0f39
 | _=>0
def P6:Nat->Nat
 | 6=>0x0
 | 7=>0x5000000040000000280000000700000030000000900000006c000000740000007000000005000000010000000b0000000000000024
 | 8=>0x0
 | _=>0
def g6:=[ny,nx]
lemma ln:(range 9).all (fun s=>jM ((bar c6 (p5 c6.fH be g6 (c8 l5 8 xt6 P6) N6 L6 H6) (c8 c6.fJ 8 x6 P6)) s) (N6 s) 0)=true:=by decide +kernel
lemma lb6:∀t,nV 6 f6 t->9<=t:=tk f6 r6 be c6 (fun _=>0) x6 xt6 g6 [(3,4),(0,1)] N6 L6 H6 P6 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (s9 ln) (fun _=>Or.inl rfl)
def fb:List hA:=[⟨3,E0,4⟩,⟨5,E1,7⟩,⟨6,E6,9⟩]
lemma hT1:c4 fb:=g9 _ _ lb0 (g9 _ _ lb1 (g9 _ _ lb6 (fun _ h=>by cases h)))
def E7:List (Fin 6×Fin 6):=[(0,1),(0,2),(0,3),(1,2),(3,4),(3,5),(4,5)]
def f7:Z 6:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 3&&x 4)||(x 3&&x 5)||(x 4&&x 5)
def r7:=0x10108182830808085061890a44c951a2208a060a0d201441818514046060a0c60114181852228918062490128182832421130506100820c0c280808085061908a44a01892804906061501010a0c3060a0c0612141b050603090a0d828301848506c14180c2428360a0c0612141b050603090a0d828301848506c14180c2428368c98b058a943464c581c346162a52a0e1a32604a64a58a8e0c153232c4c706069519526345890a0d22448912244889122448912242850a142850942850a142850912244891224448912244891183060c183060a142850a1428a12224060a1091121403050848890a02848890028909222281014884a1118100a4445090c1420202
def x7:=[(0x2aaaaaaaaaaaaaaa933808d34d38d30003a34c00e1c3870e1c38720408aa54ffc000fe0007f000081022a95200,0),(0x3333333333333333254ff54e94e6a5a004da380122448912244894489115bfaa407f0003f8001fd122445600a9,3),(0x3c3c3c3c3c3c3c3c0e9403a53a500e000940940142850a142850a891221feb54bf8001fc000fe022448800ad52,3),(0x3fc03fc03fc03fc000013000a285404d301500e68d1a3468d1a340e1ffe1020700000000000fffc3870004081c,0),(0x3fffc0003fffc00000025a00000b2894e000a13a142850a142850f1fc3c60c18000001fffff0003c000f183060,3),(0x3fffffffc00000000000e0280000003a502c025c183060c183060ffe3c1830603ffffe000000000078f060c180,3)]
def xt7:=[(fn,0),(tv1,3),(tv2,3),(tv3,0),(tv4,3),(tv5,3)]
def c7:Cfg:=⟨102,204,276,294,mk40,0x3ffffffa3ffa3aba071c71c71c71c71c71c71c7fffffffffffffffffffffffffc0000000000000000000000000,rt,mk25,mk41,mk42,zx,la,kz,kv,ku⟩
def N7:Nat->Nat
 | 5=>2
 | 6=>8
 | 7=>29
 | 8=>10
 | 9=>1
 | _=>0
def L7:Nat->Nat
 | 5=>1
 | 6=>3
 | 7=>5
 | 8=>4
 | 9=>0
 | _=>0
def H7:Nat->Nat
 | 5=>0xdb6fbcb59fba
 | 6=>0xff4208b8920aa522bf75dad66127d83e4ab5329e30073865
 | 7=>0xf6a0f1cdee20cc92b8cb3eaabe18aeb8920aabab409e48b08bb10987d58b7fd1897e822678ec1b73bbc36127d854ce3551601750a3d94acccc477f9a42f4983e088739321e2aff512322a72181e91a87070e618f0260cc
 | 8=>0xf6a0f1be18ae9f3eed73bbc36127d842f49840121b2181e91a870713d354
 | 9=>0x6127d8
 | _=>0
def P7:Nat->Nat
 | 5=>0x1c3d01000839
 | 6=>0x1801c4a01000c3900002c3d0080542d000000000000043d0080489900805441
 | 7=>0x145c00800c7a000000720080105601001403010008390000107200801042000010520180104a00801876008018a20100083b008014540000000000801c720000243e000008010200184a01001001000014240180103d0000003e0000083a010024a20000144000801401010010620080189a
 | 8=>0x5c01000003008000020080005400000000000000240000003c000000400080000100000034
 | 9=>0x0
 | _=>0
def tg7:Fin 6->Nat|0=>0|1=>3|2=>3|3=>0|4=>3|5=>3
def gs7:=[[ca],[sf],[se,sd,dk]]
def au7:Nat->V
 | 0=>[]
 | 1=>[se,sd,dk]
 | 2=>[nw,nv,dk]
 | 3=>[sf]
 | 4=>[ca]
 | _=>[]
def ap7:List (J):=[[],[(2,5),(1,4),(0,3)],[(2,4),(1,5),(0,3)],[(1,2)],[(4,5)]]
lemma lm:(range 10).all (fun s=>jM ((bar c7 (f8 c7.fH be gs7 au7 (c8 l5 9 xt7 P7) N7 L7 H7 P7) (c8 c7.fJ 9 x7 P7)) s) (N7 s) 0)=true:=by decide +kernel
lemma lb7:∀t,nV 6 f7 t->10<=t:=uy f7 r7 be c7 tg7 x7 xt7 gs7 [[(4,5)],[(1,2)],[(2,5),(1,4),(0,3)]] au7 ap7 N7 L7 H7 P7 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun i hi=>by rcases Nat.exists_eq_add_of_le (show 5<=i from hi) with ⟨k,rfl⟩;rw[mF];rfl) (by decide +kernel) (s9 lm) (l0 fb hT1 f7 E7 tg7 [.emp,.b2 2 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.b2 1 (.f0 0 (.base 0 [0,0,0,0,1,2])) (.f0 0 (.base 0 [0,0,0,0,1,2])),.emp,.b2 5 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2])),.b2 4 (.f0 3 (.base 0 [0,1,2])) (.f0 3 (.base 0 [0,1,2]))] (by decide +kernel) (by decide))
def fa:List hA:=[⟨6,E7,10⟩]++fb
lemma hT2:c4 fa:=g9 _ _ (dz f7 E7 (by decide +kernel) lb7) hT1
def E12:List (Fin 7×Fin 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(3,6),(4,5)]
def gf:Z 7:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 3&&x 6)||(x 4&&x 5)
def r12:=0x88061460614101489928344852264a0c1013068c83404052a34c0202021418640208b132a02010418185100522c4a2480248d131240208b012a1084441818544052060a0d20144181852228c12120c20202141861406148062488ca9202891804506061501014a093022090b0064a121c81828348090850619208a9218283046a480a26201841818528092300c4984850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0d84850483090a0ee58992a474e3c1e3868c582c54a3a72e3c293464c581a25b3569d172cd8992a4c858a94a83227365ab1a2a64a547060b9b1d6a74a3434c8cf1a2c4c90e0c0f2e3ab161a54674c951a2c4850793264c993264c98b162c58b162c5870e1c3870e1c352a54a952a54a9468d1a3468d1a270e1c3870e1c382850a142850a1470c0c1422a51a070c14224060a1193161c1092224280502c98b0e0a94684485060244485011038b0d185051212228101c986a51a1120a44270c142240604039315489092223860a0c1420202
def x12:=[(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa4d34d300e3934c02a34d38ce4e34c0a933804d3001c1c1c1c1c1c1c0840841222daca9447fff80007f807f800001081082445b5952888000,0),(0xcccccccccccccccccccccccccccccccc3a596539300e01300e94e553a8038a4e54c000e4c64646464646464400929a0442537fffd284807f800000007f880125340884a600002509,0),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f094e38002502538e0153a502501a94000e9682a5a82828282828282a92921044883ffd2a9ad597f80007f807f8052524208910000a5535ab2,3),(0xff00ff00ff00ff00ff00ff00ff00ff0000000e3804c09404c0000680955a0c0000159400191919191919193e31c017fffc020031006e00000000007ffffc638020000004006200dc,0),(0xffff0000ffff0000ffff0000ffff000000000e4c0380025300000b0002801394000ae0096424242424242431fe3ff87008841c3e08700000007fffff8063fc0000e01108387c10e0,3),(0xffffffff00000000ffffffff0000000000ef8094094038e968a28000000025318a2300032828282828282801fffde780f31860c031807fffff8000000000007bcf01e630c1806300,3),(0xffffffffffffffff0000000000000000b0000000000000000000000030c00002800c3280101010101010103fc03e07ff03e07f003e007fffffffff800003807c0ffe07c0fe007c00,1)]
def fw:=[(tv6,0),(tv7,0),(tv8,3),(tv9,0),(ib,3),(ia,3),(fz,1)]
def np:Cfg:=⟨143,286,388,448,za,0xffffffe8ffecffe8ffffffe8eeeceae81c71c71c71c71c71c71c71c71c71c71c71c71c71ffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000,zn,rt,kr,kk,kj,yz,yw,yt,yj⟩
def N12:Nat->Nat
 | 5=>1
 | 6=>14
 | 7=>62
 | 8=>185
 | 9=>30
 | 10=>1
 | _=>0
def L12:Nat->Nat
 | 5=>0
 | 6=>4
 | 7=>6
 | 8=>8
 | 9=>5
 | 10=>0
 | _=>0
def H12:Nat->Nat
 | 5=>0xabbcf4
 | 6=>0xfd9644ee0520ec3af6b8f06bb1c310961b578dd4be8b46ef5c6eed55edfd398e2e3566be1db5880c21de
 | 7=>0xea85b8ea4027dd9b21d8badfd87400d63ce8d42c6dd17089cec13acc90dbcafdd7c842e0c615b3bd0202b82e8aaf909eae483da3908c9d60bf9535d293b7f08ff8168f18c587ff2b7deb467c13767bd65a7a8bab79253773df616bd79268deb867f68c644e2d6314315c6eed5bef72547c6e4b87c14a7bcb43e1cd3fde703b62eb3aea473a3df8353cfb3188722d19e12c43922687f623ec91223f3f1f454319a49a17f8d814444f12a39312a1d11234420b600109cd9e046e43
 | 8=>0xfd37a4fbcbdffb7fb6f9dddbf8acdef62538f59073f4144af270aff20ddaf10b1deeb900eb2050ea841eea4027ea2f7eea0ca4e817c4e7c76ee6b6e2e62416e6167ee2148fe0c41adf7d9cdee409deb6abde25c4dc2b13dbfe4cdb2f80db2421da840dda6e41d97758d88031d51216d4ff0fd458cad33db8d18d10d17089d160f1d05bb1d04610cf82facf0a82cea0e8ce82edcdcd3ecbfe65cac509c9dca2c71080c66292c49434c45b10c378ccc3718ac30567c2e63bc19e5bbe5cbabdf320ba490aba3e97b9b4b4b865feb82e8ab6a424b6002bb5df20b35495b1eca7afa00cae483daa0651a8afaba70c53a6febba3f93da34f68a2a034a065d99fef519e14f19d8b649bbd4d9744e893932a91ecaa8db26e8ae37788e66888c23287f4ba87945184403183ce7881440880832b7ffb537d6ff77c11e27aed3b79bb6e785eed77d11575775d741c8c73333a72d17c6c93646c8d496c47216b7da86a72b26a5d296a0c0f65b7c564df9961f8dc610fc060e43a5f62d15efd095d5b375a4104586e49585f78568c7b5604c9547c6e50827d500b4a4fae134f733f4e2b974cdecb4cac034c05fa475df44637d34590cc437f47422c4540fdd540cc3e3fcabe3dc85d3d72f839df8c37af9137325b36157f353cfb35130d318872304f372687f625ab6a2469812271e121f2431fe0891ef2a71bebe51b03ca188cb7159dfa157d0f14444f13d51013aced13a228136ba30e7a390d39eb0b19370a93f30a8a4309bb22097d9f057a55031c98
 | 9=>0xf270afe3f118db2f80d9e775c71080c38c44c2e63bbfbd01baa831ba3e97b6002bafa00caa1aa3a9bc56a651c89e1055872eee84403179bb6e785d59781fd6741c8c5d5b37568c7b42dea63fcabe3e12a0353cfb31887205aeb5
 | 10=>0x318872
 | _=>0
def P12:Nat->Nat
 | 5=>0x3075
 | 6=>0x509d0000684a000064510000682b0000ac7a000068230000943d0000683b0000b4750000489d00000c76000068730000685300008c51
 | 7=>0x2609d0001f0760000649b0001e43d000260d10000649a0002242d000268d10001f855000224d10002a89b00004cc90002503d000218550001dcd900009451000090c90001b4820000649900006453000158550002a8530002389d0002a83a00014cd10000f8cd0000d0760002a839000298c30001b4760001e83d000264c9000104560000643b00011c2d0001b4750000b0550000d8d90000b02d00026cc900016c3d0001b44a000088d10000647a0000642b00006c9b000000000000647300025451000074560002a83b00028c9b00017c5100000c550000e4cd0000d89d00003026000154c3000034a90000882d0002a8730002a82b
 | 8=>0x89c0000103e0000007600003c9a0000207a000074d30000585200004c56000004400000200100004c3b00001cfb0000604a0000702e00005c7600004ccb000054620000603e0000745100001caa00007471000074990000183e0000589a000074c900006cd30000189f0000205600000c3e00006ca20000043c000010760000549a000018010000143e0000583e000058820000705200001c010000543e00004c7100006cd10000104a0000608200000c4a000020720000548200001ca20000503e0000540100005494000064db00000802000004080000740100005c40000060a2000028720000084c0000209a000004c300004c9a00000864000008bc0000642a0000048c00004cd300000056000050d9000034720000042800006062000048a30000082c00000407000010c90000086800007453000074730000749b00005c020000203d0000204a000074cb0000209400002052000020620000285600001862000014560000489b0000287a000034d300000c6200004c99000030a300004c5300000403000074fb0000743900001062000054a2000034d10000086c000008010000040100001c9d000020d30000085800000424000020420000643e00004c3900006cfb00005c78000018aa0000246200000c560000649a00004cc90000643a000010cb000008940000705600005c3c00003c3a0000046c000008ac000064fb00006c010000047c00004c73000018d9000028a20000349a00001482000060760000642e00006c4a0000608c000054fb00004cfb00006c3e00004c01000010d30000743b000048c30000283e000004740000003e000024a200006c7200003cfb0000243e000014760000049b000010820000000000005c2c0000085600001876000068560000683e00005c01000028010000749a00000830000014a2000034fb000030c30000689e0000189d000064c900000c72000050010000547200001c3e00004c9b00002cc300006c6200001c56000028fb000024fb000020fb00004c51
 | 9=>0x40000000040000003c000000940000000800000054000000c300000034000000440000008c0000002800000007000000050000000b00000048000000090000000200000003000000010000004c0000005c000000240000006c0000007c00000064000000740000002c0000009b0000000000000084
 | 10=>0x0
 | _=>0
def ie:Fin 7->Nat|0=>0|1=>0|2=>3|3=>0|4=>3|5=>3|6=>1
lemma fd:(range 11).all (fun s=>jM ((bar np (uh np.fH be (c8 lr 10 fw P12) N12 L12 H12) (c8 np.fJ 10 x12 P12)) s) (N12 s) 0)=true:=by decide +kernel
lemma lb12:∀t,nV 7 gf t->11<=t:=mf gf r12 be np ie x12 fw N12 L12 H12 P12 rfl (by decide +kernel) (by decide +kernel) (s9 fd) (l0 fa hT2 gf E12 ie [.emp,.emp,.f0 6 (.base 2 [0,1,0,4,2,3]),.emp,.f0 5 (.b2 6 (.f0 3 (.base 1 [0,1,2])) (.f0 3 (.base 1 [0,1,2]))),.f0 4 (.b2 6 (.f0 3 (.base 1 [0,1,2])) (.f0 3 (.base 1 [0,1,2]))),.base 3 [0,1,2,3,4,5]] (by decide +kernel) (by decide))
def E20:List (Fin 7×Fin 7):=[(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(3,6),(4,5),(5,6)]
def ry:Z 7:=fun x=>(x 0&&x 1)||(x 0&&x 2)||(x 0&&x 3)||(x 1&&x 2)||(x 1&&x 4)||(x 3&&x 5)||(x 3&&x 6)||(x 4&&x 5)||(x 5&&x 6)
def r20:=0x202225418648890a546982020214186100522c4a2480242c519220092344c4a008418144848851264695010858a93088061060615121481828342212280a26008418144808088920a18202021418685062060a0e08843804c82222a480a26242821418618045090c16208498144822090b006492214418185404052824c110a858a52a28092300c4b03090a090612141e061214120c24283c0c24282418485078184850483090a0f03090a090612141e061214120c24283c0c24282418485078184850483090a0f262c382e58992a474e3c3262c381e3868c582c54a293464c581a2572cd8992a4c858a94a83226ac68a992951c182d6a74a3434c8cf1a2c4c90e0c0eac5869519d325468b12141d4a952a54a952a54a3468d1a3468d1a30a142850a1428509224489122448912224489122448912242850a142850a14270e1c3870e1c387050a142850a1428524448501c3030508a946844850601c3050890182844248890a0140aa51a112141809112140440d185051212228101a946844829109c305089018100d489092223860a0c1420202
def x20:=[(0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8e38e4ce0004c04d38c028e4ea8ce540a93000000e070381c0e070381c8088404222eb29447ffe00ff8000000ff8000040442021117594a22000,0),(0x33333333333333333333333333333333134d30134c038e3a50005539400132804ce2bf4c32190c86432190c86504100a984414dfffca1200007fc01ff00003fe8208054c220a60000509,0),(0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c2596538038094094e2808e53802a58e8025000a8140a05028140a0502a29229104883ff2a9b565ff00003fe00007fc011491488244000954dab2,3),(0x3fc03fc03fc03fc03fc03fc03fc03fc000000940013000000553000013540b1300031300c86432190c864321903e031c17ffc0803101b800000000000007fffe1f018e080000401880dc,0),(0x3fffc0003fffc0003fffc0003fffc0000c000025940013000000300000a000009404c09520904824120904824031c3e3ff00a11c3e21c1ffff8000000007fc0018e1f00380508e1f10e0,1),(0x3fffffffc00000003fffffffc000000000fc038e38efe5038b0e00000c00000e3389653341a0d068341a0d0683c1fffde00f0600c006000000003ffffff80001e00000f0078300600300,0),(0x3fffffffffffffffc0000000000000000000000002500ea00025000e2533802500000e028140a05028140a0503fffc0207f0381f003801ffffffc0000000000000fe0103f81c0f801c00,3)]
def fv:=[(tv6,0),(tv7,0),(tv8,3),(tv9,0),(ib,1),(ia,0),(fz,3)]
def nn:Cfg:=⟨153,306,408,462,lj,0x3ffffffffffb3ffa3ffffffa3bbb3aba071c71c71c71c71c71c71c71c71c71c71c71c71ffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000,lh,rt,kr,kk,kj,mk27,lg,mk28,mk29⟩
def bd:Nat->Nat
 | 6=>1
 | 7=>51
 | 8=>557
 | 9=>410
 | 10=>19
 | 11=>1
 | _=>0
def L20:Nat->Nat
 | 6=>0
 | 7=>6
 | 8=>10
 | 9=>9
 | 10=>5
 | 11=>0
 | _=>0
def H20:Nat->Nat
 | 6=>0xa42216
 | 7=>0xf516ddf3d698f3b005ef2d88ef296dec3ef7e16af5dac726d875c4cfaf00cbee06ca61babe5151bba5feb88817b15ee4b07008b008d0a860e9a1a97d9f95879b582c800dd478105a72a6956d10426ab7766655f663c4b9604d3a60096c55fd9f5544855101a64b7aac411bdc38e87e32dd1431e16028d5d72515fa21f0eb1e016f1ab779168c3610bf0810a6890b76a30a4dfd08ccdf07c914
 | 8=>0xff685cff5216ff0ad8fe2f92fdb975fc3e2cfbb49ffb9938fb937cfa5699fa2f5ff9f2a7f9b957f9a091f94e2af8b624f842bcf83bccf724cbf6262ef5938cf52b62f5275af516ddf4c749f46d38f441e4f3e634f334b2f32c8af2c99df29fe5f29ceaf1b87df185e9f180e0f1640bf15542f0fea8f00069ef296def07adef0623ee81c9ee2129ee0febed95d0ed331ded0541ed01e4eccbcaea706be7f1c1e7a100e78497e74fc3e6953fe68025e4ca19e4c4f3e47cc3e4734ee3c687e38b28e2d928e1ee0be1df9ee17396e04f8adfb725df95daddec46dde6dedd364bdc85c9dbfe57dabde3d9b5f8d98160d9180ed90713d8e425d7ff38d794c6d77473d77233d75052d73b4fd59ce5d5795fd54188d52279d47a8bd446aad40458d3db94d3b9ebd3a916d396a6d2dffad1fcf6d1cdfad17648d164fcd139c3cffefacff265cfdbb1ce8aa1ce7a52ccd9b9cc502ccb7d46cb6aabcb66dacb0f9ccaf976cacb81ca54ecca3468ca2998ca1e98c9c1e7c955dbc94ac1c9164ec8e865c8c647c8b151c8a19ac80bdbc77833c74bbfc6fa90c5e5b9c5de98c5aa60c52214c4f355c4c196c42305c3d1dbc377d8c2e192c2d7f7c2b03cc1d951c1051ec0e5e8c0a75abebcb6be48f4be3bbabc8344bc0d67bbe807bb4706bb3bc2bb0b38bab9b6ba7fb8ba48abb9eab3b8ce66b85a99b7ab30b6ebe4b6e0c5b6d6ebb66270b65919b647aab63bddb6371cb5e572b5445fb510b1b4bed5b49842b49233b42eb8b42640b3be8fb35943b341dab304f9b150c3b0e950b05e5ab03167afb85eaf7b04af6086af573caf307aaecacfaea15cadc0c7ad8218ad2734ab6656aaacaeaa16bea97513a8d44ea8d348a8b59aa88036a668a4a64576a643ffa63f3ea55c51a44eada30978a2eb0fa2e154a2dd36a2008ba1f802a1ef869f849f9f29f19deaaa9d47be9d234b9cec8d9bf9249b85819b03ef9afee799a8559921f197388296c20c94b4b1947de693fe82939b0992fc6d92a5ab9299989232be90d61e90a3a8904d1f8fe90a8fe5e08fa9028f9d6f8f22948ee9918d8d598ced928ce5578cd87f8c40cd8b49f78a34e989d00e898348897fa989720c895bcf8787dc875c4d8665fb861ee585e15b8564ef84991f83a7c482d2b58281ff8224cb808650808003804ae8801a157f94d77ee5727eb1827e6c877cc3227c962c7c786c7c25d17bba547b54917a7b2c7a2b9f7a145c79b84578d2b378b64778a7a8788c94784e517827be77fcca77d99c778e5376018d75b15075732274fc9b74f3c174a8aa74757a74559474313d73b56f73725772a6957294a87288ed7278ce715c0f7102a270f10d70b6b06f8d6f6f2a1b6db44f6d17a56cd7686c94f46c32b26bddbe6a90e66a8faa6a23e76a007969fab369eec469ce666943f568f76868f39a68a7c968a1e567ccf066c3df6570e86485ac648505647f27640ef9640e7964015a63178d63015362fe0962495c6091f2608554604d3a5f23bb5ebf325e78525e38c85e31915de4045dd4f35db8b05d66005d50fb5c96445c40695b33ef5b255d5b085a5ac4f15a80d35a6cd059205058117a56cc11568be95670a755c3a35542b9553b24532f7951be16519a5a51828050d0ef50a09a505eba50496d5002704ffc104fac374ed9734de47e4dc0d24c951a4b01b84ac4784a5d2e49e27749e1ca4971aa48cbc6483d904811f1475340468e5746849e46242b45e9ba44e2f0442dab4422d4441ac34418754406444346e342c0b24265c5423fb34102bd4014fd3fe5ee3fab7b3e3d5f3e17223dfe443d72643c09943aab7f3a562a3a37cd39f202399cd438e85237231a36dd09369cc2366ab235f94535c4ea35872c35513f34de4a34827d348089342b7233fef03276de3225e431dcff2fdffe2fdbaf2f249f2ecba22cd8a22ccc202ca71b2ca31a2c27262ba30b2b3de52b2f652b145b2b027e2ad2112a8f88295a7b2947d7278a25273009271fad27191d26292325abc82536e925254e24cbef24980b2490f4245423243e652435b02414d022d91222b4d422adbe22998922892821e0b221df9c21357720e10820d2a21fcfe51fca2b1fafef1f58181e9fbe1e50781c9ad81c3e221bd16e1b64001aa7681a75361a472c19b1e419117118e64f18c2e017ce0817446c172c5e16d09616a483169f7d15bb5314ccfb142c1613fdd913e1e113d423134c8a12e9a91011100ec9ed0e20070deace0de10a0cea8c0bdfb70aefdb0a5a88094b7007def207b9290744f907386e06c33806aaf00699e10665f50616a30606a405af4c03f97203bcf00346ff03000e02253d0184e301259900f5b10038a8
 | 9=>0xff0ad8fdb133fcc89dfb37f5fa5875f9d9e0f8cd4df887d0f842bcf7bfadf6e301f5f727f59913f5275af4d0f0f4b35cf3d698f18a60f14f21f03db3ef551def12edee81c9ed6843ed0cf3ecfb84eba7d3eb22aceb1450ea706bea4c2de9b63be6c4c8e4c4f3e4c15ce4182ee3d54ae3c14fe395fbe37165e358abe260c1e1a0bee19f6de12971de9c43de7035de2178dd283cdd2197dc8127dbe84fdb46d3da1874d9ce8cd9cc9cd9c84dd8df6bd88f5bd857eed82a2cd77babd77473d6a4aed639c7d56931d51664d4f1ced4e616d466a4d3b9ebd39e1dd33d78d21430d164fcd105ccd0a1f4cffefacf79b4cdc98dccd9b9cca9d3cc96eecc502ccc3036cbb18ccb4ef5cae46ecadc85cab08fc955dbc8c647c7a826c6667fc5458cc28d5dc27de4bf8f27bebcb6bda4e7bcdae1bc5ceeba48abb8fa36b8f425b7ab30b728cfb65919b647aab62c7db60f97b5f3b6b50a64b4f735b42b2cb36c11b312dfb304f9b0e24db0bdb7b0b031b03167b008d0b0050eaf6b82af6a06af573caf503baf374faea15cad149dac617eab4737a9be1ea88e92a88036a8587aa83053a80ab7a750cba72577a71adea700e1a6cf61a668a4a5ad30a387aba2f6fea2e154a23268a1f802a1dcbba0ea6f9f75999f38d49dd3b79d5e089d1d989c4a9e9c3dd99c1dbe9bd59f9b582c99c7a8996c719921f19875929834d59828d7977714973882972d9996abbc95d1769595fb95781d9425b593d61b92dd87927ae591da388ff2248fa9028ead988e6c018d926f8d79a28d75ee8c4a768c40cd8be4848aa29e89309088c72f88049d877f368724408665fb83df2283af9983a7c48311fa82bf4482b1728193ba80f06580ba0680a97e80661280026e7fb3177d77557cc3227c0df77a1f8d79e4e17913b878543a784e51782fa477f8d0778e5376dbf37680c7766ba275657d7540e774fc9b74f65d74559473ed367339ed72f98272f292723f977173b470f10d6e8ccb6de4b26d53b06cd7686c71616c37b26c00a56b9e0e6b75926ae0ba6abc246a8faa6a20496a007969a4556982a5696873695e0f685c5c683968680a90679f3066b598665c426633ed6541d8651d4263c9916366bc6307db62c38a622ae961aade61194b605b20604d3a5f9ac45eff705e59895e1b235d57245d1a6d5cac075c30d55b7a695b54af5ae8dc5ad2c059a9bf598e49598ac758096e5691f3567b965629ab5549fa5481d753ee075303f252274450ff4a50496d4f7ea64d23ce4c88624b7bc44ae9214951d44786ba467a874511f64428454399af426fa24230ae4211a84139884102bd40dba540da583fd1a13fc4b23f13753e4d2a3e08443c472c3c24b83a6b6f37cf72377cb23749c436b4c5366211351a1834827d31e160319ff53115e330cb4e2fbcf92f884c2f13562ddf022dbfa52cf7ef2c998f2c58802c27262c01132b99da2b972a2abf962abd0c2a61762a0c9b27ce4f27590d2697d025707d243e6522d91222adbe22a9522289282214cc21f0eb21357721126720d2a22088071fcfe51f400e1ea3a91d53001d498c1c9ad81c75ea1c0a431be5ad1b73851a91fc1a492f19e58d19b1e41948e618e64f17aaaa168c36167e7614a84a13fdd913d42312b5e00fb9b70f6dd30cea8c0c12650b192c0aefdb0ad1b909f44809515a09381208ab75086d9e08096107c9140744f907292b0703e306804803c3d70350cd
 | 10=>0xee81c9e4c4f3d8df6bb5f3b6b304f9a88036a2e15482b1726cd768604d3a59a9bf2abf9622adbe22892821357718e64f13fdd912b5e009f448
 | 11=>0x604d3a
 | _=>0
def P20:Nat->Nat
 | 6=>0xb02f
 | 7=>0x80c90007c47100011899000068d10002189d000118510003cc390001dc510003a47a0003cc230005c027000118c90007402e0008109b0003a46a0003cc3b000810730000fc390001b8510003cc9b000000cd0007c4390002ac790003cc5300061c3d0007e83d0003cc730002ec5500046cd1000000000001bc55000154790007cc510001b8710001b8c90003cc3a000030490002acd10007c4510008102b000154590007c499000810530003a4270000fc510002c0550008103b0002aca10007403a000154d10007c4c9
 | 8=>0x46ccb0005d0990002a44a0000bc54000428c90005245a0005185a00046cca000018c0000314d20002d05200064d0500013401000544d20003285600056cd30003383e000270390003ec5100007c350003d49a00038c9e0000b801000054c9000284520005283500013480000364560003ecc90004843d0001a43600046c730001b8510004ac750003b4710004bc290000a85b0002f476000154510005307600017c9d0000343d000524ca000224340004dc8a00014c390003b501000624880006242800038c3600040c5a00006c3e00006440000624980003447a0004dc2d0000fc55000064280003342900022428000438d10005dc5600025451000110390000bc60000474610005bc710000a8a30000142b0003f03d0004808a0000e0510001a49e000480ca000014c90004c90900001471000070560003887a0005d0790000387300002028000280290004407a0000b8530005183d000004ca0003285a0001e4a20004c899000038cb0001389b00040c410002ccc90003645a0002d0ca0000c4ce0002d03f000134280000208c0002cc9900026c3d0000149b0004144a0003507a0000583e0004c9010001a4d20002f4320004f88a00041452000414620003288a0004289900040c6a000478560005d0a10001fc9a0004390900003899000018a80000643c000270c90000b87300017c0100049c7600063052000058d2000018600000389e0002fca6000270990000a8d3000428510000843d000540900006305700046c9900030c8a00003c760002450100040c2d000284d2000438990004f85a00001453000244c900036c320003ec990003bc8a000030d20006248400046c0100042839000488550002d03a0003b4c900053c2e00029c29000470550002a0cd0000c43e0000449e0004dc5a0005fc3d0002a462000228760001c85a0003b451000438a10005e0530000f43e0000d09b000624800004807a0004103d000388d2000624600005d0c900064ccd0001903d0001bc5a0000b09e0000a87b00025051000224030004a0560005c05100046cc9000030a20003b0760001347800064c59000058760000b0560000d0530000f4010001483d000410550005d0710004ac790004ec3d0004785a000340d20006303a0006243c00043c9e000224010005e09b0001e4520004ccce0003b89900047cc40000d83d0004a00100047c3c000224240001e45a0003dc3c000414420000385300015c760003bcca000624300004aca1000038430003bc5a00057c390003b05a0004207100064c750000d09e0002a4560004149a000038010003dc8800009c560002847a00025071000540480003103d0002405d0002b4d300033c3d00042871000070360002b4a30002743d00005056000624580003dc900002d09a00038c530000d0cb000420990005bc510005e0cb0005d1010004789e0001c8d20002d0cf0004603e000018580003448a00015471000094d20000c4620003ec7100030c760004c8c900014c510000f4d20001bc0100005473000064010005b4cd0003b4990001083d0004c03e00056c7b0002b4a600005c5e0001e4d200006c6200013853000054010006443b0004ac5500030c5600004ca20004c03f000110510001bc8a00023cc90001a45a00053c2d0000e8360005e073000438c90004b8a30001343c00006c76000568cd000038a2000004320000303e0001f43d00014c990000e0710005e00100030c5a0003bc01000624780004c03d0005343500060436000014520000bc58000544560000b83b000438710000a8a60000945200003871000018a00002242c0000bc010002ec710001fc320005943d0000584a00011099000338560005e83d000038c9000014990002cc51000054ca000088510001709a00004cd20005249a000388760005445a0000747a0000e0c90000fc3d00023d010000d43200003cd200058c3d00036c560003c43d0000103d0005183f0003d02e000000000001fc2e000270510003dc010003885600038c510000a85e0004b8d30003dc800006240100047c01000150360003dc480005404c0002cc71000014510000204000014cc900022832000244710004cc2e0001983d000540380005dc5a0000386a0001c8760006383d00004c5200047c280000545300043c36000544a20002707100000051000414ca00008039000110c90006303f00043901000424d30003b85100001801000244990000d0010000e1010004b87b00006061000328ca0000200100046c530003405600048c3d00014c710001e45600018c3200064c790004ac59000014cb0002d09f0005d10900064c550002390100043c9a00052401000014730003dc40000058ca000074d20003642e0003bc7600004c5a00005c6a0000140100003841000110710006246c0003b4390003442d0002fca300003c5a0001c8ce000100550000049a000038510000e09900064cd10002cc390000389b000054cb000664520005e09e0004205100040c42000360510001c87a0005c071000304c900043451000094ce0000382b0002183d0004c8710002d89e0003ec390004f87a00006cce0003d432000134880005a8510003d0730006449b0004703d0002d0570004c05a000290560000542b0002b45b0001bc760002d49e000188290001a4a60001387300009c9e0006343d000138010000903d0005903d0004a89a0003142d0000382e0005e05600017032000224780004dc7a0002249c0004806a00038c42000224400003885a000414010005e03b0002fcd3000138cb0004f86a000018280001e49e0000c44a0002f4ca00064d090003643200018c2e0001e83d0005f43d000058620002b47b000224a400050c3d0006643e0003b0d20005449e00004c9e000440560005f09b0003b07e0003407600046c9b000224740004787a0000c476000214010004883d0003d03b00038c73000134740000549b0003607100041456000064c40002a43e0006643d0002405100064ca1000350ce00060c3e00053c520004805a0003dc3000017c9e00040c2e0004b8a6000421010002ec51000350d2000420c9000038560003dc280000887100032876000018b00000d0730005408c
 | 9=>0x284a00003c5800003c6c0000340300002c010000384c0000440200003c3400002c3e00003c0e000018400000286c00000432000010010000380c000008cc000044710000187800004444000034400000344c00003c5400002434000020010000049e000014e4000010b4000030a000003c3200000c3e0000340c0000306c00002002000024280000285200003cbc000048fc00001040000010a8000010d400001cd400003840000028700000343c0000388c000038240000084c000044b0000004a40000289e0000443c0000382c000018e4000044fc000010e40000309c00002c5800002405000044c000003ce400002840000044cc000010530000348c000008d4000038ac000004b0000004dc000010a4000000b4000014ce00000468000010520000303d0000304a000030bc0000103c0000083e00001801000044540000305200004090000008e400003062000000d400000430000004d4000034ac000000380000387400001073000008d200003037000004ac000030e4000000e400003c4400003834000000d2000000a400000c78000004640000143e000044a0000048a400002862000014020000445300001c3e00000454000010020000240200003c420000489a0000203a000000370000389c000024030000186c0000146c000004ec000000a200001039000018ca000030440000106c0000087600003cb0000044ac00001c0100000874000004a600003cfc00003cc00000309e00002401000038c40000187200003c5600004458000044a8000048d4000044d4000038900000449b000044600000342c00004856000024240000086c000030420000348000000444000004a00000143c000034c4000044dc0000088c00003490000030b0000014ec0000045c000044390000404800003c5200002856000044a4000030fc0000006c000018900000309a00000438000030c00000449a00000c3c00003c2c0000105400000801000030cc00000cec00001802000014cc00000456000018520000445c000008640000400d00003c30000004b4000044cb0000042a0000349c0000043a000008900000342400000460000000010000146200003c0d0000084000001cd200002052000044ec000024ac00000c020000380b00001c400000289a00003cac0000342800003ca0000004a200000c62000020ec000028ca00003c9c00001c0200003ca80000447300003cd40000049a00000c7600003c600000003c0000340b00003880000038a40000003e000028010000440100003848000048540000444c0000347c0000347800000cd00000103b00003cdc00004464000030ac0000242c000034740000480200003828000004d2000048ca00003ca600003cd20000084a00002c0200002c5600003ca40000189400003c5e0000149400003c060000140100002c400000380d0000387c00002858000028b8000030a8000030d400003060000030020000087800001478000028fc00001c3c000034a4000004ca0000000000003c5c0000489e000044b40000303a000040380000340d0000384400003ca2000030dc00003c3a000034040000089400002480000044680000046c0000443a000030a40000383c00004840000004340000040e00003cec000044ca00003c5a000038b4000030ca0000305800001cec0000305c00003c0a0000083c0000445200000802000034b4000018ec00003c4c000010ec00003cca000028020000045800000442000008ca000030ec000004bc00003c2a0000387800003c640000042c0000340800000c010000045a00003c3800003c2e00000436000028b400003434000008ec000004e40000449e00004451000034440000304c0000000200000c4000003cb4000028d4000020400000286000003c3600003884000000ec00000cce000030640000446c000038050000247c00003c680000049c00003c9e0000045e0000303800003407000028e400003c9a0000445600002478000014d00000249c0000348400004499000024400000340500003001000028a40000443b0000044c0000004000004801000034480000144a000030b400001850000014e800004034000010b80000449c00003036000008620000042e000024a400003068000010510000285c0000303f0000247400001476000024040000103a0000305400003056000004a80000183a0000283e000028ec0000243c000008dc0000144000003c0500001071000004fc000044c90000483e000044e40000408c000004c000000452000000b8
 | 10=>0x34000000280000000500000002000000030000000100000024000000ac0000002c00000000000000800000007c000000780000009c00000040000000a400000074000000040000003c
 | 11=>0x0
 | _=>0
def ic:Fin 7->Nat|0=>0|1=>0|2=>3|3=>0|4=>1|5=>0|6=>3
def g20:=[nt,nr,nu]
abbrev hM:=bar nn (p5 nn.fH be g20 (c8 lr 11 fv P20) bd L20 H20) (c8 nn.fJ 11 x20 P20)
lemma b20_sm:([6,7,10,11]).all (fun s=>jM (hM s) (bd s) 0)=true:=by decide +kernel
abbrev S:=jM
lemma pD {P:Nat->Q}{b:Nat}(h:S P b 0=true):∀i < b,P i=true:=fun i hi=>hH P b 0 h i (mJ _) (by omega)
lemma pE {P:Nat->Q}{a b:Nat}(h1:∀i < a,P i=true)(h2:S P b a=true):∀i < a+b,P i=true:=fun i hi=>by by_cases h:i < a;exact h1 i h;exact hH P b a h2 i (by omega) (by omega)
abbrev B8:=hM 8
lemma b8_0:S B8 186 0=true:=by decide +kernel
lemma b8_1:S B8 186 186=true:=by decide +kernel
lemma b8_2:S B8 185 372=true:=by decide +kernel
abbrev B9:=hM 9
lemma b9_0:S B9 103 0=true:=by decide +kernel
lemma b9_1:S B9 103 103=true:=by decide +kernel
lemma b9_2:S B9 102 206=true:=by decide +kernel
lemma b9_3:S B9 102 308=true:=by decide +kernel
lemma lb20:∀t,nV 7 ry t->12<=t:=tk ry r20 be nn ic x20 fv g20 [(2,6),(1,5),(0,3)] bd L20 H20 P20 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun s hs=>match s,hs with | 0,_=>fun i hi=>by simp[bd] at hi | 1,_=>fun i hi=>by simp[bd] at hi | 2,_=>fun i hi=>by simp[bd] at hi | 3,_=>fun i hi=>by simp[bd] at hi | 4,_=>fun i hi=>by simp[bd] at hi | 5,_=>fun i hi=>by simp[bd] at hi | 6,_=>fun i hi=>hH (hM 6) (bd 6) 0 (kH.1 b20_sm 6 (by decide)) i (mJ _) (by omega) | 7,_=>fun i hi=>hH (hM 7) (bd 7) 0 (kH.1 b20_sm 7 (by decide)) i (mJ _) (by omega) | 8,_=>fun i hi=>(pE (pE (pD b8_0) b8_1) b8_2) i (by dsimp[bd] at hi;omega) | 9,_=>fun i hi=>(pE (pE (pE (pD b9_0) b9_1) b9_2) b9_3) i (by dsimp[bd] at hi;omega) | 10,_=>fun i hi=>hH (hM 10) (bd 10) 0 (kH.1 b20_sm 10 (by decide)) i (mJ _) (by omega) | 11,_=>fun i hi=>hH (hM 11) (bd 11) 0 (kH.1 b20_sm 11 (by decide)) i (mJ _) (by omega) | _+12,hs=>by omega) (l0 fa hT2 ry E20 ic [.emp,.emp,.base 3 [3,5,0,0,4,1,2],.emp,.base 0 [0,1,2,3,0,4,5],.emp,.base 3 [0,1,2,3,4,5]] (by decide +kernel) (by decide))

end CoreCertificate

open PEqualNP.MetaComplexity
open Maj

abbrev Inputs := Fin 10 → Bool

def target (x : Inputs) : Bool :=
  (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 5) || (x 2 && x 7) ||
  (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 8) || (x 5 && x 6) || (x 6 && x 9) ||
  (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)

def corners : Finset (Fin 10) := {0, 1}

def selected (s : Finset (Fin 10)) : Inputs := fun i => decide (i ∈ s)

def complete (v w : Fin 10) (x : Inputs) : Inputs :=
  Function.update (Function.update x w (Bool.not (x 4))) v false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma window0 : ∀ x : Inputs, target (EdgeFn.zeroOn corners x) = false →
    (∀ i, i ∉ corners → complete 0 1 x i = x i) ∧
    complete 0 1 x 0 = false ∧ target (complete 0 1 x) = false ∧
    target (Function.update (complete 0 1 x) 0 true) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma window1 : ∀ x : Inputs, target (EdgeFn.zeroOn corners x) = false →
    (∀ i, i ∉ corners → complete 1 0 x i = x i) ∧
    complete 1 0 x 1 = false ∧ target (complete 1 0 x) = false ∧
    target (Function.update (complete 1 0 x) 1 true) = true := by
  decide +kernel

lemma notFunnel01 : ¬ Helpers.Readers.PairFunnel target 0 1 := by
  rintro ⟨a, b, equal⟩
  cases a <;> cases b
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected {4}); revert h; decide

lemma notFunnel10 : ¬ Helpers.Readers.PairFunnel target 1 0 := by
  rintro ⟨a, b, equal⟩
  cases a <;> cases b
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected ∅); revert h; decide
  · have h := equal (selected {4}); revert h; decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma deepest : EdgeFn.DeepHyp target corners := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro v hv b
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> cases b <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  · intro v hv w hw different
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (different rfl).elim
    · exact notFunnel01
    · exact notFunnel10
    · exact (different rfl).elim
  · intro v hv x hx
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨complete 0 1 x, window0 x hx⟩
    · exact ⟨complete 1 0 x, window1 x hx⟩
  · decide +kernel

def coreIndex : Fin 7 → Fin 10
  | 0 => 6
  | 1 => 5
  | 2 => 3
  | 3 => 9
  | 4 => 2
  | 5 => 7
  | _ => 8

def liftedCore (x : Inputs) : Bool := CoreCertificate.ry (x ∘ coreIndex)

def withUnit (x : Inputs) : Bool := x 4 || liftedCore x

def positive (w : Fin 10) (x : Inputs) : Bool := x w || withUnit x

lemma coreLower (s : ℕ) (h : HasCircuitSize 10 liftedCore s) : 12 ≤ s := by
  let reverseIndex (i : Fin 10) : Fin 7 :=
    if i = 6 then 0 else if i = 5 then 1 else if i = 3 then 2 else if i = 9 then 3 else
    if i = 2 then 4 else if i = 7 then 5 else 6
  have hr : ∀ j, reverseIndex (coreIndex j) = j := by decide
  have hEq : (fun x => liftedCore (x ∘ reverseIndex)) = CoreCertificate.ry := by
    funext x
    have hEq' : (x ∘ reverseIndex) ∘ coreIndex = x := by
      funext j
      simp only [Function.comp_apply, hr]
    simp only [liftedCore, hEq']
  have h' := Helpers.PermInputs.relabel_size reverseIndex liftedCore s h
  rw [hEq] at h'
  exact CoreCertificate.lb20 s h'

lemma addEssential {f : Inputs → Bool} {w : Fin 10} {k : ℕ} (hk : 0 < k)
    (dep : ∃ x, f (Function.update x w (Bool.not (x w))) ≠ f x)
    (nc : ∃ x y, f (Function.update x w false) ≠ f (Function.update y w false))
    (lower : ∀ s, HasCircuitSize 10 (fun x => f (Function.update x w false)) s → k ≤ s)
    (s : ℕ) (h : HasCircuitSize 10 f s) : k + 1 ≤ s := by
  obtain ⟨C, fan, size, correct⟩ := h
  have fits : HasCircuitSize 10 f ((s - 1) + 1) := ⟨C, fan, by omega, correct⟩
  have bound := lower (s - 1) (Helpers.Forest.one_gate_at 9 f w false (s - 1) dep nc fits)
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma unitLower (s : ℕ) (h : HasCircuitSize 10 withUnit s) : 13 ≤ s := by
  refine addEssential (w := 4) (k := 12) (by decide) ⟨selected ∅, by decide⟩
    ⟨selected ∅, selected {2, 5}, by decide⟩ ?_ s h
  have hEq : (fun x => withUnit (Function.update x 4 false)) = liftedCore :=
    funext (by decide +kernel)
  simpa only [hEq] using coreLower

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma positiveLower (w : Fin 10) (hw : w ∈ corners) (s : ℕ)
    (h : HasCircuitSize 10 (positive w) s) : 14 ≤ s := by
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · refine addEssential (w := 0) (k := 13) (by decide) ⟨selected ∅, by decide⟩
      ⟨selected ∅, selected {2, 5}, by decide⟩ ?_ s h
    have hEq : (fun x => positive 0 (Function.update x 0 false)) = withUnit :=
      funext (by decide +kernel)
    simpa only [hEq] using unitLower
  · refine addEssential (w := 1) (k := 13) (by decide) ⟨selected ∅, by decide⟩
      ⟨selected ∅, selected {2, 5}, by decide⟩ ?_ s h
    have hEq : (fun x => positive 1 (Function.update x 1 false)) = withUnit :=
      funext (by decide +kernel)
    simpa only [hEq] using unitLower

def negative (w : Fin 10) (x : Inputs) : Bool :=
  (x 4 && (x w || x 8)) || liftedCore x

def armCofactor (b : Bool) (x : Inputs) : Bool :=
  (x 4 && (b || x 8)) || liftedCore x

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma armCofactorLower (b : Bool) (s : ℕ) (h : HasCircuitSize 10 (armCofactor b) s) :
    13 ≤ s := by
  have dep : ∃ x, armCofactor b (Function.update x 4 (Bool.not (x 4))) ≠ armCofactor b x := by
    cases b <;> exact ⟨selected {8}, by decide⟩
  have nc : ∃ x y, armCofactor b (Function.update x 4 false) ≠
      armCofactor b (Function.update y 4 false) := by
    cases b <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  refine addEssential (w := 4) (k := 12) (by decide) dep nc ?_ s h
  have hEq : (fun x => armCofactor b (Function.update x 4 false)) = liftedCore := by
    cases b <;> exact funext (by decide +kernel)
  simpa only [hEq] using coreLower

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma negativeLower (w : Fin 10) (hw : w ∈ corners) (s : ℕ)
    (h : HasCircuitSize 10 (negative w) s) : 15 ≤ s := by
  have dep : ∃ x, negative w (Function.update x w (Bool.not (x w))) ≠ negative w x := by
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact ⟨selected {4}, by decide⟩
  have nc : ∀ b, ∃ x y, negative w (Function.update x w b) ≠
      negative w (Function.update y w b) := by
    intro b
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> cases b <;> exact ⟨selected ∅, selected {2, 5}, by decide⟩
  obtain ⟨b, k, saved, smaller⟩ := CoreCertificate.xk 9 (negative w) w s dep nc h
  have heq : (fun x => negative w (Function.update x w b)) = armCofactor b := by
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> cases b <;> exact funext (by decide +kernel)
  rw [heq] at smaller
  have := armCofactorLower b k smaller
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
lemma cofactor (v : Fin 10) (hv : v ∈ corners) : ∃ w ∈ corners,
    (fun x => target (Function.update x v false)) = negative w ∧
    (fun x => target (Function.update x v true)) = positive w := by
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨1, by decide, funext (by decide +kernel), funext (by decide +kernel)⟩
  · exact ⟨0, by decide, funext (by decide +kernel), funext (by decide +kernel)⟩

lemma lower (s : ℕ) (h : HasCircuitSize 10 target s) : 18 ≤ s := by
  obtain ⟨v, hv, cuts⟩ := Maj.stmtML_final 9 target corners s deepest (by decide) h
  obtain ⟨w, hw, hf, ht⟩ := cofactor v hv
  rcases cuts with ⟨k, bound, smaller⟩ | ⟨k, bound, smaller⟩
  · rw [hf] at smaller
    have := negativeLower w hw k smaller
    omega
  · rw [ht] at smaller
    have := positiveLower w hw k smaller
    omega

end PEqualNP.Outside.L_meta_136686

theorem PEqualNP.Outside.L_meta_136686 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 5) || (x 2 && x 7) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 8) || (x 5 && x 6) || (x 6 && x 9) || (x 7 && x 8) || (x 7 && x 9) || (x 8 && x 9)) t → 18 ≤ t := by
  exact PEqualNP.Outside.L_meta_136686.lower
