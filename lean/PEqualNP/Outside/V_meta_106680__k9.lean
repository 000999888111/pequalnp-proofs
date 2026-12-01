import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_106680__k9

namespace Table106680Standalone
open PEqualNP.MetaComplexity
namespace CircuitHelpers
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
end CircuitHelpers
namespace CircuitHelpers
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
theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega
end CircuitHelpers
namespace CircuitHelpers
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
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]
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
      simp [simpAnd] at hg; subst hg; simp [Ok]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg; subst hg; simp [Ok]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg; subst hg; simp [Ok]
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
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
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
end CircuitHelpers
namespace CircuitHelpers.PermInputs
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
end CircuitHelpers.PermInputs
namespace CircuitHelpers.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open CircuitHelpers.PermInputs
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
  have h' := CircuitHelpers.gate_elim n _ b s hdep' hnc' hg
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
end CircuitHelpers.Forest
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.V_meta_106680__k9.Table106680Standalone.CircuitHelpers.PermInputs (relabel_size)
open PEqualNP.Outside.V_meta_106680__k9.Table106680Standalone.CircuitHelpers.Forest (one_gate_at)

namespace Table106680Bridge

def target (x : Fin 7 → Bool) : Bool :=
  (340277174544850557177214536201195225088 : ℕ).testBit (tableIndex x)

def six (x : Fin 6 → Bool) : Bool := (18374403900837787648 : ℕ).testBit (tableIndex x)
def five (x : Fin 5 → Bool) : Bool := (4278122496 : ℕ).testBit (tableIndex x)
def dropFirst : Fin 7 → Fin 6 := fun i => ([0, 1, 2, 0, 3, 4, 5] : List (Fin 6)).getD i.val 0
def dropSecond : Fin 6 → Fin 5 := fun i => ([0, 1, 2, 3, 0, 4] : List (Fin 5)).getD i.val 0

theorem pinFirst (x : Fin 6 → Bool) :
    target (Function.update (x ∘ dropFirst) 3 false) = six x := by
  revert x
  decide +kernel

theorem pinSecond (x : Fin 5 → Bool) :
    six (Function.update (x ∘ dropSecond) 4 false) = five x := by
  revert x
  decide +kernel

theorem lower (small : ∀ t : ℕ, HasCircuitSize 5 five t → 7 ≤ t) :
    ∀ t : ℕ, HasCircuitSize 7 target t → 9 ≤ t := by
  intro t ht
  by_contra! short
  obtain ⟨C, fits, size, computes⟩ := ht
  have h8 : HasCircuitSize 7 target (7 + 1) := ⟨C, fits, by omega, computes⟩
  have depFirst : ∃ x : Fin 7 → Bool, target (Function.update x 3 (!x 3)) ≠ target x :=
    ⟨fun i => (16 : ℕ).testBit i.val, by decide +kernel⟩
  have ncFirst : ∃ x y : Fin 7 → Bool,
      target (Function.update x 3 false) ≠ target (Function.update y 3 false) :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  have h7 := relabel_size dropFirst _ 7 (one_gate_at 6 target 3 false 7 depFirst ncFirst h8)
  rw [funext pinFirst] at h7
  have depSecond : ∃ x : Fin 6 → Bool, six (Function.update x 4 (!x 4)) ≠ six x :=
    ⟨fun i => (2 : ℕ).testBit i.val, by decide +kernel⟩
  have ncSecond : ∃ x y : Fin 6 → Bool,
      six (Function.update x 4 false) ≠ six (Function.update y 4 false) :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  have h6 := relabel_size dropSecond _ 6 (one_gate_at 5 six 4 false 6 depSecond ncSecond h7)
  rw [funext pinSecond] at h6
  exact (by decide : ¬ 7 ≤ 6) (small 6 h6)

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [13, 14]⟩], 15⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 target 9 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · decide +kernel

end Table106680Bridge


end Table106680Standalone

namespace Table106680Semantic

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 494
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 247 := ((x >>> 247) ^^^ x).setWidth 247
def cuts (ws : List W) : BitVec 247 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 247) ++ (0 : BitVec 247)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 247) (w : W) : Prop :=
  w.getLsbD (247+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 247) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 247+i.val < 494 := by omega
  have hi' : i.val < 494 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 247) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 247)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    if w ∈ a :: b :: r then false else
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hzNew : z ∉ a :: b :: r) (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  rw [if_neg hzNew]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hzNew : z ∉ a :: b :: r := fun h => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr h))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hzNew hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 494 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 494)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 494) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 494) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 494) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#494)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def inputWords : List W := [4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200]
def samples : List Nat := [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 24]
def row (k : Fin 494) (i : Fin 5) : Bool := (samples.getD k.val 0).testBit i.val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem readInputs : ∀ k : Fin 494, inputWords.map (bit k) = List.ofFn (row k) := by
  decide +kernel

def target (x : Fin 5 → Bool) : Bool := (4278122496 : ℕ).testBit (tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem target_eq : ∀ k : Fin 494, target (row k) = bit k (~~~goal) := by
  decide +kernel

def successors (extra : ℕ) (a b : W) (r : List W) : List (ℕ × List W) :=
  (ops a b).flatMap fun w =>
    if w ∈ a :: b :: r then [] else
    let v := sep w ||| cuts r
    (if v == -1 then [(extra, w :: r)] else []) ++
    (if extra != 0 && v ||| sep a == -1 then [(extra - 1, w :: a :: r)] else []) ++
    (if extra != 0 && v ||| sep b == -1 then [(extra - 1, w :: b :: r)] else []) ++
    (if extra ≥ 2 && v ||| sep a ||| sep b == -1 then [(extra - 2, w :: a :: b :: r)] else [])

theorem dispatch_eq (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (successors extra a b r).any (fun p => next p.1 p.2) := by
  unfold dispatch successors
  rw [List.any_flatMap]
  apply congrArg (List.any (ops a b))
  funext w
  split
  · simp
  · simp only [List.any_append]
    have anyIf (p x : Bool) (i : ℕ) (ws : List W)
        (h : x = next i ws) :
        (if p then [(i,ws)] else []).any (fun p => next p.1 p.2) = (p && x) := by
      cases p <;> simp [h]
    simp only [anyIf _ _ _ _ rfl]
    generalize (extra != 0) = p
    generalize (decide (extra ≥ 2)) = q
    generalize (sep w ||| cuts r == -1) = u
    generalize (sep w ||| cuts r ||| sep a == -1) = v
    generalize (sep w ||| cuts r ||| sep b == -1) = w'
    generalize (sep w ||| cuts r ||| sep a ||| sep b == -1) = z
    cases p <;> simp [Bool.or_assoc]

def rootBranches : List (ℕ × List W) :=
  (pairs inputWords).flatMap fun (a,b,r) => successors 2 a b r

set_option maxRecDepth 20000 in
theorem rootBranches_eq :
    optimized 6 2 inputWords = rootBranches.any (fun p => optimized 5 p.1 p.2) := by
  have distinct : (inputWords == [goal] || inputWords == [~~~goal]) = false := by decide
  change ((inputWords == [goal] || inputWords == [~~~goal]) ||
    (pairs inputWords).any (fun (a,b,r) => dispatch 2 (optimized 5) a b r)) = _
  rw [distinct, Bool.false_or, rootBranches, List.any_flatMap]
  apply congrArg (List.any (pairs inputWords))
  funext p
  rcases p with ⟨a,b,r⟩
  exact dispatch_eq 2 (optimized 5) a b r
def b0 : ℕ × List W := (0, [849219270147637831006962288579983908980632932223356449475277030546243965227859516295781771530935137350278908277792110655967856069295652746366558207, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c0 : optimized 5 b0.1 b0.2 = false := by decide +kernel
def b1 : ℕ × List W := (0, [11077316067955217001517287499565378342144432512972311333596628324919388190763437747875312404849607427755090949701353661804574353190710854921438109695, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c1 : optimized 5 b1.1 b1.2 = false := by decide +kernel
def b2 : ℕ × List W := (0, [3409365599269193056836775070328464811054599860249651628040450431457714741845183544901100239653408044626922880080125837596088802918978595179720605696, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c2 : optimized 5 b2.1 b2.2 = false := by decide +kernel
def b3 : ℕ × List W := (0, [6818731198538386113673550140656929622109199720499303256080900862915429483690394686678430393665264245777889161343435713552517694202436606995350945792, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c3 : optimized 5 b3.1 b3.2 = false := by decide +kernel
def b4 : ℕ × List W := (0, [999081494291338624714073280682334010565450508498066411147384741819110547286988466545869976702175420170896707815961984418268141766957556284879011840, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c4 : optimized 5 b4.1 b4.2 = false := by decide +kernel
def b5 : ℕ × List W := (1, [4758125616562500200200773999249615725317958046722041283089419832913513980603500487747708159726261068176918490697480737400717044817844948554716545023, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c5 : optimized 5 b5.1 b5.2 = false := by decide +kernel
def b6 : ℕ × List W := (0, [4758125616562500200200773999249615725317958046722041283089419832913513980603500487747708159726261068176918490697480737400717044817844948554716545023, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c6 : optimized 5 b6.1 b6.2 = false := by decide +kernel
def b7 : ℕ × List W := (1, [3259503375125492263129664078226114709469782283974941666368342720184848159786054594651012034482167761806305080541955963833788517221316691641208152063, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c7 : optimized 5 b7.1 b7.2 = false := by decide +kernel
def b8 : ℕ × List W := (0, [3259503375125492263129664078226114709469782283974941666368342720184848159786054594651012034482167761806305080541955963833788517221316691641208152063, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c8 : optimized 5 b8.1 b8.2 = false := by decide +kernel
def b9 : ℕ × List W := (0, [499540747145669312357036640341167005282725254249033205573692370909555273530457426550826148541917886199716702339562789148660385829570700628629381120, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c9 : optimized 5 b9.1 b9.2 = false := by decide +kernel
def b10 : ℕ × List W := (0, [3197060781732283599085034498183468833809441627193812515671631173821153750820879687459962399448419562814220098611097707482989908295643728924882509823, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c10 : optimized 5 b10.1 b10.2 = false := by decide +kernel
def b11 : ℕ × List W := (0, [37827723077605808678236599589834871475034369878008039492067854787126073088317954766046097946517399046777726890216131244702245991008328009709112000511, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c11 : optimized 5 b11.1 b11.2 = false := by decide +kernel
def b12 : ℕ × List W := (0, [1061524087684547288758702860724979886225791165279195561844096288182804956252163373736919611735923619162981689746820240769066750692630519001204654080, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c12 : optimized 5 b12.1 b12.2 = false := by decide +kernel
def b13 : ℕ × List W := (0, [33569138208188977790392862230926422754999137085535031414552127325122114381244911704849215935333055864800525101858213296450189332020053761783024836608, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c13 : optimized 5 b13.1 b13.2 = false := by decide +kernel
def b14 : ℕ × List W := (0, [226128820675828039396696663113292325169462817934596354043692980472790384640, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c14 : optimized 5 b14.1 b14.2 = false := by decide +kernel
def b15 : ℕ × List W := (0, [42623314250204234076864151337110074725748532318798758265575301547857803714210081066222299486594983396466128754372537762182753774000129300921971646463, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c15 : optimized 5 b15.1 b15.2 = false := by decide +kernel
def b16 : ℕ × List W := (0, [4258584869416830887843737358908448720035232792473008077515727462003958706846914240521053971787646518863909463188455130317460304944581267453296779263, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c16 : optimized 5 b16.1 b16.2 = false := by decide +kernel
def b17 : ℕ × List W := (0, [38364729380787403189020413978201626005713299526325750188059574085853845007137038005025417475410640214488926966014619813930697115011855052995884482560, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c17 : optimized 5 b17.1 b17.2 = false := by decide +kernel
def b18 : ℕ × List W := (0, [1198897793149606349656887936818800812678540610197679693376861690182932656699187995965690245812228193275158213906708715957700567126809152971922735104, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c18 : optimized 5 b18.1 b18.2 = false := by decide +kernel
def b19 : ℕ × List W := (1, [7967674916973425532094734413441613734259467805272079628900393316007406613036512100105218044628064496223623265870043881817713510741451363683303161855, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c19 : optimized 5 b19.1 b19.2 = false := by decide +kernel
def b20 : ℕ × List W := (0, [7967674916973425532094734413441613734259467805272079628900393316007406613036512100105218044628064496223623265870043881817713510741451363683303161855, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c20 : optimized 5 b20.1 b20.2 = false := by decide +kernel
def b21 : ℕ × List W := (1, [6469052675536417595023624492418112718411292042524980012179316203278740792219066207008521919383971189853009855714519108250784983144923106769794768895, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c21 : optimized 5 b21.1 b21.2 = false := by decide +kernel
def b22 : ℕ × List W := (0, [6469052675536417595023624492418112718411292042524980012179316203278740792219066207008521919383971189853009855714519108250784983144923106769794768895, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c22 : optimized 5 b22.1 b22.2 = false := by decide +kernel
def b23 : ℕ × List W := (0, [299724448287401587414221984204700203169635152549419923344215422545733164118257897131005879431865113095455196248816057609227960469719103941585657856, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c23 : optimized 5 b23.1 b23.2 = false := by decide +kernel
def b24 : ℕ × List W := (0, [6394121563464567198170068996366937667618883254387625031343262347642307501415658154489908631113091040150845434938846152147668859016304334408421220351, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c24 : optimized 5 b24.1 b24.2 = false := by decide +kernel
def b25 : ℕ × List W := (0, [38040027895142718135988340161979867452279528111063878604436674044762634079568387440793481868864583770592067835151692675993995931571125416041203630079, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c25 : optimized 5 b25.1 b25.2 = false := by decide +kernel
def b26 : ℕ × List W := (0, [1273828905221456746510443432869975863470949398335034674212915545819365947502596048484303534083108342977322634682381672060816691255427925333296283648, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c26 : optimized 5 b26.1 b26.2 = false := by decide +kernel
def b27 : ℕ × List W := (0, [30372077426456694191307827732742953921189695458341218898880496151300960630650133237819269703668384387463899765530464851785510381299393156299486126080, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c27 : optimized 5 b27.1 b27.2 = false := by decide +kernel
def b28 : ℕ × List W := (0, [226156420921639911009645240657668332384537354956518901515416304793698697216, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c28 : optimized 5 b28.1 b28.2 = false := by decide +kernel
def b29 : ℕ × List W := (0, [46032679849473427133700926407438539536803132179048409893615751979315518456055264607753817768993891020072719028420773101117260117811863988416693673983, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c29 : optimized 5 b29.1 b29.2 = false := by decide +kernel
def b30 : ℕ × List W := (0, [7667950468686023944680512429236913531089832652722659705556177893461673448692097782052572254186554142470499737236690469251966648756315954948018806783, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c30 : optimized 5 b30.1 b30.2 = false := by decide +kernel
def b31 : ℕ × List W := (0, [38364729380787403189020413978201626005713299526325750188059574085853845007137010404779605603797691636944550958799545276908774567540131728674976169984, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c31 : optimized 5 b31.1 b31.2 = false := by decide +kernel
def b32 : ℕ × List W := (0, [226156424291633143969848197001647459339602553138747897857615526200598323200, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c32 : optimized 5 b32.1 b32.2 = false := by decide +kernel
def b33 : ℕ × List W := (0, [38264821231358269326549006650133392604656754475475943546944835611671933952657080861114241316055720536983711151285233224361359870054610221420817416191, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c33 : optimized 5 b33.1 b33.2 = false := by decide +kernel
def b34 : ℕ × List W := (0, [1498622241437007937071109921023501015848175762747099616721077112728665820591289468805062981274245109368965950815922220428180629738912730712910069760, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c34 : optimized 5 b34.1 b34.2 = false := by decide +kernel
def b35 : ℕ × List W := (0, [36766198989921261389477896729109891588808578712728843930223758498943268131839634968017545190811627230613097741129708450794431342458081964507309023231, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c35 : optimized 5 b35.1 b35.2 = false := by decide +kernel
def b36 : ℕ × List W := (0, [226156424291633143969848197092991311672783965244068596213819302834423726080, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c36 : optimized 5 b36.1 b36.2 = false := by decide +kernel
def b37 : ℕ × List W := (0, [39863351622224411126091523899225127021561475289072849804780651198582510827954456294506308496081581986879841389666823440188153400438256987547759534080, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c37 : optimized 5 b37.1 b37.2 = false := by decide +kernel
def b38 : ℕ × List W := (0, [1498622241437007937071109921023501015848175762747099616721077112728665820591289468805062981274245109277622098482740808322859931382708954079084666880, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c38 : optimized 5 b38.1 b38.2 = false := by decide +kernel
def b39 : ℕ × List W := (0, [38364729380787403189020413978201626005713299526325750188059574085853845007137010401409612370837488680509227979511298666621224872841728730634251141120, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c39 : optimized 5 b39.1 b39.2 = false := by decide +kernel
def b40 : ℕ × List W := (0, [25576486253858268792680275985467750670475533017550500125373049390569230004984163358564708074600445278341833531798179635122491752896715190270718640128, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c40 : optimized 5 b40.1 b40.2 = false := by decide +kernel
def b41 : ℕ × List W := (1, [49554442116850395785818034721843766924046345221504093992910283194227883134444794859445715774988367026875130959855214000675980956474530333905863573503, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c41 : optimized 5 b41.1 b41.2 = false := by decide +kernel
def b42 : ℕ × List W := (0, [49554442116850395785818034721843766924046345221504093992910283194227883134444794859445715774988367026875130959855214000675980956474530333905863573503, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c42 : optimized 5 b42.1 b42.2 = false := by decide +kernel
def b43 : ℕ × List W := (1, [11189712736062992596797620743642140918333045695178343804850709108374038127081628033744470260181030149272911668671131368810687487418982300437188706303, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c43 : optimized 5 b43.1 b43.2 = false := by decide +kernel
def b44 : ℕ × List W := (0, [11189712736062992596797620743642140918333045695178343804850709108374038127081628033744470260181030149272911668671131368810687487418982300437188706303, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c44 : optimized 5 b44.1 b44.2 = false := by decide +kernel
def b45 : ℕ × List W := (0, [12788243126929134396340137992733875335237766508775250062686524695284615002379003467136537440206891599260385759385902996742801716158832843197956227072, 36766198989921261389477896729109891588808578712728843930223758498943268132065791392309178334781475427614745200469311003933179240315697490707907346431, 38364729380787403189020413978201626005713299526325750188059574085853845007363166825701245514807336877602219291184082631865293469055548033468674867200, 4258584869416830887843737358908448720035232792473008077515727462003958707073043061196882011184343181977201788357917948252056658988274247926087163903, 7667950468686023944680512429236913531089832652722659705556177893461673448918254202974212165196199383128168069621227824208485550271732259741717503999, 1498622241437007937071109921023501015848175762747099616721077112728665820817445893096696125244093306370613410155524773566928527596528256913508392960])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem c45 : optimized 5 b45.1 b45.2 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rootList : rootBranches = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45] := by decide +kernel

theorem allBranches : optimized 6 2 inputWords = false := by
  rw [rootBranches_eq, rootList]
  simp only [List.any_cons, List.any_nil, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, Bool.false_or]

theorem onlyFull : inputWords.sublists.filter (fun ws => cuts ws == -1) = [inputWords] := by
  decide +kernel

theorem reject : search 6 inputWords = false := by
  unfold search
  apply List.any_eq_false.mpr
  intro ws hm
  by_cases hc : cuts ws = -1
  · have mem : ws ∈ inputWords.sublists.filter (fun a => cuts a == -1) :=
      List.mem_filter.mpr ⟨hm, beq_iff_eq.mpr hc⟩
    rw [onlyFull] at mem
    have hw : ws = inputWords := List.mem_singleton.mp mem
    subst ws
    have hroom : 6 + 1 - inputWords.length = 2 := by decide
    have hlen : decide (inputWords.length ≤ 6 + 1) = true := by decide
    have hn : (cuts inputWords == -1) = true := beq_iff_eq.mpr hc
    simp only [hroom, hlen, hn, Bool.true_and, allBranches, Bool.false_eq_true, not_false_eq_true]
  · have hn : (cuts ws == -1) = false := by
      cases h : (cuts ws == -1)
      · rfl
      · exact False.elim (hc (beq_iff_eq.mp h))
    simp only [hn, Bool.and_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
private theorem build_mono {g : W} {a b : ℕ} (h : a ≤ b)
    (hb : build basicOps g a inputWords.toFinset) : build basicOps g b inputWords.toFinset := by
  induction h with
  | refl => exact hb
  | step _ ih => exact Or.inl ih

theorem lower {s : ℕ} (h : HasCircuitSize 5 target s) : 7 ≤ s := by
  by_contra! small
  obtain ⟨C, fits, size, computes⟩ := h
  have he (k : Fin 494) :
      (C.gates.foldl step (inputWords.map (bit k))).getD C.output false = bit k (~~~goal) := by
    rw [readInputs]
    change C.eval (List.ofFn (row k)) = bit k (~~~goal)
    rw [computes, target_eq]
  have seed : ∀ w ∈ inputWords, holds inputWords.toFinset w := fun w hw =>
    Or.inr (Or.inr ⟨w, List.mem_toFinset.mpr hw, Or.inl rfl⟩)
  obtain ⟨g, hg, hb⟩ := compile C.gates C.output (fun a ha => fits a ha) _ _ seed he
  have binary : binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  have len : C.gates.length = C.size := rfl
  have done := search_complete hg 6 inputWords (by decide +kernel) (build_mono (by omega) hb)
  rw [reject] at done
  contradiction



end Table106680Semantic

end PEqualNP.Outside.V_meta_106680__k9

theorem PEqualNP.Outside.V_meta_106680__k9 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (340277174544850557177214536201195225088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      (340277174544850557177214536201195225088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_106680__k9.Table106680Standalone.Table106680Bridge.upper, ?_⟩
  exact PEqualNP.Outside.V_meta_106680__k9.Table106680Standalone.Table106680Bridge.lower
    (fun _ h => PEqualNP.Outside.V_meta_106680__k9.Table106680Semantic.lower h)
