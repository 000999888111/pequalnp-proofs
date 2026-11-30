import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

-- Gate elimination and input relabeling: adapted from odinfree (open-goat/pequalnp-proofs PR 73804) via foudress
-- (PR 74916), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_79128__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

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

end PEqualNP.Outside.V_meta_79128__k10

namespace PEqualNP.Outside.V_meta_79128__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_79128__k10

namespace PEqualNP.Outside.V_meta_79128__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_79128__k10


namespace PEqualNP.Outside.V_meta_79128__k10
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

-- Two-gate elimination (koolkao, 29 Nov): if f reads its last input and both restrictions are nonconstant, a circuit
-- of size s + 2 for f yields a circuit of size s for one of the two restrictions.

def Drops (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : Prop :=
  (simplify g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none

theorem elim_append (n : ℕ) (A B : List Gate) (acc : List Stat × List Gate) :
    elim n (A ++ B) acc = elim n B (elim n A acc) := by
  simp [elim, List.foldl_append]

theorem elim_len1 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih]; simp [elimStep]; omega

theorem elim_split (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n gs acc = elim n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p]) := by
  conv_lhs => rw [← List.take_append_drop p gs, List.drop_eq_getElem_cons hp]
  rw [elim_append]; rfl

theorem elim_take_succ (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length) :
    elim n (gs.take (p + 1)) acc = elimStep n (elim n (gs.take p) acc) gs[p] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, elim_append]; rfl

theorem elimStep_len_drop (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (h : Drops n acc g) :
    (elimStep n acc g).2.length = acc.2.length := by
  unfold Drops at h
  simp only [elimStep, List.length_append, h]; simp

theorem elim_len_one (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p : ℕ) (hp : p < gs.length)
    (hd : Drops n (elim n (gs.take p) acc) gs[p]) :
    (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc p hp]
  have h1 := elim_len n (gs.take p) acc
  have h2 := elimStep_len_drop n _ _ hd
  have h3 := elim_len n (gs.drop (p + 1)) (elimStep n (elim n (gs.take p) acc) gs[p])
  simp only [List.length_take, List.length_drop] at h1 h3
  omega

theorem elim_len_two (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) (p q : ℕ) (hpq : p < q)
    (hq : q < gs.length)
    (hdp : Drops n (elim n (gs.take p) acc) (gs[p]'(by omega)))
    (hdq : Drops n (elim n (gs.take q) acc) gs[q]) :
    (elim n gs acc).2.length + 2 ≤ acc.2.length + gs.length := by
  rw [elim_split n gs acc q hq]
  have h1 := elim_len_one n (gs.take q) acc p (by simp; omega)
    (by rw [List.take_take, Nat.min_eq_left (by omega), List.getElem_take]; exact hdp)
  have h2 := elimStep_len_drop n _ _ hdq
  have h3 := elim_len n (gs.drop (q + 1)) (elimStep n (elim n (gs.take q) acc) gs[q])
  simp only [List.length_take, List.length_drop] at h1 h3
  have : min q gs.length = q := Nat.min_eq_left (by omega)
  omega

def ctrl (op : GateOp) : Bool :=
  match op with
  | GateOp.or => true
  | _ => false

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : Stat.const (ctrl op) ∈ ins) :
    ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd, ctrl]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr, ctrl]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot, ctrl]

theorem supp_noread2 (n p : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ q (g : Gate), gs[q]? = some g → (n ∈ g.inputs ∨ n + 1 + p ∈ g.inputs) → L.length + q = n + 1 + p) →
    (∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → j ≠ n + 1 + p → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g])
      (fun q g' hg' hr => by have := hno (q + 1) g' (by simpa using hg') hr; simp; omega)
    intro j hj1 hj2
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      have hn : a ≠ n := fun e => by
        have := hno 0 g rfl (Or.inl (e ▸ ha)); omega
      have hp : a ≠ n + 1 + p := fun e => by
        have := hno 0 g rfl (Or.inr (e ▸ ha)); omega
      exact h a hn hp hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj1 hj2

def Rd (gs : List Gate) (q a : ℕ) : Prop := ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

theorem gate_elim2 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc0 : ∃ y y' : Fin n → Bool, f (Fin.snoc y false) ≠ f (Fin.snoc y' false))
    (hnc1 : ∃ y y' : Fin n → Bool, f (Fin.snoc y true) ≠ f (Fin.snoc y' true))
    (h : HasCircuitSize (n + 1) f (s + 2)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 2 := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b) := by
    intro b; cases b
    · exact hnc0
    · exact hnc1
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    have hinv : Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
      rw [ofFn_snoc]
      exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
    rw [((hinv).2 C.output).2, hevg]
  have outc : ∀ (b c : Bool), (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have fin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
    intro b hlen
    cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
    | const c => exact absurd hst (outc b c)
    | wire j =>
      refine ⟨⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
      intro y
      have := hval b y
      rw [hst] at this
      exact this
  have pick : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length ≤ s →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s := by
    intro b hb; cases b
    · exact Or.inl (fin false hb)
    · exact Or.inr (fin true hb)
  -- stat facts
  have len0 : ∀ b : Bool, (initStats n b).length = n + 1 := by intro b; simp [initStats]
  have statN : ∀ (b : Bool) (A : List Gate), (elim n A (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b A
    rw [elim_getD n n _ A _ (by simp [initStats])]
    exact getD_snoc_len _ _ _ _ (by simp)
  have dropN : ∀ (b : Bool) (q : ℕ) (hq : q < gs.length), n ∈ (gs[q]).inputs →
      Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
    intro b q hq hr
    have hk := hnok _ (List.getElem_mem hq)
    apply simplify_count _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
    exact ⟨b, List.mem_map.2 ⟨n, hr, statN b _⟩⟩
  have rdE : ∀ q a, Rd gs q a → ∃ hq : q < gs.length, a ∈ (gs[q]).inputs := by
    intro q a ⟨g, hg, ha⟩
    obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.1 hg
    exact ⟨hq, he ▸ ha⟩
  have rdI : ∀ q a (hq : q < gs.length), a ∈ (gs[q]).inputs → Rd gs q a :=
    fun q a hq ha => ⟨gs[q], List.getElem?_eq_getElem hq, ha⟩
  have hfin : ∀ b : Bool, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length →
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y false)) s ∨
        HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y true)) s :=
    fun b hb => pick b (by omega)
  by_cases two : ∃ p q, p < q ∧ Rd gs p n ∧ Rd gs q n
  · obtain ⟨p, q, hpq, hp, hq⟩ := two
    obtain ⟨hp', hpr⟩ := rdE p n hp
    obtain ⟨hq', hqr⟩ := rdE q n hq
    apply hfin false
    have := elim_len_two n gs (initStats n false, []) p q hpq hq' (dropN false p hp' hpr) (dropN false q hq' hqr)
    simpa using this
  by_cases one : ∃ p, Rd gs p n
  · obtain ⟨p, hp⟩ := one
    obtain ⟨hp', hpr⟩ := rdE p n hp
    have uniq : ∀ q, Rd gs q n → q = p := by
      intro q hq
      rcases Nat.lt_trichotomy p q with h1 | h1 | h1
      · exact absurd ⟨p, q, h1, hp, hq⟩ two
      · exact h1.symm
      · exact absurd ⟨q, p, h1, hq, hp⟩ two
    set b := ctrl (gs[p]).op with hb
    have hk := hnok _ (List.getElem_mem hp')
    -- the stat of gate p is constant
    have gconst : ∃ c, (elim n (gs.take (p + 1)) (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false)
        = Stat.const c := by
      rw [elim_take_succ n gs _ p hp']
      have hlen1 := elim_len1 n (gs.take p) (initStats n b, [])
      rw [len0, List.length_take, Nat.min_eq_left (by omega)] at hlen1
      simp only [elimStep]
      rw [getD_snoc_len _ _ _ _ hlen1]
      apply simplify_const _ _ _ hk.1.1 (by simpa using hk.1.2) (fun e => by simpa using hk.2 e)
      exact List.mem_map.2 ⟨n, hpr, statN b _⟩
    obtain ⟨c0, hc0⟩ := gconst
    have finalG : (elim n gs (initStats n b, [])).1.getD (n + 1 + p) (Stat.const false) = Stat.const c0 := by
      have e : gs = gs.take (p + 1) ++ gs.drop (p + 1) := (List.take_append_drop _ _).symm
      rw [e, elim_append, elim_getD]
      · exact hc0
      · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
    by_cases r : ∃ q, q ≠ p ∧ Rd gs q (n + 1 + p)
    · obtain ⟨q, hqp, hq⟩ := r
      obtain ⟨hq', hqr⟩ := rdE q _ hq
      have dq : Drops n (elim n (gs.take q) (initStats n b, [])) gs[q] := by
        have hkq := hnok _ (List.getElem_mem hq')
        apply simplify_count _ _ _ hkq.1.1 (by simpa using hkq.1.2) (fun e => by simpa using hkq.2 e)
        rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
        · refine ⟨false, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          apply List.getD_eq_default
          rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
        · refine ⟨c0, List.mem_map.2 ⟨n + 1 + p, hqr, ?_⟩⟩
          have e : gs.take q = gs.take (p + 1) ++ (gs.take q).drop (p + 1) := by
            conv_lhs => rw [← List.take_append_drop (p + 1) (gs.take q)]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [e, elim_append, elim_getD]
          · exact hc0
          · rw [elim_len1, len0, List.length_take, Nat.min_eq_left (by omega)]; omega
      apply hfin b
      rcases Nat.lt_or_gt_of_ne hqp with h1 | h1
      · have := elim_len_two n gs (initStats n b, []) q p h1 hp' dq (dropN b p hp' hpr)
        simpa using this
      · have := elim_len_two n gs (initStats n b, []) p q h1 hq' (dropN b p hp' hpr) dq
        simpa using this
    · exfalso
      push Not at r
      have hout1 : C.output ≠ n + 1 + p := fun e => outc b c0 (e ▸ finalG)
      have hout2 : C.output ≠ n := fun e => outc b b (e ▸ statN b gs)
      obtain ⟨x, hx⟩ := hdep
      apply hx
      have hns := supp_noread2 n p gs (inputSupps (n + 1))
        (by
          intro q g hg hrd
          have hq : q = p := by
            rcases hrd with hrd | hrd
            · exact uniq q ⟨g, hg, hrd⟩
            · by_contra hne; exact r q hne ⟨g, hg, hrd⟩
          simp [inputSupps]; omega)
        (by
          intro j hj1 _
          exact inputSupps_noread n j hj1) C.output hout2 hout1
      have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
        (agree_inputs _ _)).2.2 C.output (by
          intro k hk
          have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
          simp [Function.update_of_ne this])
      rw [← hevg, ← hevg]
      exact hag
  · exfalso
    push Not at one
    have hread : ∀ g ∈ gs, n ∉ g.inputs := by
      intro g hg hn
      obtain ⟨q, hq, he⟩ := List.getElem_of_mem hg
      exact one q (rdI q n hq (he ▸ hn))
    have hout : C.output ≠ n := fun e => outc false false (e ▸ statN false gs)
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

end PEqualNP.Outside.V_meta_79128__k10

namespace PEqualNP.Outside.V_meta_79128__k10
open PEqualNP.MetaComplexity

theorem mono {m : ℕ} {f : (Fin m → Bool) → Bool} {t t' : ℕ} (h : HasCircuitSize m f t) (ht : t ≤ t') :
    HasCircuitSize m f t' := by
  obtain ⟨C, hf, hs, he⟩ := h
  exact ⟨C, hf, le_trans hs ht, he⟩

end PEqualNP.Outside.V_meta_79128__k10

namespace PEqualNP.Outside.V_meta_79128__k10.PermInputs
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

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

end PEqualNP.Outside.V_meta_79128__k10.PermInputs

-- Pairs-BFS lower-bound engine (backward runs over row pairs, hashed state tables): adapted from sonuishaq67
-- (open-goat/pequalnp-proofs PR 78944), Apache License 2.0.
namespace PEqualNP.Outside.V_meta_79128__k10.PB
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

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

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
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

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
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

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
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

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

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

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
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
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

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

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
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
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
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
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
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

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

-- 29 Nov (koolkao): parent/move and hash tables split into blocks of 64 entries (PT s b, HT s b) with a block index
-- HB s (first hash of each block), so each lookup shifts a ~2 kbit number instead of a whole level's table.
def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

end PEqualNP.Outside.V_meta_79128__k10.PB

namespace PEqualNP.Outside.V_meta_79128__k10

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def g0 (x : Fin 5 → Bool) : Bool := (3972065408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

namespace PB.Lf0
def fT : BFn 5 := fun x => (3972065408 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31, 7, 11, 13, 14, 15, 22, 23, 26, 27, 29, 30, 31]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xb57b57b5, 0x7b57b57b57b57b57, 0xb57b57b57b57b57b, 0x57b57b57b57b57b5, 0x7b57000fff000fff, 0xfff000fff0000, 0xfff000000ff, 0xf000fff000fff000], fw [0xdfbdfbdf, 0xbdfbdfbdfbdfbdfb, 0xdfbdfbdfbdfbdfbd, 0xfbdfbdfbdfbdfbdf, 0xbdfb000000000000, 0xffffff0000000, 0xfff000000fff00, 0xffffff000000], fw [0xe7de7de7, 0xde7de7de7de7de7d, 0xe7de7de7de7de7de, 0x7de7de7de7de7de7, 0xde7dfff000000fff, 0xfff000000000000f, 0xff000000000fffff, 0xffff000000000000], fw [0xf9ef9ef9, 0xef9ef9ef9ef9ef9e, 0xf9ef9ef9ef9ef9ef, 0x9ef9ef9ef9ef9ef9, 0xef9efffffffff000, 0xf, 0xfffffffffff00000, 0x0], fw [0xfe0fe0fe, 0xfe0fe0fe0fe0fe0, 0xfe0fe0fe0fe0fe0f, 0xe0fe0fe0fe0fe0fe, 0xfe0ffffffffffff, 0xfffffffffffffff0, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 19
  | 3 => 81
  | 4 => 280
  | 5 => 343
  | 6 => 38
  | 7 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffdecb78, 0xfbbe5dd3f5c73857, 0xda55ee42d13376fb, 0xc3b68aa1b8b9e139, 0xb29b107bad295e12, 0xa7559b178e347aea, 0x7a8a5fe85f875a4b, 0x5a85f9405269f3e8, 0x5064f87a297bed6c, 0x995233005e2850f]]
def HTl3 : List ℕ := [fw [0xd3fcaae4d13376fb, 0xd031989fcda788f3, 0xc91e0a70c7e31171, 0xc61950c4c2e0e86e, 0xbf0c4a61b222053f, 0xb0629f07adea9f4a, 0xad3a324da67aa1e0, 0xa3ccf9cea259bcdf, 0x9f8474a69d582a99, 0x99e004af9965e92f, 0x97fcdff296cc2b0f, 0x961d45ad8eaf3ba3, 0x8e50df2d874b08cf, 0x83f489a47a8a5fe8, 0x7a2fd7df78332d23, 0x76fe71e06f7039b1, 0x6c37d15b6a3a82a5, 0x68889e6b6825391e, 0x677b584c6439a599, 0x61edd52761bdf048, 0x5936e6e357210543, 0x5652e8f953bc38e4, 0x4c3e00e84a3db1b1, 0x487246a346af1386, 0x460d5303441ee0f3, 0x3fb023fd3d775724, 0x2d0d7fc12c9b9ef4, 0x214ba95f1d616f15, 0x1c89ac181a3467b5, 0x19d8237d18fd9eb3, 0x10d241390f7bd68c, 0x96588c201ba3a7d], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff905ca4b, 0xf03eb832f00f0042, 0xef643bebef1c0ce8, 0xed754222eba6a5ab, 0xeb0d4719e8e027c2, 0xe88f3406e55852b6, 0xe2ece784e27ddef4, 0xe1ea43e7e19f6382, 0xdf73825dd5eb7c3d]]
def HTl4 : List ℕ := [fw [0x40f0e58740c0e0e9, 0x404db59a3fda81fc, 0x3bb47b573b94ed4f, 0x39cb8794380e1b7c, 0x3730d14336db0b28, 0x303c95082e594370, 0x2de5aae22b638f93, 0x2b147b7f2ae9b9a7, 0x2a2dfdc12a135c61, 0x299da92a24777434, 0x245dfd4d2393ac95, 0x22de55e422779c97, 0x215297ba20db1286, 0x20cbae471da0769f, 0x1d616f151d325645, 0x1cce56b41c00338d, 0x1bb4a1321a3467b5, 0x17a93700170a2969, 0x16a879ad165c2892, 0x16512b8016497d6e, 0x140ebb8d122b8ca4, 0xf65f9f50f2474d3, 0xf1a417e0eb56e0d, 0xdd51db90db1a4fe, 0xce3d54d0c80835e, 0xbbfe1e30a1815b2, 0x9847aa509399a40, 0x8a1a6af06ea899e, 0x46393f203e0b1bb, 0x372a5ee03331eaf, 0x317a80802f42332, 0x1955ed500de4192], fw [0x79d80980795ee5eb, 0x77b9f84f772813a4, 0x76cd6f07754bfa7f, 0x752ac4ee74dd877e, 0x7401af6c73dfb1ac, 0x736e145f732333fa, 0x71ffb12a716cca30, 0x70d27b6b6fc9031b, 0x6e7e707d6d27ae48, 0x6ca6cc6968dc3d01, 0x685b70996822c273, 0x674766956621ca05, 0x6538ccb3652b96c8, 0x6518943a64d223d5, 0x64a8733363cbb9fc, 0x63a4f94c61fe8f68, 0x61e4867d6021071d, 0x5e203bdb5c889cc8, 0x5ad3ef415931716b, 0x57bf24c855ec0c66, 0x558f8d4c552df3fa, 0x54dbdfbb543996f7, 0x53fd644953c31098, 0x533a0938517420d5, 0x503c88a44f0f233c, 0x4ea47bc44be6547b, 0x49f5b3cf48d06bb9, 0x46af13864690717e, 0x436f16d74323257e, 0x42d155644256374d, 0x42341dd841ce9e6e, 0x418448b9414aae1f], fw [0xb5eb15e6b17d0654, 0xb142009cb07c4901, 0xb0298d1daeb6caf2, 0xae5d8f57abffdfb3, 0xabb83828ab5bf3f0, 0xa8b13580a710b579, 0xa6f06ca0a6ea7a4b, 0xa456ae80a258d49f, 0xa0ac32aea0215e82, 0x9ed8abdc9eb80cf0, 0x9e3437139d582a99, 0x9c8217d89beaede7, 0x99cc3c9199c2ca75, 0x9865d52b9842dd2a, 0x980bb87f96dab87a, 0x958326ad94e723d3, 0x938a627f928ce026, 0x923e0462923b4b18, 0x91f31c158f0e43b8, 0x8f06dade8ec614b5, 0x8ca504b58c926877, 0x8c3b1b438c078078, 0x8b5c9fd189f08a43, 0x88ffebf087654f94, 0x871befff86869983, 0x8621a8ab84ecb8a6, 0x84abf10e83d11254, 0x835d4744826acd0d, 0x8192d0ba80d11d9c, 0x806d5f6c7ebb3bfc, 0x7c8752a57c0b46df, 0x7bdd67267b566f9d], fw [0xe9d995cbe9025278, 0xe8a4d5b6e88b4a57, 0xe828d008e5400957, 0xe522524ce3302a3d, 0xe30b172de2afcc30, 0xe1ec29a5e1e108b0, 0xe1a5d0abe054285f, 0xdf94dd89df661343, 0xde6a8d4fdc8a02b8, 0xdc5524b0dba4aa7e, 0xdb41e8d9db21dae8, 0xdab37705d9185eac, 0xd7074bc8d3b6083b, 0xd2fcc8f6d2f49212, 0xd2ac568dd257cea3, 0xd215dad7d183117f, 0xd174b1fcd16278cb, 0xd09acfcdce560a1f, 0xcddfe2cdcdd12ab7, 0xccd5888bccd06d64, 0xcc2a28facbc07646, 0xcb985e84cb4bad88, 0xca98a2a5ca34f4c0, 0xc8ed1080c87b2517, 0xc3f1a3ffc30e4639, 0xc2b0bf04c29aedcd, 0xc22a5ea7c171020d, 0xc1001fe8c03331b7, 0xbe6ac449bdb77c66, 0xbc636bd0bbfb7ff0, 0xbb40c086b9a07aa3, 0xb996ba2fb83f4782], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff524285fceebf5c, 0xfc7679e0fb8a9145, 0xfa0c6edef899395d, 0xf7d62d7af67c0231, 0xf56cac35f38fcfc1, 0xf360a51ef353cbdc, 0xf328f4e9f3090fad, 0xf23fd682f03eb832, 0xee802682ee47b1f3, 0xed705cf8ed14783c, 0xecb2ca2aeac28e28, 0xeabab756e9ee2933]]
def HTl5 : List ℕ := [fw [0x2c28095c2acd5568, 0x29c6ada228f7ae4a, 0x283397482663a8ab, 0x256bc04224e5b722, 0x24925c6b242c887d, 0x22fbdcd02257670a, 0x215297ba2128dc03, 0x209214302049e52d, 0x1f7064381e28d52d, 0x1d9cedfb1cc61bce, 0x1ac15fe91a726ae9, 0x1a3467b5195e9231, 0x18e9200c18b94801, 0x18058d7617a93700, 0x16a879ad1670891e, 0x14f8d3911417c2e8, 0x140ebb8d13ee9d85, 0x12b6e192125cc4e6, 0x11fdbe881173cc89, 0x1104a2e410b1e700, 0xfdf06540ef60902, 0xd7afc320ce3d54d, 0xc8f10c90bbbcbb7, 0xa1815b209de436c, 0x957e74509399a40, 0x8ef702c073c3bca, 0x645d9170619f26b, 0x5e0f3e705a9a434, 0x563822404fcb12c, 0x424397603e0b1bb, 0x2eeadba024dadc3, 0x1d3e26b00987901], fw [0x5b89ecb75a398550, 0x59e6c96c59d1fbeb, 0x5996a4495986e5ba, 0x5904a3ce57d6cbc1, 0x55f37a29543996f7, 0x53c310985103c1f3, 0x50ada8ef4ff4149f, 0x4ef616bb4c03d579, 0x4a7fa91849c317fa, 0x49806916495cbb95, 0x48d06bb948a8ea61, 0x4871320c47b7f3f7, 0x463f5427453aad58, 0x44ed099e43b4b014, 0x4200197941ce9e6e, 0x41c415be41ad5d95, 0x41a7910441330510, 0x40b40ae63fb1d2b8, 0x3f4779453e42b066, 0x3de3b4273cc2ecc2, 0x3b85b8aa3adb5435, 0x3ab8f38139cb4f03, 0x38cb800738835104, 0x38743d1836e346b9, 0x36beab8c36b47837, 0x3591cced35777375, 0x354bdbb733f1870a, 0x332b3a7132cdf0bf, 0x31228be330c82de3, 0x2ea9f4f52e594370, 0x2e05e8502e0154bc, 0x2c5fbc3e2c419693], fw [0x8b3dadd98ac616f2, 0x89b6c8b18998c621, 0x8959fdf289067a6f, 0x886a37b487bb3dd6, 0x86473f078621a8ab, 0x8610ee4584b29715, 0x8470b3548422d381, 0x840a5f1780d11d9c, 0x80cba8247ef1f1b5, 0x7ebb3bfc7e162dce, 0x7dcb47407d86431f, 0x7c50c8c77c465ea0, 0x7bd317267b805b42, 0x7b5d66437b482806, 0x7b1fb51a784e20ac, 0x7820fb197813466e, 0x76ae1fb3768da9b3, 0x75c12aba73f2310f, 0x734bb2e271ec128a, 0x6f2fb41e6e0dd330, 0x6ca6cc696c37477d, 0x6a6631306898be5a, 0x685e72b267e7ec53, 0x67d8e5fd67c1695f, 0x676584a36399ab4f, 0x63917308633962a9, 0x62e64943621ea045, 0x61fc83d160bcc07f, 0x5fd9da975f735eb3, 0x5f26d7275e543ddc, 0x5cf547745c06e2cc, 0x5bf6dd125bb8c538], fw [0xbc2cf8d5b996ba2f, 0xb992b1aeb8e1b11d, 0xb8d77dc8b83718f8, 0xb8025425b6a87a71, 0xb67db05ab6604b6e, 0xb64c3639b6104dc6, 0xb5e5f9b1b43f3b6e, 0xb02e33f3af244712, 0xaeff864dae86c74d, 0xae0e9ca5ac86ef5f, 0xac67b8e5ac30943a, 0xabb83828aa0503c6, 0xa954fcc2a82c4a20, 0xa7cd4de1a6996b59, 0xa5b49bf5a2a4b7d9, 0xa258d49fa23d22c7, 0xa1fcfcbea0a84546, 0xa09e11f1a01a5fb3, 0x9f3575719f05d66d, 0x9eb80cf09cc8a8f9, 0x9bc0816c9b79e865, 0x9b2c1ee89a468466, 0x9a2f006e99c9f702, 0x98b2d4a5986213a4, 0x9842dd2a980bb87f, 0x9693eb28968fe4e7, 0x95a6b70694b6ef22, 0x947fca7793d80b0a, 0x9396d21a8fe2ea93, 0x8f5744678ee19d4e, 0x8eb682b38dbc00be, 0x8cd3036c8c926877], fw [0xed65503aecdc6bee, 0xec5938d9eb3afc35, 0xeaf338bde91c4a83, 0xe8cf7cdfe858eead, 0xe7e68482e76fdcd9, 0xe67caa5ee55c683a, 0xe4ad09b2e46b88de, 0xe44f75f4e15a0b80, 0xdfe55201dfd97e3b, 0xdfb1d224de08e9e7, 0xddc3479dddacf248, 0xdda7549cdbe78cce, 0xdab648b7d9f9d152, 0xd8d02516d83e4df1, 0xd8167fbad7c3c3d6, 0xd257cea3d088478b, 0xd01035d1cf1db6e8, 0xce8aa359cdd70bf4, 0xcdbb95eacd351ba7, 0xcd0acefccc1cb9e0, 0xcbc07646cb8e2105, 0xcb8c13ffcaf03307, 0xc884b89dc8210f48, 0xc7ef20b3c7100f2f, 0xc6aac13cc68563af, 0xc41c4e91c3f1a3ff, 0xc3e71b4fc3ca9695, 0xc1c0657bc1001fe8, 0xc065b5f7c006b9b8, 0xbfdd13e3be433ef1, 0xbe39b81cbd4de26e, 0xbc636bd0bc3242e5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd0a71b6, 0xfc90c7a7fa2dc331, 0xf9b01190f955fc41, 0xf8fcaf84f8cb3708, 0xf8350686f7a59a78, 0xf6d85f07f6bc9d26, 0xf5f26616f5f040d8, 0xf5994ba3f562ca9c, 0xf46aa41df3aff24d, 0xf3825fdbf248d799, 0xf1d37803f1cf2b79, 0xf1a4d790ee0c6d3b]]
def HTl6 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf9b01190f8fcaf84, 0xf5f040d8f46aa41d, 0xf1cf2b79dfd97e3b, 0xd8167fbad7c3c3d6, 0xce8aa359c41c4e91, 0xc3f1a3ffbfdd13e3, 0xb6a87a71b6604b6e, 0xaeff864dac86ef5f, 0xabb83828aa0503c6, 0x9f05d66d9b79e865, 0x986213a48ee19d4e, 0x8dbc00be8cd3036c, 0x8998c62187bb3dd6, 0x8422d38157d6cbc1, 0x55f37a2941ce9e6e, 0x3e42b0663de3b427, 0x36beab8c36b47837, 0x125cc4e61173cc89, 0x4243976024dadc3]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 6
  | 6 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x5e2850f
  | 3 => 0xd5eb7c3d01ba3a7d
  | 4 => fw [0xe9ee2933, 0xb83f47827b566f9d, 0x414aae1f00de4192]
  | 5 => fw [0xee0c6d3bbc3242e5, 0x8c9268775bb8c538, 0x2c41969300987901]
  | 6 => 0x24dadc3
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x233, 0x32003a2020026313, 0x32202000422100, 0x112210005203000e, 0x303002d221004522, 0x1000020100032100, 0xc3030029221001, 0x5320000721300002, 0x30027221000c320]]
def PTl3 : List ℕ := [fw [0x3e33000aa20200, 0x7b23100a72030032, 0x3400043342009d20, 0x3008721300033030, 0x932200083231002, 0x3731004532100253, 0x420043231003e213, 0x23732001d34100, 0xdc203001320400fe, 0x304000e204002c20, 0x3000720400702030, 0x74221005f304004, 0x9212002523100743, 0x300046213003a203, 0x30223000922100, 0x142210053213008e, 0x2030044221004d23, 0x2003c22100142040, 0xc02040011213002, 0x4340002f30400562, 0x410070204003a221, 0x65203004e24200, 0x2a20400236300038, 0x2210009330001130, 0x3000a203003a2240, 0x4310006732100f, 0x92030049a1200f43, 0x30110330006f330], fw [0x14203, 0xe221001320300, 0x4961200c3203000e, 0x2030005330007022, 0x1001532100e32040, 0x7203002c204007, 0x7334005834000743, 0x400d42140028312]]
def PTl4 : List ℕ := [fw [0x2e2300097a4200, 0x44a0200a9204005e, 0x35000f335200e335, 0x12a204006f2030, 0xff2050029e21003, 0xe30100693500076a, 0x4000e233000dd225, 0x11640013f35000, 0x132150029f0200a2, 0x34000b9350001b35, 0x7661300330000, 0x89204014d20400c, 0xfa41000e20300aa3, 0x400953500004703, 0x11e204002330100, 0x1321001342050023, 0xc0740006b60, 0x3003e231000a3300, 0x722050029e02002, 0x9f210023b2100a02, 0x40097a3100ca221, 0x1210001fb2100, 0x45312001100000aa, 0x350000e000006e20, 0x4005133000af3120, 0x40000143250002, 0x3b0100c825000b07, 0x4300482040089205], fw [0x119205001632101, 0x2b2500108a210014, 0x641013420400d962, 0x1004121200872040, 0x73030136350000, 0xe6430014740007f2, 0x5005f3310029f03, 0x16241006930400, 0x322000fa2040022, 0x2120061331004462, 0x300291030029e310, 0x116210097b12000, 0x720200be25001523, 0x4000ff2040029402, 0x4604004472100, 0xfc22000291010108, 0xb410029e0100fa20, 0x500cfa3101523500, 0xad621005d214001, 0x2221000ea02003e2, 0x3009f33000d5350, 0xd8330000622400, 0x5d21500012140008, 0x350001c350010121, 0x4011a20400e33400, 0xfb225001620300a, 0x9205002a20400052, 0x1011a2050042213], fw [0x7f2040024b4100, 0x9822100033030044, 0x624011820500d974, 0x38350000d1020, 0x6e2210033603002, 0x12500023a31000f3, 0x50001fa31005c320, 0x132250002a35200, 0xa0203002a20200a9, 0x2210024341004332, 0x4011c20500247410, 0xe741001d351003, 0xd303001c35100132, 0x140118204008c205, 0x14d205006630400, 0x13352000e6030011, 0xa210029401000f35, 0x10029403002e3130, 0x412020011743000, 0x8340000e74200cd3, 0x4001192040023b31, 0x136304000331300, 0x2f20300223030001, 0x215006d204011120, 0x3001e30300246420, 0x4f20400a5320002, 0xc2100076b30002a2, 0x31011e2050066350], fw [0x29e32012160400, 0x6e2050015330001f, 0xa4100f0350008635, 0x2006d20500362140, 0xfe7030084321012, 0x9250008135101192, 0x1300b67030118231, 0x482050023b4100, 0x2a205002c214013c, 0x3500006223002950, 0x3006ba4100f22300, 0x83300029100006, 0xa215010a321001a3, 0x500044724000ea03, 0x9330002950100, 0x8a3140029f320027, 0x2040024a2100cd35, 0x23a2100f92150, 0x2d20200ba350000, 0xea04008135000295, 0x200cd330013f340, 0x3310002c21500, 0x7220400f1250011c, 0x2040089203002a20, 0x3015420500e03500, 0x154204004e351002, 0x9500004d352004a3, 0x31004f2050029f31], fw [0xa83020, 0x7662300f0304009, 0xf3400006251009d2, 0x1500bb3140087205, 0x33a41012a20500, 0x35350009f350008c, 0x2040029e0300a235, 0x9731201523300, 0x943510090351008, 0xf33100977120023a, 0x4100b064100bd250]]
def PTl5 : List ℕ := [fw [0x14741001a70300, 0x1540000136400022, 0xb50001c604001265, 0x24b200022b300, 0x20a050021a20000, 0xc604001d35000123, 0x510015f100015404, 0x1ab50001550000, 0x127510020a04000e, 0xb500003b30001530, 0x200037500015f320, 0xa1000023605000, 0x4203001570200166, 0x1300221000000a30, 0x22350001464200, 0xb2000030000001, 0x6040002000001072, 0x30010625000f7410, 0xe7530021a50000, 0x52030004a03000d7, 0x520023204000c723, 0x5603000232100, 0x136410013102000b, 0x741000c6030000a5, 0x2010000126520, 0x56210001000002, 0x3205001be0200000, 0x5a030011103], fw [0x1b50001b40000, 0x1e72300256050006, 0x1000024750001e70, 0x40008e210006b200, 0x1ba310004205000, 0x2721001be31001c7, 0x500101000025100, 0x16b400015f4100, 0x17040024b300003, 0x3500004a05000260, 0x40002a50001c7230, 0xea50001f100000, 0xa10001a72300012, 0x1001f604001a625, 0x1f6050024a4000, 0x23a03000c1000017, 0xa210001601000600, 0x20a030012a200, 0xb400006b50002, 0x1a30001975200187, 0x520015e320010704, 0x5000000400000, 0x4604001db500006, 0xa30001c6030006a4, 0x170300177510, 0x1b1000016712001, 0xa303001a724000aa, 0x410003b400001a50], fw [0x1e1000012b4000, 0x31000002b100015, 0xf400023603000270, 0x30008f4100017510, 0x202050016b20001, 0xda31000075200081, 0x10006b400005204, 0x1f603002360400, 0x20204001e7050002, 0xb21000aa50001bf0, 0x30003653001f7250, 0x1e7210002654002, 0x2b40001b5020003a, 0x300012a30001bf43, 0x23100001be2100, 0x5a04001b5030016, 0xa300011b10000e10, 0x1653001b6020, 0x6530024a30002, 0x1b20001db5100046, 0x5001c725000a703, 0x25603001a72500, 0x10b5000047050015, 0x5010015f30001bf4, 0x200171000015f430, 0x46030011a20001, 0x5e120003b500016a, 0x200024a200015503], fw [0x2704000520500, 0x2560400057530004, 0x75100047030023a0, 0x500046020024b500, 0x100000e721002, 0x1a400004a04001a1, 0x12b300015e40, 0x7b300005a0500, 0x1d7500008504001a, 0xb030003b51000864, 0x10008102000ab500, 0x76520006623001, 0xc10000026030003a, 0x4100243500000a20, 0x2750000565100, 0x465200151000015, 0xe020008100002020, 0x3000a62300107030, 0x71000020603002, 0x6050016a500021b, 0x40001e7030008104, 0x15b02000335100, 0x51000000b500021, 0xb500015f02000375, 0x10000b3000027530, 0xc6050001100000, 0x8e420017a5000081, 0x30008e310023203], fw [0xa6030004a2100, 0xb1020017a40000f, 0x1010024b40000362, 0x30012a4000026240, 0x15e300002b50001, 0xbf02000b7400012b, 0x20000f104000b101, 0x12a500008f3100, 0x26140006b30001d, 0x100001bf040021b3, 0xb10000b1040, 0xa7530017603000, 0x1a210007b500008e, 0x4300023500004b51, 0xb103000570400, 0x7a30000c7050005, 0x6050005705000ab4, 0xeb4000122500, 0x3a50001db40001, 0x6b300003a31001c6, 0x50016b50001b500, 0x22750002060400, 0x8f420007350001b, 0xe03001be04000a65, 0x1000420400077500, 0x67210008e41002, 0x4a500023a040016a, 0x4000043510001603], fw [0x107210000a40001, 0x7b500008f4300041, 0x85010010624, 0x1ab40000f64200, 0x1db30000e651000f, 0x1030008f32001110, 0x100056040007a200, 0xe703000d653001, 0x2b50000210000085, 0x2000c6210015101]]
def PTl6 : List ℕ := [fw [0xf43000, 0x5010000f320000e, 0x1000005020000f31, 0xf400000e4300, 0xe200000f420000, 0x7400000e41000040, 0x100004030000f200, 0x5040000641000, 0x102000010000005, 0x1040000e42, 0x1030000e3100, 0x4020000f410000, 0x1010000e21000040, 0x4000000000004000, 0xe400000f21000, 0xf100000e300000e, 0x320000f300000503]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 240 (Sgen 240 7 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_12 : span (Z 2) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_12_7 : span (Z 2) 7 12 = true := by decide +kernel
theorem j_2_0_19 : span (Z 2) 19 0 = true := @span_join (Z 2) 12 0 7 h_2_0_12 h_2_12_7
theorem z_2 : span (Z 2) 19 0 = true := j_2_0_19
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_9 : span (Z 3) 9 72 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_33 : span (Z 3) 33 48 = true := @span_join (Z 3) 24 48 9 j_3_48_24 h_3_72_9
theorem j_3_0_81 : span (Z 3) 81 0 = true := @span_join (Z 3) 48 0 33 j_3_0_48 j_3_48_33
theorem z_3 : span (Z 3) 81 0 = true := j_3_0_81
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_4 : span (Z 4) 4 276 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_16 : span (Z 4) 16 264 = true := @span_join (Z 4) 12 264 4 h_4_264_12 h_4_276_4
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_40 : span (Z 4) 40 240 = true := @span_join (Z 4) 24 240 16 j_4_240_24 j_4_264_16
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_88 : span (Z 4) 88 192 = true := @span_join (Z 4) 48 192 40 j_4_192_48 j_4_240_40
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_280 : span (Z 4) 280 0 = true := @span_join (Z 4) 192 0 88 j_4_0_192 j_4_192_88
theorem z_4 : span (Z 4) 280 0 = true := j_4_0_280
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_7 : span (Z 5) 7 336 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_55 : span (Z 5) 55 288 = true := @span_join (Z 5) 48 288 7 j_5_288_48 h_5_336_7
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_151 : span (Z 5) 151 192 = true := @span_join (Z 5) 96 192 55 j_5_192_96 j_5_288_55
theorem j_5_0_343 : span (Z 5) 343 0 = true := @span_join (Z 5) 192 0 151 j_5_0_192 j_5_192_151
theorem z_5 : span (Z 5) 343 0 = true := j_5_0_343
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_2 : span (Z 6) 2 36 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_14 : span (Z 6) 14 24 = true := @span_join (Z 6) 12 24 2 h_6_24_12 h_6_36_2
theorem j_6_0_38 : span (Z 6) 38 0 = true := @span_join (Z 6) 24 0 14 j_6_0_24 j_6_24_14
theorem z_6 : span (Z 6) 38 0 = true := j_6_0_38
set_option maxRecDepth 1000000 in
theorem h_7_0_1 : span (Z 7) 1 0 = true := by decide +kernel
theorem z_7 : span (Z 7) 1 0 = true := h_7_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 8 ≤ t := by
  refine prove_base 5 240 7 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (7 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
    )

end PB.Lf0

theorem L0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g0 t → 8 ≤ t :=
  PEqualNP.Outside.V_meta_79128__k10.PB.Lf0.lower

def g1 (x : Fin 5 → Bool) : Bool := (4008372896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

namespace PB.Lf1
def fT : BFn 5 := fun x => (4008372896 : ℕ).testBit (tableIndex x)
def rowsT : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 30, 31]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0xb6f7edbdfb6f7e, 0xdbdfb6f7edbdfb6f, 0x7edbdfb6f7edbdfb, 0x6f7edbdfb6f7edbd, 0xf000000000000000, 0x0, 0xff, 0xffc0000ffffc0000], fw [0xdb5ab6d6adb5ab, 0x6d6adb5ab6d6adb5, 0xab6d6adb5ab6d6ad, 0xb5ab6d6adb5ab6d6, 0xa00000000000003f, 0xfff000000000ffff, 0xc0000ffffc0000ff, 0xfffffff000000000], fw [0xe39cf8e73e39cf, 0x8e73e39cf8e73e39, 0xcf8e73e39cf8e73e, 0x39cf8e73e39cf8e7, 0x3ffffc0000ffffc0, 0x3ffff0000, 0xfffffffff00, 0x0], fw [0xfc1f3f07cfc1f3, 0xf07cfc1f3f07cfc1, 0xf3f07cfc1f3f07cf, 0xc1f3f07cfc1f3f07, 0xcfffffffff000000, 0x3ffffffff, 0xfffff00000000000, 0x0], fw [0xffe03ff80ffe03, 0xff80ffe03ff80ffe, 0x3ff80ffe03ff80f, 0xfe03ff80ffe03ff8, 0xfffffffffffffff, 0xfffffffc00000000, 0x0, 0x0]]
def NN : ℕ → ℕ
  | 2 => 6
  | 3 => 55
  | 4 => 241
  | 5 => 306
  | 6 => 37
  | 7 => 1
  | _ => 0
def HTl2 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xeec977a5dc4704aa, 0x7ce51aa76b826eae, 0x632be3fc2470039d]]
def HTl3 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffff4a60c3e, 0xf154043ce6d4e783, 0xdd30641bd9e17763, 0xd8158948d782d820, 0xd3247b18cced407e, 0xc9519c28c4ae9d8e, 0xba9eaa76b593335d, 0xaabfd015a93f796d, 0xa2358a5b9f97874b, 0x9f4e9bc8972ca143, 0x86f6e8bc85edf084, 0x7f1823687505a629, 0x6ac161ae61a24fe4, 0x6121564f5ff59ebe, 0x592408c1581d2ee5, 0x4f29154f4e810a39, 0x4d67bc4544f1c95a, 0x430af86742cc23be, 0x364c107d3142ac5b, 0x29739bb02772ac08, 0x24564de51ad5199f, 0x181db90e148a60e2, 0x13f90128134953ce, 0x1214cd8111b38804, 0x1059a5a70fef27e5, 0xe5d9d4f03841ea6, 0x2e31010026d33e7, 0x1f573c600eb74ad]]
def HTl4 : List ℕ := [fw [0x42e23a6442d1208a, 0x42b0b1d841a68af2, 0x3d40703e38fa2152, 0x3849af8f37b1deb3, 0x32f9066232334284, 0x321e04de3028e523, 0x3013b23b2ed2a527, 0x2e678ebf2dd103bb, 0x2d9fa65b2d46d0b0, 0x29f286fe28f16596, 0x2893a06c2772ac08, 0x2168a19a20abfaf5, 0x20503ed81ff504b9, 0x1e52e58c1d61d4f3, 0x1d605c9f1d499aa4, 0x1d2a50dc1cfe36d6, 0x1c1e9bae1c10fc04, 0x19f8f612165414a7, 0x15e00f0b148a60e2, 0x13e300da13607920, 0x134953ce1322469a, 0x11ae84510f00758d, 0xe5c574c0d591937, 0xcf3eaaf0c198caa, 0xc050ba10afffba4, 0x9b121d00988c740, 0x932c87d08da96b5, 0x7f9fdd007cb417c, 0x77d9a0d05d0553b, 0x5371f260513ae96, 0x46d74ba02adf3b1, 0x25e38e101c81040], fw [0x8e26dcd68cd9e76e, 0x8ccb88e48c09ce2f, 0x888b66cb878c2cf9, 0x8713790e8618e871, 0x85dcaa8183e63c3d, 0x83c7617a8298b41a, 0x808d30277f89c463, 0x7ed4d6457eca2c33, 0x7da641947d93c931, 0x7ad347e47a2b3cce, 0x783c239b77ee1663, 0x73309d4b7150712d, 0x7132c1056ee53830, 0x6d469d156cba798d, 0x6b629cb76ab266a8, 0x698ce23768d7d450, 0x68506a9c64459650, 0x633c89e66331dfd4, 0x629f1e0c61fb7cd2, 0x61f643125f73be11, 0x5a82afe15a33b581, 0x59f40ff65957986a, 0x592408c157498d5e, 0x562fa60b5624fbf9, 0x54f61e2a52ef611d, 0x4f29154f4d3f87f1, 0x4a800a0f48f81d49, 0x48d9ebc848bb4bbc, 0x48573c924706d1ad, 0x46b2a0b7457b23f1, 0x45111a8a445e49b4, 0x442beccb42fbfd61], fw [0xd5d94cc0d5275902, 0xd4bf9b1ccf9e0744, 0xce7b92e7cddfbcf0, 0xcd9690d8cc4ffe1e, 0xcba12819cb813616, 0xca2a5882c9c87fec, 0xc8d39f12c53d1435, 0xc52c8d4fc3581385, 0xbd73a94fbc10efad, 0xbb13b390ba410061, 0xb8a0e11fb83cb2ab, 0xb7ca452ab6e33bfd, 0xb3e481cfb32ca456, 0xb2e50d15b21579be, 0xb1de8560b0882dec, 0xaf772c40af4896f2, 0xadcf51b8ac319fdc, 0xabb482a9ab914b99, 0xab6a95fdab0272aa, 0xa96ba5fda89cad98, 0xa7948b22a5821629, 0xa3247958a32205a1, 0xa215ff439f7bedd2, 0x9eac490d9d4cb5c4, 0x9ca4664c9b4aef9e, 0x9b46347198ab4001, 0x97b3d70c978908fc, 0x96e3a73f96a5eb90, 0x966b944396463901, 0x96039c1f93b04a93, 0x92fd00919139bd4c, 0x8f9782718f591676], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff9244e7, 0xff37d506fe5137d3, 0xfd1fbc81fcc489c0, 0xfc28a300fb3c8186, 0xfa8dbf64fa5e3173, 0xf8f17b5ff8da4558, 0xf806cab6f74ba832, 0xf716fdc5f59e3a03, 0xf48f9e85f412e862, 0xf34e9171f27d8d17, 0xf20ddfcff15b9e4b, 0xf057e77bf00b2dcb, 0xef67af40eebb42cc, 0xeeb14b6eebfc862c, 0xe8e5c1cde87f8b13, 0xe72a7166e6d4e783, 0xe45e857ae3f9f888, 0xe3afca14e3835d4c, 0xe2b8eb74e1564d8b, 0xe13ab5d7e0c4d9ae, 0xdf431a74def57305, 0xdbb41434db5b2cbc, 0xda398adfd87a9c03, 0xd7816bbfd6e540b8, 0xd6ca3d0ed60d5e6d]]
def HTl5 : List ℕ := [fw [0x37c0024737af3e36, 0x37aa5d4b3720d871, 0x36d1820536aa2e39, 0x355b546533a5a89c, 0x3365d78a32f49ec5, 0x31f851b93142a9f6, 0x310add293091a48f, 0x2e8cf5842da288ed, 0x2d37d5aa2b9ed0e4, 0x2b8398992b5855f0, 0x260617482579da25, 0x23d2c9bd237245b7, 0x235e75af22ee7b80, 0x22b5ef8021e7fbb1, 0x2159a69420ec4127, 0x1f0d820b1dcf4367, 0x1d61d4f31b460586, 0x1b11e1da19adec9c, 0x18ff5efa174ec3bc, 0x16e2ef1915c90d30, 0x157290ca1429bdad, 0x13593b8c12d81acd, 0x1251d20f120a3c8e, 0x11ae8451108ae850, 0x1084982d10068485, 0xfc086140f0d65a6, 0xefb0af40b90abd6, 0xaa7f0b10a700719, 0x9e18dc609218ce1, 0x869b8fd0865acef, 0x6187f0105d0553b, 0x513ae960148f664], fw [0x6c51f0646c13fdf7, 0x6bebf4e26af562db, 0x6ae1921568506a9c, 0x684b726764c08409, 0x63964539633c89e6, 0x6331dfd461fb7cd2, 0x60e130575ff50f5a, 0x5f071a1c5e755acb, 0x5c755ee75b3333d3, 0x578d33835745c1ab, 0x571db95156c40b22, 0x5489fd73548372ab, 0x5368dd9b5311bf59, 0x5269ce64525ad35e, 0x51b8aed550b9a405, 0x505c4df34f1ae8b7, 0x4e446df04e0debae, 0x4d0360dc4cdaf655, 0x4cb326084caecfb9, 0x4b8bccae4b5b342c, 0x4b161e7d4a148d8c, 0x48d9462447e86d4d, 0x47e6952e4781cc9a, 0x4706d1ad4690c63d, 0x4422683242e23a64, 0x425ee0cc41fcc296, 0x40dd128840c008d8, 0x3f9ae7743f0a9216, 0x3e86c7df3c79295f, 0x3b95c9c33b56c6ce, 0x3a333c8c38fa2152, 0x38f1b11438eb264c], fw [0xa54c35bda4ff29b0, 0xa4574a38a34496b5, 0xa1a18a219f766efc, 0x9ee06a829e8a77f2, 0x9d96b5d59cb193ed, 0x9ca4664c9c043103, 0x9b477c3b9a807b5e, 0x9965cf0e99381797, 0x9914c3d7973650f4, 0x96dcabdb96d463eb, 0x965c993d9653c591, 0x940ec5159162dadc, 0x8f9782718f11623a, 0x8f0432c18daaf023, 0x8a0c287589e4d195, 0x895c386687ac4a56, 0x86f40074858cc75c, 0x854839d1852dda51, 0x83a227ae8340f065, 0x8254a4c0813f8924, 0x81087d1381039fb1, 0x806da50f806be4a4, 0x7faf2fdc7f4f8efb, 0x7ed4d6457ebb312d, 0x7de1d90f7dcd82af, 0x7db001a67d93c931, 0x7cb3483f7ba45b90, 0x7ad347e47a38aa5a, 0x7717c44176b06bbe, 0x74a24fde7150712d, 0x7054c0ba6eaa0bb8, 0x6df31fbd6ca69af2], fw [0xd26c97fbd2289743, 0xcfa3c1e2cf1e2c86, 0xcf0b51e5ce948669, 0xcb983aabca42d7cc, 0xc9c87fecc9b019ca, 0xc930c16ac8f6e859, 0xc85e6552c6f8e8d5, 0xc6f06706c668c6da, 0xc52c8d4fc45ee4b0, 0xc4483f12c36b4ba4, 0xc35e09a1c2b62b46, 0xc2401d4bc1eedb3d, 0xc1e2c64fc1a0c6ee, 0xc015443cbfc1b7ce, 0xbf982c10bf101377, 0xbf0539c9bd9f616b, 0xbd4d18d1bd39d680, 0xbce0db69bc1fb018, 0xbbc97831b9f81695, 0xb9d2baddb83cb2ab, 0xb82db7a5b758923c, 0xb708eb35b6c69273, 0xb60bcc8eb5c5c383, 0xb5226e4db4ad1036, 0xb3cb42b0b2e50d15, 0xb1b179d2adccda6f, 0xad98750bacfb273b, 0xacdc1fc6ab460074, 0xaa33a039aa090172, 0xa9d8dbe2a9433c82, 0xa6a79eb3a69f2c9c, 0xa6568edea57d1df4], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff4c4b27fe995285, 0xfe91dd37fd671296, 0xfcf87f2dfc28a300, 0xfb933882fb4aa2b5, 0xfb4839d9fa7ec45e, 0xfa30c0ccfa2a19fc, 0xf940c36df73fce69, 0xf7159164f70445e2, 0xf6946101f5afd4b6, 0xf590436af362be90, 0xef67af40ecaa8bcf, 0xe8170146e6c0f42c, 0xe6562bd8e5d53fd4, 0xe47ae6ebe3c97b38, 0xe3883a6be2011339, 0xdfe08b71def57305, 0xdec652c5de8d98a2, 0xdd7b12aedc3619ec, 0xdc000a4ddbad909b, 0xdba51552db9e17b8, 0xda178857d99b63d3, 0xd95298b2d8e56530, 0xd87a9c03d6e540b8, 0xd51e3127d4bf9b1c, 0xd478ee40d3c60404]]
def HTl6 : List ℕ := [fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffd671296, 0xfb4aa2b5f73fce69, 0xf362be90c668c6da, 0xc4483f12c015443c, 0xbd4d18d1b83cb2ab, 0xb82db7a5ad98750b, 0xa6568edea1a18a21, 0x9ca4664c9162dadc, 0x8daaf02389e4d195, 0x87ac4a5683a227ae, 0x806be4a47faf2fdc, 0x7dcd82af6c13fdf7, 0x5311bf59525ad35e, 0x50b9a4054cb32608, 0x40dd12883f9ae774, 0x36d182053142a9f6, 0x237245b722ee7b80, 0x1b11e1da157290ca, 0x1006848509e18dc6]]
def NB : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | _ => 0
def HB : ℕ → ℕ
  | 2 => 0x2470039d
  | 3 => 0xeb74ad
  | 4 => fw [0xd60d5e6d8f591676, 0x42fbfd6101c81040]
  | 5 => fw [0xd3c60404, 0xa57d1df46ca69af2, 0x38eb264c0148f664]
  | 6 => 0x9e18dc6
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | _ => 0
def PTl2 : List ℕ := [fw [0x5332000, 0x22130002210001f2, 0x200015203001f221]]
def PTl3 : List ℕ := [fw [0xd340000d303000, 0x1301000a32300412, 0x14001633200a1303, 0x28331000933200, 0xd5313000e21000ca, 0x20200be332001634, 0x200a134000733310, 0x9342006f313008, 0x7210002aa13005e3, 0x3100793400026232, 0xe334000c30300, 0xe332002aa03000b, 0x2210062214000f31, 0x2006c331002e2020, 0x6a332002a732006, 0xa342004da1300703, 0x3200083320015341, 0x2332004da0300, 0x2e331001a0000010, 0x3400017000001f31, 0x3003634100b63130, 0x1d313005b202001, 0x934000b634100ca3, 0x43002f3130044214]]
def PTl4 : List ℕ := [fw [0x1321000d920300, 0x1fa32008b3510015, 0x3400005313006d23, 0x5c32100142300, 0x1033100b2352002, 0xc204006822500682, 0x24008231200e6340, 0x85305001173201, 0x1b3500069205005d, 0x2150011341000273, 0x1000173100393500, 0xc0202012d340000, 0x5210001820500153, 0x50009e3520039304, 0x60342006b34100, 0x6035200d3340006d, 0x240004221400b623, 0x1003633100422130, 0x6f3310011000004, 0xc35100f770300412, 0x5001820400d5232, 0x3e331003a34300, 0x2b23000756230030, 0x22500f4225009e30, 0x300efa0401127400, 0x200000e6350000, 0x1000002424000a33, 0x4100ef7210127205], fw [0x52330001a34000, 0x1634100e42050076, 0xa420041204005a22, 0x10051b2100ec3300, 0xa635000ab205010, 0xe340008a2050051a, 0x4005f3130033342, 0x95350003021000, 0x1d30500eb3050074, 0xb02002a331004261, 0x400073300011a030, 0x5424000c2250012, 0xd350007a70300ab3, 0x3200f82050120330, 0xf202007a72400, 0x5f210000a3030051, 0x74300122100089a0, 0x4000272100017210, 0x1a350006c203003, 0xe312008c21400e42, 0x40076b020004341, 0xb3202001fa4200, 0x8932101093300002, 0x6230085313002723, 0x2c20500ff3400, 0x3435000a6340002, 0x9332006030300253, 0x31008ca14002f352], fw [0xd0205012320500, 0x735000dd230011b, 0x34000f4205011db1, 0x40104721008f3510, 0xc53310102721002, 0x532000fb35000312, 0x300293010030224, 0x24230001174100, 0x5823200af2050075, 0x7210009100008c61, 0x4012034000da2500, 0x272400012303002, 0x4250012035000c93, 0x50001161300d0204, 0x5e325000634000, 0xa3332004f3410001, 0x6230006350004c34, 0x10067350011f2040, 0x7a7140069204008, 0xa221009223000117, 0x1200c3350008a331, 0x310010934000, 0x2b23100f234000eb, 0x3310074a4200a535, 0x4d240003a3250, 0x109350006d25000a, 0xf204003835000383, 0x400004301011f205], fw [0x42a14, 0x897210042a1300, 0x9a35000dd2050036, 0x32000c934000c024, 0x3010e350012c7030, 0x4d2500004351009, 0xa34000fb30400673, 0x40001b225006f352, 0x1b224002a34200, 0x1fb020127204002a, 0x3520010350001d32, 0x1006b35100c53040, 0xa313000a350001, 0x6332008d33000ef3, 0x2100dd2210005215, 0x27250003333100, 0x5214005425000c5, 0x35000ef743002920, 0x500a222100f42120, 0xfd25000c2240001, 0xa3300011b4100063, 0x3000f82040108250]]
def PTl5 : List ℕ := [fw [0x10604002260500, 0x11040009b500007, 0x3743000360, 0x4000da300000b500, 0x18a410021604000, 0x6000000273100107, 0x40020b30001ce03, 0x6721000172100, 0xb100000b7040010, 0x6240000731001db5, 0x500000001000, 0x40000016a41000, 0x91000009b40000f1, 0x4a500007102, 0x13203001ea4000, 0x30000004b500013, 0xa320010603001c40, 0x4001cf0400020000, 0x37030002a50001, 0xcf420020a2000136, 0x400063210019604, 0x16b50000100000, 0x151000020a400013, 0xb52001aa50001c10, 0x510100000000, 0x146030013a03000, 0x2730001eb5000093, 0x4000023500004a30], fw [0xb731000d10000, 0xfb40000cb400002, 0x7210010204000a73, 0x2000db3000037040, 0x132050002340001, 0x320400191000020a, 0x500002b300007104, 0x9731000872000, 0x21000020b400009, 0x7300022a04001cf0, 0x3001ce02000da500, 0xd0000007721000, 0x7500000db500008b, 0x50001ea300000623, 0x13a050003b2100, 0x13a0400067430003, 0xb10000b7240020a3, 0x10a0400051040, 0x11a500020b20000, 0xcb30000cb200004a, 0x2000063500006704, 0x740002022000, 0x4b3000007500008, 0xa400000b300000b1, 0x1c10100047320, 0x226140018b40001, 0xeb20000ca50001ca, 0x200137040013603], fw [0xfb300015a5000, 0x4b200013721000e, 0xa5000037210011b4, 0x4a1000187240, 0x187030000310001, 0x1713001074300097, 0x21000f7210014604, 0x11703000b60300, 0x2410000011010003, 0x70500247030024b5, 0xa60300023300, 0x226030014a21000, 0xa703001d703000a7, 0x40004b400008b20, 0xb40000962300, 0xcb5000116030012, 0xa300009b3, 0x1a1000011b500, 0x3605001aa40000, 0xeb30000ab5000147, 0x13001ca040002b40, 0x27500008a2000, 0xca20001ca030009, 0x7500010725000330, 0x5001d7040018b500, 0x181000019a50000, 0x3300006b21000d7, 0x12000c7320020620], fw [0x22100000ca3000, 0x610000146140006, 0x6040014624002260, 0x4001070500142040, 0x5610001a731001, 0x4b51002160300101, 0x16a510005500, 0x1d350001061400, 0x17104001ea20000b, 0x6050010605002110, 0x1973100136050, 0xa500001500000, 0xb7050004a4000067, 0x300216050005102, 0xa6040013a5200, 0x10715000da200002, 0x623001d1000020b5, 0x83200000b200, 0x156030014a04001, 0x67030014100000db, 0x200002b50001cf02, 0x11100000933000, 0x1eb400024b400008, 0xb300013a420009a3, 0x1210400011030, 0x97400016a40001, 0x3b42000b604001eb, 0x300008b400014743], fw [0x7210004b10, 0x15604000ea3000, 0x2a300022204001e, 0xa500002b200014a5, 0x14621000b7030, 0x196030003b05001, 0x7f420006b5000011, 0x20011a40001c500, 0x14703000eb5000, 0x3321001ab520000, 0xa40000fb500012b1, 0x1d750000db400, 0x161000014723001, 0xc501001c10400142, 0x21001a6030000730, 0x1ce04000da4000, 0x2740001c5030006, 0x750000ca40001310, 0x310000107130, 0x1ce320009350000, 0x340000b72500003, 0x500016b40001b732]]
def PTl6 : List ℕ := [fw [0xe2100004040000f, 0x420000f410000500, 0x104000050300, 0xe3200007100000, 0x4020000f200000f3, 0xe4100000000, 0xe310000f31000, 0xf320000f1000001, 0x10000f210000f43, 0xe10000040100, 0x50100005020000, 0xf4000004030000e3, 0x40000001020, 0xe420000100000, 0x5040000e430000e, 0x4000001030000e20]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 252 (Sgen 252 7 xsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
theorem z_1 : span (Z 1) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_2_0_6 : span (Z 2) 6 0 = true := by decide +kernel
theorem z_2 : span (Z 2) 6 0 = true := h_2_0_6
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_7 : span (Z 3) 7 48 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_0_55 : span (Z 3) 55 0 = true := @span_join (Z 3) 48 0 7 j_3_0_48 h_3_48_7
theorem z_3 : span (Z 3) 55 0 = true := j_3_0_55
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_1 : span (Z 4) 1 240 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_49 : span (Z 4) 49 192 = true := @span_join (Z 4) 48 192 1 j_4_192_48 h_4_240_1
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_0_241 : span (Z 4) 241 0 = true := @span_join (Z 4) 192 0 49 j_4_0_192 j_4_192_49
theorem z_4 : span (Z 4) 241 0 = true := j_4_0_241
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_6 : span (Z 5) 6 300 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_18 : span (Z 5) 18 288 = true := @span_join (Z 5) 12 288 6 h_5_288_12 h_5_300_6
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_114 : span (Z 5) 114 192 = true := @span_join (Z 5) 96 192 18 j_5_192_96 j_5_288_18
theorem j_5_0_306 : span (Z 5) 306 0 = true := @span_join (Z 5) 192 0 114 j_5_0_192 j_5_192_114
theorem z_5 : span (Z 5) 306 0 = true := j_5_0_306
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_1 : span (Z 6) 1 36 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_13 : span (Z 6) 13 24 = true := @span_join (Z 6) 12 24 1 h_6_24_12 h_6_36_1
theorem j_6_0_37 : span (Z 6) 37 0 = true := @span_join (Z 6) 24 0 13 j_6_0_24 j_6_24_13
theorem z_6 : span (Z 6) 37 0 = true := j_6_0_37
set_option maxRecDepth 1000000 in
theorem h_7_0_1 : span (Z 7) 1 0 = true := by decide +kernel
theorem z_7 : span (Z 7) 1 0 = true := h_7_0_1

set_option maxRecDepth 1000000 in
theorem lower : ∀ t : ℕ, HasCircuitSize 5 fT t → 8 ≤ t := by
  refine prove_base 5 252 7 fT rowsT xsT poolT NN NB HB HT PT
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (5 : ℕ).testBit i.val, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
    )

end PB.Lf1

theorem L1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 g1 t → 8 ≤ t :=
  PEqualNP.Outside.V_meta_79128__k10.PB.Lf1.lower

def g2 (x : Fin 6 → Bool) : Bool := (17215830502464874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 g2 t → 10 ≤ t := by
  intro t ht
  by_contra hlt
  have h0 : PEqualNP.MetaComplexity.HasCircuitSize 6 g2 9 := mono ht (by omega)
  have h1 := h0
  have h2 := gate_elim2 5 g2 7 ⟨fun i => (5 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (7 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ ⟨fun i => (5 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h1
  have e0 : (fun x => g2 (Fin.snoc x false)) = g0 := funext (by decide +kernel)
  have e1 : (fun x => g2 (Fin.snoc x true)) = g1 := funext (by decide +kernel)
  rw [e0, e1] at h2
  rcases h2 with h2 | h2
  · have := L0 7 h2
    omega
  · have := L1 7 h2
    omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502464874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  L2

def w : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩], 15⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502464874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 :=
  ⟨w, fint, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_79128__k10

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_79128__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502464874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502464874624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79128__k10.upper, PEqualNP.Outside.V_meta_79128__k10.lower⟩
