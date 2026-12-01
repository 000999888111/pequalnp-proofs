import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import Mathlib
import PEqualNP.Defs

/- Gate elimination, input relabeling and table search adapted from odinfree, open-goat/pequalnp-proofs PR 73804. Apache License 2.0. -/

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.V_meta_95532__k12_aux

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

end PEqualNP.Outside.V_meta_95532__k12_aux

namespace PEqualNP.Outside.V_meta_95532__k12_aux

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

end PEqualNP.Outside.V_meta_95532__k12_aux

namespace PEqualNP.Outside.V_meta_95532__k12_aux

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

end PEqualNP.Outside.V_meta_95532__k12_aux

namespace PEqualNP.Outside.V_meta_95532__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_95532__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_95532__k12_aux.TableSearch

open PEqualNP.CircuitLowerBounds

def gt (M : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, [] => M
  | GateOp.and, [a] => a
  | GateOp.and, a :: b :: _ => a &&& b
  | GateOp.or, [] => 0
  | GateOp.or, [a] => a
  | GateOp.or, a :: b :: _ => a ||| b
  | GateOp.not, [] => M
  | GateOp.not, a :: _ => M ^^^ a
  | _, _ => 0

def tstep (M : ℕ) (T : List ℕ) (g : Gate) : List ℕ :=
  T ++ [gt M g.op (g.inputs.map fun i => T.getD i 0)]

def tabs (M : ℕ) (T0 : List ℕ) (gs : List Gate) : List ℕ :=
  gs.foldl (tstep M) T0

def GOk (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem gt_testBit (M p : ℕ) (hM : M.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ)
    (hl : l.length ≤ 2) :
    (gt M op l).testBit p = op.eval (l.map fun t => t.testBit p) := by
  match l, hl with
  | [], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, hM]
  | [a], _ => rcases hop with h | h | h <;> subst h <;> simp [gt, GateOp.eval, Nat.testBit_xor, hM]
  | [a, b], _ =>
    rcases hop with h | h | h <;> subst h <;>
      simp [gt, GateOp.eval, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, hM]

theorem getD_map_testBit (T : List ℕ) (p i : ℕ) :
    (T.map fun t => t.testBit p).getD i false = (T.getD i 0).testBit p := by
  rw [show false = (0 : ℕ).testBit p by simp, List.getD_map]

theorem wires_tabs (M p : ℕ) (hM : M.testBit p = true) :
    ∀ (gs : List Gate) (T0 : List ℕ), (∀ g ∈ gs, GOk g) →
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (T0.map fun t => t.testBit p)
        = (tabs M T0 gs).map fun t => t.testBit p := by
  intro gs
  induction gs with
  | nil => intro T0 _; rfl
  | cons g gs ih =>
    intro T0 hok
    have hg := hok g (by simp)
    have e : (T0.map fun t => t.testBit p) ++
        [g.op.eval (g.inputs.map fun i => (T0.map fun t => t.testBit p).getD i false)]
        = (tstep M T0 g).map fun t => t.testBit p := by
      simp only [tstep, List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [gt_testBit M p hM g.op hg.1 _ (by simpa using hg.2), List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact getD_map_testBit T0 p i
    simp only [List.foldl_cons]
    rw [e]
    exact ih _ (fun g' hg' => hok g' (by simp [hg']))

def cands (M : ℕ) (S : List ℕ) : List ℕ :=
  M :: 0 :: ((0 :: S).map (fun a => M ^^^ a) ++ (0 :: S) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a &&& b) ++
    ((0 :: S).flatMap fun a => (0 :: S).map fun b => a ||| b))

def nub : List ℕ → List ℕ
  | [] => []
  | a :: l => if (nub l).contains a then nub l else a :: nub l

theorem mem_nub (x : ℕ) : ∀ l : List ℕ, x ∈ nub l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [nub]
  | cons a l ih =>
    simp only [nub]
    split
    · rename_i h
      simp only [List.contains_iff_mem] at h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> [exact (ih.1 h); exact h']
    · simp [ih]

def next (M : ℕ) (S : List ℕ) : List ℕ :=
  nub ((cands M S).filter fun t => !(S.contains t))

def reach (M : ℕ) (good : ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, S => (0 :: S).any good
  | k + 1, S => (0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])

theorem cands_mono (M : ℕ) (S S' : List ℕ) (h : ∀ x, x ∈ S → x ∈ S') (t : ℕ)
    (ht : t ∈ cands M S) : t ∈ cands M S' := by
  have h0 : ∀ x, x ∈ (0 :: S) → x ∈ (0 :: S') := by
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · simp [hx]
    · exact List.mem_cons_of_mem _ (h x hx)
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  simp only [cands, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases ht with ht | ht | ((⟨a, ha, e⟩ | ht) | ⟨a, ha, b, hb, e⟩) | ⟨a, ha, b, hb, e⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨a, ?_, e⟩))))
    have := h0 a (by simpa using ha); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_))))
    have := h0 t (by simpa using ht); simpa using this
  · refine Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ?_, b, ?_, e⟩)))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this
  · refine Or.inr (Or.inr (Or.inr ⟨a, ?_, b, ?_, e⟩))
    · have := h0 a (by simpa using ha); simpa using this
    · have := h0 b (by simpa using hb); simpa using this

theorem mem_next (M : ℕ) (S : List ℕ) (t : ℕ) : t ∈ next M S ↔ t ∈ cands M S ∧ t ∉ S := by
  simp [next, mem_nub]

theorem any_congr_mem (l l' : List ℕ) (f f' : ℕ → Bool) (hl : ∀ x, x ∈ l ↔ x ∈ l')
    (hf : ∀ x, f x = f' x) : l.any f = l'.any f' := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).1 hx, by rw [← hf]; exact e⟩
  · rintro ⟨x, hx, e⟩; exact ⟨x, (hl x).2 hx, by rw [hf]; exact e⟩

theorem reach_congr (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S S' : List ℕ),
    (∀ x, x ∈ S ↔ x ∈ S') → reach M good k S = reach M good k S' := by
  intro k
  induction k with
  | zero =>
    intro S S' h
    simp only [reach]
    exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
  | succ k ih =>
    intro S S' h
    simp only [reach]
    congr 1
    · exact any_congr_mem _ _ _ _ (by intro x; simp [h]) (fun _ => rfl)
    · apply any_congr_mem
      · intro x
        rw [mem_next, mem_next]
        exact ⟨fun ⟨a, b⟩ => ⟨cands_mono M S S' (fun y => (h y).1) x a, by rwa [← h]⟩,
          fun ⟨a, b⟩ => ⟨cands_mono M S' S (fun y => (h y).2) x a, by rwa [h]⟩⟩
      · intro t
        exact ih _ _ (by intro x; simp [h])

theorem reach_of_zero (M : ℕ) (good : ℕ → Bool) (S : List ℕ) (h : reach M good 0 S = true) :
    ∀ k, reach M good k S = true := by
  intro k
  cases k with
  | zero => exact h
  | succ k => simp only [reach] at h ⊢; simp [h]

theorem reach_succ (M : ℕ) (good : ℕ → Bool) (k : ℕ) (S : List ℕ) :
    reach M good (k + 1) S
      = ((0 :: S).any good || (next M S).any fun t => reach M good k (S ++ [t])) := rfl

theorem reach_mono (M : ℕ) (good : ℕ → Bool) : ∀ (k : ℕ) (S : List ℕ),
    reach M good k S = true → reach M good (k + 1) S = true := by
  intro k
  induction k with
  | zero => intro S h; exact reach_of_zero M good S h 1
  | succ k ih =>
    intro S h
    rw [reach_succ M good k S] at h
    rw [reach_succ M good (k + 1) S]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨t, ht, e⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, ih _ e⟩

theorem getD_mem_zero (S : List ℕ) (o : ℕ) : S.getD o 0 ∈ (0 :: S) := by
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[o]? with
  | none => simp
  | some v => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hs)

theorem mem_cands_not (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) :
    M ^^^ a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))))

theorem mem_cands_copy (M : ℕ) (S : List ℕ) (a : ℕ) (ha : a ∈ (0 :: S)) : a ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ha))))

theorem mem_cands_and (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a &&& b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩))))

theorem mem_cands_or (M : ℕ) (S : List ℕ) (a b : ℕ) (ha : a ∈ (0 :: S)) (hb : b ∈ (0 :: S)) :
    a ||| b ∈ cands M S :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hb⟩)))

theorem gt_mem (M : ℕ) (S : List ℕ) (g : Gate) (hg : GOk g) :
    gt M g.op (g.inputs.map fun i => S.getD i 0) ∈ cands M S := by
  obtain ⟨hop, hl⟩ := hg
  have hm : ∀ i, S.getD i 0 ∈ (0 :: S) := getD_mem_zero S
  generalize g.inputs = ins at hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp [gt, cands]
  | [i], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_copy M S _ (hm i)
    · exact mem_cands_not M S _ (hm i)
  | [i, j], _ =>
    rcases hop with h | h | h <;> rw [h] <;> simp only [gt, List.map_cons, List.map_nil]
    · exact mem_cands_and M S _ _ (hm i) (hm j)
    · exact mem_cands_or M S _ _ (hm i) (hm j)
    · exact mem_cands_not M S _ (hm i)

theorem reach_sound (M : ℕ) (good : ℕ → Bool) : ∀ (gs : List Gate) (k : ℕ) (S : List ℕ)
    (o : ℕ), gs.length ≤ k → (∀ g ∈ gs, GOk g) → good ((tabs M S gs).getD o 0) = true →
    reach M good k S = true := by
  intro gs
  induction gs with
  | nil =>
    intro k S o _ _ hgood
    apply reach_of_zero
    simp only [reach, List.any_eq_true]
    exact ⟨_, getD_mem_zero S o, hgood⟩
  | cons g gs ih =>
    intro k S o hk hok hgood
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hg := hok g (by simp)
    set t := gt M g.op (g.inputs.map fun i => S.getD i 0) with ht
    have h1 : reach M good k' (S ++ [t]) = true :=
      ih k' (S ++ [t]) o (by simpa using hk) (fun g' hg' => hok g' (by simp [hg'])) hgood
    by_cases hin : t ∈ S
    · have e : reach M good k' (S ++ [t]) = reach M good k' S :=
        reach_congr M good k' _ _ (by intro x; simp only [List.mem_append, List.mem_singleton]
                                      constructor
                                      · rintro (h | rfl) <;> assumption
                                      · exact Or.inl)
      exact reach_mono M good k' S (e ▸ h1)
    · simp only [reach, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨t, (mem_next M S t).2 ⟨gt_mem M S g hg, hin⟩, h1⟩

theorem mod_eq_of_testBit (B t tgt : ℕ) (htgt : tgt < 2 ^ B)
    (h : ∀ p, p < B → t.testBit p = tgt.testBit p) : t % 2 ^ B = tgt := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp [hi, h i hi]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le htgt (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lower_of_search (n B : ℕ) (f : (Fin n → Bool) → Bool) (T0 : List ℕ) (tgt k : ℕ)
    (htgt : tgt < 2 ^ B)
    (hpt : ∀ p, p < B → ∃ x : Fin n → Bool, List.ofFn x = T0.map (fun t => t.testBit p) ∧
      f x = tgt.testBit p)
    (hsearch : reach (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) k T0 = false) :
    ¬ HasCircuitSize n f k := by
  rintro ⟨C, hC, hsize, hev⟩
  have hok : ∀ g ∈ C.gates, GOk g := by
    intro g hg
    obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨?_, h2⟩
    simpa [Set.mem_insert_iff] using h1
  have hgood : (fun t => t % 2 ^ B == tgt) ((tabs (2 ^ B - 1) T0 C.gates).getD C.output 0)
      = true := by
    simp only [beq_iff_eq]
    apply mod_eq_of_testBit B _ tgt htgt
    intro p hp
    obtain ⟨x, hx, hfx⟩ := hpt p hp
    have hM : (2 ^ B - 1).testBit p = true := by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hp
    have := hev x
    rw [hfx] at this
    rw [← this, Circuit.eval, Circuit.wires, hx, wires_tabs _ p hM _ _ hok,
      getD_map_testBit]
  have := reach_sound (2 ^ B - 1) (fun t => t % 2 ^ B == tgt) C.gates k T0 C.output hsize hok hgood
  rw [hsearch] at this
  exact absurd this (by decide)

end PEqualNP.Outside.V_meta_95532__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_95532__k12_aux.BaseMask_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x1717171717171717171717171717171717171717171717171717171717171717
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x1317131713171317131713171317131713171317131713171317131713171317
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1155337711553377115533771155337711553377115533771155337711553377
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x505555555555f5f0505555555555f5f0505555555555f5f0505555555555f5f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1515171715151717151517171515171715151717151517171515171715151717
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x1515151517171717151515151717171715151515171717171515151517171717
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x1155115533773377115511553377337711551155337733771155115533773377
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1115131711151317111513171115131711151317111513171115131711151317
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x505151515151717050515151515171705051515151517170505151515151717
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1155115511553377115511551155337711551155115533771155115511553377
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x30f333f333f333f030f333f333f333f030f333f333f333f030f333f333f333f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1115111513171317111511151317131711151115131713171115111513171317
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x105111511151317010511151115131701051115111513170105111511151317
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (6, 2), (5, 4), (6, 4)]
def r1sG : List Nat := [3, 5, 3, 6, 5, 6]
def r2sG : List Nat := [1, 1, 2, 2, 4, 4]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470182657]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 2
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda9441283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe4e43
  | 4, 0, 0 => 0x393
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | 4 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xead5c5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0c0cf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 2, 10)] (by decide +kernel) (by decide +kernel) low_7

namespace S_27
def pairsG : List (Nat × Nat) := [(3, 1), (17, 1), (3, 2), (10, 2), (10, 8), (11, 9), (25, 9), (17, 16), (19, 18), (26, 18), (25, 24), (26, 24)]
def r1sG : List Nat := [3, 17, 3, 10, 10, 11, 25, 17, 19, 26, 25, 26]
def r2sG : List Nat := [1, 1, 2, 2, 8, 9, 9, 16, 18, 18, 24, 24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc2e78b3d5e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7030c063
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(5, 1), (17, 1), (33, 1), (5, 4), (17, 16), (21, 20), (52, 20), (33, 32), (37, 36), (52, 36), (49, 48), (52, 48)]
def r1sG : List Nat := [5, 17, 33, 5, 17, 21, 52, 33, 37, 52, 49, 52]
def r2sG : List Nat := [1, 1, 1, 4, 16, 20, 20, 32, 36, 36, 48, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [23180290883841]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 9
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa77a2c509f0353f5701ec6ec531db19e4b506e333fdbe7602f79f19622d1617b21607bb7
  | 5, 0 => 0xe28df28b9f0353f59c09c6a7531db19e4b506e3343ca2f91327f83aa218c661015d5e500
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc0000000000033000000330000440044004400443000300030003cc00cc000000033002200330000c000c000c000c22002200220022
  | 0, 1 => 0xcc00c000cc00c22000000220000c000c000800080000330000003300000000cc00cf2003200320032800080008000833003300330000
  | 0, 2 => 0xc0000000c000033003300220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x199a041982540818b41982043040b419949441c204198a44188204
  | 5, 0, 0 => 0x330405500cc12a0cc18814033040803040b480cc1028cc101146f3040a33040e5
  | 6, 0, 0 => 0x198204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe40e72a40496fc4ff6b695bf
  | 0, 1 => 0xf7b432b6918d03bfff129ff6
  | 0, 2 => 0xa60fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc00c70ff8c97f80c70368007
  | 0, 1 => 0xf7800030038f07f36f000ff0
  | 0, 2 => 0x60f87
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_39 : Lower dom_39 roots_39 goal_39 6 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 2, 10)] (by decide +kernel) (by decide +kernel) low_23

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (17, 1), (33, 1), (3, 2), (6, 2), (5, 4), (6, 4), (17, 16), (19, 18), (22, 18), (21, 20), (22, 20), (52, 20), (33, 32), (35, 34), (38, 34), (37, 36), (38, 36), (52, 36), (49, 48), (52, 48), (51, 50), (54, 50)]
def r1sG : List Nat := [3, 5, 17, 33, 3, 6, 5, 6, 17, 19, 22, 21, 22, 52, 33, 35, 38, 37, 38, 52, 49, 52, 51, 54]
def r2sG : List Nat := [1, 1, 1, 1, 2, 2, 4, 4, 16, 18, 18, 20, 20, 20, 32, 34, 34, 36, 36, 36, 48, 48, 50, 50]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 36
  | 6 => 47
  | 7 => 9
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x52a529d7
  | 4, 0 => 0xd3999342a91f2074a857d17592c7526c914fccc986c554588266b47e7076310765f4331116e7be14165be3c5
  | 5, 0 => 0xf75bdc30f4e43a9bea623ca5e8842226e702d021e6e89c7ce6d7421fd44682d9bff72b5bb0261a32a52d31589b55c7a897dc277f97504d3094d890de64e6368e5e35d1485b78e57e51d0c76951b693c451a539673d1266323a5add3933dede7b3087d0602f18bbbe2ac522a32a1389df294c3ae026cc88701fb5d19e17b9423b15bdd65d0d751e1b035b1de901956e55
  | 6, 0 => 0xece08e9decb5009bdfe6ef12d44682d9c53e9485b17c39cbaff00714a2103d09a0dd3c66990c615587e8588e856379f18289d7c079ebcb4579d197a0783eeb3e7824b79974e14ff76ebff4bb6ddf7d246cf22bba6b70d9b56b56a6106b454bb369788b914dd5ab31477f15a4446534ef3f020b743c7becc63c505ec439f23b4426930a922485f8791e286fb21c4a31131760dd5a15704800153da8bc13d1ffbe13c0a56113a671bc0a5e13fe066ea6de024a52df00d1709f00804d26
  | 7, 0 => 0xfc6186b5fab4a6aeede695259661eed3963660d1236d2b7b2352f7d60322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00a000a0ec00ec00ec00ecff00ff00000000ff000000ff0000ee00ee00ec00ecff00ff00ec00ecff00ec00ff00ecfa00fa00fa00fa
  | 0, 1 => 0xff00a000ff00a013001300130013a500a500a500a5fa00fa00000000cc00cc00cc00cc5a005a005a005a050005000500050000ff000000ff
  | 0, 2 => 0xf000f000f000faf00af00af00af0a000a000a000aa000a000a000a0ff000000ff00555f005f005f005ff000f000f000f0aa00aa00aa00aa
  | 0, 3 => 0x5f005fff00ff00aa00aaaa00aa00a000a0ff00ff00050005cd00cd00cd00cd5500550055005500000000fa00fafa000000fa0000
  | 0, 4 => 0x550055f000a000f000a0f500f500f500f550005000500050ff00ff00f000f0f000f000a000a0aa00a000aa00a0ff00ff00aa00a0
  | 0, 5 => 0xff00aa00ff00aaff00ff00fa00fa000000000f000fff005500ff0055ff000f00ff000fff00ff000f000fff00f000ff00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8145041cf00b414400e41442cd410030641442ca40840064144189414018841c400641440034
  | 5, 0, 0 => 0x1c400b414444b41f578444b755c1112d0514400651451116d051c444b69473d12d05144450394444b41951582d05d4510b595510030b51454d12d0508444641451002d25
  | 5, 0, 1 => 0x1441905d45446408514400641471112d0514444669451252e4510c44b69471002d451c444641451110d058c488b41451002e1580444b414510044651c42d05d4744b4085
  | 5, 0, 2 => 0x14b697214510b50951402d421401440064
  | 6, 0, 0 => 0xa4510b41768de1112d0614444b415614444b40961c444b41461449512d061681112da614444b41d61512d05c8614400b417614044b408614444b590614444b6a461c51112d0614444b42761444662d06
  | 6, 0, 1 => 0x1442d069761512d0688678510b417616b1112d061449512da60051002d451442d051761512d0508614400b414600511119057851112da616a1112d0614444b51a61003112d0616810b41761681002d06
  | 6, 0, 2 => 0x14444b69761440112da61440112d460071112d0516b1112da6144446414614444b42461442d05d560052d05c85b451112d061442d6417614444b42c614444b412600510b697500544b6885
  | 7, 0, 0 => 0x51112da514444b41a614444b414614444b41761440112d0600510b417500544b40858c51112d0616e1112d06
  | 8, 0, 0 => 0x51112d05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe84ac79ef3ffe008f83f04d7defbfffefbffbff7ffffff
  | 0, 1 => 0xfa3f4638610c020842ffe008c596b1fdf7bd00000007c0fb
  | 0, 2 => 0x50c31d52cb5f50c31d020842f83fa4fdf7bdaf3ce252cb5f
  | 0, 3 => 0x17b5ffeb5f52c84affe008c596b1ad34a0001ff7f83f04
  | 0, 4 => 0x14a0aa3c42af3ce2ad34a0fffceaaf2842520b46ffeb4e
  | 0, 5 => 0xfaff5fffffff000315fd3fa4f8ff1dffe31dff3fe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc000c18630ffc000f03f00c18630ffc630f1bf300e38cf
  | 0, 1 => 0xf03f003e79cff1c7300e0000c186300e38cff1c7300fc0ff
  | 0, 2 => 0xf1c73ff1c73f00000f000000f03ff0ffffff0e38c000000f
  | 0, 3 => 0x3fffffc00f000000ffc730f1c730fffff00038cf003800
  | 0, 4 => 0x3ff0003800fffff00e38c0fff8c00e0000000000ffc000
  | 0, 5 => 0xf03f0ffff8cf00073ffffff0f1ff3fffc73ffe3fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 45
  | 6 => 113
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8c74ae7b
  | 5, 0 => 0xfc6186b5fba6b2a3e59b5ebbe5812b16e17ca09dd8a1bf30c0912a16bdbfbcf3b3529809a5f077dea5e2e6eb9f7c22c78c46f3437eff06bd7ee4d3187d4fb6c1743abcb47420890f7205673270f1a6006206cb295fe045b25878d24c52816a3f4d2f17ee4af737b14808180f40cbe5463ff6164f3fc5794338f99d67356a32e530d2d2b92b75c5792697b0652400a811236d2b7b2352f7d622b257691c09ac3c1635af2f0cba207f0c8ccfdc00c32969002486a8
  | 6, 0 => 0x74c71c5274ada41f73a32292732590316f149ea96edab9be6c5436476adaf0ae68c866b268111a2b66643a24663d22966553873963f25c0d63069edd62457c06602887c15f12804e5996289b4f577b814f3d47dc4f2bed7f4eae918e47cf14f8479e5ac5416dcc4a40c6c3393e5066413d22f5d73c61b92137b848e436a95e2935c8537932abd2bd2e91394b2de1b1662b02e9f02afb0b6d2aa13bac288066f32866334e284bd6bb26f831bc2573a1f821ce839f2182bb76216887d11bda94ab1b3fc82618a5906f1617511112c3ee3b12bc9db91249c6e810aca41e1085cab810710c500ffabc5e0e50dca60835f194054f4b9b0211824901e5f4470174c22d
  | 6, 1 => 0xfab4a6aefa7716b0f6b07824ebabc705eb919360e703f20ae55b1352e445f68ddd1e0fa6ca21c25cca141635c5933e73c4a0223fbe98f3a0be4f6e8cbde63789ab525bfca96ded2ca6bd2373a6a2efcea5e2e6eba52812d9a3e41fb8a3c9ec139b752a4b9b499c499661eed395f8d0d3941ee1eb90aa027290217cb18ffb421a8fd40b788f1cbef18f028b4c8dfb50e08c5f2bff8b4123388a68fb87869f6fdc863cd907861e251484d010b8811e803b8118f0137fb17ead7cd87af27cb26194792c266a
  | 7, 0 => 0xd1cd36f1bf98b147ba2e0454aaf62263a5e2e6eba3f876e66e21827567d0cec244608fe22932dee32659db281249c6e811927a610ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x214400000a10100304400000e10000100400000a10000314400008110000018400004110000008403404120000008408080620002028801040620041028800000a1030603880104022000000000344402000000840c080e20000000008000a1020000000c000210100000004180a200911008010440200
  | 1 => 0xe101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4911503c01851ce34c1cb2ca2851092031c20861440c2040
  | 5, 1 => 0x114d244e00e00608b513
  | 6, 0 => 0x1430d92d87d769579575768371b5430da1192c32d9617595
  | 6, 1 => 0x1da55c0d71431155451057451c46d76961555dc1c55c3785
  | 6, 2 => 0xd768b1d76975975a08070de5da5de1e02cb79c59b555145
  | 6, 3 => 0x1554b5da5860d55571151d314b
  | 7, 0 => 0xb2c32cb2cb1cb2cb0cb0c3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_43

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 2), (10, 2), (6, 4), (10, 8), (14, 12), (22, 18), (26, 18), (22, 20), (52, 20), (26, 24), (30, 28), (60, 28), (38, 34), (42, 34), (38, 36), (52, 36), (42, 40), (46, 44), (60, 44), (52, 48), (54, 50), (58, 50), (58, 56), (60, 56)]
def r1sG : List Nat := [6, 10, 6, 10, 14, 22, 26, 22, 52, 26, 30, 60, 38, 42, 38, 52, 42, 46, 60, 52, 54, 58, 58, 60]
def r2sG : List Nat := [2, 2, 4, 8, 12, 18, 18, 20, 20, 24, 28, 28, 34, 34, 36, 36, 40, 44, 44, 48, 50, 50, 56, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x41df3ffd
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000005555000055550000aaaa00000000000154015401540154028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff900fc8fe0fc8900e72e5a9eddb57376ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000f80fe0f80000c70e1806cd94303063
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (17, 1), (33, 1), (3, 2), (6, 2), (10, 2), (5, 4), (6, 4), (10, 8), (11, 9), (13, 9), (25, 9), (41, 9), (13, 12), (14, 12), (17, 16), (19, 18), (22, 18), (26, 18), (21, 20), (22, 20), (52, 20), (25, 24), (26, 24), (29, 28), (30, 28), (60, 28), (33, 32), (35, 34), (38, 34), (42, 34), (37, 36), (38, 36), (52, 36), (41, 40), (42, 40), (45, 44), (46, 44), (60, 44), (49, 48), (52, 48), (51, 50), (54, 50), (58, 50), (57, 56), (58, 56), (60, 56)]
def r1sG : List Nat := [3, 5, 17, 33, 3, 6, 10, 5, 6, 10, 11, 13, 25, 41, 13, 14, 17, 19, 22, 26, 21, 22, 52, 25, 26, 29, 30, 60, 33, 35, 38, 42, 37, 38, 52, 41, 42, 45, 46, 60, 49, 52, 51, 54, 58, 57, 58, 60]
def r2sG : List Nat := [1, 1, 1, 1, 2, 2, 2, 4, 4, 8, 9, 9, 9, 9, 12, 12, 16, 18, 18, 18, 20, 20, 20, 24, 24, 28, 28, 28, 32, 34, 34, 34, 36, 36, 36, 40, 40, 44, 44, 44, 48, 48, 50, 50, 50, 56, 56, 56]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 79
  | 5 => 498
  | 6 => 1719
  | 7 => 1604
  | 8 => 309
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc4067d2286ca14e162b557d160919f3
  | 4, 0 => 0x8944d61a85a56d817e07ec5c7bda4c417a72ffe07a66a653782c8a9a7542289373b1066a7212815d71a6e9cc6f9dcf816d5aa70568fec267672512be6710bcd3670ad17265e4cf395e992ff35a09b8bd5a06809e5638d0b952b4516b4f7e71214ddba4554a8141844a0d8a1545faa23545b7746e443a826b41cc1a373930e8043923a795390ba37732ed8bfd3089f2852cf6cf7e2b44a7b82abb2148298d81dc29297fbc25451d7d2429285f23b0554c2305194f1f49801d1f1260751ec174201dccaff71dbe17171c33185a161a447614a9b185136f324812a6c05611eb7e540f9d46b70db1ea550cc05c170bc3355b0b0a0a44050319e002c1910b004bfe6a
  | 4, 1 => 0xf51d72d6e720f9d6d5645cc9d40af71fd1834852c9f15053c3649c1cbff34705ad6c0bf4a6b8c3d49e1495d79c38ebf4917aa41d910b200c8fe6b098
  | 5, 0 => 0x15b4860315688efc14fcaf9d14a6a114148f8300143fd93f1437b2c4142f322c13f31b4a13bbd4f4121e660511cd98ca11a2793e119d0ce2114fea111117ce6610e13ec60f6e72230f59e9df0f0edd780ee499300eaf050c0e49aa870df735ae0db0df870d6650520ce415e90ce083630ccd86590cba28dc0c48c0520bbc4d780baa4cc50b8ef4500b5750a40ae5470c0acf53f40abf72340ab25c450a19ba5f09c6833c0997119508f2f2ab08ef69c6081977ce07bdfa450741e95406b31495068b1afe06494be80632424305bb3edb05b64a2b04abf2160478369f0467430003ee6248039c2d0a039641a9034b7aad0268f482007e681e004f2094004cb68a
  | 5, 1 => 0x29b68edd291ab64228749d5c285ebe272827cbe127acde4f2786e16a277811f1276c067d26f1620126a8aa30269ec48d26326fcc252956eb251b171725015d542489f8da242281c0241a147f23b9925923b0696522f8ca6222f1bcf822c2f87e22a2de572108a2e820dd8a9e20ce9cf220653f66206525481f9f4c631f937d891f239de61f126b121e19ee4d1e1790ff1e019e4f1dff9ba41d830fd41d6e59511cdf9ad81cbc69cb1ca1f4261c7a4cc31c3a20331b2c8ab11b19eed51ae9b24d1addb7ea1ab930551a4340531a3c328519e41dd7199d724f192ed2b9191abdbb17cb790517a48fe8173dec0416f43535169861b0167b11e415c71cfc15b9ab14
  | 5, 2 => 0x430bf6694269eec842582aea4235166841ec01a540dac48d40c8ab46408c2b7240290f06400fd6723f94c9c83f5a9c473f361ca33f0c6ec33e02c1e43da9b5a73d8cfb0d3d56e64e3d4deb563d0729be3cf747043cb0675f3b36a4953ade3fe33aa1535339778b1139580b093946b19a389a6f9d388318d7386b2706381e16ca381bb44337f63eab37d79537373e85c53708a10235a57e1a358f7658350d73f833989f2631cc8d27310ef71e2fe874852fa29f992f9c57512f907d712f8e42792ef60db12e46232b2e361c6c2e1817ed2deefe472d6b1dbb2d2000d82cfbbffe2c98be652c3012d82c22d7be2b69d13b2adc13d82ad7e5582aaa3a952a646170
  | 5, 3 => 0x5d249fcd5c71ea925c4c247c5be748625a60843e5a3896c659df37c55929cc5358ad1e9b587d644e5765150a574f52b956cfd378561cbc0554fd7dd954b67e915447422353f2f727538b50f952f5255b525eb23952477ee65207cf8251c58679516c310a514974c8513ac61d50c6a4f050a1d2ae509c5739508e579c504c2a1b5037c4e25006a96a4ffaee7d4fe59b954ef4d2724d93af504d5c79084ce6a3c94cca8e1b4c90ae714c1493644c0bcb254bd8e5784b6bc7ea4ae0a76549c02179496fea6a492dd34a48a4f92f4865615847ade6a147aa1f56474812394737aeaa46f9ee2a465c111f45b7746e45b64fa645b00fe344417a6e43df6e6f43708b57
  | 5, 4 => 0x7a40179679f9236d7997276b7947e2b678e061be783bc57577bbd1cc778abb397738e890772acd9a7712aa1d76994c737681139a7646676175d7ac5a74498a5f742a237272c7ca5a70b0d92e707802806f95e0fb6f6dfb3d6eca44796df80e136d6370dd6d060f446ce19ee26ccd64096c8892326bb28b536b71e9966b08a8b16ad15ed36a98327e695d993b693053a268c03c87683dd273681a6e1f680d8e4967f6edc567e62cc067c1023367b210c06781a56966aabb6a6648938765609e446551db0963e4134d6399cf00634cf04c6242732a61b4bf6461a09b1e610348ba60f8822f60e6db685ff3ae095f8d0a255e03836b5df563505dd523835d707b5d
  | 5, 5 => 0x974a0c7997343bd49702b85e96a2f300969dda5a963bfb4b95f714cf95514a759537b685947c3a269334095492ebb22692c02cab92afb4e8924a1d259239420b91297b3a908315679023e5ee8db3c1dd8cc168198c226c9f8b6287b38b591ddd8b18cde08af2c7348aae731c8a5c60e589f0b79f89b6c3ff8937b32d8934fb368929e2ae8926569b88a3606287c386b487b0df33870d980486f2f02d86c25c64853d122384ee8a5a84e5f7a584e34ac384c10c4584a99d8183f9e04a8395f9ac82e7741282db6dbb8288fdee81f8864f816b29e480d2f51b80c188c8804ee4cc7eb96e1c7e6309cb7e1c30077d4830437bb943377b9840107b4803807affbcef
  | 5, 6 => 0xbd08ea0fbcfa733dbcce751bbbfa2725baf55e9cb7bad9f3b7574259b6fd037cb59a79bdb3f7471ab3a693f8b2c3e2b1b2a2c3ebb251b738b1f21a55b1a7a9e4b19393c4b09f651ab03828daaf21bd67af059a8caeb67656aea13414add0887fadb62e3facd85750ac0f088eab84405fab5fde65aa702f5caa274e0ea84f5698a81d17c1a798be06a72a1cdba6b92b45a557d1c4a4655095a39c01d3a3643c75a2923c8da1bd7bffa128857ca08a055b9f6eafe09f385ecc9ebd63699e96c06f9db3887c9d28db9b9ce3b3c09cc972749b2ca3739b1dbb1c9aa3cd3199fca1a599cdfec9993352e398507e3a9816fea097c5b7e597b0a1d6977c6ec89774f440
  | 5, 7 => 0xff471725f40097cef2eaef73edca329deb6f0012ea73dd9ee9a448b6e8a66b0ee89776dde830674ee636ebd8e0c6c0ecdfc8e5c5dc7764d6daa7bc3ed8f47ecdd8e0972ad843334ed75140cad697fc0ed5f18495d4bbae8ad2623bb4d1cbdca6ce5387adce442006cca169c0cba81848cb36ace5cad81c0fc958d5ebc90bf150c8fe126ec8eb1f90c862564cc71509dcc6daa16ec66b4e28c56e7a61c25768a9c1b20379c173684cc12f7fdfc08b0bb3c06f67d0bfae1bf6bef93d44be7f66e1be5bc833bd66fd24
  | 6, 0 => 0x5e0fa8b05993030059921a30592c42b0577211c052b0fd40523e5f405239275051f85ab051ef7b804c8cf8a04c0fa5404a48fc50495d40c048e09930475667c044376b003fd2c3003f9c56403f85dbb03f8295d03e9545e03d8e9a603d891b303cd70ba03a02362039f1bfc0388a01e03754bcc0360c75a035d0dcc0354fa20035112e00333bae60322ea8a03144566031378e002ee645702e1815102d5920a02ab3e6c0262e26f02600ac2024e3f6101e204c301864c950173c414014ae29b014084d8011ecdb00114ff5d0108403400c2050900b6b49900a1f3e2009a6554006244bc005988590051b3eb004f20940034699500294f09002726fd000475d5
  | 6, 1 => 0xbf36dbc0bb864710bb709c10bb025970bad2f410b95505f0b5a00df0b5678010b51386f0b4904790b303e600af36d2c0ab571720ab1918c0aa0e0e60a7f34c80a6ea3cb0a60e23d0a532bb40a464eb50a1bd75a09e4290f09b3459a09b027fe09ac229809a7e2cd09839f5f0958d7f90937c2a708fb8ac208e15a040889122408811ef40877e70008755c1708752c24087481980872a4550854d77e083361330822b209080c110707fe3fd307cfaa0007cbaed307c9b9f807a27bb90783fd780767b98607461d5e073c0d4907180c53070fe3ae06f8ab4306f809530693d1860691e0390685ec34068096000678a51006738c6a0637233906356db3061e7153
  | 6, 2 => 0x1136080d10e328c910de114410d2cded10b5400110b4924e10a6e89610a4f0d2106b16af10687c87105a4cee105a1a7f0ff4b4670fe65e5f0fdc9a4a0fd941270fbbcc4a0fb676ef0fb531da0faf194f0fa537990f7752f40f5602400f414ac80f2654ca0f0df8fb0f09fad50f0410370eba320c0eaaa8ae0e93e99c0e8e3f1d0e7bacf40e428e5f0e3941590e1c85a00df01f7b0ddd06170db7f6950db147540da606f20d943c060d875dbb0d7e57f40d4f87100d4affe50d3be1260d34cd310d3428e20d20530f0d0fe1cc0d080d050d03da400cf9cfce0ce083630cb431cf0c9fc9bf0c8acb570c7cb8dd0c4eef400c477da10c4051a60bfc2b090bf673dc
  | 6, 3 => 0x16ffe38116ec65f116b9986416b7bd0716b5fea716a17da9169df9f5168fe8f3168d0601168561ee1644750e1638a69a163694bf160b0d9415ff171615fc234815ec3cf415e3c5b715c71cfc15bb9cc715993f92158def441561834a1557cb9c15273aff151ffb001504458814e759c914db3fcc1482875a14809dbd146d9b75146ad9b714654cbc145b013214505993144a6e321440759813ffa73613f4dc0a13e50f3d13ce97f813b455851377c37413117ea0130e931712fc7d0d12e8889912c918ae12c4718a1286d30e1279613a1268b98a12184fbf11f3b8e911eee37a11e38aef11d7ef0c11d0385511c2ca8e11a155a21164c3401161e45f115fa391
  | 6, 4 => 0x1c3a43341c267ec71c0f641d1c0b7d2d1be4bee01bd91ade1bd200181bc560561bb0c6871ba8bbfe1ba71c7b1b8f23d61b783fe41b38b44b1b1c061c1b11d8f41b0884011afd710a1ae4d3311adc50741adb2ecb1ac1c4da1aabd2fa1a6da2f61a61ee851a60dfc71a1bba511a077bf219ffa78919e5349f19dde37619c4871b19bdb5dd19bc137c197a193619754848196a7d071924a8871902c1cc18ffaf1c18d1833918cb3b7418c7d460187dea1c187adf19186e083b18645c8717eb03f117c3a69d17c1a1d317bdadde17a0583c17970d891787af96177a759d1765fecc175c546f175774c21746043a173aac761728dbcc1712cda61710b02a170c4a37
  | 6, 5 => 0x228932ab2281c553226689bd221aaa9e21fe11cc21f5cb9421bedcc121a1925f2195415a2168edf5212fe4562119f1ff2107dc8b20f2be1c20eb9f9620e8daf220decdb12050e3be202ccac72027e4c7201c965c1fcbe20a1fc63cc11fb66c701f8773e11f7c39c51f6c39791f5aed031f52c00d1f1880461f015d8d1efbbf241ec3eac61e86ebdd1e7306f91e650c101e58e9a01e53fa001e52de151e38f87b1e3258b01e231eed1e14f4d51e11003f1df05e2f1de8e6291de864821dd3c1c51db32e831d6f536e1d5259a11d4a39ee1d30ef0c1d0391f61cffa1c11cfd99b41cda55031cad19f11c9737d21c972d451c5653d61c5408f71c46ec571c3cec09
  | 6, 6 => 0x2760319a275f9c69275b014f2745ede9272b4f072718c85a270a97ec26f594b726ec7f9426e151d926dd88d526d601fa26c1d59326ba4c9226a277a92698f45f2693746226849789266fbe1f265a46be262eb99d26223de226196159260c02e62607743125f98d1725d07c2425af719d25a4d9cd25a2d88a259f7ad425886445257b3c32256760ef25405780253e094a2534fced2504ba3d24fea38324e5eb2224d836c724b4f28b24b3a7f224b35d2e249b79c9247e90bf247227bb246c61af243d8ee52409f73223c836d7239c90f92388d39f23849e6f2362c1a22355faae23435b39233b5792232cbacb2327fdcc22e1f3cf22ced8f722b503c9229012a6
  | 6, 7 => 0x2d342c0e2d0454122d0004652cf768632cd0f1062cc8dbf22c83598e2c735c522c534feb2c445c752c3d7dd82c3ae7842c2d59f52c2b6e492c0d5c2e2bf8bb2a2bd4d46d2b5517142b2d40692b2c6d682b1edc292b0f4dee2af5e7672ae6f5a72abc11392aa5d5152a9652ee2a914e442a8cd0fc2a629d7a2a03776e2a01807829e2ff4229c5d51729bf38d029b56a2129a6255f29a411732948d415291f44a82919b2f6290ad31b28e46d0e28e2398328bc230328b577dd28a99075288e7a90285d5dbb285a1a292840140a281efc4127f9e1b527dd536e27cfcf2b27cd269027c97d8227c12ca027b7487727b05b2327927767278ca0f82784f5b52767f137
  | 6, 8 => 0x33db681633ce0df233b0f4e33395d72b3379410433557db33350634e3343cafd3331475a332d01633329aa9f32e6878432db9a4832cb4c1a32c738c732ae1f3a3291cfdf3288f6de32600aa6324365ac321fb148320c3cfe3209c3cc31b2869231ad60fd312688bc3126160d311462623112eb2430ce194d30b3da1730a9d389306875093061e3033035dc5e300c1d32300537892fb770b12fb12e4e2f71f8eb2f6d9dc52f596b1f2f3d9ee12f39c1f82f3679eb2f2c82c92f1faf572f1e37282f1d2aec2f0b5b5a2ef2bc1b2eecb2232ee597d32eb4dbb22e811a862e5eb50a2e5574d52e5295f42e3b858b2e3b821a2dcffe3c2d7e364b2d75dabd2d3bad3c
  | 6, 9 => 0x3b2230a63aded38e3ad916173ab882e03a76c6c03a4f5d343a36d7a13a308fdc3a119d0d39fb5db839af097339827e033981e442396aa3ac394b66ea3933eaf739294d143916629839103ed738fe3ad038df9f2e38d5ce7438cda90538c67c6738b92f4138a3083c388f117a386537e9382c3e7a37d3579a37cc156137bbf46137ba222a37a777e3379be92737646b7e3752f1163703f5aa36fe7af536f111dd36790b9e3677a7cb36249e1836042b3935bba56935b004223581dd01354e66d4354a63a5352d905535287cea34f844a334f6604934ed624534bd11df34ba879234b561c834a7d0a4349307c0348f4a1134823997343950c934076c2133f3aa7d
  | 6, 10 => 0x413a32af410e101740e3331540b826e340a6dfff4082f255406de3cf405dcc66405373374052ed09403bf5dd4018d31e400292d73ff95f303ff7364d3fd85b613fc7999d3fbf8a8c3f8e6bb93f8e322a3f89e3723f78d6573f55b2973f4019403f3af7023f0e5f893f03f6063ef706343ee7fb913e6ecbe43e599f8a3e5528a63e4a58b53e3642b93df082593dd818d03d7c9b473d77315b3d6089e83d5b51563d45543c3cd35d183c9d50d23c7fe5053c7491d83c4a282f3c3d12403c162aba3c0716893bf368d73be739ad3be311123bd3c3913bcbb2e73bab08553b8c11e13b79dfdd3b7054b53b6958553b5e671e3b5c95ac3b5831383b3b8e443b31de86
  | 6, 11 => 0x469d5c2646863c344673f8644668f82b4662ae34465e75434631570f46081b5445f62df145d701d94595b540457dd145457a8313457435844570b951456d4dbb4561e9d8454bd5a345468aef4542ebf245294da045187c3644fc9bd444fc53c244f7173444eb09d644c8160a44c46d4044bda6d0447a84db44645c9a4459c9ea442669ee441d041744084b8944039c6443dafc6a43cd39bc43b5d6b0436de458433761d043311a5f4324f154430bf66942de58b442cff47442a0233242980df24278c9de427809a44266b5fe42582aea4229bdb04207615441f7174c41e68e2241db520441c38b7f41c2451541bd9f0941b298c3419f8348417a81cf413cc6e0
  | 6, 12 => 0x4d8a1a074d72b0964d6330ea4d3579614d201b084d1933cc4cf5e91e4cd87b5e4cbcccbf4cb19c2c4c73adc54c3de6d74c39b2e64c2f60cd4bf17c884bef001a4bddaabb4bcb7a504bc9b4db4b99da234b784c164b6daab94b6882954b4d31944b489ba64adda6c64adcf3154a9110eb4a82964c4a595fd64a56d0d44a4fa41a4a4e24024a0de7e649fe7a4149f653c649ed41a949cd17dc49aedbdd49a9da1c495571e8493d65d8490d769d48fe0dc348facd0148a8a0344890a36f487bf85f481cd76547f1ebc047dd070747db80c747cb991647aa693847925985475bade447338f35471aeb4e4703821a46ce433746c23f8f46ab929d46a3d466469fdfc8
  | 6, 13 => 0x54f87a9054bbf7ab54b154c554a7313a549cc10b54761e8b5450d488542d94525417caa153d88f4f53c94f9a53c03f5153bf00475345fa04533d8b75531575735311e25252f4931a52eafc4c52e64f7e527b0acd525eb2395253a612522484b8520aa41b51f9fb6a517ed88b516c310a514779225133964e512a025e50d05b4650ac6bf350a8534f50a81bdf50a17daa5099632f50827f54507bdd2c5061fe0e504d5df4502473695001e1554fea1a544fdecd1d4fb482b74fa2bed94f9f41964f7844494f7123154f2231284efb423e4ea112304e8e8d434e5b5c184e2d12b64e2921dd4dfab27e4df05b004de269824dc83d8e4dc4d62e4da2dae44d8c4162
  | 6, 14 => 0x5c9dce515c7861e05c1ff4735c1a97e45bf110ce5be752715bd592685bca9ea75b8ccde85b8793a55b525b565b45cfbd5b1eed995ae87a1b5ad9b8195a9a3f465a971f155a8c8a325a3c9bea5a1a89255a17dc5159ec447c59df37c559cd9fd559c5e2d259a7f53b59a3c65359920a8e5967bde758f3112758acdd0658aca21b58a97c945882bca2588199805838bb09581cd66557f661b557ebdb3357c70ba957c6b28957a2a9af579fe6fe57834deb576c2d42574bacbc5738c8965701784456fb9f5756f53c0356f14a1956d1192756c743ea56c33b62568c134f561e5e6755e3a3fc55df544f55dcddec55a8e0b755a4ca7a55853e2455521e8b553c3ace
  | 6, 15 => 0x65a71587655af853653d59ad652a67f564e29d5564d10e9764b4aeb36493b3bf6467922c64516aed640e03c363f6550463d6b8ef63d013e76350b78e62fa1d0f62f8cce962e3072262afdfb561dd52b961cc57ef61bd2665618af780614dfa3461464e056128723d61201aa5610ca5c560dadb5060d3876560c342e060b440a560ab8729607c13146068db97604ccd4460479a636024e6cc602330cf601b5b2f600c93505ff856795fe621325fd0d9265fce470a5fb68be25f6342375ecc03995ec94edf5ec004f35e7603595e333e5e5d7361d05d5a6c475d2aa77f5d23ae095d1ff48a5cfe8d2c5cf646aa5ce704d55cdf02ad5cace46d5ca4d52c5c9e2ec6
  | 6, 16 => 0x6ccdd6fd6cc742046cb285fc6c8e473a6c4fbbb16c42fb2e6c19151b6bfd40fc6be933226ba26c6a6b98da0a6b91c3c56b8f5b316b4ea8cc6b474cbf6b1430456b10cee26b02410c6af5378d6ad97ca56acc14fa6ac43bab6ac0ca5e6a6a0c206a0153b269fa379d69bc327f69a8ccc569a24dc1699b01cf6988e3216982e7b26980f4a66970239169632b5e695740286929058e6922d256691ce6dc69070d4e68a7a11868a0c3566891cdae688dcbfd6869638b6802df8b67f8396a67ce585b67b4cd45678f3b13678b2e29677c8f43675059e166cd982066b0972d66a2e622669ae63a6678d19b666ac6bb6653a89c66354c4f661434c7660e1f2465bc5397
  | 6, 17 => 0x759ba135751e5ed774f6c07174ae3af87499b37f74983fd67496ac64746615a674653a01745c4ff0744cfaa374297a2b7424a3e47423dda9741c672a736c2817736744827357d526734b9c0f73212cbd730dd80f72ea451a72c5cac072c3cc0e72b5e80672a089c0728a5be0723da27d71e3266f71c7527671aa48ed7138252870f5459770eebd4670e205b470496a8b704662b5700666986ff19f806fdec58d6fd88f6a6fcec15b6fc58a8c6fc0401d6f9620116f811f656ef0fd586ee241d66ea9e6436e59109f6e03cd5f6e00eb676df3ddbd6deebefe6de4c6646dd298c36dce3ec56d9636396d6c8ec16d49b0086d3e41f86d15e7a46d092dad6cfd26c7
  | 6, 18 => 0x7f707bdf7f5ee8457ea9df0c7e94e3447e7c6a067e75e5d17e73597b7e64265c7dc54d127db9be237d7e44207d6c87a37d68da847d45cfca7cf64fac7cce5e217ccdc8a87c854a887c7a6b2b7c60e86f7c26161f7c1ab2217c18aa777c12f7dd7bbefb6a7ba9cf887b74f0a87b4c5f077b0c503f7b0735e37afaa0657a5bc2797a54b97d7a5497d47a46df697a1b27d47a11f68379fdd5fb79f71918799e0f7179898de1793e0476791c4e7278f710d978b4c28178b101247859c91e78288fca7816cbec777541db776747ef7747f7dd7744a8b777401dc6773ad1e177386ee1772af96b77258eec76c0e289762ab4f5762aa76175e7c9ed75e7b00875c79d33
  | 6, 19 => 0x88931dff88820a65881d533b88061fe8878e0d9c8784277b87755c3687091924870815ca870524e886ed63ac86ec75db86d750b786b88f0d86aa146e868833d4868545f2865e63f386544316864cf89e8641348c8635660885e0c5ac85c15f7f85a43c97859be8a7859bc1dc8511c8408505e92a84bf4d4e84ab8ea584aaf16984a498828485fe988449bab183eb43fb83d52d79837332c583502c6d82f1b08e82e9bdb18283373d824f4f738239efe5822f9976820fbaa9820f69ec81f03c10819e24218183a6e78178f5c381664ab481522412812a68ec811da4dd80b895cb807bd447804634b080225f7d801f5eb37fe1dbb17fda4eaa7fd0f8677fcc29f3
  | 6, 20 => 0x94de518794da422794ae3023949b815b943b04c0942b83769416d94692f6e34e92e340cf92c08da2926de48a923c5ae892045c0e918319399148bedf91440b27913fce42913dac3890e6187890deee3890b584ad90a2431a90573063901198c590000d718fd178a08f9251698f85af878f4808ae8f4392098f33932d8ee86d558eceff1f8ecc6a278e8f081c8e54373c8e0032848dfef2118d65a2fc8d3a27f78d07c0d28ccf77228cac943f8c3adec18be1e5fa8be05f688ba4b2d38b6ed1e58b0abef88b0086ec8af19cfc8ad74f648ac49fe08abef05a8ab0016d8aab7a3f8a7619e08a51a20b8a36724089d009e78983b115897faa1e891e122788b3c65d
  | 6, 21 => 0xa049bbeba03b0f369fe1be6e9fd9ac6a9fca143e9fa621f09f9cae309f8631cb9f6cecd29f219b319f1c3a3d9eeef4a49eb63d339e5b2cb99e1ee3bd9e09e3119d70b2ea9d6cf54f9d4ff05f9d158b8c9d0664c89ce6dd8f9c9bc5dc9c9059b99c4dd17d9c339e4d9bccfa699b77bf609b6d1b9b9b6668ec9b107c0b9aed386e9aebcaa19aa951dd9aa289319a5e5f7d9a0e63fe99e0b1c199a5241a99a2b44f9948ba8d990b914e98f10dca988c4c5d986cec71986a0d90986635ea984b41e9981997d897ef464697b1cb5c97af11c79783ff35976e229d9740bc3d96b7233195ff0e6495f0e92595d5c38f95b24f0b958932119562efe79523a9e69504f7d5
  | 6, 22 => 0xacebf229ace19b68ac8623c6ac463922abadeb81ab9d99c4ab89e26fab493b30ab088364aa9d38d3aa174483aa0c4486aa082b61a9f11923a9e8c474a9b57459a9667e4aa94c5f9aa942f5c4a91219d2a8f2b6dea8dc9f1ba89bcaa8a80bc995a7eef110a7a25f84a7571f89a71892b8a6f84168a6f3931ca6c97680a6918a42a67c25e4a67ba414a5c27ff1a59dba3ea560a985a54838e5a4edb26fa4ecec72a4b7caaca4b2004da446b65aa408ddeea3d4595aa3b6af15a3b2ac4ba34cfdd8a2f1fd4aa2d06c72a2cfcf8ca2c4b046a2c4329ca2c384c3a2aa842aa2a1206ba28c050ba2699332a1f7135ca19a14e6a141ecaba0ba67bda093a6d9a08e3b3a
  | 6, 23 => 0xbd73983cbd2236b3bce25319bcd0678abc80fd66bc140aeebc0d71dabb97fa01bb92886ebb836975bb72739bbb4179fabb21ecebbaad2b5cba6a27ffba39f752ba39708bba02015cb99405c5b8cab703b8a61514b89898bcb7f072e6b7e6798cb779b5dcb765b61cb75d53a8b730768eb7241257b71d2acab6e12f5db6c8444fb6488646b6396c22b621b6e4b5cb4dddb587fae9b50108aab4f5148db474b0cab468333cb44c5f1db4417204b4241aafb41441d5b353fc92b34455aeb3218e6cb2e31d9ab106a482b0b284fdb0aa0492b0a6994db09f4eb2afeba3faafd14862af6484b2af55c86dae8ae023ae866ef6ae274b63ae0ada38adcd4e4cad23f00e
  | 6, 24 => 0xce4cef78ce4943e2ce1e0799cd858090cd6cec6acd1078e3ccc15960cca6f4b9cc619402ca844066ca7b9024ca0a726bc9c0c485c949b64cc907b3ecc86e55eac8625ce3c7990e21c7828577c776e98fc6e09a84c68393fbc5a72840c569d2f2c540f152c4fff1b7c4e26a0cc4931119c4822f0ec42d9e0ac3aba59dc3a85e1ec31c06bac2e376fac2c419b7c2b74560c2acfe0dc2a3b5f5c280091bc25032a5c226e96ac1f2a3d0c1bd5cd1c1971df8c1482936c12f5e37c125e7e9c114272fc10d21a6c0d70c5ec072ccddc0260e03bfd931f1bfaf58a1bf6aa2dfbf1f48a4bea4ab67be620164be5f9278be4bcbd9be42a28dbe36e80ebe32f81abe0e74c9
  | 6, 25 => 0xe295a2cee2164050e18827a7e0fab65ae0dc13d4e0c6f6dae0a750b3e0905087e070674ee04c09eadf40e43adeebb0bedebbf901de3b5545de0df79addcb6493dd7459d4dcfd2a65dc8ae8dedc804d4cdc551a19dc488e5ddbdeb655db79b6a0db664918db1672c6daf4ff3adaead60ddad8655fda79ff87d9f62c6cd8f47ecdd8ae62b1d812a917d6524316d60def0dd5de628dd5d00d53d57038afd5659e9cd4eef270d4e6db63d4946a93d395a0bfd359ef35d2555ac5d2370513d1ee557ed1812503d16cf55bd15bfd3cd1451e10d0a9d229d0654d0ad0626e33d03781bdd010247bd00e4b0acf8c9fcbcf54d149cf2ace27cf063c06ce745679ce6fd3df
  | 6, 26 => 0xfeef95b2fe54129ffe42fb12fde0c1cefdaefc54fd6f7023fccafbf7fc78f7e9fb5523d4fb2c06dafae4cf8ffa4b721ffa38657ff9b3dec0f8c3d11ef856bf14f81aba7af805289ff7e46802f59f1446f5812734f5091498f4cfc5d4f482629af43e07e3f342f4abf2c78b11f27dfb49f260ea44f1414719f0de4580eeefc1b0eddc2e89ed2150faec4582deec3d5f94ec19038cebc56650e7ab4158e78ac820e7772d12e772a3ede7300186e6fda466e6999e7ee68fcfbee62fa983e629f1d9e4fee1c3e4e05e69e4751758e3d4fc2be36a0d1fe3585248e31e49bf
  | 7, 0 => 0x62c153d0618503a060fc95905eac08505a82a2b05a5dd66057fe0da05511f570533fba6051d92c4050df54104ede40504ea58ec04d4175504b7811a0446c58204446c1c043ee64b043d33b90438fa7d042e74e104227a0c04214273041767240408fbf90407e4e403f5a31803ebf0ec03eb852803c61cd003afd08103a7a7ad03a363720385a05b036514f102f2e5b202c4fbd302c256eb02a877cd028a2778026aed280245bf830230f360021f224602120cf801e5bb5501dd076b01d8f7e501d838ff01bebe0801b5ca52019b811a0195105a018fc822015f401000eb96d100e9bcf400e78bef00a8eff1009978f50069f86f00412c3d002b97c400030e7b
  | 7, 1 => 0xbbc79f50b9982e70b84a54b0b53b2d70b50bf8d0b3fba200af31bda0ae4e73e0ae4a7740a83948a0a7f34c80a726b810a668a080a5667000a5133e10a4ca9000a4c889b0a4a18090a431c930a42d9150a3a77c00a1c88f40a0d2c4809db3c5b09c247090992267b097f42550979a5d3095441c1094eaafc093090f10909b52108f7f14308d2006e0895d519086df8bb08359101082a1dbb0825ce0e082470f7081c4a80081994380815db4b07faa2d607cb813407c6446507a1618d07936aa707780a8f075ef39d075ebb900750f592074e33b2074a9e19074491b0071ebcc6070ce4ae06fac60006b6b95906974e470694c235066f44cb0668732b06675ff6
  | 7, 2 => 0x12069ff81204e72a11f4b16111e861ff11d7ef0c11ce32cf11b4999e11acec8511ac345011754435116e72a11130254b11073eed10faeb3210f7dc19108dfb001082e40b104c24ee1048fe520ffa40c10fe584bb0fdf613e0fd2311f0fcabab70fbdc5bb0f6a88660f67bead0f5896ee0f52683d0f513af70f4449ac0f32a2810f232de10f230ea80f1d47e30efb34120ef3d79b0eeac9300ed4fd100ed338640ec8bd320e79731a0e5684bd0e4dacfa0e4ce4f90dfff1af0df384db0def61370debce2c0dad92050d8893c70d7874cc0d52fdb80d2ccb870d1a20270d16ec7b0d0b1a7e0d0a77ec0c939fed0c7ae16d0c7772010c5e56100c4dfa360c4d9601
  | 7, 3 => 0x18bab78118880b54187b6f9f185ae160181b10ba181a85b91815829317ea9bad17d58bc317c4103717bfe6af1783d36c174309b4170706f516ed244d16e4f06916a0d74d168597dc166e5f3f166a0bd3165a2db31658b7271656067a16515e0416272e1415ef008615e9e70815dbd96f15cd944a15bf0bfb15b2eedb1586e4e0157be1c0157526dd156e7f6c155fb2261537b5d81515e2611505649714c64409149a4ea11462c72b143dac851414965a13ff4d9413d7171313d693d2138bc72e13899a18137e9da813650d921357233a133bd655131b153c130e7cdd12e5b16c12d4145e12a3ba5812935df61282c5d212661cc6123eee4e123ed0381227f09d
  | 7, 4 => 0x1f0fd3db1ee037e11ed593121ebdfcf91eb906901eabde4b1eab76571e732f6a1e67e1e71e5db8e11e1f956e1e098e871e0807f01dfff1a51de8e6291da4e0dd1d7fee881d75c56d1d7005111d6994791d5b97f41d2f5a541cd136001c9476741c8242da1c6ef0421c6b364a1c6686f61c3771311c2750e51c18dde81bfd31021bf318101beec3151bde7d8b1bd738471bd392571bb5a1481b6d3fbb1b5c23861b50f3c41b2f67c21b23c71b1af88cb11adffc921ac66f081aa4d6b21a939d131a76b50e1a2791ae1a2265071a181d6d1a00b99319d8d66d19d6702619d2c36c1996d3a019876c8d19653e701940e06d192ba83c1929eff618c482f918c03d90
  | 7, 5 => 0x26b01136269f61bf269374622676229b266a57682651e9af2601ac8525f5e8ee25d07e9b25ce605325ac19ea259758502578e986255eaa5024f4abb424bc32c924b399882461073724577376244c901023efb98523c4c63823bd8bf823b0a99623aa1339238476ae236e490a234fd88e234f6a072346b7372333425e2308cf9f22ef836722ed3636222f0e9222253f4c222383cc21ea349621d0d1c621bb080f2195a69b2191528421883b572164852821377717211bb9722112506520ea5c4720e8a09620e3556c20dc7ec920d83d9920a8e0f020a83bda207d2cd1205964222014b884200f57e92005c9971ff483da1fb94b3b1fa76a351f7d5fd91f3289d0
  | 7, 6 => 0x2e9f17e82e6a76532e51c96e2ded15fc2de088ea2dce6a3c2dc672312dbec5b62d903f452d8e818c2d7eac952d3304032cd9d1a82cd48a3e2ca409f32c534feb2c13df762c0090eb2c002f4b2bd70b872babaa682b8962062b5099a02b0758852b031b7f2af61e482af131462adf7d9b2adefa3b2aafe6892aac0ad62a861a0b2a79b9202a556fe22a05c5f02a03f87229d53e9629d34d232988c78b29814ba0297cc0d4292f52cf291ac24328e13c0c28d4763b28c6e80f289b9dc2289b69732896f2082884112e283c9c4b283c3c4c283bdc1f2807443f27fa169d27cc671627b9d4ed27a28a29275e600b27453bf227320c4e26f8a19726dbc0be26b56114
  | 7, 7 => 0x34cef71b34a7e73e34a12abd34824e4b347d1560347613353428a0bd34206ca6340c055d3409b91133f7f85833ef841b33e5c34033e033d933d3bf6c33bf6f8233b3dc6c33b0f4e333acc47333a80e3b33885092334ba8e43334f23b32f430a932e0ac8132d838b332c24e063292f62f3234461931e55ce531deb3f131d230fe31ce712d31b6f59e31b1dcf8318aecc031422809311f4b19311656bb30fa2b0830e763cc30dd2abe30c2e3c530ac10c230a3709130888249307a4bad306a22ed303e0b7a303a5178302c87ea2fe666d42fe2e0532fcef3112f9387102f8b2d892f840f8b2f727fc22f3679eb2f2f3f132f244e602ef94f442ef858f12eee210f
  | 7, 8 => 0x3ce05b1a3cc1064c3cace7b33c771e663c74589b3c32dd7e3bd4c20d3bd23dc43bc75aa43bc37a773b9b22303b7148763b703dc23b2c7fe23b0ed6ec3b02a7df3af382683aed69dd3ae45aa93add98ba3a810fb93a7a01a03a5372933a241b1b39f14df13980deed394b9ea73944644b3918d83839049e3638f9f1d038f9c63438f25be838c5ae4938ab9cc138a1d70b3899b8e1387cf5323839e71d380d2402375454ee3744703d3709d18b36eb7fcf36dc834836d1397b36c90eb036bba0ba36727dff3631bdba3607119c35f30a9735e7bfcb35e5f043359ae37e3596a62c354c0f9d35265444350001c734fcf3ab34eeee8034ea9d8534e9bb6834dbc8db
  | 7, 9 => 0x43e12dec43a4a4f94385ce42436f32074352dd08432c864e42fbfe6c42cfc30942b870d042af24ac42a5c7fd428ff14d4277a4cd42496c59423d3c4e422c7f4c420d904241ff453e41e6977c41dfcc2541b7690441a44b1d417af1b14175aac3416944c6415f75ef4111d70e40fdd0bf40f8462740e06b1a408ec632406b9d3a403aa2ec3fdde7cb3fd81e2b3fbcee743f96f1e83f4ff09c3f36e8fe3f0b3c833ed70dae3e9a40983e8a1e9a3e6100763e5871823e4585ef3e435d163e398b1a3e26d9273e049c783e0301fa3df9cadc3df6acf93ddc8a2f3dcab2093dbce0d53d98ed6f3d8e4b023d8362ea3d7b3eea3d3c97f43d10b9f73cfa499c3ce6d272
  | 7, 10 => 0x4c2e2dab4c272b804c24813e4be543dd4bd65d2f4bbb60d74bbac44a4bafb81c4ba266b94b8f344c4b5da2624b0721694aee95694ae58e0c4ad3d9e04a993d914a643e064a56d0d44a4690744a35c0054a2c3c774a06e69a49ca78f449973a2e4988577f495c4e39495345634926b5104904d4694902b955488edf844887d501488041ea485d290d4838023c4819470e47ef23c547eb6a7f47a969a6479792e14746217747449f5b46e51c6a46ba482546aab0fb46a5aa934696f8e646427c0b462ac2114618edf045d333c345b799a445b5059c4597e229455b3336451ceaa845173352451526ee4512459e44b51c684489826f44528a9e4441125a43e3fd0e
  | 7, 11 => 0x542a9fec53fbbe5e53fa739153ef301953eb8e5953d6fdcd53986ab75385f47e5385da585370e5f35333c59552f7c33152ddea3952c9606652ad15fe529e8228523c138c521771ed5211652a5203579151ccfdab51c4dc1351a35fe2519d51a5517faf12514d96cf5142489f513ffd135137dda550fcb6f250fc017750fabb2750f4e59f50edc22b50d9319f50b98cc050ad8bb950a37433508065dc503e3f22502c43f85021bbfa4ff445c94fadd4e84f9bb63a4f0a25424f09552f4ef588884ea5cb794ea4a5874e93accb4e664e5a4e39dea64e2e1e1a4dbe7cd64d7c1ea04d3c625a4d31d2764d2ebd0f4cc3be474cc36a464c9ad3b34c9a3d324c8e8b47
  | 7, 12 => 0x5ca38f0a5bf22aa55bd8025b5bb3a9b85b791fcb5aca5d735ab8a9c85aabee535a96d7c95a6f23095a5f46385a50936e5a4109985a310ca95a2b02b15a1effc559e8d94359e37c0159e2499a59dd40be59cb464e59c4b28559b7ce735997d10e599470e75967199a595f35815916f36a58c2ef5958808bdb5874c9ef5824af2458039e4a57f655b757d412c657acf3dd57ace746576c6604576511a9571324fb56f73cc156d9d0a856aa40985681e203567c05d55674fc5a56590b95564f0fd0560989cd55eaa36555e685c955b239a655accb3455ac70c55585c10e557159c55539a68b5511610f550f9dbf54f23c2354b21510548cc5b55478803b544cbfa3
  | 7, 13 => 0x667cc29c662be98c661766a565ee170e65df366565dc2b3565cfb072655534b064ee663164ed5a0164c31be464a6aa8e64a15ed864809651644d15206413bd3a63f9a45b63b72ebb63965c286385de2d636cba14632c34926322425c62e5c87162cf754462c7ad3b628c736e62387e7861f9888661cd631361b75c2c611cde0960db17aa60ac51f3606dc5226066cd78600403e25fe0ef335fd1584e5fc218705f8476195f83829a5f6459b65f59a4cd5f3c4a0f5f0adf985ef22cfa5e9234d15e57bbb65e568cb45e2d20ca5dfeb50c5df3faaf5dd010335dcb1cfa5dc5933f5d97f1e35d7fcda25d73bb595d4337945d37922c5cd1d3785ccfb9fc5cb2738c
  | 7, 14 => 0x71347e7f711a767a710533a270fbe21470f3945670e0d1a870b2861270ac39d17098f8c1707381e2703567c270176ec06fec830e6fd5c76f6fd03e0f6f987e2f6f68b0726f34ebed6e36a03e6e2912af6e0cdb076e0368886e00281b6dde73c06dc9e3346da0e0b56d9da80c6d19a2926ca5bfe46be33f1a6be1a7606b9ca6a46b8cb2cb6b7a466b6b3dc8836b2e73e26af2f3f26acc82b86ac0678d6a9e81306a6fd14e6a6356dd6a5e2e4969e643d869b46fdc697493476954782d693e0e7b6932738d69293976689eda7668245bfc681eaba86814c4b1680afefb68025dc667fcab5667e20fe067de524a677817c26739e7116718af6866ad982d669ae63a
  | 7, 15 => 0x7a115eb879fca01379f15f8f79c06b9179700e8a7968f2b278ecff3a78bfd54978accc34788c2ff578842fb1786dfc597862d689785c9129784cf58a7816cbec77eaf89977b2125f7791cd22776db15b775c0194772d50a876e595be76bbf7e376af784d765a45a9763e9c907607a4ff75f001ec75ef129575ec322d75ebd31b75b8003275a2edc7758c819675863a9f75693d5875377759750a937674f44fdf74ed2c6b74a69c937496ac647480d247747bb66674391d8f742f6dea73a5ae54738ea2f57356b250734cfb107348088d7319f25873147dc172c74bb772a38d9d72869f1872593bdc723e860771e224f471d77b6971c5b78b7192649371686d2e
  | 7, 16 => 0x844d2e4584264246841b710b83ae4b3c83ac3e0b839a615d836da8d883079e2782e5430282de378c82d22f1d82afa0b18277192482406c128239efe5820f69b581fc87d981cce06b81ca25ae81b9ebce81a6e3df819b4b0881975c23817e5fd98127829e811da4dd811b2e7a80fd971480e8d70280e5759f809c8134806943d1805ebc898048c2d57ff0659e7fe581c87f96b0297f95748d7f29300d7ec9c7b37ebf89507e9f37be7e5eb0787e51f76b7e350e647e1ad5ed7df44e697de22fbb7da26fd37d9d28e57d1299d67cc86c177bdfce387b8cbbd17b5456427b36f6787b309ab67b1eb6897b1dd25f7b09e3c77aa9aad87aa5b5547a7c47d27a5716df
  | 7, 17 => 0x9141ad0d912c679c912299f99081cf04905404da904798309044a3f6901b86268f9420d48f8c10978f7d1bab8f55f01c8f5565b78ed88acd8eb6e2ca8e8f081c8e342a048e29d7d78e26e5f78de86bf08ddb77678db72a9c8d1edf1e8cba699f8c8d4e388c3afb688c2b3bce8bf291338bbc70aa8bba63a28b1cd1a88af91e358af4dc708a6f105b8a1656d28a0a54278947644889274b7788f6e33d88b59c8a88b1b25e8898bcd58820d241881d533b87e29fff87b6b26e87a9146287888bea870c485c86ff2ee886e43acc86de1e4486c5e433865fd91e865d3e2786533b7286390c7a860bfef68609f05b85eb09f385cc6f338574e55284e0d22a8475b247
  | 7, 18 => 0x9d1c0c8f9cd5fbe69c98618a9c6f382f9c1719c19c0a015a9beb40609bea9eb89be75a369bd7494f9bce6d3a9ba462de9b1c40bb9ae4fffe9ad2e1509a91c3499a84bbe69a56ee569a43ff8699f1845d99c93a3e99c82af1993636ee99016ebb98ceb7f098b8be1198671067985f40bf98550668980f33cf97fa955c97b291b3977aa07e974998829747c87496ed6b4b967c8c2e965280d396305e109617cd3395e626af95dd264195c7433b957a19a99553881e954e413094ef594494d9525d94455ddc94412ab3942763e4938b73e293413019933689f8933202d2931fe424930bf36e92d1beba92bd2e2e9291deca924e31199228b90e920e03eb92063f11
  | 7, 19 => 0xaa9d38d3aa82d705aa4ba25eaa24b6a8aa1af0f2a9bf1c36a96a5e84a8e6f272a8ae77c7a86f31f2a833322ba80abd3ca7f0bf8ea7b0650ba731d322a7070867a69cc21ea6080b8da5eabc38a5daf213a5c8d365a5a64e1fa57ee11fa54b1580a5219aefa50c7df5a45d85c4a45629cca42ac53aa405d06ca402c7d9a3f09cc3a3a12717a307e057a2f08771a2dd25e5a28e7069a2845a4ea27eb005a257f9c4a24f97f8a2159530a1937491a17dddd8a12a82bba105edc1a0915b31a08d8611a010042b9f6df96a9f67cab99f59a2d19f4784239f1dec7a9eaa44479e74925b9e5f7d4b9e58602e9e3bb3879df350f39ddeda4e9daa7bcd9d9fc82e9d3f16bb
  | 7, 20 => 0xb8d8bb8cb8d80bcbb8b4c543b893cf1fb81ada4eb7f8ed28b74634abb73821b7b73161e9b6df6e11b6d128fab6b24b4fb6af85aab657f013b63ed77ab63ea31cb6376ec3b5e54624b59ba343b58ff299b57154edb558942eb557fa84b554a760b4f0c84ab3fa7eaeb3c9c30bb39a70a4b3785f25b35f22cfb30d13e0b303864db2e664a6b21f8971b2069b61b19cb481b15d9913b0c063e5b09c4034b09a7092b094df54b0772feeb03a9b5bb00e18b2afe9653dafa392a4af470c66af29969baf22a460af137e07aeb5b1dbae45eeb5ae40f7faae1bfba2ae186a20adcd7a96ad7c2950ad0806d3acd05984ac91ebdeac2a5629abbbc2b9ab7bab3aaaf7e2b6
  | 7, 21 => 0xc59019a2c553eeacc502330bc4dd1aacc4c80a68c45b15b3c4588134c4427a4dc406c3f6c3cdfde0c3ab3cffc3a85e1ec3248b03c2f8c8f9c27935c8c184087ec16eae9ec13d5ef2c0d34dd2c0a5fb04c08340e2c06ea26fbfec80b1bfcdd77abfbbd587bfa287cabf851e63bf61785ebf52f044bf12365abeab9042bea46b23be4f5a30be3b504ebe302c54bdf45e8dbdb9d175bd56c4b9bd42ac9cbd0f3acdbcf80b4bbcb5f9c4bc878051bc6f13e9bc5eaaffbbf51af2bbf1e499bbb6e8b7bb800081bb0464c0bad3f0c3bab5d615ba9440aaba7dee50ba2fc850ba1bcc8bba0abab5ba09adddb9c6ad7bb9c229d9b96afe71b944d23eb93e8312b90d0024
  | 7, 22 => 0xd21b65e2d1cce4d6d1bac628d1816841d100d07fd0eb8f21d094765bd04ee206d0436128d02c02fdcf337190cef74cf6cee27a34ce75af3bce6c81c8ce4aed5fce0ebd00ce07301bcdd984fdcdbd0093cd7fbe86cd2cc39fccde85f8cc51631ccc4c6a16cc1168e4cbbcf5edcbaf8a27cb9919f9cb8b3933cb17fcf8cb0f48bcca91108aca7bc3c5ca0a726bc9f3d846c9e8e892c97a183bc9791836c973ba56c94cbee9c9465d40c93615f1c8f1bb3bc8eb9f55c8da031cc87d6749c87d0e7ec86fcb15c84590d5c8144c74c80f6476c7fafbeac7e4a317c7049024c6d8dc05c6a4b97ac673f56fc66b071dc643fae9c62b88fcc5be3d33c5b34d4bc59cb00b
  | 7, 23 => 0xe582e608e56e18dee4c12274e4966ad9e46d6be2e3f2ae56e3e4be1ae3d7e32de3b83e5ce33831ace2a82170e2027035e1cdcc41e1c39079e1bb3677e17cf3aae12cdcb6e0e2a67ce032bb3fdf0fbfd0df0bc77bdf04a407decd4054de9849e3de53d5edde3703a0ddff65f2ddc536e5ddbeb597ddbaf2b3ddab454adca9e3a2dc93395fdc8e32f7dc56894adc53f17ddb1db9b8da40d200da36c061d9804c5ad8c624d8d88225c5d85fc16dd7fb9027d7ed1838d70c7e20d70860edd697a97cd5a93b61d5a576d8d4f3c4e7d4e03c33d4ce7d72d475a5e5d3d832c4d3cbe778d3a2fce4d37116a4d36befc9d2d4b27bd2a6e32cd28c47b6d24558f5d2267988
  | 7, 24 => 0xfdb27553fdaefc54fd90ee05fd64ca16fd1e520afc7614e9fc0ef661fbf5559cfbca05ecfb88fb78fb50f6a5fac1fc7dfa9321d7fa76d852fa38657ffa359d84f9b38880f8c23d46f8bf77a1f8a778f9f6b5bc52f626349af5eca566f54f98ecf4d2a7daf4b1393ef4a6bcb5f4168d58f261c259f261a728f1f95734f17f78a6f159b8eaf0a82380f08c4f61f0640af3efb0ea66ef8445f2ef3e65bdef1e4d57eeea3911ed8e8333ec9fd05fec8679c4ec6e369febaed3bfeb535dafeb222eefeadd2ffdea2ee938e9d791d3e9a37503e96a477ce94d9ca5e928e2c0e8f7d7a6e8e13f4fe7f44a52e7892b74e75621b1e67125ffe64c34cae626c786e6262370
  | 7, 25 => 0xffd2bb21fee3a639fec5ebbbfdfd4d15
  | 8, 0 => 0x216845b41f96edc61f601c511f28e87e1c1a73291b9b06e31b22957d1b0c8e961ae554351a28899f18b98c20189246be178028051734dff01723715416ed244d1568bc1b14f312d4147ef8371439cce4141f8fdd140ddc3213ec0a3313b478a213219169129b1125126ac74e11f546a611c9fc5910dfc44d108cbea210739a890fff73020f1633bb0de1f81f0d40c0c30d2c2e290cda57470cd4669f0c23ba7d0c11c00d0bedd9ed0b5d6d290af2840f0af1fed60a5133e10a4a18090a42f49509d69a7109ab8b68093db6800907828d075d3abb0737ed1e06d33f7405c078cc052b8f9904e466b60355f04503343bea031fab5e025a06d301dd076b00f26ece
  | 8, 1 => 0x4c50a0f34c26f1244bba97004ae5bac34a258bc547c09368472d13a34716cec646f3f1d645d1eda14514c0b4435961484353d32142de07433fd89f2f3fd242ec3f643da43f521ef63f14e4603d7b1e3a3d4337b83ce83b323c8ae61d3c79d3023c5cd0913bcc4b8e3afc16493a2919be3a1aa6c2358af98e34bd92e333641e9c335a9b0e3354954530452eee303ac8283028a97a2f474c872ee5f83b2e00a7792d505d862c9d909e2c8995d12ba848fd2b3beed92ad2a9b42aa950482aa4095a2a3604122a339e2929e93d172900b4f7278193422733a62a26c74c06268e2ccc2595651924f1d90e249d63ef2492319723d4986c22f2b3902232fccd21f40ce0
  | 8, 2 => 0x7ac3e1087ac297f57a5ac63378ba6f2e7723946b764d3db57596bf2d74e1c74f742c1b0373a4843a71e9018971e3fb21700149d46d7b8cdc6c62464a6c50279c6bf5ec266afb3f026ad542766a498d116a20792e6a0e5a80699990036983d67d6977dba86941528868f8c50e679b211f67712e0c67360e8c6722ad0067108e526640f86d6502a58764ede01564d6e24c64bb1a686482b4d9644d15206438425e63d8096f630363cc608a602b6013f4555ee65ec956713ef955da718055c46a9955239fa455119db154bb116253fb90b353d9ee5053d9433551b4732951903a3d51646639510cb0e14fc5f4ae4f85907a4f4e6d214f1c75a54ed13bb34e2dd3f5
  | 8, 3 => 0xb19e29acb1295a81aeec9bcaae107fabad70d8e4ad08763cacd99b96ac272790aba7945fab08b705aa6baa8ba99d0106a906a98fa8fc3611a8f48ae1a77db8c7a65d0717a61c3eeda57263d1a558841ea4ae5f18a3bd12ada3ac4ce7a048e4049fd4fcf29eccf3839e86591b9ca6bdbc9c31e4e49941b91697e4107295feb81b958aec4594ea21509353153f93494f8991ebe8bb914b1dc690dec3a290016c728f95124e8f0950aa8ed4acb68e6a85208dbf9f568c27a7848c0b847c8ac1d328888801688875e2ba859d96c684fccbd184d2c17584135e9584013fe783b31a7d8128f3f380b185228077f7197f2d59fd7e07b0f47d55c27b7c3a52057b7c8fb0
  | 8, 4 => 0xffb3f673fee14d72fb81b1b6fa359d84f8350b36f6021a1df029aa86ee18b783ece124ddeb0c2808eac36ef1e7f44a52e7303527e6c3db03e666e665e5f93c5de4ee680be3592adce2848539e2182b15e1f09bdde1edd638e17cf3aae042b81ddf1b03fddd44ebefdc9be9a1db27b5cbd6fa1347d6494dafd533aff5d4034cd6d2eeb599d11942a1ce1b7673cdef810bcca5cfb7c92fe007c8de18bcc8357a45c6579413c5d013d7c5825014c11b76cfbdf9dc12bbc01f92ba322c81b9a45e1db7794bf6b750509fb65b2236b3c7f7b0b399a266
  | 9, 0 => 0xf92dd199d43a869fc02871debc896e54bc1d1430ba47a138b749d50ab03b1c5f9437159c8ff96af68f8b65ae8061f0324e31041e3ef2c9303e51fe3b3d084ce7242a74e0196926bf19570811167ebc1d043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfafafafa00000000ece8ece8ece8ece8ffffffff00000000fafa0000fafa0000eeeaeeeaece8ece8ff00ff00ff00ff00fefeececfefeececfafafafae8e8e8e8
  | 0, 1 => 0xfafafafafafafafaececececececececfffaeeeafffaeeeaf0f0f0f0f0f0f0f0eeeecccceeeeccccffffffffececececffffececffffececfefafefafefafefa
  | 0, 2 => 0xa0a0a0a0a0a0a0a0ffffffaacccccc88ffaa0000ffaa0000eeeeeeeeeeeeeeeeffffffffaaaaaaaaeeeaeeeaccc8ccc8ffff0000ffff0000fffafffaece8ece8
  | 0, 3 => 0xffaaffaaffaacc88ffffa0a0ffffa0a0fff0ccc0fff0ccc0fafaf8f8fafaf8f8ffffffffaaaaa8a8fafaeaeafafaeaeaccccccccccccccccccc8ccc8ccc8ccc8
  | 0, 4 => 0xfffffffffffffffff0f0f0f0fafac8c8aaaa8888ffaacc88ffaacc88f0f0e0e0f0f0e0e0ffff0000ffee0000ffaaffaacc88cc88ffffcccc00000000
  | 0, 5 => 0xeeeeececeeeeececffff0000eeee0000fafafafaf8f8f8f805050505050505055a5a5a5a5a5a5a5afffafffaccc8ccc80000ffff0000fffff0f0f0f0f0e0f0e0
  | 0, 6 => 0xf0f0c0c0f0f0c0c0ffffaaaaaaaaa0a00005333700053337ffffffffa0a0a0a0aaaaaaaaaaaaaaaafefafefafcf8fcf8eeeeeeeeccccccccfafafafac8c8c8c8
  | 0, 7 => 0xf0a0f0a0f0a0f0a0fffa0000fffa0000fffaccc8fffaccc81111111111111111fafae8e8fafae8e8ffff0000aaaa0000eeeeeeeeececececfffafcf8fffafcf8
  | 0, 8 => 0xffff0000ffaa0000aaaaaaaaa0a0a0a0ffaaffaafca8fca8f0f0f0f0c0c0c0c0fffafffacc88cc880f0f0f0f0f0f0f0fffffaaaa00000000ffaaffaaffaaffaa
  | 0, 9 => 0xfff0ccc0ccc0ccc0fcfcfcfcfcfcfcfca5a5a5a5a5a5a5a5fffafffafffafffaffffeeeeaaaaaaaafafafafafafaf8f8ffffeeee00000000fafaeaeafafae8e8
  | 0, 10 => 0xeeeeeeeeeeeeececfefefefeccccccccffffe0e0ffffe0e0cc48cc48cc48cc48fffaccc8ffaacc88fafaa0a0fafaa0a0fefeccccfefeccccffffffffffff0000
  | 0, 11 => 0xffffece8ffffece8ffffccccaaaa8888fafafafaf0f0f0f0ffffaaaaaaaaaaaacc00cc00cc00cc00ffffffffeeeecccceeeaeeeaeeeaeeeaffff000000000000
  | 0, 12 => 0xfffafffafcf8fcf8f0f0f0f000000000fefefefeecececec1317131713171317fffafffa00000000ec00ec00ec00ec00eeeaece8eeeaece8ece0ece0ece0ece0
  | 0, 13 => 0xaaaa5555aaaa5555ffffccccffffccccff0aff0aff0aff0aaaaaaaaa555555550000333300003333ffffffffcccccccc0f0a0f0a0f0a0f0afefefefefcfcfcfc
  | 0, 14 => 0xffffeeeeffffcccceeeceeeceeeceeeceee0eee0eee0eee00303030303030303fafaf0f0fafaf0f00005ffff0005fffffffafffaffaaffaaffffe8e8ffffe8e8
  | 0, 15 => 0xfffafffafff8fff8f0f0f0e0f0f0f0e0ffaaffaaff88ff88ffffffffeeeeeeeeeeeeeeee000000000055007700550077ffaaff88ffaaff88aaaaaaaaaaaaa0a0
  | 1, 0 => 0xffaaffbbffaaffbbfafac8c8fafac8c8f0f0f0a0f0f0f0a0fffafffaeeeaeeea0000000033333333aaaaaaaaaaaa8888fafafafaeaeaeaeaf0f00000f0f00000
  | 1, 1 => 0xfff0fff0fff0fff0fcfcccccfcfcccccfafa8888fafa88881313131313131313ffffffeeccccccccaaaaaaaaaaaaa8a8fffffffffffff0f0f0f0a0a0f0f0a0a0
  | 1, 2 => 0xffffffee00000000fffffcfcfffffcfcf0f0f0f00f0f0f0f5555555555555555ffffffaa000000000005000500050005eee0eee0ccc0ccc0fffff0f0fffff0f0
  | 1, 3 => 0xfffeccccfffeccccffff0000cccc3333fafaaaaac8c88888ffffaaaacccc8888aaaaa0a0aaaaa0a0ffffffffaaaa0000ffffffffa5a5a5a5ffffeeeeffffecec
  | 1, 4 => 0xaaaaaaaa88888888005500550055005500000000fafafafafffaffc8fffaffc8ffffffffaaaa8888ccc0ccc0ccc8ccc80005000533373337ffffeeeecccccccc
  | 1, 5 => 0xffffaaaaffff0000fffffffa00000000fffaffaaccc8cc88fca8fca8fca8fca80f0f0f0f3c3c3c3c0505ffff0505ffffffffffff05050505ffffaaaaeeee8888
  | 1, 6 => 0xf0f5f0f5f0f5f0f5ffffeeeeffffeeeef0f0f0f0e0e0e0e0ffff0005ffff0005fff0000ffff0000fffffaaaaffffaaaafefefefe000000000055337700553377
  | 1, 7 => 0xfca8cc88fca8cc88ffaaffa8ffaaffa8fafaaaaafafaaaaaffaa0055ffaa0055fcfcfcfcecececec00000000fffafffaaaaa0000aaaa0000ffff0000cccc0000
  | 1, 8 => 0xfaff0005faff0005ffffaaaaeeeeaaaaffff0000fafa0000ff13ff13ff13ff13ffffaaaaffff5555f0f00f0ff0f00f0ffffafffaffc8ffc8fffffffffcfcfcfc
  | 1, 9 => 0xaaa5aaa5aaa5aaa5a0a5a0a5a0a5a0a5ffffffffffffccccaaaa8888aaaa88880f5a0f5a0f5a0f5affffaaaaffff8888eee0ccc0eee0ccc01111111133333333
  | 1, 10 => 0xffffffaaffffffaaffffccccccccccccaaaaaaaa00000000fefafcf8fefafcf8ccccccc8ccccccc8ffffaaaaaaaa8888ffffffeeffffffeeaaaaa8a8aaaaa8a8
  | 1, 11 => 0x357035703570357ff5aff5aff5aff5afffafff8fffafff80000000055555555ffffccccffaacc88ffa0ffa0ffa0ffa033333333333333330505070705050707
  | 1, 12 => 0xfafafafaaaaaaaaaffaaffaaffaaff880101010133333333fffaffeafffaffea555a555a555a555a111f111f111f111fffffffffeeee0000f0f0c3c3f0f0c3c3
  | 1, 13 => 0xfffafffaccc0ccc0fffaccc0fffaccc0ffff0000000033330055005533773377eee0eec0eee0eec0ffffffffffaaffaafcecfcecfcecfcecfefefefefefefefe
  | 1, 14 => 0xffffffff00005555fff0fff0ccc0ccc0ffaacc88cc88cc88aaaa9999aaaa999900550055004400440505050537373737ccc0fff0ccc0fff0e0e0e0e0e0e0e0e0
  | 1, 15 => 0xfcfcccccffffccccaaafaaafaaafaaaff0a5f0a5f0a5f0a5eeaaeeaacc88cc885f5f5f5f5f5f5f5faaaaaaaaa8a8a8a8ffaaffaaffbbffbb5555666655556666
  | 2, 0 => 0x5000500fffafffaeca8eca8eca8eca800001313000013131313000013130000ccc8ccc8fffafffa11111111131313135f5a5f5a5f5a5f5affe8ffe8ffe8ffe8
  | 2, 1 => 0xf000f003f003ffff0eee0fff0eee0ff00ff33ff00ff33fff0fff0ffc0ffc0000f000f000f000f0505050507070707005f005f005f005fffff000000000f0f
  | 2, 2 => 0xffffffffa0a08080aaa0aaa0aaa0aaa0a8a8a8a8a8a8a8a8fcfcfcfccccccccc00550055005f005fffffffffa8a8a8a8ff11ff11ff11ff11ffe0ffe0ffe0ffe0
  | 2, 3 => 0xffffffff000033330000333300000000fffafff0fffafff0fff0fff0fff0ccc0ffff0505ffff05055f5f5f5f00000000ccccccccffffffff000f000f000c000c
  | 2, 4 => 0xffff0000ffff1111ffffffff0000f0f0aaaabbbb00003333fcfca8a8fcfca8a8cfcfcfcfcfcfcfcfddddddddddddddddafaf0f0fafaf0f0fff50ff50ff50ff50
  | 2, 5 => 0xffff0000aaaacccfcccfcccfcccffffafffaffeaffeaffaaff00ffaaff00fffafffafff0fff0ffffa8a8ffffa8a8ffffcfcfccccccccffff0f0f00000000
  | 2, 6 => 0xfffffff0fffffff0fff00000fff00000fff0ffc0fff0ffc0000000005f5f5f5fffff0000ffff55550000000033332222ffffffff000f000f000f000f00000000
  | 2, 7 => 0xffaaffaa0f0a0f0aff00fff0ff00fff0aaaabbbbaaaabbbbff11ff33ff11ff33ff00ff00ff30ff300005000f0005000f00000000ffffffaaf0f0f0f0a0a0a0a0
  | 2, 8 => 0xfff0ff00fff0ff00aaaaaaaabbbbbbbb0000000022222222fff0fff0ff00ff00fffffffffafafafafffaff00fffaff00ffffffffe0e0e0e0fefefcfcfefefcfc
  | 2, 9 => 0xeeee0000eeee000000af00af00af00afff00ffaaff00ffaa0000555500005555afafafafafafafaf0a0a0a0a0a0a0a0a0101333301013333afafafaf0f0f0f0f
  | 2, 10 => 0xffffaaaaffeeccccffeecccca0a0a0a0ffffffffffffffffcfcfcfcf0f0f0f0f0c0c0c0cffffffff0f0f0f0f0f0f0f0f00000000ffff0f0fcccc0c0c
  | 2, 11 => 0xff00ff00ff33ff33ffffcccceeeecccc5550555055505550cececececececece00ff00ff005500550000000013131313ffaaffaaffa0ffa0ffaaffa0ffaaffa0
  | 2, 12 => 0xffff0000fffff0f00000000032323232ffff0000fffa000000005f5f00005f5ffffaffaafffaffaa1111131311111313050505050f0f0f0ffffffffffffffcfc
  | 2, 13 => 0xf0f0f0f0fafafafa00000000f0f0f0f0ffaaffaafffafffafff0fff0fff0ffc0ccccffffccccffffaaaafafaaaaafafa0000aaaa0000aaaafffafffaff00ff00
  | 2, 14 => 0xff00ff00ffaaffaaffffccccfffffcfcffffffff0f0f0c0cffff0f0fffff0000a0f5a0f5a0f5a0f500f500f500f500f5fcfc0000fcfc0000ff03ff03ff03ff03
  | 2, 15 => 0x3332333233323332cccccccceeeeeeeeffaaffaaffa8ffa80000000003030303f0f0f3f300000000ff00ff00fffafffa05050f0f05050f0f05050505ffffffff
  | 3, 0 => 0xa0a0ffffa0a0fffffff0fff0fff3fff3ffffffffffeeffeeffaafffaffaafffaffaaffaaff00ff00fffffafa00000000fff0fff0ff50ff50000f000f005f005f
  | 3, 1 => 0xffffffff555555555555555544444444ffff0000ffff0055ffff5555ffff5555ffffccccffffddddfff0ffa0fff0ffa00000555500007777ffa8ffa8ffa8ffa8
  | 3, 2 => 0x55555f5f00000f0f00000f0fffffffffccccfcfcff00ff00ff03ff03ffa0cc80ffa0cc80ffffcfcf0000000000000055000000550f5f0f5f0f5f0f5f
  | 3, 3 => 0x5555444455554444cccdcccdcccdcccd0f0f0f0f0e0e0e0efefe0000fefe00000000575700005757fffffffffff0fff0fff0fff0000000000000111100003333
  | 3, 4 => 0xffffffff000f0000f0f0f0f0f3f3f3f30000000030303030ffffccccfafac8c8000f333f000f333faaaaaaa0aaaaaaa04c4c4c4c4c4c4c4cffffddddffffdddd
  | 3, 5 => 0xffffaaaa88888888ffffffffcfcfcccca0a0b3b3a0a0b3b3f5f5f5f5f5f5f5f500550044005500440000fafa0000fafa5050505070707070fff0fff055505550
  | 3, 6 => 0xaaa8aaa8aaa8aaa80005005500050055ffffaaaaffffa8a8cf8acf8acf8acf8aff50ff00ff50ff00f0f0f1f1f0f0f1f100000000000033330000555555555555
  | 3, 7 => 0xffffffff00003030ff00ff22ff00ff22ffffffff050555551111333311113333ffffffffcdcdcdcdccccccccddddddddf0f50055f0f50055ff00fffaff00fffa
  | 3, 8 => 0xafafafaf8f8f8f8f00000000ffffeeeeffaaffaaff0aff0afffffffffffafffaff00ff00ff33ff00e8e8e8e8e8e8e8e8f0faf0faf0faf0faffffeeeeeeeeeeee
  | 3, 9 => 0xf0f0f3f3f0f0f0f0fff0fff0ffe0ffe00f0f0f0f3f3f3f3f00ff00ff000f000f000000000f0f0f0fccccccccccc8ccc8ffa0ffa0ff00ff00ccccccccfefefefe
  | 3, 10 => 0x55005500000000ffffffff0f0f0000ff00ff33ff33ff3300ff000f00ff000f000a000a000a000af0fff0fff0f0f0f0ff00ff00ff00ff33fff0fffafff0fffa
  | 3, 11 => 0xffaaffaa00000000ffffcccc0f0f0c0c000f000f333f333fccccffffcccceeeeff00ff11ff00ff11fff0fff0ffa0ffa00303030333333333ffffffff00550055
  | 3, 12 => 0xfefefefeffaa0f0affaa0f0afff0fff0fffafffafcfcececfcfcecec0f0f0e0e0f0f0e0ef0fff0ff000f000fff00ff00fff0fff0aaaf000faaaf000f
  | 3, 13 => 0xffff0101ffff0101ff00ff00ff11ff110000ffff0000eeee0000555533337777f0f0f0f0f0f0e0e0ccccccccfcfcfcfcffff0000ffff0505ffffffff00050005
  | 3, 14 => 0xf003f000f003f00003333333333330057005700570057ccddccddccddccdd55555555777777775555555500000000fffffffafffffffa0000111133333333
  | 3, 15 => 0xf0e0f0e0f0e0f0e00505555505055555ffffaaaaffffa0a0aaffaaaaaaffaaaaffffffffeeeeececffff0000fffffcfcaafaaafaaafaaafa00ff005500ff0055
  | 4, 0 => 0xffffffff0000fcfcffffeeeeffff000050505050505050500000000f0000000ffff5fff5fff5fff500000000ffff0f0fff01ff01ff01ff01ff11ff11ff33ff33
  | 4, 1 => 0xffff0000fafa0f0f0f0f1f1f1f1f50500000505000000000000000000f0f0050005000500050ccccfcfcccccfcfcffabffabffabffabffffffffffff5555
  | 4, 2 => 0x111100001111ffffffffaaaaa0a0c8c8fafac8c8fafaaaff0055aaff0055ccccccccffffccccffff0f0fffff0f0f0f0f0c0c0f0f0c0c5f5f5f5f4c4c4c4c
  | 4, 3 => 0x5f5f00005f5f0000ffa0ffa0ff80ff80ffd0ffd0ffd0ffd0cccfcccccccfccccf0f0f5f5f0f0f5f5000e000e000e000e5555777755557777cccceeeecccceeee
  | 4, 4 => 0xddd0ddd0ddd0ddd00054005400540054ffafffafffafffaf0f0f0a0a0f0f0a0afff0fff3fff0fff3a0afa0afa0afa0affffe0000fffe0000001f001f001f001f
  | 4, 5 => 0xfffffffcfffffffcfefefefeeeeeeeeeff8aff8aff8aff8afffffffffffcfffcfff1fff1fff1fff1555f555f555f555fffffffffa0a00000ff03ff03ff33ff33
  | 4, 6 => 0xf0f00000f0f0000ffffffffffffaaaa0000ffff0000ccccf0f0f0f0f5f5f5f5f5f5f5f500000000fffff0f0fcfcf0f0ffffffaaffaaffaa0101010101010101
  | 4, 7 => 0xabababababababab0011001100110011fcfcfcfc000000000000f0f00000f0f0ffff0000ffff3333ddddccccddddcccc00000000111111110000222200002222
  | 4, 8 => 0xffffffffffffa0a00f0f3f3f0f0f3f3f00000000ffffccccf5f5f5f5f0f0f0f0fffff0f0f0f0f0f0fff0aaa0fff0aaa0fffafffaaaaaaaaafffefffefffefffe
  | 4, 9 => 0x5050505ffff0055ffff00555555555550505050fffff0a0fffff0a000000000fff0fff00505050555555555fffcfffcccccccccffaaffaaf0a0f0a0
  | 4, 10 => 0xfffcfffcfffcfffc0000fcfc0000fcfcfffffafafffffafa0000fff00000fff0fffff0f0ffffc0c0ffeeffeeffeeffee8a8a8a8a8a8a8a8affffffffffffffaa
  | 4, 11 => 0x5555ffff0a0affff0a0acfcfcfcfcccccccc5555000055550000dddddddd00000000ffffffff50505050f0f0f3f3f0f0f3f3f0f0fafaf0f0fafa
  | 4, 12 => 0xe0e0e0e0e0e0e0effffaaa0ffffaaa0f1f1f1f1f1f1f1f1f0f0f0f05050505000000000aaaaaaaa00000000eeeeeeeedcdcdcdcdcdcdcdcfffffefefffffefe
  | 4, 13 => 0x33330000aaaaaaaafafafafaffffffff111111115454545454545454ffffcfcfffffcfcf00000000ffaaffaaaaaaaaaa0a0a0a0affffffffffffeeee
  | 4, 14 => 0xfffffffffffffafa00000000000f000f0003000300030003ffecffecffecffecfffffffffffffff0fffffffffefefefea0a0a0a080808080fffaf0f0fffaf0f0
  | 4, 15 => 0xfffff0f0ccccc0c0ffffffff03030303fffffafafafafafacdcdcdcdcdcdcdcda0a00000a0a000000000303000003030000f0000000f0000afafaaaaafafaaaa
  | 5, 0 => 0xfffffff0fff0fff0fffffcfcfcfcfcfcd0d0d0d0d0d0d0d000000000fcfcfcfcf0f0f0f0f0f0c0c00055000000550000ffffffa0ffffffa0fffffffffcfccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2809020c070100630140400cc02004003
  | 4, 0, 0 => 0xa80c050294044210a01440440f018274098020941440281103c0640142408c144088210301440801f0301440141e03c0640141d07014406c0206819401c040601740581503014404c110301240441003c0e40140d0300b4
  | 4, 0, 1 => 0x143d0fc1440a83e0301440143d0303c4014020ec1440e80203c394014380dc1440d80203c1940140f0100640140c0503540d004060334008000100e404c110c8314044020c02f40b8020b4144014110182c4014110602b4
  | 4, 0, 2 => 0x78020c01441404f138334014110604d40444c01c2f4008300100e40d01e03c18412c02128194124240301440140212039411c2103014401404060464044451101440143d030144044430301440442a050424104400302f4
  | 4, 0, 3 => 0x145f03c06417802174144170021281940280903c5b4168110305941600203c5740f456030334154020c0144014111502b40145303014404407018334014520603340442a03c0e40a8040301440e8020b4144008510c0174
  | 4, 0, 4 => 0x1042403014408002128144014111a0594160400305741601f03014404467198144024021940f40141103c6440442a0b4144160021281440446303c0640280903c6240141103c614130070100e40281103c604
  | 5, 0, 0 => 0x18c04030180cd4020c004064175014111300f0e5405044210504250444003c0703946a0080c0646f50146e1b414109411008191b042500856030331ad46a0085103c1751a81e0080f05146a0440c05069501411060170b14050440f030065014111300f0394110a83f064335
  | 5, 0, 1 => 0x1b84c1580c0cd4131dc400303151a8111300c1d9413044400c4425014111d4331d14051cc040603350140c060331c94051b871030145028090080f0394261b8401981450d01103c1805d4051c00203c0e50144c1440c0514051300c0506b51601f030190cd4111306303c0e5
  | 5, 0, 2 => 0x160020301420940a044022040e504c6e1000c0c54050e0800643351a8111fc2d0514050907e06433504c110840c05146a0447d0504251a8401440c0cd405024400301450140f0101805d4110a80c0643351f06e1000c1ed4051b80c0507a501479030141ad4580080f064785
  | 5, 0, 3 => 0x16002030192294111304e0502752245c0080f0654050448806033501487030141ad4051b824050425014022181405d405024020382c501411214180cd426014040603351a8112100c05146a1540203c1450146e1003c1094110082d0508350240203c0e09d41b00837064335
  | 5, 0, 4 => 0x143d070190cd4340240203c0e5014960081a0514110089506494501402070140a54110a80f0641751a8400303c0a54930900c0643350143d1000c0514050444e05092501411138910cd46a2408f2383350140203c390a54050088d030145014110080f23148b04440030145
  | 5, 0, 5 => 0x2801123c4e0cd4051b8750cc4250149f1000c05149e0080c064335044022740c0514490081c064335270021cc190cd4410080f0649b508002128190cd405160020701452681d030190cd499044020644d501490200180cd4052600203c3950146e0f40c0514971b840030145
  | 5, 0, 6 => 0x1a811100230514a90440203c0e50143a030180cd4a80080c02c335044840301929d4130440c0c4a651a8110840c0f14051304e0101450440c060332954051b8a403014528c020680c0654050f40c0503350440c2883309d411030190cca15014180cc420a54110840c050275
  | 5, 0, 7 => 0x2b811030180cd4112b40c064335014112b00f05146e23c5603033504402064332ad405044240303c50144003c0e0a546a0240203c0e51a8111140c051405030180ccaa51a81e0088106546a030750cc2950141123c1c0514111300f01c0e50146e0084a0514070100c060335
  | 5, 0, 8 => 0x44020b4070514052d00c060335044020b43005146e0900c050275014b3030190cd46a2c8021cc1451a8110088103946e100b1030145014111000f2314050440c050b05044020b4440514051784003014510424030190cd46a0440f0307551a8af1000c0514110086503c0e5
  | 5, 0, 9 => 0x146e23cbb0cd411030180ccba527002030142e54051303d030145044b80840c05146a044710301450080f01c0e0a54491b8400301450146e2dc0c0514a004440030145014b60900c0514050442a030145044022d4192094050444c0507450140203c3b0394051b8020703c5
  | 5, 0, 10 => 0x149f1300c05141130430030145130070101905d4c0044020c0145014112fc0c0514050440f0386050e8020301429d4050f8180cc4250440203c0723140c060330a42750146e2f80c05146a240022f41451a8111fc0c0514052f00c064335170110082d0654050445d060335
  | 5, 0, 11 => 0x1411030182514051b8141086950146e0081c0514052c80c060b95014c5030180cd4050444e1d494505815030190cd40a0780203c195014900088605146e008560cc425014022180c0f14111000c0f0835014113100f0394051b80203c39530c02030191b146a008c2064335
  | 5, 0, 12 => 0x446303018251405090230643350d802030190cd4220840c0643350d06e1000c05142007c0c0643350144c0100e0cd46a0f8400301450144c03c0e0a54110082d198145000050f40c051090044020c0145014c7030190cd4c60080c0648250146e130141094050741c064335
  | 5, 0, 13 => 0x143d030192514a80080c0643350146e1000f0394051b81f030145270020301926d4a30740c06433516811030c90cd40a0440203c3950440c1d43320d4050900c0dc14504c111000c3214050444c03c8c509802094190cd46a1300c0502950e802030390cd4110080f01c2f5
  | 5, 0, 14 => 0x141103c193394050f48f0301450a80c064330a5405100141086b5014022180c0514cd160400301451a8ca0082d0514c004440110145014110080e0b14200080c0508251240208c193314050082d0502951a8771000c051405044190cccb51a8ca1f40c0514050444c0642b5
  | 5, 0, 15 => 0x14200081c0514050080f23029504440254190cd4050f80c34c33534802030190cd4053442403014501411008191354051b8400701451240203019341405044ac0303c5014110301933d405044020e42c50d04c010190cd4200080c0648a5044070603305d43e030180cc275
  | 5, 1, 0 => 0x146e0081436146a35c150301450141103c0e2994a31b8400301451b8790301409d40504468244335140d623c4e0cd4050e037064335168111000c051411008300649b50146e030142494051b80c2443351b80203c070394112100c064d55028111000f039405044d402c335
  | 5, 1, 1 => 0x14040603310946a0440203c395014db1000c051405100860301450141123c0f231405044400382c5044630fc180cd4050085103c0e5014113680f23141101c0c060945014110082b3654050080f0386b50141103c1826d46a1303e030145014020ec190cd4581000c064785
  | 5, 1, 2 => 0x14110301437d4050440f0183350141110019135405044de0642b5014b61000c02d4051b84c03c0e50a83e030190cd40a0440203c145044020000e0cd405044dd07014501411030120cd440030141ac27504440030313714050f40f0301451a8551000c051405030142986b5
  | 5, 1, 3 => 0x14110301938d41110c0c0643351a8111f42d05145e0080c0c433501411138333894050784c03c0e50141d0300b0cd4110a8190cc425008072180c05146a10004030145104400301926d4e11b84003014501447030180cd411008070382c501402380190cd45035840030145
  | 5, 1, 4 => 0x146e3980c05146e0080c0cce55014111304e1d5405044380301450446303c1805d4051000c0646f50080f01c04039402144300303350440201c191354110080f038a55014111304e0f140a0444c03c0e504445110190cd405130040644650140208c143314051b8e4030145
  | 5, 1, 5 => 0x146e030752514051b8020642b50144c2180c0514340784c03c195014111300e0b14050440f0389250146e030eb0cd4ea0442103014512424030190cd4050444c3a41450146e0080f2314050444c3a00e53280239c0c065404030180cc275014580900c0514051b840174145
  | 5, 1, 6 => 0x1a81119c0c05146a0447d0303c501411130191354050780203c8c5014111140c0514051b88f03c0e5028090080f0654051b8da03c0e51a811030910cd405044c403c8c51f0110082d0c54ed0080c0643351a811030143b140503018250295014111300f01947c0447d030315
  | 5, 1, 7 => 0x444c18c4e0514050440c0c459504402030143c946a100141082951a84c0100c051405030f10cc6b50146e100e83c14051b88f0701450080f0382909d4c6044020b419504402254333654113bc5d064335028110080f2314cd08040030145014020dc143414053b80c064335
  | 5, 1, 8 => 0x14022180e0cd405044022302c50e8020b4190cd41e00830064335044f60301429d46a0e840030145014113d40c05140a0448f03c0e50146e1b40c05140a044da03c0e516002030570cd4050080e0b029501402030193d14000141103c064014111304e1d946a0440c050f35
  | 5, 1, 9 => 0x1a8113e40c05140504402134d950146e05042299426044070603350148f2180c0514050448f0382c5014113680e0b14050780f060335044210301420d4050080c064f850144c148190cd405008191342953dc02030191bd4340780203cd950a804030190cd4020c00c050295
  | 5, 1, 10 => 0x14058030180cd4130440c0c4fc51f0ca0082d06546a044401741450141103c183ed46a030142982950141d1cc190cd40a0440c18033501411060941094050448f0644d501411368191354a9044020382c51a80203c0e0a541100881064fa51b8021580c25147c044020b4145
  | 5, 1, 11 => 0x14022181410940523c0c0646f50141103c194054050450003c0e5008ff0303320d4050080c1bcd9512402030143314050444e03c75501411030060cd4a9044020644d5014af030180cd405138750cc295014112dc193f9405044fd064335014ac030140a54090080f01c0e5
  | 5, 1, 12 => 0x2a411030180cd4341b80203c0e51b8020701409d4051b84c0303c50140203c8c4114050440f0181750140f060170a54050440f0380650146e030333894051b8020382c5014110081c0f14130444c030315044240301409d4051b8401f81450440c065030cd4050440203d025
  | 5, 1, 13 => 0x4421030660514630f80c060335014112b01410940500886050f050141113c4e0cd405078020644d50141103c0e419405008370648a50146e1303f0514ca008b506433517002030191e14051b84c0307550141e0080e0b14050080f0390550146e008191354931b840030145
  | 5, 1, 14 => 0x1a811100b5051405044020510a50141103c0e42545013c0c06433542002030190cd405100510301450140203c8603945c0080c0648250141e030180cd4050441f0301450440c0643341d4580084a0643350e802030193e9405044180cc4250d01e008190b1405044020384d5
  | 5, 1, 15 => 0x141103c0e42d4050444c2b0145
  | 6, 0, 0 => 0x1a8114400c05033601411030190cd0f6014090080c0649460448f030180cc2761a802010190cc4260143e030190cd0b60146e4380c06433601411100730501960450d030190cc27604402030d5364dc61a8110a80c064336000050444c03c0e50440203044050a760983a0080f064336000050100c0603351a8114300c050336
  | 6, 0, 1 => 0x1411030660603360141123c0c0511561a81123c0c1d83362a41100819250426014901008006494600804030190cc8360141e030190cd096014024500c0cc6b6014111300c0643c60d0110080f0ccd960146e1303f06433601411030190cd136044021580f03014644811008190cc4261a811008330f042604511030190cc276
  | 6, 0, 2 => 0x1041123c4e0643360146e4700c0643360151b1300c064336224580080c0ccd960141e0080c250d960440203033468d960440c464190cca66044f6030190cc2761a811030190cd18604402030330f083601411100b505019645c6e0080c06433601411030180cd166014020300e250296014113740c0643360d0110080f038196
  | 6, 0, 3 => 0x141123d23064946014111300c4881960448f03019354dc6014090080c0bc3361a8110081948433624c111000c0501961a89023c80064336014114804e0649460146e030141d4336044021380f05027647c02030190cd1e60006a0444c030145268110080c250d963342023c0c0643361a8114740c0643361a8ca23c0c064336
  | 6, 0, 4 => 0x4a802030190cc2760140203c0403819601411008191342c6014111300c1d41961a840030140cc2964a411008190cc4264a011008333644261a9270080c0643360448f064331d0276014551000c0643364980203c190cc29601440064941082960144c0100c0649460140203019494336014a42180c0643360141123d24064336
  | 6, 0, 5 => 0x1402030192512f63345e0080c064336014770080c0ccc860146e23c0c4b83361a81106433108a66014110080c2508c61a8114b40c0643360448f13807064336130630f80c0643360986a0440203c146014110084e0502c61a8111002103014601411008333204260146e4b0190cc4260d01123c0f064336014114ac0c064946
  | 6, 0, 6 => 0x14960740c064336014b61000c064cc62a402030190cc2961b80203c0706417600005044020b41452681123c0c06494628cb60080c064336014112dc190cc92604402030190cd3263dc11008190cc42604463030190cca66014110300e0cd0960141e23c0c0649464c411030190cd306014111303f0501961a88f06433108296
  | 6, 0, 7 => 0xd06e0080c050336015374d80c0ccd961a8111000c200146014112b0190cc426014114d40c0649461b802030190cd34613007030190cc29601447030190cca6604d330080c064d561a8111000f030146044f6030190ccd560143a1000c06494623c0c064330a48360140203c173642960440c0643329883601411130190cc426
  | 6, 0, 8 => 0x448f138140cc2760453b030190cc836044210306606433601411030190cd3a61a83a23c0c0643360141100814330426000110a80c06433504440030190cd39600886030190cc2760141110024030146170110080c064a76140051b8400301460144e0643342c2960146e0080c0ccc861a81123d3806433610411100190cc426
  | 6, 0, 9 => 0x144c0f80f064176504110080c0649461a811030192510b63dc6e0080c0643360141123d4002c33601424030190cc6b6014111cc190cca66014114fc0c064336014114f80c0ccd961a8110082d03014601411100943644260146e030190cc6960144c138190cc2960146e0080c0513d60146e044400303c6014114f00c02c336
  | 6, 0, 10 => 0x1411009480ccd96014111300f0644661a81151c0c0649460141123c0c0389461a8115100c0503360440c0643342427604402030195194561a8111300c0649461a811474730643360141151019250426014111e4190cc42650c050440c0603360140203c19454296015420100c0649460146e1000c050a660146e0081a064176
  | 6, 0, 11 => 0x1a8110088e0309460444c18c190cc426014110094b3654a61a8110840c050336000050080f0382950146e4d4190cc4260446323c0c0ccd964481123c4e0643361b8411000c06433601402030190cd496014901b84003014604c110080c0ccc861a8111000c0501760444001c190cc4260141103c1905ca660146e04424030146
  | 6, 0, 12 => 0x1411030190cd4e609811008810643360141d030190cccc6014021380f0101460444c01c0c0ccd961a94d030190cc296014c50080c06494604402110190ccfa60146e3741c0643361a811008b5064336014021cc190cc6b60146d064331082960444003c1905c276140581000c0ccd962a4110080c0ccd9626802030190cd4c6
  | 6, 0, 13 => 0x14111312306433654811100190cd5161b84001c0c064336014021440f0641760141e0080f0501960146e0080f03833601411030140646960140203c1905c6b609811008e70ccd9654011008190cc4260146e1000c0514f6014af1000c0ccd964cc02030190cc2760444c2c40c0643361a8111308f0301460d00203019250296
  | 6, 0, 14 => 0x4402064331095760141155840030146000050440203c8c504c6e0085d0643360440203019554946014110900c050336014090080e0cc4261b84c18c0c06433655011008190cd536014111000c060946044da030192502761a8770080c0503360141123c730ccd963003a0080c064336014111001905c2c60146e1000c050b96
  | 6, 0, 15 => 0x141123c0f05cd96104111000c0501960141e030190cd0b604c110081929c42609811009380649462a41123c0c064336014b61b84003014601559030190cc296334580080c0503360141107c0c0643361a8110312e0cd0b6014b2008730ccd96014113680f05cd963001100844050336014115600c0ccd960146e1000c0fc146
  | 6, 1, 0 => 0x444c0fc190cc2760141e1300c0643360983a0080c064946014111cc190cd3a60146e030140cca661a82e0080c05033601421030190cc29626811030190cd0b60155e008190cc426014111300c0655d60146e0080c57033601402050331086b60440c0643356c2760149010088064336044020300e0cd5a60146e0080b0cc426
  | 6, 1, 1 => 0x141158c190cc4260146e030193f8336498111000c064336014110080c0cd6260146e0080f064fb60981123ce70643360141123c0c0c49461f0110080c064826014111b43336442601411008333656160440f030180cc27601411030313f0336580200080c064336268111300c0643361a8111000c0503160141157c190cc426
  | 6, 1, 2 => 0x141123c0f065156015670080f06433601411008144544260444001c0c0501962c8410080c0649b6014110080f0500e60146e0440c1d43360440203066050a7604402030190cd6661b802030190cd576015651300c06433600005044020642b5014110fc190cc926014111300c0611660149058cbd06433601440030190cd646
  | 6, 1, 3 => 0x5044da03c0e51a8ca008190cc42601402030195a9696014111300c1d81960146e23c0f0301460444c18c0c0501961f0110080c064fa60146e21c0c0643360146e1300f064176014115a00c0ccd9601411030180cc2c604c11030193550b6014b223c7306433601411030180cc2960442a23c0c0643360140207037064336
  | 6, 1, 4 => 0x1f0020301929c2960146e0081c050336014115b40c06433604402064d5108dc6014110300e0cd0b6000050448f03c0e5384b60080c0643360146e5b00c0643361a8021440f0303361a81157c0c064946140050440203c0e604c111300c064d560148f0316b0cc6b60140c0649457429633420008190cc42604c110085d050196
  | 6, 1, 5 => 0x146e0740c050336270110080c050336014111c40c0ccd96014401440c0643361a8af0080c0649460981123d1406433632802030190cc836014111300c0383360146e58c0c06433601411030180cc9464980203019250296014111600c06033609811100660ccd9604402030190cca56014020100c250d96044025bc190cd6e6
  | 6, 1, 6 => 0x1574100190cc4261000c064940a427601411030190cd736014961b8400301460140203c1911829601411030190cd7260149623d710643361a87d030190cc296008300100c06433601490130040643360455f06433108836014115c00c064946014110080f0507460145e0080c06494624002200190cc8360144003c04064176
  | 6, 1, 7 => 0x440201c1905c2c6014550080f050196008190cc420a4836028110080f03833601411008192517960444c030190cd7861b80203019354dc628c6e0081c064336268110081925042604577030333642761a8020b4190cc296015760080c0643361a81123c5d0643365d411008190cc426014401380c0502960141e00819250426
  | 6, 1, 8 => 0x1a8115f40c06433610411030190cca660d06e0080f06433604402110190cd7c601411008190cd0a601411030312443360141103094574d964a0110080c0649461a8471000c0643361a8111000c0503c60780203c190cc2760148f0100c0649460440c064331a427600807030333642960097b030190cc6b60457a030190cc276
  | 6, 1, 9 => 0x280110080c0649465d46e0080c06433601411030190cd806168110080c05033628c020303706433601411030190ccec60152003019250296000050440203c2f5014020301429c2961a83a008190cc4260141158c0c050196014111000c0cd7f6014b20080c0646f60141e1300f0641761a8110080c5f8336000051b840050425
  | 6, 1, 10 => 0x1411030190cc92601411030310cd0b63289c0080c064336614110840c06433601584030190cc2960140f0100c0603361a8ca0080c050a760141e008190cc2c61a811008141094a61a81160c0c064946608111300c0643360148f030943642961a81110073064336014116040c0649461a811030190cd096044ac030190cc276
  | 6, 1, 11 => 0x14110080e25042604440030943642761058c0080c0643360146e23d14030336014110080f118d9601411130190cc6960158b0080c0643361a8116280c06433601402030190cd8960e802030190cc83601588030190cc2960146e0e00c064336014020303361cd96014116180c0643361405823c4e0643361303e01c0c064336
  | 6, 1, 12 => 0x1b928008190cc426168110080c02c9460146e1000c050cc61f0111000c064d5604407030190cca660147723c0c064336044580840c0643362a51b0080c0643361a8111000f0641760146e0088603014601411138190cd5d6028090080c03833628c6e0080c050336014111300c0c433601402070860643360141123c140cc746
  | 6, 1, 13 => 0x1440030190f02963a86a0444003014601411130ac06433601415030190cd91616002030190cc7860440203c0e0cc27601411130190cd90663c110080c0658e60b802030190cca760158d1000c064336014b20440c06033604479030190cc2761246e0080c064946014af23c4e0643361a811100b50643360144c0f84e064336
  | 6, 1, 14 => 0x146e0080c03894665402030190cc2961041123c0c0ccd961a8113680c0649461a8b223c0c064b961a811100140cc426014111300f0381761a81123c0c02c3361a8111300f0301460440203c1905ca56014116500c0643360146e64c0c0643361b935030190cc2766486e008190cc4260141123c4e0511561f01123c0c064a76
  | 6, 1, 15 => 0x2802030190cc2960080f01c04064176044021740706494604463030190cc92601440031220642961a8900088e030336014110080e0cc2c604402030190cd976014090080c0643361a8b20080c02c3360141119c0c064336014200080c050cc601402030193314c61a802200190cd966014114800c250d960006a1000c050295
  | 6, 2, 0 => 0x448f01c0c0ccd960146e4f80c0643360148f030192506b60146e10019250426668116644e0643360448f0643310883601402030310cd986014b61e40c064cc614058100190cc4262a411008190cc426014111008e03014604586030190cc8360141123c680643361a81123c2d064336014022180c05033604440030140cc836
  | 6, 2, 1 => 0x14af100190cc426014114804e064336015a00080c0659f659c02030333642760143e1000c0ccd961a8550080c050336014110319e0cc9261a811008190cd9d61a8114300c0649460444c01c190cc4260148f6704e064336024020300e0cc2760141e0080c0ccd9601440030192e54c60440c064fe0cc27601402030190cd9b6
  | 6, 2, 2 => 0x15670080c06494601411030190ccf360146e0080c0519f60146e0081952d4a60146e1000c0dc1461b86323c0c06433604402030191b0dc6014110089468442601411008193ec2c60141123c0c050a7601411130e80641760444c03c1905c2760080c050331ac27604402030310ccdc6014110083125042601404030190cd0b6
  | 6, 2, 3 => 0x14b60080c02c3361b84c01c0c064336014110080c0cc8c60146e0080f05042604402698190cda561a8114b0190cc4260141103c1905c926015a40080c0643360140c0ccd942c2961a8110080c1ec94601411030190cda362245c0080c0643360442a03c0c064336014b600823064cc62a46e0080c064336014111300c065a26
  | 6, 2, 4 => 0x986e008e7064336044580080c050a760146e0080c0c4946280110084e03033601411008190cc4d60140203019251aa6044020301445427604440030190cca561a811008190cda96014116a00c064946014111300c06094669c11030190cd0b601402030390cc2960144c03033364296014025ac331086b6014111301905c2c6
  | 6, 2, 5 => 0x1402030190cdad60141123c880649460146e3680f0641760146e5600c0643360140c1d4190cc296014116b00c0655d60140203c0403833601490008040ccd961a84003019250296014110f80c060336098051b84003014604440031190cc8360006a044210301450146e030190cdab60452c030190cc83633411008b5064336
  | 6, 2, 6 => 0x51b80203c0e5014980080c0e4336014090080f064176014116cc0c0649460146e009b206433616002030190cdb1614002030190cdb066bc110080c064336028113680c0643360d0090080c038336140d60080c0503360146e23c0f064176014090080f0381966b811008190cc4261a8110080c0ccc86328410080c064336
  | 6, 2, 7 => 0x1a80203c0c0502963846e0080c0503360140201019250426014116d0190cc42600005044240301450444c01c0c0501960146e1b4190cc4260146e008190cd616014116204e0301460149000880250d96028110080c0389460281123c0c064336014114f00c0643360440203033365786140581000c0501961a8ca0080c0c4336
  | 6, 2, 8 => 0x14110081c0301460141e0080f05cd96015b8030190cdaa6014090083706433601402030144f46b609811008e70501960146e23c140cc4260141103c0c1d419601411084190cc4261a8020100c050336014111300c065b76014af1000c0501960d06e0080c06494610402030190cc9b601411030190cdb661a9b50080c064336
  | 6, 2, 9 => 0x4c11008190cd616014900083706494601547030190cc6b60144c1440c0643360144c030190cc6b6334113d80c06433601402250d910829601411100ac030146608110080c0ccd96014116e40c0643360448f13819250276000051b80c050a650140c0643342c6b60144c1cc040643360144c030190cc726014110540c060336
  | 6, 2, 10 => 0x14d11b840030146008070643310829601477008190cc4260141100819484946014110080f0388c60146e0444c0301460986e100660643361a8111000c0514f60149023c800649461a8115100c0649460146e5640c0643360146e009140cc426300050440203c1460144c03c0406417604577064331082761a8110080c6e8336
  | 6, 2, 11 => 0x6f4110080c064336240a00080c064336014b7030190cc296014111b414064426014111000c0cdbc60456801c0c0ccd96014110080f05c8c6014b41000c06433601411064945744261405c1000c0643361a8110840c0649466ec110080c064336014110080f0642b61a8111000c050b9601402030143306b60146e1c40c064336
  | 6, 2, 12 => 0x146e030190cc7a60146e4b00c05033601411704190cd0b6000051b8020701451a8b60444003014601479030190cc6b6000050780203c0e5014406700c0501960143a0080c250d96141c00080c06433601411030180cc4266fc6e0080c0643361f0110081929c426014113900c0643360080f064170a42760146e6f80c064336
  | 6, 2, 13 => 0x14111300c0cd7f61405e0080c06433604c110840c0643360146e04479030146045c3030190cc8360141123c190cc6961a8111f4190cc426014110080f039c261a88f030140cc296014113e40c064336014091000c064336000050440c06094510411008333644261a8b2008192e44260148f064941082961a8110080b0cc426
  | 6, 2, 14 => 0x1a8090080c038336014116e00c06433609805130040643360143e23c4e06433601411220190cd0b601402030190cc6f61f02e0080c064a762c802030192e4836014110900c064946014111004e0504260146e030192515d6044020300b0cc8360146e008e703014601411714190cc426710050440c06033601402064170b0296
  | 6, 2, 15 => 0x14964d4370643360d00203c040643360140208c190cc6b614058030190cca661a8110081971c336014112b00c05033601411130880643360141e1000c0ccd96334580080c06494609811100660501961a8111000c050836014111308506433600011008950643353001100844064946014400300e0cc29604402030190cdc66
  | 6, 3, 0 => 0x4c770080c064336014112dc0c0ccd961a8112100c0643360146e0085d05033601411030193f8926014b20080c26cd960140c06433574296044020b4190cc836014117240c0ccd960143a23c0c0649460000a0440203c0e50440201c33364426044631000c06033604402031c806433601402064941086b616002030190cc826
  | 6, 3, 1 => 0x1487030190cc6b604440030190ccba60146e090190cc42601402218190cc176334c60080c06433630011008190cdcd60141123c94364426014111000f0300e60440c0643373027601411474730649461f0111000c1ec19601411480192504260440219819251cb6014111300c7283360146e0080f064466014af030190cca66
  | 6, 3, 2 => 0x140273c190cc6b60141103c0c0655d60146e0081c02c33604c111000c0c419622c111000c06433604407030190cc92601411008173642c654811008333655160146e0080f050f0604c111000c354d9601411620190cc42601440030190cd2f6014111000c0cc8c61a8117380c0643360145e0080c064336014114ac5d0ccd96
  | 6, 3, 3 => 0x143d1000c0643360146e4800c06494601411138190cc92601411748190cd0b61f0af0080c0643362c89c0080c064b960143e100190cc4260146e0081c06494601490200190cd0b6014d70540c0ccd96014117440c0643360146e1e40c050cc6014022340c0643360154d03019250296014117400c06433601411008b5064946
  | 6, 3, 4 => 0x144c0f80c0ccd9601411008194542c61a8110082d050a76014113040c0643360141103033574d96014111000c0506b6014022f4190cd9660146e0740c06494601411030193f9d3601490008880ccd960146e008bb03033601411100190f04263dc02030192e54c60149013080064336014111000f3c01961405823c0c0ccd96
  | 6, 3, 5 => 0x14020303336564625c6e1000c0643360141123c1905c2c6014114340c064946014117540c0643361b88f01c0c064336014114b00c250d96498110080c0ccd960146e0080c0502c6014da03033364296014960081a06433601411030190cdd46014113681905c2c6014190cc421a429601402070190cc296014af23c0c0ccd96
  | 6, 3, 6 => 0x328020306606433609811198190cca6601411030180ccd5676011030190cdd76014580081c0643360000500886030145668113d80c064336000111000c0508350155e0080c0503367581100819250426000340780203c19500005044020382c50141123c0c06094602811008190cc4260144c064331082960141110122064426
  | 6, 3, 7 => 0xd040030190cc29601402031dc0643360080403019250276168110080c0649460143a030190cd0b60141176c0c0643360153e030333642960444c030190cca56014113d80c0649460149f1000c064336014117680c0ccd96044022740c064336014021cc040ccd961a8111008e030336014111303f0603360146e0080c0cdd96
  | 6, 3, 8 => 0x28c6e0080c064946334200080c0503360141113c0c0643360141123c192507460146e2900c064336014110ccd9108696130070100c0643360141103c180cc1760140203c0405cd96014110085d250d9604440031190649460146e434190cc4260143a1300c0643362a4020100c06433604421030190cc2761a811030190cddd6
  | 6, 3, 9 => 0x1a9374d80c0643361a8022d4190cc2960144c1380406433601411130333644260146e0080c050d061a811738b50643360143e1000c0501962a4110081905c2c601574008333644261a80203c1905c2963a81177c0c0649461a89000880050336014d70440c060336014114800c0ccd960080c250d90a4276015de0080c064336
  | 6, 3, 10 => 0x1a8114f80c0643360148f1440c0643360146e008e83c03360455f030140cc8360981123c660ccd960140203c0406515600005044020644d50983a1000c06433628c02030190cc296014110084e03c0e60440203c190cd346014114ac4e064336014da030190cc6b6045e10301925027601411030197803360141151c33364426
  | 6, 3, 11 => 0x14111004e050f0623c0c064940a42760144c03014064296014117880c0643360141123c1c064336000050080f0100e501411100280643360440203019118dc60141103c190cc696044631000c064946014111d4190cc4260141e23c4e0643360141123c5d0649461a802050331082960146e0084a064336014110300e180336
  | 6, 3, 12 => 0x1411030180cd0b61f0110080c0c4a760281e0080c064336014112b00f0643360141123c4e050946014471000c0649461a8111140c06433604c6e0080c064826014113100c038336014111380c050a660146e0080c0e433601411008190cde36014022180c0649461a81100819520336044400301925083628c580080c064336
  | 6, 3, 13 => 0x1a8f6030190cc2960080c064941ac2761a8af1000c0643360444c18c0c065166758110080c0ccd9649840030190cc2960141123dc106433604c1123c4e064d56045e5030190cc276014400100c0ccd96014116a00c064336014b41300c0643360141123de406433601411030192510961a83a0080c0503360143a00819250426
  | 6, 3, 14 => 0x141e100190cc4260455f031190cc836044020301429c27604c3a0080c064a761a81123c730643360141123c4e03833633405044400301460440203c0c05083604402030190cde760145e1000c06433601411798190cc426014116280c0649460141123c0c0cd7f601411008191182c61a8111f40c0c43361a8110080c0c4946
  | 6, 3, 15 => 0x14110a80c06433601411130190cc74614058008333644267a011030190cc926014112dc190cc4261a81123cb5064336044020b4070643360080c064330a4a560146e23c0c050cc60146e100e803014601411100190cd7960142e1000c0501961b824030190cc2760146e0080f038176015330080c0649460141113040138146
  | 6, 4, 0 => 0x1a802030190cded604402030190cdec6280111000c0643360146e009eb064336014af00833364426014b60900c0643360146e1000c0502960146e008370383360d06e0080c06433604402031ea0cc836014110100c060336015e90080c0643360444c18c0c06033628c1123c0c0643361a8110080c29c3c61a811008190cd616
  | 6, 4, 1 => 0x444c030190ccba6014111000e0cc4260448f030140cc8360146e2dc0c064336015ef0080c06433601411030190cd186014111300f0300e60141103c0c0609461a8117b80c06433601411174190cd0b601402030190cd056318110080c064a76014901700203c196014111303f064946140d60080c06494604c1110019354426
  | 6, 4, 2 => 0x141123c4e0c43361300c064330a427601411138140cd0b61a8020100c0649461246e1000c06433650c050440203c0e6014b600873064336168111000c02c336000050080c0646f5030190cd0b0a427604402030190cdf06014111305d064336014d7054190cc4260146e1000c0509460146e160400301462409c0080c064336
  | 6, 4, 3 => 0x146e0081905c2c6044b80840c0643365486e008190cd516014111300f06017630011008b506433604c6e1000c064d56000050444e1d4335014111304e050336015270080c0643360440203033364a56015f10f80c064336014110643357442601409008230643360140203c0406446600005044ac0301450146e23c19250426
  | 6, 4, 4 => 0x1a8110080c051f361a8111fc0c0643361a8114b00c050336008070100c0ccd96014110340c0643360141e1000c0501960146e1000c038336014110084e03c3c663c110080c7c8d9627002030190ccb96014114b01925042601544030190cc6b60140c06433248296014111300f3c019604caf0080f0301960144c0f40c064336
  | 6, 4, 5 => 0xe802030190cca7601411030190cdf560448f030190cca561a811008e70301466fc02030190cc6b60146e030190cd5d60146e0080f064d0604caf0080c0ccd96014112dc0c05019604c114ac5d064336015be030190cc6b6014111000c051f460146e0080c5ac9461b90d030190cc2760141160c3336442601411008f00cc746
  | 6, 4, 6 => 0x1a8110085d0503360d06e0080f0641760149f1300c064336014110301925069663c1123c0c065f2604402174190ccdc6300110083006433601411100310cc426014112fc0c0643361a88f0301925029602811008b503833601402144190cc426014110080c250c864986e0080c064336028110080f0381760440203019251346
  | 6, 4, 7 => 0x141e0081905c2c604caf23c0c06433601411074190cc4260001118c0c06033501411008e803c0e6014d70540c050196014111300c064946014111000c0500e61405c0080f0301960146e2c840030146014110303336492600819250420a4276015740080c06494601411368333644261a8110080f064466224580080f064336
  | 6, 4, 8 => 0x146e0081c064336140d60084e030336014110080f0382c67e802030190cc2760146e0085d06494601411030197e4a661405c0080c0ccd960146e1000c0c433601411030190cdf860146e030190cdf76098110080706494614002030190cdf660d06e008370643360141123c4e0cc3c60149000886064336014112b00c064946
  | 6, 4, 9 => 0x1a8111000c1981460141123c4e1d43360149623c8006433601411030197f0a660146e51c190cc4260444001c0c064946014022f40c064cc60146e130190cc4267ec110080c06433608002030190cdb16140113d80c064336014111000c050746014111000c4883c60146e4800c0643360140203c860301460146e06433108696
  | 6, 4, 10 => 0x14115080c064946014b423c0c0643361405c23c0c0643361f0110080c050a76014551000c050196044020b4660643360146e00814330426014110080e05c2c6028111000c038336044021cc190cc8362401100830064336014110080f0e41960141e030190cca66000050440f0601750444c18c0c0649460140203033230296
  | 6, 4, 11 => 0x14400ccd910829601411030193f89460141105019108696014110080f0308c6014115340c0ccd960146e4440c0cc3c62c8020301926c2761a8111f40c05033628c11008190cc426014111000c0503161a8b20080c050b960d06e1000c0643361b8020317e0cc27604d74008190cc4261a83e1000c0643360141123c0c0cdbc6
  | 6, 4, 12 => 0x141110019484336014110300e0cca6601402030333652f60141e3680c0ccd9601402030142506b61a84c030190cc296014110085d0ccd96014111304e065166014114ac0c0ccd9601490100370643361a80c0643342c296014111301406442604c1103019354a66014110080f0644d626802030190cc6b61a82e008b5064336
  | 6, 4, 13 => 0x14b20440203c0e601411008191341761f0ca0080c064a760143a1000c0ccd960141158c0c06494601490008190cdfe6015fd0080c0ccd9601411130b70643360446323c0c06033612402030190cc6b6014240303706433628c6e0080c0643360141e23c0c0ccd96014900440f0603360146e1000c0cc3c60146e0095c0cc426
  | 6, 4, 14 => 0x14020b4190cc296334200080c0649461a80203c040301461a8ca1f40c0643361303e030190cc2760448f030190ccba6014113680c0cc8c604c051b8400301460146e07c0c064336014020300e0cc6b6014118000c0ccc8601411131ff06433600807030190cdaa61a8051000c0502960444c01c0c0603361a8113d8190cc426
  | 6, 4, 15 => 0x440206433108a561a8110080c0e4336014022180c064336334581000c0643360146e1001503014630011100440643360080c0643359027601440030180cc29608002030190cc82604c1123c0c354d963680c064330a42761a89000880064946044f6030190cc8360148f030190cd2f60141123c0c0cc8c60444c01c190cc176
  | 6, 5, 0 => 0x4440198190cdcb6224580080c06494600807010190cc42601411030310cca660146e0080f05017663c11008197c84260146e044400504260141180c0c0655d601411064331097261a80206494108296014026700c0649460080c064330a60260455f03019250836014111000c678336014118040c06433601440064331086b6
  | 6, 5, 1 => 0x441d030190cc2761a83a0080c064946015330080c064336014026b0198142964a0110081925042601411100b5064336014114404e0503360146e1000c0504261b802030190cca5604caf008190cc4260080f0101905c276014111000f038196028110080c0503360d002030333642960146e008b505033601536030190ce046
  | 6, 5, 2 => 0x146e4440c0503360141106433108926000050444c1381450140203c520643360983a0080c0ccd9658005008370643360146e4340c0503365d46e008190cc4260149f23c0c0643360146e0080c0514a604c050780203c196014110080c3303c60141123c4e1d83360146e0080c05082663c6e0080c065f260146e1001c064336
  | 6, 5, 3 => 0x14114700c0643360140203c86064176014114f80c0649461a8b20080c0649b6016061000c0501961405c008190cc4260146e0080c0648a6014b60081c064cc6014200081c064336015374d80c0649463346e009140303361a8111000c0502960448f03119064946014114380c064336044020317e0cc83601570030190cc296
  | 6, 5, 4 => 0x820580080c064336014111005d0ccd960141103c1905d0960446323c0c0649460140c0ccd9298296014111004e03c1461a8114ac5d064336168111000c064336014114400c0649461b80203014330276014114d80c0603360146e030190cc9260146e368190cc42601411009ac814d960d002030190cc6b681c110080c064336
  | 6, 5, 5 => 0x1a890008880643360446303c0c0603360141123dac06605601411138192510b6668050440c0603360141e008333644260444c18c3f0643361a8d70540c0643361000c0ccd90a427628c6e1000c06433601411030180cc1763000504440030146140581000c0649462a4110080c0649460146e0080c828336014118240c064336
  | 6, 5, 6 => 0x14110080c4543c61a8114b00c0649460145e23c0c0643361a8da030190cc29628c200080c06433616002030190ce0c6224d60080c0643361a8af23c0c0643364a0110080c0ccd9601411030140649260141103091064336014112dc190ce0b601411534190cc426014111304e0649460146e008190ccd8609811008e7064946
  | 6, 5, 7 => 0x1a8114ec0c06433600013044400303150146e5340c064336014111b419250426028050440203c0e60141123cb70643360141123ce80651560440c464190cd0b60146e0440203c0e6014111308f138146014db1000c064336014402180c06433604c11008d53644260141100833230426014020316b2506b64340c064331ac276
  | 6, 5, 8 => 0x98113d80c0643361a8110085d0649460146e0080c0cc8c6014113741c0643361a8111000c0c43360146e0440c050a6601490008192520d60146e101df0301461000c064331ac276014111392e0cd0b60146e0080f0300e6014111000c064fe61a93e030190cc2961a8117680c0643360144c030194582960444c03119064336
  | 6, 5, 9 => 0x144c030180cc29601612008190ce1160146e23c0c0509461a81151c190cc426015331000c06433604402030190ce106014110084e3c09460146e1000c050f061a974008190cc42601402030190ce0f6014b223c0c064cc6014114ac680643361a811008190ce0e6028110080f0643362801123c0c0643360006a0447d030145
  | 6, 5, 10 => 0x1a8b60080c53c336028090080c0643360146e3680c03833604402032130cc836014111300c678336014113100c0cc8c60146e04402070146014471300c064336168b20080c02c336014111300c458d9601440050191082960146d030190cc296000051b8400303c51246e23c0c06433601402030190cd9861681123c0c02c336
  | 6, 5, 11 => 0x14021440c050336014550080f06433601402030198543360142e0080c064946014111300f0381960141e0080c0cc8c60141103c1905d0b60146e1304003014601411100180cc42601411030193f833601411030198503360146e23c0c038336140d61000c0643360146e0804003014601411030190ccdf60440246419250426
  | 6, 5, 12 => 0x1411030190ce1a60140208c190cccc60141100830030146028110080c0cc8c6014b60080c0661960141123c880ccd961a8110080c860336028110080f0300e604c110080f0303161a8111f42d064336014020301933217623c4e064330a4276014111b40c0ccd968586e0080c0643361a8111f40c0649460146e4340c5ac336
  | 6, 5, 13 => 0x5d4110080c064336100190cc420a42760146e0080f0303c6014020314f0cc6b6014110321c0cd0b60145e008190cc42600005030180cc295014190cc42298296000051b80c1d43350146e1300c0503361a8af008190cc4260146e009ac0301460141123d230cc7460141123e1b0643360146e030140cd0b60080c038330a4276
  | 6, 5, 14 => 0x140c0649442c296014111b41952d4a60d06e23c0c0643360d06e3680c0643360146e3980c064336014020661f2504261a8118780c0643360281123c0c03833604c1123c0c0c43360141103cb706433630002110190cc2961a811008b5050336014118740c064946028113680c038336014111304e03c1460146e009ac066056
  | 6, 5, 15 => 0x146e008142504260d01e0080c0ccd961a8110088103014601411138141d43363a8110840c0643360140203c0e0642961dca00080c0643360148f0ccd91082960146e7440c064336014110ccd9108a660141164c0c0643360144c0301925029601411030190ce20601411130e90643363dc0203019250296014110080c0382c6
  | 6, 6, 0 => 0x14111300c064fe6140050440c06033604402030192517860141123c4e4b833627002030190cc2961a811030190ccec60140c0501929829601411030190ce2261246e008190cc4260144c2180c064336016211300c0643360146e5dc0c064336168110080b0cc4260146e23c0c0cc3c601411008f00642c604583030190cc836
  | 6, 6, 1 => 0x1411030180cca660447d030190cc2760141151c0c250d961686e0080c02c336014110080c0644d60146e23c0c1d4336014111140c064336014111300c250d960141123c190ce2460440219833365cb60146e0080e0cc4261a802030190cd89601411030943650b61000c050190a4276014110080f0648c60146e88c0c064336
  | 6, 6, 2 => 0x141123c0f038196014113680f0381960450c030190cc836014111004e0303c601411030190ce266014961b80203c1460141123c0c67833601411030750649461a8116500c0643361a80203014250296014900440c060336014111301945842601411894190cc6963345823c0c0643363001123c440643362a4110080c064336
  | 6, 6, 3 => 0x30190cca60a427601411100e9030146014d60448f13833601411032270649461a8114ac0c064336224581000c06433604402030190ccf263002e0080c0643361a84006433108296014110303f06033601411130180cc426000050440203c0e501411009b20643361a8020300e0cc2960146e1300c065166334201000c064336
  | 6, 6, 4 => 0x14111300c0662a601411138193f83368a4110080c0ccd960d06e008190cc426334051b8400301462a4110080f064176014113d40c0643360146e3680c0503364a011100190cc42601411031b40643360146e1b40c064336140580080c250d9604c11008310cc426014118a00c064336044022040c064a761a8d704440030146
  | 6, 6, 5 => 0x141103033365096580580080c064336014471000c0ccd96014111b40c0501960152a23c0c0643362c8020301933027623c0c0ccd90a42760006e008560303350141e1300f064336014111380c1d43361405823c0c0649460141123c4e03c14601411030190cc7a6548110081925151601411100e83c0196014118ac0c064336
  | 6, 6, 6 => 0x1a802030330f029609811100e7064336016060080c064946098051b80203c146014021440c064946015330080c0ccd9633458008190cc426014118b4190cc426014111300f0383360148f2180c0643368b0113d80c064336014020300b0cc6b6014111000f05cd962a4111000c064336014111001952d4a600005044180cc425
  | 6, 6, 7 => 0x146e00a2e03033614058030190cd0b60153323c0c064336014111303f0ccd96000050444003c0e5014d6044400301460141103019458926014111300f064fb60146e23d380643361a81151c0c05033601411130192504261a81123c0c0c4336014113100c064336014113680c250d961f0110082d0643360141106494108696
  | 6, 6, 8 => 0x1411030192514e601411009ac0654b601411444190cc4260141123c180cc426014111004e3c03361a811008b506494601411030180cc926140d623c0c064336014110654b0cc6960d06e0080c0383361a8111005d0643361a80c064332982960141103c0c0601760141105019108a660140203033231046140581300c064336
  | 6, 6, 9 => 0x14111000c065f960146e1007e06433601447100190cc42601402218190cc42601411030147d0a6623c190cc420a42761b8022c40c050336014110080f0cc8c61a8af0080c0503363345c0080c06433600833364420a42761405800819250426014110300e418336014110303336469604440464190cc42601411481ac066056
  | 6, 6, 10 => 0x1411138192515d60141103019250926014113681925042601411138ac030146014111300f05cd96014112dc0c064336014111304e030146014110322706433601411030fe0ccd960141123c0f038336014110080f3ecd96014111000c0655d601411064331090960141103c0c064fe6008070100c06494610402030190cd966
  | 6, 6, 11 => 0x141103c180cc426014111300f0651561405c0080c064946140d6008190cc426014110081905c2c601411030190cce26014110080e0642c6
  | 7, 0, 0 => 0x240110080f0643309dc000144c0f80c064336014091b802030190cdc05630020308006494704440030190cc275b9c6a0448f030190cca77098050080c064940a5c6a04402030190cd6e70163104440030190cdc0001411030190cd5d60145c0440206433109c0504402030190ce307000051b88f0301925180001490008880643361a89004402030140cdc058bc1123c0c064337
  | 7, 0, 1 => 0x1a8110080c06417251c6a044020301453c3370141100a3303019251c0001402030190cd646044022c40f030190cdc00014114b00c0649460012604402030190cd8001b802030140cc276000053680c064330a586a63c110080c06433704c050e840030190cdc110080f01c0c0ccd97014111000c064940a5c00014af23c0c064336014110080c06433371c6a8c8110080c064337
  | 7, 0, 2 => 0x146e0080c06433865c6a04402030140ccb970141100a34030190cdc000d0110080f0641761a8d704440030190cdc6a0448f030190cc297014110080f48c190cdc5004c110080c064947014901b80203019251c05044403a40c064337014110080c06433845c6a04402198190cc4271a811101df030190cdc05044021387306433704402031220649409dc0504402064b9250427
  | 7, 0, 3 => 0x14026700c050190cdc110080c198190cc83700005045da030190cd805044021380f064177014b60440208c190cde361a8110080c0643371a8b20080c064330a5c6a04402030190ce35704402030190cc9b09dc051b85c0080c0643371a8110080c064335f1c05078110080f064337014111604003019251c13014110080c064a770149004402064330b1c000141160c0c0ccd96
  | 7, 0, 4 => 0x141e0080f030190cdc6a630110080c0643370448f03c07030190cdc05044020c4190cc4273002604402198190cdc050080c860190cc2970141160c0c050190cdc0009811008660ccd961a81123c0c06433251c6a0445823c0c0643370000584802064338dd8000153e030190cc2960141100833354d9109c6a2d8110080c050337334051b840030190cdc05344111000c064337
  | 7, 0, 5 => 0x504402070190cd87c1a811008b506433704402064332504209dc26014110080c250d970080c064331082909dc000140203c0406417600005044021741925189a0440203c0c0643370146e0080c064b9251c00014111000c0c43360019a04599030190cd8051dc020303106433704c110080c0ccd909dc05008190cc4252829701411008193ec94109c00014021440c064336
  | 7, 0, 6 => 0x50441d030190cd943014110080c0643371a8110080c064338e5c6a014ca0080c064337014110097103019251c260440219814064337000055d0020643310986a04402030140cc8370141123c4e200190cdc00014114800c06433600002030192502909d800014113680c0ccd960141123c4e03c190cdc050080c064331ae387014110084e05033109c000141106433108696
  | 7, 0, 7 => 0x1402030190ce3c5a5e2c1a81123c0c0643373a8051000c064330a5ca02c8110080c0643370146e0085d030190cdc05078020300e0643370000504547064331098058ec110080c0643370141123d36138190cdc050241e0080c064337000050444c064331098c00141123c0c064337014110080c8e819251c0504402031ea06433704c050440203019251c052d86e0080c064947
  | 7, 0, 8 => 0x51b80c0643342d8260141123c0c0649470141157c0c0643320dc05044021a05d0643371f0110080c1ec190cdc050440c0643329a0b701402030190cc296a9c052d802030190cc29704c1123c0c0643309dc6e0080c064332502771a81113040030190cdc051300f030190cc297014113680c050190cdc000981123c660643360146e04535030190cdc130440203c0c064d57
  | 7, 0, 9 => 0x4c110080c0ccd5365c050448f030190cd5d7668050448f138190cdc2604c3a0080c064337000051b84c030190cd8050440203019251967014110083336442529c001a811008730643360141123c4e8f4190cdcc0044580080c0643371a805008190cc420a5c000d0111000c06433614005044da030190cdc050448f138190cc17709813044024e0190cdc050440203c0c038337
  | 7, 0, 10 => 0x1402030190cc2920dc0a044020300e0643370146e23c0c06433355c051303e23c0c0643370146e0080c0643372dc130440203031064337014111000c064338f9c6a044b81000c064337014b20444003019251c13044021740c064337000051b947030190cd8130146e008190cc4270141189440030190cdcc01a8110080f06433704402030333644209dc052400203c04064337
  | 7, 0, 11 => 0x1f06a04440030190cdc00014110080c02c946014114400c050190cdc050440203cf00643370006a044022d4190cd86a2c81123c0c064337098111600203019251c050448f138190cc7470440203c0c064335e1c0504440200190cc427000051b8020301433180a04402030190cc177014111000f06433109c05024110080c0383370006a0440203c1905d8000440203094364276
  | 7, 0, 12 => 0x14111300f03033365c000146e1e40c0643361a8110080c220190cdcb20440206433108277224050440203033365c0028c110080c0643360146e0080c198140cdc051b8020dc190cc177014110080c050331adc6a04402031190cc8373a8050444003033365c054a8021380c0643378ec110080c0643320dc260146e0080f0643370000510004030190cd80504402064330f0427
  | 7, 0, 13 => 0x146e1000f030190cdc00014111300c0501961a811009ac030190cdc050444c03c0c0641774c4050440c0643342dc0504402488190cc4271a8110080c06433815c000144003033364296014021380c064940a5c130448f030190ccd570006a04402050331098050448f064331094a704c110080c0643372dc050448f03076064337014961b80203019251c110080c05019250277
  | 7, 0, 14 => 0x14960080c064330a5c05358111000c0643371b81123c0c0643309dc0004402030140cc8361f0050e802030190cdc2604c110080f06433704c0517802030190cdd9a0448f6640c0643371a802030190cc295a5c0504402030333ecd970146e1000c200190cdc0504440030190cd4c70001123c0c0649409d805044020301925151701411100190cc17109d820440203c0c064337
  | 7, 0, 15 => 0x14111308f06433109c050448f0740c064337224050448f030190cdc0001402030192e54c6000051b802064941098050444c030190cc9270141123d9903019251c057c41123c0c064337044020300e0643309dc051000c050190cc2971a8ca04402030190cdc0014058008190cc426014110080f030310cdd43014110080f064177014110080c064330b1c6a04c02030190cc297
  | 7, 1, 0 => 0x14020301925029531c051b840030190cc177044020311906433251c41044021380c0643370006a044f6030190cd889014b20080c0643372c8410440203019251c050464023c0c064337000052bc02064331098000150d030190cc6b6014b60448f030190cdc6a044020643329c4271a80504440030140cdc0504402030198fc3370456803c07030190cdc26014110080f050197
  | 7, 1, 1 => 0x141100924030190cdc051b8020301933094701440030190cca60a5c051b82023c0c0643371a811008190cc420a5c05044020312306494704402030190cca720dc6a04402030190cc9b7014020320a064330a5c2601411030190cd0b7014110080c06494835c6a24002030800643370146e0080c02c33331c051b802064331095171a8050448f06433109c058481100819250427
  | 7, 1, 2 => 0x14b20448f220190cdc050444c01c0c06433701411030190cd0b74dc050448f9080c0643370000504544030333658051b84c23c0c0643370141123c0c0643320dc05044020ccd910a3770141e0440203019251ca9014110080c064337014111000c20014065c110080c064331d0277098050444c030190cdc051b88f030190cd0b7014119048f030190cdc050444003c0c050197
  | 7, 1, 3 => 0x440203c0706433109c1304402064331095170141100a2e030190cdc6a044020643325042701402030190cccc0a5c6a04458008190cc4273347c04402030190cdc000143e23c0c0643360146e4d40c0dc190cdc6a0080c06433108297334050080c064331adc0001440030190cc6b60440213807030190cdc110080c064330a4837000110080c0643329580524040030190cc297
  | 7, 1, 4 => 0x141123c4e03019251c0504402138143c033701411008e803c1905dc1116002030190cc837014111000c0501905dc50014111000c0ccd970149016040030190cdc0504544030140643370018f04402030197c980590c111000c064337000051b8111000c05184104402030190cd4c70146e17802030190cdc001a802030192502961a8110081952c33109c0004402031190cc836
  | 7, 1, 5 => 0x14111001503019251c050444003033364a6701411100e7030190cdc0004caf0080c064336300050440206433109c05044022380c0649471a8110080c4e0190cdc6e0080c0643309e45701411008bd03019251c0516002030190cccc70141100a4403019251c050460323c0c064337000050458306433109943014111000c064337014110080c19894365c110080c06433250837
  | 7, 1, 6 => 0x14900444003033365c6a0440203044050337000111300c0643309d805258b20080c0643370140203c0c0ccd90a5c05044025000c02c3370146e0080c06433919c050444c23c0c050197014110080f064170b1c6e0080f01c0c064337014110080f064335b9c26358110080c06433700011030190cd0b09d8051000c0fc190cc2971a8130448f030190cdc110084e030140cc277
  | 7, 1, 7 => 0x146e2c80203019331c050444c6640c064337000050440c064332498050448f0301945894700005044da064331098050448f03066064947015a01b80203019251c261a8110080c0503373340504402030140cdc051b80203037064947000051b983030190cd80504599030190cd0b7098110080c06433371c26014110081925042791c0507802030190cdc130440206433108277
  | 7, 1, 8 => 0x146e008e8030140cdc000986e0086606433601411031f406433299c6a0448f3d80c0643370142e0080c050190cdc0504402030190ce4a70146e008190ccd5109c051b8020680c0643370144c0f80f030190cdc260440203c190cc2770141110114030190cdc50014b21000c064337014119248f030190cdc050440c4b8190cd0b7015330080c06433371c05044409200c064337
  | 7, 1, 9 => 0x141123c0c06433689c05044400303f0ccd970440203c0703014065c000148f138190cc2960000504402030336f18260146e0080c064947014110308006433299c001405c0080c064336014110080c3c019251c0523c0f030190cc2970141103c0c06433299c05848110080c0ccd971a8110080c065460cdc0504440030332e4d97014111000c06494109c050080c0cc17364297
  | 7, 1, 10 => 0x4c11008190ccd5109c050080f1cc0406433704402030190cc3c09dccd1b802030660643372c8110080c0643320dc501a8110080c064947014902c840030190cdc050448f030190cccc70448f030190cc2792dc051b802030140cc29701411100e8030190cdc111000f030190cc277000051b8da030190cd805044021cc0c0ccd971a81123c0c06433109c051b8111000c064947
  | 7, 1, 11 => 0x50080c038330a58050444e030190cd0b70000524040200190cd82604c110080c0649470146e0080c05033251c051b8580080c05033701411030190cc17299c0504440030190cc2c7760050440c06433299c050085103c0c06433700011008192504209d8050080f030190cc6b70158c0080c200190cdc050440203c0c05cd9701402030190cd150a5c00014090080c064336
  | 7, 1, 12 => 0x141123c0f03033365c051b802064331094a7224050440206433109c05045471380c0643370009a044020303336587c014110080c064a770146e23c0c064331adc111000c0643305c2773a8050444006433109c050444c1380c0643370000507802030333658051b8110080f03014750c1100807030190cdc260440239c0c0643376680523c0c064330a5c110080c488190cc277
  | 7, 1, 13 => 0x141123d3603033365c0001440064331082960000513004030190cd81123c0c0643342c277300050448f138190cdc000141123d23064336014b60440206433109c05044400301952c337014b20440203c1905dc050440203c0c065157000050454d030190cd8050448f030800ccd9701411138ac030190cdc131b802030190ccd57014111300f06433109c05930111000c064337
  | 7, 1, 14 => 0x14110080c06494639c00014110080c0cc8c600005078da030190cd86a04402030192e49470146e0800206433109c6a014110082d0643370141123c0c064336ddd310141123c0c064337268110080c050190cdc00014110080f0300e6000050452b030190cd8111308f030190cc2770141e0080c050190cdc050444c1000c06033701402030190cc171adc6a014111f40c064337
  | 7, 1, 15 => 0x141123c0c06433249c05938111000c064337224051b802030190cdc0504402064331088371a81123c0c0643309dc000141e23c0c0643360981100914030190cdc05044da0303305cd970001304402030d53658500141e0080c06433701411030190cd1642dc0504440030140643c7014111b40c06433109c0504402030192524d701411030660643342dc0001402030190cd2f6
  | 7, 2, 0 => 0x14110080403019251c000143a1000c064336668050448f03033365c110080c110190cca77014110080f220190cdc500141123c4e0643370149600971030190cdc00015fd0080c0643361f0050440203019251c05044020317e064337014111300c06433459c260140203c040643370146e1300f030190cdc050440201c0c0ccd970141123c0c0cc17365c050444c03066064337
  | 7, 2, 1 => 0x141123c0c06433455c000141110033364426014110080c0500e0cdc051b8b20080c050337014110084e06494109c110080c0ccd909d6e70144003c04030190cde50014111000c0643370146e0080c064333edc051b81123c0c05033704c110080c05019355c00014114d40c0643361a8110085d030190cdc00014110080f3c0196014110080c0643393dc0504402050191094a7
  | 7, 2, 2 => 0x6a04547030190cd8000141123c0c0383361a8130440206433109c110084e03c190cc27714005044020300e0cdcea014111000c050197104110080c06433251c00014113680c038336014900448f138190cdc00504110080c064336000130448f0301935586a044020301925083704c050e80203033365c260444003066064337014110080c250d90a5c11008e801c0c064337
  | 7, 2, 3 => 0x146e0080c0649467dc6a04402030190cda57000051000c050190a5850160021380c0643370006a044022380c0cd805046521000c0649471a81123c0c06433355c05044580080c250d970440201c0c064330b1c0504440050190cc4270141123c0c02c190cdc6a04402030190cdcb7014111300f03014065c050448f030190cdd3701411008190ce51109c0504402030192516e7
  | 7, 2, 4 => 0x340080c064330a58050448f138190ccb97014110086606494109c051b8020643310a3779544104402030190cdc050448f030190ce5470986a0440203c190cdc0504402138190cc2c7140050444006433109c6a044400840c0643371aa5304402030190cdc052400203c80064337014110080c050331d1c1304402030190cc837014110080c488330f1c052401100819252057
  | 7, 2, 5 => 0x1402030190cc29959c050444006433108a67014110084e03014455e36014110080c064947014b20080c064940a5c0a014110080c064337098110080c0649409dc000440203119064946014901b8020dc190cdc6a0440203066050337014af0084e030190cdc00014111f40c06433604c050e88f030190cdc0535c111000c0649470440201c0c06433251c050448f03019250297
  | 7, 2, 6 => 0x140051b840030190cdc0504402030140c43379541100807030190cdc7c1a802030190cc2972d84904402030190cdc0524011100190cc427014111000c064947c9c6a04440030800643371a8110080c064338f1c050440c05075064337014111608f03019251c050452b23c0c064337014110084e0654b0cdc050080f0643310829750c050444c030190cdc051540203014064337
  | 7, 2, 7 => 0x14110080c1ec19251c05044021a00c06433747c051b802030190cdc2601440030190cc2971a8110082d030190cdc1301411008b5064337000260e802030190cd800014110080c0bc33601411008190cccc109c055340c064330a569701411008190cc42891ccd0146e23c0c0643370146e0080c19819251c05044400900c064337014110080c064941adc0595c8f030190cc297
  | 7, 2, 8 => 0x141160c4e030190cdc052406e1000c064337000110080c0649420d80504440064332e442701402030190cc29531c051b8110900c0643370143a0080f030190cdc051b8029640c0643370141100a58030190cdc050440203033118d97014026704e030190cdc050448f0312e06433704402030190cc4220dc051b840030190cca67000050448f030310cd8110080f030190cca57
  | 7, 2, 9 => 0x14110080c06433321c050440220033364427014021380f010190cdc0504402030190cdb17014110080f0ccd9109c001a81157c0c06433600005044026b0198158ea01411030190cca67014111003f06433109c051b802064331086b7014b20458a030190cde5a014110080c064947014111304003019251c052c8110080c250d973346e16002030190cdc0203c070100c064337
  | 7, 2, 10 => 0x1411130e8030190cdc000145e0080c0643360146e84802030190cdc00014111005d0643360146e1000c064332e5c130146e0080c05033700005030190cca60a58001a8af0080c064336014110080c96c19251cea04440030190cc277001260080c064330a5800014020100c0ccd961a8050080c050330a5c260440213866064337140050444003014065c050080c064330a4dc7
  | 7, 2, 11 => 0x1a811008190cc4209dc000141e008190cc426014020100c050190cdc052c81123c0c0649470140203c0c050190a5c050440c0643342c2970146e1000c0fc190cdc051b8110080f0641770141155840030190cdc001000c064330a4276014113684e030190cdc0504402974190cc4272d8110080c0643309dc0524002030192525c7014111000c05019299c00014115c00c064336
  | 7, 2, 12 => 0x1411030190cc9442dc052586e00837064337014111600c0643342dc000148f0100c0643360146e0080f0301905dc7c1a81123c0c0643375506a0440206433109c0504402030880649470000504402064335e58050444c030190cc2c70141123c0f06433109c0504402030333654c7014111300c064330a5c05044020cc17364427014900444003014065c050440f030190cc927
  | 7, 2, 13 => 0x50c050080c064330a5c000148f03033364296000050440c0ccd9299800280110080c064336014111000c050192e5c050440206433454427014110080f038190cdc050080c064940a569704402030660643329dc0504547030190cc947014111000c0514f065c050444c030190cc947014111604c030190cdc05044b7030190cca67014110080c6e8190cdc051b811008140cc427
  | 7, 2, 14 => 0x14111000c0fc14065c05240110080f0649470146e23c0c200190cdc050448f030190cd4c7014110080c0643397dc05978110080c0643370146e23c0f030190cdc054dc8f030190cc2970146e0080c05033109c00014b20080c064cc60146e0450d030190cdc056806e0080c0643370006a04583030190cd80004c110081935442604c050080c064940a5c0504440030190cd967
  | 7, 2, 15 => 0x166004402030190cdc050452c03c0c064337000491b802030190cd86a04402030140cca770148f03014064330a5c050440c050190cca670005a044020300b0cd805044020315c0643371a811008190ccd5109cc0044b80080c0643370146e23d36030190cdd9a0141123c190cc427014b60444003014065c000146e0080c050946014d60448f030190cdc00014110080e0cc426
  | 7, 3, 0 => 0x4c050e80206433109c050440206494108297014961b840030190cdc110080c064333548373007c04402030190cdc5001411030190cca670146e3680c0643305dc0004c6e0080c064d56334050440203019251c050440203c190cc747014900080c20019251cea0444077c0c064337014110080c98419251c052400203033364297258110080c0643309dc00014b21000c064b96
  | 7, 3, 1 => 0x50c050440203033365c05044022040c064337014110080c06433989c051300f0100c064337014110084e03c19455d9a0146e23c0c064337014901600203033365c000146e0080c038336016430440203033365d520146e0080c064337014401380c064330a5c6a04402030140cc2977100504440030190cdd600146e0080c0643370141100819250420b1c051b88f030190cc177
  | 7, 3, 2 => 0x50444c0301945980504402032640649471b802030190cc275b9c05078020303305cd97014110080c0ccd998dc5001402030190cc6b7014900440c06433299cf72c8110080c064337014110081952c94109c052c811030190cd0b7014110080f174190cdc050440239c0c0ccd97014111600206494109c0581802030140643370140203019250420a5c050448f03c0c050197
  | 7, 3, 3 => 0x16120444006433109c0001411008310cc4261a8ca0080c0643329dc05044021380f0503370141100a65030190cdc05008e8030190cc2970080f030190cc2909dc001a8114300c06433601402030190cca70a5c052c8111300c0643370146e0080c064940a5c501f0110080c064337334051b80206433109c000148f030190cc6b6000051b840064331099430981100866064337
  | 7, 3, 4 => 0x14110080c0cc17231c050448f39c0c064337140052c80203033365c051b840030190cccc7014110080f0643372dc0524002030190cc6b701411030190ccb9299c05044400312306433701402030190cc2c0a5c051b8022180c064337014110080c03833231d430141123c0c0643370146e1600203019251cc0014110080c050337140050448f03033365c5016002030190cc947
  | 7, 3, 5 => 0x14900448f03033365c000141110014064426000050446d030190cd8000146e0080c0c4336014023a19c030190cdc000141e0080c038336000050444c030180cd8050448f138190cd1573a86a04440030190cdc0504402030943644270080c0643305c2909dc050440c0fc190cca670004104402030192518050448f030190ce637014110080c06433639c05078111000c064337
  | 7, 3, 6 => 0x16660448f030190cdc0595402030190cc297014b20440206494109c050448f4500c064337140052c88f030190cdc000440201c0c064946014111000c19833365c000141123c88064336334131b802030190cdc00014110080f0649b601411008190cc4254dc05240b20080c0ccd97014200080c06433331ccd1a802030190cc2970006a1000c064330a586e0080c064331ac277
  | 7, 3, 7 => 0x14110080c064170b1c050465723c190cc42700005008040643310980504440030192520571f06a0440206433109cb204402030190cd577044b80080c0643320dc050444c1003f0643370141123c0c0ccb9365c00028110080c0383360141123c0c06494109c0504402030333642c7098051b8020dc190cdc0004c110080c0c4336014110080f03019251c052d802030190cc6b7
  | 7, 3, 8 => 0x146e0080c050f00cdc7c1a82e0080c0643370000500833364420a58050444c23c0c0651670146e0080c0643367dc05044020300e0649470146e2c80203019251c050444c0f80c064337014110080c0643399dc05044020314b0ccd970146e1000c0dc190cdc05240b223c0c064337044025bc0c0643309dc050448f3a00c0643370146e0448f03019251c000d06e0080c064336
  | 7, 3, 9 => 0x14111000c3c0190cdc001a8110840c064336000051b802030330f180504440030190ce6a701411008190ce69109c0001411008194843360145c0440203019251c6a01411008b50643379a0051b802030190cdc0504402030190cd7c7014d60440206433109c050448f030190cc2c701411008190cc42531c0001490008370643360146e0080f06433109c2604402198190cc947
  | 7, 3, 10 => 0x3407802030190cd8059ac6e0080c0643370146e08002030140cdc051b802030190cd4c7014111308f030180cdc6a04402030660649470146e008190cc17109c000148f0643310829600005044190cc422998050444c0540c064337014960080c064331adc000143a0080c0ccd96014110080c064941d1c260146e1000c06433728c0504402030190cdc050081406433108297
  | 7, 3, 11 => 0xcd16002030190cd805078021380c0643372a4110080c064330b1c051b802030190ccdc7014110085d03019251c6a0080f030190cc297000c004402110190cd80504402030d5250d97014110080c064949b1c0504440030190cc6970000504424030190cd8050e80203014064337098110080c19833365c050440203c14064427014116204e030190cdc0504402030190ce397
  | 7, 3, 12 => 0x50440c0649442d85a1a8110080c064337014111300c06433109c05044021380c05094701411100ac030190cdc051b802030190ce1171a805044f6030190cdc0504440030190cd907014111c4e7030190cdc000143a23c0c064336000051b80c0643329980001402064331086b601411030190cc421a5c05044020700c06433701402030194f4331adc050440203031064947
  | 7, 3, 13 => 0x1a8111000c064332e5c05044027900c0643371a802030190cc170a5c053446e1000c064337000050440203c0e0658051b8111300c06433700005045470301925194301411008190cc427000050448f0ccd91098c0014110080f064337000050444c030192518500141100833364427000050451d1cc190cd80004402198190cdcb60146e0440c0643342dc0500a59030190cc6b7
  | 7, 3, 14 => 0x141123c1406433109c051b8110080c050cc7014110084e0300e0cdc000154d030190cc2961f00504440030190cdc0001411008b506433601440030190cc940a5c05044020643310a637014110080c06433295c052c8113680c0643370440203c070643305dc050440239c190cc42704c110084e03019355dc4014111300c064337014110084e06494815c050448f03019354947
  | 7, 3, 15 => 0x15371b88f030190cdc0504625100190cc4279b40504402030190cdc500141123c190cc42704c051b80203019251d430146e0080c064337014115c00c064331d1c000141103014064a6635c9304440030190cdc0524011008333644270141123c4e06433459c6a0140203019250297014110080c251f2365c0590c6e0080c0643370444c18c40030190cdc000146e0081c064336
  | 7, 4, 0 => 0x141123c0c064947c9c6a0448f03080064337014111000c064335b9c00014114440c064336000050450d030190cd80504440030800649471a8111000c0643320dc0504402450190cc4270146e0080c0643398dc050444003c0c064947140052c80206433109c050444003033364297014111004e06433109c6a04402030b50643370146e008e7030190cdc260140203033364297
  | 7, 4, 1 => 0x1a8110080c064339c5c05046701000c064337014110080c984190cdc00168110080c0643360980523c0c064330a5c050080c0dc190cc6b7014902c80206433109c05044023a0190cc4271a81123d36030190cdc130440203019354dc70146e0440206494109c110080c0643320e6f7140051b88f030190cdc110080c0666e0cc277014111000c0cc94365c05044581000c0ccd97
  | 7, 4, 2 => 0x146e1e40c06433331e36014111000c0643370141123c0c0649442dc051b8020300e0cc177014b21000c064330a5c00140580080c06494601411008190cc420b1e721a8110080c0643370141158c40030190cdc00014110085d0ccd96000111000c464190cd8050440239c0c0501970146e0080c06494109c05044021380c0c433700005044021380f0518050440206494109517
  | 7, 4, 3 => 0x14111000c064331adc261f0110080c064337014110085d050190cdc00014af0080c064946140132c802030190cdc2601402030190cc6b701411030190ccd542dd8f0140203019250297000054a802030190cd8003a81177c0c064336014111308f03019251c89014110080f06433700002030333642909d8052406e23c0c064337000a31b802030190cd8000141123c190cc746
  | 7, 4, 4 => 0x50c130440203019355ccd1b8200080c0643370141113252030190cdc05046743680c0643370001118c40030190cd8050440248c19250427000050448f174190cd8052405c0080c0643379cc050448f030190cdc051b802030190cc2c71a8130e802030190cdc6a0440203019250297014111300f030180cdc0203014064330a42771a8110082d0643329dc050444c030190ccd57
  | 7, 4, 5 => 0x50440c0643342580504440030190ce0b763c050440203094365c000143a008190cc4260146e0080c0654b0cdc110080f01c0c064947014d70444c030190cdc052c8111000c0ccd97000050448f138140cd800014471000c0643360158c0080c064940a5c00014022180c064336014110080c0ccd9659c0023c0c064330a4276014111300f0643305dc050440203c143c0197
  | 7, 4, 6 => 0x1a8110080c05033355c0504402030195183370002604402198192518050448f3a04e0643370146e0080c06433341c110080c06433354dc7000050444003c1905d86a318110080c064337014110080c050190b1cc0014110080c064947016551b802030190cdc001a8110080c0c4336014110084e030330f1c000080c064331ac276014110084e03c19251c05630580080c064947
  | 7, 4, 7 => 0xd06e0080c0643305dc0504440030190ce0570146e044da030190cdc00014113680c064946014111300c0643342dc050448f138190cc2970440203c0c464190cdc052580203080064337028110080c0383305dc05044400308806433700013044020301911998f0141123c0c064947014110080c06433765c050444003085064337014110080c0ccd9545c00015330080c064336
  | 7, 4, 8 => 0x50440f030180cd80504440030190cd917014900444003c190cdc058481100833364427000050444c0fc190cd800140d60080c0643360141123c4e06433251c050445823c4e06433704c051000c064330a5c0523c4e030190cc297014111380c06433299ccd014020303706433701440030190cc295a5c0504402030195a8337014961b88f030190cdc6a04402030190cc467
  | 7, 4, 9 => 0x4402030800643320dccd014111000c06433709805008190cc420a5c3401402030190cc29701411008e83c0190cdc000146e23c190cc426014026b00c064940a5c001a8020100c064336140051b80206433109c0504402064941094a70140203019252050a5c05078110080c0ccd970141100819251f2109c6a04402200190cc427334051b802030140cdc000146e1000c050336
  | 7, 4, 10 => 0x1440030190cc420a5c052d8b20080c064b97224050440203019251c052406e008190cc427014111000f0fc190cdc051b80203019251f27014110080c0e4190cdc902c802030190cc2773006a0080c064330a5c050444c1004e064337014113680c06433425c0523c0c06433458297016120440203c190cdc050080f0643305c29701411100190cc420a5e16014110080c064337
  | 7, 4, 11 => 0x1402030190cd4a0a5c050440203094814d970141123c0f03019459c051b840030190cc297014b207802030190cdc050448f030190ce7670141123c0c064339d5c0563002030190cd4c7014111001503033365c0504402030190ce6c7000051000c064940a5805044400654b0cc42701411030193f83342dc050444006433250427014111604006433109c050444c03c0c064947
  | 7, 4, 12 => 0x14110080f0381905dc050448f03033458d9700002064331082909d8051b840030190cc9470146e16040030190cdc050440203c3305cd97000050780203c190cd85004c6e0080c064337000050440c064331a580504402066780cc427014110081952c33529c052c81123c4e0643370006a23c0c064330a5a77014110080c0643370146e0800203019251c05044026b00c250d97
  | 7, 4, 13 => 0x14110080c0cdf2365e55608110080c064337014111000c050190a5c00014111000c250d96014b2044020300e0cdc052c8400540c0643370141123dac03019251c050440c0643342e7970000504402030143318050448f03019252057014111000c0ccd9109c6a24002030190cc297014110084e06433815c00014112b00c06433601411100e803014065c7c1a8110080c050337
  | 7, 4, 14 => 0x1304402174190cd86a0440239c0c0643370080f0100c0643309dc050444003014064947014111604003014065c052c811100190cc427014111000c7d0190cdc0504402030190cdb07000050440203c0e0cd805358110080c0503370141123c0f0643305dc6a240580080c064337014110080c0ccd9529c051b88f030370643370146e0080f030140cdc051b802030190cd697
  | 7, 4, 15 => 0x50440c064fe0cd8050084e06433108297000050440203c193ed805044400300e0643370146e2c840030190cdc052586e008190cc4270141123c0c06433529c05044020300b0cdbc70146e0080c0503305dc0504402030339ecd971a81157c0c0643320dc260146e23c0c0643370440203c190cc275b9c50014111000c06494701402030190cc6b9e9d8f0141100819250427
  | 7, 5, 0 => 0x1a8110080c0507b0cdc000141158c0c064336014111000c064331d1d8f01402030190cc297015c004402030190cdc0594840030190cc2970140203c86030190cdc050080c0cc9436429704c0507802030190cde47014110080c0643370145c04440030190cdc00014111300f064176014110080c06433831c05240111000c06494763c051b80203019251c050080f03019250297
  | 7, 5, 1 => 0x14111600c06433299c7c04402030190cca77014110080f03094365c00334200080c064336014111000c0fc19251c050440c064332515d7014b20444003014065c05178110080c0643370146e6300203019251c05044026b00c0660570000504402030144558050440c06433298297016120440203019251c050080c06417250297014110080c9f0190cdc6a240b20080c064337
  | 7, 5, 2 => 0x158c16002030190cdc05044024500c05033701411030190cc17425c001a8020643310829601411008e803019455c059f4110080c064337014111004e030140cdd8f014110080c0ccd970146e8480206433109c0504402030333656e72406e0080c0643309dc05240111300f064337014111000c0c4190cdc0563002030190cc2970148f030190cc940a5c05044401740c064337
  | 7, 5, 3 => 0x141123c0c064fe0cdc0504440054190cc4278d8050440203033365c0513040030190cc297000050448f138192518050446d064331094a70141123c0f03019251c051b802030190cdb170141123c0c0ccd90a5c051b81e0080c0643370141123c4e06433109c050440203017250d97014110080c0dc19251e7e014110080c0643370008916002030190cd8000141e0080c064946
  | 7, 5, 4 => 0x4c051b840030190cdc6a9fc110080c064337014b60080c064332e5c0504511030190cc3c763c050448f030190cdc6a01440030190cc29701411009ac06494109c050448f03033250d970006a0e802030190cd8050445823c0c0ccd97014110081925205109c00000051b840030145014114800c06433251c6a04402030190cd4570012804402064331098051b8110080c050947
  | 7, 5, 5 => 0x14111000c064330f1c051b80203019252057014110095c06433109e360141123c0c064337014b20440c06433299c051b8110080c0383370001123c0c464190cd99a0141123c0c064947000050080f064170a5800014110080c03894601411009a6030190cdc0597811008190cc4270141123c190cd16109c051b802030140cc3c70141123c0c06417251c051b8020dc190cc427
  | 7, 5, 6 => 0x14026b00c064330a5c00014114400c0643360146e23c0c06433459e801a8110080c0643370146e0080f0643305dc051b811100190cc427000050453e030190cd8000141110019250426098051b80206433109c050444c1000c0ccd970440203019250275b9c340146e0080c06433701411009ac064330b1d43014110093806433704402030190cd9609dc051b8026b00c064947
  | 7, 5, 7 => 0x146e0080c06433529c6a0440203019251f270146e0080c06433209c052c81123c0c0ccd970141103c0c0643342dc021380c064330a4277334051b80203019251c000146e1000c064946000050440203c17365805044400540c0501970005016040030190cd8002a4110080c06433600005044020654b5298051b840030190cc42701411100190cc42545d520146e008190cc427
  | 7, 5, 8 => 0x14111012306433109c00014115600c064336014110080c0ce05365c00014110080f0651561a8111000c064330a5c05044022d414064337014110080f0501905dc05240580080f064337000050444c138190cd80504402030880ccd97016430440203c190cdc050454703c0c064337000260440239c190cd800014af1000c0643361a80203044064330a5c0001411138190cd0b6
  | 7, 5, 9 => 0x668050440c0643342dc050444c030190cc17700000014110080f0394130140203033364297014110080c48c331d1c0504440030140644273000504402110190cdc050440c0643305d0b70141123c0c064338a9c000141123c0f0641760140203033364295a5c052d86e0080c064cc7000051b80203c0c051850014110080f06417701411009ac03033365c00014113680f064176
  | 7, 5, 10 => 0x6a04402174190cd8050454203c0c0643370146e0080ca0c190cdc050448f6b00c064337014114440c050190cdc05044401380f0643370d06e04402030190cdc050440c0643329a82701411100b7030190cdc0504402030140654a704402030190ccb920dc6e0080c06433330277668050444c030190cdc05a04113680c064337000050446d06433109805240110080f0ccd97
  | 7, 5, 11 => 0x14119484006433109c05044020cc9436442701411160020ccd9109c051b8110080c0cc3c7000051b88f030140cd80504415030190cca67140051b802030140cdc052401123c0f0643370141195c8f03019251c00014110084e3c033604c0523c0c064330a5c050440203c192504270141100833364420a5c0523c0c064330a5697014111000c7fc190cdcc0014111000c064337
  | 7, 5, 12 => 0x50440c06494575a3601411008190cc4270001100919064331098050444c23c4e064337334052c802030190cdc05358110080c0649470141123c4e0643342dc0504402030192514c7014110081905c94109ccd0141123c0c0643370146e0080f03019251c501600203c0c06433701411008190cc4299dc050440252c3336442763c050440206433109c050448f03122064947
  | 7, 5, 13 => 0x14111304006433109c052c8110083336442704402030190cc27989c89014111000c06433701411100190cc421a5c00014111004e030146014115c04e030190cdcc0044020304406433701411008190cc170b1c051b811030190cca670146e101df030190cdc0504402030190ce24701411100190cc42529c050448f064332504270007c044020301929d8050440c06433108a67
  | 7, 5, 14 => 0x14111000c050f0065c05170110080f0301970000504588030190cd80504402030190cc8c750c050440203019251c000141123c0c250d960141195c4c030190cdc50014110080c250d970000504520030192518050440203c0c038197016430440203019251c0504657030190cd0b70146e008190cc42845c050448f030333644270141190040030190cdc6a04402030140c4337
  | 7, 5, 15 => 0x14113680c038190cdc05044026b0190cc427014111004e03019251c02030190cc940a4277014961b802030140cdc05358110084e0303370141123c0c06494575c500141123c0c0649470145c0440203033365c00014111000c0643c6014110080c064337d9c050448f03014064947014b20448f06433109c0504402030190ce847014113680f030190cdc000141e0080c064336
  | 7, 6, 0 => 0x141123c0c064331d1c0504652030190cca67014110092206494109ca90440203c0c064337014110084e03c0c051c6a240b80080c0643370152a04402030190cdc051701123c0c06433701411008e803019251c00014110080c038336014111304003014065d60014110080c0643370141100830030190cdc050448f0300e0643370140206433108295a5c00014111000c488196
  | 7, 6, 1 => 0x140050440c0643342dc000141103075064336014111300c050190cdc05044026b00c05019704440030190cc279a9c050440c050190cd0b7014110080ca1419251c050452003019252057014110080c0654b251c00014111300c0ccd96014111304e03c190cdc0001411030333650b6014110080c0654b0b1c0504402030192502c7140050080c06433531ccd01411008190cc427
  | 7, 6, 2 => 0x14110081406494109c05044400303305cd97014111000c0dc190cdc0504440030190cc9270000504402250d91098050460323c0c064947014111000f0301905dc050440203c0c4881970153304402030190cdc00014110080f038176014111300c06433299c050444003c0c0ccd97140050444c030190cdc050440203c0c0643c70161204440030190cdc050448f1380c050337
  | 7, 6, 3 => 0x16870448f030190cdc00014110081905c2c6140580080c050190cdc050448f03122064337014119004c030190cdc05a18110080c064337014111300c0fc190cdc000141123c19250426014111308f03033365c5001411008192504279a00504402030190cdc050448f030333650b70005016002030333658050448f030190cc3c700005044b7030190cd8050440203c190cc427
  | 7, 6, 4 => 0x501608f030190cd8050448f0307506433700005044400300e0cd80504402038190cc427
  | 8, 0, 0 => 0x50014110080c0ccd9700005240580080c0643370000590c110080c06433704c0504402030190cc4281a80504402030190cca780000001402030190cc6b60000524002030190cc297014110080c06433251f28000050440203c0c0501970000004440030190cc276000051b802030190cc177000000148f030190cc2960000001411030190cca660006a014110080c0503370000504402030190ccdc7000050080c050190cc297
  | 8, 0, 1 => 0x5044401380c064337000500141123c0c06433700005240110080c0ccd97000050448f03014064337014110080f01c0c0643381a80504402030190cc9481400504402030140643380000507802030190cc1770000504402030190ce637098050440203c0c064338000050440239c0c064337000054dc1123c0c06433704c051b8110080c06433800013014110080c06494700143014110080c064337000000141123c0c0ccd96
  | 8, 0, 2 => 0x50444003066064337014110080c050190ccb9800005240b20080c064337014110080c0514f06433800005044023a00c064337000110080f030190cc2770000504402030190cca77000051b8110080c064947000052401123c0c06433700005044020300e0cc1770146e04402030190cc4280000504402030332e4d9700005044020301925042701490044020301406433800005044024500c06433700050014b20080c064337
  | 8, 0, 3 => 0x50080f0100c064337014110084e03080064338000000143a0080c064336014110084e03c0c06433822405240110080c064338000050440203019250277000cd1a8110080c064337000001a8111000c06433600000014020643310829600005044020301952c337000110080c0643305c277000052c802030190ccb97000000149000880064336000050448f030190ccb97014b604402030140643380000504402030190cc2c7
  | 8, 0, 4 => 0x6a0440203c0c064337014110080c06433252058014110080c064331094a81a813014110080c064338014110084e030190cc748000000141123c190cc4260005001411008190cc42701496240110080c0643388d8052c8110080c0643380000504402050190cc427014110084e8f40c064338014110080f03066064338014110084e030190cc178000050440203019354947000260440203066064337000000141100833364426
  | 8, 0, 5 => 0x51b802030190ccb97014b2044020308806433850c050440203c0c0643380000504440030190cc94700005044581000c064337000052406e0080c0643370000504402064332e442700000014114b00c0643360000504440030190cc2970002601402030190cc2971f013014110080c064338000000146e23c0c064336000500146e0080c0643370000524011008190cc427000050440203019251f270006a0440203080064337
  | 8, 0, 6 => 0x14110080f030190cc948014111600203c0c064338000052586e0080c06433700000014b20080c064b9600000014110080c02c336014110080f030190cc2c809805240110080c064338014110080f030190cc2980018f014110080c064947000000440203033364276000052c8111000c0643370000504402030190cd96701411008e803c0c064338000052d86e0080c064337000000080c064330a427600000014110085d064336
  | 8, 0, 7 => 0x504402030660ccd97000050448f1380c06433714005044021380c064338000001a802030190cc296014b20440203c0c06433800005078110080c064337000051b802030190cccc730005044021380c0643380000504402031230643370000584811008190cc427000b2104110080c064337000000146e008190cc426000050448f6640c0643370146e04402030190cc6b8000050084e030190cc297014110080c200190cc948
  | 8, 0, 8 => 0x14111000c064946000260146e0080c0643370000504402030f00643371f06a014110080c0643380000504440030190cc427014110084e030190ccb98000050448f030190cd167000050448f03066064337000050440203c190cc177000051b8020303706433701490044021380c06433800005044026b00c064947014110080c19814064338000050440203019252057014b204402030190cc17800005044400540c064337
  | 8, 0, 9 => 0x504402030190cd6e70000504440030190ccd570146e0440203c0c06433801411008e8030140643380000504402030800649470006a04402030190cc837000050440203c0c0649470000504402030333642970000504402138190cc427014110080f030190cc4280007c014110080c064337000050080c064332502970006a04402030190ccb970000504402030190cd4a7334051b8110080c064338000051b8111000c064337
  | 8, 0, 10 => 0x1400504402030190cc94800236014110080c064337000052c802030190cc297000000440203119064336014110080c050190cc9480141116002030140643380146e04402030190cc1780000535c111000c064337000050448f030190cc2970000504402198190cc42700005044020301905c9470018f014110080c06433700005046521000c064337014110080c050190cc298000050440203033250d9700005044580080c0ccd97
  | 8, 0, 11 => 0x5044026b00c064337014902c8110080c0643380000504402030190ce057000050440203088064337000052c81123c0c06433700000014110080f064176014110084e030190cd158014b20440203014064338014110080f030190ccd5801655240110080c064338000050444c1000c064337000052c8110080c0ccd970149004402030190cc9480000504402030190cc6b7000050448f030190cc947000050445823c0c064337
  | 8, 0, 12 => 0x51b802030190cc947000051b8580080c064337000051b802030190cc29700000014020301925029600005044020654b0cc4270000504402064332504270000504458008190cc427000050080c064331082970000504402064331082970000504402030190cc9b7000cd014110080c064337000050440203122064947000000146e0080c05033600005240110080f0643370001301402030190cc297000050080c064330a5697
  | 8, 0, 13 => 0x14901b8110080c06433800005240110080c06494700005044020300e064337000051b8b20080c064337000051b81123c0c064337000000141123c0c06494600050014110080c064947000050448f030190cc4271400504402030190cc428000050440203014064947000052c811008190cc427000000440201c0c064336014110080c050190cc42804c05240110080c06433800000014110080c250d96000050440203033364427
  | 8, 0, 14 => 0x50444003c0c064337014110084e030190cc298014110080c050f0064338014961b8110080c064338000130146e0080c06433701411008e81380c0643380006a01402030190cc297000000141151c0c06433600000014111300c0643360000001411030190cd0b600005044021380c05033700005044020303106433700005044021740c0643370006a04402030660643370000504402030190cc74700005170110080c064337
  | 8, 0, 15 => 0x50440248c190cc4270006a04402030190cc29700000014af0080c064336000050444c23c0c064337000000146e0080c064946000050448f030190cd0b700000140580080c064336000051b802030190cc4270000504402064331095170000504440030190cc177000050440203122064337000051b811008190cc427014110084e030190cc94800000014110081925042601411160021380c0643380000504402030190cc3c7
  | 8, 1, 0 => 0x141116002030190cc948000051b8200080c0643370000504402030190ccfb7014110080c06433250298000050444c03c0c06433700089014110080c0643370000504402064331094a7014110080c038190cc17800000014113680c064336014110080f030190cc178014b204402030190cd4c8000c0014110080c0643370146e044020303706433800005044021380f064337014b2044021380c0643381a805240110080c064338
  | 8, 1, 1 => 0x50440203037064337000000141e0080c064336014110080f03014064338000050440203c0c064177000050440203c0c0ccd9700005044400303f06433700005848110080c06433700005240111000c06433750c13014110080c0643380000504440030190cca67014b204402030190cc94800050014111000c06433700005044400301406433700000014111000c0ccd9600005044021380c064947014110084e030190cc428
  | 8, 1, 2 => 0x14111000c05019604c052c8110080c06433800005044580080c064947014110080c064332504280000001411100190cc426000110080c0643309d6e700000014110080c038336000050448f030190cc1771400504402030190cc17800005044da030190cc1770000504402030190cd157014110080c050190cc178000000141123c4e064336000050448f03c0c064337140050440203c0c06433800005044020303305cd97
  | 8, 1, 3 => 0x5358110080c06433700005044020643305c427000050465723c0c064337000050440203c190cc427014110080c050190cc3c8
  | 9, 0, 0 => 0x14110080c050190cdc00014110080c0ccd96000050080c064330a580504402030190cc177014110080c200190cdc050440203c0c0643370000504440030190cd80504402030190ccd570146e04402030190cdc00014110080c064946014110080c06433109c052c8110080c064337014110080c06433251c05044580080c064337014110080c064330a5c001a8110080c064336
  | 9, 0, 1 => 0x5044021380c064337000050440206433109805240110080c064337000050448f030190cd850014110080c064337
  | 10, 0, 0 => 0x14110080c064336
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xafef784020085c73e73ecff3fffff8402008af840ef710047d7bf73eeffbf0f88f88fe40fff7efffdff7afef7e76edbb
  | 0, 1 => 0xafef7ef7fdbf5c73e73ecff3ffffffffffff8ae74e74c9a27d52e7bf9775ffffff7eeffbfff7efffdff7ffffffffffff
  | 0, 2 => 0x2102104882fffdbd6ea659f5800f9b10047d7bf7bffffffffffad37c9f7d7bf52ea779ff840fff1004ffffff7eeffb
  | 0, 3 => 0xf5f9bf9bb65dffa50fff5886fad6cffc9760afe76ef7ddb7fffffad37c9fafef7ef7fdbf5c52e52e87715c52e52e8771
  | 0, 4 => 0x7bfdff7fffffe74e9aaafc66ad31415f5d0af9b96558ae74e74c9a2ff840fff1004f5f9bd0aa659ffd6e8400000
  | 0, 5 => 0x7d73e7bfdff7ff840fff1004afef7e76edbb501081080240afce7ce7b53dfffffd6ea779007bf000effb8ae74e74c9a2
  | 0, 6 => 0x8ac64e748120ffad3ad3788e00291000688afffffa50688a252932937c9fffffff7eeffb7d7bf52ea779afef7c66a539
  | 0, 7 => 0x80e10e10c882ff840fff1004ffd6efff9775828408400000afe76ef7ddb7ff840ad310047d7bf73eeffbfff7efffdff7
  | 0, 8 => 0xff840fdb100425293210688af5f9bf1aeedb8ae74c648120fffffd4aa6597518b18b365dffad38402008f5f9bf9bfedf
  | 0, 9 => 0xfad6cd6c8760def7ef7ecff3503183184ac2fffffffffffffffffad37c9fafef7ef7fdbffffff8402008afef7ef7fdbf
  | 0, 10 => 0x7d7bf7bffffffffffd6ea779ffe74fffd9a65c52e52e8771ffd6efdb9655afa50ef75886ffd6efff9775ffffffff300c
  | 0, 11 => 0xfff7efffdff7ffd6ead31415afef7e74e9aaffad3ad37c9f505085088640ffffffffb77d7d7bf7bfffffff8408400000
  | 0, 12 => 0xffffff7eeffb8ae748400000ffffff7eeffba38c18c1300cfffff840200850708708ce407d73e7bfdff75873c73ccfe2
  | 0, 13 => 0x2552c2939364ffd6efff9775f5f8bf8bfe5d2529352ca36800291000688afffffd6ea7797518b18b365dffffff7eeffb
  | 0, 14 => 0xffffffffb77d7c7be7befff3787bc7bcffe221081081300cafe74ef7d9a6007bf000effbffffffdbfedfffe76fffddb7
  | 0, 15 => 0xfffffffefffb8ae74e74c9a2f5f9bf8afe59ffffffffffff7d7bf00020080a07506401aaf5f8af9bfe5525293293788e
  | 1, 0 => 0xf5f9bf9bfedfafc66ef795358ae50e74c882ffffffffffff00000291588625293293341dafef7ef7fdbf8a840e740000
  | 1, 1 => 0xfaffcffcffe2ded6ef7e8771af842ef71415a38c18c1300cfffffd6ea779252932937c9ffffffffff9ae8aa50e744882
  | 1, 2 => 0xfffff8402008fff7efffdff78ae749cb1655dad6cd6c8360fffdb8402008000000000000787bc52ca760ffe74fffd9a6
  | 1, 3 => 0xffd6efff9775ff840d6e4882afad3c662419ffad3d6e2419252102935886fffffad3300cfffffb586acaffffffffffff
  | 1, 4 => 0x2529300224190a0640640120000006b7ddb7fffeefffff75fffffad3341d5852c52e8771000002915886fffffd6ea779
  | 1, 5 => 0xffad3fff300cfffff8402008fffdbd6ea659d4f1af1aced37518b31a6edb507bf108effbfffff9482248ffad3fff341d
  | 1, 6 => 0x8ae74e74c9a2ffffffffffff8ae74e74c9a2ff840fff1004fa843ffc1019ffad3fff7c9ffffff84020080a2f506469aa
  | 1, 7 => 0xd4d0af1a8651f5f9af9bfed7afad3ef77c9ff5824f9b1124def7ef7ecff3000007bfdff7250002931004ff840d6e0000
  | 1, 8 => 0xaf840ef71004ffad3fff7c9fff840ef71004f3fc9fc9fe4cffad3fffb36c8a9cbe742659ffffffeeff79ffffff7eeffb
  | 1, 9 => 0x202902907c82002102104882ffffffffb77d2500229314157f1ef1ef377dffad3fff341d7852c7bc976082840ad15886
  | 1, 10 => 0xfffdbffffedfffd6ed6e8771252930002008fff7efffdff75c52e52e8771ffad3ad3341dffffffffffff252122935c97
  | 1, 11 => 0x2b0e50e5312cfffeffefff7dffffeffffff70000052c8360ffd6efdb9655f0f98f98fec2a3ad1ad1788e501891082248
  | 1, 12 => 0xafef7ad37c9ff5f9bf9bfe5d000002915886ffffffffffffdfd6fd6f837d87843843001dffffffff300c8ace5e74a128
  | 1, 13 => 0xfffffd6ca768ffd6cfff9764ff84084048820a0642f559a6787ac7bcff60ffffffdbfedfdcf3ef3ecff3ffffffffffff
  | 1, 14 => 0xfffff840a368faffcd6ca760f5d0ad0a86512500229314150a0640640120501083995ac6587bc52cefe208634634c9a2
  | 1, 15 => 0xded6efff9775252932937c9f80e10e10c8827579b50aa659ffdefdefb77d252932126c9bf5f9bf9bfedfdaffdd6cebea
  | 2, 0 => 0x501087bfdff75471a71aced3000810002008a38408c110045c52e7bfdff7828408c11004ffdefdefb77dfcfbefbefff3
  | 2, 1 => 0x5003013009ffaffcffcffe2f0f99f88fecafaffcfecff6005003003001d5010818912440f067067013dff8408400651
  | 2, 2 => 0xfffffa502008202902907c82042122124c93def7ed6e87710a0640670135fffffa526c9bf2fc8fc8fe40f8fbcfbcffe2
  | 2, 3 => 0xfffff840688a002910002008ffffcfffffe6faffcffcb760ff948fff1244ffdef84020085c52e7bfdff7050030020019
  | 2, 4 => 0xff840fff1004fffff840e9aa25293000688adea52f7e4c937d5af5afb77dded6ed6e87717518b39b365dfafecfecff60
  | 2, 5 => 0x7bf0006c9b5d52f52f877dfffffffffffff5f88f9bfe44fffffffcffeaffa52fff5c97ffdefd6ea779ff9cb8402008
  | 2, 6 => 0xffffcfffffe6fa840ffc1000fafecffcff60000005af9775ff840fff9364000002915886fffff843201d050030000008
  | 2, 7 => 0xf5f9b98b365df0fbcf88ffe2252932937c9ff2fd9fc8fecaf0f88f98fec2000030000019000007bfded78ae74a504882
  | 2, 8 => 0xfafc8ffcfe40252932937c9f000002915886faffcfc8fe40fffffef7fdbffffc8ffffe44fffffe74e9aafff7efffdff7
  | 2, 9 => 0x7d0007bf100405013013009ff0f9bf88fedb0052c00083607539b39b7edf25083083341d00291000688a7539b18b365d
  | 2, 10 => 0x7bf5c97fdd2efbf9775002107bfdff7fffffdefb77d7518b10a2659fffff9cb365d7518b0002008ff9cbd6e2659
  | 2, 11 => 0xf0f88f99fec6ffd6efff9775dad6cd6c83607d5af5afb77d0f0770640128000000811004f5f9bf98fecaf5f98f9bfec6
  | 2, 12 => 0xff840fffd9a6000002915886ff840fff1004005af000a779fffdbffffedf828c184020085010818b1655ffffffffffff
  | 2, 13 => 0x8ae74ef7ddb700000634c9a2f5f9bfbffffffaffcffcff605c7bf52eeffb256b7293fdbf002930006c9bffffffc8fe48
  | 2, 14 => 0xf0f88f9bfed7ffd6efffdff7fffff9cb365dff9cbfff300c0a27427449a20a07407401a2de840f7e0000f1f89f89fe4c
  | 2, 15 => 0xa3ad1ad1788e5c52e7bfdff7f5f9bf9afedb0000008110048aef58402008f0f88fbffff75018b1082659501087bfdff7
  | 3, 0 => 0x7bf210effbfaffcffdffe6fffffffffffff5fbff9bfffff5f9bf88fe48ffef78402008faffcfecff6005003027013d
  | 3, 1 => 0xfffffd6ca368dad6cd6c8360ff840fff1124ffd6cfff9364ffd6efff9775fafd8ffcfec20052c000cbe2f4f9af9afed3
  | 3, 2 => 0x52c87710018b0002659fffffd6eeffbf0f88f89fe44f0d08f989640ffdef84020080002400001207f1ef1ef377d
  | 3, 3 => 0xdad6cd6c83605c52e52e87717518b18b365dff840fff1004005ad000a368fffffffcffeafaffc8402000000000004882
  | 3, 4 => 0xfffff843200c8ae74ef5d9a6000002104882ffd6eef7953505293003689f252902937c865c52e52e8771ffd6efff9775
  | 3, 5 => 0xffad38422419fffffdefb77d00291210688adaf7cf7ccbe20a0640640120006b7000edbb8ac64e74c9a2faffcd6ca360
  | 3, 6 => 0x242922927c93000240000120ffad3fff7c9f7558b58bb65dfafc8fecfe408ae74e74c9a20000000048820052c52c8360
  | 3, 7 => 0xfffff840688af0f99f88fecafffff948a36882ad1840688afffffd6ea7795c52e52e87718a864e740120f0fbff88fffb
  | 3, 8 => 0x7539b18b365d000007bfdff7f5f9bf8bfe5dfffffffffffff0f88f99fe440c636636cdb38fe77e77c9bfffffffffffff
  | 3, 9 => 0x8aef5e74e9aafaffcffcffe27518b39b7edf0f077043001d0000018b16555c52e52e8771f0f98f88fe405c52e7bfdff7
  | 3, 10 => 0xa0640400000fffff9cb300cf0f99f99fece0f043077001d05003003001d8fe77e74c9aaf0f88f88fec2fafffffcfffb
  | 3, 11 => 0xf5f9b8002008ffd6e9cb165505003293589f5c7bf52eeffbf0f88f88fe40faffcfd8fec221081291788efffff8642128
  | 3, 12 => 0x7bfdff7f598bf9b365dfaffcffffff7def7ef7ecff37518b18b365d8fe77843001df0f88fbcffe225003293101d
  | 3, 13 => 0xff840fff1004f0f88f88fe40007bf000effb0052c291dbe68ae74e74c9a25c52e73ecff3ff840fff1244fffff8402008
  | 3, 14 => 0x5013003009f00291291788e0b065065012c5e56e56e8771dad6cffddbe6dad6c8400000ffffffffffff000002915886
  | 3, 15 => 0x88e34e34c9a25052c1088360ffad3fff788e2f2d32f77c9fffffffffffffff840fffdff72f2f72f77dbf0f0640770124
  | 4, 0 => 0xfffff840effbffffffff300c8ac64c648120000030000019faffcffcffe2000007bf1655f0f88f88fe40f2fc8fd9fec6
  | 4, 1 => 0x7bf000edbb7518b18b365d8a840c6400000000000006510a06406401205c73e52ecff3f5f9bf9bfedfffffffffb36c
  | 4, 2 => 0xfffffad3788e0c6b7426edbb2f0642f711245c52e7bf9775ff9cbfff365d7510a18b1655ffdefd6ea779
  | 4, 3 => 0xff840def1004f0f98f88fe40fafecfecff605d52e52f87758af7ce74cbe205003003001ddaffdd6cebea5c7bf52eeffb
  | 4, 4 => 0xdad6cd6c87600a0640640120f5f9bf9bfedf7508318b341dfaffdffcffea05213213489fff840fff100407043043001d
  | 4, 5 => 0xffffeffffff7fffffffffffff5f8bf8bfe5dfffffffefffbfaffcffcffe2dfd6fd6f837dfffffa502008f1f89f99fece
  | 4, 6 => 0x7500018b1004ffffffff7c9f007bf000a7798ae74f7ccbe2daf7c8400000ffe74f7ec9a2fffdbfdbfedf000000000000
  | 4, 7 => 0x252932937c9f020400400000def7e840000000634000c9a2ff840fff5886ded6ed6e877100000000000000291000688a
  | 4, 8 => 0xffffffff788e7539b18b7edf000007bf9775daf7ce74c9a2ffe74e74c9a2faad0ffc7c82fffffad37c9fffffffffffff
  | 4, 9 => 0x1080240ff864fff1124dad6cc648120ffe50fffd886000007bcdfe25010852c8360feffed6ea771f5f9be10e88a
  | 4, 10 => 0xfeffeffefff30073e000cff3ffef7ffffdbf007bc000efe2ffe74fff9124fdfbffbfffff25083083341dfffffffffedf
  | 4, 11 => 0x8360ff8c3fff341d7d5af52ea779da840d6c0000ded6e8400000fffffc64a1288aef5e74e9aa8aef7e74edbb
  | 4, 12 => 0x7518b18b365dffad0fff7c868ae74e74c9a28ae74c648120000002935c97000007bfdff7ded6ed6e8771ffffffffffff
  | 4, 13 => 0x2911004252936b7fdbffffff8402008dad6cd6c8360ffdeffffb77d0000079bded725293083341dffffffffffff
  | 4, 14 => 0xfffffffffdbf00000003001501001001000cfcfbefbefff3ffffffffffeeffffffffffff002100000000ffe74fffd9a6
  | 4, 15 => 0xffe74d6e8120fffff8c1300cffef7ef7fdbf5c52e52e87710000021000000021000048820500000300047529339b7c9f
  | 5, 0 => 0xffffcffcffe2fff7ef7ecff38ac64c6481200000073ecff38ae74e7481200a0400640000fffd8ffffec6ffffff7ea779
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe700000000000000000000fffff000000000000e700000000000000000e0f80f80fe001c00ee7e007000e700000000
  | 0, 1 => 0xe70e70fd8f1c00e00e0070e0000ff03c0f00e70e70c1801c00e00e0070fffff00e0070ff00efff007000e70e70fd8f
  | 0, 2 => 0xfff8000e0000e0000f8000001c00e00e3c7ffffff0003c0f000000000000ff000fff0000e0ff00000000
  | 0, 3 => 0xe0f80f800000ff000fff0000e0000ff0000000e70e70c180fffff000000000000e703c0f1c00e00e0070000000000000
  | 0, 4 => 0xffffffffffffe70c180000000000000e0000f80000000000e700000ff000f8e0000e0f800000000ff00e0000000
  | 0, 5 => 0x1c00e00e0070ff00000e000000e70e70c180ff18f18f027000e70e70fd8fe0ff0000000000fff000ffff00e70e00c000
  | 0, 6 => 0xe700000ff00000000001ffff00ffffffffff0000000000000003c0f00e70e70c1801c00e00e007000e700000000
  | 0, 7 => 0xe00e00c000e0000ff00000e0000ff00000e3ff1ff1c38000000e700000ff00000000001c00e00e0070e0e70ff0c180
  | 0, 8 => 0xff000f800000000000000000e0f80e00c00000e700000000e0ff00000000ff18f18f3e7fff0000000000e0f80f80fe0f
  | 0, 9 => 0xe000000000001ce7ee7ec1f0ff18f18f0270e0ff0ff0ff8fff00e0003c0f00e70e70c180ff00e000000000000e700000
  | 0, 10 => 0x1c00e00e00701ce7e00e0070ff000fff0000000000000000e0000f80000000000e7000001c00ee7e0070ffffffff0000
  | 0, 11 => 0xff000fff0000ff00e000000000e70e70c180ff0000003c0f000000000000fffff00e0070000000003c0fff0000000000
  | 0, 12 => 0xe0ff0e70c18000e7000000001ce7e00e0070ffffffffffffe0ff00000000000000000000000000000000000000000000
  | 0, 13 => 0xfff000c3f0ff00efff0070e0f80f80fe0f00000fffc3f000ff1000ff8ffffff00e0070e01801803e0f1ce7ee7ec1f0
  | 0, 14 => 0xff00efff00701c00e00e3c70000000003c00e31811813e0f00e70e70c1801ffff00fffffe0ff0f80fe0fff000fff0000
  | 0, 15 => 0xe0ff0ff0ff8000e00e70c000e0f80f80fe00fffff00e3c7f1c00e00000001f07f07f01ffe0f80f80fe00000000000000
  | 1, 0 => 0xe0ff1f80ff8f00000e70000000e00e70c000e0ff00003c0f00000ff1ff8f00000000000000e700003c0f00000e700000
  | 1, 1 => 0xe0ff0ff0ff801c00ee7e007000000e700000e3ff1ff1ff8ffff8e00e0070000000000000ffffffffc18000000e700000
  | 1, 2 => 0xfff8e0000000ffe7efffc1f000e7018f3e7fffffffffc3f0fff8000000001f00f00f0070000000000000ffe70fffc180
  | 1, 3 => 0xfc00effe0070ff00000eff8f000000000000ff00000e0000000000000000fffff0000000fffff18f0270ff00efff0070
  | 1, 4 => 0x1f07f07f01f000000e70fd8fe0f80ff0fe00fffff00000000000000000001f00ffffffffff00e00e0070
  | 1, 5 => 0xff000fff0000ffff00000000e0f80000000000e00e00c000ff18fe7ec1f0fffff18ffffffffff18f0270ff00000e0000
  | 1, 6 => 0x1fe7fe7fc1f0ff00efff3c7f00e700000000ff00ffff0070e000fff0007fff000fff3c0f1ce7e00000001ffff07fffff
  | 1, 7 => 0xe000000e0f80f80fe0000000e703c0fe007ff8001f01ce7e00e007000000ff0ff8f000000000000ff00000e0000
  | 1, 8 => 0x1f00fe7f0070ff00000e3c0fff000e700000e3ff1ff1ff8fff000fffc3f00018fe703e7fe0ff0f80fe00fffffe7ec1f0
  | 1, 9 => 0x1f00f00f3c701f00f00f0070ffffffff0070000000000000e01f01f03f8fff000fff0000000000000000e3ff1ff1ff8f
  | 1, 10 => 0xfff80ffffe0fff00e00e007000000000000000e70e70c1801c00000e0000ff0000000000fff8effffe7f000000000000
  | 1, 11 => 0xff1ff1ff3fffe0ff0ff0ff8fe0ff0ff0ff8000000fffc3f0ff00ef800000e0f80f80fe00e3ff1ff1ff8fff18f18f3e7f
  | 1, 12 => 0xe700003c0fe0f80f80fe00e3181ff1ff8fe0f80ff0fe0fe0ff0ff0c38fffffffffc3fffffff00e000000181e703e0f
  | 1, 13 => 0xe0ff00000000e0000ff00000ff000000ff8f1f07ffffffff000000003c00ffffff80fe0f1ce0ee0ec0701ce7ee7efdff
  | 1, 14 => 0xfffff000c3f0e0ff00000000e0000000000000ff1000c3801f07f00e0070ff18ffffffff00ff0000ff80000000000000
  | 1, 15 => 0x1c00efff00701f00f00f3c7f1fe0fe0fc070000000000000ffffffffffff000000000000e0f80ff1ff8fff00efff3c7f
  | 2, 0 => 0xe0180ff0ff8f00000000000000ff1000ff8fe3000ff1000000000ff0ff8fe3ff1ff1ff8fe0ff0ff0ff8fe0f80f80fe00
  | 2, 1 => 0x1f00f07f01ffe0000ff03c00e0ff1f80ff8fe0ff0f80fe001f00f00f007fff18f18f3e7f1f07f07f01ffff0000003e7f
  | 2, 2 => 0xfffff0000000000000003c000000000000001ce7e00e00701f07f07f01fffffff0000000e3ff1ff1ff80e0f80f80fe00
  | 2, 3 => 0xfffff000ff8f00ff10000000e0ff0ff0ff80e0ff0ff00000ff18ffff0270fffff00000001c00efffffff1f00f00e0070
  | 2, 4 => 0xff000fffc380fffff000c18000ff1000ff8f1c000e7e0000ff18f18f3e7fffffffffc3f0ff18f18f3e7fe0ff0ff0ff80
  | 2, 5 => 0xfff0003c0f1f00f00f007fe0ff0f80fe0fe0f80f80fe00e0ff0ff0ff80ff000fff0000ff18f00e0070ff18f0000000
  | 2, 6 => 0xffff0fffff80e0000ff00000e0f80ff0fe0000000fffffffff000fffc3f000000ff13c0ffffff00f007f1f00f0000000
  | 2, 7 => 0xe0f801803e0fe0ff0f80ff8000ff1000ff8fe3ff1ff1ff8fe0f80ff0ff801f00f00f007f00000ffffe0f00e700000000
  | 2, 8 => 0xe0f80ff0fe0000000ff1ff8f000000003c0fe0ff0f80fe00fffffe70fd8fe0f80ff0fe00fffff00000001ce7ee7ec1f0
  | 2, 9 => 0x1c00000e00001f00f00f007fe0f80f80fe0f00fff000c3f0ff18f18f3e7f000000003c0fe3ff1181ff8fff18f18f3e7f
  | 2, 10 => 0xfff3c0ffc00ef8e007000000ffffffffffff18f3e7fff18f00e0070fffff18f3e7fff18f0000000ff18f00e0070
  | 2, 11 => 0xe0f80ff1ff8fff00e00e0070e0ff0ff0c3801c00e00e3c7f1f07f07f01f000000ff1ff8fe0f80f80fe00e0f80f80fe00
  | 2, 12 => 0xff000fffc18000000e70fd8fff000ff0000000fff000ffffe0f80ff0fe0fe3ff1ff1ff8fff18f18f3e7fffffffffc1f0
  | 2, 13 => 0xe70e70fd8f00000e70c180e0f80ff0ff8fe0ff0ff0fe001cfff00effff00e70000fd8f000000003c0fe0ff0f80fe00
  | 2, 14 => 0xe0f80f80fe0fff00efffc1f0fffff18f0070ff18ffff00001f07f07f01f01f07f07f01f01c000e7e0000e3f81f81fe0f
  | 2, 15 => 0xe0ff0ff0ff8f1c00e00e3c7fe0f80f80fe00000001813e0f00ff10000000e0f80ff0ff8fff18f18f3e7fff18ffffffff
  | 3, 0 => 0xfff000ffffe0ff0ff1ff8fffffff8efe7fe0ff0f80ff8fe0f80f80fe00ffe700000000e0ff0ff0ff801f00f07f01ff
  | 3, 1 => 0xffffffffc3f0fffff00e0070ff000fff01f0ffffffffc3f0ff00efffc3f0e0f80ff0fe0000fff000ffffe0f80f80fe00
  | 3, 2 => 0xfffffff0018f0003e7ffffff00ec1f0e0f80f81fe0fe0000f800000ff18f00000000007f00001f0ff1ff1ff3fff
  | 3, 3 => 0xff00efff00701f00f00f0070ff18f00e3c7f1c000e7e000000fff000fffffffffff0ff80e0ff0000000000ff1000ff8f
  | 3, 4 => 0xfffff00f000000e70ff1ff8f00000e70c180ff00ee7000001ffff00fffff000000003c001c00e00e0070ffffffffc3f0
  | 3, 5 => 0xff0000000000fffff18f007000ff1000ff8fffffffffc3f01f00e07f007000e70000fd8f00e70e70c180e0ff0ff0c380
  | 3, 6 => 0x3c001f07f00f01f0ff000fff0000e01801803e0fe0f80ff0fe0000ff1e70c38000000000ff8f00ffffffc3f0
  | 3, 7 => 0xfffff000c180e0f80f80fe0ffffff18fc3f0e3ff1ff1ff8ffffff18f02701c00efffc3f01f07fe7f01f0e0ff0f80ff8f
  | 3, 8 => 0xff18f18f3e7f00000fff3c7fe0f80f80fe0ffffffff0ff8fe0f80ff1fe0000000000000000e70e70c18fff00e00e3c7f
  | 3, 9 => 0xff1e70c180e0ff0f80fe00ff18ffffffff1f07f00f007f0000018f3e7f1c00e0000000e0f80f80fe001c00ee7efdff
  | 3, 10 => 0x1f07f0000000fffff18f0000e0ff1ff1ff8f1f00f07f007f00000000000f1fe7fe70c180e0f80f80ff8fe0ff0ff0ff8f
  | 3, 11 => 0xe0f800000000ff00e18f00701f00ffffffff1cfff00e3c7fe0ff1f80ff80e0ff0f80fe00e3181ff1ff8ffffff07f01f0
  | 3, 12 => 0xe7efdffe0180f803e0fe0ff0ff0ff8f1c00ee7e0070ff00e18f3c7f1fe7f00f007fe0f80ff0ff801f00f00f007f
  | 3, 13 => 0xff181fff0200e0f80ff1ff8000fff0003c7f00fffff1ffff00e70e7000001c00ee7ec1f0ff000fff0270fffff00f0070
  | 3, 14 => 0x1f07f00f01ff00ff1ff1ff8f1f07f07f01ff1f07f07f01f0fffffffffffffffff0000000ffff0fffff8f00ff1ff1ff8f
  | 3, 15 => 0xe00e00c000fffff18fc3f0ff000fff00001f00007f3c0ffffff00e0070ff000fffc1f0000700703d8f1f07f07f01f0
  | 4, 0 => 0xfffff000c1f0ff00efff000000e70e70c1800000f000007ffffffffffff000000fff3e7fe3f81f81fe00e3ff1ff1ff8f
  | 4, 1 => 0xfff000fd8fff18ffffffff00000e700000000000003e7f0007007001801ce7e00ec1f0e3f81f81fe0fffffffffc3f0
  | 4, 2 => 0xff1000c380fffff000000000e70000fd8f1f07f07f01f01c00efff0070ff18ffff3e7fff00e18f0070fffff00e0070
  | 4, 3 => 0xff000fff0000e0f80f80fe00e0ff0ff0ff801f00e00f007000fffe70c3f01c00e00e007fffffffffffff1c00e00e3c7f
  | 4, 4 => 0xe0ff0ff0c3801c07e07e01f0fff8ff8ffe7fff00018f3c0fe0ff1ff0ff8f1f00f00f007ffc000ffe00001f07f07f01ff
  | 4, 5 => 0xffffeffffff01ce7e00e3c7fe0f80f80fe0ffffffffefff0e3ff1ff1ff80ffffffffc3fffffff0000000e3f81ff1ff8f
  | 4, 6 => 0xff00018f0000ffffffff3c0f00fff000007000e70fffc3f0fffff0000000ffe70e7ec180fff80f80fe0fe31811810200
  | 4, 7 => 0xe31811813e0f0307107101801ce7e000000000e70000c180ff000fffff8fff00efff007000000ff1c380000000003c0f
  | 4, 8 => 0xffffffff0000fffff18fffff00000fff0070fffffe70c180ffe70e70c180e0000ff03c00e0ff00003c0ffcffeffeffff
  | 4, 9 => 0x18f0270ff07ffff01f0fffffe70c180ffe00fffc00000000ff0ff80ff18ffffc3f0fcffe00e0070e0f80e00c000
  | 4, 10 => 0xfcffeffefff000e7e000c1f0ffe70ffffd8f00ff0000ff80ffe70fff0000fcf8ef8efe7f000000003c0ffffffffffe0f
  | 4, 11 => 0xc3f0ff000fff3c0fff18f00e0070ff000fff0000fffff0000000fffffe70c18000ff1e70ff8f00e70e70fd8f
  | 4, 12 => 0x1c00e00e3c7fff000fff3c00e3ff1ff1c38000e70e70c180000000003c0f0000000e3c7f1ce7ee7ec1f0ffe7effffdff
  | 4, 13 => 0xff1000000000e70fd8ffffffff1c3801ce7ee7ec1f0ff18ffff3e7f00000f80fe0f000000003c0fffffffff3c7f
  | 4, 14 => 0xfffffffffd8f0000000f007f03001001000ffcf8ef8efe70ffffffffff80fffffe7efdff000000000000e0e70ff0c180
  | 4, 15 => 0xffe7000e0000fffff1813e0fffe70e70fd8fff18f18f027000000000000000e70000c1801f00000f0000ff00018f3c0f
  | 5, 0 => 0xffff0ff0ff80ffe7ee7ec1f000e70e70c18000000e7ec1f000e70e7000001f00007f0000fff80ffffe00fffffe7e0070
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 648 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 648 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 648 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 648 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 44
  | 5 => 533
  | 6 => 2832
  | 7 => 3329
  | 8 => 599
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeee4101ed9dae1c6d3e070a9d33ca78acaa71f2bbfa62e3db65ba696b6471d7797b0a1d691517d6a90a54b4b8aed896982aad153820c7b927f5f54a878fb60a770b9585a6801273a6631783660b22c5b5e2ea0e057ad519e53fef16c457338db3f91f1ff3f2fb0103de6df6037946bfe3145f6b62e67188229a3c84226e0ce031cca696f1c44cc05173b47f514eb85e10f6fffed0c13e5180b75ecc10ad840ad085fa2bf06cf7c7f0220e8bf01c56b36
  | 5, 0 => 0x15a6bfff1596df6f15081128142b5e6113a11b2512e25eda128af71a12627837123dc77211fcca9a117b335c10c7898b10b5400110b1653d10a3c2bf0fe541cb0fb018c90f7c97ce0f5607d30f4dc5140f3d20e80f1fa23c0e90ba800db1e9710da160380d53bf380d03edfe0cc5be830c4d62d50bf1e54c0b90e4640ae447c00ac2181d0a1bd75a0a0db2cc09ddabc40908614708f4e55b08e9d11308c4a73908b33b860898e37707e30e7007d418fd06f786ca06c0195106759b9205d7e32d04ca98a504c0fa5404a669e904985086043d86ca041beefa0338b148030bc81f02fc3e7f02e354b502d285e802797fe2024357f700933d0b006dfc06002726fd
  | 5, 1 => 0x2b1526fe2a953e782a9205cf29b5fc9429758a6c28a403082880f5a528717ef32844888e27818dc726f6e38526edbb3e266c6d642643064225a6343c252b4f0b2502a75524e5eb2224c3822a24b2546c23f3f9f92286441d224b974120ea3ffd203afcf61fc95c141f77e1391f334dbf1e5bb9a51dec94281dd3e4871d52091b1d0bfdf71d0735b41d0391f61cdbff821cc811a11c8b7dae1be8c0321bc82e911bc034da1ba20fc11b6a83e91a077bf219c902ef199c7a031955940919536ea5191254d618c09f19185b08aa181c819f17ccf6c217ac8932179e2d4d177a9966163ba3401623c0c01620b3d415f300c015eee67015e08bcf15c5afa015b1d447
  | 5, 2 => 0x43780c77430f6cc34274c1974229ded141ebfe6841ddc84d41c0e6144114798b4111ad56410720f240b559014096e1af3ee1b2493edf6bb33ed5a6be3e55fedf3d38a32e3cabb4b63bec9a933bc9e3f63b8b31a93b7270cc3b1476243aee69573ac30da23a76c6c03a232b0039fcaf8c39d99a5f39804748384a5a40381ac3093645ac1b360e80d235bba56934dd00423456ce25343eff41342bc13d33d0425833b03feb33950318333c782d3309ca2a32fd5f7731ae1f11318b1cb63185d4a53162b440314c70d630a84b962f85125b2f22627c2ed572f42ecf46162e5328d22e3fa6b72dc4076a2d68a4202d1dfd322cfd79612c4a8b2b2bf4cd462b8f1a61
  | 5, 3 => 0x5b9650855b7024cc5b617c995b07a5145a9a09a45a7754465a33f70d587a0ea8586ffdf8583b334357ff36ea57a7355856906d8356276564560adcbe55d21658547cbfb854700a9e5412892b540b270253e99d3e53438fb65235803151d6ad7a51b6dd86515e36bd515d1526510d6a7650b554b15005f19d4fef8c244f9fb2f14f949ea94f8cd8b24ec1dc944e94a8b84e8906564e512e334dd25b2e4d4bb54a4cb9a0b94c73e3274c2b410d4b9c5a9f4b0f653e4b05ad1a4ae30359495bcac74892f96f4891c75f4813597647f91b0b47b5dd054703821a45d431f8458ee7f4455a288045435fb444db15b24493eedb44876f4d444f88cb43b3827c437dd2a9
  | 5, 4 => 0x74cfc6037455f2f8739408e9738444da73527de5730569c072f4ca9370d021e66f5238ce6f2833846f03853f6eeb3f646e7cf2736e4a46f76dcdcbf46dc3ace86d682f5f6c19151b6bc423956bbacbc06bb362cd6b474cbf6b36f3b96adea6716a8271fe6a083bdd69dbb2f169a35b1d66d14da366a27983667e9d62663ff5926604b1ed65f6ff006580468864919d5663fc839b63c30b8563b9a20a63ae5f8c63ab81af636d095462e510ca62e4d5a962941ba46289e8c161eb99b461d159b96183fca96155d33060b249886077e5725fdc432b5fbf4b595f65aa145f3756875de747825d4808455d018e005c738f325c5264185c0470e15bfa25215be75271
  | 5, 5 => 0x9401e96690e618788de093578d8493488d7e021f8d138a6a8cd74b698cd4dc7d8c80012d8c77ff328c091ce48b7f18c78aed89698abb383d89f1941589e2ff4f89bb879487b449c98736e360863fa19986060fb685d7ac7684f80fee8473bc7b837bb11b833d87788280ad4e8263560681c865a181a9fc768168f25c8136415380b421798051ce5880123fba7fda3ff37ebf299c7e94ca3c7e4b52fb7e093ef97de7b0ec7cd0c41a7c975d8c7c88cc577c749ac07c1e49f87c114df27bb498677b6aa3da7b0735e37ad9b6687a29546c7a26cfa47a23358679c3490b79b1cfd0794b577d78fb60a7784666af7808314d770093dd75e293a4754c9782751a5106
  | 5, 6 => 0xb468333cb3e5eca9b2e782e4b2d3d0e6b22ad112b1cf3606b1bed313b19dac77b13af845b115fd04b0e8a04eb0871315afefc75fafc77c6faeba01a9ae957af5ae53d00eac8bcf7cac853668abef3f7cab623ee0aabf6d45aa3dbbe2a9d31acaa989a389a710a61da69eabcca68d770aa5ee271ba550ac21a441177ea4142728a34cfdd8a3373027a24d1814a1bde18da167c7e5a0d1302da05e23d4a0429e87a03b0f369ff653799ef6778c9edae2429ea0fcc99e816e199e3f48119d3b3b199d0809a09be2c8e29b7df7809af56ab599fa92ff99c4242899290c2299094dc198518f59982d6d5d97b9f7eb9665b9da961c452b95b9aec895a9cd50949e32d7
  | 5, 7 => 0xe66532dde65ed03de624191fe47beaace2e023bce1c926efe0dc13d4e067d8c0df2adbc5dee4ad51de919c0bde04d3a3ddf22c22ddcda6c7ddab8085dc779037dba4dbd8db997f99d9ed626cd941b296d764c0c0d6e2c853d5e04d10d40e7a35d33ca78ad3258730d1fc4c2ad1208871ce7d1264cd47c14ecccb287bccc95ca4cc807a10cac3b0b3ca2e8e9eca0a726bc86aae33c6aa6996c6861e8fc5af482cc4c8deefc4c3b8e1c40d7355c32775d0c1bd91acc184968dc0fdaf62bfb7cf05beb55ed8beaa4397be4c6bd6bc9fa927bc8113e1ba2ebafcba2ab5d2ba22c3dbb9c229d9b9065809b746ec6eb6c2cb28b685c139b5f8ecddb5de0b6db5612a9b
  | 5, 8 => 0xff9b6012fd3fc9d3fbdf4d27f966cc39f6904d92f5b5c740f5848dc3f3bb4fb1f39ec30def0f0106ef009b65ee58865cee4d957ced93d415ed556806ed42c085eb26e45fe9cf67bce9158543e88944bde83820f8
  | 6, 0 => 0x35a9919034abdc6034978da03343bea03307991031fab5e031f6e7a030773d902fa11da02f53f7802f2e5b202d6fffd02a877cd02a534e202a35f7002a1e049028c5b7c0282bed4027b87e4027175b5026fbc42026ca623026bb60d02673f7e026602320249dc0602488100023c20fc0231bf310211667a01fe76f801ef387001edf62001e5bb5501d5f9a901c0212101bebe0801b24279015bab37014e4d7501266bf1011dc9130116355f010bc76b0103a92500e78bef00dbe69e00d2c4d700cf3ee700cae99100c78cfd00c3e97c00bf18a70090f86400682979005cd36c005a5bc7005725cc004c81e600412c3d003ca43e00391bec0037f77100092d05
  | 6, 1 => 0x719d7b5070bccb8070a19b706d92cf706cc847a06c1c99f06ac1d8506a3123306974e4706870a5f065d6f640658966c06572a01061f874a0611f652060d1ece060b8415060b316206057a0605faef6805d4608f05c9a25905c8263805c7a4b105c54fb805bced9205ba879b05b45f7305a36bc505a01b6105849337057ea8750575d8280566de44055e02ad05551237054b22c205190d70050b83ff04e72a1d04e466b604afd77304aa9e7704a90d6a049d69d2049cc704048acab804892e2e047b85640438fa7d0436cf890427d723041f31ab0413730104100dba03ed7a3203e5779903e1a0a203cdafc403b34bc003a9ed5e037f04f5036d095003643885
  | 6, 2 => 0xa4c889b0a42f4950a3ffa2f0a3ee6050a1b307709f2870209e8ea2909e587c709dc8f2809d9ee1709cf589909be471009a9f76109a3c79009982feb0992267b098a3f7e09899dfc097bd7d109730f74094f8f9c0937f7050929baf6090fc5e1090d490e090b18bf0909b52108f7f14308f4e55b08de962608d7f62e08d4800b08d3f90108c89a8c08b9506408b0cfc308ad8d2608ad139f086e73e5086de259084d505108390a050830c1c00825ce0e0819ffed081994380810810107f12b6607f0940f07e82c8807e42a0e07df752f07d7ae0307c9396c07c440f6079606e50793ae6a07936aa7077295350755190c073aaeb30737ed1e072b87450720ad8c
  | 6, 3 => 0xe600e2b0e4dacfa0e33c7b90e2146200e210ba20e11c1f30e075e0a0e05b78f0dcebac60dc59d9b0dc001ce0dbad6300db8b46f0da39ff50d8621160d66e7e60d5d91090d227c4c0d1b33590d15d59f0d1234480d0b0dfa0cfc3bfd0ce9246b0ce813cc0cd656920cce80a90cb46fd70c9d9f8b0c9485630c8cc3580c89158d0c6b7ce00c4514960c24d9120c1ff9310c0de3a70c00f4630be81d540bc500b50b9b427a0b8541d60b82daa70b6ea8850b6539cb0b60699f0b5490d40b418fdd0b3f3fed0b3a88980b2ce6710afeda940afc32dd0aed3d650ae006260adfb4ab0adea1590adb1f390ad773f10ab2f3da0aa1a23b0a86407d0a58559e0a533d69
  | 6, 4 => 0x1109283610fd3f1d10e7a1df10e6ef5f10cd6cd710c7817110c2846010b97da610b5a70b10a4d315109beccc109911fc1064c20d105da049105cc027103f4ee5103446541024c86a1013dbbc100fad0a0ff8a4e80ff12ad60ff0ac860fe2b1ac0fd165370fcd43470fcca3cd0fb71aff0fb606520fb1193a0fafd49e0f99214a0f97cacf0f8525610f8447f00f7cb1ed0f7c97ce0f6ea3620f6b3e1a0f66ac310f6577740f56ed810f5613730f4527f60f3aec1d0f27dc140f24e3ce0f1d4ad60f1987610f07a79a0efd143c0ef6e5330ef542660ef3d79b0ef05e6b0ee990ab0ee5ca8d0ed3b1560ed338640ebfeafd0e9fc0db0e8ccaab0e6c4d7f0e64ef48
  | 6, 5 => 0x143a5590141601a813ffed7d13fe5e0b13f2ead713ed5b6713ecc98413d74fd813d4f77313cb905413c79d1c13c438e313bde72613a11b25139c418c138ceb10137e9da8136a73ad1362d0481356364c135518c2134f1d07134ef33313485429133a31311322afe81321f2df131b153c131893ac131418ed130689de1303e0231302971b12d4703812c16a501290715a128e1422125769d1123ed038123a8f93122141ae1216ea1b1213a1ad1204e72a11fc008e11f6914211e4e38711df3b1f11d2d0b111c42a1d11bc82c911b6969511b3f3e411a9344b1193653e116e72a1115f17881156fb5e11507585113fccd311246da8111e0dc0111911461116a194
  | 6, 6 => 0x180ebea817f65a8a17f4e1cf17e79e1d17ca082f17ba9f931791727b1787c7f1178028051777e00817730a7b17644e4e17599cc2173f0b251730681416e1a58416d6d09316ae45c616ab8c8d16a617ac16a5ad6f169bc20c1695d3cf16922da916904f3f168a6c9c166570ab1664cc1e16597d231639e49c1629c7e816222926161daa8e161c34951614f4731603466915e6266715e4775815c9fa5b15c8eab715c8335515bdf7a215bb274b15b2028b15a7968215a29c41157526dd155e02fc15516398154770a9153d1f101532be62151500ff1508fbc91504f3d614f6b44914e97cc714c6ead814becdc714b98a9614a34e53149c27ce14631a97145e3fbb
  | 6, 7 => 0x1c9c49da1c8b64771c7d73901c69b91f1c577aa31c1d713f1c161e611c0316c31bc9faa71bc843411bbc11431bb8cb861b9e927d1b9d785c1b5ed5021b2c5fda1b2be0f01b268c231b1503341b0ff15e1b0c8e961b086a1c1affc6121ae554351ada713f1ad56e621aace10f1a9f3f621a7b17761a5a354a1a555b2e1a5063d91a4407641a31e8b61a11bc051a00b99319ffecea19f9994b19f8904a19b9c86819a4c6871996d3a0198b6f9519876c8d19650277194286d6194225d51937ac2e19166ec1190edb7318deba4d18dc110018d9880b18d0e53c18c8c27d18c74daa18c6fa4c18b1214318af80cd18788c4b185ae16018405eba183d5a6b1829c7f8
  | 6, 8 => 0x1ffcf73c1fe5a0601fd28d8d1fc992ac1fbc85101faf840f1f84dab71f7006e31f6b90551f63aeb91f601c511f56e7231f4529981ef76f771edeee741ed0a59d1ec054711ebbd27d1ebb20f51e98a3b21e8f4b3e1e8c28661e892e481e732f6a1e6309661e4ca2811e4065cd1e3e8d5f1e1fb9291e1bca2a1e16d6981e129ae11e10b40d1e107f601e0ad4be1df7a2e91ddd0f901dd2af5a1dcc85551dc733b51db81a871db5b3771db03ff61da98e371da48c7a1d9f4e0d1d906ddf1d8b0d301d7610dc1d71da831d2d55d31d1080691d0f1aa71d0e3fd01d09c9651cf969bf1cf0a5c71cd71b6f1cd1319f1cca05801cbca1981cba08191caa99e71ca58c69
  | 6, 9 => 0x235d55c42356c79723527517234f8756234999c52325228822fbd3c722fa6cb222f9de8222f7085c22f32c9722dc5eaa22d0072922c7f19f22b4741e22ad4b28229ff869229dc84b229dba24229a6540228b8b782262f71a22546a99224d687c224d00f22238473f223769d3222f5fe522253f4c2211dc572210cae92210453422057d7b2204d48e21ffdfe821f40ce021e7779121df3d1d21dc9dde21a3ed8121a1f8a62190ac8b217bb614213714652130f676212b78112124ded2212365142122892f20e90f5020cbc85320c3fe2c20be615920a29580208e6874207577d2206359242053a7252044620c2039fdd72024b760201efaa4201533ba200d05e5
  | 6, 10 => 0x283dca84280e72412803efc827ffa89227ece47227e6357527e02ab527df923127d9132627cad47a27b1c87627ad6f2427a74a732790f31d2782f9482739b4f72733a62a2730559827215a2d270e39c92708d87427056fc92704f37226dd07d126ca9fac26c5251b26b8bfe5268b436d2672637b26718f03266600d02609ea4f25e0e3a225df42df25b63656259ae111258dd428254f9c34254f1b30250d452525007fbe24f7fe9d24e40f3b24d7236b24c1e72e24b5e40724a45c3124724ff0245773762452e902244bec262445ca24243ca4822426b6882421b61a241e87be241c10242417a42e23f5ee3523f3e2b623e0dc4c23bfc57e238021082374b284
  | 6, 11 => 0x2bb1f83c2baae1882ba848fd2b86667e2b53ab262b4fd7bb2b3f77e12b3d971f2b36c5f32b3163af2b303f5f2b2b48092b0f4bc92adfb05d2ad2490e2aab87c52a9ff9ec2a96b8872a7da93b2a6597972a4a3a172a3e830729fda68b29fd757229faee4a29ecb6a529eb175529d149bf29d1482d29c76ddb29c6a07a29c4b9f829bcb7a129b512f029b322d129ae1bde29a8454229a7721529814ba02979221b297542682962d77729612a7f295d640f2947683829359374292f2c2f290f353328ff34bf28fc70ce28e637a928d6889328d4c34828af9de728ae58f328abf00428a916062884ead12871f43f28682de22866bf562854193c284533b4283e9d01
  | 6, 12 => 0x305c399b305a96ce305382673034f1e7300bb6f83008d22f300858b62ff7f0fd2fe98dfe2fe2e0532fbebee02fb703142f9aacba2f81b6a32f71415a2f5e739b2f202a982f0e5afd2f0d19732f08f45d2f0639c42ef458bf2ef056112ee4e7f82ed593102ecf46162ece18e22eb2619a2e9f17e82e2837842e0635a42e00aea42e00a7792dec41802dd6ffb62d979a2b2d882c942d80ed182d6109ac2d59daea2d4ef9dc2d4ed0932d2e298d2d0dc8ac2cfe401e2cfd1e302cf6ecc32cec6a962ca7cc942c96010f2c7461632c6fe6122c6da0fe2c6ae8512c6593332c6187452c5485ed2c5066a92c49c5072c1d0b3d2bf9805c2bedc5d12be796c82be5f3fb
  | 6, 13 => 0x340d192a33dfa9b133d88edc33d11c9533bf6f8233a6ed973397d6b43387c5c4337a72733378123f336650fc33641e9c335b417133297e8533259e9f3322ce803322bd363309a5be3301f2df32fc7e7c32efc8ab32e3492232db49ce32d838b332c24e0632826ce3324cd03e3225c40a321aef6632124cbd31fca2f931ee5cae31ecb29231e308e431da0b8531c3429f31b4a30431b1dcf831a79607319e6c86319dee29314806143134b3183134931d3132d125311f4b19311c452330fd1f3730f1b7ed30ef297f30e488e530dc2a7930c7870c30c2e3c530bbb4ab30917807308b69d1307d889d3074cf013071efea306ac46530667d0a30636c29306213be
  | 6, 14 => 0x37d1bf1f37ca208637c800363793ffe7375455dc3751e60737463042373fd449373d468c37359459372e3f1f37237f1b372290a03719312b3719068f3716361f37030d0736fe038736e8bf1736e659ed36d19d7636d1397b36d097e236d02bb336cfc44d36aa7700367749ba366a65143667ddf43649a06936369b913631bdba35f6973735c3942335c133c235b54f503596a62c358b12733588d3843577aeb3355e4378354bb67c353f8b26352f74943526b3d8352403bf351fba7b3515229934e8206534e70c1f34ccfa1334bd92e334bb8ab434b9efcf34ad37db34ab647b34ab512834a29ea53476133534736aa63456a4b4344e166f3442e4b9341fc34c
  | 6, 15 => 0x3bce38183bcc4b8e3bc953873bc46c163ba93e5a3ba67adf3b7ee5f73b735f023b5c06d43b565e153b4632583b3e5a343b1ea32f3b15d3d43aef69c83aed69dd3ad26cd13abd96653aaaf6cd3aa4fdab3a953e0f3a9453573a8b73bd3a80d3c23a692f043a57a61e3a31872b3a2e16e53a21850b39f45ca439eb566b39e8f93c39d2981939a841c4398be7a83980deed395baef2394ad98839452d34394245c3393817b13932ec553926420739166fb838f8067838f6e0b538e65bd038c471a438c2cc7738bb5a6238b82f2238938049388c3fca3883b06c38824fe53855448c384d4572384d05313827ec0238235e01380356213802995b37f9327437f2c065
  | 6, 16 => 0x3fff77f53fc6955a3fb9c1a73fabcd883fa5c9113f858bef3f57f7b33f57540f3f36a4ad3f25fd303f0b3c833f0a61633f09e0e23efae8b23ef984803ef0b1b43edf6bb33eb82dbe3eb752293eb1d0ec3eb0c1813eaa3cf63ea5079d3e973a643e83483b3e7a81b63e6edb873e61a9c13e5f9c3b3e5988c03e5784793e3e7b3b3e26d9273e25f51a3e22af993e2010fb3dce3aa03db000a33d7b1e3a3d6eb4d03d6dd10c3d4337b83d3b1b283d3574583d3209773d2d97a93d22d0e43d17eb203cd5bcbf3cc096733c8519613c5ac6be3c5a5e5c3c44e3653c30ab273c307b343c2a6b353c2882643c25f26d3c256e5e3c1a933f3c0a0b453c07217b3bec5ddb
  | 6, 17 => 0x44059e3843fbe58b43ceee1b43c3ff0943aebfc643acc15e439282f34376f873435961484340eb6f4334ab18432b8de142fbfe6c42ec7f3c42e96a1842cfc30942caa9c642c4d29242c49e3442ad9c6542ad6a56429c4041428b92a64284ed86428154b442806d864274d13142735199424195f5422ec1864229792a4215edb141c4846141b73a7241826078418204c7416f45d8416c130a415f6cf5413356b3413302214131514e413051204126cadd412449ab40ff1b9840f82a6a40f389d140f05e0d40d08b8c40d0761b40b4f8dc40b46f8240a55758407d3fb64078ce6c4069b35f405416994044b4b0403af123403223df401fce324012939f4003ad2e
  | 6, 18 => 0x482a79834827dc2e481df1fe47eb6a7f47e414ac47ce33d947b4381647ab3ae647aa58c947a07f49478dd2da475cbafd4747c917471894994711a02a470cb0c54700357946e4f04246e10a0746dbc8ea46da71fc46c6d65b46b7520f46b4b09946a5e8284690b5cd4684bc8d467f70b3467ced9546735fff466fd1f2466c14f1466acee746666427466496c5464ca0114632383f46273b96462231d945c47e2a45854c7b45627d32455e4f4e45500c93451864bb4514a8d54514342e4511656944f32bca44e14f6c44d7932544b70f6e44acea604497fc084483c67344794abf446ef7354441125a443e78e9443b556a442a5fe444149dfa44129f9044095bfa
  | 6, 19 => 0x4dc98a5c4da7af824d9cff984d947f0c4d8f7ec04d8edfa44d7e79804d7343fc4d731dff4d4b7c964d2870a74d1aee6c4d0196dd4cfccec74cea02824cdcb9fd4cd2c47d4cc46f9d4caa6c484c6847954c3323e94c2e47bd4c297e9e4c287ba64c272b804c1e258f4c0ddc814bdd91b04bda5e6b4ba4300f4b91f7b34b856fb84b769de14b5e51484b506bbd4b42e60a4b2e63d64b1fb7d84af740144ae5bac34ae3c8134a93f82f4a8c18c54a35c0054a33750d4a0086064a0026a449f9ffd949eef86349973a2e497e06634974263349534563493bf4dc4926b510491d12f948f4fcb248b5483948a0cfd24888ac14486a44ab486a1f47484819f3483ee036
  | 6, 20 => 0x51f4784f51ea6e8d51d6cfb351a66436519de970518a1b895184341d5166821451660cb351551b20514d96cf513e3bb6513bbf2e50f7622850e4481950e013e250dfc20250be3ba750b98cc050b075f250a93eb7508cbf0e5073df6e5061d3b2503cf41150350d14502f7e02502e5936502540ab5021f8ef4faa861b4fa4fd2b4f9c84734f942bb74f769b294f5195e84f3869254f2eee1a4f0be4c34f0a2b684f02fe524efbee5a4efb904d4ef82bf64ef442cc4ee4194c4eda9b204ed09ba44ec461ce4eabc8c54e944b3c4e9145904e8841214e7691934e6c95d84e664e5a4e57c79e4e512e334e237eb04e0155e44dfdded34dfd3ba14ddfaacf4dd0b26d
  | 6, 21 => 0x564090a7562a5fa7560e102d5602dcce55ec053d55e32f6355e14a3055d2e52a55c7140355a88e4555a8392155a19758558f423b55719a6d556b1f005563a202555984d15552451a554cf0e85544fe19553d5531553bf73c5524963255239fa45522b67b5515128d54f6b5bf54f46c5654e86e7654cd661754b22ba054955f8e54721198546d7cbd544cbfa35446ba035429044154059ec853fedf8753fa739153ef233053eb7c5953a41bed5399d20753986ab7539644fd533a4bc8531845c6530923a65306671752fa2f8052f119db52e306df52b18414529e82285292eaea528f9d5952570c55523d80975218d4675216040d521566f55215329752059fe4
  | 6, 22 => 0x5b233d465ad5f2d75acff8145abe5d3e5ab12b455aabee535a94b8185a6370cb5a5e82a15a59ee845a3eef845a3605d15a048db259ffe42e59effd2659efac0559e8d94359c2f9d9599a622a599658e75966aa67594edef559356f4c58fe999158f9470658f183a258cf44e258ce9ac658ca526f58a625035890299e588c893f5881a3d7586c445558696f1a5861fc1b58505c76580cc3aa58060edc5803b6ce57ec096e57b26f0a57a97b6257a9318957a6f274579c845d5797b04b57916ce1574d9a4f574952a55743c5bf5730b19a57283818572238c057090ffe56ed9aa356b1778456906d835680f200565fac87565b55415653778c564ffeff564852af
  | 6, 23 => 0x5fc6fe295fa5e51f5f91754d5f86de965f7eed995f66f0715f3c4d2a5f3c4a0f5f25f5325f19bb5c5f16df6a5f113e545efb1a7e5eed18b15ee95e3d5ee50ada5ec32f935eab866d5eaaa8a45ea19efc5ea128205ea0c26c5e972abe5e8f61065e8b8a475e7b0b0f5e3f23fd5e3b543e5e301ff55e177c725df43f4a5de7f38a5dd190ff5dbb3c575da858db5d9354315d8ac5d65d73a3ea5d4e779c5d4c5cf45d2144ee5cd31a215ccca9bf5cb4d9595cb1fe155cad5ddc5c8cbea55c7cf9a75c74c7f15c6c8fa65c2e81195c28048d5c2756425c19b44f5bf22aa55be80f765be65a895bc9a7b85bab6fd25ba5546d5b96db935b83730e5b7d72645b77d5d4
  | 6, 24 => 0x63c52cec63985745638e5c0563834aa4635eace16344006763413494633a23ae632ead1e632c34926307a40662facecc62f6c82162f60e5762e5c87162c7ad3b62a76b72628b67746286edd2626d4939625554916241f7e6623aa4966223b133621d6e0f620c3fce620218776201fa3e61fafc5161e846bd61e031bc61a2ee256196194f618c12ad617ef1b96179bfff616b3f4f616579f3616540d0615f47496156ca1d6155da826124a68c611f8b66611ba7c461100f8360fe64b060fc880960d49b7d60d2c97660bbce73609c9406609bf915608dfe8960868aa2607a6724606dc5226053df7a603d6e5c6035c5c46033ea3d60255cad5fecdc525fcc15c3
  | 6, 25 => 0x675d858e672e08166727b37467266f7e66fac10066ee779c66e844ae66e44a6966dfd5d566ce27cc66bf861a66ad06a56679c769666ae84b6668627f6666ec98665ee8f1665a1bf76624a083661766a565fd309065f7c3de65f5ecd865e438b465e101e665dbf46965d496fb65b9daa065b1557d65ab544c65964ad8656b5a936565eca5655fd599654887e0652fbb60652f91cb64fe0cb964f2f41164ed5a0164eb336364da829864ba1bf664b67aa564b2aae664b1929664acc25264abb7b6649b1acd6499ff80649413f6648188f4648096516473d134646ff962646849d4646477466452eee4642726b464201dfd6406658a64019edf63ee5ec863e5f3f1
  | 6, 26 => 0x6cf0f5c56ceb68816cdb474a6cbad70c6cb2e7f36c9dde1f6c95aec06c8ff32b6c8913746c704b8d6c69a3436c61a16a6c49263f6c1f6f1f6c1e71dc6c1bce1e6c056dbc6bf9ec0e6bc526326bc314c86b7a466b6aed0ee16acc82b86ab2153b6aa388ba6a95a49d6a7cf2f76a74f53b6a72144c6a680fe76a4f6f0d6a498d116a1c13bd6a0d657f69e54c7b69d2b22069904ec9698937a269863286697677fe69749347695e75cc6955a7af695412c2692916cd6925be4068eeb9bb68e3de9c68c1f05d68bb12ca68aff65468aa0679687f97a8686f9e9f6841b73f682f3045681f3838681b6a536813814167e4729e67c8ca4667ba3fd467734ea967719b95
  | 6, 27 => 0x74063a1873fc4c1973bbee3f73b2edb67397e23873903bd3736bf3b973585820734084b1732961fb730f599072f93b2672f3ad0c72ef6dca72def06872cbc1a672b0ab217259e28572593bdc71f2137671d6dff1718fed1a714ac7827142219d7141861d713e6a1870f383eb70ca546270c44dfb70ba012f70b2861270503e9f7043794d703567c2700ee5936fd531076fd325c66fcdeb496f8ed2476f6102e06f1c4c896f04f4606ef76cc26edef6e96ed892096ece717d6eb3793c6ea6c4f46ea242546e32df4d6e02eec26e0189a76de07b1d6dd9640b6dba02206d682f5f6d67ebf86d60f0766d52afa36d3ec6326d307fb06d19a2926d1524fe6cfc0826
  | 6, 28 => 0x79fee0cf79e4bae379e34a6179d12bb3799c9cfd79994ea479861afe798306497980286c796d1b9c79630c42794cf5e479363c5078eb28f278e412c578aca76e78a91a2778a442477898807c78960602782b7f6f77f781d077f46e2477ea519077df86db77d02c0b77ca18af77bd7eb3776db15b772d50a8772d09ff771085f377067bfd76f8dfbf76d77d6c76d1129176c4582a76bd00e376b9bd6d76b2909c76b0c7f176a43af4768dade9767ccf3e764d3db5763d976f76306e1975e880d375ca695375693d5875485841753cf35a7537e3e275370b7774fd753f74d2db4074c8331174a416de749862967485b8ed747bb666747a456a743c5e517436c14f
  | 6, 29 => 0x8061f0328016b6c2800ca1d17ffb56707fe779b67fe581c87fc5fbea7fbdf00e7f954e637f6c39c97f2d73be7f2cd48f7f09a2087ed8d15a7e981b2e7e5dc07f7e29268b7e29266c7e2588eb7e11cb8f7e07b0f47def16457dd9dd8d7d7c07117d5383257d52a2627d4a436b7d433eb67d3628a07d2f7c617cf641ec7ce4510d7cdd8d557cc43d5d7cc0f2277cb729807ca423e57c6917c67c3a45e37c38b94a7c2cfebf7c259f5e7c1e93c27c19adc17c0adb997bd89a3f7bd83eff7bcd47337bcc9cb17bc810ba7bc0abe77ba3b2187b91d9b57b5e71907b5237ba7b44caf47b1f5bf77afe445a7af264757abfddae7a5d67197a41d41d7a3212567a0eec32
  | 6, 30 => 0x852dfc93852abfdf8508097c84fccbd184f6370a84d4a97584c3a2c184ab786284940186848abfbc848aacba8464003e845c1c89845349ba844d273d8447a75883fd562083d0876a83b9ab6183ae4e8683ae4b3c83a276fb837a8c6f835cad80833bb76a832e4de483204094830a564c83037f3782f3d21c82e5430282de378c82bd546a82a092608263b918825fedf38257aec4825785378249f23482079cb081ced83881c69990819e4ffe8198377381834ff8817baadb8168b03581563fb78142a7d981373456811b2e7a8118945d8112208e8106bffa8100c93180f7171f80f6c9b580de36de80d6d68b80cee8b180ce064080c4698980ba614480a7c6db
  | 6, 31 => 0x8b42c62c8b3c72368b19c4cb8ae668e28add80f58ab604f98a923fdd8a8cf2808a7088338a666df48a6445c08a5ee92f8a5986378a4f99288a34f76c8a19a66b8a1072118a0a542789ffd24a89fd17fc89ec9dcd89df78ae89d05b2389ca590689c9c80489c90a8089adfb7c89543260892c1d2388ea9da388c93c0688c7ec8d88ad08a98898bcd5888fc5b7886f191988699665882b26f6881ee51887faeba987dd8f9b87dc4ae38795d83a8765a6d08744cd6f873ccfb187191cef86d5b20b86c5e43386b95c2186a114d686865812865d3e2786416226863fa199863a51db8632a04e861fbfb185d1583e85b60a1985b2a1f285a94745859ab80e8596cd25
  | 6, 32 => 0x93413019933aeacd9322c32c931bb6c99302000492ef6b8a9212309c9206db7191f6ac0691b8c62391986c85916c311a914b1dc6911ff8b290f3eca990d44b9b90d0378190c646169087c8b99070b4e6906fb5cd906cdee09056a9f09048907f9034f8158ff85b3e8ff2b3db8f7d1bab8f596c018f493bcf8f2e72e58f21857f8f0a748c8f047b098ecc877a8e99cc058e95d4188e8fa2cc8e7e49a48e6acb518e6a85208e2e38be8e17e3008d9e27018d8921b38d5f40768d48816e8d3f8ccc8d1edf1e8d06f1338cc727558cc4c2c48ca844928c9c0abc8c3cb53e8c286b1b8c1a86b78c0b847c8bda49a38bbb52678b8de4ab8b8ada468b7eaaf28b7d9322
  | 6, 33 => 0x996a3ace996996b499660bf599494fbe9920dd669902d057989e508f987461919852c3d298281c749826a2b89813528b9810571597fbfa9397e223a697b842da979d0c5e979ba7b79750c06f96f3fcdd96eadadd96e6aef496c146bc96b0156196a5b6769697b6c1968bd8ff965dfc629617cd3396053d6d95f51df795e48bf795d7bec695d1064095ccefb295b40de495aaf77c957fa17a957dec5b95778ec8956a186395468c6b9528e2419528711d951a037f94f0b34294d6079494b173ea94abc9269493d865947b3909947799c7943f272e941965bf9410a41c93ea353193caa97b93a9b87293a4b7de9383cf31937e5f7e93728e47936ac6cf934285e8
  | 6, 34 => 0xa040de02a03e25c29fd4fcf29fd0ebae9fbed0f49fa110549f6427a59f5b97d89f204b0b9f071d109ef163e69ef061859eec85b89eccf3839eaa44479e9df9609e7f07489e7313019e6e1c509e5f7d4b9e5dea249e56fc499dfc17a19dca5ceb9dc48e399dbd0ddb9db222d89daf83b79daa22c09d9c073d9d8270899d6c85dc9d0740479cfc2e2a9cea49f89ce976949cdd57e49c96154e9c60bce39c3345509c1e77029c17bbb89c15e17b9bdd08fb9bdcd2899bb68df79bade9d99b4366af9b41397e9b3b96c89b1496d39af2a3719adefea89ad4709f9a7feca59a503e589a43384d9a2379f899fb25d999f1c9ca99d9d1cd99b6e46b9997cbea99858bcf
  | 6, 35 => 0xa77709d8a6e7f153a6db9d0da6d02a43a69db4c1a69cc21ea6692588a65df9d9a65706daa61cceb8a608e170a5f01424a5d51ee3a5c1ad00a5bac3d3a5b9ed9ba5ae868fa597a1b3a592aa2ea569d298a555d1d0a54526a1a5230b71a5219aefa5057be4a4f726ffa4ce80bea4ce52f1a4a10bd2a4297980a41fdceca409ce84a405e6c8a3fc5d89a3f5d67da3d95ad0a3a28fa7a38c6cf6a3820f24a37ebae6a369fa22a3593a05a3558638a348aebba2e8117fa2d223d8a2be8da6a24f97f8a210aa10a1f80dfba1b3f9d2a183cadea1796cc2a17203cfa1698f59a135e729a11f8ea6a105edc1a0d18d9aa0d167b3a0b0186aa06b6b98a048e404a0411300
  | 6, 36 => 0xaeec9bcaaeeb4a30aecac903aeba01a9aeab3a64ae65d834ae57b51aae5078c5ae2c1596ae2a172cae1e8aa7ae1d15d4addee2eeadb569b6adae7e87ada63642ada209a6ad70d8e4ad43057dad428a59ad354227ad05d2f0ad05a1e3acd99b96ac9ab39cac91ebdeac8f35faac8e1bcfac637b96ac2d654dac1ef04fabf3f16cabd8a58dabb80fd0ab924043ab746aa5ab1b77caab04bc9eaafeabb2aac4dd94aa6ee141aa4ba25eaa456aafaa125d11a9e0dc83a99e75ffa9909607a989a389a9523908a92d66d3a8fc3611a8e62d9ca8dcb9b7a8d110fda8b3a965a8966c90a870a461a8657494a85c13d5a83ab70aa7f1a1dda7e488f2a7c7c383a7ac9b9c
  | 6, 37 => 0xb8739cbeb8660bb9b841e606b7fc5a3bb7e82a09b7e69520b7c52642b788427ab7476d72b73cf322b72e1988b63ea31cb6174544b60746b8b5fe7579b5d94968b5c2bce1b597d6c5b57be5b0b574c2ceb56d631bb5437567b5353504b4ff5fc1b4f46ab1b4c90822b46466ccb4546c7bb433f8c4b3f1a035b3a386afb3667e10b35a62e7b2fe1adeb2f251c9b2da0ebeb2c5af1eb2a340f6b228fbceb20ffef5b1f2c0d4b1ebc14db1dbf2fcb1a61208b18c87c6b1733969b164717cb15e8999b12a73a9b11fc2d1b115fd04b0f45aa7b0f34086b0e6686cb08e38c5b0512c3ab03a9b5baf7d2637af70e26daf62e7ccaf226316af137e07aef1a4b7aeed0fc3
  | 6, 38 => 0xc011822cbff80c48bfec80b1bfdd877fbfb865a4bf7d77bcbf5e33cbbf517fbdbf33facabf019966beffe612beee04c0beb18aacbe859d09be72e87abe6c0c53be68a8c4be48ab41be02f3f5bdfbcec7bddc8ea8bdb325e5bd72eacbbd6e6387bd42ac9cbd1530febcf58462bcb5f9c4bcb3df96bc9f2c84bc8ad4b0bc896e54bc795ddabc6db2d2bbf33c58bbeb47ffbbc01f92bbbc7503bba98ab6bb9183c2bb7fc143bb7df9b0bb5c098cbb41dff2bb251300bb151a64bad4ba80bab4343eba8b433fba4c9ed3ba33e3fbba0abab5ba029545b9f439cab9e80509b9bf75a4b9b8183ab9968a82b9474c6db9213961b91a75eeb8c7173eb8b42cebb8839246
  | 6, 39 => 0xca3cd449ca267033ca1d01f3ca084bb0c9995479c98f8f94c9683370c9465d40c91589c7c8c388dec87d0e7ec8396520c816b9b0c813bd00c80f6476c808a81fc803b5f7c7a024e5c734c2f1c7323d1ac70c3cc4c6a4b97ac6795b8ac6720935c63c33cbc62b88fcc5be3d33c589989fc569ffc6c557db1bc513a0e0c509e8cfc4eeb73dc4ed6a73c4ed44e1c4e6d6e9c4c768eec4ae96d6c4a9c33ec4a108f0c48883b3c45ac750c423c07fc3f45333c3ba7026c3573493c3296543c322c399c261cffdc231b1bac22ecf92c21ca144c203810ac1d26feec18ca59ec14adc72c11d43c7c106616fc1000481c0a868f1c07ba8f8c05fca4bc036effbc021bcac
  | 6, 40 => 0xd2190398d1db8c06d1d95553d1b1dbebd16d35a7d15258e7d124be91d1068301d0f39c2ed0c1b6a5d09ec943d08d860fd0338f3bd02c02fdd028ee2acff37626cfdf196fcfcb2c9ccfc8eff6cf994254cf87845ecf64d69ccf5bb899cf5277b6cf470967cf443756cf24d02ccf22b637cf0a6badcefa14f1cef8b4d3cef032f7cee14481ced4b4bbceb83689ceaec82ece5ac68dce1b7673ce0ebd00cd949270cd83bbb2cd4efa9ecd187533cd104485cccddad4ccc1f3d1cc9bf2bccc794745cc700ea1cc466437cbe5364dcb9a1ff1cb939c0fcb91379bcb51fd04cb4630ebcb17fcf8caf61291caaef39dcaacd43fca8b2709ca81f258ca71b872ca592964
  | 6, 41 => 0xdf247d40df14ecdbdef5075fdee105dfde53d5edde4beef0de49e8d2de38dacbddafc359dccb3a10dc9d38fddc941b7edc8903fcdc6575f9dc3643bddc319114db1403dadb0f660ddae1cbfedad26d52da40b17cda383ba1da12e848d9f9fb5ad9b594cad98d7fbdd961b0c2d8ad2698d87ce742d84a56e9d845f524d838383bd7c82a11d78489b0d77ca662d7578617d70860edd6d090d1d681d093d652a91bd61d3546d61cc4d6d6014fefd5ec238bd5d6d97cd5a93b61d5718239d5301c3fd51f2d11d4fbd21ed4f3c4e7d4b5188ed4917f9dd42f64bed40a7088d3994c93d391e44dd3879b2dd362520cd31fe5fed300c007d2a7c8f6d2746b7bd219ed9b
  | 6, 42 => 0xebe74499ebcb1564ebbab5cceb98608feb75d562eb6741f1eb0e8ebbeb0c2808eb01a236ea93c052ea176e26e930db06e92f85eae914ca07e8ee8000e8afa549e8ad889ae84ff7aae81b6f8ee8175ee9e80d1b7ae7fdbafbe7f44a52e7e8b314e7dcc4aee7cb59bee7bb9b19e7469a8ee73b1e58e72629d4e70f557ae6a8395ae6358a2ce6262370e6130b0ee5e94cc7e5d6cabae5b4834de56dc9a9e55d9c3ee5016f38e4cca1b0e4126924e40567cce3ea70e2e3d7087fe37ff921e37cd778e37a83dee3592adce30ba50ae2d5c112e2879c32e23631f2e1909c65e17cf3aae16458afe13359dae1270714e0f01039e0e24857e0806ea9e074a129e01e65cf
  | 6, 43 => 0xfbeeab8afbe97d11fbc0e108fb2a67e5faf0e79efadf2febfaba10cbfaaa05b4fa872d69fa70e26afa702963fa6a5cf9f9cf1915f9b4ac62f9a6daa1f9835780f929c71ff85db49af7d63f89f7840b79f7516bb8f71769e2f6bb5865f6a70d7cf6a54ebaf640d3e6f634631ff6021a1df5a8f427f59d454bf5767007f5740a0ff55f304bf4d5a115f4b1393ef4a48d41f473ffdaf389f601f2de0f0ef2c3f6c9f225f39bf17d1e6cf126dde3f0d53b2bf0bebf06f0a82380f09dcfaef058d9c2efe62411efca198eefb538bcef7727a5ef6efa32ef0d67e1eebf7402eea2a6e2ee7511a3ee6ac156ee562b19edbe0260ed9dc072ed8e8333ed7ae889ed058d70
  | 6, 44 => 0xffa3c156ff096c5ffec5ebbbfeb509defeae66dcfe1452b3fde7c9c7fdba7997fd84f86ffd44c1e9fcebb45efcb18230fc8c96b5fc82b88ffc7b7327fc02cecf
  | 7, 0 => 0x371b09a036321e0032dcdad032a86ae032a424402e42d5302dc9c3202d7e51b02d338cd02ba592d02a7bb830298e12a02930657028e48480271efe8026b43b20265ec6202463e47022eafa3022ca7f902210919021bff8a021bcc7002196a26021787e802134d7001eb76ea01e9c0c401dfe0b301cd4b6401c7bd4b01c289d901c0e06601bb2cb601b60d15017961310178a5970167dd250166af5f012ea781012d94cb0118105d0104396600ed4cdb00d67cf900d64fc300c2468b00bcc88900b5812d00af072100ae95180091a9e3006e43f5006a567d0059445400503e4c0048bc1c003a22ac0028ecd30023a49b00161144001528ba0014ac100010041b
  | 7, 1 => 0x68e12b9068df5b6067e92390674bcee065df0bb064bc90706459c410630021d0628affa0620bd3c06201c8c0612365d06058e7306057a0605f6b71805de5f9d05dba0bf05d82c6c05d78d0e05c6c8a205bf0a7e05b78e4a05b2eac505ab6a7705904e060583d111057823330564049705406a460532d2370523a06c0517e2030505d3fe04fa6d9d04ee3f8804e72a1d04dab32c04d064d104cf548904cbd04b049fe583049749370489cb8d047caed204734679043aed2d043137f10414a8770405c0820400d1a603f53a5403f28e3f03ed92a803e863b503e0152903ddb4b703d7b77d03d42f3f03c81b0f03c598cf03b1b85b03af162503ad58cf0388a777
  | 7, 2 => 0x98a34cd097b206e097a53e009772b59096d9aea09691cef09646595096007a6095b18e8095799bd095537f909521c5709426d5e093db6800931d26309313f1d092f65e9091a04a8090422d808fbb0f208f88e9108da1c0108cb9ce108c6990308c04d1d08bd92c008a584ed0892763f08915f04088ec9d50883b66b086093bf0849753608262b40081475360812e9d208028ac807f9c36c07f8a01807f2e66c07e60fd707983db60758d0260749dc200742b3f4073325e0070d83fd070bfb8c070b6e270707a92a0702eb1b06ffc3e206f34a7f06e4120e06e0c14b06dd0edc06dc1cba06d1ce7d06d1977a06d133fa06c5f4a106abd1f106a3527606993a6b
  | 7, 3 => 0xc11c00d0c0ce0890be81d540be71cd10bdf8fea0bd45b7f0bd38b9f0bd00f4f0bc598650bb355150ba8a9e60b9e8c080b8e7acd0b7b5f890b70e1e80b66943c0b64c0700b5d6d290b56d81a0b54099e0b49b0210b45d6cd0b30233b0b24a2690b1e8d490b18300b0b0965080afaed940af2840f0af1588d0ae95fc10adb1bc30accf95f0acc9fe20abcdec70abbb47e0aba57dc0aa39de10a9cd3050a8dac0c0a75aa570a6f545e0a6b59eb0a6346a50a533d690a52f1e50a51d1c70a4ccf3f0a3643350a2d480b0a2c4ac90a2632930a200d4a0a0eeb570a01adfb09dbbd9309d41c9d09d0162a09bde8e109a8b188099c5f2a0993718c098c84d6098a3f7e
  | 7, 4 => 0xf4d50c40f44efe30f2eef5e0f05699e0ef660410ef2837c0ee047db0edabba70ec37ec90eb8d46c0e99059e0e86711a0e75a5650e68f5ce0e6698180e61175a0e5f28150e5d667f0e5b61820e5350640e49c99d0e499dbe0e4468b30e41de8b0e2d42160e08f7eb0dfb61f70df6d93d0de9ba4d0de050250dde4b6f0ddd55340daeef0b0d9a0e580d8e646b0d8147990d6a41550d4c56d90d4b6ee40d37803a0d2562560d24a1b80d235c840d0593ff0d036ca80cfdf2310cf8593e0ce813cc0cd6fa8f0cd494d50cd3e9650cd020e50ccafe550cbb9b490cb2e1170c9328990c8fcf4b0c8e99850c7a40d30c6522a70c3025590c2d1daa0c23ba7d0c1f09b3
  | 7, 5 => 0x125842a7125667471238304e123727b51223cd30122391de1206bfa51205153611c9fc5911ba315111ad2124119a205711967b201194d57e1182c6e9117ddf40117b60471168de381158bc8d1138b0dd112ec5f5112e072910f945ef10f5763010f31c5810ee709e10e7a1df10d0ce6c10c7913810bb35d610ad274410ab151e109959ad10987933108cbea210873aff107e292e106e2b611056c74b104dd56b104a60cc10494ce710391595102c9f82102627e0101cf310100e76b81000623e0fff297b0ffe34a30ffd599a0fdb63180fd8b3870fd1d4910fcf05c80fb89c5c0fb19ba80fb172a50f99453c0f8f22d10f8e768b0f86cbb10f5e8c8c0f573c4f
  | 7, 6 => 0x1585bdc915736fd7156d65df15653d6815613a26155737d0153d41e0151d51991512d6d01511f02a150dfc8014fbddd214e6f9fa14df93dc14d4f99914cd083e14c1c47914b7c4bd14a6a65a1490fea91484e41f1483e2f61472d776146dd678146b8672146907d91460b592145be6f1145005eb144ddb3d1425a5261424dfc4141f8fdd1410a82113fda56313f3fba013ec0a3313e4a61a139e8f96138f9406138d8775138401fd13693ac81359c01c134502531344de6f1332ca01131968a61300569312fb13ed12ed65f812ddad3012dd98a112d6319e12d14cd912b6212112a9da9f12a6ab2412a5b21f129b11251288b046127f9ba212724685125abdad
  | 7, 7 => 0x18786d7f187627b3186e6627185dc3e8184e84e3183e413118287b19181b6ec81810e1801804d3f117fa190117f65a8a17f3f6b617ec8ed517e17fa417d900ce17c5c23717be0f8e17b2ae1217b10efc17919cb61769b970176707ad1763035b17531f2b1747ce401737fa6517340f391714a0de170329a0170095b516f8c3a616f1fadc16ed2f0316c4ecbb16a7a1ad16a13f01169c9370169a70831697e19f16979efd16942b501682538b167ebc1d167d5873167b9a00166b912e165fb78c165c8824164cdf491635ced6163155ae162c9eb51629dc5716202697161b6076161a0e2c16093ec015ee518115c9fa5b15aaf6f5159b56a6159b4cde15930133
  | 7, 8 => 0x1b6b542a1b67bfdb1b5deaba1b5aa7ce1b2e99d01b22957d1b0cee2b1b0c122d1b086a1c1b03e9781af426b81af080381adf0f301adb9ef91ad58c451ac426e21aaa63a81a8db47d1a8c40601a812e9f1a7cb64b1a654b0e1a5c9de51a57e9971a3f93451a3c6d051a28899f1a190bd81a09085a1a0397ba19f1274919ed676819e4b47719dee4d419d7f86119d6e25419cd5f5419ba77fe19b9c86819b45c2419a911e41999832f1991f46c198a85341986d798198257a319729319196926bf1968ee0f19570811192c51f619264f941922e6ca191c880718f7b2bb18f4e10a18f4153718dc110018da7e6718ce2c7618ca460c18b26e2218a297e518917f94
  | 7, 9 => 0x1eb8c1751ea89fbe1e9a33da1e82e74f1e546ac11e4065cd1e2f7dc81e28fef71e282b9f1e2098c81e0058df1df5c4f81df3a9141de527be1db583401da432d71d7fe65b1d64beba1d51cc141d2710f51d134ea11cff836e1cf9bf5a1cf95bda1cf457251cc999b01cbc6c011cbc51791cbb6efa1cab58431c90119b1c8d91dd1c88149d1c73f0e71c71cf231c6c72b91c6b45051c54452b1c4e86941c28c9991c247dc81c1284641c0feb111c0987401c06ee511c0377111beeb9a21beeb5211be441041bdc203c1bb8628c1bb6643c1bb3f4791bb028501ba9074c1ba767941ba123781b9b06e31b972a501b8f4bc21b8240731b7f86eb1b763bbc1b756820
  | 7, 10 => 0x21cd2b2721c1edf721c06e8b21b82f64217426412171d80121701c68216845b421677a51214d3e85213b8299212934402118d8ca2110166e2102b3f420e5768320da045020d4f75e20d35b4c20cb0c8a20c4fae520bd045520b871ce20b45b6820b14afe20aa522b20a950f0209a73f82079f9a7206d00e32059c65c204e5a73204cfb9c204bf7582048352a20476526202b40b22029d5db2016bee31ffe152d1ff874121fe9ee101fdc62ae1fd910571fd7cf621fd17d591fcf4aa11fcef5c61fce16b31faf4e611f89a9f81f76f96f1f601c511f4ee6cd1f46511d1f45831e1f25bb281f1979851f0bdb381f0257501ef21b201ee3e15a1ed2c8e21ebc9cbe
  | 7, 11 => 0x24ffd71f24ecb71b24e845e524e3b32824d5ba0324cb8b5524c09a2b24be376824b28a9424aba18624907b582485e17f247870ae246f838b246a0b8a2465f4e22461748c245e90e3245dbecd245a4333244c723524427dee2436d282242a74e02409454b24057d1424034990240171f623ef534823e95a4623a5adf2237b121b237396c4233bab0923329fcc232a91f52320811e231e048e22f55be622f22a5922e3617622c0922a22b12ef022afc1f522a940eb22a39c5a228741b92284b333225fbea4225d60d42254b62c225227cd22516e3e223cd0d7223769d3222ed71a22272e9b221bd38f2210453421e3ed0d21d8db4c21d64afc21d40fbe21d28361
  | 7, 12 => 0x289d79c228992b9b2898a3ce28717ef328708577284533b42841347c283594dc282e0aca280dc94b27e4949d27d0218827c003a927bf8f032787b39d2776dda52773e4862718f8a727183f2d271793b9270e890f26e2372a26d54f2426d203a726d06c1026c958ff26bb68d426b622e0269d04852698269f267979d226512a1826451af0262615ab262499502618d4662613f6fd2613f5a225fd7cc625fb5ca025e0c43c25cd4ba525c92d8825c7bf3b25c7b42e25c5d19325c57df725bbaabe25b7586925ac9a2d259e58a9259918d02597e269258f134525836aef257d5d36257d279f2579fcdf2579079a256c718c25613c15254920962525ce5d25029ba3
  | 7, 13 => 0x2bfc03b82bfb4c212bf3edcf2bf2514b2be99b302bdaea362bb167452baecc1d2b93415e2b8ad2742b6ae73c2b55b7142b4f10092b4d82e32b411ce62b3e9fc02b351a482b32ee6b2b32a9b92b3290202b0c54332b08aee72af833ed2af6f1b32ae6153f2ae3339f2adfe0252ad5ea142ad101ba2abfb8822abf74ef2abdab9c2abcc0e92aab3c312aa950482a71985b2a5af2ea2a53edc62a4d834f2a41149b2a335b0a2a20277c2a1fbbbc29f1b85829d6735129b3ef0e299d5817296cb28e294551f0292cb8d42920d6ee29095e47290449ee28fd6a1228f2496d28e9e51228e8dcd028e1c7af28d7154c28d427a828c3a7c328c348fd28c08ef928b7dffc
  | 7, 14 => 0x2f775b232f63e8272f6289282f3d7c162f29a4ba2f1fdf042ef590472ede5a1a2ed6755a2ecd445d2ec2c0172ea3657f2ea15e5e2e94ca4f2e91ec2b2e80ed852e65c3952e4778302e46958b2e43e3382e37ef832e2cb24b2e28a2bd2e20d5562e1d68462e1add622e11824d2dfd8d012df8a9bb2df3eded2ddbe4da2ddb02bd2dd5e4112dcf806a2dba570b2db5cc462d9b9f0a2d99ac852d882c942d7c8d392d5792d92d5352e92d505d862d4ca52a2d476d832d3564552d11b3fb2d0b08af2cfd4cb22ce31b062cb5531d2caa7b6b2ca651be2ca5acfa2c9c3fd02c7c6fca2c6cf80f2c64bf532c60eef42c3a514c2c35d6762c0d41422c05dd8b2c01dcf1
  | 7, 15 => 0x32f1cf6732efb38032e95e9632e493e132dfb21b32b0148932acc09d32ac8e81329947b8328aacd032887c6f32681bf4322ef9de32251c2f321b134a3214238831eb022d31d5479631a81e13318eb2df316e3c87315de65d315c3807315abc0a314cda8c314ad4c63147e82f31345a30311cb02b3112b11d3107d3ae30fab30230f28d1230ec4ec230da716d30d3ff1530c0b0cb30b4684030b123c5308ead5a3082ffd1304cf6a4303ac8283037a380303247ff302f8f99302b6e7b301ea91d30108d352ff39f242ff00c9c2fef7fd32fd90f922fbe19942fbca8982fb342932fa9bd1b2fa75c792fa732f32fa0d4092f9ebac62f99f59a2f8dba172f867018
  | 7, 16 => 0x365b88e6363c2f18363a4c4c362670f83622fc1e3620a030361a875c35d892fa35d0dada35c6f3cf35b9820e358af98e358ad93f358231293578c84e3576bc213574f6883564cd08355a85df354fafed3548a1e8353ffe89353f36783535d36d351848913509393735017f8434e70c1f34e6f5c334d3ff5234c7ce2534c3851934b3dda734b1600234aeaf2434ae4d7b3490cfe2348ee9a33487b4ef346c0f7e3457b94234541424344e166f341c5d5034107d4b3403b3df33df7b7b33c1281c33ba9fed33b8069c33b2c29e33addc96339bda7233929a5c338c9ad233641e9c335a9b0e3344a17a333fecef3331c9d2332ee49d3326806b33036e7132f5b1f6
  | 7, 17 => 0x3a46f6ad3a446c543a4153e53a39bf7f3a2a98543a2a36cf3a2436063a1fbb5339f6d3fc39e8f93c39c454f939c22cbe39bb472c39b3d94b397c92923977cb6c39737e13396a8d0e395f96ae395baef23910511538f9c94538e99df938d2815e38c12eb938ad22a83895e653388ed17438879a07387d4d373872f208382d8f77382a570f381516bf380acf453808745f3805db1037fde1a637f2c06537f131a537d110cf37c08b4037aba67c376a4f69376907f13765534837515c20373e7ec637318594372c6018372a87ed37223166371fff31371bd76236fc90e836f1a5a336de3aae36db17c736d9930836ca91d0369528c336936f6836817d763675237c
  | 7, 18 => 0x3da22b0c3d964f053d927cff3d71fd593d6b71c53d5db2783d5625a33d51cce33d5058033d4d12c53d4337b83d3a511c3d3209773d1d8bad3d1bf2473d1a06643d0e5bb43d084ce73cf600ea3ceaa2313ce794db3cdcff4f3cd4cbae3cc98e253cc144633ca6a33e3ca233863c9d398d3c9c966e3c7ebbf73c7ea6153c7bdb083c7923253c71b2763c5fea2a3c5d91a83c5cd0913c359f823c33c6be3c2865463c25f26d3c0771773bed95723bed0cbb3bd43d0c3bbeecf43b7827f33b7296e23b6671ed3b58f2743b27d3a13b2508f73b1ca3af3b0fb5c53b01a1ac3acee2773aa36a393a9deb413a906e1c3a8927f03a8574b63a70e42a3a6372fa3a573108
  | 7, 19 => 0x412ab64e40fd5c8940ee780340eb971d40e7045440d9ec8640d79020409d7388408d53e24084ee9340811af040710ef0405e4b8e40381d4a4027cfa640221f2640063302400008423fd6cf663fc6f07c3fc572b63fac07783faa646c3fa428c93fa3e6e43f9f06203f8bd5363f82dc623f73c4e33f5a970a3f51c0663f4b062b3f313b653f14e4603f0d3cfb3ef57a873ef2c9303ee60e733edf6bb33ec4f5c93e8c6d673e8871a43e86d7a83e832efd3e817cf13e7774b13e695c5c3e51fe3b3e4848ff3e4480d63e4085f23e313e683e2a98cc3e294fff3e2424c43df2e6453decf3593de6cc3b3dded5bf3dca06613dc18b2f3dbc8e7c3dbc044b3daf5599
  | 7, 20 => 0x45661be64561370c455cdf534544968a453f5dcf45256a4c4514c0b44508ab2444efaef644eecb5944d8eb5a44d2c58c44b0b53e448b58424488eff6446609b6442dced14405bba943ff470e43fe0bf143f9671443f4158c43d4b83643cf42ba43c5ff0c43c5a5e043bba05e43a70ae5437f917b436a3216435ff13d43544842434d002343358d154334ab1843327a6c4329027d432588e843174d5442fd434042fc4e1d42f9159c42e11d4e42d0d54a42bb8ad942b685df429fbbee429bb670426dd9344258c7cf423f8f0e4226eed84224a1e641ffcce741d2554b41cae48541bf15a9419fa1554197cdb141953c0c41905702414e7062413c5285413bc907
  | 7, 21 => 0x4861424c4860e5784860daab4852601f4851f9d2484819f3481b7748481369714807ea3e4804f0f947fdb70b47e015e447d68e3e47c2ddf347c093684793c308478d5981478cd288477e23da477294e647520640472d13a3471cacd146f3f1d646e27c0746da15bd46d1c5f446cfadf846c6e88746c1b2c846a31a04469975ce4697f60b469151e14673feb8466217a9465ec409465237e94646e00c46423a06463df123463514bc46333b8c46327746462698db4623f1104616d436460863bc45ee74d145eb319d45e42abb45e428f445d1eda145bd00e645b2ffb845b2bcb645a8ed3e4595190c4591ff1b458c1b08457ce10245739081456cd12f4566e491
  | 7, 22 => 0x4ca9aba14c980e0e4c87034d4c70e47e4c63c6984c5afc6d4c4a69b74c1347ec4c0c8dca4c0485f24bef9b8c4bce85a34bc432324bb6a0f34b9c124d4b9779ef4b940b2a4b85183a4b7eba714b72af304b6d7f204b566d804b550f714b45bfcc4b36c4a04afcfe734aed9eef4ae0c4aa4adc05874ada370e4ac781234ac32b454aacdde34aac3dc34a8e4a264a8e1b0b4a810e024a6d38124a54c0384a13c16a4a06e32449d5d9df49c53bd34993a7f0497d4df749693c0a4947685f493b37f7492a2f2d4926880b4925581149214ba6490997204904ab3748fdf2d748ee84d048b2d4b048b02b1148ae4b2648a98b88489e7dbe489636af488f5106486b9cc5
  | 7, 23 => 0x506c44ca5047ce89503c2b80501bb58b5013ea85500f9d4c500d7a31500c243c4fe884164fe10b694fc4320d4fb7314c4fb6c13c4fadd4194f8a3cb44f88446d4f85907a4f84e4414f7b2b5a4f47ef4c4f251f904f2308104f1c75a54f00c6d74f004b644ef8dc934ee29ddf4ee201a54ec079ac4ebf22c24ebdb7684eafe4014eabf50f4ea719c44ea2fe414e975a154e944b3c4e83672f4e5bc7d14e5a8cf94e4273d64e3bf0d24e31041e4e2ff7f04e270ff14e142ea64df9f4364defa2b84deb64974dae62e54da171e74d9cc2574d9b2ade4d74b9274d6d7cb44d4eb5524d3751584d1aee6c4d121f5c4cffe9fc4cd683a94cd1cbe04cba213e4cb3d44e
  | 7, 24 => 0x54bb755d54bb116254b83bed54b1cb6f548e179a547d82545424883753ed427d53d9ee5053a66d17539e2506537cbbfa535def0f535d66b75359b3fb534fdb71532e71fa530dd69552fe543752f219fd52e515da52bc8da352996d675286217852857735527805855270ec6c5266b942525dc76252551cba52368d015231b1b152277d2d522087b852162d2852084b2c52083abf5200f47051fb152a51e1ba9751db4f1a51da6cfd51cea8ce51c993fb51aee74351ac9de25194e40151903a3d5171a2a85148472e51451f3551111e3b510f7686510cb0e15104401150f73d0950ebcac650eb246750d022c950c6eb7b508bf3155081d65e5081680750756879
  | 7, 25 => 0x59da571959cc5eff59bf3e135982dca9597be0c1597460c85945debb59266e425922ec4659213d7c59166efa58fc5c9c58c94f5558a76e4c58994d45586c7a1b5867afd658612ef1580cf40057fa7d2b57ef3f8d57db40a857cefdf257c41e7d57a7ab865792d24c578258d057378c385710d0685707a8de5702d8b156ed834756abf8c15679d04356713ef9566c7680565e118d565a3d77564ff1ed5618a06b560d35e855f7ea8955eab2a955e7a0d655e3586255d9162255d43d0555c1015155af346c5582580355784b9c557784d6557334945571767a556da6c755676c7a556413d455440dc2553bc600553008295518170655073dee54f4926e54f1735f
  | 7, 26 => 0x5e2e8c975e2767d55e1f89135e1f58e85e1c8e225e199a5c5e0ae56f5e0044cb5df298bb5db8f9435db06d415d7eff865d6dc8875d4631575d40371b5d3d8c4d5d0c7e285d068fe35cf2064a5ccbc6555cc821375cc1f21a5cb8336e5ca4aaf35c9ba8d35c8e9f345c8c99095c8704475c6a4ea55c46243c5c36d60b5c2c90b25c2756425bfa05395bef74535babf8935b99d9e55b9966485b7860305b777b845b7342755b6f09f15b6d297d5b3983f85b3254e55b209b945b1b4a615b10def85b0dbc325b04d3015afa47045aef23a75aedf30a5aed0b785ae30a1b5ad8fd485a757c235a69bac65a656b815a5b59785a046b2659f0f96259f0e1f159db1ce4
  | 7, 27 => 0x61597ca76158df8f6142791d611e79236116bd496104a3fe60fd5a8260d465a360d3573560c7241260b7f97a609ba7106092d946608aaa23608a602b6088d7de607e89b7606504666061a65e605ea918605c2bfe603482b560255cad6013f455600e0d0060072bb06006ceba5ff7d54a5fef18d95fe54eea5fe1aeb85fdec53c5fcd3a315fc0114c5fa2262d5f9b06c75f8feac15f8fd8525f76b4e55f6bdcae5f670a5b5f66e6445f5e13da5f5247c15f43a0325f1e84675f1cda085f16df6a5ef7581a5ee0352e5ed2b4905ed1d7c75ec573c05ebaaa545eb499365eb20b5c5e8b96fb5e84def65e6b51f15e656a0e5e5e18185e538b465e50dfc75e4644e3
  | 7, 28 => 0x650c780065039c15650394d76502a58764ef0a7e64ec986864cae1ee64c949dd64b4a83764a8dd9c6499ff80649434126482b4d96461a285645d37e66459fc4764581fd0644545bc6438425e64326e25640c09c063f85d4063d803d463d0608263ccff8763ae5c0963ac53e563a5592a6388b72063663c906361de3f632afeaa6326e6f96311e731630785cb62f981c962e9c1c962ddcc1362dd74c862bc2e5c62b4f35b62adb27b62a0e5156261cfa9624c17726245d4796242ae60623567bb6226b0da62266e7c620866096205d88361f7222a61e2833e61db876d61d9161e61c5d6cb61bfce0461bad42a61b0ce8d6178d6cc616dfee36165648b615c9e95
  | 7, 29 => 0x68e6746468cd9ffa68c3f13e68c1954768b81a3668ae8ce66897617068947631687dd01668735896683607a268295b136825230067d44f0c67cad92e67adb0e367a7d460679b211f6795ef97677efbbb67796d5c677670876775010567729a9d67712e0c676ecbc2676e54196767de4a67287a976722ad006707a415670425a966fa36b566efb53c66e4cb6d66c18c7966c0728d66bb95fe6684cbfb6678e4496666173766606e586658320f665731e36653f8896653a3d96640f86d663ee7506624a08365e93dc065e34e3965d9faca65ca57fa65c04ca1659430b06575a4166564da556563e421655c4e5a653bb5a96524e8346520f4c66516eece6511f95e
  | 7, 30 => 0x6cb9423f6cb058c66caa7df36ca66d4e6c9372ab6c62464a6c4919c46c4819aa6c46273f6c419f856c24c4ee6c065c256bf497796bf39e8e6bb538396bb38dc86bad69396ba0ff156b9e63df6b98f7886b86d8da6b58ac7e6b5844706b0901346afb3f026aefe1a56ae687d76ad5748f6ac0491a6abf7fc56abc9c646aa08c5f6a94442f6a74f53b6a55e1356a53d9386a498d116a38ec4f6a18a62f6a161b426a0f01a369da458569d8a4a169d7167669cae70769c9e54d69c6108669bc6b266993f46769904ec96986c1e16986998d6983d67d697eaa00697828dc6977dba869658e9969506ea2693685706920629d69183bbd690ef2856907e8f468ff83c2
  | 7, 31 => 0x71f898b371f3012771ee52ba71e9018971cee00e71bb3e2371874d1a717d774a71541dde714ed6f0712765587124adf07114f9d67108289170e8ab9670d14bca70b84e04709c9fdc7096dd277090df7c707dcbb87050cc06704a6590703978877038048270322b67702759d9700464d16fef05cc6fe1c87b6fd9346f6fa45a446f6d0f5f6f658ee36f4834616f1f7e7a6f1b4ff26ed3404e6ed2d11c6eb17b956e7696f56e73d1506e6dbd796e4a46f76e42516e6e0c2cba6e060c2e6e02eec26df716036dbdca856daa670e6da3d86c6d9996936d72c1696d72199c6d6cbf2a6d4f0de56d42e0626d2479296d21a92a6cfba4ef6cdf4af96cd1684b6ccf66e6
  | 7, 32 => 0x77cfa30e77c666a77775db7477496a09774505e9773a9c7c772b419d7711717b76fe454676eef22276d3771076d220ec76cdf25376b872ad76a6eed276a1b793768b955476790efa7623de9a760329bf7600854875ca695375ab5e6b75619d9a753c1a05752c1c5875048d0774e4177e74df0af474cc570674c6a80d74bbff3874947084747a456a74730a657463a89f7455c33e744a6a42744697007440dbf1741ed0f273ff5c9c73e7ee5673e7dc1673e4c87573c0e222739f2b3973951930735d3d7c7320eaf67312259072f14f3472d87a3472c6c33e72bc21e472b8d75e72ab5f4f72a64171727f3775726be43a7244f1a1720cc2bf7206812871fe46de
  | 7, 33 => 0x7c3f68397c2e85b57c2786647c1ebfe47c1cccda7be78f457bde17317bd8a2127ba844317b8acdea7b7c8fb07b5f89e47b43ed7d7b43b31d7b345d1f7b2ee3df7b2c7ce27b103aa87afac6a87af193787aebd1707ae4f7e17ad0066b7acb8d727ac3e1087aaa9a147a9eb29b7a5ac6337a32935a7a2c53b07a2269da7a1859007a0eec327a038d9179fd2fbd79f9f66c79f2dab479eb7a8b79c7fcfc797a41607976ef167961cf3e795b686a792cb1747926ee99790df74a78fe596578f5751a78e7ad3878dfefdd78db4aa878ba6f2e789e7b0c789de8b678850fca78826ff6785d8f9b785d1da477fbbb2e77e54d0f77dfd53c77dc6d6977d8b58c77d25643
  | 7, 34 => 0x81957b35817ee1358170c2f1814ec9ba8130b7408128f3f3810bc5d8810ac0a18100a06180b185228061f03280583af680529931805199b480458e7c8032d8127ff196777fefa5537fed7d2e7fda735e7fd996ed7fca66777fab994b7f84dd7b7f6c93bd7f69ef527f4a638f7f491f307f34c9357f2d59fd7f2619507f1e4dab7eee8de77eeda02d7ee26c7b7ede64a67ed822957ea5a65a7e71d2907e6fdc217e6cc2887e4c27237e151cff7dec58af7debcb257de629e77ddb18c17dcdede77dcbc93f7dc465b37d7ff2037d66c07c7d5383257d4a419d7d4548fb7d00d2c87cbd2ffa7ca027e27c907f077c85f1297c85c9b07c7fc2207c5f9b6c7c5a9d58
  | 7, 35 => 0x87299de48716fb0a86bb989c8699fe6c86819cfc865a602686519f6a864f2f868641203786148b2b85f11fe385f0e40385b2a22d85a4cbd185a3bc0f859f9ced8578b22a85721f6a85646c2b8562cae285475d758521cc8f8518a7a784d6fa6084d2c17584ba314f84b231fd84aa34ef84993c22848eec4d8488c06e845b963e844692f5842b36da84135e9583f73f8a83f6625883eda90b83cbd3c083cad9cd83bf71ac83bbf21e83b31a7d83ac334883a7f6e4839db7c2839abc238387f40383665084833e6a868328c4a28308306482910ce7828c74e7826499e88247ddc48236f38f8232e66482290e9781e71ca881dbb5a881cfcbd8819c32b28198ff6d
  | 7, 36 => 0x8b793b1c8b6d613d8b69ff958b67488a8b55b5f88b51c3df8b49d0598b3b80918b303b6f8b2d69678b21bf8e8ae435ad8ac1d3288abffe218ab5c30a8aa2abe88a9de2f18a962e7d8a8e51ef8a87b6068a7d11458a7a9db88a70cca28a6445c08a636ef48a4bfbf78a4170268a2b693f8a24d52f8a1fe8d989fc41b189f282b589ef46fe89e9d6fb89e7a54389dcda8889c21aea898e66988952d794894e9e1a89343e58891c294588d6e6c888d0391188ac1915888b0dc6888801688871e7d9886be25d8869664f8868df0a885bec33885bde898856635b8844bfb78838fbc388320b9e87daf35787d4a50f87baf9a787a82a1f8782d64e8765a6d08735e172
  | 7, 37 => 0x90ccfe889073fab89073d5f29061903f905e9fa39033b524900e35ef90016c728ff96af68ff3586c8fdfe3ad8fdbeb5d8fcdeb398fc281498fbfa2c28facd3798f8b65ae8f53ddf38f533e868f46575b8f381db08f175eb78f0a748c8f042eb78f037d7a8f006ca28ebe66648e8e37648e8545848e6b60fe8e6a85208e5c42998e3d634f8dd424298dd05b6d8da5d4788d9ebf6c8d9225708d8425078d7d71178d7869e68d2239498d1e824a8d0a84aa8cdd34a38cd297818cce6aa18c942b108c7cbb378c74d8708c6c2dc88c6c29718c491a168c488a708c4333ad8c39f18b8c35a4728bda49a38bd6858c8bc8fab18bb0cb5e8ba664528b90331e8b8e19a4
  | 7, 38 => 0x960c2cff95fefb6695feb81b95dce18f95d6492b95cc8b0495c3b19895a12989958dbf9b9583352e955cb4e89556175c95522fc3954d6df6954c91e4954a07bc9522500394f053e494e699e494e2b7a694d8a18b94cc631c94c496b294c2b3cd94b8dcd494ad781794a95f5e9493f83d9482d8c2946f5c0e9466b5f394603ffe944e02089437159c942d0a4994279e199421764c941f7fc49410b3b793f67c1493d89eaf93d647e993d352ba93c3b93993bde83693ba148c936d80d393593a8c9353153f933aba0793384e8a92ae1909921230cb91ecb7d991e1923691b813ea91b18ab191958271917102769155cba09143acf2913b811e9112e789910a122a
  | 7, 39 => 0x9ad4709f9acc70499abbbe959ab9b2f39ab8455a9ab7dced9a91b62d9a80cfd29a7253f19a67f3379a4707359a31aaa69a0f774599f0643199ed116199eb329f99e092e299e077659996391b997cc634996135329954debb995421089944d26b9941b9169937be1a990ffb6b990e95b298ed4e2098cb0d2c98a9b595989f41049897bb25987437cd97fafd0c97f9279a97eea95497e6f80697e544b197e3684197d1cea797cd224897bb039a97b0ed7f979e9579977a16019773f4429754ba51974a5a3997356364972c5123971f7fbf970b8e0a9709d55196fce5c696d0132196bb290b96a4159f969c8921967edfc89677bd2a965c958996318680962b5712
  | 7, 40 => 0xa00f51e5a0079d689ff57eba9fd4fcf29fab95ca9f9f4eb09f9effc39f7a2af59f7703d79f75beff9f6c35d39f62ff359f56ae149f2debc79f2c7fc09f210c3d9f0ee7459ec637229e8fb9389e7a94da9e6f30de9e59eb029e52ceb09e4ff7719e4e2efc9e31fd9a9e2fe42b9e2dbe589e008ea99dfb72369dfb40999db4d2679da56a379d72802a9d3bb55d9d1d32c69d1bdcb79d12b9ba9cf995a19cf729b79cc8fe499cba57689ca6bdbc9c755d789c50d8e09c31e4e49c13384c9c0945a09bc290909bb756749ba3ae399b9d0d329b9a956b9b9703f59b8a85ee9b751e6d9b65def89b32de3d9b2ad4289b2678409af4ffc09aee5c629aeb76b19ae0c781
  | 7, 41 => 0xa5f1ecc4a5e44e77a5c622caa5821ae3a57de989a553fccda54714f0a541de1fa5230b71a51445fba4f8a110a4dc8478a4daed8ba4c46b8ca483a7b1a46a78e5a455c670a4297980a3e292d5a3cf5282a3c6d6c3a3b74bbea395bb0ea3943702a37df0daa3731f65a33be304a32d150fa3268cfaa31bb4eaa2cb23f2a27497a3a2701509a26c1df5a269922ba25dcc52a24ed681a214873fa207c741a1ff3317a1fead6ca1ef187fa1e53f60a1e28b82a1c22db6a168869ea153e655a14a8c27a13bd84ba120cac5a11a72dca10eac17a10e7670a104f34fa1021f14a0e2096ca0a58af5a08f5b06a07a6a93a06bbb55a06a0ba9a053e24fa03a73baa0230024
  | 7, 42 => 0xac86f3eeac8550d0ac68218bac634e1dac5efcdbac58f1caac4a2a04ac272790abe46121aba7945faba0f324ab79d2ccab6e1e2fab375d06ab08b705aac8eb89aab955c8aab3f282aa6baa8baa687f22aa4f8b80aa4544bbaa0ec6dfa9f55f67a9bbb7c3a9536d8da944cd73a93f9e2aa930a090a91417a0a8f6e508a8e0c061a8d0e661a8c77f14a84315e6a821f9f1a804ecf8a7fa49f8a7e84f88a7e03bcaa7b430eda78974f5a77f0384a77709d8a7752a14a76cd643a76b4f4da76199bca75d1072a75add60a733fca4a715035ca70aed3fa6fefc75a6f2057fa6e378fea6ae84b7a6a2fb5ea697cd48a6892a12a63f4fafa6365dcfa620a784a600dd48
  | 7, 43 => 0xb2faf532b2f9fb01b2f88354b2e2d239b2c3b3c8b2831dfdb26acb3eb26a3914b2664893b211eb57b20c6da3b1c6e4a7b1a60c98b19e29acb1918fb0b177d426b1514e89b14000fbb1295a81b0f45aa7b0e3b6cab0e0351cb0df3a84b0daafa3b0bce55cb086c2b3b05587b2b03e1077b03b1c5fb02a9b38b01c3732b0154aeeaff61f58aff0b358afebb45aafc692dbaf8b081daf2022c0aef7fbefaeec9bcaaee77264aedbeef0aec04abdaeacd1bbae8466bdae7a07f8ae71a0a0ae49084eae448bcfae1d15d4ae107fabae0bcf42adf473f8adbb5be8ada685f3ada08bd4ad80d002ad60bdb5ad08763cacd6670daccfe86cacc105b5acbf819aacb85d9e
  | 7, 44 => 0xb95bf854b93a17f8b9238bb6b9008a16b8fa157bb8e01286b8bba543b89aa85bb85802fcb8031352b7fafb32b7e69520b7da88b1b7c1e9f1b7bc432ab79c1ddcb7794bf6b758a4ccb74c0bfcb749d50ab737b8cab731e415b73008afb72f4b60b72a0472b6e2d1dcb6bbe3b0b6b17062b6942656b651061fb63e8ff7b6358400b62871f1b612cc7fb5ff4747b5ff191ab5e1844eb5e0fc76b5a1bf82b5902909b574c2ceb54c23f5b53b688ab52ab44db4f4f1c8b4d870c0b4c8430ab49eb14fb4881007b4868a20b46b6fb3b442c708b436000bb41d317db4122ae2b40e899fb3aa32ebb390f841b3842a74b3686ebfb35e8e2ab34d471eb3124904b301dfb8
  | 7, 45 => 0xc0c3705dc0b195f3c0a273d9c091d8acc08bbe84c02bb23ec02871dec0250ef6c0147495bff50da0bfcca165bfad3a07bf654938bf1a8222beb88b09bea58f36be9640e2be937088be543455be159bfbbe14a030bdc5a021bdb59ca2bdad5056bd569d44bd472875bd2dda18bd281e83bd0e1e96bcdc53d7bcafebb1bc896e54bc885194bc77fd23bc1d1430bc0e880fbbd53ea7bbc7133abbbb2494bbac5b9dbba3605bbb806acdbb6c4870bb49c479bb45cbcdbb2895d7bb151e4fbb00df80bad421dfbabaebcfbaaa26d3ba975a43ba6a1964ba559f49ba47a138ba3e134fba28212eba179f59ba084ee9b9fb3ed2b9a1b450b9858bbbb984e938b96f6ca5
  | 7, 46 => 0xc770db74c768e43ac766568bc75da8f3c7440e18c7127e54c6e33df1c6d9a3e1c6a9392fc69e7be3c67fdfc3c66b8835c652e761c64c00a3c6357f08c6248ef1c61d4f36c613f6dfc6073181c5e68d3dc5d013d7c5d00f3ac5c197f6c5825014c55910e0c53eb494c4f51c8ac4f074e4c4e571b1c4d489a9c4bc0901c4a909ccc492aefdc47d52b3c46975e9c442d85bc3d9ec0bc3c143e6c3a6c390c38bd864c353aa7fc3101f35c3077362c2ef53cbc2a44bffc29ddb81c2729092c26e9b1ec2292b6bc1ca298dc18fbe0fc180557dc1627fbac1438dfbc142c503c13d4bf4c11b76cfc11a504dc11499b9c10adb92c10593c9c1009540c0e1b026c0c86889
  | 7, 47 => 0xcf2df652cf17ab5ecf0bda5bced04053ce9bbdfbce90fb77ce87419dce6b659dce36fbe1ce317d5acdebb28ecdd100f8cdac215ecd66305ecd53e5becd52d7cdcd4efa9ecd286b2bccffafb3cce6e03ecce560caccb29ddfcc9446f0cc7a28d9cc5dd503cc5dabe0cc5cc0d2cc32a41fcc09ac2ecbd6ae66cbb38eb9cb9adf78cb649484caefaad7cae02b08cadd9f3ecac93eebca7bd454ca537f57ca3cd449ca363ac9ca04774ec9fba24bc9fb10a3c9f8ee7ac9f1eaebc9a4ef39c966dd57c9510b1ac93668ffc8f322f5c8e2cba9c8da57cbc8c589dfc87eab19c8742019c85f00d7c847a69fc8357a45c82f4296c825829cc7e4a5b2c78f296ec77e063a
  | 7, 48 => 0xd7f17e9ad7e15ad0d7cbe100d78489b0d7806269d76bb5dbd7660953d75c83dbd75a5c5fd7559511d73f0427d734ab98d73241fad71e836ad719f753d6fa5f72d6951e9fd6659f56d5cae496d59cac0ed594f5cbd57fac65d533aff5d51f2d11d51b3ae0d4f26931d4468e80d43a869fd3d3e2c2d3d049e0d379eceed34f9306d347bebcd338bdb8d31f0cebd2f6e418d257e8b9d24ce525d248728ed23c3ccad2283e1ed21dd0abd21d77dcd21ac315d1b77f0cd1a120ddd1967357d1617a4ad10ba971d0fd2396d0b78a0bd094225ed06fa9abd0649f16d01ff44ad012d5cdd000bef7d000b71fcfed907acfdf5c60cfc861c2cfb83305cfb6afd6cf73c5f6
  | 7, 49 => 0xe2fd77ace2f73a11e2f1fb63e2ca8151e244b55ee1edd638e1d7b8bde1acba96e1a87d1ce19798c9e1560784e1410c7ae12ddecce10c9b80e107e125e0e569efe0881446e07d4492e00de424dfa56efcdf8942cadf382235df071baedea4ce9ede8a8201de7f0b8bde1ab4d7de1706d8de03ffacddea6151dd1157f7dd06e3d7dcc2d6ebdc717c0adc319114dc0b8b92dc018a2adba270bddb9b881cdb706688db482cc5db3dab48db27b5cbdb0d76b0db074bb3daf1b18fdaeb73dbdad423eeda9544d8da833d93da61dd2cda1a3f7ed9ff41f1d9f26c37d9e1c09ed98f9349d96bf2c9d96a6624d95bb36bd95b83d3d94804e8d833600cd81cf93fd80f767e
  | 7, 50 => 0xf091a0ddf08f4c22f05e0487f05897d3f0546a64f037eb2ef0336d18f02bbb01f0296f4def1a6b4bef0b74aaeeb4623aeea09446ee9542c7ee21ebdbedcda2c5ed7dc820ed41d198ed3af5b4ec7800eaec61ae47ebfd1c1cebbd167bebb74f45eb9e1ad9eb9e1840eb6d7e7ceb5c1ff5eb4c0913eb076764eaf30520eac36ef1ea5d0618ea181b8be9060583e851780de818f2fae7e5d496e7a5e8dde75cc097e75b680ee74840b9e7303527e6bc4a3ee666e665e65bb776e62b425de5fd94e7e5f93c5de5c993cde59d96b3e53b95c2e5159907e504fe09e458c67ce4247936e414a759e405ac2be3dc344fe39722e3e38f2d78e364a704e3609dbae34e7f0c
  | 7, 51 => 0xff7f6c7fff57afedfe770e46fdf0164bfdb3f8dffd87d69ffcfad091fcecae0dfccaddc6fcc3aa8ffc5f94d5fc37fc8cfc02cecffb81b1b6fb62f4eefb2abd33fb0a0772fa85838afa8559f5fa48bc3bfa094766f9f779d9f9da0e89f9c5922bf9552142f92dd199f9158fc7f880c6d4f833943df82ca004f82530ccf7b797d3f782419cf7813a1af7712f20f6cf8829f6904d92f635e596f62fcd0bf5f16f3af57ec026f57b24d7f5667e49f5373f08f4fbad49f4e39b1cf4a1f9dcf4211c37f4081177f4051686f3b1fbf5f3a8a818f396896af30d830ef247ce74f2469f4af21939acf1ae6274f17d1e6cf0e82d2cf0d31038f0c49457f0ba83bff0923f3a
  | 7, 52 => 0xffae98ea
  | 8, 0 => 0x12d88d1712b5374512a036a6128177ed12766fe6126f593f122bc8a9116093e1111d5c611106cdc710eee49c10af5719109989db108a8de8106602d21026e8da1000623e0f970d4b0f52f7e70f4142b50f1c517e0ecd7e060eccb7400eb2ba8a0e9187990dbed9ef0db3a33c0d4c5b2b0d359d660d31a8270d2e3d660cd29d6b0cc838990c5bdf350c041eab0b8bbf6b0b15b6280ae68dfb0a9f6c0309efeca509c8d28f08cb2a350801277907f0d02407a3890607852a5a0769545207540f0806940e5505a02dba0544cdf604e56c6204be9b5d0499b2c10402104d03e5727602c7e1c6020fff7e01c0cf2f01737d880132a60a0122554d009cec3f002f4827
  | 8, 1 => 0x2136416c20c3fe2c20bd10b4207787b8204508b52039fdd71feb40ca1fbe639e1f505e561eaec2be1dbf2e791dad523a1da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541cbb6efa1c91f0b51c7f660e1c1160c61c02e4e51b96e8611b54b30e1b36540e1ad3e37a1a6beff41a52295d1a51558f1a3039c419edd2a919b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae1867ad14180f157b18097fbf1804d3f11803566017c028151773f9151742223f1741648716ff67ae16c885cc167ebc1d167506e1159b56a6155b070715303b8814c25be7147be17a14755aa7147387c81444561114352eb4134220d9133606d9
  | 8, 2 => 0x3b6b92a33a9cdd1a3a4a87f9392a12193889bf72382614fb380b1a5e37a1d1e4376a4f693627b04f36209e1535db239335a9aa793578c84e33c0c9003387c5c433833edf33513a6032db8bcc32c96d1e3265f7993263f9b831b30d7c315f0dca313507a630c2219f307f0a653069bd2d3044248c300da5172ff1212a2fc81c1b2f21b87a2cf45da32c33b3742bcffa712b7a0cc62b61f5292b5379482b384c952a9cb8fe2a5066c52990644b29667be1293de185292e66d9292c0d9728a5bcb427a4a97827928aca2668afb32563fe1925029ba3250036df24ba3ed623fc0e4423937e852358f6eb232623972238b79e2209c14921d460ea21b4474221a9023c
  | 8, 3 => 0x50d632f750c1bb7d50ba5f8b50a840dd509f8ca35046c4424dcff4e94d2e4be94cfebf194cae6cf64c8d80f44c4e66fc4c11abda4be20cd84b8b4c2a4b550f714b43cfa04b36c4a04a93910d4a0c99e049e5240849c137dd4937a4af490e14d748be36e948a30f484749554c46e757da46cd9c50465f78f845c57163455fb1d044ea489044333198440fed9243fdcee443ee7c4343cfd022438a0115436b49e5434d744142a809fe424b4c7341a234a6419ad8b2414c6349412582f040fd5c8940f62fdf409e34a43fc0243e3f1911403eb72f933e0da1cd3d9f9c853d9cd9ed3d41059b3d084ce73ce7d84a3cd4cbae3cc117773c05e1c63b9517d93b8c25f9
  | 8, 4 => 0x67a3692b679e3ab8664b1a33655be55d6535248a64a8dd9c6371691462a89ff7620d6f8d61fe340661b3740a61b0ce8d619f6a4561318505611f665760f5b64260c081b760965ffb603fd01260124fe06001d5a75fecffb25eec2d245ebd6c475e471a635e301ff55c6c86d75c5597f65bff01595bf8a09c5bc1505f5b919bb95b8b47325b7badac5b69bf095b5cf9ab5b1760205ab5abb15a9a33625a44828159d31add59bf3e1359428c4e58652e3d57f3a3ab57c46348572b3dcc56a65876567ab1f4562852a0561e30b355fdc57d55e7a0d655b00d5b555e780a5400b90d53fedf8753fc1e2653e9ff7852d41b9452b2351451a2f1b55123e0195111b384
  | 8, 5 => 0x7b4367897b1f5bf77af98ef17a5bb7ea7a51c30479fc07f67985c097797a416078e4f5a278d7caf1779b444e770282c076e1ad9c76cf8eee76b73a4776abcfae7663a7c676518918764401fc75b7bbb075a337077584e2737485b8ed745985b37414985b740279ad73f742fa73be14ec739f2b397391a15173793d247359c7d6733d135672675a3b724ff73c71cfa26f70f1504670821968706ffaba705b213270519bba7011161a6fef2b266f9675c96f321f156f1f7e7a6ee55b736ea16f056d97aec66d42739e6d16df326ce0bd3b6bf2d3266be3cd786bbf6b7e6b58cb236af4746f6aeac5db6a866f2769904ec96986998d690b8184684cac4267af13ba
  | 8, 6 => 0x98a7fe439839f57d97eea95497e8ce8197a2ad88978477cd977c745d97181da996292136960bbbd995a70165959b5dd2956af0e495546bd09542aab195046114948431fc9452b81d94213f9093a06ffc93080b4c92e1305c92427637923c767591ffdd07917f8e97902d5b0c8faa1b9f8e5c135a8e3118c78d8425078d4f66ca8d29a2818cac4f718c5ba5cf8b9a7c8c8b3625d88969c355895dd9a1895adeb08911bc2488ac191588a3b6dc8765a6d086bb2776861a5c8185b3ccb185a3bc0f857f3777855c728484d0ab2d84613cd48402ce37836a9b7e83199136824f20f681a2fbbd8124f5e7811277057e67abc27e2a903d7dd7bdf57c42909f7b9abeb8
  | 8, 7 => 0xbdb79b24bd880469bc41653bba7a062eba2b822db940c30cb9046fc8b800f691b5e0fc76b5a1bf82b53fb63ab535655eb52d978cb51da5ecb40e899fb3aa32ebb35ff266b2554b98b1447d4bb0bd8805b0b06ff8af99e6ccaf7aafbbaf359018af0a244eae9fb3e9ada97aa9ad7136f2acab5189ab75d046ab7128a0aac32e09aa7319c3a9536d8da8fdcabba8dc75baa888922ba64e8b36a5ef21d7a5dd0329a553fccda54e664ba451de4ea3dc3944a304b735a2729855a1a94993a184c90da156df12a07a6a93a022680c9e9b8e0a9de491ff9dc6e8679c4dfd449bed4a379bca85189b87d20b9b4c7f429b237b579a8d182a9a80d3c49a7af97c9a02cdee
  | 8, 8 => 0xeb6b0ca8eb5bd121eb500845ea5d0618e9e3dfc4e6a45857e4386609e337d007e2760958e1c02f6eddf5fcc6dbff73e2db7c6105dac958abda5e734eda288db6da067d68d99ad6ebd8dedc62d7fdd228d7c3a15ed753c3f4d58f793dd519e096d5053b33d48d31c6d428db12d3f12e28d3ba0645d304bc80d2c7c583d1c77aa0d0bc3a17ceca0d03ce904c00ce63f497cd52d7cdcc2059facb78c448cb5da1a9cb41d630cad7f953ca94fea2ca5896e9ca3cd449ca1e5d15c98e47ffc8bac5fac88323f1c6457565c58557c3c5742e9cc3254894c3101f35c1ad5ec7c09467eac08ae272c060a091c016ba9bc001045bbfeb7902bf75efa6be769f18be2c3e52
  | 8, 9 => 0xfffdfc59ff123350f57b24d7f542c7dcf4c886ecf4b6683ef4643038f452118af3c7c4c5f2dc4118f24622c7f13196a3f0715766f0336d18f02ec572eeca28f2edacebaceda087bdeccf062fec85e6b5ec58a0dbec01c0ebeb7d2b56
  | 9, 0 => 0xf61649e1eab44034c68acfd0c0a94172b158ad0fa4234630a0e187958302b3d677cbd18269904ec962a89ff744efaef6448b58423ba4536017a485a00566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b08a8826028146455201004000000000003800853508130100000000000120035144204c050aa2a1a8620080000000000030000062988400000004102880082c2a2860a00a04181548040100000000000011d650c51050058ac422a20a00800000100220000000680824000000051200800000000000001755842048040120b0a6a2028020000040018800000012220100315193504140120a8a86a1880200000410388020a6c92820a0080000410c120042b0a6a2028020000041100800000012020900000001000a200
  | 1 => 0x4611a4000000091300800000000c071000000034081200e2b206080480200104c5028c0400000002008000018154803012a9028a900802000008400880000001206090000000304c02000000001014400000010420480000000a00110000115104c030120b28829028020035441200c04ba4002c40a008000000000004000004290840059204800490040000000000040000020480200002304a88260241650c520500400000a260100714d84040a4010000000014207d9300163050040000000648818004141481301
  | 2 => 0x1b28a08260200000050188000000008071000009815500301c29928a1828029910540415007b26402c64a008000034005200000002001c400000000030440c0000188011000000000002100001b0408826020036101214c07b28002c80a00800c525441301000aa40900602000000010440000c210240180800001400e200000302aa00602000000a0388000082882071808000000006103000000000000a0036494104c04002a90a40180954814148040100000030144008136455201004000000062080154d820480401
  | 3 => 0x30a409006020010412038c04004a882801809648150109401e2a30608828020021545430c0400000006008007985450c1401c2a1a8600480259205402150040062a2a20980e14c545081401000000000420705620d510500400000820310026441500c54012c902a019280200000d1100800006c20220980800410280e3010018a4a08260255204c52010060a6c8aa80200800c93204130100182429806020015485300c04002082c8298080000104022000010a0901c6020010540314c040000192641000004150105301
  | 4 => 0xc2a1a8608280259204800390040020a2804980b6519154804010018a0b0826020000040008800aa4090a402008004121481301a2a3264a1880255614812010040042804071808010545041301001b2a010a60200000000000040020a8a861809548110480401ec9000b1028025546081201005baca20a20a0080000344802000010a8a1026020061495300c078a8c18242a008004151408301003084081c60200000840288000000000020800000000005100000000100c4010d069454310058a8c8aa402008000000000006
  | 5 => 0x6a9028a900802d5204552010040086a1820980e7055204804012a9026a9008020000000200400000000082883f14d84540a401000000701440000000c4018800000002003100000d850485301000820b18a6020065105104c040020a804298080041514c0301001aa42a00602004350c214c070a86a1842a00a04c52504140100000620144000000108304801022c90007200f3585450c1401000004200c4000020455200c07b04082c402008000000006100003108a88260281068552010070a829a840a008004135101301
  | 6 => 0x2324a01c602000000a008804006282a05180800000000e1000022a629006020000000028400002ca80849808005545480301000000000420e0000000324424000000060883800d82040a30100000000000140036480048c0400001a804900800001040a201002280b1026020000094008804000000082884800d54150030100302428046020046455200c04008402c8498080000000c910700000628144020015501400c04006280407180801854300a3010010a4a0826020026055200c070a86a1805200800d521480301
  | 7 => 0xa014402000000a038804006aa0a40180800592001230100000648044000046141314c040064a286098080002058c530100000628044020004816314c0400ca98005180800002500e201003282081460200654c5420c04002c9000518080149520c530100000429004020056105304c04000010a84100800000000610700000000142120032548314c04000001c0910080099500c53010022a409006020040500028c04000019064900000000000610900328629026020000085048804000002407100800000080e201
  | 8 => 0xc20c00000c5204804008ca8062980800002140e200001b0a0a0a602000008d008800000502c6298080099400063010021a8600460200464c5430c04000002c82900800554150030100292a420a6020065505300c04006a9a8011808000002812201000002801440000454d5200c04008288205180801854304130100000001822000000148314804000000c07100800414140230100000001822120031441008c04000000084884801193500a30100000000000160006948414c04002098a011808000000002109
  | 9 => 0x408824020046480028c04000002a05100801853200230100000001082000031515008c0400a2a1268180800000080e20000000a018a402000005502880400a2a0a641808005531480301000000010a2000015505300c04000021220900800c50588030100000600044000045455200c0400000004088000000104c5201003026282460200000d0008800006281409180801050281230100000030144020036500008c04002c98005180800410281230100232010146020015505200c04002ca0005180800060480e301
  | 10 => 0x28a86a18602006150c214c04002a982601808009531500301000342aa006020000000314400008c80403180800002140e20100000a21024020025494008c04000000409100800553548030100202a02126020002806038c0400ca00405180800005048520100000208244020036416404c04000502407180801182040230100000001182000042508008c0400002908290080000058c5201001aa03014602000000201880400a882c62980800c130006301001900b1926020046402038c04006c202051808011830402301
  | 11 => 0x6090a4020035481200c04004a88260180800060588130100082a4a0a6020046402048c0400c2a28409808001a45480301001b2829a0602000008d018800002a98a601808011820480301000008a90a4020000085018800000000c0110080000204122010018a010146020002816414c0400c42826298080141059053010020a0b0826020006881038c040042814091808010535081301000000001420e000010502880400c0a0a051808000021402201000008610a402000005100880000c498a05180801153140a301
  | 12 => 0xaa01014602000000042441c004082c4018080059059053010032a828146020016494008c0400caa0a40180800d50080a301000000101440200304c0028c040000100031000001a255003010012a80a0060200000c1028800000500c09180800c535441301000006a1024020031441028c04000002807100800002040220000000000042140046485038c04000000068882800001040e20100000600144020020505200c04008c82c409808008110480301002a0a898a60200000000284180084a90829808000042041201
  | 13 => 0x2a8044020016494048c04000012a2090080185450c130100230608826020000000314428004090a40180801154140230100004030146020040016404c04008a98a01180800c9414c83010028a8a1826020025485300c04006002c6098080000350852010020a0101c60200000c9028800000301c09180800410080e301000b28a0146020016414038c0400629aa05180800003140a200000002090040200614d4404c0400c2a128418080101501053010000020a00402000080a038c0400ca18209180800d915480301
  | 14 => 0x1b20100c6020005414028c0400a298a84180801193140230100328628146020065500028c04000018005100000550280e3010022a828146020031416204c04000702c82980800812000e30100000001922000000000320400002c900011808000041500201000140b1026020016500008c0400829a880980800001040220100000860824020061515200c04008c1aa0518080118204413010022a8a0146020016416314c04002098a40980800002140a201000002a90040200464c9430c04006c90001180801050280e301
  | 15 => 0x1aa629006020065105028c04006c1020118080000000c51060031a8281c6020025505400c04004c804071808000020480201000004880440000000c103880000c4a0a011808000030406200000aa010246020065105008c04000000046880000d9155003010000042a0040200001000188000040a80429808011830485301000340a02460200000c1300804000000001083001193140a301000000021821000000d101880000a482c62980801414250830100000608824020051514204c040000218409000008120006301
  | 16 => 0xb24001c60200414d5104c04006c12a2098080000501052010030a860046020000010038800000018a07100000d950105301002304080c6020005402028c04000018a03100000590080e30100102a021260200414d5028c04006a88280180801183040630100182829806020000041300804006c88207180801854200a30100282a020a6020046441038c04000d12a601808000021481201000aa0502460200604c5008c04004c80403180800813148030100082010146020000085008800000100c0718080095314c0301
  | 17 => 0x628824020046081028c0400010240718080109215083010000080a004020031495008c0400001282090080119154c030100318808046020000041304804004c80405180800c51041230100312a898a602000014520480400409aa401808005930002301000006480c4000065085008c04000a80c0518080000254c0201000b2a010a6020021402028c0400c290207180800000400a200001000b1026020042508104c0400a0a8062980800d92501230100000688044000036540324c04008c90a091808019531500301
  | 18 => 0xb10a4020015441200c0400c428282980800d5154803010020220a00602000008542480400002282090080195414813010030a80a006020000085320804000a98a05180800991040a3010030a6a1026020026500008c040084a10031808009950105301000b26a0146020010551314c04000022a20900800002040820100192a41826020000806048c04002c80405180800d921402301003188a8826020026455400c04006ca0003180800001040920100000400144020036402048c040086a1803180801191040a301
  | 19 => 0x302a898a6020020494104c04000021a42900800d950109301000b20a0146020006855200c04000010007100800d920006301000b28a004602005050d430c04000020a841008000205881301001aa80a006020000090008800004a98a01180800c5008123010022a8a004602000001610480400ca102091808001a0500a301000040502460200624c5048c04002a8828018080000300062000032a828046020036500028c04000010a209008010d4300a301000006a88240200000c8028804002c82c409808000024006200
  | 20 => 0xb1024020000000420404000020a071008000025012201000000b10040200001142048040000212841008000000100101000006281c40200000c800880400000004288080000544c520100000408044020000000300404000000c011000000010408201000344000c6020060505008c04000010203100800005008520100000868824020065402028c04000d1aa40180800d92000a30100034a2a18602000009500880400c292a801808000010485201002324001c60200000800088040000192429008001a500c5301
  | 21 => 0x62824402000000032440400000aa8010080000324812010000062a1040200000c93208040000000050808000052505201000008081c402000010d028804000022a60900800003040e2010000082882402000010904880400000aa091008000035500201000006480c4020000115028804000012a8010080000520c120100000840144020000115200804000018a8490080000001001070000086a184020000109028804000018a861008000005012201000008a804402000008101880000001aa011008000000012109
  | 22 => 0xa498a40200000d521480400001820510080000355052010000040814402000010102880400002180310080000000801010000082980402000014d414804000020a0110080000314c0201000008299240200000d4008804000020a40100800004300a201000008080c40200000c5200804000021a0110080000154c020100000a0a0a40200000c530480400001a282900800000181220100000a01924020000109414804000021a6290080000454c5201000004281440000000d5200804000028a6490080000450c1201
  | 23 => 0xa818a4020000109038804000022a409008000032412201000000020021200000c001880400002100110080000454c9201000008082440200001140288040000000010808000020012201000006a2024020000000038404000002c84900800003200620100000a2a1840200000c801880000001a0031000000030402201000006498a402000010001880400001800110080000058c120100000a299040200000c90288040000282861008000032402201000006a81440200000c540480400001020710000000454c0201
  | 24 => 0xa0a1040200000c94308040000292861008000032002200000006a014402000000004841c000021a031008000043002201000000000c20200001053208040000192209008000000081101000004000c402000014132080400002120110080000000c1101000000008220200000810388040000212629008000041412201000008a10a402000005503880400002280110080000314c8201000006481c4020000109018804000018a80100800004150120100000a098a40200000c8104804000020001100800004000a201
  | 25 => 0xd010100000002122020000000430404000000062880800000010510100000002022020000000048404000000068880800000010d101000000880c4000000000014404000028a6090080000304122010000040004400000010100880400000006408080000324c1201000006080c4020000145420804000021a609008000053105201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40203c13048110400103c0f038000340c028010040b028090040202007018050100100c0200400
  | 4, 1 => 0x641805c1304c16054140300f00413
  | 5, 0 => 0xa8290a0270981304c0f0941308c240742306022084200081f01818078020341d0381c03c0106c1a
  | 5, 1 => 0x8390e0370d8350b00d0d03304c320b001004090c41304c0f0c02f0b80e0b42c04c2c004160ac13
  | 5, 2 => 0x1202511c1d118451102c10c0d03c290f4060c8421041e0ac400fc3e0f43c0b0160043b0b00f0e802
  | 5, 3 => 0x1541604c540b04214c130a0230040d148510b05013c291380d04c4d084440d4131300412c4a06049
  | 5, 4 => 0xc4041805f03c250b05e03c131740e0ac5c05c5b0045a0d459084580600f0080f15c3904c5607418
  | 5, 5 => 0x19002004330f40d0040d188250940103413164280d02d0f863008010f81300462178231841306039
  | 5, 6 => 0x58731c8711c0181bc0f1b86d0340204c2c0843c094181786c0101e0046b1a80f1a46819c660b065
  | 5, 7 => 0xb05a1e87903c5e1e0011dc230c4391d8001580d1900d04c1303c0d034560047504c161d00d00816
  | 5, 8 => 0x4c1b034620b00d03c2c0b02c0b01d08c7f1d07e04c010b07d0047003c1d0342304c7c0cc7b1682c
  | 5, 9 => 0x60011782c0d0320b04e2240e01888024870f801218391f061214850b001210831900d0348220480
  | 5, 10 => 0x240830082c04c3120c340f00e0b0482108f008132384d23413028021e42c2301305c0422c8a04c0f
  | 5, 11 => 0x264980e4130ac9700401258022549404c8e24c701d41304c7604c33218920401303c180840124416
  | 5, 12 => 0x1e4012882c284080240d0a439138a00b09f0089e2741303c130f09c04c1826c0d034352681e01418
  | 5, 13 => 0xe4ae15802190ad004a22b0ab138aa0603e04c0904ca92a0131cc132001329c0d298a52901328c73
  | 5, 14 => 0x23c0d2e89e04c3e1506a2e44e0b4b82dc132d8132d4020080d2d0010f09c2ccb22c42c2c0af29416
  | 5, 15 => 0x23cb515848178130a473138260b0bf0b4be1906104c022f40a184172f06404c54288642ec391b802
  | 5, 16 => 0x230c131841323c2c04cb7084c23040104cbf0b418120093002c
  | 6, 0 => 0x350d33481334413008d00b01d150cf138ce21429334cc32cca32492320a431cc6314471209231080
  | 6, 1 => 0x3880f10ce104ce03200d3202c0b07937cde08c18374d3370db368d92e80d360d735818184923544f
  | 6, 2 => 0x12892180c83a8470a4133a42b04c2913ce82902904ce70b0e60acd304c213942c390a31840f38c4e
  | 6, 3 => 0x3dc473d82908c470b0f53d0f334cd6034f20601d04cba06c6e150f13c0ef0583e370ee3b4ec0a4eb
  | 6, 4 => 0x3f854034233f4230a4803f01335c290242911cb73ec2c0ccfa03c1d0d4cd0b00119cf9198f83900d
  | 6, 5 => 0x429094210704d064144e368ec0b1043b02c40cce2490211d013682c11d003586e3fc2904c0d08c56
  | 6, 6 => 0x448011582b07511440180cc180a4253900143c294390d2490c370a62e8c842d080941306c800a41b
  | 6, 7 => 0x33429249171581804d1b46818290414651845c651e498158131e5160045445418034734502310d13
  | 6, 8 => 0x2904313c5604d2524d2415123334391502c48921320134803947d1e0b0c80a4f10611d0a02347029
  | 6, 9 => 0x60803801d0340d0a40904cd61512a0b0294a42c49885008c92002c4a12735ca42484806d000b126
  | 6, 10 => 0x3705403839410a441d30028e404c291501d1052f13cdc08d2e04ca44b4ba4b0561e44f2e4180f12b
  | 6, 11 => 0x41d3b0d413400e80ac180753a4e429334540e5384dc544d8a44d413035344cc294c8290b00d4c4a3
  | 6, 12 => 0x11c18358230342304c021391011c0d150134fc474f93d4013c2500f3b821138790841838c2903484
  | 6, 13 => 0xa5460602c515440a41350c3915056368d704c560b0130cc853e507508d3504da500ba4e0562e41d
  | 6, 14 => 0x1514b529492e8eb2101b4e02303548038d41381b3710404c131380d51c833685601914400f604c13
  | 6, 15 => 0x5584e55404060b555153548254481308d51060345414f538474541b0a54d03418528183685653018
  | 6, 16 => 0xa51d034f53695c56c0d04c132495a564621215855d1708ca40b02935d3b0a48039080354a404c13
  | 6, 17 => 0x589615802957c134981b42c09504182e4291215a04c93230cd0a4e01e4d63715e248295753b31cd3
  | 6, 18 => 0xa4541055226c18150ec060470c8395940d2004f3282c04c923ac2c3556458c330e4920a42c5600f
  | 6, 19 => 0x5b02904d6b3544711d00150294016a34c015a43d035680f82c060135681d3682906c130756735966
  | 6, 20 => 0x504280e571034160e5190a429291030d029060475c0135bc295b8472e4215b40d034e3370091e418
  | 6, 21 => 0xa50309507035132cc1d11c095d57447cf613c543f8470b0395ccb913c2959c795c854104dc00801
  | 6, 22 => 0x150130cc180595b06ca30f51b5ecb711c135e82b5e57835c2918429060fc0b16711d775d80245425
  | 6, 23 => 0x605805201854d002902c5fc925f8d62e4185f44704c472014e248b20b14a060295f0293684112071
  | 6, 24 => 0x61c3928c0d07586614132900d150ba04c2c6118308c2910c230600d034dc04c1b04c2c15d4d11d82
  | 6, 25 => 0xe4801d58b1818a370803204811c3c20c60624a41054b57d5c0842c11c4e18818034130b01d62079
  | 6, 26 => 0x640ba200dc4498f13c4f04cc704c18638a44eca415035060cd0f58d6301b41c130b00d34c4e410ee
  | 6, 27 => 0x2905420c0d0600f41c924406159d943f4dc008e064d920a5910b0714e04734ca606c1b0a0e454168
  | 6, 28 => 0x4c4e66c180a43e4204e6680d66429660540f04e2e9970f14d290133910a6582911d256541b1b854
  | 6, 29 => 0xb0ba684010b0d62601d6801b0099f5211240d9e0e57437029674020b08011cca2150b6718506107
  | 6, 30 => 0x48880034473dda71cc29699a534cb356c293b1171fc0d369a4060130a5a3025786882941c9229018
  | 6, 31 => 0x34dad15557061ac6ac410b03904d4d0600e06c4708c2920c5448daa04d7e104d7519a9339a82e58f
  | 6, 32 => 0xb0c860db2358016c43e025253694106c250d0470c8b16c01306084201af06c2c380470a5ae0a413
  | 6, 33 => 0x1502935c1341cda04db86ddb64e0ba6d40d04d5f04c473ac296d0d3404da03ca404c396cd5c04cba
  | 6, 34 => 0x11c2910c4f6fdbe121bd11dbc368e46ec1313cda2000d1053b370a4140130a5ba6e4d3698a40a417
  | 6, 35 => 0x20d961592512813620324642151929415c304c29369c27043311cb2378d3084d5035931502c705c0
  | 6, 36 => 0x72cd6120b772834675c94ec545914a11c137204e09582035c7719820355a084d308dc50a5c40f4a4
  | 6, 37 => 0x1e480035156901b3700d11c230a435741a1060ba3dd580a5cf04c1b08dce0b1cd59d38730291e439
  | 6, 38 => 0x369d77580f13d0708dd50b09835c29368130a4cd0b01d750d337dd1391d3748cd745a64ec1807448
  | 6, 39 => 0x120710b00d0b1d908583321684cc130600d0b0930081b0a429039480e49811dd8034b50a4210cc73
  | 6, 40 => 0x7756704c390b00d1e4283ac5404c23255dc4ec7315879725db769b6138d600818151b40756b120a4
  | 6, 41 => 0x738920e4b93ac54359c00a4170a1e32e801151e23fc807841862de077cd60b0fe2e585094fe778e4
  | 6, 42 => 0x7b1eb7a8180f813520b97a5e879d64334c811c390841879999795e411d4d73854004d6185c2704d0
  | 6, 43 => 0x7cdf235d070b1c6734397c4921b8477c1c5034da04c41004547bcd54bce00b1c97b8ba29018369ed
  | 6, 44 => 0x35a63708b060484ec1808c0d41cd30a4d3650610b0f849d27249977d0920384f035810341311c43
  | 6, 45 => 0xb0c4060d5005497e81d11c2c04c0d3680d151f97e02b35df72e4297d880188802e5d47d4290b1d1
  | 6, 46 => 0x4ed3b0acd50600d0a4804ec0d7fdfd30c4e0380e368180b1fe65dfd034e07f079034a43dc29319fb
  | 6, 47 => 0xe6030104361429804d735cd52904777854371070620206017804808006010c290a42904ceb03473
  | 6, 48 => 0x4c0d062076f41342c4713e0604c137102981439231dd810925bc92138133fc161382c04d9732018
  | 6, 49 => 0x1cc0d82cbd06134690b3138d70a0345c41311c290741882a090600026e08060187904740c1873835
  | 6, 50 => 0x34c924eca408c79290ca3804e840290a4c804e0f0b0f71601d07532838470d0a435a0d1218e831ed
  | 6, 51 => 0xa4138544704c18650b1121031cc830e53b334351521406ceb65e13151d213c1320e12371488441b
  | 6, 52 => 0x340b97e8d5248180e4a40adb41521969813191bf121c0862173e0475ba160a40904cf80a44139029
  | 6, 53 => 0xd01b79c73358293ac0d04e1f7261e36880874237f5710b0da8700211c13569b80b1270081386e1a
  | 6, 54 => 0x2e9378980d084560f81336813106258900d88c18150a48888088439060da0a43311e203b0e40b047
  | 6, 55 => 0x6e0f034180b0920a4e440c18664398a87382cdb8a40d35a040342c8a04e0b1cd0b2071cc4705e27
  | 6, 56 => 0x342c290ae59c418b829150333922d750170d4a40740284cd36385608c54248297f1488b22b11c0d
  | 6, 57 => 0x2e8540a42c0cc298c02c0b02129013009d12bc2931c730e4c78bdfc0361d138f80b0da6344706100
  | 6, 58 => 0x34c490d42c009071189a688291041d34cdc3acd635e32150da688290a5a304dd3062313642c2c418
  | 6, 59 => 0x248028dc92378188d828714b4200184cca4038d706224248ba2ce358d02c88a3306c544d92c41c3c
  | 6, 60 => 0x11db78e9990a5de04ce48e5163342c03c417c80d810a6370c88e08336823010296542c04c0f24a37
  | 6, 61 => 0x7e41811e3d358130348513802060eb3dc5e060e804c2365d5f0a41b15a3c6dc173680f04c180a63b
  | 6, 62 => 0x4ed070342c35a4481c133bc02062431ce42904c3354092124034c0a13c298fc1811c7308cda8f82c
  | 6, 63 => 0x4c0f0841304c13034b94ecda074099241889dc78c4eb15a480620191c4704e463660b914de3b013
  | 6, 64 => 0x4d618e24e2e56711d1d8f81f3364d248f74cc189301892d3835cd5815fe1e64a31c392dc460a5a2
  | 6, 65 => 0x9316d3e0a40b16e04ded4ee50851d35542c4013b0d8792980d3c64f0b0a42923704c2983c1337d32
  | 6, 66 => 0x158ec391e7060183a1338f4a404c4f04c090d44e948133b1c50c653948180e4da944093accd5bc29
  | 6, 67 => 0x71c1879c2c11c1895cda292560b8cd2a8299540d0602c0f8a465c9240e540b2080cd073363d0b039
  | 6, 68 => 0xa65b0081b1cccd96a5913e4b0618e248d7060ef32258150924e1c60a537334c30e4130a42904e27
  | 6, 69 => 0x34a45c1989851d9818e11c281e65f201100a65e37c3c630ff974470e4040b199970922488311c0d
  | 6, 70 => 0x5be52035000383e290da94c1304c1806da2328ba150920f04318485290d51388598d2c0619b98884
  | 6, 71 => 0x4c4999da20741d1504674a6636802158430756706047994028f53304c290093b3a0475be2b04e64
  | 6, 72 => 0x334476bcc04b02904c479b4290353b6dc4e0b0a40626c9ac139a82c334a4368411502c9a4a49a041
  | 6, 73 => 0x9980d200139cca4120295913851e726dc809742c9c4f89c013034470fa649bdf804cda9b9af12054
  | 6, 74 => 0x9902959c4720c470a4a4454450a48004c1334c214b5523684a9d0a63581b0e413369882908047401
  | 6, 75 => 0xa5880602c1501d2901b5613b0ac290367604c189d6490a41b998a411c560a42c3346e0096f32864
  | 6, 76 => 0x34470a66f9e6780a44f7c9af2dd5a87c4e0c45620c47230cd094180a66d2902c9dc294005436847
  | 6, 77 => 0x34c543d01b0601313cda57c13150612497317c1718413772733541804c293705404c290d53f0b092
  | 6, 78 => 0x1521b3c0049fcda04c1370e72974542ea7e9f40211c2c60e7c1ce7b335a70a45413a3d0f8339e843
  | 6, 79 => 0xa0847248a4368293adf8034c87e0eb06c470086152013a040d0a6081504e08c1d0a43929276a0002
  | 6, 80 => 0x138dc3544f24909074133b41306c29576661219f29080a1684139f31516f3fdf39928311c5413813
  | 6, 81 => 0x70021138b69f0130748503448024a41903911c8c04ca4290839e8da060181cd6f1ac29152863344e
  | 6, 82 => 0x4c1b298da0d1af0c4093300908413004ce1381849d640f44e9b9560e41304c293428713a7e06e67
  | 6, 83 => 0x3c47349c29339970b1972910048439094d00e4922001b7cc4706e5f11cb7024543b2884145413dd2
  | 6, 84 => 0x2485404d070b171330542a9e83701304d9d5584f151584b418a280d04e890a4138b461060fa59e38
  | 6, 85 => 0x1209211cda7307e1ccfe008130a28b20c4789d03034131504e0e68887d4d0a4291502912413291d3
  | 6, 86 => 0x138a413c2c2d492a402904d970868f15039a389a9e8732902c8e04f214183c4642010520e8d9fa8c
  | 6, 87 => 0x438a40610706ca411c137444e04c2904e910e43934c47214470a41837018138297cd88290a404c4e
  | 6, 88 => 0xc42c0a463008a404d168584700927184130a454
  | 7, 0 => 0xa6d4b0cc1d0b29a70c54a641ba6297370da8fc1804cdc8b29636821454da0a695a529311d97a4818
  | 7, 1 => 0xa8c1b454d604ea211c297e2a159ceb290a40e533062a02929f0a69e04e9da702906c413685406018
  | 7, 2 => 0x15018aa81368c18a0813138473dc0daa5153344e076a8036a70380d04c613dc1ba9aa53702ca9013
  | 7, 3 => 0x522b32e997076b2338924dce0ac402ac01b65ea197d670610bac2aaabc23ab873ab4e4ab15a062ab
  | 7, 4 => 0x590da060e06344706c2c11c2304e86354e106eb336813291c4104133381d036b538510076b404c1d
  | 7, 5 => 0x11eba062b904c2904cba292b8035480601b04c180601d3fcba138a406018add3b06c1b04eb659c41
  | 7, 6 => 0x74c704d66af4d65563f292a43dcb906c18060b93881b06018060a4556bca9d580a58f3fc29aec92
  | 7, 7 => 0xa9018442b00340db05d31e5bf036c0524da034d78e41d11c47062bf138eb369bf1e441af8183dd1e
  | 7, 8 => 0x3f90b060133b013556c706013b181bb16c42e5150b2c3ae829074180a4925692d742b042418b0813
  | 7, 9 => 0xb2c131599e074180b01b09413b2987a54eb0741d0944704d073695a392c80a454b25d206ec8a9cdc
  | 7, 10 => 0x65c2b106d0a6492400540e5f13f966104b704c138b1970616707413b3cb71cc1b06deaa6aceb36cc
  | 7, 11 => 0xb0470741d7e297b4c2365ed2b4447400eb38018060474f4293701b0a4290b2aa380e25542c07447
  | 7, 12 => 0x1381810d671e4130a6d504cd611c130a68671047036d474c2906e4d060923213306dc32901304e94
  | 7, 13 => 0x3ad4831ca41cc1824a43290473dea50758f0a6d60cc79a76ac34c0d3dca43901d150792e42c4b413
  | 7, 14 => 0x4c183701d04c54a193b52d2da80e0290800a699150183b0ce04c4e06127b5cc85241304c130741b
  | 7, 15 => 0xd428336b1b64ba7bc23adeadb61463544e9341b24acbae41837197424c8635270624d4cdc4b0133
  | 7, 16 => 0x4dbf152b22482906edb04c56b38543881da74e0076d0af01b04ce1368d7074130a0094b6da2e946
  | 7, 17 => 0x4d97abadd11edc060ba06dbf7329a524eb0e41804c470601d11c2911c1b0f2aa11e9e248734b555
  | 7, 18 => 0xb1ec6356ab370d7b12dfae9c4b0ab3372a00a4d0a589206d1534cff15092b795504dcc426b3a4cc8
  | 7, 19 => 0x290fe0a4fb2909203d1eab01db8d7342c471e5361cecdaf6e204cfea756604ecdb86e024818060e4
  | 7, 20 => 0x554a436818b22d5402e220d973ddc3b42c0b295506dbf3f81d06cd5034394541333418074dc04c29
  | 7, 21 => 0x3581b35d07a5c18b918f2dd2aad41db205424a3b076e438018b54a40601d381484f429060ec0b018
  | 7, 22 => 0xb542c1501b748e20a4470a429a742915ae670ee5b08a43ac13a562c06c1d62029598290741b0b02c
  | 7, 23 => 0x290c7ba4182904e04c1d04c4741c29a187397c1d7e0f7392dfa94d61e6e8b9c1304c2906d0011d33
  | 7, 24 => 0x3682934d660b02c034183681b964ba9d42c24aba49cc804e9c40275ba4561204e008a47300d8b01d
  | 7, 25 => 0x74790b013ba915a815a060da04c29518a4074c7bb0babac1306c7307413ba81b248547a95a06ec0
  | 7, 26 => 0x11edd35d5559cda0629a05d97202e05545435829b0abd3f8393b0d504c1804cc870c1bbb4923dead
  | 7, 27 => 0x2e84eb084706ebdbbc1d2ea9706c1307456062ee3ac2911d109942c15092748da73047440d61cc29
  | 7, 28 => 0x2ddc459cdcbcc2c074d304c13bcaf10b2bd0b0e20601bb34cd11c1d06c2504c2937035bc04824856
  | 7, 29 => 0xa4290b0dc70ecabd2ae3546e06c1d0b0f7290730b02906cc80742c074471ce3b04ea72492d0602c
  | 7, 30 => 0xae81811d72b9018588da15296bd41da75273dc54ac2c804c2ca4e2c70c1306d3bafce43684e04c18
  | 7, 31 => 0x1501d0741311d8d04eb7336f704c4e3701b03447bdae52913b060183ad0508447afee2a84130cc48
  | 7, 32 => 0xa823f65dc341cd76793b3f8fe06c3d04e6e0349297c3d0e6f9034135c01d2e8f4be00e04d6700297
  | 7, 33 => 0x2e94934c4731c0d0741d06d4f4b52daa9974ec1d560921cc4704d55b413b9d41d4019711ee913900
  | 7, 34 => 0x2e82c9baad0753d06029b181bb7146bec471e59704ed006d480741bbe9bf3f809368a41e428a8ed5
  | 7, 35 => 0x11ebdbec2c04cd3371463dc1b0a555b3ea50615a0e4d7a9cf7af4470a6f320cc7b0ac0426bd3faf6
  | 7, 36 => 0xa4a4152b10a4dc0a429380183f81334ebdbaeb049c18060cd8701d34c470609206299368540f567
  | 7, 37 => 0x740f04d668ed671525f7c41d06c1306c1344021150fe0b018a5c13b8039ac6e304ef124a9a202fc
  | 7, 38 => 0x6d3370ec25201804ebf0b039b5c9206ec2334e04004706c1d3b1674d81b49c1d0a5480340d0629d
  | 7, 39 => 0x6ef62029a63c4107418106e21509204c13060291501311c1b4d8dcbf44e3341304e9da702104eb8
  | 7, 40 => 0x8ed8f5181d4291504c1b49ce18207974edb0a44711cda03447062dd2e548062ad370cd06ceb2e41b
  | 7, 41 => 0x24b001e4dc04c13b00b604dc3b799765c1304ccebfd3d5ccda24a650749204c2c04d46bf8c82026e
  | 7, 42 => 0xbdf013701b06c79a7dbf0e53f369cc340181201d0869911d8f11d097308037013ad02c0b0c770c3d
  | 7, 43 => 0x7e2bd0cc1d0741d1501bb341831c18c0c1b0b056ab01bbd8134b53731ca4060da2901d4cc1dc0829
  | 7, 44 => 0xc1d1cc181d34e1c034180b30511c8004c183dc1305e623dc1d06c1808d0bc12a742c290741820109
  | 7, 45 => 0xa644706cdc13892202e43701d3801ba09ea3681307439b32d51502106edf04c29249a7334ba4b6b0
  | 7, 46 => 0x3681306ca40741d034dcaf454c00e10602c06e3b08cba3fc47c21367482906c130629dab53b15018
  | 7, 47 => 0x70ca4a6a3f0b01b2481306c540a484a181d31dc30a6c406c130a4133384e521002900daf42c3813d
  | 7, 48 => 0xa41b202f80623206cda03447248135200231e9e06002060470e50a1cc1d0a6d8248470a41312275
  | 7, 49 => 0xa6c392e7002902c07587ae507290414dc233b1730a45451a63138184e18f40013c24d504ccd10e08
  | 7, 50 => 0xb681d3fe9e455670601b0a42c357090a63b03421248133f8da0a41803441bfc13a66650e483aa8da
  | 7, 51 => 0x5902c52e08151c40b3054029d0b01d0a4293201363c9207479368d734c29acc131201838047029ea
  | 7, 52 => 0x65c1304c5452c393901334c18424a4076e259c310e4d504d090a44706ca45901d1cc1d0a4299581b
  | 7, 53 => 0x3be6e51829150130a413034130a447401958ed0a120173fcc731c2111c2c0a6c0bbd27c28330b10b
  | 7, 54 => 0x74794de3f0a456359c31041604cc7be40d11ca4c2ea7bd8180a447c0c1d34ca4074182482952041
  | 7, 55 => 0x74ef8c34134b41343c130b2b3358a404dbf42f0ca68920740d0cc2c65ce074c1824833a8cec0a6f9
  | 7, 56 => 0x741d08c13121363370e074feb093634c7398c4841c1804c0dae80d97c4e04ea304c1b06054368cd
  | 7, 57 => 0x11c7903698152b00a536bfe9e3dd37454c70a41ba740942548a6c18bccd5061e606ca452cfe3713d
  | 7, 58 => 0x740d62100034180b01b0a41b2902907418a70c806eba04c3c870d511c3c4cc0d3f907320138fcd3
  | 7, 59 => 0x2482c8ec542482c084139969d0a4210b1f804ee341c2913aa6a663b08429c3e9d06e79bcd4604c54
  | 7, 60 => 0xa527c490b372f0bcf11bd4134daf3a340f59127248920601bc40cd2eaf203ed90b14870c47a54eb
  | 7, 61 => 0x34d001504e936f506c18150390a30004ea904c1d061f8290290b01342dbf0604ea501811c130e413
  | 7, 62 => 0x6c02ad8790741b74847c4d0a0b01304c1db2ac2ab4130744704cd008ee736829060476304106c56
  | 7, 63 => 0x36bd23314060920a42c1cccd060d706c0d5563f3589206cd32482359c54034297491565c1836892
  | 7, 64 => 0x2e9c308cf70b04e3ff0904c180b0294dc473680d592ebbd4188ee8b120ba292cda32bdae70e04cfe
  | 7, 65 => 0x60e00a69c36aae38107b8cda41f1511e790a41d062f306c2c0601d06dd0400478fcf704c28074da
  | 7, 66 => 0x631808d1e35cc72931729013b081bc5818061d30615a35c47062e9ac4804ecdc34ef33f93b3ad0b
  | 7, 67 => 0x150d704c29a50d3034924ec39634544ed49138f4ab5974b5f8075cc1381b0a4a4c60ce560a42482c
  | 7, 68 => 0x49ea70601b24ace060130a4130ccc7076a7ab6bd0b10a2e429b096411d336f454060e104e3904ef3
  | 7, 69 => 0x7dab15ccb94ccfe45509ac029249078202c20d46a681804c2315029104f749c1b0a447a09bf08c13
  | 7, 70 => 0x4b44e65c8304ed7a4dc37e2b13f82c06d05062c71c44e0341804c1d0341d368738ee080768c2d429
  | 7, 71 => 0x988e0b6e9c0b0ffb8c13b427d34c1d0a41d06c13a76ec074290a447592ec11c137413b4eca47e083
  | 7, 72 => 0xc60130f8478a29f3f8ec150dc0e454a48183dc80150eb0603952319074610b013186cb0600fae6f3
  | 7, 73 => 0xa669407643060290a4134789231cd049edfa9483b7c0d39029ab5093681d1503e74c130b28106148
  | 7, 74 => 0xc6ad831ecc0b0da384136202caf46111cec4cf030b054402ba4ec1d8feef074c7385bf04d4bba01d
  | 7, 75 => 0x248181e527ab71b0f6b99880d076ce359157e0235c0d50a41d11eff04cf7060eb11cc804c2c07413
  | 7, 76 => 0x872f404dd30601b290d32901d06ebf520184f7070e6f33829d320ec10ce14fc2904c290b2b9292c4
  | 7, 77 => 0xb6c2906c477dc29c76b924a65a771c7482935d551500d2e82c41c8005eec3dca4370133729b8ec17
  | 7, 78 => 0xa9013bd41bb31642931f35c290b10710e3f248136201b32039b2c9236afd0e49211c1312319c7829
  | 7, 79 => 0x6cd5b302c3b24306d1e31eaf518130a42c11cd504c1333b204ec4e0d2c81041b0b0e413847b08da
  | 7, 80 => 0x4c1834cda06f22c8429620131e480bd41d04cfe060210a4da04ef1bbe8c0b1073201b8fca480ae8
  | 7, 81 => 0x7405474b1406cf711ecaae418a6013c6047b39c304d3b3926e380922e597359c404c180e4fe24997
  | 7, 82 => 0xa5cda3801d06c833681da74130a4dac39bf33418400291381d203244fc546f41306f23060c73dc2c
  | 7, 83 => 0x184130e71e51af5adb1804f1d0a6b136892a502c159c3060d611c484002904e9fb12860a49256839
  | 7, 84 => 0xa341b06cda0fac2a929d11ed53ac1335c1b3f8540a41dc7df10741304d5a4f5673f85459ca4bf429
  | 7, 85 => 0x11c7311f22061c4c84c70856704c0ebbc41b612dc741b1501315039062f5b1509bc01806013084d3
  | 7, 86 => 0x6f68c1581d3dc552481d04c7341c29c952770cda06054c529a04ce449d97b2edbae41d0a41865cd3
  | 7, 87 => 0x35892bd435a7c180b0da04eb190cc706136290d00601da7418bedf8b8b0374c1dc91cc38413062ec
  | 7, 88 => 0x138a43ad3d384a4c5d0906d482481311c394cc47ab4928bc1d0769dba01304ec22482304eb670c54
  | 7, 89 => 0x13847bf88c1501304e3f31cdc0741d04ec50758856ae641ec865c1d7e309c58293f8dcc262c36910
  | 7, 90 => 0x7409ad8134fdf8368f7540eb11cd004c29a9cdc0e429afc1321413620181381370c183dca42e70f
  | 7, 91 => 0xc982c0b00d0a44706cda2001b2901d11c1304c54321d204df804cba152793681d7aab0afc0934c92
  | 7, 92 => 0x74c708c560e418291640e4dc06039062b6c3d97248da1380fac4e1568293fc9a04c290b0da060d0
  | 7, 93 => 0x341ba4b27ac6c53ddbdb9946c24a404ea79882c370c7291d3c523fb6c1804c4765c54074cec4efb
  | 7, 94 => 0x4c4704cf76f4130a6f547997b60b91513304d2d0a41865ea32901b8fefeac2a30a40d248a42481b
  | 7, 95 => 0x3201b31dc31501da1a86035d30602c74df811d2704d8859c540b0a465c1b41d6604c13a741311edf
  | 7, 96 => 0x7e14611ca4b8c132913b0b039074e44ce2cc441311c134fce115029201cc151cb0a4c70a42c11ce0
  | 7, 97 => 0x11ef511c1b0b29d04cd535add0632804c921502c6f4e40601306023bd5274d829b08fe518134d81b
  | 7, 98 => 0x1501324a8611cce342868fc4811cb9339bfb7de3024da35c180a6b6355270749211d3d06ea334329
  | 7, 99 => 0x4cff04d362913bc5a43b8ea929239a9c39248290a42106013cac180a4130a45415150291f8ca80d
  | 7, 100 => 0x152e5518d30b0a424829c3c92b629db604e0b0470e4a4290131384706ca41cc92152c265c4759163
  | 7, 101 => 0x8e4137131824a93ae6ef65c133aca46fc565fc131901d7e0924d81d04d3b36b19ac6860c83933a9c
  | 7, 102 => 0xa6b57e2b104f1670c13a089270c5473282a9ea349ca434146b65463fc130602965ea9a4d970601d
  | 7, 103 => 0x11ca4518541501804ca40a68d11c541529504c4804c1306013ae43904c92151580093d4db1315092
  | 7, 104 => 0x1c4
  | 8, 0 => 0x7418a48a4cc01baf8180601804ebecbf2ea56f2cb41dbd725c3c1324b2c0630fc5c181e41d06c13
  | 8, 1 => 0x7418a5454cc1d20770fc973142f140350bbd41304cda07731ae6b904e92af81bbcb10bc81306e9e
  | 8, 2 => 0x1532dbd72e1532ccb81329018a781d2930f0a70faf83906ef206c13b6018c5c18036f2c5f30cc72c
  | 8, 3 => 0xa4892b6331a6092a793b138a406f30af95a4b40daf93324813c9714ae732a481b06c4704c0d07413
  | 8, 4 => 0x6013c3f2507714ae72e0a4181e41311c131e72ebd73204cdc07447bc83906013cc4dc4ecdca480d
  | 8, 5 => 0xc3f2c0769ecba9504c1b153312932ecc41ba549237092bd732c4013ae6f2ae41804f3304ed8bcb31
  | 8, 6 => 0x741d0a42ca4b170773306eb9b601d04ebe0b01da541806c1d13b25c5310cb2b906c1bbcb2e06c13
  | 8, 7 => 0x6e921514bc3e9536b31076bebd413bc9d3cb81bae41306c1304c130769e0632c1e413c3e9e06e92
  | 8, 8 => 0xc952dcc413c501baf829cc41d06331cb2f506e95ae695c3c180769eae4bacc6f5cc92dc4018076f2
  | 8, 9 => 0xa6013b601bcc41d11f17c941bcc01bc52f5ccaf2ae6f506e9206eb924b10bc813a6018af81804e9e
  | 8, 10 => 0x6c2ca4a98c3ef5cc9d206eb906c390e41dc5f10bc81806d0bc401b04d3b4ec4e1389206c1b04c47
  | 8, 11 => 0xc401307732a56f2cc413bd429ae6d8bd73406013bd73204d5a15331cc4a40a41bbc80d3681bbc813
  | 8, 12 => 0xcb013c3cda36b31c5c134ec1b13ab9cc6f5a541bbd429ae41b06c18076f2c4310c5295370dc06018
  | 8, 13 => 0xa601306c13bc81374dd30773104c1bbd73304e9507413ae42ccbc1804ebe06c1804c131072c06039
  | 8, 14 => 0x248dac5029a56b9bd732bd710cb892bcad8b6018c3c1b24a9524b1474f31bd533bd533bd6b9ccab9
  | 8, 15 => 0xa601806f3004d3306f2f29013bd5d3ccaf504c1304ef2c3c92c40a406ca424847b6018a7ab9c5f31
  | 8, 16 => 0xc5ed804ebe29013cc732a56f524b2cbd714ae6b9c3c1bc5c54a541dcc41306c13cc710076f5bcab9
  | 8, 17 => 0xcc81bb605404f1404c1dae41b1e6d824b3104ef5bd6beae49206314cb2d8c501304c1bc3c18cc013
  | 8, 18 => 0x18c5c92ae45474854748180a413b632cae41324ab911c2cc501324af5
  | 9, 0 => 0x24892248922489204c922489204c1304c9224892
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 6 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 8 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 9 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 10 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 11 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 79 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 79 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 498 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 496 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 498 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1719 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1712 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1719 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)))))) (range_split (range_split (range_split (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 (range_split z6_1088 z6_1104)) (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 z6_1280))))) (range_split (range_split (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376))) (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488)))) (range_split (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600))) (range_split (range_split z6_1616 (range_split z6_1632 z6_1648)) (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1604 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1600 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1604 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)))))) (range_split (range_split (range_split (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))))) (range_split (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)))) (range_split (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 309 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 309 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (73483751100060439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95532__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_95532__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (1355535950118987647481301735168086871 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [6, 1]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.not, [17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def f0 (x : Fin 7 → Bool) : Bool := (1355535950118987647481301735168086871 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (73483751100060439 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_95532__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_95532__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (6 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_95532__k12_aux
theorem PEqualNP.Outside.V_meta_95532__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355535950118987647481301735168086871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355535950118987647481301735168086871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_95532__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_95532__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
