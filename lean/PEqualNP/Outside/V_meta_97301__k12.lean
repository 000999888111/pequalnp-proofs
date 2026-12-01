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

namespace PEqualNP.Outside.V_meta_97301__k12_aux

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

end PEqualNP.Outside.V_meta_97301__k12_aux

namespace PEqualNP.Outside.V_meta_97301__k12_aux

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

end PEqualNP.Outside.V_meta_97301__k12_aux

namespace PEqualNP.Outside.V_meta_97301__k12_aux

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

end PEqualNP.Outside.V_meta_97301__k12_aux

namespace PEqualNP.Outside.V_meta_97301__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_97301__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_97301__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_97301__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_97301__k12_aux.BaseMask_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff17ff
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1717ffff1717ffff1717ffff1717ffff1717ffff1717ffff1717ffff1717ffff
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x171717ff171717ff171717ff171717ff171717ff171717ff171717ff171717ff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x13ff13ff17ff17ff13ff13ff17ff17ff13ff13ff17ff17ff13ff13ff17ff17ff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x115533ff777777ff115533ff777777ff115533ff777777ff115533ff777777ff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55555fff5f5f5fff55555fff5f5f5fff55555fff5f5f5fff55555fff5f5f5fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1515ffff1717ffff1515ffff1717ffff1515ffff1717ffff1515ffff1717ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x333f33ff3f3f3fff333f33ff3f3f3fff333f33ff3f3f3fff333f33ff3f3f3fff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x111513ff171717ff111513ff171717ff111513ff171717ff111513ff171717ff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(11, 3), (13, 5), (14, 6), (15, 7), (11, 9), (13, 9), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [11, 13, 14, 15, 11, 13, 11, 14, 13, 14]
def r2sG : List Nat := [3, 5, 6, 7, 9, 9, 10, 10, 12, 12]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [16557350781699]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x79df3bc4
  | 4, 0 => 0xd5ebc1265a09177657e3d3b016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555ff00f0f0aaaa00fff000ccccaa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xd4f4d484d4c4a634
  | 5, 0, 0 => 0xd4c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa13ffeb97b003aeb757b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf13f0c383b03f0033430
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 3, 11)] (by decide +kernel) (by decide +kernel) low_23

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_15

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 3), (19, 3), (11, 9), (11, 10), (42, 10), (19, 17), (49, 17), (19, 18), (27, 25), (57, 25), (27, 26), (58, 26), (49, 33), (42, 34), (43, 35), (51, 35), (42, 40), (43, 41), (57, 41), (49, 48), (51, 50), (58, 50), (57, 56), (58, 56)]
def r1sG : List Nat := [11, 19, 11, 11, 42, 19, 49, 19, 27, 57, 27, 58, 49, 42, 43, 51, 42, 43, 57, 49, 51, 58, 57, 58]
def r2sG : List Nat := [3, 3, 9, 10, 10, 17, 17, 18, 25, 25, 26, 26, 33, 34, 35, 35, 40, 41, 41, 48, 50, 50, 56, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9113e5436ecbae435bafac8c0f0260ba0bb58c45
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f303030303030303f000f000f000f00f0f0f0f00000000f0f00000f0f0000c0c0c0c0c0c0c0cc000c000c000c00a0a0a0a0a0a0a0a
  | 0, 1 => 0xf000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432085352075435065435205432105
  | 6, 0, 0 => 0x435205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5af4c1240e76f1dfffa50fc9fe2b3edbfa36d1d5ed7ef
  | 0, 1 => 0x1890e2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffcf1364c70f1cfff000f80fe030ec9b000c1806d367
  | 0, 1 => 0x38f0e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 5), (21, 5), (13, 9), (13, 12), (21, 17), (49, 17), (21, 20), (29, 25), (57, 25), (29, 28), (49, 33), (45, 37), (53, 37), (45, 41), (57, 41), (45, 44), (49, 48), (53, 52), (57, 56), (61, 60)]
def r1sG : List Nat := [13, 21, 13, 13, 21, 49, 21, 29, 57, 29, 49, 45, 53, 45, 57, 45, 49, 53, 57, 61]
def r2sG : List Nat := [5, 5, 9, 12, 17, 17, 20, 25, 25, 28, 33, 37, 37, 41, 41, 44, 48, 52, 56, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [67333226038533]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333300000000cccc0000cccc0003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd20f57f2ceb8dabadffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f03f0ce38ca9a4b07db7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_62 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 3), (19, 3), (13, 5), (21, 5), (14, 6), (22, 6), (15, 7), (23, 7), (11, 9), (13, 9), (11, 10), (14, 10), (42, 10), (13, 12), (14, 12), (19, 17), (21, 17), (49, 17), (19, 18), (22, 18), (21, 20), (22, 20), (27, 25), (29, 25), (57, 25), (27, 26), (30, 26), (58, 26), (29, 28), (30, 28), (49, 33), (42, 34), (43, 35), (51, 35), (45, 37), (53, 37), (46, 38), (54, 38), (47, 39), (55, 39), (42, 40), (43, 41), (45, 41), (57, 41), (45, 44), (46, 44), (49, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [11, 19, 13, 21, 14, 22, 15, 23, 11, 13, 11, 14, 42, 13, 14, 19, 21, 49, 19, 22, 21, 22, 27, 29, 57, 27, 30, 58, 29, 30, 49, 42, 43, 51, 45, 53, 46, 54, 47, 55, 42, 43, 45, 57, 45, 46, 49, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [3, 3, 5, 5, 6, 6, 7, 7, 9, 9, 10, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 25, 25, 25, 26, 26, 26, 28, 28, 33, 34, 35, 35, 37, 37, 38, 38, 39, 39, 40, 41, 41, 41, 44, 44, 48, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 56
  | 5 => 381
  | 6 => 1748
  | 7 => 2199
  | 8 => 503
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc9f50d5e520c1cd6
  | 4, 0 => 0xf76c24f1f636a358f2909eb4ef17f798cd70b14fcd2bf46dbe898cd3bbd1e3c4af8170f3af4fb3b6ace05266a582f224a078a48a9fdad96e9e0841f99d17a6fe97794757944750b391b7cf2887098cad77d45a6e7715e29475333be16eb6047b6de5b701697ab88666e99d225f08d4735dab3e765c8c62c15a0ab8a3597c90f15722539850df895a46bc970a420da2853ce170ee3c5a806a3483feb33324ec963271d533310ee9272f51fb1a2cfe9fa22622f84425d1564125bffd831e21c5ca15b1c01f13cfc71912b1c53b0ee22e3e0b673a0805345a69047bf10602871629
  | 5, 0 => 0x1a9ebbaf1a3c3285195e22e1193dbff3191ed27718ef5f1e18daaa4518c09f19182c92dc181c819f17c90c7d177a500417516e4e17501ef716da688315eee67015bd83d015363d5a1457e99013b48925132cdd4d12c6dc0a12763d1912627837124f6a361159d4ba10b54001104efff3101436500fcab5ce0fc4479f0f92bfad0f9012da0f40df420ef998c40ec8c6cd0dbc3c6b0da160380d53bf380d2cf3290c8f111a0c5ab66a0c587a370c3dfa730b7030f60b380d720ac2181d09db83e809466ad208863cd807f35a620713d3be05c1631205b8b7d7052c07e90482eab8046743000391a1350287162901ac9f0f014ad0f400e7c35500b63d37005ed9c1
  | 5, 1 => 0x3d4408903cccb94c3c9e091e3c5e40573bda51bd3ac30da23a78da0439e87ccf38fe920a38c816bb38b6d6a13815e55a36e22b9e36915c6e364ed476356c28b43553fa0d33e5cc453370087031feaf6431c34d81319d70fb30ebb1f030d4f44b30bd1d0930a21f6e304ded682f98ab9a2f85125b2efea0112e39ffab2d68a4202cb332482bf433812ae4b1c32a6453562a465b08294abcbe2948dff2291ab4a228dfffb628065ab2279ad9d5278ca938277ace092757531b24701677243177bb23c528b2236bb29b22a240432117300e20f032bc20474d5e1ffc655e1fec802c1fcddf341f314d9a1f1c0dde1efa5a481ede97f31d3683ee1c1fc3c11b946285
  | 5, 2 => 0x5f8fdcaa5f77576d5f0469a05df0fe1b5ddb48355dc4291a5d6825d25ccaf8915c71ea925c1d2cfc5b182d1c5a22d6d959b714825996e3bc59332de75877285858666bb057abbe08578d0fb256906d8355aecb295492087e5474e86d534e8374533e68985339deb052f30504527de8b6524dcd9d51c5bd6e51882362516c310a4f92e5b84f6712c64efd357c4e8ce8ef4db6c3cd4d758f634d5a95354cc5f4394bd76f774b93e5594b2db84e4a3b519a492189cd4824759c47d08ccd47c492f246edf5c74596d7c6454e78f64467596c43bdf7fa43854fb14305642942e4e2b8425cdc7c40cde16d40badd9440ba5b35401d8e143fa8ca243e635f753d4f6ad7
  | 5, 3 => 0x89e2f8a98905613c889d14238856329d8755f6c1866fe7c285ccdd528570de8f84d430c2847841c084685ba1832bbec582b18d7581ba0da3817954f0814658d88032c19d7fe4f69f7ea3f17c7e5aeaa77e2718977caf05107c16f64a7bcd0dbf7b73ae0378d6bdc0787b043d78526e3b77c0c6b577a3b960773948f076d30ff8741371b672991797725baa49700758ee6fd14e256fba8bbc6f5956456de919cb6ddb9c206d05afd46bcedebf6b5bbc5e6b54dc716ade0f2b69e857c069a35b1d68f4d19c68cab5e7686d9fcd6840928e68033b8767d739b365c7adae65a8f25d6420abcc63c54abd6381214b6230fb37619cd1a06172cf9160fcfdaa6080ac3e
  | 5, 4 => 0xb434601db3ddab4ab3abf747b3440385b11f9b36af695d6faf55eeeaaf4fad79ade5e116ad95dc94aca320aeabc083b9ab70a56dab336095aa20396ba8dbc8cda8b93737a7a3fd02a798be06a646f43da5d168b5a585568da4ad2b6fa44e1e37a3e4adbda3c80a80a3bc1daea3392991a2cae0a3a2c7fa92a22682d7a1956e45a078a48a9e3f48119dac2d199d28db9b9ce832f79c5998bf99d82bc89984964c9929b0f698fe1ac197ff72649648181d961c452b958366f69401e96693c40a2a93078044924b03c391f13f6291262c628ecffcaa8ecea08e8ea8e2ca8d8ff9ad8ce4be778c0981e88ba367238b5a66718b1227028af2c7348acc4db58ab3e31c
  | 5, 5 => 0xff84be7cfcbb0a0cfbf18a1cf93f36aef743c924f636a358f5f59009f12ff6f9f0223b53ef526fc7ed3afeafecf01651eaca9c1eea87aea9ea5e190eea4ef5c4e9ba2552e6b371bbe5180571e351b89de2fd99a0e1bb1cb1e13484e6e0ca3a6be049354cdfbdd76dde7a294ddd821fa2dd7f3393dcfc6c38dbc53304da3d69c1d942474fd7d04238d6aba819d69b2cd9d5e04d10d317d7a3d131acd1cf30c9f7cdecf6f0ccf7e2dfcc820fb7caae1dadc9f3c19bc940aa38c8e9cff0c6c764d2c4cddb19c3b4c49bc2ce6515be898cd3be040037bdb8fe59bc2bc0a7ba2dfa6eba10d588b9b82746b910dcaeb6eed59cb590f97c
  | 6, 0 => 0x5c3c28905c1fdb805a770920576c92505627fd20539f763051ef7b804ef6af904ebb28c04d6b3c804d1798e049d69d20482eab8043b317703f2125003ee7d0503dc75ba03d365c903d201c103bea4b003b34bc003a9ed5e03a3476d03a0f4fa0360c75a0337b92302fcfba802f4eecb02e58f2b02ddafc102d8594802bcfbc30288a8d40280d8c5027b432e0276619a0263ceef0246525d0240b0b902402263023c99160224f41f022429e40220f75e021e56b00210f4fd0209e4600204cf1001ef3870018e002301864c95015bab37014ae29b013e137501200451010d961600f3ed6a00d8e5c500c78cfd0071b45e0070e1f70063d60500598859001b1c23
  | 6, 1 => 0xa3fe2ed0a34a7db0a2babb20a29e4d60a2878b30a24e00e0a247bf209df532a09d2e6d809cbd8f309be2b3a09a1a1020997617f098ab14909806107096b17890967f97a08f76a0608c070ee08a2c07208816f3c087fcca4087e8cfb0872a4550863ad99084a3a73082ee07608265c8d08115f4d07fe3fd307f966dd07f1027607ebba0c07d7695207c90399079816f4079652990790ab31077bf7e9077a496707735a720772953507657b740759c8220759a7c007461d5e073c0d4907294c5e071bec2e07198c0706e8e2c8069959c706914bcb068aa9630673ed420665a223065eb479064e9e7c0640f8f306071a8105fcea2e05e376d105e0aea305c54fb8
  | 6, 2 => 0xf3aec1d0f39fcf40f313c070f2143400f0f0a780efd143c0ef542660eda8e100eba320c0eb60c160eaaa8ae0e9fc0db0e74341f0e6bfede0e6880cd0e5d2eee0e5cde8a0e570a470e46c3a30e428e5f0de1bbc50dbccb910db59adb0db12c9f0d9ceb350d922d560d8fc6240d891f440d7e66100d60b7ea0d5145fe0d227c4c0d213aee0d146ec00d0a60820d052be50ca3b5de0c9f78540c9b51fe0c8f111a0c8ac1b80c75a06b0c70709e0c4a0b790c4514960c2133e40c1e936e0c1d13100c0bba520bfbfdc20be80e590be49acb0bb7f2590b9d023a0b4d1db00b4136a20aeea7970aeb2e650ae9ead70ab200180ab1918c0a62fe550a6032680a4ecc2f
  | 6, 3 => 0x14d9595914d2f7b214bd723b14b197d414816c901475de921450f87c14367eaa1401f9ec13e889c513da6eb913cc6aba13ad68fa13a460ce1344276f1342e5c2133dd4951324e9aa131c2210131893ac131381551307083c12e8889912ddbd0712d39d10129fea29129be2c4128a575d1279613a1242351f1206649d11f78ee911f3b8e911eafa2811d76ed211d2d0b111b3f3e411a1de281183d4061182c6e91171bcb2116eeb1311572f11112f88c911248cee1123dc55110c79011100f07210b54001108dfb00108351381072797b1067322d103215fb1004b54c0ffbfffe0ff62ce90fedee240feb10220fdc807b0fc3ec950fb1791d0f8aac2a0f66ac31
  | 6, 4 => 0x1a519e6d1a343e3d1a31cd941a25eb4e1a23d4d41a223a001a12755b19fa0cb419e4ae9f19a4c687199d7b8e199d01ba196ca7cb195c3283193b31c6193396201916943219151d481909d63b18f0cf6818e4523818ca9ebe18af80cd18978f6418917f9417f4cbe317e9672d17d47c6517ce8c2a17bfd77217ba9f93177170ee17406b1f172fd3b21719e430170db36c170b83b116fa7e9f16d6d09316cab25b16b7bd0716b5fea716ab8c8d165701d01653bfc416473b9e16313f931615b49115e6266715c8eab715c4c4c115bc7c0e15b8806c15ac2a1515a298ce15993f92158d7e831553d207154d2f661526978015268f36151b48d31515303f14f11267
  | 6, 5 => 0x1fd528dc1fb469791f9eb0ea1f7e81f01f6262e51f3866541ef766521eec0e661ee09f6b1ed347951ed0017f1eaf028e1e6fe1fb1e5d01b71e3cd9241e3308ee1e1608841e14f4d51e08e4c21e06cafd1de864821dca59811dafaea91daadea11d4bb1b41d4a39ee1d2538f01cf8dd4c1ce8298f1cc1c7601c9737d21c89f3191c7ea6831c7212bd1c69b91f1c3edbed1c39b7f71c23e8ea1c1775911c0f641d1c0316c31beae75f1bbf33121baba1de1ba1d29c1b87215a1b6e9d7c1b663ed11b32834d1b30e09c1b03841f1aed969d1ae554351ae4d3311ad12a751ac1c4da1abc21a51aadd0301aa3a4a11a97ec0a1a92ac681a9137701a89bcee1a6e68d8
  | 6, 6 => 0x253e0ff1253be3bf2518cfdb24efbb9a24d057d224bf849f249b79c924759751244a7733243c94972417a42e2416786f2406fccf2402d8e523f5ee3523d9945d23d157e923b002fb238ec989237b1fe72369c36523620fd72315db42230caaff230189d922ea9e8922cc354022cac72922ba5a8922b4741e22982227228c747b22823627227959b62272e82422649c5e22508f1622499f89223f994722394e802215f9ef21ee1b6b21e7878021dea2f621dc168d21c7655d21bc88db219084bb217163b7212acd6b21236514210818c520ffd92020faf5b120e3093720d3e93f20ca0a4e20c2b35620250929202215df201efaa42005532c1ff2102c1fe5a060
  | 6, 7 => 0x2c2e4ab62c0416932bffbc0d2bf9805c2bedc5d12be5f3fb2be557512bb6f7b52bb1f83c2b95bcd92b64e5b42b533c942b3d971f2b1ef6c02b1c5b1a2b162b822b0cf9dc2ab6511e2ab2b4c72ab140392a9652ee2a836b2f2a7fc5692a39884f2a0a1f0729cbf41a29b8653129a8454229a41173299b2d26298c2afd297de5972979221b295f47c12941f9d7290f0ba8290e56652903dc6c290134ce28fc70ce28f54f4928d4541e28abf00427f1c1e227f05cdf27dbdffa27a8dc5b27a74a732782f948275b9205273651b2271970ac265e3906264c4d79263f8ca3261b33d2261725492611cae92609ea4f2582335c257e8119256809d2254f9c342548a1db
  | 6, 8 => 0x3238f0143209c3cc31c5695e319e6c86316721d031088d6930e5f21a30c5f35f30a9d4a23097aa46305a772d304c501e30209e24301295173009c4b13008d22f3007407c2ff09e262fe8359b2fd2dc832f921c052f89bd162f80d9f12f7ad77c2f63aa312f579b892f4a25252f3697e72f09c9732efbabc92ee623c42ecb5d3c2ec077e72e9f17e82e9e5bc72e7d76d62e5f9ca82e524def2e4e94712dfcd8ed2dfca4452dfa56b02df9e6032df8d6522dd6ffb62dd1ad8b2dceb47d2d7eac952d68a4202d651ec12d555d492d4ed0932d2f6adb2d286d6d2d2083942cf6ecc32ce91d332c9eb2712c9c1faf2c950c402c93d35e2c83598e2c6f273b2c5c5391
  | 6, 9 => 0x382bf0e737e8f49437d969f337d1bf1f37b7bdc937acd33a37846be0377e5c10377c4b01377bf8e83754c4bc3747cdfe3747122337463042371275ec3707cb0e36fe7af5366dc1c03649991136487ed23618aeca3605cedd35ffd42635a33f96358f9b0435823129357a4b46356c28b435525527354fd5ff3543c16a35435f7e3529d077351ea9043511376634f6604934e415be34dc8d3234bd11df34ab5128349e8397349734d334912023348453f4347ac55a33fd04f033d88edc33d11c9533ce320d33b9eedc339a36b6336b096833671c963347b365333c467d3309a5be32fc7e7c32e4fd4632e3492232bfdf1432a1713b329797ac32951f293268995b
  | 6, 10 => 0x3decf9853d9315773d6e69073d658db03d6089e83d5352743d2c04b03d294ab63d22d0e43cf74d003ce2c1c13cd551283cd392f63cb986ea3cb2764d3c8cb1833c8903f13c331bbc3c2d61af3c22ba093bd98a393bd59e553baea3dc3bad3c423b7d18053b7415ff3b6c5d693b3d39543b3a508c3ad916173ac8a7873aa7052e3a9453573a8ae6233a89a1533a532a043a522df03a4ae6a23a3931883a151ed13a08b4483a02024839fb5db839f76bfa39f45ca439b9eed639b2d81e39acb54039a6d15b3985a73e39585e293956271939433a0539149a7f38d4220938bcdc7b38b72aee38b2333b38a6759d3883b06c3882118d385f4f11383ef5c9383a77d1
  | 6, 11 => 0x451a7cea45187c3644fb78d844e2737744b5f23c44b2fa0c449179a44484bf6b44816812447e59e444767a3e4467596c4459c9ea443a685d44177c7843fd0e7e43c53d9943bb1fb443a6031e43a3289f439cf8a6438f4b5b436de4584365bd37431786eb43143ea742e842e442b5338a42ad9c65429497ff427ba6054272e4f142410deb422ec18641fabde641e3e40041cccfc141abbca841a0e5e2417ecd76417b1018417a81cf413870484064dfc4406493374034b735402e5661401fce32401341543ffd5c943ff23b6e3fec79283fdb501e3fa6295d3f89e3723f72537e3f623c733f304adc3f2774f63e7b9d0f3e26d9273e043fb33df5cace3df2511e
  | 6, 12 => 0x4cc706e34bef001a4bdd91b04b7ab7724b5b711e4b2e63d64afa77e04aa0de1a4a994a9b4a993d914a22f75249f8dcd249a651c549a52416499f12bb49974574499444be4984fe9d497e74ef497e066349732a27494fc69649473550493bf4dc49149a1f48facd0148eb7e4f48a391e9489e0c7b48766d004802432547d3629f47d0ab9d47ab3ae64783b35b47741cc4476a7b60475b5973474fc30546b0c40f46ab4d1c46a5e828467a69604671e38e464ff9564639f0e1463832744632383f46175dfc46068964460190d345d9b2a445b84e38458956d04584b1bc457a83134577f8a84572b473456dfb87456d4dbb45624755453591d245317110452a0781
  | 6, 13 => 0x532cafce53259f315302a98252951b295293f12b527c055552378dbf5216040d51f8409251d0477051b8994651b24439519fe40d518a1b89516c310a5108d17e5103930a50f7622850e4481950ca877f509a0cc1508cbf0e506e384d5069f19f506210e75061fe0e5047810c4ffa36fa4fde0d8b4fa2668e4fa0aef64f85d0be4f78c1bb4f6b3f0c4f5f97b54f32e6904f2f90114f018ba84ef986674ef442cc4eeacd1e4ee2ed5e4e9d75c44e8ce8ef4e7dedf44e7cad4d4e7699924e695ed14e42e48a4e3235094e1594024e0a0df84e09ec584e08c2864d97c79e4d8edfa44d8cdcee4d7af3f24d5d47974d501a8e4d34f5a44d288c404d100f504ce86b4f
  | 6, 14 => 0x59aa387f596d3b8d5951a9d959356f4c592c1923591e134458edf83958d70ce958c3b61b58bcfd2358913102585ec17a581e0aa658178a2958000af757f87f3c57c0fe85577cf31b5738c89657009bed56fa647356f965dd56f5484356e3265956906d835682df48566ce365566601ad564852af5633facb5608c4f75605ee6055f2918a55e3f0b255e3a3fc55d49af055c4d39e55aecb29559c6c445594f79c557784d655519d35552376a754c1722554be876f54ae798154955f8e549139985488f0e554761e8b546f0da554472c41543f855c54083c6f53fdd8ca53ed5d7f53d8b69453c6b33b53c4a74b53a4b44a5397f91353756eb0536b6af1532e86e0
  | 6, 15 => 0x61290975611a43b56108626f60edc01360e1902460d38bba60c3c5bf60abd14960641d69605cf992602bb2d35fdcd4255fc161c85f932b0a5f8fdcaa5f4579c05f3c4d2a5f26e13f5f165f485ed8598e5ecc78265ebab2255ea19efc5e976a925e8babc65e64b2515e04f39f5dffd2915da858db5d8901135d4b4a3a5d42b3765d2a52c85d26267e5d1ff48a5d105ac55d0338e85cb4d9595cb1fe155cb15bad5c77db4e5c7043905c39116a5c2e81195c1d2cfc5c0e49ff5c0264a85bdeabef5bca9ea75bb7208f5b6ea1bc5b49d8815b3ab9305afac1c05acd9b165ab50d465ab12b455a85c6545a6233e35a3b12535a1f253759ffe42e59ec447c59e18601
  | 6, 16 => 0x686d9fcd68675671684abdb1682bbc9867d59b0167bd506667bb5db4678953856784fc90676bb23d6769982f6738953967384373673226826727b37466eb8cd066e44a6966ad06a5667b89e2667616136675c27a6653eca7664a7a6266427f57663af16d661467a165de5ea665c7f1e165bc40d0657e37b66563ce926555a33e65333af364fbcb0f64d245e764d12791646fa79b6466010e6434df2963ee3535635d972d63274522631788c062facecc62d4cf1462ca299362c3f42d62c3571162ba08316286edd2624c58db624971db624056796230fb3762185ed8620d3d4561ede05661d813c061c2442461a21006616f2798616803d0614f457361464e05
  | 6, 17 => 0x706fc19e70504f92703777bb701d6163701232276ff522a86ff0f0146fe6d7376fd531076fb2fd436f8372c46f6b8a796f14f6846ee453ac6ee241d66ebd330c6e8316d96e474c536e351fac6e2410606dd9e4066dd298c36dce3ec56d7798196d6c8ec16d5aa3346d47fe956d36bf876ceb52476ce3176b6cb14bab6c862b8d6c4116f16c3eefa36c21d2206c20a5576c13d3c46be933226be31faf6b6c8db86b347b8c6b2ed6a86b03e5676b037a546af3fd5d6ac88b096ac43bab6a7b4da16a31064b6a1777f86a1490fb6a10d7266a10c1d969fbc9a369f1035b69b7b87869975f456995a67d697db51069721eb36929058e6917c18a68df3566687d1fdc
  | 6, 18 => 0x7976ef1679363c5079334228791366f178eb28f278e4d340782415f1781ea942781b7d7e77ea519077e0daa477b8366077a41e8a77a096e077559c24772dd007772382507721d81e7720ead2770175a176f8dfbf76c16721769e8b9d76360b0a75c43130755c37ee755855c5754e121e750a937674e5634274da57b274d433ae74a6b4777499b37f748191577452eaad73edac9673c2328573bf063b7397e2387397d8a3738d50a2737f0438736f5b8873580f7472f3ad0c72eb043272cbc19d72ae08b572a5f54a72878a4c727bcc57727039c272424eca723f03db718e49e47140c3fa71382528713103a3713036f171174ea470d8447570b2846f7081aea4
  | 6, 19 => 0x82d62f53823d0f9d823172d882064d6581e603c681817d57816a7cf38142114281252b088103242c80b61943809c81348093fcf980854553802bac837fda4eaa7fc580a97f89229a7f7287787f6c39c97f5676647f540cc77f3a0b917f1707227ee5ba9c7ee191b77eb988177e92c19b7e5fcb207e1ba9fe7dd560aa7dca2b207d8e09817d74a4c37d37f7f27d30fc317cf4a08a7cd5e1d47ccdc8a87cc0f2277cb729807cb131b67cb0de5c7ca423e57c5e2bba7c2cfebf7c0947567c05af887be795b17bba2dba7b8e94e87b40b9687b3832d67afa32337a89f1177a4491c07a25fa6e7a041f3a79d12bb379bf63cc79bafddb79b3a73079b133277983b71f
  | 6, 20 => 0x8d0c06738ccbebba8c88f5dc8c69fd018c612b338c29bc6e8c0b847c8bea21d78bd505418b766b3b8b6d6c2b8b4b9a2b8aeb8fb88ab73a4d8a8a06af8a5041d08a47c63c8a34f76c8a18015f8a176bfd89f5134589d05b2389d009e7898984eb8983f4c38963d3fc89410e5f892fa138891f6d86890376b688f6bf9588f18559887756308874d7d5883c89b8881b8728880cb05587c0b0f5878e82d6876329508755af5186638f5686565fff8643348c863fa199863bad74862f3644862144cc8563f9fa855186ba851dd989851c622284a4988284a0f884848abfbc843cd6ab83c794ee83c0cc0883b15b92838adad28373aa1f832e4de48326c7fb82dd69ef
  | 6, 21 => 0x9956921498c0f21498b5e8a79899c99c986b00499852c3d297ef9c3997e7c1fa97c62c3f97bb698297a6d95d970c4eff96bb7def96b975f69645c2529645861696366a68961c452b960cc5e795fd6b97958506349562efe7954e7dac9533cff794c75a8794b018d394af225c944b70029436e1fb9410f035940be62793bb99a09399e9379389df11937f9ed6934f2dc492c9abfa92890d2d927cc2599272abe1924b4ad0915efa7b912f1e399129b39191027ae390672e7e8fab7dc78fab2ab38f76f2408f346e288f2f69968f114f4a8ef12a798eaae5848eaa24fc8ea56b838e9116618e3ff3ea8e131fa28df10bf98de8e9368dc92fec8d7332dc8d644b3a
  | 6, 22 => 0xa46b4d85a464b501a449e919a439c38ba438634fa3f9f809a3dff278a39ce652a387c9bca32e8b6ca302d237a2ff1743a296fa28a23f04e5a2289759a1a20355a1776605a1698f59a13a62f5a0f12eaba0c02c2ea0a99746a01db34ea01ae359a01207849fe03efe9f73f7109f5386039f0aeb979f0083059ee51bae9eb63d339e9df9609e13da059de6ea9c9dce75759dca5ceb9db8a1379da015d99d990ab69d70b2ea9d12d1319ccb545c9cc4a53f9cbc88d39caac1ff9c6f54319c1a15d69bbf1e349ba183559b8520529b6c2d699b607eb79b5bad729afdcf6c9aac89ff9a33f4ec9a302d739a2512c59a2379f899fee0f799bd0b2a99a726ba998b4d86
  | 6, 23 => 0xb0828eceb01a55f8afa76697af8603f2af2ba6c9af16d433af07b729aed08696ae8771d3ae8017c8ae7d4c00ae7a07f8ae755d4dae6945c9ae6211a5ae4645a2ae25ba9fae0f20a9ade53914ad351fb4ace69047acd47f6bac72bf77abf7829bab84c9f8aaff0b6baafdb8a3aaf860f8aae27cdbaad792aeaa64467faa45d825aa3bd1a8aa09b30aa9f33e1ca9d212b8a99a58eda9868a8aa9550891a94a4e01a947c278a916caa7a8e62d9ca8d0b294a8cb6c5ca895b03ba8436620a8319cf6a81a4b4ba7c3e4e7a79c9d6da77d1930a76b4f4da7173288a6bbc524a68550f3a6349363a5f4037ca5e48862a5c5f9f0a5a4c81da4e5dea2a4dd2e20a4933112
  | 6, 24 => 0xbe41c602bdaad0dbbd8dc11cbd7e8731bd4bee77bd1497c3bc9355e2bc5fbb5fbc4fe7f5bc237ca8bc0fb82ebbb7c15fbb9554cdbb8b7e54bb679313bb31de00bacc42f9ba6aba60ba156a43ba04a7adb9a50e93b95ec9e6b924f23cb910dcaeb8e44ff7b864725ab839177ab7eddc07b7c8ec64b721b055b71a8f34b68300adb65fc4bab624ef48b5da9890b5d8941cb5b72fb0b5810b20b4f4da19b4e3bf20b4c90822b4c595acb49e51aeb45d867ab458db1ab434601db428acc5b40c339ab39d4d71b37d4331b35a7110b32fb1b7b3218e6cb30e766cb2ac7dddb28d4312b22b98efb1d5974cb198159cb17daeeeb162b54ab0e6f78eb0e5b414b0dc1214
  | 6, 25 => 0xcfb02dc7cfa2773acf96cccaceda90b0cec2859cceba588dce7a4a4dce053d60cd2f9a87cc820fb7cc5c51cdcc22a61bcc10aa7ecc06b91fcba60c8fcb073168cafec17fcaa823b6ca5d143fc9aa25edc96d19adc923fa37c91612c3c8794814c85f8551c84c6199c82d8d10c829e5fdc67a57bcc672cac1c66735e2c63c331cc61b55edc5f9f4f7c564a5cac50ebd55c40c756cc3da8eebc3c1d1d9c37339adc343f675c322c399c2dbf927c24b2f0bc2251588c1dcf752c19f8019c1959984c16e31ecc125e7e9c120879ac0fef1ecc0b12752c0a48a73c0670c18c036effbbfc54de6bfab032ebf5e68cabf1e13c8bf07e869bef7940cbee64306be7c9171
  | 6, 26 => 0xf221ca1bf1ea61a9f1d0b43aefe31034eecf7db0eec303b7ee23d08bedfee469ed3c8065ed3afeafeca4edaaeb16b5f7eb01a236eaa6e0deea4a6865e9c13ef8e989b504e8ee01dbe8d88633e83b562ee80a176fe7553bb5e6d3979ae62b5752e5f58e64e5b042b1e4dccb30e49d4e8ee46e6d7de46535b1e3792503e2d4f104e1fd7feee18d0093e037bf84df98640edefd2283debd4764dd86e255dd6eb54add1a5b1cdcb9649cdc1127dedbe06c38db53152fdabc9fa1da14dabcd97abeb0d9792c43d87fa13bd7f56e8fd7f350d7d6944d25d5ede292d5cd3068d488db64d41e9489d23338b4d1420149d13f2b10d125c1b8d0c62f6ad0bc9dfad00bd53d
  | 6, 27 => 0xfff15887ff3ea0c1ff2ee50eff0d80a2feea0b73fdf9659afc02cecffbe3fa4cfbafc72cfa331e36f899cd26f81d6ab2f7f8df4ef6b5bc52f62b707bf52ebca3f35d27c1f306c916f2ab5983f24a7904
  | 7, 0 => 0x3f5a31803e863b503c61cd003afd08103a7a7ad039a82b70389aaa703887dd8037feef9036514f1034aa84a034547c7033e358403354fe40331cac602e42d5302db817802d338cd02c4fbd302c256eb02b9da3102b06b5e02a7a996029a3e05028e4848027dd2a4027b432e025413300240b0b9023de7c80220bdc80212a70a01dfe0b301dd076b01bf50c301b60d1501ace790019fb52f019b811a019520ef018f91e40188bf720187b4d20183aeef0178a597016d7b82015f40100129179e01271ba700f26ece00e0ce0a00d64fc300bd628100aa571900a8eff1009978f50092426300814784004aa5ad0025265100242408001528ba0014ac1000053ce1
  | 7, 1 => 0x750f592074e33b2074a9e190749dc2007493bb1073216c0072330e4071ebcc606fbab2606e4120e06e2e06806e0c14b06dc1cba06d1977a06a9d42c0694c2350674bcee0661f081062c153d0620bd3c0614be9f0612365d05ee8e6e05df19eb05dba0bf05d2cb9505c6c8a205c54fb805b2eac505aa94bf05a82a2b05a7c76305a617bc059202ed058f39b40573298d056af0ba0567fa51055fb02705406a46053be41f0538d64f0533fba60532d237052b8f99050deacb050cdc2204ec2fca04e70ca904e3ea0204ddb57304d4175504cfcbb004b1bc0e04a87824049fe5830484e3e9047e8d150479dfb4046d45eb043f6445043d33b9042978390414a877
  | 7, 2 => 0xc1b94cd0c10da480bdf8fea0bd38b9f0bbc79f50bb355150bac83940ba8a9e60b70e1e80b64c0700b619aaf0b236e970b0d59c30af203cc0ae4e73e0ad79ab60acc9fe20aa4f3ca0aa0e59a0a75aa570a6fa3900a668a080a5e03e80a5133e10a4b0a760a4a18090a3a77c00a3643350a1c88f40a0eeb5709d0162a09a8b18809a12a7f09951e7809917c47097f4255097d96070975e90a096007a6093090f108f88e9108ea402b08e5ad5508c0717608c04d1d08ae6dda08a8fb0e08a59c0c08a53cc00895d519086df8bb0849753608359101082a1dbb0828fed70812e9d208028ac80801277907d4482407ce1bcb07cb813407c644650798ef0d079816f4
  | 7, 3 => 0xfc40faf0fb9a7030fb89c5c0f8f22d10f713d840f5e8c8c0f549abe0f4449ac0f250b2c0f232de10eeac9300edc4daa0ed51c0e0ed4fd100ecd7e060eccb7400e82cf3d0e7871670e69f5e10e5684bd0e50224f0e499dbe0e3e77060dfac10d0df8e8330df384db0ded94520de1f81f0de050250dcca99c0db766cd0daeef0b0d9915d50d7fc1df0d7b28520d52fdb80d4e55230d3f58fe0d3c03aa0d37803a0d2f75e70d235c840d1a20270d17b2ad0d16ec7b0d152e4a0d0b05da0cfdf2310cf9e6b40cdeecc20cd494d50cd408630cbbf41b0c952dad0c76b2fc0c7515ce0c4d96010c405b110c3de4c00c3025590c2ff16d0c26e5a30c2225300c1de1fe
  | 7, 4 => 0x148feb9a145be6f114529040144ddb3d1425a526141f8fdd140ddc321405939c13ff4d9413fd5d8b13e889c513b478a213ac2e7a138eec7e138bc72e1383ce791357233a134220d9133bd6551332ca0112ed65f812d6319e12ca7d2a1288b0461277a8dc12678564125ba4821255565b1236eff11227f09d121c126e1207319311b4999e11b3f3e411a747891185825a1182c6e911664cfb1165c3021148cdc7113c00b6112ec5f51117f3001100bba2110084d010faeb3210f31c5810deced5109959ad10987933108dfb001082e40b107eac71107c28dc106602d210391595101cf3101002172d0fe6c67b0fe3bfab0fdf613e0fd1d4910fcf05c80fcc143d
  | 7, 5 => 0x19bab7be19b45c2419b22bfc19763e0f19729319196c97d41954cdfe194a9f681937c60519324a891929eff6191694321907eea11900f9ac18fa400b18b26e2218a064fc189eabce189dfeec18917f94185ae160182077a4181dbe2818054bf517ec8ed517e17fa417d58bc317bc20f017919cb61783d36c1769b970176707ad1766891f1747ce4017340f39172babbb1714a0de16ed244d16e4f06916c7550716c4ecbb16a9bf7016a0d74d16749e4c1673e576161b607615ebf2fa15e9c52315e3d4b915c55c5415bf0bfb15a29c411578ae8c15653d68156233bb15554fd0152b3c71151f94c7151b48d3150c422514df93dc14d1b9a314bb851d149a4ea1
  | 7, 6 => 0x1df3a9141de93ccb1dd9276e1dd645d51db9edd31daf8ff81da1c6791d9ebe2f1d714dfe1d69801d1d64beba1d2535041d1ff9bc1d0c61251d0839f91cc1c7601cbc6c011ca1fc5c1c9308ff1c92106b1c88066d1c8242da1c6ef0421c6686f61c3444581c310caf1c152d3e1c1160c61c0feb111c014a391bf318101bd07d241bb028501ba9074c1ba123781b9f5cc01b8f4bc21b67bfdb1b5aa7ce1b50f3c41b5005df1b3609e11b2c75891b13bb7c1b0c122d1b01564c1af782c81af7262a1ae777391ae554351adb63bd1acb72991ab847d61aa077081a9137701a76b50e1a3c6d051a2448241a141c851a0fd83419f1274919dd7b8f19d3606619c5f3be
  | 7, 7 => 0x237754ba2371f15e234fd88e233e83e6232fdfb72308cf9f2304dae022fb216722a39c5a228741b9227d2b9e225735b922272e9b222383cc21f40ce021ea349621e938f621e1002321dc168d21d6d25821bffba721bc88db2195a69b219084bb218a645621883b57216cd56f216845b42156469b213b8299212acd6b2112506520fdc49f20e3556c20e11eae20dc7ec920d1d0a420b14afe20aee6cc20814bc42070a08e2059c65c2014b88420044b421ff874121feea6f71fd910571fc3edc11fa3ca1c1f49dc541f45831e1f2f304f1f0910ea1ee037e11ed593121ecad99b1ec8714f1eb906901eb1f0a11eaca2dd1ea89fbe1e6f046d1e4df89f1df5c4f8
  | 7, 8 => 0x2807443f27edaeb527ded55727d6774d27c93ad127c003a927bf8f0327a2b1ad277bf7442773e4862718f8a72707962226f3c2d426e2256e26c80b1626c65b7f26b7a5be269d04852691dff6268042812679978f266d2ce4266024602632df0925fd7cc625c7bf3b25c5372925b9dce325b7586925b515bc25ae8925259f1f6f25836aef2579079a2578e986256a2da725651281255eaa50255cb14a254f9c34254920962525ce5d2511132625044d2724f506d224f1d90e24d5ba0324cb8b5524bff09524bc32c924b4e40c248e50e9246a0b8a2461748c244f7a0a2414ac9723efb98523e4b78223cb2a4223bd856b23b0b50723aa1339239a85c1237b121b
  | 7, 9 => 0x2d727c8c2d4d2e3b2d4ca52a2d48cd4d2d0b08af2ceb381e2cdf28f32cdc123b2cd9d1a82cd99b922cd9989b2ccdb47e2cafca952ca409f32ca0cd432ca016f22c5e54df2c13df762c002f4b2bfb4c212be357312bd49bf52b9f72c22b9d09942b93415e2b77caf02b343acd2b0c54332afbe5a92aeff1232ad101ba2ac5b9242ab1ef782aafe6892a9e670e2a71985b2a6bb0532a3e98622a20277c2a13c24229dab51829d523c129c9cb4929c9501129a256b9298caa25297cc0d42935e7462920d6ee291bc8c3290c46622902148e28f04e5128e0b01128c771b428b2e1ea289dd9bf289b69732898a3ce2889e91d287632fc283bdc1f283594dc281da14c
  | 7, 10 => 0x317dda3a315f0dca3152907e31319486311656bb30f28d1230f1220030e763cc30dd2abe30d3ff1530b6d8d530b123c53098c381308ead5a30532977304e5902304cf6a4302f8f99302c87ea302a880b3012e4092ff39f242ff1bf382fea989c2fcef3112fc8ffc52fc1b40a2fbca8982fada2282fa75c792f89bd162f5c210d2f52df4e2f3d7c162f27a1862f244e602f15f2d72f1482242f0cc4032f03ee1d2ee6a1a12edd7aa82ed1b3eb2ed106232ecd445d2ea15e5e2e9f17e82e79a6882e73ac012e400bc22e2cb24b2e19d2062dee78672dee4d682ded15fc2de5fa242de3d37c2ddc86752ddc0bb42dcf806a2dadc47c2d8a2b0a2d81375d2d7eac95
  | 7, 11 => 0x364f25383622fc1e361a581035f050a635d968a535d7765e35bfff7d35b6e279359ae37e3592eb57359128c1358231293574f6883565c475354c0f9d353cf1b33535d36d3532e67c35265444350e8d4334ea9d8534c7ce2534ae4d7b34824e4b346c53a4346473883461a789345c48993457b942340c055d3403b3df3401e4ed33e9102333e1110033df7b7b33d8322e33b8069c33b5a96033b3dc6c33b2c29e33b0f4e333ac4949338b1457337fa1c6333fecef32f5b1f632d4864e32c69f3432b01489329818b03281ed51327951d13278a3aa3276ea7c326960213268995b32681bf43217679232008a2931fea9ce31d983a531c427d731c32ec331b52cbf
  | 7, 12 => 0x3b02a7df3af3c39b3aefc9ab3ae45aa93add98ba3aa0418d3a9e17353a99cd023a8b73bd3a8916763a8906683a7c283e3a7a6f103a6372fa3a2919be3a1fbb5339f45ca439aa4f6c39a6d15b39955ad53987d515393fefff393738c13929bb1a392320c838f9f1d038ee1cd438c12eb9389e3ae43899b8e13887ec9c387cf532386dc6753865c14c3839e43038168c59380acf453807062b38019ffe37f723b837cb81f937c82cde37bb71f8376a4f69375cfd2437505abd374701c6374100aa370cca21370a73e83709d18b36fc90e836fc687836f8386a36f1a5a336de02f436d7b87036c90eb036bba0ba36936f683675237c36727dff3666efa43664453f
  | 7, 13 => 0x40a8434040a1669c40811af0403e738d403aa2ec400633023fe0c39e3fcfecc43fad42e13faa646c3f9ec7003f96f1e83f775e1d3f4469d73f36e8fe3efbbcfe3eca17bc3eb076c03eadf8b13e9bf4f73e9adc3a3e8136503e51fe3b3e4fe5173e3948983e26d9273e224e9b3e066e433ded95d93dc089333dbce0d53db2a2c53d927cff3d73bda23d71fd593d6a91643d3c97f43d35d18c3d10b9f73d0e653e3d0508da3cfa499c3cf4fcd73ce8e9cf3cc117773ca49d893c887e7e3c7bdb083c5fea2a3c54033b3c43a1fe3c3c2a323c2e28d93c1d557b3bfbc27a3bd23dc43bd1ee373bcc4b8e3bbb8b303b9f59253b3a508c3b33f5c33b22fa393b11ed54
  | 7, 14 => 0x459a7aba4591ff1b458feefb456cd12f4566e491456621344553c501453591d245303bb2451733524516096f451526ee4512459e450427cf44e3171544dbcc1c44d8eb5a44d5ebfc44b0b53e447f5f9c444e18914400e17d43ff470e43f8662a43e9f3ef43e12dec43d5dff243cfd02243bdd24743a70ae543a4a4f9439cf8a64362abf243358d15432c864e43063dc342f9159c42e4851042e11d4e42b870d042a5c7fd4258c7cf424dd2bc424d62df424c735b424c63d0423f8f0e423b0fde423667e74222f01b41f305b641b769044191a71341842d45417ae7e7417709754118691c410ec54a4103ace24103154f40ffb32940ee780340e7045440e06b1a
  | 7, 15 => 0x4aee95694ae809a44aac3dc34a993d914a6bdb904a6b23fb4a6005a64a5e652c4a4cbebc4a0a944549cc1a8349c16cfa49b6faac49a68b8149a0cb71499f41ff49995ee14988577f4965d1f7495faea749534563494735504910e1cf490de2b048f220d548c91b3648b7e811488dbb294887d501488041ea4861424c4838023c483280b84819470e480017ee47a969a647a9062e47a7bf1847a0981e4798997147960fd4477294e647623978473b00e6473a6d9247308869471a06f246f5e80846f506fc46e757da46da15bd46ba482546a31a04464f4da14646e00c46373f9e463514bc45e12de845df76c645d63c9845bf65e745bd00e645b5059c45b2ffb8
  | 7, 16 => 0x506f73195062f21b5050832f5047ce89503e3f225021bbfa4fe6377d4fc4d3114fb750c94f968dac4f87c10a4f7ae5254f5a6fd74f2fdf824f1af7d14f09552f4eef5b634ee29ddf4eb232304eac70544e8393474e8225634e68e09d4e5aaf8b4e5a8cf94e393e2c4e2e2ce84e1ca4aa4e162c9e4e022cb64df500aa4dd9ec3c4dae62e54da171e74d8edfa44d7c1ea04ce69ba94cd1a6274cc3be474cc021bd4cba213e4cb2d9fd4cae6cf64ca53e9f4ca0b7c64c89535d4c7f88724c74d9df4c3bfec74c24813e4bfbeabe4bce73ae4bc432324bafb81c4b9c124d4b7ab7724b651cec4b59e9114b4ef6a84b3060ba4b17c2144b0d4c074b0721694afc9a30
  | 7, 17 => 0x553008295522f61055073dee5500dccb54faefe554f4926e54b60754549d984f548cc5b55478803b546b9679544daeb9544d5c36544656545444f8895431b23f542e82fd542bf39c542a9fec541b76c253fbbe5e53ed427d53dc75bd53be501853b4559b53a98b99539fb7ea5396465d535b431e534c3a7b530dd6955302a9825301942652fe543752f219fd52e515da52dfc42352c6501552b23514528621785271f78f520b52db52084b2c51f858f951db4f1a51c4dc1351bb968e51b94a6151750ba651701364515b0c33514ab3ee5146f298513f899f50fece0850fcb6f250c215eb50c083ea50af841c50a37433509f8ca350903fbe50871a39508065dc
  | 7, 18 => 0x5a79a54a5a64f0cb5a486b375a2b544f59fda14059e3c8af59d8d2e5599d23675982dca9597460c8594545ac5943b165592b668a591f80e65916f36a59166efa58dd2e8f58c7185158c2ef5958bd7e3858bcfd2358acce97588ad642586da435586d653b584f69635830b88158304ff0580aba2258039e4a57f82ab457d412c657b0cc4c57ace74657a0789d579d43f8579b647d578a7e9757362f8857106ce856f5484356f51c3656dbcf0a56d3c25556ac91005695158656803d4a56572be5563b9aa7562c126856245e8a55f8209255f262bd55eaa36555e2aca655dcb79c55784b9c557784d6555f10de555e780a555672e1554eef9755440dc25539a68b
  | 7, 19 => 0x608a602b605ea918605cf992605c2bfe60407fa4602bb2d3601d50b96013f455600403e25fe410215fc8c0095faaa4325fa2262d5f83829a5f6bdcae5f66e6445f40357b5f1e84675f1837695f16df6a5f13a1b05ef83f6a5e88f3ec5e86d97f5e7bfcba5e74deda5e4644e35e3900465e38bf355e2767d55e1f89135dfc82eb5df313235dd47c0b5dc4fbd95da496675d73bb595d470a605d45a2725d1285205cb2738c5c90af7e5c8704475c8580145c7c04cf5c6f0df45c6240c85c4850ef5c47f1045c46243c5bb55b165b99bffc5b9966485b8166785b791fcb5b60eb4b5b4c7f215b212d615b1760205b0742dd5b0631845aef23a75aca5d735a96d7c9
  | 7, 20 => 0x676bb23d676ae4a9675e66dd6732ab5767103ec567068df5670425a966f87fdc66f41fba66e4cb6d66c0728d667b89e2667312616661adab664606fd663b4064661766a56606f81565e93dc065df9c0165dc67c365c7f1e1655c4e5a6539ae466511e6c664a6aa8e649fdc34645c98eb64545b1d6452eb0d6431cf4b6412729763df5c5263aef8ce63a5592a63965c286395b7c66376351f63668026632d205c6327452262f60e5762bc2e5c629b960b628562b16271ccbe6205d88361ede05661db876d61db2acb61d9161e61c69d9161a5907461a2505e61a0a91461959ca061727cfb61515b05614a3f2d61170055610981d060fba71a60e19024609ba3ab
  | 7, 21 => 0x6e27620a6e0d8dc26dfb2ed36db1357f6da035b16d7b8cdc6d6cbf2a6d4f0de56d4cc7806d4c1e466d2eb8f96d22410c6d1f9e616d113c856cfba4ef6cee2f236cc833996cb4bf456cacc3ea6c6b07056c453e1d6c42b8326c383a706c24c4ee6bf5cd7b6bee0e686be1a7606ba8875c6b9ca6a46b7a5d706b504f2a6b408f3a6b0e77016ad97ffd6ac5e7666ac0678d6aaaafcd6a8773836a8339f56a7bb2e16a5e2e496a41b0736a38ec4f6a1cb47d69d5be7169d0757469be6e3d697c5b6069548d24693e0e7b6936857069183bbd6903905d68bee2ec68832f49687dd01668273a5d6824d2116814c4b167fcab5667bd3c8767a5dec4679b2929679a9a75
  | 7, 22 => 0x73d637ce73c434f573b1119373ab9a8773a86ee773a727dd739605b47394312f7334bc727321729572ec99f572eb043272eaa5b272e3d16772beea2b72ab5f4f72a5fc7c728af81772800926725ce89b71fe46de71faf0d171f73c7071e3fb2171e21fda71cdbe4171c5b78b71c45d7b71b8b9ee71a437ce71999244718e49e471686d2e7162bd45710fb16270f3945670f1504670e3dc6970d5313b70cd5ae470be612170ac39d170a7275b70827fab706fc19e704a4f11702759d96ff0d9016fd553446f9d17036f987e2f6f7696206f6ddda66f658ee36f43ea976f21cbf56efc04706ef35a186edf7c9c6eac48236e9fdaee6e89a2ed6e7408676e5a34d5
  | 7, 23 => 0x7abd97ab7ab727927a5120837a32935a7a2c298379f15f8f79ef6f1079bafddb799d34767976ef16795b686a7941415e79245e3978fa5a2578ecff3a78e4f5a278d0df7878bb489a789ffcfc789be7d6789627c6788c2ff5786a66567869087e7862d6897860e63977e18fb277d2564377b942fa777857d8776a5daa77540ede773d6e7877300fd3771b590176f7253976f1fb2d76e3013076bbf7e376b13fc476af784d76abcfae769ada32765f42f57647eb1275f7d78c75f001ec75dd0ce375d1e25675c905bf75a42d47758859847582c11275176c21750a937674e4177e7480d247746d80797452eaad743b6ebe74391d8f7404923d73e7ee5673e5a4f8
  | 7, 24 => 0x82b7dc98829f101482930f55824f20f681a29664819c32b281957b358170c2f18168cc8a8167be348153847a81414c058103242c80fd971480e5759f80d3e75480c32489809c8134806943d180576af3805199b480458e7c8032d8127fcae6e17f8b9f887f1a8fd67f18940b7f1707227ef423fe7ec9c7b37eb814087eb3423b7e9f37be7e8710837e62c7897e5eb0787e2cecd07e1ad5ed7e151cff7de5e2f37dd464a17dd241b97d9e80da7d6e9ad67d6e825a7d15484b7ca027e27c9266867c91203a7c7e1f537c518b797c3f68397bf891e37beb5b9d7bde17317bba2dba7bb3936c7b9f80657b5f89e47b5ee8917b103aa87b07922d7afac6a87ae56f73
  | 7, 25 => 0x8b34a47b8b2f2b7f8b226ac38b1addd68b19b7c88ae435ad8aac706d8aa19fc78a9de2f18a88182a8a38315c8a1656d289e6106889c2d6e989c21aea8997b887898c341e8932106a8931321e890cd2e588ed27e288b6d63c8808037987e5a18a87d4a50f87d424798778f3be8778745f875926028737715887276c6e870c485c86f9555e86bb989c86acf24a869bf27c86453eb98618a37a860daed98602dca985c1934085b3ccb185af886285a1ba9e8574e5528569583985437c8084b1beab8426424684135e9583fa8b3383f73f8a83e1371583b34186834f6b1f8346864d834619258342e145833c7e948339f19c83324e8f83079e2782c9e5be82ba6682
  | 7, 26 => 0x934ff48a934f2dc493384e8a9328fb649323bdfe92baeec89296efa99289a99a92890d2d9277121392646ea3925becf99234e509922ed0e291f2313691e1923691cac90e91b18ab19180cfe59132cadd912e86b99129b39191176ef7908d554b9061903f901c386b8ff3586c8ff0a8ab8fc876348f98755c8f7d1bab8f295bc48ecef1528eb3ee738ead3fb68eaae5848e97211d8e7124918e1d627c8db72a9c8d95a0e98d9225708d7869e68d7627a08d73f9a28d1c9ae08d145d498ce6acb38cb905758c89107e8c86d0e28c50b03d8c491a168c120b358c1004358c0b847c8bfc04118bea21d78bd60d088bbc70aa8bb1328c8ba1dbf28b37033a8b3625d8
  | 7, 27 => 0x9c6d66999c6cacbb9c638aca9c44bee19beaddf79bda45ea9bd7494f9bc623109b65def89b5bb1f19b3cd8b89b2dce579ae20b659ac04df89ab180269a56ee569a4707359a43ff869a1dcd2a9a1c8ce89a0181f199fe87bf99ed80b2998bcfd1993f1922993636ee990bcb5898c3175c98b76a5d98b5e8a798a20661980fa25b980f33cf97ef9c39979e957997956ff49747c87496ed6b4b96d72ef996d01321967c8c2e965c95899635ae239603f29e95e9151b95d6492b95c7433b95c62ad9957fdd3c957a9ecf957a19a9953027609522500394ea2150948d326194872291947cfc899477c98794603ffe9445b554942d0a499400e2b093d99bcc93d933dd
  | 7, 28 => 0xa5219aefa51841d6a50c7df5a50738fda50155e6a4d35194a4b7b929a47192b6a468f3e0a4626ff5a4484375a4456160a4414996a413d934a406231da3d38329a39854aaa3731f65a32a47dca3226704a2abd7d4a296fa28a214873fa1ffb7f3a172db3aa15dc5e5a14eeff0a13a62f5a138fd27a13530fba11b5d71a10bf6fba0f1a496a0c6aa12a0be116ea0ba2447a093d74aa08d8ed2a06bbb55a05ae948a03a73baa039bc45a02ab1c09ff515579f846c869f7eb5b99f7bf9f09f67cab99f190a979ed140a09ecc8d569e7b41be9e6f30de9e672afb9e4ff7719dfb72369deb9d439d1c0c8f9d185a189d0f1b609cebfdea9caed7489c7f14889c6f5431
  | 7, 29 => 0xaee5e214aed822e5aed207f3aeba08ffae8e3c58ae7a07f8ae49084eadcd7a96adbb0c5bad09eef0acbf819aac6a27a0ac614bdbac4e358aac4bb155ac2ca674ac207a85ac0d8531ab84c9f8aaf860f8aaf7e2b6aab59f25aaa40444aa98f8b4aa67c1edaa5027c2aa0f9412a9ce7a41a9925c3da9818b2da97724a4a9744f92a94faecca944cd73a93978e1a927f774a91b1992a8e62d9ca8442ce6a8126a7ca7af40b0a78974f5a77db8c7a77709d8a76b4f4da76199bca7352dc1a721479da7147ac5a6d49e51a66aaf8fa65571c8a64e8b36a5fc6fe3a5f1ecc4a5ef21d7a5eb0311a5ea9f91a5d62380a5d302cca57e47e7a5789ecba54b1580a54714f0
  | 7, 30 => 0xbba3605bbb9554cdbb7be6e9bad421dfba47a138ba2fc850ba1ac1e3b9cec865b9a9fe89b9a8cac8b95bf854b9357910b9238bb6b91f90c3b8fa157bb8f04debb89f0619b886036bb7f96484b7edea51b7ec80c0b7aef41ab791368db732dc51b6fee0c2b6c4937ab65b2236b5af91d3b5902909b57ac8adb5151766b4f848e5b4bbb986b4ae3bd5b4576ebcb35f22cfb345a3a5b2f698f4b2dfd59fb2aa4fc4b2a00218b28bb2aab274a0a9b26a3914b21cccbcb1f1e989b1b90588b1b80fbab1918fb0b16daea2b146c193b0e0351cb0d183e5b0b8d335b03a9b5bafbbda67afae9a9dafa76697af7e5c2daf6a54ceaf359018af3327ccaf2498e4af18b054
  | 7, 31 => 0xc93653c2c93615f1c90dcec6c90b667ac90ade85c8ac0975c861da35c8314ce3c82649cac8144c74c7e4a317c7bf284bc7482f02c7147b79c6e85493c69e7be3c673f56fc6478a4cc55d93a5c53b428bc4d7be61c4bc0901c4755f1fc4628c2dc3e22da4c3d59e60c37b4137c368bb42c331d3dec2e7ba3dc2e2fb5fc232b877c1fec366c18fbe0fc16eae9ec158b17ac157bd32c1558437c14db770c1438dfbc13fe9b1c127140dc0eb8503c0e82d6ac0baaddec09fd083bf762805bf4a4801bf48c4b4bf12365abeab9042be4929dbbe42d1bbbe04ba19be014fb1bde508e2bd1857eabd12bed1bce0ee17bc29ef1dbbf2c6b6bbedd746bbecc5edbbbca07b
  | 7, 32 => 0xd8ed43cdd8c3bfbfd7dd9946d7806269d7120befd6827ea1d67efbc7d5f72ec6d5e6dcbdd5cb69d2d57f7a4cd55324bed5340983d5311848d51f7162d4bf2407d4a3bcb0d39eec29d388e184d357bc82d2e347b4d2d17233d2a6e32cd2818fffd23889ebd227a095d1ba769bd09297b6d03a22d3cfb93b24cfa8f22ecf6ae6fbcf49ee88cee27a34ced1b316ce95b829ce87419dce1442b5cdfbffc3cdef810bcd20b155cd197cd1ccf52781ccf29522ccc52a17cc5dabe0cc1168e4cbf50b6acbe8bc9bcbde152dcb69ce5ecb349801cb199ae2cafc3a61cad7f953cab12130ca54dc08ca3efb63ca17292dc9f8ee7ac9ea6d51c9d34933c9ca8729c98b03f2
  | 7, 33 => 0xf1ce1097f1b2d8fef17c7acbf153f5cff09b91cef02d76b9ef95be8def7ab892ef3f8a25ef2c4c96eee0a72feecf7db0ee23135cee0296c1ece046c1ecaefd5dec41d777ec15bfe8ebd032e7e9e17778e9d0ea74e96d3b16e96a477ce770e912e6d3c175e6aaed47e62b425de59d96b3e50cd6afe4c6582be42d1ab6e3609dbae3247725e31c2994e2e75c7ce244b55ee23a18e3e1d5d790e1909ee4e0e0bbd7e0b9caaae0b13948e07f22d5dffb111edee4c313dea4ce9ede020722dde38353dd3bba32dcc2d6ebdc56894adc05d2a1dbebff0fdb95469fdad423eeda868036da5c102cda36c061d9f70451d9c9b650d959f241d95402cdd93d87e6d8f816a5
  | 7, 34 => 0xff6c8312ff2ee50eff0d80a2fc02cecffbe92245fb797b61fad3ffe0f9f779d9f99310e1f98072dbf761d6adf7153a95f6b5bc52f65316f9f61d721af6144ec5f535e655f52ebca3f42bd9dcf4211c37f2abe031f2ab5983f22bae07
  | 8, 0 => 0x116093e1111d5c611106cdc710eee49c10dfc44d10bcd6ce10af5719108a8de8108a262d106602d20f970d4b0f1c517e0ecd7e060eccb7400e9187990e62c7b30e50224f0de1f81f0db6ae630d4c5b2b0d359d660d31a8270d2c2e290cf6d6570cda57470c11c00d0c041eab0bedd9ed0b8bbf6b0b5d6d290af1fed60a9f6c030a5133e10a4a180909d69a7109703723093db6800907828d0801277907f0d02407e6419707a389060790ca2a07695452075d3abb07540f0806e4120e05c078cc0544cdf6052b8f9904be9b5d0499b2c1046cf47e0451cc9a0306fda902fbbdeb02f5fddb0296fcee020fff7e01dd076b01c0cf2f00f8abef00f26ece002f4827
  | 8, 1 => 0x216845b4213fea012136416c20bd10b42085ba6f2070a6002039fdd71f28e87e1eb180c41d42c60e1d291e511d0c61251cf1298c1cc9b3b41c1a73291c1160c61c02e4e51b9b06e31b54b30e1af782c81ae554351a52295d1a51558f1a44266019b22bfc19b15e6819728323196926bf194d07b418bc18ae18b98c20189246be184d71d41803566017c02815179ba568178028051742223f17416487172371541703b38d16ed244d169f5cd9169ad4dc1658ec56159b56a6155b070714c25be7144456111439cce4141f8fdd140ddc3213ec0a3313b478a2134220d9132809e312fd05a512c7ac7e12a036a6128177ed126f593f11f546a611c9fc5911b6e00f
  | 8, 2 => 0x3860df7e382614fb380b1a5e376a4f6936fa74a836aa15773661bf2536209e15358f846f35895b0434d1c21a34bd92e334bca48e33dbc03533c0c90033ac49493387c5c4335495453265f79931c32ec331b30d7c315f0dca30b17a1b30a941483092a0e2307f0a6530452eee2ff1212a2de5fa242d2b64b72cfda1512cf45da32ceb381e2cc710002c9d909e2c8995d12b5379482ad2a9b429ac83962990644b2900b4f728a5bcb427ded55727c93ad127a4a9782781934226dddbc7268e2ccc25956519257200952547379b24f1d90e24c639ab242a74e023fc0e4422f2b39022b3913a226d9e5f225227cd2238b79e220a9a9b21f40ce021d460ea21a9023c
  | 8, 3 => 0x4ed13bb34d2e4be94cd3f7294cae6cf64c50a0f34c1021324bba97004b36c4a04a258bc54a0c99e049e5240849dfd61948a30f48480017ee47c09368477294e64749554c470ecdb246e757da455fb1d044aae862449d41de448b58424488eff643fdcee443cfd02243cb072843a4cbbe42de074342a809fe424b4c73417604ab412582f03ff9d5ab3ff1a89f3fd242ec3f643da43f521ef63eca17bc3eb72f933e51fe3b3d9f9c853d9cd9ed3d99f5103d88f5423d7b1e3a3d41059b3d0508da3cf2ea2c3cc117773ca49d893c8ae61d3c79d3023bcc4b8e3ba453603b8c25f93b6b92a33b4067bb3aa5adab3a9cdd1a3a2919be3a1aa6c23a1a9e38386dc675
  | 8, 4 => 0x6a20792e69da458569904ec9690b0d3968f8c50e6874221a686021f6685bd80f684ad96a68273a5d679b211f6716b47367108e5267103ec5664a2e4d655e0be164ede01564d6e24c6438425e63ff7f4763e020e463d8096f6271ccbe620d6f8d61ede05661b3740a619f6a45608a602b6013f4555faaa4325f938c875f40357b5e471a635db7a25f5b8a9b545b1760205a9a33625a910ab5592b668a58bcfd2358652e3d567ab1f4564fc8785619d07f55da7180555e780a53fc1e2653d94335537f76e6533d435d5325690852e1023b52d41b9452c6dafb52b2351451646639509f8ca3509cfade5046c4424fc5f4ae4f85907a4f4e6d214f2308104f1c75a5
  | 8, 5 => 0x8c5ba5cf8c53b6888c0b847c8b3625d88969c35588f2ca4188a3b6dc878389bf877f470c86bb27768646d6de85db428985b3ccb1859d96c6857f377784d0ab2d84135e9583b31a7d82fc9636824f20f6824ebd76810644fc8077f7197f82a65d7f2d59fd7f1e4fa97e67abc27c3a52057c1b05047ac297f579fc07f678e4f5a277cbd182779b444e76abcfae7663a7c6764d3db576374ac775a33707752fd48173e927a173be14ec73a4843a739f2b3973793d2471e3fb2171cce63970f150467082196870227bd6700149d46f36b6b86e04382c6d7b8cdc6cd46e566bf5ec266bf2d3266bd02c766b3d020a6afb3f026af4746f6ad542766a866f276a75398c
  | 8, 6 => 0xba2b822dba11faf3b99fd817b9653685b8f04debb806c79fb7f96484b65b2236b5e0fc76b25ec8e9b1f1f8aeb1838f47b141b29ab03b1c5faf359018ae6ff2a8ad70b361acd99b96aba7945faaea7c7eaa70fe3da8f48ae1a77db8c7a64e8b36a61c3eeda5ef21d7a57263d1a54e664ba4234630a3ac4ce7a304b735a203df1fa0c6aa12a039bc459f9b20929ee8568d9e2954c09deb9d439b67b39d9b4c7f429a80d3c497de4ccf9790a9e0977c745d967edfc8960bbbd995cb9afe95a7016595546bd09542aab194ea215094acc9529477c98794213f909353153f9097011990943691902d5b0c8f8b65ae8f66a91b8f0252678dbf9f568d4f66ca8d2c30e4
  | 8, 7 => 0xf8350b36f7d668baf4da989ff3498f0ef29f8f19f28c5bebf1af9c79ee12c54ded36436aece046c1ebed4b1aeb406b8feb1c83beeac36ef1e9a376e3e836ca65e5f2c308e445238de1df1b87dea4ce9ede2570bcdde38353dbff73e2da067d68d992242bd7a32b09d5f72ec6d43a869fd4034cd6d175aa0ed03a22d3ce63f497ce16f6e3cdef810bcbbcb7cecad7f953c90dcec6c7bf284bc6dc9e7ac629c73fc5af49adc5164b1ec4628c2dc18ac36bc0edcc81c026c9e4c02126d4c016ba9bbfd6d0e9bf1a8222be2c3e52bd4946fdbd15572dbcc844cbba47a138
  | 9, 0 => 0xfe971ab2ee12c54de5f2c308d43a869fc0a94172ba47a138b40748eeb03b1c5fa42346308ff96af68f8b65ae8d2c30e48302b3d677cbd18269904ec94e31041e46d9577144efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee0000ee00ee00ee00ee00ffffffff00000000fefaec00fefaec00e8e8e8e8e8e8e8e8f8f8f8f8f8f8f8f8eeee0000e8e80000ee00ee00e800e800
  | 0, 1 => 0xffff0000ffff0000eeeeeeee000000001717171717171717eeeeeeeee8e8e8e80000ffff0000ffffff00ff00ff00ff00fafa0000fafa0000ecececece8e8e8e8
  | 0, 2 => 0xeaeaeaeac0c0c0c0fafae800fafae800ececececececececec00ec00ec00ec00ffffffffe8e8e8e8fc00fc00fc00fc00eaeaeaeaeaeaeaeafffffffff8f8f8f8
  | 0, 3 => 0xeaea0000eaea0000ffffffffc8c8c8c800ff00ff00ff00fffffffffff0f0f0f0feeafc00feeafc00fcfcfcfcfcfcfcfcf8f8f8f800000000fcfcfcfca8a8a8a8
  | 0, 4 => 0xeeeeeeeee0e0e0e0f8f8f8f8e8e8e8e8eeeeeeee88888888ffffff00f0f0f000ccccccccccccccccfff0f0f0fff0f0f0cccccc00cccccc00aaaaaa00aaaaaa00
  | 0, 5 => 0xfafafafae8e8e8e8ecececec00000000ff00ff00f800f800eeeeeeeeeeeeeeeeffff0000f8f80000eeeeeeeeeaeaeaea1111ffff1111fffffefefefef0f0f0f0
  | 0, 6 => 0xff000000ff000000eeeeee00eeeeee001111111117171717ffee0000ffee0000ff00ff00fa00fa00fefefefe00000000fafafafafafafafaece8ec00ece8ec00
  | 0, 7 => 0x11111111fffffffff8f8f8f888888888fafac800fafac800ffffffff88888888fefefefef8f8f8f8fafafafa0000000000000000ffffffff0707070707070707
  | 0, 8 => 0xf0f0f0f0f0f0f0f06666666666666666fafafafac8c8c8c8cccccccc00000000a0a0a0a0a0a0a0a0fefafc00fefafc00aaaaaaaaaaaaaaaa111111111f1f1f1f
  | 0, 9 => 0xea00ea00ea00ea00aaaaaaaa555555550f0f0f0f0f0f0f0faaaaaaaaa0a0a0a03333333337373737ffffff00ffffff00fce8fce8fce8fce8c8c8c8c8c8c8c8c8
  | 0, 10 => 0xcc33cc33cc33cc335555555555555555aaaaaaaaa5a5a5a53333333333333333a8a8a8a8a8a8a8a8fffaff00fffaff00ffff1515ffff15158888888888888888
  | 0, 11 => 0xc0c0c0c0c0c0c0c0aaaaaaaaa8a8a8a80505050505050505ffffffffffff0000ffff000000000000f8e8f8e8f8e8f8e8ccccccccc8c8c8c8ffeaffea00000000
  | 0, 12 => 0xf0f0f0f0e0e0e0e0cccccccc88888888aaaaaaaa00000000fffffffff800f800333333333f3f3f3fffffcccc00000000f0f0f000f0f0f000eaeaeac0eaeaeac0
  | 0, 13 => 0xfffffffff0f00000ffff0000eeee0000fefe0000fefe0000ffffffffe0e0e0e0f8f8f8f8ffffffffffffffffececececaa55aa55aa55aa55ff0000ffff0000ff
  | 0, 14 => 0xf0f0f0f00f0f0f0fff00ff00f00ff00feeaacc00eeaacc00333333ff333333ffff00ff00ec00ec00f0f0f0f0a0a0a0a01f1f1f1f1f1f1f1ffcfcfcfc00000000
  | 0, 15 => 0xffffffff00003333cccc3333cccc3333fff00000fff00000fffffffff0f0f000fff0f000fff0f0009999999999999999ff03ff03ff03ff031111111111111111
  | 1, 0 => 0xffecffecffecffec0f0f0f0f00000000ffffeeee00000000fafaf0f0fafaf0f066666666000000000303030303030303fffafffafffafffafa00fa00fa00fa00
  | 1, 1 => 0xcccc0000cccc0000aa00aa00aa00aa00fffa0000fffa0000ffffffff000000fffcfcfcfce8e8e8e86060606060606060fafac8c8fafac8c8ffffffffa8a8a8a8
  | 1, 2 => 0xf8f8f888f8f8f888ccccccccc0c0c0c0ffff0000f0f00000ff00ff00f000f000f0f00f0ff0f00f0fff00ee00ff00ee00aaaa8888aaaa8888ffaacc88ffaacc88
  | 1, 3 => 0xff00ff0000000000fffafffaf0f0f0f0ffaaffaa00000000f0f0f0f000000000f0e0f0c0f0e0f0c0cc88cc00cc88cc00555555555a5a5a5ae0e0e0e0e0e0e0e0
  | 1, 4 => 0xffffffff99999999ffffff0000000000fcfc0000fcfc0000fffffc00fffffc00ffff0000ecec000000000000eeeeeeeef1f1f1f1f1f1f1f1ffffffffff00ff00
  | 1, 5 => 0xf0f0f0f0ffffffff0707070700000000ffffffff11111111aaaaaaffaaaaaafff9f9f9f9f9f9f9f9aaaaaa88aaaaaa88777777777777777713ff13ff13ff13ff
  | 1, 6 => 0xffeaff00ffeaff001313131313131313ffffffffaaaaaaaafffff0f0fffff0f0fff0fff0fff0fff01515151515151515c3c3c3c3c3c3c3c3ece8ece8ece8ece8
  | 1, 7 => 0xfe00fe00fe00fe00fffffffffafafafaeaeaeaeae8e8e8e8ffeaffeaffeaffea88888888ffffffffffccaa88ffccaa88cc00cc00cc00cc00aaaa0000aaaa0000
  | 1, 8 => 0x505ffff0505ffffffffcc00ffffcc00f00ff00ff00ff00f0000eaea0000eaea000000000f0f0f0ffffffcfc00000000aa88aa88aa88aa88ffffec00ffffec00
  | 1, 9 => 0xf0f0c000f0f0c000aaaaa8a0aaaaa8a0fff8fff8fff8fff8f800f800f800f800ff13ff13ff13ff13ffaa0000ffaa00000000eeee0000eeeefafaf000fafaf000
  | 1, 10 => 0xffffccccf0f0c0c0fefefefefefefefeffff0000fafa0000ff00ff00fc00fc00f8f8f800f8f8f800ffff0000fcfc0000eeeeeeeeececececffff1111ffff1111
  | 1, 11 => 0xffff0505ffff0505fffcfffcfffcfffcfcfcfc00fcfcfc00f0f0f0fff0f0f0ff00fc00fc00fc00fcececec00ececec00ffffeeeeffffeeeea5a5a5a5a5a5a5a5
  | 1, 12 => 0x77777777ffcc0000ffcc0000fff8ff00fff8ff00ff00cc00ff00cc00fffffffffcfcfcfc0000000007070707cccc8888cccc8888cccccccc33333333
  | 1, 13 => 0xf0e0f0e0f0e0f0effffffffeeeeeeeeffaaff00f0a0f000000000ff000000ff0606060606060606000f0f0f000f0f0fff00ec00ff00ec00fffff000fffff000
  | 1, 14 => 0x707070707070707000000000ff33ff33ececa0a0ececa0a0ff11ff11ff11ff110033003300330033ffffffff11551155f0f0f0a0f0f0f0a00000000055555555
  | 1, 15 => 0x5500550055005500fffffff000000000ff00fc00ff00fc00f000f000f000f000ccc0ccc0ccc0ccc0ffffff00fffff000cccccccccfcfcfcf000000000c0c0c0c
  | 2, 0 => 0xffaaff00ffaaff00ccc8ccc0ccc8ccc0ffffccccffffccccfffffffff0f0fafa03ff03ff03ff03fffffaffaafffaffaaaaa0aa00aaa0aa00ff55ff55ff55ff55
  | 2, 1 => 0xf0f0a0a0f0f0a0a0ffffaaaaffffaaaaf0f0f0c0f0f0f0c000000000ffffff00fffffffff0f0c0c0ccccccccccccccfff0e0f0e0f0e0f0e0ffaaffaaf0a0f0a0
  | 2, 2 => 0xcccccccccccccc00aaaaaaaaaaaaaa00333333003333330050505050fffffffffaff00fffaff00ffffffffcc00000000ccccccc0ccccccc0ffff0000ffff0303
  | 2, 3 => 0xffaaffaaffa0ffa0fcf0fcf0fcf0fcf0ffffeaeaffffeaeaffffffffeaeaeaea0000000003030303ffff5555f0f05050fffff8f8fffff8f8f8f80000f8f80000
  | 2, 4 => 0xecec0000ecec0000ffaaffaaffaaffaafffffffff000f000ffffffffffff8888ffff000088880000ffffffffccccccccececececa0a0a0a0fff3fff3f0f0f0f0
  | 2, 5 => 0xaaaaa8a8aaaaa8a8fffff500fffff500ffff0000ffff0f00ffff0000ffff0f0f000000000f0f0000ffffffff0000aaaaffaaffaa8888888800000000afafafaf
  | 2, 6 => 0x5500ff005500ffffffffffc0c0c0c0ffffffff00cc00ccaaaaaaaaaaa0aaa0000000003f3f3f3fff00f000ff00f0003332333233323332fffffffff0a0f0a0
  | 2, 7 => 0xf0f0c0cfffffffff0c0f0c0ffccffccffccffccffffffff00550055f0f0f0f0f7f7f7f7ff00ff00ee00ee000000333300003333f0f0f0f0fffafffa
  | 2, 8 => 0xfffffcfcf0f0f0f0ffffececffffececffffffffa0a0a0a0ffaaf0a0ffaaf0a0f0f00000f0f00000ffff5555ffff5555fff0ff00fff0ff00f0f3f0f3f0f3f0f3
  | 2, 9 => 0x3333333330303030a0a0a0a0ffffffffffff5500ffff5500f0f0f0f0505050500000000f0f0f0f0fff0aff0a00000000f0ff00fff0ff00ff0055005500550055
  | 2, 10 => 0xaaaaaaaa88888888dddddddddddddddd4444444444444444ff33ff3300000000eaeaeaea00000000bbbbbbbbbbbbbbbb2222222222222222ffffffff33333333
  | 2, 11 => 0xffff0000fcfcffffffaa00000000cccccc88cccccc8833ff00ff33ff00ff00000000fffffff0f0f0f0f0f0f0f00000ee00ee00ee00eef0f0f0f0fffffff0
  | 2, 12 => 0xf0f0f8f8f0f0f8f8ffff3333ffff33333333000033330000ff33ff33ff33ff333300330033003300f0c0f0c0f0c0f0c0aafa0000aafa000000ff00ff00fc00fc
  | 2, 13 => 0xffff0000eaea0000ccccccffccccccffffffffff30303030ccccffffccccffff000033ff000033ffff00ff00ea00ea00f0a0f0a0f0a0f0a05555550055555500
  | 2, 14 => 0xcc88cc88cc88cc88f888f888f888f888e0e0e0a0e0e0e0a0aaaafafaaaaafafa0000aaaa0000aaaa7777777700000000ffffffff00f000f0f3f3f3f3f3f3f3f3
  | 2, 15 => 0xf0f0f0f0f0f0f00ffffffff0000f0f000000f0f00000f0fcccccccceeeeeeee00000000ccccccccccc8ccc8ccc8ccc8f0fcf0fcf0fcf0fc00f000f000f000f0
  | 3, 0 => 0xcececececececece0c0c0c0c0c0c0c0cfffffaaafffffaaaaaaaa000aaaaa000aaaaaaa0aaaaaaa0fffffffff0f0a0a0aaff00ffaaff00ff000055ff000055ff
  | 3, 1 => 0xe0e0e0e0e0e0e0e0f0f0fff0f0f0fff3333333332323232000f000f000f000f00000000ffffffccffffffffd0d0d0d0ffffff88888888885555555055555550
  | 3, 2 => 0xf00ff000f00ff3030303030303030aaaa5555aaaa5555f0f0e0e0f0f0e0e00f0f0f000f0f0f00fca8fca8fca8fca800000000ffffccccfffffff0f0f0f0f0
  | 3, 3 => 0xff00ff00ee00ee8f8f8f8f8f8f8f8fffff0005ffff0005eeeee000eeeee000ffff555500000000000000005f5f5f5fffffffff0000fafa0000fafa0000fafa
  | 3, 4 => 0xb3b3b3b3b3b3b3b3f0f0f0f0c0c0c0c0f0f1f0f1f0f1f0f1ffffcc00f0f0c000fffffffff888f888aeaeaeae00000000ffffffff000033ffff00ff00ff03ff03
  | 3, 5 => 0xfffafffa00000000ccc8cc88ccc8cc88ffaaffaaa0a0a0a0ffffccccfcfccccc555555ff555555ffffffffff005500fffafaf8f8fafaf8f8eeeeeeeecccccccc
  | 3, 6 => 0xf0f0f0f0808080800ff00ee00ff00ee00000000fffafffa000000ff0f0f0ffffeaafc00feaafc00f0faf0faf0faf0fa0f0f0f0000000000eeaaeeaaeeaaeeaa
  | 3, 7 => 0xffa0a0a0ffa0a0a0ccccccccccc8ccc8fcfca8a8fcfca8a8ffffecec00000000eaeaea00eaeaea00ff00aa00ff00aa00ffffffff50505050ffbbff00ffbbff00
  | 3, 8 => 0xf0f0f0f5f0f0f0f5cc00ee00cc00ee00fffffffff1f1f1f1000000000e0e0e0effccff00ffccff005555555557575757ffffffff00110011ffffffff00000303
  | 3, 9 => 0xf0f0f0f0fcfcfcfc00000000ffaaffaaffffffff00008888ff33ff00ff33ff00f0f0f0f0fffff0f000000000ffff5555f5f5f5f5f5f5f5f5ffffffaaffffffaa
  | 3, 10 => 0xcc00cc00cc00cce0e0e0e0ffffffffffeeffee0000000000000000ffffeeeeccccccddccccccddfffffffffffff0f0ffaaffaac080c080f0f0c0c0f0f0c0c0
  | 3, 11 => 0xfffa0000fffaffffffffffffc0c0ffff0000c0c00000ffffffff00fc00fcaaa0aaa0aaa0aaa0d5d5d5d5d5d5d5d50808080808080808000500050f0f0f0f
  | 3, 12 => 0xfffffffffff0fff033333333333333008f8f8f8f888888880000000033333333ff00ff11ff00ff11eeeecccce0e0c0c0ffff3300ffff3300fffffffff0f0f0ff
  | 3, 13 => 0xfffffcfcfffffcfcaaeeaaeeaaeeaaee00aa00aa00aa00aaf0f0e0a0f0f0e0a0cc00ffffcc00ffff888888888f8f8f8feaeac0c0eaeac0c0aaaaaaaaabababab
  | 3, 14 => 0x5555554455555544fffffffff050f050fef0ee00fef0ee00fffffffff3f3f3f3ff330000ff330000ffeeffeeffeeffeeaaaaaaaaaaa8aaa800000000fefefefe
  | 3, 15 => 0xffff0101ffff0101eeeeeeeec0c0c0c0f3f3f0f0f3f3f0f0ccccc0c0ccccc0c00f0f0f0a0f0f0f0a3333333300000000f0f0f0f0f8f8f8f80000555500005555
  | 4, 0 => 0xffffffff555555555555555500000000ff88ff88ff88ff88ffff0000ffff11115555000055550000ecececa0ecececa0ffffffccffffffccffffffa0a0a0a0a0
  | 4, 1 => 0xff888888ff888888fffffffff0f0f3f3cccdcccdcccdcccd05050f0f05050f0fff0fff00ff0fff000f000f000f000f00aaaaaaaa80808080fffffffff0a0f000
  | 4, 2 => 0xaaaaa0a0aaaaa0a011ff11ff11ff11ff0f0f00000f0f0000ffea0000ffea0000ffeaffeac0c0c0c0ffffffff00000033f0f0f0f0f3f3f3f30000000057575757
  | 4, 3 => 0xf0f0f00ffffff00a0a0a00000000000ffff0f0f00fe00fe00fe00fe00ec00ec00ec00ecffeeffeef0e0f0e0f0f0f0f0f0f0f0ff5555555554545454
  | 4, 4 => 0xff22ff22000000000f0f0a0a0f0f0a0a0e0e0e0e00000000f0f0f0f080808080010101010f0f0f0fffaaffaaaaaaaaaaffffccccccccccccfff0fff0f0f0f0f0
  | 4, 5 => 0xffffffff01010101aaaaeeeeaaaaeeeecccccccfcccccccf0a0a0a0a0a0a0a0af050f050f050f050aaaaaaaaaaaaaaa050505050505050500f0f0f0f0e0e0e0e
  | 4, 6 => 0xffccf0c0ffccf0c00f0f0f0f0a0a0a0a00000fff00000ffffffffffff030f03000ff00ff00fa00faffffaa00ffffaa00fffffcf0fffffcf0eeaaee00eeaaee00
  | 4, 7 => 0xffffff0088888800fffffff0fffffff00000aaff0000aaffffffeeaaffffeeaaaaaa8800aaaa8800eeeeeeaa000000007777777770707070ff03ff0300000000
  | 4, 8 => 0x5500550f5f0f5ff0f0f0f0f1f1f1f1f0fff0fff0fff0ff00000000000f000fffffffffffc0ffc0ff00ff00c000c000eeeee0e0eeeee0e0aaffaaffaaffaaff
  | 4, 9 => 0xcccc0000ccccfffcfffcfcfcfcfcffffffff0000000fe0e0e0e0eeeeeeeef0f0f0f0fefefefeffffffff08080808ffffffccf0f0f0c0fffffafafffffafa
  | 4, 10 => 0xffa0ffa0ffa0ffa0f5f5f5f500000000f2f2f2f2f2f2f2f2ffffccccffffc0c0ffccffcccccccccceeeeaaaaeeeeaaaaffffaaaaaaaaaaaa0101010101010101
  | 4, 11 => 0xffeeffeeeeeeeeeeffff0c0cffff0c0ceeccaa00eeccaa00fcfcfcfcf0f0f0f0ffff8888ffff8888f0f0f0f0f5f5f5f50f0f0c0c0f0f0c0cffa0ffa0a0a0a0a0
  | 4, 12 => 0xfffffffffefefefeddddccccddddcccc00ff000000ff00000000ff000000ff00ffffccc0ffffccc0cccceeeecccceeeefafafafaf0f0f0f0fcfcfcf0fcfcfcf0
  | 4, 13 => 0xffffff00aaaaaa00ffffffffffffcccceeeecccceeeeccccf030f030f030f030afaaafaaafaaafaa0000f0f00000f0f0fffffffffffffcfcffff0000ffff3333
  | 4, 14 => 0xffffaaa0ffffaaa00f0c0f0c0f0c0f0c00ff00cc00ff00ccffffffffffffff0000ff00f000ff00f0aaaaaaaaafafafaffffffffff5f5f5f5fffcfff0fffcfff0
  | 4, 15 => 0xababababababababffffffffffaaffaaffffffffffeeffeefcfcf0f0fcfcf0f033333030333330303330333033303330fffff0f0aaaaa0a0ffffa0a0a0a0a0a0
  | 5, 0 => 0xffffffff05050505ffffa0a0ffffa0a0ff0aff0aff0aff0accccfcfcccccfcfcffff0f00ffff0f00030f030f030f030fffffffffffa0ffa0ffffffffffccffcc
  | 5, 1 => 0xfffff0f0ccccc0c0ffccccccffccccccfefefefeeeeeeeeefffffffffffcfffc00000000000000ffffff0055ffff00553333333322222222000f000f0f0f0f0f
  | 5, 2 => 0xfffafff0fffafff0faaaf000faaaf000eeeeeeeeaaaaaaaafcfcccccfcfcccccfafaaaaafafaaaaaf5f5f5f5f0f0f0f0f0f0f0f030303030ffffffffffffffaa
  | 5, 3 => 0xffff4444ffff4444ffffffff0c0c0c0cccfcccfcccfcccfc0505050555555555ccccccccccccc0c0fffffffffcf0fcf05544554455445544aabbaabbaabbaabb
  | 5, 4 => 0xfffffcccfffffcccfcfcfcfcf8f8f8f8feeefeeefeeefeeeccccffccccccffccf0f03030f0f03030fffff0f0f0f0f0f0ffc0ffc0ffc0ffc00000777700007777
  | 5, 5 => 0xfffffffffffffff0ff00ffaaff00ffaa3232323232323232fffafffafafafafac4c4c4c4c4c4c4c4eeeeeecceeeeeeccfffffffffff0f0f000000000aaaaaaaa
  | 5, 6 => 0x5050505ffffffffcccc8888ff88ff8888888888ffffaaaaf0f0a0a03322332233223322050505050f0f0f0fffffccccffff88885555555544444444
  | 5, 7 => 0xfaf0faf0faf0faf0ffffffffffffa0a0ffffffff44444444ff00ff008800880000000000f0f0f0f0aeaeaeaeaeaeaeaeffffaaaafafaaaaafefafefafefafefa
  | 5, 8 => 0x5f005f005f005ff0f0fafaf0f0fafafefefefefcfcfcfcfcccfcccfcccfccc0000fcfc0000fcfcff00ffccff00ffccfffffffffffafffaffffffffcccccc00
  | 5, 9 => 0xdddddddd000000000003000300030003ff0cff0cff0cff0c11111111333333330000000000003333fefefafafefefafababababababababaff05ff05ff05ff05
  | 5, 10 => 0xff00aa00ff00aaccccccccddddddddf3f0f3f0f3f0f3f0ccffccccccffcccc0000000000330033cfcfcfcfccccccccffffffffff88ff88faaafaaafaaafaaa
  | 5, 11 => 0xffffffff0a0a0a0aff003300ff0033000000ffff0000f0f0ffffc8c8ffffc8c88888888880808080fffffefefffffefeffff5050ffff5050ffff0a0affff0a0a
  | 5, 12 => 0xffff00aaffff00aaaaaaaaaaaaaaa0a0fcccf000fcccf000000000000f000f0000fa00fa00fa00fafafafafaaaaaaaaa0000003300000033ffccffccaa88aa88
  | 5, 13 => 0xfcfcfcfcaaafaaafaaafaaafbbbbbbbbaaaaaaaabbbb0000bbbb0000ffaaff88ffaaff8855555555505050500055005555555555fcfcfcfccccccccc
  | 5, 14 => 0x1133113311331133ffffffffccc0ccc0ffff3030ffff3030fffffffffcfcf0f0ffffffffaaaa88880000ffcc0000ffcc00005f5f00005f5fff00ff00ff33ff33
  | 5, 15 => 0xfafafafaafafafafaaaaaaaaffff0033ffff0033ffff2222ffff2222ffff000fffff000f0000000011111111cfcccfcccfcccfccfffcffccfffcffcc
  | 6, 0 => 0xffeeffaaffeeffaafcfcf8f8fcfcf8f8ffffffa0ffffffa0aaaaaaaa22222222ffffff00fff0ff005555505055555050ffaaaaaaffaaaaaa00ff00ff00f000f0
  | 6, 1 => 0xffffffffccccc0c00000000f0000000f0000111100001111eca0eca0eca0eca0aaaaaaaafafafafa03030f0f03030f0fffffaaaaffff8888ffffff88ffffff88
  | 6, 2 => 0xccddccddccddccddffffffffffffaaaa000000000a0a0a0afffcfcfcfffcfcfcffaaffaacc88cc88eecceecceecceecc33332222333322220000888800008888
  | 6, 3 => 0xccccc000ccccc0000000555555555555ffffaa88ffffaa88ffffaaaaffffa0a05454545454545454cccc4444cccc44440033333300333333b0b0b0b0b0b0b0b0
  | 6, 4 => 0xffff00f0ffff00f0f0fff0f0f0fff0f0fffffffcfffffffcffaaffaafaaafaaafafafaf0fafafaf0bbbbaaaabbbbaaaaffffc0c0ffffc0c0eeeaeeeaeeeaeeea
  | 6, 5 => 0xaaaa2222aaaa222203330333033303335550555055505550eeeeeaeaeeeeeaeaf0f5f0f5f0f5f0f50303333303033333dddd0000dddd0000f5f50000f5f50000
  | 6, 6 => 0xaaaaafafaaaaafafffff00ccffff00cc0005000500050005ffffffff000f000f1111333311113333ffffffff00330033f500f500f500f500ffc8ffc8ffc8ffc8
  | 6, 7 => 0xffffffeeffffffeeffeeeeeeffeeeeee0000000088888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140400cc02004003
  | 4, 0, 0 => 0x70220842040141207c0340780a02415403c0e00c1d40700201c0640141b06811403c0a0640c403c0a0601740141605414404c0f0481140400201c0640280203001403c0a0380d4028020300b40140a0240840140201c064
  | 4, 0, 1 => 0x14340080640143302415403c0a0c80340143102430403c0a0bc2e40ac2d0082c403c0a0300340140a05815403c0e0180340ac0a0082a40140201829403c0a0a00340280209c0b403c0a0980e403c0a0940340902208c204
  | 4, 0, 2 => 0x3c0a09c3840080e01c06403c0209c0640140a0f415403c0a0380340f00201c0640140701803403c0a0ec03403c0a0e80840ac0a0080c403c0a09c0340080701839403c0a0303840143700836403c0203006403c0a008354
  | 4, 0, 3 => 0x704208c41403c0a00827403c0a00840403c0a00c3f403c0a0f82740140f0c430403c0a0080c401407018384
  | 5, 0, 0 => 0x3c0a11c0e00d40503c520c415501434028020b14051440a0681150f04701c0614140a0681102c3950140a0681f13d40503c1a04811503c0a08c4e13540f028471304b50000500807019005128370681150140f0284904540f0280e1204350700f0284711940f02845110435
  | 5, 0, 1 => 0x140f0281a18140f028020b00c503c0a0b00e0e140503c1217c5e50141a0441d02d40503c150505d51705b0283105540503c0a1682c503c0a11c5913140f1600a06811503c020b00e01940503c4715c56503c0a11c2315541c1282210454503c31054140e540511c07018535
  | 5, 0, 2 => 0x14330242310d447038070185051b00f0282c00d40f0286b0082c50700a0082c02d40f11c270185050140a07c0308d46a03c0a0c42e50144708c6902d4051a0470844150140a0c41502d4050dc210804d503c0a19c6619546403c0a0082c503c0a11c5e18d46202861084415
  | 5, 0, 3 => 0x3c0a008780e540f0287708c5650140f11c6915140f1d84708c415014611d4231054050dc470807450140f0b0060e140503c730c415503c0a1c8591954050c40905414503c0a038501c540f0287017c5e51bc0f028020b140503c0a0080c50146e028020b14050286d0c4155
  | 5, 0, 4 => 0x140a11c4602d4240288408c4150140f0087807540a0082c01c3950140f0284505541003c0a0642c503c0a11c4620d405028112080b50140f2048005547f028471f84150147d11c2108147c1287b08c4150140f0287a13542b0b44708c41503c0a0c8020b140503c79068115
  | 5, 0, 5 => 0x149011c8f2394052340a0c41552306811c2310540503c0a22c1150140f028462294050dc610842050140f028021e94050082c01c1d50140f0288905548803c1217c4150140f21c3105140f028020b08650400f0280203140f0280211c0c503c0a11c0c14148503c0a0082c5
  | 5, 0, 6 => 0x3c0a11c2326540a038981400b50f00f028021e140503c0a25c2c5014470188f24540503c0a00c7850140a0240308d40f028022584c50700a11c7e1054952504708c20503c0a11c2712142b028471644150149308c410754052484723c9150140a0680704540f028020b0395
  | 5, 0, 7 => 0x3c0a0c8310554a003c9f0082c50144211c2310540f2780a05441503c0a260500fd405028090082c50141a0441f07543c028020b007503c9d028020b140f0289c1644c503c0a11c7a0e54050282c01c0350140f26c9a10540503c0a2607a50140f08c6913540503c020b01d5
  | 5, 0, 8 => 0x3c0a0082c09d41003c020b01d503c0a0c85f14d40503c0a0b00350706811c2310540503c31054a8529c0f028471e940f028020387852980f028020b140503ca5048115014a40681204540503c471e81d503c3311c5913140528c0a0c415503c0a0082c28940503c0a2847a5
  | 5, 0, 9 => 0x3c0a0b0382b940503c0a1e03850140f0280209d40f028310543952b40f028021e14051a04708cac50140f028ab1e940503c0201878503c0a0380308d40f068110743950141a0481102d462028470842050143711c212a940f0284709ca9504c0f028020b140503c0a1184d5
  | 5, 0, 10 => 0x3c3311c231794050281a2c80b50700a0242314d40503c310541d503c0a0082c03941003c0a0b00350144701c062a5405028b11040b5014020b00701940a11c591300b50140f028312c140f028022bc2c503c0a0ec020b14050283d08c4350f00f028471e940503c0a0545d5
  | 5, 0, 11 => 0x140f0082c01940503c0a26046503c0a0084709d4a003c9f0c415503c0a0082c2ed40f02811208395014ba11cb92e140503cb70681150140a0c4b602d40f0284709c5050700f11c5710540f2740a0c41552d40f0281a05d4242d0b308c41503c0a054110e540f02847140405
  | 5, 0, 12 => 0x4c0f0283105540503c0201c0650144701c0614140503c0a068bd50700f0282c00d48803c0a0681150140f044820754052484701c5050140f2f01a13d40a11c961780b52980f0283105540503c0a0b038503c0a11c460e546203c0a0c415503c0a11c0e1e94ad03c0a0082c5
  | 5, 0, 13 => 0x28020b00b0e541c03c0a0082750400f0282c0e1405128370082c53080f0281a04541003c020b00650144701cb930540f028471645e50146811c41151405300310541452b40f028471e940503cbf0082c50140211c0701940503c470187a503c0a0080c08d4be03c0a0e8155
  | 5, 0, 14 => 0x70120242310540503cc508c5650142b028020b140f028020380350144715c4102d4050281a044c45014020b01d02d41c1282208c20503c0a0380314146c03c0a0082c503c0a19c0e14144a08823104c350140a24c231594050884708420503c0a1644c13540f02831038155
  | 5, 0, 15 => 0x3c0a11c0e11940f068120443950140a0082c32540f0289c09c50503c0a0082c30d4050286d0681150700f0282c0e140503c0600c41503c0a2606619541c028c808c4150140a0681f2c941c03c020b00650140a0c41531d4053180a0c415503c0a0381504540f02825260505
  | 5, 1, 0 => 0x14d0028021e142b0b40208c4150140a33c2333940f028b110439503c0a0a0981414100ac0a0082c503c0a0389814d40503ccd3302c50f00a0082c02d41c11c0701850503c0a0380326140503c060541150140a0b00302d40503ccb0c4b650146808c4113540532861084415
  | 5, 1, 1 => 0xf0280e00d00503c0a358035014d50283105540503c0a2d85d503cd411c9617940a0082c0380b50140f028d30b140f028020305050140f2c4410754053480a0681150400f0280234540f028020b0ae50140f028021e140f0281a2c83950140f0483105540503c47018465
  | 5, 1, 2 => 0x14d90280201d40502831024b650140f028d815141003c0a008785014d0028020b14d7028470844150ac0a0085910540f028020b03f503c0e018981414051a06108c4150700f0283e0b140503c120448253483311c2310540a11c271400b50140f15c4113540f0280209c235
  | 5, 1, 3 => 0x140f028471e940503cde04811503c0a0c89814140f27461084415014d0028471e944a0902208c4150140f0282c035405028090540350140201c0608d40503c0a37411501447018500a54051a0dc08c4150700f0280234540503c1a044db50140f028313694050282c0e00b5
  | 5, 1, 4 => 0x703711c2108140f0282c00c39503c0a09c501354053904723caa51f00a320231054e30140f0481150000f0280203100537c0a08cd850140a0c40705540f028020b0e250140f028ab1e140524847384b850700f028021e141003c0a0082c503c0a11ce015940537c0a0545d5
  | 5, 1, 5 => 0x143711c3614140f028020b0e750141a0c40701940f0280e260a950700f028471e9405398472e4aa50140f048b110540503c31050035014070185013540f0280209c5050140f394020b140f0281a0c42750140f028ab0b141c03c0a0082c53543311c231314240dc4708c205
  | 5, 1, 6 => 0x140f028020d940503c0a0b0eb50704a08c413a940f028020b025503c0a0b0380e54050280905448504c0f0282c00d40f028021645e50f00f0282c00d40503ce90c41550140a0082c0a540503c0a0982c50704a1ec2310540f028272605050140201c061414053a00a0082c5
  | 5, 1, 7 => 0x3c03c0a0b03851f04a088231054ee03c0a0080e50140f0280e00d40f028280082c50000f0280209d00f3b44708c20503c0a0b00e00d40f028020389850702208c413b140f0280e26050511c07018500e540501c06260505
  | 6, 0, 0 => 0x140f0c41508c1d60140f028232b04d62200f028231044d60140f0283105444603cf411c231043960140a11c1108cc460140f0280215854603c0a0082c0382360700f11cb9104f362300f11c231041d60140f2fc4708c5663c80f0284708c4160140f028f108441603c0a10454134c3603c0a11c65150f060140f02823104ef6
  | 6, 0, 1 => 0x1b00a260231040b63480a2504708c4160140a11c2c01c5060700f0289c1644161705b028470442363e8950284708c4160700f0280208c416028470b00e1400b603c0a11cf9104f8603c0a08c413dc39603c0a11c23104f6603c0a11c231783960140f11c201501d60144a0dc611045460700f028610844160140f028313d4236
  | 6, 0, 2 => 0x144708c4140c0b60140f4084708d0160140f400473fc5463f80f0284708c2060140f19c231041d61705b0281a17c4160284708c562180b60140a3c423104b860140a11c151580b60700a01c9808c4160140f1e4411504d60140f3f4471045460140f378fc3ec4160400f0280208c5e60140f028020b00760900f0286108c416
  | 6, 0, 3 => 0x3c1211c41150396014d903c0a0082c603c0a0a0471045460140f4240608c4160140a008470b00760700a18423104b8603c0a068310b03960140f3940208c4160140f028470b07a603d08028471045460140f41c474184160144a03c0a0c41560000503c1a048115015052ccfc23c41603c0a11c231044064100f0284708c416
  | 6, 0, 4 => 0x1880a11c23104ec603c0a08c41134e760144a390471045460700f028470b048642c0f0284708c5662d40503c0a0681160140f0281a29411603c9d0283108c4360140f0289f0082c603c0a11c23080c360400f11c231041d60140f028474284160140f0b0501341d60140f3d0a108c4160140f028023f02c60140a11c1108c0b6
  | 6, 0, 5 => 0x7095028470844164480f0290d08c4160140f0cc231044d603c0a11c2708c4160140a11d111040b603c0a11c0e08441603c0a11c2708c506015100284708c4160710e0290f08cb860150e0484708cb860703311c231040b60140a260231580b61880f0290d08c4160140a0c4090542360140f028233605d603c0a08c411350c6
  | 6, 0, 6 => 0x2980f0290d08c4160140a11c1f08cb26015053f44723c4160140a184231580b60140f0284745d16603c0a0082c1043960f00f008231041d60140f02847158b6603c0a0082c1403960700f0290f08c5660140a11c414540b61fc0f11c231041d60140f2ccfc4444160140f0281a0b05d603c0a11c23159146015130244708c416
  | 6, 0, 7 => 0x151d03c0a06811603c0a11c2c1403f60140f11c1423c4160140a01c231047160140f08c413dc1d64700503c0a0681160140f11c231781d603c0a11c961051b64680f0284708c5660700f0cc47164416015190291808c41603c5b028471644161b00f0289810454603c0608c411348663080f028231044d6014b402847084206
  | 6, 0, 8 => 0x140f3f41a17c4164940a11c0708c416491230284708c4160700f028231784d6014d0028470b05060900f11c231041d64880f0284748441603d20028471045460140f0082c0182360140f11c411510360700f11c211041d603c0a11c561508660140a0c4431500b603d1f2504708c4160144708cb90800b603c0a47823104c36
  | 6, 0, 9 => 0x5028471f84154b00a11c231052b64a80a08c411340b603d290284708c4160000503c0a2c44150140f4980a06811603c0a11c231592860000f028471644c50140f11d270504160244708c4107439603d0711c23104c3603d264204708c8e60140a1b41a17c416014470b0061400b60140a08c410a44d60140a084411340b6
  | 6, 0, 10 => 0x3c9411c2310534603c0a11c231593360144a4c8470844161b00f0284708c5660140f028471053164c00a11c231040b61880f0283108c4360140f028024602c60140f0484708d2f60152e0284708c5660140f0282c08c38603c0e08c411341d60140a11c21080b860704701c231041d64b40a11c23104c360140f068310b01d6
  | 6, 0, 11 => 0x140f3d0471407860700a11c8f10539603c0a4e04708c4161283711c23104c362980f0284708054611c411501d02c3960140f11c4115137603c1a0485f1043960140a0c42314c0b64d80a11c231580b6014520244708c566014d90284701c5060700f0cc471045464d40f11c231581d60140f028981585461f00f0286108c206
  | 6, 0, 12 => 0x5028310540b503c0a11c561503960140f0082c1041d6014a4028231044d60140f0082c1401d64f80f4f4472e44161fc0a11c411500b64f00f0284708c5662f8d20284708c4160150503c0a0681160700f41c4708c20603c0a4ec4708c4162980f0283108c4360140f028611585460153a11c0708c41603c0608c41134396
  | 6, 0, 13 => 0x14d50284708c566015425044708c5660400503c0a0082c60140f028310541d60140f0280211c2c60700f0294008c41603c0a00823104e760144708c560740b60140f11c060844160140f11cb90805460700f0284734450603c0a08c2013486603c0a11c231053f60149211c0708c4160140a11c7e1053960000503c0a068b25
  | 6, 0, 14 => 0x14e80280208c4164f00f11c2323948651c0f028231044d6015460284749c4161f00a11c231040b6014e8028610844165140a11c231580b63480a11c23258416015440294308c4160148d2ccfc08c4160704a0dc4708c2064880f028981104160140a068310242c6015054984723c8e60140a11c232a80b603c1211c23104c36
  | 6, 0, 15 => 0x2b40a11c0708c4160144a1f4231044d60140a11c411d00b60700f0294c08c5662800503c0a0c415603c0a11c231054b60700f0483108c4160140f0281a0441f60140f0685f1050360144701c0608c41603d4a028231044d60144701c0608c50611c0e018231040b60140f524471045463400a11c0e08c4160700a08c561340b6
  | 6, 1, 0 => 0x2f80f0283a08c4360140f0283114c5464d80f02847158546014d2028471045465400f028471054f603c0a0b0981403960140a01c411504d603c0a11c235385660140f4981a17c8e60140f0b40208c41603d0811c231048e60140f504610844160140f028a11585460154d0284708c5662740a11c231580b60140f2cc6108c566
  | 6, 1, 1 => 0x140f0295a0844161f04a0dc6108c41603c0a038152604160140f08c4113559603c0a08c2013439603c0a5604708c4160140a068981040b60f00f0282c1404d62d40f0282355c4d60700f0287208c5660140a11d565540b601434028471045465500a11c411500b60700f028a108c4160140f0281a0455360140a11d525440b6
  | 6, 1, 2 => 0x140f028470842060140f028472a85460144708d611041d60140f11c231056060700a11c231055f60700f028dc08c41603c0a068481043960700f11c0608c5660140f11c561501d60144a0284708d2f65780f028475744160140f0281a0443964d40f028231044d60140f11c415705460150e11cb81501d603c0a11c231055b6
  | 6, 1, 3 => 0x700f028561504d603c9e0296908c4163f80f0284708c56603c0a11c0e1204160144a0dc4708d6861f00f0284710454603c0a11c232c83960700f0284745c4160140a59c231040b603c0a0685f158396070c60284708c56603c0a114471104160156611c415941d60140f5904158c4d60700a588231040b60148d02847104546
  | 6, 1, 4 => 0x156f0284704423611c231041d02cc3651c0f0282317c4160900f11c232e44160140a08c411340b60140f0282c14c4d60143711d6e104ec60140f028310b015603c47038061045465b40a11c231040b6015050286108c2060140f4f4b91584d60140a11d6c1056b635c0f0284708c4160140f0286108cac60140f5a847044236
  | 6, 1, 5 => 0x140f11c235dc20603c0a08c410e03960140f028670b05064c00f4984708c8e60140f0297611c2c603c9d028471585460140f029750844160140a11c235d17362d40f11c231301d64380a11c232e0c3603c0a11d721585465c40a11c231040b63540a11c23104c360140f02970260416014df0284710454603c0a11c232b0396
  | 6, 1, 6 => 0x2b4d00284708c4165f80a11c231580b60140a11c23158c960154308c410757d60140a02447158546014344984708c8e60140f0b0981401d603c0a11d7c1057b60140f028591044d603c0a08c65134f06014d011c0608c4160140f029695e84160700a11c591040b603c0a11c23158c361700503c0a0c41560140f5e423105786
  | 6, 1, 7 => 0x3c470b050074396014bf11c0708c4160700f028471407860140f0282c00c4160140f0282c00c5060140f41c470844160400f028470b05060144a11cb9105656015050284723caa6014d20281a17c4166080f0284708c5660140f11c236045660700f028470b0a960150511c8f1581d60140a11c232e18060140f028231057f6
  | 6, 1, 8 => 0x140f0284708d8862b40f0284708c4160140f02831054b960700f3504708c5e60140f029871058660140f018152604160144708c4136c0b60143711c23080ec6015850284708d8460140f400233fc4d603c0a184231050c6000051a04708c4150140a1b4231044d60700f0284708d8362800f27c471585460140f3f4231044d6
  | 6, 1, 9 => 0x140f028dc08cac60700f028471058d60140f184231058c603c0a11c231058b60f00a11c231580b60140f028020b003603c4710454074c366280f0284708c5660140f11c232c81d61705b0280208c4166240f0284708c4160400f0280211c2c60140f028475b841603d08028231044d65b40f028471045460700a11c411500b6
  | 6, 1, 10 => 0x140a260231042960140a11c070185060140f0290908c5660140f0299217c4160140f11c232b01d62200f11c231041d603c0a0c40e08c43603c0a11c4115191612862028471045466400f028471045460140f0282c17c5360700f028231058f65c40f0284710454603c1208c4113439603c0a0a0231044d60140a08c416380b6
  | 6, 1, 11 => 0x146e0284710454603c0e260231041d60140a184211040b60144a1ec4708c4161f00f0286108c5660140f048470844160150e0284708d9560140f08c410e01d60700f210231041d60700f0291e08c5662140f0299408c4160140f028230819360140f11c06120416014472e4413cc0b603c0a19c0e08c4160144a390231044d6
  | 6, 1, 12 => 0x140f0289f0c41560140a5c0416580b60141211c0708c41603c06260231043960700f41c4708c5660704a0884708c41603c0a0b00e1404d60140f5906108c4160700a11c2c01c50608c41134860740b60140a068091204162980f028471585460400f0b40208c4160140f0282c0541160140a008231040b60700503c0a0082c6
  | 6, 1, 13 => 0x140f4e86708c4160f00f02847158546070c60284723c4160704a0dc4708c5660140f0485f1048260712611c232380b666c0f0284715854603c4708c410759a603c4708c41074e766640a11c2310598603c47054141043960140f11c41150db60700a43c23104b860140f08c411350360140a0248008c4360140f11c41151976
  | 6, 1, 14 => 0x68c0f0284708c41603c0a08da21044d66840a11c231056b60140a11c1f1045460140f6804708c41603c0a0c8471045460140a0c4072602360140f11c231059f60140f4f40a0082c60154d0284708d6860140f028236785660140a11c2c1200b603c0a0c4151043960140f028411518e60159d0284708c4160140a11d9c08c416
  | 6, 1, 15 => 0x140f028414544d603c0a11da81984162980f028230804d603c0a11da710439608c411341d02c3960140f08c411353760700f0484708c56638c0f028472585660700f698231041d60140f029111044d60700f0cc231044d60140f029a508c4161705b02847054416319a40284708c4164f80f11c231041d6071100284708c416
  | 6, 2, 0 => 0xf028020b039503c0a068310b00e60140a01c9810454603c0a650231043961b00a11c0708c4161bc0f4984708c8e603c411504d2181d60140f0c40608c4360144a0dc231059362300f028475b84166a80f41c4708c4160140a0681108c0b60700f029a908c4160140f028151045d60400f0284708c4c60700f02847574416
  | 6, 2, 1 => 0x140f260231055960140a11c151040b603dad0284708c4160f00f0282c2605060140f08cb90804d60140f028151204166b00f02847258416014c60283108c4364880503c0a0681160144708c410a41d60700f0284708dab601447084410740b60140f19c0608c4160140f028470b04660144a1f46108c41603c0a08c56134396
  | 6, 2, 2 => 0x3c0a1842308039603daf028475e84160140f498470842060140f2fc471204160140f0282c00c9860140f028470845660144a11c23104ea60284701c411503962d40f028471646560140a184412e054603c0a2bc41150c361705b0289808c4160140f069622e4416014330244708c4164a84708c410740b60140f504476b8416
  | 6, 2, 3 => 0x6640f0284708c41603c0a11c23138f0602847038231580b60140f0c4150502360140f2cc610844160140f0685f104db603c4708c415643960700f029b208c41603c0a0082c03850603c0a08c41135b162980f0284708cac61a80f028470b84160140f0b0061404d60700f498472385460140f11db008c206014d411c231040b6
  | 6, 2, 4 => 0x3c0a08c41135b764940a11c231580b603c0a0c81a17c4160140f028dd17c4160140f11c23105b6601434028231044d603c0a11c23105b564880a11c661040b603c411504d07439603c0a11c23105b460140f028481048260140f6cc4708c4162300f0284708c2060140f0282c2605362140f028471045460700f028470b0506
  | 6, 2, 5 => 0x6f00f028470544160704708c560740b64680f0284708c4160140f02823104d860140f028476ec2360140f6e84708441603c0a11c2c14c3960150e08cb81341d66e40a11c231580b6014b318423104b8601505028211044d60142211c23104ec60140f6e0471045460140f11da71041d60140f0285f15882603c0a2702708c416
  | 6, 2, 6 => 0x140a0c4090544161280f4204708c4160140f028315e84365c40f11c231581d6014510284708c4160140f028232a84d60700f028476f841603c0a2bc47158546070d50284708c5660140f08c561341d60400a008231040b60000503c020b01d50140f650231041d60700f0280211c2c60140a6f44708cb860f00f02823104386
  | 6, 2, 7 => 0x140f0295a08d16603c0a008231583962f8d50284708c4c60140a1b49808c4160780f0284708c56603c0e018231044d60704701c0608c4160144701c411501d60000503c4715c4150144a6fc4708c4160140f048471204161280f2744708c2060143711c23158ec60140f068310b00660144a0dd0d08c4165780f0284708c206
  | 6, 2, 8 => 0x140f028981045460700f70c472e4416070d2028471045460140a284231040b61bc0f11c231581d603c9d028231584d603c0a11c0e1585460140f028411d04d60714d0284708c56603c0a11cd12584160f00f11c2c1401d60140f0281a0082c60700f0284708dc26014df028231044d67040f0284708c4167000f0284708c416
  | 6, 2, 9 => 0x144708dc61040b60140f0082c0185060140f0282315993603d54028411504d60140f11c2326820603c0a0a09808c416014344f4472e44160140f029525444d60140f41c470805467140f028a108c416014b4029431585460140f4c8470844164d80a11c231040b603c0a11c231583f60140f3781217c41603c0a11c23105c46
  | 6, 2, 10 => 0x400f028021045460140f0299408c9160700f11c561501d603c0a11da82584160140a370231040b66840f0284708c4160284701c23104c366e40f028471585460f0e80284708c4162304a0dc4708c4160140f029c708c416014d00284708c5664f00f0284708c4160140a024231584d64940f028471585460140f0082c018416
  | 6, 2, 11 => 0x140f028022702c60f00f0b44708c4160144a0dc3108c4360900f0284708c2060140a158541340b6015c83284708c8e60140f0282c140386015425044708c4162d40f0281a17c6560140f4f4472e4aa62800f27c231584d60144a3906108c4160140a11c8f1056b60144a0dc470805460700f028470842060700f11c23105606
  | 6, 2, 12 => 0x140f028020b038603c0a08c4113591612862028231044d60140f008231581d66400f028231044d60140f730231044d60140f02831054b66015050289823c41603c0a72c23104c3603c231044d074c360140f11c591041d603c0a11c591046565140a11c231040b603c0a11c23159ca60140f029c908cb2603c0a0b00e260506
  | 6, 2, 13 => 0x284708c4102dce60146e028231044d60146d11c231041d60140f11c2c5dc8e67340a11c231040b603c0a11c2c140e760144a328470844160140a11c2c2a40b60140f0280208c7860283108c4302c39603c0a11c151583960140f028a11045461880f028231584d61880f0299408c4160140f3501a17c4160140f1e45f104826
  | 6, 2, 14 => 0x3dd10284708c416014c6028471585462b40f0284715854603d0811c231041d603c0a11c1108c3960140f2ccfc08d8360140f02831054036014e8028470b05060140f049d008c4160140a11c2360c0b60140f028dc1045460140f11c061585460140a11c501e00b603c0a73c23104c360140a4240708c4162980f028231584d6
  | 6, 2, 15 => 0x14b33f0411500b60140a11c231059562980f0286108c2060140f08c41134db603daf0284708c5660140f0290d08c5660140f028614444160144a2404708c416014a40484708c5660140a024471644161f00a18423104b860000503c0a0b00350140a08c431740b60140f028470856860140f2e8472e44167489502847104546
  | 6, 3, 0 => 0x15c86e84708cb8603c0a11c414543960140f0280e2605060140a08c4163c0b60284708c4102ca261900f0280208c4160140f21c470504160000f0287708c4150700f028475b84160713d11cb91040b603c0a11d1110439603c0a11c23105d460140f0284774c4165140f0284710454603c0a260231583960140f02861105156
  | 6, 3, 1 => 0x14d23504708c4160140f028310e81562304708c410740b603c0a0c8231044d60140a11c232e16860140f184232e420603dd5028471045460140a11c2c1402960140f3904708caa6014520c40908c43603c0a184231583960140f0286708d5760f00f028231584d60003c03c0a0082c5128240dc4708c4165140f1cc4708c416
  | 6, 3, 2 => 0x140f18423105d760700f0284115086603c4708c562181d60143108c430740b603c0a1ac0208c41603c0a11c41151ce60140a11c23104c960140f11c151581d62300f0284708c56603c0a27023158c360700a008231040b638c0503c1217c41603c0a7589808c4164d80f4984708c8e60140f2e441134f360140f0b006260506
  | 6, 3, 3 => 0x3c0a11c41150a260140f0286708c5660140f0282c135d960700f0284708c206071050288f1044d60140f4f40a0c4156014340289808c41603c0a11c23105d864100a11c231040b60140f1e44708c4160140f0284760c54603c470b00614039603c95028471644160140a11c211056b638c0f028471046361bc0f4f4472e4416
  | 6, 3, 4 => 0x284709c231040b60700f6804708c4160140f204fc08ddb60140f11c414541d60f00f2ccfc08c4160140f029940b050603c9e0281a08c4160f00a11c231040b601505028610844165780f0284708c5660140f028477685460140a3206108c4160140f260231581d60700f028475e84161bc0f0280208c4160140f028411518f6
  | 6, 3, 5 => 0x402b0284708c4160140a11d5d1040b603c0e0189808c41603c9d028470442360140f028475b8ac60140f0286108caa61280f550471045460141211c231580b67700f11c231041d60153211c23104ec64d80f5a84708c4160000f028310543950140f184231581d60400f0284708c5660140a11c070844164140a11c21104396
  | 6, 3, 6 => 0x143711c230842060140a024470442360140f028475595260140f0281817c416015260244708c8e60140f0c4431501d60140f028470d85060144a088471045461fc0f0284708c5665f80f0284710454603c0a1c04708c5e60700f0280210454603c0a11c232a8396779dd0284708c41603c0a11c2c0945062140f028231044d6
  | 6, 3, 7 => 0x144a0dc471585460700f028470845660140f0284708d68603c0a11c411d039603c0a2bc231584d603c0a0c44709c23637c0a11c231043961705b028470b05060140f084411341d67800f0284708c4160140f028611047460140a11c23105df60140f11c2c1415960140f3d04708c5660000503c0a0545d50140a11c236ac0b6
  | 6, 3, 8 => 0x14d211c231041d60140f78c4708c4160140708c411341d62800f27c1a17c41666c0f028471045460140f350231044d60140f0281a0448e603c0a11d525443960900f0284708c56603c0a11de208c4160140f02847445836070d411c231040b64c00f11c231041d60140f028d60082c6015e10284710565603c0a11c2c198656
  | 6, 3, 9 => 0x140f2ccfc0b05060140a3c4231040b60140a0c40910c5460140f028020b00b603c0a038231584d60000f028020b00e50700a11c0708c56603c0a6500e08c4160140a11c2c1400b603c0a11c271045460143411c231041d6014b711c1107c236014ca0286108c41603c0a068981043960140f0c42314c1d64d80f11c231581d6
  | 6, 3, 10 => 0x2847038071045460700a184231040b6028471585402c39603c0a11c231984c60140f028370082c60140f41c230804d638c0f028472584160140a11c2c384b860000503c310541d51880f028470442360150511c211041d60700f250470844160140a23c411353960700a260231040b603c0a11c0e2605060400f0281908c416
  | 6, 3, 11 => 0x144a0dc230804d603c0a08c417944d60140a0681107c23603c0a11c66105e4603c47038231055960700f08c561341d6128620286108c4166400f0286108c4165140f11c231581d603c0a08c411343962980f028470442360140a008470b00b601447018231042960140f028476ac5460148d11c231041d6014c65044708c416
  | 6, 3, 12 => 0x3c0a11c23130f060140f0281a7a44162980f0286108c5660140f0284708de8679c9411c231040b62980f0284710515603c0a11c230810c60144a1a04708c4160140a1b4470b05060140f02847105e662980f02847444416014df11c231041d60140f0297005441603c0a69823104c360140a0c40908c5360146e0289808c416
  | 6, 3, 13 => 0x3c0a0a0470b05060140a08c411c40b60140f32c470544160140f4786108c41603c0a11c2c0385360140911c231581d60140f068981041d60140f2499408c416014e80284708c2060140f11c237b9ed6014c6029ec08c4160140f028310552760000f0284709c50503c0a11c23178c360140a08deb1044d603c0a11c23105ea6
  | 6, 3, 14 => 0x1447158540740b603c0a0c89808c4160700f588231041d6015420286108c5660143111c0701823603c4708c4136c3960700f0289c0b05060140f5044708c2060700f028611045460140f0281a00c4160144a0dc4708cac60140a01c15260416015ef029d023c4160140f4f4982e441603c0a008231048660700f02898104546
  | 6, 3, 15 => 0x140f0290d0844161b00f0282c2605060140f029171044d674895028231044d603c0a2bc471045462200f0484708c4160140f5904708c206014c6028231584d603c0a08c416383960704708c410740b60140a11c231059866e40a11c231040b60140a11c210800b60140f0284708c7a60000503c020b006503c2202823104c36
  | 6, 4, 0 => 0x140f7c8472e4c160153a11c231040b60700f4984708c20679c0f250471045461880f11c231581d60000503c0a0b0385014510284708cb262d00a184231043960700f0284708c5663b80f028470385060140a11c075dc4160144701c061045460140f11c15104a860700f0284708df16414620284708441603c0a11c23105f06
  | 6, 4, 1 => 0x3c0a5c0416583960140f7d44708c4162980f0284708caa67d00f028471054f60400f028020b02360140f498f108c8e60140f0284115071603c0a08c415c84d6299050284708441603c0a008231043960144a7cc471045463b80f028471115760154d028471585460f00f11c2c0185061880f0284708caa60700f11c591041d6
  | 6, 4, 2 => 0x140f11c2c0185360140f028501e04d6014d00284708c4160140f3f4477f0416014c6028471056560140f02823105fb65400f028417e84d60140a50c231597d603c0a7e4231043960140a11cb8151f860140f0284708df760140f028231059362d40f0284708c4e60140f0282c2a44d67d80f0284708c5660140f028471644c6
  | 6, 4, 3 => 0x511c070185055b40a11c411500b635c0f028471045460f00f11c231581d62b40a11c231040b60140f0289708c4160140f3f0231598c62980f028471047460140f028310844360700f11c411501d60140f028721644162140f0289808c4160700f029fd1045460140f11c232e4aa64880f028961044d66e40f02847104546
  | 6, 4, 4 => 0x1280f274470844160140f028478084160144708cac0740b6016010dc47084416014b4184231041d60140a0c40708c4365780f0284708441603c0a08c41134a268000f0284708c4160140f4e8471045460144707c231041d60700f4f4b91044d6015ff0284708c4165140f4f4472e44160140f0281a04482603c0a11dfe08c416
  | 6, 4, 5 => 0x140f8140a0082c603c0a11c412ec54601407260231041d64480f028231044d60704a0288408c416016040284708c41603c0a11c0e044236070d23504708c416071420284708e0360140f248471045460140a0f44708c41638c0f028472585e60140f184211041d60144a4c8471045462f80503c0a0c415603c0a11c56150c36
  | 6, 4, 6 => 0x8200f41c4708c41611c0708c410743960700f1e44708c4160146108c412e01d601434028470b05060140f0281a0c478681c0f0284781854603c0a0389808c5660140f41c231584d60144a088231044d62303711c23104ec60140f5c0416581d60140f028470851660700a11c23104c960140f028231583860700f0288408c566
  | 6, 4, 7 => 0x3c0a26023104396014c60288f1044d60140a11d7a1040b60144a0dc231584d60152608c8e1340b60140f41c6108c2060140a11c41150c760140f82c231060a62f80f0287208c6560780f0283108c4360140f11c2c1201d6090b40284708c4164700f0284708e0962b40f028471045460140f0289810482603c9d0280208c416
  | 6, 4, 8 => 0x140f028478344160144a0dc6108c2061b00f0189808c4161a80f028471104160140f0681108c1d603c0a09c231044d603c470b00e0185060f00f028231044d603c0a11c231590c603c0a11c231599a603c0a11c23158e7666c0f028231044d60140f028021407860700f028231060c60140f2ccfc5e84160140a0240208c416
  | 6, 4, 9 => 0x144a83c4708c4160140f028d60c415603c9e028471045462300f0284708c4160700f029a608c5660140f0295a1045460150511c0623c4160140a24c231057d63080f0284708c5668380f0284708c4160140f11c141045466900f0284708c4164f80f0284708c5660140f048231584d6014e80284708c5660700a11c21104b86
  | 6, 4, 10 => 0x140f0485f1045364a80a11c231580b60140f4988e1504d6298b40286108c4160140f028310540b6014ca028f108c4160700f0284708d6860140a11c231582960140f11c0604423603c0a158541348662980f028231058e603c0a11c231061060140f5044708c5662d40503c0a0082c60140a024470b048603c0a11c231044e6
  | 6, 4, 11 => 0x140f0282c1404d60140f028310544860700f0880a08c5660700a11c2c1400b60140f11c150505664880f11c661041d60144723c410753960140f028370c41562980f0280208c4160146d2fc4708c4160700f028020b02360140f08cb91058e60700f350231044d603c47038231581d60700f02a1108c41603c0a28423104396
  | 6, 4, 12 => 0x3e130284708c4160140f41c4710454603c3311c23104c368480f0284708c41603c0a158541343960140f4980a0082c6014a40284708c5660140f184212e44160140f0280308c4160140f0286145c4160140f16c0a0c41560140f2fc471045460400f0284708c416014d03d04708c41603c0a370231043960140f3780a068116
  | 6, 4, 13 => 0x140f0299408c5660146108cb9104b861bc0f028470b05060140f0282c260a9603c0a0680e26041603c0a11c23104e260140f1484708c5660146e028470b05060150e0299408cb8603daf0283108c43603c0a1dc23104c360140f028d617c5360140f028020b04d6014231584d0740b60700a11c231056b603c9d0289808c416
  | 6, 4, 14 => 0x154d028231584d642c0f0284710454601614028470442360146d0484708c41603c0a11c2c2a43960140f0289808c9160140f028474442060900f0284708c4160700f0284708de860140a11c0708cc160140f498475e88e601407018231044d60140f0289814078603c0a0c84708c53603c0a08c412198f60140a0249808c416
  | 6, 4, 15 => 0x140f2fc1a17c416014ca11c23104ec603c0a08c4317439603c0a0c8470b05064d40f0284708c5660154d0284708e03603c0a26023104a260700f0290f1045460140f11c2315959603c0a038231044d60140f730472e44160140f0281a0c42c60140f70cb91044d603c0a11c501e03961b00a11c231040b60140f0283108cd86
  | 6, 5, 0 => 0x2980f0289808c41603c0a08c410e0ae60140f028a11407864480f0286108c4160150e03c0a0c41560150e2ccfc08cb860140f028312605460140f11c23081d760700a11c231059860140f028210804d603c0a08c4163c3960140f41c470442360140f5904715963638c0f0289c2584160140f11c2315a1660144a08c418560a6
  | 6, 5, 1 => 0x143711c3608c4160140f02a1908c41603c0a008af08c4160140f02847084ac60144a0dc474444160700f029cf08c4160140f0284708e1860140f0284716456603c3108c430743960700f0283108e1760144a0886108c416014d5028471644160000503c310541450144a0dc470442360140f028020b03960703711c23104ec6
  | 6, 5, 2 => 0x28470442302c3960140f08c431741d62140f028470b0506070d00284708c41603c0a09c9808c4160146e4e84708c4160284708c4102e1d60140f11c231061c60140f11c231061b60700f028231059360f00f0289808c41603c0a08c412ec4d603e1a0284708c4164880f11c961041d6014d0028471585460700f028471644c6
  | 6, 5, 3 => 0x8780f0284708c41603c1211c231583960146811c23104ec60140f498470805460140f028470807460140f11dda08c1d60140f02847158546014c6028231044d62b40f028231044d60148d028475e841603c0a0080e08c4160140a11c232b0b86014d5028471045461f00f0284708c2060f00f0286108c4160140a11c234bc0b6
  | 6, 5, 4 => 0x3e220284708c4c60140f11c8e1514860140f028471e85068840f028471984160140f8800a0544160284708c4102cc3603c4708c41074f662980f028dc08c41603c0a11c4153854603c0a11c231061f60154d028471045460144a3904708c5660140f2cc611045460400f0284708c5e603c0a11c2c14086603c0a58823104c36
  | 6, 5, 5 => 0x3c0a00823104bb61f04a0dc4708c4166400f0284708c20603c0a11c2c1403960700f028231062660140f028230804d60144a0dc4708caa60140f028610b050601447044230740b60140f028474bc54603c0a08c411362560140f0282c2605060400f02a2408c4164f00f4984708c8e603c0a11c231062361bcc60284708c416
  | 6, 5, 6 => 0x3c0a008470b03960000503c0a00878503c0a11c2a08c6560140f11c2315937603c0a2bc9808c4160140f029c98a45460140f0080608c4160144a0dc471047460140f02823106286014310242310c1d603e27028471045460150e0281a17cb860140f0297a1044d60140f028020b09860400f028020b050603c0a3c423104396
  | 6, 5, 7 => 0xf00f028471407860f00a0244708c41603c0a0389808c41603c0a0389808c50611c07018231043960140f1e4471045460140f028231043860140f028a10b05062f80f0cc4708c4c60700f02a2b08c5660140f11d811045460700f0284708e2a603c0a11c961305061f00a184231040b60140f02847159156014070189808c416
  | 6, 5, 8 => 0x140f3c4231041d60140a08c416780b64140a11c8f104c360140a11c238b97360144a1f4470844160140f028478b441603c0a08c411c43960140f5244708c5660140f028211584d60140f028230818e603c0a068111043960140f0681226041603c0a1840e08c4160000f0284708c4e50140f11c2c0184860140f0282c61a2c6
  | 6, 5, 9 => 0x140f11c060544160140a184231061760140f11e3008c2060701211c231040b64880f028671104160140f4984708c69638c0a11c961040b603c0a11c210803960140f0284714c7860700f0282c1404d63f80f02847444416014d20284708c5660140f028610842060140a01c231584d603c0a11c23104e768bc0f0284708c416
  | 6, 5, 10 => 0x140f11c231063360140f1e41a17c4160700f0284708c5e6015ef03c0a0681160140f248473844160140a024470b05060140f028f71585460140f4c8474444160144701c231055963b80503c0a0082c603c0a2840e08c41601632028472e054601631028cf08c4160f00503c0a0082c603c9d028470b05062d40f028651504d6
  | 6, 5, 11 => 0x140f0282c1418f6014b33f00708c41603c0a11c2c140a260140a11c411523560700f0281a0c42c60140f4990908c8e60140f1840608c416014c60289808c4162b40f0289808c4160140f3904708c2060144a0dc231058e6000050289308c4150140f0189808c4160704a2d0b308c4160140f068111041d68d00f02847104546
  | 6, 5, 12 => 0x400f0282310438638c0f0284716441603c0a11c2c038a960700f028020b0506014231044d0740b635c0f11c231041d60140f11c2310469603c0a11c230808660140f11c232e5ab60400f0289c08c4164f00f028231044d60144a0dc0208c416000050dc47084205014c60286108c4160700f0484710454601452024231044d6
  | 6, 5, 13 => 0x140f0289808c206128620284708c5664d80f11c0608c4160280208c4102c396014900284723c41603c798e04708c4160140f2840608c4160140a2944708d2f603c4708c56074c360140f8dc472e44160000503c0a0082c50700f0282310636603c0a11c0e1407860144a1ec6108c4162980f028470b05065c44708c410740b6
  | 6, 5, 14 => 0x5140f11c0608c41603c0a11d7a1043960140a11c411519860140f028470b0036128952504708c41603c0a11c2c09c5060140a08c4164c0b603c0a038231058f60140f0286108c2060700f028471645662740a08c411340b60140a11c071045462f80a11c231300b603c0a11c2310639603c0a11c2508c4162b40f028a108c416
  | 6, 5, 15 => 0x7166028471056563f80f028231044d60700f02847158546070c6028231044d6514c60284708c4160150e4f4472e4b860f00f0280211c2c60710e028472e0546070d5028471045460700f018231044d60140f590470805460140f104541341d60140f028020b00e60140f028f15744160140f11d6e1041d603c0a11e3a084416
  | 6, 6, 0 => 0x2b40f028471407860140f028dc08c2060151903c0a0082c60140f02861084566028470544102c3960144a0dc9808c4160140f11c061407862980f028470842060163e1f4fc08c4160140208c410740b64d80f0284708c2060140f11c2c018a960140a11c2315a3d67140f0284708c4160163c0284708e3b60140f2484708c916
  | 6, 6, 1 => 0x140a184232e05660700f028230804d62800f27c411504d60140f018231058f603c4701823104a260140a0244708ddb60700f0280208c4c60140f0284709c5060140f1483108c4360700f0282c26050601447018411500b60140a01c9808c5660140f028111048260000503c0a11c7a503c231584d2181d603c0a11c21158396
  | 6, 6, 2 => 0x140f11c57104f364d84a0dc4708c4160140f41c4723854603c231584d07439603c9d028475e84160140f2ccc508c416014470b0070185060001003c0a0082c50140f008411501d603c0a2bc470b05060f00a08c411340b603c0a11c231644c60700f0281a1204160140f2cc0a0082c60289808c4102c3960284701c23158396
  | 6, 6, 3 => 0x3c4709c0608c4160140f0290d1045460f00f11c0608c4160001c1282208c4150700f6c8231041d603c0a00823104c360140f02847084aa60140f0281a08cb260144a0dcdc08c41603c0a08c4163e2560140f11c211581d60140f0282c14071603c0a11c2c0385060700f0282310438611c23104860740b60140f0289808d576
  | 6, 6, 4 => 0x140f11c230814860140f0283108cb664880f028471985660144a0884708c20611c0e01c0608c416014e8028471585460146108c410740b60140f11c412d81d60140f0281a0481168fc0f0284708c4160140f028311644360149808c410740b6014470441f08c1d60704a0dc231044d60148d0296908c41603c0a008470b00e6
  | 6, 6, 5 => 0x3c4708c4107533603c0a0449808c396014120244708c4160700a11c211040b60140a50e4108c4160140a0680726041603c0a11c2c2ec506014f411c231040b603c0a038231047160140f028310545460140f41c4708e4061fc0a11c231040b603c0a08c4164db160700f0287708c41638c0f028961044d60140f0281a05c416
  | 6, 6, 6 => 0x140f028470b03860140a0082c1040b603c0a26023104c360140a3204708c4160140f0284745854603c0a11c23105b763f80f0286108c41603c0a11c232585e6014dc08c410740b603c9411c231064460163e0dc6108c4160140f2f00a0681164d84708c410740b65780f028471045462b40f028470b050690c0f9084708c416
  | 6, 6, 7 => 0x140f0281100c23603c0a08c410fc4d60140f028d308c4160153d11c072e4416014b402861084416014c0028470544160700f1c8231041d60f04a0dc4708c4160143708c41134ec60001c03c0a0082c50140f91423105976014b33f0231580b60140f2048008c43603c0a00823104ae603c0a18423104c36070231044d0740b6
  | 6, 6, 8 => 0x3c0a08c416783960700f0284709c506014d90284723c9160704a0dc6108c4166080f11c231041d60144a0dc470b05060144708c41074c960144a5104708c4160154211c2380c1d60140f018981045060700f02823104ea64880f02847258566014d0028231044d6014c6028470842060140f02a4608c4160144a11c7508c416
  | 6, 6, 9 => 0x14470b0500740b60140f4f50d2e44160144a0dc470842060140f11e3008c4162300f028231044d61b00f028470b05062200a11c231040b67800f028dc08c4160000503c0a11c465016480290f08cb86014d20284708c5e60700f0289c1585460140f424231041d603c0a11c231064760f04708c410740b60700f0283e08c416
  | 6, 6, 10 => 0x11c0e08c410740b60140f0283e11c2c6014d00289808c4164a80f11c231041d60140f028472a478603c0a260231043f60140f028020b07860143718423104ec69240f0284708c416014c641c4708c4160141208c411340b60140f028472b054603c0a08c412199360400f028231044d60144a03c0a0082c60140f6e847574416
  | 6, 6, 11 => 0x140f028471e878603c0a00823104e260144a4c84708c566015420284708d6860400f0280208c41603c0a11c23105e560143737023104ec60140f028020642c603c0a11c2c140c360000f0280e2605050140a0244708441603c0a92c4708c4160140f028d62605069280f028231044d603c0a08c4164c3960900f028231044d6
  | 6, 6, 12 => 0x140f0280211c78603c0a0b0501343960140f028471407869340f0284708c41603c0a19c231043960140f0282c67850603c0a11e4c08c41603c0a0b0501348662300f0286108c4160140f028561504d651c0f028471045460140f028dc08c4162800503c0a0082c60700f028475495160140f028a108c4160f00f028231059e6
  | 6, 6, 13 => 0x2300f028dc08c4162980f028231059360140f028231058f603c0a11c23104a26
  | 7, 0, 0 => 0x140f4f43111cb9105c05028470b0231040b70700f0283111c41151c05028470b0231400b70140f0284708c410e1c0503c0a0c4479482370165103c0a08c41135c0503c0a11c231065070700f0288411c23105c051280f11c23105d770140a008231045002dc0511c231041d02e4f70140f9380a11c23105c0503c0a08cb91584d70140f4990711c23105c051280f028211044d7
  | 7, 0, 1 => 0x140a11c411500b4e5c0503c0a11c23104f070140f028476c023159c0503c0a11c2315a4f70140f8140a11c23159c051292611c231040b7015420284750c23159c0503d3d11d432e44170140a11c2323c41245c0503e530284708c5672f81c3540a11c23105c0f028470389808c4170140f41c4708c41135c0503cb33f02c08c417070050284708c5602dc0503c0a08d521044d7
  | 7, 0, 2 => 0x140f0284708c565a1c000140f0c42310c1d603c0a0c83111c23105c000140f41c4708c56603c0a08c411584d219c000144a0884708c4162f81c03c0a11c23159d0e03c0a11c23104c370140f028231044d209c0503db211c231041d700005028470b0071418e303c0a11c232584170001c03c0a008231059220140f028470b05070140f11c232e441305c059500f0284708c417
  | 7, 0, 3 => 0x140f0284708c41965cb503c0a11c7208c6570140f0281a21023105c0f02847558231583970140f028232e056135c0503c0a104541358670140f9600a11c23105c0503e5711c231041d70140f0284794841151c0503c0a9584708c5670140f0284708cac3b1c0503c0a9544708c4170140f0284708c5f081c051280a08c412e04d70140f11c4115151075c0503c0a08ce11044d7
  | 7, 0, 4 => 0xf00503c0a11c2c141c6203c0a11c23105397015050284723c41075cb50140f0284708d5770144a03c4708c563fdc0596c0f0284708c5676090e03c0a11c23105c0503c0a0c40208c4174880f02a5c11c23105c0503d2608c412384d70144a4140a11c21105d2c03c0a11c23104c370144a96c0a11c23105c0503c0a9684708c4170144a0dc4708c41135c0503c0a06831104547
  | 7, 0, 5 => 0x53180a11c8f10580503c0a11c8f1056370700f0284708c96159c000144a0dc4708c5660144a03c4708c56075c000152611c232380b60140f0289808c41239c0503c4743c231041d77bcc203c0a11c23105c0503c0a11e5d08c41703c0a11c23106170e5ce30140f028471045470140f0283111c2c08dc0503c0a0094308c4170140a11c231054802dc0503c0a11c23105807
  | 7, 0, 6 => 0x140f0289f08c56135c0503c0a5c0231044370140a1b4470b023105c054f40a11c231580b70140f02a6011c23105c0503c0a0c42323c4370144a03c0a11c232a9c0503c0a11cb91056570140f1e40a11c23105c0503d3d11cb91044373b80503c0a11c2c141c000140a11c1108c0b60163e03c0a11c41151c0503e5f0284708c417014d903c0a65023105c059780f028231044d7
  | 7, 0, 7 => 0x140f029a808c41135ce30700f0289c08c4170140a11e6208c4102dc0503dc911c231041d70140f7c84701823105d0b4140f0284708c417016013980a11c23105c000700f0289c1045461f04a03c0a11c23105c000f00f0284708c4160140f0284704423075c0503c4708c418a41d70140f02a6108c41135d260284708c4102c39779c1c03c0a11c41151c0503c0a104651504d7
  | 7, 0, 8 => 0x3c0a0a0470b023105c0f02823104561343970700503c0a11c56151c000140f0484708c5660284708c411340b0e5c000140a0c40908c4360140f0281a17c41075c0503c0a11c2315a6470144708c410740b5cdc0503c0a11c2c1045470700f0284754841151c05028d611c0708c4172d40f02847104540e5c05028231044d8b00b70166303c0a11c23105c0003c0a11c2708c416
  | 7, 0, 9 => 0x140f590471048e151c1c03c0a11c231045372800503c0a11c1108dc000284708c5602c3960700f2544708c41075d5003c5b0284708c4170140f41c4708c5f105c0503c0a0682c1044d70140f0283111c2c121c054140f0484708c4170700f028470a823105c000140f028475744162d40511c231041d02dc051280f498471045470700f11c231041d995c051280f02847104747
  | 7, 0, 10 => 0x140f028e408c41135c0503cb30284708d8370140f0284708441159c0503c0a08c5f10482799c1c03c0a11c23105c0503c0a11e6608c5670000503c0a11c236ad8b50140f0284708c5670140f8880a11c23159cbe0140f0284708c4170140f028a511c23159c0f0684708c410743970700f0289c0b023105c0503c0a5c0231048270141a0484708c4102dc052cc0a0244708c417
  | 7, 0, 11 => 0x140f0284710454521c051283711c2317c417070b503c0a11c23131c052d00f3f44708c4170140a11c231066a5cdc0503c47558231581d70144a0dc4708c41141c0f028471c8231043970140f028231044d30dc0503c470189808c4170140f2ccfc08c412e1c0503c0a11c233ec5670700a11c231040b30de690700f0284708c4170166803c0a11c23105ca00140f0281a17c417
  | 7, 0, 12 => 0x1c03cd411c2310581c03d070284708c4170140a11c237f04102dc000140f028470445464d80f0284708c41239c6c03c0a0b09808c4170000503d2611c8e151805028475a4231040b72d40f0283111c23195c0f028af11c231045470700f028479b423105c052cc0a11c411500b70140f028479b041151c0503d3d028473ec4170140f028239ac41135c0503cca0284708c567
  | 7, 0, 13 => 0x140a11c1107c23105c1c03c0a11c2c1045074380f028231044d219cee03c0a11c0e08c4174f00f4980a11c23105c1c03c220284708c4170140f0281a11c23179c0503c4708c4185c1d70140f4f40a11c56151c1c4880f11c231041d70140a11c231040b661c050284701c23104567014d90284708c4102dc059bc0f0284708c4170163203c0a11c23159e6e0140f11c231041d7
  | 7, 0, 14 => 0x140f0484708c41141c051280a11c231057d70704a0284708c4102dd220140a08c411340b70700f4f40a11c23105ce30140f0281a17c4170140f0280233023105c1c03c0a11c239c84170700f0284708c56555c1c2d40f0287208c4179c41c03c0a11c23105c052d00f0284710454703d2602847104540e5c054140a11c2c23c4170140f9c00a11c23105c0503c231044d0740b7
  | 7, 0, 15 => 0x6404a03c0a11c23105c0503c0a23cb91044d70284708c411400b0e5c05439260284708cb8703c0a11c0e08c41151e740140f0284708c5670163e03c0a11d11105c0f02847104541343970140f11c231041d9cdcb503c0a11c411945470140f0284708c565f5c1c03c0a11c231580b70152611c231041d02dc0503c0a104541362c70144a03c0a08c41135c000140f028470b0506
  | 7, 1, 0 => 0x140f08c411584d075c052d00a50c231045470000f02847158540e58050284708c4102de470140f0284708c419d9c1c03c0a11c23104f370140f4980a11c23159c0511c231044d0740b70284708c5f1040b0e5c1c03c0a0dc4708c5670720103c0a11c23105c0503d080284708c4172d40f028476a023105c0503c0a11c2c0442372d40503c4710454075c0503c4708c41076757
  | 7, 1, 1 => 0x700f16c0a11c23159c000140f0280211c2c61700503c0a11c1108dc0503c0a11c238b84170000511c231581d02d80503c0a0b09808c5674940f0284708c41151c1c03c0a08c412384d70140f0284701c41151d0503c0a11c411503970140f0281a0b05f105c057200f0284708c2070167703c0a11c23105c055180f028470544170150e0284708cb8135c0503c1a04847104547
  | 7, 1, 2 => 0x4380f028231044d0e5c05129050284708c4177480503c0a11c41151c0503cde028231044d71700503c0a0685f105cee0140f4e84708c4170700f11c2310454075c0503c0a104545944d7000053180a11c211059262740a11c231040b7128a603c0a11c23159c0503c4708c4180c1d70700f0284711041151c0503c0a08c411e04d70700f028471045430dc059e00f0284708c417
  | 7, 1, 3 => 0x1e703c9411c2310580503c0a11c2c0385070140f0284718423081c059e40f0284708c417014d903c0a11c41151c0503c0a3584708c41703c0a0c44708c410e5d2203e200284708c4172d40f0284708c4130dc051280f4784708c4170000511c07018231058054140f0284708c5670140f11c7208c41075c0503d2611c2323948703c0a11c2c08c560e5c0503c0a11d69104547
  | 7, 1, 4 => 0x140f4984710454075c05129420284708c5670140f0284708c56219c000140f0281a0444160704a03c0a11c41151d220140f028411504d70150e03c0a11c21105c052d00f4984708c8e70140f2040a11c2376dc3c03cb30284708c417000055340a11c2315981c03c0a068472584170140a0244708c41239c0503c0a11c411527a70144a03c4708cb9159c050281a11c231580b7
  | 7, 1, 5 => 0x700f02a7c11c23105c0503c47104541341d73b80503c4701823105c0f0284717c411503970140f02847104549edc0503c0a11c231045d7488b50284708c4102dc0f028471045015039703c0a5c047104540e5c0503dc302847084417015ef0284708c4102dc051280f028231058e70140f0284708c413a9c0503d64028411504d738c053480a11c23105c000140f70c472e4416
  | 7, 1, 6 => 0x140a0b00708c41135c055980f028231044d703c0a27c4708c4155dc000140f11c561501d6000050284708cb87e180511c2317c410740b70144a2d00a18423105c1c03c4708c41075ed70140f028d611c48105e7d0140f0284708c41703c0a11c1508c410e5c0511c23104500740b70140f0284710454791c001705b028231044d60140f028231584d829c05028471048e1500b7
  | 7, 1, 7 => 0x14e80284708c41611c0503c0a200231044d70001c03c4708c4107580f4989d02847104547a00050284708c4102dcb403c0a11c2315839701434028470b023105c0503c0a5c04708c5670144a03c0a00823105c054140f11c411501d70140f0284708e7f105c000140f028470842060150503c0a11c234bdc051280f02861084417128b40284708c410e5e7e0140f028231044d7
  | 7, 1, 8 => 0x81c0f0284708c44159c000140a08c411340b60700f0284708c4c141c0503c0a11c231068270704a03cb311c23105c0503c0a068473ec417000d703c0a11c231058050284708c5602df87a054503c0a11c23105c0503cde4f4472e441703d260284708c4130dc054140a11cfc23c417014d94140a11c8f105c4a03c0a11c21104397015c81283711c23105c0503c0a11c1108cb87
  | 7, 1, 9 => 0x140fa140a11c23105c0503c0a06847158547015ef03cfd11c23105c1c0284708c410740b70140f11c2c08c56075c0503c0a08c413fc4d70150e03c231044d075c0502847a10231040b74880503c0a11c23081c05a0c0f028231044d7015853a00a11c23105c0503c81028475e84170140f0281a17c412e1c0f0284708d521043970700f0284708c41131c0503d2611d6908c8e7
  | 7, 1, 10 => 0x3c0a11c23384410e5c050284708c4102cec70140f0289f11c1108dc0503c4708c412394870710e03c0a11c23159c05a180f0284708c567a1c0503c0a11c23105c0f0284708c412083970140f0280211c23159c051280a18423104b874d80f0284708c414cdc0503c3111c231041d70144aa180a11c23105c0503c0a11d2108c4170140f029bd11c23105c0503c0a11c8f158547
  | 7, 1, 11 => 0x488b503c0a11c41151c0503c0a11c231068b70140f0289f0685f105c05a280f0284708c41703c470b00e01823105c057bc0f028471045470140f1f44708c41075c0503c0a11c231068970140f0284708c41a21c058c4c60284708c4171700503c4708c56075c051283711c6108c4175400503c0a08c41135c059200f0284708c4170140f2cc0a11c2c141c0003c0a11c23158c36
  | 7, 1, 12 => 0x3c9d0283111c23105c1c5980f028471045470140f0284705444105c0503c4717c411501d70001c0280911c231058b503c0a08c411348670140f02a8d11c23105c0503c47104501501d70140f5c04710454075c050284708c412440b70140f028471045453dc0503c0a0f84708c4170140a11c231060a02dc0503dbf0284708c4172801c0284708c4102de8c0140f0284708c417
  | 7, 1, 13 => 0x144a2d04708c41075c0503c0a0682c2604170140f4980a42423105c0503c0a3583108c4374d80503c0a11c23159c054000a11c231580b70700f0284708c66105e800140f028471045470140f02a5208c41135c05a3c0f0284708c4170020703c0a11c2381980503e8e028471045470140f0284708c56619c0503c0a11cf508c4170140f11c1508c41075c6f03c0a11c231041d7
  | 7, 1, 14 => 0x51283711c211058051280f11c211041d70000503c0a11d6e1058000153d11cb91040b638c1c0284708c4102dc005b40f028471045460140f02a9311c23159c000700a11c411500b60140f02823105fa135c0503c0aa484708c5670140f5053d11c23105c05028310244708c4170140f02847a4441151e900140f0284708c417000ad03c0a11c2310580503c0a11c9c158547
  | 7, 1, 15 => 0x700f0284708c4118dca003c9f0c44708c4170722103c0a11c23105c0503c0a260231104170140a11c231057802dc0f0281a11c2c1043970140f11c2354841075c0f0284708c41140c370163e03c0a08c41135c051280f028470544170144a498ca11c23105c1c03c0a11c23105db70140a11c0608c4102dce30140f028231044d70000503c0a1045413580503c0aa504708c567
  | 7, 2, 0 => 0x140f11c2338441075cb503c0a08c411343970140f02a9611c23105c1c028470b0231040b70140f11c2310482075c0503c0a0dc3108c43703c9d0284708c4110dd051880f028471045470140a0c4471045402dc0503c0a11e9508c5670715003c0a11c41151c0503c0a0081908c4170140f02847104543b1c0503c0a0c42310c5d779c1c03c0a08c41135c057bd050284723c417
  | 7, 2, 1 => 0x140f11c232e056075c0503c0a0c4231204370700f0284708c413c1c0503c0a11c231069970140f0284708e98105c1c0140f028231584d72801c03c0a11c41151c000140a008231040b603c0a11c231043930dc0503e970284708c4170144a11c23104b8075d450140f0284708c56703d26028231044d219c0503c0a0b0231044d70140f0282c08c50135c0503c0a0c441151967
  | 7, 2, 2 => 0x140f11c1108c41075c057210e0284708cb870700f0284708c41081c051280f0289808c4172200f0281a11c23105c0503c0a008231041d74d80f7740a11c23105c1c03c0a11c232e08e70152c03c0a11c23105c0503c0a11c412445470140f5904708c413cde9a0700f0284708c4170140f0284710454829c001bc0f028471045460725403c0a11c23105c051280f498231044d7
  | 7, 2, 3 => 0x140f0284708c41a71c1c03cb311c231041d70000503c0a11c230819240140f0284708c4170144a03c0a18423105c0503d0002847158547000054140a23c4113580003c0a08c561348660700f0284708e9b105c057200f0284708c5670140f41c4708c41151c0503c0a9703108c4171880f0283111c23105c051280f41c4708c2070000f2780a11c231058057bc0f0281a17c417
  | 7, 2, 4 => 0x14b3028231044d02dca00140f0280208c4170140f028231044d521ca603c0a0c44708c4170140f2cc4708c413b1c1c03d000284708c4170700f0283111c2c08dc6f03c0a11c2c08c417014b48c80a11c23105c0502847104431500b70140a11dd008c4102dc3c0284708c411400b703c0a11c41150395edc051b80a11c2c08c4170700f02847104547e9ca003c9f11c23104437
  | 7, 2, 5 => 0x38cb503c0a11c23105c0503c0a210471045470169f03c0a11c23159c0f11c2310456074397a780503c0a08c41135c0503c0a11c411517870140f4f40a08c56135c05129054984708c4170140f0289808c411e1c0503c47a74231041d70144a0dc4708c41151c059200f0283108c437014c60284733c23105c000140f028475e84160140f0284726023159c0503c0a11c06104547
  | 7, 2, 6 => 0x503c0a008411518b503c0a08c411944d703c0a11c23104780e5c0503c0a068310b02370140f4f4470b0b9105e740140f028470844171880f0284708c4110dc1c03c0a11c2c104547015050284723c41245c0503c900284708c4170140f0284708c41a81c0503c1a11c2c1041d70140f0284708c565edc1c0284708cb91040b703d26028231044d0e5c0503c0a11c6108c567
  | 7, 2, 7 => 0x1701c03c0a11c41151c3c03c0a11d4308c4170140f11c231041d30dc0503c0a11c2315a65703cde0284708c410e5c0503e050284708c4170f00f0283111c23105c0503d2602847084417015420284750c23105c0503ccd0280208c417072a203c0a11c23105c1c03c0a11c23104f87016a10284708c4102dc050284708c4114c0b703c0a11c231046530dc0503c1211c23104547
  | 7, 2, 8 => 0x3080f0281a11c23105c0503c0a11c211044d70140f0280708c41135c0503c0a11c23105687128a62d00a11c23105c053a00a11c2323c417070b503c0a11c23159cbe0700f0284708c4170140a11ea408c4102dd361280f0284708c41703c0a08c411404d219c0503c1a048231044d72980f0284708c4110dc0503c0a11ea310454703c0a0c8470b023105c0003c0a08c56134396
  | 7, 2, 9 => 0x15260284701c23105d2203c0a11c411503970700f0282311041135cbe03c0a0e84708c417016a703c0a11c23105c6f03c0a11c232e44170700f028231044d30dc1c0140f028471644170140f0284708c56595c0503c0aa984708c417128a603c0a11c21105c0503c0a11c231598c75140f0284708c44105c052d00a50c2310617700005028470544102d80503c0aa944708c417
  | 7, 2, 10 => 0x140f5040a11c23159c0503cb3028411504d77480503c0a08c41135c054140f028470844170140f02847aa823081c0f5900a11c411503970140f028231059e141ea90700f0284708c4173b80503c0a11c2355ddd20700a11c231040b70144a03c0a37023105c0503c0a11c151041d70700f0284708c41aa1c0503c0a11dd01045470000503c0a11c2115980503c0a0082c08c417
  | 7, 2, 11 => 0x70b403c0a11c41151c054f40a11c231040b70700f11c231041d75dc051280f11c212e4417014d903c0a08c41135c052d00a50c231048e70144a03c0a11d17105c054380f0283108c4370140f0283111c2314dc0503c0a08dfc1044d70140a11c0708c41135c0503c0a11c23aac5670140f028a108c411e1c05028470b0411400b70140a0b00726023105c05128b411c232e4417
  | 7, 2, 12 => 0x16ae0284708c4102dc000140a260231040b600005028470441f08d80503d640284708c567028470b00708c410e5d6603c0a11c231043970704a03c0a08c41135c000700f028470b05060140f0284710454ab5c0503c0a11da6104547000050284701c2315981c03c0a11cb910454703c0a2504708c41131c052d00f4f4472e44174880503c0a11c23159c0503eac0284708c417
  | 7, 2, 13 => 0x140f0284708c41acdc000140a184231040b60140f0284708c41ac9c05ac40f0284708c41703c0a08c411404d0e5c0503c0a260231041d70140f0284708c56ac1c0503c0a11c4114c5470000503c0a11c412d981c0140f028471045470140a11c23104f302dc1c03d080284708c417abc0503c0a11c23105c058040a11c231040b70140f498231044d075c0503c4710454076657
  | 7, 2, 14 => 0x140f0284750c2c141d0e03c4708c410743970140f028475f023105c0503cde11c231041d70140f0283a11c41151c0503c0a0c4470b05070140f21c0a11c23105c0503c0a08c41135e470f00503c0a11c23159c0503c47104545941d70144a11c232e4412e1c05ad00f0284708c4170140a08c412384d02dc002d40f028471945460140f11c2310478075c1c03d260284708c567
  | 7, 2, 15 => 0xad80503c0a11c23105c054140f08c411341d70140f2cc0a11c23081c0003c0a11c411508660144708c411501d02dc0503d3d11cb9104b870140fad40a11c23105c0503c1a0482317c417015ef028a511c23105c8503c0a11c2c08c4170700f02847104b8151c000140f08c561341d60140a0484708c4102dc052900a0684708c4173b80503c0a11c23159c052d00f0280208c417
  | 7, 3, 0 => 0x72b903c0a11c23105c0503c0aae04708c4172d40f028470b023195c0503d07028471045470144a03c0a11c2360dd5003c0a11c231043970140f11d5608c41075c1c129050284708c4177481c03c0a11c41151c0503c0a11c23106b770140f0282c08c4d8b1c054380a11c232e05474880f0289f11c23159c0503c0a0244708c56703d262740a08c41135ca00140f0289808c417
  | 7, 3, 1 => 0x140f4f40a11c41151c0503ce6028471045470140a11c0708c41141c0503c0a11c565545470140f3d00a11c23105c058f0c60284708c4170140f0284708eba105c0503d6411c411501d703c950284708c4130dc0503cb3028475e84170700f028d611c23105c0503c0a11c231585470140f0880a11c41151c1c4140f0284708c56738c0503cd411c23105d220140f11c411501d7
  | 7, 3, 2 => 0x1360284708c4102d8004d40f11c231041d60000503c0a2604115180003c0a11c2310533638c1c3480a11c23105c0503c0a08c411359370700f0284708c41555d1c0140f0284708c41703c0a0c4af11c23105c0503c0a11c561500b703c0a11c2c08c41219c0503c0a08c8f1584d70140a11c0708c5f105c0503c0a068231584d70f00f02abc11c23105c0f02847104540e6bb7
  | 7, 3, 3 => 0x140f0284708c56aedebe5140f0284708c4170000503c0a184411519222d40f028231044d703c0a0683108c410e5c057bc0f028231044d7af40503c0a11c23159c0503c0a11c41150f37000000140f0281a04552203c0a11c441055770700f0284708c41175c0511c2c01c231041d70156603c4708c41075c0f028231044d6183970140f0284708c415f5c0503c0a0dc47158547
  | 7, 3, 4 => 0x140f0284715854659c0f0283111c0e08c4170140f70d2611c23105c0503cb341c4708c4170710e0284708c412e1c0503c0a27c0208c41738c0f0284708c410e5c0503c5b0284715854703c0a11c2c03823159c0003c0a11c411503960140f08c411404d075c058f80f0286108c4170013c03c0a11c2310580503e20028231044370140a11c411500b9a9d3603c0a11c231041d7
  | 7, 3, 5 => 0x140f028470b0e1105ec00140f02847084417a000503c0a08c41135c0503c0a06abf08c4170140f028470b041209c054140a11c2323c5672d40f0284708c41791c1c03c0a11c235dc4170700f0284708c41159c0503c0a11d561047870140fa380a08c41135c1c03c0a11c231405670000511c231041d02d80503c0a0b09808c4170140f0282c26023141e3e03c0a11c23104397
  | 7, 3, 6 => 0x3c0a11c2c08c410e5c000140f4984708c20603c0a11c2c08c500e5c0503c0a9704708c5670144a03d2618423105c000700a08c411340b60000503c0a11c2315995003c0a11c23104657015054f40a11c8f105c005140a11c231040b603c0a00823104500e5c050284708c411300b70140f028610b023105ca04d80f0284708c4170140f0281a08c41175c051280f11c23105487
  | 7, 3, 7 => 0x724803c0a11c23105c0503c0a08c41134ec70140f0281a08c5f159c0503d3d028470442370140a11c231040bb0dd2203c0a11c44104567016c20284708c4102dc05805050284723c4170700f0c44708c41075ec10140f0284708c4170700f028231044d075c054380a11c231580b71280f4984708c410e5d4503c0a11c231041d70700f0284708c560e5d500140f11c231041d7
  | 7, 3, 8 => 0x3c0a11c2325841131c0503c4710454075ed72814503c0a11c23105cd92140f0284708c417a301c03c0a11c23105c0503c0a9f0471045470000503c4708c8e52183c1280f0284708c41703c0a11c231045430de0703c0a27c4708c5670144a5080a11c23105c004d80f0284710454603c0a11c0e08c4110dc0503d0711c231053770140a0248011c23105c050283108c411340b7
  | 7, 3, 9 => 0x140f028a10b023105c050280911c231041d72d40503c0a19c23105c0503c0a260232e44172cc0a11c231040b0e5c0f0284708c415203970140f0683108c41075c0503c0a08c412444d70140f028231044d899c055980a11c411500b70700f028471045453dca00700f028231044d72d40503c0a0c42310dc0503c47948231041d70140f0283111c23131c0503c0ab10470b0417
  | 7, 3, 10 => 0x140f3f41a11c23105c051280f2cc471045470140f4000a08c56135c058f80f11c231041d7015f20284701c23105d3603c0a11c2c08c41738c0503c4708c41075c0f4f40a11c23158397015c803c0a11c21105c0503c0a11c0e08c5670001c03c47018231058000140f11c411501d60140a11c231984102dc0503c0a11c561516370140f02ac511c23105c0003c0a11c1108c396
  | 7, 3, 11 => 0x140f0281a0485f105c05029ba11c231040b70001c03c0a1045413580503c0a27c4705441703c0a08c41134395edc050284708c4176c0b70150503c0a43423105c005140f0284710454603c0a11cf908c4130dc0503c0ab184708c417015050284708c413b1c0503c0a11c411305470140a1b41a11c23105c1c028310244708c4170000f0281a17c410e5800070c60284708c416
  | 7, 3, 12 => 0x140f028470444f08dc0503c0a0684710454754005028471045402ddb90140f0284708c5670140f11d4301823105c0503c0a11ec91045470140fb200a11c23105c0503c0a11c23106c770140f0c44701823105c0503cb33f023105db70140f0280726023105c000140f4f4b91044d638c1c03c0a08c41135c0502847104540740b70140a11c231040b7e1c0503c470b00608c567
  | 7, 3, 13 => 0x140a0c44708c4131dc0503c0a11c23106cb70000f0284708c4130d8000140f029c908e296014c60284750c23105c0f0681211c231043970140f0288408c41135c00015420284708e0360400503c0a00823105c0503c0a0084708c4170000f2740a11c411518053180a0c44708c4170700503c4708c56075c1c03c0a270231044c7015c80284708c412e1c0503c0ab284708c417
  | 7, 3, 14 => 0x712c03c0a11c23105c0503c0a11ecf08c5670140f0289f26023105c051280f028470b05070017e0284708c4102d8000140a11c23104c960140f0284708c41911c1c03dc30284708c4170140f0284708c41b39c053640f0289808c4170140fb340a08c41135c1c03c0a0b0231044d70140a11c231040b3c1c0503c0a11c23106cc70140f4980a0c42310dc050281a0c40908c417
  | 7, 3, 15 => 0x3640f0284708c410e5c0503c4708c4107548703c0a11c237f0410e5c000140f1e44708c4160140a11c6108c412e1ed10f00f0284708c41703c9d028470b023105c0f028af11c23104c3703c0a11d6908c410e5c0503df3028471045470144a03c0a3c423105c050d13d0284708c417014d903c0a11ce1105c0502ad011c231040b70140a11c231042002dc0503c0a0c44708ddb7
  | 7, 4, 0 => 0xb000503c0a11c23105c050280911c2c08c4170140f4f44708c56075c0503c47b50231041d70140f95c0a11c23159c054140f0283108c437015660284708c414e5c000700f0284708c2060704a03c0a18423105c0503c0a11c23106d3703c0a068470b00e105c002800f27c47104546014e80284708c4102dc4a03d262744708c4170140f02ad208c41135c052cc4708c410740b7
  | 7, 4, 1 => 0x140f028470b023245c0503c231044d8b01d70003c0284708c4102d80503c0a11d0f08c5670000503c1a17c410758050284708c211040b70140f02847104547e1e740140f0284708d1670140f028470b0501e1c054140a0684723c417014b403c4708c41075c054380a11d0f08cb870140f029ba11c41151c3c03c0a08c411404d70140f4f40a11c232a9c0503c0a11c4176c547
  | 7, 4, 2 => 0x700f028232e441135c0503c0a548411504d70006203c0a11c4115183c03c0a11c231041d70140f2040a5a423105c0503d2611c2323c8e70140f02ad511c41151c0503d260684708c8e703c0a11c2310439791d220140f028470844172800f27c470b023105c0503e200284708c5670160103c0a11c232a9c053a00a11c231045674d80f0284708c412e1c0503c0a0c44708c207
  | 7, 4, 3 => 0x140f11c231041db5dc1c03e530284708c4170140f028472e08e151c0503c0a104541348270140a11c231580b5cdc0503d4111c231045670140f0282c08c4163dc0f028470b023104a270140f08c411341d995c0503c0a11c41150f070140f0283111d7a105c000700f0291e08c4160000f11c231581d0e58000140a11c21104b860163203d2611c23105c0503c0a11ed608c417
  | 7, 4, 4 => 0x3c0a73c4708c410e5e3e2980f0284708c4172803c03c0a11c23105d3503c4708c41075d770704a2540a11c23105c0503c231044d0758c70140f02a5511c41151c002d40f028231944d64d80f0289f11c23105c002980f028471045460140f0284710420151c0503c0a08c4114c4d70140f7c80a11c23105c1c03c0a11c231064f70700f8140a11c23105c0503c0a0c41508c417
  | 7, 4, 5 => 0x14b403c0a11c2360dc0503d0002847104547014d903c4708c41075c0503c0a0c4470b0547016d903c0a11c23159c05128b40284708c207015c803c0a11c23105c050280911c232e441703c0a0684708c560e5c0503cb311c411501d77480503c4708c41075c0503c0a5d84708c4170140f0283a08c41135c05b600f0284708c4170140f0293211c41151c1c03c950284708c567
  | 7, 4, 6 => 0x700f0284708c412a5c054144708c41076657016da03c0a11c23105c0503c0a5c04110c5470140f41c3111c23105c0503d07028231044d70140a11c232584102dca603c0a11c2c08c4170700f4f40a58823105c051280f028470842070140f2e80a11c23105c0503c0a0c42310c3972f80503c0a11c59105c0503c0a9b4231044d70140f028472a456151c000140f0284708d686
  | 7, 4, 7 => 0x140f068470b006105c0503df2028475dc4170140f0282315955135c051280a11c231061770713d0284708c4102dd4503c0a27c4708c4170400f0284708c41141c000f00f02847104546014b4028471045402ddef03c0a11c23104397128a603d2611c23105c0503c22028231044d70001c1283711c2310580f02847038231047870000503c0a0082c08d9220140f08c411341d7
  | 7, 4, 8 => 0x3cb30284708c4130dc05b700f0284708c4170700f0284708c41b6dc0f11c2317c410743970140f0284708c5675dc0503c0a08c561340b703c9d028475a423105c05a7c0f0284708c4170144a028231044d02dc000140a11c2c1400b60712203c0a11c23159c0503d3d028231044d70140f3980a08c41135c1c03c0a27c231044d74880503c0a11c96105e6e0140f0284708c567
  | 7, 4, 9 => 0x140f02ade11c41151c0503c0a0683108c537014d20281a11c23105c1003c0a0084708c4170f00f028470b023105c0503c0a08c41134f370700f0284708c41b75c0503c0a0dc231584d7000e303c0a11c961058058040f028231044d7abc1c03c0a11c23105c0503c0a5004708c4170144a0dc3111c23105c0503c0a11c2c1401d7000050284708c418d58050284701c23104547
  | 7, 4, 10 => 0x3c5b0284708c413c1c0503c0a11c23106e170140f16c0a08c56135c0503ee00284708c4170000f028231044d0e580503c0a08c411363670140f0282317c4114dc1c03c0a11c23105737000050284708c415ad80f028470b02708c417b7c0503c0a11c23105c050284708e2e1040b72d40503c0a11c56151cbe0140f02847104547072b403c0a11c23105c0503c0a11c23104a27
  | 7, 4, 11 => 0x3c0a11c23104ec0e5c1c03c0a11c23106b7703c0a11c23104c3b91c0503d7911c231041d70700f0284708cfb105c0503c0a11c23106e370140f08c411504d075c0503c0a18423104ec70140f0483111c23105c0503c0a048231044d70140f0284410454135ca00140f028470b0507070b503c0a11c23105c6f03d3d0284708c4170140f02ae211c41151c059200f0284708e177
  | 7, 4, 12 => 0x140f4f4e611cb9105c050284708c415540b70012a03c0a11c2310580503e0f0284708c4170140f028470b02314dc0503c0ab944708c4170140f028a111c23105c0503c231044d8541d70140f4f44708cb9159c0f0284708c560e4f070140f2040a11c23105c1c0140f0280208c4170700f0284708c56151c05028473f0411500b70140a3584708c4102dc050284708c4155c0b7
  | 7, 4, 13 => 0x700f028af08c4130dcd91880f0284708c4170700f0284708c415f5c0503cb33f0231040b70140f02847054412d9c0503d260284708cc170140aafc4708c4102dd3603c0a11c231060971705b0284708c41159c0f0284708c412443970144a03c0a10454135c1c03c0a11c23106e67015ef03c4708c41075c051280f028475b84170144a3a00a18423105c0503c0a6484708c417
  | 7, 4, 14 => 0x700f4980a11c23105c0503c0a11c23106ea72b40f0284708c411e1c000140f0285f1048260140f08c411341d7b5c004940a11c231040b603d000284708c560e5c0503c0a11c23106e970140f4f4472e4413cdc0503c0a9f0231044d70140f02ae811c41151c05b9c0f0284708c4179d01c03c0a11c23105c0503c47018231047870140f4980a11c56151c0503c0a3704708c417
  | 7, 4, 15 => 0x3b80503c0a11c23105c0503c0a11c2708c4170001c11c231041d02d8050284708c5f1580b70700f0282c26023105c000140a11c231059860140a11c235dc4102dc050284708c411580b70140a3586d11c23105c05148310244708c4170140f4f40a00823105c3c0140f0284708c4170140fbac0a11c23105c0503c0a11c561504d70140f0284705414105c050284708c481040b7
  | 7, 5, 0 => 0x140f0484708c41209dc85780f0284708c4170140f028d611c41151c051280f2cc231044d70140f0284710557151c1c0284708c411300b74d80f02a4211c23105c0503c0a37023104ec703c0a11c231048e30dcb503c5b0284708c5672f80f16c0a11c23105c000710e0284708cb860140f02847bb041151c0512905028471045470000f028af11c411518051280f0295a08c417
  | 7, 5, 1 => 0x3c0a2bc470b023105c05a9ce80284708c4174880f0284711041135c054380f028231584d70704a03c4708cb9105c054380a0c44708cb870150e03c0a65023105c053540a0c44708c4170000f0280208c410e58000780f0284708c4160143111c231041d02dc0503c0a11eed104547000050dc4708c413b18051280f0284708c2070140f028231044c135c000700f0284708c566
  | 7, 5, 2 => 0x50280908c411358004940f028471045460163e2d00a50c23105c0503c0a11c23bb8417af40503c0a11c23105c000140f0282310593628005028231044d02dc00014b4029431045460714203c0a11c23159c0503c0a11c411505d7014470b00701823105c3c03c0a27c4708c4170140f02abf11c41151c0003c9d028231044d603c5b0284708c96105c0003c0a11c0e104546
  | 7, 5, 3 => 0x1c03c471045407580503c0a11c5f1585477bc6203c0a11c23105c0503c0a0b02310471703c0a11c2c03823105c0503c0a11c501585470140f0297011c56151c0f2cc0a08c4113439703c0a11c2c03823141c0001447018231040b60140f028473e423105c00014d00284708c41603c0a11c4110c540e5c0503c0a11c4159563703c0a11c2310439bbdc05129052cc4708c417
  | 7, 5, 4 => 0x140f02847158540e5c1c03c0a270231045670140f0284708c41bc5c0503d3d028470544170140f2cc0a11c21105c0503c0a11c2c01c5070140fbc00a11c23105c0503c1a048470b04170700f0284708c41141c1c03c0a5c04708c4170140f0284705423159c0503c0a11c231058f70140f0282319841135c0503c0a11c2310559738c1c03c4708c41075c058040f3904708c417
  | 7, 5, 5 => 0x700f0280211c23105d500140f028411504d70164803c0a11c41151c059440f0284708c5670700f0284723c41151c0fa840a11c231043970700f0281a11c41151c0f0284708c4114c3970162103c0a08c41135c0503c0a11c23106f270140f11d4310454075c051280f028470845670140f0684708c4136dc0503c0a08c418560a74880503c0a0c42310dc0503c8411c231041d7
  | 7, 5, 6 => 0xbd80503c0a11c23105c0503c0a11e4108c4170700f0284708c41911ca00140f028411504d70140f0289f11c2c141c05bd40f028471045470140f028dd11c23105c054380a11c23384b87bd01c03c0a11c23105e430140f0284708c417bcc0503c0a11c23105c053640f028470b05070140a0b0231044d02dc052cc0a11c0708c4170150e03cb33f023105c0503c0a11c23548567
  | 7, 5, 7 => 0x3b80503c0a19c23105c0503c0abe4231044d703c0a0c44708c4130dc002980f028231044d60140f0282310420135c0503c0a11c231053970140fbe00a11c23105c0503c0a0685f1040b70144a0284708cb8159c1c2d0950284708c4170140f0283711c1108dc050284743c23104b870140f0284708c41bddc0503d3d0289808c4170140f0284708ce1159c054140a11c8f104567
  | 7, 5, 8 => 0x403c03c0a11c23105c050284708c415440b70140f0284708c41be9c6203c0a11c231049172980f0284708c413b1c0503c0a0c42310c5470140f02841151fa135c0502831024471045470140f2cc231044d075c0503c0a11c1108c56703c0a11c23159550e5c0503c0a4c8231044d70140f028231044d965c000140a11c230800b60144a0286108c4102dc0503d3d0286108c417
  | 7, 5, 9 => 0x140f028476a023159c0f0284708c413cc3974880503c0a11c23179c0503c0a9844708c5670140f11c2c01823105c0503c47698231041d70140f11c2c01823141e0103c0a11c231043970140f11d5210454075c0503c0a11c651585470140f0284708c412c9c05bec0f0284708c4170000f0289808c410e581c2d00f11c231041d70140f16c0a0685f105c058040f0286108c417
  | 7, 5, 10 => 0x7481c2540a11c23105c0503ea111c231041d70140f3781211c23105c0503d414984708c4170140a08cb91044d02dc0503c0a11c232b0417014c6028470b023105c054380f028471045472b40f028470b023105c0503c4708cb9104ec70140f029a911c23105c0503c0a11eaa08c4170000f0286108c410e580503c0ab104708c5672d40503c0a11c2385dc000f00f028231044d6
  | 7, 5, 11 => 0x140f0283111c23545de703c0a11c23104c3703c4708c411501d0e5c0503c0a0089c08c4170140a11db008c4102dc05128b44c84708c417016050284708c4102dc05bf00f0284708c4173640f0284703823105c1c03c0a7244708c5672d62103c0a11c23105c00014e80284708c5660140f02823104500e1df40700f028471045470700f02847a5423105c0503c0a0b0411504d7
  | 7, 5, 12 => 0x140f0280208c410e1c0503d0711c231041d77481c03c4708c41075c0503c0a11c23158c370144a03c0a18441151c0f02823bf8411348670000503d4111c2315980503c0a3904708c5671700503c0a10454135d3603d3d0284708c4170008c03c0a11c2310581c03df20284708c4170000f0289c08c4130d8054640f0284708c417016a203c0a08c41135c05bf40f0284708c417
  | 7, 5, 13 => 0x140a11c23104a902dc0503c0a11c231070270700fc040a11c23105cbe0700f028471644170700f11c231041dc01c0503c4708c565541d70140f028231044daa1c050284701c231048e70140f0284708c41bfdc0503c0a11c411515170165b0284708c4102dc4a03c0a11c411503970163e03c0a11c23081c0503c0a6c84708c4172d40f0281a11c23195c0503d0011c232e4567
  | 7, 5, 14 => 0x160103c4708c41075c053180f028470844175140f4f40a11c23105c0503c0ab40470b02370140f028470b023081c052d00f028411504d70140f0284710704151c1cc0c0f0284708c4170140f0284715a06151c0503c231044d075d770140f0283111db008dcb503c0a11c41151fa70140f028470548f105c1c0284708c961040b703c0a11c231045039dc051284708c410740b7
  | 7, 5, 15 => 0x140f0281a11d52105c0503c0a11db0104547014d903c9211c23105c000141211c231040b60140f11c0701823105cad0140f0284708c4170144708c410740b9a9c000400f0284708c4160140f02b0611c23105c000140f0282c1404d60170503c0a11c23105c058f87d0284708c417014e80284708c41141c1c03d3d028231044d70140f1e44708c41209c051280f0284708c567
  | 7, 6, 0 => 0x153d0280911c23105c0503c0a11c231053770700f0284708c41179c0503c0a11c231587870003c03c0a008231058053180a11c23104b8703c0a11c231044c0e5c000140f41c471045460000503c0a11c234598be0700f028471045470140f0284755823555c055340f0284708c5670140f4980a08c56135c0503f070284708c4170150e03c0a0685f105c0503c4701823104b87
  | 7, 6, 1 => 0x2d40f0284708c653c1c1c03c0a11c961045470144a03c4710454075c054140f028231584d70700f0284708c5680dc0f0284708f0b1043970140a11c231585402dc057bcb40294308c41751d0503c0a11c23105c0003c0a2bc231044d60000503c0a11c2317990e03c0a11c231583970140f0284708c41c29c05c240f0284708c4170140f0284715854595c05c200f0284708c417
  | 7, 6, 2 => 0x140f0283111c21105c000140f0281a0c42c60140f028231584d219c058f00f0284708c4171705b0284708c41135c0503c0a08c415544d70140f5900a11c56151c0503c0a11f0c08c4171fc0f0284708c414e5c058f84a0dc4708c4170153d028471045402dc000900f0284708c416016320284708c4102dc0503c0a358231044d703c0a0c4231044d0e5c1c03c810284708c417
  | 7, 6, 3 => 0x140a11c2c01c23159c0503c0a11c231067371280f0284708c4130dc054980a11c231040b70140f0284710454acdc0503c0a08c41135d9703c0a11c23198410e5ce30140f0484708c4170144a0dc470b023105c0503c0a11c231070d70700f5900a11c23105c000140f048471045460000f0280e08c4113580503c0ab88470b02370140f0281a11da8105c050284708c4102d7d7
  | 7, 6, 4 => 0x70ee03c0a11c23105c0503c0a08c411584d70700f0284709c23105c0503c0a08c501584d70000503c0a0082c141a011880f0284708c4170140a0b09808c4102dc1c0f00f0284708c4170140f0284708c419d5c0503e22028471045470150e02823104b8135c050283111c0708c4170140f028a511c41151e070140a11c231580b79f80503c0a11c23159c1c03c0a11c23106ea7
  | 7, 6, 5 => 0xf00f0284789023105c0503c3108c411341d7000a603c0a1842310580503c0a184231042070140f028231584d0e5c054140f2ccfc08c4170704a03c0a11c23081c058c80f02847104547804a603c0a11c23105c0503c1a11c231041d70144a2d00a11c21105c1c03c0a08c411304d7028470b0231040b0e5c0503c0a11c231070e70150e0284708cb8075d5003c0a11c41150397
  | 7, 6, 6 => 0x140f028470b02355dc1c2d00f2cc0a08c41703d264200a11c23105c000140f184232e441603c0a11c2319841195c0503c4708cb9104f370f00f4f40a11c23105c050284701c231044371705b0284708c41141c1c03c0a11c411500b7c3c0503c0a11c23105c0f0284708c4108039703c0a3583211c23105d500140f0284708c5673b92203c0a11c44105cbe2d40f0284708c657
  | 7, 6, 7 => 0x54380a11cb815181c0140f028470b05070140f0284710454c45c1c03c0a250231044d72d40503c0a11c1108dc000140f018231044d60700f16c0a11c41151c7c1280f0286108c4170150503cfd11c23105c0503c0a11e5208c5671b00f028470b023105e070140f028471585470700f0284708c41305c051280a11c21104b870140a11c231040bc41c0503c0a0604708c417
  | 7, 6, 8 => 0x140f0283700823105c0503d263284708c8e70140fc500a11c23105e810140f0284708c4170140f0281a2945f105c0503f130284708c417071050284708c8f105c000140f028471585460700f02847c4823105c00014c6028231044d60140f0282310563135c0503c0a068471047870140f2ccfc08c41141c0503c0a11c23159fa70720703c0a11c23105c050284708c411400b7
  | 7, 6, 9 => 0x151d03c0a11c1108dd1c0140f028470442370140f02847c5c23105c000284708c4102cc36c581c03c0a11c23105c1c4380a11c231040b70140a0084708c4102dc0f0284708c41194f070144a03c0a11c235a1c050281a11c411500b7014470b0231041d02dc1c03c0a9704708c4171280f028231044d219c0f0284708c4130f1572800f27c1a11c23105c000156602847105656
  | 7, 6, 10 => 0x140f4004708c41075c0503c3111c2c08c1d7000050294308c415f580503c0a11c231071970140f4980a11c1108dc000140f0282c2605060700f0284708c414e5c054140a11c8f1044d70140f028411504d829c0503dc3028231044d703c0a08c411343930dc0503d3d028470b050703c0a11c231041d30dc0503c0a11f18104547000b503c0a11c23131805415260284723c417
  | 7, 6, 11 => 0x1280f028231044d0e5c0003c0a11c2c140396014b30284708c5602dc053180a11c231063b70140f0284708c56521d360140a11c231040b70154603c0a11c23105c3c03c0a11c23104e770000503c0a08c201358a003c0a11c23104c372d00f02847104540e5c0503c0a11c231053370140a068470b007105c0503c0a0b0112602370140a11c231064f5cdc050284708c416180b7
  | 7, 6, 12 => 0x710e03c0a11c41151c0503c0a11c23104db70168603c0a11c41151c0503c0a11c231059770000503c0a0685f1598052d00f0284708c5670700f11c2c01823105c0503c470b0411501d70150503c0a11c1108dc05128b40284708c4170700f0289c08c41141c0503c0a11c23080ec70000503c0a0684810593c0140f0284708c41703c950289411c23105e3e3f80f0284708c417
  | 7, 6, 13 => 0x140a0c4231044302dc000140f028231043860140f028231044d93dc0503e05028231044d707005028231044d02dd450140a11c231040b72d40503c4708c56075cbe0140f11c231041d70140f028d626023105c5c0140f11c411501d7015420284708c8f105ce303c0a11c2311041738c0f0284708c4130dc0503c0a11c23c685670140a11c2315a2902dc054380f4f4472e4417
  | 7, 6, 14 => 0x140f2cc0a11c56151dd20140f0284708c56703c0a11c23105550e5c0503d2611c2317c8e70140f0283726023105c05028470b023104c97015ef03c1211c23105c00028231044d2180b60700f0284708c44159c0503c0a11cd108c41703c0a11c2325841195c051280f11c235dc41703c0a11c2c08c4130dc0003c0a0389808c41603c0a3584708c410e5c0f0284708c41158867
  | 7, 6, 15 => 0x4880503c0a08c56135ca603c0a11c231042070140f02847044230e5c0f02847588231043970f00f0284727023105c05c700f0284708c4170140f0284708c41c6dc0503c0a260231045670140a11c9808c4102dc000144a0dc231044d60140f02823104a9135c053640f0284708c5670140f02a9411c41151c0503c0a11c1154c237014344980a11c23105c053650e0284708cb87
  | 7, 7, 0 => 0x3c0a11c232e44130dc05c740f0284708c4170140f11c232e441081c0503c47104b81501d70140a11c232385602dc0f0284708c416583970140f11c231584d075c0503c0a08c4113664703c0a11c23104560e5c050284708c418b00b70144a0dc4708c413b1c0503c0a184231045670140f4984708c56075c0502847184231040b70000f0284708c4143180003c0a11c23104e76
  | 7, 7, 1 => 0x70b403c0a0c423105c0503c0a11c23104c370150503c0a11c232a9c050284708c416300b703c3111c231041d0e5c0503c470b006104507015c803c0a11c41151c051280f028231059370150503c4708c56075cb50140f028231044d70140f8800a06823105c0f0284708c415eea870140f029090b023105d222d40f0284708d5770140f028231044d5cdc00028231044d02c396
  | 7, 7, 2 => 0x3c0a0b0231044d219c0503c4708c411741d70144a028231044d855d3603c0a11c231045670140f02823ae841135c000140f0189808c4160140f0282315854135c0503e050280208c41700005028470844102d93603c0a0dc4708c4172f80f2540a11c23105c000700f0284708c5e60140fc040a11c41151c0503cb33f0231058c70140f4004708cb9105c0503c0a08cfb1044d7
  | 7, 7, 3 => 0x503c0a0c4151058054384708c412e01d70162103c0a11c2c105c050284701c231041d70140f0281a17c41195c0503c0a08c411357d7015ef03c0a11c23159c000700f0880a08c416014d00284708c411e1c055900a11c231040b70140f11d6208c41075c05129ef0284708c4170700503c0a11c23081e6e0700f0284708c417000052d14308c4107580503c0a11c9c0b0507
  | 7, 7, 4 => 0x140f02847c8841151f2103c0a11c231043970140f11c2310596075c3c0140a11c231040b70140f4980a08c41135c05028d60244708c4171705b0284708c41151c0503c4708c411581d7071260284708c4102dc1c03c0a0dc231044d70140f02847c8023105c0503c4708c501581d7014e80284708f1f105c0f0289f11c23104c370140f0284708c41c79e740140f028231044d7
  | 7, 7, 5 => 0x700f0684708c41075c0503d4102847104547071050284708c4102dc0511c231041d02cec70700f0284708c563fdc000000503c0a0082c5128a603c0a08c41135d2503c0a11c2323c4170700f0282310456135e800140f0284708c5670140f0284708c411e1c000140f0284769c4160000508c411341d02d80503c0a11c231407873b8050284708c4102de0703c0a11c23104f07
  | 7, 7, 6 => 0x3c03c0a11c2c1418002d40f0284708d5760000503c0a184230818000140a11c071045460140a0c44708c5602dd0503c0a11c231059172d40503c0a00823105c050280911c231204170700fc900a11c23105c0503c0ac8c4708c2071bc0f4980a11c23105c0503cb33f0231045470164803c4708c41075c0f2740a11c231045670700f11c2323c41075c0f0282c08c41134397
  | 7, 7, 7 => 0x2304a03c0a11c23105c05c840f11c231041d70700a11c231045002dc0503f2611c231041d70140a11c23105ed02dc000140f104541341d60140a11c411519602dc0502847104561500b7028470b00e08c4102dc05c940f0284708c4170140f0284708c56829c0503c0a7f4471045470000f0284708c200e58051280f11db008c4171280f0286108c410e5c051280f49847084417
  | 7, 7, 8 => 0x140f0281a10454135c0f8140a11c231043970140f0284708c565e1c051280f0283108c4371880f0284708c41159c0503d260280208c4170000503c0a11c2c14d8e30140f028472584170172703c4708c41075c000700f0284715854603c0a11c23158395edc0503c0a024471045470140f0282310450135c0503c0a5c0231044d70140f4f50711c23105c051290511c232e4417
  | 7, 7, 9 => 0x140f0284708c41ca9c0503c0a11f2908c5670000512837184231058055080a11c231040b70140f02b2811c23159c6f03c0a11c231045072980f0284708c41159c0003c0a08c41134c360000f0284708c653c19220140f028470442370140f0284750c56151c050281a08c5f1040b70140f0280208c41135c052d00a4c94308c4170140f0288f10454135c0503c0a2104708c567
  | 7, 7, 10 => 0x140f8dc0a11c23105c1c2d00f0284708c5670163e03c0a11c23105c0003c0a0a04708c4162d40503c0a26023105c0503c0a11f2c08c4170150e03c0a11c23245c053400a11c2c08c4170140f028471d423105c0503c47104540757870140f0281a0c423105c0f028470b0231043f70140a11c411516302dc0503c0acac4708c41703c0a11c23104a90e5c3c03c0a0dc4708c417
  | 7, 7, 11 => 0x140f2fc1a11c23105c0003c0a11c2c0385060140f5100a11c23105d2203c0a11c441044370140f028470b023105c0503c0a724231584d70700f0284708d52105c0503c4708c560766571282403c0a11c23105c0f028475f0231043970140f028d611c2c141cb50140f0286108c4170700511c231041d02dc0503c0a11da608c5670140f0284754856151de70700f0284708c417
  | 7, 7, 12 => 0x4d8b503c0a11c23105cbe0140f0287208c41703c0a11c231057d0e5d220140f11c231581d79d00503c0a18423105c0503d070284708c5670140f4980a26023105c054f44708c410740b70140f0284708c41cb9c0503c0a008470b02370140f0283711c2c141c0503c0a11c231072d70140f0283a11c23159c0503c0a0082310439703c0a11c23158540e5c1e0140f0284708c417
  | 7, 7, 13 => 0x140f2944708c41075c0503c0a0c4471515170140a7244708c4102dc05028471045402e4f70140f11c231041d5cdc002980f0284708c206016fc03c0a11c41151c0011c231041d02c396128a603c0a18423105c0f0282c260231043970000503c0a11d1110580f028d611c0e08c4170001c03c3311c2310580503c0a11e6208c4170731c03c0a11c23105c0503d260286108c417
  | 7, 7, 14 => 0x140f0284743c41151c0503f300284708c4174d80f4980a11c23105c0503c0a08c5680c4d70140f028471072f151c0503e57028471045470140f0284708c21081c1c03c0a11c23104c370140f3284708c41075c1c2d40f028231044d72d54503c0a11c23105c059200f0290f08c41703c0a11c2310450219c0503c4708cfb1041d74713603c0a11c23105c057840f02847104547
  | 7, 7, 15 => 0x140f0289808c410e5c05028471045402d73703c0a11c23104500e5c0f0297011c231043976e40f0284708c41159d364140f0284708c4170140f5900a08c41135c0503c0a184231045074940f0284708c41159c0503c0a11c418a45470140f028670b023105c1c1280f0284708c417071220284708c4102dc0503e20028471045470140f0289808c41141c051280f02847158547
  | 7, 8, 0 => 0x140f5044708c4165dc051280f2cc4708c56703c0a06847104540e5cee0140f028231044d70700f0284708c411e1c05920b40294308c4170000503c4708c5607581c03c95028471045470f00503c0a08c41135c3c03e050284708c4170144a0dc4708c41081c0503c0a11c561507870700f4980a08c41135c054380f028f108c4170400f0280208c41141c1c03c4708c411581d7
  | 7, 8, 1 => 0x140f02823105868b1c0503c0a104541340b7cc80503c0a11c23105c0503c0a11c231059370140f02b3111c23159c0503dcc11c231045470154203c4708c56075c0503c0a0684708c56703c9d0284708c41135c8c0140f0284708c417014b311c231040b991c0503c0a73c4708c4170140a11c231581d02dd2203c0a27c231044d70140f028470b0238b1c0f0280211c23104397
  | 7, 8, 2 => 0x3c9d0284708c41141c0f0284708c568a43970140f0284710603151ce30700f028472584172d43c03c0a11c23105c1c03c0a08c411404d70140f028231044d63dc100140f0284708c417000a003c9f11c2315980503e05028470b050703c0a0b00e08c41135d3603c0a11c23104397488b503c0a11c23105c0f0284708c416183970000f5500a11c411518000140f02847549516
  | 7, 8, 3 => 0x140a5c0471045402dc0503c0a4c84708c5670142403c0a11c23105c5c16c0a11c231044371280f0284708c41431ca00140f028471585472980f0284708c41135c0503c0a11c23104ec703c0a0c423104430e5c0f0284708c41130c370150e028231044d02dc0003c0a11c231059160140f0284708c41ccdc006400f0284708c4160700f028231044d0e5c3c0140f0280208c417
  | 7, 8, 4 => 0x700f0280208c41141c0503c0a11c2c15854703c0a11c2310439289c051280a11c211040b70140f4f40a11c21105c1c8f80f0284708c4170150e03c4701823105c0f02847184231043970f00f0284708c41135c0503c790684708c4170700f0281a0c423105c0503c0a038231044d70140fa4c4708c41075c050284717c411500b703c0a11c9808c410e5c3c03d260284708c417
  | 7, 8, 5 => 0x140f028472e456151c05cd80f0284708c4173b80503c0a26023105c0503c0a11c2c1404d703d640284708c410e5c0503c0a11c231073570000f028af08c4130d80503d26028470b05072300f0284708c413b1c00071050284723c4160152611c231048e02df340140f0284708c4170140a11c233844102dc000140f0280208c4162980f0284708c41141c1c03c0a11c2c08c417
  | 7, 8, 6 => 0x52d00a50c2315980503c0a11c2c1403970140f0281a1c05f105c0503c0a5c0470b041703c0a11c0e08c41135c0f0282c0389808c4170140f0281a0c4470b1c05128b42cc4708c41799c0503c0a11c23105c0503c4708c415941d70140f0284708f37105c0503c0a11c411508273b80f0284708c410e5c3c03c0a0084708c4170f00f0284708c410e5c0503c1211c23104567
  | 7, 8, 7 => 0x164803c0a11c23159c1c03c0a11c2323c5670140f0280e26023105c0f02847038231045070700f0289c08c4130dc054140f028477f04170173a03c0a11c23105ca603c0a11c6108c4170140fce40a11c23105c0f0284708c410e7387014e8028470b023105c000400f0280208c41603c0a2bc4708c41141c0503c0a11c231063670140f0284708c413cdc0503c0a008470b0507
  | 7, 8, 8 => 0x140f028470b098141c1c03c0a11c23104ec703c0a11c23104bb141c0503d4111c232e44179d00503c0a56823105c000140f028561504d60144a03e5711c23105c100700f0284708c41703c0a0dc4708c4130dc0503c0a11c23104e770000503c0a3702310580503c4708c4107559781c0503c4708c41075c058040f0290d08c4170000503c0a28423105805028470b023104297
  | 7, 8, 9 => 0xe32f80f0284708c4170000503c0a08c4163d80003c0a11c23104a260000503c0a11c501e180503c0a11c3608c4170702403c0a11c23105c000140f028470b0a96
  | 8, 0, 0 => 0x503d000284708c4170000503c0a0c4470b02372800503c0a11c2c08c4180000503c0a11c41151fa7000053a00f0284708c4170000503cb311c231041d7000002980f0284708c4160000503c0ab404708c4170000503c0a11c231042070000503c0a11c232e08e70140f028470b0231041d80000503c0a11c23104f07000a00140f02847104547000001880f0284708c41600005028470b0231040b7001500140f02847104547
  | 8, 0, 1 => 0xb50140f0284708c567000be0140f0284708c4170005c0140f028471045470140f498ca0284708c41800005a880f0284708c4172d40503c0a11c231044d80000503c0a11c2c104547014b403c0a11c231041d80140f8140a11c231045082d40503d260284708c4180140f2cc0a11c2323c4180140f2cc0a0684708c4184880503c0a11c23105578000050284708cb91040b7000000f00f0284708c4160140f0284708c4115a068
  | 8, 0, 2 => 0x1c03d3d0284708c417000052d00f028471045470000503c4708c41075d77015c84380f0284708c41800005028473f0231040b70000503c0a11c232584170140f028310e84708c4180140f2cc0a11c23105db84880503c0a11c231045680000503c0a11c23106a870140f0284708c412e01d80700503c0a0c44708c4180000503c0a08c441044d70000503c0ab884708c4172d4054140f0284708c418280052d00f0284708c418
  | 8, 0, 3 => 0x140f028470b0232e44180140f4f40a11d4308c4180150503d260284708c4182d40503c0a11c2317c418014b403c0a11c2c08c4180140f0283711c231045480140f4f40a0c44708c4182d40503c0a11c231045080144a03c0a11c23104ec80000503d260284708c5670140f0284708c411500b80140f4980a11c231044d8000051280f028231044d7000000140f028470b05060163e2d00f0284708c4180000503c0a11cb9104547
  | 8, 0, 4 => 0x503c0a11cfc1045470140f028470b00708c4180000503c0a3584708c4170000f0283111c231043970000503c0a11c23105577000054140f0284708c56700005129050284708c4170000003c0a2bc4708c4160140f0284708c411519680140f0284708c8f1048e80140f0281a11c231048e80140f0284708c411585480140f16c0a11c231045480000503c0a11c412e05470000503c0a11c231584d779c1c0140f0284708c418
  | 8, 0, 5 => 0x4940f0284708c4160140f0284708c411404d80140f0289f11c2c08c418488054380f0284708c41800000014b40294308c4160140f028473f02c08c418014b403c0a11c232e4418014d903c0a11c2c08c4180140f4980a11c2317c4180000503c0a11c231045d70140f4980a11c231045080000503c0aafc4708c4170000003c0a11c0e08c4160000503c0a11c231055570140f4f40a11c231044380000503c0a27c47104547
  | 8, 0, 6 => 0x503c0a08c411341d70000503c0a11c231583970140f0284708cb9104b880001c03c0a11c231044c7000000140a08c411340b60150503c0a11c2317c4180140f0284708c411343980140f0284708c41151638000000700f11c231041d60000503c0a11c2317c5670000503c0a11c235dc4170000503c0a11c231045670000503c0a11c231405670000503c0a11c231204170000f0284708c4110c397000054380a11c23104b87
  | 8, 0, 7 => 0x5028310244708c41700000014c60284708c4160140f028473f023104b880000503c4708c4110c1d7070051280f0284708c4180001c03c0a2504708c417000000140f11c0608c4160140f0281a0c44708c418000a00140f028231044d70150e03c0a11c231045480700503c0a11c23104c38000059200f0284708c4170001c03c0a11c2323c4170001c03c0a0684708c417748052d00f0284708c4180000503c3111c231041d7
  | 8, 0, 8 => 0xc58054380f0284708c4180000503dc30284708c4170144a03d3d0284708c4180000503c0a0b0231044d7015c803d260284708c418000054380f0284708c4170140f0284708c8f1044380000503c0a11c231945670140f7c9260284708c4180140f0280211c2310450800005c840f0284708c4170140f0284708c5f1043980140f0284708c41151518000000140f028411504d60140f0284708c411403980140f0284708c411944d8
  | 8, 0, 9 => 0x503e050284708c4170000503e530284708c4170001c0140a11c231040b73b8b50140f0284708c4180000503c0a08cb91044d7000052d00f028231044d70140f3793d0284708c4180140f0284708c5f104658488b50140f0284708c4180004a03c0a11c23104397000000140f0284708c206000051280f0286108c4170140f2cc0a11c231045680140f0281a11c23104828016011280f0284708c418015ef2d00f0284708c418
  | 8, 0, 10 => 0x140f0484708c4160150e03c0a11d0f08c4180150e03cb30284708c418001220140f0284708c5670000503c0a27c231044d7000054f40a11c231040b7000000144a0dc4708c416000051280f11c231041d70000503c0a11c23104a970140f0281a11c231104182f80503c0a0c44708c4180140f0284708c412380b8000be0700f0284708c4170140f205260284708c4180000503c0a11db008c4170000503c0a11c231064f7
  | 8, 0, 11 => 0x4880503c0a11c2317c4180140f3780a0684708c4180150503c0a11c231045480000503c0a11c23158547c58b50140f0284708c4180700503c0a11c2c08c4180000503c0a11c233ec4170140f0284708c411504d8000b50140f0284708c4170000503e220284708c4170000503c0a11c23105737000000284708c4102c3960140f4980a11c2310454838c1c0140f0284708c4180144a03c0a0684708c4180001c0140f02847104547
  | 8, 0, 12 => 0x1c03c5b0284708c417000000144708c410740b60000503c0a0b09808c417070052d00f0284708c4180140f0283111c231040b80000003c0a11c411503960000503d260284708c4170012203c0a11c231104170140f4f40a11c2c08c4180001c03c0a0dc4708c4170f00503c0a11c23104508002740140f0284708c4170000503c0a11c231057d70140f028d60c44708c4180001c03c0a11c231040b70000503d3d02847104547
  | 8, 0, 13 => 0x140f0284708c4110c0b8000051280f11c232e44170140f0284708c411503980140f0284750c231045680140f0283111c231045680140f16c0a0c44708c4180000f028470b0231043970140f0283111c23120418000000140f0284708c5660140f028370c44708c4180150e03c0a11c231048e80004a2980f0284708c4170144a03c0a11c23104208000000150e0284708cb861700503d3d0284708c4180001c03c0a11c23104567
  | 8, 0, 14 => 0x140f0284708c411945480000503c0a11c8f1045470000503c0a068471045470140f4f40a11c23104b88000b403c0a11c231043970140f2cc0a11c233ec4180000503c0a11c231045070000503c0a5c04708c4170140f16c0a11c23104438000000140f11c411501d62d40503cb30284708c4182800503c0a0684708c4180150503c0a11c231053980000503c0a08c411360a70140f0283711c23104438000055080f0284708c567
  | 8, 0, 15 => 0x150e03c0a11c231044380150503cb30284708c4180000503c0aa4c4708c417000052d00f11c231041d70000503c0a11c9c104547001360140f0284708c4171700503c0a0684708c4180000503c0a11c231058670150e03c0a0c44708c4180140f028470b02323c4180140f0281a11c2c08c4180140f2cd260284708c4180005c0140f11c231041d70000003c0a11c23104c3600005a180f0284708c4170000503c0a0084708c417
  | 8, 1, 0 => 0x503f010284708c4170140f0284708c411516582d40503c0a11c7208c4180000003c0a08c411348660150e03c0a11c233844180140f2cc0a11c23104508000057200f0284708c4170000503c0a0c4231044370000503df20284708c4170001c0140f028231044d70140f0281a11c232e4418014b403c0a0684708c4180000503c0a7244708c5670140f028472702c08c4180000503c0a11e9508c4170000503c0a11c2315a297
  | 8, 1, 1 => 0x140f0284708c410740b80000503d640284708c4172d40503c0a0c44708c4180000503c810284708c417014b403c0a4c84708c4180000503c0a11c2315a0370001c2d40f0284708c4170000003c0a08c411343960150503c0a11c231048e80140f0284708c412384d80140f028473f02323c4184880503c0a11c231045489b8054140f0284708c4180000503d3d028231044d70144a03c0a11c231045680140f0281a11c23104b88
  | 8, 1, 2 => 0x150503c0a0c44708c4180140f028d611c2c08c4180000503c0a11c411500b70000503c0a08c8f1044d72800503c0a11c231045680000503c0a068231044d7000051280f0284708c2070140f4980a11d4308c418000000700f0284708c5660012203c0a27c4708c4170140f4980a0c44708c418000ee0140f0284708c417000050284708c411580b70003c0140f0284708c417015ef03c0a0684708c4180001c03d260284708c417
  | 8, 1, 3 => 0x140f028470b0231045680000503c0a9704708c417000000140f0284708c4160000503c4708c410757870000503c0a11c2310c567000054140a11c2323c4170000503c0a11f1208c4170140f0283711c2c08c4180140f2cc0a11c231058c80001c03c0a11c23104507002070140f0284708c4170700503d3d0284708c4180000503c5b028471045470000f028470b00e08c4170000503c0a11c23104c170000503c0a0dc47104547
  | 8, 1, 4 => 0x140f0284708cb91045682d4051280f0284708c418014b403c0a11c231045680000f4f40a11c231043970140f4f40a11c23104f380000503c0a11c231053970140f0283111c231043981700503c0a11c231045680150e03c0a11c231041d80140f4f4e60284708c4184880503cb30284708c418003160140f0284708c4170140f0284750c23104508000054380a11c231040b70140f0283111c231045080001c03c0a11c23104397
  | 8, 1, 5 => 0x503cb30284708c4170144a03c0a11c231044d80000503c0a11c411515170140f028473f023104568000000140f0283108c4360144a03d260284708c4180000503c0a11c231105679d0051280f0284708c4189b9220140f0284708c4180700503c0a11c231044c8016482d00f0284708c418000050284708c4102e4f70140f028473f0231040b8000054380f028471045470001c03c0a11c231046570000503c470b00608c417
  | 8, 1, 6 => 0x503c0a08c411584d7000050284708c411340b74880503c0a0c44708c418000054980a11c231040b70000503c0a0dc231044d7014d94380f0284708c4180026e0140f0284708c4170144a03c0a11c2317c4180000503c0a11d5608c5670144a03c0a11c231045080140f0281a0484708c418000b50140a11c231040b70140f0284708c41238548014b44380f0284708c418000050284708c4102e647000051280f0284708c567
  | 8, 1, 7 => 0x140f4980a11c2c08c4180140f0284708c411401d8000000140f02847158546000050284708c411400b7280054140f0284708c4180140f0281a11c2323c4180140f0283111c23104548000053180f0284708c4172800503c0a11c231044d80150503c0a11c231041d82d40503c0a11c2c08c4180000503c4708c8f1041d70000503c1a11c231041d7000054140a11c231040b70000503c0a11c23158ff70140f0284708c411341d8
  | 8, 1, 8 => 0x1e70140f0284708c4170140f028470b023104508000052d00f0284708c5670000503c0a4784708c41700005128b40284708c4170140f0284708cb91044d80000503c0a11c1508c4170144a03c0a11c6108c4180000f0284708c410e6a87000004880f028471104160000503c0a0c44708c4172800503c0a11c2317c4182800503c0a11c231045080140f028470b0231044d80140f0284708c4110c548000000700f0284708c416
  | 8, 1, 9 => 0x503c0a11c23104c37000b50140f028231044d70140f0284708c5f104b880140f028470b02310465800000014e80284708c4160000f0284708c411583970001c03cb30284708c4170000503c0a11cfc08c5670140f0289f11c231044d80140f4980a11d6908c4180140f028470b0231043981700503c0a11c2317c4180000503c0a11c235484170150503c0a11c232e44180700503c0a11c231045680140f028470b02317c418
  | 8, 1, 10 => 0x150503c0a11c23104918000001705b0284708c4160000503c0a08c4113486738d220140f0284708c4180140f0284708c411501d80140f16c0a0684708c4180000503c0a11c231047870000503d26028231044d70140f0281a11c231040b80000503c4708c411581d70140f028470b09808c4180150e03d3d0284708c418000051280f0284708c417001220140a11c231040b70000503c4708c410740b70140f0289f11c23104508
  | 8, 1, 11 => 0x503c0a11c2c08c507000b503c0a11c231043970000503c0a00823104507000000700f0289c08c416001e70700f0284708c4170700503d260284708c418000058f80f0284708c4170000503c0a0683108c4170000503c0a08c411358670144a03cb30284708c418070b50140f0284708c4180000503c0a08c411343973b80503c0a11c2c08c418000000140a11c231040b60000503c0a08c411404d70140f0284727023104568
  | 8, 1, 12 => 0x503c0a11c237f04170140f4f40a11c231045080140f0281a2944708c4180001c03c0a11c23104c370000f0284708c411343970700503c0a11c231045080000f4980a11c231043970140f0289f11c231045480150503d3d0284708c4180140f028470b00e08c418000000140f028470442360140f4f40a11c231044d84880503c0a11c23105e4800000015050284723c4160140f4f5260284708c4180000503c0a11c2c08c417
  | 8, 1, 13 => 0x503d000284708c5670140f0284727023104508000a00700f0284708c4170000503c0a11c23104ec7000000140f028231044d60150e03c0a11c231045680000503c4708c5f1041d7001222d40f0284708c417014b403cb30284708c4180000503c0a11c2323c5670000503c0a0684708c5670000f4989d0284708c417000000140f11c231581d60000f0284708c411403970001c1280f0284708c4170140f0283111c23110418
  | 8, 1, 14 => 0x3c0a11c23104396000000140f0286108c4160000503c0a11c23104f37000000140f0289808c4160000503c0a11c231580b70140f0283711c231044d80000f0284708c410e6bb70000503c220284708c4170000003c0a11c231048660001c0140f0284708c4170001c03c0a11c232e44170003c03c0a11c23104507000000140f0280208c4164880503d3d0284708c4180001c03c0a11c2c08c4170140f0284708c4110c1d8
  | 8, 1, 15 => 0x140f028470b023104788000000700f028231044d60144a03c0a11c2c08c418000004d80f0284708c4160140f0283711c231045080163e1280f0284708c4180140f0289f11c23104438
  | 9, 0, 0 => 0x140f0284708c41239c0503cb30284708c4170000503c0a11c2310580503c0a11c231046570140f0284708c410e5c0503c0a11c2317c4170140f0284708c41141c000140f0284708c5660140f0284708c41135c0503d260284708c4172d40503c0a11c23105c054380f0284708c4170140f0284708c41159c0503c5b0284708c4170140f0283711c23105c0503c0a11c231040b7
  | 9, 0, 1 => 0x140f0284727023105c0003c0a11c231043960700503c0a11c23105c000140f028231044d60140f0284708cb9105c0503c0a11c2c08c4172800503c0a11c23105c000140a11c231040b60144a03c0a11c23105c0503c0a11d4308c4170140f0283111c23105c000700f0284708c416
  | 10, 0, 0 => 0x140f0284708c416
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
  | 0, 0 => 0xffc8aa7fff80aaf23f55bfc07f55ffffffc9021000ffffffffffffffcdb6ff36fdefffcdb6ff36fdefffffc8aa7fff80aaf23f55bfc07f55
  | 0, 1 => 0xffc8aa7fff80aaffffffc9021000324900c9021000ffffffffffffff00375580007f55f23f55bfc07f55ddc8aa77ff80aaefb7ffbefdffff
  | 0, 2 => 0xddfeff652a48f0ddfeff77ffefffefb7ffbefdffffe23755bec07f55ffffffffffffffe23755bec07f55ddfeff77ffefffffffffffffffff
  | 0, 3 => 0xddc8aa77ff80aaffffffef6eddf30dc0aa403f80aafffffffdbb7afcffffffffffffffefb7ffbefdffffcdb6ff00000000efb7ff9ad5b7cf
  | 0, 4 => 0xfffffffdbb7afccdb6ff36fdefffffffffcb4695c3fffffffdbb7afcaba3f3ae6cddf3ff3cfc3ff96afcaba3f3ae6cddf354decf53d7a7cf
  | 0, 5 => 0xddfeff77ffefffefb7ff88001000f23f55bfc07f55ffffffffffffffffc8aa7fff80aaffffffffffffff00375580007f55fffffffdbb7afc
  | 0, 6 => 0xf208003fc00000ffffffffffffff00000000000000ffc8aa7fff80aaf23f55bfc07f55ffffffc9021000ddfeff77ffefffefb7ffbefdffff
  | 0, 7 => 0x36fdefffcdb6ff024485c3ddeafb77ffcdfbffffffcb4695c3ffffffffffffffddfeff4102000000000036fdefff324900c9021000
  | 0, 8 => 0xcd34fc34b96afcff7d3cfdbb7a3cddfeff676ecdf3aba3f3880010004414cc109122ccffffffffffffff54decf53d7a7cf00000002448503
  | 0, 9 => 0xd03e5537c06f5554decf652a483032cb03cb46950354decf519322cc545c0c5193220cffffffffffffffefb7ffbefdffff89a2f3266ccdf3
  | 0, 10 => 0xa66359ee535d59ab2130ac28583054decf519322cc545c0c5193220c4496cf12d5a7cfffffffffffffffffc9aaffff90aa0082c3024485c3
  | 0, 11 => 0x8920f0242848f054decf53d7a7cf22010088001000ffffffffff90aaffc8aa49020000cdb6ff36fdefffaba3f3ae6cddf3ffffffc9021000
  | 0, 12 => 0xcd34fc34b96afcaba3f38a4495c354decf41020000ffffffffc27f55545c0c53d7a70fffebfbc9021000cd34fc34b96afcddfeff77ffefff
  | 0, 13 => 0xfffffffdbb10a8ffc8aa7fff80aaffc8aa7fff80aafffffffdbb7afccdb6ff36fdefffffffffffffffff591e6513e82765f208003fc00000
  | 0, 14 => 0xcd34fc02448503f23f55bd84fa56f6ebdbffd7dddb545c0c5193220cf23f55bfc07f55cd34fc109122cc32cb03cb469503efb7ff88001000
  | 0, 15 => 0xffffffc9023204ab94a62e6ca2a6ff08a83ff900a8fffffffdbb7afcff3cfc3ff96afc0082c3024485c3f27f55ffc27f5500000000000000
  | 1, 0 => 0xffbfffbffdffff32cb03c9021000ffffffc9021000ddfcfe77ffeafeff7d3cc902100010480041020000ffffffffffffffd03e5537c06f55
  | 1, 1 => 0xab80a22e6c80a2501e4513c02745ffc8aa7fff80aaffffffc9021000efb7ffbefdffffcd343c34b96a3cddeafb77ffcdfbffffffdbd7b7cf
  | 1, 2 => 0xcdb6ff36fdefffaba3f3ac2858f0ffc8aa7dbb00a8f23f55bd807a54cd03a9b4b915a9f23f55bfc07f5554cacb53d785cbf6ebdbffd7dddb
  | 1, 3 => 0xf23f5589001000fffffffdbb7afcf6ffdfc9021000cd34fc00000000cd34fc34b96afca2a3d3ae44ddd3ab2130ae6cdd33cd34fc34b96afc
  | 1, 4 => 0xffffffcb4695c3ffffffc9021000ef80aa3efd80aaffffffffffffffffc8aa7fff80aa00000036fdefffcd34fc34b96afcffffffffc27f55
  | 1, 5 => 0xcd34fc36fdefff324900c9021000ffffffc902100054decf53d7a7cfcdb6ff36fdefff54decf53d7a7cfff7d3cfdbb7a3c1dc8aa413f80aa
  | 1, 6 => 0xffffffffffffff10480041020000ffffffdbd7b7cffffcfe7fffeafeff3ffdbff97ffd220100880010009968f0652a48f0efb7ffbefdffff
  | 1, 7 => 0xf23f55bfc07f55ffffffffffffffddfeff77ffefffffffffffffffff0082c336fdeffffb9ee73feca7e7a22351ae405d5154c88a53d7808a
  | 1, 8 => 0x22375588007f55ffebfbffffddfbc0f4567486ea5600365500006f5500000002448503ffffffc9021000509ec713c4a7c7ffffffffffffff
  | 1, 9 => 0xcd20f834b948f854decf53d7a7cfffbfffbffdffffc0365536c06f55f27f55ffc27f55f6c88a7fd7808a00375580007f55ddfcfe77ffeafe
  | 1, 10 => 0xffebfbfdbb58f8ffffffffffffffffc8aa7fff80aaf23f55bfc07f55cdb6ff36fdefffffc8aa7fff80aaffffffffffffffffc8aa7fff80aa
  | 1, 11 => 0xffc9aaffff90aaffbfffbffdffffefb7ffbefdffffcd34fc34b96afc0d80aa003d80aaefb7ffbefdffffffffffffffffff6615cc989132cc
  | 1, 12 => 0x34b96a3cfb88a23fec80a2ffbfffbffdfffff22b51bfc05d51ffffffffffffff00000000000000ab82e32e6c85e3aba3f39891320c
  | 1, 13 => 0x32cb03cb469503fffffffffffffff6ffdffd937adc00000000000000324900c902100000c303c0069503f23f55bfc07f55fffcfe7fffeafe
  | 1, 14 => 0xcd343c34b96a3c00000036d16f5def94ee3efda2eef23f55bfc07f5504400840130008ffffffc92a1020cd34fc34b96afc00000024284830
  | 1, 15 => 0xa22110ac005810ffffffc9021000f23f55bfc07f55c0345434806a54ab23f1ae685df1fffffffffffafeaba3f3ae6cddf300000002448503
  | 2, 0 => 0xf6ffdfffd7ffdfaba3f3ae6cddf3ffebfbffffddfbfffffffdbb7ffd1dc8aa413f80aaffffffffffffff541ecd13d127cdfb3f75bfe87f75
  | 2, 1 => 0xcd14ec34b922ecffdeef7fffa7efcd34fc34b96afc00000036fdeffffffffffdbb58f8aba3f3ae6cddf3cd34fc34b96afcf6ffdffd937adc
  | 2, 2 => 0xaba3f3ae6cddf354decf53d7a7cf545c0c5193220c89203036fdefffddc8aa77ff80aaffffffc9021000aba3f3ae6cddf3ffc8aa7fff80aa
  | 2, 3 => 0xf6ffdfffd37fddef37fdbef97ffdfffeff7fffefffffffffffffffff00000000000000ffe9bafdbb58b8fffeff7fffefffcd80aa36fd80aa
  | 2, 4 => 0xef80aa3efd80aaf6ffdfffd7ffdffffffffd827a54ffffffffff95ebffc8aa4b468082ffffffef6eddf3efb7ff989132ccff7ffdfdbb7afc
  | 2, 5 => 0x54decf53d7a7cffffdfefffffafeffc8aa7fff85abffc8aa7fff85ab00000002448002ffffffc9023745f6ffdfcb4695c300000012d5a7cf
  | 2, 6 => 0x9002000280020ffffffed2a58f0ffffffc92e90a254decf53d327cd00000012d5a70ff23c543fc06a54545c0c5193220cfffffffd937adc
  | 2, 7 => 0x2448503fffffffdaa7af4fbbff7bfecfff7ffffffc92a1020cd34fc34b96afcf23f55bfc07f5500140400002204cd34fc36fdefff
  | 2, 8 => 0xfffffffdbb7afcffffffffffffffffffffd99332ccf6fcde7fd7eadecd00a834b900a8ffe9baffffd8baff3ffdbff97ffdcd74fc74bb6afc
  | 2, 9 => 0x545c0c5193220c4414cc36fdefffffe9baffffd8bacd34fc2428483000000002448503f2ff57c9021000cdc0aa74bf80aa09002000280020
  | 2, 10 => 0x54decf434685c3aba3f3ae6cddf3ab2130ac285830f67f5dc9021000ddfeff4102000054decf53d7a7cf545c0c5193220cffffffd993320c
  | 2, 11 => 0x375580007f55ffffffc9021000aba3f3ae6cddf35dc8aa51bf80aa00000036fdefffcd34fc34b96afc0dc0aa403f80aacd34fc36fdefff
  | 2, 12 => 0xcd36fd34b96ffdffdcae7fffa2ae54480851930008f67f5dffd37f5d501c0411802204c934f434a86af45dc8aa53ff80aa0dc0aa403f80aa
  | 2, 13 => 0xffc8aa7fff80aaaba3f3ae6cddf3ffffffd993320cabb7f7ae6cfff700140400002204f23f55bfc07f55c434dc34916adcab2130ac285830
  | 2, 14 => 0xa2a3d3ae44ddd3c0b6d736c4efd7cd34fc34b96afc54fedf53d7efdf00164500002745ff7d3cc9021000ffffffc93b10a8dd7cfc75bb6afc
  | 2, 15 => 0x32cb03cb469503ffffffc9027a5400030180001501aba3f3befdffff000000266ccdf3aba3f3ae6cddf3cdb4fe34bdeafe0d00a8003900a8
  | 3, 0 => 0xbbebf3ef6eddf32283038a449503fffeff7fffefff54dcce53d7a2ce54decf53d7a7cffffffffdbb32ec5dc8aa53ff80aa00211080005810
  | 3, 1 => 0x32cb03cb46950332cb03cb469503545c0c5193220c00c0024006800200000036fdefffffffffed2a58f0ffffffcb4695c3ab2130ac285830
  | 3, 2 => 0xc0024006800244140c1091220c54e99ad3d7d89acd34fc34b96afc32cb03cb469503e6b7dfbed5ffdf00000036fdcdfbfffffffdbb7afc
  | 3, 3 => 0xdc0aa403f80aa32cbc3cb4695c3ffc8aa7fff80aafffcfe7fffeafeffe9bac9021000000000266ccd33ffffffc9027f5500365500006f55
  | 3, 4 => 0x545ccc519322cccd34fc242848f0cd34fc34b96afcffebfbfdbb58f8ffffffffc6ffd776dfcfc9021000ffffffc9023204f23f55bfc07f55
  | 3, 5 => 0xffffffc9021000aba3f3ae6cddf3f6ffdfd99332ccffebfbffffddfbab2130ac285830ffffffc92a1020ddfeff77ffefffffffffef6eddf3
  | 3, 6 => 0x32cb03cb4695030dc0aa403f80aa00000036fdefff00000002448503f6ffdfffd7ffdfcdf4fe74bfeafe32cb03c9021000f6ffdfffd7ffdf
  | 3, 7 => 0xf61ccc3fd122ccaba3f3ae6cddf3ef96ef3efda7efffffffc9021000ddfeff77ffeffff21e453fc02745ffffffed2a5830f6ffdfffd7ffdf
  | 3, 8 => 0xcd34fc34b96afca23755ae407f55fffffffdbb7afc00000002448503fbbff7bfecfff7ab2130ac285830ffffffc9021000ffffffc9021000
  | 3, 9 => 0xcd34fc36fdefff00000036d5efdfffffffc9021541f67f5dffd37f5dcd34fc36fdeafe00000036fdc8baef35fcbcb97afcffffffffffffff
  | 3, 10 => 0x980a2002c80a2cd34fc36fdefffffffffc902100000000036fdefffaba3f3ae6cddf3fffffffffffafef6ffdfed0258d0cd20f834b948f8
  | 3, 11 => 0x375580007f55ffffffffffd8faffc8aa6d2a00a0ffffffc93f90aa541ecd13d127cdab21f0ac2858f00082030244850300000002448503
  | 3, 12 => 0xfffffffffb7ffd545c0c5193220c32cbc3cb4695c30000001091220cf23f55bfc07f55ffebfbfdbb58f8ffdcae7fffa2aefffffffdbb7afc
  | 3, 13 => 0xffffffffffffff5ddeef53ffa7ef04c08a4017808acd34fc34b96afca23755ae407f550082c3024485c3dde8fa77ffc8fa54decf53d7a7cf
  | 3, 14 => 0xab2130ac285830fffffffdaa7a74ff3ffdbff97ffdfffffffdbb7afcf648087fd30008ffffffffffffff54decf53d7a7cf00000036fdefff
  | 3, 15 => 0xffc8aa7fff80aaffffffed2a58f0dd7cfc75bb6afcaba0f22e6cc8f232cb03cb469503545c0c41020000cd34fc36fdefff00211080005810
  | 4, 0 => 0xffffffed2a5830ab213088001000f2bfd7bfc4ffd7ffc8aa7fff80aaab00202c280020efb7ffbefdffffffffffffffffffffffffd99332cc
  | 4, 1 => 0xf28ac33fc485c3fffffffdbb7afcaba3f3ae6cddf322030188001501f2ff57ffc6ff57320b018b40150154decf410200c0fffffffd937adc
  | 4, 2 => 0x54dcce53d7a2ce0dc0aa403f80aa32c8024b468002ffc8aa7fff80aaffffffed2a58f0ffffffc9021000cd34fc34b96afc00000024284830
  | 4, 3 => 0x2448503ffffffd99332cc00000036fd85ab0dc0aa403f80aa0d80aa003d80aafffffffdbb7afccd34fc34b96afcab2130ac285830
  | 4, 4 => 0xf67f5dc902100032ca034b46850332cb03c9021000cd34fc000000c000000002448503f6ffdfdbd7b7cfffebfbef6eddf3ff3ffdbdb97afc
  | 4, 5 => 0xffffffc902100054ffdfd3d7ffdfaba3f3ae6cddf310ca0343468503c9347434a86a7454decf53d7a7cf8920302428483032cb03cb469503
  | 4, 6 => 0xfbbcf63feceaf632cb03cb46950300030180001501fffffffd937a5c0dc0aa403f80aaffdeef7fffa7effffffffffffffff6ffdfffd7ffdf
  | 4, 7 => 0xffffffcb4695c3ffffffffffffff00164500002745ffffffffffffff54cacb53d785cbffffffc9021000ff7d3cfdbb7a3cf27f55c9021000
  | 4, 8 => 0x90020026c8523cd34fc34b96afccdf4fe74bfeafe00000000048002ffffffffea7ff5f23f55ad005850fffcfe7fffeafe5ddeef53ffa7ef
  | 4, 9 => 0x235180005d51ffbfffbffdffffffffffc9021000cd34fc36fdefffcd34fc36fdefffffffffcb469503fffffffdbb7afcfffeff7fffefff
  | 4, 10 => 0xf63fddbfd17fddef35fc88001000dd7cfc75bb6afcffebfbffffd8fafbbff7af6cddf3ffdeef7fffa7efffdeef5bd7a7cf00000000000000
  | 4, 11 => 0xffffffffffffffffcbabffff95abfb9ee73feca7e7efb7ffbcb97afcffcaeb7fff85ebcd34fc34b96afc32cb03cb469503f63fdd999132cc
  | 4, 12 => 0xffffffffffffffaba3f3ae6cddf30dc0aa403f80aa00375580007f55ffebfbffffddfbabb7f7ae6cfff7ddfeff75bb6afcefb7ffbefdffff
  | 4, 13 => 0xffffffdbd7b7cfffffffffffddfbffebfbffffddfbc4345c34916a5c76dfcfdbd7b7cf00345400006a54ffffffffffffffffc8aa7fffa2ae
  | 4, 14 => 0xffdeef7fffa7ef328b038b4495030dc0aa403f80aaffffffffffffff0dc0aa403f80aa54decf53d7a7cffffffffdbb7afcffbfffbffdffff
  | 4, 15 => 0x54decf53d7a7cfffffffffd7ffdfffffffffffffffefb4fe3efdeafe545c0c5193220c541c0c1191220cfffcfe5bd7a2ceffdcee599322cc
  | 5, 0 => 0xffffffc9021000ffdcee7fffa2eef2ff57ffc6ff57abb7f7ae6cfff7ffcbabffff95ab10c80241068002ffffffffd37fddffffffffeefff7
  | 5, 1 => 0xfffcfe6f6ec8f2fbabf3bfecddf3ffffffffffffffffffffffffffff00000000000000ffc8aa7fff80aa545c0c5193220c00c00242468503
  | 5, 2 => 0xffffffffffffffd4fcde77d7eadeffffffdbd7b7cfefa3fbbefdddfbdddeef77ffa7efef35fcbcb97afccd34fc1091220cffffffffffffff
  | 5, 3 => 0xffe9baffffd8baffffffcb469503afa3fbae7dddfb220100ac285830aba3f3ae6cd8f2fffffffffb7ffdab2130ac28583054decf53d7a7cf
  | 5, 4 => 0xffffffffffffffefb7ffbefdffffffffffffffffffabb7f7ae6cfff7cd14ac34b922acfffcfe7dbb6afcfb3ff5bfe87ff500351480007a14
  | 5, 5 => 0xfffffffffffffff23f55bfc07f55545c0c5193220cffffffffffffffab21f0ac2858f0fffffffffffffffffffffffb7afc00000012d5a7cf
  | 5, 6 => 0xffffffef6e95e3f2bfd78b4495c3ffdeef7dbb22ec545c0c5193220c2201008a449503ffebfbffff95ebab2130ac285830
  | 5, 7 => 0xdd3efd37f96ffdffffffffffb2eeffffffed2a5830f23f558b40154100000034b96afc76dfcfdbd7b7cfffdeef7fffa7efffffffffffffff
  | 5, 8 => 0x9c022402e8022cd36fd34b96ffdffffffffffffffebb7f7beecfff700375580007f55f23f55bfc07f55ffffffffffffffffffffef6eddf3
  | 5, 9 => 0xaba3f38800100000400040020000f2bf57bfc4ff570000001091220c00000000002204fffeff7fffefff54decf53d7a7cff23f55bfc07f55
  | 5, 10 => 0xdc0aa403f80aaaba3f3ae6cddf3dd3cfc35b96afcafe3fbee7fddfb00000000110008bbebf3ef6eddf3ffffffffc6ffd7d4fedf77d7efdf
  | 5, 11 => 0xffffffcb469503f21c043fc0220400375580007a54ffeafb7fffcdfb0082c3000000c0ffffffffffffffffe8ba7fffc8baffcaab7fff85ab
  | 5, 12 => 0xffc8aa7fff80aa54decf53d7a2ceebb4f63eeceaf6000000024005010dc0aa403f80aaddfeff53d7a7cf00000000000000fbbff79bc4b7c7
  | 5, 13 => 0x36fdefff54decf53d7a7cf54decf53d7a7cf54c88a53d7808af6ffdfffd7ffdfab2130ac28583009002024284830efb7ffae6cddf3
  | 5, 14 => 0x4400840130008ffffffef6a5df1ffdcae7fffa2aefffffffffffafeffffffdbd795cb00375580007f5500231180005d11f23f55bfd17f5d
  | 5, 15 => 0x36fdefff76dfcfdbd7b7cfffc8aa7fff80aaffdcae7fffa2aeffc8aa7fff80aa00000000000000bbabf3af6cddf3ffbfffbffdffff
  | 6, 0 => 0xffffffffffffffefb6ff3efdefffffffffffffffff54decf5193220cfffffffffb7ffdab20302c284830f6decf7fd7a7cf0dc0aa403b00a8
  | 6, 1 => 0xffffffef6ed8f20000000000000000000000000000e637ddbed17fdd54decf77ffefff104b01c1021501ffdeef7fff85ebffffffffffffff
  | 6, 2 => 0xaba3f3ae6cddf3ffffffffffb7ef00000002448503ffbfffbffdfffff6ffdfef46ddd3fbbff7bfecfff7545c0c5193220c00024100000541
  | 6, 3 => 0xaba0f22e6cc8f2002110a4285830ffdeef7fffa7efffdeef7fffa2eeab2130ac285830aba1b2ae6cd8b204540c4013220c4414cc109122cc
  | 6, 4 => 0xffc8aa7fff80aacdf4fe74bfeafefffffffffffffff6ffdfffd7ffdfddfeff77ffefff54decf53d7a7cfffe8fa7fffc8faffffffffffffff
  | 6, 5 => 0x54dc8e53d7a28e14480841130008ab2130ac285830fffeff7fffefffcd34fc34b96afc105c0441022204ab80a22e6c80a2ef00a83cb900a8
  | 6, 6 => 0x54dfcfd3d7b7cfffc8aa7fff80aa00000000000000ffffffc906900200140400002204ffffffc9131008e23554bc807a54fbbff7bfecfff7
  | 6, 7 => 0xffffffffffffffffffffffffffff000000024485c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x380000fcf8000000e000fc01f00ffffffc0000000cc00003ff39c000000ff000000ffcc30ff303060ff03800000000000000e0000000000
  | 0, 1 => 0xffc0003fff8000038effc0000000ffff00ffffff00038effc00000ff003fffc0007ffff03f003fc07f00cc000031f380000380ff800000ff
  | 0, 2 => 0xeff400000f0cc000031f380000380ff8e0c1cff0000000e001c00ffffffc00000ffc030003e007c00000eff41c383fffffffff03060ff
  | 0, 3 => 0x1c38000ffffffc00000f30fc0ffc03f80fffffffff03060fcc030003fc3fc00cfb0ffbe3c7cffcc30ff00000000cfb0ff800000cf
  | 0, 4 => 0x38effc00000fccc30ff000000ff038effc00000c3ffff00303060000380f38e0c1cf3fc30fc3ff060fc0380000e0c1c00000e0001c38300
  | 0, 5 => 0xcc3eff400000ff0380ff80000000f03f0030006000038effcfcf9fffffc00030300000038effc1c383fffc7ffff0307fffcfbefff03060fc
  | 0, 6 => 0xf000003fc00000038e000fcf9f00fc71003fffff00f380003fcf8000f03f0031c06300cfbeffc0000000cc3eff71f3e3ff0000000e001c00
  | 0, 7 => 0xfc71003fffffffcc30ff000000c3cc000031f38000ffffffc00000c3cfbefff03060ffcc3eff400000000000003fffffff33cf00cfcf9f00
  | 0, 8 => 0xcc30fc303060fc038e3ccfcf9f3ccc3eff400000f30380f3800000000000cc000000cccc30003ff3fc00000ecf41c383cffc71003fffff03
  | 0, 9 => 0xe0001c00300000ecf7e3c7c3033cf03cfcf9f03000ecf400000ccfc7f0c7fffff0cffff003fffff00c030ff3e007cff0000f3000000f3
  | 0, 10 => 0xc400c4e339c0cfff130be3c7c30000ecf4e0c1cccfc7f0c71f3e30c0000cf000000cffc3f003ff3ff00fff100bffffc000000c3000000c3
  | 0, 11 => 0xf0000000f0000ecf400000cf33c1008e0c1c00ffffffffff8000ffc00000000000c030ff300060ff0380f3800000f3f03fff40000000
  | 0, 12 => 0xcc30fc000000fc0380f3800000c3000ecf40000000fffffff0006000fc7f0c7fffff0fffc0f380000000cc300030306000000ef001c383f0
  | 0, 13 => 0xfffffff0300000ffc0000fcf8000cf80003fff8000ffffffc00000fccc30ff3fffffffffffffce0c1cff0fce3081fc0330f000ffffc000ff
  | 0, 14 => 0xcc30fc0fcf9f03f03f00300fe0030000000fc39c00fc7ffff1f3e3fff03f000e001c00cc30fc000000ccffff03ffffff03cfb0ff80000000
  | 0, 15 => 0xffffffc000630c03bf0c4e0c630cfc00003ff00000fffffff0306000fc30003ff06000fc71c3303060c3f07f007fc3ff00fc710030306000
  | 1, 0 => 0xf3bfffbfcc7fff33cf03c0000000ffceffc0000000cc30fc31f3e0fc038e3cc0000000304f0041c38300fc3fff7ff3ffffc03e0031c06300
  | 1, 1 => 0x380000e0c0000000e0001c00300fc00003ff38000ffffffc00000ffcfb0ff800000ff00003c0000003ccc00f331f380f3ffffffc00000cf
  | 1, 2 => 0xcc30c3303060c30380f3800000f0ffc00030300000f03f0030006000cc0f03f0301f03f00e003fc01f000000c301c380c3f000c33fc39cc3
  | 1, 3 => 0xf03f0000000000fc3fff703060fcf03fcf40000000cc30fc00000000c030f0300060f00000000e001c00fff130b1f3e3330000fc000000fc
  | 1, 4 => 0xfffffff03060c3ffff0000000000cf80003e3c0000fff0003ffffc00ffc0000e0c00000000000fcf9ffffc71fc303060fcffffffffc07f00
  | 1, 5 => 0xcc30fc3fffffff33cf00c0000000fffffff0306000000effc1c383fffc71ff303060ff000ec301c383c3ffff3cffffff3cfffffff1ffe3ff
  | 1, 6 => 0xf03f003fc3ff00fc7f0071f3e300ffffffc1c383cffff0fc3fffe0fcfc3ffc3ff07ffcfff100be3c7c00304ff041c383f00000ff0e001cff
  | 1, 7 => 0xc03e003fc07f00fffffff1f3e3ff000eff400000fff03fff7fc3ffff0000c33ffffffff38ec33fcc03c30000000e001c0000000001c38000
  | 1, 8 => 0x33ffffce0c7fffffc0003fff9c00c3f003f00fe003000eff400003ff0000000fcf9f03fff0ff80000000000ec301c003c3ffc0003fff9c00
  | 1, 9 => 0xcc0000303000000000cc01c380ccfc3fff3ff07fffc0300030006000fc7f007ff3ff00f000003fc38000000effc0001fffcc300031f3e000
  | 1, 10 => 0xffc0f3b03000f0cfbeffffffffffffc00031f38000f03f003e007c00cc300030306000ffc0003e3c0000038effce0c1cfffff1003fffe000
  | 1, 11 => 0xffc100bfff9c00ffbfffbffc7fffcfb0003e3c7c00cc30fff03060ff0f80ff803c00ff0380000e0c1c00ffceffffff9fff33c1cc8e0c1ccc
  | 1, 12 => 0x3fffff3cf380003fcc0000fc3f003ff07f00f000003fc01c00fffffffe3c7cff0000000fcf9f000380c30e0c00c30380f3b1f3e30c
  | 1, 13 => 0x338f03cfcf9f03ffffffcfcf9ffff03f00300060000000ffc00000ff038e00cfcf9f0003cf03c00f9f03f000003fc01c00fff0003fffe000
  | 1, 14 => 0xcc303c3030603c0000003ff3ff0c0380cc0e0c00ccfc7f003ff07f000c400c4033800cfffffff03c6030cc30cc303060cc0000003e3c7c30
  | 1, 15 => 0xf031003e007c00fffffc00000000f030003fc07c00c03000300060000000f00e001cf0ffff003fffe0000380f38fcf9ff30000000e0c1c03
  | 2, 0 => 0xf03f003fc3ff000000f00e001cf0ffc0f3bfff9cf3fffffff03063ff3fcfffc1ff83fffc3fcf7ff3ffcf000e0001c00300ffff30bffc7f30
  | 2, 1 => 0xcc00cc303000ccffcecf7fff83cfcc30f0303060f00000003fffff00fffffff03000f00380f38e0c1cffc030fc300060fcf03fcf700060cc
  | 2, 2 => 0x380f38e0c1c00000ecf41c38300fc7f0031f3e300cc30303fffffffcfc0fff1ff80fffffff3800000000380f00e0c1cf0ffc0003fff8300
  | 2, 3 => 0xf03fcf7fc07fcccc30fc3e307cfcffceff7fff83ffffffffc1c383ff00000001c38300fff130b0306030fff0ff3fffe0ffcc000030300000
  | 2, 4 => 0x380000e0c0000f03fcf7fc3ffcffffffff0006000ffffffffff80c3ffc00000000000ffffffce0c1cf30380ff800000ccfc7ffc703060fc
  | 2, 5 => 0xcf01c380cffff1003ffffc00ffc0003fff9f00ffc0003fff9f030000000fcf8000ffffffc00003cff03fcf400000c30000000fcf9fcf
  | 2, 6 => 0xfc0ffc03c00ffffffffc00000f0ffffffc00c00f3000ecf41c003cc0000003fffff0ff030003fc06000fc3f0c71f3e30cfffffff00060cc
  | 2, 7 => 0xfcf9c03fffffff00060f0f3bff3bfcc7ff3ffffffc03c0030cc30fc3ffffffcf03f000fc01f00003f0c4000630ccc30fc3ff3ffff
  | 2, 8 => 0xfff0ffb03060fcffc0ffbfff9cffffffffc00000ccf030cc3fc3e0cccc000030300000fff130bffffc30fc3f003ff07f00cc70fc7033e0fc
  | 2, 9 => 0xfc7f0c7030600c0000cc3ffffffffff1003ffffc00cc30fc30306030000003cfcf9f03f03f0340000000cfc0fff03f80ff0fc030803c0030
  | 2, 10 => 0xecf400000c3fff1f3be3c7cf30380308e0c1c30fc7f0c40000000000eff40000000fc7fcf71f3e3cf000e0c41c3830cfffffff1f3e30c
  | 2, 11 => 0x3fffc0007cffffffcf400000000380c30e0c1cc3ffc0fff1ff80ff0000003ffffffccc30fc303060000380ffc00f80ffcc30fc3ffffffc
  | 2, 12 => 0xcc30ff303060ffffff0c7fffe30cfc400031f38000fc7f0c7ff3ff0cf03f0031c06300c030f0300060f00c000001f380000fc0ffc03c00ff
  | 2, 13 => 0xffc00001c380000380ffce0c1cfffffffff030600c03bfffce0c7fff003fffc00063fff03f0001c00300c030cc300060ccfff1003e3c7c00
  | 2, 14 => 0xc30e001cc3c030c3300060c30000cc000000cc003eff41c3e3ff000ecf400003cfffff3cc0000000ffffffc03000fcfc7ffc71f3e3fc
  | 2, 15 => 0x33cf03cfcf9f00ffffffc00060fc000f03c0001f030380f38fcf9fff0000000e0c1cf30000f30e001cf3cfb0ffb03c60ff0c00fc003000fc
  | 3, 0 => 0x38ef3cfcf9ff30380038e0c1c03fffecf7fffe3cf00000001c38000000ecc01c383ccfffffff03000cc0fc0ffc1ff80ff0031ffc0007cff
  | 3, 1 => 0x38e03cfcf9f0333cfffcfcf9ffffc7f0c71f3e30c03c003c00f80030000003ffffff3fffffff03060f0ffffc3000000c3fff1303e3c7c30
  | 3, 2 => 0x3c0ffc00f80ffcc300c3030600c00313081c3fc30cc00fc303000fc33cf000fcf9f00c030cf3e007ccf0000003fff9cf3fffffc303060fc
  | 3, 3 => 0xfc0ffc00f80ff33cfc3cfcf9fc3ffc000bfff80000380000fcf8000fff130800000000000003fffff33ffffffc00063ff003eff400063ff
  | 3, 4 => 0xfc7fcc71f3e3cccc30fc000000f0cc70fc303060fcffc00030300000fffffff00060c3038ecfc0000000ffffffc00063fff03f003fc3ff00
  | 3, 5 => 0xfc3fff400000000000c30e001cc3f03fcf400000ccffc0f3be3c1cf3fff1fffe3c7cffffffffc03c00ffcc30ff31f3e0ff038effce0c1cf3
  | 3, 6 => 0x33cf03c00000030fc0ffc03f80ff0000003ff3ffff0000ffcfcf9fffc030003fc3fc00cc30ff7033e0ff33cf0000000000000ecf4fc39fcf
  | 3, 7 => 0xf000cc3fc000cc0380f38e001cf3cf80cf3e3c00cfffc0ff80000000000e0001c38300f00e003fc00300fffffff0306030fc7f003ff3ff00
  | 3, 8 => 0xcc30fcb03060fc000e000e001f00fffffff03060fc0000000fcf9f03f3bf003fcc7f00fff130bfffff30ffffffc0300000ffffffc0000300
  | 3, 9 => 0xcc30fc3e3c7cff0000003fc3ffcfffffffc00000c3fc7f003ff3ff00cc30fc3fffe0fc0000003ffffc30fff1fcbe3c7cfcffffcf7fffffcf
  | 3, 10 => 0x380f3800c00f30000fc3ffffffff3bfffc00000000000003fff9fff0380f38e0c1cf3ffffffffffe0fcf03fcf400000c0cc00f0303000f0
  | 3, 11 => 0x3fff40007fffffffffffff80f0ffc00000000000ffffffc03c00ff000ecc01c003ccfff1f0be3c7cf00000030000000303c0008fcf9f03
  | 3, 12 => 0xfffffffff07ffcfc7f0c71f3e30033cfc3c00000c300000031f3e30cf03f003fc07f000380f3800000f0ffff003fffe300fffffff03060ff
  | 3, 13 => 0xfff0ffbffffcff038effc1cf83ff0000cf400380cfcc00cc303000cc003fffce007fff0000c30fcf9fc30000f001c380f0000ecf41c383cf
  | 3, 14 => 0xfff130be3c7c30fffffff0306030cc0e003ff01f00fffffff1f3e3fcfc40003ff38000f3bfffffcfffff000ecf41c003cf0000003fffffff
  | 3, 15 => 0xffc1003fff8000038effc00000f0fc70fc31f3e0fc0380f00e0c00f033cf034fcf9f03fc7f0c40000000cc30fc303060ff00313080007c30
  | 4, 0 => 0xfffffffe3c7c30fff13080000000f03fc33fc07fc3ffc0003fffe000ffc0003e3c00000380cc0e0c1cccfffff3bffffff3ffffcc000000cc
  | 4, 1 => 0xf000c33fc000c3fffffff03063fc03c0f38e0c1cf333cf03ce0c1f03f3ff003fcfff00300f000fc01f00000ecf400000c0fffffff0006000
  | 4, 2 => 0xcc01c380ccfff1fff03fe0ff33c0000fcf8000f000003fc38000f03fff400000f0ffffffc000000ccc30fc31f3e3fc0000003fffff30
  | 4, 3 => 0xfcf9f00ffff00000000000000003fff9f030f80ffc03f80ff0380ff800c00fff3bffff00060fccc30fc303060fffff130be3c7c30
  | 4, 4 => 0xf03f0c4000000033ce034fcf8303038e03c0000000cc30fc000000c03041000fcf9f03f03fcf41c383cfffc0f38e0c1cf3fc3ffc303060fc
  | 4, 5 => 0xffffffc0000000000effc1c39fff0380f3ce0c1cf3000e0341c38303cc303030306030000ecf41c383cccc30303030603033cf03cfcf9f03
  | 4, 6 => 0xf3b0f03fcc60f033cf03c1c38303000fffc0001ffffffffff030600c0fc0ffc03380ffffce003fff8300fff0fc3ffffcfc000e000fc39f00
  | 4, 7 => 0xffff0000000000fffffc3ffffffc000effc00003ffffcecf7fff9fcf00000001c38000038ecf40000000ffff3cf030603cf07f0040000000
  | 4, 8 => 0xfc0308fff9f33cc30fc303060fccff0fff03fe0ff000000000f8003ffffffffc07ff0f03f00000000000380fc0fcf80fc0fceffc1ff83ff
  | 4, 9 => 0xf380001cf3ffbfffbe3c7cffffffffc00000030000fc0fcf9fffcc30fc3fffffffffffffc0000003fffff3b03060f0fffeff7fffe3ff
  | 4, 10 => 0xf03fcc3fc07fccfff1fc80000000cc3efc71f3e3fcffc0f3bfff80f0f3bff38e0c1cf3038ecf4fcf83cfffcecf41c383cf30410000000000
  | 4, 11 => 0xf3bfffcfcf9fffffc003bfff9c03038e000fcc0300cfb0ffb03060fcffc0c33fff80c3cc30fc3e3c7cfc33c0038fcf9c03f03fcc000000cc
  | 4, 12 => 0xffffffffffffffffc0f3be3c1cf30fc000003f8000003f0000007f00ffc0f03fff9cf0038effce0c1fffcc3eff703060fccfb0fc3e3c7cfc
  | 4, 13 => 0xffff0001c38300ffffffffff9cf30380f38fcf9cf3cc300c3030600c300fcf4fc39fcf0030fc000060fcfffffffffffcffffc0003fffe30c
  | 4, 14 => 0xffcecc3fff83cc338f038fcc1f030fc0f3803f80f3ffffffffffff000fc0fc003f80fc000ecf4fcf9fcffffffffe3c7cfcffbffc3ffc7ffc
  | 4, 15 => 0x304fcf41c383cfffffffffc3ffcfffffffffcfffffcfb0fc3e3c60fcfc700c31f3e00cfc3f0c31f0630cfff0fc01c380ccffc0cc000000cc
  | 5, 0 => 0xffffffce0c1c00ffc0cc3fff80ccf03f037fc3ff0303b0ff8e0c7cffffcf003fff9f0033cf03c1cf8303ffffffffc07fccffffffffcc7ff3
  | 5, 1 => 0xfff0fc0e0c00f0f380f3bfcc1cf3cfbeffcfcf9ffffffffffffc7fff000000000000ffffc030bfff8030fc7f0c41c3830c03c003cfcf9f03
  | 5, 2 => 0xfc3ffc3ff3fffcc0300031c3e000038effc1c383cfcf80f3be3c1cf3cc0ecf71f383cffff1fcb03060fccc30fc3030600cffffffffffffcf
  | 5, 3 => 0xffc030bfff9c30ffffffce0c1c030f80ff8e3c1cff33c100be3c7c300380f38e0c00f0fffffffe307cfcf3b130be0c7c300c4ecf41f383cf
  | 5, 4 => 0xfff0f3bffffcf3cfb0ffb03060ffc3beffffcfffff03bff38e0c7ff3cc300c3030600cfff0fc303060fcf03ff03fc07ff0003f3cc0007f3c
  | 5, 5 => 0xfffffffffffffcf03fcf7fc07fcfcc3e0c71f3e30cfc3fff71f3e3ff0380f08e0c1cf0038ef38fcf9ff3fffffffff060fc00000001c383cf
  | 5, 6 => 0xe0c1c00ffffffce0c00c3f03fc3000000c3ffcecf703000ccf03f0c71c3e30c33c1008fcf9f03ffc0f3bfff80c3fff1308e0c1c30
  | 5, 7 => 0xcc3efc31f063fcffffffffff80ccffffffce0c1c30f03f0000000000000000303060fc038ecfcfcf9fcfffcecf71f383cfcc3eff7ff3ffff
  | 5, 8 => 0xfc033c03f8033cc3eff703063ffcfbefffe3c7cffc3b0f3be0c7cf30030ff80007cfff03ff3bfc07ff3fffffffff3ffffffffffce0c1c00
  | 5, 9 => 0xfff1f38000000000400040038000f3bf03bfcc7f03fc710031f3e30c0000000000630ccfbeff7fffe3ffcc3ecf71f3e3cff3ff00bfcc7f00
  | 5, 10 => 0xfc0cf403f80cf0380f3be3c7cf3fc3ffc31f063fc0fc0f38e3f9cf30000000033800c33cff3ce0c1cf3ffffffffc07fc3c03ecf71c3e3cf
  | 5, 11 => 0xffffffc1c38303f03f003fc06300003fffc00060fcffc0f33fff80f30000c3000000c0fffefffffffffffff0303fffe030ffce037fff8303
  | 5, 12 => 0xffc0cf7fff80cf000ecf41c380ccc3b0003e0c60000000000fc01f000c00ff403380ffcc3eff41c383cf00000c4000000cf3bff381c003c3
  | 5, 13 => 0x3e3c7cff03cecfc1cf83cffc7fcf41c383cffc400031f38000f03fc33fc3ffc3fff130b03060300fc030be3c7c30cfb0ff8e0c1cf3
  | 5, 14 => 0xfc710c7033e00cffffffce001cf0fff00c3fffe00cfffffffe3c60fcffffffc1c380c3003ff380007ff3003f33c0007f33f03f003ff3ff0c
  | 5, 15 => 0x31f3e3ff33cfcfc1c383cfffc00c7fff800cffce0c7fff830cffc003ffff800300000030306000338ff38fcc1ff3ffbff3bffc7ff3
  | 6, 0 => 0xf3bfcf7fcfffcfcfb0ff3e3c60ffffffcc3fffffcc000ecf41c3830cffff003ff07f00fff0303e3c6030f00ecf7fc383cf0fc0ffc03000fc
  | 6, 1 => 0xffffffce0c00f0000003c0000003003100000060000000cc0e001ccc000ecf71f3e3ff304f03c1c39f03ffcecf7fff80c3ffffc33fffffc3
  | 6, 2 => 0xfc0f38e3c1cf3ffffffffff83cf00000001c38303ffb0ffbffc7cfff03fcf4e001cc3038ef38fcc1ff3fc4e0c71f3830c0000c3000000c3
  | 6, 3 => 0x380000e0c0000003130be3c7c30ffcec33fff83c3ffcecf7fff80cccfb030be3c7c300380308e0c1c300c7f0c4033e30ccc30cc303060cc
  | 6, 4 => 0xffc0fc3fff80fccff0fc303fe0fcffffffbffffffff03fcf71c3e3cfcc3efc31f3e3fcfc4ecf71f383cfffc0f03fff80f0000eff4fc39fff
  | 6, 5 => 0xe0c41c3830c3c4f0c41f3830cfc31303e307c30038eff4fcf83ffcff0fcb03c60fc307f0c41c3e30cffc0003e3c0000ffc0003e3c0000
  | 6, 6 => 0xfcfc1c39fcfffc0f3bfff80f303c000800c0000ffffffc00f8003fc7f0c7030630cffffffc033800cf031003e007c00f03ff33fc07ff3
  | 6, 7 => 0xfffffffffffffff38effffcf9fff000000000000c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 827 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 827 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 827 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 827 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 38
  | 6 => 1167
  | 7 => 2496
  | 8 => 433
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdd1a5b1cd69d98e1d4b0b763bd7e8731bbfec185b998c4bfacdb1e6aa8e62d9ca7fed1d9a5a4c81da4a48c639f36a4058c2550a987f1bbc96eb321425e2755d85bbd010e5895411f57bd8c7d502713244d0bc2944b6b832e403adf6c3f1b76fd3cf59fa73a8b73bd332ee6692e22aa892a273ea127818dc726430642215119691f86df3b1a6ce8a41a077bf206f786ca0472e51002e354b5
  | 6, 0 => 0x82bad37082a1dbb081dc8340804782a08007da2080051cd07e8458507e689bb07d1280907d0354107a181a00772ee43072b87450722e32e0720ad8c071ebcc6071bcfcd06e4120e06d695d106a5dad806a0cd5e0685ff1b060d1ece05e8bf9205a617bc0575f9310573298d0567fa510541dae1053f3f9804d97e35047b02f8045fc8be044ca68a03919f3803160e380306fda902ed76e002d338cd02c256eb02b06b5e02a877cd028406aa02798c1a024801640232a51a0211667a01d122d001c0212101766d81014000260126a8dc011dc913010d86f500f8abef00e690ed00bf18a70090f864006f48570044214e003ca43e003a36ad003609f00017740d
  | 6, 1 => 0xfef0d4c0fddb9920fcca3cd0fb71aff0fb606520fb28dd10f892d350f7ebd1c0f49d42c0f39231c0ef8e8890ee62eb20ed3b1560eccb7400ec193ad0eb7ad950e7567050e556da20e33c7b90e2146200e12dbfe0e0fc47f0dc001ce0da501c20d8f49690d8687440d797dc50d61dec90d5e96070cf9e6b40cd408630cd36db70c9149740c76b2fc0c0de3a70be867db0be6965e0b902c6d0b8a3da20b7b409d0b741ce40b2bb9260a909d730a5e03e80a583cd10a5197010a07784409fa4f0909d61b6709cf589909cd343409a9f761097f4255097bd7d109362df7090fc5e108d7f62e08d38c9608c0717608b7e6e008aaff1308770ba60849753608398e84
  | 6, 2 => 0x17204f20170926b716c0a53416bb136516890e5c167b58e816597d231658ec561654dca416451955163ee1681631d65b160be536160a58721603466915eeb8d615e9c52315a29c4115867d36157a5f101575dbb3155c002a153dc90f153d1f10152a424c14f40eed14e62f72149267e3148feb9a1461d1371441ee7914230f88141b932f141157d113fe5e0b13f2ead713d34fad13a100fa13a038321335cba91332ed62132809e312ef21be12a93527129f8a861277a8dc127163cf1263f20b12472bea122141ae11f6914211c94bab11ac3f7d119e4c6011692337111be18e10de114410d2258510a926ff1097db2c106c985b10592d601045e63b0ffb10dc
  | 6, 3 => 0x1fde28751fd3017d1fbbaa661f17b8491f166bd41f0910ea1eec24cd1edb90481ec054711e897fa91e8569621e737ab11e6611f61e5b980a1e3caac51e10b40d1dd8228d1d7550671d5fc2c71d0f04c81cf976941cf85d101cddde0a1cd9c0c21cd879361cd098531c660f9a1c6528f71bfdf2541bfa58ac1bdc203c1bdbe5de1bd3a4661ba1ee721b0ff15e1afcd8c41af4c5d51af2441f1ac0b2821aace10f1a022d8d19e0fc1619b22bfc1988c627197e5ef619725c201932068f192dc7d318e3578118701cef185ae1601856aa83184d71d41841966d183d5a6b182be3b617ecfb2817e1af3c17d7dd8917cf673617864f4117802805177d6125176776c3
  | 6, 4 => 0x277075c02760319a27305598272deaf126cbd1ac26c80b1626bcb7da268675d12684e663266f1ae825fe2e6a25f551be25ebf19e25c57df725b515bc25875905254f1b3024fc96af24b5e4072445ca24242cda7f2426b688241394c3240715bb23c226ef23b4798b23a8da942374b2842356c797233fa371232adf02230cac7422fa6cb222ed29aa22abcb442285a59f228381c5223f47da223769d32234f604220a3b1222057d7b21f71c9821f40ce021f27c2321e938f621d6d25821cf496121af336721a1424721511965214c4668214ade6f213fea012134fa5a212fa5512108263920de48f3209891c8208651112039fdd72019907e1ff951d11fe4f8cf
  | 6, 5 => 0x30b17a1b30865a173083e64c30770a88306fea7e30614872302977a02ff75b7e2fdf351d2f4793a92f0b82b12eee73662ee5b6912ee197fb2ece18e22eb2dd152eab36602ea97e682e9486eb2e3985da2e2b0c6b2df67fea2dd8a9f02d809b482d587d9e2d254c882ca7cc942c5e54df2c5066a92c05dd8b2bc5ffd62bae7fae2b9a07e52b86667e2b6e89b02b6dd4b42b5c24492b58ee472b4fd7bb2aaf4fd829e8541f29d149bf29cb842329c4b9f829baa9c4298caa25296131d3294b3d33293f63c529050fa028f8eef428f49ba228d82d2228ae58f3288899a12856b77d28412323283b6c7a27f11bcf27ded55727dbb08927bf8f0327b5f9b327a2b1ad
  | 6, 6 => 0x3a7cd14d3a2a2cb739ffe43b39f7395239ec9a3e39e8f93c39cee14239c149e839bddf0e39aa4f6c399e07e6399784c93980deed3932ec55392a0c8838d9e54038ab26443860a14c3852e55a3802995b37f9b7c137c96a2737a003a0379a7acf36fd17b836e7f2d936d19d7636d1397b364134b435f050a635e83c9e35216ebf34f7e55234d260d134bd92e334ad37db34a551ac3498cb273434fb90342d494f340c055d33e1110033a3c4eb33888b013387c5c43337b76b3334713132f9fb9d32d838b332d5053732ca1f9232b57656329818b0324cd03e3229d70232008a2931cf9c5931ad60fd31a95770317212b8315b795e3122695f30f78dce30b6381b
  | 6, 7 => 0x42d4bebe42cc56ad42c076c342b3a3fe42a5c7514293091942792c7f427645f2424b102241f44f3541b6d14d41826078417ae7e741777e7341204cd8411132824103154f40f7c75040bc6e1d40bb4bce40aae6e3406120de40599961405380cd4044b4b040410a5a402f62f53fefe8623feecaf53fda6fd23fb9c1a73f7802573f6614333f592e863f4e12a93f313b653f25fd303f12f6153edbfa8c3eb098023eb076c03e8136503e52bc7c3e51fe3b3e44ae2a3dcc21b53db1d30b3d7b1e3a3d3ab0e33d3209773ce03edd3cc117773c9fc9c03c2882643bcc4b8e3bbbd2c93b8640143b5f91763b5c06d43b1c0a203aefc9ab3ae98a1a3abd96653a8b73bd
  | 6, 8 => 0x4e875dd94e838fd64e7be19a4e4c2af34e3cf9254dfdded34dce1d9c4d9f88fe4d556cbf4d50a86e4d4c18424d2dbb9b4d1ff2134ce69ba94cc6026d4cc54df24ca413f14ca3c5b04bf92b064b4d31944b2378404af1f24d4ae3c8134acaa4184ac5524f4ac4bfe94a0e520d49b26d7249a48e5f496d2481494d6eaf490b6af748deb89248d8f3fd4837db56481e8639480017ee47a701874762397846f59c1b46e15ec046d70a1a46ce977246735fff4622d06e45f7fc1c45f1b85745d63c9845d34bee45be32a9458feefb4586fa0345701e224503f0ff44e3171544dbcc1c4497fc084485aedd4473e569446901dc43d5dff243d2291343cfd022439f6ebc
  | 6, 9 => 0x5a588bcc5a24d20759d2d77959d2805e59a7f53b58d7e68458bf059258b5dffd58aca21b58a3698a589dedd758878f925863a84d57e9f88a57b9591c5788842f5768ff62574cd6fe56f2394a568d12d75674131e561dcf6c55e20adb55b377c555582085554396ef551ff3b354fb75e554f6b5bf54d303ce54bd06da549d984f545f6119545aa7c9544d5c365444f889543154da5356978052e1023b52a60b67523afa0351e86b2d51c8cde05110303350fcb6f250f68d8750c083ea50ba41555097b9ad50692707505d737b50408497500ea8604faa861b4fa4fd2b4fa35e794fa1bfa64f7ae5254f5a6fd74f2fdf824f02fe524ecd1a174eb232304e8a104e
  | 6, 10 => 0x66364cb46624a083661766a56606f815656c7857656b5a936539ae46653036f86522e84b65183f5d64f83f6464e5450764dc587464b8667564b67aa56452eb0d644ea8336412729763c8213063a03fda63834aa4635e23ba62ff20d762f60e5762e9f4c462e093cb6299adbc628562b1623d605b621bfc5c6208800061da81d361cdfeb06196194f617a307c616ac2cf611700555f54b6495f16df6a5ef83f6a5ed1f9635e703ab65e610f9c5e177c725df3c6e45d97b4845d9762ef5d93b8d35d8cbd465d84db575d7ec6a05d2c13b25d03b9ec5c95a1805c9492b95c0700345be7cf885bb55b165b9d0d2a5af05dc15aad18295a85e4375a6d1b965a691a72
  | 6, 11 => 0x72ef6dca729c6145729461e87284e0c97268fc327224068e722046f471dcac8971a85ee6715012ae70d1a48b70c44dfb70827dc4706f878e70655185702e54de7020915d700ee5936ff442ca6fe87fb56f88cfa26ea6c4f46e97995f6e89a2ed6e4d8bd16de07b1d6db1357f6d7530a76d6785706d61194e6d0bd4a06ceb03c26c95aec06c8c203a6c8913746c5fe3526bd07f406baf4b8c6b9dc4316b92be086b31f2bd6a99a63b6a93c6b66a72144c69ddf4ba69904ec96977216969726554696e13d06960455e69374e3568e217c768b7645468b23d3c686f9e9f686ba12b67c8ca4667734ea967536ca36747e7be66e4cb6d66c490a266bf861a669d85b6
  | 6, 12 => 0x7f39b5777f34e98d7f16dd7e7ef826717e72f41a7e32fd247e2588eb7dd473c57d9e80da7d4ea7d87cc141e37c73c89f7c12f7dd7c0c9a337bf4e9087bcc9cb17bb3936c7bb2ac847bb0cfcd7bac1da57b63ddbb7b5b0bff7ab6d2f37a5c6cc67a32935a7a1c1f657a0ea62079ceb6ba796447717933afc2791b23897913c33578f94770789b203b789297da787fc8077868d6197830bf1a77d8de8477b3bd13772d50a876ef83af76d1129176c4582a764d3db57614227075a68b5f759a33fe7566191c74afda1674ab750f74763e1b746fb46d74391d8f7405092273e2a07373e28caa73e0b9c073dab3c97382772d73706ce4736c3eab7359bb70732580da
  | 6, 13 => 0x8d59a8068d2c30e48d2a1b628d0dd43f8ceac1a68ce1c6188c95ff338c95f86c8c1aebb88b9ab91c8b85933d8b34a47b8ae435ad8ae36bc98a87ae768a6072bd8a288e4089ea70d589b348c08989ed48890cd2e588d5906188a100688876af89882699dc88224c0987f4a24f8779fbe0875d8dfa8744cd6f8732e1e2870da61e86acf24a868e1944864aef5b85f66f1185c5dce785c249c085c23fdd8485fe98844d273d84458dc9842712f883e1371583dbe6fa83a276fb830677ff82efd65982e425b18287948b827af74282435b5282079cb081414c0580fc4ef980a425f4805659047ff33fb47fefa5537fb2fad97f98ffe87f8988f77f5540ab7f4f6d23
  | 6, 14 => 0x9f67cab99f64b6dd9ee079739ea129fa9e2954c09dccd3d09d1ecbc39cf3552c9ce633969c7f14889c52439a9c271a3e9bf243819b8547f69b5bb1f19af3624a9ac932c39aabf5ff9a9ec09c9a6c3ba799e91fd0999f84f8999dbf57998bcfd199494fbe98e615e3989e508f9885f7859847572a9827c32596cdfe8495f60c7595854fe295805ebf957846259522500395202a379507a68794e3ddaf942d0a4993b5172b93a4b7de937393fc930bfa3392e95f4392e7f8d192d58bf592d3079992b7f211922c12d49180cfe59158f7fe90bef595909d675b902d5b0c8fcbefb78f7d1bab8f6a16ab8f25f2388e953daa8dfc68998d92c9d78d8b1c0b8d86e2f1
  | 6, 15 => 0xb24db15bb1dbf2fcb1b39816b0fc1439b0c5fd7db0526245b03febd2b03b1c5fb03a9b5bb02ed5acaff2a2f1af57f5b7aee1dd87aecd83d4ae47307cacf41acfacd99b96ac614bdbac420587ac269518ac207a85ac0d8531ab99d814ab500cc3ab2c5829aaea46d0aa939139a9795cd5a93db95ba8d110fda835cc5ca7e64a35a77709d8a73e6d1da6660a9fa651bfe5a642d0e0a5c841a5a5c26085a5799aa2a5219aefa504e9e9a4c3d7bca4bc745ba49e947aa4897632a473adeca47192b6a41cad35a40a7036a409ce84a406231da3b6bc95a30610f2a2e8117fa1f079aba1ede7eea1c16b06a1745b98a172db3aa13e5fb6a065a190a02eab3c9fe6659d
  | 6, 16 => 0xc71117d1c6c09e77c67c5278c641102ac5ed7270c5e423bdc532989cc52120bcc5103db3c4e4357fc1c536dbc1558437c1438dfbc0eb8503c0baaddec0aff0c2c06eb141c00c1948bfdd877fbf7f5b24bf5e33cbbf5b0e8bbf47327dbf1a8222bd90a466bd15572dbd0e86c7bc7ab78bbbf07120bbdddb3ebb675567bb45f841bab698e1ba5bfb4eb9b0acb7b9983b6eb97fc8ffb9653685b8feb566b8be321eb8a84727b8638784b8467b77b821e9fab7f739c5b7edea51b7a25afdb788427ab69f5f66b6167561b5ca921fb53b688ab524d291b51cb200b46fbec1b45c0315b4576ebcb3fd7d39b34e062eb2f6302eb2aa4fc4b2a340f6b2a00218b286b549
  | 6, 17 => 0xec41d777ebed4b1aeaade8afe8824d15e836ca65e8182219e707d935e658d291e580f6c7e52f3fece4db98e8e44fd7f1e1909ee4e13359dae0b13948dea4ce9ede97a1d0dd7a17a8dcc9e4eedc6779cfdc63373adc00e03ddbe1a6e5db242495da814efcd8d74aa5d68745c6d637c657d5f2619cd55324bed5311848d45eaa52d43a869fd4051a80d39d315bd27a978ad1de03e0d13fd5eecfd29977cf86904acf6ae6fbce559610ce364cb6ce2f7354ce08878ecd478d97cd3115a0ccd97be5ccb78401ccb4ea86cc68b3bfcbb7b2e1cbaa1b69cad7f953cab7d73dca506c65ca065131c9b541c4c9a27740c816b9b0c7e964b0c79e5043c792b439c7854e55
  | 6, 18 => 0xff58a125fbfc1191fad3ffe0f805289ff7d668baf36cf8a8f34a8bbaf3498f0ef31218a6f28cf32dee12c54dedf4acaeed36436aed29d796ec532b31
  | 7, 0 => 0x3f28e3f03e0152903ddb4b703d42f3f03b9fe3d03ad58cf03acc1d503793d11036321e00342ee7a033f710c0335143e0306fda90303e9c302fbbdeb02f5fddb02d9ded002d7e51b02d3625402c57eb202b6e61802a7bb8302a2564e029758200265ec620259961902463e47023e56a50229321f02210919021dfac80218325002137a50020a3495020343d901eb76ea01e806dd01c0cf2f01be086c01b3c5c501a92f7201a61b81019f51af018e690b018511c7017d5a3801766d810166af5f014ed352012d94cb0122554d01189fc60118105d00fb7f9100f8abef00f5391200ef500600bcc88900b56325002f48270020f43c001c45a1001611440010041b
  | 7, 1 => 0x7a1618d07a0920907983db6078cc032078c515207852a5a07595e5807540f08074e4c28073e6337073325e006ffc3e206dd0edc06d133fa06b6b95906b4747606a8a87706a5dad806993a6b068d4b130685ff1b0682030e0672c3e806487f4b0644efc80630021d0611eb7305f6b71805eae67805eac08505e4af2405e0f05005e09f5605b8ad5a05b78e4a05b329cf05ab6a77059bca5b058c7df80589b8530583d11105640497055450540544cdf605351869052fb64a0527ddff04fa6d9d04dbe27c04dab32c04d064d104a7f06d0499b2c104780123046cf47e0465eb2c0451cc9a0441dcb70438fa7d0436b17104214273041cbc310405c0820402104d
  | 7, 2 => 0xaccf95f0ac78f9b0abbeaee0a9cd3050a8ec6ec0a6f545e0a6d344b0a61674a0a5db90d0a51d1c70a49c2db0a43775b0a2d480b0a2632930a200d4a0a17f4570a0778440a01adfb09f7460b09d69a7109d41c9d09ca1cde09bde8e109aa058b09a0df1a0993718c098a34cd097b206e097a53e00971ca1b09691cef09684ec409646595095537f9094ba77a094b9571094b711c094a91aa093db6800931d26309313f1d0918ed40090b2c30090422d808fbb0f208dc447b08d38c9608cb9ce108bd92c008a584ed089aa0f8088ec9d50883b66b087d4564082b9e3d08147536080df7c007f9c36c07f8a01807e60fd707e5086e07e435f007c8d1c207b67af8
  | 7, 3 => 0xeabbbcd0e9fe6920e86711a0e7b5b730e62c7b30e5d667f0e5b61820e4dee2b0e481d260e4468b30e41de8b0e31e14a0e1170b10e0b84730dfa82c30defab390def61370dde4b6f0db9ad4e0db6ae630db3a33c0db338d30d8687440d6a41550d4b6ee40d4180e80d359d660d31a8270d2168a50d1077030d0fc52b0d0593ff0ce117920cd3e9650cbb9b490cb2e1170cac17b70c9f1b370c9328990c8fcf4b0c7f8aac0c7d955a0c4eb6810c2d1daa0c1f09b30c11c00d0c0600430bfacb4f0bd00f4f0bab8a350b902c6d0b8bbf6b0b7770420b66943c0b5d6d290b56d81a0b53118e0b49b0210b2d9dd90b2837460b24a2690b2284d00b0d46330af1588d
  | 7, 4 => 0x12848f60127d3d8e12660b0d125667471238304e123727b5122bc8a91229b72712235b8f1221d83c1218d9d31205328f11f546a611e861ff11c9fc59119a20571194d57e1168de38115a8b5e1158fb6a1158bc8d11514c7711428062114241d51105561310f945ef10f5763010ee709e10e737ec10d2258510d0ce6c10c9a57610c3b4c610ac20cd10873aff107e292e106e2b61106c5f9a1056c74b0ffd599a0ff482f60fe704c20fd8b3870fd4c59b0fb19ba80fb172a50fa701a80f9da3060f8fbf640f892d350f88b3880f7d0cdf0f4d50c40f4801f60f44efe30f39231c0f342ea80ef2837c0eedf3a90ee725f10ee047db0edabba70ed4b88e0eb3ce75
  | 7, 5 => 0x15d2977115c20c2115befc2915b8d2ee15b2a53715b0119015aaf6f5159e41e5159c89ed159b56a6159b4cde159301331585bdc91585b98815613a26155737d01553bcd115522f70154ef378151d51991511f02a14e6f9fa14dd730214c25be714c1c47914b7c4bd14b11a8914a46d62147be17a147387c8146dd678146b8672146907d914445611142e49d6141a49b21419704e140984d713f695b113eef65413ec0a3313e34d8013c54b9e13b13c8e13ad7a4213ab2e5f139f5f97139e8f96135185f9134a1b2e1345c7c513315a4f132809e3131b184413181fe312e4a74a12e220cf12dd98a112dd913812b6212112a15cce129b1125128e86e2128628ed
  | 7, 6 => 0x19d6e25419c79f4419bfab7f19ba77fe19b2ab3b19b15e681983ef5b198257a31981400219728323196926bf1968ee0f19570811194d07b41944a5f3192f3fd6191c88071915a6ab18f5929718f4153718bc18ae18baa09918b98c20189246be18828941187627b3184e84e3184d71d41843d43e18437671183e413118287b19181b6ec817ebe64817e0543f17dd0a3d17d900ce17c2485d17bd685317a485a0178028051779933a1702826616f8c3a616f1fadc16e4b30816a7a1ad16a13f01169fa60f169ad4dc169411ed1682538b167ebc1d167b58e8166975831658ec561656f99b1635ced6163374cb162a3649160e528215f6076a15ef008615ead3ea
  | 7, 7 => 0x1d7fe65b1d7722761d7550671d1a31a91d0f04c81d0d8e921d05f3ec1cfddd5e1cf1298c1cc9b3b41cb356241ca711891c9385c61c91f0b51c8277381c7962b61c62757c1c54452b1c322ba51c166f5f1c0377111c02e4e51bdc203c1bdb1f341bb8628c1bb5a1481b9b06e31b8240731b78160c1b77905d1b23c71b1b1b19511b0cee2b1b04528d1af0de741adb9ef91ad576b71ac7ece01ac426e21aa0a2381a9b0e7a1a939d131a8dde0a1a8db47d1a8bc8ff1a812e9f1a7cb64b1a6b10fc1a583b2f1a57e9971a528cec1a28899f1a23412a1a1c165b1a0a201f1a09085a1a0878831a04f12c1a0397ba19f944a419ed676819e6935f19e4b47719d9d273
  | 7, 8 => 0x2171d8012164fee021638c9c2161cccc213fea012132c46a212bd532212934402125b1672118d8ca210940e42102b3f420fb4f1320e5768320da045020cb0c8a20bd10b420b6d82820b45b682070a600206d00e320583cea2056771b20512ac5204cfb9c2039fdd7202d9691202b40b22011cf641ffcb5301ff253b41fcef5c61fce16b31fc1b3651fbbaa661fa4671a1f8803311f7a48501f4d462b1f3c87371f25c4b81f09d1041efc58d31ebc9cbe1eb180c41ea65d111e9a33da1e99e7201e85d81f1e8569621e82e74f1e69adb71e56cbc31e2098c81e0c97d61e0058df1df400891df055e11de5ae731de527be1dd17f9f1dc7c5df1dbf2e791daa8895
  | 7, 9 => 0x26099ed52608ac4425fb5ca025f197ff25c92d8825c5d19325c57f8825c57df725a22a7f259918d02597e269257d279f2572009525271dcb25029ba324f897d824cde72424b28a9424a4de9024946f0f24877c362485e17f2465f4e224600366245dbecd2457de7a242a74e02422aaa3241a19e723f4b53323e95a4623a8da942399309c2379a87f2363757d235f781b2358f6eb2305e8be22f2b39022f2103122eebb1f22e8d12422cfb36122c9c1cc22c0922a22b0f35f22afc1f522abcb442284b33322804cc52254b62c225227cd223fc74c223769d32232fccd2222d26421f0ebfc21da3c2021d64afc21d2836121cf496121cdfa6821c06e8b2185dc37
  | 7, 10 => 0x2a5af2ea2a335b0a2a1fbbbc2a18d0022a14a16929ecb9ad29ebfa5729e3d32f29e09a2c29c4b9f829bfe79b2991e5b1297019d629688374292e66d9292d555f292cb8d4290449ee28e13c0c28d62a6228d0b9a828c5433128c3c87b28c3a7c328b7dffc28a5bcb4289b7f9328997e9b28992b9b2885da4d28708577286f8452286eb3dd28508030283f1c4d282ec36b282e0aca2817f98f2808d69927a4a849279e4730279df268279dd74927872db927759b6a2761c81c273c4f3c2730f4cd2726dd4726ffdd6726f8f64c26f6ce6726e2a90726e2372a26d06c1026bcb7da26bbad5026bb68d42697a0062688f48d2663c3e126290669262615ab26144d36
  | 7, 11 => 0x2e80ed852e7580902e7449d82e65c3952e4f101d2e46958b2e28a2bd2e1d68462e1add622e176a562e11824d2e0e95bc2dfd8d012dca65fb2dc6d7902dba570b2db8ca292dab107d2d6782ad2d64b4aa2d189d522d15dbf32d1399f12d0065ab2cfda1512cf45da32ceec5e32ceadb072cd48a3e2cc710002cba5f7d2cb128462ca863242ca651be2c9d909e2c9a6ef02c87d0ef2c4b8fd22c35d6762c1be5ab2c0d41422c05dd8b2b56f6542b55b7142b5379482b3e9fc02b351a482b32ee6b2b32a9b92b3290202aff1c0f2ada82fe2ad2a9b42ad00c512aca669f2abf74ef2ab0e0152aaf4fd82a9ff2af2a9ac7da2a88612a2a8854e22a7f6c962a71ab6e
  | 7, 12 => 0x32d838b332c68dc532c2068732adc48a32ac8e8132a7011732a1551e329dd29332887c6f3247800a3201c6ee31ef11e031eb022d31da1a7e31ceea5331bfd6e131bdaf9d31b30d7c31956a45318eb2df318ad8e1316e3c87315708a1314f8557312ec51630fab30230ec4ec230da716d30d17f8130b17a1b30a941483092a0e2308f3f3f3074800e306bc8b9306461c73062345c304e44793044b910302a0ae3300ddcac2fff28ab2fe666d42fcb51632faa7f832fa0d4092f9ebac62f98a1c82f7e31ac2f7b6cba2f76da822f4cd03b2f4002022f33f4072f2d333f2f14219e2ef94f442ef590472ef501342ee197fb2ee11b4d2ea3657f2ea07b222e827016
  | 7, 13 => 0x36aded363664e72b3661bf25366071743648c2b736276dd1362670f83600263635e7bfcb35db239335c4726635bdc14735ac22d835907712358f846f35895b043578c84e3576bc2135747c403565de743564cd08355a85df3545db6c353ffe89353f367835389f973509393735017f8434fea1b034f6108234d1c21a34d143a234c3851934bd92e334b3dda734aeaf24348ee9a3348e20d4348778123465f32b344e166f343baa9e341c5d5033c385f433c1281c33c0d8fd33addc96338c9ad233888b013387c5c43382e6dd337098c033536a9733513a60334d54c03342c8b8333020a9332b6cf033249109331102a833102a5c3309ff4533036e7132dfd22e
  | 7, 14 => 0x3a9deb413a9cdd1a3a8e31643a8927f03a87e35f3a75749a3a5731083a48df3c3a46f6ad3a39bf7f3a1a9e383a12271c39ffe43b39f7320a39f2dbb639e8f93c39b6ba4e39ad638a39ac62e4399126103977cb6c39737e13395f96ae3946c7173928b26a3924d043391f6c3e38f9c94538e99df938cc1da338b917d7389b16443893beba388010063872f208385be21d385b0c5b3849e4bb384577a0382d8f77381a4704380f69e33805db1037f131a537e65f7c37e2065137e0382c37d7a33a37c08b4037ad3d8f379128ba378ac5323781b79037808de0375c328c37460a9037230ebd371fff31371be0213705812c36f914db36f03f6536d40a5d36d1397b
  | 7, 15 => 0x3e2a98cc3e24e9a83e2424c43e19f81b3e1439d73e098a5f3e0301fa3de6cc3b3dced0b63dc8296e3da22b0c3d99f5103d99a0973d8096923d7b3eea3d7b1e3a3d6f2a1f3d6b71c53d5db2783d4d45463d43831d3d3209773d2434913d1fd1763d084ce73d051bed3cf2ea2c3ceaa2313ce794db3cdd86b93cd921923cd54ec73ccde6b33cc314d03cc208833cbfeb893cb7623b3ca51e343ca233863c7eb0e93c4b2c0a3c2865463c1fe1e43c0964e83c0771773bed95723be89f973ba453603b901f663b8c25f93b7cf6613b769f903b62a3043b5e2a783b5254473b4067bb3b27d3a13b1c0a203b0bddbf3aca73853ac40a993ac13bbd3ab24f0e3aa265f2
  | 7, 16 => 0x42a5c751429bb67042856e2f4224a1e64208476141f44f3541eec1fc41df900c41da85e541d3439141c3487d41be98b94197cdb14184918f4183d824417c5d4241777e73417604ab4173da3e4171117d415b109441588a4441513a64414e706240fdf0b840fd5c8940e6327b40d7902040d7019140bd4a3540ba3bb340b04b79408d53e240587af640557fc2405380cd402f62f5402dd2d03ff9d5ab3fe11e263fc6f07c3f8bd5363f81ca303f73c4e33f68c2f93f5b35893f4fbd0e3f4bef103f32ca7c3f313b653f1911403f12e7d53ef1fe203eecfcd43ee60e733ed146d53eceed7a3e8c6d673e682fc53e4888b93e4191e33e4085f23e3a6ae73e354ada
  | 7, 17 => 0x47124188470ecdb2470552fe4702e8f446f4d90646d9577146cfadf846c78d0646b09930469151e1465ec409465969df46588d094649a93e463f6b22462ee210461fe423461df00c45f4fb8345ee09e845e745f345e42abb45e428f445d5b36a45d1eda145af514245a4980845761e3b45701e224561370c4559b20f4541e84845361a9f452bb7f644efaef644eecb5944e281d044c7b74d44aae86244a4cfb4448b58424488eff6446609b64458f2cf444f361344333198442c5ec643f9671443f41d3943ce667f43a00a7f437f917b43662798435ff13d434d0023433b59b6432efcf84328f2a34313a39c4301e80f42fd434042fc4e1d42f438a742a809fe
  | 7, 18 => 0x4c8b8f134c7de44c4c50a0f34c3d8b974c1de4d44c1021324bdfca894bd380b74b9779ef4b6fa6144b550f714b4480574b36c4a04b2460544afcfe734acf5bef4acd49174acc8af24ac781234aaeca474a6281b74a4cd7ba4a22dbc94a2198354a09a24d49f1948249ed531c49b1cb3f49b03c2b497e8ab7496f5b4949693c0a495a2b5d49486086492a2f2d4926880b490997204902b95548dd5c0848dba13248c10a3548a98b8848a30f48489cb01848711f7b4869a69c4860e578485e935b4859eb604843e7c5483be7674804f0f947e5621747c2ddf347c0936847b5fc0247a379854798a982479295b9478cd288478a6e5d47730c86475aa13c474faf68
  | 7, 19 => 0x51529dc45148472e514047fd512fe88d510364c851004d2d50f73d0950ebe3bd50d022c950c1a5e050b00b3f50af34d5509cfade506927075047705c5046459e502599395013ea85500f9d4c500ea860500d7a314ff319104fb801f14f85907a4f47ef4c4f25ad804f2308104f1c75a54f0a1a614f0819274f06e9054edbdb8e4ed591294ed160d14ecd1a174ebb8e4e4ead11134e83672f4e47f1844e40162e4e3c11704e38bd404e31041e4df9f4364df19fb44df00e084defa2b84dbb014a4daa25224d816bcf4d737d174d6207e44d5415874d3751584d20604a4d1a8c1c4d194e6b4d121f5c4cfa2ad14ceeefb94ced57874cd3f7294ca9aba14c9ad3b3
  | 7, 20 => 0x56cabbf056abf8c1565a3d775655edde5638135156337c845618a06b560409b255fd98a955e7a0d655e3586255d916225582580355733494556da6c75543a067553f4f795529dc49550f9dbf54f6b5bf54bb755d54bb116254a4efa754920a80548235c25469c3a65466d4b0545e03ba545424d354214e0b540efd8e53f6003c53e05ed253d4eb0953aba0db539e2506537f76e6535d66b7535619125344c02b53272c7c5321ec1752e1023b52d5d4c552bc8da352b8d9aa52b8179652996d67528b5c3a5285c98d528577355270f6e45270ec6c526f455b52652dd5521c231652131f6c520a8f8352083abf51fb152a51e277a651e1ba9751cea8ce51646639
  | 7, 21 => 0x5b2eea535b1b4a615b10def85b0dbc325b04eb6c5af814a75af068295aedf30a5aeb2e685accf53e5a910ab55a85e4375a64b4d15a5fdbb45a4238f35a3cffa55a2cc3f45a24f22f5a1ff0525a1e7dcd5a046b2659f313b859d2d779599470e7598f6cca59716586595bb8d4594533395922ec46591712135914aa6958ec85ee58e7d52758e5b5ac58d7e68458d6963f58d35d3458c7437a58b5a95e58a7d39958a7c81058a76e4c58a40ae15867afd65867512558543af7585097905813abce57db40a857d2034457c41e7d578e7901577f4572574a3c0757378c3857213a14571999785702d8b156fb2fd856f39b5c56ed834756ed1c7b56d8587356cd3b85
  | 7, 22 => 0x611c84f460e5b79460df033c60dd91ac60dd8b7660d6c19560d3573560cfe67b60a42f02607f8486607ce25b602bde886015d01a6006ceba5fef18d95fe54eea5fdec53c5fcd3a315fae7b465faa2c4f5fa1c3e15f8feac15f734c1e5f6c6cfc5f4dc09b5f4c913f5f30f9f45f0b51575f084a655ef7581a5ed1d7c75ed0c0195ebfc50c5ebaaa545ea4404d5e531b045e4e7aea5e2e8c975e2b0c335e214a9c5e0ae56f5dfd04b75df3c6e45db7a25f5d8fa1b45d6dc8875d2b433d5d186c365d0c7e285d03b9ec5cff8ca15cfb70be5cf0a9455cbf0a655c8727fb5c8048ac5c2c90b25bef74535bd2e1685bcd8fcd5bc4aaa55b799ad45b6d297d5b3254e5
  | 7, 23 => 0x676cef0a6742a7d3672c0964672552056722c01367108e5266e46e6666d9ff5766c490a266c18c7966ae51336684cbfb667cc29c66759eef665c40e9664a2e4d66484c306643ec19664278a86640f86d6624a0836603f64965fdfdb165f1537665e5a9e965c078d8658fd573658d8575658410e7656b230a655e0be1655258d664f83f6464dc587464d9641d64ca23b364b7656c649f79ed64993ea46483cd40645d37e664499c76643c9fe56438425e6430b85d63ff7f4763d8096f63d45e74639d7a816354dce7633cbe4b6336422f632afeaa632a33a462ddcc1362d8cb5d628be68f62626a1b62415fa361bfce0461b3740a61b0ce8d616d20b0615159d7
  | 7, 24 => 0x6b3017626b2864856b21f2666b0c64cf6afd64966afb3f026ae8dddb6ad963c86ad8fe906ad542766accd4e26ac4e77d6ac103f16ab0f7fc6aa9d6126aa92e6d6a94442f6a876f156a75398c6a5db3226a4b76f66a40fc8c6a288a666a2102706a08220869f45ddb69da458569b7dbab699d81266998b7a969904ec9698f8f776986998d6985d502697e6e45696dcfbc695abbd06954d60169506ea26940c098691e0169690b0d396908484768ff83c268f8c50e68f40b1c68e1164068ddca6368c3f13e68a3fc9b689777d8688b9111688509b66874221a686021f6684fbf596821e50d67d19928679b211f677efbbb67796d5c6772202d67712c07676e5419
  | 7, 25 => 0x706fd9447050cc06704b1802704a6590703d59577032d0ab6ff442ca6fec830e6fe06a1c6fdc58a56fd024f66fc727d96fc2e2136fac034d6fab47cf6f6d0f5f6f508a4a6f36b6b86f2eb18f6f1f7e7a6f172c546ef0f18c6ee594e96ed2a6bb6eb17b956e9604b16e69c7466e69341b6e550da16e3433cd6e25ed676dbdca856da5f5c16d87aff76d72199c6d71deff6d60d6bf6d5d19f86d2479296d1b550a6d0d50876cfa59176ce729ed6c92c9926c5e9d666c5367486c4a4ff06c4819aa6c3d6c836c1cce2b6bf88c416bee9c076bcc8d236bc2830b6bb6e4266bad69396ba0ff156b8144326b7e56f36b6f4ef26b5f9afb6b58ddda6b45dd4c6b3804a9
  | 7, 26 => 0x76113b67760b27767607a4ff7603a2dd76010ff075a337077590c5d17579e848755f4484755e16317547f2db7500485474ee7fdf74e27ce574cc570674ab750f7489853674730a657471bfb5743a72b174381a6273e7dc1673e4978d73d2f70573d1733373ccaf6873b7125c739f2b3973722950736c3eab734c9f76732cb951731d845a72dc8f7572d87a3472c6c33e72bc21e472b857c072a62222729b2e077255cf7c7254582d722f62307216aeb771ebea7c71e3eefb71cce63971a152de715f6ccd715adeae71541dde7152b6dd714c545b71155ac47104ef8d70f7e40370e8ab9670e541f070ddc82b70db175f70cf873f7096dd277084376f707543f1
  | 7, 27 => 0x7e37c5be7e2fc5837e04ecbd7de629e77dc0d44a7da27d9b7d87c3987d347ede7cb3b30f7c3a52057c34289a7bdb22907bac4d1a7ba844317b725d687b50240a7b3759e07b3164647b1a20cb7acca4a27acc1eb87ac9b1e87abc8b8c7aba2e2f7a6b9abe7a32e6c47a2c5ad279fc07f679c81d30799febcd7988b4ed798382f1797b37ee79716f927922799578f9477078f708f978ec302a78ebe05e78e3fc5478dc19207858dcaa7856f37d784d1d88782b90ed7806e96477f91bf477dfd53c77cfa30e77cbd1827791cd227752f08077500965774bfb86772d50a8772ab2d976d0c1e376acad03768b955476883f0f766a83c4764d3db57628d29f761777c4
  | 7, 28 => 0x85646c2b8562cae285475d758521cc8f84f3169584e9995984d2c17584cdc56e848eec4d8467946f8453f5e78444c2a684366cf7842aef148428a1a9841ff6a483f6625883b31a7d83659e1d8315c73283114e2f8302b3d682ca2daa82ca0a1582975b25828ac9e3828a46f3826c8033824ebd76821c9d5a8200dc4781eb355181cc6ff281573a698147aab0813129d180f4170380c547388077f719800315897fefa5537fda735e7fd996ed7fca39d47f89bf0c7f8349fe7f6971e87f4a638f7f348d087f2d59fd7f295a5c7f2619507f1dbf9e7ef7c8007eee8de77eeda02d7eed37017ede64a67eb870de7eb5102b7ea0a7df7e9e811e7e7062897e518dcc
  | 7, 29 => 0x8bf16b828be58ad68bdc7e198bd6858c8bb9cc5e8ba432de8b9167418b793b1c8b792e568b6a2f168b69ff958b67488a8b51c3df8b4b26058b3b80918b0551fa8af2be0a8aeaa6c08abc62618a9d0fa989dd480289dcda8889bf680789ac64208945ac3a891c294589148cd388ef6b0288d9841188d4431e88b334a088a97277888b0dc68869664f88505af7882cd8b48826a0348812e91f87a82a1f87886c4b878389bf877e346f873c288b8738119c872633628724adb5871d0e9a86ac5f4f86819cfc8669f43a865fd91e862ef221860fc652860c2be685fd416685db428985c3ca7585ae8a6385a4cbd185a3bc0f859d96c685940efa85839d3f857f3777
  | 7, 30 => 0x938d5b479353153f9340ec7092ddd80692bb60959295b592929280409281b4d39270e190923924e7922628d291ecb7d991dab36f91b813ea91b629f491b5b16291a6708a9195095291869cbe916040ff915985fb9119575791004ca190f2ef96909d675b9094369190880b659073fab8902d5b0c902116718ff96af68ff6a4168fdfe3ad8f946e5c8f8b65ae8f8a7e228f81b9038f6f7fe28f6eb9328f1cf8068ef1cae28ed6728c8ecbd7548ec451bd8e7da6948e68f6f78e46ca478e3d634f8e032ec18dff31bb8dfd2ab28dc02d048db99b488d9ebf6c8d8425078d3bd3218d2c30e48d227ba88d0967238cfc5fa38cd297818c94a7298c8473f68c7cbb37
  | 7, 31 => 0x9bd4a9df9ba8ca2e9b67b39d9b4c7f429b4a7a419ae8c2cb9ad9e68b9abdc1009abae1599aa960819a66c7f69a5e5fd59a399e549a158b9b99e91fd09977410b9929f731991a12f1990ffb6b990e95b298f75e4d98f5fe4c98c6cc959897bb259874b75a9811ba83981060a697fc608297cd224897aa230d9791bdef977f6249977cddc19773f4429765e29c9754ba51971c53999709d55196f519d9969c8921967edfc8966e67f0964b013c96134b2695dce18f95c3b198957c05e6956b848a95546bd095259173951f6917951eb3b894ffe11f94f20c5594ad781794acc95294669d5294574e72944bfb4e941f7fc49413414f9412f02093da0a2093a98caf
  | 7, 32 => 0xa4234630a3f6f2dea3f3bc78a3b74bbea3ac4ce7a375a935a35de210a333f748a30914bca304b735a2906beaa2785d63a263db6ca241a4fda219d787a1e7ef97a1e53f60a1b60c82a1745b98a16e18cba158b275a14f5298a14a8c27a13bd84ba12a82bba1146739a0f982e0a0e3d99da0ca5129a09c7f18a08f5b06a07a6a93a06a0ba9a05bb1f0a010042b9fc594ba9fa3366c9f95246c9f8844ec9f6f4fdb9f643e339f31eb719f2debc79f210c3d9eab00239e99574a9e8fb9389e3bb3879e36b0469e2954c09dccd3d09dabcbb79da25e409d57fc609d1ecbc39cf729b79cee05e09ca6e41b9ca61f269c9c72169c6395789c26fc249bf4bec59bd8f2ff
  | 7, 33 => 0xaab955c8aaadf602aa939139aa6547cdaa4f8b80aa4544bbaa452991aa0163e3a9f9f4e4a9f47719a9907e58a98165a6a967bb29a93f9e2aa8d53a84a8bd2881a894d850a86f31f2a86ea390a843d86da84315e6a8417749a837e8f9a82101fba7eaf4a4a7db6d6fa7ca4bdba7bcea0ea79c234da76cd643a76a235fa75d1072a754e387a7540288a74efc98a73eccc8a73369e3a71f544ba71daad5a7153f15a70aed3fa6ff0d79a6f93ceba6ea9da8a6bea662a69a1caaa697cd48a693d7cea672bf8ba63f4fafa636e1dca632cacda612076ea5ecf5e0a5dbc247a5c26085a5a720b7a59d7b87a596fabaa4bc745ba4ae868da497a2f7a451de7ea427599b
  | 7, 34 => 0xb7dd9f80b7bed18eb7aa7e56b6eef75ab6bcea04b6ba5908b6837379b646b5eab63e8ff7b5e0fc76b5ca4c10b5a97b27b58b1f69b579183ab540c9c0b53b688ab533f09fb5227ed9b4d9ef3db4abb72fb436000bb40748eeb3c24a54b3954d11b3562109b3156a73b3129c5ab29c2d66b23ccd8fb1d56b86b1838f47b176d427b1200722b11b3480b0e9a2f8b0c810ccb0c4a235b0917dc9b03b1c5fafec201eafe6968bafdef203afd5efccafcbe12caf2022c0aea90596ae8466bdadf95653adb1d04aad5e09e2ad4fc582ad13ee5aacf6a118ace7c7faac8550d0ac64d779ac584a90ac08012baba7945fab91e6f0ab7b52adab738d99ab5fb83fab3644be
  | 7, 35 => 0xc4085248c3d045c4c3a4d847c3827a75c353aa7fc3101f35c301791cc1fb6626c1ce592cc1c536dbc18ac36bc1637e35c1499ed7c13c40bac0b58cbbc0ae4188c0ad9bb0c0a94172c08bbe84c0464f78c026c9e4c00f909ebfa61ebbbf654938bf1f539ebf1a8222bef99761be695d85be390894be381453be196fedbdd673c9bdc47c07bd7d1a02bd3b54e6bd2dda18bd197d31bd16353ebd15572dbce5a140bbfcd59abbf07120bbe6e79bbbdddb3ebbaec883bb067030bab76194ba506113ba4acefcba3e134fba2b822dba11faf3ba0a4a0bb9e5b3fab9c6ad7bb99fd817b9653685b94d0b18b8e55231b8b56134b8409481b839de42b802dc33b7fafb32
  | 7, 36 => 0xd1a0f434d175aa0ed15fd15ad10ba971d0eb3043d062548ed036f19ecfed907acfd29977cf5420d8cf43767acf0b2d9ecf06334fce924676ce449887ce16f6e3ce07748ecdefb0f9cde66427cdc8ba32cd9463dccd0b9721ccffafb3ccf7e195cce560cacc94ffa7cc224b71cc06253ecbbcb7cecb914436caf5ba38ca867fc3ca7f4c12ca546425ca2828fbc9e8e892c9795635c8bad4eec85561cec7f170b4c7eb7b10c7c57366c7b9162ac77e063ac76e594cc761eda6c740ca57c7118b50c6c18d2cc6b20031c69c512dc690441dc677c7a3c62abf24c629c73fc618b608c5ca4838c5b84604c5a7e8ddc57fd30dc53eb494c49270edc478693dc46d232d
  | 7, 37 => 0xe445238de4304a05e414a759e40862a6e3a1f31de3031480e2dcb27ae27552aee26d9beee2145968e1df1b87dffb16f0df73846edf502301df138139de498400dd8d0e29dd06e3d7dcc9e4eedc508e93dbe1a6e5dba90328db4ac3addb27b5cbdae3d806dab6ff36da50817dda4f6143da067d68d9c9159dd99b48e8d97cde91d95bb36bd8bc4c27d8ac13ecd854e6dad7f17e9ad7a32b09d769f1afd71460e3d6e7a459d6e2b88bd6d98d7ed698d3ddd64732f5d603585ed5cf0959d5a17583d59f3e98d51b0240d4f26931d4e7b833d44455f0d43a869fd4138bfad3f580b8d3a2fce4d37f5ec2d33a7929d30c0f25d22df939d21dd0abd210ee89d1c7e360
  | 7, 38 => 0xfe971ab2fd93ab53fd3824dafc30d494fbce720afbcb785cfab042fefa56b6befa4e962df943fd5ff7d668baf7a84e94f5424769f5118c29f4e61d0ef3f82decf3a1f4fef3498f0ef16ad3a3f071128bf04f03a7efd46819efb5a3deef57b8faeede5f57ee30e0bdee2ae944ee12c54dedc3c90ced36436aec58a0dbec1a7a9bebed4b1aebe30bfdeb44c916eb406b8feb124f7feb09237feadc87a5ead54e4eeac36ef1eabfde29eaac3b0bea9517a3e9a59219e9a376e3e93b0ce9e8a04ee5e86cf0ede836ca65e80761dfe7bd6f55e7baf5ffe75cc097e71e5c90e6c57e21e6ac0150e6a00801e67043e3e5f2c308e5c458a1e53c0e7ae4db98e8e4a07e89
  | 8, 0 => 0x18ed5c08186b8f5c1867ad14180f157b18097fbf17c2485d17a485a01773f91516ff67ae168319a4167ebc1d161ad83315303b88147be17a14755aa7147387c8131d3b5412d88d1712b53745129b1125122bc8a911afac1a117fcfcb1101c9f5109989db0f88aeee0f52f7e70ed133ec0eb2ba8a0e532e160db3a33c0d2e3d660cd29d6b0cc838990c9500f20c5bdf350b8daa5b0b203b970b15b6280ae68dfb09efeca509c8d28f092808eb08cb2a3508719fb807852a5a076d9aca06c8af8106940e5505a02dba04e56c620426a5410402104d03e572760346c6ec0327c54502c7e1c6019bcd0d0193adbd01737d880132a60a0122554d011dc737009cec3f
  | 8, 1 => 0x2d6782ad2cbbaac62b7a0cc62b384c952a9cb8fe2a5066c5293de185292e66d9292c0d97280d857f27d93e00276f815f26b609292639e61125e008592563fe1925029ba3250036df24c4815c24923197248349f2244d7067241a19e7240356ad23d4986c23bebf2123937e852358f6eb2232fccd2222d26421da3c2021b44742214b2741212bd532204508b51feb40ca1feab86f1fbe639e1f96edc61ed943511eaec2be1e21c84f1e08fcca1dbf2e791da3c2791da0f8bb1d43fbd41d3ebfa81d22f2e51c91f0b51c8d2d2f1b96e8611b36540e1ad3e37a1a6beff41a3039c41a28899f19e4b47719959b0d1983ef5b196939d219570811194eea6e19179537
  | 8, 2 => 0x49c137dd4937a4af490e14d7482cc71147e5621747aec13b479295b946d9577146ce9687465f78f8465969df45d1eda145c57163458b61604541e848452bb7f644efaef644ea48904433319843ee7c4343cc4196438a0115436b49e5434d744141cd32dd41a234a640fd5c893f9ad3953f1911403e0da1cd3e0800243da3a9703d0bb5b13d084ce73c05e1c63b9517d93a97ffb839c95bf039559c2f392a12193889bf7237a8b67b37a1d1e4375c328c368f6cac35e8537e35db23933578c84e352b3a5933e83ed833833edf33740dd133513a6032db8bcc32c96d1e327c9e7a313507a63116eaad30c2219f30a6803d3069bd2d300d39e92dbb214e2d7c3bfb
  | 8, 3 => 0x63716914630363cc62615f4b621b7fc561fe340661b0ce8d61677585611f665760bf4dc960a42f026091d258604bbc7e5ff63ef25f6ce3e65e4f53365e4e7aea5dfdbd4f5c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b7badac5ab5abb15a4482815a24f22f595bb8d4572b3dcc567057c4564cc3ef562852a0560409b255e7a0d655b00d5b5516b86d5514da2a54bb11625400b90d538ed0be532b31af5310cae852e2f8d7526f455b52652dd552377d0751f0701b51bfab7251bbbb7551a2f1b551529dc45111b38450a840dd506e3a1a505960924fed6a864f01e97c4ef5be6c4e31041e4dcff4e94be20cd84b8b4c2a4b550f714b43cfa04a1cb69d
  | 8, 4 => 0x8d8425078ca877188c90870c8b659dc48ae474e188c3fb85881c49d687263362861b4d8585a3bc0f85823cea855c72848513d73f84d2c175842625b583974926836cb1a6836a9b7e831991368302b3d681a2fbbd816c4ed8814773118129707a80d29a3980067e947fbb0c1d7dcefbd27b9abeb87b84bff87af98ef17937382478d7caf178a935797858dcaa76cf8eee7673e45e7651891875b7bbb075910ad37547f2db751d0c7d749a204b7414985b733d135672675a3b71cfa26f6fef2b266f9675c96f1f7e7a6ebd78496d42739e6d16df326bf88c416bee9c076b58cb236986998d69415288690b8184688b91116640f86d655be55d6430b85d63e033f7
  | 8, 5 => 0xb96ac126b9046fc8b7aa7e56b5bdd37bb40748eeb3954d11afe37ca7afabcd08af99e6ccae9fb3e9ada97aa9acab5189ac584a90ab2b8525aa7319c3a91c00b9a8dc75baa837e8f9a70cc526a6ea9da8a6bea662a648124ca643b4c5a549f6c7a4c9dd97a4c92733a451de4ea3dc3944a1ea2ffda1a94993a0bdc985a07a6a93a0643912a05927dda04f7c219df24a1a9cee05e09c6b500d9c4dfd449c26fc249c0a3ca09c08a19f9ba44aeb9b87d20b99f9d8c3991cda3d98c8770b98a7fe4397b7adba96f519d9966e67f0966087349629213694ffe11f9406f9df9301e1e192bd460991869cbe91505196903af60b8ff96af68f87e3d58ef8c9ee8ea1b5b7
  | 8, 6 => 0xfe971ab2fdf7bd66fb3c38d9f78cfa2ef4ed8e48f071128befb5a3deee9a4055ecf3ebfdec58a0dbeaac3b0be9b88a37e8a9e5dbe7baf5ffe173acfede7c5035dbe0235adb4ac3addb27b5cbdab6ff36d71460e3d519e096d4c65289d304bc80d20f18d0d0ab1f49d09be3c2cdc8ba32cb5da1a9cab0ad57ca965058ca94fea2c8f91191c753aa54c6b20031c5ca4838c3827a75c33bcbb0c3101f35c0a94172c09467eabdb79b24bc64b401bc41653bbbaec883bb32f41dba7a062eba53eca2ba322c81
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x64180406000000140000002310c02040001c200000000100005081800000000000c200000000040001080310c0204000000000000840000000030000000100212208c031080000000008000000126180408c031081188601000000a10300004200c43008198860102310c02030000000200000009906210000000001
  | 5, 1 => 0x280000000000000020000000000030800000e100
  | 6, 0 => 0x188200000184040000002800000070000000400018400000508080000005000000080000000400600808000000500000008000000180000002000000030000000200000008000000000000001000000040000000000000010000000100014200000000100000002000000010000c20600008404006008000000007
  | 6, 1 => 0xe003004040005080800021000000000e0030040c00000010000e1060000000c000184080001081000000030000c20c0001840c0009080800061010000000a000000140000001800000020000000a00000008000000100000003001882080004840400010820000e1040000000e00000000000000380000003
  | 6, 2 => 0x184100000001300c42060000000c00000004000000280000002000000020000000c00050800000000500014200003104180000001800021000000c20c00038404000000380006101000042060000000400848830000210600014206000000040000003800c41060000000e000284100001082000c0100
  | 6, 3 => 0x4000084040000002000061030000000c00018410000000080006101000042040000000400000000000000500108202000000140001082000c01060000000000000010000000200002100000000020000001400030808000e101001902000000001000050808000a1060000000400000000000000380000003
  | 6, 4 => 0x1c2020021040400000038000210100190200000000140062083000c010100190200000484040000000800000070000000e003104100005080800000070000000e0001840400000010000000000014200000184040003081800000040000c202000000040000003800c41030001420000000018000508000000000
  | 6, 5 => 0x19020c004244180060080800841010001c206000000040001081800000020000000a00000000000508100000000000000040030041800050818000000700188208000000040000003800000050001c20800038418000508200002106001802000000000c0000002800000030021220800008404000708200006106
  | 6, 6 => 0xe0000000000000008000e101a4a004080000001400050820000210000014200000000000005080800000010000c2040042441000000008000000500004206000284100001083000c8106000000020000000400000008000a10400004202000184000000001800000070000000200000004000000080002101
  | 6, 7 => 0x142000000001400000010000e1030000000400300404000000280002101000000020030041800000010000210300188208000384100000002000021010001c20c000000100000000800000040000000a000384000084882000000060010820200018418000000380002103000000060000001c000000200000003
  | 6, 8 => 0x4202003004040000000000000020019020000000004000000300000001000000060000001400620800000610100004206003104100007082000000010000000c00000000000000280109106000042020000001000000028000000500000002000384100007083000000010000000800000005906010200012101
  | 6, 9 => 0x200008404000000080109104000142060000000800000010008410100000004000284040000002800c41030000c206000000100003081801091060000000a0000000800000028000000500000000000000040005081800061000021220c0000000c0000000800000030000000200008404006008000000002
  | 6, 10 => 0x42000000000c00620830000000200000000000000180001083000000040000000c00000014000508000000001000000060000001c00070808004c10000004206000000000000000000c0100000000060000000c000708180000007000000000002840d9062100000000050002420200028418000000380002101
  | 6, 11 => 0x8000084040000000800000050000c2020000000c000000300000005000142020000840400000028000210400000002000384040009080800c410600000006000000180001081800c81040018820c0000000400600830010910400000002000000100005081800000070000000c00000010006008080000005
  | 6, 12 => 0x284000007080000061060000000e0000000800010808000a1030000c2040003840400000038000000100000008000000080003080000c010600000002000000040062080000021010001c2020000001800000038000210600000002000084040000003800000020000c20800424410008488200000007
  | 6, 13 => 0x14204000000080000002000000030000000c0000001800000038000a106000000000041441000010800000000300000002000000000000000800c81000000000e0000000c0003081800000040000000c000000000000000000021000000000c0000840400050808000000100000008000184040000000800c4106
  | 6, 14 => 0x20000000400000030000000100004200000084040003080800000020000000a000384040000003800021010000000a00000014000000000000006000142040000001800000008000e10000000006003004040003081000000030000420c000000080007080800000010000c2020031040c000000280000001
  | 6, 15 => 0x1802000042441000000008000000500000002003004040000000000000030000c2060000000400050808000a10300004208000000040001082000000000000000e000284000064082000c8106000000000000001c00000020000e100001082020000000c0000000800000010000000600000000000108100000000
  | 6, 16 => 0x142040000001800600800000000000024202000484040003081000000020021220c000000000000003800000050000000c0003841800000008000a104000000060003840c000308080000002000000040000000400090808000000000014202000000040000000000000050000000000000004000308200000003
  | 6, 17 => 0xa0003840c00600800000a10400000006000000080064080000061020000000800038400000000380000003000000060002840400000018001210100000006000000000062082000061010000c202000000000007080800000060000420c000000040000000800000050000000200008418000000080000002
  | 6, 18 => 0xc200000184040084882000000070001c208000184180000000800000000001c2020000000800000038000000100014204000284080003080000000050000000000000018008488300000007000000020002840400030830000000500000000000000000001080000c41060001420c00000004000308100000001
  | 6, 19 => 0x20000000000000018000000000000002000000100000002800000030000c2020000000c0001080800000050000000e0030040400010808000a10300004202000184040000001000061010000420200300404000000300000007000142080002840c0001081800000030000000200000010000908080000007
  | 6, 20 => 0x1c0000001800061040021220c0030040400030808000e100001902080003840c00000028000a106000000020000841800030820000a1010021220c0000000c0000000000c010000000006000384040062083000000030000000a004044180007083000021000000420200000004000000080000007
  | 6, 21 => 0xa000000180060080800061000000000a000000180003080800000030000000200424410000000100000007000000040003840c00000028000a10000004200000184080060081800000000000000000038400000308180000007000000060000001d80621000000e1040000000600008410006208300006100
  | 6, 22 => 0x1420c0000001800000030000610600188200004244180000002801091040000000000320418000000080006101000000060000000400000010000210600000000000184180001080800c01040019020c000484040000000800000050000000a000184180001081800c81040001c20800000018000108180000003
  | 6, 23 => 0x42060000001800000000000610300000002003004100007083000000070000c2020002840000600818000210300014202000384040003080000000050000c206000000000000001000000050000c2020000000c0000000000c01060000000200000000000508000006100000000060000000c000000100000004
  | 6, 24 => 0x1c0000000800000070000c208000284100000003800c010000000002000000040000000000121010000000200000010000000080000004000000060000001000000030000610200004200000484040000001800000010000c206000000040005080800c01000000000a00000008000000280000000
  | 6, 25 => 0x800310400000000380000001000000020002840800000020000e1030000000a0032040000000000010910400004202003004040000000000021020000000a000000080064081800061020018020c000000140003081800061030001c208000384040000002800021010001c20600048404008488300000004
  | 6, 26 => 0x19020000300404000708080000000001802060000001c000000380002101000000060000001c000000280000005000000060000000400030818000000200188200000084100000000000021040000c20c000184100003080320c420300004204000384180000001800000020000000000000004000108200000000
  | 6, 27 => 0xc202000000040000003000000060000c2020000841000070800000000000000006000084040000001800061060001420800000000000000280109106001882000003840000600808000610000108202000184040000001800c01000000000200038404000000000000004000142000000840c000000000000006
  | 6, 28 => 0x400038400000000300002101000000040001841000000018000000700000002000184000000000000000000000000600210404000000180000003000000000031041000070808000000500014202000000040000001000000050000000a00000014000908080006104000000000000001d886010200000005
  | 6, 29 => 0x142060000000800000000000000700000002000000100000002000000050000c20c000000000000000000000000000c20200000000000508200000002000000020000000c0000000800c4100000000020042441800010800000e1010001c202000000080000000000000070021220c000000140064080000c4104
  | 6, 30 => 0xe0000001c0005081800c81000000000a00000010000000000000000000000020000000c0000000800000000001c202000000040000000800000000000000a0000001c00050800000a101000000060032040c0000003000c010400188208000000000000003000c41060000000200000014000000300000000
  | 6, 31 => 0x142060000001400000008000e101000000060000000000000000000e1010000000a000284040082882000000000000000a000000140009080800021030000000c0030040000050818000a1040000000a0000001400010818008c1000001c20c0000001400000020000e1010001420200038404000000180006104
  | 6, 32 => 0x84180000000000000050001420000000004000000080002101000000000032040c00000020000000500180200000000080000000000000060001420400000010000000280000004000000020003840400010800000a10300190208000384040000000000021020002420200000004000108100000001
  | 6, 33 => 0xe00000014000000380000002000000040000840400000028000000000000006000000100000000800c01000001c2000000001c00000000000000500000004000000080000003000c8100000142020000840c006008180000001000000040000001800000010000000600000002000000040064082000c8100
  | 6, 34 => 0x20003841000000008000000700000006c831081800000010000a1000000000e00038418000708200109104000000000000001c00000008000e100000000020000000c0000000800000070000000c00008410000000100000007000000080021040400070808000000600000004000384040005080800c4100
  | 6, 35 => 0x4202000000040000002000c8100000000020000000c00070800000e10000000006004244180000001000c41030001420400000014008488300000005000000000000000000000010000e1040000000e00424410000000080109106000242020000000000000010000e1000000000a0000000c000000100000002
  | 6, 36 => 0x3204000007080000000050000c2020000000400000030000e10600000002000000140003082000121010000000800000004006408000000002
  | 7, 0 => 0x4000384100000002000000060000000400018400000000000000002000000000000000400050830000000700000002000084080000001000000050000c2020000000000000008000a1040000000c0000000800000010000a100000000020000000c0000001000000070000000200000010000000080000003
  | 7, 1 => 0x1c00000030000000600000008000000000084882000000010000000c0000000000620820000000000000004000000180000000800000050000000a000000140000002000000040000000200028408000000080006103000000060003840400090830000a1000000420000000014000000000000001
  | 7, 2 => 0x2840000000008000000000014206000000100003080800000010000420600018404000000280000005000000040000001000600800000000300000002000000000009080800c01030000c20400000000000000080000002000000080000000c000000080000004000000020002840c000000100000004
  | 7, 3 => 0x420200000010000508180000001000000060004841000000038000e104000000020000001c0009081000841010000000400028400000000080000001001902080000000800000010000610400000004000384100003082000000040001c200000000100000000800021010000000000000004000000080000004
  | 7, 4 => 0xe000484040003081000000050000000c00000000000000300000007000000060001841000050818000a1040000000a00310410000000080000003000000020000000400000010000a100000142040000000800000008000000300000004000000040000003000000010000000e000000000000003800c4106
  | 7, 5 => 0x4000000100003082000021000018820c0000000000000010000e1060001c2060000000c0007083000000000000000c0000000c0000001801001040000000600008400000000200006103000000000000000800000028000000500000002000000140000000800000010000000600018410000000080006101
  | 7, 6 => 0x1c202000284040000001800000050000000c000284000000002000000020000000a000000180000000000000030000000e000000080000000000000060000c2060000001800000008000a1020001c208000084080000000800000010000000c0000000c0000000800000030001420c00000008000000000000003
  | 7, 7 => 0x6000000040005082000000020000c2080000000400000008000610600000006000184180003081000000010000000e0000001400000000000000200000002000000180000000000000040001c2080000001000000020000610200004200000000100007080800000070000000600424418000000080000006
  | 7, 8 => 0x40002840400050800000000000000008000000180001080800000010000000200000010000908080000006000042060000001800000010000000000212208000000040005080000000040000000000000000000000380000001000000000000000c0064082000841010001c20200000018000508200002100
  | 7, 9 => 0x40000001c000000000000001000000040000000800000008000e1030000000c0000001c0000001000021040000c20c000000040001080800000010001420c0000000400000030010910600014202000000000000000000000000001c202000000140001080800000050001c20c00000004000000000006102
  | 7, 10 => 0x4000184040000003800000040000000c000000100000001000000040000000a0000001c0000002000000040000000c000000000000000800000050000000000018418000000100000001000000040040041000000008000210000000002000000180000000800000040000000a00000004000000300006104
  | 7, 11 => 0x1c2080000001800000020000000400000002000000040000003800000030000000c0000001c0000001000000060001420c000000080001081800000030001c2020000000000010800000000100000002000000080000002800061040000420c000184080000000000000010002420200000018000000080006101
  | 7, 12 => 0x142060000000c0000001800000010000000c00000004000000200000004000000020000001c0005080000000010000000a0000000000000010000000700212208000000100000000800121060000000c000000040000002800000020000000800018408000000380000006000000040000001c000308080000001
  | 7, 13 => 0x140003080000000050000000200008404000000080000002000000000000001c0000002800000020000000c000000140000000800000000001c200000000000000003000000020000000e00000004000908080000006001a2204000000140003082000000010000000c00000014000000280000000
  | 7, 14 => 0x60000000400090820000a106000000040000001c0000001800000040019020c0000840400000018000000100000002000000080000000800000000000000e000000180000000800000010020220c003004000007080000000040000000e00000010000108180000005000042000000000c000000080000006
  | 7, 15 => 0x420600000004000000200000000000000080000000c0000001800000020021220c00000004000000000002104000000080000000800848830010c1040000c202000084080007082000000050002420c000284100000002000000010000000c000084040001081000061060002420200048418000108300002103
  | 7, 16 => 0xc000384100000001000000060000000400038400000000200000001000000020000001000090808000000500014200000000180000002800021000001c20c00000008000108180000007000000000000000800000020000000100000000000000040000000000000010000000200038410000000300000004
  | 7, 17 => 0x60000000000000000000e10000000008000000100000002000000020000000e000184000007080800000040000000c0000000000000010000000300014202000000080000001001091040000c2040000000400000028000000400004204000000100007082000061000000000600210404000000380002100
  | 7, 18 => 0xe000384040005082000121010000000c0003841000010810000000600000000000000100084882000000000000000a0000840000000028000000000000000000000040000000800000010001c20200000018000000080000001000042080000001800600808000e1010000000200000018000108100000000
  | 7, 19 => 0x1420800000004000000180002104000000000003840400030820000000400000002000484040001083000061030000000c000384040000001000000070000c20c0000001c00000000000000000190200000000140000001000c41060000c20c000000140000003000000000000000800000004000108300000001
  | 7, 20 => 0x2000084100000002800000030000000600018404000000080002102001802080000000000000028000e10300000006004104180003082000021000000420200028404000000000000005002122080000840c0003081000000020001c208000000100000000800000010000000600000008000000280002104
  | 7, 21 => 0x14204000000040000001800000020000c202000000000000001800000020000000c000000040003080000c41000021820c0000001000000008000000000000000000184080003080800000050000000a0000000000000008000a10200000000000000000000003800000070000000400000008000308000006100
  | 7, 22 => 0x8000000040000001800000000000000e003104100003080800000010000c206000000100000000800000010001420800028408000508100000005000000020002840800010810000210100000002000000040000000000021030000000a000000100000000800000070000c20200000018000508080000000
  | 7, 23 => 0x42060000001000000030000e1010000000200000018000000080002103000000000000000c000000380000000000000000001841000000008000a1020000000000000018000708100000003000000020000001800000038000e10600000008000000180000002000000040000c20200000010000908080000005
  | 7, 24 => 0x420000000004008608300000004000000080000001800070830000a1020000000c00000000000000080000000000000040001841800090810000000700000002000000100005082000000060000000e0000000800030800000000200000002000484040000000000000030000000c00000008000000300109106
  | 7, 25 => 0x2000000180000003000000020001c200000000180000003000000060000000a0000001000000018000000600014204000000100000002800000040000000c000284100062082000000060000000a0000000c000000300000003000000020001840c0000001800000010001c20200000010000000200000005
  | 7, 26 => 0x420c0000000c000908300002101000042040000000c0000000800121010000000c000000000009080801011060000000200000008000108080000000000000020000001000848820000e106000000060000001000000018000000400000002000000040084882000021060000420600000010000708080000002
  | 7, 27 => 0x60021040400000038000e104000000040000001c00000008000000600000002000484100000003000000070000000c000000080000001000000040000000c00000008000308080002101000000080000840c00030818000000000014208000000000000001000021060019020800000004000000300000007
  | 7, 28 => 0x400000018000508300000001000000040000000800000038000a1000000000800424418000000100000005000000060000001c0003080800000020000000c003204000062081800000000001420400000000000000300000007000042080000000800090810000e1000001420200000000000108200000001
  | 7, 29 => 0x80000000000000000000000000000006000000180005081000000030000000200300404008488300006101000000080003840c0084882000000060000000000018410000000200012101000000060000001400000000000000600000008000000100000003000000010000000a0000000c000000200000004
  | 7, 30 => 0xe000000040000001800000020001c20c00000014000308100000002000142080000001400050808000000000000006000384040000003000000040000000800000008000000080006106000000040000000400000020010910400000006000000040000002800021040000000a0000000c000000200000001
  | 7, 31 => 0xc2040000000800050808000a1010000c20000028400000108080000002000242020000001800000010000000000000002000000040000000800000060000c20800000000000508100000004000000080000001800000010000000100000002000000000084883000000030000000c00000014000000180000001
  | 7, 32 => 0x20000001800030830000000300000002000000080000002000000040000000c0000001c00640830000000000188200000284100000000000000060000000000000004000000100000002000000020000001000000018000000400000002000000040003081000000010000000000000018000000200000007
  | 7, 33 => 0x2000000040000000800000030000000000000004000000000000003000000080000001800000020000a106000000060000001c00070830000000400000002000000140000000001001040021220c0000841000600820000e1010000000a000000040000002000000020018020200018410000108200002102
  | 7, 34 => 0x40004841000000008000000100000008000000000000001800000050000000a0000001c00010820000a10100190208000000080000003000000040000000e0000000400010820000e100000000000000000c00000000000000600000004000000040000003800000000000000c00018404000000080000001
  | 7, 35 => 0xe000184180000000800000020021220c000000080000001000c410400014200000084000000003000000040000000200210404000000000000001000000000000001c00050810000000100000004000000040000001800021000000000200000008000000100109106000000040002840000000008000e101
  | 7, 36 => 0xc202000000000000001800000010000000c0000000400030808000000600000000000000140000000000000040001c208000000040000000000000030000000600000000000000080000003000000080000001800000008000000000000006000000180000001000000060000000000000014008488200000006
  | 7, 37 => 0x40002841000030808000000400014200000000040000000800000070000000e00000008000000300006103000000020000001c00000008010c104000000000000001c0000001800c81040000000e0000001c00000020000000100004202000384100000002000000030000000c00018404000000100000003
  | 7, 38 => 0xc000000080000002002122080000000800600830000610300014208000000040000001000000060000000e0000000000000000000000000000004000000040007080800000020000000c000000180000003800021040000000c0000000c0000002000000060000c20800000004000000000006101
  | 7, 39 => 0x8000000140000002000000040000000000018410000000080000000000000080040041000000018000000100000002000000180000001800000020000000e0003840400000030000000100000008000000180000000800000050000000e000000180000001000021010000000600000004000000380006101
  | 7, 40 => 0xe0000000000000000000a102000000080002840c00000000000000100000004000000180000000800000070000000600000018000000280002103000000020042441000010830000000100004208000000080000000800000030000000c000000080000001800000060000000600018418000000200000001
  | 7, 41 => 0xa0002840000000008000000100000004000384100000003000000010000000a000000080000002800000020000000e000000140009080800c0106000142040000001800010808000000100014202000000040000002000000020000c202000000180003081000000010000000600000004000000180006100
  | 7, 42 => 0x42020000000c000000200012102000000080003841800000028000000600000008000000140000001000c01010001420c0000000400050800000e10100004204000000100000002800000000000000e0000000000000018010010400000004000000040000002000000050000000a00000000000000080000000
  | 7, 43 => 0x1420200028408000108080000005000142000000000c0000000000000050000000e000000100001083000000010000000c0002841000000038000000200000008000000180086082000000020000000a000000180000001800021010000000c0000001c0000003000000010000420c00300410000000180000004
  | 7, 44 => 0xa000000040000002000000060000000c002104040007080000000000000000a0000001c00000008000000700000008000084180000001800000050000c2060000000c0000000800000060000000c00310410008488300000000000000040000001c0000002000000020000000200000010000308180000001
  | 7, 45 => 0x20000001c0000000000121010000000c00018418000708080000002000000020043041000000000000000500000008000000100001080000061020000420000000008000000000012101000000040000001400000008000000200000000000000080000000800000020001c20c00000000000000180000004
  | 7, 46 => 0x4000000080000001000000050001c208000000100000000800000040000000a0003840c0003081800061060000000200028418000000080006100000242020000001c000000180000005000000020003841800000008000000000014204000000000000000000000050020a20800000018000000280000004
  | 7, 47 => 0x2000000000000003800000030000c200000184180005080800000040000000c00008418000000000000001000042020000001c00000038000000500004208000000040000001000000010000000c000000100000003800000050000000e000000000000001800000050001c20800000018000308200000006
  | 7, 48 => 0xc000000080000000800000010000000000028404000308000000003000000000002840400000020000e101000042020000001800050808000e10100000000000000180000002000000010000000c000000180000002000000010000000a0000001c00000028000a1000000000000000000000000080000006
  | 7, 49 => 0x42080000001c0000000800c0104000000080000000c000000200000001000000000000001800000038000e10000000000000000100000002800000070000000a000000080000001000000010000c204000000000000000000000070000000c000184100000001000000000000420600000004000000080000000
  | 7, 50 => 0x2000000100005081800000000001c2000000000c0000001800000060000000800000004000000080006104000000080002840000000038000000300024202000000180000000800000020000000200018408000000200000003000142020042441000090808000e1040001420000000010000000080000001
  | 7, 51 => 0x20002840c00000018000a102000000080000000000000010000610100000004000184040000002800000000000420600000004000000000000001000000060000000000000018000000200000002004244180000000800000010000000200000014000000380012101000000060000840c000000000000007
  | 7, 52 => 0xc204000000180000000000000000000c206000084040000001800021020018020000000010000508000000001000000060000001c0000001000000010021220c0000841000010818000000700190200000000140000002000c0101000042000000001c0000000000121010000000800000018000000000000002
  | 7, 53 => 0xe00000008000000080000006000000020000840800050830000e1020000000c0000000800000008000000100212208000000100000001800000060000c2020002840c0000002000c4104000000000000001400000020000000100000004000000000000000000000060000000600000008000000000000006
  | 7, 54 => 0xe0000001c0000000800000030000000c000084100000000000000040000000200000010000000080000003000000080000000400030810000e10100000006000000040000000800000040000000c000000080000000801091040000000c000284040000001800000020000000c00000004008488300000003
  | 7, 55 => 0x8000000000000002000000000000000600000004000000280000004000000020000000c0000001800000060000420c0000000400000000000000400000002000000080000000800000000000000c0000001c000000100000000001802060002841000000000000e1040000000000000004000000080000002
  | 7, 56 => 0x1800c41060000000200000010000000180000000000000060002840c00000028000000600000008000000080000001000000050001c200000000140000003800121010001420c003004100003080800000000001c20c000000180000002000000050021220800008418000000080000001
  | 7, 57 => 0x4000000040000002800000010000420c0000000c00000008000e1000000000200000000000000100000003000000040000000000000030010d1020000000e0003840400000008000a1030000000400000010000000200000000000000080000001c0060083000000010001420800000000000000100109106
  | 7, 58 => 0x6000284180000000800c41060001c20c00000004000000180000005000000080000000000050810000e10000000002000000140068881000000000001c202000000080001080800000070000000c0000841000420808000e10600000008000000040009080800000060000000c00000004000000300002104
  | 7, 59 => 0x80000000c00000038000e100000000080000000c000000200000000000000060000001400000008000a1010000000a00048404000000380000002000000000002840400000000000000100000006000000040003081000000050000000e000184080000001800000000000000800000000000508100006103
  | 7, 60 => 0x40000000400000008000000200000008000000180005082000c0104000000000000000400000018000a1000000000a000284100003080000121020001420c000000000000000000000020000c20c0003840400090810000000300000002004244180000002800000010000c2040000840400050830000e101
  | 7, 61 => 0x6000000040000001800121010000000400000018000000080000003000000000000000000070810000610200000008000384000000002000000040000000a0000001400000020000a100000000080021040400000020000000400000002000000080000002000c01010000000400008410000000080000001
  | 7, 62 => 0x1000050810000000700000004000000100000002000000010000000e00000010000000000000002000000020000000000000008000000000000000000000140000000800000000000000400000014000308080000004000000060000000c0000000000000060000000c0001840c000708200012102
  | 7, 63 => 0xc00018400000000080002101001902080001841000000038000000400000002000284000000003800000030001c2080000001c0000000800c410600000008000384000007080800061060000000e000484180003080000000000000000e000284000000003800000050000000a00000000000308000000000
  | 7, 64 => 0x6000000180000000800c41040001c20c00000014000000100000000000000060000001800000008000a1010002420200000010000308300000001000000040000000400000020000000500000000000284000000002000021010002420c000000180000001000000000000000200048410008488200000000
  | 7, 65 => 0x800018408000000380006103000000060000001800000028000a1000001c2060003841800620820000e10000000008000484180000001800000040000000a0000000c000000300000006000000040000000000070808000210600000002000000080007083000000020000c20800018408000000380000006
  | 7, 66 => 0xa000000040007080800000060000420000000008000000080006103000000040000001c00000038000000600000002000000100007080801091040000000a0000000400000008000000700000002000000140000001800000000000000a000000100007080800000000000000e00000018000000200000000
  | 7, 67 => 0x180000002000000030000000a00000004000708300000000000142000000000c0000000800000060000000a0000000c00000008000e10400000008000184180000000800000010000000c0000000000000008000210000000002000484180000003801001040000000000000018000508100000005
  | 7, 68 => 0x600430410000508000002100000000080002840800000030000e1010000000c00038418000508000006104000042020000000800000008000610600000008000000180000000000000000021220800000008000108180000001000000040001840c0000000800000040000000600000004000000100000000
  | 7, 69 => 0x18020c000384000000000800000010000000a000000040001081000000000000c20c000000040000001800000020000000e0000000800000000000000400000000004244100000001800000040000000400000010000308200000001000000020000840c0001082000000030001420400000010000508100000003
  | 7, 70 => 0x20000000800000008000000600014200000000080000003000c010000014208000000040001083000000010000000200000008000000180006104000000000000000c000000380000002002122080000001400010808000000500000002000000100000002000000050018820800000004000108180000002
  | 7, 71 => 0x20000001c00000008000000600000002000000080003080801011060000000a0000000400090808000000200000002000000000001082000000010000000800000010000000280000005000000000000000800000008000000100000000000000040000002801051040001420800000010000000100000007
  | 7, 72 => 0x190200000484040000000000061010018820c00000008000000080000007000000080000841000030820000000600000004000000080000002000000030000000200000004000000100000002000142000004840400000038000000700000002000000000000001000000020000000200000004000000080000000
  | 7, 73 => 0x8000284040003083000000010000000200008404000000280000005000000040000001000000008000000300000004000000180000003800021060000c202000000140000002800000060018820c002104040005081000000020000000200000014008488200000000000000000001840c000000180109106
  | 7, 74 => 0x2000000100000001800000010000000200000000006208200000006000242020000001400000038000a1020001c2060000001000000028000000100000002000000000000000800000040000000e0000000400000000000210400004202000000040080883000000020000000c0001840400030808000e100
  | 7, 75 => 0x21220800424418000108180000001000000080002841000000018000210300000000000000080000002800000010019020000000004000108180000003000000000004840400000010000000600000002000000000000001000000010000000c000384080000003000000060000000a0000001c000000080000001
  | 7, 76 => 0x200000008000108180002106000000080000000800010800000e104000242020000000c00000030000000200000002000000100000002000000040000000000000004000000000000003000000020000840400000018000000300000004000484040000000800000010000000200000000000000100000005
  | 7, 77 => 0x20000000400000000000a10400000004000000080084883000000010001c2020000000800000008000000600000008000284040000002000000000000000400000004000000200000002000242020000001800000020000000300000006004244180001080000000020002420200000004000000080006103
  | 8, 0 => 0x2000000080000002000000010000000a00000010000000000000006000000060000000c00000020000000300000008000000000000000800000010000000000000008000000080000004000000080000000000000020000000400000006000000100000002000000030000000400000004000000200000006
  | 8, 1 => 0x180000000800000030000000000000004000000200000005000000020000000c000000300000006000000060000000c0000000800000060000000c00000008000000180000001000000040000000800000020000000400000002000000100000001000000040000000600000010000000180000006
  | 8, 2 => 0x8000000100000000000000010000000e000000180000000800000040000000200000010000000100000006000000080000000c00000010000000000000002000000080000002800000000000000c0000001800000008000000200000002000000040000001000000010000000000000018000000100000000
  | 8, 3 => 0x80000001000000020000000a0000000c0000000800000010000000a0000001000000020000000100000000000000080000002000000020000000400000004000000200000001000000000000001000000000000000400000002000000100000001800000060000000200000004000000300000003
  | 8, 4 => 0x40000001000000010000000400000004000000080000000000000000000000400000030000000600000008000000080000000000000060000000000000018000000100000004000000080000001400000000000000400000002000000100000001800000070000000000000010000000000000000
  | 8, 5 => 0x600000008000000100000004000000080000001000000010000000200000008000000000000001800000010000000c000000180000001800000000000000200000004000000100000006000000060000000800000010000000600000008000000080000001000000040000000400000018000000380000007
  | 8, 6 => 0x40000000000000020000000000000002000000180000002000000010000000800000008000000100000001000000080000001000000018000000400000006000000100000003000000020000000e0000001800000030000000000000000000000080000001800000060000000400000018000000080000004
  | 8, 7 => 0x2000000040000002000000040000000200000018000000080000000000000080000000400000000000000000000002000000100000003000000060000000a0000000000000018000000200000006000000080000001800000010000000a000000180000003000000010000000400000010000000080000001
  | 8, 8 => 0xa0000001000000020000000200000000000000000000001800000010000000200000010000000180000005000000020000000400000000000000600000002000000080000002000000030000000c000000100000001000000010000000c000000040000003000000010000000200000018000000300000000
  | 8, 9 => 0x600000000000000200000006000000000000000000000018000000100000000000000180000001000000010000000000000004000000080000001000000080000000c000000100000004000000060000000000000010000000200000004000000000000000000000040000000600000010000000080000000
  | 8, 10 => 0x200000008000000200000000000000060000000c000000180000000000000020000001c0000003800000010000000e000000100000002000000020000000800000018000000200000000000000020000000800000000000000400000008000000100000001000000030000000200000010000000300000000
  | 8, 11 => 0x2000000180000000800000010000000000000004000000080000004000000020000000400000028000000000000004000000000000000800000060000000a000000040000003800000060000000200000018000000300000000000000000000000c0000001000000040000000200000004000000100000006
  | 8, 12 => 0x400000004000000000000006000000020000000400000018000000100000000000000040000003000000060000000a000000080000002000000040000000a00000004000000080000006000000040000000800000020000000600000004000000100000003000000010000000200000008000000000000001
  | 8, 13 => 0x10000000400000010000000280000000000000040000001000000000000000100000002000000180000002000000000000000200000000000000080000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 7 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 56 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 56 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_368 : ∀ i, 368 ≤ i → i < 381 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 368 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 381 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split z5_336 (range_split z5_352 z5_368)))))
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
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1748 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1744 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1748 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split z6_928 (range_split z6_944 z6_960))) (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072)))) (range_split (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296))))) (range_split (range_split (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408))) (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split (range_split z6_1472 z6_1488) (range_split z6_1504 z6_1520)))) (range_split (range_split (range_split z6_1536 (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632))) (range_split (range_split z6_1648 (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)))))))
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
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2199 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 2192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2199 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488))) (range_split (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 (range_split z7_1616 z7_1632)))))) (range_split (range_split (range_split (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696)) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760))) (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)) (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904))))) (range_split (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048)))) (range_split (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 z7_2112)) (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 (range_split z7_2176 z7_2192))))))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 503 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 503 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (1230912059480676351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_97301__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_97301__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (22685496515580100604502327588189314911 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [12, 16]⟩, ⟨.not, [17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 6, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (22706260633652148304280988541194278911 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (1230912059480676351 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_97301__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_97301__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 false 10
    ⟨fun i => (1 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (11 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x false)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_97301__k12_aux
theorem PEqualNP.Outside.V_meta_97301__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685496515580100604502327588189314911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685496515580100604502327588189314911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_97301__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_97301__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
