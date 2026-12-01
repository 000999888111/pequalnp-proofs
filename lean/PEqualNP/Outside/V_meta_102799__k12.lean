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

namespace PEqualNP.Outside.V_meta_102799__k12_aux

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

end PEqualNP.Outside.V_meta_102799__k12_aux

namespace PEqualNP.Outside.V_meta_102799__k12_aux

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

end PEqualNP.Outside.V_meta_102799__k12_aux

namespace PEqualNP.Outside.V_meta_102799__k12_aux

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

end PEqualNP.Outside.V_meta_102799__k12_aux

namespace PEqualNP.Outside.V_meta_102799__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_102799__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_102799__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_102799__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_102799__k12_aux.BaseMask_aux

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

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfff0a000fff0a000fff0a000fff0a000fff0a000fff0a000fff0a000fff0a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffccffcc88008800ffccffcc88008800ffccffcc88008800ffccffcc88008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffaaff00ff000000ffaaff00ff000000ffaaff00ff000000ffaaff00ff000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfff0a800fff0a800fff0a800fff0a800fff0a800fff0a800fff0a800fff0a800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffeeffccff008800ffeeffccff008800ffeeffccff008800ffeeffccff008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xffccffcca800a800ffccffcca800a800ffccffcca800a800ffccffcca800a800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffaff00fff0a000fffaff00fff0a000fffaff00fff0a000fffaff00fff0a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffeffccfff0a800fffeffccfff0a800fffeffccfff0a800fffeffccfff0a800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_29
def pairsG : List (Nat × Nat) := [(4, 20), (5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (12, 13), (12, 28), (16, 20), (16, 24), (17, 21), (17, 25)]
def r1sG : List Nat := [4, 5, 5, 8, 9, 9, 12, 12, 16, 16, 17, 17]
def r2sG : List Nat := [20, 13, 21, 24, 13, 25, 13, 28, 20, 24, 21, 25]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18713324361748, 18730437121048]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000f80c7c36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfadafa5d7c76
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_57 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 9, 11)] (by decide +kernel) (by decide +kernel) low_29

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 34), (3, 11), (3, 35), (8, 24), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (16, 24), (17, 25), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (48, 49), (48, 50), (48, 56)]
def r1sG : List Nat := [2, 3, 3, 8, 8, 9, 9, 9, 10, 10, 10, 16, 17, 17, 18, 18, 19, 19, 32, 32, 33, 33, 33, 48, 48, 48]
def r2sG : List Nat := [34, 11, 35, 24, 40, 11, 25, 41, 11, 26, 42, 24, 25, 49, 26, 50, 27, 51, 34, 40, 35, 41, 49, 49, 50, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [36322859423784, 11077529180171, 52858331013681, 52819659532322, 52815769708568, 9978016569355]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 15
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf14d9666f0dd32cccf7e460eb71e5a6c9989c97c7025b56a6ecbae43670c46a449ce25c844c40fa437bc70d831a80ded2f4793971c2b91e003876782
  | 6, 0 => 0xebb17d13cf7e460ebc5f363ea967b5099374a8b27407ca1a6ecbae436cb2dc485bafac8c4638bc0343cbfcf3104786800f0260ba0d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f00505050505050505303030303030303f0f0f0f0f000f00f0f00000f0f0000f000f0000000000c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | 0, 1 => 0xa0a08080a0a080800f000f000f000ff0f0f0f0a0a0a0aa0a0a0a00000000a0a0a0a080808080000f0f00000f0f00000000f0f0f0ff0f0f0f00000000
  | 0, 2 => 0xf0f0c0c0f0f0c0cf0f0f000f0f0f00a000a000a000a00f0f0f0f0f0f0000e0e0e0e0e0e0e0ef0a0f0a0a0a0a0aa0a0a0a0a000a00f0f0f000f0f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20723854610392a819c26540ce18aa207081503385ea33840954040e52b4670b14e10292a819c2b541c05528ce1325503398aa4188205
  | 6, 0, 0 => 0x2206708180819c26540ce101991719c2066a06708191619c20600ce10255033882060206701550338409640ce1055a8819c206020670815033cc206
  | 7, 0, 0 => 0x819c205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fe38ccf19ff0e3e3fc07f8e0fe00000000000f1c1c7330e6
  | 0, 1 => 0xcc01bfff807ffcc3987000001cc00187c07ff00ffffffc0000
  | 0, 2 => 0xe0ffc1f83fff80000383fff8001cfdf9c7330e61c0038383f800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8a57feb0cce19ba0e363fffffff0fe92228049045f1c9cf331e6
  | 0, 1 => 0x34cc599d6a005ffed7dcf220843cc86983c05b70056dabfea495
  | 0, 2 => 0xf5ffdbfebfffa084478bfffedd7dfdf9efb35f63ccc79bebfed8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 5 => 8
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa828d88c795292f6641c84cb5bafac8c38c9eb1633a9b2a921c98ad10f0260ba
  | 6, 0 => 0xbc640ccdbb341e1278f12a1a638b81de3d562263
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5d
  | 6, 0 => 0x1b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_61 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 34), (3, 11), (3, 35), (4, 20), (5, 13), (5, 21), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (16, 20), (16, 24), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (32, 34), (32, 40), (33, 35), (33, 41), (33, 49), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 32, 32, 33, 33, 33, 36, 36, 36, 37, 37, 37, 48, 48, 48, 48]
def r2sG : List Nat := [34, 11, 35, 20, 13, 21, 22, 38, 15, 23, 39, 24, 40, 11, 13, 25, 41, 11, 26, 42, 13, 28, 44, 15, 30, 46, 20, 24, 21, 25, 49, 22, 26, 50, 23, 27, 51, 34, 40, 35, 41, 49, 38, 44, 52, 39, 45, 53, 49, 50, 52, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [9926291038731, 20951002322964, 52858398122545, 39642852366376, 40742868293645, 52819661490978, 20950969355032, 10055326372877, 11034579509771, 40763654280241, 9977765898264, 40712146724898, 9956542714893, 9978016569355, 39642667879208, 9925989766157, 52935707530289, 20951658993675, 52815836222488, 9977832415755, 18713324361748, 40742381754408, 40763686456098, 10054838785037, 40841467406356, 19851491478804, 40742178071080, 52837008676904, 52858398124081, 20972645652500, 40840962774036, 9977327326232, 40763772113969, 40742211495970, 9956542714891, 9956542718477, 52828250377492, 36296920344610, 20950968636442, 40712146724884]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 108
  | 6 => 1205
  | 7 => 2081
  | 8 => 460
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6c9be0816b4e4e8567cec6b7671fd3375fb45b655c6ac2735860a8f4584bc6a655c7ef51550a44d154890f6d53730fa14f5551604abca74b493255464673e02743df1a62437491ef428047213ef3984c3dd224873904421937ca3d23375fb4b036fdd4ed33de83b833d6370b32b9ee45326fc0b231e7a42831854cd22f60bddf2ea5075229cadffb297cc375285d188d2549f75a2307b35222ce3d86208ab5ed1fe203df1f864e611e4148e61cbff4ef1bf64a741bdd5dfa19cf5bc418385b1b108cbd98101bca2410065ae00cc647950c6e4e760c0890ab093ea13909139f03073459a3067a543005ed4c61038d855d0247475901d063e800b6c2440096f9e9
  | 5, 1 => 0xfcfec1c4fa571224f9130859ebfa0ba4dab64b1dd0ea8b55d03197fdcc6024cac7a79592c22ab836bddcb501b97eb479b66de038ad757914a9f1e81ea9a47d47a94d7250a67f2f39a4d04de0a386a0b9a38241f7a1967b35a0165422974abb7196bdacee94c2b20292e0a80290e592118f8892348da9d63e8c1450588906b09c8501c468842003d2834a7e687fb076467c1f56f1769a7163763ba07d739b9907737efb037266462b6fb99fd16e41d756
  | 6, 0 => 0x7b0383a07af25e107a3c38f07a179900748727606e06e0a06d74ff906c355d5069621970694fc370684a84f06845f9e068107c40673f38a0644feb806122c3c05feafbf05d1f2b6059a9ea9058efa44058e387405741486055781a8053ca21904dff77c04d4243f04c60d7204bdb6cf04bbe6f504b853d604addc75049616810477f154046c49c704529082044ae99e04466a5b043610f40407f82703b51b5003b0426203a73cdd02ff9f8302f7e9d602f3929f02ecec2502d5f569028cc1480209a6a00197abd401848ac5011c205e00f0a3bf00e26d5d00dd36e600d1fd6400c388880050e1ed0042bde400413ecf003c319b002ae57e001751a3000bb6ff
  | 6, 1 => 0xdd3b6180dd112300dc0f8820dac89130da6b6c70d8d88de0d8ca62f0d4256410d0d944b0ced1f840cb991480c594f270c524a980c37f2ac0c1f53730bfc23740bdcf0660bcd5c810bc0462b0b9d3f070b8d32fb0b7860530b7143600b5b382f0b1384960b0d3fb50af678cf0a8a575f0a7061ba0a6f21bf0a599ff30a504dce0a4ff5110a4ad6900a2ecd8f0a2d50050a1cdbac09e0664709d1767009b40cdb09a0ecc40988e31c0983add60980612d0980560b09569cd6092972ac08f576a908f0e7b108f0e25908e25d8208b70c27088e1b2c088d8fe90871501e084e16d808402224083e49ed0830a6a807f136fb07e12f6607cccfe507b87c1307b3494c
  | 6, 2 => 0x1665afaa164eb512163e75e215f6b59115c666d315737ecb150edcdc150a53e814d339c2146938f814584d9e1453272c14374e1a14169f1d141644d11406389413d50c6d13c1f59a13bdca4a134391351327af26131fa17212d8331412d1d3e712bd7cb012897df9121d12bf120afc261200d47811ebf2d611e3299211ccc6f211c0b89c1193ade311696f0011628e7c113a5946110b823f11044ef21092b65c10876dec1060286310535f971045f318103f37241037a1d81018076a101522fb1011764e0fe9132e0fd1a3430fa68f730f8fb1490f83a9bd0f5f28560f33e8070f2cd7020ef2c7170e46e5730e3bae7c0e2e1fef0df23b3f0de6ef710dde7037
  | 6, 3 => 0x1c5f0ed81c4ae5821c3d9fcf1c1fa72d1beade1b1bd81c891b583c7b1b48fe581b21b5ff1b14f3cc1b0cf5341b0558771af9a8fd1af8e9bd1adbf0fb1ac8e8961ac177701a90d96c1a8834711a508bbb1a472ca619ea6e6b19e3550419c9a45d19c4ee6719c43f5d19b307a119a1836e1994eb8619573380193bab24192bc555191f9367190a213118c31148189f08441899b643189245621887d14f1881d3331846b4dd18230785181a9bed180a2a8317f1f1ff17f1cda517e1c61017bdddc017b398d617b37e4f17a983b517929e931791c1ed178afbb017704589176e43db172d0e6b16ea874f16dcb4c116d2bf0d16b8ea8816ad3cc2168cc59516853ef9
  | 6, 4 => 0x24536db024495d5a2437e4c42406cf3e23e9890d23d02dd723c85b8e23be60f423a127c623970de9238940aa2348546e22cede0222b6b0592247f5e222456cd4222b7d2821fbe46121e705ae21e4ad0721b991da219e71c4218714552163abc0212fce1320d36b9320cb8ad020a605a2209928452081acc02067b4452060bf0d2052703a203aa55720215ab42014d34620105fbb1ff6d6c51fe203df1fd6d2d91fa518d01f9026921f6114c01f491a841eebbccc1ee709221e7e9ce71e613e5a1e5c3c771e4a4a941e0d90c91df9531f1df911661dd15b521dbe93041d6585e61d0ff48d1d0c72391ce3a43e1cd8bd191cbcc8ad1ca3dd941c9ebf061c86b7d0
  | 6, 5 => 0x2cccb15f2cc3dc762cc2e1282ca3a7342c9459012c48d1f82c3272e62b9bb2c32b915cc92b5aa06b2b542ca92b32414c2b009a0b2ad90be52acfb73f2a9df5882a9bcaec2a7f859d2a775e972a75be6e2a4ff9682a33f7e42a2dc6fd2a0deea5298764822980fdf0297bdf502955bd0e28f4701a28da1e8428d16cb1282fce1727fd98f027e052e727ad999d27acc18c279cdb152772d29126bf62dc26bbc5a426bae6d526b23c1d26b1210b26aa146d268a31b7267267752643001d2627cab425fd237b25e6388325d91c9c25b9d033259bab17257b47402564575a255c6f262550e8302538f12725136e2824e6062a24db5aa724c5520a24778da8245dd890
  | 6, 6 => 0x375fb4b0375eeb7f372558c936d132c936b4f2a936a042a6368dc975368d6f853688e5db3628615e35d0a87435c4da8f3572b64f35031e5634dbf15134bc0e6d3403bd1c33ea1fb733c4e2f83398aba13373321433666103336567c13337602232e3d99c32aaa40c324e352e32339d84322b1d5131e9ed9e31d1022e3192219f3173bee031568cab31506ee430b312cb309353ce30684aef302183452fcf20432fa311252f2bdac62f2198fb2f12e8992e8e2c452e7b80a52e6732dd2e56901f2e2116ce2e1e1a872e0750862dfa33c12df9e9c92dc198ff2d9486762d7eb71e2d53a9ae2d4668752d3e656a2d2435522d0347a02cfd21f02ce43ae82cce946d
  | 6, 7 => 0x421217cb41f5e2ad41ece13d418d1a1f4179d19140eebb3040b25ee740a5ab9c4076f312401da1eb401d2a083ff4191e3fd546953fc605863f967b3a3f880f533f5804dd3f3ce4263f3011113ef73b113ee1222c3ecd796a3ecd23f23ea99d2d3e9c0abe3e0127d23de7de2b3d889c1f3d6c27f73d6a5aeb3cf6bda03cec1fbc3cd223a13cc314813cb7261e3c7fead03c4ecb713c2e18ea3b3cbb1b3b3bb4503b3744233b2818793b08a5173af568c13ae16a873aa309843aa084683a77baae3a5f02e83a40496e39bc61df3978d4c33910e61f38f2aa15389829ff3863d75338442be63835c8ca380b3e7637e1575f37cef18637ca3d233791d92f37755b56
  | 6, 8 => 0x4d2132bc4cdab97b4cc325754c5cc7784c41a6d74c2e68744be913794be586cf4be3af604bc4988a4bb6f2574b5f59084b0959044af7848a4ad2e2dc4a5146fc4a0ceaa749df1f4449dc86904906c40148d31d3c488b3ee2488146bf4818a4574806df4347e785bc47b784a84789040f478338b34720f5474708478b46af94c7467ba4164671a8b4466be425464a84314621313c460fe51f45da559345d13f1e45d0f99745c8730d45c3717b458ba4b54583fb93455fc38e44f2ae5344e763d144c02d9f44ba06c2449a9e32445a79c1444517e7441d8e8d441a5d1c4396cc3f4331808942ecb52f42e112cc42c043f542ac2e6f4283ff0742714d94426f1caa
  | 6, 9 => 0x5621c7e655bf533d55a14e6f556df81355574cc45549195f554427f754e7fa7b54ba1f0054b574f554aa8bb0549e9636547c6ec053dd1cca537e2ca65320b7ce52f141ac529e90e9529425e3523c535c519729a6518507e951823ea8517fdeed515d5ff45156e1d65150622d5147024a513afa1750efe34f50ad59b850a899ff509bdee450759be1506a4c9a4ff61a9a4feaec6d4fe3305c4fb87dd34f8333614f4097804f175e584f12e7e44f115c554ef59eab4ed907004ed4bbee4ec78fac4e862ad34e79f4614e7967f14e70a32c4e69ffcf4e3475be4e2a44a94e1ba2aa4dfddac34df85d854df7770f4dbedfe34d9b31d64d9425824d277e854d21e889
  | 6, 10 => 0x61232cac60a37819609c97845fe189d25fc5fbcb5fc085775fb4e5265f971fdf5f94eef65f86830f5f2322815ed9bdc65ea810e95e7eb5e45e55dd315e44fc2d5e42731f5dddf8b85d92aea65d6ce3095d65469f5d1967af5ccf86f05cb7beae5c9c4d915c83c0035c2f271f5c23f0fb5be99efd5bdde3615bdbb5325bc49eac5bc30a835bab66745b95c0945b4b52195b4329bd5b27c56d5b1bc5b95b19eaaa5b0501555ac99c475aa29a525a6dabd059cd7a9d59a00abe592fe16258e58ab5589bc551588361bd58801733587c295358784d5f5802126057fed18057d43baf57c3240c57b81b5257ac9d185778ad84575f98ae56f6006a566c6d8d56241a14
  | 6, 11 => 0x6cdc35856c3110166baff4a66babfd1e6b8a4ae66b3a82126b236f526aedc9e96ac333096aba3bb06aaa51ab6a86174e6a754246697e86996970c4a868f376c368e8229a68aa422867f6d75267e0375f67d673476779442e676affda6714cdb467079a1666a01cda668d81b9661e5a4d6615d3c365f6f3f065d15c496587f4116544bea164e761ca648ae7c56464f101641c024963d49bfd63a68ecd63a014d0632ff44562f5500d62ec636762ebf16262ea2b7662e9b29962a7426b62a434a262a1c84e6293ca5462914146626a6f4f6261c855623c689d623b647d6217294561e0931961df544161c5384d61b0d0eb619f053e61881e42615df69e61589c74
  | 6, 12 => 0x77c197c877aabff17723e7b176dc8b2676b5fadb76228dd075cf903475aa3a50752607e67525276e750f3d0474fd469274f7e83a74d4339c74b8a4bb74abac1d7406166f73dee96a73bf068673bbbba6739b9907736160af735bf1ca7327101372a25ef8726ed762726bf0e371e48a5c71cf9f5e71a02d5d717f3ce47173be1c7146d6977118eb8c70faba6e70ec3ff570e3b8ee70c970a87081da17707d36e7706d57b770670896700b66237001b14d6ff1f0736fcaca4c6f912af36f70385f6f60489a6f5abbdb6ec0e1fb6ea8d27b6e960b166e9571e06dff303c6de298916d7009c46d6d79b36d5c626e6d3e5f306d25f2416d2289e06cfb168d6ce450ae
  | 6, 13 => 0x8411673883f9b03283dc5d8c82f6b6d282e19f2b8278aa61825923218213188b820ef520820a7ce081bb7ce981467b9780412cab8021388f801bec927ffa0b8a7fd3e3c57fadfa5e7f7ad9467f3d1c007f26c42c7f26206d7f00c4cd7eda6ee07ec0e61b7eb842517e9ba30a7e87ba457e5404687df03e177dda9dae7da558687d8d06c87d783d737d61aaf77d5f6ec27d43eb207c9d60517c9a9fe37c96d3767c959e3f7c70d6397c3c0de57c20a1db7c04f4197bf126597ba5df227b57ef157b3cf1cf7acac21f7aa86da77a9c00da7a1210f679804a27797d4218797723eb7975f18c78e695f378e3a1a5788734fb78707f4f784e0d5c782bab9d77caa2d5
  | 6, 14 => 0x90297cdd8fc8fd8f8fab0e9f8f2091ee8ef6cd978ee1cfe98e9a34d38e8abfce8e56ef2b8e44bd458e2e3aab8df967968d7445dc8d0239958c2f83d28c106cfc8c0c7e608c0974818bcc6f168bbf55348b70d0088b6b517e8b60a5a48b122d708aa1a4b88a9f06638a47ac1e8a3c62f78a33d7868a028e2e89e9536789c1dffb89b2d86189accdcd8976375d89673446895f71d3895f0d40894ab99f8940d779891e8f8988ee3d1a887a5639881933cf87dcb18b87bbe839879bef2087378bef8736052f86bcd8c886722e25864220128632aebc8610852585fed1f685faae8b85eed2ac857b7adb856d358c847caaeb846f67528467c5d5844099dc843ff120
  | 6, 15 => 0xa144221da05247f89fe419569fad88bc9fac6e1a9f27a0469ef256589ed75ce79eca8a569eb3cc969e6b2bd79e4dbced9e37cc219e30321c9dfc3e1d9ddef9869da823ad9d91a4a49d914bd69d36d78f9d0b00309c96c6d99c7ceb839c5a60f19c5926f79b9fd8889b82c83b9b78b6b39aaa84a99a8a1bc69a56fd9c99a669559997018e99517d65984aa5f297ae53e5976482379742cf4596ba288396b46e979653e39c95d5717c95d0ca9c95adf8a9959c07b595543433954318da9517672294b09185946cbca3946436199335c645930c7e2692bdeb589252d7909229e00091f95a5a91ce131a915f62d391444c5490f7137890c7e46490abad1d90894e8e
  | 6, 16 => 0xb7c6f2c8b7c4e5d2b7bda33eb77bc560b6ae7049b4fdf23bb46ab1d8b406c824b3826379b33c042bb28b34deb27965fbb1ce6ea1b1bef09cb1b0f06bb13acf93b0d13752b099bdd8aee79589aec93390aea76f62ae2659f8adc53700adc1a692ad59dd11ad16e4bcacf2c12dac20b9a8abfad364abd89bcfabc76097abb65beaaaec6719aaca9cf5a9ebf5aca9daf60ba9c53e12a9c345cda9b6b65aa97fdc9ca9042a8da8b65f5ea85399c8a821683ea7a8eabea79243bda72d0338a61e29bba53e9d11a4e5d1d2a473535ea457292ba4136d8aa409bb1fa361e593a341247fa2ee7c7ea2e2391ca2c31652a2b643c1a2affd2ba226e891a193dd18a16298a7
  | 6, 17 => 0xd7cec77bd7c51babd77936eed7752be8d690b42ad5f71c95d5dc0b8ad5b38e94d565162bd5418914d51b03c0d45275f4d422a2b8d2ff738ed20c5ef6d0db254fd087dc06d05b06c9cfdf58d5cf9e481dcf23b89ace773a63cde2c543cdc01a4ecd0bcf90cbb015e0ca7853b2c97eb36ac8587351c84926e9c7ec128fc7c05dbcc755a51ec68cdf79c5db468ac5b909fec592f9ffc5284014c46cb9e6c46af570c41e0110c34dfb24c311728bc250841bc238f67ac166af9bc0ce2a52c0cda902c04c2f52bfab01bcbf6241b9be7bc8c1be6d90e1be511153bc87e257ba9a29b4ba3f34a7b9e46244b935781ab87a1b3fb8500ddbb8128eeeb7e764afb7c989fd
  | 6, 18 => 0xfffef875ff4ca359fe52e088fcfec1c4f875b092f6d4fadbf65593e9f4cc952af1bd9b70eeb92beaee50c235ec2b2b7fec247041eb8277ebeb723cdaeb5c033beaf565ffea6f6909e9efb04ae9ebe518e864e0f4e7e640a9e7d5a21ae5ad399de57a5093e41ee6a5e30d13cae29ca457e20aab16e0e975aae047e619e03f83cee02f75e6df9de55edefab73adde2f749ddc973f5dd305afcdd2682dadcfdbc3fdca63563dc0c9e4edb64f059db58683ddb073209dacceb07dab64b1dd9e2d600d95a65a3d9112f75d8916628d85d07aad7ed8b4b
  | 7, 0 => 0x3c2e94203bd77c403b51b5003ac224603abc97403a44c36039accd9035ea72a035a89b9034d0a2a0340b1c9033b016d0310e3ae030fb9cb030e6d5b02e5144402d4765902d14a2202cd4b490297dd02028571c10278fe44026d9fc20269a966025cbf040237e2890234002602319134022f20ca022beda2022ae010022ad7e00224d15b021b54c50200d1f901fdbdd001eb64a501e7750001cba3d401c9e91201b519c701b4661001a652eb0197abd40197615b0191295e018f86ce0177624f01722b62016e6ba1016840200149e1270146891f012f5c8900daf8f000d8424500d43fb0009869ce0084bf5e007a367e0063290e004ee1c1003b0adb002e01eb
  | 7, 1 => 0x7ddee4807c668da07b093250779746507536cbc0750ebf5074a609507347ee8072c597806effed306ce249706ccf79f06c355d506aa035006967026068ce9a406864858067f5423067a710506787ab3066d4dd206520e3a064c614706239bf40610549a05fe513205f9d31705ea5b8f05d1cf8e05c8abb905c0a51505bebe8205ae41d00598ea4f0598ce470587e53a057639c4056def21055de4cd0549cfda054420de0520fbb2051f3747051b6ffa0502b57404fae78c04bdb6cf04ba246004b6c63c049ff4040491a09204887fe704851d63047078c9045b01ae045944c4044953d004430eef0434f8930426c446040f308603ffc62103f5d27503c43ab6
  | 7, 2 => 0xc961fdd0c835cb50c811a4b0c80f2190c6122900c55c0050c4da9780c1fbd4c0c1e98c90c1244930c0ace360c0824ce0bdcf0660bdc68c60bcce8d10ba510cf0b8e3bd40b4fd19b0b4085d50b33509d0b2fca420b006faa0afbc18e0af822960acbec790ab4da9b0aaf0f400aae89de0a9f7f4c0a9238d00a8e4aa60a8d993e0a8d848b0a7061ba0a562c3b0a2d097a09f7461509b48c5a09ae89cb098fad670975065e097050d8094d632f094b3c8b092013a40908957508fa529f08f576a908ebb1c008dc7c7b08da189708756925085d89430857763f084e16d808447251083e49ed083b7bbc0821ca5f0801452607facc8d07eb8bf307e87a5607e57c6a
  | 7, 3 => 0xfade5b40fabff960f9a793f0f8f23080f7dd02b0f7c57f30f79a0070f63c1eb0f5c96ea0f3399170f331f140f3305970f1f0a080f03898e0ef8f9200ee28b4c0ed851590ec5d2410ec245a40eb7a5e40e896bde0e78c1b70e70cb270e68e1d60e5bc9c00e57dd030e4a42ea0e470fc20e40cae10e3d78d40e3bae7c0e3a42830e3849a90e382d060e3768370e30ffd30e28d8600e1a86fa0df79dcd0de2d2410dcc66fb0dac3e9a0daa3f170da693750d8ca62f0d86dba40d8348e00d781f670d6db9180d6d0fc20d6c1a980d69c8030d67f57f0d4c91dd0d4256410d12e8400d0bcd0f0ce2d0360ce130140cd76b2b0cd38f450cce16ed0cc02a510cb1a89a
  | 7, 4 => 0x1455a1ff144be1ce143703d2142507351421e15d13fd2fb913f0d5f213edd49713e13a6e13cf3d2a13c1f59a13bd5cae13b048af13a4e2e0137f24af1379219c1373f22f1372c250135b206313477c84133de208132b223e1319824c130a7bbe12ccdc6612ca5ad01277596a126ed9b21260916412585942124ff088123dca4f12329b621228b4f2121a118d11eecd7211c5a03611bccb9b119effb6119a090d1195f882117f196c1172c20c114f7cb51123093f1114e85b11066fc810ea2a0610c446d410a58b1e10a3a20710a2a7b61089fdd71083eec010823634106fb970106cab84102e98950ffb37260ff54e100fd2a7a40fd255030fd0113e0fcb1d74
  | 7, 5 => 0x18df1eea18d6af4e18c9954118b7ea3118a7e6f318975c071875ffcf1872a25c186a79361849dc2918472a3e18429d7418415b6a1823078517f1f1ff17b37e4f17a983b51787f8a1176185ea175abc68174c2c5817397ddb1738daf8172edb5116e0cdd616d92f2b16cf221216c3ec7f16b444e516aca335169a56c716992b531695b4001663e955166294c11652c7941643c67216365d81162f14db162e40e1161ca62d15f6b59115ca007815bff2ba15a986b515921b79157a8c30156c22d6155824a21536549c15310c8f152d863415008eff14d5748114bfc8c214bf32ca14a90ba9148e61211489169114868ccc147e6fab147a9d64147314ea145b70d3
  | 7, 6 => 0x1dd45e7b1dcffa031dc421431dbd1c4f1db90d3c1daff8c81dae04a11dad5ce21da6ef341d7d22351d74570f1d1657a91d12343e1d0b20141d05fd111cf168b11cbf714f1cb81eae1c94c9621c84e5271c8315721c5d212d1c540e1a1c2df5101c283ddd1c2502a71c1f10511c1dc10b1be92f8d1be3d1621bd9ebd31bc09ddd1ba6ddba1b8f739a1b7e94571b73b20c1b6d93771b5688da1b42b1e41b37e5c31ad00a271acc83231ab339851a9df5041a8e1b351a84e4be1a61f3671a2f7fdd19f498b919d4b6d819c43f5d19bc3dd319ac813e19a3a8ac198ab186193f62e01930797b1920aa4e191cc5fa190add4a18f60d5318ec486a18e7ee0518df6fc1
  | 7, 7 => 0x222345172200bccb21fd9dba21e50c8a21cc845821c21e0021b9e8f4219f6a9d219a7eaa2168dba02166ec462164eef32158c68b21477d44214387182140ef162135e7f421289ec9212859a621217e71210be07320d6d57620cf5da9208082cd2078aa3a2072713b206dbbff205a50c12058f3742042df772038dafe2029593a2014af7b2014a99a2013f7481fff2c111fd4e8f81fd032151f949af51f7face41f7a36b11f7503561f5e02d51f5da1921f4ee5121f45c32c1f29e86a1f26afa41f03d5951f02433d1eebbccc1ec869201e9b5fa41e89ae6f1e73eddc1e55d3ed1e4b19101e40e15f1e166e5c1e0de3c01e0c44391df911661df5b5eb1ddbf8b3
  | 7, 8 => 0x274fb337274c58e527475e27271f568d271f02e726cc139d26ae38cb26aa1d252699c1fd2684bc14262403e42607f10e25f8d93925bd323e2580b782257b59c6257859f825221c5c251f99502517ff28251798ee2505cd4c24e6513124e32f2824d60b2b24d27e1924cfb93924c95c8724abcc212497c19a2486df6d2473ab9424645cf724642f55245c077d2459756a245638a924536db0244ab970243216092424f49923fad3d623f30f9a23b59c5f23b1a27d23aa3d3023a70eef238c68c723886223237d9557237ca80a235d3d202358737a234739392315167222a8cdc922a0c04e227f18db226fe4b0225b32c0225a7d972247f5e2223e1ff622294b9c
  | 7, 9 => 0x2cd0bd6b2cc88a5a2cc5d7ef2cb759942c797ad32c28d4872c0f2e8f2c0a27d92c0941f22c06da612bf097842bc22ab32b542b0d2b53f0a62b43488e2b3ad81c2b2aacc32b259c0a2b0060202af79fa02a9e8bae2a98e5d42a95cdd82a80367c2a64d6682a3744eb2a2080a62a13841f2a06110729f52f6329c4d607299ac3e529876482298639fa295bbec72958842129382d142922a0cb29218d52291e876028dc24e828cee89328cba02928c7141228b37d2828a41d8f28a0dcd5288dc1682887037b28703706285ab5bc284991fb28278615281f25ba281a8c0b280057d927ba496227a69084279af1f52792c85a2791d41227888f4b2787c08727706e05
  | 7, 10 => 0x32adf21a32a158cd3293e577328d688232826e463281c657327cabc2327887f8325c48ca32306966320dc10c3209d3f231e2ac6731d45e1c31c2b4aa31babfa6319d7372319c7ac33173bee0315d9326314249703129357330dd78db30d3cf8930ae44dc309b6680308dc796306e2d2c304b7899304ac34d304775693033796a301b239c2ff909fe2ff5e1442fd7b8fe2fd0c8bf2fa3b7da2f611e1c2f5943642f4659d62f30afdf2f2811732f04ba652edf3ab42ed6c5152ec8fb942e8e2c452e7c25962e3e02242e2207a12df6655e2df494572df267c12dcf063b2da944e22d988a012d87a40e2d7db8df2d7b937c2d716a882d6b837e2d1506012cfb673c
  | 7, 11 => 0x381750df3813a48c380af41237f7172837d5595737d37b4237c7ccd337b50ad1379b889f3799218a3798e1af377aa12b3772ceeb375eeb7f373c4094372dbaa6371057ab370e41ff36faefdb36f42ac036f0edd136df348236cd95ce36ab16f136979f0f3688eda53668c2193668652d366673c7363bfdcc36348a53360a819b35bcca383583b552357f3200357abdbf3506694334f55b9234e3c5d234d76d8934bbafc934a8d18934869a92347ce367346f6fa6346dfa8d346b376c3467508734373204342174ef341d7fb9341aa60433fda96533e73b1f33b5ccbe33a7a59933779558337332143352e38e331aecbb3305828b32e78b8c32c95c1b32c8ce8c
  | 7, 12 => 0x3ec9ff3d3eaa41833ea6305d3e9ff3e53e760fb73e5c52233e22cbef3e229e4b3e08d2223dfb65573dcf9ce53dbbacb03d7ff4703d78517b3d3cf3543d10a7fa3d0993d03cda57503c8824a43c85447f3c7c20423c5a25a43c56dbfb3c4920a63c34a86f3c0abe833c0343003bf468393bc112c23b90129a3b80c32a3b5a2f653b2b436d3b22fe0d3b07b9423ac6f2c43a8cd6963a84ec9a3a83587a3a8264883a7d09593a74ed063a547b843a47448e3a288cc93a24aa1a39f1096239e8c32a39de3ca039d808ba39bc61df393afded3915867638fe1df738cc36d3389dde2b389ae80138948af43893f152387afa253879e1883843b1d638367c6d381f0518
  | 7, 13 => 0x445a79c144564946445004654433aa1a4429652543f46fa543e4dce743cc207243c19861439ba5a6439480a54381f2c9437ec68e4373c8be435fcfa543591a96433ee33b433bc8b943232af7430df07442fc4cd142f6db3d42e3b17442c9f2c542a31a4a42955698428bad50427d426c42714d944240db334237b70c421cc98941ece13d4198f2664175ff7f416052ce41541f5c414f03a0413f093d412f643f4126cd624122d4784100093e40fcc6c040cf574040bc44c340aecdec409bfd2a4071a28c4061b8be4034da113fdeb2863fc903e23fa685053f930d233f76927c3f4436e83f2faa393f16ac6f3ef0c7403ee55a4b3ee1222c3ed0fbd93ecd23f2
  | 7, 14 => 0x49b1f73e49a27765499937a14990c915497d434549775e20496eee0849568259494c87bf48d3471448d31d3c48c8761e4898d139489020f2488d017548887cd448716d11484f5e01484ee3d7484943a94846332c483150dc482b184d4816a3e448161c62480fd781480fa3d9480d38b34803c7b64800546647e2bd7147d5f00147ce41d147a50440478b528c47760d6d4770e49f474749234744fae0472134e7471883e64705cd0c46fe128246fb81d546e1e20046dc8edc46a68bd74689ca45465f361f465e481c465dd38d46101b4f45f5439545eee5d84585c2514573a332456d63014564f9a4451b1c0244d0f1d544bb10ab44acea7a4481eb89447ab3c4
  | 7, 15 => 0x4fe2267b4fcf68cb4fcc8a974f915e214f8f778e4f71d4154f6d19024f52fcd24f2696394f13cc294f0e09294f036c444ef461ac4e946a6d4e604ea94e4968914e47ebb64e3d00674e2bbaba4e05b19f4df4d91a4de2f5b84dda53ab4dd2686b4dc7833f4d8e30d04d7c82804d39c14d4d197e894d0aadc14cf2576c4ccf31274ccb4d134c96fd504c68960e4c49b7504c43c0724bd9658b4bd18b054ba3be234ba33e134b8838d24b6743674b4c441c4b4399284b2812be4b1e5cb94b1aeb2b4b1ac0df4adf0b444abd67124a7583b04a40014f4a35ad2d4a3320da4a223b764a0ceaa74a0a6c0849fb9e8a49e3af1849c6bfd449c60b8f49ba1ef249b932bc
  | 7, 16 => 0x56a39788568a4a54567a1553565ee87c5654b911561247ff560716b855f671ba55f158c155ed9ebb55e183b655bd998555b754a455b47feb558781a65582290e556df8135549195f5518053854bd50fa54a745455463bde354443089543caefb5431900e542a2885541ff7685413d08053fc1d2153f5064f53f36aa253eaf9ec53d9f36153cddfe653a4373e53a044445369d4e453520f63532e83265320e06f5318b0d852f0ccb052c2731252a693de5294a5b55276fbb452493ae8522506965215754552064a1951cc5d4451b6357651b1af67519bc83b517fdeed512280e45121a501510508405100d810508ec0d6508be4125026bfcd501997584fee39f6
  | 7, 17 => 0x5c739e1d5c7382965c67b0175c65437c5c53e0a15c4d5cd05c48e8f65c401e005c38d1e25c09e5275bfd6a9b5bf8525d5bedcbcb5bdbb5325bb688295ba454cd5b8e86565b67da115b6466ef5b2b719a5b062cfe5ae94c135ae10b165ad3fabf5aae789e5aa1dc3a5a7081345a6e01fc5a6a181c5a636f4c5a5826f85a57b2e65a13edf05a02861a59d01f5659b6410c59809cea596c570c596321b2595e8b15593ca64459347af7592fe162592b443359125ffa5903bea358ac4b1f58a3fa515898f0785892feb05883b82e587d734d587bc5d15851144258216c71580c98f25808e61257fbd6f4579f01275783ff57571e3fe45707ae995706f7b2570157b4
  | 7, 18 => 0x61381ca961115e7f60e0874f60d2c5a360d219f960cf035f60bb405b60a6253360a37819607d5c416079bf686069e45f605bce596034a2616031304f60281a4560277088602380a0601b90dc5ffef9ed5fc76e9d5fc599b55fa3282a5f971fdf5f7410195f6ff9045f6722f35f4804a05f45cb595f2462815f0beed05f05a9ef5efcb9b35ee4ea485ec347775ec01ea55ebf9b155ea1a85f5e8ea4885e8e53bd5e68dbf95e61860a5e4f28b75e3fcaa65e20f4d25e08f0c15e07bcde5dfa40e85df9d9135ddc4ee55dabcd865d92aea65d8ad8995d64b2555d56f4865d530b685d2e950d5d0305365cd5855a5cbe2ecc5cb421b35c9261a75c91a2d65c8fb3bc
  | 7, 19 => 0x67f264f667de180f67d6103f67d463bd679e5750679c444b677064b8670d59476705d3a666fa0d3d66e91bae66e2ed4a66e1b70466dbd92066cf620f66cc9692668d81b966853c24667a999a6666fa0266573a15664e65926643d6af65f2654265c937236572ff8b65687cb865248e646516361e64e707ee64bde7a464bdd36464a7dbef64968de26460629364559dca6452889c643018b164045c0363df1b7563dc4c2163ba234763af31c063a920e463723c7a6370c57e63703c6063320dee62f733df62f01fb562c72a08629c80d26293ca546290831d628dca6a62887c906287ccdc626a6f4f6262ac27625d9dc46174733b616c1b1961589c74613b7c69
  | 7, 20 => 0x6fe3f7116fc95aa06fae8cc16f8596956f7fc3866f612cdf6f5e93596f38a4ab6f256cf66f21a2976f17c5df6ee6d7d06ee427346ebb97206e960b166e7e2aad6e72e3af6e6ddc136e4239d06e17dcc16e0ac7576de95c876dd732286dca2e5b6d8b90256d6507de6d12b2de6cf187d06cf0f4b06ce535506ccebd296cbfa4516cbec5766cbdec2a6cb5f6c46c85067f6c497fa06c3d26fa6c1b39e86c03cafa6baf43206b75bf796b7573746b6bbd6f6b31a3346b06a1006b04926d6b00871f6af912b26abe90186abe13446a9e297d6a5b13fd6a2b09cd69fb3e0169eee69569b4f08e69a78be5693d3cee6918c7606901ef8968cdb71368aff11b689c448d
  | 7, 21 => 0x760912737600233d75ff276375ece11575c28e5375bf315175bb58c975919021753634f4752b59777524415874c0cfb8748a3808747445fd7468f05274667a76744b233c743615837430af5b742bf2db7407fdf773fe800973db64ff73bf068673b01b407397fe4c73725661735bf1ca73186c61730b142472f6be0072f6397372c45c6a72b5bd0c72ae3fc87273ef4a7263a6e2726342d172628c137259957e72521da37248ee287235a5a0720127aa71ce51fc71cb064e71bfa24371a96798717509e57132d00170fb86b970939b6b708426367081da17707027fc706a2e56706315a47053321c7050db6c701cc981701c6af4700faf586ff3e55a6fece49f
  | 7, 22 => 0x7e87ba457e798a957e6ea0617e6b098c7e2521d37ded56ec7de221a57dcd40a07da6fe7c7d77b4e27d61aaf77d46421d7d43eb207cc1ab0b7cae9bf07cadb4a97c58a09e7c4941047c1eee3a7c08a75e7bf9fdba7bebfb5e7bab56157b9e4d777b7c92507b68b4f37b538db47b215b757b1a622a7afbd9547aa04ff67a7621467a4fe6d07a41a1967a079b4279d7951d79cbff7679368fd27910e0d978ee12a178e3a1a578d5c2eb78d11e0f7892f1bb78662b43785d87997856636b784c39b17834682e7818985b7813a1457810808477f1cfda77caa2d577c71e6a77aabff17731020276cc20487673d9c776624703765fa8b5765c7da27652773a761be1d7
  | 7, 23 => 0x85c4f77c85bd86708591cbce8566f0748541afc0852674108515384f84b5fb7a8480bdee840de2cd83e064f883bf9d3083b886c183b6eebd839bbe0a83821e1a833d806b833a665083229290831739e3831446b882e19f2b82d6c66d82c1dbc282a679f082a64c4a8287561e826544008241e83f8223599281f1d41081ec3fe281dbf78281c8142881b94a2d81a61263819885df81726cd58163f6de814b282d8146296a812fa48b80ecb8e380e1d98080a98418805c76db803cd5628007ec247fd609037fc47fb97fbe68c67fb3206c7f9664af7f8a06e27f892ac07f31a4c37f1f214d7f19fde47f1508797f13be477f057d277eea4a887eaad6a87ea3ecc2
  | 7, 24 => 0x8dee47998dd8f0db8dc528b18dc134838d9979fc8d7e1f098d0910be8ce4d9ea8c9949928c660fa48c6137e28c0d273b8b73e7308ad2e56c8ac503588ac1d2498aa029168a94acb58a830b098a81eef68a47ac1e8a05e0768a02514489f01e6889e33fb089cf5ccf898dbb01897d8e7d89673446895f0d408958c85f893ec09688ffd36788fd51d188fa142488d8d03c88d8c4f288afea8c88a1b4e58897aaeb887a56398876ecbf886864568861aa378833630a87dcacc687d72676877dd330874d6d9a873d1db0871a19df8710fc1d86ec1d6986bcd8c8869fd6348694c4d18693e0338687fedd86237e7f8620345b861697d985fed1f685faae8b85cf672a
  | 7, 25 => 0x965e1c7195fd9b1f95f27fed95b9cc85956d09f39564e8ab9515408494f418e794b8c53694957859940eefb493f47e1693adcbf993ad8a659391d8c1939164d493805e7d935a65da9350e9449350804092ece71192c858fc9215f85b920209e891fbd15991b00efd91a8558f9183b03891815088917bedc6917b2327916d3873914756b0914196309115f49891039db290e6308690ce9ec890cc3ae190cb5e0e906c1d3a906090f0904d8b179034c2d0903157c7901b3d3d90161bff8fdd5d998fdb4c008fc05f438fab0e9f8fa96f598f5fa09b8f570ae98f35b2b08f1a88988ec044658eb334858e8be2818e8abfce8e6b93ba8e264dc38e244ec88e1017ee
  | 7, 26 => 0xa11dee6ba0b32d7da0b03354a086dbdba083d836a01813639fd68b769fbc48a09fac86f49f7cea259f796b1a9f64701e9f5ac9349ef14d789e4f2a8d9e4bd7789e15b6669e02983c9dfa2d2a9d914bd69d71ebdf9d3b16c59d323c729d01b6ab9ce12fcc9cdf288c9cde83579c9d023e9c8d8d399c395c149c353fbf9bfcc0739bdb6edc9bc9c8fc9bbe3e3a9b58c78d9b3fcb0b9b39ec789a2505719a19941f99c12ae7999f5e02998543e599726d0c9952b6ab98df675298c947bf98a6b1ce987b887d987916a298693da898660736984021639834e83e978ff37d9761daab9753830b97424f1496f8379196c33a0096b625ee96a7a054969b6ec6968d47c2
  | 7, 27 => 0xaa37883da94774daa941880ba8fbc58da8ef159ba8af0aeda8add604a8ab7ef9a8a51760a88e34aea85f0cc9a834ddbba831d6c6a824872ca80e6a8aa7f3f862a78bd41ba750ee56a727ad92a6ea20e5a6d55f93a6a63e66a6856890a661d261a6443ba2a5d7344ea4fef5d4a4867bc2a473535ea4729546a4663402a45900fea4552c46a4295c5fa42915b8a405e777a3f8b5c7a3f5bb24a3b39e46a361a76ea33bf427a3242723a2d8df6ba2c31652a2ba84fba2b643c1a2aa1c24a2a90520a2a48c5fa26708c6a24308cea23790e3a224de21a2016fd1a1fcc985a1f89570a1de2220a1dc2441a1c86e9ea1c694f3a198baeda193dd18a17d0541a13b9105
  | 7, 28 => 0xb5b1710bb5a32078b5779c2cb4fe48f0b4fe2a63b4d5f187b4d54b79b49ed24bb48f4924b484a335b4802739b46b94adb3a13111b36f36fcb35f0873b306fae8b2d2a895b26cfd99b249320fb1b0f06bb198d48cb18b32c2b150bd10b1128f85b0c5e3bdb0c4f22ab099bdd8b08e757eb07fdb42b067f670b06353a9b02abe4fafd8bfe1afa21555af67e94eaee6ef2aaed82084aece4e1caec28149aea3142aae93c2e9ae81442eae64ce42ae5d78a4ae2341a8ae0ef580ae04a7e6add76497ad6f3795ad24d484ad1c199faca218c9ac0d21a9ab89b44cab60e860ab5d22ffab489365ab21c2c4aadff6d8aad9ad73aa9caee6aa6fe9faaa4d9d05aa4d8bcc
  | 7, 29 => 0xc207e120c1f8eea7c1ec0e17c1e95167c1e45a51c170b402c14e12a9c1388d55c1065b16c0e0d8f5c0d57899c06e4223c0533ba0c02dc3d8c0130c9cbfd4ff32bf997c7fbf870fedbf1a62d2beb61885beb0ced1be8de401be2614e3be22e022bc7e354abc4a2129bc29645cbbedd491bbeab028bbe42704bbb7ed4ebbb54368bbb41925bba0586abb905b4fbb8d2bc1bb86310bbb7ffa27bb5e49bdbb5d4004bb02114abacb737aba9a29b4ba88853bb9bfcdc2b92b3997b8e8ea5fb8bed246b8a01856b88f76abb88ab407b840b845b81aab99b7a1d600b79db295b786ace5b782ac52b74ac1deb749f525b6c41c3cb6a6843ab686afd0b5c1d7e5b5ba280c
  | 7, 30 => 0xd4006f60d3d30a50d3a0a3afd33d0a80d2eed890d2b9af4ad281128dd2684f7ed1f3036fd1a2f900d1077428d08aa771d087dc06cffced33cfe750e5cfe03210ce70a25ece3e1cecce1862abcda2c50fcda08527cd84f4b0cd7b811fcd217d36cc5b893ecc4a4b6bcc191b61cbd25794ca4936c5ca24d819c9e49618c97eb36ac97d24d2c945e896c914aeeac8e37f5dc8587351c839b02dc780a010c71b2dbdc6fb6715c6e75b74c6835d3ec5d7c782c5be372dc5a1fadcc5333de4c52758adc4f21481c4eac08fc4cc9260c475cca8c46cb9e6c459b73fc446bce7c41c0979c4045b33c3e1cb13c34dfb24c312f614c311a8d9c2a1d1f0c2906984c2740a75
  | 7, 31 => 0xeeb86634ee940a8eee1067baed37748ded32607aea99603ee998f308e95d7b1de946a70fe90926c4e7d23e51e76204e2e6d8293de6ada6d3e6858648e670a714e668f374e612845de5f5dd18e571c1b2e4acc5cae47650abe370170ee353f475e2ec6fd2e2ac2aa8e2317988e22049fce21e5bb5e1f11342e1b05d1adfe8425adf845da3df4421a8de8196d9ddc20f4edb64f059db578565daf3300fda0210d3d9eb3274d924a01fd9010149d89eff5cd81a2197d7d30ea0d7c51c0bd7982294d73cd156d7262b41d6f030aad6165768d613c5e6d56bf668d5418914d4fae6a4d4f1ac2fd4b8f563d4b76b4dd4ac8ac5d4a54406d4661a5cd4096c75d4041240
  | 7, 32 => 0xffa4cd63fe99b856fdb2d733fda3cd63fc19eb1bfb54e5c9fb4212e4f9f5b9eef9ccf89af98c3dcaf8d34998f8b84e95f8a98b75f82e31b0f7f24e64f7d6bc27f76a842ef68bce75f616889ff60fbdf0f54ce8eff4524ad0f401de23f37d2702f30a45edf2bfcea7f19656d9f186a2fef0fda704f070d554f016e4eaef8d26e0eed4153c
  | 8, 0 => 0x12b5b6bc122c844c11e4b934117f8575111d105310e583f8107fec2310333ffc0ff3de390eb7a5e40e793df60d0bcd0f0ce130140cd76b2b0cc835e60c6122900becfe910bc9a7b30b1fa5300acdb5370ab8c1990aaf0f400a675eb309d4320a09c074d0099997f40931741d08ebb1c008743952083a5173082ec85a0820b1fe07baa29c079005a1076b9df507473014074643240739549106fc9d1906fb73360697c630061ada350617a70d05babcd80588a65a055de4cd050e3999048e9be0045c266a0419bb5603bd77c403a7202003990875039086ce02eeac4f02e41be102ba284d0254648e022beda201b929740197615b016e6ba1013143860101f1f2
  | 8, 1 => 0x2bf4ef9d2bda88122b86ab602ab7cd082a3002a72a2246d8297d23b629767f7729092b6b28f9a02128cee89328c867cf28bb72a4285c4d582792c85a2732f2a42649f7a925add76b2550a85e251458342459756a2390929223317c972215779e21a4c6a72168dba020640ac420635ecf2013f7481fcf8acd1f2e6b4f1ecf60e01e89ae6f1e6170631de052241dd9d3ac1daff8c81d5335221ca951811c040c071b7d41671b73b20c1b5222fe1b4d3f551b2d93c11a8610321a84e4be1a816d6b18c7225318c12dec18aaec35189f9fb9185ece5518472a3e18415b6a16e3d3db16146e5d1533ba4b15131b18150ec2aa14e01fcb146ba58e13a53d6b13655972
  | 8, 2 => 0x4820d57c48097d0047e02910478cc9ec4561b8ea453fd8c74425aaaf438f8170437ec68e432ff05341ab5318411bed57411819464034da1140171a6d40108e773fc10d1b3f7bcc053e60a6713dd5d5d53d8e844e3d739dd13c88bab03c2235d83bfafa423bc112c23b0050263adfe42b3a83587a3a7958593a74ed063a547b843a2aa19238948af4383b272637c9c3fb375eeb7f367e2d8c366fe84f3668652d359595c535877dcc34871feb33436081333a65653247f56c3235086e3229bb8f320dc10c31babfa6316f6e0030e024162ff5e1442fdc50ef2fafa8e02f8e8f4d2f16662e2e42e6322df1ca722d0d46bd2d0a40cb2cb759942c0a27d92c064576
  | 8, 3 => 0x5ee842765eb04ac75e5a5d9e5e4f28b75dd0b3515d92aea65d285faf5d0d2eb25ce9d39f5cb83a9f5c099a345b6fb8c25ab09c6d5a6b63795a5e76ae5a40727c59a30e0f5935cc645903bea358a90a655892feb057558e4f573dc8ce56dc861b56b75c3e549d42cf548576945459f7e252f0ccb051f6229451f16b0a5136fe93510537f450d16f5950cabd5150b2e07b4f8f778e4f52fcd24e9130f54e740afd4e2bbaba4d9e35834d8e30d04d7c82804d73fffa4d5aa7734d16b6164d0962354cb10b1a4c84a8664c68960e4c2d78104bfb90ec4bec0dd14bce76dc4b770bf74a4aef8a4a3775da49ea2e4849a2776548be5f6648a7cd49486da4f44846332c
  | 8, 4 => 0x7c4941047c2945ad79ebdca879bb382479942a16791712e277c71e6a77aabff177974a1f76a17677763dd70e75d970d37521ca98751e896c74dea68b7388183c736b7cf172ace9057259957e7216c93c7203962c71774990717615056ef8b9a66ccf6a996cb5f6c46c4220756bf77f8e6b3e00636af912b269167c386901ef89681bd21c6811789567db7a3667a8b2e96794da4f6764cc5166e91b7c66e2ed4a66dbd920664e6592663a3ff765602ca664b7f46264559dca6413d3b063b0c5166346a56263101bec62f1635a62645202624d3f75615360ba60a9e837609fdb1e607d5c416069e45f6034a2615fc76e9d5f8e45915f7a3fc15f6f3a435f362202
  | 8, 5 => 0xa31a4d9aa27d0eeaa1e5e695a17d0541a0ed73139ffe9ec49f0bfbd39d914bd69d70fd509d2f2cc09d2056ae9c32e4659c2bdace9b9bd1129b7bace89a18b1df9885f154987edd2a9840216397cade5a96be7f7a965df89c962178ce9559afdf9558f1de933fa714933170ce91fbd15991c4aa4691b0e21c8f35b2b08dc528b18c737fd38c660fa48b46b88b893a999188a1b4e587cc1e6387766dfb872939d68591cbce8560cba684d8724e846ad76e83df29bd83c1c26e82d603f3828abfd28265440081a6126381327b98812fa48b80ca20f280ab6847809f3ad67f7a16fb7f546e5e7f1f868a7e798a957e0b9a187d68a89f7d43eb207cd795147c7eab26
  | 8, 6 => 0xe98930bce9317c5ce7d23e51e76204e2e60a1520e370170edfc645b2dedee97ada0210d3d890fd71d7a9a9e7d3d30a50d18e7e7ad0ac72aecfe750e5cfe46598cd152cf2cc20cb57ca61fb61c8587351c752dc9ec52446c0c4f21481c4cc9260c3ac9e2fc39ed563c2a1d1f0c1d2ca17bfcfe06fbeb87532bd50a77dbc80e4ffbb70237fba44b8efb9ad9150b8ee932ab7dd4a99b72b7cfbb6f5c38eb686afd0b53c767bb42c17e7b3d702d4b2d2a895b2ae3ab4b26cfd99b249320fb1c31e02af6e2900aee6ef2aae2341a8acf8079cab757b7ba85f0cc9a840e5b1a7f78d4da727ad92a70cbe18a6ce54d5a6a63e66a6a53011a652c231a4729546a4166dd1
  | 8, 7 => 0xfc19eb1bfb2ed2c7f96bd302f82e31b0f3f1549ff37d2702f2bfcea7f27fc3f9f0fafdaced32607aecf4e02febc3dba2
  | 9, 0 => 0xfc19eb1beb4dbe4de76204e2b686afd0b2d2a895a17d05419c2bdace972b607f91b0e21c8f3271f6894c85118591cbce82654400812fa48b6d0235a364559dca56dc861b4d8e30d03fe6b3ad0617a70d00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaa00ffffaa00fff0f0f0fff0f0f0ffaaffaaffaaffaaffffffff00000000ffff0000ffff0000ff00ff00ff00aa00fafafafaf0f0f0f0cccccccccccccccc
  | 0, 1 => 0xff0000ffff0000fff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa3333333333333333ffffffffff00ff00ffffff00ffff0000ffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f
  | 0, 2 => 0xff00ff00ff00ff00ffccffccccccccccaaaaaaaaaa00aa00ffffaaaaffffaaaaffaaff00aaaa0000fff0fff0f0f0f0f05555555555555555ffffffffff000000
  | 0, 3 => 0xaaaaaaaaa8a8a8a8ffffccccffffcccceeeeaa00eeeeaa000000000000ff00ffcccccccc88888888aaaaaaaa55555555ff00ff0000ff00ffffff00000000ffff
  | 0, 4 => 0x55555555aaaaaaaa0000ffff0000ffffffaaffaaffaaaaaaffffff00ffffff00ffaaaaaaffaaaaaa00000000ffffffffeeeecccceeaacc00ffccffcc00000000
  | 0, 5 => 0xaaaaaaffaaaaaaffffffffffff00aa0000ff00ffff00ff00ff00ff00ff000000cccccccccc00cc00ffaaffaaaa00aa00eeeecccceeeecccc00ff00ff00ff00ff
  | 0, 6 => 0xff0000ffff00ffff0000ffff00ffccffccffccccccff00ff00aa00aa00aa55aa55aa55aa55000f000f0f0f0f0f0000ffffffff00000055005555555555
  | 0, 7 => 0xffffffffaaaaaa00eeeeeeee00000000fff0fff0fff0f0f0ccccccccddddddddffccffccffcc0000fffa0000fffa0000000000ff000000fff0f0f0fff0f0f0ff
  | 0, 8 => 0xffccffccccffccff55aa55aa55aa55aaffffffffffff0000fefefefef0f0f0f0ffffffffaa000000aaaa00000000aaaafafafaf0f0f0f0f0ffccccccffcccccc
  | 0, 9 => 0xffffaa00aa00aa00000055ff000055ffffffff00ff00ff00eecceecccccccccc00aa00aaaa00aa00aaaaaaaa00000000ffffffffaa00aa00050505050f0f0f0f
  | 0, 10 => 0xaaaaaa00aaaaaa00aaaaffffffffaaaaf0f0a000f0f0a000fffffffffff00000ffffff00ffffaa00ffffccccf0f0c0c0fcfcfcfcfcfcfcfcfffafffaf0f0f0f0
  | 0, 11 => 0xffffccccff00cc00ffccffccffccffccfefeccccfefecccc5555aaaa5555aaaaaaaa5555aaaa5555ffaaffaaaaffaaff0000000000fffffff0f0f000f0f0f000
  | 0, 12 => 0xfffffffff0f0f0f0fff0fff000000000fefeaaaafefeaaaaffffffffa8a8a8a8aaaa0000aaaaaaaaffeeffeeffeeffeeff00aa00ff00aa00f0f00000f0f0a0a0
  | 0, 13 => 0xaaaa0000aaaa0000a0f0a0a0a0f0a0a0fff0fff0fff0fff0f0f0a0a0f0f0a0a0ffffffccffff0000ffccccccaa888888ffffffffaaaaaaaaffffccccffff0000
  | 0, 14 => 0x3333333300003333f500f500f500f500ff000000ff000000aaaaaa88aaaaaa88ccccccccccffccffffaaff00aaaaaa00ffffff000000000088cc88cc88cc88cc
  | 0, 15 => 0xdddddddd00000000ff00ff000000000055ff55ff55ff55ff00ff000000000000aa00aa00aa00aa000055005500550055cccccccccccc88880f0f0a0a0f0f0a0a
  | 1, 0 => 0xaaa0aaa0aaa0aaa0ffffffcc00000000f0f0f0c0f0f0f0c000cc00ccccccccccfff0fff0fcf0fcf00000000055555555fdccfdccfdccfdccffffffff55555555
  | 1, 1 => 0xaaaaaaaaaaaaaa00a0f0a0f0a0f0a0f0ffff0000fff00000ff55555555555555aaaaa0a0aaaaa0a0ff55ff5555555555f0f0fffff0f0f0f05555555555005500
  | 1, 2 => 0xff00ff00000000ff00ff00ff00fa00ffeeffeeaaaaaaaa000000000000ffffffffffccff00ff005555555555ff55ff000f0f0f000f0f0fc8ccc8ccc8ccc8cc
  | 1, 3 => 0xaaaaaa00aa00aa00ffffcccc00000000ffff0000ffffffff00000000ffff0000ffffffffccccccccfaf0f0f0faf0f0f0ffff000000000000ffffffff00ff00ff
  | 1, 4 => 0xff00fffffffffffffafffaaaaaaaaacccc88cccccc88ccff00ff00fc00fc00ffeeffee00000000eeeeeeeeeeeeeeeeaa888888aa8888884444cccc4444cccc
  | 1, 5 => 0xff000000ffffffffaaaaaaaaffffaaaaffaaff00ffaaff00aaaaa800aaaaa800f0f00000f0f0f0f0fffcfcfcf0f0f0f00000ffffffffffffffaaffaaff00ff00
  | 1, 6 => 0xdd00dd00dd00dd00feccfeccfcccfcccf5f0f5f0f5f0f5f0aaaaaaaaaaffaaffaaaaaaa0aa00aa005555555557575757ff00cc00ff00cc000000555500005555
  | 1, 7 => 0xccccccccddccddccaaaaffffaaaaffff0000aaaa0000aaaa00ff00ff55ff55ff0033333300333333cccccccccccccc00ffccfcccffccfcccaaaa0000aaaaaa00
  | 1, 8 => 0xfffcfffcf0f0f0f0aa000000aa000000fefeccccfcfcccccfafafafafafafafaaaaaaaaaa0a0a0a050505050f0f0f0f0ffdd5555ffdd5555555555ff555555ff
  | 1, 9 => 0xddccddccddccddcc5500550055005500aaaaffffaaaaaaaaffffaaaaffff0000fff0fff0faf0f0f0ffffaa88ffffaa88ffffffffffffaaaaffff0000aaaa0000
  | 1, 10 => 0xaaaaffff00000000aaaaa8a8aaaaa8a8ff00aa00ff000000fafa0000fafa0000fff0fcf0fff0fcf0ffaa0000ffaa0000f0f0f5f5f0f0f5f5ff55ff55ff55ff55
  | 1, 11 => 0xff000000ff0000ffff5555ffff555555550000555500003333333333003300aaffaaffaaffaaff00aa00aa00aa00aaaaaaaaaaaaa0aaa0fafafafa00000000
  | 1, 12 => 0xfffcccccfffcccccf0f0fafaf0f0f0f00000ffff0000aaaaffeeccccffeecccc0f0f0f000f0f0f00fc00fc00fc00fc00aaaaaaaaaaaaa8a8ffff00ffffff00ff
  | 1, 13 => 0xffffccccaaaa88885555ffff5555555500aa00aaaaaaaaaa3333333333332222ffffffaaffffaaaafcfc0000fcfc0000ffccffccddccddcc000055ff0000ffff
  | 1, 14 => 0x33003303330333eecceecceecceeccaaaaaaaa88888888ffffaa00ffff0000eeeeeeeeeeee000000f000f0f0f0f0f000ff33ff00ff33ffffaaff00ff00ff00
  | 1, 15 => 0xfffafffafff0fff0fa00fa00f000f00000550055005555555555555555775577eeeecccccccccccc0011333300113333ffcc0000ffcc00000000333300003333
  | 2, 0 => 0xff55ff5500000000fff0f0f0f0f0f0f05555777755557777cdcccdcccdcccdccccccddccccccddccffeeffeeff00ff00cccccccccc88cc88ff555555ff555555
  | 2, 1 => 0xa0f0a0f0a0f0a0ffaf0faf0faf0faf0555555555550555000ff0000ffff0000fff00000fff000001111333311113333000300030f0f0f0fffff0000ffffaaaa
  | 2, 2 => 0xf0f0f5fff0f0f5ffeeeeccccee00cc00ffaaffaa55005500f0f0f0f0f0f0f0ffffeeffccff00ff00fafaaaaaf0f0a0a0aaaaaabbaaaaaabbfffff0f0fffff0f0
  | 2, 3 => 0x55555555ffffffffeeee0000eeee0000aaaaa8a8a8a8a8a8ffffffffffaaaaaaaaaaaaaaaa000000ff00f000ff00f000fff0ff00fff0ff00cccccccc0000cccc
  | 2, 4 => 0xf0f0fffff0f0fcfcaaaaaaaaaa88aa88fafaf0f0fafaf0f0ffffaa00ffffa000f0f0f0f5f0f0f0f5f0f0e0e0f0f0e0e0fff0fffff0f0f0f0fafaf0f0f0f0f0f0
  | 2, 5 => 0xff00ff00ffffffff00000000ff00ff0000ffffff00ffffff1133333311333333555555550000000055550000ffffaaaaff00ffff0000ffffaaaaababaaaaabab
  | 2, 6 => 0x55555500555555cccccccccceeccee000f000f000f000f0101333301013333ffffffaaffffffaacccccccccc888888ccccccccffffcccceeeeccccffffcccc
  | 2, 7 => 0xcccccccccdcdcdcdfff0fff0fff00000555500005555555555555555555555fffff0f5f0fff0f5f0f0f0f050f0f0f050cccccccc88888800ffeeeeeeaaaaaaaa
  | 2, 8 => 0xcccccccc88008800aaaaaa00aaa0aa00fffaaaaafffaaaaa00f0f0f000f0f0f0ff00ff00cc00cc00aaaa8888aaaa88880101010155555555ccffccff00000000
  | 2, 9 => 0xeeeeaaaaffffaaaaaaaaaaaaaaa8aaa8fffffffffcfcfcfceeeeeeeeccccccccf0f0f0f0f0f0a0a0ffccddccffccddccffeeeeeeffeeeeeeffff0005ffff0005
  | 2, 10 => 0xffffffccaafeaafeaafeaafeee00cc00ee00cc00005500ff005500fffffafafaf0f0f0f0ff55ff55ff00ff00f0f0f0a0f0f0a0a0f0f00000f0f0f000
  | 2, 11 => 0xfffffffffc00fc00ff00ff00ff00f000aaaaaaaaffaaaaaaa8a8a8a8a8a8a8a855555555ffff5555aaaa0000ffff5555ffaaaaaaff000000ffcccccccccccccc
  | 2, 12 => 0xaa88aa88aa88aa88cccccccccccfcccfaaaaaaaa0000aaaafcfcfcfc00000000eecccccceecccccceecceecceccceccc0033003300330033ccccccccccccdddd
  | 2, 13 => 0xff00ff00ff00fc00ff55ff55ff555555ffeeffcc00000000ffff5500ffff550000ff00ff00ffffff0000fffa0000fffafffffafafffff0f0fafa0000f0f00000
  | 2, 14 => 0x330000ffff0033003333333333f5f0f0f0f5f0f0f0ffaaffaaff88ff880005555500055555dddddddddddddddd55445544554455445555555555555500
  | 2, 15 => 0xffccccccff888888fff0ff00f0f0f000ddccccccddccccccf0faf0faf0f0f0f0ffccffccaa88aa885555557755555577f0f0ffff000000000f0f0f0f0f0f0f00
  | 3, 0 => 0xaaaaaaa0aaaaaaa0fafaf0f0faf0f0f0ccccccccffffffff00000000fcfcfcfceeeeeeeeaaaaaaaaffccffccffccfcccf0f0a0f0f0f0a0f0ff00ff00f000f000
  | 3, 1 => 0xaaaaaa00aaaaaa00aa00aa00aaaaaa000500055555555500000000aaaaaaaaaaff00ff00ff00ffffffffffff00cc00aaaaaaaaffffffffccccccccccc0ccc0
  | 3, 2 => 0xffff0000ff000000f0f0fffff0f0ffff0000ffff0000f0f0ffeeffeeffeeaaaaffffffffffaaffaa555555ff55ff55ff5555555055555550fff0fff0f5f0f5f0
  | 3, 3 => 0xaaaaaa88aa88aa880033033300330333ffaaffaaffa0ffa055555500555555000055555555555555ff005500ff005500ffff0000ffff000fffffffffffffff00
  | 3, 4 => 0x223322332233223333333333332233223333333333303330fffffff0fffff0f0fff00000f0f00000fff0faf0fff0f0f0f0f0f0f0f0f0f000fafaaa00fafaaa00
  | 3, 5 => 0xff00ff00ff00ff55ccccccccffccccccff00aa00aa00aa00fafafafafaf0f0f0ffaaffffaaaaaaaa00ffffff00000000ffff0000f0f00000aaaaaaaaaaaa0000
  | 3, 6 => 0xff00ff00ffffff5500ffff000000fa00fa00fa00fa000000000f0f0f0f33333333222222221111111111111111ffffaaaaffffaa00aaaa0000aa000000
  | 3, 7 => 0xffaaffaa00000000abaaabaaabaaabaaeeeeffffaaaaaaaa3333333332323232fcfcccccffffccccfff55555fff55555ffccffccf0c0f0c00033003300333333
  | 3, 8 => 0xff55aa00ff55aa00ffffffff0000aaaafaf0faf0f0f0f0f0aaaaaaffaaffaaffaaaaaaafaaaaaaaffafafaaaf0f0f000005500ff00ff00fffaf0faf0faf0f0f0
  | 3, 9 => 0xffffffffaa88aa88ffffff00ff0000005555550055005500ffffffff0000fffff0f0f0f0fff0f0f0ffaaffaaffaaff0055555454555554540f0f0a000f0f0a00
  | 3, 10 => 0xffccffccfcccfcccffaaffaaffaa0000fdfdfdfd55555555a8aaa8aaa8aaa8aa00ff00ff00ff55ffaaaaaaaaaaaaaaffffeeffcceeeeccccffaa0000aaaa0000
  | 3, 11 => 0x5555444455554444ffff00ff00ff00ff0000000000005555ffffffffccffccffffaaaaaaaaaaaaaa00ff00ff00ff00aaaaaaaaaaaaaaaa88dddd0000dddd0000
  | 3, 12 => 0xffffffffee00ee00aaafaaafaaafaaaffffffffffff0fff0fffffffffafafafaccccccccc8c8c8c80000ff000000ff00ff00ff000000ff00ffffeeeeffffeeee
  | 3, 13 => 0xfffffff0fffffff0ffffffffffccffccccccffffccccffffffffeeccffffeeccffffffaaaaaaaaaafefcfefcfefcfefc00ff00ff00aa00aa00ff00ff00ff0000
  | 3, 14 => 0xffccffccffff55ffffff55fff0f3f0f3f0f3f0f3ffffffff00550055fafafa00fafafa00ffffffffeeeeeeee0303030303030303ffffaaaaffffa0a0
  | 3, 15 => 0x5050505050505055555555555550000000000000000aaaaffffffccffffffcc0000ffff00000000fffffff0fff0fff0ffffffffff00f0005555ffff5555ffff
  | 4, 0 => 0xffaafaaaffaafaaaffffffffffffccccaaffaaff00ff00fffffffcfcfffffcfcfffcfffcfcfcfcfcfffcfffcff00ff0088888888aaaaaaaafa00fa00fa00fa00
  | 4, 1 => 0xf000ff00f000ff00aaaa000000000000aa00ff00aa00ff00ffeeffeeeeeeeeeeffffffffffaa0000f0f0f0a0f0f0f0a0fafafaf0fafafaf0fff5fff5fff5fff5
  | 4, 2 => 0xfc00fc00fc00fcfefefefefefefefeccffccffccffccffcccc0000ffff0000eee0eee0eee0eee0aaff0000aaff0000f5f5f5f5f0f0f0f0f5f5f5f5f5f5f5f5
  | 4, 3 => 0xf0f0f0f0fffffffffafafafafaf0faf0ff00ff00ffaaffaaaa00aa00aa000000f0f0fff0f0f0fff05550555055505550f0fff0fff0fff0ff050f050f050f050f
  | 4, 4 => 0xffffffffffff00ffffffccccccccccccffaaaaaa0000000000000000ffffccccfffafffafffafffaffffaaaa00000000eeffeeffeeffeeffffff5555ffff0000
  | 4, 5 => 0xeeeeececeeeeececaaaaaaaaffaaffaa0000ffcc0000ffccf5f5f5f500000000ffffaaaafafaaaaaaa00aaaaaa00aaaaffffffffffeeffeeffffaaaaaaaaaaaa
  | 4, 6 => 0xff00ff00ff0fff0fffff0000ffffff000000222200002222555555555555ffffffeeaaaaffeeaaaacc00ff00cc00ff00ffffaaaaff00aa00eeeeeeeee0e0e0e0
  | 4, 7 => 0xfafa0000fafafffffafafafafafaffffeeeeffff000000000000ff000000a0a0aaaaa0a0aaaaf1f1f1f1f1f1f1f10000000033333333fffffafafffffafa
  | 4, 8 => 0xfafafafafafa0000ffffffffdddddddd5500550000000000ffffccccffcccccc00000000000033330000aa000000aa00cccccccceeeeeeeefafafafafa00fa00
  | 4, 9 => 0xfffefffefffefffe00000000ffffaaaa0101010101010101fafafafafafaf0f0ff00fc00ff00fc00aa00aa00a000a000fffffffffffffcfc00ff00cc00ff00cc
  | 4, 10 => 0xf0f00000ffff00000000000003030303f0f0f0f0f0fff0fffffffffffffcfffc0055005500ff00ffff00ffffff00ffffffffffaaff00ff0000000f0f00000f0f
  | 4, 11 => 0x11111111fffffafaf0f0f0f0ffffffff0000ff00ff00ee00ff00ee00ffffff00f0f0f000ffffffffffff5555aa00aa0000000000ee00ee00ee00ee00
  | 4, 12 => 0xffccffcceecceeccfff0aaa0fff0aaa0ffaaffaaf0a0f0a055005500ff00ff00fffffffffffffafaff00fa00ff00fa00ffffaaffffffaaffffffffaaffffff00
  | 4, 13 => 0xfffffffffff0f0f00000000000aa00aaccccffffccccccccfff0fff0aaa0aaa0ffffffffffffaa00ffffffff00330033ffffffccffffccccffcceeccffcceecc
  | 4, 14 => 0xa000a000a000afffffffffcfc0000ffff55555555555500000000fff0fff0fffffaf0fffffaf055555555444444440003000300030003f0f0fafaf0f0fafa
  | 4, 15 => 0xfeccfeccfeccfeccffffffffaaaa0000ffff0000ffff0f0f0000550000005500ff00000000000000fffffc00fffffc00cc00cc00ff00ff00cceecceecceeccee
  | 5, 0 => 0xffffffff55005500ffff0033ffff00330000000033003300ffffff55ffffff55eeeeeeeeeecceeccfffff0f0f0f0f0f0ffffffff00aa00aaa0aaa0aaa0aaa0aa
  | 5, 1 => 0xfafaf8f8fafaf8f8fffcfffcfffcfffcffffffffffccccccfffff5f5fffff5f5f5fff5fff5fff5fffffffafaffff00000000eeee0000eeeeffffddddffffdddd
  | 5, 2 => 0xffffff00fff0ff00fffff0f000000000f0f0f0f0fafafafafdfdfdfdfdfdfdfd000000000f000f00f0fff0ff00000000aaaabbbbaaaabbbbffffffff000000ff
  | 5, 3 => 0xffeeffccffeeffcc0011001100110011ccccffccccccffccffff0000ffff55558888aaaa8888aaaa555f555f555f555ffefefefefcfcfcfcccddccddccddccdd
  | 5, 4 => 0xffeeff00ffeeff00ffffaaaaffff8888fcfffcfffcfffcff0000ffaa0000ffaaffffeeeeffffcccc0000005500000055ffffff00ffccff00ff00ffff00000000
  | 5, 5 => 0xddddddddcccccccc11ff11ff11ff11ffffff555500000000aa00aa00aaaaaaaaaaaaaa00000000000000ffff0000ccccaaaaffaaaaaaffaa0000ffff0000ff00
  | 5, 6 => 0xffffff00fffff000000000005555fffffffaff00fffaff00ff00ff00ff00ffffaaaaaaaaaaaaa0a05555000000000000f0fff0fff0f0f0f0ccffccffcccccccc
  | 5, 7 => 0xffffffffffffffcc0000fcfc0000fcfc0000aaaa00000000ffaaeeaaffaaeeaaffffffff555500000000aaaaaaaaaaaa00000000000f000fffff0505ffff0505
  | 5, 8 => 0xaa00aa000000000000000f0000000f000000000000ff000000111100001111aaffaaffaaaaaaaafffffffffa00fa00ffffaaaaeeeeaaaacccccccccfcfcfcf
  | 5, 9 => 0xff00ffaaff00ffaafffffffff0fff0ffff00ffffff00ff00fffffffffefefefeffff000000ff0000fffffff0ffff0000aaaaaa00aaaa0000ccccddddccccdddd
  | 5, 10 => 0xfffffcfcfcfcfcfcaaaa00aaaaaa00aafffffffffffff0f000ff00ff00cc00ccfffffcfcf0f0f0f0f0f0f0f0f0f0ffff0202020202020202ffff1111ffff1111
  | 5, 11 => 0xfeaafeaafeaafeaaaaa8aaa8aaa8aaa8000055555555555500000a0a00000a0aff00ff00ff55ff5500000000ffffff000000ff00ff00ff00a0a0a0a0aaaaaaaa
  | 5, 12 => 0x55ff55ffffffffffeeeeccccfffffffffffafffafffcfcfcfffcfcfc11001100110011005454545454545454fffafff0fffafff000000000000000ff
  | 5, 13 => 0xffffffff00ff00000300030003000300fe00fe00fe00fe00eeeceeeceeeceeecff00ff00ffffff00aaaaaaaaaaaaffffffffffffffffffaa0000fff00000fff0
  | 5, 14 => 0xff11ff11ff11ff11ffa8ffa8ffa8ffa8ffffffaaffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x900608c000894040501703821500c2005c0e07d404078170381d5028090380007140305c0e06c1a500c090640e00141805c0e0340c502c0a0580e05540b0501303800502c0a0480004541003c0e0000d50100f0380d03140b02809000085010070180500140400c02004005
  | 5, 0, 1 => 0x2c0a01800035404038000cc26502c0a0000d0c940e0000d0a031502c030580e0c140403c0e0002f50b8030580e035410090060001150100705c0e0a5403038000542d500c2c0382b05540b00c160a80e501007038290a14030640e00015505c0e0002709940b02825038005
  | 5, 0, 2 => 0xc170381a0314030640e0340c502c09038000dd40b0283d0000d500c170383c06940b0783b0380d500c17038000694030640e0000d50103a0d00e001403038000682850100608c000e540403c380000d502c120000d0dd40e0000d0d822502c0a0d40e03540b00c34004005
  | 5, 0, 3 => 0x1240305c0012140b028230380050100e0340c0d940311c190380d500c0e000270a140400c001180851141e05c440354030640e0ac0d510c070140e00141805c0e00042502c0a0480005543f00c1710400502c0a1000e03543f00c1700400500c020383e0014040900608c0c5
  | 5, 0, 4 => 0x1144d0d40e03541001c050380050100f0380004544900c5005c0051144f0140e00141001800034395010170382913940400c0e0cc0c502c030d4250394040180f0000d51144d0940e00140400c0e000335124170040009944900c050384c500c0e0002d12d4030080e06c4a5
  | 5, 0, 5 => 0x5c0e0005b08940316819038005090060000d16541005c5800057505c0e000560c540401c17154295040400380d0e5454078171440d50105305c0e0a540401c170a40851145205c510354041000f0380d5040240180d03140305c010001a5060170380004540403800118265
  | 5, 0, 6 => 0x60170380003544517c5e0380d50600e0000d0a140401c171740e50100303800119403038000442d502c0a038000c140f0380003422502c0a0a80e00141703800044315010170385c03140305c00068085
  | 6, 0, 0 => 0xb1ac170380003580001003018170001160000400c6a05c0e0358001a40305c1b128086000041a0170382903580019c0319817000116000040281605c0d021800040030380d0302860000305c650380008980000c20038000341c60006400c170380012980000c2305c000202260000405c0015c08099800010170380018c2660000400c621840e00180000c1718000034226
  | 6, 0, 1 => 0x400c3505c0e045800010030080e1e40d60000400c00034780a1800010170380d1dc2660000400c6d1d8000458001a403004001282860000409075038001d18000100305c0e1cc0d60000400c7205c0e0018000100305c0d030486000451c4170000d0218000100305c0e1c01160001405c6c0006f089800010030000d1b82860000b0286d03800035800010031b00d030286
  | 6, 0, 2 => 0x405c5800011099800010170380d2102660000400c831781703580000c17038000688260000401c17038291bd80005c0d030080982260000400c2305c010018000100305c810381160000400c170e00015d8002000305c0e1fc0060000b00c161f80e0458000400305c0e0340c6000030140e0007d089800010030a8170380060004503800034281f1800010030007b0207a6
  | 6, 0, 3 => 0x8600c170380004580001017000150202660000405002038001bd80000c000348e0a022600004234170380d03180001003230170380060000b00c160240e0358000100a038000342860000400c170381b22d8000100a2281703800600004224000342809980000c170640e0000d60000400c170388803180012403058170380d6000040e8170380021d8002180305c850000d6
  | 6, 0, 4 => 0x671ac1703800035800260030380d0309760000400c061000d0a1800010032580e0000d60003f00c17038001298000109505c0e000266000031f80003408071800010030382b0342860004d05c0e0000d2518000100305c000347860004524c170380003580001003038002482860000400c00034282458000100305c550001160000400c0e2400d0a18000100305c0023c086
  | 6, 0, 5 => 0x400c0e0009f0a18001149e05c0e0001160000400c40034080a180000c17038000342d60009d05c000340827180002c030800e0001160000413c030140e00180002817038000341c60000e000110a02608980002c031f80e000886000040900608c1700180026c030800e0342860000b00c7e1b00003580001003038000a03060000400c172680d0318001149903800034286
  | 6, 0, 6 => 0x400c170380024980002c0303800054a760000400ca6038000a1800010170381b0442660000305c000348e0898000102505c0e0002660000400c0e2940d0a180001003178a40380d6000040907500011021800010030440c0202860001e00ca305c0e035800010170040d0302660000405c890000d0998000100305c0e288a160000400c0e034a00a180002c8d1f80e0000d6
  | 6, 0, 7 => 0x305caf038000458001a40400c0100028600017038002b82608980001003018170440c600049010032b40e001800124030147e0380060001703800044260898000100305c0e0003060000400c17038002b1800040241d40e0340c6000172ac000342608980001003038000344660000400caa1001703580002c0400c160381560001703800034a9251800010032a0001ec086
  | 6, 0, 8 => 0x400c500000d0a18001144d1780e0000d60000400cb90380d0a180000c17038002e02260000400c5e038b70358000100305cb60040d60000405cb50001109980000c0e000b40a02260000400c17038002cd80004003018170001160000400c17038002c98000100305c0e0009f60000400c5e2c40e04580001003038001f44660000400c17038292c18000102400c06000116
  | 6, 0, 9 => 0x400c060d000035800010173100030c2660000305c00044c208980001007100170380d60000400cc105c0e0018000106b05c000340860000400c17160003018000100305c0e2fc0d60006905c0e0f8000998000100e000be0a0bd60000400c05038002f18000100305c0e044bb60001000c17000110218000100305c0e0a48760000400c17038ba15d8000100305c34038296
  | 6, 0, 10 => 0xb00c2a1f80e00180001005038001ec26600004038001bc282c180002c0a05c0e0001161140400c17004001edc0000c17038002d0226000040280e0340c0a180002c031f80e1cc0d60000432817038001bd800324c805c0e0004a60000431c170000d099800010160380d0a02660000b00c7e00011021800010070140e000c660000405c0e0000d16d8000100305cc50040d6
  | 6, 0, 11 => 0x400cd3178b1035800010243480e0007b60000400c172ac000458000101605c0e0342660000405cd10000d0998000100305c85000116000030241700008089800114990380d0302860000400cd0038cf339800010241d40e0ac0d60000400c17000cd0218000100305c0d0307860000400c0e0002f0a1800010cc05c0e0005760000400ccb05c0003580000c0e0000d0a0596
  | 6, 0, 12 => 0x690100305c29021800010030380036cda60000405c0e0006f2c18000100305c01000d960004501024018000358000100305c0e2e8156000040b00e0000d0e580000c1706c0d020226000451c417038000458001a4173600e0002660006905c0e000d7099800010170380035826600004090d50380003580001017184d40380060000400c0e1e40d0a1800010172240d030266
  | 6, 0, 13 => 0x400c170380038580000c4005caf0380d60004005c0e034260898003800e0000d37c2260000405c0e0a41109980000c1703800300226000c90100305c01001800010de05c003740860000433017038290358000100305c0e0002f60000305c0e034dc0898000400a05c0e0000d60000305c0e0000d1658000100305c0e2480c60000400c170340c2458000100305c44000116
  | 6, 0, 14 => 0x305c00034e30898000100700c170382960000300400034280898000100305c0e27c0c60000400c2c0380015d80002c030942c0380060002e00c7e0380003580001075038000bc39600004028171b00003580001014038001bc2860000400c051840002180005c0e0440c0982260001000c170382b0358000100305c0e03030600003178e20380d08980000c1205c00044226
  | 6, 0, 15 => 0xb00c7e038000c18000100305c0e034ec6000030380018c280898000108d05c0e0ac0d6000043ac17038001bd8000101e05cea0381160000400c170382b221800010033a4170380d60000405c0e0000d3a180019c0400ce705c0d600010090050380003580001017398000342660000b00c7e0380024980001017038002f8e560000400ce405c0e045800010d205c0e000b06
  | 6, 1, 0 => 0x400c40038110a180027417038000449c60000400c17000113c9800010060000d0a0266000040902c03800035800010031780e034f160000400cf00380004580002c0a00c160380d6000043bc0305c0e2898001144d0140e0000d600004050d2038000a1800010030582305c0e60000405c00034320998000100305c0e000ee6000031f80e0001107180001003038000a0ed6
  | 6, 1, 1 => 0x409075038000bd80000c1700057020226000241d40e0000d165800010de00c170040060000400c170380d3dd8000100305c0e3d8f56000000100705c0e0a5400010050387b030266000031002305c0e0898001240305c010007b60000400c12014001ed8000100334c170001160000400cd003800339800010f40140e0007b60009d05c0e000ae2718000101e05c0e3cc0d6
  | 6, 1, 2 => 0x400c05039011ed800010030190005c0060000328c05038001ed80000c0e034282102260000405c01000262f58000100305c0015ce360000400cff3f8000358000101805c0e0000d600067198170000d0998000100305c0e000fd60000400c17038003f18000100305c0e3ec1160000400c170380d3e9800010f905c0e034f860000401c0e0006f0a180001017038be030bd6
  | 6, 1, 3 => 0x401c17038001bd80000c170380d1dc2260000400c170382f03180000c170380d0305960000400c380000d0a18000100305c2b0440860000400c0e36c0c369800010170386f030b060000400c17038a24158000100305c0e4100d60000400c170390303580001003400170000860000400d02038001ed8000000b028160380d50000400c4005c0e0458000100a05c00044086
  | 6, 1, 4 => 0x305c58000110898000380003428430226000040500e1bc0c0a180019c040910b0000d60000400c0e0350a0a18000100305c000350960000442017038001bd8002000341c170380060000400c170040015d8000106b05c0e0001160000b0587e0380d0998000105200c171440d60000400c0608c000a18000103505c0e0342660004526417000110218000100341800034286
  | 6, 1, 5 => 0x8605c0e0000d099800114040903d0000d60000305c00054080898000101400c174480060000400c170380044580001007348170380060000405c6c0006f2c18000111042c170001160000400c8305c00045800010030000d43c286000040143403800099800010031940e0002860000400cad0007b0218000100305d0e000c360000400c17038004358000100308c00020286
  | 6, 1, 6 => 0x400c17450000358000100334c4005c0d600004090401d40e04580019c03080171440d60004900c170383e001800010241002305c0e60000b0800e0000d099800010240b00e0340c60000400c170380d4298000100305c010a40d6000041d4380000d0e580019c0305cd80007b60000400d1303829035800010141b0001bc2860004519c241b4000358000100305c001ec486
  | 6, 1, 7 => 0xb0507e038001bd8000100305c010001560000400c1745c000358000100a05c0e0003060000400c170391603580000017038000343150000400c05160001ed80000c170381b0442260006900c0605c001298000100d030080a0266000100902c0380003580001003454170380060000400cd0038ce0318001a4032a0170040060000405017038001718000100305c000350f6
  | 6, 1, 8 => 0x172bc0e0000d09980001003480000342860000400c171040015d800010030140e1307b600004018170340c0998001a40305c0047c0860000405c0e4780d3e18000100305c0e0011d6000451342c0380003580001017038cf0442660011c00c170380046d800010031b51a0001160000305c0e0f80020980001003049190000d600004050d205c0e0318000101703918044266
  | 6, 1, 9 => 0x400c000348e0a180000ca305c000340860004905c0e0004a0998001240305cd80380060000405c0e034bb0998000100705c0e1bc0c60000400c17488000458001149905c0e0009f60001000c4005c0e0458000112105c000342660000400c0e2e80d0a180001017004001ec2660000400c05038001f58000105e2c40e0342660000400c1605c58035800010f405c00034086
  | 6, 1, 10 => 0x1703800128262098000100305c380340c6000693300305c010018000102442c510000d600004038000442809980000c173600e0008260000400c170012602180002c030d42c0380d60006900c17038000698000100305d250008760000b1f800034080998000103d05c000342660000449017038000358000100305d230000d60000400c050381b1ed80000c173100030c226
  | 6, 1, 11 => 0xc19038000354000101703800044266000040900e0000d0d980000c17038003582260000400ca80380015d800010033400e000db60000b1ac5e038000358001140405c580005760000b010030d40e0358000100308c1703008600099038000342825180000c17344000342260000405d270000d09980000c2305caf0380060000400c0608c1703180008c1703800098226
  | 6, 1, 12 => 0x102401823001400040241000e0000d60009905c0e0000d2518000100305c0e000b8600004038001ec7a0998001a40305c4a0300860000305c0e0a4110898670100305cd40007b7000040592905c0e0358001140405c5d0380d60000405c440000d09980000c171f80e0ac1560000400c17038004a18000000305c0e0001a50000400c171840e0a58000100308c17038bb6
  | 6, 1, 13 => 0x400c1605c0e15d80001003039310342860000305c0e4c00d08980000d2f0000d0212e6000040900e000114b5800010170380023c2660000409075038ba0358000100305c00044c260000400c170380d4b18000100305c010001f60000000c0e0000d0b540001003024000202860008000c0e0012b0a1800010030140e1f40c600004050170006f1e18000100305c0e0012a6
  | 6, 1, 14 => 0x30380d1c02808980001003094020380060000b0281205c000358000101400c170004860000400c0905c00021800010030140e0a47b60008000c17038004ad800010400380d0a026600004050170382b1bd800010030380d3702860000400c170380d4d1800010030348e030286000044ccd2038001ed8000400305c0e4c80d60000400c0e0007b1198001f80e0000d0981c6
  | 6, 1, 15 => 0x400c174e8000458000100305c0e4e45760000400c170380d3718000101605c0e0343760000400d381001703980001003018170013760000400c170393603580002c030f42c0000d6000042a00e0007b0998000100346800035356000670500305cd8001800010030181706c0d6000030140e1ec0c08980002c17038000343760000434c170000d0998000100e0440c0a0266
  | 6, 2, 0 => 0x400c050d00e06d80004017038000442660000400c5005c001ed80001003004000342860000400c1605c0e055800010170ac0d020266000040913e038000358000100305c01000ce60000405c0e0013d0998000100305c0e0013c60005400c17144000358000100305c0e0003360000400c4040017039800010f405c0e000116000043800e0000d37d800010034ec17000116
  | 6, 2, 1 => 0xb1f80e000110998000100705c0e0014260000400c170380050580005c580000d0982260000400c0015c080a1800010030380018c286000040501700400099800264170380d0309460000b00c2c038000458000100305c0e4041160004301c170380003580001003100230382860000328c170380004580026003039400000d60000400c170393f0358000100e000cd0a0266
  | 6, 2, 2 => 0x400c17000570218000100305c010007d60000400c05039471ed8000100305c0e2d00c60000405c0e000cd09980000c121f8000341c60000400cd20d00e00180000c171540003422619c4900c6d05c00035c000100305c0e0014660000400d45038000a18000100305c000454460000400c023100e00180001003179430340860000420c170000d09980000c050d00e000226
  | 6, 2, 3 => 0x10038000342837d8000101405c0e1e46f600004090750000d38d80053403080170380d60006900c4005c0e1298001a40405c0e0a4266000170381b034260898001240305c0e5300060000400c58000110a18000100305d4b0001160000400c0e03428211800090750000d0202260000400d4a05c0e0358000100352417038a16000045201703800035800010030a40d020286
  | 6, 2, 4 => 0x43800e0340c37d80000c5e2c40e0342260000400c17038c00318001a40400ce405c0e60000400c230d00e001800010030484005c0d60002400c060000d0898000100305c0e0347760000b00c091f80002180000c0605c0d0302260000305d500000d08980000c170394f0002260000409061038001bd80001003000150202860000405c58000570998000100305c0e0014e6
  | 6, 2, 5 => 0x400c0e0007b551800010241d4010000d60000405c611b0001bd8000100354c2305c006000451c41716000035800010030140e0009f60000403800034284318000100339c170381160000b0280905c0e0018000100305cb533c1160000400c1205c1103180000c17004001ec2260000400c171540015d8002180305c0e0005760000400d52038003398000100302417544006
  | 6, 2, 6 => 0x400c5e05c0e07d80000cab0000d0a02260000305c0e0001a129800010241d40015c0860000400c170384c0458000100705c0e0a40d60000400c0e06c110a18000100305c000540860000400c25038000a180000c17038000355760000400c0e001560a1800010031780e5540d60006900c170380046d8000102401875000576000034bc0e000114b98000100305c0d030e36
  | 6, 2, 7 => 0x400c1715c0c02180000c17214000342260001000c17004000358000100305c0e06c1160000400c170380056980001003094170380060000400cb5000110a180001017038cd0302660004517c170380003580005c0e000570982260000400c170e0000bd8000100305c580008f6000670101405cd400180001003038001f47a60000409159038000358000100356017038116
  | 6, 2, 8 => 0x30247e038000718000100305c0e5800d60015f010031780e03580002c030800e0001560000400c6d578000358000100331c0003428600004090751600004580000c170380057422600004400170380009980001003514170380c6010032a01703800571c00010033100030c2860000400c01000db0a180001003008000340860006900c0e0f8000a1800010170380056c266
  | 6, 2, 9 => 0x1140305c0e0f8001edc0001003344000342860000400c17039620358000100305c01000db60000400ca8038001f580000ce405c0e0342260000400c6d178e20358000402405c00034086000042b40e0007b09980000c19038000341c60000408c0e0002809980000c00034283c8226000100900605c00035800010033880e0356160000400c172d40004580005c0e0a40d098226
  | 6, 2, 10 => 0x40280905c000218000100305c0e0acb460000400c05038001ed8001a40e0004a0a02660000305c0e0f0110898001144d05c000340860006900cd8038000a180001003038003582860000400c172140015d80019c1e00c175900d60000400c1703800069800078173a80e03422600004050170386f429800010030140e58c7b60000400c160380d0a1800010030640e0000d6
  | 6, 2, 11 => 0xc900c170383e0018000100305c0e000d660000b00c7e000150218000116905d680000d60000400c170382959d8000100305c0e5980d60001703800594260898000100305cd10000d60000334c170000d08980000c0e0440c0a0226000040780705c0e289800040241b40e0000d6000031000e034280898000100303829044286000451c4170380015d800010031000905c0e6
  | 6, 2, 12 => 0x400c00034280c980000c4005c0e0342260000a05c00034080898000100305c0e0a41160004900c170384c0358001a4170380047c266000035b417038290358001a40400c171740e6000045b0170380037580002c0a05c0e0001560000400c0036c8e36980002c03038000356b60000400c4005c0e4dd80001017038000356a60000400c2505c0e0318001a41703800128266
  | 6, 2, 13 => 0x400c172d411031800010033c00e0005760000400c17038005cd8000100305c0e5c97160000305c2b034080898000100305c0e0017060000305c0e2b80c0898000000305c0e0002750000305c0e0013d0898000101703800044376000040501305c0e001800010035bc0e0000d60000400d6e05c0e0018000100305ccf0340860000400c17480001ed8000400309417038006
  | 6, 2, 14 => 0x400c8a05c000218000100305c0e0a482600004090161d40e03580001017038004982660000400c175d4000458000100305cc430c0c60004900c170394712980019c03198000342860011042c170000d0898000b80305c0e0004a60000400c170000d0c980002c2c038000342660000405c0e4040d0998001240400c17038296000a305c0e0000d099800010035d00e0007b6
  | 6, 2, 15 => 0x6705d790000d099800010580000d0a02660000400c170000d5e18000100305cd10340c60000400c17004002f580000c7e038000541c60000400c0203800045800040030140e0007b600024100750380d08980002c0a00c120000d60000400c350380d0a18000108d05c510000d600004380030180003580001017038000357760000400c4005c0e15d8000100305c0e045766
  | 6, 3, 0 => 0x4048170340c0998000100305c810380d60000400d7c0000d0a1800010750000d0203960000400c3505c0e0358000100705c0e58c0d60000400c550000d0a18002180303800034286000031b51a0000d0898001a4170384a03026600004018750000d0e580000d7b05c0e0004a60000305c580005708980004003058170380d6000de05c0e000dd0898000100305c0e0017a6
  | 6, 3, 1 => 0x45134170380004580001003600000353560012f03800034264b98000101400c170390a60000400c4005c0e05580001017038003642660000400c050d00e0018001149e038000342860000305d220000d0898000100305d220014260000002c0a04800035400010035fc170380d60000400d7e05c000358000100305c0e5f41160006700d3e05c0003580001009038000a0266
  | 6, 3, 2 => 0x32bc0e0000d0a1800010030180d0302860000e0000d0a02608980000c17039850358460000001003038000cd4000100305c0e60c29600004024170380009980001003608170380d60000400c170340c0c980000c2005c0e0012660000400c170ac15021800010170384c034266000040381b0342809980001024100750385760000400d810000d0a18000100301800034396
  | 6, 3, 3 => 0x3400170380008980005c0e0000d0982260000400c170040057180011499094170380060000405c0e0013709980000c170380056c226000100907e0380003580002c031f8000343260004505c0e000112a580004003018000342860000400c17039883658001144f05c0e0000d60000400c010007b0a1800010170380061c266000044cc61038001bd8000100305d86000156
  | 6, 3, 4 => 0x400d9005c0004580002c0a00c090380060000405017004001bd8000100e000570a026600004038000a18f0998000100305c0e0018e60000405cb50000d099800260034bc0e0000d60000b0280e0000d0a18000100305c0e0018d60000400c17004001ed80005c0e001890998c60000400c0e0018b0358006280400c5e0380d60008000c170380062580001003018170340c6
  | 6, 3, 5 => 0x400c170007402180001003038002b82860000b028170380003580011471038000342860000400c0e000110a18000100308c170381b600024038000352d08980064c031f80e0001560000400c1703800649800010032ac000342860000400c6d388000458000100305c002200860004900c170380047d800040030d4170380d60000400c850000d0a18000100305c0e001916
  | 6, 3, 6 => 0xe0340c0a02608980001017038006702660000400c17039630458000100305c0e0019b60000417c031780e035800114990140e0007b60000400cd06680e0018000100305c291ec08600004664170380003580000c170380047c8260019865c7e03800035800010170380015c2660000405d960000d65580001003110000342860000400d9405c0e0018000400705c0e0000d6
  | 6, 3, 7 => 0x4090030180d0318000100305c0e0019f60000305c0e0f04a2098001146705cd40000d60000400c0e0007b1e980002c091f80e0002660008600c17038001d1800010030380023c2860000403800054280998000101e3a80e0342860000400c170380d679800010241d40d0300860000400d9d038001ed800090af1d40e0000d60000002c0a0240e00140001024018750340c6
  | 6, 3, 8 => 0x4900c170384a03180000c7e038000341c60001000c170340c02180001003140050007b6000c900c170381b129800010032b40e0a47b60000400c170380023d800010170380005426600004028170000d0c98000100334c000342860000400c17684000458002740e0000d0a09c60000b1a40305c01001800010030140e0003360000400c176800e001800010030000d0a0f26
  | 6, 3, 9 => 0x400c170381169d800010f405c0e0005760000400c170380d6998000100334c170000d60001000c3d05c00035800010241d40e0001160000400c02038001bd800010170380d5d82660000400c170380d695800011a468c170000d60000400c400380d0a1800010030f4170340c60000400da205c0003580001017038001bc4e6000451a40305c010018000100305c0e0f0116
  | 6, 3, 10 => 0x690103a05c0e00180019c0400c171940060000400c0905c580018000101400c01000286000040080e0000d0998000106b03800034286000046ac170380009980000c1703800045aa60000308c170380c08980004003038000442860000400ca8038001ed8000100305da10008f6000456a4170380d031800010030ac0d0202860000305c0e1280c2098000100705c0e001a86
  | 6, 3, 11 => 0x452643505c0e03580001003015ad038006000040500305c0100180026c03080170340860000400c17000080c18000101205c000343760006700c17360000458000400305c0e0001160000400c1205c290358000100305dac0000d600004090750380023d8003249905c0e001a860000400c17000111218000100305c0e0013d600003160000342808980000c1752c00034226
  | 6, 3, 12 => 0x400c17038116cd80002c030b00e0001560000400c17039010558000100305c0e509b260000400c58000570a180026003038000449760000400c230080e001800011b105c0e001b060000405017344001bd80000c0e06c0d0a022600045278171440e035800010036bc0e0000d60000305c0e6b80d08980000c17038003642260000b0902c0380003580000c2005c0e000156
  | 6, 3, 13 => 0x400c1703873045800011b605c0e000116000241d4580000d089800010030380036db560000405c0e33c0d0998001141805c0e0000d600010090750380004580000c17038004dc2260000400d220000d0a1800040031000e0342860000400c34038001e98000102400cd30000d60000405c0e5940c09980000c1759000035b460000305c0e0000d09d80002c7e03800054266
  | 6, 3, 14 => 0x400d00038000a180000c176ec0e034226000040380003428099800010032a0340380060000b00c7e0ac0d0218000100305c0e06c5760000400dba05c0e0018000100305c6c0440c60000400db905c510358000400305dac0000d60000b00c401f80e035800010140006f02028600045264170340c0218000100305c0e035b860004505c0e0000d6dd80000c170000d020596
  | 6, 3, 15 => 0x9e05c0e0000d251800010172240004426600004038000352d0e5800010240b0000340860000305c0e0019c089800010241d4580005760000402417038000dd8001149903800044286000030382903428089800040030d00e0000d60000400c171600005580002c0a05c0e0ac0d60000405c0e6f400099800660990b00e0000d60000305c0e0018f0898000100305c0e035bc6
  | 6, 4, 0 => 0x400c0e0000d0cd8001240305c0e000f560000400c23038000a1800010de00c170382960000400c051840e0318000100305c0e06c15600018264170380003580005c0e0000d0dc226000030647e03800035800010de05c0e3740c600045264170380004580000c17038290342260000400c06100170458000100305c00020ed60000400d0005c0e0018000100305c0e001be6
  | 6, 4, 1 => 0x100380003428099800010033c00e0009f60000400c17708000358000100305c0e0004660000400c0e0000d70580001024400750380060000400c0e000331e9800010030080e06c0d60000b00c000340829d800010f4038000342860000400c17700000358001a4030380047c286000031f80e0ac0d0718001149905c0e0008f6000696fc17038000998000287e038000341c6
  | 6, 4, 2 => 0x400c170380071180002c7e038000342660006705cd80000d0998000100705c0e0a40060000400c6d290000358001c417038000349460000400c0e001260a1800010170000d1202660000400c170380070d80019c0400d4505c0060000305c0e4c4ae0898000100305c0e0740060000400c0e4040d0a18000101605c0e044266000040284005c0e03580000ca303800034286
  | 6, 4, 3 => 0x40181700011099800010032b4340380060000400dc705c0e00180002c0308c7e0380060000400c0e000d90a1800010170380d6cc2660000400c050080e00180071817038001282660000405dc50000d099800010030348e1c02860000400c172d80e0358000100305c440007b60001000c23038000a180002c0a0240e0000d60000400c17038004998451240705c0e0000d7
  | 6, 4, 4 => 0x305dcb0000d0898001145205c0e0000d60000400cb50000d0a1800010037280e0007b60000405c00034780998001a41700400128266000031b4e20000d0898000100305c0e000d960006900c171b00012980001017038730342660000400c172d4cf035800010033c00e0007b60000400c17038007258000100305c00035c860000400cad0380021d800010030384c034286
  | 6, 4, 5 => 0x400c00238110a1800114170380003431600004298170380009980000c17684000342260000400c0e0019c0a1800010170440c0202660000400c0e000570a1800010170380027c2660001805c0e0000d2518000100305cb50000d60004573817038000358000100305c0e001cd60000401c2c038000358007309d05c0e0000d6000041a04005c0e03580002c031f80e001266
  | 6, 4, 6 => 0x4090750380015d8000102442c0e0340c6000044a4170380d03180026417038000449460004519c1e05c5103580002c030640e0000d6000040380036cda09980000c170000d1202260001703931034260898000100305c0018c0860000400c17160001d18000100305c0e0019c60000400c170380015d8000100305c0e06cc360006901017004000998000100a08c17038006
  | 6, 4, 7 => 0x400c17038113718000101205817034266000451340e0000d0a180002c031f80e0005760000400c170393104580000c0e1cc0d0a02260000400c0e000331ed8000400305c0e0005760000400c5e05c0e359800010030080e0000d6000043400e000ce099800010031b5800340c6000043add005c0e00180073c0305c0e0004a60000400c160140e1ed80002c030b00e0ac0d6
  | 6, 4, 8 => 0x40780305c440358000400305c0e0001560000400c0e001d40a180000c171b00d0302260006900c170f8000218001144d05c0e0000d60004503800034282a580001003058170343260000305c010004a2098000000400c0e0004650000305c0e1cc0d0898000100303800035d360000400c1703800749800010030d42505c0e60000400dd105c0e035800010030b00e0008f6
  | 6, 4, 9 => 0x400c6d75c1703580001016024170382660000400c0e58c0d0a18000402405c0e0340c60000400c170a4110218001a4170004a0202660001000c020380003580000c17038002482260000400c17038007518000100305d120000d60000328c17038001ed800010030181605c0d60000400dd6038001ed8000100305dd503800600010090750380015d80027417039310349c6
  | 6, 4, 10 => 0x45264020380003580001024050060000d60006700cd80000d0a1800010030580e0442860000400c02038006a180000c17038000bc2260000400ddb038000a1800058170380d0982260000400c05038001198000100303800035da60000400c051ec0c0218000100305c0e001d960000437817039d80018000140e0007b09822600045264170380015d800010030940e0007b6
  | 6, 4, 11 => 0x100303800338da60000400c3d0d4170358001144d05c0e0009f600000060170380003540000c4005c0e044226
  | 7, 0, 0 => 0x402803038000342870000400c17038000341570000400c1703800128ce71140400c17038006a07b800004028171d40e0000d70000019c0305d640000d60000401c0305c0e00011700000040241d40e0000d6000043780305c0e0340c70000400c170000d2382870000400c0e0007b0a0da7000040785e05c0e0342670000400c1703800035dd70000400c1703800034bc7001dc01003038000342870000b010030000d020287
  | 7, 0, 1 => 0x405c0e0000d6c8267000046fc17038000342670000405c0003408099e270000405c0e0000d5702670000400c177840e0000d70000401c1703800034c67000047800305c6c0000d70006900c056fc170380070000400c6d048170000d70000305d2503800034227000044bc17038000342670000001003018170001160000400c17038001bc7b70000400c1703800045df7000047780305c0e0000d70000400c053100e0007b7
  | 7, 0, 2 => 0x1146700c5e05c0e0000d80000400c171d40e0ac0d70000b01003018170000d70000405c0e000110a02670000400c1703800035e870000405c0e0340c098bd7001e70100305c0e0000d70000400c17038007980d7000040906d03800034267000030380036c0d0a0227001e500c1703800034227001e40100305c0e78c0d7000041c403038000342870000400c0e0000d128287000040907503800034577000041b4170380d030267
  | 7, 0, 3 => 0x400c177a80e0000d70000405c0e0000d1ec267000000100305c0e1cc0d60000400c1605cc40380d70000405017038001282670004500c990380003428719c0400c6d05c000347b80000400c0e0000d0a1e9700045010030000d0202870000b010031f80e000157000040900305c380000d70000305c51038000442270000400c0e0000d0a0f870000400c0e0000d47c287000040500305cd80380070000301417038001ec227
  | 7, 0, 4 => 0x400cd205c0e0007b70006900c17310d8038007001930100305c0e000157000047bc0303800034287001ee0100305c0e0001170000400c17038001ecda70000405c0e0000d0992e70004502c0305c0e0340c700004090051d40e0000d70000400c050380d03028700004039ed0000d0a0267001dc0100305c0e0000d70000400d7405c0e0000d7000047b00305c0e0000d70000400c990140e0007b7000047ac0305c0e0000d7
  | 7, 0, 5 => 0x400c177d40e0000d7001f40100305c0e0000d7000690100305c0e5c80070000400c177cc0e0000d70000400c170000d020a770000405003100170380d7000040280305c0e0000d70000400c17005680000d7001e400c17038000342270000400c173540e0000d70000400c1722400034267001f21a40305c0e0004a70000400c6d05c00035f170000400c1703800035657000000400305c0e0340c6000047c00305c0e0000d7
  | 7, 0, 6 => 0x9b0105e05c0e0342670000002c031f80e0340c60000400c1703800035f77000000100305c6c0340c60006900cc805c0e0004a70008000c17038000452b7000040500305c0e0440c70000305c0e000db0342270000400c170380d15c0c70000400c17038cf0001170004501003018170000d7000047d80305c0e0000d70000400c1703800034a17000690100a05c0e0000d7000041b40e0000d099e270000405c0e00011374267
  | 7, 0, 7 => 0x407803038a2034287000670100305cd40000d70000400c17038001287d70000400c170394c0007b7000690100305c0e0ac0d70000b05c0e0000d099fb70000400c1703800035e970000405c0e61400034267000047e80305c0e0000d7000040500305c6c288007001f90100305c0e0000d7000040501703800035f87000000100a03800034286000c90100305c0e001a87001980119705c0e0000d70000400c5e05c00044087
  | 7, 0, 8 => 0x98010030380003428700004440030380d03028700045010030d4170380d70000400c2c03800034287000040919705c0e0000d70000305ca20000d02022700000010030382b0342860000400c17038a25c8117000000100305c000347860000305c0e00011098227000001a40305c010004a60000400c5e1440e034287000451a49905c0e0000d7000040781405c0e0006f7000cc00c1703800034227001cc0101703800044267
  | 7, 0, 9 => 0x400c0e0000d7fc2870000001017224000342660000400cd005c000440870000400c1703800045fe70000400c1703800035fd70006701003018170000d70000400c1718400034087000047f00305c000340870001000c0505c0e0000d70000400c051440e0007b7000040500305c6c0001170000400c1703800034bb7000041f80e0000d0a0267000040281205c0e0000d700004050de05c0e000117000001149903800034286
  | 7, 0, 10 => 0x400e0305c0e0000d70000b010032b40e0000d70004519c0305c0e0340c70000400c050380036c2870000400c0505c6c0000d7000450101e05c0e0001170000400e0205c0e0000d71240400c6d05c0e0000d80000400c0e0000d0a01c70000305c0003411020227000000100a05c0e0000d60000400c17038000360170000400c2305c0e0007b70000400c058000e0000d7000450100705c0e0000d700004078031b4171440d7
  | 7, 0, 11 => 0x305c0e0000d6a0227002060100305c0e0001170000400c171440e000d670000400c0e002050342870000400c170b00e0000d7000043780305c000440870000400c17038001ed2b700004028171f80e0001170000400d9705c0e0001570104d00c171440e0000d8000048101703800034267000042740303800034287000000100305c0e0009260009800c17038000341c7000000100305c000349160000400c1605c510380d7
  | 7, 0, 12 => 0x400c17004a20000d700004078170000d0202670000026c03080170380d60006900c17038001287b70014d0100305c0e0001f70000400ca805c0e000157000000100305c0e0003060000400e0805c0e0001170000405c7e038000342670000305c0e0004a1ec227000001149905c0e0000d6000980100305c0e0000d700069010032b41703800700000010030184005c0d60000400e0705c0e0000d7001980100305c0e2e80d7
  | 7, 0, 13 => 0x400c176680e0001170006705c0e0000d099fb70000400c05038f60007b7000040280905c0e0000d70000400c17038cf034ce70000001003100170340860009b0101405c0e0006f70000400c1703972035b270000400e0c058170380d70000400c170386f1ec0c7000043800e0000d0a0df70020b0100305c0e0000d70000005c0e000110982260000400c0505e0a0000d70000400c170380d0540c70000400c178240e0000d7
  | 7, 0, 14 => 0x69010173100e000267000c91149905c0e0000d70000b05c0e0000d0982270000400c17038000341c70000305c7503800034597000040900305c0e2e80d70000400c05038001ec2670000305c00034080a0227001fc2180305c0e0000d7000040285e05c0e0000d700004090711d40e0000d70000409075038000344a70000400c0e0344a030287001cf0100305c0e0000d7000000100305c0e0009f60000400ce71b4170380d7
  | 7, 0, 15 => 0x400c178400e0440c70000001003298170380060000400c0605cc40000d70000400c175780e0000d70000400c1703a0f0000d70000400c17038008387b70000400c990000d0202870000405c0e0000d8342670000400c1205c000347b70000400c170380d1bd0a70000400c6d05c0e000d970001703800034260889c70000400c0505c0e000db70000400da905c0e0340c7000000100305c11030086000043d017038000347b7
  | 7, 1, 0 => 0x400c0905c0e0003070000400c1605c0e034267000047bc241d40e0000d700003038000342837c227000452645e05c0e0000d7001e50100305c0e0001570008000c17038000442270000405d0e038000342670000400c17038008140d70000b0100305c0d0300870000400c0e002120342870000400c178440e0000d70000400c17038000341f70000405c0e0347b0302670000b440031f80e0000d70000400c1700400034117
  | 7, 1, 1 => 0x400c5e05ce20380d7000031b40e0000d0a0227000031f80e0000d0a09770004505c0e0000d0982270000400c6d02417038007000001a40400c170040060000405c0e0a4000342670000b0100303a150000d7000043801703800034df70000305c0e00214034227000040280305c0e0340c70000400c1703a130000d70000400c0e001890342870009b00c5e080170380d70000405003014610380070000400c050000d1ec087
  | 7, 1, 2 => 0x400c0e500000342870001000c17038000344a7000450100305c0d030087000040500305d220000d70000400c6d05c0e00187700004380038640e0000d70000400c17038000361870101e00ca805c0e0000d80000400c170380031811700004090170380004426700004090cc05c0e0000d70000400c0e0000d0a21770000400c178580e0001170000400c17038001bcb070000305c0e5c8000342270000b0101e00c5e0380d7
  | 7, 1, 3 => 0x400c0e0000d3382870000001017038002f8bd60000405e1b038000342670000400c6d05c0e06c0d7000670100342c170000d70000001003140170000d6000043780305c0e5c80070000400c2305c7e0380070000400ce405c0e0000d70000400c17038000461a70000001005038001ec26600000010032e4170380d60000400c0505c000440870004500c9905c0e0340c70000400c17004000342870009b010170000d020267
  | 7, 1, 4 => 0x400e1d05c0e0000d70000400c176000e0001170000400c0e000db1282870000400c171b0000344a700098010030380d03028700004440031b4000342870000400c17038000361c70000400c121f8000342870000400c17038001bc8770000305c0e0000d37c227000047bc0305c0e0340c70000400c170d00e0006f70000405c0e0000d098b070000b028031f80e0000d70000405003038001bc2870000b0100303800044287
  | 7, 1, 5 => 0x488803038000342870000413417038000342670000305c0e0000d2f42270000405c0003408099fb70000400c0e884000342870000400c1305c0e0000d7000042780305c510380d70000405c0e00011099e27000048800305c0e0000d7000000101605c0e0342660001787c0e0000d0982270000400c178780e0001570006705c0e0000d098227000690100305c0e1e40d70000400c0503800034da7000690100305c0e001b27
  | 7, 1, 6 => 0x1017038001bcb060004501003038000442870000400c40038000342870000400c23894170380070000405003038000a0da70004519c031b4170000d70000400c1703800036247000040e86d05c0e0000d700198010030b00e0000d70000488c17038000342670000405c0e0000d21c267000000100a05c0e0340c6000800100305cc40380070000405c34038000342670014d0100303800034287000040500e0000d0a0267
  | 7, 1, 7 => 0x40906d42c0e0000d70000400c8a05c0e0000d7000690101405c0e0006f70000400c17038000449c700004090030b00e0000d70022701003038000342870000400c170b00e0340c7000043bc0305c0e0000d70000489817038000342670000b26c0400c5e0380d70000b0100305c0e0001170000405017038001bc2270000400c1703800034ce7000000100305c0e0002f60000000c170380003459600000010030380036cda6
  | 7, 1, 8 => 0x400c00034080a026700004050170391e0000d70000001014038001bc2860001000c170b00e0000d70001400c0505c0e0002270000400c1703800044a77000032b417038000342270000405c010000d1282670004502c0305c0e0ac0d70000405c7e0380d0302670000400c170380036c4a7002290100305c0e0000d7000001149905c0e0340c6000980100305c0e0340c7000048a00305cc40380070000400c4005c75038117
  | 7, 1, 9 => 0x400c6d05e10000117000173100e0000d0982270000400c171840e288007000450100305c0e000117001f200c17038000342270000002c031f80e0ac0d6000670100303800044287000040500305c0e000da70000400cc805c0e06c0d70000400c170380d0301c70000400c170040e0001170000400c0e0000d1f42870000400c170380d031ff70000405017038000342670000418817038000342670000400c1703a210000d7
  | 7, 1, 10 => 0x332017038000342270000433017038000346f70000400e190380d0302870000305c0e28800044227002270100305c0e0000d7000c90100305c0e1e40d70000400c17038002f87b70000400c17160000347b7001930100303800034287000690100305c001bc087000047f00305c850000d70004519da905c0e0000d70000303a150000d0a02270000400d43038000342870000305c0e001891ec2270000400c17038000362a7
  | 7, 1, 11 => 0xb00c7e038000341c7000040900305c0e000c070000405c0003408098227000047f00305c0e000117000034bc0e0000d0a0227000000101405c0e0006f60000400c170004a044087000452640505c0e0000d70000400c173d8000340870000400c0e0000d0a07a7000048ac0305c0e0000d70000b0100305c0e0008f70000b01017038000542670000405c0e0006f0442670000400c0505c0e0ac0d70000400c6d05c0e000577
  | 7, 1, 12 => 0x400c17038000350570000401c0305c0e0006f700000010033400e000ce60000400d9d05c0e0000d70002400c170000d0202270000400c17038000347d70000000c17004000342260000400c17038007e011700069010170000d020267000040500305c0e5300070000400c17038000362d70009905c0e0000d0982270000400c178b00e00011700000010240b00e0000d60000400c170384c0347b70000400c171840e000117
  | 7, 1, 13 => 0x400c1703a300000d7000040291005c0e0000d7001930100305c0e0000d7000040900305c00034e370000305c0e8540003422700003038000347b0a0227000c90101405c0e0006f70006900c17038a20f80070000400c9905c0d030087000040780305d640380d70000400c0505c0e000bd70000400c1703a2f0000d70000400c1787c0e0001170000001000034080a02660000400c17038008b80d70000400c1703800035b77
  | 7, 1, 14 => 0x405c0e002320342670000400cc4038000442870000401c17038000342670000400c6d05c0e0a40d7000048c40305c0e0000d70003f0100305c0e0005770000001014348170380060000400c178640e0340c70001e00c5e05c0e034227000000100305c0e000ed60000303800034280892e70000405d96038000442670006900c170d00e0004a7000450100305c0e0008f7000044cc1405c0e0006f70000000c170380018c226
  | 7, 1, 15 => 0x305c0e0000d6c82270000400d0b05c510000d70000400c1703800054927000000100605c000342660000400c170381b0347b70000400c0e0000d30c2870000400ddb05c0e0000d7000044400305c0e0ac0d70000407817038000442670000400c17038000347a7000040500308c170380070000400cea03800034287000040505e05c0e0006f700004078cc05c0e0000d7000670100305cc40007b7000980100303800034977
  | 7, 2, 0 => 0x171440e0000d0982270000b01003100170380d700004090401d40e0000d70000400cd005c0e0007b70000400e331781703800700003039850000d0a0227000040500305c0e0012b70000400d5205c0e0000d70006900dbf05c0e0000d70000400c171440e0356170000400c173100e0016770002400c6d038000342270000400c170382b0341570000001003100170381161140400c171840e0000d8000031b4170380d030227
  | 7, 2, 1 => 0x400c6d05c0e0001570000400c7e1840e0000d70000b0100305c0e0440c70000305c0e0000d0892e70000400c170380d3380c7000000100705c0e0006f60000400cf905c0e000117000048d80305c0e0000d70000400c17038000363570000400c6d178171440d70000400c171440e034f870000400c17038005087b7000040900305c010000d70001400c17038001282270000400c99038000442870000400c1703800036347
  | 7, 2, 2 => 0x40900305c0015c0870000305c0e000110888270000b00c1703800034947000047801405c0e0006f70000400c05038001ec1170000b0100305c2b034087000690100305c0e0a40070000400ca80380003428700004440031b4170340c7001ee01017038000342670000400c091f80e0002870000400c50014170000d700004050173500e0000d70000400cad05c0e0a40d70000305d1a03800034227000040500305c0e1bc0c7
  | 7, 2, 3 => 0x2c0303800034a760000400c1605c0e0341170000405c0e0000d8ec2670000400c178e80e0000d70000400c17038730341c70000400c0e0000d0a2397000048e00305c0e0001170004501003100170380d700004050170380d0302670009b00c5e05c0e0342270000405003048170000d70000400e3705c0e0000d719c0400c171840e0000d80000305c0e000113742270001405c0e0000d1bc2270000400c171d80e0000d7
  | 7, 2, 4 => 0x3188a305c0e0000d70000b010030d00e0000d7000048a00305c000340870000001003418170000d60005400c6d05c0e0000d70000305c0e7b400034227001e50100303800034287000048f40305c0e0000d70000002c0400c160380d60009b01017038000442670000400d25038000342870000400c9905c0e0001170000305c0e0000d08a3c7000450100305c0e0440c70000400c171740e0000d700045011fc05c0e0000d7
  | 7, 2, 5 => 0x100305c0e0350a60000400c170380d031b470000400c1703800128bd70000400c17038a203542700004090031b40e000577000100100305c0e0340c70000400c5103800044287000031f80e0000d0a02270000305c000346f0202270000400ca805c0e0000d70000400c05038001ec28700000010030182305c006000048f80305c0e0000d700049010030140e0007b7000490100305cc40380070000400c6d86400034287
  | 7, 2, 6 => 0x1e401003038000342870004500c170383e0000d70000400c1605c0e0342870000400c0505c0e0015c70000400c170380d1f40c70000400c170380015c7b7000000100305c650380060000405c0e00011099fb70006701003100170380d70000405c0e0000d09a3f7000690100388c17038007000000100308c170000860000400c66038000342870000400c170340c020267000000101405c0e1bc0c600004050171b000034267
  | 7, 2, 7 => 0x20601017038000342670004502c031780e0000d7000000101405c6c0006f60000400c0505c0e0007b70000400c6d05e190000d7001930100305c0e0340c70000400c17038000348870000400c0e000db0342870020400c17038000342270006700c17038000349470000400c0e0000d3d42870000305c0e904000342270000400c173100e0008270000400c179000e0000d7000670100305c0e0440c7000040900305c58000117
  | 7, 2, 8 => 0x40500505c0e0006f70000400ca20000d0202870000400c0e000110a02670000405c750380004426700045264170b00e0000d70000400c17004000346f70000433003038000342870006901003188170380070101e00cad05c0e0000d80000400c17038000364370000400c170380d0307a70000400c1703800034747000690100305c0e0008b70001e00c170000d0202270000400c17038002f8b070000405c0e0000d09a427
  | 7, 2, 9 => 0x6901017038a2000267000671240305c0e0000d70000400c170380036c0d70000400c17000113380870000305c0e0347b0302270000400c170382b0341c7001ee00c2005c0e0000d7000044a4171f80e0000d700000010170340c0202660019302c031f80e0000d7002460100305c0e0001170000400c1703800046457000049100305c0e0000d70006900c173100e0002270000400c17038290347b700000010030140e0007d6
  | 7, 2, 10 => 0x305c0e0a4000342270000400c179300e0000d700000010030000d2382860000400c170391e0001170000400c178780e0000d70000400c173100e0440c70000400c1792c0e0000d70000400c17038000364a7002490100305c0e0000d70000400c00034110202870000405017038290346f70000305d0e038000342270000400c0e0000d0a24870000400c4005cc40380d7000047f0f905c0e0000d70000400c1791c0e0000d7
  | 7, 2, 11 => 0x405e16038000342670001400c17038006242270014d010031b4170000d70000400c17038000364d70000400d3e05c0e0000d7000040780305c010000d70000400c0e0000d6a02870006901017038000442670000400c0905c34038007000040780305c0e5300d70000400c1703800044267000000100305d200000d60000400c170000d59c0870000400c17038f60001170000400c170380d30c0c7000043300305c0e0000d7
  | 7, 2, 12 => 0x400c17038000364870000400c170000d0209470000400c17038000344870000400c170380004650700004014170000d0202670000400c171f80e0005770000400d9705c0e0340c70000400c9905c0e0440c70009b00c170000d020227000000100e000110a02660000400c173880e000117000044400305d0e0000d70000400e4f05c0e0000d70000305c0e0000d08a4e70000400c0e0004a1ec2870002400c1703800044227
  | 7, 2, 13 => 0x670100305d960000d70000405d80038000342670000400c6d05c00035b470000400c1703800036537001ee0100305c0e0012670000400c17038001295c70000400ca805c0e0340c70025205c0e0000d0982270000400c170d00e06c0d70000b0100e0000d0a0267000049440305c0e0000d70000305c0e0000d2c0227000043ac03024170380070000400c170380036c7a70000326417038000349470000400c053400e0000d7
  | 7, 2, 14 => 0x45a40305c010000d70000305cc4038000898c70000400c170f8000340870000400c0e0000d9642870000400c17960000340870000305c0e95c000342270000305c0e0000d21c2270000305c34038000342270001400c0e0000d0a02270000400c17038000365670008001003038000442870000400c1703800035a870000400c179540e0000d7002540100305c0e0000d70000405003024170380071240401c0305c0e0000d8
  | 7, 2, 15 => 0x400c171f80e0a40d7000490100305c00034087000670101400c17310007000800100305c0e288007000450100e0000d0a0267001e40100305c0e000c370000405c0e000be0442671140400c173880e0000d80000400c174940e0340c70000400c170387f0001170000400c17038001ed1f70025a0100305c0e0001170000400c1703972000ce700000010170380004426600067010031b417000117000690100305e10038007
  | 7, 3, 0 => 0x400c177140e0000d70000400c17039470347b70000026417038000349460000400c179700e0000d7001c60100305c0e0000d700004090030140e0007b70000400c0505c0e1ec0c70000b01003178000340870000496c0305c0e0000d70000b0101703800034267000040500305c0e06c0d700003018171d4000342270000405017038001286f70000400c4005c510380d70000400c0e5c8000342870000400c0e36c0d030287
  | 7, 3, 1 => 0x1e40100305c0e0340c7001e502c031f80e0000d70000417817038000442670000400c170000d0208270000405c0e0006f044dd70000400c17038000365f70001400c1703800034227000049780305c0e0000d7000040500305c0e0014270000400c0e0000d0a0df7000800100305c0e0001170025d01017038000342670000305c0e0000d22c2270000405003340170380070000405c0e0000d29c2670004502d9705c0e0000d7
  | 7, 3, 2 => 0x305c0e0006f0442270000b0100305c0e6200d7000048a00305c0e0001170000400c17174c40380d7000450901703800034227000690100305c1b0340870000400c17038000345970000400c0e0000d0a0bd70000400c173500e0001170000400c17038db0340c70000400c171840e0006f70000405c0e000cd099fb7000450101703800034267000670100e0000d0a0267000640100305c0e0000d70000400c171f80e000157
  | 7, 3, 3 => 0x1703800034260889471140400c170080e0000d800004380031b40e0000d7000049840303800034287000049800305c0e0000d70000400e5205c0e0001170000400c0605c0e0001170000400c17038110302670000b00c1605c7e0380d70000405c000344a020267000043300305c0e0340c70000400c6d05c00034c370000400c17038000349270000400c0505c0e000b070000400c17038a2034f870000b00c1703800054227
  | 7, 3, 4 => 0x400c1703800036647002630100305c0e0000d70000400c1703800034bd70000400c17038000349f70000400c0505c0e0008770000400c0505c3403800700004050030140e0002870000b0100308c170380070000000c00034080a02260001703800034110982270000400c17038001edff70000400c179880e0000d70000400c1703800034307000000100302417000086000043401703800044267000002000305c0e0012b6
  | 7, 3, 5 => 0x100305c0e034dc60001e00c1703800044227000043100e0000d0a0267000040500305c0e000577001f201003038000342870000400ca605c0e0000d70000400c0e0007b044ce7000800100305c0e000dd70000700c17038000342270000400c1205d800000d7001930100305c0e0ac0d70000400e6605c0e0000d70004500c0e0000d0a09770000400e6505c0e0000d7000000100305c0e4c40d60000400c1703411030087
  | 7, 3, 6 => 0x400c05038001bc7b70000400c5e038000341c70000b00c2005c0e0000d70000001003178e20380d6000049a40305c0e0000d70000400e6805c0e0000d70001703800034280982270000400c170384a1ec0c7000450100308c17038007000000104005c0e034266000049840305c0e0000d70000400c170380d6a00c700000010e003800034df60000b1a40305c0e0004a70010800c17038000342270000400e6705c0e0000d7
  | 7, 3, 7 => 0x10030040003428600004090171d4000340870000400c170340c0202870000b01003048170000d70000305c5103985034227000042640e0000d0a02670000305e10038000342270003f0100305c0e0000d7000670100305c0e6200d70000400c17145960000d70000400c6d05d250000d70000400c1703800334267000040500301417038007000000101703811030266000690100305c010000d7000450102405c0e000577
  | 7, 3, 8 => 0x4078031780e0342870000400c053480e0007b7000670100308c170380070000400c170380059c117000690100305e160380070000405c0e000be034bd7000043780305e100380070000400c1605c0e0346f7000451a40305c0e0004a7000040140e0000d1ec2670000400c6d05c51000117001ee00c17038000342270004500c17038000349770006900c170040e0004a700004090030000d020287000041480305c0e0000d7
  | 7, 3, 9 => 0x4078030140e0007b70009b00c17038000442270000400d2f038000342870000400c1703800128b070000400c5e05cb10380d70000b010036000e0000d70006901003014170000870000409003018170000d700004038000352d0a02670026b0100305c0e0000d70000b0100305c0e4040d70000405c89038000342670000400c1703800034e570026a0100305c0e0000d7001980100305c000340870000400c0e0340c0a0df7
  | 7, 3, 10 => 0x400c17038000366e70000405c0e9b4000342670000400c1703800044947000040780305c0e035f17000000100305c010000d6001cc05c0e0000d0982270000401417038000442670000400c17038291bc117000040906d1d40e0000d70000400c6d0380d030287000450125205c0e0000d70000400e6c05c0e0000d70000401c0305c0e0005770000400dbf038000342870000400c0e0000d57028700045010170380d030267
  | 7, 3, 11 => 0x1000c17038000345970000400c0e0000d1ec2870001400c171b0000342270000405003038001282871140400c6d05c510000d800000010031002305c0e6000041440e0000d0a02670000400c0e000db034da70000405c0e0000d1bcb07000040500305c0e0001570000001017038003342660000b0100305c0e0012670026f01003018170000d70000400d0b05c0e0001170000400d9705c0e0ac0d70000400ce705c0e0000d7
  | 7, 3, 12 => 0x49cc0305c0e0000d7000040780305c0e000d670000400c17038000467270000400c170380d030df70000400c0e0000d0a12e7000670100305c000353570004502c030b00e0000d70000401c0301417038007000000100305c0015c0860006700c2005c0e0000d7000000100305c0e000636000490100305c0e2880070000400c17038001288770000400c17038000bc0d70000400c17038000367170000400c179c00e0000d7
  | 7, 3, 13 => 0xb010031780e0001170000400c17038a20008270000400c17038000442870000400c170380d030bd70000400c2305cc40380070000400c17039630347b70000400c170000d021e270000400c0e00011374287000000100351417038006000040901716000034267000040500e0000d1bc2870004507817038000342270000b00c171f8000340870000438003038000442870000400c1703a580001170006701003048170000d7
  | 7, 3, 14 => 0x690100305c01038007000000100305c290340860000400c17038000352e70000400c0e7b4000342870000305c75038000442270000305c0e0000d08a7470009b010030140e0007b70008000c1703800034827000c9010c805c0e0000d70000400c17038000347b7000040500305c0e0004a7000860900305c0e0000d70000400c0e614000342870000400c1605c7e034087001e50100305c0e0ac0d70020600c1703800034227
  | 7, 3, 15 => 0x400c0e0000d0a1b57000000100305c58000116000042346d05c0e0000d70000400c6d03800035e270000400c1703800044dd70000400cad05c0e0340c70000400c17038000367770000405017038000346f7002760100305c0e0000d7000043800305c0e0001170006900c173100e0004a70000b00c6d1f80e0000d70000400c1703800044827000049d40305c0e0000d7000040500305c0e0011f700004050030080e0000d7
  | 7, 4, 0 => 0x400c1703800034ed70000400c17038001ec7a70000305c0e0000d18c227001cc0100305c0e0001170000b0100305c0e000d970000400c00034080a0da7000000100305c00054086000048e0173500e0000d70000b00c1703800035fb70000b0100305c580000d70000400c1205cc40000d70000400cd003800034ce70000305c0e00279034227000450100305d4b0000d70006900c17038a20002270000400c0e9e000034287
  | 7, 4, 1 => 0x400c1703a780000d70000400c1703800035b570000001017038000350c60000405ce2038000342670000400e7b0380003428700004078030000d020287000040781400c17038a27001ee0100305c0e0001570000305c0e0000d3182270000400c7e038000342870000400c8a05c7e0380070000400cc805c0e0340c70000405003014171b00070006900c1703800044227000049e80305c0e0000d70000400c2005c00034087
  | 7, 4, 2 => 0x100305c0e06c1160000001003094170380060000303800034280889c700069010033100e0002870000b00c0e0000d0a02270000400c172c4000340870000b01003024170380070000400c2305c51038007000450100305c580000d70000400c051d40e0007b70000401c0305c0e0004a70000400c17038000367c700003014170000d02022700004264170380d030267000670101e00c171440d70000400c4005c0e034117
  | 7, 4, 3 => 0xb0100305c0e06c0d70000000c172ac000342260001703800034267882270000400c1605c750380d70000400d0e038000342870000400c17038000443970000400c95178170380070000401c17038000346f70000407803018170000d7000049f40305c0e0000d70000305c7e038000341c70000409075038000347b70000400c0e0347b030287000045b00305c0e0001170000400c170000d020da70000305d8003800034227
  | 7, 4, 4 => 0x670100305c0e000d970000b00c170380003422700004090171d40e0001170000400c1703811030287000800100305c0e0006f70000305c0e288000898c70000400d0705c0e0001170000400c0e0000da002870006700c1703800035fb7000452641703800035a870000400c4005c0e0342870000400c0e0a4000342870000400c179fc0e0000d70027e0100305c0e0001170006900c171440e0004a70000400cf005c0e0000d7
  | 7, 4, 5 => 0x1140400c173100e0007b80000400c175900e000117000450100305c0e06c0d70000400cd0038000347a70000b010170382b0342670000400ca805c0e0007b7000043280305c0e0000d70000400c1703a8300015700004a0803038000342870000400c17038000360d7000000100305cb500011600003100171d40e0342270000400c0505c010000d70000305c0e0000d0889c700069010030140e0007b7002810100303800034287
  | 7, 4, 6 => 0x6700c0e0000d0a022700004050170380d1bc0c7000000100305cc4000c360006701003024170380070000317817038000442270001000c17038000347b70006901003058170380d7001980100305c0e0001170000305c0e000110898c70008001017038000342670000400c17038000368570000400c174680e0340c70000400c0608c170000d70000400c0e0000d0a0b07000001a40305c0e0f800600004a100305c0e000117
  | 7, 4, 7 => 0x40500305c0e0018970000405c0e0000d09a897000670100305c0e78c0d700004a200305c0e000117002870100305c0e0000d70019300dbf05c0e0000d700004134030380003428700004a180305c0e0000d70000400c171940e0000d7000860780305c0e0000d70009b01003018170000d70000400c1703800036807000000100331c170000d600000010030580e0342860000400c2305c000340870000400c17038113740c7
  | 7, 4, 8 => 0x305c000344a0202270000400c17a2c0e0000d7000044400305c010000d700000010030140e0007b6000670100305c0e06c0d70000400c170000d4ac08700017038000346f0982270000400c5e2a00e0000d700004a280305c0e0000d70000400dca05c0e0000d7000048a017038000342670000400e23038000342870000400c0e0000d21c287000040500305c6c0004a70000400c3403800034287002810100305c0e0000d7
  | 7, 4, 9 => 0x400c6203a580000d70000407803a38170380d70000400c170346f0300870028d0100305c0e0000d70000400dd705c0e0000d70000305c0e0000d7e0227001cc00c1703800034947000000102305c0e00026600004050171b0000346f70000400c061d4000342870000400c1703800034b0700004a300305c0e0000d70000400c12058170380d7001fc00c17038000342270000400c1786c0e0000d70000400c1205c00034267
  | 7, 4, 10 => 0x2062780305c0e0000d70000400c170000d021fb7000044cc030140e0007b70000400c1703800045e270000001003058170380d6000450101703800034397001980100305c0e0008f7000000100305cd10000d6000c90100305cc40380070000b0100305c0e0005770000400c17488a20000d7000040286d05c0e0000d70000400c17a3c0e0000d70000400c010000d128287000040907e1d40e0000d70000400c7e0380d030287
  | 7, 4, 11 => 0x400c1605c7e0381170000400c0905cc40380070000400c173100e0018c70000400c6d05c0e0ac0d70000400c0e000110a0977000de00c1703800044227000001a40305cd8038006000176580e0000d098227000000100305c0e000d660000400c170d00e0000d70000400c17038003d47b70000405003038000342870000400c17038002d01c7000041340305c0e0000d70000400c05038000347d70000400c0e0000d0a0a97
  | 7, 4, 12 => 0xb01003038000542870000400c0e0006f0442870000400c17288001ec087000450100305c0e0005770000000c4005c0e034226000043ac0305c0e0000d70000400c1703800a440d7002900100305c0e0000d70000407803178b10380d7000000100305c0e0a4116000450102403800034287000049a40a05c0e0000d7000033100e0000d0a02271146700c17038000347b8000001a417038001282660000400c5e0140e0007b7
  | 7, 4, 13 => 0xb00c170380d030227000033e417038000342270000400c170e00e0000d7000040500305c0e0000d70000405c0e0001133826700069010030000d0202870000400c17038000369370000400dd705d800380d70000400c6d05c000355c7000040904005c750380d70000400e92038000342870000400c00034080a02270000000c17038110302260000400c173100e06c0d70000400c5e058170380d7000800100305c0e0012b7
  | 7, 4, 14 => 0x100305c000343260004519c0305cc40000d7000040e8173100e0000d70000400c6d05d1a0000d7000670100305c0e000577000450102405c0e0000d70000305e95038000342270000400c171f86c0000d70000400c0e000110a0da70000400c17a500e0000d7000041b417144000342670000400c170007b0440870000403800034110a02670000400c1205c00034327000690100305cc40380c70000400c1703800044977
  | 7, 4, 15 => 0x9b05c0e0000d0982270000400c1703a980000d70009d00c170000d0202270004500c170380d0302270100a00c17038000347b800004a5c0305c0e0000d700004a580305c0e0001170000401c03038000342870000400c17038006a07b70023800c17038000342270009b0100305c0e0356170000b0100305c0e0001570000401c171d40e0000d70000400c17038001bc1170006901003018170000d7000450100305c0e0a40d7
  | 7, 5, 0 => 0x401c0305c0e0000d700004948170380d03026700004a700305c0e0000d70000405c0e0000da6c2670000400c17038000369a70000400c176580e0001170000400cd205c0e0001170000400c17a640e0000d70000400c1703800044da700000010030140e1ec0c600004a080305c0e0340c70000400d0005c0e0001170000405c0e0000d044267000040500305c0e0007a7000040900305c0e0440c70000405c0e0000d098947
  | 7, 5, 1 => 0x400e2305c0e0340c70000400c170394c0001170000405c0e0000d0a026700004090141d40e0000d7000041340305c0e0340c70000400c173100e0005770028d0400305c0e0000d70000400c17038000369e70000400c1703800035df70000405c0e0f800034267000043800e0000d0a02670000405c0e960000342670000400e0c024170380070000400c17038008c80d70000405c0ea74000342670000019c03198170000d6
  | 7, 5, 2 => 0x400c171f800044087000030380003428098227000171d40e0000d098227001cc0100e0000d0a02670000400c0905c0e00026700004810031b4170000d7000670100375c170380d7000670100305c0e0001570009b01003038000442870000400c171b000034b07000040500305c0e000c3700004a8017038000342670000305c006240d0202270000400e9f05c0e0a40d71140401c17038000347b80000400c17039720007b7
  | 7, 5, 3 => 0x400c2305c0e000117000690100305cd40380070000400c171d40d03008700045010030080e0000d700004050031b0000342870000438017038000342670000400c06178170000d700004a840305c0e0000d700004090f905c0e0000d70004526417038000347b7000452780305c0e0000d7000c90100305c000340870000002c030587e0380d60000400c9905c0e00057700000010030d4170380d60004519c0305c510000d7
  | 7, 5, 4 => 0x305cc40380d030227000450101e038000342870000400c171d40e034bb70000400c16014170380d70000400c0905c000340870000001003014340380060008000c17038000352b70000400c170381b0342670000400c1605c0003408700004a8c0305c0e0000d70006900c17038a20004a70000001017160000342660000400c17038cf0000d70000400c170380d22c0c70000400c1703800036a27000670100305c00035ff7
  | 7, 5, 5 => 0x6905c0e0000d0982270020601003038000342870006900c1703800128117000040380003428098397000040900305c58000577000450102405c0e0340c70000400c17038a25c80d70000305c0e0000d098227000040287e03800034287000040506d05c0e0006f70101e00c171840e0000d80000400ea503800034287000002180305c0e0000d60000405c0e000d70342670000405c0e0000d09aa470000305c0e47800034227
  | 7, 5, 6 => 0x400c1703800035fe70000400c171440e000577000690100305c0d0300870000405c0e0000d09aa870000400c17038000363f70000002c030800e0000d60000400c75038000442870000003800034280982260000400c173100e0001570000400c2305c0e0002870000b050031f80e0000d7000000100905c0e00026600004050de05c0e0000d70000305c0e0011f0442270000400ea705c0e0000d700004a980305c0e0000d7
  | 7, 5, 7 => 0x44400305c0e000d670006901003038a20002870000405cc4038001ec2670000400c17a940e0000d7000040500305e0a0000d700004050ad05c0e0006f700000010170381b0342660000409017038000352d700004a08031b4170000d700000010030340c0202860000308c171d40e0002270000400c17038008381170000469003048170000d70000400cd005c00034087000001149e05c0e0000d60000305c0e0000d940227
  | 7, 5, 8 => 0x400c1703800034f170000405c0003408098bd700017038002f80d0982270000b0280305c0e0000d70000000c172bc0e0000d60000001003018170340c60000400c171d40e0001170000005c0e0000d0982260000400e0805c0e0000d70000400c1703800036427000043780305c000340870006900c17038001282870000405c0e0000d0983970000400c2505c2c0380070000405c0e002a90342670000400c0036c0d238287
  | 7, 5, 9 => 0x405d64038000342670008001003340170380070000400c17000db0348e70000402803058170380d70000400c178400e0340c70000400c170380015c2670000004003018170000d60006900c1703800128827000000100305c010007b60000305c0e0006f0898c70000400c171f80e0003070000400e16038000342870000400c171440e0a40d70006901003038000442870000400c176680e0000d70000001003178b10380d6
  | 7, 5, 10 => 0x400c0e0000d1f4ce7000690100305c0e0001170000002c031f8000340860000400c6d05c000348b7000451c40305c0e0000d7000040500305c00044087000690100305c0e0a46f70000b26003038000342870000405c0e0000d09aaa70000400d80038000342870005e05c0e0000d0982270019801017038000342670000400c4008c170380d70001703800034260898c70008000c17038000342270000405c0e000cd034267
  | 7, 5, 11 => 0x10170380015c2660000b01003038000342870000301817038000342270000400cff05c0e0000d70000400dd605c0e0000d70000400c17038000361a70000400c1703800036ae7000040500305c0e001a870000400c17038114ac0c700004ab40305c0e0001170000002c0a05c0e0000d60000400d4505c0e0000d70000001003038000442860000305c0e0000dab02270000400c170380015eab70009b01003100170380d7
  | 7, 5, 12 => 0x400c0e0000d29c2870000400c176b40e0000d70000b05c7e03800034267000040902305c750380070000400eb1038000342870000b2600305c0e0000d70000400c1205c0e000117000048980305c510380d70000400c0eac0000342870000405e00038000342670000400c17160a20000d70000b00c170b00e0000d70000400c1787c00035b470000400c0e0000d0a09c70000400c1703aaf0001170000400c1703800045357
  | 7, 5, 13 => 0x100305c440000d6000451349905c0e0000d70000400eb405c0e0000d70004501003038000342870000400c17038002f81170000400c1716000034117000000100305c0e000ae6000001147105c0e0000d6000040500305c00034787000000100305c0e0001160000400c5e038000442870000400c1703800036b370000400c17038000542670000400c1703800046b270000400c170383c0000d70000400e03058170380d7
  | 7, 5, 14 => 0x4038000346f0a02670000400c5e05c850000d7000041340305c0e0009f70009d00c17038000349c7000c90100305c0e0001170000001003038001ec7a60000400c1703800045f170000405c0e0000d0999570000b2740305c0e0000d70000400c1700400034c370001e00c17039850342270000b0100305c0e0000d70009b1240305c0e0000d70000400c17038a20018c7000043ac0a05c0e0000d70000400eb505c0e0000d7
  | 7, 5, 15 => 0x400c6d05e100000d7000690101703800128267000450100305c0e0000d7000031b41714400034227000040500305c0e0ac0d70000400c17160000342870000400c1703800036b670000400cd0038000442870000400c17038000458c700004090031d40e0001170000400c000344a0202870000005c0e0340c098226000044cc0305c0e000117000040281405c0e0000d70008001003014170380070000400c17ac40e0000d7
  | 7, 6, 0 => 0x400c1703800036b970000400c170000d02161700004ae00305c0e0000d70000400c170381b0341170000400c2505c0e0000d70000000c7e038000341c6000040801703800034267000690900305c0e0004a70000401c17038001bc7b7000670100305cc40001170000400c172d400044ce700004adc0305c0e0000d7000040380003428368267000000100305c0e0008f6000000101703800054266000048a00301417038007
  | 7, 6, 1 => 0x400c170380d3180c700004090170380d0302670000400c17038005081170000400ebc05c0e0000d7002bb0100305c0e0001170000400c170000d47c0870000400cd005c0e000117000047800305c0e00011700000010031000e0342860000505c0e0000d0982270000027417038000349c6000040780305c510381170000405c0e5c80004426700000010033c00e0000d60000400c17038110302270000400c1703800036ba7
  | 7, 6, 2 => 0x98010030000d0202870000b010241d40e0000d70000400c173100e000ce70000400cad038001bc7b700000010032a00e0007b6000041ac0305c0e0000d70000405c0e0000d368267000034bc17038000352e70000400c0505c0d030087000450100305da10000d7000672740305c0e0000d70000400c0e0000d0a07c7000000100334c170000d600000010241d40e00011600000010030381103028600004050171f80e0006f7
  | 7, 6, 3 => 0x100305c2b0340860009b0100e0000d0a02670000400c990380003428700045010241d40e0000d7000800100305c0e0004a7000040780305ca20340870000405c0e0000d09abe70000400c17038295540d70000405c0e0000d09abd70000001003100170380d60000405c0e0340c099e270000400c17038290007b7000e000c0e0000d0a02270000400c172d4000341170000400c170381b03428700004050032b417038007
  | 7, 6, 4 => 0x305c0e0000d3742270000b0400305c0e0000d7000000101400c170040060000400c3505c2c0380d7000e000c1703800034227000000106b05c0e0000d60000400c05038000347b7000042780305c0e0001170000405c7e0000d020267000043300305c010000d7000980100305c00034087000000400305c0e0001160000400c1703ac00000d70004502c0305c0e000117002bf0100305c0e0000d70000400c0503800044287
  | 7, 6, 5 => 0x400e2305c0e0007b700004090171d4580000d70000400c17004000344870000400c17038000459c70000400c170040e0340c70000400c05038001ec7d70000400c172240e0000d70000400c173100e0007d70000400c170000d0201c7000458880305c0e0000d7002c20100305c0e0000d700004b040305c0e0000d70000408c17038000342670000000c17160000342260000400c17a540e0000d70000400c170380015c117
  | 7, 6, 6 => 0x40500305c0e1e40d7000040500305c0e001b2700004050036fc170380070004500c1703800035b47000450400305c0e0000d70000400c1205c000346f70000400d49100170380d7001cc00c17038000342270000400c0505c0e0001170000400c17038a20a40d7000042740305c000340870000b0100305c0e0008870000400c0e002c303428700067010241d40e0000d70000b0100305c6c0000d7000040900316000034287
  | 7, 6, 7 => 0x305c0e0000d0e42270000305cc4038001ec2270000400c1703800036c670000000c170381b0342260000400c1703800b0c0d7000690780305c0e0004a70000305c0e034110302270000400c1703800036c5700004134031780e0000d70000001024100750380d60000400c171840e0340c70000400c1703800036c470000400c05038001ec7a70000400c17004001287b7001980100305c580000d70000400c170380015c287
  | 7, 6, 8 => 0x48980305c0e2880d70000400c1703ac80000d70000b19c031f80e0000d7000047f00305c0e0007470000400c0e0000d0a0267002061149905c0e0000d70000400c0e4780003428700004090753100e0000d70027e00c170380003422700000010031b51a0000d6000000100305c580005760000400c1700189034087000043780305c0e0440c70001019c0305c0e0000d70000400c0e0000d0a2c770000405d960380d030267
  | 7, 6, 9 => 0x1140400c17038001bc7b8002cc0100305c0e0000d70006900c0505c0e000227001e50100305c510000d7000040280305c0e0001170000400ecb0380003428700004b280305c0e0000d70000400c173f80e0000d70000004003100170380d60000405c0e0007b0442670000400ce2038000342870000400e8e05c0e0001170000400e0c05c0e0000d70000400c1703800036c970000305c0e0340c0a02270009b0100308c17038007
  | 7, 6, 10 => 0x2ce01003038000342870000405c0e7b40004426700004038002f80d0a0267000000100e0000d0a02660004500c9905c0e0001170000400c170380015c3970000400c40014170380d70000400c4005c00034087000048e00305c0e0340c70000400c6d05c010000d70000400c1703800044f870006700c17310d80000d70001000c173100e0000d700004050170000d02026700004b341703800034267000041c40305c0e000117
  | 7, 6, 11 => 0x3038000342825c2270000405c0e0340c099fb700004b3c17038000342670008001003038000342870000b010031f800034087000047f0032c40e0000d70000404817038000342670000400d2f038000341c700004090171d40e0005770000400c2c038000347b70000400c5e05c0e036397000000101405c001bc08600004090751440e0000d70000405c0e0000d4d42670000b00c7e3100e0000d70000400cc40380036c287
  | 7, 6, 12 => 0x400cb905c0e0000d70000400cd4038000342870000400c170b00e0001170000400c173100e000db70000400c050d00e0000d7002ce0100305c0e0000d7001980100305c0e0005770009b0100305c0e0012670002e0100305c0e0000d700004134030140e0000d7001930100305c000340870000b0100a05c0e0000d70025a0100305c0e0000d7000000100340017038006000000101703800034266000c90100305c0e0006f7
  | 7, 6, 13 => 0x400c06038000342870000405c750380d030267000040780305c580000d7000044cc17038000342670004502c9905c0e0000d70000301417038000898c70000400c1205c750000d7000c9010170380003426700003038000346f0a02270000405c0e0000d7c42670000400c0905c0e0006f7000001149905c0e000116000048a003038000342870000000c1703829034226000044400305c0e0440c7000490100305c0e51c0d7
  | 7, 6, 14 => 0x4b400305c0e0000d7000043d00305c0e0000d70000305c0e0000d1bc2270000400c4005c0e034a17000670101731000034267000048a00305c0e0000d7000690100305c0e1bc0c70000400e19038000442870000400c17038000368970000400c178440e0001170000402417038000342670001000c171440e0000d7000000100308c0e000286000800100305c0e0000d70000400c170080e0000d70000400e2305c0e000877
  | 7, 6, 15 => 0x400c0e000113382870000405c0e0000d50826700098010031f80e0000d70002400c170380d03022700004340170380003426700004078171440e034267000670100a05c0e0000d700069010170380d0302670000400c17b480e0000d70000400c1703800036d17000000100308c1703800600004780170391e0000d70000305c0e5c8000442270000405c0e0340c0982270000400c170384a0440c7000040900305c0e0a40d7
  | 7, 7, 0 => 0x67010031b4170340c70000400c05038001ee5970000400c178580e0007b700000010f405c0e0000d6000001a40305c0e0011f6002d50100305c0e0340c70000400c0e0000d0a2d470000400c0e0000d1ecce70000b00c7e038000342670000400c7e038000341c70004519c9905c0e0000d7000040901703800035e2700004b4c0305c0e0000d70000400c0905c7e0000870000400c170380d0325070000400c178640e000117
  | 7, 7, 1 => 0x40900305c0e15c0c70000000ca305c0e0000d60000427817038000342670000400c0e0000d0442870000004017038000342660006701017144000342670000400d0b0380003428700004440031b41700011700004028173100e0000d70000400c0e0000d0a09470000305c0e4c40d0889c7000040140e0000d0a02670000400c1703800044ce70000400d4908c170380070000400c170380015c6f70009b00c0e0000d0a0227
  | 7, 7, 2 => 0x400c17038000341170000400c1703800034947000040141703800034267000000100305c0e0012660000400c1703800036d8700004b5c0305c0e0000d70000400c0e960000342870000400c0e0000db5828700045264173100e0000d70000400c12178170000d70000002c7e03800034266000000102408c750380060000400c0e0007d0442870014d0100305c0e000117000048880305c0e0001170000405c0e0000d15c267
  | 7, 7, 3 => 0x400c1750c0e0001170000400c1703800036da70000400c17038000546f70000400c1703800036d670000400c1703800374ce700004090d205c0e0000d70000400c1703a9d0000d70000400c9905c0e0009f70000400e5205c0e0340c70000400c0e0000d1ec7a70000400c17160000342270000400c17038001f41170000400c1703800036d97000043300305c000340870000400c0e000110a07a70000400c17038002b80d7
  | 7, 7, 4 => 0x9b0100305c0e0005770000400c3d05c0e0000d70000400d5205c0e000117000040281703800036c970000405de1038000342670000400c17038000348f70000405c0e0000d054267000034bc1703800044227002d5010031b4170000d70000400c17038000447a70000400c1703800036dc7000040780305c0e0a40d70000400edb05c0e0000d70000400c17038000342870000400c0e0000d374287000000400308c17038006
  | 7, 7, 5 => 0x670100305d0e0000d700000010030381b0342860000400c1703800036a470000402817038000342670000400c120241703800700004090031b4510000d7000044cc031840e0000d70000400c171d80e0001170000409075038000341170000000d2f038000352e6000000100305c0e000d960000400c1268c170000d700004a3817038000342670000400c0508c170380070000400c171440e3d80d700045264171440e0000d7
  | 7, 7, 6 => 0x6700c6d198170000d70000407803188170380d70000400c170383c0348270000409075038000342870000400ca805c0e000117000040501703800034bd70001001003100170380d70000400c17038000356b70000400c5e1840e0000d7000041c417038000342670000400c00034080a0df70000400db905c0e0000d70000400ca8038000347b70000400cc4038001ec2870000405c0e0000d584267000000100305c0e1300d6
  | 7, 7, 7 => 0x400c1605c0e0347b70000407817038a20342670000400c0e000db0442870000400c170000d020bd70000305c0e000be034227000c90100305c0e06c0d7000040500305c010000d7000031780e0000d0a02270019801003038000342870000303800034280898c70000400c5e024170380070000328c0505c0e0000d70000400c1703800036dd70001000c17038000341170009b0100305c0e000157000030481703800034227
  | 7, 7, 8 => 0x1980100305c0e0000d700004050c805c0e0000d70000305c0e0000d0898c700004a100305c0e0000d700000010030380015c2860002400c75038000342270000400c17b7c0e0000d70000400c1703800036de70013300c17038000342270001000c1703800034287000000100305cb50000d61140400ca805c0e0000d80000400c0e000db0347b700004090171d40e0000d70000405c2c03800034267000490100305c0e0340c7
  | 7, 7, 9 => 0x400c1703800036e370000305c0e0000d5082270000400c1703800046e27001e000c1703800034227000000100305c0e000576000458a09905c0e0000d70000400ee105c0e0000d70000400c17038290342271140400c0505c0e0007b80000400c17a64010000d700004a200305c0e0000d70000400c170380036c1170000400c17038003d41170000400c1703800036e070000405003014170000870000400c170380d030827
  | 7, 7, 10 => 0x405c0e0000d3382670000400c1703800036e770000400c0e5c80004428700004a5803038000342870000400dbf05c00034087002e60100305c0e0000d70000b010030380003561700198010241d40e0000d7000c901003014170380070000400c17038006a01170000400c170391e0007b7002e50100305c0e0000d70000400c053400e0001170000b0100305c0e2e80d70000400ee4100170380d7000000100305c0e0019c6
  | 7, 7, 11 => 0x4526417038000349470000400c1703800034da70000405c0e0000d099b470001001017038000342670000400e230140e0007b70000400c17614000340870000400eeb05c0e0000d70000400c1703800ba80d7002e90100305c0e0000d700045010170380004426700004050170000d1bc0870000405c0e0000d09ae8700000010241d40e00057600010090171d40e0000d70000400c0e0000d0a0da70000400c170000d0212e7
  | 7, 7, 12 => 0x40280302417038007000c9010030080e0000d70000400c173500e0007b70000400c2303800034287000451340305c0e0000d70000400c17038001f4da700000010030080e0000d60000400c1703a15035617000044400305c0e06c0d70000405c0e0000d1f42670000400c17160000344a7010032a0171440e0000d80000400c7e0000d0202870004526417038000341170000b0100305c0e000b470000400c1703aec0000d7
  | 7, 7, 13 => 0x400c0e0007b044287000001141703800034a960000400c17bb40e0000d7000042641703800044267000001144d05c0e0000d60000400c170347b0300870000400c0e0000d8382870000400c2305c0e0000d700017038000347b0982270000400c0505c0e0005770004502c2405c0e0000d7000040500305cd10000d7000452641703800034287000040780305e160380d70000305c0e0006f1ec2270000405c0e0000d1e8267
  | 7, 7, 14 => 0x400ef105c0e0000d71140400c17038000355c800004bc00305c0e0000d7002ef0100303800034287001930100305c0e4040d7000049d40305c0e0001170000400c17038001ec1170000400c17038000352670000400c0e000db0a0da7000040500305cc40380c700004090231d40e0000d70000400c1703800036ee700004050030000d020287000040780305c0e2894270000400c17038005701170004519c2405c0e0000d7
  | 7, 7, 15 => 0x4519c1e05c0e0000d700004078031440e0342870000400cd005c0e000ce70000400c179ec0e000117000c90100305c0e0000d70000305e1903800034227000000100305c0e58c0d6002ef0100305c0e0000d7000c901003038000342870000400c0e0000d7c42871140400c17038000347b80000001003038000342860000400c170380036cda7000038640e0000d0a0227001981149905c0e0000d70000400cd003800044ce7
  | 7, 8, 0 => 0x400e2305c0e000117000041340305c0e0001170000400c0e0000d15c287000042780303800034287001930100305c0e06c0d70000400c170d00e28800700000010241d40e0000d600004a080305c0e0001170000400cd005c0e0000d7000693300305c0e0004a70004501017039ed0000d70000400d4905c0e0000d70001703800034a9098227000000100376c170380060004501003094170380070000400cd003800034287
  | 7, 8, 1 => 0x400c0e0000d0a1e870000400c0505c0e0007d70000477803038000342870000400c0505c0e0000d70000400c17a500e0001170000305cc4038000442270000400c1703800044a970000413c0305c0e0000d7000042b417038000342670000400c171f80e0440c70000019c0305cd80000d60000400ef205c0e0000d70000400c050380003428700004028171f80003408700045010030140e0007b70000400c0505c0e000ce7
  | 7, 8, 2 => 0x400e8e03800034287
  | 8, 0, 0 => 0x111000c5e05c0e0000d80000b0100305c000340870000405c0e0000d1ec2670100305c0e5c8000341180000400c178400e0001170000400e8e05c0e0000d70000400da905c0e0000d7000000100305c000440860100305c7e1440e0000d819c040500305c0e0000d80000400c0e0000d1282870120400c171440e0000d80000400c17038001bc7b70000400c17038000341571a40400c17038000344a80101400c171840e0000d8
  | 8, 0, 1 => 0x100305c7e038000342680004500c9905c0e0000d7010031b41703800034118010031b50b05c0e0000d8000450100305c0003408701003a385e05c0e0000d80000400c1703800034f870000400c17038000351f70104d00c9905c0e0000d8000041c40305c0e0000d70000400c17038000344a77b80b0100305c0e0000d80000400c1703800035617000040280305c0e0000d7010031b417038a20000d80100388c173100e0000d8
  | 8, 0, 2 => 0x400c5e05c510380d7000040780305c0e2880d7010031b417038000342885349b0100305c0e0000d80101400c9905c0e0000d8000000100a05c0e0000d67c80400c17038a20000d8012380500305c0e0000d80100317817038000344a80100305c0e0000d0a0df8010031781703800035618000980100303800034287000047bc0305c0e0000d70101400c173100e0000d80000400c0505c0e0340c70000405c0e7b400034267
  | 8, 0, 3 => 0x100305c0e288000347b80000400c170380d1280c701003100171d40e0000d80111000c0505c0e0000d80100305c0e28800035b28818450100305c0e0000d80000400e19038000342870101400c171440e0000d8000042740305c0e0000d70000400c17038000341c70000400c1703800035ff70000405c7e03800034267000001149905c0e0000d6000980100305c0e0000d7000044400305c0e0340c70000400c170b00e0000d7
  | 8, 0, 4 => 0x100305c0e0000d1ec28800004440031b4170000d70000400c1205c7e0000d71240400c17038000347b8000040500305c0e0006f70000b0100305c0e0001170000400c1703800034ce70100301417038000344a8000031b417038000342270101400c17038000342680100305c0e0000d1ec1180000400c17038006240d70100305c0e854000342880000400c178640e0000d70400400c171d40e0000d80000400c9905c00034087
  | 8, 0, 5 => 0x400c17038000347d70100305c7e038000341180000400c170000d020267011ef4400305c0e0000d8000000101405c0e0006f619c0400c176000e0000d81140b0100305c0e0000d80100305c7e038a20000d80111000c17038000344a8000450100305c0e0001170102400c6d05c0e0000d80000400c4005c0e0000d764c690100305c0e0000d80014d0100305c0e0000d7000040501703800034267000048880305c0e0000d7
  | 8, 0, 6 => 0x2c0400c173100e0000d80000400c1703800034c370000400c173a80e0000d70000400c173100e0001170000305c0e0000d0892e7114670100305c0e0000d800000010170000d0202660100305c7e03800034288000034bc17038000342270000400c17038000347a702c670100305c0e0000d80100305e163100e0000d8001930100305c0e0000d70000400c1750c0e0000d7000670100305c0e0001170000b010031f80e0000d7
  | 8, 0, 7 => 0x1140400c9905c0e0000d80101400c17038000341180000400c174940e0000d70000400c1703800036397790690100305c0e0000d80101e00c6d05c0e0000d80101400c17038a20000d81140400c173100e0000d8010032b417038000346f80102400c17038000347b80000400ca805c0e0000d702c0400c9905c0e0000d80000400c0905c7e0380070100305e161440e0000d80000400c9905c0e0001170000305c0e61400034227
  | 8, 0, 8 => 0x400c1703800044267000043300305c0e0000d71140400c171440e0000d864c0400c0505c0e0000d80000400c170380036c0d70000400c1703800034f5719c0400c9905c0e0000d80101400c1703800034288001e40100305c0e0000d702c0400c171440e0000d80000400c6605c0e0000d70000400c171440e0001170000305c7e038000342270000400c0505c0e0007b70000400c0e000db034287001e50100305c0e0000d7
  | 8, 0, 9 => 0x19c0400c17038000342680000b01017038000342670000400c170000d0202870101e00c17038000347b8000000101703800044266010031b4171d40e0000d81140400c17038000342680000400c1703800035a8701003264173100e0000d87c89b0100305c0e0000d80000400c170000d04408702c0400c17038000342680100305c0e0000d1bc7b80102400c171f80e0000d80100301417038000347a80000400c1728800034087
  | 8, 0, 10 => 0x10240500305c0e0000d80006701017038000342670000400c1703800034df726c0400c17038000347b801003264171440e0000d8b54670100305c0e0000d80100305c7e038000346f80000400c17039720000d70000400c6d038000342870004501017038000342671a40400c6d05c0e0000d80000400c17038000365970001400c1703800034227010031b417038000342280000400c0e0000d0a0df7000800100305c0e000117
  | 8, 0, 11 => 0x100305c0e0000d1ec2280100305c510380003426800004264170380003426702c0400c17038a20000d80000405cc403800034267001f20100305c0e0000d70100305c75038000347b8010031b45e05c0e0000d80000405003014170380070000000c170000d0202261a40400cc805c0e0000d80100305c0e0a4000346f80101e00c171f80e0000d80000400c1703800034bd7012040780305c0e0000d80100305cc403800034268
  | 8, 0, 12 => 0x1140400c1703800034948010cc00c17038000344a80000400c170380004428700004090031b40e0000d70000400c6d05c0e0340c70000400dbf05c0e0000d70000400c17038000355c70000400d2f05c0e0000d70000407803178170380d70100305cc43500e0000d802c0400c17038000341180000400c0e0000d1ec2870100305c0e0000d0892e81a40400c17038000347b8000040900305c00034087000000100305c010000d6
  | 8, 0, 13 => 0x400c17039850000d719c0400c17038000341181140400c1703800034288010031b40505c0e0000d80000400c1703800044dd70000405017038000346f70101e0500305c0e0000d819c0400c17038a20000d80000400c17038000352e702c0400c17038000342880000400c17038000347b7000040500305c0e0004a70100305c7e1d40e0000d80000405c51038000342671140400c17038000341180122800c9905c0e0000d8
  | 8, 0, 14 => 0x400c170380d1ec0c70100326417038000341180000305c0e0000d0889c7000690100305cc40380070000b00c17038000342270000400c179ec0e0000d7000040780305c000340870000400c171f80e0000d70100305cc40380003411826c040500305c0e0000d819c0400c17038000342880100305cc4038a20000d80000400c7e038000342871a40400c171f80e0000d80000400c17039ed0000d70100317817038000347b8
  | 8, 0, 15 => 0x101400c17038000342280100305c51038000341180100301417038000347b80000400c1703800034b0702c040900305c0e0000d800000010030140e0007b600004a080305c0e0000d7011ef00c6d05c0e0000d801003264170380003428801003015bf05c0e0000d86600b0100305c0e0000d80000400c17038290000d7010031b417038000344a80100305cc40380003428801003024171f80e0000d80000400c174380e0000d7
  | 8, 1, 0 => 0x11fc0900305c0e0000d80000400c17004000344a70000400c171f80e0340c70100305c51038000342880000400c0605c750000d70100305c0e288000342680000400e2305c0e0000d70000400c17038000348770000400c170d00e0000d7000040500303800034287000041340305c0e0000d70000001003058170380d60100305cc43600e0000d80006700c17038000342271a4040500305c0e0000d8660450100305c0e0000d8
  | 8, 1, 1 => 0x690100305c0003408702c0400c17038000346f8010031885e05c0e0000d801003014171f80e0000d80000400c170000d0202270100305c0e0000d0a02688189b0100305c0e0000d80000b0100305c0e0001570000400c17038001bc117000450102405c0e0000d7324040500305c0e0000d80000305cc40380003422719c040900305c0e0000d8000040500305c0e0000d70000400c1703800034a970100305c0e0000d044268
  | 8, 1, 2 => 0x40500305c6c0000d702c9b0100305c0e0000d80000305c0e0000d098227011fc0780305c0e0000d8001cc01017038000342670009b0100305c0e0001170100388c0505c0e0000d819c0400c17038000346f80100305cc48000e0000d80000405c0e0000d0a02670111000c171f80e0000d82000400c17038000341181140400c17038000346f80000401c0305c0e0000d700000010030000d0202860000405c0e0000d044267
  | 8, 1, 3 => 0x690100305c0e0001171140400c171d40e0000d8000690100305c0e288007011100500305c0e0000d819c9b0100305c0e0000d8000000100305c0d0300860000400c171d40e0001170000005c0e0000d0982260102400c1703800034268002060100305c0e0000d700004028171f80e0000d71149b0100305c0e0000d80101400c0505c0e0000d8000450101e05c0e0000d70100305cc4038000346f819c040780305c0e0000d8
  | 8, 1, 4 => 0xb0100305c0e0000d70004501003038000342870100305c0e0000d044dd8000000100305c0e0001160100305c0e0000d1ec7d8114690100305c0e0000d87940400c6d05c0e0000d826c0400c173100e0000d80000400c176000e0000d70101400c17038000344a80000b01003038000342870100305c0e0000d0442880100305c0e0000d0889c80000001003038000442860100305c51038000346f80000400c178580e0000d7
  | 8, 1, 5 => 0x26c0400c17038000342680000001003100170380d60000400cc4038000342871140400c5e05c0e0000d80000400cd005c0e0001170000400c170000d128087324450100305c0e0000d80000405c0e0000d1bc267000450100305c0e0000d70006701003038000342870000400c5e05c0e000117010e000c170380003428819c0400c17038000342280000400c1703800034a770000400c17038000349c7010031b46605c0e0000d8
  | 8, 1, 6 => 0x2c0400c17038000341580100305c0e0000d1bc1180000400c0e0000d0a026702c044400305c0e0000d80100305c0e0000d0982281140400c0505c0e0000d80100305c0e288000346f8010032645e05c0e0000d8000040900305c580000d70000400c510380003428702c0400c0505c0e0000d80000400c0505c0e0001170009b01017038000342670000400c9905c0e0000d70000400c05038000347b70000400c9903800034287
  | 8, 1, 7 => 0x26c0400c1703800034118010032640505c0e0000d80000405c0e000be03426700000010170380003426619c0400da905c0e0000d801003014173100e0000d80100305c0e0000d0a0da8000000100e0000d0a02660000400c173880e0000d702c0400c17038000344a80100305c0e0000d1ee5980100305c0e0000d1bc2880000400c17038000342670102400c17038000343980000400c170391e0000d719c0400c0505c0e0000d8
  | 8, 1, 8 => 0x1003a38171440e0000d80000400c0e0000d0442870000400c1703800044ce7010030141703800034268010031b4171f80e0000d8000000100308c170380060000400c0605c0e0000d701003014171440e0000d80000305c0e0000d1bc2270100305c75038a20000d826c0400c1703800034288000048a00305c0e0000d71140400c170b00e0000d80000400c173500e0000d7000800100305c0e0000d719c0400c17038000344a8
  | 8, 1, 9 => 0x19c0400c1703800035b480100334017038000341180000400c1703800034dd70101400c6d05c0e0000d8011e000c17038a20000d864c0b0100305c0e0000d80100305c0e0000d1282680000400c17038000342870000400c1703a580000d71a40400c17038000348280100317817038000356780000400c17038000341170000400d0b05c0e0000d70000400c17038000349470000401417038000342670009b00c1703800034227
  | 8, 1, 10 => 0x790670100305c0e0000d80101e00c171d40e0000d80102400c5e05c0e0000d8000000100305c0e000576010030141703800034288000031781703800034227001980100305c0e0000d70000305c0e0000d0898c719c0400c1703800034c3801003014170380003411800004090171d40e0000d71a4040900305c0e0000d80000400c173100e0007b702c0400d9705c0e0000d80102400c171d40e0000d80100305d0e038000347b8
  | 8, 1, 11 => 0x100317817038000342280100305c0e0000d0898c81140400c17038000347b8000000100303800034286000040500305c000340870000400c17038001ec1170100305c0e0000d044ce80000400c17038000360e70000400c2305c0e0000d70000400c171f8000340870009b01003038000342870000400c1703800034da700004a580305c0e0000d71140400c1703800035a880000400c0e0000d0a0da70101400c171f80e0000d8
  | 8, 1, 12 => 0x400c0505c0e0000d70100305c0e000db0342880100305c51038000347b80000400c05038000342870100326417038000347b800000010241d40e0000d60000400cd005c0e0000d7000040780305c510380d726c044400305c0e0000d8000c90100305c0e0000d70000400c1703800035f170100305c0e0000d1286f8
  | 9, 0, 0 => 0x405c0e0000d09980400c17038000342670100305c5103800035c0400c9905c0e0000d70100305cc403800035c670100305c0e0000d71140400c1703800035c0b0100305c0e0000d70000400c17038000458000100305c000340860101400c1703800035c0400c171f80e0000d70100305c0e0000d1edc0400c6d05c0e0000d70100305c0e0000d129c044400305c0e0000d7
  | 9, 0, 1 => 0x400c0505c0e0000d70000400c170380003580001003038000342860100305c0e0000d0a1c0400c1703800034117
  | 10, 0, 0 => 0x100305c0e0000d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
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
  | 0, 0 => 0xf001ffc01e0000fc0003f007f80e39c73ffff36fffe000000000f001ffc000000000000001e0000ff8003f007f80001f838e07c7
  | 0, 1 => 0xffe0000007ff0fc0003f007f80e39c7001e736fffe07c71f838fffe003fff800f001ffc0000000e39c7001e736f03fffc0ff807
  | 0, 2 => 0x3fff8000001f838e07c70e3800001e000fe39ffc01e7360001c700000000fc0003f007f8f1c638ffe18c9fffe000000000
  | 0, 3 => 0xe39c00000736f001fff8e07c70001ff001e0000001ffc0007ff0001c000007060e3838ffe18c90001ffc0007fff000003ffffff
  | 0, 4 => 0xf1c7c7001e7360ffe003ffffff0e39c7001e736f001ffffff8000e39c7001e7360001fffffffff0001c738e00000000000000000
  | 0, 5 => 0xfffc7001e7fffffe00001e000fffe003fff800000000000000000000038e00000e3800001e0000001ff38e07c7ffffffc0007ff
  | 0, 6 => 0xffe003fffffff001ffffff8000001f838e07c7000000001e000f1c638c01e0c9f03fffc0ff8070fffffc000000f1c638ffe18c9
  | 0, 7 => 0xffffc7001e0000e380000000000fc0003f007f80001f8ffe1fcf0001f800000000001c700000000ffe0000007ff0ffe003f007ff
  | 0, 8 => 0x1fff8e07ff0e39c73fe1f36ffffffc0000000ff8003f007f8fffe000000000000000001e7360fc0003f007f80001f838e07c7
  | 0, 9 => 0xf00000001e0000ffe003fe1ffff000003fff8000001f838e07c70e3800001e0000e38000000000fffe00001e000f007ffc0ff807
  | 0, 10 => 0x1c7001e0000fffffc01e7360000000000000fffe000000000f001ffc01e000f0000038007c00fc1f83fe07ff0ff8003f007f8
  | 0, 11 => 0xf0000038e00000001f83ffffc70001ff38e07c7fe3838c01e73601c7c73fe18c90e39ffc01e7ff0001fffffffff0000003f00000
  | 0, 12 => 0xfffe003f007f80fc00000000000e39ff001e736ffffc000007360001c7001e7360e39ff3fffff7000000001e0000000000000730
  | 0, 13 => 0x1c700000000e000000007300fc0003fffff80e00000000730f001ffc0000000001c00000706ffffc7001e736f001ffc000000
  | 0, 14 => 0xfffe00071f8380000003fe180000000000000000001c7001e7060001fff8e07ff0001c7001e000f0000000000000001f800007c7
  | 0, 15 => 0xf1c60000000000000000000000ffffffffe1ffff000000000000000000001e000f1c638c0000c90001f80000706f039ffc01e006
  | 1, 0 => 0xe0000001e730f0000000000000000003f007c00001f838e07c70fc0003fe07f8000038ffe18c90001f83fe1fc7fffe38ffe18c9
  | 1, 1 => 0xe39c7001e0000fc00000007f8f000000000000f1c638ffe18c90e01c70000730f1c638ffe18c90ffe003f007f8f1c6003fe1800
  | 1, 2 => 0xfffe0000000000000003f1e0000e39c7001e7360000003fffffff000003fff800f1c7ffffe1ffff03fffc0ff8070001f838007c7
  | 1, 3 => 0x1e000f000000000000f001fffffffff0001ffc000000fffff838e07c70fc0003f007f8f000000000000ffffffc0007ff
  | 1, 4 => 0xfffffffffffff0ff9c7001e7360001f800007c70000003fe00000e380000000000e39ff38fe7f70001c0000070600003838e07c7
  | 1, 5 => 0x1fffffffff0e39ffc01e7360001c73fff8000001c700000000000003f007f80fc0003f007f80ffffffffffff0e38003fff800
  | 1, 6 => 0x3fe18000001f83fe07c70fc0003fe1ff80e39ffc01e7ff0e0000001e000f1c63fffff8c900000038e000001c6003fe18c9
  | 1, 7 => 0x1f83fe1fc70fffc73ffffff0e3800001e736ffffffffe1ffffffe07c71f8380001f838e00000001f83fe07c70001c7001e000
  | 1, 8 => 0xfc0003f007f800000000000000001f838e07c70ff9c73f1e7fe0e3800000073001c0003f007f8f1c7f8ffe18c9fffe38ffe1fff
  | 1, 9 => 0x1f83fe1fc70000003fe18000fffc7001e736fe39ffc0000000fc0003f007f8f001ffc01e706ffffffc01e736f001c70000000
  | 1, 10 => 0xffe0000000000e01c7000073600000000000000001c700000000fc0003fe07f80001c700000000fc6003fe1ff9f1c638ffff8c9
  | 1, 11 => 0xf001ffc000000f1c7ffffe18c9f00038c000000fffe00071f800ffffffc01e7ff0e39c700007360e3800001e7300ff8000000000
  | 1, 12 => 0x1f838e07c70ff8003f007f80ffe00001e7360001ff38e07c7f001ffc0ff8000000003fe00000e39c70000736ffffffc0007ff
  | 1, 13 => 0xf001c70000706fffe38ffe18c90e39c7001e736fffe07c01e030fe39ffc01e7360001f800000000001f83fe1fc70ffe003ffffff
  | 1, 14 => 0xfffe07c01f8380001f838fe7c70e39c00000706f001ffc0000000e39ff00000000fc0003f007f8ffffffc71ffff0000003fff800
  | 1, 15 => 0xff8003fffff80000003f00000f1c638ffe18c9f1c63fffe18f90001f838e07c7fffe00c71f8380001f800000000ffe00071f838
  | 2, 0 => 0xf1c60000000000fc0003f007f8fffe38ffff8f90001f838e1fc70001f83fe1fc70e38003fff8000001c038e0706f1c638ffe18c9
  | 2, 1 => 0xf03fffc01e0070fc0003f1e7f8f1c6003fe18c8f001ffc0000000000000000000fffe00c71f838f03fffc0ff807f001ffc01e736
  | 2, 2 => 0xffe003fe1fff00000038e00000e38003fe18000fc0003f007ff0000003fff8000e380000007300fffc7001e73effc1ffff007f8
  | 2, 3 => 0xf1c7fffffffff0001ff00000000e01c00000736ffffc7001e7360e380000000000000003f000000000003fff80000000038e07c7
  | 2, 4 => 0xffe003fe07ff0e39c0001e7060fc1c73f007f8f001ffc0000000fc6003f007f90e000038007f00ffe003f007f80fc0003f007f8
  | 2, 5 => 0x1fffffffff0000003fff800ffffffffffffffffe07c71f838f1c6000000000f001ffc01e7360ffe003ffffff0e3fc7001ff36
  | 2, 6 => 0xf1c638ffe18c90001ff38e07f7f03fffc000007fffe00c71f838fe39fffffff360001c000007060001fff8e07c70001fff8e07c7
  | 2, 7 => 0x1f8f8e1fc70fc0000000000f00038ffe18c9f1c638ffe1fff0fc0003fe1ff801c0003f000c80001c000000000e39c7001e736
  | 2, 8 => 0x1e0000e39c7001e7360fc0003f007f800000038e00000001c70000706f00638ffe18c9fffe000000000
  | 2, 9 => 0xe39ffc01e7360e39c0001e736fffff83fe07ff0e39f838e07c70fc00000007300001f83fe1fc70e39ff38fe7f7f007ffc000001
  | 2, 10 => 0x1fffffffc70ff9ff001e7ff00000038e0000fffe38c0007ff0ff8003f007f8f1c6003fff8000e000000007300000003f00000
  | 2, 11 => 0xfffe003fe00000000003f000000e39c7001e7360e01c00000736f1c7ffffe18c90001ffffe18c90e380000000000001f838e07c7
  | 2, 12 => 0x1c0001e7060001fff8e07c70e3800001e7360fc00000000000001f838e07c70001f838e07c7fffe07c0000380001f83fe1fcf
  | 2, 13 => 0x3fe0000f1c638ffe18c90000000000000f001ffffe1800fffffffffffff0ff8003fffffefff9ffff007f80000000000000
  | 2, 14 => 0xffe003fffffffffe07c71f8380fc0003f007f80e39c03ffff06f1c638ffe18c9f1c7f8ffe1fcf0000383fe18c1f1c638ffe1800
  | 2, 15 => 0x1c000007060000003f000000001f838e07c70ff8003f007f80001c0001e706fffe38ffe18f90ffe000000000f03fffc0ff800
  | 3, 0 => 0xe01c7001e7300fc0003f007f80001fffffffff0001f83fe07ff0e39c7001e7360001f83fe07c70fc00000007f80000003f00000
  | 3, 1 => 0xe39c7001e7360e39c7001e736f00638ffe18c90001c7001e736ffffffc0007fffffe0038e00000e39fffffffff00000038e07c0
  | 3, 2 => 0xf0000000000000ffe003ffffff0ffe003f007f80e39ff001e736ffffc73ffff36ffffffffe1ffff1c038ffe18c80fc0003fe1ff8
  | 3, 3 => 0x1c0001e706fffe07c01f8380e38003ffff30f00038ffe1800f1c638ffe18c90000003fe1800f001ffc000007ffffffffff800
  | 3, 4 => 0xfffe07c01e038fffe07071f830fffe00071f838ffc1ffff007f800000000000000fc0003f007f80fc0003f000000001c7001e000
  | 3, 5 => 0x3fff8c90001f838e07c7000000001e0000ff8003f007f80fffc7001e736fffe000000000f0000000000000e39c70000000
  | 3, 6 => 0xfffffc0007fff001ffc0000000ff9c700007fe0001ffc0ff807fffe07001e030f1c600c701808fe39ffc01e0000000000000000
  | 3, 7 => 0xe380000000000e39c7001ff360fffc7001e736fffe07071e0380001fff8e07c7f1c638ffe18c90000003f007c0fffe07c71f838
  | 3, 8 => 0xf00038c01e000fffe00001e7360fc0003f007f80fffffc01e7ff0e3fc7001e7370e38003f00000ffffffc0007ff0fc0003f007f8
  | 3, 9 => 0xffffc0001e706f000000000000f000003fe1800fffe003ffffff0fc0003f007f80e39c73fff800f1c038ffe00c9f001ffc01e000
  | 3, 10 => 0x1f83fe07c70e39c70000000ffc638ffe18c90e39c70000736ffffffffe1fff0e39c7001e7ff0001ff38e07c70001c70000000
  | 3, 11 => 0xf00038f8e00c1ffffffc0007ff0000003fe18c9fffffff8e07ff0e39c7001e736ffffffc0007360e39c7001e706f001f8c000000
  | 3, 12 => 0xfffe0038fe000fe3fffc01e737fffe003fffff8ffffc73f1e7fe0001c038007c60000003fff8000000003fff800fe39fff8fe7f7
  | 3, 13 => 0xffc1ffffffff8fffff83ffffc70ffff83fffffff001fff8fe7c7fe39c7001e7360fc1f83ffe7ffffffc70000736ffffffc000000
  | 3, 14 => 0x1f83ffffc7ffffffffe1ffffffe07ff007f8fffe38c0000c90001c73f1e000ffffff38fe7f7f03e07c01f800fe39ffc000730
  | 3, 15 => 0xf00638c0e1801f1c638c000000000000001e736f001fffffffc70ffe000000000ffc0003fffff8fffe003f00000fffe38fffffff
  | 4, 0 => 0xe39c73f1e736fffffff8e07c7ffffffc0007ffffc1ffffe07ff0fc1f83fe07ff0fc0003fff8000001c7001e7360000003f1e000
  | 4, 1 => 0x3fff80000000000000000000003fff8000e39ff38fe7f7ffffc700000000e00003f007300fc1c73f1e7f8ffc638ffffff9
  | 4, 2 => 0xfc1f800007ff0ff9ff3ffe7fffffffff8e07ff0001ffc0000000e000038fe7f0f001ffc000000ffc6003f007f8ffc638ffe1ff9
  | 4, 3 => 0xfc1fffffffff0ff8003f1e7f80001c73ffff3600000000000000fc0003fffff801c0003fe18c8ffffffff007fff03fffc0e1807
  | 4, 4 => 0xffffffc0007fff001f838e07c70e380000000000001fff8e07c70ff9c73fffffefe38000000000fffffff8fe7fff1c7ffc000000
  | 4, 5 => 0xe01ff38e07f70e39c73ffff360000003ffffc7ffc6000000000fe39c7001e7360e3800001e736ffffff3fffff7fe39c7001e736
  | 4, 6 => 0x1ffffff807f001ffffff8000e3800001e030f1c638fffffff0e39ff001e7360000003fff800fe3800001e0000e380038007f0
  | 4, 7 => 0xff8003f1e7fefff9c73f1e7fefe39ffc00000000000000000000e3800001e736ffc600ff01ff8000007c71f838fff9ffff1e7fe
  | 4, 8 => 0xff9c70000000fffff8ffe1fcf0000000000000f001f838e07c7000000071f838000000001e0000001ff38fe7f70ff8003f1e000
  | 4, 9 => 0xff9ff3ffffff0001ffc01e736f00600c0018000ff9c73f007f80000003fe00000000000000000ffffffffe07fff001ffc0007c7
  | 4, 10 => 0x1ffc000000000007c01f8000fc1ffff007fffffff83fffffff1c7ffc0007ff0ffe003fffffffe38003fff800003e0000ff807
  | 4, 11 => 0xc701808fff8003f007f8fffe003fff80000000038fe000f000003f00000ffffffffe18c9000000000000000000038fe000
  | 4, 12 => 0x1f838fe7c70e0000001e7300e38003f007300000003fff800ffffffff1e7fe0000003f1e000ffffffc01e7fffe39ffffff800
  | 4, 13 => 0xfffe003f007f80001c700007360ffff838e07c70fc000001e730ffffffc01e000fffe07c000038f001fff8e07c70001f838fe7c7
  | 4, 14 => 0x39c70000006fffff80000000f1c638ffe18c90000003fffff8ffc1ffff1e7f8f1c63838e00c1f03e07c0000000ff8003f1e7fe
  | 4, 15 => 0x1f83ffe7c7ffffc70000000f001ffc0ff8070000003fe18000000000000000f001ffffe00000000003fff8000e39ff38e07f7
  | 5, 0 => 0xfffe003fe1800ffffffc000038000000071f800f1c7ffffff8c90e39f838fe7c7ffc0003f007f8ffffc700007360e39c70000736
  | 5, 1 => 0xfc1c73f007fe0fc1f83fffffffffff838e07c7ffc7ffffe1ff9ffffffffe1ffffff9ffc0000000e380038fe7f7f1c7ffffe1fcf
  | 5, 2 => 0xf000003fff800ffc00000000000fc1c73f1e7feffc7f8ffe1fff00000000ff800fffe0000000000fffc7071ff3efffe0000007ff
  | 5, 3 => 0x1ff3ffffc7f1c600c0000080001f83ffffc7f001ffffe18c90e39c0001e736f1ffffffe18cf0ff9f83fe07fff1c7f8f8e07cf
  | 5, 4 => 0x1ff3fff800fe39ffc000706ffffffffe07ff0e38003ffff36fe39fff8e07c701c60000000c9f001f83fff8000ffe000000000
  | 5, 5 => 0xf1c7f838e07c7ffffffc701ffff1c60000000000001c7001e73600000000000000ffe0038e07c70e39c73ffff360ffe003fff800
  | 5, 6 => 0xf001ffff00000000038fffffff0001c73fff8000000003ffffff0e39c70000730f000000000000fffe003f007f8fffff838e07c7
  | 5, 7 => 0xfffffffffffc70fc0003fe07ff0e380000000000e39c738fe736fffe38c0000000e39c7001e7360001ffc000007f007ffc0e1801
  | 5, 8 => 0xe38000000000003e0000000070000003fff80001c6000701808ffffc7001e736fffe003f1e000fe39ff001e7360001fff8fffc7
  | 5, 9 => 0xe38003ffff36ffffffff007ff0ffe003fff800ffffff3ffe7fff001ffc000000ffc1ffc0000000001c7000000001c7f83fe1fcf
  | 5, 10 => 0xffc1f83fe07ff0e39c70000736ffffffff007f8fffff800007c7ffc0003f007f80fc0003ffffff003807001e000f1c7ffc701808
  | 5, 11 => 0xe39c73ffe7360e01c0001e73601c638ffe18c9003800001e006000038ffff8c90001ffffff8000000003fff8000e01c7001e736
  | 5, 12 => 0x1ffffe1fffffffff38e07c7ffffc73fffffe0fc1f83fe07ff000000070180001c0383fe00c90fc1c73fffff800000000007ff
  | 5, 13 => 0xffffffc000000000000001f8000000003ffe0000e01f838fe7f70001ffffff8000e39c73fffffffffffffffff360fc0003fffff8
  | 5, 14 => 0xf1c600ffff8080e01c03ffff36fe39c73ffff36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd31ffdb7eb7acfc0dbff4cff89ebdd7bffff36ffff242491485f921ffd248a68849492bfff9125ff94d7f147fc224bf838e27c7
  | 0, 1 => 0x824a929248c854fc0497f047f81e39c7093e736ddb407c71d838ffffb6bfffd97fdb5fff6d9a689ebdc72dbf736b03fb680fb807
  | 0, 2 => 0x849492bfff912a6dff83cf37c71e3986093e516ff39ffdb7ef7e9cb5c72499220cfd4497f957f8e1c638f6c18c9ffffb6b6d9c85
  | 0, 3 => 0x1e39c50936736fb6bfffaeafef3c31ff197e3720000494000268224be028a27871e391cd250c4c8494496491268f921240926112
  | 0, 4 => 0xe1c6e32daf3b306de002db75979ebdd7bffff36fdb5ffffffb7a9e39d79b7ef360000dbdb6eb7a3a6bf738ea7a7a6df202491485
  | 0, 5 => 0x1e7bc7093e7b7ffffb6bfffd977b6bb69b6ed97849492b6d9800224bb038e25879ebd862dbf5163a6bff38ea7e77b6b6d40006ed
  | 0, 6 => 0x24a0009265977db56d6db737aa6dffabefbfc78494822dbf1126552aa493e1db302bb6806a80706dedbf6d9eed614238d2408c9
  | 0, 7 => 0xffffe72dbf7b73e7b242090485cfd4dbffddff8224bf8fae2fcfa6dffab6d9ec5d921dfd248a68024a0000004854fca497f047fd
  | 0, 8 => 0xa6dff97cf37ef9aad55b6c1e24fffffff6d9eed7ffb6d7f947fdffffa6249948518210409261125ff14d7f147f8a24bfabaeafc7
  | 0, 9 => 0xfd31a6093e11202ce002481485fdb5b6bfff912265bf838f27c71a2986092e5161e39040010404ffffa62dbf597a006b280eb803
  | 0, 10 => 0x1c31c7093e3321effdffffffff4d00495b04378fffffff6d9eedfdb5ffffffb7afb6b6d7a807ed6fcbf97fe67ffdffd4d7f957fc
  | 0, 11 => 0xfb6bb6baead87a6dffabffffd77b6bff7aea7efe71838db76d5e18e7c724892a19ebdcf6dbf77e000049492637a4d80497f04378
  | 0, 12 => 0xffff6d7f957fdcfd40024914807f39ff5b7e77effffe52db77b71821c7092e332beffffbfffff78410929b7e9124900495b04378
  | 0, 13 => 0x1821c700082204f00494904778cfd4dbffffffa4f00495b04778fffffff6d9eeda24be228aa787ffffe72dbf7b7fb6bfff2c8eed
  | 0, 14 => 0xddb4040515010848410bfc591080009292488001e39c7093e736224bf978e27ef9cb5c72dbf332fdb5242491000224be808227c7
  | 0, 15 => 0xe3cf2024814858494002491000fbef7df6c1eed7921240000000041082093e11261422840000c9224bf838e27c7b039b6807a806
  | 1, 0 => 0xe10c3093e732ffff2424914854fc0497f047f8224bf818627c7cfd4d97ff77fa000018d240848a6cff8bfe7fd7ffff3cf6d1ccd
  | 1, 1 => 0x1e39c7093e7364f404949047f8f921ffd248a68e1c638f6c18c91e21c7090c730e5d638f6d18c94fde497f957fde1c630b6c1881
  | 1, 2 => 0x7b6b240000485849492bfff912beffe72dbf7b70000000926112ffffb6bfffd97e1c679f6c1ae9303f2400b3007224be838227c7
  | 1, 3 => 0x1c3186093e112fb6b242080485f921ffdb6eb7a0000dbd248a68fffffc3cf37c74fc0cb7f0c7f8f921240000000ffff6d64916ed
  | 1, 4 => 0x7b6bffdb6efffdffdc72dbf7b6224bf818627c78494903ff7112beff2424914853e7bff39fe7f70209c2082a706224a3838e25c7
  | 1, 5 => 0x8000dbdb6eb7a1e39dfdb7ef7e9cb5d7bfffb321c21c7092e3324900495b04378efcb697f847fd06dedbfffffff9ebd96bfffd16
  | 1, 6 => 0x808490bee390226dbf83ff67d7cfc459ffc5ff81e39cf493e77e1e3186093e512e1c63af6c98c9800092baea90200c6002481081
  | 1, 7 => 0x224bf8bae2fc71effc72dbf7b706180009365167b6b7dd240eed5db4054515038224bf838e27c7a6cbfabfeefd71821c7092e332
  | 1, 8 => 0xefdf697f957fd00008200080007b6bfd7ae27ef5ff9cf7f3e7fe1e3945091473441c0497f043f8e1c7faf6c9ac9e3ce38f6c1ccd
  | 1, 9 => 0xa2cff8bee3fc7808410b6c18001effc72dbf7b7ff39ffd258e6ccfd4cb7f9d7f8ff39ffdb7ef7effffffffffffff921e70008220
  | 1, 10 => 0x1eff0424914851e29c7092e73684109292588005921cf5208268cfc0dbffeeffa9821d79248a204fc6497f857f9e5d6baffff9db
  | 1, 11 => 0x79216d4000268f9e7fff6c9ae9e10038d240848ddb406871d8107f7bef493e7ff1a294500006241e39c7093e7365ff9042410484
  | 1, 12 => 0xeb4bfbfaeafef4fd8497f147fc06de002db7597ba6bffbaeafe7b035b680fb8020480903fe61121e39c7093e736fb6bffd248eed
  | 1, 13 => 0xfb6be728aa7a7e7de38f6d1ccd1a29c7092e736ddb407c71d838ffbdfffffff7e6901f95240268a6dff8bef3fc702ce002da7597
  | 1, 14 => 0x592007c008828265bfa39fe7d71e39c40832706fd31ffd258a683e7bff30d86e54b40495b047f87fff6d45156fd9cb596bfff912
  | 1, 15 => 0xdffddfffffffe0490003f1411061422840000c9e1c639f6c18e93a6bfc38e27c74594004515018a001fa9248a400494000515010
  | 2, 0 => 0xe5d6202491081cfc0497f047f8e5d638f7d58d9a24ff8b8e3fc722cff83ce37c7beffb6bfffd97224bf038e2787e1c6baf6c98c9
  | 2, 1 => 0x303ba6003a0074fd0cb7f3e7fae1c638f6c18c97921ffd248a68c900dbd248a68c59400c715818102096806a802f921ffdb6eb7a
  | 2, 2 => 0x4fce497f857fd3a6bb638ea5879ebd14b6d1c044fc0497f047f8beffb6bfffd975f394d5b1477c1e39c7093e736ffe1ffff4cff8
  | 2, 3 => 0xe1c6fbffefbfb3821ff10482601e29c50926736fffff7bffffb71e39860018404848092bf4c910cd94dbffffb7a224b2028a2587
  | 2, 4 => 0x4fde497fb77ff1e39c6093e7165fe1cf7f0c7f8fd31ffdb5cb784fc2497f047f94f40497b047f8cfde497f957fd5fe14d7f047f8
  | 2, 5 => 0x8494dbffffb7a0000929b6e9127fff6d6db77ffddb405c715838e1c6202481081e100fbdb6eb7a86de002db75971e3dc7093f736
  | 2, 6 => 0x61c62864810c9224bf938e27e7302b2400000058494008515810ffbdfffffff7e224bf038e2787224bfbfaeafef3a6bfffaeafef
  | 2, 7 => 0x224bf8b8e2fc7cfd4dbf6d9ee8e10038d240848e1c638f6c18c9cfc4dbffcdff84dc0497f043f8224be028a2787be7be729be7b7
  | 2, 8 => 0x224ba028a25871c31c7093e332df39dfdb7ef7e4fc0496d047f88494903cf31021a29c7082a726800418d2418487b6b242080485
  | 2, 9 => 0x3e39ffdb7ef7e1e39c7093e736fffffd7ff77ff3e7bfc38f27c74fc0497f047f8a2cffabeebfc7be7bffbbfeff7f923ffd248a69
  | 2, 10 => 0xdbdb6eb7a7f7bef493e7ff00009238ea102634a2840004cddff94d7f147fce5d6b2bfff9934f80497f047784900495b04378
  | 2, 11 => 0xffffb43ff7597849492bfdd9101e39d79b7ef360e09c10926736e1c6fbf6c9ae91821dfd248a689e39969258c04a24bf838e27c7
  | 2, 12 => 0x619c2093e716224bf838e27c71e390409365166fcb202480485224bfa38ea7c7265bf839f67d75920054000028224bf838e27c7
  | 2, 13 => 0x849492bfff912e5d6baf6d98c9beff242491485f9a5fff6c9a687b6b6d49267ff06dc002db7596fff9ffff5cffc59214d5200268
  | 2, 14 => 0x926112592007c30c838cfc059ff44ff89ebdd6bffff1620c6202481081e3cff8fee3fcfa0c638b6c18c1e1c638f6c18c9
  | 2, 15 => 0xa24bf2baeaf87cd94497f95378a24bf8bae2fc75fe94d7f047fca6dfe22dbf797e1c638f6c18c94fde002491485b03fb680fb807
  | 3, 0 => 0x1e31c7093e7325fe1cf7f0c7f8224bfbfbeefff0000d95b6637a3e7be729be7b7a6dffabffffd74f40495b047f88494003f95110
  | 3, 1 => 0x1e394509367361a29450926736200238d2408490000c3092e3327b6b6d40006edffffb6befbd871e39dfdb7ef7e224bf838e27c7
  | 3, 2 => 0xf921b692488004fde497fb77ff06de002d95595beffffbfffff7fffff7bffffb7e3ce79f6c1eede1c438f6c18c8cfd459ffd5ff8
  | 3, 3 => 0x1e39c6093e71659340540110289ebdd7bffff36e18438f6c184861c638f6c18c9808492b6c9800f921ffd248a68fffffffffffff
  | 3, 4 => 0x5d3007411c038ddb407871d830ddb407c71d838fff5ffffddff8c900495200268cfd0dbff5cff84fc0497f047f85d31cf5b3e37a
  | 3, 5 => 0x849492bfff912224bfabaeafc7841082093e1125ff9cf7f1c7fc9effc72dbf7b77fff242491485f9216d52002681e39c70018624
  | 3, 6 => 0x24a4940006edf9a5fff6c9a685b694d40006ec000092806a802ddb407051d030c18400c601808ff39ffdb7ef7e1821860008000
  | 3, 7 => 0x9ebd0424914049e3dc7893ff363effe72dbf7b7ddb407471d0386b4bfbfaeafefe9c6fbf6c9ae9a6df683f957d55920054104038
  | 3, 8 => 0xe510badb7e95affff242db75974fd0497f147f81e7bcf493e7ff1e3bc7093e7375fb94d7f1477c634a6940006ed4fd0cb7f1c7f8
  | 3, 9 => 0xffffe62dbf797fdb5b6b6d9800e18430b6c1800ffff242db75974fc0dbff4cff89ebdd7bffff36e1c238f6c08c9b031b6807a802
  | 3, 10 => 0xa6dff83ff77d79ebdd7b6d9e24efcf38f6c1ccd1e29c509267367b6b6d40006ed1e39c7093e736beffff3cfb7e79821c70008220
  | 3, 11 => 0xe14238f2c08c9fb6b6d40006ed0000000000000fffffd7cf37ef9e39c7093e7367b6b6d40006ed1e39c7093e736e101f8d240a48
  | 3, 12 => 0xffffb63dff5973e3be7093e737fffffffffffffffffef7fbf7ff224be838a27c70494002db71128494002db7112ff7bfffbfefff
  | 3, 13 => 0xfff5ffffffffafffffebffffd726dff83df77d7ff7bfffbfefffffbde72dbf7366fdbfb7ffe7ff7b6b6500006a57b6b6d40006ed
  | 3, 14 => 0xda9b6eb52fbeffff6c9eed5fe04d7f047f8ffff2c64914cd5db1cf7f3e37affffff3dff7f79034068019800ff39ffdb5cf7c
  | 3, 15 => 0xa0063080c1801e1c638f6c18c90000000926112fffffffffffff06de002491485fff5ffffffffaffffb6bfddd95e7de38fff7ddf
  | 4, 0 => 0x9eb9d7bf7ef36fffffffefbfef7f7b6d40106edffebffffeefffefdff97ff77ffefdfb2bfffd970209c3092e7360490823f3e112
  | 4, 1 => 0x494003fb711218210400000000494822dbf112beffff3dff7f7fffff7b6d9ea54f80497f047785ff1cf7f3e7faefd6fbffffffb
  | 4, 2 => 0x6b4b6940006ed7ffbff7ffe7ff7b6bfd78e27ef2001fbd248a680e50db39fe7f27921ef4008268efc6697f857f9efc679ffc5ff9
  | 4, 3 => 0x4fc0dbff6effa5ff9cf7f3e7fe8494d3bfffb3204108200180004fd4497fb77fac1c418f6c18c87feb6d7f047fdb02f3480c1805
  | 4, 4 => 0xfffffff6d9eedfb6bfc38e27c79e390400104040000dbda6ab6adffddfffffffeff392400104047f7bff79fe7fff9e7fff6c9ae9
  | 4, 5 => 0x3e6bff39ee7f71e39d79b7ef3606de002db7597efc6202481481ff39ef5b3e77e061882093e516ffffffbfffff7ff39e7093e736
  | 4, 6 => 0x849492bfff912f921ffdb6eb7a0410000114010e1c638ffe79dbbe39ff9b7ef760494903df7112ff39b69b7ed163e7b6d39947f5
  | 4, 7 => 0x6d8002d36596fff9ef7f3e7feff7bfff2d8eed00009292488000e18410936736cfc449ff05ff8000003c30c838fff9ffff7effe
  | 4, 8 => 0x5ff9cf76186ecfffffcfef3fcf8084002481000fb6bfebaeafc700000001040100410000936112224bfb39ee7f75ff9863f3e596
  | 4, 9 => 0xfffffffffffff0000dbdb6eb7a80040080018005ff9cf7f1c7fc848092bfee9120410000914110fffffffffffff7b6b6d40006ed
  | 4, 10 => 0x4900dbd248a6800000280088004fc0497f047f8fffffffffffff61426940002e986de92bfffd97ffbdb6bfffd16001e0000b3007
  | 4, 11 => 0xc200808fff96d7f147fcffff242db7597841092bbfe912fdb56d7f95378fffffff6d9eed041000001000004109239fe112
  | 4, 12 => 0xa6dffa3dff7d7cf10dbdb7ef7a9ebd453f95734808492bfef912fffffffffffff849092bf7e912ff7bffdb7efffffbdfffffff7e
  | 4, 13 => 0xffffffffddffd000041000022026dff83cf37c7cfd4c32dbf7b2fffffffffffffffff2564914adfffffffefbfefa65bfabbfefd7
  | 4, 14 => 0x1029040000004fffffd76d16edf9e73cf6c18c90000dbdb6eb7afff1ffff7effae1c63834c10c110200400000004fd8497f367fe
  | 4, 15 => 0x26dbfa3ffe7d7ffffe724996a5f921ffd26aa6a00840024810008000000000000fda1ffffeeb7a000092bbee9123a6bfd38e27e7
  | 5, 0 => 0xffff34b6d1c85f921ffd248a68000002830c810fdf7ffffffbfb3e7bfe39fe7d7ffe16d7f047f8ffff6524916a51e29450904734
  | 5, 1 => 0x5fe9cf7f2e7feefdffbffffffffffffebefbfc7ffe7ffffcdff9ffef7dffc5ffdfff9fff658eec065a0029b6597fbeffffeebfef
  | 5, 2 => 0xfdb5ffffffb7affe12424004804fc0cb7f2e7faefcff9ffe7fff000092806a8027feb2424004851ebdc70d3f736ffff242491485
  | 5, 3 => 0xbeffffbfffff7410000400000826dff83df77d7f921ffd248a680619c00936716f1ef3cf6c18cd7ffbfd7ff67ff634bf878e27cf
  | 5, 4 => 0xbcb5ffbfffb72ff39ffda7af6e7febfd7fe67ff069c002db7516ff7bfffafafef0042000000081fdb5febfffb5286de002491485
  | 5, 5 => 0xe3cff83ce37c7fbef6dc601eedf9e72424810810410c3093e3321c3104001000006de002cb35871ebdc72dbf73606de002db7597
  | 5, 6 => 0xfdb5ffffddb78000018db6695addb5dfffffb7a849492bfff9121e39c7091c734e1002000000007feb6d7f047fd7b6bfc38e27c7
  | 5, 7 => 0xfffffffffffff06ca002da659706180000104049e39d7bbfef36ffff3cf6d1ccd0618c3093e7360000000000000f927ffd2c9a69
  | 5, 8 => 0x1a29040000404000a000000005000000092611200840004010007f7be7093e7b7ffffa63fbf597ff39ff197e776224bfab8eafc7
  | 5, 9 => 0x869c92bfffd16ffff6d7f957fd86de92bfffd97ffffff7fff7fff9216d4000268fff5fff6d9ee81c31c7001822022cff83ce37c7
  | 5, 10 => 0xffebfd7fe67ff1a29c70008624ffffffffddffd7b6b6c00006c5ffeb6d7f847fd4fc0497f267fa1030060018000f9a5ffd649a68
  | 5, 11 => 0x1eb9d73ffe7360e19c3093e73600c618f6c18c9001800003200684949affff95a0000dbdb6eb7a049492bfff9120e00c3092e732
  | 5, 12 => 0x59d240a68ffffff3cfb7e7fffffffffffffefcbfbffeefff808400860180061c23876c00c9dff5dfffffffa0000000000000
  | 5, 13 => 0xffff6d64916ed80140280198000490923ffe1122e5bfb39fe7f78494dbffffb7a1e39c7093e736fffffffffffff06d4002db7592
  | 5, 14 => 0xc59492ffff91a8e9dd3bffff36ffbdf7bffff36
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 755 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 755 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 755 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 755 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 20
  | 6 => 839
  | 7 => 1639
  | 8 => 305
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa236393d95f1db2279f8ddfd63a014d0523880114c129be449068e38487e6dd7471d82563b08a517385daf3737de6858337c4f182d0d91132c48d1f82abff2ea2a59adb80e43f39501eeb34a00b02183
  | 6, 0 => 0x91cbec10905968809041a2308cf8c1508b2bd32089a88fc089995e0088eb07a085d874a08378ea20821ca5f0814f18507ed6cb107d415d607beb8b707aaada107785cd1071b3a9b06eeb90d06d8a59006ae821306a3543f067f54230644d4d205d5f1bd056b79ef055b3ed90541218805058b9404ea178b04cd2bd404c984fc04c49213047e1cc5046fea3e046c475b044a90900433b65503f476ae03d7f6f60343e70f03186e3402e41be102d7bf4a02b960e702a2022f02930629021ea73e01dc3d2401d2850701b3b19f01ad16a60156e8320145eb2d014524710129d0300110a21400d84245009a857a004f0af7002f13e9002b853a001cc1890003b9e7
  | 6, 1 => 0x1570477215573f18152ee472151553b414fd7fa2144be1ce1436a79e141fb19613fe6f8213fd2fb913fc518613eb644713e6bee013db0d4113bd5cae12b488421292b71111dd35a311bccb9b119652021172cc63116389f0115544bc111ec11511087dbf10badcef10b0e62c106750591050819f0fabff960f5f31d50f5cfccb0f1ce75c0f0663670e71939b0e1a86fa0e00a2b30d9696ab0d575abb0d400a290d0e89770ce130140cc775d60cc5732e0cb920ee0c8642670c7ab3ee0c7896ba0c6917d10c4940b50c39d0430c28af840bcce8d10ba4357e0b3ba1cc0ada72780aaf0f4009fac164099d71950991241c0967f9c4093fdaab093c0f72093b0d16
  | 6, 2 => 0x1f5ead561f45c32c1e90d13c1e8800171e73eddc1e39b1d31e2075a61dd1a8da1daff8c81daedb1b1d7735ad1d356e891cfe65471cc182351c9430671c8486b41c7f6a061c6c82031c6a151b1c69ae7b1c1599361bf70f3b1bf458b91bca1f901bc0dcd51ba3d1fb1b75a23d1b57e0501b5688da1b4faf6a1a787f001a68249c1a55082c1a44d00b1a1912d419ad2db0199dd98219550f6e192804141922b658191916541914db5018f60d5318eafc1118a125851813ad341807cca5176cc036172e256416ebadc816d9351a16c3ec7f16b29ffd1649efaf1634c5b0162d5969161caf0315d79e9815b9336615b2201715ab6afd159af205158f87af1576254a
  | 6, 3 => 0x2bc482f62b9b21362b5df07a2b34b8ce2b2c1e502b0b140b2afa190d2a9b29652a95cdd82a6ed5762a38e3ab2a13841f29def72c29ddfc4f29d1f1ee29c4d60729b577c7298e5e272975845229555d0d28d1ecac28ba9219284991fb2836c606282461eb28215c892821593d281a309b27ba496227a47dc527848c0f2756f47b274fb337274737c5273fadf126ec4dcf26d4ec7c26cde7eb269c9c7d262df01325e0a51625bcddfd25b2b6c12535339924fb25fa24c7f8b824b9bd03249ba9502485b4cd241bc5a52370488923317c97230343ab22d4940721e50c8a21340ee020cf5da92072713b205255492029593a201d1fb21fb0eb3c1fa305d01f7ade8e
  | 6, 4 => 0x39058eba38ff2a75388289db37ce69f337bf084437933dd2377fe9dd376e9f62374ae36737470bf536eb735036c5ced436a09d1b368bd6983682266636775faf35c0df8135b0ea7535a49fce355f784b350dd87534f993e334ac733d345e6f3a343c80e2336e5833334575f8332c0fbd330d526632b8271a32ae01bb3242ecd4323d506b3227e91a321b867b3209d3f2318fb6fe318b1b2930f67cc7309de2553096b636308c97da3065c415301c3c5a300f3fa82fe53cd02f68640d2f5da5912f4027cd2f3dbf3f2f1ce9512e98b8a22e63ddd02e5f46852e3925d42e2bd0ed2e19cbb92dd4022c2dcd420a2cc5d7ef2caa0d072c8c01bb2c874e7a2c36077f
  | 6, 5 => 0x45e35d5545e2e31d45d645a545d12feb457ef2ec44bcdf3644ae30d344a430ee444a5d4744404b2044093615438616484373c8be4343be48432ff0534300856042955698427b69f9422a0afd421233db4190ab504174558a415c7686414c871840b79ec340aecdec409b4086405963fe400d98143ff1022c3fcb5f0a3f8c3a5b3f6227b63f4436e83f2ab8223ede31f23e8712893e713db23e69c5533e5af17f3e3054a93e20358c3e1e53e33e0bf3ba3d9fb2323cac4b7c3c9cca3f3c92a4233c6822373c650acb3c1b51953c1454cb3c0bf0c73ba02f803b75fd883b74dead3b60550c3b55c4793b2951b13ab7d9cd3a0a520939abacff395b4d5b3953832a
  | 6, 6 => 0x5528cba0550c5ad854eab43454ad81e65489ee78547f4487543ab7d353a4373e5394457453681d6553460cee52b48171529601c351cdde6a51a6c6d5518ce2ba51534535510cec2750ee46d0509c5611506ee3fb502c27df502baee0500e2ebe4ff071db4fcf68cb4f24da4c4f01be624eee07244ecfd7ca4e4e11f64e4c7e9d4e3d00674d7196084d1ae56d4cd1cf914cc0f1634c7b4d4f4bea17a24bc8c95b4ba33e134b94337a4b76aa3e4b5b87674b528ff14b29fd544b16a4394a9f845f4a7b342649fb9e8a499f2ed3494d68ae487335cb4855dcdf4846332c483bc52d4785368a472aeace471b9a55470de64b470d86af46b1042a467372ee45faa0e0
  | 6, 7 => 0x641b7ba0639bc91e637e33af63723c7a63353c9963244e0362c07b1262793008625f94916254f2fd624eae1c620a306461b30835614fd95e60f898fe60f1da1460bb405b60ad6dcd609df2bb6055f8055fe41af05fc76e9d5fb9147d5faf886c5f2d6e3c5e8e53bd5e8586455e7326345ded12e85d641ff35d2230ba5c7466255c68b24b5c25d8dc5bedcbcb5b8915065b6466ef5b3dfc5d5b05d3e45b01b59d5acff3265aaaf06b5a725f4c5a258a48594c0d8d593dd56d593c8cb2589eb2ff581796c35814a20857cf28435762ebc357500d62572b817856e38f6756def9a656de6aeb567c0f8a5616c95c55fa050555c3d18b55a3138a5543080b553a4b6c
  | 6, 8 => 0x76f6399775bb58c9756af64f747ca54073cf2d01736e188472f9c0c87283ecce7273bd8c71eae9a771ce51fc71cb5c40711fa63f70d9ac3b70c2d875704973d87046722c701cc9816fb4a2016f3aa5b96f19cf546ee427346e76763e6dc169f26cf7bb9a6cf772886ccc21e76cc644b76c137ad76c11f9406be96f006b409e726b1c18196b00871f6af7c03b6ac894dc6a7d495f6a4ab3e66a47fef36a26d7056a08feae6a00bbf569ee139869e62a2469d9a4f369a78be5694242df6932452269167c3868f368bf6835123e6780a58b678076296777b1146736733e670bfa6b6706bb4766fbe2cd666d04376619316e6584c59964eb2da9649a0a4364725484
  | 6, 9 => 0x88f9665c88f1dc7b8868645688156a2c87dcacc687c10142872fd9c687148224867cffad8614477f85ea3152857c7fc6856c14ab8557dec283bf9d308318ebee825e084d824a0a6c81dbf7828163f6de815ae064815a77ef814b282d8140498e812fa48b810099b9809c6677807dcd91805c8fa4804b75318037ab618020146d7fa7346d7fa2b5d37f92cf4c7f7372d37f2e39be7eacff4f7ea303b77e4480867dfdca617deb86a47cfe44307ce80c8d7c8b0a017c1eee3a7c0bbf237bb8fc0f7b9b9c807b2c00127a276daf791ab1ce791712e278ef6b0d78ba2a5278649338784c39b17848156d7820133e77f1cfda77ebffe177439915774361bd76fed109
  | 6, 10 => 0xa097109ca05b9aa09fc839fc9faf19d99f6f42c59f64701e9ee9e5df9d20a3c99d144da89c2cf6569bf6eca99ae72e7f9acfb3d59aabf18b98f1b8f9985a497197e7439097424f1496f837919680d6d1960fa5fd9600592495d08ab095b9cc8595a264ab9571d40494dff69f949578599470501f9411e98893bb2c0f93983c65938ed6cc936c8c409304ad7e930055e392e5edca9299b86091e9a42d91e2fe18916afe5e9120d6b690de3fbb9068c084902bb3f7901b3d3d8fa62c288f9b9d3c8f5ebc568f570ae98f24f7fc8e1789d28dfdb80b8d44b0e88cf286508ca1ae748c660fa48b0fee2f8ad2d2068ac708988a76afe789c7d3ce8958c85f8955244b
  | 6, 11 => 0xb9eabf5bb7e0aa18b7804005b727bd96b61deb66b5edf23ab59b6398b597bf39b4c1c9bcb48a88aab42fdeb6b2dac20eb2cfc140b2c421cbb2548d77b1d79355b19de00ab08e757eb042df7cafe68ccfafaba2d6afa21555af9a10f8aed82084aed0fb38adf9816bacd64c68acc7ac8dacb4e19daca218c9ac93f083ac30318dac25fd88ac0d21a9abe3e176ab5f5905aaaca0dba9ba174ba93f4b35a85f0cc9a8587629a82137d1a775d9f1a6cda0dda682f25ca6462bdea60dc50ca5fbe7bfa50ee75ba4f07d0ea4e849a5a4cb7cd9a4be28f6a480d68ea3b7cccda3b56e7fa373b9b4a3664ca4a3110985a283d4ffa1f0939ca17d0541a160803da0bc58b6
  | 6, 12 => 0xe9f2adabe998f308e94b4c45e8c8b015e880615de7a96a80e76204e2e6828bece5ff1b9be50d72ffe424bbbee3c4b381e3ae0943e26fb7b1e257ef6fe0f88a77df4421a8de7b3018daf18fc2dad99483da541633d96c5648d5e7bd65d5deecabd5809cddd543b33dd52f0a84d228fad7d04a24d9cfb06654cfaec3b9cea1f0fcce9f3a98ce2e73cecd655104cd06865dcc5ee630cc156776cbb89689caf7ab47ca1cab78c9f27e90c9c861eec8cf498dc8c866dcc4c267cac4b29bbec3d67ebbc3b4a2bbc2fd5de1c058c370bf8c11d5bf68dc50bf539e5ebde990c1bdbbfb10bdb3b53abcd8a1c1bcbe8e65bbbfa7aabbb54368bba0586abb01ae89bacb737a
  | 6, 13 => 0xfc02eb07f8b84e95f37d2702f016e4eaebec1913eb4dbe4dead772bf
  | 7, 0 => 0x5564022054d7f990542a19d0541b3ec053b580f04d6d93004c8b8d004b80ce504b3e46704b200d904a2887a048a7b4904886bb10481eea304484e46041f85220419bb560412892803eefceb03ccc69703a90ba403990875039086ce038c83d90378a9f3036590cc02fedb6702eeac4f02e41be102d3543102a02b5602926887028d7fe7028b734b02725d1002669c5e026462b0025574f0021eb2720204f04302013f5901d06a3601bcf0b8019cecef018816fe017e3d360179afc801511ff90135f8eb01126cc30108e5b400ed43c900ea1dad00e587b800dcd38400b358a7009ef0930093fbeb0088ae1700776e2800725b41002a8089002a60430018d2f7
  | 7, 1 => 0xad929ee0acd14a00ac06ab50a9a02810a3c32b10a2865050a1369d00a0b8f290a04723c09f16c2609a27106099f710209897f46096bda97096370c109491a730934081409324348092c90010905ffba08ef869608eca40e08eb6f6008e2c15c08dff9df08ddb12c087439520839a6e9082ec85a0820b1fe07fe429307f9e63907ba5817079005a10773d4c0076883d9075e155d074643240718acba071542fc06fb733606f8164206ea94d206d7978a06d00a9206cc74ef06b726d506b1d28606b192b306aee4a8068d68cb0685ca9d065255c906509fbd062a926c061ada350617a70d0615ab97060a0b9f05d583c305cc009705a9c5880572eb0e05623e9d
  | 7, 2 => 0x1054d13c101e3666101d4a8810124d650ff3de390fc937ce0fac6d660fa5640d0f82e0ea0f78da370f66c8d40f53fc140f3a0f230f1573e00f0663670efab75b0ee5fdec0ec4e3590eb8ce0b0eac24200e8677ed0e53827b0e4ed8b90e45595e0e446c480e0fef410e0e73ea0e0465c10dd7307d0dc6be800dbd7f980db1ca2e0d9bf9500d84d5430d4f9e7c0d3eb0860d2e16be0d0a098e0cfb2fe10cfa64f70cc176240cbed0b40c8642670c6597450c5dafb40c4940b50c3f38f10c3c0b460c39d0430c2ce1d90c2b01560c2693fa0bf467c20bcdd53e0ba495230b73c16e0b53ab7e0b4c095e0b4769460b2eb7570b21762a0b0f5a520b0466250b03a6c9
  | 7, 3 => 0x1605caf815f7766315caff8e15b3ec90159cf6ac158277e4156aa8511562a640153cfda61539ef6715345fa4152a8e2c150ec2aa1503d79b150343e514f41e6a14dd65fc14b2edb714a12c09147d4bac1473cb86146ba58e1466dccb144772a714358f3d13f4f66613e6f09113e3913013c9736a13a3e08113731fc61369e6bc136559721357a6a31349eea41338ba14132913f01319458413117a581303ba7a12ff721112aa8ab912a6cce11280c9e3122fb774122c844c11fce26911c2d59211bcc35311a93903119d8399118fe2aa1188c0e211855ffa117c5d7a114123f5113f3cb111321690110d9edb10f6720d10c191bf109b27f810919241107fec23
  | 7, 4 => 0x1a8610321a816d6b1a787f001a7165ca1a64ae881a5e7d251a431aa41a3a645d1a3236d91a2a75d41a27102b19c8f67619ac6a8c19ab4f15199dd9821995312e197e2c4f192d26ab1923f469191a9ddd1916862918ec3c8418e928e118e64e5b18aaec3518a206c7188ce574187f0fd8187c86691869a8fa185ece5518586aa41849b63b1847f33d183ff8101838832f182a597f17fb8c7817f9ad8717e34daa17d2d85017a26d4b177b13ed17780738176f810d176ea95a176286c9175fab9a173efb461735a80f171943641715d9a61709ec1b16cbca6916a5bc5f168aa1d416896db3166e481d165a931d16571d131642d2491624110616146e5d160b0c5a
  | 7, 5 => 0x20aafdfe209faeac208341592065f90a201c6ad21fed371c1fcf8acd1fcd45991fb5d8fb1f8222ea1f5e8df11f2e6b4f1f2574a61efe0bc01ee61cc01ecf60e01ecde4e61eb18d201e9226811e8af98e1e76d5dc1e762a731e423eee1e299beb1e17af971e03477f1df2f8f01de19bf01de052241dd4b4591dcafa5a1da5711c1d9823f71d66a9de1d6562861d6554501d5775a11d530ffc1d356e891d30243e1d1d38911cfbc68b1cce0d0d1cc2282d1c93e2171c90ab901c47ce271c444fe31c2bb17b1c08ee991c08bb781be566f21bd246171b68a0f51b5f53341b4d3f551b48b87e1b1246761b06387c1b0127a91acd3c501aa66d161a9f88d11a8a7108
  | 7, 6 => 0x26b2473b26adb1c2269fb67f269aed7126964aaa2687e3d12682138a2673da6026539a3726451b6f2643c4ed2623335d2617d27c260f9b8a260897bf25f0e0c325ef65be25dfb3b025d3dde025add76b259aff1f25944685257c2b282578f8002566c2a4255e7bcb251458342503da8f24c3bf1a24c1518e24a1c2b324a0fc36246efac4242d9e45241a274d2408d91d2406c30a23c2653923ab8e90239a5deb238af7952348c84a23317c97232d043f22e547c222dada7422d4c73522c4e1f622b3fd1422957b632246ca6e222df8592219c88121b76a4021aa749021a4c6a7216d3cff21294e6321239fe920f34e9520e1f84e20d5982320cb153b20c086e1
  | 7, 7 => 0x2da0bd082d81be072d40bd452d297a042d0d46bd2d0a40cb2cda0f172c9f13472c9e63792c981e982c8e5df12c86b45b2c73f4b02c5e431c2c5c23702c166f692c0645762bf506f72be4680c2bc165582baf408c2b86ab602b6c6a2e2b48ca822b2d2b132b1ad9a32ae763372ae43e1f2a9d15462a900ce12a80775e2a40fe1c2a2ee33b2a1a77802a0a02e52a05ad592a02e5f829f55d0729ecd1b829c0470029570d862946a192293b9b0928e4761628c4c1b428bb72a42886b73b287e0699281cc7bc280d43a1280739872803c9a527c9266827c3872127b105e627ab18d42774ad7c27621c9427502b272732f2a42712da912703b90326e31d5326d001a0
  | 7, 8 => 0x33b91ecf3391043a338bb35b336545d2335bc49633486260333c4f603332c8ac331b7b14331641fd33159322330d5266330aeaf43303042432e54da432c93373326c7773325db765324a7368323ed5a531d3d87d31d1fb8131d1049431ca160731b372bd3165859d3135ad323117ffb33102e63230e888ae30c173bb30ae7298309abab9309005fd308accb2307ab280307898bc30737dac305fae1b302cf1413015f0722ffbe7302fdc50ef2fcd65642fabd6802f8124892f6eea742f3483ed2f2072392f16662e2f1305c12f00b44d2eea2c722ee471a82ee1ef002e8a52352e5eb9fd2e42d5982e26344c2e1936fb2df1ca722dd5a4392dc787fe2db9a3e6
  | 7, 9 => 0x3b0135d93af64bbc3adfe42b3aa8fc363aa8c61c3a0bfe5a39cc7322399fb5883945cef1393dd69c3933af11392cd077392223fc390f9fd5390e199739054ae738e2b44d38d7d57738bfb30d389716f13891169e388dd831388d58c638874de53852bb353843d8eb383b2726380c3d2837fd3be737e35df037e1c16637d6ab1137767af4376d1d163763eca23760fa85375a895c374e810a3741b5a337341bcb372d993336eebd8f36e165153699bb263695c07435ed47b43590f999355f784b35436eb035429a7d352e818b35209b08351e4eae3519c11334aa014e3493b376349367f234871feb347bbf683462b20a3422d8483405e04433ed367a33e934fc
  | 7, 10 => 0x40bff72d40b179094080547d4062802c400ed7ff40076d2b40070b003feadf753fe6b3ad3fe2afd53fd1bedd3fbb72d63fac9d623f88cf7c3f8096a63f7bcc053f61ccff3f5e1b5b3f54bd343edba7753ebd7bc93eaa72463ea334a33e7371593e72b1d13e60a6713e56c63a3e3382ac3e30b1d33e11161f3de002b03d9591df3d6a7d193d682b863d5e093e3d5af74f3d442c253d2a10ae3d1667973cfb59403cdacc003cbb73d13c7cd0093c79c48d3c7912313c5e0d4b3c47e6d73c2235d83c1bf11f3bfecd413bfec2b53bfafa423bf6f66a3bf12e2e3beca6ae3be25dd13bd75e593b6da3573b6903c93b6227fa3b6208a63b56119b3b515ebc3b1af246
  | 7, 11 => 0x48f66fcb48c3946c48ae5d4748978b7e4891ad48486da4f4485808ec484bc32d4841aef748371317481cc3974818315747e0291047b0086447a6f9a9477e51f0476da1ff476265c34723751046f4c16a46eb1c98469e2a3b469a2b274664bce24625627046026c8b45840a654561b8ea453fd8c7452ac1f544d36cf944cf7926448380964469324344189b0943f9517f43d04bb743bb403e43b2b6f3435b19b9434de121433cf0e0433cd803432ff0534329086e4324022e431d53f843039ace42eb074b42d8d7d842b270d042a43d2a42a020e9428ab5b9425f2ac4424f5c14423620ce41f7d546418457c54150c317413caa75413ac7bb412226cb41109cbe
  | 7, 12 => 0x4ec230984e9346a74e830fe84e7408034e6207364e5f01624e2a30304de0d0164dbd98f64daa2d064da47d144d7b248f4d794a5b4d5aa7734d5019044d4f85ba4d4b567b4d241f5d4ce542634cdff1574cd14fad4cd0dbe74c9a53924c76823a4c72686c4c6b91be4c6024044c50f49f4c40ffbb4c3c300e4c2d78104c2601414c1708cf4c0f53b04bec0dd14beb33614bd4b1ba4bb841e74bb49d334ba0bf8a4b84193b4b770bf74b6ac1a74b5ac0d24b3714294b285b424b043d514ae5d6f34abda1e74aa76ad44a9f2e464a6d2f4d4a5674834a3ef3444a2fd6ff49fc9cc249dd149549cac54d49c849c8499ad035499508ce497340a64959370849435b2e
  | 7, 13 => 0x56d68ed856c5ef825643db955639d0dd562754fc5616d40055fd9ae555cdcf1955bc0b87554c07d255479023553f26c1552bef735525cd9c54fa738154ee18d554e0c8a854cafd8d54958c6d5453ada2543a973053ddd49153d52b48539b6e2653855c355376a280534c76df5342f5d0531093b752ed77cd526ec913526c07b652642a7e52500bbb5244edb15242af55522874aa51f16b0a51e644d951debd5951d0521c51cc898151aaf3dc518c794f518b1123516419625161fa2b5150ae8c515046e85113b6f8510537f450e6fc6a50c343a050bd042750884891505e21d7500f13a24ff08eca4fe971dd4fa2abc24f59f97e4f31d25e4efc92d44ef6f343
  | 7, 14 => 0x5de8e5db5dd236365dce580b5dc987855dc84d4b5d779df75d5d06d95d53a8fb5d47866a5d3dfeb75d285faf5d1aa7b05d189f145c95478d5c8209255c7785ed5c24eb255c1eb4ec5be2fc4c5bafff2f5b9583c35b6fb8c25b50131c5b2e55e15b0b5c275b0341435aaf6ef15a9fe9205a948b2f5a6d00095a62b9775a5da5535a496dec5a41351e5a40727c5a012c3959e10af759a30e0f5982d0c859721a24596f84b2593d294a593222cd5910135258b6b6f858a90a6558958aad588bcc82586eb75b586afdf258632a03584bc4bf582b675f5828b7c6580a67a657ec495157e3541b579c1b51577d1141577c7683576cb25c57558e4f573b1c2b56dc861b
  | 7, 15 => 0x6621781a65ef35a465cb24bf65bbbe516569b7c56567228b65602ca66552342d653f461964ee4d4a64cb943764b0a99264a674f86438de886413d3b063f3e815639b41d763774f1563751578636a6b8e635480416352e4c263101bec630d409b62f1635a625a4a03624d3f756236ab6b62303cb26229ed3c61f0648161a6b9436150ad3e6133606d611de51c6106611b60be7b1a60b179d260a9e837609fdb1e609360d06066a95860560de760546bb66050a65c6041c1806018db225ff5dc125fc8ba1e5f9bb89a5f84f7045f7a3fc15eae10715eab01615e7ef6055e74db855e71258d5e702ca55e4a17645e25c0ec5e20ff2b5e0e9ba85e04f3625dece5a4
  | 7, 16 => 0x6dfedefb6dd158ec6dcd7ad66dc5a4336d91f2d16d0235a36cde65136ca39cd96c84b6206c6f32596bee20406bd179f16bb83ea06baf96c36ba9e56b6b69b4076b66b0df6b5a0af96b2308676af1b7166af0773c6aea14116ad223b36acfc5c76ac774876a5768d26a535d496a487a056a363eb66a3497026a0d318569fd7d4469e1c16b6968ecf169658335695eb7e76935c9d069167c3868f1890868e3c6c268dd81a868d47bc768997c3168946589685e3b7b682016c4681bd21c6802048267f9a38767f45a5f67e42d4a67ccf3a267a4af04679aeb2b6794da4f67889d7a67733f1a670b19cc66db34ef66aed5dc6689c512667ec5e8663a67876629ad3e
  | 7, 17 => 0x76a1767776585c797644adbc763dd70e763d16e975e4624c755e164575587f2575538ec175355aa4751e896c751dbfa6751a029574f0e52b74df3c6474b81c437479dbdc746247c673f37a0b73a08f137386fdf0736b7cf172ebace072eb86d372c98be872b9686c72a57a9c72847486721244397207c1ef7203962c71ed7ac771eae9a771ea986671aa0f0a717a27af71774990716d14a17155bb7d714ebaa47106154070f4cac570cc62d870b7db52708027f670706f8b7058a1c7704789b27028b0ef702319b26fdcd8446fa85ab86fa496ec6f469fd36ea957856ea6f1676ea1be766e9403d86e90285f6e617c5e6e545d4d6e500f816e2c289e6e129070
  | 7, 18 => 0x815692af813918e38129338e811017e280ebb40080e01fec8067b20e80667980805c8fa47fe919507fd268037f9ea93e7f91988d7f8d28227f8842657f546e5e7f19d5737f18aeb27ef646b87ebe86437ebd10f47ebbd1767ebaa8bd7e7c16927e1a312e7e04413e7df590d07d5109f17d48e7d07ceaf6287cbfe0a57c93bb497c922b1b7c7eab267c4695f57bfd5fe57beced1a7be075bd7b6dd7f37abe34c47ab814647aab06097a3067277a29c2e879ebdca879bf7ada796df86e7932519678e9001678d4bbd878cdcfd478a4ec6677d155bf77ca71f777c89811778014f57760b80c7756edda774cc2df771e6e9976ecd3e276e194e676cd884f76c8c31e
  | 7, 19 => 0x8da175e78d6947e88d4032648d1c25588cb8757a8bf746218bec93fc8bcfedad8bb411958ba199078b75944a8b5c2ddb8b46b88b8b35cc748b32b0868ac820828a90b0398a0a240489b5fb058995698f894d1fbe894c8511891a429888c0a1a4889388658890c36588824c3d882baa8b8806cd1f88002bd387f2ce1b87dcd4e787cc1e6387bdc56e87ac320f87a77152879bccd5878b826a872939d686d2a7ab86cb20d8869cafc88635c3d785b6d0dd85a745778560cba6854d7fcb8543fbe38526004e85202a578518f4ed84d8724e84b397c183c1c26e83bdf8d6830adab882d603f382c3eafb82b067ed8299d2e2829834f4825fcfdc825e11d282487341
  | 7, 20 => 0x99cab83799bdee969991b81a995f8f3f98ea1f6598e8ab1498d7789298b6216b98636a05986264389853c8f4980b8f5597cd75ab97c8e5b39794f826975c960997354689972b607f96c3298096b3eb1d96a194f396667e1696333bf89581dc13956683d49558f1de95394ab8952f9bc6950e306e94493b1d9429d14e93f0135093ea2b7493a4e680933fa7149320f25193182f7892de7b0592c4f0f892b7dc2892a0e9c99237c9d99220170d91ebaf5d91dcd0df91c4aa4691b0e21c9111ecf390de3fbb90b03f33907e9bb290795aaf9050e5878fd1c07e8fd159578fc03a118f8f491b8f65711b8f444de68f3271f68edd89158e7933f28e0b415e8dca6c56
  | 7, 21 => 0xa3f621ffa368bb6ba2fa2faaa2d5ce1ca2d580c4a2d2aa06a2ad9988a2735b25a25adf5ca251942ba23b6683a23011a0a22d741aa1e5e695a1e2ad5fa0e761c0a0e64c63a0b3da36a0b02db9a0aefadea02aa1c99fa3e6ec9f25a5e39f0bfd5f9ebb6d409eb77f429eb181b49e5260c29e0b503c9ded93189dbad9f29dab99bc9d8013049d63c96c9d2c890f9cc820cb9cc6b84c9c853a7d9c5af4d49c56b9d69c534a499c5121dd9c4d32139c4602dc9c383d0d9c2bdace9bda073f9bc3d8ee9ba7e6e89b7bace89b311c5d9b3070669b20fff49b197d309ac5c8499ab9b0979aa979c59a8728319a7db0719a4e5a8c9a3f9d079a1f96d19a1345ab99e04ad1
  | 7, 22 => 0xad744fdbad45ce84ad3b22b6ad2cf727ad239dcead09c09cad06780eacbb06cbaca9d513aca7e96eac1c9e3aabb80569abb28551ab6b88c0ab61788cab5fad8cab5c5fabab41b9f5ab3d4b0baab95a48aa8807e8aa6eabc7aa6d5190aa3db88baa342b65a9b8be52a9804178a95faeb1a93d5d7aa9306d2ea91aa052a8542dd5a840e5b1a807551da7dd3d04a7bf2994a7624ec1a7051fb4a6c48760a68aafb1a652c231a6396b57a60ee697a60282a5a5e68165a5bbfa2ca5ab1c30a58de344a574b751a56e0c31a5682fd5a55545f9a509a7d6a502af90a4dc1533a4d7020da4aaf058a4a21b03a49ab449a45b4383a45b2434a4446144a44385a7a40f9b7e
  | 7, 23 => 0xbfcfe06fbfa47a7bbf9ec203bf8c11d5bf1e748fbe3827b1be10267bbdaf7198bd44bb7ebd2be40dbd086a30bd073e8abcea92b3bcddff8dbcdd7163bcd29b33bc7e24a5bc65fccbbc431250bc19814fbbb149f0bb92832cbb2e414dbaf15190bad6282aba50e102b9f9e67cb9ad9150b91df343b8251659b7d8c7e1b7cbe967b77d8666b6c240dcb6652797b63036beb604789ab53c767bb4b315c9b4a5a8d2b487aa14b405500eb3d4fafab2ae3ab4b27112c5b254918db229b465b1c31e02b1c2ff36b1bd8b86b1a905c7b0e8fb43b0cbfc68b0cadd84b0704e66afe68ccfaf59947baf4d30a3af4ca1cbaf445710ae82ad2eae6ecbb2add95a00adcfc4e9
  | 7, 24 => 0xd97d33eed96c5648d890fd71d7c5bc66d7a9a9e7d714ed9fd6ea3ba9d66a029ed61c7b14d4c288b6d377781dd31e7778d2dd3f7ed1e93b11d1dc45c2d18e7e7ad05e714ad001889acfd8c922cf81b432cf6f3667cf6e674acf531ce7cf4b55adce283e87cd68e46acd178779ccd0a3cdcc5c5a27cc096c69cbcf3e9fcb5ee674cafdf48ecaf006d2cad8cfd7c9c10e75c9b49dfec94ec4e5c8c01035c83f9da3c79a7740c7504573c704a2ffc6f719adc5ce18f1c580ead7c54d4b5cc52446c0c360d2d1c330c3e6c2fe4414c2fafa3ec28143c5c267ed43c25456e4c1ed4205c1505bacc10e4760c109348ac0d4ce56c0b24df2c09005aac04e6e1ec0151dc7
  | 7, 25 => 0xffeea472fe0fddb2fd17c775f46997c9f2596c2bf2367628f20d5143f1f1e31cf0af281beeacca88ee392d76ed3705b0eb567721eb4dbe4deb4d4423eb07534cea95d79aea7a909de9f961ade953af73e7fa02f2e68f1ae3e63d60dee60a1520e55822e0e4e688bbe4d1b859e346041ce0facf50dedee97ade89db73ddbae480dd9eb390dd65a083dc4894e5dc31bf37db8d9255da55fa95da3647e9
  | 8, 0 => 0x1b0674a31aff720d19bbc92a1908cf1f18eefd5018dfd7d5188ce574182f2deb17ff4bcf176dc61a1735a80f16d3935a151c1d8c14b69fc9147d4bac147474a81455233411e47d9c1147ecda1132dff510f09dc510e6e94c10172fd210124d650fa167560f2c21390ec4e3590eb8ce0b0eaa8def0e6f364f0d2b6d5f0d18496c0ce4034d0ccbb34a0c39d0430c144c070bcdc8410b0466250b00fc670acd14a00ab47d0c0a9ff33e0a8682e50a76f77f0a2ba6ea0a1b2f59082eedda07fe429307c71ef90787f53e076984ea06ea94d206a3543f065255c904eb14c404b12887038b837e032db16d02cf878b025cd0870232b86100b358a700aa4bb90093fbeb
  | 8, 1 => 0x3cfb59403c7cd0093c7912313c71d06c3bdcb0373ba9610e3b10142839d4951e39b97409390c547337f559d337341bcb3727e7be36eebd8f3597f57735489a2a353b2792352a2743347bbf683392d31f323885a732276d6f3115336f3083d80330833624305fae1b2f3483ed2e6398882d3138ba2cacef0c2c7270a62c3f529e2c3b72f42bfa44df2b0e83a82a2e7ee62986f63b288b4b632817c887269fb67f262de707260e095925d2ef0025ce4ee52515433d246efac42448920123758aa4230a1e752295353b222df85921c55bf6214e8c0c20938af6208dd8be208341592023f5f41f88973d1e762a731e52c7bc1e151ad01d6150f01c4e11bd1c2bb17b
  | 8, 2 => 0x6148c044613f626661333fd56106611b60d1580f5fdc9bbc5f9bb89a5df04c6d5d1aa7b05d18de3b5c7785ed5b9905c75aac02b65a6b723f5a3d661c5a258a485a1ea5f45967a13158e62cec58e0a96458b6b6f8562e68c055a9cceb557a1d6b554c4e0754ff706354e57e9754a1f72253dc483553d52b485182bcc0516f2ac7514e0620505e21d74e92dc5a4ded082e4dceb5854bdbdedc4b97dca04b7151294b41f446498cddff494e9f82488997e348491b2c47a6f9a9478c1c8247242b2046fa79ff46b295b0469e2a3b4609b0a3456958aa446e740b43a45cc642c1b1d9428efe9d425f2ac441b5516f40a4db713fe6b3ad3f57ed133f54bd343f38e384
  | 8, 3 => 0x9e0b503c9b20fff49ad42e4299d4fac398d28261986a0277972b607f9715f80b96b0aa6394fa4fe794f2c3df94af5773913ebca48f9601818f398a538f3271f68bc88e528b6c703c8b3a584b8afc93f589f29900894c851188485bfb8773058486af6d478649cb3d85d609e585420d498304681d8267cffd825e11d281f887217fe919507bd049db7ab941ba7a97eedd7a53ab277a3067277949fdb3775d16b176917042766bfb757644adbc7597748e74b81c437382700771d28de971a66edb70706f8b701cf62b6ffe420e6d9e86056d0235a36c84b6206bf5ffd26b69641c6b0314376a780c2c6952dbf66859732867b8992063fddfdd61f6d27b61b406b6
  | 8, 4 => 0xfdb8b21ef7ac190ef5658a6bf224e6e1eb4dbe4de9784f08e65f8d3cdbff3759dad5f514da85ff2ad9321f3bd8ae4221d5c7ff2dcf51a8c9cee9adf9cb3bfedec9b9d25cc5ce18f1c50964ebc48b1e0fc39033e6c19b2b03bf8c11d5beb30845bdee6d33bb24246aba50e102ba017761b96c4a99b59f567bb41e11fcb294f320b1917528af7dae82af6606f1ae12d086ad6bfae3ad362381ad1063e5aaca7a0eaac75e20aa2524c2a4a6f237a0bce93ea0b3da36a024cf9d9eb21f6b9eb181b49e40400b
  | 9, 0 => 0xc9b9d25c8649cb3d7a30672770706f8b6106611b246efac4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c20c0140424818020207103004200e206008001440a000a03881802806490300314c420500a298040a001502881802128410300344d0205000a02440a0141410816a982601828035109205006499040a0002038814018260102802100a205006481c40a00c00188180190011028000084105000000000a0000000018021a071030000000003000000000200000000100000000000000000002
  | 1 => 0x86a1840c0140324814000409103003040a2050084a1040a0108028814010a03102803241220500a221240a000204881401800110300454c8206006481440a010001881800aa80103000080620600a218240c00003204140208071030032002206008481c40c00812008180000050830042412206004290840a01151008180000010828040500205004282440c00d400881401aa84102800280e205
  | 2 => 0xa219240c00c8038818020a091030050508205000702440c01444048140282641030035002206000301440c0140314814018260103004040220500869a040c010d43081402284090300450c920600a0a1040c00c101881402100310280514c8206000702440a00c1038814021205103003100a20500a018a40c0145420818021203103000180e205006018240a00d002881802988490280454c8205
  | 3 => 0x8081440c0108028818018201102800080a205008001c40c00c901881400aa091028035081205000901c40a0002038818020a031030040402206008681440a00060388180202801030021002206008082440c000604881400040510300154c020500a299040a00d00188140282621028002812205006a02440a0114028818018203103000480e206006001c40c0108424818000c09103002140a206
  | 4 => 0x6a02440c0105008818018005102804041220500689a040c00060088180000640830032006205000100c40a0094048818022a0510300504c8205006081c40c0000420414022a071030020480205006880440c00060288140202071028050105205004201c40c001402881400008008280300c1206004280440a00c004881802000710280320c920500a2a1040a00c804881801a2031028032402205
  | 5 => 0x1a020a00003244140000090828000085106000020220c0000414418000003082800010c105000001420a00d5008818000009083004140a206008a80440a010d0388140280849028045402206008480440c00c400881401a0011030035412205006499040c00d5420818018a07102804040a205006882440c0015028814020a071030025002206004282440a00550388180000010830050504206
  | 6 => 0x8000c40a00001004140000840830040012206000018020a000031041800006288300000c0106000020020c0015048818000062882800540e206000010020c0085038818008207103001540a205000001c20a00950488180000428828000081106000000c20c00003444140000808828000041106000018220a00c904881800004088280000d0106000021220a0000304418021a01103003440a205
  | 7 => 0x6a80440a0080008818002807102800010d106002a82440c0000310414021201102804000a206000019220c00c503881801900510300000d1106004080440c00d00088140000820830035412206008600c40c00800188140192051030010412206000021220c00002004140000208828000105105000021a20a0115028814010203103002000a205008402440a000a048818018a011030000040106
  | 8 => 0xa20a00950488140192031030030012205008000440a008102881801a0051028042006206004a80440a0080048818018a051030042412205006402440a0081048818018001102802000e206004a01c40a00d50288140280829030010402205008601c40c0055008814012809102803200e205000a01c40c00d40288180000420830031412206004081c40c010c038814008205103000010c106
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 39 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200402030080402000000c0000008040401008000200
  | 6, 0 => 0x90442001018181c0f000041c0201000020d0300806040602c000a048080c08038080c05
  | 6, 1 => 0xe00c06040186c04020d00c06030c80c02180b80c2c07008182a020a04c060201804000b
  | 6, 2 => 0x150a450010089c4c251200846220381c42011007c0c06008180206018083c01000740400
  | 6, 3 => 0x1b0d434060100800061a00c0221198c80231180bc06011500c0601038b8042d1600c5606
  | 6, 4 => 0xb80c0e03038800206200087e070080406070c8a07c00018047a3c1d80c5e3a1c8087037
  | 6, 5 => 0x10806c46018c00200010ac0629228783a00030f85444218040e420010402070a8100c03
  | 6, 6 => 0x1800a20d011409e4e000189a4c1d8e08c020080c044b0092804490100c2203240a80647
  | 6, 7 => 0x2c800b0572b0080c070100cac010f81c06552a0100001018ec0453038047c01019480c1e
  | 6, 8 => 0x3806020117c045e1a004ba5c0300400280101c025b2d004060203930000d1b8180007
  | 6, 9 => 0x2a884ce3101008b201021980c6501004c84f00824c607010000e0031100020203184c001
  | 6, 10 => 0x369a0024b391c40001018340c02380186c6f37128da030000c0e01361ac0400351a40668
  | 6, 11 => 0x3d1580c060081c04793c1dc0e023b000967501004007402010706b120081c3e398180601
  | 6, 12 => 0x804540001034ac4f01008f404019f40e023e00c0c03001ec0600010cc06153b00c060f
  | 6, 13 => 0x18050a020306806020301908763080c048301808ca82008648e8101200fe7e010080607
  | 6, 14 => 0xd0ec06014493002030aa200c070200c1a570a80c1c03249e80447008180e2143a188006
  | 6, 15 => 0xc4043d00808067f0e83d1c620001c02031200d1a004600c001a01008c24f45a280003
  | 6, 16 => 0x324800202c80c0420031c40c01018a876003424404402781cb23d00064e20301819208f
  | 6, 17 => 0x10740e030f008b4972581c060101a5802951a005188e2f80c0e020180cda024a0040493
  | 6, 18 => 0x11300406009680c000108cf041480ecbe520101c8802391309c024c8080603012608c01
  | 6, 19 => 0x1a7c060301004324601000040703018c89e37a7406020180006023b00d389b03801069a
  | 6, 20 => 0x380c0c64078083c03002894224488e0060e0000d4083390f8da0701000b8680c8bcda06
  | 6, 21 => 0x1008040400034ae0214810045f0d81806202c8b87c97518046000359ac00020180ca206
  | 6, 22 => 0x4480d3002552a40002039554c20540080e0201000da5a5380c02a62ca944801011909ca4
  | 6, 23 => 0x5706468043900956ad0200d58563701956550000806060380c6c0200008d6062780c7607
  | 6, 24 => 0x418f80e1e010007e51010080c942d09c3cb12c8080e0620078040401ac00c02019fd5e03
  | 6, 25 => 0xa809683e0081c344b5981164020c890ac80010180c040009404023e2000e02032000604
  | 6, 26 => 0x15d1202011f40c01
  | 7, 0 => 0x3d094086d008b932bc020017629000ec7c075a80924025d2d40c075c81970b7010096cb5
  | 7, 1 => 0x62b100e030381924035d0043a010081004036195d84c101895780e0100980bf12af97a07
  | 7, 2 => 0x2d80806065db2836b70187c0ec964000024c3731cc88950af40603018180002039b00ec6
  | 7, 3 => 0x3f0a5a054038040ccf678180425670040c1f002dd6e9206ac59a015a0057c076607d9600
  | 7, 4 => 0x6a00804026400d6eb50080c0ed36907c32020333d706d0300cb20301ad406d15e8940ecf
  | 7, 5 => 0x6781802a10181da6bc6b00d9a895a87c5202070180c0703b1ce2066a80002b5318096e29
  | 7, 6 => 0x5f8043407413603e0240af4c8c70035c0c210301c52034c8180e023b008062a5d09434b7
  | 7, 7 => 0x1894ecdd1b3700c03012f806db018096eb76d364d01f44adc04020f94804020f80c0c03
  | 7, 8 => 0x12b80da031801cd0cf5c810061f6607c3e036587dbeb9038780e070080808de658097add
  | 7, 9 => 0x5d00c0c060300c04cb038180c015b8000e035dae4061f2e0080ee10180d7a030101c0407
  | 7, 10 => 0x3b7404e301a50520101ae56e030101c0e0150b6400684801cb2994cb140c035f2dc02e2
  | 7, 11 => 0x80d6ee52333dba890307c0425042d57803030080e025e819c8712c8080615678d806b8
  | 7, 12 => 0x703a40a0703ba000011b2859ec20400c8c020d0040207018184a036bb9c00b538b980402
  | 7, 13 => 0x18af43eba002257cc20133c04026b89402065d01d22890100c0603012dc4ab90681cdc6f
  | 7, 14 => 0x81d7abe5e8b99e9002009d6be5500d6e146daf1b62a010a57e0300a6512b5750019e02
  | 7, 15 => 0x6216404b75080da68a07a380c030d160460761a0dba070336d42ed760011a0001b2c0c06
  | 7, 16 => 0x5eb880ef0033bc3e4f0380dae6603009780665b240203448d804025bbb954c2492180c00
  | 7, 17 => 0x31307606033880404010080206788f09e0203a856e460200c0640013697acb57b3dd602
  | 7, 18 => 0x5aad556b54620cb2b56a81c0e06070097c0744b0c4a295aa400c24798956a2e03905e401
  | 7, 19 => 0x3b2c06067b9c400010380dec0250bd40c026c00de8cf5b80034b9648196e03038b97ab5
  | 7, 20 => 0x91200012e5a6067b8180ecb0f81812a14911854b714b5c0cf40181df00300b2004d5
  | 7, 21 => 0x10180c03013e942b5038a5b60003b616acf038180c0050be4046807009eedd018640607
  | 7, 22 => 0x75bf14e07109f1a659508185cbd17009844e0180dc40703a240e4f7db3dd46775b6daa03
  | 7, 23 => 0x2d2f84ad85caf802cc612840646013d04a6b0080c000003ad57cdd388503ccf5daac0603
  | 7, 24 => 0x6c93c06020180c06fe4b80d74fd012e0049c0f809d4e81a0040e03490080c07638180206
  | 7, 25 => 0x10183e6e493a9768e6b8b948196587c0cff0333c06cf0300802c37100c0e65018097c00
  | 7, 26 => 0x100c0c600c87c040614a3804033200804c815c056abd018ba00b5002dd6e064492c0e06
  | 7, 27 => 0x7501006b7039919e011480c06c912808521e819f1d4dd813080e066580c9ab80301806a1
  | 7, 28 => 0x180dd50682b4d32970f80a080712b257ae26287d42c70013d42077001c4acb030083203
  | 7, 29 => 0x81d9b095b8185229148197e2900c2004b501008066d03b6006028387c04010081d96a1
  | 7, 30 => 0x80c4a06008098aea0081c041f0081d24025aa8404bd0f3640e041b0043e020301d7606
  | 7, 31 => 0x148000e06860a57a016c42d2e02481e404030fa5004000c80806016e808050003c29b2a1
  | 7, 32 => 0x870916acb55add42d3013d00802038199206040380c1f6180d7a020143506020381972f4
  | 7, 33 => 0x5307c0e026381d7a3d14c4620445a801420650bd00ec50101932020f3f1840603c3c0ce7
  | 7, 34 => 0x381d42065089404284c80550a107018d6cc000540402030019607018094234014000ccf
  | 7, 35 => 0x7a1845203038c052875e895f8067a286240701808000065b1c04011707c0c03012f404eb
  | 7, 36 => 0x50b200e1a0380c04cb7587c0cc95d9116a02012e8042903b3c00a10309124cb4912d6e01
  | 7, 37 => 0x74401aeea5eb9d540e0387d721e03855989201c5628770180590b70100d32250181d9713
  | 7, 38 => 0x448044a02038d004062cb600e03012dc4a030380c88a10300d6e000134c483f012ac5230
  | 7, 39 => 0x6680976068b87e2c6e0fb0d6a075bae9786c011540c710a81c06c9642493e071807c6cb7
  | 7, 40 => 0x10d052c76c00d6eb50181000076987c04cf509546d1803aa9b0067580c04070faac0400
  | 7, 41 => 0x5d9b954d73920c046c0181c0c010faf40e02248180c90010b806000aaf80404010020af7
  | 7, 42 => 0x10000c200328402036e81862cf010080e3f10b600c1f0332e34035a80d320303c640202
  | 7, 43 => 0x30084a07619553c0750b9c04020180804f48db3c0e6d3080c0402038080c06038a5d602
  | 7, 44 => 0x1734c7e0244be832cf6d8a452070300d54075e0119e030180c0c2e012e8da02128180c6c
  | 7, 45 => 0x9b60601001891c2880452025a80972010200404cf6401c04150101c52065a81c4a72
  | 7, 46 => 0x5c80cf8610334c06440081c062e0101844b55a808011d25b24020601808002e018d8f801
  | 7, 47 => 0x75238280600b31bcb70107daa0201ad5761f18ba9a6bd4180d9acc01095e802010080eb5
  | 7, 48 => 0x4701804061baa402a1032dd70251481800b56bc79d6a550af04acf0200064e83b8a40e01
  | 7, 49 => 0x10952403148d05203030a44a2e162ac52bf0380004c5010080e06508c5ae7d0301006b9
  | 7, 50 => 0x80c06570347c0c3f6580c04036c2f4089263addc4e85eb8804060101c0c035080c00db
  | 7, 51 => 0x32c0c02738f40007
  | 8, 0 => 0x30180c077501c0e297e3dc06020336df8cb03bae000703285910000b1404cb6401c0606
  | 8, 1 => 0x17001d4b50381d7aba6981c3f00493a03efc6407dd6015b81c00a10187c0c066aae91207
  | 8, 2 => 0xfb4c3ec814a859a1f0301942897501d74064931c0e030fc01f8b7003240cbc643ac0ca1
  | 8, 3 => 0x301c3ef7638a40e077b81942b50f81c0cdd6281d6a99758180eb96387c0c9203c000e29
  | 8, 4 => 0x32d5860250bdc0606032ec0806038940e0003b616a0314afd84c20101d42c3038180c89
  | 8, 5 => 0x30180c0675b61429214b296ab50333c00076baec0cb51281806070381932ea0381c5203
  | 8, 6 => 0xfb5c0e1f6e8184a020336452060380998030340008c8038a5b0c75a8180ccf5d3f00c07
  | 8, 7 => 0x38180ce8023640ccc03b5c52e950b65b60703809aecc0301c040675019b2020301c5200
  | 8, 8 => 0x14af004b90381994c9668940c2e5e0199201663605c0666b5574bc033240ccf1701c0cbe
  | 8, 9 => 0x2023ad960661005ba06660180c06002e40e06
  | 9, 0 => 0xc06030180c07
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 1000003 zs symsG zs (hk 1000003 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 1000003 ys h symsG ys (hk 1000003 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 108 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1205 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 1200 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1205 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592)))))) (range_split (range_split (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 (range_split z6_720 z6_736)))) (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))) (range_split (range_split z6_832 z6_848) (range_split z6_864 (range_split z6_880 z6_896))))) (range_split (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))) (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200)))))))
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
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2081 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 2080 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2081 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 (range_split z7_1536 z7_1552)))))) (range_split (range_split (range_split (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)) (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 z7_1680))) (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808)))) (range_split (range_split (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)) (range_split (range_split z7_1888 z7_1904) (range_split z7_1920 z7_1936))) (range_split (range_split (range_split z7_1952 z7_1968) (range_split z7_1984 z7_2000)) (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080))))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 460 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 460 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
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

def target (x : Fin 6 → Bool) : Bool := (18446462379688503296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_102799__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_102799__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282366683253904808383189403593342976 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340277170583425090971166610077986586624 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446462379688503296 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_102799__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_102799__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (11 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_102799__k12_aux
theorem PEqualNP.Outside.V_meta_102799__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253904808383189403593342976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253904808383189403593342976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_102799__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_102799__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
