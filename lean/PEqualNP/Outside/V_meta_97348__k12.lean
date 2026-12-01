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

namespace PEqualNP.Outside.V_meta_97348__k12_aux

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

end PEqualNP.Outside.V_meta_97348__k12_aux

namespace PEqualNP.Outside.V_meta_97348__k12_aux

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

end PEqualNP.Outside.V_meta_97348__k12_aux

namespace PEqualNP.Outside.V_meta_97348__k12_aux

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

end PEqualNP.Outside.V_meta_97348__k12_aux

namespace PEqualNP.Outside.V_meta_97348__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_97348__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_97348__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_97348__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_97348__k12_aux.BaseMask_aux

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

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x33fffff033fffff033fffff033fffff033fffff033fffff033fffff033fffff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f3f3f3f3fffff0f0f3f3f3f3fffff0f0f3f3f3f3fffff0f0f3f3f3f3fffff
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x337577703375777033757770337577703375777033757770337577703375777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1337133757775777133713375777577713371337577757771337133757775777
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x707373737377777070737373737777707073737373777770707373737377777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0f5fff0fff5fff0f0f5fff0fff5fff0f0f5fff0fff5fff0f0f5fff0fff5fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x30f333f033fffff030f333f033fffff030f333f033fffff030f333f033fffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x307133703375777030713370337577703071337033757770307133703375777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_30
def pairsG : List (Nat × Nat) := [(22, 6), (26, 10), (28, 12), (30, 14), (22, 18), (26, 18), (22, 20), (28, 20), (26, 24), (28, 24)]
def r1sG : List Nat := [22, 26, 28, 30, 22, 26, 22, 28, 26, 28]
def r2sG : List Nat := [6, 10, 12, 14, 18, 18, 20, 20, 24, 24]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [33114701563398]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2baed8c8
  | 4, 0 => 0xe17a4c91ad69f7795863723630321bdb
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0b111111100002aaad5550000a0a0a0a154015402828000044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x89e48b744f548984
  | 5, 0, 0 => 0x89e4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4897b003ffb77aeb757b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc83b03ff03370e30030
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (13, 5), (7, 6), (38, 6), (11, 9), (13, 9), (11, 10), (42, 10), (13, 12), (15, 14), (46, 14), (35, 33), (35, 34), (38, 34), (42, 34), (38, 36), (39, 37), (45, 37), (42, 40), (43, 41), (45, 41), (45, 44), (46, 44)]
def r1sG : List Nat := [3, 3, 7, 13, 7, 38, 11, 13, 11, 42, 13, 15, 46, 35, 35, 38, 42, 38, 39, 45, 42, 43, 45, 45, 46]
def r2sG : List Nat := [1, 2, 5, 5, 6, 6, 9, 9, 10, 10, 12, 14, 14, 33, 34, 34, 34, 36, 37, 37, 40, 41, 41, 44, 44]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d0217f4
  | 5, 0 => 0xd975ad84cec1e1d5c60785d27bde9db23b576e792db83c57058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00000000ffff00000000cccc0000cccc555500005555ff000000ff00f0f00000f0f0cccc00008888aaaa0000aaaa
  | 0, 1 => 0xffff0f0f00000f0fffff0000aaaa333300003333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3250b56350a5932505632085632505325705632545
  | 6, 0, 0 => 0x632505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9bf9107ffc8826ff6ef139220fc8fe473a72f26ff6eeec6ddf
  | 0, 1 => 0x6ef8c58d0ffffffec80488
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0007ff800003b66593df32f80fe063870f00380006c20cd
  | 0, 1 => 0xfff9c78f0fffc19bfe24cd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (38, 6), (19, 17), (19, 18), (22, 18), (22, 20), (52, 20), (23, 21), (53, 21), (35, 33), (35, 34), (38, 34), (38, 36), (52, 36), (39, 37), (53, 37), (52, 48), (51, 49), (53, 49), (51, 50), (54, 50)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 38, 19, 19, 22, 22, 52, 23, 53, 35, 35, 38, 38, 52, 39, 53, 52, 51, 53, 51, 54]
def r2sG : List Nat := [1, 2, 5, 6, 6, 6, 17, 18, 18, 20, 20, 21, 21, 33, 34, 34, 36, 36, 37, 37, 48, 49, 49, 50, 50]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 7
  | 5 => 29
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc07a550d943bcc1d54d7477f41e774251db9a09511df8a7e08428153
  | 5, 0 => 0xcb1e7674c7bf84efc7af0354b2fb3da0a52812d9a0dd3c669ceb4dcc9b722c75972756028f1cbef18f028b4c86d07320854ca4e86e71fc025f214d135888469254cac197474baa2a4578ba8f43c190a93e5066412b43d1ba271f425719a9975a1831440d111a234f0bee6b3e077d1a24046f0bf6
  | 6, 0 => 0xd1cd36f1bf98b147ba2e04549661eed367d0cec244608fe22932dee32659db28236d2b7b2352f7d6199d11721249c6e811927a610893e0840322b61c
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000c000f000000f00ff000f00ffff00f000000000aa00aa00aa00aafa00fa00aa00aaf000f000000000f0000000f00000cc00cc00cc00cc
  | 0, 1 => 0xf000f000f000f0cc000000cc000033003300330033ff000000000000f000f000f00000ff000000ff0000fa00aa00fa00aaff00ff00000000
  | 0, 2 => 0xf000f00ff00ffff00ff00f000f0f000c000f000c0c000c000c000c0fc000000fc0000ff00ff000f000f0f000f000f000fff00cc00ff00cc
  | 0, 3 => 0xfc00fc00fc00fc00000000ff00ff0000ff000000ff00000000f000f0ff00cc00ff0000ff00ff00ff0000ff000f00ff000fbb00bb00bb00bb
  | 0, 4 => 0xcc00cc00000000ff000000cc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8110d430b004428908042070044080106414100440c20404
  | 5, 0, 0 => 0x21b3c0115a30f00452193c01140081004420a3c0614a3c011752820401156282004520a5401148040504520a24f01484cf004514a3c0115228011152833c2014840f3845
  | 5, 0, 1 => 0x880f00453c2040114829f504520a3d8354f00475e5200111754828b00453c10047948040111520a10d45483c435d528f00471483c110d5
  | 6, 0, 0 => 0x20a7cf004621028f004620a30f004620a3c0111668828f004620a3c0844620a3c010d620a3c0504600828011150083c011d50083c1004520a3c011d600828f10d520a3c1004658828f0046
  | 7, 0, 0 => 0x828f0045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xafcf9829783bfff2840ec78cffffe77d7e5082b43e21a5ebff
  | 0, 1 => 0xafcf9e6802f40b42801fa1400afcf987e87f43fcffbffff420
  | 0, 2 => 0x5035efffffcf2bf3e79058b3cfd0fe87ffd38d40c187ffffff
  | 0, 3 => 0xffffff8002f7c0bc05e000b1cfffff87ffffc3f4ffa6fe7ccf
  | 0, 4 => 0x34bc041fa1fd0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf007ff87fffe00006c3845379c2283c0000003c0180c1ba
  | 0, 1 => 0x78f1e6000600fe7c8bf00000078f007c07f00d87c8bffe000
  | 0, 2 => 0xf87fffffff8f0003c70000038c00fc07ff870fe1c387f0dffa
  | 0, 3 => 0xc7efdf0007ffc1fc07e001e3cf86fe07ffff03e1ff867f3e45
  | 0, 4 => 0x3018001f00180
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 13
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xab4961611eb63d2813d2a25c
  | 5, 0 => 0xed58a70ced3e7367db7df5f2d8b524c4d8a4f237a5e2e6eb96fbc80079ebcb4579d197a0701bb13c68111a2b1df0d5f9005678fc
  | 6, 0 => 0xfc6186b5fab4a6aeede69525a5e2e6eba3f876e6963660d16fce627c6e2182750ed4e76f003c1023
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x31084200c421080100c4200
  | 5, 0 => 0x610000028400000210000000000004010000000000008410000018400000a100002104000002100003104000000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 5), (13, 9), (13, 12), (28, 12), (28, 20), (52, 20), (29, 21), (53, 21), (28, 24), (29, 25), (52, 36), (45, 37), (53, 37), (45, 41), (45, 44), (60, 44), (52, 48), (53, 49), (60, 56), (61, 57)]
def r1sG : List Nat := [13, 13, 13, 28, 28, 52, 29, 53, 28, 29, 52, 45, 53, 45, 45, 60, 52, 53, 60, 61]
def r2sG : List Nat := [5, 9, 12, 12, 20, 20, 21, 21, 24, 25, 36, 37, 37, 41, 44, 44, 48, 49, 56, 57]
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
  | 0, 0 => 0xffca0f97f8ceb5ffffffa7ac7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f03f0ce30e0dcfda3ac3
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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

namespace S_62
def pairsG : List (Nat × Nat) := [(22, 6), (38, 6), (26, 10), (42, 10), (28, 12), (30, 14), (46, 14), (22, 18), (26, 18), (22, 20), (28, 20), (52, 20), (26, 24), (28, 24), (38, 34), (42, 34), (38, 36), (52, 36), (42, 40), (46, 44), (60, 44), (52, 48), (54, 50), (58, 50), (58, 56), (60, 56)]
def r1sG : List Nat := [22, 38, 26, 42, 28, 30, 46, 22, 26, 22, 28, 52, 26, 28, 38, 42, 38, 52, 42, 46, 60, 52, 54, 58, 58, 60]
def r2sG : List Nat := [6, 6, 10, 10, 12, 14, 14, 18, 18, 20, 20, 20, 24, 24, 34, 34, 36, 36, 40, 44, 44, 48, 50, 50, 56, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [33114701563398]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 11
  | 5 => 103
  | 6 => 119
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdde15847ad303cc3a49439f9640257ec61e2da9a60fb0177529185e938b1922030fc0109253af256215fc337
  | 5, 0 => 0x55446f7e54df598f4dd7be884d8e8d794cb75f2e4b465c2a4af8624f4abed99b49e74f9548b25dcc48618835444895353f854d773f6de0e93f4cd95a3f37539c3b845ada359d0d1e3250dcf1323a3cf6316304a6308a1fc2300ad86e2eca552c2eb85ff82d9675162c1a350c2a685aec29dde6dc29c9d90e29737ac128e5b93a279aade2268fce3e255adc752495b66f2446d08623e5638d226651e71fdcef291ebc4ac519d4c67b1935679418044fc917f23f0017b655ee143420e5118e0b6310766f6a0ef75dc40d9859fb0d4243070cffd4420bd6997d09cbfbfb09c3cba908ecf6bd057b8d7c0541c34804834add038ba2ac01bb2a8101b1090d008de236
  | 5, 1 => 0xf21e370ce4bf2d89e3ee55c3ca011d10c7d06a8cbaf97802ba98ddb9b448b408b3662a52aed0d5b3ac1077e19ec973069e7b792b9d86193c902ee17e8f1df8f589216adb85f9061b7f8b7b1d7f5318827e7c88e17859f50d75f683a5750af481745a72837203aae3708851866ee2a9f66d5180bd6ace96a365bfd4386556dc7d5dd695665be37f3159d1da9f5815664757cb0018564f3d6755a85e48
  | 6, 0 => 0x56dcb0f55520dbb952d249214e0866dc4ce1e6e64cdf4d914b4bde274ad47ae34a8681084a70dfc04a5d770a497959324968b5bc48e9f6c247fdffd54563143142a4d7b041c788de41add2ab3f2ed2b23ee011903be4ac67389af75a36fc7e4e364db46035c232b434f514373430462c33f562683330c95131c95a622deafb612b3a08d429fd52522957f7c727dd5e9b26d2e27b2495b66f24708675226651e72078518b1f7c0f2b1b5608241a38d81419b565d918c456a217b655ee1543760313afef9c12a1467011b6feb810c692c60fda308c0fcbd32f0f9f7bc20f0569e00b5e997d0b281df30b12039907715fa3064671b605ae739b04ef2b3004e11b64
  | 6, 1 => 0xfd4f6edff65de482e96adfeae3289260dacb947ad6aa553ed0d7ae80ca011d10c6330426c3c15dcbc17fe893be003978af93ea70ac1b3a35a9ad1fc7a2130047a1bc92ad9f91547c9ef53df79ec973069e7b792b9cef1a329ac66fc399ffdb2c979de81295bc81019560467f9373b4d78f4fdf338a016f898973a603862d93e385d4c82285d3f3cd84dfda7984de9fd180af3a7a7b4d420b78276b7b76a859d573aa57806db4f86167f615726787a0be66a0421165eb5323650554026304fc6862a5bcad5e5d17965dd695665a55580959fb86ad586bdc58582b078f
  | 7, 0 => 0xe96adfeab0c2758fa21300479e7b792b85d3f3cd5f32b75e4a8681083ee011902957f7c71a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa800a800a800a8015151515000000002a2a00002a2a00004040404040404040aaaaaaaa0000000154015401540154028280282a8280282c444444444444444
  | 0, 1 => 0xa0a0a0a0a0a0a0a111104445111044462222222222200005555555544440000a0a08080a0a0808155540001555400028282828280028004440444044404440
  | 0, 2 => 0xaaaa0000aaab5501550155015502a2a22222a2a22220505505005055050aaaa88880000000154011001540110022220000222200001111444411114444
  | 0, 3 => 0xaaaa8888aaaa888955555554040404068282aaa800000005500550055000000020202020202020201540154015401562222aaaa2222aaa8000444400004444
  | 0, 4 => 0xaaa0aaa0000000000405555404055554888888888888888d544554455445544a0a0a080a0a0a0800000000155555556a2a28282a2a28285050000050500000
  | 0, 5 => 0xaaaa00008888000155555555551000028282828282828005500550055005555aaa00000aaa000014141414141410102a2a2a2a2a2a2a2a0505050505050505
  | 0, 6 => 0xa0a00000a0b45454545454545448080808080808085555555505050000aa00aaa0aa00aaa1540554055405540488888888888aaaad555555555550000
  | 0, 7 => 0xaaaa888955554141555541408880888088808880005555500055555aaaaaaaa8080000155555555540154022222020222220205050505050505555
  | 0, 8 => 0x88888888888088805454545454545454282aaaa8282aaaac445444544454445aaaa0000aa00000000540054005400568282828282028205050505050500000
  | 0, 9 => 0xa0a08080a0a0808015401540154000000000002a2a2a2a5555010155550101888888808888888141415555414155540002828000028280000555000005550
  | 0, 10 => 0xa0a0a0a0808080804444000044440002aaaaaaaa82828285555555544444444aaa8aaa8aaa8aaa95541554155415542a82aa82aa82aa82d555555554545454
  | 0, 11 => 0x888888888800880115151515151515160200000202000000000111100001111000000aa000000ab5445544554455446aaa8888aaaa88888000000011111111
  | 0, 12 => 0xaaaaa8a8aaaaa8a911111001111110002828000028280005555550055555500aa00aaaaaa00aaab5555555555555402aaaaaaaaaa22aa25555555550500000
  | 0, 13 => 0xaaaa0a0aaaaa0a0a0014001400140016aaa8000282800000000000000550055aaaaaaaa0a0a0a0b5555555400015556aaaaaaa88888888d544550055445500
  | 0, 14 => 0x5555555055555550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x628b154060801442648791406087904060878e4060858d41808580406284884061438440418284406080804
  | 5, 0, 0 => 0x182810f1aa0c10f1a5d41821e01328314707a55062920f10a0c502460145161e01128304850005067c10f1aa785021e01411d1e00ba83147078d5062810436a0c50b006941821e64c28c043c0175
  | 5, 0, 1 => 0x5c2810f00a0830f005d418f4a68ba8304147805062812d00a3050200a1418200a0ba8314b078054eac10f00a0c5025401460a043d2a8304a421750628e0050a0c10f4a5d452704800283043c4175
  | 5, 0, 2 => 0x62813800a0c12000dd41871e00ba830a3c01a506281366aa0c105001141805068bab414080285262810b00a0c5331e01418a643c028314087b150628b2000a0c5071e11582f043c028314485805
  | 5, 0, 3 => 0x60878078a4c50f00695d8a043c02ba140878d5060900072a0c5290e11418a0e3d2a8a04a42225140830050a0c52550695803042c028a043c4225140948608a3c01a2e89461f043c8a8a04187a55
  | 5, 0, 4 => 0x6ac10f4aa0c50f010941822a3c8a9f043c8a2506ac10f10a0c10b005d418a050402830500017514087807ea0c5161e0141be04812a8a0c1c7805143d29a44a0c5021ef541821e806a83141c0285
  | 5, 0, 5 => 0x6092a82ea0c5021f2d418294024a833e085915062812908a0c5021e9541821e02428314087c75560878044a0c5025319418a042d2a837c0804550628b2900a0c5021f115843043c02be04800225
  | 5, 0, 6 => 0xc502013d452704014283143c04e506f812000a2810f013545061e00d28398087805
  | 6, 0, 0 => 0x62810f0119818a043c0586062810fae01818a043c0186062810f0159aa83143c01a6a80c50f0069980314087a56062a9821e018552043c022606287802269818aa2087806600c5021e35a80314087806062810f1201818a043c5806
  | 6, 0, 1 => 0x62a90240019d03043c0176062810f001181be143c01a6062810f0175800304147805062810f0171800304014175062810f016d818ab4087a5607645021e9581be14087806600c50200a1818a05287806000c10f4a5d419f043c0176
  | 6, 0, 2 => 0x740c5021e95818a043c00d6069010f005db0831408780606281291e01b00314087806067c50200a1818a1e0021a6062810f017d81d25608780660e85021e01818a05780286062810f4a5d81821e01417600087802e89419f14087a56
  | 6, 0, 3 => 0x6094851e01800a04014225062b4021e0185021e00ba26079c5021e01818a043c0666062810f0195818a04a40046062810f0095800a043d2a25079010f005d818a04547806062b1821e0181821e00bc963e2810f0089b10314087806
  | 6, 0, 4 => 0x608780225d860314087806079050200a1818ada087806062810f01b1b5831408028614087805089818a4808028607905021e9581821e800176d40c10f005d80031458780506292021e95818a04847806d20c5021e01818a1e0129a6
  | 6, 0, 5 => 0x62810022a1818a043ef006000c5021e3545021e80022606f810f005d818a043c8a5606087802e6181d91408780661505021e01818a043c0376000c10f005d41ef14080286062810f01b9818aa4094806062810f4095860a043c0116
  | 6, 0, 6 => 0xdf024001400a1e00d22506087804a5d818a5e08780606087a00045818a04a4784606f85021e95819f143c01a6062810f005d818a043d2d6607c05021e01818a043c0456000c5025211400314087a55062810f00e585524e087806
  | 6, 0, 7 => 0x18a043e0006600c10f005d818a043d0006000d5821e0141be043d00063e4c5021e01819f14487806
  | 7, 0, 0 => 0x62810f40019d0314087806062810f005d800314087a55000c10f005d418aa4087806062810f0095818a04a47806062810f00118003143c01a506f85021e01800314087805aa0c5021e01aa0314087806
  | 8, 0, 0 => 0x314087805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe72d5f3ffc84afc8fed44942e3fff212b9cb57c9dabae5cdd3ef
  | 0, 1 => 0x9edbbcdc013a57374fbfffdbef9edbbcff23fb59edb1c9cdd3ef
  | 0, 2 => 0x37012bddf7ffffffffd895146fff212b9cb57c7004e963fec5a
  | 0, 3 => 0xfffffffffc84a9ff212b9cb57c0000000634a837374fbc0dc04a
  | 0, 4 => 0xfff21280dc04a8c8b043ddf7ff9edbbcc0037b5fedffde722eb1
  | 0, 5 => 0xfc86e97ffffff9edbbcf9cb57cfc8fed67b6ef3ffffffd84910c
  | 0, 6 => 0x1200227b6ef38c8b043ffd94ee77d5fb9cb57c8c8b043ffffff
  | 0, 7 => 0xded7fb7ff78c8b0400dc04afff2baffffd7e7254f9e7b6ef3
  | 0, 8 => 0x7374fbfb6bd1c6374539cdd3effc8f4d02208009edbbce7b6ef3
  | 0, 9 => 0x6124430634a83000ded7f23fb57374fbe7feefb02501080dc04a
  | 0, 10 => 0x9ed2b8e322c10fffbbefffdbeffffffffffffffe72d5f3ffffff
  | 0, 11 => 0x73745b9cdd3ef1000a84000000005000bbebd7cfc8fed4002410
  | 0, 12 => 0xffffffdcc93ed6004413febffde77d5fbfffffffffffffffeefb
  | 0, 13 => 0xfdafef4000000fc8bac4000281fff653bffc84afffb16bdcb7fd
  | 0, 14 => 0x3ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6001f0dbc0003003e00000063fff00031c307c0133830c0c1ef
  | 0, 1 => 0x6c39ccdf01903030603ffc180000398fe03f8006c01c000006f
  | 0, 2 => 0x7f01ff1c307f3033fbffb31f3f83000300306c300060320fe6f
  | 0, 3 => 0xf83ffbffff00007f00031c3000c90c000e3cf8337f07fc00c06f
  | 0, 4 => 0xc7c00033ff07fcfcf843dcf1ff06039cc003fff36c3fcc000e00
  | 0, 5 => 0xf800603fff18006c39c31c307fc00f8001b0e6336f3fffe4f18c
  | 0, 6 => 0x1300333f3e7306c3843fff180c7cc1ff3c307ccfcf9ffffff80
  | 0, 7 => 0xffbffb3ff3c7cf840ffc1fffff0003fff07c300078c1b0e7f
  | 0, 8 => 0x30301bfffff9cfffc7fce0c1eff80c000e3cf8006c01cc1b0e00
  | 0, 9 => 0xf83c630e3cf800003fffe43f8030007bc1fce7f06c01cc1f007f
  | 0, 10 => 0x6c018f203e00fff39cfffc1eff7fffff1f3e7fff3c7f3ffcfff
  | 0, 11 => 0x30301b3e4f1ef00000001f001000f000f3f3e7cffcfe40003e10
  | 0, 12 => 0xfeffffcc001ecf80c603fc3ffcc7fc1fffffffcfffc7ffffce00
  | 0, 13 => 0xf93fe30e0c180f803800000f83fffc633ffc07fffff843dc31fc
  | 0, 14 => 0x3ff3fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 113 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 113 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 113 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 113 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 53
  | 6 => 74
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9091ea4445b5f8b339c973d02588794e1cff04cb
  | 5, 0 => 0xe3289260c00b1552b94478c89b85b743996b274d987a5e0a95edb3b795bc81019255111d8e6c59458c06e68585d3f3cd7f28cd6e745954d16ac8e4b75d3a2cd05a386222596cacad573a00df5520dbb9514bd8034f8b5a524efb8ecc4a70dfc04a5df82d492e7f49482203a6473ad308444b92d34392812f41b1e79641682c4a3d2b0f413b8c9aa937e0ff3436152b563331ed5e31cca9f431c95a622d3fa0a92d1c7f712b4b67b32a1beedf233f3a98212ffa8e1a3d9d91143eac4b13b4ace2117fa3d50c99170a0c18cef30a97b53a058e2608
  | 6, 0 => 0xa48f84a6a02e176399f2e1fe95b3f9e7915cd87790f8d48d8be7ff488a2be4648895658686b9d3308634cdb6818518768176b9758159b5297db42a847d543a756d738d9168e5567068cf3417616ad6cd5f32b75e5e0f38715cb7dc24581a250b547c4b6f5134d6174eddb08a4c93db9b482ccf6f473ad30845093d4041ec718f41782dc641682c4a3a7cbc8336c831cd3484217c345db57f29a42bec29186e5428d6cd9d244abdba22dd9ca420b8053b1e20ac6f1e19899d1dec13431a3d9d911943b97d1355d8d1133c174a12ad228512461eb00df60a700d603d620d4f12330c99170a0838bf6e06c62254040787cf02587f5e02274ca801faf53b0043396a
  | 6, 1 => 0xef945754e276f2b0d7c1ea25d70f1a9db9d7929eb29a675cb0c2758faf3f809fae1cb33dadf05bd0
  | 7, 0 => 0xef9457548159b529616ad6cd20b8053b12ad2285
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2304c201c430080720c0201c42108012040200
  | 5, 0 => 0x4000610100008404000000000300404000e1000000000400021010000000400c010100000000000000100300404000e10100028400000000000028400000e10100000004004c10100130404000e10100008400008c10100000000000000000000004000210100000000000c101000284000000001
  | 5, 1 => 0x8410000000004000e1000000000400401000013040400c010100300404004c10100038400000000100028400000000000008400000e10100008404000a101000184000040100000184040006101
  | 6, 0 => 0x1840400000000000000000021010000000400c010100000000000000100028400000000000000000000000000038404000000000018400000000000000004000000000008400000000000000000000000000038400000000000000000000e100000284040000000000000040000001000000040000000
  | 6, 1 => 0x8400000e10000028400000610100000000000000100028400000000100000000000210000000004000000000008404000000000000000000000100028400000000000038404000000000000000000000100000004000a101000000000000000000000040000001000000040000001000000000048100
  | 6, 2 => 0x40000000000000040006100000000040002100000000000006100000000040000001
  | 7, 0 => 0x1000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 103 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 103 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 119 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 119 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (13, 5), (7, 6), (22, 6), (38, 6), (11, 9), (13, 9), (11, 10), (26, 10), (42, 10), (13, 12), (28, 12), (15, 14), (30, 14), (46, 14), (19, 17), (19, 18), (22, 18), (26, 18), (22, 20), (28, 20), (52, 20), (23, 21), (29, 21), (53, 21), (26, 24), (28, 24), (27, 25), (29, 25), (35, 33), (35, 34), (38, 34), (42, 34), (38, 36), (52, 36), (39, 37), (45, 37), (53, 37), (42, 40), (43, 41), (45, 41), (45, 44), (46, 44), (60, 44), (52, 48), (51, 49), (53, 49), (51, 50), (54, 50), (58, 50), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 13, 7, 22, 38, 11, 13, 11, 26, 42, 13, 28, 15, 30, 46, 19, 19, 22, 26, 22, 28, 52, 23, 29, 53, 26, 28, 27, 29, 35, 35, 38, 42, 38, 52, 39, 45, 53, 42, 43, 45, 45, 46, 60, 52, 51, 53, 51, 54, 58, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 5, 6, 6, 6, 9, 9, 10, 10, 10, 12, 12, 14, 14, 14, 17, 18, 18, 18, 20, 20, 20, 21, 21, 21, 24, 24, 25, 25, 33, 34, 34, 34, 36, 36, 37, 37, 37, 40, 41, 41, 44, 44, 44, 48, 49, 49, 50, 50, 50, 56, 56, 57, 57]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 59
  | 6 => 821
  | 7 => 1617
  | 8 => 429
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9ebae8cf89665dff0b89d84edaca4a6e5b141b0e50dc6c6e2fdce6ae1d25c8de1262e87df4cb610dcfafcf7d69b2cd9d2007e2bd0a6d69ccf598205cdd600e6cb98f340a75fd8e1a48998149ae0377699a736069929b0f693340954922eae3f91a3b17291262c628c2550a97ed917997c975d8c7b32a17f77cb72c472488fa56eba03096eb32142659a8c4a54bd325c534e83744cd75e004cb9adc84b4760cc4af36a7443d732e342ba74c33f321d973d9be8922f85125b2ddc110b2942817a28d7f3c027818dc71f314d9a1c4ef3d21bc771ce1843770c0ee204da0ca3b5de09220119036c75e000a4c504
  | 6, 0 => 0x10c63b4a10bbc7a4102299771004b54c0ffb10dc0ff6bc400f6a17a90efd143c0eda8e100dc001ce0d6e65f60d5b758b0d397a6a0d213aee0cee65510cea3ee90ce240500ca3b5de0c8860980c0bba520bccdd8b0bbe39700b9a95ca0ac9c7180aafe97a0a5a9dcf0a3edfed0a0d2c480a052a9109be4710098061070922416a08d7f62e08c070ee08265c8d081277e4080ee65a080a3e6d07d7695207c45d50077a49670759a7c00722e32e070bcdf006c6d9d006b7fafc0615621d05c3c289047b02f80420d11203d6d76103a9ed5e02fcfba802f4eecb02ef67e502c642840231bf3101c0354901b60b0f01266bf100bf18a70099314e00142a8300087eac
  | 6, 1 => 0x2788d4ea276bc359275b9205271d03af264529002608ac44243b568b241394c323fc7f8523ed1359230caaff22b4741e228f0ee8227c8dde22649c5e216e254620e3093720492a721fe5a0601fd230b01fbc85101f8f9bdb1f1bb63a1f0a104c1ef721761ed347951ebd8c891e3308ee1e06cafd1de1db661daf160f1d423dc31ceeaed11c4eba051bfdf2541bd0f8731bb7038d1bb4092e1ae042511a0b4a2f1a04d9fd19ef482b196ca7cb18f0cf6817d7dd8917ceac1c17778a87177170ee1678d0541603466915f51c0615e8998815bc7c0e1582f96d150644ff14995bdc146dd6781447a38e123ece33122c5f4f11f1f32a11692337111a1a0c110c7901
  | 6, 2 => 0x3bb445a03b68f6343b5b64793afb57d93af777873aecec3c3ab01a2539bddf0e3932ec5538ed5211388f751d3883bad73842b296383a77d137418f6537178ada36a78a1736a6dd22365527443615f00f360b396b35a5ceb13574399433cdb66c33ba869a33995813336981e932fc7e7c32ef19ad32e3cb2832ad2da3327ae4c03213d69831bfdf9c312395a231088d693104fd8c30f7aa123008d22f2ff174492f9c749d2f71415a2f28a87a2e6423da2d93ce0e2ce0f5242bf875492bedc5d12be8ef8a2b5c24492ab3b9702a9652ee2a5f178b2a208cbc29bf246d290e566528d82d2228bd7e44288b475f288899a12866bf562857c82e27f1c1e227e3101e
  | 6, 3 => 0x4eb232304dc98a5c4cee0e5b4cdb938c4cc6026d4ca3c5b04c96a8bc4c856c514bfc4ffe4bc0478e4b4d31944af740144a993d914a670aa14a42829849c1815e49b288a0499a357b48e926de48dc805548abebed48986f36487c5bd4487a798d4840de0848213b1747d9102947d0ab9d45ef5805458792044583faae457a831344e273774465ced7443e78e943f8cb6a43aebfc6439fc933431786eb4274edd6424b1022421e5f3741826078416bc0e24103f7c240c1a439402f1937402e5661401fce323ffd5c943fdd15683fac66243f8a94b03f2786f23e9a4cb73e73e2103e5979943e214e393e1d34483e12c7723d24a8ba3d0c24fd3c0a0b453bb8d123
  | 6, 4 => 0x5ef564705ee828015ebab2255de8af2c5dcca36d5da858db5d915def5d43ac935d1e258b5d0117be5cab12795c7b46455c25ad525b6425d55b5212b25b49d8815b18a40e5aa29fd45a5f7e195a3fd64b5a24d2075a155a4f59bfb9ad5956b601591a400058c66c7a58a982b85892f9af58834d595814241057f8662e57ec096e57d4ba1457c8fdb757c6b289564852af564522785638febf5535e50154fb75e55488f0e554703f9a54464f31543bebcb54083c6f53ea4c37534806545317ee905310890252f47550528fa428526c8abf524d4cdf5214e840517537e651551b2051056b6550a8ee265088ef99507fc8c54ff7df894fa727e14f2ff3c24f02de60
  | 6, 5 => 0x782415f177935169777541db76d11291762ab4f57620459775717c2675300ff7745170c373c232857397e2387335d40d731a8d9a729bb8df7298d2df71d091b9716d676770dafdcc7020915d6ff14a9a6e8ed3736e619e266e2407346e0be69e6de07b1d6daed7776d999fbb6d36bf876cb379da6c4f95f06c20a5576bd59fbd6b99184a6b6e14936b19de816ab6a0986a53a82a69f50b9369875a516951f91169311f1d68ed019368cda02c67f691a067ae2a06669d85b6664a7a6265f535ca656b2b22653d59ad65333af363b96b5b635e23ba632b41c662fc053f62de11fd620312fa61d91fd660e97cff60b619d06082bd3460479a635fd329105f16df6a
  | 6, 6 => 0x8a19a66b89f2d53c8989ed48894db45b88fcfe55888c133c8874d7d5885ec62888263da487e468bc87b3fe7b8798e6a7878adfb18771de69875d8dfa87347efa87191cef870cce2886f2dbe386e020bd867018248667ca5d860b8f6f8507743184e7433584bd950884b58410849fcae6848aacba847bb0f2835f98ff835cad80832e4de4830677ff82e7924182c5404182c13d1181a87d6b819d824781414c057fb7d8ea7fabbad47f8695d97f85c0f17ef826717ef3c48f7ee8551e7e5709877d384bf87cb0de5c7c1b998d7ba061757b9605d37b40b9687aad135f7a9a24897a97818d7a91e41c7a8545fa79c7ccb079aa718a78c25fdb783767ee782b7f6f
  | 6, 7 => 0x9fc0a14e9f5876969f140f3a9efd08fe9ebf81e39e8dc2be9e31fd9a9dd91c739c4138ae9b39f1949af69d759af18e7a9aabf5ff9a0742b198f04cfc98cc033d9859dae89852c3d2983d23ef97fc08d9978f500b978599ff978295b1969b231f969327609602e23c9578358e956cd1a795673724955cffc694e3193a93a4b7de9391693f934c3598933cb4719329a463930200049203be1d91fa6cc89195c510916b901791440b27911e976b90f8b793906773988fbe575f8f8984748f4176b68ee932258edd14538ec156718e1c90338d8bf1178d0e12bb8c95ff338c1aebb88bcc4db38b8de4ab8b7f85088b4ecbe28b392fdd8b1c56358ac9971e8a413d82
  | 6, 8 => 0xb5437567b4f821d3b4ecba6eb461afb7b4458a1bb40aea70b2a39d8fb28b7570b24db15bb2183ae4b145b975b10534b9b0f8d9ebb0b2ff53b03e1758b02ed5acb01a55f8af451055ae688e72ae48495bad5b484aad44344eacea8cc6ace13bd3acd3d68dac420587ac07985aabf2ec2cab500cc3ab4ae430aaf9c961aa8b22c8aa87f0dcaa3a896aa9c359c0a9b1273ca974a9e9a955eb3da92db44aa8bcff48a83f7d77a82b5118a7fb89e1a727728ea6e386d1a695848da6069ca6a5e3a278a5c1ad00a587a8bba557c3b6a4e9a4bfa43c2b85a409ce84a3e7efc8a3b7a139a3b7432aa2ff1743a219dcb6a1a7b70aa1712555a1698f59a0f3d190a0cf87d1
  | 6, 9 => 0xc9104ec4c8f849efc88d206dc83db92fc83b95c5c8373744c808a81fc7ec199bc7d2395ec703f850c6655b7ec593066cc4f73dabc4e2d387c4cb29b1c4c70984c4bbb931c43b07ebc3863622c37652fec33d3185c33637b6c3357e7ac334e287c2e99638c2b96b70c2953df6c25f196dc24b2f0bc24088c9c22af6f7c217bc25c1f2a3d0c1dcf752c191b661bfb4dfb5bf7f5b24bf27ec29bf26eda8bf124768be61d6eabdaad0dbbce43c08bc48b084bc08d026bc0704cbbba463c7bb8eba4bbb43c2d1bae3eb25ba2e6b16b9d5c1adb9ba2042b9615d41b95e58f3b95c6a06b9344824b88005dbb876e661b83ecb59b80280cbb7373020b69c1830b574afa6
  | 6, 10 => 0xdfcd501ddf9219c5df872f5cdf3a5626de95f45ade4103b4dc4d1fc9dc179f3ddb7ad7ccdb382d48da383ba1d9b46e59d9a5b041d8b2730dd88beba2d8886d67d80a54b0d73fe883d6c67342d6b68496d6708a27d614ccddd59e56b2d566f8f9d55324bed4ee053bd429749dd34fca6fd3225edfd316ce88d29ec460d26f0a51d2595127d169122dd117d3c2d113183ad102e522d0fb6d0dd09da2d2d00e76f0cfd66f31cfa7cbebcf61d17ccf267e9acf2569d9cf1bb415ced06081cebea2b2ce1dc8c9ce1301a1cddf4c90cccb81b1cc9a4819cc0061bfcc0050b3cb8ce8d7caf1d239caf022eacacf65a3ca98c28ac9a71480c99b55adc959e7b6c91612c3
  | 6, 11 => 0xf1bfa95ef0489532effcf153ef97af03ef4a02bceea1d81ceea00210ee64733aee445e05edec1ea2eda0518fed8e5467ed28260aed2150faed1c7ab3ec984aa5ec8faf72ec0a76abebeb83dbebe74499eb9cda82eb92a2b4eb62be9ceb1929d6ea8142f2ea292837ea1c8760ea175907e9ed97c2e9bc24cae914ca07e8ee03d6e8e54477e813af50e803160be737c560e72ded83e71642dfe6f28cebe6e625cce64a994be61ea7a8e5b4e768e5ad1750e580f6c7e4dccb30e43126cfe3b1dcace3a9e003e39955eee38a53fde33be9bae32657e8e3253131e283b555e22d262ae1ce3c1de1779f00e105bbd9e103af6be0f01039e03d9a2cdfda47cddfd68369
  | 6, 12 => 0xfffd1545ff31af9afeb67afbfeb509defdf8197cfdf66d6efde0c1cefdcdda79fdae2d85fda2b7ccfd812bd5fd6b9a03fd38fb39fd265b98fd142868fcfe9696fccdb276fca4f3f1fbe63620fbe3fa4cfbbf5260fb5dd0d9f9b2867bf9973a58f93287c3f8ae7a8af8a23684f8a1b960f87d7e56f8675426f828deddf7940ed7f790e489f756f1f9f6768589f651dac6f5efddebf5e86244f5d234d3f5a67af9f548701df524d58ef49d0d12f473c11ef46ec160f45c0772f3a7362bf3613bbcf35ff75ef306458bf2daf15df28d05daf25b3195
  | 7, 0 => 0x98a34cd0975e90a094a91aa08fc760508ea402b08cb9ce108c88bb708bd92c008915f0408359101083381a50821c8800821344b080ba2790798ef0d07983db6078c5152074e33b2072330e4071ebcc6070b6e2706ffc3e206c39a8e06b6b95906b4747606a6e2bb06a471e50686615c06378bd00630c5f60614be9f05dba0bf05db45f105b2eac505ab6a7705a7c763053be41f0532d2370519782504fa6d9d04e3ea0204d064d104cd92c704a90eb5044067d1041cbc310418f59203f5a31803df157e039a82b702ef67e502975820028e4848023e59480212a70a01eda1a001dfe0b301c289d9015a517500c507230025265100251438001611440010041b
  | 7, 1 => 0x1168de3811514c77112ec5f510fecef410deced510d0ce6c1098793310873aff1082e40b107eac711079dc0110391595101cf3100ffd599a0fb14d190f4801f60f4449ac0f342ea80ef2837c0ee725f10e9bd6850e9b4d760e5684bd0e499dbe0e2d6bf20db766cd0daeef0b0d8147990d426c3a0d18a5340d0bf7290cfdf2310cd4b9870cd494d50cd3e9650c3025590c2ff16d0c2d1daa0c0ce0890bd38b9f0bd00f4f0b760dc10b70e1e80b6f2f220b56d81a0b2d9dd90afaed940af1588d0ae4e73e0ad79ab60a75aa570a5db90d0a5a9dcf0a5667000a52f1e50a3edfed0a3643350a35091a0a200d4a0a0eeb570a0d2c4809e6b44c09e0494209d0162a
  | 7, 2 => 0x1d1e25bd1d05f3ec1ceeaed11cec56da1cb356241c9476741c90119b1c6686f61c1284641ba123781b6db4001b57338b1b50f3c41b249c4c1b0cee2b1b04528d1aa077081a0a201f19e4b47719d6e25419bfab7f19ac22b51990580c1972931919324a89189eabce189a8125187a62a61877b407182077a4181b6ec817e0543f1798af2817919cb61783d36c17803e9d1747ce40172babbb1714a0de1702826616f8c3a616ed2f0316c4ecbb16a0d74d161b607615ebf2fa15ab20c5159e41e515653d68155737d014d1b9a3146dd67813fda563133bd6551332ca01132f6d1512ed65f812e220cf129e49aa1288b04612819f61122391de12051536119bc962
  | 7, 3 => 0x287632fc286f84522866bf56282ec36b282e0aca27bf8f0327872db927591a1a2731a44226f8f64c26c65b7f26b85e482608ac4426057a5825fd7cc625fb5ca025f87f7325c5372925bbaabe257d279f25492096252f45e324fe889724df4c9e246a0b8a2414ac9723f07cd123b0b50723a8da94237b121b231e048e22edaba222e9b86822a39c5a227289a0225227cd222a6a2d222383cc21d28361218a64562185dc37216cd56f21677a512156469b2118d8ca210940e420d54d32208cb32420814bc42059c65c1ff0e4ee1fcadddc1f2f304f1ec8714f1eb1f0a11e8931f11e6e6ef41e495c2b1e33ca591e0058df1df5c4f81de93ccb1daf8ff81d1ff9bc
  | 7, 4 => 0x34bde411348e20d434824e4b34647388341d22bf341c5d5033be8340339a4d6d338b14573344a17a333fecef32f5b1f63276ea7c321b134a3217679231f3ad76318e383a317bab92316e3c8730f8fd8130efd47d30d3ff1530b5147d308a8d7e303247ff302f8f99302c87ea302a880b2ff39f242fa75c792f3d7c162e73ac012e65c3952e1f778a2e19b6e22dfd8d012dd5e4112dcf806a2d8a2b0a2d4ca52a2d2059702d0b08af2cdb62292cc994be2cba5f7d2cafca952ca016f22c60eef42c0d41422b411ce62b32a9b92b08aee72ad2a9b42ac299d12a7f6c962a6bb053297400f82961a8832920d6ee28e13c0c28e07b2128ca225b2898a3ce28788e18
  | 7, 5 => 0x3e2424c43e1439d73e12c7723e098a5f3d71fd593d51cce33d1bc8603cd921923cd54ec73cc314d03c7bdb083c771e663c6f81ec3c4e2a8a3c1fe1e43c0964e83bfbc27a3bf3ddfa3bed95723b9f59253b8ba3563b719fde3b22fa393aa0418d3a987e5d3a906e1c3a8927f03a7a6f103a76391a3a6372fa3a2919be3a1efbbf3a046aa139f7320a39df60663977cb6c3971aacd395f96ae393fefff390d0b5438fe1c8a38879a07387cf5323865c14c38610513382d8f77374bf4fe374701c6374100aa3729f273372231663705812c36f8386a368109a1362670f83622fc1e3620a03035d968a535b6e279359ae37e35747c403572de9c3551a0293545db6c
  | 7, 6 => 0x48fdf2d748f220d548efca7f48b7e811489636af486b9cc54869a69c485e935b485d290d4859eb60483be767481bd5564819470e47ea9e3847ae2d7e47a7bf1847a3798546e757da46da15bd46c5dd06463f6b224616d43645eb319d45d6547545d1eda1457ce1024566e4914559b20f4553c5014534ccc34508ab2444e3171544d8eb5a44af6d2d44828ec644656a0c43ff470e43fb4dfe43ce667f4366279842fc4e1d42f9159c426dd9344266f78e426118cd4258c7cf4197cdb1418491fc41842d45416a675641055e2c40a1669c408d53e2403aa2ec3fe0c39e3fd9664c3fcfecc43f73c4e33f081b8b3efbbcfe3ee078eb3e9204e53e686bb03e394898
  | 7, 7 => 0x52afc25752368d01522f6d7b521c231652084b2c51d54e515192565951750ba6512bb5fe5102dbdc50e4827550c6031e50af34d5509cfade50816807505919fb5047ce895047705c4ffb3acc4f0a1a614f0819274f05d74d4ed160d14eb232304e5a8cf94e42b01a4e40162e4e10be834d7295aa4d6d7cb44d5a0a504d1c2ed24ce69ba94cd1a6274cccc7944cb2d9fd4c980e0e4c9039a14c3bfec74c2e2dab4c2b61184c1021324be15cf54bd0c85a4b9c124d4b979ccf4b59e9114b4480574b0721694aac3dc34a993d914a74d1b44a4de9fd4a4282984a0a94454a07ce474a058ddf4a04c698499b5245497e8ab74971e1ec492a2f2d4910e1cf4902b955
  | 7, 8 => 0x5f00935f5ef7581a5ebaaa545e74deda5e6d15f35e4644e35e2b0c335dfc82eb5d915def5d2b433d5d0c7e285d068fe35c8c99095c8704475c7c04cf5c4617e25bbb23a85b6f09f15b60eb4b5b04eb6c5af33ad65aacd4df5a79a54a59f0e1f159d8d2e559c4b28559a59285599800ca594545ac58dbfe4c58c71851585ccce358543af75813abce57a0789d5790cf04578a7e97574a3c0757378c38572f6f4b56f73cc156f51c3656d3c255569c48aa565e118d55f8209255784b9c556da6c755676c7a555672e155440dc2553dfa3554d197f4548cc5b5547db4535478803b5431b23f53dc75bd53b79f1453aba0db53878570535d66b75302965c52c35369
  | 7, 9 => 0x69d06f0569716f0569506ea269273a4168fcf56368e057d568ddca63689eda7668832f4967adb0e3679e3ab8677c289e675e66dd6742a7d36722c0136717810566f87fdc66c0728d66704cbc6661719b6658320f6653a3d9664adcf2664606fd6625159d662141df65e93dc065c078d8658fd573657bce9e655c4e5a655591386539ae46652dff2d647d1c47646591ce64499c76643c9fe5643bf47963d8096f63d45e7463ae5c0963a5592a630785cb62e1216e62ddcc1362a26b28628c736e62626a1b623567bb6229646f61f7222a61db876d60fd5a82609ba710609ba3ab608f820d60140768600e0d0060072bb05fe36ae45faa2c4f5f20052e5f16df6a
  | 7, 10 => 0x70cd5ae470cc31d470827fab707fa6697050cc06702759d9700bae0e70065eca6ff14a9a6fec830e6fd9346f6f847fa16f53468b6f508a4a6f43ea976f2eb18f6eec8df16eb17b956e9fdaee6e9007ec6e73d1506e19f0676e09f0ed6df2f8a06dc766ec6dc1dc046da3d86c6d96b3616d7b8cdc6d72199c6d6cbf2a6d4f0de56d025b646cf69bd96ce2ddcd6cc833996c6b07056c66891b6c42b8326c3d6c836c383a706c1c3b6c6bee0e686bb132686bad69396ba2e3c56b0c1f906ad9b6196ad97ffd6ad8fe906ad5748f6ad51fd36ac103f16ac0491a6abb67e86aa680f36a8d10a46a8773836a6356dd6a5e2e496a41b0736a38ec4f69d8a4a169d5be71
  | 7, 11 => 0x7a94e3487a831aff7a5716df7a451b037a32935a79fd2fbd79ef6f1079c81d3079c53e607956335e7941415e7922799578fb876978f5751a78ecff3a789e7b0c789571ab7891b1e4788c2ff57881ab04787c2012786b2020784d1d8877dbdffd77b386e2775c1d2e77496a09773a9c7c76cc4662768b9554765f42f576010ff0753993f675300ff77480d2477440f11774391d8f7438a3987419a07b7412504373e7ee5673e5a4f873c4e75773b111937394462073921489737229507357c994732b86d67328641772f3819f72daf29072bc21e472a622227282611171ebea7c71c312f1717d774a716d67677162bd4571448e3c7108289170e3dc6970d11067
  | 7, 12 => 0x84e3490d84cdc56e84b1beab84aaa824849fcae6848eec4d84582d5584310318841371a883b3418683324e8f8315c7328311930b82e41c91829a5eec82771924826c8033823d0f538236f38f821c9d5a8192eb998170c2f1815abce68147aab081414c058130b740812d517a80e86ade80e3c6c680df133980d3e75480c510098077f719805199b48050a21c803070bd80245b57800315897ff8515e7f8b9f887f64161b7f348d087f2619507f18940b7ed849657e7ba7e07de629e77de5e2f37dc1594a7da917f67d6e825a7d4f5f387d3b9cc07d384bf87d291a647d0c8cbb7ba061757b43b31d7b38ee6a7b36f6787b31925d7b2ee3df7b28e4477b2108ee
  | 7, 13 => 0x8ecbd7548ec7b0ec8eb6e2ca8e5910f58e0d0afe8d9ebf6c8d9225708d7ea7078d0a84aa8cfc5fa38ce6acb38cdd34a38cb5433f8cac4f718c7cbb378c76a0dc8c491a168c39f18b8be51f988b99d0bb8b7e8f3a8b66e6008b55b5f88b3dce0b8b33bd8c8b22ec5c8aa94f158aa470828a9de2f18a962e7d8a7a9db88a58178c8a224c288a1fe8d989f2d53c89dcda8889c707b289af8da288fcfe558856635b88505af78838fbc38833f55188320b9e8826a0348813295a87e29fff87a82a1f8778f3be874a584a87347efa87299de486cd349d864f43ae864345b38641203786355d7386148b2b860171a285ae8a6385a7cc8385a1f44d8569583984eb872d
  | 7, 14 => 0x9811ba8397e41072979e95799791bdef9747c874971329b996fce5c6965c958995e626af95dce18f95d06fe395ce48c695c3b19895c31af895826379957001b3956cd1a7953aeabf95302760951eb3b894d534a994c496b294ad781794279e19940baf2d93e29c4493d933dd93d89eaf939314a6938b73e293593a8c934ff48a934c3598933689f89309a0c39307cc0b92fb6e8992ddd80692db4d9f92d1721092baeec892646ea3925becf991e1923691d39d7891b41eab9180cfe5917d69859134859e911fadd990ac72a090962ebf908d554b90830544906c05739033b524901c386b8ff3586c8facd3798f5565b78f4ddcde8ed8dd848ed6728c8ed340a0
  | 7, 15 => 0xa333f748a317fe4ba30914bca2e072faa2d8c486a2ad26aea29f09e9a2785d63a219d787a21667e8a1de28c2a17945e4a14a8c27a10bf6fba101dc92a0c6aa12a0ba2447a06a0ba9a05b89aba0230024a01eb4169ff9bc2a9f813a2d9f67cab99f219ef39e7937709e68ddc59e672afb9e56811f9e31fd9a9e2dbe589dd91c739da9a9399d72802a9d12b9ba9ce503cd9cd157399caed7489c869c639c8624179c44bee19c14133a9c0945a09c0841379c029e899bfe70fe9bd8f2ff9b9703f59b6c59759b0590289afd8f8d9af215bd9ae20b659a9d4eb79a67f3379a5e5fd599ed80b299c9a77399b7a33f99386375992c9f8b990ffb6b98a4197098455cd7
  | 7, 16 => 0xae49084eadb0dd5dada685f3ad7136f2ad5c62cbad444677ad09eef0acebc603ac8c31a1ac86f3eeac7e3138ac6a27a0ac4ee4a6ac2a5629ac08012babe68b3cabbb8f22ab49c28aaabb0592aab955c8aab59f25aa9488bdaa844201aa82d705aa687f22a9faaec3a9f47719a987160ea944cd73a930a090a90e0771a8cd2faea862bd1da8579795a7e819d4a7c8dcf2a778c454a76b4f4da73a9fe2a7250e10a71daad5a7153f15a715035ca6e386d1a6d49e51a697cd48a6768364a6762452a66aaf8fa6365dcfa5f1ecc4a54714f0a4f18a74a4d35194a48138d5a4626ff5a42629e7a406231da3e70f89a3bde632a3bd8ff3a3b74bbea383d1a0a33be304
  | 7, 17 => 0xb882ca64b82ebfcdb80a3c48b7d2bcfab7c1e9f1b793cbc6b7794bf6b758a4ccb6fad8c9b6ba5908b6967739b657f013b5e1844eb5e0fc76b5b461f1b54a1540b5449823b4bbb986b49eb14fb4826f84b46b6fb3b452d608b4265a72b3fa7eaeb3d1d119b3a7d289b3562109b34d471eb313de72b2e61f3db29c2d66b27d87b3b26a3914b1ea3e9eb1d2b0c0b1b90588b1a29070b19e29acb1918fb0b18896bbb176d427b165918ab1526c2bb1514e89b12db808b1200722b0ec7e09b0e9a2f8b08687b5b085131bafec201eafea3a03afbe655dafbbda67af9eea97af99e6ccaf5aa227af552038af451055af3327ccaf0603d3aed822e5aeb8f7e5ae7a07f8
  | 7, 18 => 0xc39e49b8c3583e79c34cbe6cc2e887f9c2cc676dc2bf3383c2a65918c2a56e5cc2a44bffc22fd643c1fec366c1d9b175c171ea6ac158b17ac1438dfbc1009540c0e46e0dc0ae4188c0a7fd53c0324461c00e3379bfdef78cbfcca165bfc965babfc1787dbfb4dfb5bf7654e6bf5270e8bf1f9e0abf1f539ebee9f73abeab9042be766b2cbe31cb13be16890ebdfd3d9fbd9624e0bd78731bbd5d4066bd481cb7bcf03cf9bcc92f26bc878051bc33c8cabbd376a8bbce6b82bb8e6e19bb742655bb475f2cbb35131dbb151e4fbaf14e5fbae435a9ba9c640eba75ae73ba601ca1b9fb3ed2b9f6f76eb9858bbbb97a58bbb9238bb6b8db78a7b8afb66ab89f0619
  | 7, 19 => 0xcd9de1f5cd8357a1cd3ae17acd2585cccd197cd1ccf29522cc9f60b3cc8df8c6cc5e9a47cc06253ecbfe47a3cbfd5241cbf80a39cb914436cb7c3922cb76685acb71db68cb6cc003cb69ce5ecb50d9e6cae7dc61cac05273ca546425c9fc16e0c9fb379ac9e8e892c9d81675c97ce336c9791836c95b1a9dc90b667ac8f8b2c0c8c8794ec8bf4a13c895a397c88e91adc885a4f9c861da35c85246a6c84d79bec8122111c7e4a5b2c7a0b93ec78dca68c770db74c76aca4fc722c4afc7183362c6af14d6c677c7a3c6459ca7c6357f08c62abf24c5e68d3dc58eebc9c58dfe2bc5825014c524134fc4cf2a05c46975e9c45b15b3c413c02bc405f0aac3c143e6
  | 7, 20 => 0xd7dd9946d7c3a15ed7bcbfb8d7b10725d6e7a459d6d8e7e8d6d828a2d68c64d4d64732f5d5fede1cd5fe0fffd57fac65d55d9e42d55324bed51f7162d4f171c4d4a6262ed4847d5bd470aa0dd466f399d456f126d4138bfad3fcff7dd3b4ff11d39cc05ad394c8cad379eceed36d52f2d3571d07d31e59f0d2f274dfd25fdb2ad257e8b9d248728ed1ed9201d1e29601d1c7e360d1c6eaa5d1bac628d1aafba8d18f4277d17225bbd16ca0bed1644545d130e37ad10eeb0ed10ba971d0f86a60d0eb3043d09297b6cff609b7cfb93b24cfb83305cee27a34ced1b316ce9c234ace95b829ce43ae61ce36fbe1ce317d5ace07748ecdd98301cdb8e0f1cdb04a42
  | 7, 21 => 0xe1edd638e1e4d452e1c39079e1812942e0b0c46fe0763318e04b75d7e01d51f1e00dbdb6dffb111edfd0a4c9dfce52b2df85cadedf720384df4f26fbdeeb28edded551a2dea768b3de91cd35de8ede08de4ec812de498400de49630fde3eef08de241494de165839de0db03bddf7daf6ddde2f58dd82a33bdd70ab49dd27bf43dd22f5f6dd06e3d7dccf3521dc67067bdc580c1cdbff3966dbaaaeb5db96031edb73afb5db43c94ddb3dab48da895319da868036da383ba1da36c061da2fc246da2eb777da211020d9e0ee8ed9ae803cd9a4f755d95bb36bd95402cdd93cbd2cd8f49365d8ed43cdd8d69c0bd8bf10e2d89dfb22d8961c4ad825c4b2d809fbf4
  | 7, 22 => 0xebd032e7ebc90001eb9e1ad9eb7e1f2aeb58a678eb584f55eb222eefeaf82623eae36aa4ead47602eabfde29eaa78c21ea60b1e1e9c3c2e1e9b170b7e927bc4fe8bab8e2e8b32ee1e881f5cbe85a7ff3e818f2fae7e5d496e7c7a543e77177a8e75621b1e72c0a9ce6ecc875e6c9bcbee6c57e21e6aaed47e645392be63e8d6de61c5f1fe6061240e5fd372de5e1b3ece5e191b6e59d96b3e54da7b3e5465ba0e542f83be5423ef7e529538ce4a90531e493496fe46f7636e46f4b18e45de151e3f2ae56e3c6fa69e38472d5e35521e4e34e7f0ce34dadace30df211e2d452cfe2d0f16ee2c0314fe2b96760e2b50a36e2a82170e283c095e277a43ce23a18e3
  | 7, 23 => 0xf56e4c46f545a6acf4fa1d32f4c930adf4a57edbf49f418ef488d54ef47849c7f4782ca3f42435d0f41c0488f41465ddf3f82decf396896af3892a6cf325ddd4f3031826f2f55546f2e0c010f2df8832f2c6f385f2abe031f25261f5f22de2fdf21bf636f2091ed0f1fe0360f1dfb028f1de31ecf1bbfcddf1b6377df170600af165d328f1153c05f0be3d76f0ba83bff0b6b375f0a863e1f09b91cef0857a5ff07522b8f05e0487f047ce9cf041e202f02d76b9ef335fc1eee2b68feeb5fbabeeb4623aee803053ee4826fbee2c4487ee1f42e4edff4ae2edecc577edaa0321ed2ee0bfed148f40ecf6989eecb91f5fec7a71c1ec61ae47ec55144bec20b13c
  | 7, 24 => 0xfe24198cfe236c5afdcbce57fda6a532fd93ab53fd8afa16fd88ea39fd87d69ffd536d0dfd3c276cfd03f230fcecae0dfc8bca0cfc7614e9fc17f959fbfcccbffbfba3a5fbd7670bfbc60337fba0428cfb898e25fb870272fb2abd33faf397f8fad792e2fac0f34cfabde7d5faa4bae6fa9321d7fa5d4e62fa53aa51fa4e962dfa244db7fa11d0d1fa10fd1dfa0187f4f98fd556f964d1c6f9611aa0f935f608f9208f7cf8677c43f84a8b11f848f742f8456696f833943df82e5cddf821a1bdf7f3e07af7f28f48f7e23b98f7a99bfff75cf226f7568747f7153a95f6fb34a4f6da13f8f660409df644b462f642186cf63f4529f61f6178f5c74da0f58eacb7
  | 7, 25 => 0xfffea3a6ffdc7f40ffaa18f5ffa45b0bff7f6c7fff703f49ff58e3f3ff57afedff3d1588fef53c99fea4321afe935de6fe8b7e2afe5fe604fe5029c1fe42c9bdfe3a97ef
  | 8, 0 => 0x25720095250036df24ba3ed6249d63ef225227cd2238b79e2232fccd2205790021f40ce02085ba6f1f96edc61eb180c41eaec2be1d3ebfa81d291e511cc1ea541c7f660e1c3bd1d81c1a73291b96e8611ae554351a6beff41a52295d1a51558f19e4b477196939d21867ad14180f157b17c2485d17802805168319a4147be17a14755aa712fd05a512b53745126f593f126ac74e11b6e00f111d5c61108cbea2108a262d0f970d4b0ecd7e060e9187990de1f81f0d31a8270cd29d6b0c5bdf350b8bbf6b0a9f6c0309efeca509d69a71093db6800790ca2a0769545206d33f7406940e550626d8910621f9fe0499b2c102c7e1c601c0cf2f00f8abef002f4827
  | 8, 1 => 0x44aae862449d41de4488eff643cfd02243cc419643a4cbbe42de074341e4c453414c634940b9cff8409f8ab43ff1a89f3fd89f2f3e22f7d83dad5fbf3d41059b3cc117773c8ae61d3c394efb3bcc4b8e3b8c25f93a9cdd1a3a2919be392a12193913ae5c3889bf72387f886f386dc6753860df7e382614fb380b1a5e37a8b67b3661bf2536209e1534bd92e333dbc03533c0c90033ac4949332ee49d3263f9b8315f0dca30c2219f307f0a6530797d6f3069bd2d2f21b87a2d7c3bfb2d6782ad2cf45da32c9d909e2b3beed92ad82ba32ad2a9b42ac299d12a5066c529ac8396292e66d928a5bcb427928aca27819342276f815f26dddbc726c74c06268e2ccc
  | 8, 2 => 0x6d6ed5cb6d42739e6bd02c766bbf6b7e6b58cb236b3d020a6a75398c69da4585694152886874221a684ad96a679e3ab86716b47367108e526640f86d6438425e63ff7f4763e033f763d8096f6371691460f5b64260c081b76091d2585fecffb25f938c875ed2ab605db7a25f5b8b47325a0f56b158bcfd2356c7b294563a36375619d07f560409b255fdc57d55da7180555e780a552f3dc75514da2a53ebb6ee533d435d532b31af52652dd551bfab72509cfade4fc5f4ae4dcff4e94d2e4be94d2885244cae6cf64c50a0f34c1021324bba97004b43cfa04b36c4a049d837ae49c137dd48a30f484716cec6470ecdb246f3f1d646e757da45d1eda14541e848
  | 8, 3 => 0x958aec4595546bd09492ddb293a06ffc92e1305c92a935379291ef9692427637917f8e9790c13cd390970119902d5b0c8f95124e8f66a91b8e5c135a8e349d828d8425078d29a2818cac4f718b9a7c8c8b1d15ca8ae474e18ac1d32889941c668969c3558911bc2488f2ca418899f1fd877f470c85db428985b3ccb1859d96c68513d73f84013fe783b31a7d836a9b7e816c4ed88128f3f38077f719804dee4d7fbb0c1d7f82a65d7dd7bdf57db0481d7c42909f7b9abeb87a98c0657a7938dc7a51c3047985c097779b444e764401fc75b7bbb0759045d8752fd481745985b373e927a1739f2b397278be2071bccea570e422b06f36b6b86e04382c6d7b8cdc
  | 8, 4 => 0xbb32f41db96ac126b9653685b940c30cb7f96484b7794bf6b750509fb6c414e4b5e0fc76b535655eb399a266b275c1e6b19e29acb1838f47aff87daeaf99e6ccaf8e44b8af1d0a4eae9fb3e9adf473f8adcd7c31ad7136f2ad1f9a1cacd99b96aba7945fab858806ab7128a0aaea7c7eaabb0592a99d0106a9536d8da8f48ae1a888922ba837e8f9a7de7870a7787976a6bea662a61c3eeda5dd0329a5cfa42ba558841ea3ac4ce7a38fee89a304b735a0c6aa129f574e1a9e9b8e0a9e34edaf9d717a869d3b975e9cee05e09c4dfd449c0a3ca09b87d20b9b0132a19a7af97c9972845b98e639c897e4107297a2ad88979476b897942172977c745d96608734
  | 8, 5 => 0xdfcb65f5df0b1436de53bb01de2570bcddb2f137db747efcdb27b5cbdabcacbbda70651bd9f67adfd963f390d7cf11d9d7c3a15ed69e5019d676da41d65b2656d5f72ec6d5be2d13d48d31c6d3f99519d35f5289d304bc80d2c7c583d20f18d0d175aa0ecff609b7cf352890cedaf033ce904c00ce63f497cd52d7cdcccd458fcca5cfb7cbd6d1cbcb78c448ca5896e9c9d81675c98e47ffc972257ac8bac5fac7fd48dcc7abb727c74aa3c2c638f60bc634e73dc629c73fc613a061c58557c3c5825014c5164b1ec3753fb4c3254894c1ad5ec7c18ac36bc1645d2cc1522335c060a091c016ba9bbe769f18be2c3e52bdbc8780bd4946fdbd15572dbb553d6f
  | 8, 6 => 0xfffdfc59ffb3f673fe96364ffdf4a2a0fdb187fafc4e4806fbadfa39fabb6945fab21684faa3a2ccf85d4df5f7af6be0f779aaaaf6b00b97f542c7dcf4b6683ef42e45c1f3caa704f3c7c4c5f28c5bebf24622c7f1de1c4af1dccc71ef2e9b0fee9b0dd6ed6973f8ece046c1eccf062fecc677f9ec9f0221ec4ae460eace13c6eac36ef1e9f6ba3be9877a69e7baf5ffe78c552be72b167be68136c5e604fcffe45de151e3cc9162e2760958e1edd638e183f5d5
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc02871debc1d1430b749d50ab40748eeb03b1c5fa4234630a0e187958ff96af677cbd18262a89ff75d017f5146d9577144efaef63ef2c9303d084ce719570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffccccffffccccfcfcfcfccccc0000f0f0f0f0f0f0f0f0ffffffff03030303ffff0000ffff0000ff00ff00ff00ff00c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa
  | 0, 1 => 0xcccccccccccccccc00ff00ff00ff00ffffff0303ffff03033c3c3c3c3c3c3c3c0000ffff0000ffffffffffff00000000ffffccccffcccccccccccccccccc0000
  | 0, 2 => 0xf0f00f0ff0f00f0f00000000ffffffffffffffff00003333cccc3333cccc3333ff00ff00ff00f000f0f0f0f000000000f0f00000f0f00000ffff00000000ffff
  | 0, 3 => 0xf0f0f0f0c0c00000ffffcccc00000000ffc0ffc0ffc0ffc0fcfcfcfcfcfcfcfcfcfc0000fcfc0000ffffccccccccccccfcfcfcfcfcfc0000cccccccc33333333
  | 0, 4 => 0xf0f0f0f0f0f0f0fffffffffcccc0000f0f0c0c0f0f0c0c0ffffccccffcc0000ff00fc00ff00f000f0f0c0c0f0f00000fffff0f000000000ff00ff00fc00f000
  | 0, 5 => 0xf0f0f0f0f0f00000ffffffffffff0000f0f0c0c0c0c0c0c0ffffccccffff0000f0f0f0f0f0c0f0c0fffaaaaafffaaaaafcfcfcfc00000000fcc0fcc0fcc0fcc0
  | 0, 6 => 0xfcfcfcfcfcccfcccffffffffccccccccfcfcccccfcfc0000ffc3ffc3ffc3ffc33333333333333333fc00fc00fc00fc00f0f0f0f00f0f0f0fffff000000000000
  | 0, 7 => 0xffff0000f0f00000ffffffffcccc3333fff0fff000000000fff00000fff00000f0c0f0c0f0c0f0c03c003c003c003c00ababababababababf0f0f0f0c0c0c0c0
  | 0, 8 => 0xffffcccccccc0000ccccc0c0ccccc0c0000000000f0f0f0fffff0000cccc0000cccccccc0000000000003333ffffffffffffccccff000000ff03ff03ff03ff03
  | 0, 9 => 0xfffcfffc00000000000033330000fffffffffff000000000fffffcfc00000000c0c0c0c0c0c0c0c0ff00fc00ff00fc00003f003f003f003fbbbbaaaabbbbaaaa
  | 0, 10 => 0xcccc0000cccc0000fafaeaeafafaaaaaf0f0f0f0fcfcfcfc00000000f0f0f0f0ffffffcc00000000ffff0000fff00000ffff0000ffff0303f0f0f0c0f0f0f0c0
  | 0, 11 => 0xfcfccccc00000000fffcccccfff00000ffff000fffff000fffff0f0fffff0000ffffffff0000ffffffffffff0f0f00000000fff00000fff0000000000000ffff
  | 0, 12 => 0xff00ff00fc00fc00ffccf0c0ffccf0c0f3f3f3f3f3f3f3f3cfcfcfcfcfcfcfcfffff0f0fffff0f0f0f0f0f0f0f0f0000fffffffff0f0f0f0f0f0f0f0f000f000
  | 0, 13 => 0xffccffccffccffccccc0ccc0ccc0ccc0eaeaaaaaeaeaaaaaffff3333ffff333333330000333300000000333300003333ffffffff333333333333333333003300
  | 0, 14 => 0xfcfc0000fcfc00000000fffffff000000f0f00000f0fffff0000fcfc000000000000fcfcfcfcfff0fff0ff00ff000c0c0c0c0c0c0c0cffff0000ff000000
  | 0, 15 => 0x3030303030303030f0f0f0f0f0f0f0000000000ffffccccffcc0000ffcc0000fcfcccccfcfcccccffbbaaaaffbbaaaaf0f0f0c0f0f0f00000ff00ff00fc00fc
  | 1, 0 => 0xffff0000ffffcccc00000000ffff0000ffffffffffc00000f0f0f0f0f0f0f000fffffffffffff0f000000000ffffffcc0f0f0f3f0f0f0f3f00fc00fc00fc00fc
  | 1, 1 => 0xffff0000ffcc0000ff00ff00ff03ff03fafaaaaafafaaaaafffff0f0fffff0f0ffff0f0f0f0f0f0fffffffff000f000fffffffff0f0f0f0f3030303030303030
  | 1, 2 => 0xffc00000ffc000000f0f0f0f0f0c0f0cccccccccffffcccc00000000cccccccccc0ccc0ccc0ccc0cffffffff00030003fff0fff0fff0fff0ffffc0c0ffff0000
  | 1, 3 => 0xffffffffffc0ffc0ffc0ffc000000000000000003333fffffffc0000fffc00000000000033333333ffffffff00000303000f000fffffffffffffffc0ffffffc0
  | 1, 4 => 0xfffff000fffff0f0f0f0f00000000ffffffffffccffcc3333333300000000ffffffffffffcccc00000000fff0fff0ffccffccffcc0000fe00ee00fe00ee00
  | 1, 5 => 0xf0f0f000f0f0f0000033003300330033ffffccccff00cc0000ff00fc00ff00fcfffffffffcfcfcfcf0f0f0f0f0c0f00000000000f0f0ffffaaabaaabaaabaaab
  | 1, 6 => 0xfffffcfcfffffcfcffffffc000000000f0f0f0c0f0c0f0c0aaaaaaaaababababffffffffc0c00000ff00ff03ff00ff030f0f00000f0f00000f0f0000ffffffff
  | 1, 7 => 0x3f003f003f003f000f0fffff0000fffff0f0fcfcf0f0fcfc0000f0f00000f0f0ffffc0c0ffffc0c0eaeaeaeaaaaaaaaaffffffffff0f0000ffffffffff00ff00
  | 1, 8 => 0xffff0003ffff0003ffffffff03033333ffff0000ffff0033cccc0000ffffffff3f3f3f3f3f3f3f3ffff0ff00fff0ff0000000000fffcfffc0303ffff0303ffff
  | 1, 9 => 0xffffffff00000033ccccffff0000ffffffc8ff88ffc8ff880000333333333333ff00ff00ff00ff0f03030303fffffffffff0ccc0fff000000505555505055555
  | 1, 10 => 0xf0f0f0f0f0f0f0ffffff0000ffc00000ccccfcfcccccfcfc0000cccc0000cccc00000000fcfcccccccccccccc0c0c0c0babaaaaababaaaaaf0f0f0f0f0f0f0c0
  | 1, 11 => 0xf0f0f0f0f3f0f3f4444555544445555fffffffffafaaaaafafaaaaa00000000aabbaabbaabbaabbaaaaababaaaaababfefeeeee000000000000000000ff00ff
  | 1, 12 => 0xffff0f0f00000000fffff0f0fffff00000000000fffffcfcfffffffff0f00000ffffcfcfffff0000fefeeeeefefeeeeec8c88888c8c88888fffffffffcfcf0f0
  | 1, 13 => 0xffffffffffcc0000aaaaaabbaaaaaabbffffff00f0f0f000fcfcfcccfcfcfcccaaaaaaaaaabbaabbffffc0c0c0c0c0c0fcfcccccf0f00000ffccffccf0c0f0c0
  | 1, 14 => 0xffffffffcfcf0000ff00ffc0ff00ffc0ffc0ffc0ff00ff00aabaaabaaabaaabaf0f0e0e0f0f0e0e0ff00ff00ffc0ffc0f0f0f000f000f0000000ffff0000fff0
  | 1, 15 => 0xffffff00000000000000ffff0000ffccffff00000f0f0000f0f0f0f3f0f0f0f3ffffcfcf00000000fffcfff0cccc0000fffff0f0ff00f000ffc0ff00ffc0ff00
  | 2, 0 => 0xf0f0fcfc00000000aaaaaaaafafaaaaafffffffff0c0f0c0fcfcf0f0cccc0000fffffcfcfffff0f000ff00ff00ff00f0fff0fff0ccc00000fbfbaaaafbfbaaaa
  | 2, 1 => 0xffeaaaaaffeaaaaaf0f0f0f0f0f0a0a0f0c0f000f0c0f0000f0f0f0f0f0f0fffffffffff00003030fff0ffc0ffc0ffc00f3f0f3f0f3f0f3ffcfcfcfccccccccc
  | 2, 2 => 0xffccffcc00000000f0f0f0f0f0f3f0f3ffffffffc8c88888ffff0000ffff000ff0c0f0c0f000f000000f000f000f000ffff0fff0fff00000f0f00000fcfc0000
  | 2, 3 => 0xfffff0c0fffff0c00000fffc0000fffcffffffff0000000ffffffffff0f0f0000f0f0f0c0f0f0f0c0000ffff0000fcfc0000f0f00000ffffccccccccfcfcfcfc
  | 2, 4 => 0xfcfcfcf0fcfcfcf0fffffff0fffffff0ffff0c0cffff0c0c0f0f0c0c0f0f0c0cffff333300000000ffffccccffffc0c0ffffcfcfffffcfcffac8aa88fac8aa88
  | 2, 5 => 0x3333333333330000ffff0000ffff3333ffffff00ffffff000000303000003030fcfcfcfcfc00fc00ffffccc0ffffccc0ffffffccffffffccccccccccccffccff
  | 2, 6 => 0x3330333033303330ffccffc0ffccffc00f0c0f0c0f0c0f0cfcfcfcfcf0f0f0f0fffcfffcfffcfffcfffcfff0fffcfff0ffffffffc0c0c0c0f030f030f030f030
  | 2, 7 => 0xffff0fff0fff0fff0fff30ff30ff30ff30cfcf0f0fcfcf0f0ffffffffffff0fff00000ffff0000ff003333303033333030ff33ff33ff33ff33
  | 2, 8 => 0xff000000fff0f0f0f030303030c0c0c0c000000000fffff0f0ccccc0c03333333330303030ffff3030ffff3030ffffff0fffffff0ffffffffffffcfffc
  | 2, 9 => 0xffffffff30303030ffffffff0c0c0c0c000000000000f0f0ff33ff3300000000ccccffffccccccccffff0000ffff0f0ffffffffffcfcccccfffff0f0ffff0000
  | 2, 10 => 0xffffffff0000cccc0000ffff0000f0f0fffffffffffffff0000000000f0fffffffffffccffffff00ff00ff00ffffff00cccccc00cccccc00f0f03030f0f03030
  | 2, 11 => 0xff00ffccff00ffccff00ff00fff0fff0ffffffff33330000ffffffffffccff00fff0fff0ccc0ccc00f0f0f000f0f0f00000f000f00ff00ffff00ff33ff00ff33
  | 2, 12 => 0xcccc0000000000000000000033330000ffff000000000f0f0f0f0f000f00000000f0000000f00f0f0fff0f0f0fffff0fff0f00000000fcfcf0f0fcfcf0f0
  | 2, 13 => 0xcfcfcfcfccccccccff330000ff330000ccccccccccccffff00000000000f000f0003000300030003ff0cff0cff0cff0cffff0000fffff0f0ffffffffcfcfcfcf
  | 2, 14 => 0xcfcfcfcf0f0f0f0ffffff0f0f0f0f0f0f0f3f0f3f0f3f0f3fcfcfcfcfcf0fcf0f0f0f0f0fffff0f0ffff3333ffff0000ffffffffcccccc000000000000330033
  | 2, 15 => 0xf0f0f0f0f0f0c0c0f0f0f0fff0f0f0fffffffcfcffffccccffffffccffccffccffffffff0000f0f0f3f3f3f3f0f0f0f0ff0f0000ff0f00000000003300000033
  | 3, 0 => 0xff00ff00ff33ff33cccccccccfcfcfcfc0c00000c0c00000ff00ffffff00ff00cccccccc0c0c0c0cffcfffcfffcfffcf0f0f0f0f0c0c0c0c0000c0c00000c0c0
  | 3, 1 => 0xffffffffccc0ccc0fcfcfc00fcfcfc00ff00ff00ffccffcc0000ffff0000cccc00000000030303030000ffcc0000ffcc00003f3f00003f3fffffff00ff00ff00
  | 3, 2 => 0xfffaffaafffaffaacfcfcfcf0000000000000000ffccffccf0f0f0f0f0f0ffffffffffffffff0f0f003300ff003300fffffcffccfffcffcc3333330033333300
  | 3, 3 => 0xf000f0ffffffffff0fff0f00000000fffff0f0ffff0033ffff0033cccccfcfcccccfcfffffccccf0f0c0c0ffccff00ffccff00fffffffffff0ff00
  | 3, 4 => 0xffffccccffffcc00000000ff00ff00ffffffffffffffff00fcfcfcfcfcfccccc03030f0f03030f0ffff0fff0ffc0ffc0ff00fff0ff00fff000000000ffffff00
  | 3, 5 => 0xffccffccff00ff00ff0fff00ff0fff000303030333333333fffffffff0f0c0c000000f0f0f0f0f0fffffffffccccc0c00000000f0000000fcccccccccc00cc00
  | 3, 6 => 0xffccffccffccff00ff00ff00ff0fff0ffcfcfcfcfcfcf0f0000f00ff000f00fffffcfffcfff0fff0cccc0c0ccccc0c0c00000000c0c0c0c0000000003f3f3f3f
  | 3, 7 => 0xf0f0033003300ff00fffffffff0fff0fff0cfcfcccccfcfccccffffffffffffffccfffff0f0ffffc0c000000000303030300000f0f000000000
  | 3, 8 => 0xf3f3f3f300000000303000003030000003033333030333330f0f3f3f0f0f3f3f00000000f0f00000f0f0f0f0f0fff0fffffffffcfffffffcf3f3f0f0f3f3f0f0
  | 3, 9 => 0xffffffff000000ffffccffccffc0ffc0ffff000033330000fffffff0ffffff00fff0ccc0fff0ccc000300030003000300f0f0f0f3f3f3f3ff0f0f0f0f3f3f3f3
  | 3, 10 => 0xf0f0f0f0f0fffff00000f0f0000fffff0f0f3f3f0f0f3f3ff00ff00ff00fffff0f0fffff0f0f0f0030303030f0f0f0fffffffff00330033ccccccffccccccff
  | 3, 11 => 0xfffffffffffffcfc0000030300000303fffcfffcffccffccff00ff0fff00ff0fff33ff00ff33ff00cfcf0000cfcf0000ffffffffffffc0c0fff0fff0fff0ff00
  | 3, 12 => 0xffff0000ffff00fff3f30000f3f30000ff33ff33ff00ff00ffffff00cccccc00fff0ffc0fff0ffc0ffffffff00000f0fcccfcccfcccfcccfff0fff0fff00ff00
  | 3, 13 => 0xf0f0f0f0fff0ffffffffcfcfcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x18803e0f002878061d0e00141417078001ca0a0106c000c50d00832050028080a180002d40417078002ca15010142800509848220f0028400a0f000394140d0100400a0a01000180b50500c040100282404050400140e020301400a040180802005
  | 5, 0, 1 => 0x1804c5e0f0028b8041c16801458021583c00a0a010500027505008360100287854020283d406050c0001ca03148a01e0050500c000c07282804010002d406020c0004ea030100018165130083825002890040507801414231103c00a21098441e005
  | 5, 0, 2 => 0x500c640100280c620f00039458020e0e000a2c010dc0a0050500c3a010028d8043502801414031a00400a1e01014280050180852000628280a140003941403008001ca03010c4003350500c64000628080a140005940602008002ca021883c000b5
  | 5, 0, 3 => 0x40040f0009d4141b1403c00a0a0105c003350500c80010028fc26120780147c020285000a3d1e0ec1e0050500c000c1d28280602008e5406021480400a100101400335
  | 6, 0, 0 => 0x2600836050780185c03010ac1e0060506c640f0009d85c3001070960060500c80001989d8140325014003360500c0a0f00125806020283c901661711c040507801814020e0448c006050340a0f0003985c02028b41e006018481e000711580e440101486006010141e000590988203010141e006
  | 6, 0, 1 => 0x180081e00139618140725014ae0060a80c0a0f000398142c011580a0f601808aa0f0015181403190141e3962980c0450078018a4020283c001660514404050780183c03011401e006018080a00199098064f01014003361b0080a0f0013989a3c010141e00601874384b00059806320280066166
  | 6, 0, 2 => 0x160080a60078018000a0180802005010a4360f0009d814032507096006050080a17078018141b1903c9600601808be05000cd814030283c900e60517804050780181403010ac1e006051740405078018145c0103c002762d8080a0f001398b403078004e0e62600c040f0009d8040507800b2166
  | 6, 0, 3 => 0x3480c0405001a180602148141e3960193c041c2580182a0202800660b61b00cce052180181466010441e006148141e000702d80a00198381616601870644b000598140301194c8006050b00a0019839814630103c006260184c0a0f000598000a0101428005038080a57001098c20701048ae006
  | 6, 0, 4 => 0x18a40a00198398041107800ea1660200c04001989d88e03010141e006051d00405000cd80605078001c7360500ce43b07801814020d8ec1e0060500c0464001c585c700103c00276050fc2605078018143c37814dc0060500c046d0789d8d80202800d61661301c041c028018140202850006a6
  | 6, 0, 5 => 0x50083605000cd8a67c010141e006010141e00059f583c7c010141e00605008f60504001814033d0080a3360512836050780181403011e41e0061e0081e00138598061d078004e166051b00a0035839814030283c00786309d00412078018040507800ee16605008381b37001806020283c00766
  | 6, 0, 6 => 0x50141e004002d814030e92c007f60500c940f0009d81405078001c776170680a0f000398061c1492c000e60500c8005078e58c2020d8481e006278083605078018147401070960061e8f0de0507801814030103c007e6050441e00071d58b463010141e0060d8c80a0f0005980640148141e006
  | 6, 0, 7 => 0x200c640507801912030103c0062605008ca004402d90e020283c008664280c3a050780181403012101e0060187438290780180602078004e4260193c040f0009d8142c118141e006018080a00199f580632078004e1660500c3828078019063f010481e006018080a0f00209814030103c00816
  | 6, 0, 8 => 0x51700a0f00039898030283c000e6180141e000716181403470141e006050b01e00138398140301234662760500c380f00125814031912c007f6038080a57001f585c36011ec0a00601808be0f0009d91811078001c1661300c040f0009d85c8b010141e0060500c0a0019a019145d010141e006
  | 6, 0, 9 => 0x200c0405078e5806021492c007f60500c3a5007801814030e12c008060500c04050003186c03010ac860060519c0a0f0002d806911e8ec1e00605240040f0009d9125c0103c002761b23c0405218018521b0283c000e60503404001989d8543d1e0080a0f61e8080a001982d81e001383816166
  | 6, 0, 10 => 0x500c04481989d8148c098441e00601808386e000598040507801320b6052612e0507801814030103c00966018080a950025181403029b41e0e61318c040f0009d814030112c727f6018a41e0013839806001989c1c1660500c3a8d0283d814030119126006051d0040f0009d92403010141e006
  | 6, 0, 11 => 0x500c648d0283d8140301234c00f6050b0048d0283d85c1e01014003360500c0401001fd9383d010141e006160080a0f0026d8064a0283c001663080cce120780181403190bc1e0063080c041f0780186c2c0103c002762e8f404050780193403010141e006380080a0f04001814033381400336
  | 6, 0, 12 => 0x500c804b001fd80602078004e7d60506c0a0f0020180602030141e006171100405000cd8140d190141e0060200c80050780181403011580a0f60180838382180193e034f0141e0061b23004112180181403010141e396018080a0019a65806021b81486006050080a08001a98060202800669d6
  | 6, 0, 13 => 0x500c1e0013a018060214a340a0f6448081e005302d80602468146616601014860005a6d94a2c010141e0060500c6425078018060202860009b6348080a005202d9464401014860061b00886001382d804050780016a261828404050780184c03100141e0060500d408d0283d814033387096006
  | 6, 0, 14 => 0x50340405078e58140507800920b61e8081e001382d81413028441e0060500c040507aa1814911d83c000b6450f0040507801806020280066a261e8080a0f0029d8a6020283c000b60680852050780181474338141e006018141e000710981403190e01e006460f404110780180003010c41e005
  | 6, 0, 15 => 0xf00c0405000cd8c20209000660b605148046007801852320283c000b62623004110780183c03250141e006050a87802028cd8e8020283c001660500d1a051983984c03012a81e0064480c040019a9980602078004ea960500c8005078018065f0283c000e61300c0a0f0003980e020284810006
  | 6, 1, 0 => 0x500c0a6e002b9806320283c007360500c38282580185cad010141e00605270043b07801814030283c00ac61b0f004052180195603010a49600605008560f0002d8140302800664960500c046e001fd806020292066166018f404001989d81403488ec003362980c0405000cd814670d8141e006
  | 6, 1, 1 => 0x500c041c0003183c0301070960060517004001989d814022b8004e6a60523c0405000cd8140d200141e006160080a38078018a60701014ae006051d00a0f00039814630100066b16018081e0013ac18061d0e0a4960060500cce0f0009d8062919014003360500ce4af07801808030112c007f6
  | 6, 1, 2 => 0x5008c8003882d8149c01014003361b0b00a0f00039966030103c002761b00c64052180180602078004e9960500c384b0012581403590141e006418082411078018063d0e8141e006018081e0013a759122c010141e0060500c0a481983981403010ac00336051740405000cd85c1e0103c00276
  | 6, 1, 3 => 0x52ec061d0e0018140202ae81e0b6018141e0040059972030103c002765c0080a0f00139814b701094ae0060200c040507801814320283c00776038080a0f002758061c148c89600627a7004050780185c440103c002765b00c3a050780184c020283c006a60500c04b50780181403010141eb46
  | 6, 1, 4 => 0x18081e0013a8985c30010006627601808ca00440598149c01070960061b01486000702d8148c250441e0060500c3a7b02801806020283c00c16050080a0019b0180605078001c7d6018091a0f1385981405078017e0b6050081e005f09d8b4030101400336050097a0f002f1814030112c007f6
  | 6, 1, 5 => 0x18a87a020283d8060202b100033605008384b003018140d0112c007f60500838006182d81403611801e006050a878020789d85c30012101e00602034040507801814034683c4e0e62600c640507801814020280066a7601808860013a6d83c020d8141e0063480c04005209d804290283c00776
  | 6, 1, 6 => 0x50740a0f0002d806291903c0027601014ae003505981403011401e0060500c040519b21814c7010141e0066300c04050780185c300e8141e0060199c0a0f00059814c5010141e0060500c1e00139258140332801100e605009080f0002d81470012101e0062980c040f0009d8521b190141e006
  | 6, 1, 7 => 0x5014ae00071a98149c0103c0027617068041c0280185c30190141e006170080a0f0033184c0301000662760500c0405008018140d010141e0060500d960507801814030121000336050082e0f001d58148f0103c00276050f0041c370018040507801940b65c0b00405000cd814c9010141e006
  | 6, 1, 8 => 0x2d00c040f0009d806021883c004565980c0a0f0003982a03010141e0060501c061d0e00199e03010141e006308f004120780189e3c010141e0063080c3a12078018140202b3800336018141e000727585c1e0283c000e6018080a0019b29806291903c960060500d9a8d0283d814070102000276
  | 6, 1, 9 => 0x5580c04126900183c020295c006a60500c04ba0789d8068d0283c1c16601808384b003298143c010709600601808523b078018140319014003361b0080a080002d87a3c010701e0060500c0405688cd90621010441e0060500c04d00780181402078004ec06018f4de053700185c440283c000e6
  | 6, 1, 10 => 0x170c00a00198398140719014ae006161c0040507801814020e094ae00601a44760f000598140202b5400d46018080a0f0034d80e47010141e006050081e0013a9d814020283c720b60500c1e005f89d814020283c005960d0080a0f00161806020e0a4dc006150f00405078598c203190481e006
  | 6, 1, 11 => 0x4480c1e00530398060214814003360181486000726d814020e06c00c36018080a0f001cd8b4630103c002760500c04d7078018060207b10002763480c0a00520398064a148141e0061300c640507801814020d80066276053583a05078018060507800921661b00c86001383991403010141e006
  | 6, 1, 12 => 0x500c040507b69806021583c001662e8080a0f0005981403098bc1e006018080a0f0c00191e020283c00166308481e000702d89a020283c000b60500c04051c8cd8041c25800161660500c040f13b2181403150080a336318081e0058859806026ca340a0f6051f0045007801858020283c00d86
  | 6, 1, 13 => 0x507096000702d814020283c007760518c1e005883989a0301014003361722c040f0009d80e020282000166051d06405078018041b0283c00ca64e0080a0f00059814400283c000b66e80c04dc0283d814020283db60b60507436050780180e0214814ae0065c0b0040f0009d80010010141e005
  | 6, 1, 14 => 0x1b00c048d0290d81403200140033605074380f0002d84c0302800660e6051bc0a6e0002d84c070103c00276050099c0f0009d80602078004eca6051701e00138399461e01014ae0060500c040f0037d814030e83c002760500c04056f0cd83c0202800660b60500c041c258e58c20309000660e6
  | 6, 1, 15 => 0x18f4048d0283d814030e9901e0062d00c0a0f00039814e30103c00276010141e005385980605078017e1660500c640f0009d8142c0103c002760500c041c0080181403013880ae167000c041f078018e0020283c005863a0085205078018140702820000e601808c80038859804050780180166
  | 6, 2, 0 => 0x500896003f82d85ce70103c00276018080a0f6405980e1e0101410006020080a0f0002d85c30078004e0e605398041107801814020d8141e3961b00c04080009d8000a0105c1e005018080a0f003959c803011801e0060106c0a00198598140320070960060500cc800388398140507801800e6
  | 6, 2, 1 => 0x1070364b000598060507b10000e60500c040507bad8148c010881e0060506c0a00198398148f010ac1e006173a8040507801814030103c722760500c54020789d806020e001861661b00c04e902801806e8010481e00601808520f0009d87a3c0101400336518c00405040018060202820009b6
  | 6, 2, 2 => 0x2680c040f0009d8061d0283c001660500c3aaf0780180602028c41e0060500c0a0f64039806f20283c001660500d22f107801806290283c00806050080a0f003c180e022b8004e1667780c0405000cd81403010141eee67680c0412078018080301014003360500c04ec25801806024203c00166
  | 6, 2, 3 => 0x500c800f0009d814030103db62761300c1e00138398080301070960060501cae0013839814f50283c000b61e8080a0f001658141c0d92c000e60f0081e001382d86c2c010700a006290f404050780181403010141ef460500c048d7983d878020283c0099605100360507801814030e001860e6
  | 6, 2, 4 => 0x7d80c040f0009d80412078001645601be80405078018140202800664e6053e404110780184c070283c000e6050159c0f0003983c0301000662760500df00f0009d814020283c28006018141e00650399ee030103c002760500c040f008018141d0e06c1e00605008a00f0002d814f60283c000b6
  | 6, 2, 5 => 0x18082400199158c203010c41e0063080c048d0903d8142c0283c000e67f80c04840780180e1e0115c00276050740a001982d814020283c00fe60106c1e0013859814030114000336173f4040f0009d81403013f01e0061e0080a0f0028980667148141e006418c0042f0780181403379b800276
  | 6, 2, 6 => 0x5008364b001fd814bb012340a0f61e8f0040f0009d8140701140ae006448b0040f0009d808020d8141e00605244783b0780180701010141e006050340405000cd81403014000a336018080a0f1c8598140301001867f60a8080a0f0002d83c3c010141e0060f00c3a05078018062a010141e166
  | 6, 2, 7 => 0x1318c0405078019de030103c002760500c041c4692d8141d0e12c000b60200c040f0009d8000a01808000c5170680405040018143202800660b60540c042207801814030283c010260506c1e001383986c0302820000e60184c0a1207801806020e049a40060500c9425078019125c010141e006
  | 6, 2, 8 => 0x3814ae000705985c07014200a006450080a0f0002d805070283c000b6018080a0f830598140d0107096006170c0260507801814030e8ac1e0062d00c04001989d83c03190141e0068280c041207801814030283c720e61610404050780181407014100a0060a80c0405000cd89a03012bc1e006
  | 6, 2, 9 => 0x50080a00199658061c258001c1662d8b004050780181403010dc9600605070644b0002d814520101400336010a40a001982d81403850141e006130080a25078018040507800167360504c0a0f0002d85844010141e0060a81c04052b801806400283c00166018080a0f6d859814034883c01096
  | 6, 2, 10 => 0x500dea0f0009d8140348c341e006050081e00139398060202800667360500c2605000cd8061d0e03c001661b00c04050c0018066f029b800166018080a0f001f59140301014003360f0141e000702d814030103c010c6080080a0f001618c252010481e0068580c04050780181403002fc66276
  | 6, 2, 11 => 0x1808384b001cd93802148141e0061611c0405078018140208800667560f0080a0f00161814320283c00c06050086a05078018141d078004e0b60500e1e1d0283d83c0302800660e60500c0a0f002018041c1492c000b60500c048d8703d8148c0e8441e0063080c261207801814b7010448c006
  | 6, 2, 12 => 0x50b00479078018060225800fe16601016200f000598143c01000662760500c3a001989d888020283c005860501c04050a001800030101430005170400405078018148c190441e006050080a00199dd80e1e0295c000e6170680405000cd83605078001c16605034040f0009d8063d01070dc006
  | 6, 2, 13 => 0x1808560f21801a2a03012340a0f60500c0401258018141d0e06c960060500c047b1d80191e020283c86006010a40a0f003018141b19014003360a80c040f0009d81514010141e0060500d23130780181403610ec1e006260080a0f0002d81432078004e0b60500c760f0044986111010141e006
  | 6, 2, 14 => 0x2600c0405000cd8143c0e8141e0060500c64001989d8600202800665860500c96003f8398142c01000662761080c26050780180e3d01014ae0062600c94050780191802148441e00605008384b001dd808030283c000e60500c0516078019180208800661660500c041c16801814030103c90276
  | 6, 2, 15 => 0x5230220019839814030e83c007f605070363225801804290d81400336050081e00139658041b0283c007361b1d00405218018063d010709600618008320507801814520103c002760500c38320030d80429078004e0b617008c01107801804001989c16166051700405000cd806028401410006
  | 6, 3, 0 => 0x18c80a0f0032986c020d814860062600c041c25801814020283c011a60500066270702d80602148006627601808a00f00059814030e9801e00601c5c042b0780180602078004e7360500c260f0009d89a8c010441e006050081e0013c658060202c600094647c5c0405078018980701014ae006
  | 6, 3, 1 => 0x500cce380780181a020283c001660523004170780186c02028441000601070521b2580181405078001c4e68e00c041207801814020e1b8000b60500c040f0046d83c03078004e0e60500c04aa078018146c01000d6276171c00405000cd81403010e4662760180838290030d83a050780016166
  | 6, 3, 2 => 0x50081e00139dd85c1a0103c002760547c04110780182a020295c006a6050080a0f0047987802148141e0060187452050780187a020d8141e006050b0640507801878020280066166018740a0019859814b70106c960065580c0438218018144a0283c000b68e80c04050780181403140141e006
  | 6, 3, 3 => 0x9e020283c000b65c01c0405040018064f010ec1e006190141e000585981403014800a0f6
  | 7, 0, 0 => 0x50080a0f002f1a8e0a018080033139c5c000a018141e0024b02a460301014003370500c040f0009cfee00018f4040f0009d81522018080a0f0038001403488ec1e006050080a001982cd4e83018080a1207801c1403010711a0507b8b804050883c00167050141e000702da8e0a0380c3a0507801c1521018080a0f003800c2020903c000b6
  | 7, 0, 1 => 0x500c05040283c00e0a9300c0405000cdc0602078004e0b0b382a4a030103c002775b93006020283c00eab0500c0405000cdcc20a0184c0a0f003a8c06020283c001670f00c040507800d4e8c01014220f00059c140d010700a0f003828c6020283cae00705244041c0d83c00e0a1600c040f0009dc1403012340a0f64382806020283c01247
  | 7, 0, 2 => 0x5c0280e020295c00eab3080c041207801c15293e0080a0f003800c203010480033600028041c2580016c0a018c80a0f0009dc1403012340a1207b80014630103c00b160500c0460078004ee0a160080a0f0009dc140301016500f003828041b0283c86007050f004050792c00e00018a4640507801814030149c0a0f0038280640010141e007
  | 7, 0, 3 => 0x500c04050780258e69018c0040507801c1403014ac0a0f00380d22020283c00a270501c06320283c00e83170c0040507801c5c0a028441e0007382806020e0941e0070501c58020283c00e020283c002705859d7026018080a0f00380c04290d8141e007050f00405078002ce0a018740a0f00059c152a018080a0f00380c040f0009c2c867
  | 7, 0, 4 => 0x54b806020283c00eb80500c041c25801c14030103c96003fb80c0a0f2b8001c1670002806021583c00c0a018080b1807801c5c03014200a0f003800145d010141e006018700a0f000382ce0a9680ce40507801c0e020283c000b0b382806023283c007f700028b802078004ec0a01014220f04001c1403010dc0a0f00382838320283c000b7
  | 7, 0, 5 => 0x500c3a020e03c00e0a010141e460002dc148c028441e00073829220202800660b70500c04059800066e83050080a0f0002dc0e020283c00164338291803250141e0070500c0405000ce5ee001300c0405000cd814030103c002722b82804051283cae00730a2406020283c00e0a01808383807801c6c030101470430038d8148c010441e007
  | 7, 0, 6 => 0x18080a001989c2ce1e01a44040507801d460a220080a0f00382806320283c960070500c04600792c00e2e052ec040507801c6c0a0103c002705baac14030107096007054cc041b0283c00e0a01cc8040507801c1403078004e0e05b8001407010141000698828061d0283c00e0a1524478020283dc1403488080033443a8c14030283c000e7
  | 7, 0, 7 => 0x500c040f0009d78e36019bc040521801c0e030101400330b3828061d4f0141e0070500c38320280066e0a018c80a0f00059c148c010441e0019b8280630078004e0e7050080a0f0002d36e0a018080a0f004d5c06911e8081e0013b8280a0f0009c1c0b7010141e4b0002c2ce614600c041207801c0602148141e0013b8280691014d01e007
  | 7, 0, 8 => 0x1b0280602000cc4ee833080c041207801c14030101400339bb80014030119000716050081e001989c16e830500c0405000cdc1403998081e0013b8b806020283c00d871702806020e12c00e0a018081e006189dc14039b0080a0f0038280602000ccd62770107052050780016e0a038141e000702dc14e7018081e0013b81c0602148141e007
  | 7, 0, 9 => 0x180852050792c00e0a018080a0019a6dc002e180081e0013b02806020283c013a70500c0a001989c1ce0301014960019859c14030101400339cb82807170103c002770523006020e12c00e2e1b0080a1107801c06023281400330b38296e020283c000b70500e7002000cc4eeab051d0040507801c14ea018080a0f00380c78020283c00167
  | 7, 0, 10 => 0x500c041c029b800e0a0283c000e05859c1403010141e00443cec06020283c001670500c0405000ccd0eb805008360507801c06020e0a40a0019ba9414020283c000b70501c0605000cc1ce0a3600c040f0009dc06020e0141e0039b828ba91010141e007172e00602078004ee0a0283c96000702dc14030103c00272c3a8c3c03010141e007
  | 7, 0, 11 => 0x55828041b0283c00e070f0080a0f0002dc000a0106c0a0019b0b97007010141e007000d80605218001cc0a01808003313ac5c1407010141e002c380c040507800fe1670500e7c020e03c00e0a5b80c940507801c14039e8080a0f00382878020283c01127050080ad50780016e0a4e244040507801c5c30010145e0f003828060202cf01e007
  | 7, 0, 12 => 0x5282806020280066e0aa200c040507801c1403378141e008938d806020e014860070500c0a4b000cc1ce0a019940a0019839c1403010140033a1b82a8403010141e007050080a2f0780016e36050f0040507801c6c0a018740a0f00382a82030103c00277a002806020283c00e0a018080a0f004fdc14b7018080a0019b9a414030103c00277
  | 7, 0, 13 => 0x5008380507800eee0a9300c040f0009dd70e4018080a0f0038297603010141e0070500c04051103c00eab0500c040f0009dc1463010141e0005b828060207801482770500c5205078001ce0a01b08de0507801c04050780016164a3828060202d18003370500c0a00198382ce0a010141f450002dc000a018080a0f64300c04053003c00167
  | 7, 0, 14 => 0x50b00605078001ce0a01ce00a0f002b9c148c48808220f0038280602028bc00337018080a0f000588af1c0500c040507801c1548010141e0005b801702c010141e0060500c0a0f001fc1ce070f00c0405000cdc143c010141e0019b828060202800674770002806020e00186c0a5b81c04052b801c0691010701e000b3828066f011ec0a007
  | 7, 0, 15 => 0x18080a001985928e0a01d300405000cdc0026018081e0013b0d8040507800161674188406020283c00e000501c04570009d80605078001c0b0b380c7a020283cae007018f4041c0283c00e360500c640507801c14b701808384b0038280405a583c000b70002806024203c00c0005008381b258018154a018080a0f003d241403010141e007
  | 7, 1, 0 => 0x552006020280066e03010141e005e059c1403010700a6400382804051c03c000b7052300602078004ee000500c3a0507801814039f0141e00893d3814030103c00277018141e00070590ce0a01bf4040f0009dc14910103c002705b828c60301014003370500c0405078029ae0a0e06c640507801c1402028941e0005b82922020283c00a77
  | 7, 1, 1 => 0x4482804050780016e07018081e0013859c1403010141e003eb8b8606f010141e007010141e001982c2ce0a01870640f0009dc140301016a00019b8280605078001c4574f828061d0283c00e03998080a0f00059c0026038080a0f00353c1403010141e007018080a0f0030c2ce0a0e8080a0f0002dc1403190141e0019b80c0405000ccd6167
  | 7, 1, 2 => 0x50080a0f0002cb2e020e0a4360507801c04050780016162a382806020283c015474480c040f218004ee0a018081e460009dc1553018080a0f00380ea4020283c001671b0280a0f0003816e0a01a4404001989dd060a018081e0013b8280e0301016a200701ce00405000cc2ce0a018080a25000cdc6c030101400330b393006020e0141e007
  | 7, 1, 3 => 0x500c0a0f0030c1cf570500c040507801c14030103c00274db8280605000ccd60e71b0b006020283c00e030103c960013859c14030e8080a0019b82806020283c01567050080a0f002b816e0a018141e00072f1eaa0a018080a0f00382a52020283c000b73600c0405078002ce2e0518c040f0009dc140301014700019b80c0405078002c587
  | 7, 1, 4 => 0x1b0280605000cc1ce0a018080a0f00565c1403ac0080a0f0038287a020283c000b73480c0405078002ce0301070520f0009dc148c318081e0013b8280e03078004e0e701808c80f0009c2ce0a0283c00330702dc14030e0c81e4b0038296e020d8141e0074482806020280066e0a038080a252b801c0602148141e0019b828040521800660b7
  | 7, 1, 5 => 0x54a406020280066e0a018141e0007161c000a0106c1e0013b184140701014ae00717028047b0283c00e00170c00a0f00039814030103c0027ad38006c0301014100060500d221d0283c00e0a968080a001982dc06020280066162a3828067c0101400337050097a050780016e0a0183c002753039c1487018080a0f003aac1403338141e007
  | 7, 1, 6 => 0x5580c0405078002cf5c1300c040507801c153e010141e0005b82a4c03012bc1e0079687806020283c00eb8018080a0f04001c140202800660b5e38296e030103c002770500eb6020283c00e0a0380c050802801cc20337808240f003828d8030283c000e70193cde020283c00e030103c002738859c1403010141e003ab9844c03010141e007
  | 7, 1, 7 => 0x500cc80f0009c1ce0a018f40405000cdc000a018080a0f1cb028060f0009c1c167528280602078004ee0a01a44040f001fdc6c0301014860005b80c88020283c860070500c3a020e12c00e610500c041c25801e4c03010141e000b38b860020e0141e0073480c04050900066f5d0500c0405000cdc14030792c002707394e5a03010141e007
  | 7, 1, 8 => 0x500c05600280066e0a16244040507801c0e1e018081e0013b8280602078004f4770500c05080292c00e0a010141e00059ddc155f010141e0005b82806910283c00ae7054a40e020295c00e03af0080a0f00059c5c02028481e0005b9a414030283c000e71300cde020283c00e0a01808383b07801c06020e0a41e4b0038280e6f01014ae007
  | 7, 1, 9 => 0x500c941c0283c00e0a018080a0f00589c063d010141e0005b9841474010141e007558280605078001ce0a01808243b07801c148c018095e0f003828060507801480e70500e7c020280066e91010141e0005859c1403010bc1e0013b828060f0009ce20e70500ec202078004ee0a360080a001982dc000701014ae000b3028066f0107096007
  | 7, 1, 10 => 0x7804050780016c0a018083805000cdcd20a01014003305b82806020283c009d70500c040507802c8e2e018080a12000cdc0061018481e000730ba6203010141e0070518c0602078004ee0a318080a0f001d5c0602078004e164a382806020283c016370501c06022803c00e0a018091a050789dc14030103e8a0013b80006020e12c00166
  | 7, 1, 11 => 0x55200602078004ee0a018080a0f005adc064f010700a0f003828076a0103c00277b480c0405078002ceb8050080a001982ded00a018080a0f003828040507800176770500c0411000cc4eee00500c040507801c140348cf80a0f0038d806020283c005870500c040507802cceb8018080a0f00251d70020283c000bb2b80c38320283c00167
  | 7, 1, 12 => 0x500c056f078004ee03010141e4600059c000a019000a0f00300d2202148141e0070002806020283db6c001300c0a0f0003981403b70080a0019b80d220202800661670500c0405b683c00e83018080a0f00059c000a03814ae0007302806023281400887018080a1207b4800e6101808240f2b801c1403010141e00b6398406020e0481e007
  | 7, 1, 13 => 0x28061c258001cc0a010141f510002dc141d0283c960005b8280e020e014ae0070500c0425078004ee0a7300c040507801ee20a018080a0f0038d80602078004e167172240602078004ef310500c040507801c15334e0080a0f003828062a488080a0f7051b0040507800d4e6105008360507801c1403010141e00b838280405000cd480b7
  | 7, 1, 14 => 0x500c04001989cfee0a01a84040507801c0e030283c000e0b3a0c143f010141e0070500c0438078004ee0a018091a0507859c148c010441e430038003c030101400336018080a0f0005936e03015cc0a0f00059c1572018080a0019b80c0a0f0009c1c167055200e020283c00e0a0d00c0405000cdc4c03010700a0f0038280602468141e4b7
  | 7, 1, 15 => 0x500c0a0f230001ce0a0103c86001382dc1403015d00a0f0038280e0202848ae007418280605078001ce030103c003313859c000a01874380f00300c04550283c001670500c3a050883c00e150380c040507801c000a019bc0a6e0030280672378141e0070500c3a02078004ee610500c040f0009dc5c0a01014003305b828de020d8141e007
  | 7, 2, 0 => 0x500c041c0912c00e0a019f0040f0009dc6c0a018080ad200382930030e8141e0075c02806021583c00e0a460080a001982dc00070f0080a570032dc06020283c001671b028060f0009c1ce0a010141ed20002dc00020d8141e000b31340691010141e0070500c04050780144e030103c002758859d700a478080a0f0038980602028481e007
  | 7, 2, 1 => 0x500c0577078004ee0a0103c002705af1c1474010700a0f003a303c03010141e0070500c040f0009d5cea5018080a0f00059c1402840141e0005b9a406300101400337055d806020280066e0a9480c040f0009dc1403015d40a0f003cec143c010141e0070500c0a0f0003936e030283c960007059c152d0103c002705b80c040f0009c2c547
  | 7, 2, 2 => 0x283605078001cd7b0500c040507801c1403078004eb1073828063d0103c002770500c057a0280066e0a01de4040f0009dc06020283c01470b38280632028441e0070500c1e001989c1ce2e050080a0f001a9c140301180220f0038285802028441e0070500c0443000cc4ee001e8f004050780181403010141e00bc380c38290283c000e7
  | 7, 2, 3 => 0x9d82806023003c00e0a018a4640507801c140301016fe0f0038280602b003c00277050080a3b0780016e0a0180a1005000cdc14020283c000b9d38280602bf0141e0070001006020283c00c0abe80c040507801c1403010140033b2b98406020903da4007055f006020283c00e0a9680c04001989dc14b7018141e0007380c04051783c00167
  | 7, 2, 4 => 0x53e406020283c00e0301014220019859c143c010141e43003ae0148c010441e0070500c640507800fee0a010141e0005e01c140301001863313b82a5a03012101e007050080a0f0022016e0a010141e0005b61c5c0a038080a080038b806020283c005470524478020e03c00e63018080a0f00059c1403489bc0a6e00380014030112c007f6
  | 7, 2, 5 => 0x2918020880066c360500c048d0283dc1403489bc380f00380c7a020283cdc0070500c0a2f078001ce260500c0405000cdc14020d814240f00382806020e03c002770500ce0020280066e0a018081f830009dc6c0301014860013b8b806020903c00277038780605078001ce0a01e08040f0009dc060214814220f0038280602078004f817
  | 7, 2, 6 => 0x1a44040f0009c2ce0a018080b8607801c0602028941e000b3a2406020283c00a67051b00602000cc4ee6101808240f0002dc14030103f0a0013b80c0405078002c7370500c0405000cd0ce0ac20080a0f0002dc152646008220f0039841403338141e0071b01c06020290c00e0a018080a3b000cdd700a0103c002705b82a5a030e8141e007
  | 7, 2, 7 => 0x54cc78020283c00e0a018080a0f00625c1588018080a0019b828073d0101400337052ec04050780016e0301014700f00059cc202028481e0005b8001402000cc4e0b60500f0e020283c00e0a3180c0a0f00039c14030101400334438b80e02028481e0075b87806020283c00e030283c000e0b251c14030101400336c3a447a3c010141e007
  | 7, 2, 8 => 0x348280602000cc4ee0a018c80a0f21801c1403010141e003138280602468141e33701e340405078002ce0a9080c040f0009dc140348814760f00382806020283c018c701808520507800fee030e8080a0f00059c1403010141e00c5b82834030103c002770500c04050780314e0a01814220019839c14039f008c80f003828061c0283c00807
  | 7, 2, 9 => 0x7200c04050903c00e07018f4040507801c1403010141e00c83e3c1403010141e0075c0280602000cc4ee0a018080a0f1c9fdc1542018080a0019ba2406020283c001670500c058e0283c00e00050080a0f0013993e0a018080a0f00380d223d378141e0070508404050780016e000f00c040f0009d8063d010141e0013b82a90030283c000e7
  | 7, 2, 10 => 0x500c05940283c00f930500c040507801c14030103c002792382b1003488141e0070500c0a25078001ce0a360080a1107801c6c030283c000e0b38b97002028441e0070500c04050780324e0a968b0040507801c1403010145a0f00382804050883c005870500c040507800d4e2e050081e001382dc1403c88080a0f00382806020e12c000b7
  | 7, 2, 11 => 0x9480c0405078002ce0a018741e4b0009dc145d018080a0f003ae01403012101e007051700602078004ee0a018c0041c25801c14bb018080a0019b82806020283c019570002806022803c00c61018080a12000cdc14020e014960005b828c6020283c00b170518c040f2b8004ef2d010141e0005859c14030100066a413b80cf8020283c00167
  | 7, 2, 12 => 0x500f32020280066e0a018080a2b07801c063d010141e4b003828b8020283c002770508406020280066f980500c040507801c1403cb8091a0507b8080a0f0002d78167528291e020283c00e0a460081e001382dc000a0e8141e0005b00c0405078015c16701a44041c1483c00e0a0180b2c0f0009dc1403028e01e00073828060207d4400277
  | 7, 2, 13 => 0x5c028061d0283c00e000503404050780185c0a01808003313ba2414030283c000e70000c0412078008ac4c0380c040507801c148c010441e460038280a0f218001c0b7055d80602078004ee0ace00c040507801c1407018080a0800380c0a0f000cc1c1670500c0405cd83c00ea50500c042b07801d060a46008220f00382b3403010141e007
  | 7, 2, 14 => 0x1702806024203c00e00050f00405000cd8148c01808003313b82806020283c019f700028061d0280066c0a01a47320507801c0602b00141e000b3828060207b48002774500c04050780224e0a018080a0f240cdc0605078001c162a3e781403010141e0079680c04290283c00e03010141e000b675e5a030101400330b398512030103c00277
  | 7, 2, 15 => 0x18080a600790c00f4f0500c0405000cdcc20a01014003305b828040507800175670002864050780016c0a018081e0013d95c1405078001c0b5e380c0405078002da0701cf80405078002ce1e018080a2507801c15261e0080a0f003829760301070960070500cce1c0283c00e2e0501c0405000cdc1403200141e003fb8080a0f0002c2c587
  | 7, 3, 0 => 0x500c04050f83c00e0a0180b480507801c1403010141e00d1b8b814030e8141e0070500c040532000e2e002d00c040f0009d81403011ec0a4b0038280405079b8000b70005406020283c00c0a01e88040507801eae0a010141e0005b82806028403c0027701ccc04290283c00e0a01e84040507801c14030103c00279ab828060521800660e7
  | 7, 3, 1 => 0x5182806020283c00e2e180080a0f0009dc1403b00141e000739b0060202800661670569c06020283c00e4d9680c040507801c1403488091a0507b85406020283c006a70500c3a050780092eb8010141e0005859c06020883c00270b3828de0202800660b70500c0405078034cee40500c0405000cdf4a2e180080a0f0038296e8c010441e007
  | 7, 3, 2 => 0x500c043b078004ee0a0180824af07801c6c020283c860005b878066f010141e00700028061d0e12c00cab0500c640507801c148c018740a0f003e9414020283c000b70002806320280066c0a5b80c040523001c4c0a018081e0013b800142c0101400336d2828e0020283c00e0a01808380f00449c14020283c000b3ab82806700103c00277
  | 7, 3, 3 => 0x1700c0a12078001ce0a010141fa80002dcd2030101400330b38b80672010141e00700028040507800b2c0a018081e004409dc1491378141e0005bca4a603010141e0070500c040f0009db0f290f00c040507801c14030106c0a0019b8280602078004e8670500d226f1d83c00e00010a40a0f0002d8a603378080a0f0038000405000cc16166
  | 7, 3, 4 => 0xd502806020283c00e2e010141e0005859c008a018080a0f0030280611078004e0e70524478020280066e0a01014220f23001d70030101400330b382b10030103c002771b028060202ea000e2e0500c640507801c0602028481e0800382806029e03c002774182804050883c00e260501c040507801c1403010141e00d4b8d806440101486007
  | 7, 3, 5 => 0x5580c04290283c00e0a4600c640507801c0003010a40a0019b18406020283c005470523058020283c00e0a479bc040507801c0003010141e0039b694140301014003379880c04050903c00e2e180080a0f25801c146c01814003307382806020283c01ab70500c0a0fc28001ce031e8080a0f00449c14030101400333ab8280405078014c0b7
  | 7, 3, 6 => 0x500c041c0d92c00e0a0d00c0a0f00039c0803010141e003fb8b86c0301014100070500cde021583c00e0a01a44de05000cdd18020283c000b0b3828060246b700a0f705008ca050780016eb81600c040507801c06020283ea2000b380c3a050792c001670501c064a0283c00fac0500c040507801c000a02800660e05b00014030e0c896006
  | 7, 3, 7 => 0x380c04050780084e610380c041207801c14030101400335338b80602028006616705270de020283c00e0a01014c80f0002dc14020e014003305b8003c030283c000e6170c004050782000e0a5d80c040f0009dc000a360080a0035b18406020903c00277348280605000cc1ce0a0380c0405000cdc14630103c002705b82806020e01400c37
  | 7, 3, 8 => 0x1300c0405078004ee0a01814003352039c063d010141e0019b87806020e0141e0070501c04052b8004ee0ad78080a0f0002dc14020283c100005b82807ae0103c002770500f3202078004ee030103c00270b115c1421018081e0013b82806020283c01ad7170280a0f0003816e0301016300f00059c140301015080f003828041c0d81496007
  | 7, 3, 9 => 0x28040507800eec00170680405078018000301070524b0030b814020283c00bc7050080a12000cc16e03010141e000b6c5c1491010141e002cba300602148141e0079882804050780016e8c018080a0019859c1403010141e00d83828040507800e20b71b02806020282000e03010141ed200059c000a010441e003ab028a491010141e007
  | 7, 3, 10 => 0x28061d078004ec360500c047b02801c1403010141e00da382807b3010141e0070522c06020283c00e6101808240f25801c140301014c80019b8b8140202800666b70526006020283c00e6105230041107801e4c4d018080a0f00382806020e12c002770500c040fd90004ee0a3180c04001989dc148c0283c000e05bcb40602078004e167
  | 7, 3, 11 => 0x500c1e430009c1ce0a018080a0f001fdc14030103c00276a382807af010140033730828040f0009c16e0a460080a0f002f1c14020283cae003538b8140302800660e7170280e02078004ee0a0180838640009dc5c0301014c00f00380c3829190141e007055d80605078001ce0a0380c041c25801c000a1e0081e0013b2280691010141e007
  | 7, 3, 12 => 0x720280602078004ee26018080a0f00059c1525018080a0f00389806020283c009d70500c047b0280066e03380080a0f00059c148c0181400330738280e020295c00167052dc06320283c00f310500c0405000cdc14030283da4000738280691015801e0070002836320283c00c89050081e001382dc148c37808220f0038280602da8141e007
  | 7, 3, 13 => 0x500c041c258002ce2e1b0080a0f0002dc1403840141e00073828040507800169470500d23af0283c00e0a010155e0f0002dc149c010700a0f003b804c03010141e007018080a3b078002ce030101400330b26dc146f0103c002705b9351803010141e007002300411078002cc0a160080a0f00139c14030283c000eb2b82807b6010141e007
  | 7, 3, 14 => 0x50080a0f0044816e0a0f0080a0f0002dc1403db8080a0f00382806020d83c00277448280602000cc4ee0716078040507801c1403012340a0f70b800040f0009c161665c00c040507800b0e0aa40080a1107801c6c03488080a4300380c04050780110167308280602000cc4ee000500c640f0009d80030010141e002c3000142c0103c00276
  | 7, 3, 15 => 0x5c00c040f0009c2ce0a019bc04001989dc4c0a018141e00073cc414030107096007056e806020283c00e0a0106c0a0f0009dd6e03010a40a0f003829fe020283c000b7bd82804050780016e0a018080a0f006e5c00021486c0a0f00300c047b2f8141e007050080a0f0002f70e0a018081e6e0009dc06050883c000e0b382806020283c00457
  | 7, 4, 0 => 0x500c0a0f002201ce36018081e430009dc5c30010141e0019be9414030103c002770500c0a0f000390ce0a018081e00139d5c5c36018080a0019b82a70020283c000b75c1a406020283c00e0005230220f00039814020e0141e00603829223c0103c002770500c04055780066e0a01014003305d95c140d010141e003fbeec1403010141e007
  | 7, 4, 1 => 0x18080a0f2180136e0a01a44de0f0009dc1503160080a0f003828060202800671270507806020280066e000503c00270702d8c20a1e0080a0f00398414030e8141e00705230041c0883c00e0a018fc0405000cdd4636018080a4300380006021483c002765d80c0405078002ce0a9f0081e001382dc00030100066270b302a3e03010141e007
  | 7, 4, 2 => 0x500c0405078037ce2e018081e0013859c6c0a018080a0019b82b7a03010141e0070380c040507800fae0a0106c0a0f25801c152d01808a00f003828041c078004e0b70500c041c0291800e0a0180b780f0009dc0799010141e000b3829fe0301014003370500d84020280066e61018fc041207801c1403012340a0f21b828060207ea000277
  | 7, 4, 3 => 0x50080a0019a2016e03010700a4b00059c14039f008003313b82806020283c005870500c05c20283c00e0a0387804052b801c15c1018080a0f0038280405078001654705008381b0280066e0a46008241107801c14020d8141e000b38280602e001400337018080a0f0021928e0a018080a0f006fdc1403220080a0019b828066f0e8141e007
  | 7, 4, 4 => 0x1b0280e020295c00e0a014d00a0f0002dc14020903c002705b9841403190141e0071701c0405078002ceab0500c040569001cc20a01808c00f00382806020792c00277000f00405078002cc8c018081e0013859c00030e8141e000b302806023283c002779d828a4020283c00e0a5d80c0a0f00039cc203028481e000738001403000cc4e0e6
  | 7, 4, 5 => 0x5008380f2580016e0a018080a0019ac5c000a01808386e00302806022b80066277050f478020283c00e0a01808c80f0009dc140301070003313b82842030283c000e7018080a0f003502ce03010141e000b70dd4a03010141e43003828040507800178c71b09806020283c00e61010141e0005859c14020283c000bc538280602078004f647
  | 7, 4, 6 => 0x7200c0405078002ce0a018080a0f00715c1403010141e00e2382807af0103c002770500c040f040004ee0a161bc040507801c14020283c000b353828060202800665471b02806020e12c00edd0500c048d0283dc1541018080a0f0038b81403078004e0e7b40280602078004ee0a01a467c0f0009dc06020283c00163eb98406020903c00337
  | 7, 4, 7 => 0x170080a120883c00e61018080a0019859c0003190141e000b302806023d83c00277170280e05078001ce0a0180a6805000cdd560a018080a0f0038291803078004e0e70500c0412000cc4ef310500c040f0009dc6c030101422430038101403010141e007378080a0f0002c2ce0a018081e00139c5c14030e0149600073a8c14030101410007
  | 7, 4, 8 => 0x500c05c70280066e0a018080a00199a9c5c30488080a0f003828075e010141e007018080a0f370002ce0a018080a0019e41c143c010700a0f003828061d0e0141e007018083605078002ce69018080a0f0026dc1403011901e4b0038280605078001cd47308280a0f0003816e0a018080a0019f19c1403013a40a0f0038280666010141e007
  | 7, 4, 9 => 0x500c04059803c00e0a018080a0f00125c1403010141e0097b80c7a02028441e007488f00405078002ce0a018080a0f00725c066f010a40a0f003b9014030283c000e7019bc0405000cc2cea501c5c040507801c1403017200a0f003ae01403012340a0f7051b004050880066e87018080a0f00059c06020e0141e006538d81474010141e007
  | 7, 4, 10 => 0x500c040f0009d28e0a018095e0f0009dc1402078004e0bb2b984140302800660e70500d22020e1b800e0a1e0080a1207801c1403011901e0038b828061d028481e007a702806020283c00e00050b00a0f000398000a018091a0519b02806910103c00887018f478020283c00fa5018080a0f00059c14ad018080a0f00380c040507800ea167
  | 7, 4, 11 => 0x1700c04050780136f3b018f4040507801c1403190141e5700380c04051c03c86007050b0041c0283c00e0a018080af107801c6c0a0106c0a0f00380c040507ea0001671701c3c020283c00e03489bc0a0f00059c14030d8141e0007382b42020283c000b7170d80602078004ee0a01014003305b51c0005078001c0b0b30280e020295c006a7
  | 7, 4, 12 => 0x500c0a0f00038eae0a7f80c040f0009dd1203010141e4300382806c20103c002774480c0405078008ae2e1b01c040507801c1403e58080a0f0038291803010bc1e0074182806020283c00e0a018080a0f00729c14030103c006b13b8283c030103c00277010700a0f0002c2ce0ab480c040507801c14031f8081e0013ba8c5c30010141e007
  | 7, 4, 13 => 0x500f9c020283c00e00018a40a0f0003981403012bc1e4b0038280632028481e0070500f9a020280066e0a01ce0040f0009dc000302800660e0b3028041b0283c003371b00c0a0f218001ce0a018080a4b001fdcc20348808240f00380c9e91010141e00717028c6020283c00e0ae600c040507801d460a010141e0005b82806020283c01377
  | 7, 4, 14 => 0x500cde020283db6ee41b00c040507801c06020e01400330b38280e9101014ae0074182806021783c00e369680c040521801cc6030103c00270b38b8140202844003370500e6602029b800e0a018080a64001fdc1403010141e004db828041c0d83c002775582806021c03c00e0a018080a0f004e5c0602328141e000b382806440103c00277
  | 7, 4, 15 => 0x500c040507b6d5ce0a018141e0053039c140301017a00f0038b80605078001c167e782806020283c00e0a01808aa0507801c06911e808380f0038b94a03010141e007050700a0f0003816e0a018080a0f001a1c0602148141e57003800140301014903361300d22020283c00e0301014ae0019859c148c318080a0f00380c04053203c00167
  | 7, 5, 0 => 0x500c040f0009ca8f31018080a0f00059c14b7018080a0f00380c040507800e21670523006021283c00e0a0180800331382dfa20a018080a0f003828069101070960070500c040507802b4e03010141e0800059c5c0a010144a0f003a8c140301014003370523004050880066e001b0b00405078019700a290080a0f00382806020e0141e397
  | 7, 5, 1 => 0x518c060f0009c1ce0a0180800334409dc4c03010143e0f00382805d30283c000b705014240f0003816e0a018080a0f00749c140318008003313b80c047b0283c00167051c804050780016e03010152a0f00059c140202800662705b828041c0d83c960074600c0a0f000382ce0a019940a0f00039d12030103c002753382806020283c01437
  | 7, 5, 2 => 0x500c04056a83c00e0a0180a680f0009dc3c03010141e0013b8541403010141e0070500c040f498004efa57f80c040507801d460a038080a5700382806e8010141e0070500c0405a303c00e0a01814ae0019839c1403029901e00073828061c02800660e70501c0405000cc16e0a038081e570009dc148c10808220f00382806020283c004e7
  | 7, 5, 3 => 0x53b406020283c00e0a018080a2f07801c14030283c0071073828061d0283c000b74480c040f0009c2ce530380c040507801c003601014860005b00e663d010141e0070500c0a0f040001ce5a0500c040f0009dc1403017540a0f0038280602078004e6270500c04111d83c00e00018080a0f001f58c2030103c00270b382807d4010141e007
  | 7, 5, 4 => 0x518c040f0009d62e0a018080a0f0075dc066f0103c00270b3828067b0283c000e70500c040507803acf930500c040f0009dc14020292c003305bae004050790c000b70500c3a051d83c00e0a011940a001982dc14030284800330738280602029401e0070500ce4020280066f310500c0a0f00039c14030103c002735380c0405078002ca27
  | 7, 5, 5 => 0x30828060f0009c1ce0301014240f00115c6c0a0199c0a0f0038001403012341e2760f00c04050792c00f3b050080a0f0002dc1402148141e0005bf641403010141e0070503406020283c00e2e0500c260507801c140202800660b0b382806300e8141e007018080aaf078002ce000500c0a0f0020181403200700a0f00382807d8010141e007
  | 7, 5, 6 => 0x500c78020280066e03010141e0035859c06020283c01120b3828040507800fe0b70500c0a0f2580092e0a8180c040507801c1402078004e0b6a38007a020283c000b61700c04051c03c00eab1b00c040521801c1403b50080a0f00382807db0101400337018fc0405078002ce0a9480c0405a8801c14910106c0a0f0038280602ed03c00277
  | 7, 5, 7 => 0x500c04051283c00f9e0500c040f0009dc1403010141e0039b8b91203010141e0070002806023280110c0a018c80a0f0002dd700301014860019b82858020283c000b701b080405078002ce8a0500c040507801c140301016a00f0039840602090441e007052dc06021283c00eef019bc040507801c148c0184c0a0f003a241403078004e0e7
  | 7, 5, 8 => 0x506806020e01400e0a01809d80507801c14bb018740a0f003808381b0283c001670500c60320283c00e2e1b00c0a0f00039e760a018080a0019b82807dc010141e007019100405078002ce0a018141e0007251c1403010a40a0019b82804053003c000b70500c04050780198e0a0283c000e05d95c14bb01014220f00380e70020283c00167
  | 7, 5, 9 => 0x500c040507803bce5a018080a0f0009de4c031e8080a0f003828063f0283c000e70500c044b0009ce2e0a018080a00199fdc00031e8080a0019b02922020e03c000b70000c1e00138382cc2e1b110040507801e766101808240f003a0c1403098141e0070500c04050780212e039f0081e0013859c1403ee8080a0f0038280602028e01e007
  | 7, 5, 10 => 0x18080a001982c2ce03010141e0058859c06020795c00270b380c041c078004e16705230041107800eae0a01808c800139c5eb80a018080a0f00382804050780016457ef82806020283c00e0a1600c0405000cdc5c0a010441e0013b82806020e044960071b23006020290c00e0a018141e0035839c141e018141e00073828078d010141e007
  | 7, 5, 11 => 0x500c041c1492c00e0a160080a2207801c000a01014ae00353028040f0009c16757050703605078001ce610500c042f07801d460a018081e0013b82918020883c002770500c040507800b2e0a019100a0f00039d700a01b080a0f00380c0405000cc2c8670500c3a1c0292c00e0a018080a60000cdc0602028481e002c380c04290283c000b7
  | 7, 5, 12 => 0x500c041c25800fee0a018080a0019915c14030ea5c0a0f003a30063d010141e007308280602468141ee00018080a0f002758140399808760f003828060202ddc1e0070200c041c0283c00e0a018080b0d07801c0e020283cae000b382807e00103c00277488f404050780016e0a01a44046407801c140348808380019b80c0405000cd10167
  | 7, 5, 13 => 0x1b0280405000cc16e0a019bc045007801c140302800660e05b8b860020283c005870500c0a0f002c41ce36010141e0005d95cc203010481e0022b828060f2b8004e0e71b00c04052180136e0a018701e0013839c14070103c002705b80c041c0792c001670501c06020291800e0a998080a0f0002dc14020283c00c305b9a40602028481e007
  | 7, 5, 14 => 0x545c04050780016e0a01c44040507801c1403378091a0507b82918020883c960070500c0a0f00038a8e0a9480c045007801c1402078004ea605b82807e3010141e007054e00405000cc16e0a018080a0f00675c06020283c006a0b3ae0d2030101400337f102806020283c00e0a018080be107801c1403012f40a0f00382806020e015a4007
  | 7, 5, 15 => 0x2623006020283c00e0a018080a0f00681c14070283cae0007382918020883c00167019c004050790c00e0a360080a0f0002dc06020283c0016cab8b970020283c000b70500c0405000cd78e0a01814003344039c14020283c000b2c38b97070010141e00730cb406020903c00e0a018c00a0019839c06911e8080a0019b828061c1901496007
  | 7, 6, 0 => 0x18080a0f21801b0e610500c043807801c1403010141e00c0b82878020283cdc0078282806020283c00e0a0380c04001989df4a0a01809080f0039840605078001c1670500fca020280066e0a01cd00a0f00039c14020792c002705b828073301014003370000c048d0283c2cc0af200c040507801c14030903c002707382806720103c00277
  | 7, 6, 1 => 0x18080a0f0015128e0a01c5c0405000cdc3c03010141e0019b8280605078001c6a70500c040507800eeea51b00c040521801c1403010006627533828075f010141e0073482804050780016e0a0180bcc05000cdc0733278080a0f0038280464078004e0b70500c380f258001ce0a01e08040507801c1402078004e0b0b38080a0f0002da8167
  | 7, 6, 2 => 0x52828060202ea000e0301070520525801c14031e0081e0013b800d2030101400a460500c04058983c00e2e5c00c0405000cdc14030101400332c382a5a030107096007000d80602218004ec00018080a0f002898145d010141e0089382804290d8141e007000b860020280066c0af380c040507801c1553160080a0f00382804050883c00757
  | 7, 6, 3 => 0x5582804050780016e0a01808380500221c6c0a01808560f00380d22020283c00997002240602078014cc0a010141e005202dc14020d8141e003fb82806020c8141e0070500c044b000cc4eeb8018081e430009dc00030101486004db02806023280066277050081e00139c416e0af400c040507801c1403013891a0507b8d8148f010141e007
  | 7, 6, 4 => 0x387804050795c00e0a01808520f0009dcc20a290080a0f00382916030103c002770500c36320283c00e0a01ccc041c25801c140301190003313b8280602000cc4e16705244786f0283c00e0a930080a0f0002dc1403010705e0f00382806020283c01e971700c0405000cd48e0a1e0080a0f0009dc000a01a340a0f073028061d0283c00277
  | 7, 6, 5 => 0x4ec14030103c00277
  | 8, 0, 0 => 0x2806020790c002775c0291803010141e0081b02806020283c000b8000b8140301014003370002aec03010141e0070500d22020283cae0080500d22020e0141e0080002918020283c000b7172e01403010141e0080002806020283ea200700028061d0283c960070002806020280066a47000b814020283c000b7002e014030101400337000003c03010141e006001a414030101400337
  | 8, 0, 1 => 0x500c0405078004ea680500c04050780066888170291803010141e0080500c60020283c003380501c06020283c002789d9841403010141e0080500cde02028441e008000280602840141e007054b406020283c014780500c040507800660b80002a5a030103c00277054991803010141e00800029180301014003370002806020283da40070500d2202028481e008308280602028441e008
  | 8, 0, 2 => 0x2806050883c000e70501c06020283c00168418291803010141e0080002b1003010141e007000001402078004e0b60500c04053203c002780501c06020283c960080500c0405078004e1680002806020283c008870002806020283c00d870500c04050792c00278418b81403010141e008000280602028ec1e00700000148c010441e006000981403010141e0070000c04050883c00167
  | 8, 0, 3 => 0x280799010141e0070500c0405090441e0080500d22020283c000b80500c041c148141e008000297603010141e0070500c04050792c00168001840602028481e0070500cde020283c8600800000140301000662763082a5a03010141e0080500c041c028441e008002e014030103c002770500c0405078004e71852ae01403010141e0083082806020283c004580523006020283c8c008
  | 8, 0, 4 => 0x2806020283c00d470018414020283c000b7000b81407010141e00700000143c010141e0060002918030103c002770000014030e8141e006170280602028bc1e0080500e666f010141e0080002806020e01496007004b406020283c001670500c6091010141e0080500c041c0283c007f89882806020283c96008054a65a03010141e008000b814030103c00277052dd1803010141e008
  | 8, 0, 5 => 0x2806020283cdc0070500c040507800662780000004050780016166559841403010141e008054b406020e0141e008001841403010140033700000142c010141e0061b0280e03010141e00800028de020283c000b7003901403010141e0070500c041c0283c860081b02806020283c002785c1841403010141e0080501c3c03010141e0080500cdf17010141e0080002806050790c000e7
  | 8, 0, 6 => 0x1405078001c0b6308291803010141e008000000602148141e0060000006020280066166000d806020283c86007006941403010141e0070002806020283c00757054b40602028481e00800029223c010141e007002e006020283c00167171841403010141e00800028066f01014003371b02806020283c960080500e66020e0141e0080501c06020283c003380500c0405078004eb18
  | 8, 0, 7 => 0x23006020283c001670500d22020283cdc008000280602328141e00700000140302800660e65c02806020283cae0085c02806020e0141e0080501c06020283c006a8419841403010141e00805230066f010141e008054b406020283ea2008000b806020283c001670500c0405078006616800028041c0283c000b70002806020283f50007000280691378141e00717028066f010141e008
  | 8, 0, 8 => 0x2806023d8141e0070002918030283c000e70002806020284800337004c41403010141e0071702806020e0141e0080500d22020283c002780002806020283c007170002807af010141e0070002806020283c10007000b814030283c000e75582806020e0141e0080002806020295c00337000280602029901e0070002806020e0140033700028c6030103c002770002804050903c000b7
  | 8, 0, 9 => 0x1b02806020283c0033800028060202abc1e0070002804050780017657518280e03010141e00800028066f0103c00277052300602028481e0080500d22020283c0016852828066f010141e0080500c040507800666b80500d22020283c960080022414030103c002771b0280644010141e0080018414030103c002770523006020e0141e0080500c04050790c000b80501c0691010141e008
  | 8, 0, 10 => 0x2806020795c002775c02806020283c00d880002806020e03c002770500c04050883c002785c02806020283c000b8000001403078004e0e65c0280670010141e00800028073e0103c00277052dc06020e0141e00800028041c0d8141e007000280738010141e0070002806c2010141e0070002806020283c01127000000602078004e166000b86c03010141e0070002806020283c00947
  | 8, 0, 11 => 0x54a4066f010141e0080500c04050883c001680500cde7c010141e0080002806020e03c960070500c04050883c960081b0280691010141e0080018406020283c001670002806029a0141e0070002806020903c00277000280e020283cae0070500d22020283c01128000280602028006688730828066f010141e00800028063001014003370002806020283c0054700028060202800660b7
  | 8, 0, 12 => 0x500cde020e0141e008054b40e03010141e008054b406020283c002780501c06020283c860083082806020283cae0083082806020e0141e008d282a5a03010141e0080500c04050790c00278518d81403010141e0080002804050780016d470018414030283c000e7000001403012340a0f60500d22020283c003380000cde020283c001670500cde020283c00ae80002806020283c006a7
  | 8, 0, 13 => 0xd2ae01403010141e0080002806300103c00277000280405078004e0b71b0280602028441e008054b406020283c00168000280602078004e0b70028c1403010141e007000291802028441e0070500cde02028481e008054b406020283c960080000c04050795c001670000c041c0283c00167000b81402028441e007052304203010141e008000000605078001c1660500cde020283cae008
  | 8, 0, 14 => 0x2804050780016167d28b81403010141e008000280e0301014003370002804050792c000b70002806050903c000e7000280672010141e00700028060202800662773082806020283da40085c0280e03010141e0080500c04050883c003380500c041c0283cae0085c02806020283f500085c02806020283c002780002806050795c000e700028061c0283c000e7000280e020283c000b7
  | 8, 0, 15 => 0x52300e03010141e008004ec1403010141e00700028060202800661670523006020283c002783082806020283c000b80002806020292c00337002e006020283c860070002806023281400337170280e03010141e0080523006020283c00758054b4060202abc1e008000006c0301014860061702806020283c002785c02806020283c960080500c04050903cae0080500c041c028481e008
  | 8, 1, 0 => 0x523006020283c00168054b406020283c003380000c0405078002c8671702806020283c10008000280602029801e0070523006020283c960080000c040507800161670500c606f010141e008000285803010141e0070500cde02028ec1e0080002806020283c007f70500cde020283c000b81b02a5a03010141e00800000063d010141e0061702806020283c96008054b5fe03010141e008
  | 8, 1, 1 => 0x280733010141e0070002806020283c00c3700028060202800666b75c0d81403010141e0080002806020283c00bc70500c041c0283c000b80002806300283c000e70000d223d010141e007052dc0e03010141e008000d814020283c000b79d8280691010141e008000280605078001c0b70002806020283c004570500d223c010141e008000280691010701e0070500d2202028441e008
  | 8, 1, 2 => 0x170d81403010141e0080500d22020283c860080518c06020283c0027800028d803010141e007000b97003010141e0070002806020283c005875c02806020283c00338000005c30010141e006000280602078004ea670500c04050903c000b80002807380101400337558d81403010141e008000d814030101400337000280e030103c0027700028040507800660b70500c60020e0141e008
  | 8, 1, 3 => 0x4482806020283c002783082806020283c0027800000c203010481e0060523006020283c003380002a4c03010141e007002ac1403010141e0070501c0602028941e0080500e6691010141e008000280602078004e7171702806020283c003381b0291803010141e008001a41403010141e0070002806023203c00277000280602078004e1670500c04050780066a480002806020792c00277
  | 8, 1, 4 => 0x20c1403010141e0070500c041c0d8141e0080001c06020283c0016700028061c190141e007054a40e03010141e0080000c0405078004e1670500c3a020283c960083082806020283c9600800000140301070960060501c066f010141e0080002922020283c000b70500cde020283c00278000004c03010141e0061b02806020283c009b800000140701014ae006308280e03010141e008
  | 8, 1, 5 => 0x500c041c0283c002780000c041c148141e007000280e030283c000e7170280691010141e0080002806020283c009b7000280605078004e0e70000c04050792c001670500e7c020283c002780500cde020283c00168000d814030103c002770500c04050883c86008528d81403010141e008054980691010141e0080002806020283c8c0070500cde020283c960080002806910101400337
  | 8, 1, 6 => 0x2806020283c0147730828063f010141e0080500c041c0283c960080501c0602028481e008000280605078001c167518b81403010141e008002941403010141e0070500c04050903c002780002806050792c000e7000296e03010141e0070000014020d8141e006000280602078004eb170501c06020e0141e008052300691010141e00800028060207800662770500c04050795c00278
  | 8, 1, 7 => 0x9dae01403010141e0083082806020283c003380002a9003010141e0071b028066f010141e0080002806020284400337054b406020283c8600800028c603010141e0070000c0405078002c9475c0280602028441e0080500c04050903c96008308d81403010141e0081b0280602028e01e008000280602028bc1e0070500c04050795c001680500c041c0283c001680001c3c03010141e007
  | 8, 1, 8 => 0x1b02806020e0141e0080002a5203010141e0070002a5a020283c000b70000c0405078002c5470500c0405078004e0b8000d814030283c000e7002241403010141e0070002804050790c000b70000c040507800661675c0280602029801e00800028061d010141e007000280602028e01e0070500cde020283c003380002806910103c00277000280602028941e007000d806020283c00167
  | 8, 1, 9 => 0x1702a5a03010141e00800028073e010141e0070500c60020283c96008308280691010141e008000280602b00141e0070500c040507800161680549a5a03010141e0080500c041c0283c003380500c04050792c000b80002a5a03010140033700028060507800660e70002806020290c003370002804050780016bc70002806020283c00ae70500c60020283c002781b02806020283cae008
  | 8, 1, 10 => 0x1702806020283c00588000283403010141e0070500d223d010141e00800000140202800660b6052ec06020283c960080000d22020283c0016700028d8030101400337054b51803010141e008002e014020283c000b70002806020883c00277000b80602028481e0070500c04050903c003380523006020283c86008
  | 9, 0, 0 => 0x1702806020283c00e000500c0405000cd9700a018080a0f00380014020283c000b6054b406020283c00e0a018080a0f21801c140301014220f0038280691010141e0070500c04050780066e360500c040507801c1403010141e000b382806020283c960070501c06020283c00e0a018080a0f0009dc1403180080a0f00382806020283c000b7
  | 9, 0, 1 => 0x280602028481e0070500c04050795c00e0a01808380507801c000a018141e0007300006020283c001660500cde020283c00e610500c040507801c000a018081e0013b0291803010141e007
  | 10, 0, 0 => 0x1403010141e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff3bfffffeef7ffffffadbf8c60a57cfa57e9f17cffffff84810840ffe0907ffea420f83f447a51ff8804102a0129c074c38ee1e706539f
  | 0, 1 => 0x5e932fa93fcef707c0bb85ae0077ffe0907ffea420fbefd5fed63f8b001f6f80015bdfffffff84810840fff3bfffffeef75e932fa93f8c60
  | 0, 2 => 0xa56395d7e8aaa30000007b7ef7bfffffff848119485e8c40293e9528f83f447a51fd08a57cfa04810040a5609057e8a020ffe0900480539f
  | 0, 3 => 0xa57cfa05a98060fff3bf84810840fc3f6e7b79fffcffffffffffffffffe0907ffea420fff3bfadbfcef7ffffffffffac605e932fd2413948
  | 0, 4 => 0x5a8305a8160e83ffffffadbf8c60a570ba57e9e074fff3bfffffac60f83f447a51fd08a570ba57e9a060fffcfa04810040f83f447a51fd08
  | 0, 5 => 0xa57cfa57e9a060ffffffffffac60a570ba05a9c074fff3bfffffac60a57cfa57e9f17cffeef1fffef7bfffffff84810840fc3f6e7b79fffc
  | 0, 6 => 0xffffffffffffffffffffadbfcef7fff3bfffffac60fc3f6e7b79fffca16cd056c03108f83f447a51ff88a57cfa2c9706c3ffe09004800000
  | 0, 7 => 0xffe09057e8a020ffffffadbf9d68fd7ffe04810840fd60907ff8a420a43c6a5369f17cf82f447a503f88c38ee1e706539fa57cfa05a9c074
  | 0, 8 => 0xfff3bfadbf8c605e902a293fc47400000028160683ffe0902dbe84205e932f80010840000c407b7ef7bffff3bffed1ac40f83f447a51ff88
  | 0, 9 => 0xffffff84810840000c400000539ffffffe04810840ffffff8481084004102a0129c074f83f447a51ff8803c09184860003e3eef1f7c6739f
  | 0, 10 => 0x5e8000293e8420e7fefbf7eff3ffa57cfa7ffff7ff0000005368f13cffffff84810840ffe0907ff8a420ffe0907ffea420a57cfa57e9f17c
  | 0, 11 => 0xfff3bf84810840fff3bffff9ac60ffe091fffea423ffe395fffeac20ffffff84815bdfffffffac970c40001f6e00015bdc0000000000539f
  | 0, 12 => 0xf83f447a51ff88febc6a7b7ff57ca57cfa57e9f17c5e932fa93fcef7ffe395fffeaea35a8305a8160c00ffffffd7e9f97ca57cfa56c1f148
  | 0, 13 => 0xfebf6ffb7fffff5c132e2939cef4c78ee1e72ed3bfffecd07ffeb528a1609056c02000000c4000001108ffffffd6c13948a16cd056c03108
  | 0, 14 => 0x1f6f80015bdf0000007b7ef7bc00030580000a83ffe0907ffea4200000007b7ef7bffd7ffe7ed1ffc85a8305a8160e83ffe0907ed0a400
  | 0, 15 => 0x5a8305a8160e800000007b7ee6b7fea0007b7ea420fff3bfffffeef7fbeef1ffd6f79fa57cfa57e9f16807c0bb85ae0077
  | 1, 0 => 0xffe0907ffee6b70000007b7ea420fffffffff9ac60a57cfa57e9f168fffffffffffd7c0000007b7ef7bf5a8305a8160e8307c0bb85ae0077
  | 1, 1 => 0xffe0907ffea420f83f447a51ff88e7eef1f7eef3bffffcfa7ffff57cffe395ac960e83ffffff84870843ffffffac970ec3a16cd056c03108
  | 1, 2 => 0xfc20007b78a4205a8305a8160e835e932ffb7feef7000000293ec6b75a9305a817ce83ffffff84810840fd7ffe7ff9fffcfff0ba7fffa460
  | 1, 3 => 0xfffffffff9fffcfc3f6e000108400000005240739fffe0907ffea42000000052403108ffffff84810840028001fb7ef7bffffffe7ffffffc
  | 1, 4 => 0x29f6f80075bdf5a830580000800ffffffffffffffa16cd004800000ffffffffffeef70000007b78f7bcfebf6ffb7fac60f83f447a51ff88
  | 1, 5 => 0xa57cd057e9f12801409004800000fff3bffed1eec007c0bb85ae0077ffffffffffffffa57cfa57e9f1680000005368f3bfc38ee1e706539f
  | 1, 6 => 0xfffffffffffffffffffe04810840a57cfa57e9f17cc38ee1e706539fffffff85a98860f83f447a51ff885a8000281604005a80007b7ef7bf
  | 1, 7 => 0xf82f447a503f885a9f6f80015bdfa57fffd7e9fbff001c6a0001515cfff0ba7fffe474c79eebe70753dffffffffed7ac40fffffffed1ffc8
  | 1, 8 => 0xffe0907ffea420ffffff84811948ffe0907ffea4205e80007b7ef7bffbefd5fed63f8bfd7fd47ff9ffa80000007b7ef7bf001f6f80015bdf
  | 1, 9 => 0xffffff848108405e9f6f80015bdffebf65fb7fffbf000c4052403108f83f447a51ff8b0000007b7ef7bffd73be7ff9ac6018110e08110c40
  | 1, 10 => 0xa57cfa57e9f17fffe0907ff8a4205e9f6fa93fdfff00132f80014ad70000007b7ee6b75e932f8129c874e3eef1f7c6739fa57cfa57e9f17c
  | 1, 11 => 0x5a8305a8160e831c110e08398c60fffffff7effbffe7eef184800000c3cef1e786539fc38ee1e706539fffffff84810840000000012e0037
  | 1, 12 => 0xffe39584800800fffcfa7ffff5680000007b7ef7bfffffffd7e9a860fff3bfffffac60ffffffffffffff468221a12ec2b7fffffffffffd7c
  | 1, 13 => 0xffffffffffac60c38ee1e706539fffffd457e9f928ffffffffffffffc38ee1e706539ffff0ba05a9c074fff3bfd7e9a860febf6fd369f97c
  | 1, 14 => 0xffffffadbf8c60f83f6e7a51ffdcfc3f6e7a51ffc8c3cef1e786539fa57cfa57e9f17cf83f447b79ffbca57cd056c1f108001f6f80015bdc
  | 1, 15 => 0xffffd404810800001f6f80015bdfffe0902c960400a57cfa57e9f17cfff3bf84810840fffffe2dbf8c60fffcfa7ed1f548fc3f447b79ffa8
  | 2, 0 => 0xa57fff84810840c38ee1f76ef3bfffffffd7e9f97cfffcfa2dbf8460fffffffffffd7c07c0bb85ae0074fd7ffe2db98c60e7eef1f7eef3bf
  | 2, 1 => 0xffaee1ff7ef7bfa57cfa57e9f17ca43c405369f1285a8305a8160e97ffffff84811948fd7ffe7ff9fffc5bc395ac960e83ffffffadbfcef7
  | 2, 2 => 0xfebf6f80010840a57cfa57e9f17cffffffa5afcaf7ffe0907ffea423a43c6a5241f14802800180060003fd7ffe7ff9ac60a560907ffea420
  | 2, 3 => 0xfffcfa7ffff57c001f6f80015bdfffffff84810843ffffffd7e9f9685a8305a8160e83001f6f80015bdf001c6a000153df5e932ffb7fffff
  | 2, 4 => 0xfffffe7ffffffcfffffe7ffffffcffe395fffeaea35a8305a8160e83ffecd004800000fff3bfffffec74fff3bfffffeef7e6ae61f36ef3bf
  | 2, 5 => 0xa16cd056c02000ffe0907ffeb528ffffd47fffffa8000c4000001108fffffffed1ffc8fff3be7fffeef4ffffffffffffff5e932fa93fcef7
  | 2, 6 => 0xa16cd056c03108febf6e7b7ffffc5a8305a8160e83ffffffd7e9f97cfffffffffffffffffffe7ffffffcffffff85a9c874a17cd056c1f108
  | 2, 7 => 0x17fabf45fa57ff8bf97fd47ed1ff885e8305a93e8ea3fffffffff9fffc001f6f80015bc8a16cd056c03108f97fd47ed1ff88
  | 2, 8 => 0x2b80000057a57cfa56c1314804102a00010040fffcfa2dbfc474a16cd056c03108ffecd07ffeb528ffffd5ffffffabffffffffffffff
  | 2, 9 => 0xffffffd6c13948ffffffac970ec30000000000511cf97fd4048108005e9f6fa93fcef7ffe0907ffea6a3ffffffffffeef7fffcfa7fffa460
  | 2, 10 => 0xffffff84814ad7001f6f8001595cfffffffffffffc0000002816579fffffffffffffe8f83f447b7fffa85e9304293fcea0a56cd057e8b128
  | 2, 11 => 0xf83f6ffa51ffdff83f447b79ffbcffffffd6c12840ffffffffffffe8fd7ffe2db9cef45a830428160e80028001812e0037f83f447a51ff88
  | 2, 12 => 0x132f8001084000000000001108001f6f800108405a8305a8100e8000002a000000545a832fa8160ed7fabf4580010800fffcfa7ffff57c
  | 2, 13 => 0x5e932fa93fcef7f960907ed0a4005e932fa93fdfff0000000006000300000000000000fabf45fa57ff8bffe0907ffef53cffffffadbfcef7
  | 2, 14 => 0x5e932fa8170ec3fffcfa57e9f17ca57cfa57e9f17cfffffffff9fffca57cfa7ffff57cffecd07ffea420ffffffadbfcee000000000000000
  | 2, 15 => 0xa57cfa57e9e074a57cfbd7e9f17fffffffffffeef7ffffffffffffffffffff8481595ca57cfa57e9f17cfaa0007a56a40000000000000000
  | 3, 0 => 0xf83f447a51ff885e932fa93fcef704000001288020f83f6ffa51ffc85e932fa8170ec3febf6ffb7fffff5a8305a8160e8300102a00014054
  | 3, 1 => 0xffffffadb9cef4ffffd47fffffa8f83f447b7fffbf001f6f80014ad700000000000000001f6f80015bdf000f4580001b8bffffd47ed1ff88
  | 3, 2 => 0xfffff5ffffffbf5e932f800108400000007b7ef7bfa57cfa57e9f3ffffffffffffaee30140bb84800057ffffffffffffffa16cd056c03108
  | 3, 3 => 0x1280034fffffffed7ffcb0000007b7ef53cffe0907ffea4205e932fa93fcef7fff3bfd7e9e874febf447b7fffa8fffffffff9ffe8
  | 3, 4 => 0xfff3bfffffeee000002b812e0077ffffffffffffe8ffffffffffeef700030580000a83fd7ffe7ff9fffcf83f6e7a51ffdc0000007b7ef7a8
  | 3, 5 => 0xfebf6ffa51ffc8fabf447a57ff8800000052403108ffffffd7e9e874000305a8160e83ffffffadbfcc74000001800000035e932fa811cec0
  | 3, 6 => 0xfebf6ffb7fffe8f83f447a57ff8bfffffffffffd7c02802b80060057fffffffff9fffc5e8305a93e8ea30000000128c0340000007a56378b
  | 3, 7 => 0x28301409005ae0037fffffe7ff9fffc5e932fa93fcef7fffffffffffffffffcfa7fffe47400000052403108001c6a00010040
  | 3, 8 => 0xa57cfa04810040a1609056c02000000c40000011085a8f45a8161f8b0000005368a020a57cfa57eff17fffffffffffffffa57cfa57e9f17c
  | 3, 9 => 0xffffff84810857febf6ffb79fffcffe09056c02000fffffe7fffffe8fd73be7ff9eef4014090048000005a8305fa563f8ba57cfa57e9f17c
  | 3, 10 => 0x5a8305a8165f9f00030580005b9fa57cfa57e9f17cf83f447a51ff9fa57fffd7e9f97c00000028160683ffffff848108405e932fa93fcef7
  | 3, 11 => 0xffffffffffffff00000000000000fffffffffffffff83f45fa51ff8bf97fd47ed1ff885e8000293e8420ffffffffffec74fd7ffe7ff9ffe8
  | 3, 12 => 0xffe0907ffea437a5609057e8a020f97fd47ed1ff88ffffd42dbfcea0fd7ffe7ff9fffcffffff84810ac35e932fa93fcef7fabf45fa51ff88
  | 3, 13 => 0x5a8305a93e0eb7ffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0077fffce720e38ff001c00000038f807e1f07cfffffff8020181ffc0007ffe0000f03f007801ff80f1c700f803c1f1c186e0e702018d
  | 0, 1 => 0xe0007001dce720fc0ff87fe007fffc700fffe01810e38ff07fc3e0e003fff8001ffffffffff80000000ffc007781dce720e0007001c0000
  | 0, 2 => 0x70787e00f830000007fffffffffffff8000318d0e3ff8801c318df03f007801f0000038f80000000000000007e00000ffc0000001ffff
  | 0, 3 => 0x38f800000000ffc00700000000f03f007801fff00e38ff07fdfe7e0e000007fc0000ffc007001dce720e38ff07fc00000e00077fe2318d
  | 0, 4 => 0xffc707f81e0f83ffffff801c000000000007e1c070ffc007781c0000f038007801f00000000007e00000fff8f800000000f03f000001f000
  | 0, 5 => 0x38f807e00000fffffffffe00000000000001c070ffc0077ffe00000038f80001f070f186e0ffe2018d0e38ff000000000038000001fe70
  | 0, 6 => 0xe38ff001dfe72ffffff801dce720e000707fc0000f1ff00f803fff1f1fff8ffe2318d0038000001fe000038f8781e0f83ffc00000000000
  | 0, 7 => 0xffc00007e00000ffffff801c318df03ff800000000f000007fe000000038000001f07000380000003e00f1c7e0ff02018d0038f80001c070
  | 0, 8 => 0xffc007001c00000e0000001dc070000000781e0f83ffc000001c00000e000700000000003ff8ffffffffffc00778000000f1ff00f803ff81
  | 0, 9 => 0xfe3fff00000000003ff88001fffffffff800000000fff8ff000000000000000001c070f038007801fe000fc0ff87fe000ff1c6e0ffe2018d
  | 0, 10 => 0xe0000001c0000c186e0e7e2018d0038f807fdfe7e00000007e1f07cffff0700000000ffc0007fe00000ffc0007ffe018100380007e1f070
  | 0, 11 => 0xe000700000000fe00077fe00000ffc007fffe0003ffc707fffe0000ffffff8001fffffffffff81e0000003ff80001fffc0000000001ffff
  | 0, 12 => 0xf03f000001fe00fe3800781df070f1fff8ffe3f1fdffc707f81fcff3ffc707fffe0f83ffc707f81e0000ffffff87e1f07c0038f80001f000
  | 0, 13 => 0xfe3f07781dfff20000000001ce70c186e0e702018dfffff8fffe318df1c0007fe20000003ff88000318dffffffffe2318df1fff8f8003180
  | 0, 14 => 0x38ff0001fe7e0000007ffffffc00070780000f83ffc00007fc000000000007fdfe7ef03ff87801ff800e0007001c0e02ffc00078000000
  | 0, 15 => 0xf1c700f8020181ffc707f81e0f800000007fffce72fe0000781c00000e000707fdce72f1c6e0ffe2018d00380007e1f0000fc0ff87fc007e
  | 1, 0 => 0xffc0007fffce720000007ffe0000fffffff80000000038f807e1f000fffffffffff07c0000007ffffff2ffc7fff81e0f8f0e00ff07fc007e
  | 1, 1 => 0xffc000781c0000f03f007803ff81c186e0e7e2018dfff8f87ffff07cffc707f81e0f83ffffff801e0003fffffff81e0f830038f807e0300c
  | 1, 2 => 0xf0000078000000ffc707f81c0f820e00077fffce72000000001dce720e0007001dce02ffffff80020001f03ff87fe1fffcffc0007ffe0000
  | 1, 3 => 0xfffffff801fff0f03f00000000000000007fe3fffffe00007ffc00000000007fe2318dffffff800001810fc007ffffffffffff007ffffff0
  | 1, 4 => 0xfffff801fffffffc70780000000fffffff81dfff2f1fff880000000ffffffffffce720000007fe1fffcfe3f07781c0000c006006001cf80
  | 1, 5 => 0x380007e1f00001c0f887e2000dffc0077801ce000fc0ff07fe007effffff87fdfe7e0038f80001f00000000007e1ffffc1c6e0e702018d
  | 1, 6 => 0xfff8ff7ffffe7effff00000000000038000001f070c186e0ff02018dffffff80000000f03f00f801ff81ffc000781e0000ffc0007fffffff
  | 1, 7 => 0xf03f0078003f80ffffff8001ffff0038ff07e1fe7e0038f80001f07cffc0007fffc070c186e0e702018dfffffff81e0000fffffff801ff80
  | 1, 8 => 0xffc000fffe0001fffffff802318dffc0007ffe000d0e00007ffffffffffffffffe3f8ff03f007fe1ff800000007ffdfffef1fffff803ffff
  | 1, 9 => 0xffffff8000000d0e3fff8001fffff03f007801ff80003ff8ffe2318df03f007801ff83f1c700fffffffff000007fe000003e791f181dfe72
  | 1, 10 => 0x38f807e1f07fffc000780000000e38ff001dfe7e0000070001ce7200000007fdce720e00070001c070c186e0e7e2018d0038f807e1f070
  | 1, 11 => 0xffc707fffe0f8f0e391f001dfe72ffffffe7e2018dc186e080000000c1c6f8e7e2018dc187e0e702018dcf86e78000000000000007fe007f
  | 1, 12 => 0xffc70780000000fff8f87ffff0000000007ffffe7effffff87e00000ffc707fffe0000cf86e7e7ffcfff00000000000000ffffff87fdf07c
  | 1, 13 => 0xfffffff81c0000c186f8e702018dffff0007e1f0000e380707fdfe72c186e0e7e2018dffc0000001c0700e000707e00000fe3f070001f070
  | 1, 14 => 0xfffffff81e0000f03f007801fff0f03f007801ff80c186f8e7e2018d0000e007e1c07cf03f007801fff00038000001f000003fff8001fffc
  | 1, 15 => 0xffff0000000000003fff8001fff2ffc000781e00000038f887e1f07dffc70780000000fe3ff8001c0000fff8f87801f000f03f007801ff80
  | 2, 0 => 0x38ff00000000c186e0e7e2018dffffff8001f0700e38f8001c0000fff8ff7ffff07c0fc0ff87fe007cf03ff800000000f1c6e0ffe2018d
  | 2, 1 => 0xf186e0ff02018d0038f807e0000c0038000001f000ffc707f81e0fffffffff8000300cf03f007801fff0ffc7fffffe0f8f0e38ff001dce72
  | 2, 2 => 0xfe3f07000000000038f807e3f07dffffff80000000ffc0007ffe00030038000001f0000fc007801e0003f03ff87fe0000000000007fc0000
  | 2, 3 => 0xfff8007ffff070003fff0001fffeffffff80000003ffffff87e1f000ffc707781e0f82003fff8001fe7e0038f80001ffff0e000707fdfe7e
  | 2, 4 => 0xe38f807fdfe7cfffff87ffffffcffc0077ffe0e02ffc007781e0e02fffff880000000ffc0077fffc070ffc707ffffcff3c0060060000180
  | 2, 5 => 0xf1fff8ffe20000ffc0007ffe318dffff007fffff800038f80000300c0e38ff0001fe00ffc0007fffce70ffff077ffffff20e000707ffce7f
  | 2, 6 => 0xf03ff87fe0318cfe3f00781dfff0fe0707781c0f820e38ff07e1f07cfe3fff7ffdfffefe3ff87ffdfffcffffff8001c0700038f807e1f00c
  | 2, 7 => 0x7fffff07f81fff83f03ff87fe1ff8cffc707f81e0f83ffffffffe1fffc003fff8001ff80f1f8f87fe2300cf1fff8ffe3ff8d
  | 2, 8 => 0xff8000007f0038f807e0300c00000000000000fff8f8001dc070f1fff887e0300cfff8f87ffe300cffff07ffffff83fffffffffdfffe
  | 2, 9 => 0xffffff87e0300cffffff801c0e020000000001f07cf1fff8800000000e3fff801dce72ffc0007ffe0f83ffffff87fdce72fff8f87ffe0000
  | 2, 10 => 0xffffff8001ce72003fff8001f07cfffffffffffffc000000781fffffffff077fffff80f03f007fffff800e0000001dce000038f807e0300c
  | 2, 11 => 0xf03f077801fff2f03f007fe1fffcffffffffe20000fffffff81dff80f03ff80001ce70ffc700781e0f800fc00787fe007ff03ff8f801ff8d
  | 2, 12 => 0x7000000000000000000318d003fff80000000ffc707f8000f800000f80000007cffc7fff81e0fffffff07800000000e38f807fdf07c
  | 2, 13 => 0xffc707801dce72f1c0007fe200000e0007001dffff000000001e000301c00080020001fe3f07781dff82ffc0007ffff07cfffffff81fcff3
  | 2, 14 => 0xffc707f81e0f83fff8f807e1f07c01f8f887e3f07d0e38ff07e1fe7c0038f87ffff07cfffff8fffe0000ffffff801dce0000000007e2000d
  | 2, 15 => 0x38f807e1c0700038ff87e1f07ffff8ff7fffce72ffff07781dfff2ffffff8001f07cf1fff887e1f07cffc000781e00000000f88000000d
  | 3, 0 => 0xf03f007fe3ff8d0e0007781fcff300000000000000f03ffff801ff800e0007001c0e02ffff07f81ffff3ffc707801c0e020000000001c070
  | 3, 1 => 0xffffff8001ce700e380007fdfe00f03f00781dfff2003fff8001ce7200000078020181003f070001fff2003fff80003f8fffff007801ff80
  | 3, 2 => 0xf1bfe0ffe3ff8dffc70780000000000000781dfff20038f807e1fffffffffffffe0f8301c0ff87e2007ffe3f077ffdfff2f1ff007fe23180
  | 3, 3 => 0x7e0007cfffffff81fff830000007ffff07cffc0f8fffe000d0e0707801dcff3ffc00707e1c070fe3f00781dff80ffffffffe1ff80
  | 3, 4 => 0xffc0077fffce000000ff87fe007fffffffffffff800e38ff07fdce72f1c707f8020f83f03ff87801fff0f03ff87801fffc0000007fffff80
  | 3, 5 => 0xfe3f077801ff80ffff00781fff80f1c700ffe2318dffffff87e1c070000707f81e0f83ffffff801dc070000007800000030e00070001ce00
  | 3, 6 => 0xfe3f07781dff80f03f00781fff830e38ff07fdf07c0fc0ff801e007ffe3fff7fe1fffc0e0007001c0e020000000001c0700000007ffe3f8f
  | 3, 7 => 0xf8301c0f887fe007ffffff87fe1fffcffc007781fce72fffffffffffff2fff8f87fffc07000000007e0300c0038f800000000
  | 3, 8 => 0xf1fff88000000000000007e00000f1fff8f802318dfffffff81e3f8f00000007e000000038f807fff07fffffff7ffffffef1f8f87fe3f07c
  | 3, 9 => 0xffffff8000007ffe3f077801fff0ffc0007fe20000fffff87fffff80f000007fe1ce700000f807e0000cffc707fffe3f8f0038f87fe3f1fd
  | 3, 10 => 0xffc707f81fffff0007078001ffff003ff887e1f1fdf03f007801ffff003fff87e1f07cf1c700f81e0f83ffffff87e2000d0e00ff801dce7f
  | 3, 11 => 0xfffffffffffe7e00070080000181fe3fff781dfff2f03f07f801ff83f1ff007fe3ff80ffc000781e0000ffffffffffc070f03ff87fe1ff80
  | 3, 12 => 0xffc0007ffe007ff1c0007fe20000f1fff8f801ff80ffff00001dce00f03f007fe1fff0ffffff80000f830fc007801fce73ffff07f801ff80
  | 3, 13 => 0xffc707fffe0ffffff8ff07fdfe7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 490 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 490 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 490 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 490 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 5 => 48
  | 6 => 934
  | 7 => 2721
  | 8 => 758
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc1f3a18ea301106e99d56e4e1e2ea60e1656550df7fdc1ed64cb10ed605f765ce1b35efc8eb7260c8373744ba05aeffb6eed59cb5bf277badf57aeeaabae94aa4836fdb9cf8e6b6965d9fe68fd713b28fb25330812b35997bf7329f77c0c6b56eb559fe6988fc5465cb4cb56403262855a446ae544ebd264d0bc2944c0d8f0f3fa2528d3cf59fa737de40ae377d550c32dec1332f9b30bf2eb66c37292bccc71c9c343d1a3c328513ad40ab0a62bcca0329b1cd02e354b501b13393006dfc06
  | 6, 0 => 0x131a19d712a81fd7128e14221206649d1125c5fe10c1f73d1047a0260f7878690ea10fd80e33c7b90e2146200dcebac60d9ceb350d8147990d587b960ce919930c9149740be6965e0b760dc10aeb2e650ae213d90a7f7b200a67ff070a247bf209d61b6709a9f761088b9c3707d03541072b874506f954de06ded17406b6b9590621227c05f3752405d7e4cf05a35a55056ae1620517acfc04e261ca04da201404675516043b31770403712c03dc75ba03849892035a7a4d02ed76e002e58f2b02da3d9102aba128029b3eb6029589410251cf7a023e59480220f75e021246c701eda1a0019d119b01766d8100f8abef00bac352007821f90068a47a00375b08
  | 6, 1 => 0x22931115225b92f7220d8cad220c1d1322085e9121f40ce021be5b4b21a84b1b219c620d1fde28751fa04fcb1f9bd3e11f9759a01f5aed031f04320a1ee09f6b1e90bd9f1e75518f1e5d01b71e4279271daf23d21cd1319f1c6528f71c2f2e841bea85751b9309421b84586a1afed4021afd64681ae554351aace10f1a9c4a9e1a71d5001a46ab791a3d0b5f1a2c019b19a4c687197e5ef6195c328319151d4818fe57cb1850c80417802805177c24c6177bc7091728727c1701aff116b506d91681d507165b02da16597d23164e746c163ee1681636356e15f4aa1115d3fd2b155c002a14cb4bf2148cd94814498cb914230f881401f9ec13ba7a12133336b6
  | 6, 2 => 0x3093f390307cd31a3044469a302977a03008d8db2f583d792f1051e62f09c9732e8bd0932dccd9ee2d9dadbe2cdb62292c7381fd2c6ef2492c54b9482bfd54cf2bf0eb492bdfacd72bd135332ba9dc9c2b777a412b449a4c2b183a8e2b00ec7e2aedfda82ad82ba32ac299d12a8d3c732a4ec3652a2e5337293f63c528d4c3482884ead128794e8627dbdffa26fe2bb826af087626974f9b265405cb260f2bc726057a5825fe2e6a25a631e72564c95224f7fe9d24df4e5224df4c9e249f7c782435e1a12402d8e523a8da94239058a02385e9502373e1a22369cc8a23631553236161472341ce7d234056ed231924812311d41122e4b0a922d681eb229b62ef
  | 6, 3 => 0x4027ee413fca53903fa021c53f83c2aa3f313b653f082ffe3efe3e423efccea83e9a5bfc3e58abd83df477883dcc21b53d6089e83d5dc8673d4cb9023cea12bf3cccca933cc117773c880b353c81479b3c394efb3c0909523c07c4dd3bf6b9653be09d3f3bcc4b8e3add70e53a7e649b39fb5db839df606639c1e33439b487b639b2d81e3922df05390d0b5438e5e682381aa4aa371275ec3690fcc33690e87b3605cedd35f54af735d3015e3541799934bd92e334aa1878349dfaa8345b65d333d88edc33a83f663390e8573387c5c4336650fc33347131332ee49d33287cd53304ab7f32dfedde32dfd22e32de478332530d6132124cbd319bf51e317f201c
  | 6, 4 => 0x4fde0d8b4fd09f734fcd89a54f02fe524ef442cc4e8ca6b34e8a104e4e2b60a64d5361564d3dcf844d35b9f34d08b90b4ccd68b54c7648644c6550d14c44bd964bcf77c24b225d2b4b0b17e04a5cfb274a53052349f1bf69494056d748facd0148e58c7a48deb89248d2974948766c3848354be1481e86394802432547dece7c47a379854795f7d5474451cd464d660d4644fb0d462f16d94622d06e4602fcc545f7fc1c45701e22456b3530451a7cea44ed975344b2fa0c448253924437563943cfd02243b89a5d43a5743a4396c3e043900046432fedd242f57b8c4214b4ca41f5b4ba41e6cd9641b41ea840fb2d0a40ddeade40d0de8940c8f13b40649337
  | 6, 5 => 0x5eb484ae5e671c3d5e4e12195ddc05fb5dbeadc75dad37865d77f8b95d6f028e5cb7d4ee5bf62e6c5bf4fbf45bbb23a85b9da6765b7b53cc5b71d0255b43f8ba5ad711ff5ab6fb955aa40cbf5a4e7d855a12d7a259e2d5b359617a58595c015858bcfd23589b9a1a57d10e3957a5cc03574e865e5738c896571d3cdb568d2d9a566c788f566049e35659f02856549b0b5602fb7755aa1a5054e6a31254d19b9d54472c4154418b1c540ef3dd53b79f14538ace9953756a1e53353561532475d052de306d52c3b2f352ba23355264c9a1523a04325220db5751f9fb6a519256595164ba37515fa61450fbe2dd50e4827550998afb506210e75047810c504483b2
  | 6, 6 => 0x729461e87289d0a072873975722046f471d3a2cb71bccea5713996b670dec19470c44dfb7030e9956fcee2026f6f1e626f118cec6dee4efd6d662e226d601cda6ceb68816c9bf1a16bf0de9e6ba2e3c56ac983f36ac4ea206aba7bd46a4412eb6a2e81196a1cc2606a110f236a10d72669a8de2169904ec9696da1ec6954badd6918c0936874bf05687463046868a1f46864e561680de50a67f8396a67cb503567801ac866761bde66427f5765a00b6164816ebd646bcd316341b5bf631bb44062c3f42d6284d2336240567961da81d361ad805061a85c25618b986d6162e5a96132b74660c081b760a1bfe55f4f8cd05f3c4d2a5f19c6fe5f0e4c905f07dd79
  | 6, 7 => 0x84bb1feb84acbde3841c51998406bfc783f78698835f29458349beaa8341e6cc833bb76a82f225d882e41c9182ddbc4b82b8500c8192eb9980e86ade809983fe808661d77ff0c9197f04645a7e84cf8c7e47a2357e43cc007de203ef7d9e80da7d9341517d5924917d02a9027c2cfebf7c19adc17bf653c87bebc7ba7be36d2d7bca27bb7ba536437b8a00b17b3832d67a98c0657a94e86a7a5fb4237a58f0897a54bee77a2752307a12c1cd7998894b78eb4ea278c7d28f7891b1e4787c201277b43efd76c4582a76c37fc8769fd834758c4baf7571b67174e917c374391d8f74297a2b73903bd37382d5ee7312237a7304fbc872f3ad0c72ef6dca729acbe5
  | 6, 8 => 0x98dbe36c9828eefd981681689807703e97942172972a7c9e96e098e796c4db059669206d96053d6d95da9f5395c71169958263799547b21e94f21d9794b1cd8f9478134194768f27933689f89309a0c392f9ae4291db2e5091c655dd9194019a9183dcd19180cfe591648d7a915efa7b90ed502e90b9639d902d5b0c8fdaa8568f508dfb8ec454608e8fa2cc8e5857dc8d7ea7078d59a8068d2a1b628ceac1a68ccbebba8c95f86c8c810a2e8c4adf738b474e318b3305c98b063f438aafc9a98a6367f38a58178c8a5041d089ff366589a720b0891bddfe88b703e68781cbe38746ee64870de19f86a7eb6186946032864aef5b863a88bf8620b41b85226f7c
  | 6, 9 => 0xae3adea3ae24c751add504f4ad75e7d7ad40f3b4acd99b96ac6d1b89ac32a2f9abd1fba6ab9e8267ab99d814ab66b3b5ab2fc2c5aa2a3532aa14d430a99125dda98398f3a9714ca9a94a4e01a87d74f6a87024eaa8636d96a85d3337a85c7531a82be5fda801fc3aa7828b06a65948dca59a6641a555097ea5395e22a4ca9a96a46b4488a43b8d1da42f1e65a394b924a308b889a2ac9ac4a29b3273a29af75ea24a70ffa19a29eaa001d8969f64b6dd9f62f4729f4bdc9a9f4667b09f1a8c4c9ed629319e41297f9e2dbe589dc78afc9d8a0a049d80f9859d4fe95f9d13f6189ce633969c7227e79af3624a9aab56f59a75c6029a3d5f0f99ad4fc198f57fbe
  | 6, 10 => 0xbf65cd46beacac92be4073e1be15a683bde10f89bdbc8780bda142aabd31a824bd28a4a3bd2750a1bd15572dbca206bbbc99a729bc558a84bc371945bbf07120bbe99ff6bb390764bb213088ba0f5725ba04a7adb9fa054db9ef37f4b9b32cc0b9a37b56b9695cedb9653685b95247afb931e345b8e2a8efb8d1ed15b8cdd008b803b851b7b15b21b5da9890b59b51c9b57273e1b53b688ab4b2ca15b42e0aaeb352f7ecb3009e7ab2f5cc43b28ea75cb23fb0bcb22b98efb1d2b0c0b1d0120cb1a27f24b16547b6b0b62913b09dde73b092519eb061798eb03ee8f2afb47eb2af5aa227aef9eb13aee8852baecd83d4aecbdfe5ae62d233ae52e5ffae4fac10
  | 6, 11 => 0xcf352890cf2c69f5cf17ab5ece7c5296ce5a5944ce385e7fcdefbaf5cdd98301cd830333cd736896cd42b059cd2f9a87cca5937dcc29f0b3cc145ee1cbc5a530cbb7367dcb9b8a30cb58071bcb4b1321cb150355ca9741c3ca67c116ca58b31cca535851ca1b1d52c9d2b41ac98fcffdc9683370c8bf4a13c89798d3c87f7a37c82d8d10c827eabec819d741c802f5cdc78015b0c7573f68c6a28804c66c8706c661fe3ec65894a9c4fa9fa4c4f23cc7c47628b6c4494e70c447d0f3c4229849c3e3198ec3b3b1e9c35e1693c345d1f0c31c6290c2c0fa54c2814172c18e4d32c0fd80ebc0c020cbc06bce20c060a091c05fca4bc002bf78bff96a1ebfb78c2e
  | 6, 12 => 0xdf1c4d41df008f5fdecedbbadeb80e2dde648a05de3eef08de3480bcde12dc87dd84c438dd580b4fdd1e109edcd317e7dc1127dedbe06c38dbcd1d99db7868cbdb312576db1b3d07db0f660ddb0dd160db07ed85daf4feafdaf27568dac1edd0da814efcda195638d9a47bd8d7e89202d7cdaa5ed7b11757d7a85843d761a86cd7533556d70008bad6e0908ed6d4e749d6d3e515d6af5112d666a11bd60f57f3d5ace93ed4d1b38dd4c63881d480a9add46ed2a2d43a869fd423d805d3a68fbbd37e4266d2555ac5d24da9f0d1d8ecbad1c5a1a2d1bc92d8d061f1fed03e9575d02b6f52d008b4accfe9c812cfa4d3afcf994254cf82a2becf57e870cf54d149
  | 6, 13 => 0xf4cfa29ef4c47380f3ff75e0f3803ce8f35752b0f2e41b69f23f7728f1deb6d0f1c09147f1b05e43f1954d76f1750596f144c8b3f0d7df90f0a6c26af09eb1f0ef959e75ef6b2279ee807901ee3860b9eddb106dedb5bad5ed29d796ed26dfe4ec956b82ec4582deebeb02a1ebacee1deb9e1ad9eb4100afea8ce801e99c175be95e0499e92f85eae9153832e88c3bc5e848b8b0e83dc180e75e9919e707d935e6d14e7ae68fcdb0e651ebf8e634dc25e5bd2872e59a4bdce561f964e54da7b3e526679de5219532e4db259ce458c67ce358849ee3435aa1e3188785e242f70be2035791e1d52d60e18d0093e0b33483e0b0c46fe037bd33df88a52edf5f3e80
  | 6, 14 => 0xff844943ff1fb4dcfee322fffedd227bfe88033cfe79435afdf4a2a0fd93ab53fd6c36aafd4c7e15fd3b5006fd286ec8fd0ce8b8fd03f230fc9650dbfc813e75fc7745b2fc6037e4fc42960afbf5197afb2f6e18faca5bb6fac729cafac0f34cfa941c25fa0ec233f9a0fc10f8c66e5bf86a8a06f809f59bf79af572f6eadddbf6807c71f61649e1f5d8855ef55cc843f5096424f4d94397
  | 7, 0 => 0x56404970542e9340533fba6052abbcd0529ce7f0524aa2c04ddb57304dbe27c0499b2c104715e16046cf47e0467551604297839042142730414a8770405c08203fa650703f28e3f03e0152903ddb4b703dc30aa03d42f3f03b1e82a038d424b037feef90371beab035871b40342ee7a0331cac6031b206b02d022a802a4c08f02a36d9d0263fddc02463e47023cbf6c0229321f02137a50020eb91801be086c01b60d1501b3c5c5019f51af019520ef018e690b0181c74d01766d81015f4010012d94cb0129179e0122554d01189fc60118105d01035fe800fb7f9100f8abef00ef500600bcc88900a8eff10048bc1c003aa60a002f482700247070001c45a1
  | 7, 1 => 0xc10da480bf1fbec0b236e970b2284d00b0d46330acc9fe20a61674a0a4e56090a49c2db0a3bf23b0a1c88f409f7460b09d41c9d09c81ff709baeccb097f4255097b206e0971ca1b09691cef09646595095537f9094b711c093db6800931d26308f2644d08c04d1d08a584ed0895d519088ec9d5088b9c370889983b0883b66b086df8bb0828fed708028ac807f0940f07cb813407c8d1c207c6446507a0920907957a08074e4c28073f358007344a21073325e006d1977a06d133fa06a947f10694c235068d4b130672c3e8065df0bb065b88aa0626d8910621f9fe0620bd3c0613f48205ee8e6e05d3351c05bda34a05b8ad5a05a5dd660584e5c60583d111
  | 7, 2 => 0x11418fe41117f30010fafe6d10c9a576109959ad108dfb00108cbea2107e292e1077ed45104dd56b10494ce70fe704c20fe10b760fd8b3870fcf05c80fcc143d0fb89c5c0fb57c4d0fb172a50fa21c940f9f8c4e0f78e0f80f66eb650f634f260f5e8c8c0f52f7e70f42e0220f27162b0f250b2c0eeac9300ed4fd100e8e44ca0e82fdc10e73d9ef0e68bc0a0e61175a0e5b61820e4dee2b0e4d53920e4468b30e41de8b0e29ee160e0b84730dfa82c30ded9b600de050250dde4b6f0dd55dce0dcca99c0db338d30d6a41550d4b6ee40d3c03aa0d37803a0d31a8270d2f75e70d16ec7b0d11308e0ce919930c8fcf4b0c7d955a0c4ef20b0c26e5a30c146945
  | 7, 3 => 0x184e84e31843d43e17e17fa417cf99f217cbc60d17c2485d17bee38a17bc20f01779933a176a6ff9176707ad1734587416fd86d616f1fadc16e4f06916c7550716a7a1ad168319a41682538b167ebc1d1674e95d165fb78c1656f99b1635ced6161ad833160e528215c5698315c20c2115aaf6f51585bdc91585b98815613a26155d1ba414d57a2914b7c4bd149a4ea11454aa9514498cb9142e49d61425a5261419704e1410a82113f695b113f3fba013eef65413e81e5613e34d8013ad7a4213602ce5135fcdb11357233a1345c7c513315a4f13181fe312e4a74a127d3d8e126f0f311231c29f1218d9d31194d57e1185825a1182c6e9115a8b5e1158bc8d
  | 7, 4 => 0x1db48e521da432d71d9a85901d64beba1d5b21981d3526381d2535041d1a31a91d134ea11cd3240c1ca861561ca1fc5c1c5f3cfa1c0377111c02e4e51bfffbfd1bf4b44a1bd07d241bb5a1481ba9074c1ba767941b8240731b77905d1b5aa7ce1b350e5d1b0c122d1b01564c1af7fe711af0de741adb9ef91ad088991ab708871a939d131a8dde0a1a8db47d1a70570a1a6b10fc1a528cec1a3d0b5f1a35d2ba1a331e701a2448241a1fbe811a0fd8341a0b4c3a1a09085a1a0397ba19f1274919efb073198257a3196c97d4195e483819570811194a9f681929eff6191d9692191c88071915a6ab1907eea118b812dd18b26e2218917f94186b8f5c1867f91c
  | 7, 5 => 0x22b12ef02284b33322804cc5226708832254b62c224a0743223fc74c220099e721ea349621da66e821da3c2021d6d25821c1edf7219e81df218387ed21701c682161cccc213b8299212bd5322125b1672112506520f9197320f8ee5d20d1d0a420b6d8282070a08e206d00e32039d1b2202b40b21ff874121ff253b41fec7aff1fd1057c1fcf4aa11faca7e11f90ec081f72fc451f25c4b81f17eaae1f020d2d1ed593121ecad99b1ec8cee61ebc9cbe1eb906901eb4212a1eab3bf91ea89fbe1e9a33da1e99e7201e90f7041e85d81f1e82e74f1e73f7591e69adb71e4ab73e1e1b2e8b1e0c97d61df4fadf1df400891df3a9141de04d2a1dd9276e1dc7c5df
  | 7, 6 => 0x2a20277c2a14a16929e3d32f29c9cb4929bfe79b293c0fd5293af780292d555f28e8dcd028d0b9a828c3a7c3289b7f93289b6973289037b82885da4d2880dc40287085772817f98f27de3d8227d6d48b2761c81c2726dd4727079622270591c126f3c2d426df5c3926b7a5be26b6092926a01525264e1b3925cd4ba525c7bf3b25b75869259918d0258388502572009525651281255eaa5025029ba324e5436124cde72424cb8b5524c4815c24be376824bc32c924abe5ea24a4de90245dbecd245634cc2424fbb62422aaa3241a1c8a24103ef623efb98523dff6a623daeaff23cc8ef02399309c2363757d235dd3e72305e8be2304dae022f84ce422eebb1f
  | 7, 7 => 0x2ed106232ea15e5e2e93e9c62e802b212e5969022e46958b2e28a2bd2e11824d2dba570b2db8ca292d7eac952d40691b2d1a98902d1928f62d189d522d15dbf32cf45da32cf1b6862ceec5e32ce4fe312ce31b062cd85ddb2cc710002cbfb75d2cbf26472cbc57412cadaf6d2ca409f32c9c92ba2c9aed5b2c56f4bc2c4735cb2c35d6762c2fa9972bf0eb492bdf030a2bb7e6892b9f72c22b93415e2b8962062b6d142c2b3e9fc02b351a482b3290202b2a190d2b2189222b20bb712afbe5a92ae3339f2adb479b2ad82ba32ad101ba2ac5b9242abf74ef2ab1acaf2ab0e0152a9ff2af2a9ac7da2a71ab6e2a71985b2a5f79ad2a5af2ea2a4db51f2a335b0a
  | 7, 8 => 0x358231293578c84e3576bc213574f6883564cd08355b4b1c353f367835389f973532e67c350e8d43350939373502d30834d143a234c730bd34b3dda734aeaf243457b9423434cfff342f549533f8bf9833c1281c33c0d8fd33b8069c33b2c29e33945ad233725b2e337098c0332ee49d332b6cf03326806b33036e7132dfd22e32c69f34328aacd032887c6f327951d1326889ca3260b7ac32559f433209779031eb022d31c427d7318eb2df315708a1314b3006313507a6312ec516311656bb30f28d1230dae18130dac11430da716d30c2219f309c69a1307c5741306461c7304cf6a4302a0ae32ff0c8502fb4080e2faa7f832fa0d4092f9ebac62f7e3c24
  | 7, 9 => 0x3c394efb3c2cf4da3c05e1c63bd23dc43bc01a9d3bbb8b303b9777a23b9517d93b6671ed3b62a3043b1437703b0ed6ec3b02a7df3af9bf113ae45aa93add98ba3ac40a993aa265f23a9cdd1a3a99cd023a8916763a75749a3a5836753a5731083a5377493a48df3c3a1a85c33a12271c39c2e4c239ad638a399560453964ff5d3944bdf93935d5823929bb1a391f6c3e3914fdaa3913ae5c38f9f1d038e99df938c12eb93899b8e13872f2083849e4bb384577a03821731d38019ffe37f723b837e2065137ac804e378ac53237808de0372a87ed371be02136c497c63661bf253651a62f36445c9135db239335ccf2f835cc150935c4726635ac22d835937adb
  | 7, 10 => 0x42334ca54226eed84224a1e64222f01b41c887f741c3487d41be98b94183d8244177f91141553246414e706240fd5c8940f8462740e06b1a40d3701140cbd03b40a16ab940811af0407b21bb4071516840557fc24053abe3400633023fed531a3faa646c3fa021c53f9fabee3f9c311d3f5b35893f36e8fe3f313b653ef2c9303eca76ba3e9bf4f73e8c7c4f3e682fc53e4191e33e2a98cc3e294fff3e24e9a83e22f7d83e066e433e0301fa3dfd3a643dd5f1363d7b3eea3d5db2783d4d45463d4cb9023d35d18c3d1bf2473d10b9f73d084ce73cdef75a3cc98e253cbb43653cb7623b3ca233863c83af333c8345b73c6977bf3c5fea2a3c4b2c0a3c43a1fe
  | 7, 11 => 0x472f49f7471f490c470552fe4702e8f446f8474e46f5e80846f3f1d646d9577146bc259e46b099304697f60b468a51ce466e17d8465ec409464f4da1463352ca462101e5460863bc4600bef84600690545e42abb45d63c9845bd00e645bcf4fc45a8584945a4de7d459ded53459b34fa459a7aba458c1b0845750b4045701e22456621344561370c452dec824516de6e451526ee44efaef644cb9f154488eff6447f5f9c44637b7c444a90b04434fede4430796e4421a80f441ced8e43f9671443f8662a43b89a5d43a5743a437f917b432efcf84328f2a343174d5442fd434042e11d4e42b870d042a809fe429bb670427439e5424c63d0424b72b2423d3c4e
  | 7, 12 => 0x4d8180284d5415874d2946794d2885244d20604a4d1a63024d19e5974d194e6b4d121f5c4d10dd8a4ced57874ccf2af44ca9aba14ca149aa4c9ad3b34c87034d4c7f88724c7de44c4c74d9df4c36b62c4bd380b74b9e16244b9331ac4b6fa6144b5a26174b550f714b3dd80c4b36c4a04b3060ba4b2460544b225d2b4afcfe734afc9a304aee95694ac781234aacdde34a97a0934a8e4a2649f3dd0149f1948249da573b49d837ae49c137dd49b03c2b49a0cb71495d70bd495a2b5d4926880b48c10a35489e7dbe4860daab4830af3347ef23c547cd22e347cbf93047c2ddf34798a982478cd2884787c204476cf968475adaba474faf68473a6d9247308869
  | 7, 13 => 0x532862f053272c7c5301c4ca52f219fd52d27e1452bc8da352b8d9aa52996d67528cf0845271f78f5270f6e452652dd5524b30b6522e478952131f6c520b52db52083abf51fb152a51e1ba9751bb968e51affe5e518ce16f514147d0513f899f51044011510295ac51004d2d50f73d0950f4e59f50d632f750d3428850d022c950bdb0b650af841c50a37433508bf3155073a025502599395013ea8550039fe04fe884164fcde3704fcc83ec4fbcef414fb750c94f961a4d4f5a6fd74f47ef4c4f3f67de4f25ad804efa29254ee29ddf4ee201a54edbdb8e4ebb8e4e4eabf50f4e832a774e5d1adb4e3c11704e2ff7f04e1ede624e162c9e4df19fb44da171e7
  | 7, 14 => 0x58c7437a58c2ef5958b5a95e58b2e66a58a7d39958a0143c589b9a1a5874c9ef58304ff05814ae2d58119e9858039e4a57f655b757c41e7d57b0cc4c579684d3578e7901578258d057607d9f5717228e5702d8b156fb2fd856f3747f56cabbf0569e151f565a3d77563a363756381351560409b255fdc57d55fd98a955eaa36555e3586255ca845455abb4085593c9de5593c31055825803557ef276556960a455590dfe554f3248553eb09b5539a68b5529dc495511610f550f9dbf550d9549550243ad54920a80546f02b95466d4b054617bf9542a9fec540efd8e540a7ccc53f8e5f453e05ed253db803f53bbb74d539e2506538571565359b3fb53561912
  | 7, 15 => 0x5da496675d6ed9405d4631575d317bad5d2de73a5d2bf11b5d186c365d1815015d13824f5d017f515cc5a5c95cc01deb5cb2738c5caba7035c90af7e5c8048ac5c4c78935c47f1045c30856a5bcd8fcd5bb9c0fe5bb7c6685ba41d8b5b96d7675b8b47325b7034a45b6d297d5b63f5ae5b3254e55b26af105b1b4a615affc35a5af399815aef23a75aeb2e685aca5d735ab8a9c85a9fbe915a9cf1fb5a96d7c95a799ce85a757c235a5f46385a5b59785a3cffa55a24f22f5a1effc55a107d755a06035559cbf0e059cb464e59cb15b459bf3e135992e51b597460c8596f80cb595bb8d459378d3d5929fb825916f36a58fc5c9c58f9f4ac58d6963f58cb1106
  | 7, 16 => 0x62adb27b62a89ff7629b960b628be68f628562b1627d29de626faee76245d4796241b5f762415fa3623465e0622d0e096213d29d6205d88361d9161e61c7627361b265a161a87c9561a59074617a36ee616dfee360e5b79460dd91ac60d6c19560d3573560a9d917609580306088d7de607ce25b6061a65e605c2bfe603fd012602ebcf15fecffb25fe54eea5fdec53c5fae7b465fa624535f8feac15f83829a5f6459b65f5016bf5f4dc09b5f48864b5f3975ba5f165cf25f13a1b05f0fe0325f0d19ab5f0b51575efa21385ee0e9d25ee0352e5ed2ab605ed1d7c75eab03e75e7bfcba5e4e7aea5e0a0e6e5df32cf65de69a595dd5ab705dd47c0b5db7a25f
  | 7, 17 => 0x69548d2469415288693e0e7b68ff83c268e6a22a68e6746468d267d368badc8d68a3fc9b68930505688509b6687c0e7168377a746821124f6802b2e767e20fe067d6a2c867d19928679c4559679a9a75677efbbb67796d5c676ae4a96767de4a67539f08673d759c670425a966e46e6666e015ce66ae5133669265f66673126166606e58665c40e96640f86d6603f64965fdfdb165df9c01659a57926506604864ef0a7e64b7656c6494341264770da46459fc476438425e6430b85d642996a7641e77476417b39363c6203c63b72ebb639ad294639a5bfb63631456633cbe4b632afeaa632a33a46326e6f96324045f62fec6b962d8cb5d62d6318562bc2e5c
  | 7, 18 => 0x6d2896db6d1b550a6cfa59176cee2f236cdf4af96cca26066ca5bfe46c6660156c55d0e46c4a4ff06c3019736c2278c76c1cce2b6c0ecbaf6bf616126bee9c076bd0be576bcc8d236ba70ca76b9d21576b9ca6a46b8cbb396b78b4ba6b58ac7e6b3af8516b2864856b21f2666af2f3f26af2ed266af0fd6a6aefe1a56ae8dddb6accd4e26ac987926ac5e7666ac4e77d6aaaf4d46aa9d6126a801d696a7bb2e16a55e1356a4b76f66a44ce196a3a5f1d6a2102706a161b426a0ced6c6a08220869f45ddb69de091c69dd4e6969da458569cae70769bc6b2669acb95069a8260969a7bc7269904ec9698f8f776985d502696f1b89696a340169658b746954d601
  | 7, 19 => 0x7370e283736b23c9735d3d7c734c9f76732cb951731d845a72fae8f172ec99f572ba3b1172ab5f4f72a089e9728f2aeb728af81772800926727f3775727d876d722f62307216aeb77206812871fe46de71fe05ed71faf0d171d3a02871afb5527152b6dd7147cec7711403f8710fb16270db175f70d5ec6770cbec1270be61217086eda0707dcbb8707653cd707543f1704a6590703978877032d0ab6fed6eba6fc2e55f6fc2e2136f9d17036f93c2616f7696206f6f1e626efc04706ee55b736ecf3bf56eac48236e991aae6e7696f56e74d7686e3433cd6e1abd2b6df347416df1abd96df0fec26deaba066da035b16d955f766d8dd8eb6d8340c86d567dbe
  | 7, 20 => 0x7acc1eb87aade3e47a9eb29b7a91539d7a6bf5b279fc07f679d94eb879c469a479716f92796641d9795d7669795af538790cff8978f708f978ebe05e78de9bf378d0df78786dfc59786a66567860e639785ddb12785978f07856ad97782718a177f91bf477dfd53c77d8b58c77d2564377cbd18277c666a7776cef3577540ede771e7005771e382077012f0a76d0c1e376bea11b76bbf7e376a9de0e76a8ae26768d3e1e76883f0f767b2076763587467607a4ff75c014537590c5d1758c4baf758859847579e848755f4484755e1631754f25c874f972b174f8aee274f44fdf74dd2a1a74898536747aa90c74730a657424f4bd73ff5c9c739f2b39738a87c7
  | 7, 21 => 0x8157242d8130b34b8128f3f3810ac0a180e6ef0a80a4e2c7806c43f7806943d1805299318032d81280231ba07fca39d47f89bf0c7f8349fe7f7cb5047f6c93bd7f21f4997f1dbf9e7f1a8fd67f0e00867efbe1d87eee8de77eeda02d7eed37017ede64a67ec9c7b37eb814087ea436517e9642097e6b005c7e62c7897e5eb0787e1ad5ed7e151cff7dfebfe97de203ef7dc7732a7da5dec27d9e80da7d87996f7d6b8e997d64f10a7d5b202e7d4a419d7d3d964e7cfc430d7cf9986b7cf70da37ca027e27c9f7e7c7c85f1297c42909f7c2395e47bde17317bd8a2127bd6da417b8f7e127b8055d47b79ec407b6ea85d7b3759e07b07922d7afac6a87af742e3
  | 7, 22 => 0x8738119c8737715887276c6e86bb989c86b04920869ca762865fd91e86519f6a86489b9786453eb98618a37a8608582185fefde185c3ca7585bbaa0485b2a22d85a4cbd1857544508574e5528573fcd5856e0b6d85079a63846f107b8467a9d1845b963e8453f5e7844b56f784366cf7842e27318428a1a9841e33b9841b45668401ad4183f6625883e6370c83e19bc583c5622483b647ca83b31a7d8394a9d48379d2b58363c3f68352a4868341e6cc833e3f82833dca2282dd11be82b6236a82b0af5c828f2ba3828b485b828ac9e3823fe56f823c15fd8232e66481f11e4c81e71ca881db8c7a81c8c2f4819c32b2819b4b0881704eb8816d22cc81573a69
  | 7, 23 => 0x8c0605448bfbe3e68bf16b828bdc7e198bd8ba188bd6858c8bd60d088ba664528ba351498b793b1c8b76bbc28b69ff958b67488a8b0551fa8af2be0a8ae474e18addff2e8ac1d3288aa2abe88a7535398a65435c8a47d7468a2f0bc189fb74e689f3be1789dea0d689dd480289c21aea89bf680789bbbd2689934ba9895dfe568952d794894e9e1a8945ac3a891c2945891b32c989148cd38904226888ddb23a88d6051288d4431e88b703e688b6d63c88ad1ada888486d1887a6e298869664f885bec338850b280883b20ae881a721687d4a50f87d2acaa87c248c387bd1ad887b698fb878a6a05878389bf8778745f874f8de987499d3087448818873c288b
  | 7, 24 => 0x91248d7d911bcb619119575790f916c990d96db890bda49790a76b7a907751c89061903f902965a4900e35ef8ff96af68fdac9c18fd08c178fc3b0598fa4fb548f96699a8f94fa008f69047f8f648a5d8f583d648f533e868f295bc48f215ec08f006ca28ee6b5b58ed0cc8d8ecf8be38ecc8e8d8ec614628ec451bd8ec351418ebe66648e902fad8e4b49138e46ca478e3d634f8e29d7d78e26e5f78e032ec18dff31bb8dda56398dc02d048db99b488da850658da284ba8d8425078d7869e68d3bd3218d145d498cf0a16a8ce0caf98ccad26d8cbb13f68ca1dd548c8473f68c839dfd8c764e5c8c6c29718c5fd6378c3afb688c1589408c0f8f5c8c095adc
  | 7, 25 => 0x977abe1e976c891397680ef1974a5a399728c2da971c539996e4c09796d013219677bd2a964ecda7964c72dd96134b2695ff77d895d69c0595cdd5a6959ee85895546bd095522fc3954c1bfa95225003950f352694ffe11f94c22cfc94acc952949a11839493f2d89492ddb29487229194603ffe9437e563941f7fc4941f45fe93d56e6b93d352ba93c41c0193a98caf939c8143938d5b47935241a49350940a93384e8a931f01e7931bfd9992f9ae4292e53e3792acd3a99291ef969281b4d3927e36f2927a6ffc9279fe0e9274a528925aa1b392427637923dff42923d794b923924e7923619c09228b90e922628d291ecb7d991ea244691d7069f91b813ea
  | 7, 26 => 0x9cee05e09ce83a339ce2885c9cdc8e519ca6e41b9c7f2c819c6d66999c3461a49c13384c9c0a3ca09bd4a9df9bab3d6d9ba8ca2e9b90be569b5bb1f19b5baa0a9b53791e9b3b06699b345e369b0132a19aeb76b19ad9e68b9ab8455a9aa70c819a8d7d6a9a4707359a43ff869a3d974f9a2873fa99fc5eea99c5d28899a0f400999ca1e99972845b99675f0f995d02aa9944d26b9937be1a9933d002991be7ad990e95b2990154d498f75e4d98f5fe4c98f04ae198c6cc9598c30bb098b790f998a2066198a0d984989a6e7d9897bb259874b75a986e80b79836ef269825ead2981060a6980dc99297fd6b5a97e6f80697e3684197b7e58a979421729781008d
  | 7, 27 => 0xa304b735a2abd7d4a26fa34ca26ac316a25d3cd5a241a4fda23614c8a214873fa1e7ef97a1c22db6a1bcf586a1b60c82a18ed7a9a17f0b7da16e18cba1492d27a13530fba116a24ca0e18795a0cfbfc5a0c15f01a0be116ea0bc3159a0b0d0eba0a63845a0a58af5a098813da093d74aa0855b69a072054ba06bbb55a04acc1ea03a73baa0195ee5a006866a9fe8dfc29fbed9729fa3366c9f7bf9f09f0c24059ed629319eb1c3c19eab00239e99c5e79e8fb9389e7b41be9e60f45a9e5912e49e58602e9e4ff7719e36b0469e33d4ec9e0d47ce9e0665df9dfb72369ded70949debb0569ddf60659dd4a0cb9daa7bcd9d8d66309d4e037f9d1c0c8f9d185a18
  | 7, 28 => 0xa9907e58a9851227a9744f92a9536d8da927f774a917ebcda905a2eda8d0e661a89c906ba888922ba86f31f2a86de80da837e8f9a82101fba81ce379a7ff01ada7de7870a7db6d6fa7ca4bdba78974f5a75ec7e1a75add60a73b78c7a7352dc1a7147ac5a70aed3fa6ff0d79a6bea662a6b0199ca6ae84b7a699bdbfa672bf8ba65cb2a4a63f4fafa6375980a61a7f4aa5ef34eaa5ecf5e0a5d62380a5cfa42ba5ae4bb6a596fabaa53f8738a50155e6a4f94880a4d4300ea4b7b929a4a067c7a497a2f7a4900469a4484375a42ac53aa427599ba4234630a3f6f2dea3f6d802a3f3bc78a3f3a3ffa3c6d6c3a3b71eeaa39c9fa5a361e8daa35bde4ba3569a00
  | 7, 29 => 0xafb5dacfaf9158dcaf81c9c5af7e5c2daf0ce2c6aedd696eaec114e0aeb1faadaeacd1bbaea402e0ae732135ae603738ae448bcfae43e66cae40f7faadf95653adf473f8ade71943adcd7a96adbb5be8ad8aebe3ad7986faad74bff1ad4fc582ad433354ad3a5d5bad31ac4fad1aed5fad13ee5aacf4fbe3acd6670dacb391a9aca5b365ac8550d0ac584a90ac4fc60cac08d977abfc1d0eabf9e0bdaba7945fab94a992ab7b52adab7128a0ab377bdcab1cd5c8aaeb53bdaadb85f3aad1b77aaab8de38aaadf602aaaa4cddaa6547cdaa5a900baa452991aa303209aa0b2f28aa0163e3a9fd964ba9ce7a41a9cb87b4a99fc019a99d6bb8a9984c37a9925c3d
  | 7, 30 => 0xb6358400b62da85bb62871f1b5ff4747b5b77e2ab5902909b58b1f69b581834bb5784485b558942eb53b688ab533f09fb52bb7ccb4ddd1dfb4abb72fb4868a20b4603763b40748eeb403b48eb3f02373b3d5dde5b3c24a54b3aebd22b398d7d8b3842a74b36c0fb2b3686ebfb35e9826b341a868b320141eb3156a73b2f9fb01b2cd5eebb2a359d7b299699db28f99edb27ab3a1b275c1e6b274a0a9b23ccd8fb1f7fbadb1f1e989b1e9f931b1a60c98b19c21f6b1838f47b177d426b165fce9b1612315b106867fb0f7f7a1b0d183e5b0bf6537b0a65fc3b08e7f29b08e6291b086c2b3b044ba39b03b1c5faff0b358afe9653dafe1cd8bafdef203afd5efcc
  | 7, 31 => 0xbb5f66ffbb49c479bad421dfbac6ac71bac15411baa8cd21ba9d244bba879279ba606b29ba506113ba2cb096b9cd3fe6b9b21282b9a82248b985498cb9852cebb978f1bfb9720104b9695cedb954389eb95247afb91f90c3b91232bfb8e8478ab8e01286b8b56134b8b4c543b8ad8c6db8a2641cb8a23c8fb89bc33ab8997bc3b88ec8b7b87a8bcab8750d6ab8679c3bb8610c11b839a3aab82bb7feb80431b8b7fafb32b7f96484b7da88b1b7d3b0e4b7d0812db7b15b21b7aef41ab7aa7e56b7a8f6efb77e2effb76d77dcb760e134b75e26bbb749d50ab7401fceb737b8cab6e02c80b6d4d8aeb6c4937ab6af85aab68b64efb66db2f5b645a547b63e8ff7
  | 7, 32 => 0xc4278cbcc3f04a81c35d868cc35cbd48c3101f35c2f3dd45c2e7ba3dc2843e95c23ae845c22b236ac1de7afec1d21335c1a1f633c18ac36bc1732924c157bd32c1489010c124aa0ac10c93d2c101672ec0e7a473c0a94172c085c7cac04efcebc02871dec0178e5dc00f909ec0033078bfb0bb14bf8fc338bf894475bf851e63bf48c4b4bef99761beb770adbe4929dbbe381453be196fedbde508e2bde10f89bdcd0c10bdbc8780bd8f3857bd5c6ceabd569d44bd3004cebcf98975bcd65278bcd2f024bca05ad1bc91f5a7bc7ca571bc4e049dbc1d1430bbfcd59abbf07120bbecc5edbbaadf54bb9f5d81bb92d206bb806acdbb7c85dabb6bf353bb6714ab
  | 7, 33 => 0xcbf05c1dcbd6d1cbcb877e07cb7d8f0bcb7d4e04cb5b9707cb5012d4cb4b1321cb3a78bdcb349801cafc3a61caea07e8cabe2c2bcaac0d7dcaa8f2f0ca9741c3ca802be9ca2b492bca04774ec9f3d846c9c45eccc99664fac98e47ffc93615f1c8f98b0cc8d5c14ec8c9026fc88c5676c854f1bac835b086c825829cc81b12f1c802f5cdc7f170b4c7b58e37c75c52b8c758fffbc72a8082c722d832c71fc81ac6d9a3e1c6d90c65c69e7be3c69c512dc690441dc68acfd0c64c00a3c6303997c629c73fc5c197f6c5b84604c59dd157c599a974c57fd30dc55fe387c50fba8ac4f3c18dc4f17c22c4d7be61c4cca2acc4b98e87c4828b8bc46ba281c449940c
  | 7, 34 => 0xd342f70ad33e04d2d32414ffd30cb086d2d954e0d2d79b92d2d4b27bd2c7c583d2b65212d290fa21d28c47b6d271ba71d24ac501d23c8d64d22718d9d21d77dcd2098388d1ddd35fd1cce4d6d15fd15ad1566dadd1401ae4d10ff778d0f46623d0eed897d0d31777d0b92cb0d0b2fbe9d06fa9abd0649f16d03fff4cd008a737d00843b7cfe93710cfd785f5cf73c5f6cf65523ecf5eaabbcf355582cf352890cf17ab5ecf07a581ceea398ccee55a3ecedaf033ceb74facce9d354ace8368cace6b0b63ce5aae32cdfb0190cdefb0f9cdc8ba32cd6d5593cd52d7cdcd4803e3cd43454dcd359d45cd1efd67cd19e6bdccffafb3cc86101fcc6e980bcc67d89b
  | 7, 35 => 0xd857c640d841a5abd819dcfed7fdd228d7f5b952d7f17e9ad7e768cfd7db0a89d7c698f7d7b6e0f7d7ad4458d7899138d7809995d7806269d7539f65d74112a8d73f0427d734ab98d72eec8dd71f4540d71460e3d7120514d6ca8d5ed6a89613d6a04de8d698d3ddd687bc3ad6827ea1d65e32c6d65b2656d64054a2d61a90f7d5d51448d5ba5b61d5b2be20d5a576d8d59f3e98d57f7a4cd558a97bd54daf68d5443201d52a553fd5220327d4f0f799d4e60e6fd4d98ad4d4b0fdb3d475a5e5d454066cd45296d2d44455f0d43a869fd430d163d41e742ed41890d1d40a27d4d3ff0dd7d3eac63ed3c51035d3b5450fd37f1829d36c2b26d35f5289d35944db
  | 7, 36 => 0xde3e9d1bde3480bcde1706d8ddff65f2ddbfcb30dd8b140bdd5c2e0fdd580b4fdd31dd94dd29ad5edd244168dd193586dc8e32f7dc851221dc7a461adc79f60adc6bdf6adc52b190dbf3b568dbebff0fdba90328db94eee6db39e041db27b5cbdaf3b57ddae88803dae3a970dacbcc35dabcacbbdab95c9ddab5fe11dab10399daa45531da9ee4ebda9b71c7da803c01da7ea9a1da5e734eda53f26ada4931d4da2fd49dda24cbc4da1a19abda077b40d9f44affd9d3059ed9c9159dd9c6cb2fd98f9349d984ba31d9799befd95b6233d959f241d94804e8d8f58235d8efac19d8ec8c0ad8ec627ad8d6d0a8d8d63aa6d8d386a4d8a57436d8910bcbd88a9c10
  | 7, 37 => 0xe4966ad9e48f5f95e4844c2be46bd641e458c67ce425a3ade41a242ee40bfd58e3e26edde3b83e5ce3b79e65e398d376e38f2d78e37f5dabe335bed4e3245969e3106e12e307bc93e2f73a11e2f59de5e2d1c9bae2ba2073e2a3a791e29557f5e28a04cae22ca416e1f35799e1e47322e1cb28dee1b9431ae17a3a08e173acfee1560784e1469ddee1431b74e12ddecce12a643fe102d5cae0e4ad7be0dc783ce0991546e057fc0ce0500651e04d6edde0448e40e03bd2b0e032063ee010dfbadfefc40fdfb96348df99d6a4df604d6adf5c7fb8df382235df130c3cdeec8b08deb9fbbcdeb1fadbde9849e3de7f93e3de5a11f7de53bb01de4dbcd2de41b497
  | 7, 38 => 0xea20e6d9ea181b8be9e08265e9cda674e9a376e3e9942c9ce985868ae984f115e97494e8e96f829be964c3aee95e0499e93d90ece91476c0e8c7fbc5e8a78d9de8988455e8634e53e84b73e1e847af82e8391ceae8336057e82b1c81e8197b1de818e661e811424ae80761dfe7eb30e7e7e7ce24e7e58adae7bc1e00e7baf5ffe76c92fde7464db5e73ba6c9e731742de72b167be6e489dbe6d3c175e6cd35a2e6c8900fe6aded8ae69551c9e65bb776e6417406e6341ff9e62b425de626c786e604fcffe5f2c308e5df7113e5b41e25e5aec729e59a4bdce55cbfe8e54e6e14e549cb3ae5419b8be526679de50cd6afe4c24696e4aea01ae4a7316be4a63fcc
  | 7, 39 => 0xf0029d09efbe885fefae6c75efa703a7ef95be8def7db586ef6b2279ef57b8faef35bc87ef2e9b0fef2c4c96ef17654aef015542eee8ad45eead141beea663e9ee8f3d7bee894606ee5cbc09ee2ae944ee12c54dee091011edf34286eddbee4dedc90ab4edc3c90ced8d83bded8ab639ed6973f8ed41d198ed27dc13ed26731fed19da12ed105b43ecf958ccece2a26cecc5cb2aec99ef6dec87d0bfec83f7cfec72facaec6ceab8ec4ae460ec41d777ec1226f1ec0e5b5dec000843ebfd1c1ceba52384eb9e1840eb9304d6eb706397eb5bbcf8eb44c916eb076764ead8cca8eacca4d1eac36ef1eab44034eaac3b0bea8b3a97ea5edef2ea4d85d2ea3d9d77
  | 7, 40 => 0xf7061881f6f4ac3ff6f4507cf6f0fbb0f6d76149f6d37512f6c1cf77f6b5bc52f6a9cb55f68f2ba7f68e4a3df670f085f66671a5f61649e1f60f6f16f60c94a5f5f16f3af5e05daef5dd3d9ff59e44bdf580c78bf542c7dcf5303f75f517e2e5f50dc04cf50ca84ff4f72eedf4b893baf4b303e2f4a423e9f4a1f9dcf48ea279f46a7c83f469dc77f4668ff9f4081177f3eb797df3e6b4a2f3dc3983f3caa704f3b7051cf3a8a818f3a77070f3733036f367d1f7f32a4c71f27b317ef23f930ef205c88bf1d95b6df1d10e6ff1411580f1350785f1195156f1160c4cf101fc6ef0e80b01f0e4d49bf0a4ef4bf07b02c5f072ab7ff05ab396f05897d3f04f03a7
  | 7, 41 => 0xfd43650bfd05efccfcef1659fcec303afcd69e68fcaa14ddfc7878f8fc510e04fc434d62fc34fec9fc20dd5afbc7748afbc38f2dfbc1bc8dfbbcb1d0fbb3721efbadfa39fba0a51cfb9c1d90fb88fb78fb71c623fb50f6a5fb3e6e67fb2e4632fb185e60fb152cbbfafd96fafae88890fae284f3fac3d065faa3a2ccfa33b007fa338982fa218f09fa00f519f9dbef63f9985f69f97a29b6f9554771f93c1476f92dd199f9042433f8b07366f895c760f880c6d4f874971ff85d4df5f84f7ee7f8037aa5f7f54a0af7c46fa3f7b1d95df7a84e94f79cbb55f7940a2df7813a1af760f6a9f75ed51bf75b3d8ef75095bbf739e369f72ec109f7239106f713d73f
  | 7, 42 => 0xffff0634fffd9e4bffdb729fffb86463ffb3f673ff99db15ff945926ff86098aff844943ff6fc038ff640b3dff2e1a43ff1f3eceff123350ff083ac1ff0402b5fef2921bfedd227bfe971ab2fe7e7e7afe6faf54fe69f639fe55b94cfe554becfe534461fe1d1863fdf3875ffdf0164bfdeaed64fd9d02e8fd90ee05fd6ada13fd676c26
  | 8, 0 => 0x133606d9131d3b5412d88d1712c7ac7e12a036a6128177ed122bc8a911f546a611c9fc5911afac1a117fcfcb1106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719109989db0f52f7e70f1c517e0eb2ba8a0e62c7b30db6ae630db3a33c0d359d660d2e3d660cf6d6570cda57470cd4669f0cc838990c56f7340c11c00d0bedd9ed0b5d6d290b203b970b15b6280af1fed60ae68dfb0ae213d90a4a180909c8d28f0907828d0801277907f0d02407852a5a075d3abb07540f0805a02dba04e56c6204be9b5d0451cc9a0426a5410402104d03e5727603490f6b0346c6ec02f5fddb019bcd0d0185e19d01737d880122554d011dc73700f26ece009cec3f
  | 8, 1 => 0x273fec702639e61125e008592563fe192547379b25029ba324f1d90e24923197241a19e723fc0e4423d4986c23937e852358f6eb220a9a9b2209c14921da3c2021d460ea21a9023c212bd53220bd10b41feb40ca1feab86f1fbe639e1f505e561f28e87e1dbf2e791da0f8bb1d43fbd41d42c60e1d22f2e51d0c61251c91f0b51c1160c61c02e4e51b9b06e31ad3e37a1a4426601a28899f19edd2a919b15e6819959b0d1983ef5b194eea6e1917953718ed5c0818b98c20186b8f5c18097fbf18035660179ba568174164871703b38d16c885cc167ebc1d167506e1161ad833155b070714c25be7147387c814445611141f8fdd140ddc3213ec0a3313b478a2
  | 8, 2 => 0x42a809fe41cd32dd41a234a6412582f0411da5b740fd5c8940f62fdf409e34a4408d4406400015073fd242ec3fc0243e3f521ef63eca17bc3e0da1cd3e0800243da3a9703da141243d88f5423d0bb5b13d084ce73ce7d84a3c79d3023c05e1c63b9517d93b6b92a33a97ffb83a4a87f937fc88ca376a4f6936aa157735e8537e35db23933578c84e352b3a5934d1c21a34bca48e33e83ed83387c5c433833edf33513a6032c96d1e327c9e7a3265f79931c32ec331b30d7c313507a630b17a1b30a9414830a6803d2ff1212a2f1583e82ee5f83b2ea7d59d2dbb214e2b7a0cc62b5379482b384c9529e93d172990644b293de1852900b4f728f2496d27a4a978
  | 8, 3 => 0x564fc878563d6c9d562852a055b00d5b5400b90d53fc1e2653fb90b353e9ff7853e3298153d9433553ad13b652c6dafb52b2351452377d0751529dc45123e0195111b38450d632f750c1bb7d50ba5f8b50a840dd509f8ca3506e3a1a505960925046c4424fed6a864f4e6d214f2308104ef5be6c4def43ed4d8180284cfebf194cd3f7294c8d80f44be20cd84b8b4c2a4b550f714b0d46544a93910d4a0c99e049e5240849dfd6194937a4af490e14d748be36e9482cc71147e5621747aec13b479295b94749554c46d9577146cd9c50465f78f845c57163458b6160455fb1d0452bb7f644ea48904433319843fdcee443cb0728438a0115436b49e542ed440f
  | 8, 4 => 0x6be3cd786afb3f026af4746f6aeac5db6ad542766a801d696a314b076a0e5a806999900369904ec96986998d6952e2d9690b8184690b0d3967af13ba67360e8c6722ad00664a2e4d6608c413655e0be1655be55d64ede01564bb1a686430b85d63e020e463ce0236630363cc62a89ff7621b7fc5620d6f8d61fe3406611f6657608a602b604bbc7e603fd0126013f4556001d5a75eec2d245ebd6c475e6214035e4f53365e4e7aea5e471a635c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b919bb95b7badac5b1760205ab5abb15a9a33625a24f22f59bf3e13595bb8d459428c4e58652e3d572b3dcc56cff38d56cdce4e56a65876567ab1f456713ef9
  | 8, 5 => 0x811ec7de80b1852280067e947f1e4fa97e67abc27e2a903d7dc3c7c37c40e7c27c3a52057c1b05047bdc910e7b7c8fb07af98ef17ac297f57ab727867a5bb7ea79fc07f67937382478e4f5a2773a3b4c76cf8eee76b73a4776abcfae7673e45e7651891876374ac775a337077596bf2d75910ad37584e273749a204b740279ad73f742fa73be14ec73a4843a7391a15173793d24735a86ea733d135672f58c2c71e3fb2171cfbe3471801e44712a2db9706ffaba705b213270519bba70227bd6700149d46fef2b266f9675c96f653f376ee55b736ea16f056e3ca8b56dad8e6a6d97aec66d16df326ce0bd3b6cd46e566c96dad26bf88c416bf5ec266bee9c07
  | 8, 6 => 0x960bbbd995feb81b95cb9afe95b97c5095a7016594ffe11f94ea215094dbd1b49452b81d94213f909406f9df93494f899244de83923c767591ffdd0791505196913e368f911bcb6190dec3a2909436918faa1b9f8f9730f68f0252678ef8c9ee8ed4acb68ea1b5b78e3118c78dbf9f568d4f66ca8d452c7b8cb80d3c8c8fab938c27a7848c0b847c8b659dc48b3625d88b3305c9895dd9a188c8f86088c3fb8588a3b6dc881c49d687a8462486bb277686ac8c48868acfaf867440dc861b4d8585823cea84fccbd184d2c17584d0ab2d84135e958402ce3783974926838f9fac83490ab08319913682fc96368260f229824f20f6824ebd7681f4635f8129707a
  | 8, 7 => 0xa91c00b9a906a98fa8fc3611a8aceb64a7697e48a7420870a70cc526a6ea9da8a64e8b36a648124ca643b4c5a5ef21d7a5c5513da5938a8ba54e664ba4c9dd97a4c92733a451de4ea3d3d878a3bd12ada2729855a26835d3a1ea2ffda184c90da12b7e51a0bdc985a08ce91fa0643912a05927dda039bc45a022680c9f9b20929df24a1a9deb9d439de491ff9dd97e959dc6e8679cf9c3bc9c6b500d9c26fc249c08a19f9bed4a379bea8a5f9bce994c9b237b579b0e75849a8d182a9a80d3c49a7f96a99a31aaa69a02cdee99f9d8c3999e3acc99661cd898c8770b98a7fe439825ead297b3be839790a9e097181da996f519d9967edfc8966e67f096292136
  | 8, 8 => 0xc09467eac08ae272c088584ac026c9e4c02126d4bfb0bb14bfa320febf942fc8bf75efa6bd95ab3dbd880469bd541193bcc844cbbc41653bbab4727abaa031c9ba7a062eba53eca2ba11faf3b9fc0058b9c192a0b97ac3e0b93140c9b9046fc8b8db3bf4b8b93da7b806c79fb7ba7b55b7acf0edb7aa7e56b6e02c80b6b375dab65b2236b5f481dbb5c668b8b5bdd37bb536f93db41a71fab3ef6d88b3c7f7b0b35ff266b25ec8e9b1f1f8aeb19f34c8b158ad0fb14a7c74b0b62913b0b06ff8b0316723afe37ca7af7aafbbaf359018ae6ff2a8ae5dd3faae08364cadb8d1c0ad70b361acab5189ac584a90ab8e1314ab75d046aa70fe3da96bd003a92e1f67
  | 8, 9 => 0xd71460e3d7000549d6a4388cd6363344d58f793dd544585fd4c65289d4b4a79ed45050ead428db12d3f12e28d358ca24d2b37aa2d277431ed271ba71d1c37e0ed118e234d111535ad0c3bd27d0bc3a17d0ab1f49d09be3c2d03a22d3cf7791e2cf54f589cee4c42bceca0d03ceb7c1d8ce16f6e3cdef810bcdc8ba32cd79adfbcb884e68cb694c08cb5da1a9cb41d630cad7f953ca965058ca94fea2ca93785dca8c625dca1e5d15c9ad816cc92fe007c90dcec6c88323f1c87c4895c7b80108c76b3ee8c6dc9e7ac66c1ee5c6579413c6457565c5af49adc5547d17c52d073fc492f2f4c33bcbb0c3101f35c2d474bfc242cba7c2157f87c11b76cfc0edcc81
  | 8, 10 => 0xedacebaceda087bded71f1d3ed070007ecf3ebfdece124ddec58a0dbebf3dd49ebeba476ebe13684eb6b0ca8eb5bd121eb5881baeb406b8feb1c83beeacf38b1eaac3b0beaa4dc92e95ac8b5e8f3ed30e8a9e5dbe892c0b4e76e1fb8e7125d9fe6c3db03e6918e0be62388c3e5f93c5de5856fa9e5563db7e50d18f3e44ff14fe4386609e337d007e286305de27df1c3e2182b15e1f09bdde1c02f6ee0b0bd65e03fa7b4deae0fc1de7c5035de139a83ddf5fcc6ddce86eedd44ebefdd21c15adc5b1b28dc06615adbe0235adb2c04c2dae1e332dab6ff36da5e734eda025fd3d9e2caf7d99ad6ebd992242bd80e38fad7fdd228d7ca020fd7c1c93cd749a837
  | 8, 11 => 0xff89d50dff652815ff33d146ff123350fee14d72feceb7ccfebb539efe5a0e72fdf7bd66fddc089cfd76da79fcd4c3e5fbcfa734fba0a51cfb8cf931fb3c38d9fb1f7172fa359d84f98cef47f8efc2edf87f3071f879cc89f8437cc5f8037aa5f7fa7a3ef7e5a0b6f7e1aeb9f7a272fef75ba0adf6b22f67f6a010b9f5b49804f4ed8e48f4da989ff4c886ecf46969daf452118af3f2f90df36e4cfcf303e5cdf29bf981f26d989ff2084b3af198da04f179c596f0715766f071128bf05ab396eee8ad45eecba126eeca28f2eeb98278ee9a4055ee18b783
  | 9, 0 => 0xc708d5a6c68acfd0c43bc065c0a94172ba47a138b158ad0f9437159c8f8b65ae8302b3d669904ec94e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x210a09906019c05841101004008429884980001484310d30000000000000080042016320c000064228649805741a314c44018c130208808039c05841101004008428264180674164310d40100230649906000062115310c00000000000002001484310d300002286419260000000000000100084298849800000000000002000000000000800620d5410c0000a621084980500d810485401002908621a6015d069054110040084190869801011435041401001908a1926000000000000009306c082202008000000000004
  | 5, 1 => 0x3108a988600004214c424c00000d2106418067416300c1401ae834208808020032108018c0000841908498000000000000020019064a10600d825441101004000000000001800c842085300eca000b202802005210c434c02ba0d082202008018835504300
  | 6, 0 => 0xc208000000000000800000000000100000504c8200000000000c20400000c8018800000022a621000004025041301000000000000800000c4314800000000000002000002140e20000000000242040000114214800000000c0910000000214842000000064212400000000000000c00000000908100000000000010000000000008000000a420800008c88209180800410180a30100000001082000030515300c04000000000001000000000000200000209884020000114214800000d082201808000000000004
  | 6, 1 => 0xa421a4000000000018410000000000002000d503881301000004a01c40000000000000000020a888698080000000000020000c6a08260200000000000000005218869808018043501301001aa4a082602000000000000c0000000090820000000000004000008a1924000000000000010000000000001800002140620000000000000020052500404c040000000070820014502901301000000000c20800000000184080000000000020000000006102000000000c2080000108214800000000000001800000000a104
  | 6, 2 => 0x82a21826020000000000010000000000002000000000a10200080208246020000000018408000001403100000d50088130100000429084000000000018408000000000002000000480a2000000000000006000014c424800000000000001800000000e102001b20b08260200000d4214800000918060980801143544130100000000142040000000000000006c082429808000000006102000000001c20800000000000000000000000018000000000004000000000c2080000085210800000022a051000000000084100
  | 6, 3 => 0x44a0826020000000028408000000c84100000004340620000000640144000000806038c04000002c641000000a104403010000000000008000000a048800000010a0710000000001041040001c011026020026416104c04000522a6018080149300c13010000000000000000010c43480000051806098080000000000040000000000000000000001841000072286098080000000000040001420824602000000000000c0007128209808000003908200000008681c4000000806038c04008281482180800001540a200
  | 6, 4 => 0x142040036041048c04000010a051000000000000002000004280c4000050540214c04004a882201808000000000001001b02088060200000000000040040a8042980800004200e2000000000000002000000004840800000000000100000450c9200002302081c602000000e018800000000000001800855108130100000002082080000914304c04000012807100000000000000100000000000080000000000010000021284100001183548130100000000142080025441100c0400001a84290000081450c1301
  | 6, 5 => 0x6410840000028d4104c040000000000020000000000004000000000000400001153108000000000000010000012085200001b0a29026020000000000008008a1a8429808000000000004000008400c40000000000284000020a8042980801844548130100000000000040000148434800000010807100000981044030100000000000080046041008c040000290629000000042109200000008a0924000000000000010004c880071808000e5250130100328208246020063115204c04008a180609808000000006104
  | 6, 6 => 0x4290840000310c5204c040000000000018004145085301000000001c2040000148314800000002c84100000000000000400292031826020000000028410000019003100000000000a102000240301c602000000004841000ca082071808011810440301000342088060200000d5028800000000007081000981041230100000000142040000012018800000d1aa80180801414508530100000a099040000000062108000000000000010000000006104002320b0826020000000018410008a804409808010110500301
  | 6, 7 => 0x2306a8826020000000018410000000005080000062504130100000000000080000000048410000001484100000000290d200000006a10a40000000852108000000000090820000000000001000040301c602000000002841000000000000100000000121040000000000006000080a038c04000700c40980800002140e20000000000000040000000048410000000007081000002148420000000640244000000812028c04000000000001000d425041301000046298860200000000284100000000050820000043412200
  | 6, 8 => 0x2082080045494104c04000000000002000000000a102000006aa084000026440038c0400000000000200000504c8200000000001c2080000000000008000020a821000000003806200000000001c2080061141324c04000022a62100000000000e102000040901460200000000000080000000000008000201881301000004280c40000450d4104c040000000000010010d5050c30100000000000080000094048800000010a0910000000320c9200000346aa0060200000d421480000002108490000114018c1301
  | 6, 9 => 0x282091926020000084028800000000009082000000000a104001302081c6020045406204c040000000000020010c1050d301001b0428046020025402100c0400000000000080000420c82000000084a10400000590c434c04004a902201808000000000004001322081c60200000000000100000000030810000000000000000000b1024020036416104c04000c8a8071808001a41504301000000000c2000000000028408000019086900000000000e102002302080c6020000114314800000000c051000000000000004
  | 6, 10 => 0x428144000003812204c04006a128209808009510440301001302080460200008d5400c04008c28a409808008135500301000004210a40000000c802880000001a84290000000000121040000042908400000000004840800a228a609808004150085301002820110a602000000a320800000022842900000000000000300000000000080000000018410008c9a8031808000000000003000006a814400000000000000c000018862900000000008410000000000000040046416304c04008aa2820980800000000a104
  | 6, 11 => 0x230208046020030041304c04000000000002001181048130100328208246020000000000010000010a09100000120088130100000000000080046416214c04004c88220180800000000e104000000001c20800000d4214800000000000000800005310920000000a20144000041441410c04008c12a2098080000000000000000000000004000010821480000ca10a07180800981041230100024030146020006454008c04000000007082001181040e301000008220a4000000812038c040000000070810018835441301
  | 6, 12 => 0x4000000000000800000000000180000000000040022a091026020065041038c040086a8286180801181044030100000000042080000000000010000d18a6218080000000000020000000208208000014c424800008c28264980800003508520000228a49826020000094018800008a014609808000004806200000000000000600354d4008c04000010a8410000000058c820000000000000040000806028c040000218869000000000000004000040501c6020026041100c040020a2a601808000000000004
  | 6, 13 => 0x8a18a400000000e2108000040a8042980800000000e10400000032104000000006310804000000009082000000000e1040002462988602000000000000000a280c40980800000000000200000000142080035094104c04000000003082000000000000200000000000080000012320800000000000000000000000a102001a84a882602000000e420800000000007081000d4018853010012a03080602000000004841000052282098080000310c5200000000910840000000000000040000000820820018c45441301
  | 6, 14 => 0x429084000046041018c0400ca0820518080012018023010000409014602000000000000c000900c409808000021412200000006aa08400000014c414800000000000001000002140620000230a298260200028c5310c040000190031000000000000003000000000000600000000284080000192841000011435041301000b20a00c602000000001840800001aa05100000000000a102000240301c602000000000000000002908290000000450c520000000000000060026041018c04000b218869808000635500301
  | 6, 15 => 0xa09904000061149404c04006a024429808009504840301000000002420400001142148000000228429000000000000004000040301460200000120188000000000090810018c5250130100000000000080025441100c0400000000000180000059082000000084a1040000464d4204c040000000000020000035049200000000000000600000d4008804000000000002000000000000100308a4a02602000010d4208000000000820820000e0180a301000000000000400001484148000000000050820000003812200
  | 6, 16 => 0x310a2982602000000a4208000000000050810000000000002000000001c2040000006028800000000000002000000000610400130208246020000114324800000001c051000000000000002000004a0244000000000000004000000003081001884544130100000000242040026041100c04006c882071808000000000003001322082460200000c83248000000000000000000021484200000004a02440000000000000000000000000008004150085301000000701440000000000000080000000000010000000000003
  | 6, 17 => 0xc2080000000000008000022a0310000000054062000001c8a10a60200514c0304c04000029082900000003540a2000000000000004000480a038c0400000000000100000000061040000005190400000000000000400001aa821000000000006104000006421a40000028d5400c0400000000000200118104403010000000014200000000e0188000000210641000018435481301000006a10a4000000000028410000000082082000d910402301000000001c2080026415018c04008002c809808000045085200
  | 6, 18 => 0x8621a4000051500404c0400000000908200000504c8200000048a182602000000000000c00809aa801808000000000004000828a182602000000001841000002106410000000000000020000000000004000000000000c000108207180800005210d20000000000000040000148414800000000009082000000000e10400000000142040002914104c04000021042100000020480a301000000000c208000014c4148000000000000010000e450c1301001b22088060200000c82148000000000050820000000000004
  | 6, 19 => 0x1b04a882602000000004841000002284290000000000000000000082a08400000090c434c04000000082082000000000e104000008a192400000011421480000072008098080000324c82000000086a10400000000000000800ac0246098080000320852000000007024400000090c434c04006a1aa20980800d85148130100000842124000000000000000000708220180800000001210200000000000060000000000000008a128209808000003812200000000002420800000000484080000000050810000035504200
  | 6, 20 => 0x800000000000080000014031000001a35041301000a82a8046020000000000000000000000001000005210520000000000000060003914214c04000000000002000005210d200000000000000600000c8324800000010a421000010020501301000000001420800000d5410800000000000000000004540a200000000900c4000000012210800000000c07100000000000a10400000091904000065041028c040000000820820000000000001000000501c4000000000028408000019064900000d910406301
  | 6, 21 => 0x1c2040000000000010006c08201180800000540620000000002082080002915300c040000000000020000000000000000000000c20400001044148000000000000020000000000004000000000000400001084348000003082071808000000000002000000a80c40000000850288000000000000020000245085301000240301460200000000000100000290869000000000000000000000000000400000000000080000000000010000000000002000000001420800001413208000062882621808000000000003
  | 6, 22 => 0x649904000036441048c04000022862900000000000000400000000000080036041100c0400000000308100141350853010021a032186020000000000010000b08220180800000000000200000000142040046441038c0400c228264980800000480a20000000000142080000000048410008a12820980800410180230100000000242040006915300c040000000030810000052105200000008401440000000161048040000000090820001a104403010002c60182602000000000000c008a00c609808000032006200
  | 6, 23 => 0x1b02082460200000000000080000000000020010c43481301000008a814400000000000000c000000000000800000000000200000050244000060505410c04000d22820980800000280e20000000000000040035041214c04004a88220180800002500e200000000001c2080000000018410008c88201180800000000000400000000000040000000000008000029884900000000480a200000008621a40000000000000000000000070810000000000003000000001420800000000384080000228629000000045085200
  | 6, 24 => 0x82a084000001914214c0400001a8429000009510440301000000a80c4000021544204c040000218031000000e1041230100000000242080041105038c04000000005082000413550030100232208806020045505018c040000000000018000000000004000000001c2080045514018c0400000000000200000500c4201002000b2026020061141324c04008aa2801180800000000e1020028a051826020000000000008000022a6210000000000121040000c802026020056012214c04000021a07100000024310d301
  | 6, 25 => 0x308a4a026020036416214c04006ca2803180800c0304813010000024092400000000e4208000000000000010000a1040e30100000000000060000000018400000108209180800000000000200318a2a026020041402410c04000708220180800d4354063010000c6a082602000000000001000000000000200114514c130100208829026020046145204c04008a12820980800000000000000000000142040000000028408000001c051000000000006102002284a8826020006895100c040000000070820000000000004
  | 6, 26 => 0x5015018c04000001403100000000000a104002322080c602000290c434c04000000000001800000381220000000a018840200000000000100000000070810004010412301000006218a4000000000000010000021064100000000190820000000000000000002841008c04000000000001800000000000400000a099040000454d4104c0400201a820980801403050d3010008240880602004500a304c04000029062900000000280620000000000000060000915300c0400000000000180081454c0301
  | 6, 27 => 0x6410a4000000000018408000021886900000000000a104000000521a4000025441100c04000000009081000004540a200000000000000000008d4104c0400c098a621808000a401013010012a40a0860200204d4104c040000000000010000000012102000000000000800000000000080000192641000000a1044030100000000142080000000048408000029086900000003208520000000000000000043406430c04004c82c209808000000000000000000000c20800001483148000000190841000000000000002
  | 6, 28 => 0x40301c602000000002840800c428a809808000021484200000000000c2040001915300c0400051a8209808000000006102000000000000400018c0304c0400002906290000000000000000000084a104000000000038408000022a0310000184454c9301001b02088060200000940488000000210641000000610412301002126aa0060200000d4214800000b0822018080000420c8200000006218a4000025441100c0400001900910000000000000000000000000008000000e018800006c08209180800000000a102
  | 6, 29 => 0x4ca80429808000000000004002320b08260200000d421480400002284290000000520c5200
  | 7, 0 => 0x8220a400000000000001000000000908200000000000020000080014402000011430480400001a820900800000010d100000000a01c402000000000000800000000508000000000c810000000000000060000000000010000000000001000004140e2010000084a104000000006008804000000000001000000000a10000000000000080000000000008000000000001000000000000200000000000080000012038804000000c8610080000000000010000000000008000000000000c00001a8209008000000000000
  | 7, 1 => 0xc20800000d5400804000018a091008000000000002000002080c40200000000000040000188629000000001840201000000000c204000000004841000000000000000000000000040000000014200000001501880400000820110080000000000020000020804402000010c43480000000000000180000000000040000000000004000010c434804000002c40900800000000000200000600044020000000000010000000000001000000010d100000000500440200000d42148040000000050820000000104100
  | 7, 2 => 0x8280440200000852108000000014071008000035500201000000900440200000d5008804000000c07100800000000000000000829024020000000324400000000000002000000000610400000000242040000012038804000002405100000000000000400000030044020000114018800000000003080000000000000200000000242040000000310400000012a20100800002040e201000000018a200000014132480400001a84290080000254402010000003212402000010d404804000022a6210000000454c4201
  | 7, 3 => 0x108200000000000000800002804290080000000000020000000024200000000a3148000000000860800000000000002000000001c2080000094038800000020a821008000000000000000008621a4000000000000010000000009081000000480e201000000000000800000000184000000000000008000015402201000000900c40200000c030480400000000000200000000000030000000000002000000a038804000018a621008000004806201000000521a4000000000000010000000005080000000000a102
  | 7, 4 => 0xb10240200001153008040000000860800000000000002000000000000600000000184080000228209008000043002201000000000c20400000d54008040000000000008000000012100000006a90240200000120088040000218869000000035085201000006018240200000000000000000000030810000004909201000008a88240200000c50288040000000000018000000881201000000718240200000411008040000000000020000000000002000000000000800000d42048040000000420800000025406201
  | 7, 5 => 0x8000004110080400002282090080000000061020000003014402000001200880400000000000100000425082000000000000004000010040480400000000000200000000000000000000000008000000000000800000140110080000000c5100000000901c40200000122048040000000000020000000000004000000001c20400000d42148040000000000010000025440201000008a9924020000114038804000028884900800000480e20100000001922000000016314804000000c011008000000000003
  | 7, 6 => 0x80000115310800000022801100800001040e2010000000000008000000000001000001886290000000008c120100000000000080000105410804000000000001000000000a10200000000000000000000410400000000000001800000000000400000a090a402000000000000c000002403100800000000000200000a21924020000000028400000028084900800000010410000000429024020000000000010000000000001000000000a104000000a01c402000000a038804000000000002000000180a201
  | 7, 7 => 0x8600c4000000000310400000029280900800003550020100000091824020000000210400000022807100000000280e201000004290840000000004204000000004071008000045041201000006a10a4000000000000004000001c80900800000480220100000000000040000000000010000000009082000000180e20100000000000000000109420800000000000000000000480220100000002182000000000000008000000009082000000000000400000000000060000000028410000000000001000000490d201
  | 7, 8 => 0x6a80c40200000c4314800000000c821008000000000001000008a182402000000000000c00000000000200000000000020000000000008000000012440000000008208200000310c52000000000000000000000000000000002080710080000300c120100000000000080000000000008000018a09100800000480e20100000032184020000055008804000002c209008000010485201000000901c400000000a430804000028a6090080000001081000000003212402000000a00880400001a80910080000454c0201
  | 7, 9 => 0x40000055028800000002c20100800000290d20100000429084000000000000000000000064080000000480a20100000000000060000000320400000000009082000000000e100000006a10a4020000000048410000000c051008000035041201000000001420000000c0008804000002a03100800001040220100000000000000000000018410000000009080000000180a201000008a988400000004110080400000240110080000300812010000000024200000000603880400000824090080000454c4200
  | 7, 10 => 0xa0990400000000a304804000000000002000000490920100000000000000000000000008000000082080000001041220100000a0a08402000000a008804000000000001000000000000100000071824020000012100804000000000002000000280e2000000000000002000009540080400001a809100800000000e10400000a021a4020000000000010000000000001800002544020100000000242000000000000000000000000001000000010410000000012024020000000434400000010a42100000000000e100
  | 7, 11 => 0x720a400000000a430804000000000000800000490d2000000000014208000000000000c000000000002000000008510000000a09884020000000424400000000000002000000000e10000000000000080000144324804000000000002000003140a201000000501c4020000115324804000000000000000000000000300000012084020000000000004000010a409008000045440201000000000000400000063008040000024011008000020504201000000900c40000000140188040000000000018000035041201
  | 7, 12 => 0x500c400000009404880000001900310000000000c4100000000b102402000010501880400000000000100000300c1201000000000c20800000540088040000000000000000000000002000000900c402000000003841000000246290000000000061040000000000008000000002841000000008288000000001081000000000000006000000203880400000006408000000000000030000000024204000000000000c0000000050800000000000002000004201c400000000a00880400001aa05100000000010c100
  | 7, 13 => 0x310240200000062108000000208829000000000006100000000320a40000000000000080000000848800000000105100000000000000600000000000040000000050810000000000003000000101c402000000042040000000000000100000000000020000005004402000000000000c00000000000200000000000020000000208208000011501880400000aa80100800001040a201000008a18240200000004344000000014201008000000000000000000000000400000d421480000000000000200000008c1201
  | 7, 14 => 0x6400c40000000d42148000000000000010000000000000000000001c2000000114304804000018060900800004350120100000000242080000000028410000000c86100800000000a102000000000000800000002144000000188869008000005012201000000101c4020000000018408000000064080000000480620100000a2192402000011403880400002286090080000000000010000000000000000000000000c000000009080000000480a201000000001c2040000000028408000002c649008000000000002
  | 7, 15 => 0xb10a40200000c531080400002884090080000454c420000000a0a12402000000000001000000000000100000000000030000000014204000000043440000000240310080000000c8100000000021020000000000000000000000848800000000000004000000a01c402000000000000c000000000000000000000000400000000000080000000000010000000000000000000180a201000008a10a402000000032040000001a842900000001040e201000000021020000000004204000000000620808000000000003
  | 7, 16 => 0xc2000000012424804000000000000800002540220100000a4a1840200000550088040000000840800000031002201000008a014400000000032440000000000000200000000000040000020988402000000002840000000000000180000018c1201000006298840200000000000080000000000010000045406201000000000000800000000384080000000000010000000000000000004a98840200000000284080000000840800000035002201000000000000400000000184100000000090810000035406201
  | 7, 17 => 0x30144020000000000010000000000001000002140e200000000000000000000000000100000014861000000000012100000000901440200000001244000000000000010000000000002000000000000600000000484000000024071008000025406201000000301c40200000000000100000000000020000000000004000000000000000000000000080000024031008000010402201000006a08240200000000000040000000070820000000000002000004290840000000120188040000080071008000000000002
  | 7, 18 => 0x6a8804020000016104804000022a2010080000000000040000084a1040000000d4214804000001c0110080000000000010000003180402000004101880400000000508200000000000020000000000006000000e2048040000028031008000000006100000000000000600000d41048040000228629000000000108100000000000000800000000484080000000000018000000084100000008a08240200001443048040000024051008000000012100000000000000400000000000100000000000020000000012102
  | 7, 19 => 0x400000000484100000000090800000043002201000000000000000000060288040000000000008000000000004000000300440200000000000080000014071008000005406201000002a024402000010c204804000000c80900800001041220100000000000020000000000004000000086880000000000610000000802024020000000000010000000000001000000000a102000000021a20000000123008040000000000000000000840201000000000000000000000184000000000000010000051081201
  | 7, 20 => 0x20820800000554008040000000820820000000006102000008220a4000000000018408000000005082000000000000200000002082000000105038804000000c821008000000012104000000719240200000c53108040000024031008000000000000000000000000400000c03048040000024051000000005901201000000301440200000000000100000082201008000000000004000000501c4020000000018408000010a0310000000000000020000005208402000005400880400001a80510000000254c0201
  | 7, 21 => 0x20a0040200000c531080400001aa8210080000028022010000000000008000000000000000000000508200000000c4100000000021020000001413208000000000050820000000000002000002080c4020000006038804000020084900800004508520000000a09924020000041100804000000062080000001500e201000006000440200000002144000000200809008000010485201000008a90a40200000000284000000000000000000000000004000002a01440000001050488040000000000020000000000004
  | 7, 22 => 0x4281c402000000602880400000000000200000000121040000082804402000000610080400000000000100000154022010000000192200000000041440000001a8429008000025440201000000001c2080000000038400000028a40900800000000000000000091024020000000000008000000000000800004240e2000000080202402000004110080400000000000080000000000040000020814402000000630480400000000508000000054062010000005190400000000a30080400000000000200000058c1201
  | 7, 23 => 0x142000000000000010000001442100000000000000200000000000080000055300804000002a0310080000048022010000000000004000000a41480000000240510080000415042010000000000008000000000001000000a80110080000008c9201000006018240200000000000080000000070820000052501201000006a80c4020000000028400000000c071000000000108100000000021020000000000000100000024031008000000006102000004290840000000060388040000082649008000000000002
  | 7, 24 => 0x1c2000000012304804000020080900800003240e20000000000000080000109018800000021007100000004100e200000004a882402000000041040000000000000180000000000040000007192402000000000001000000000000180000028c8200000008a18a4000000000000008000002807100800002040e20100000030044020000000048408000000005081000000000000400000000000080000000000010000000084080000004508520100000000000040000000000010000020a051008000041504201
  | 7, 25 => 0x8a98040200000000000100000000030800000000000004000000000000600000000384080000292809008000000000004000008621a402000000a43080400001880310000000000851000000084a1040000000d5400804000000c011008000000000004000006a9024020000000028400000010a01100800000000e102000000000000600000d41048040000000000010000000000002000000002420800000000000100000000000018000000000003000000000c200000000000000c0000000000020000000000001
  | 7, 26 => 0x4a88040200000023248040000082031008000000000001000000721a402000000000000c00000a807100800000010d10000000000000080000000000000000000000001000000000000200000000142000000000038408000002405100800000000000300000011024020000000000010000000c621008000001802201000008a00c4020000000018408000000000001000000080e20100000000000080000000320400000000005080000000480e20100000000000060000141324804000000000001800000180a201
  | 7, 27 => 0x8000000000000800001020710080000028c12010000000000002000001203880400001886290000000048c0201000000000000800000410488040000000000018000045406201000000002420800001142148040000000000020000000006100000008201c40200000000000100000000030820000032406200000008a1824020000041038804000000064080000000000a100000006221a40200000064208000000208031000000000000002000008281c402000000000001000001a8429008000000000000
  | 7, 28 => 0x20000000018408000022820900800000480a201000000000000400000d500880400001a84290080000254402010000020a124020000114304804000002401100800005350120100000000000080000016104804000018a62100800000180e2000000009014402000000000000800001a8429000000000006102000000001c2000000145304804000000064880000005050c2010000000000006000000000000c0000000000018000000000003000000001420400000000000080000000030810000000109100
  | 7, 29 => 0x190200000000643080400000000000080000000000030000000000008000000e008804000008201100800000180e201000000a01c4020000000000010000022862900000004140220100000a2202402000000000000400001aa0310000000511012010000000212200000010d008804000000000001000004540a20000000030804020000000000000000000000001000000000000100000000142000000000028408000002809100800000000000200000001902000000000000010000000000000800000180e201
  | 7, 30 => 0x8a80c4020000006038800000000000001800001040e201000000901c4020000000000008000001460100800000390120100000000000060000041028804000001c60900800000000000200000000000040000000000010000020a82100800000088120100000000000080000000000008000002401100800000000000400000000000040000000028408000010a0510000000000000040000000000008000014442480400001aa801008000000904201000000000000400000000000040000000090810000045441201
  | 7, 31 => 0x1c2000000041434804000000c601008000000000003000000000000800000d54008040000000000008000000000003000000002420800000000000080000000000020000002901201000008621a402000010d424804000002460900800000281220000000091904000000000310400000000000001000000010c100000000b21a402000010c434804000022860900800000001210400000001902000000000018400000000c0710000000254402010000082a0840200000000484100000000050810000050109201
  | 7, 32 => 0x1c20000000950188040000000030810000002904201000000002420000000954108040000000000008000001802201000000901c402000008520480400000008288000000324c820000000090144020000000000010000000c051008000000000000000000000000600000000000080000000000020000000000002000000000000800000d410480400001a8091008000001881201000000000c200000000000001000001908690000000450c5200000000018a20000000d54008040000228609008000025402201
  | 7, 33 => 0x501c4000000006008804000022801100800000000a102000000001c2000000000038400000000000000800000480e2010000000000008000010040480400002282090080000000061040000000000006000010501880400000820110080000048022010000020880402000011501880000000048090080000314412010000001182402000000000000c0000024421000000000006104000000301c40200000954008040000182409008000004905200000000021820000000000000080000080071008000000000004
  | 7, 34 => 0x8000000000000c000000000001000000000000000000a010a402000001621480400000000000200000454812010000080202402000000003840000000146090080000250412010000000000008000000203880400001a80310080000000121020000000000004000000000000c000000000000000003140e20100000000000040000000038410000002809100800004000e201000004a80c402000000003841000000248090080000018c920100000091904000000000048400000000000001000000280e201
  | 7, 35 => 0x90044020000000028408000020a82100800000000a104000000000000000000000000000000024621008000004802201000000000000800000002144000000000000020000004881201000006298840200000000284000000000820800000001802201000000301c400000009500880400000000000080000000c510000000848144000000109420800000000420100800000280e2010000080212402000000001840000000aa01100800000000e102000008a08240200000004144000000102201008000004802201
  | 7, 36 => 0x60000000214400000018a01100800000000e1000000000000008000000000000400001aa801008000010412201000004a988402000010000880400001aa821000000000000000000000000000600001152148040000000000020000000000004000000000c200000000a31080000000006208080000000000020000005004402000000a0188000000000000018000045085201000000001c204000000000000400000000908000000000000020000000000004000000000000c000000c429008000000000000
  | 7, 37 => 0x8a082402000000000001000000000508200000300c1201000000000c2040000054048800000002c209008000015012201000008a10a402000000000000c000000c409008000000000001000000000000800000000484080000000000000000000000002000008a98840000000000284080000000000008000000000004000000301c402000000000000c0000000030820000000000003000000000000000001004048040000000000020000045406201000004a02440000000003104000000082201008000000000000
  | 7, 38 => 0x6a0824020000000000000000000009080000000000000200000000142040000041100804000000084080000005250c201000000000000800000120388040000004071008000000006104000008a18240200000000000080000000050800000000006100000000000000800000c90288000000192641000000002802201000004290840000000d540080400000000000000000029082000000000000000000010402880000002120710080000018c9201000008a98040200000000000080000000000020000000109100
  | 7, 39 => 0x8000008242900800002141220000000000000080000000018408000028086900800005050c201000000000000000000060088040000000640800000045085201000000010820000000002144000000082051008000000000004000000900c4020000000000004000000000001800000280e200000000019020000000163248040000000030800000035012201000000000000600000d510480400000000000000000515012010000009080402000000a3108040000288849008000002802201
  | 7, 40 => 0x91804020000000000004000000c409008000000000004000004a80c4020000012018804000000000002000003544020100000001082000000000000008000000000001000000000000200000032084020000100404804000000c071008000010406201000000b20a402000000003840800000000000200000000000020000000190200000010900880400001926410000000414062010000000000004000000000000c000019264100000000190d201000000000000000001054108040000028071008000000000002
  | 7, 41 => 0x8000000000000c0000014861008000045085201000004a01c40000000000384000000000848800000035041201000000000000600000000184000000280869008000000000000000000500c40000000000000100000024051008000002840201000000018a200000000e404804000022a01100800000000a100000000501c4000000094018800000022a601008000015500201000000000c204000000a03880000000000508200000450022010000042804402000000e028804000000000002000000000e100
  | 7, 42 => 0x2a0244020000002038804000000000000000000000000400000000142080000000000008000000000000800000008410000000000000000000000000010000000000001000005148120100000000000040000012324804000002c20100800000000e102000006a00440200000060088040000024071000000000000004000000000000800001050488040000000000000000000012100000006a10a4020000054038804000012a20100800000000e102000000000000600000953008040000082201008000035504200
  | 7, 43 => 0x20000000000000000000c071008000003806200000000018820200000000000000000000050820000045006201000004a082402000009500880400000000908200000000000040000000000000000000000000800000048090080000028062000000005180402000000002841000000006488000000350412010000000000008000000a018800000021886900800000000e10400000000000080000041018804000000c0910080000205012010000003202402000000001840000000000308000000018c1201
  | 7, 44 => 0x8a10a400000000000000c00001aa80100800004140a20100000a0a084020000012310800000000c07100800000480620000000a210240200000060488040000000000000000000000004000000021a200000001221480400000000000200000354022010000000024204000010d424804000001c01100800000000000300000000000080000000000010000002c8690080000000c8100000002090a40200000002104000000000050800000005006201000008621a4020000000000010000002c849008000042412200
  | 7, 45 => 0x1c2000000115008804000020080900800000180a201000000000000400000d4048804000002a03100800003540a20000000a290240200000120188040000000628800000004881201000000000000600000000000000000000000010000000000001000000000000400000004104100000024071008000000085100000004a880402000000000000c000000000002000000000e102000000308040200000000000080000004409008000000000002000000001420000000000000100000000000000000000000003
  | 7, 46 => 0x501c40000000000184080000000000018000000006102000008a10a40200000c03048040000228209008000000000002000000000000800000000484000000000000000000000006100000000000000000000c9048800000000000002000000000a104000002a0044020000000320400000000042080000000000e100000008621a40200000003204000000000000020000000084100000006280c402000000000001000000000000000000048c920100000000000000000000324400000020a209008000040006201
  | 7, 47 => 0x2090240200000954108040000000000000000000000003000000000000800000120388000000014031000000000000002000006a80c40200001054108040000000000020000000000002000000301440200000000000080000000860800000000108100000000002420400000060088040000028031008000000000000000008a08240200000d54108000000000000010000000105100000008a8044020000000000008000022807100800000500e201000000000c20400001153008040000000000010000000048100
  | 7, 48 => 0xa80c4020000000038400000002486900800000000610000000000242040000016404804000020a82100800000000a104000000002420000000d54008040000000000010000000006104000000001c20400000d5028800000002407100800000280e20100000001882000000000214400000022820900800000000000100000000000040000145324804000002c84900800000000a1040000009004402000000000000c000019264100000001044020100000a2a0240200000002104000000000000018000000000000
  | 7, 49 => 0x32040000000000508000000000000040000009102402000000041041000001aa821000000000000002000000500c40000000d54108000000000050810000000000004000000010a2000000115300804000022a60100800000000000200000002102000000000000000000002407100800001041220100000000000040000000000004000018060900800000000000100000000142080000000000000000000000001000005250c201000008282440200000000000080000000050800000000000002
  | 7, 50 => 0x40000000000010000000000002000000480e201000000300440200000d54008040000228429000000000006100000004281c4020000000000010000000000002000000000a100000000900c400000000031040000000008208000000454c0201000008a98040200000000000080000000000010000010440201000000000c208000000000000c00000000908100000000000030000000024200000001203880000000a807100800000000e102000000000c2040000006424804000018060900800000480e200
  | 7, 51 => 0x6000000e028804000008205100800002040e20100000001922000000000000008000022820900800004140a2010000009004402000000a434804000000c0910080000000000020000000000004000000000000c000020007100800000000610000000002122000000000018408000000003081000001044020100000000000040000000000008000012a209008000000000000000000901c400000000041040000000240110080000028022010000082a0840200000000000000000000000020000000000004
  | 7, 52 => 0xa221a402000000000000800000000000080000038c9201000000900c40000000000000100000228429000000000000003000000000c208000011410480400000000000180000000121040000000000006000001201880000000000508200000454c020100000208244020000000000008000000003080000000480a2010000000000006000001240480400000246090080000000c4101000006018240200000000000080000000070800000025041201000000520840200000003104040000000840800000000000004
  | 7, 53 => 0x242080000000038400000000000000000004000220100000000000080000000000008000000c809008000000000002000000000000600000004204000000000000020000000000003000000900c400000000000000c00000000508000000104402010000000014200000000001841000001a820900800000480e20100000a018a402000000000000c00000240110080000104c020100000620044020000085008804000028a8690080000504c5201000006a80c40200000004204000000000000020000000000002
  | 7, 54 => 0x51824020000000000008000000000002000001050420100000000000080000000038410000000c07100800000000610000000000000040000000038408000000c091008000005901201000000000c208000000a0088040000000000000000000881201000006a00c4020000006028804000000000001000000484020100000000000000000000048400000001407100000000000000300000000242000000000000000000000064080000005150d20100000001082000000000048408000000c07100800000000e100
  | 7, 55 => 0x501c40200000140188040000000000018000035006201000008a980402000000004841000000000000200000018022010000000000000000008503880400000000000180000300c120100000628244020000141310804000000000002000003504120100000000142000000000000000000020001100800000000000400000002082080000149304804000000084080000000000000400000000000000000041028804000022820900800000480a2010000009014400000000a4048040000004649008000000000002
  | 7, 56 => 0x2420800000000284100000014201008000000000002000000002420000000000000040000280429008000045085201000000900c40000001080388000000024051008000010440201000000000000800000d4048800000028a609008000000000000000000000000800000000000040000000240800000001802201000000020a20000000000000000000000030800000035041201000000000000600000000000100000288609008000025402201000006a00c40200000000000080000000640800000000000001
  | 7, 57 => 0x80000000000008000002403100800000080e201000000001c2000000100028804000022807100800002140220100000000242000000000214400000018801100800000000a100000000000000600000120288040000000860800000000000004000000000c2080000000048410000000003080000005250120100000002102000000000000008000021a821008000003901201000006a0044020000000000008000000000001800001500e201000000001420400000060288040000000000010000000000001
  | 7, 58 => 0x321040000001444348040000000820800000000000004000000700c4000000000320400000000000001000000000a10200000000000040000115310804000012a01100800000000a100000008a18240200000003204000000000000020000000000004000000b1924020000000000010000000005082000000000e10000000a2192402000000003841000001a82090080000514c120100000002182000000000000008000000003080000000000000300000802024020000000000010000000000001000003140a201
  | 7, 59 => 0x1c20000000000000080000000000010000005012201000008a18a4000000000028408000021284100000000000610000000000000020000000028400000000000002000000000e104000008621a40200000024048040000282861008000000006104000000000000600000004104100000004071008000000006104000004a8804020000000048410000002401100800000001210000000a221a4020000000000008000000000002000000000000100000002122000000081038804000000000001000000280e201
  | 7, 60 => 0x80000000038400000000009081000000000a1000000000000008000000000000c000018801100800000000a102000000018820000000c9320800000000007081000000390d20100000621024020000012018804000000c0510080000000000040000000000004000011421480400000aa6010080000450c120100000002082080000000000008000000062880000003540620100000000000040000000000000000000c071008000025041201000006a80c4020000095310804000000007082000000480a200
  | 7, 61 => 0x9014400000000000000c000020080900800000000a10400000050244000000006038800000012a011008000000000004000000500440200001454308040000000000000000000012100000000002420000000000000080000000000000000000000000000000000000000000000000000000004409008000000000004000006a082402000000a0088040000000868800000000048100000000000000000000003144000000024031008000000000002000000001c200000000002841000001aa821008000000000000
  | 7, 62 => 0x700440200001040388040000000090800000000000004000004a8804020000000018408000000005082000000010d10000000000000040000000324400000000000001800000480e200000002081c40200000000000080000280629008000000000004000000900c402000000631080400000008608000000450c520000000001902000000002038804000001c0110080000018852010000000000004000000000000c00000000308000000510c1201000000010820000000000000100000024809008000000006104
  | 7, 63 => 0x62048040000200809008000025440201000000020820800000414308040000000000020000000000003000008a01c40200000000184000000024849008000040006201000000000c200000000001840800000000000100000504c820000000000000060000000000010000000000001000000480e20100000000000040000144404804000000000001800000010810000000000000060000000000004000021a0110080000510c1201000004a80c4000000114104804000000000001000000480a200
  | 7, 64 => 0x8a880402000000000000400000000000200000029012010000000000000000000000000800000000708000000000000020000000218200000000000001000002284290080000018c9201000000101c40200000001204000000000000008000000000002000000000000600000000000100000000030820000045406201000008001c402000000000001000000000508000000000000020000009004402000005500880400000000908000000450c120100000000142080000000214400000000c051008000043002201
  | 7, 65 => 0x64990400000000a00880400000000000200000400022010000000000004000000000000c0000000420800000040081201000008a10a402000005403880400000000308000000058c1201000000b1024020000012018804000022842900000000380a2010000000188200000000001840800002826490080000104402010000000014200000000000000000000004208000000000851000000000000008000000004841000000000000100000350852010000000000004000000e3248040000004821008000015012201
  | 7, 66 => 0x8000000000000c000000c07100000003140e20100000629884020000012028800000000086880000000000610000000a2902402000000000001000000046490080000450c120100000000000040000000000000000021886900800004540620100000000000060000006214804000000084080000004540620100000001902000000000000008000000c621008000000012100000000000c200000014532480400001aa011008000000000000000000001420000000000484100000228429008000000000004
  | 7, 67 => 0xa421a4000000114104804000028a80900800000180e201000000000c2080000000000004000002405100800000000000400000000000040000006404804000018a62100800000000a104000000301c4020000000028410000000082080000000000000200000208804020000145204804000012a03100800000080e2010000000024204000000a420800000000c05100800000080e201000000501c400000014132080000000000708000000154c020100000000000080000000000008000000000000000000000e102
  | 7, 68 => 0x500c4000000000000008000000009082000004240e2010000003188402000000000001000002826410000000000000040000000000008000000000000c000000003080000000000000200000000142080000141320800000000082880000000010d100000006280440200000000000080000228409008000000000001000000001c2000000000000010000000c0110080000000c4100000000000c2000000000038400000021a8210080000254062010000000014204000000003841000000a8071000000000012100
  | 7, 69 => 0x6a882402000000000000800000000000000000450c1201000000018a20000001054108040000218869008000000105100000000101c40200000d5400804000000c01100800000001210000000000000000000000420400000000084080000000000000200000002082000000081038804000000c01100800000000610400000091884020000000000008000002442900800000188120100000000142000000000018408000000007081000000180a201000006a8044020000000000004000000000002000000080e201
  | 7, 70 => 0x242000000114304804000000000001000000190d20100000000000060000006038804000000009082000000000000000000090144020000000028408000002440900800004540220100000000000080000094104804000000000000000005050c20100000002102000000000000000000000003080000000180a201000000301c402000000000000c000000007081000000000000000000000142000000016304804000000000000800000000a1000000000000008000000000000c0000024051008000000000001
  | 7, 71 => 0x321840200000003204000000000420800000000000000000008220a4000000015018804000000000000000000000e10400000000000080000000000008000022a01100800000390d2010000000000002000010c434804000029280900800000000a100000000901c4020000012324804000022a6010080000000c81000000000000008000005400880400001a8209008000000000004000008a814400000000002840800001806090080000424022010000000208200000011430480400000000000200000520c5200
  | 7, 72 => 0x40000000000010000012a201008000000012102000006a10a400000000000000800000000000000000430022010000000000006000010d420800000018286900800000000e104000006a10a40200000411008040000000000018000000000004000000500c400000001202880400000a80910080000450022010000005188402000010c434804000000000000000000080e201000000110240200000003204000000000420800000000084100000002a01c402000000e3048040000000000020000052105200
  | 7, 73 => 0x40000000000008000012820900800005150c20100000869024020000114104804000000007082000000000610000000629884020000002038804000028064900800000000e1000000003004402000000000000000000008488000000019042010000000000006000000000000400002286090080000000c4100000008001440200000c5038804000000086880000003540620100000030244020000140324804000012a2010080000000c8100000000a02440200000000000080000000000010000035085201
  | 7, 74 => 0x3004402000000000000400001aa82100000004310d200000002081c4020000002304804000020080900800001000e2010000000000004000000000000c00000000000100000400062010000020982402000000000000400000000000200000000000000000000000000000000001841000000244290080000415042010000000210200000001231080400001a803100000000000000300000002102000000000000010000021a011008000000000003000002080c40200000000000080000024011008000000000002
  | 7, 75 => 0x901c402000000e43480000000000908200000000000030000000000008000000000001000000000000200000415042010000000000002000010c008804000022a601008000000012104000000319240200000c53108040000000000010000000006102000006018240200000d5400804000000c051008000000000002000000901c4000000000000008000018a01100800000080e20100000001902000000000000008000028082900800000000a100000006290240200001090388040000000050810000000000000
  | 7, 76 => 0x80000104414800000001462100800000000000200000090044020000006038804000028a8090080000038c5200000008a0824020000115300804000000005080000001044020100000208804020000000038400000002c62900800000180e20100000001082000000105008804000000003082000000000000100000002082000000000000010000012a20100800005050420100000a020a4020000095400804000000000000000000490120100000000242080000000018400000000000000800000280e200
  | 7, 77 => 0x400001494308040000024031000000040101201000000000000000000c531080400000000000200000000000040000000000008000000002840000000000000180000000000000000009188402000009541080400002120110080000350412010000000000004000011530080400002284290080000000000000000020804402000000000000400000820910080000000c8100000000000000800000003204000000000820800000000840201000000001420400000140488040000180609008000045406201
  | 7, 78 => 0x8000000a404804000000c071008000000000004000000001c208000000a03880400000000708200000510812010000000014200000011502880000000006288000000314c4201000008a082402000000041040000000000000100000000000020000009004402000010d0188000000000030810000000000004000006280c4020000115300804000008220100800004010120100000091024020000000000008000000c4090080000000c4100000000901440200000164148040000228429000000000006100
  | 7, 79 => 0x8000000000000c000000042880000000180e20100000a09924020000012434804000000000001000000480e2010000000000008000000a0088040000028091008000000000002000000000000800000000000080000000840800000015002201000004a01c40000000000184100000000000010000005909201000000901c4020000012038804000000c0110080000018c5200000006aa0040200000000284080000000090800000000108100000002a01c40200000000000080000208829000000000012104
  | 7, 80 => 0x8a9024020000000000008000000000001800000180220100000a0988402000000000001000000000000080000000000040000000000008000000a0088040000188629000000001909201000000900c4000000000018410000018a6210080000450852010000000000004000009404880000000000000200000028c4201000000001420000000000484000000000000010000010440201000000020a200000000000000c00000a809100800000001210000000002082080000000420400000029286100800000000a102
  | 7, 81 => 0x1c20400001054108040000000090810000000000000000006a10a4020000114104804000012a20100800000180220100000000000080000000018400000020807100800004500620100000090044020000006028804000000000000800000380a20100000000000060000006038804000000c4090080000000000040000000000008000009501880400001a8209008000000000000000000000000600000004204000000000000000000000000003000008481c40200000000184100000218869000000000108100
  | 7, 82 => 0x521840200000000000080000282829008000035041201000002a0244020000000000010000000c6010080000000000020000020824402000000000000c0000000420800000015002201000004a80c40200000000384080000000000010000000000004000000501c4020000000038400000000005082000000000000300000000000080000000000008000000000001800000290d201000000001c2000000000000008000001c051008000000000002000000321840200000951008040000228429008000035440201
  | 7, 83 => 0x1902000000041038804000000c011008000035085201000004a88040200000000284100000288849008000000000004000000000000600000d4008804000018a62100800000000a100000000001420000001090088040000000090800000000000000000006a8044020000000000010000000000001000000190d2010000000190200000014d4048040000024031008000004802201000000000000800000540388040000000000010000000000002000000001420000000c531080400000000508200000254c0201
  | 7, 84 => 0x60a1a402000000000000c000020a821008000000000004000006a10a40200000c5018804000000c071008000025440201000000000c200000000003840000001aa8010080000000c91000000005004402000000000000c00000000308000000000000020000000000008000000000000800000240710000000000061000000005004402000000a4108040000000000020000010501201000004aa084020000006304804000008220100800000080e2010000001208402000010c43480400000000000180000048c9201
  | 7, 85 => 0x480e201
  | 8, 0 => 0x20a202000000041040400000000000000000001051000000000182202000000003840400000000000080000001051010000000000002000000001840400000000108080000000c9100000000002420200000004044040000000070800000000000002000000019020000000004244040000000000000000000081101000000000000000000004344000000000840800000000000000000000000000200000000000000000000408808000000012101000000000000400000000000000000000070808000000000004
  | 8, 1 => 0x21a200000000000001000000000908080000000c0101000000008220200000000084040000000000010000000002101000000000c202000000000000800000000000000000000c110100000000000000000000100404000000062880800000000610000000001022020000000414404000000000001000000000610100000002122020000000018400000000000000000000000e100000000001c20000000000000100000000428808000000101101000000021a20200000000000080000000408808000000000001
  | 8, 2 => 0x14202000000002840000000000908080000000c5101000000000c20000000000184040000000608808000000040101000000021a2000000000000000000000000001000000010d100000000002420200000000484040000000000020000000104101000000000c20200000004044040000000648800000000040101000000021a202000000003840400000000708080000000000040000000102202000000001840000000000000200000000061000000000082202000000004840400000000000080000000c1101
  | 8, 3 => 0x212202000000000000800000000000000000000000020000000000000000000000000800000000308080000001041010000000000000000000030040400000002088080000000c110100000000000080000000008404000000000002000000000000400000000242020000000018404000000000000000000000a1010000000000004000000010040400000000000200000000c0101000000008220200000000000100000000648800000000000002000000000420200000003244000000000628808000000000001
  | 8, 4 => 0x24200000000000001000000000000000000000000010000000004202000000000001000000000000000000000000020000000000000000000043040400000000000000000000851010000000202202000000002840000000000508000000000000000000000000000000000000000c0000000070808000000101101000000000c20200000000084040000000848800000000012101000000001420000000000484000000000030808000000040101000000020820200000004044040000000000008000000085101
  | 8, 5 => 0x142000000000000000000000080880800000000e1010000000188200000000000000800000004288000000001051010000000000000000000000001000000006208080000000000040000000218202000000004840400000006408000000000000030000000004202000000000000c0000000648808000000109100000000000c20200000000000100000000070808000000000002000000000000800000002044040000000820800000000000002000000020220200000000084040000000828808000000000002
  | 8, 6 => 0x188202000000021440400000000000200000000121000000000000008000000004840000000006208080000000c010100000000822020000000214404000000000001000000000000200000000242020000000000000000000000000000000000000000000000000040000000008404000000009080800000000a10100000002102000000000430404000000060080800000008110100000000242000000000410404000000000001000000010c101000000010a20200000000000080000000848800000000109100
  | 8, 7 => 0x18820000000000000000000000428800000000108100000000018020200000003244040000000808808000000000004000000020020200000001044040000000000020000000085101000000019220200000000000000000000000000000000000002000000000000800000000000100000000050808000000100101000000000000400000002044040000000620800000000000004000000010a20000000000000100000000820808000000100101000000020820000000000000000000000000020000000012101
  | 8, 8 => 0x2022020000000048404000000000002000000000e101000000000000800000000000000000000648808000000040101000000001c20000000000000100000000070800000000085101000000021a20200000004204000000000620808000000000002000000021020000000004004040000000428808000000000001000000019220000000000000100000000000010000000000004000000020820200000003044040000000000020000000000003000000018820000000002144000000000030808000000000001
  | 8, 9 => 0x800000004344040000000620808000000040101000000001c2020000000000008000000086880000000010c10100000001822020000000000004000000007080800000008510100000000000080000000000000000000003080800000000e10100000000042020000000000004000000005080800000000610000000000000080000000304404000000062080800000000000400000002122020000000000008000000003080800000000210100000000000000000000310404000000000002000000010c100
  | 8, 10 => 0x1c20000000004144040000000628808000000000004000000001c2000000000000008000000062080800000010010100000000042020000000410404000000009080800000000e1010000000218200000000000001000000008608080000000c9101000000018a20200000000000100000000200808000000000002000000000c2000000000424404000000064880000000010c101000000001c20000000000000100000000800808000000012101000000000000000000000000000000000868808000000000002
  | 8, 11 => 0x188202000000000000400000008488080000000c9101000000010a20000000000000080000000000020000000000003000000001c2020000000008404000000080080800000000e10100000000000040000000314404000000000002000000010c100000000001c2000000000424400000000064880800000000000000000002182000000000434404000000001080800000010110100000002182000000000324404000000080080800000004110100000000802020000000314400000000062080800000010c101
  | 8, 12 => 0x18a2020000000008404000000000002000000000e1010000000000002000000000840400000008488080000000c91010000000004202000000043440400000008088080000000c5100000000020a2020000000000000000000080080800000010910100000002002020000000038404000000003080800000000a100000000000c202000000000001000000000000180000000000040000000004202000000000000800000008088080000000c0101000000001c20200000000284000000000000020000000000002
  | 8, 13 => 0x18a2000000000430404000000082880800000000000200000000802020000000000008000000062880800000000e1010000000000004000000002840000000008488000000000c1101000000000420200000003144040000000000020000000000002000000010a202000000000001000000008688080000000121010000000182202000000000840400000008488080000000c4100000000000c2020000000048400000000086880800000000610100000000042020000000324404000000042080000000010c101
  | 8, 14 => 0x2420000000000484040000000000000000000000002000000010a202000000000000800000006288000000000121000000000108200000000031440000000000108080000000c1101000000018a2020000000000004000000040880800000000a10000000000822020000000100404000000005080000000000000300000001822020000000000008000000000000000000010910100000000000080000000018404000000009080800000010d101000000000000000000000084040000000000000000000000002
  | 8, 15 => 0x800000001044040000000030808000000012101000000018820000000002144000000000000018000000000004000000000c2020000000000010000000000002000000000a101000000002420200000000000080000000408808000000105100000000018a20200000000484000000000090800000000041101000000010a20200000002104000000000420800000000012101000000000000400000004344040000000828808000000104101000000000000400000000184040000000000000000000040101
  | 8, 16 => 0x822020000000310404000000060080800000000000300000000000080000000414400000000060080800000004110100000000042020000000000000000000082880800000000000400000000142020000000000000000000000000000000000a101000000001c202000000000000400000000000200000000061010000000208202000000000000800000008488080000001011010000000182202000000042040000000000000100000000000030000000014200000000001840000000006208080000000c0101
  | 8, 17 => 0x800000000000040000000000010000000012101000000000c200000000000000800000000308000000000000000000000102202000000032440400000008688080000000021010000000102202000000000001000000008288080000000c4101000000020a20000000004004040000000090808000000105100000000000c20000000000000100000000820808000000000004000000000c20200000000000000000000828808000000084100000000020220200000000000100000000000010000000081101
  | 8, 18 => 0x2002020000000300404000000000002000000004110100000000142020000000410404000000000000000000010510100000000000080000000324404000000007080800000010c10100000000242020000000214404000000009080800000004010100000002182000000000400404000000060880800000000e101000000000000800000002044040000000600808000000041101000000001c20000000000000080000000000010000000012101000000000000000000000284040000000030808000000105101
  | 8, 19 => 0x8000000000000c000000000002000000000e101000000021a20200000000000000000000000000000000000003000000018020200000001044040000000860808000000104101000000002420200000002144040000000090800000000081101000000001c20200000000284040000000000010000000002101000000020820200000000000080000000808808000000105100000000010220200000000000000000000648808000000000004000000018020200000001044040000000000020000000109101
  | 8, 20 => 0x42020000000410404000000000002000000000e101000000021a202000000000840400000000708080000000c4101000000001c20000000004244040000000000000000000000004000000018020200000001044040000000010808000000000002000000000000000000000000000000000000010000000000000000000001c202000000002840400000000000100000001091010000000000008000000031440400000008208080000000000010000000000000000000032040000000006408000000000c5101
  | 8, 21 => 0xc202000000001840400000006408000000000c51000000000190200000000001840400000000000080000000000000000000000000000000000001000000008608080000000000040000000000004000000003840400000000508000000000c51010000000000008000000031040400000000908080000000000020000000208200000000003840400000004088080000000c8100000000021a202000000000001000000006288080000000000010000000212202000000043040400000000000000000000c4101
  | 8, 22 => 0x8000000003840000000008208000000000000020000000000004000000001840400000000000080000000121010000000000004000000000000800000000908000000000c910100000000802020000000028404000000086080800000010810000000000000040000000210400000000000000800000000000300000000000040000000400404000000007080800000010d1000000000000004000000000000800000000000100000000c110100000000000000000000000010000000000000000000010c101
  | 8, 23 => 0x2008080000001051010000000000000000000001840000000000308080000000c91010000000000002000000041040000000008608080000001041000000000000000000000000000000000000000000000000000040000000200202000000000000000000000708080000000061010000000182202000000000000000000008488080000000c9101
  | 9, 0 => 0x200000000000000000000000008000000000000000000000000200000000000040000000000008000000000001000000000000200000000000040000000000008000000000001000000000000200000000000040000000000008000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 59 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 59 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 821 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 821 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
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
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1617 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 1616 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1617 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)))) (range_split (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)))))) (range_split (range_split (range_split (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896))) (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))) (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200))))) (range_split (range_split (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296))) (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408)))) (range_split (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504))) (range_split (range_split z7_1520 (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616)))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 429 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 429 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (218164233948845943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_97348__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_97348__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (4439562689750295583555766367253133175 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [17]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 6, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (4024419789691258075270746713544415095 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (218164233948845943 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_97348__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_97348__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (22 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (3 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_97348__k12_aux
theorem PEqualNP.Outside.V_meta_97348__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562689750295583555766367253133175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562689750295583555766367253133175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_97348__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_97348__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
