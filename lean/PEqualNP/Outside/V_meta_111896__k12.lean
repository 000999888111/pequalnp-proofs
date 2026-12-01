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

namespace PEqualNP.Outside.V_meta_111896__k12_aux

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

end PEqualNP.Outside.V_meta_111896__k12_aux

namespace PEqualNP.Outside.V_meta_111896__k12_aux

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

end PEqualNP.Outside.V_meta_111896__k12_aux

namespace PEqualNP.Outside.V_meta_111896__k12_aux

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

end PEqualNP.Outside.V_meta_111896__k12_aux

namespace PEqualNP.Outside.V_meta_111896__k12_aux.PermInputs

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

end PEqualNP.Outside.V_meta_111896__k12_aux.PermInputs

namespace PEqualNP.Outside.V_meta_111896__k12_aux.TableSearch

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

end PEqualNP.Outside.V_meta_111896__k12_aux.TableSearch

namespace PEqualNP.Outside.V_meta_111896__k12_aux.BaseMask_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xffa0a000ffa0a000ffa0a000ffa0a000ffa0a000ffa0a000ffa0a000ffa0a000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xffccffcc88008800ffccffcc88008800ffccffcc88008800ffccffcc88008800
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffffcfcc0c00000fffffcfcc0c00000fffffcfcc0c00000fffffcfcc0c00000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffffffccff000000ffffffccff000000ffffffccff000000ffffffccff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfff0fff0a000a000fff0fff0a000a000fff0fff0a000a000fff0fff0a000a000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff0f0a0a00000fffff0f0a0a00000fffff0f0a0a00000fffff0f0a0a00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffffff0ff000000fffffff0ff000000fffffff0ff000000fffffff0ff000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xffe0a800ffe0a800ffe0a800ffe0a800ffe0a800ffe0a800ffe0a800ffe0a800
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfffcfffca800a800fffcfffca800a800fffcfffca800a800fffcfffca800a800
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfffffcfce0e00000fffffcfce0e00000fffffcfce0e00000fffffcfce0e00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffffffccff008800ffffffccff008800ffffffccff008800ffffffccff008800
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffffff0ffa0a000fffffff0ffa0a000fffffff0ffa0a000fffffff0ffa0a000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffffcffc00000fffffffcffc00000fffffffcffc00000fffffffcffc00000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffffcffe0a800fffffffcffe0a800fffffffcffe0a800fffffffcffe0a800
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 24), (8, 40), (16, 24), (16, 48), (32, 40), (32, 48)]
def r1sG : List Nat := [8, 8, 16, 16, 32, 32]
def r2sG : List Nat := [24, 40, 24, 48, 40, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [17627085809688]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4040404000000020200000202000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30303
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab57
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (12, 13), (12, 28), (16, 24), (17, 21), (17, 25), (20, 21), (20, 28)]
def r1sG : List Nat := [5, 5, 8, 9, 9, 12, 12, 16, 17, 17, 20, 20]
def r2sG : List Nat := [13, 21, 24, 13, 25, 13, 28, 24, 21, 25, 21, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18730437643544]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa8c5084c
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030308888888b3330000cc00cc020202020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 34), (3, 11), (3, 35), (8, 40), (9, 11), (9, 41), (10, 11), (10, 42), (32, 34), (32, 40), (33, 35), (33, 41)]
def r1sG : List Nat := [2, 3, 3, 8, 9, 9, 10, 10, 32, 32, 33, 33]
def r2sG : List Nat := [34, 11, 35, 40, 11, 41, 11, 42, 34, 40, 35, 41]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36296920344610, 36322589483560]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 22), (6, 38), (16, 48), (18, 22), (18, 50), (20, 22), (20, 52), (32, 34), (32, 36), (32, 48)]
def r1sG : List Nat := [2, 4, 6, 6, 16, 18, 18, 20, 20, 32, 32, 32]
def r2sG : List Nat := [34, 36, 22, 38, 48, 22, 50, 22, 52, 34, 36, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [35262018495522, 35261783614000, 35210445336612, 35210478887970]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8359d7af40ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a802a8000000011001100110011aa000000aa000140014001400142200220022002200000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xad14ad446884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00f921f018e06d1ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf5bd129f45ae2ed0a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 32, 34)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_45 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 11), (5, 13), (5, 21), (6, 22), (7, 15), (7, 23), (8, 24), (9, 11), (9, 13), (9, 25), (10, 11), (10, 26), (12, 13), (12, 28), (14, 15), (14, 30), (16, 24), (17, 21), (17, 25), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (20, 28)]
def r1sG : List Nat := [3, 5, 5, 6, 7, 7, 8, 9, 9, 9, 10, 10, 12, 12, 14, 14, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20]
def r2sG : List Nat := [11, 13, 21, 22, 15, 23, 24, 11, 13, 25, 11, 26, 13, 28, 15, 30, 24, 21, 25, 22, 26, 23, 27, 21, 22, 28]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [9977327848216, 11034107974923, 22020449048598, 9925989567245, 20920937551893, 9977546020875, 15423564486667]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 20
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x17fb7273
  | 5, 0 => 0xe1e622f0e05b7550ce52c4fab41bdfa3a09b4a5b989ce8d78f9570a7887f5fa97f95d5886df9f35f5f84236f526e3f6d4f673110433f097027b9bfe12515df9720f514d614e17f6b13020185004cc024
  | 6, 0 => 0xd5d7a2ceb41bdfa3aacb8ff092b4184b62f72036569c8b90564c935634b0cb8f2c356191258c480e21a8620b1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaaaaaf0f0f0f0cccccccca8a8a8a8ffff0000ff00ff00c8c8c8c8a0a0a0a0
  | 0, 1 => 0xaaa0aaa0333333330000ffff0f0f0f0f00ff00ffff00aa00aaaaaaaa55555555
  | 0, 2 => 0xf0f0f000ffaaffaaaa00aa00fafafafafcccfcccfff0fff0f000f000ffcccccc
  | 0, 3 => 0xffccffcceeeeeeeeececececffffff00ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x18ae54a8ec62d5462a140a31190e53152b6a8c533254728952a3808c95188a8628c462bd4464b9aa32a58b51a8c54a8c462a1467118aa3118a45
  | 5, 0, 1 => 0x188da4a8cc542d7383152a23152d5
  | 6, 0, 0 => 0x18b062a58023152d5c8c462a58031192e5188c54b5862344a96188c54b186231535618a862a587c118a96188c5481803118a9500c462a146236ca961d8462a5872118a96
  | 7, 0, 0 => 0x3118a95
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1980edf80f03e1e330e4600037ffc000000ffc018300e4000036
  | 0, 1 => 0xedb8733c6003fffc7f0fc1ffc00fc0003801980edf99fc48
  | 0, 2 => 0xe03c00066fff70000e03e6f3bf1e3f0e780fffe003c00078cc39
  | 0, 3 => 0x78fff91fb3efc78cc3ffffff00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbdfffdfaaf13e5e332e4e255b7ffea9b255ffd35a312e4a25136
  | 0, 1 => 0x3995ede873346001564c550ec16a800b255ffd33995edf19a848
  | 0, 2 => 0xeabc4faf7fff71115e4feef7bfde3f6efffffff803c44b7deef9
  | 0, 3 => 0x37dfffb7fb7efdfaddbfffffffe55aa40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 29 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 29 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 29 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb85b6ff4
  | 5, 0 => 0xb49b635d92b4184b52b9fb64472e25f71f16380d0df3a9c508669b7e
  | 6, 0 => 0x7f5dffb9202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x7f
  | 6, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 9, 11)] (by decide +kernel) (by decide +kernel) low_45

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 20, 21)] (by decide +kernel) (by decide +kernel) low_54

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 34), (3, 11), (3, 35), (8, 24), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (16, 24), (16, 48), (17, 25), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (32, 34), (32, 40), (32, 48), (33, 35), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 3, 8, 8, 9, 9, 9, 10, 10, 10, 16, 16, 17, 17, 18, 18, 19, 19, 32, 32, 32, 33, 33, 33]
def r2sG : List Nat := [34, 11, 35, 24, 40, 11, 25, 41, 11, 26, 42, 24, 48, 25, 49, 26, 50, 27, 51, 34, 40, 48, 35, 41, 49]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [18730909181976, 36365639821346, 36365658101808, 19834715842840, 36322859423784, 36326985115682, 9977765306891]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa693b8829113e5436ecbae43
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0a0a0a0af0f0f0f0000000000f000f000f000ff0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a00000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1f4697446ac6885
  | 6, 0, 0 => 0x68d15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff30737e00003fff00e07f8000003fc01e1c1f8cc1cc07ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffbafbff55256daa00b27fa484957fd13e1c9f8cc3cc02ab6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x46c8c279
  | 5, 0 => 0xe4fac21bcf831c9dcf7e460ec7c13f32908cb1e85bafac8c56eb0cc30f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x694a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 13), (5, 21), (5, 37), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (12, 13), (12, 28), (12, 44), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (20, 21), (20, 28), (20, 52), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [4, 5, 5, 5, 8, 8, 9, 9, 9, 12, 12, 12, 16, 16, 17, 17, 17, 20, 20, 20, 32, 32, 32, 33, 33, 33]
def r2sG : List Nat := [36, 13, 21, 37, 24, 40, 13, 25, 41, 13, 28, 44, 24, 48, 21, 25, 49, 21, 28, 52, 36, 40, 48, 37, 41, 49]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [22041857428760, 36305510410276, 18730909181976, 36356983432240, 13215951296525, 22011909576725, 36370069663780, 36322623169576, 36335575181348]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2e0f10c0
  | 5, 0 => 0xf6b9c127f62dadc8d7e23895c274fe1caf7648c1aeea3562abdc9c9a89de6e527a391361625a9f314441741443e2c35c429af5ec25974e29241a034816690e97
  | 6, 0 => 0xe3c1d732e335c3d3cc9e836fc2be4c71b9bca21d782e51cd76e6845d6888f6dc653667d859e2dc9a30ead9672f8f29321944d73e
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0ccc0ccc0ccc2020202020202020cccccccc8888888b300330033003300cccccccc00000003333000033330000c0c0c0c080808080033003300330033
  | 0, 1 => 0x444444444444444430303030303030300000000444444473333300333333000000cccc0000ccce22222222222222200000000cccccccf030303030303030
  | 0, 2 => 0xccccccccc0c0c0c3333333333330000cc88cc88cc88cc8b333333320202020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x8887a5402229c950146223941018888500c48781403129c0500c44435402220c951b04441980018881400d0a02d40242809500c4830140518900500c47219405188815
  | 6, 0, 0 => 0x31110f500c445396631110a6188e4429a431110a6008885254031110651b0444298031110a50146222140312140518a244298a31110a6
  | 7, 0, 0 => 0x31110a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x383ffc00000efc70738000ff0fc000000ff000000003bfff00f
  | 0, 1 => 0x1f8f8c7f1f1f0038f8c40ffff0fc03fff81c1ce03ffffc0e0e0f
  | 0, 2 => 0xff8383ffff000e073ffbf0000e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fb7ffc82424efefafbd249ff2fe4a4a64ff494269293edb600d
  | 0, 1 => 0x1f0f0c761b1b001050436ffff66c02daf83c3ce01b5b589e4e4f
  | 0, 2 => 0xffdbdbffffdbde9f7ffbfb6b6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 27
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7a6630a675528926625a9f31542f11a4
  | 5, 0 => 0xf4e5e058e822043fe3c1d732e335c3d3db720a32bdb61824848fb5f97c27949e782e51cd76e6845d6dd63c3a6cdac68f6a00ee96653667d861c1332d59e2dc9a3159427d30ead9672ed2432c2baa31592b4bd41021bc99d51bde04401b53de3b12af04df120450360182928b
  | 6, 0 => 0xe054aec2d3b21256c57e2f84c2a4578ba323d1d6938a29818cff9f0a6921a5eb433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000800020000610406008080000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x288
  | 5, 0 => 0x2300535dad8ae36c4623
  | 6, 0 => 0xeb626ce5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 22), (6, 38), (8, 24), (8, 40), (10, 26), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (16, 24), (16, 48), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (32, 34), (32, 36), (32, 40), (32, 48)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 32]
def r2sG : List Nat := [34, 36, 22, 38, 24, 40, 26, 42, 28, 44, 30, 46, 24, 48, 22, 26, 50, 22, 28, 52, 34, 36, 40, 48]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [35262018495522, 19851878869016, 35244805855272, 35244838629410, 35244805071396, 35270574875172]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x11eb4acc
  | 5, 0 => 0xb26930b2a9f7b89e4a70dfc04a2fc11a31c95a6217b655ee
  | 6, 0 => 0xb88e7d9fa4e5cfaca21300479e7b792b85d3f3cd7d2307bf4a759e841a38d81401faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000154015401540154008888888888888888000555500005555aaaaaaaaaaaa000155555401540154028282828282828284444444444444444
  | 0, 1 => 0x2aaaa8282aaaa8285555555544444444aaaa0000000000015555414141414142aaa80002aaa80000000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3b61057291059615857a9605610485761545
  | 6, 0, 0 => 0x9610857961086796104607961550761045379610679b61067d96106c796106
  | 7, 0, 0 => 0x796105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00000000ff0fe3332f00ffffff000000ff00e0f0e01cccd
  | 0, 1 => 0xfff0ef1cccd0000000e0f0e0ff0000fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92aab449ff0ec3332700aabffffffcdbff02e4f0e13cccd
  | 0, 1 => 0xafff5efbeeef892000af6f0e8ff55406d554
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 14
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe18ea52dc85d54a0c6330426c492eaf1b8fa4c25ac1fffb295bc810195a2cace93787a547b5fe0e64c93db9b3b0dd7450c99170a00ec874e
  | 6, 0 => 0xef945754e96adfead1229a47b0c2758f8159b529616ad6cd5f32b75e4a8681083ee011902957f7c720b8053b1c67ee0b1a3d9d9112ad22850c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xe10161012101a1010003000000010002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2fef5721688
  | 6, 0 => 0xc1249699249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 34), (3, 11), (3, 35), (4, 36), (5, 13), (5, 21), (5, 37), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 24), (8, 40), (9, 11), (9, 13), (9, 25), (9, 41), (10, 11), (10, 26), (10, 42), (12, 13), (12, 28), (12, 44), (14, 15), (14, 30), (14, 46), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 21), (20, 22), (20, 28), (20, 52), (32, 34), (32, 36), (32, 40), (32, 48), (33, 35), (33, 37), (33, 41), (33, 49)]
def r1sG : List Nat := [2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9, 9, 10, 10, 10, 12, 12, 12, 14, 14, 14, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 20, 32, 32, 32, 32, 33, 33, 33, 33]
def r2sG : List Nat := [34, 11, 35, 36, 13, 21, 37, 22, 38, 15, 23, 39, 24, 40, 11, 13, 25, 41, 11, 26, 42, 13, 28, 44, 15, 30, 46, 24, 48, 21, 25, 49, 22, 26, 50, 23, 27, 51, 21, 22, 28, 52, 34, 36, 40, 48, 35, 37, 41, 49]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [36314100213794, 22020533652245, 36370103218212, 11034107974923, 9977327848728, 20951187396619, 36344165115940, 9926225765131, 22050480917784, 36314268705316, 22020449048598, 36365725210672, 19834698999832, 36322656592424, 36314100344868, 9977546020875, 36365606921264, 15423564486667, 20921342501909, 36365825090594, 9925989570573, 20950969355032, 36344164984866, 36365825090600, 19834277793048, 36314285483042, 36305678770724, 36344334260264, 36335575181348, 22071988783894]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 69
  | 6 => 586
  | 7 => 1425
  | 8 => 445
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe116606ee05ba2b8dcf054c4dc928f13dafad50ed5a45d68d38df7ebd2fd3d41cf0d88d9cc5b6be1ca6b018cc476050dc1fd0eb3bfae5b35bc758fbcbaadd56eb6508451b1e1616eb0ea1728a9eefb2ea4a48c63a24b02309e23dfed9c0b544f95d86ea993e724658acc4db58649ab2384e33772789379a377c0c6b56ddb9c206a27c65267f285dd6429723861da037b5eef9f735a1dcd6c57a79cea5654b9c750a1358e4d758f634c0ce832411a5e7a3e382fc13a0ba5cf3964083237c17f0033a128ef313622122fa5bdb12f85125b27818dc721477e2c1d7e6a871cb7dca81985911d18d86ac314cc2c0712389a761157b780110a23010c645a6d00e1716f
  | 5, 1 => 0xfd4c544df8dccd6ef1ce14c3f0b89d84e2012ca8
  | 6, 0 => 0x1d14c2cf1bea85751b663ed11afd64681a38ff9c1a2f686319485b0c1874228418292d9717b5b07c17a19b70177c24c6175fc0c4174e6e95174a87f9170b83b1169d22de16645b0f1618a86e16034669155fe54814fb930c1493f6ed13c8854912d0d9741206649d10fabdeb10f67c01107a047d103bcf4e101ac3c80fc7e1e40f8e6a330f4aea010f020edc0efd143c0ef13b080e33bed60e20ef520dc89b1c0c64472b0bc500b50bb2b8d70a1a13b1098a9592090c0b1d076aee6106071a81060264ef0558271f054e9db30525480c04fb042104d08f6604ca549203e97c2003b34bc0033467a502ed76e002a19a1f021246c7018e0023010560400024113a
  | 6, 1 => 0x39b487b6376f1a2a362366d035ebfe2134d246ce3462e0c6343b398e32fc7e7c32eec14b32eafe2c32e809183249868e322895b231fe05c631b494173184a8823157922530cc0c79300f82182fc8c5512ecc4cda2daaeabe2d5704a52d0c38eb2c85a2af2c548a0f2c3c61902bedc5d12bad4efb2b8182302ad4a7602aa5db6c29635a19291698272914c56c28ba0ca6288899a127bd942f27871f9e275207ed254f633224cfd96f24cc818824cb68d524aba29f2474a4ec23d30b4e2369c365220157de219bbe502195cc5e2177d514217163b7211e8e832077a718205713b7202215df1fde28751fa04fcb1e879a461e3308ee1e1c83941e06cafd1df611d5
  | 6, 2 => 0x536d6fd35311ad6052f37d1252e5a07951ee21af51adf394507e37c6506a59ac4ff7b9d84fe04c8c4fde0d8b4fc732c24ee901364ee7389f4ee591624d461be34cb976e64c5415ad4c3d162c4c02f4b54bcf77c24bbcfe6f4b8326154b51722d4b1c7dbd4aa44b274a5eb54348abebed483a27ba482de42047d6d8b747c3ae2e46ddb19e45f7fc1c45e2aaf84542974f451a7cea44ced9c644b3d8494478770d4471141543ba86a74395927c4354541143143ea742ee134342d9c05342d2ad0f415c31d14110d8f13f27a1e03efccea83e0b40b93df477883df3477c3d82e26a3d6089e83d55c31d3d47c54c3d3b31793d33f2403c9118313b068b1b39d197a9
  | 6, 3 => 0x748144ff74297a2b72ff91c072c69da672afe01470c44dfb708108ee6fd709fc6f530d7e6e77356e6debb9316d6870fb6c06ae1d6bd642f76b577b6f6a5676746a1490fb6962722868b35b7268938c7168791b1267d0e3a76794fcbc66ebafff66427f5765de5ea665953d1d652ad94f6529b0db638de026631b9f2061335c8060fbb54460da35f9608a56a15f58ae685f3c4d2a5e7ed4cc5e04f39f5dff2b7d5d77f8b95d661d725cb1fe155c3f88915b7f1d505b49d8815b364bf55ab50d465a85c6545986e798597b9993589e91c25866b3ea58645a935851a5515803963e57f632895738c89656ef05375621bb68556997b55505907e54ae798153ee4c74
  | 6, 4 => 0x8eaec0838e7327fd8e33b0768deab91f8dcf62c68d3ea8b88d0a8e208c88f5dc8c526fab8c43bf138be983a38b6914fc8b21deee8ac8737d8a5041d089a720b08874d7d5884d58cb87ddfdd8878e82d6871b09608665b59d862bc9f585af67a98528f73a84d9b92284bd95088445b681841b471a83e5ff0f83e1bb648386d6ce833bb76a832dfa39831e5a5a82f225d8827e3f0c8268dd07821d96ed81f8a66b816587b280ebe795807c9f5a803ad1a97fb78c077f35b6357e5f1b2a7d8764d97c661e2a7c2cfebf7be36d2d7b62aada7b3832d67ad4b3f97a7c125579a4c7f078c7d28f78c60afa78a8d35c782a975376ba363f76513b71760633f3752749ea
  | 6, 5 => 0xa9f946afa90788b7a8f8e37ca7cf13d7a76b4f4da683fe8fa56b9bc4a5288388a37e9dcfa2ff1743a25a9990a1ea2ad1a0bc2fc39fa64ead9f8e79029f62151a9f5457e99f3501339f29cc229e8e2c509e611cfd9e41e16c9d81185d9d24fef49d13f6189cddc70a9ca83d9c9c839d3c9c1e51e09c0710759ba24f159b9c201e9b8360ab9b3e70f19af18e7a9aa465dd99ad77189958866898b74f8d985576a398535c6f981ae321976c0bb196e3c84d96ced107963c038196053d6d95e76a6195311f99952b3fdd94ee303f94c75a87936d6a479323d1bd92a21c779293557992190d4490b3caf9902864028fe5b8198fd8dc358f53be6a8ee932258ed8b1b6
  | 6, 6 => 0xc827eabec74eae3dc743236cc60655a9c5f4d791c4da5dd3c4494e70c422a19ac3859a98c35734fbc3293662c2953df6c25e6102c1da4428c1a4ab1cc1a159ecc1444ecec114101fc057ccd5c03ff592bf7743febe8400debdfd1b76bdace158bd50c0e1bcbcf959bcb10189bc43292ebc371945bb390764bb2a32beba04a7adb95ec9e6b87fba90b8688b53b82e936eb8087ef1b6ee62cbb6adf96ab5cd5659b5c6a763b5a42555b431d2f6b2d81bf6b28ea75cb096beedb05e1bdcb03ee8f2aec02b60aeb94d8daea04310ae9485beae4cf411adc9d1c5ad9cc5a2ad6a12f7acd3d68dacb588eeac7db598abf2ec2cab6e7098ab23472daa5a0e26aa50b8bb
  | 6, 7 => 0xe61ea7a8e51cfaece504f9a4e49d4e8ee43f5fd2e4218a32e3e629a9e2d340e4e14f3373e0f303e7e0caea52e0b33483e071fea5dfe6ba8fdf3a5626df299cfede12dc87de096950de00d509dd8e95e3dd568f58dd197658daedcd0bdab08f00d9c2dd0ad9a47bd8d933dac3d881f9bed82c76d1d81ae453d7852006d6e4f247d6bc0d12d6b0e5f3d6aedc57d66796add60f57f3d6066d14d58301f2d4f93086d4bf194ad4b5b823d4b3df38d3f250b1d38df7ebd37d0598d35d9348d2b664c1d239df1ed1ee4dc7d1734113d0c8ac64d0bc9dfad070eebfcfb98d79cec1f621cdbbce3fcd2f9a87cc56a743ca98c28ac982d2efc947d362c943a257c91a787f
  | 6, 8 => 0xfa861961fa1bd678fa1ad21cfa11c818fa0ec233f9f6a795f91f3118f915588ff90c6186f8e5bc35f8ae5942f6fa9de0f6d03a18f68ea189f5e027dff5c25693f5b89c88f5a360b9f572ab53f52b5d99f524d58ef49b58e2f4749f5bf446d4bcf41cec82f3b148c1f360d839f30c1971f270464cf2193e2ef1bfa95ef10cbc94f0232510efc584bdefb35925ef83f0f8ef739596ef57bc76ef3dc734eed16f34ee283025ede70a39ed76533ced6437e2ed2150faec54ce04ebd05985ebaa81f1eb1f5cf7eb07796deae5097fea345496ea05bfe9e9bc24cae945c1bce9153832e8c56f10e84903cbe8341b1be7d9a2fde74c990fe74469afe707d935e6c4c8c8
  | 6, 9 => 0xfedd779bfdd85165fd96621efd88dda7fd196197fcf76e6ffc7823effc38a5c7fb5fa56ffab503d2
  | 7, 0 => 0xceaf2070c4eb6810c3ee54d0c3154750c3025590c2d1daa0bcd61570af1588d0acc9fe20a49c2db0a3643350a2e15390a200d4a099a7b440985ef7e097f4255097e4be109357ef609309eed08c98cc608c04d1d08aa557f088ec9d5086df8bb086835270835910108198c990805d13207fdaf1307e4a9c907d5316f0788554106d1977a06d133fa06a471e50644efc80620bd3c05b2eac505ab6a77059ffcd00583d111055b94ea0558271f05406a460535e85f052c6333050f8f1905079cff04943b9c0474d6a1043d33b903fcd6e203ddc979034aa84a0342ee7a0311c44902463e4701ed2ce501be086c015f4010012c0b210101155700fe21ef00c69bbc
  | 7, 1 => 0x18917f941877b407184a9daa181b6ec818086f5217e67a9117e17fa417d4073617803e9d1747ce40171bcf5d17155ba216f8a2b716e3f63b16a0d74d1682538b1601e6a615d9e630159e41e5159dc5ad149a4ea1142d19c61423330213ac2e7a138b29e31370e8061357233a133bd6551332ca01132f6d151326d68d12dc1a0212d4145e1229b727122391de12238fbb11bbe65411b98cfd11b319ac1182c6e9108dfb001082e40b1073336b103915950fcf05c80fcc143d0fa1b6220f88b3880f5e8c8c0f4449ac0f250b2c0eeac9300ecd7e060ea73b9b0e5684bd0df46e470de050250daeef0b0d6773300d1a20270d16ec7b0d152e4a0cfdf2310cf96de8
  | 7, 2 => 0x2422aaa32405f5cc23efb98523e95a4623b0b50723949ba32394185323450ca4231e048e2308cf9f22edaba222b12ef022a39c5a227289a022471aec223ec96b222383cc220e8aa6220099e721da66e82199873d21914e6a217fbd7e2176a61621701c68216cd56f2164fee0213b829920cb0c8a2016bee31faa0aa01f020d2d1ea89fbe1e8c7e6c1e85d81f1e4d154f1df5c4f81de93ccb1dbff0491da33ebf1da1c6791d7bfcf51d64beba1cf266f11cec56da1ca1fc5c1c9476741c90119b1c6686f61bbab6d61b77905d1b5aa7ce1b50f3c41b5005df1b3609e11ae554351a67ed6b1a5d2a9c19729319196c97d41907eea118b26e2218ac6e2518a28870
  | 7, 3 => 0x3092718e306caa7b304cf6a4303247ff302f8f99302c87ea30228a362f2d333f2f27ccae2f15f2d72f03ee1d2ed106232eb036902e807d002e3973762e1f778a2e1d68462de3d37c2dd025012da924992d7eac952d4ca52a2d1e106a2d0b08af2cfe05ad2cbfb75d2c002f4b2bb7e6892b7e36a02b763e862b6b82922b641f9a2b411ce62b2f03cf2b2189222b1126e02b0c54332af61e482ad101ba2aa3544e2a20277c29d523c1292d555f2920d6ee289037b82830cf20281e7a94280ef3e627b11bd227872db9270591c126df5c3926de0b2926723f672660d570265099e325fd7cc625fb5ca025d1e1fb25897d4e255eaa5024fc8f4624a4de90246a0b8a
  | 7, 4 => 0x3cb7623b3c7bdb083c3d1c933b9f59253b4b9e023b22fa393aa0418d3a57ddc13a53774939f7320a399d2fed396fe223393fefff38f9f1d038f7929f38f267cf38879a0738727b7f382e8b0537bd292237b5a972379e351a375cfd2436c90eb03622fc1e35b1253035a12634358231293574f688353b912135389f973532e67c350e8d4335017f84350161a034f2ac5c34de448634b7dd4434b3dda7348f27bb34824e4b345d49fb345c48993403b3df33ae2858339a4d6d3396271033901720338b1457337098c0334e08c73344a17a333fecef33102a5c32f5b1f632c69f343272440c31fe05c6318e383a311656bb30f8fd8130f1220030c0ac5130aefd9e
  | 7, 5 => 0x4910e1cf48f220d548ebab6c48eaf0004887d501486b9cc5482de4204819470e4804f0f947d9b37e479405e3473a6d92472dfb7b46ec16d446b099304646852c463f6b224634668345bd00e645b3e40645a31e8445745bca44d0438444c9180e447f5f9c445bc38044435040441ced8e441082d643ff470e43f8662a43f4158c43d0d33c439a4236437f917b434f22964340b35a432c864e42f9159c42d94c2d42b50acd42a5c7fd423d3c4e41dcf2c1418799c540e06b1a40d524be40a1669c407e9ace403aa2ec400d5dbe3ff162513fed531a3faa646c3e12c7723e1092463dbc044b3d967a183d71fd593d6aff013d51cce33cf4fcd73cc1d84a3cc11777
  | 7, 6 => 0x535d66b7535b431e535619125302a9825301942652f219fd5298dbaf528577355271f78f524b30b652267abf52131f6c520b52db52084b2c51df53f851ccfdab51a88ed9518ce16f513f899f50f4e59f508168075079de065008758d4ffb3acc4fb750c94f968dac4f6848214f5a6fd74f3760584f0a1a614f09552f4ef588884ebaf2674eaa869d4e162c9e4e10be834dbdc7b54dab360f4d2efb144cc3be474cc0f5cc4cc021bd4cae6cf64c7354544c64270a4c1de4d44bff6d424bce73ae4b5a26174b59e9114b2fa7b24afc9a304af763d34aee95694ad286cc4a80ebab4a07ce474a058ddf49e27c2d49da573b49a58b5a4994dbb9496f2afd4955a3ff
  | 7, 7 => 0x5dfc82eb5d97f1e35d6f4c635d6ed9405d44ea225ce708675c8704475c8048ac5c7c04cf5bc6de3d5bc170ea5bbd4f985bb9c0fe5b96d7675b78f32f5b62bd445b60eb4b5b3f5d3b5b26af105aef23a75aca5d735ab8a9c85a79a54a5a757c235a6ea6af5a5f46385a4eb54a5a0f56b159f31a5b59f29d4559c4b28558eb419658cb110658c7185158af6a5b58acce975896ffd4587efe8c5874c9ef58039e4a5791de27578a7e9756f51c3656d56a0656cd3b85567e3b71566966d9565e118d56461903563d1d9755eaa36555784b9c5539a68b55204f805518c57f54cd266354c0169154b9eeba548cc5b55478803b5431b23f542a9fec53756e9b536d4d26
  | 7, 8 => 0x69b46fdc69a27c50698f8f776948154368e0d73468cdc736689eda766822486e68155dca67dd5bb26796f16a677efbbb6722c01366f87fdc66eb36e166c18c7966c0728d66704cbc661f526265e93dc065df9c0165dd7ad365dc5d0165962e4f656b230a655c4e5a6539ae46652e1b4b652bc5bd64499c7663b72ebb639a5bfb63629167634e7c64632a33a462cc084362bc2e5c62adb27b629c6e7c628c736e628562b1627d29de623567bb61f81b1561f7222a61d21e8961c76273617a36ee6158d64e610788a560c4413760c081b7609ba3ab60808b5160431aed60222eeb601407685f4dc09b5f48864b5f0f6f2c5f00935f5e6399fe5e2b0c335e278f0e
  | 7, 9 => 0x72110115720d40d571faf0d171ebea7c71bdbdbd71ae856e71aaa04f7162bd45715db15b7147cec7710fb16270e3dc6970ddc82b70d14bca70cd5ae470827fab707fa6697044bd27704395356ff228d76fc2e2136f987e2f6f508a4a6f2eb18f6efd96f16efc04706eec8df16eabd4e56e9fdaee6e8e3d2d6e89a2ed6e73d1506e27620a6e25ed676e0d8dc26da936f06da404a86d96c7aa6d72199c6d70ac7d6d6cbf2a6d567dbe6c90fd2d6c873f416c6b07056c62595d6bd97eea6b9ca6a46b54a6466b3dc66a6af00c856ae415186ada373b6ad5748f6ac5e7666a9e81306a6356dd6a55e1356a4ef8b06a38ec4f6a161b426a0ced6c69cae70769bc6b26
  | 7, 10 => 0x7c14ddb87bac4d1a7ba9e04a7b7f7b577b761cc77b477b657b28e4477b1858667aa33c1d7a7fc5a97a6b9abe7a5716df7a45e6c37a451b037a3c4e2f7a02aabd79ef6f10799ec6d3799527fc7978bf7b797173657941415e78d0df78789571ab788c2ff5788a7b69786dfc597840572677c666a777c16df6777d3156776cef3577540ede769bd9d37685a3e8767020b6765f42f57647eb127630f081760633f37603a2dd75985b98758c4baf758859847563c628754e913974f44fdf74aa61f1749b279f74926bd27480d247747f65287460b4887446e12373af0a6e7372295073609e99735d3d7c734c9f7673372e187336ca9872a62222725ce89b723416fc
  | 7, 11 => 0x882c96a287eb04ca87e29fff87dd26fb87cdfc7f87b8204387b698fb8744881887428a318738119c8700b65a86de27e086bb989c8618a37a85d188c98574e552856958398564d4d4841371a883c05fee83b377ea8394a9d4838cae8a8341e6cc833e3f82831ec89d82e7ea29828f2ba382771924825b03ba8232e664821cd3da8203d88381c08e9b816d22cc8167be348147aab0813346f98111636880e3c6c680df133980c6784c7fbcb9d87f9934147f6227847f4b0fa57f2e03877f1a8fd67eed37017eb814087ea0af847e7ba7e07e76f86c7e6b005c7e62c7897e5eb0787e0956ae7de5e2f37d6f894a7d5e01fc7d4a419d7c9fbb307c85f1297c1e4b62
  | 7, 12 => 0x9819682497a6b384974a5a399747c8749736985896e3c84d96d01321965c9589964c72dd95e626af953aeabf95302760945db6579445b55493f1ac0093ecc457937ec4bf93593a8c934ff48a93384e8a92f9ae4292d7306992890d2d92646ea391b813ea919631ea9180cfe5917d6985917016bd9061903f9033b5248ffa943c8fdac9c18f839b2c8f6e663d8f648a5d8f4ddcde8e9288ef8e9106df8e6302838e4e62f08e46ca478dca957e8d95a0e98d8b33df8d7869e68d3e72748cbb13f68c8e4dfc8c86d0e28c3afb688c13567c8b90331e8b55b5f88aeb1c628ac8737d8a8e0fa58a7a9db88952d79488ef6b0288d4431e88cc1d94888486d18856635b
  | 7, 13 => 0xa18ed7a9a1827db4a13deac6a13530fba1197445a101dc92a0f982e0a0be116ea0ba2447a0a58af5a093d74aa0855b69a06bbb55a03a73baa0069f599fa9c7779f9d3cf39f67cab99f219ef39e99c5e79e58602e9e56811f9e4ff7719e21ff889e0214fd9dfb72369dc5ba499daa7bcd9d78660b9d70dda59d185a189c89e5a99c6d66999c635fcf9c44bee19c27b13a9c0945a09c029e899b9703f59b6f9ad19b5bb1f19b53791e9ace43989a850e289a67f3379a4707359a43ff869a3d974f9a201cbc9a030f4099ba47d099709f4d995d02aa99487aa8993a66329903f63698f5fe4c98c6cc9598b9ce0b98a4197098a206619865c5e99836ef26981d3ae3
  | 7, 14 => 0xabf783c4abec8067abea6f0aabd61055ab7b52adab78be69ab6e7098ab65e7feab377bdcaad0b5fdaab8de38aa996aeeaa82d705aa452991aa0b2f28a9faaec3a99d6bb8a99cd265a9925c3da9744f92a944cd73a9375109a927f774a91c9a54a8f8787aa8e171a6a8d0e661a87ecf47a826a19ea7e9d052a7c8dcf2a7b134a0a78974f5a76b4f4da7352dc1a6768364a5bb3035a54714f0a4b7b929a4428a2da4414996a429012fa427599ba406231da3fac521a3ec86a5a3cc32b4a3b4a789a39c9fa5a3898700a3731f65a34e6e53a33be304a304b735a2a0d34ba28e19baa28a69a4a241a4fda23614c8a219d787a1c22db6a1ba0f55a19e3635a1987d1a
  | 7, 15 => 0xb7f96484b7d3b0e4b7d0812db7c1e9f1b7bed18eb758a4ccb7542c07b737b8cab714a43db709617db7067d66b6d59dc0b6c4937ab6897ce4b66d64e5b66361b7b6622457b5e1844eb58df277b566e59fb533f09fb52bb7ccb4b27f72b46a8797b4122ae2b3aebd22b36c0fb2b34fb490b34d471eb34bd9ffb23a39a9b21b0712b20837f8b1e6130ab1d723d4b1a60c98b177d426b1514e89b0ec7e09b0e9a2f8b04b2ef4b02b52ffaffa437cafb5dacfafae9a9daf5eac3aaf552038af0603d3aeba08ffae809003ae7a07f8ae6c4ac7ae3592bcae16ce58ae1444a0ae0e74b6ada61f2ead79fb17ad5c62cbad13ee5aad09eef0ac614bdbac40fbe5ac2a5629
  | 7, 16 => 0xc621d4a3c5c7c6c5c5c197f6c4f17c22c4b98e87c47ed87dc45b15b3c4454f72c3ce4e45c3cc2dc0c368bb42c35d868cc34137aac332d223c2613d87c240546fc22b236ac1fec366c1d9b175c1a1f633c172c3d7c1438dfbc11444cac10c93d2c0de16d9c0c020cbc093a4c1c04efcebc0324461bfdb0539bfc2fd55bfb71b14bf8fc338bf6dea7dbf4ca0e7bf131bf8bf12365abecd8a39beb90e1abeb0c754beab9042be769f18be4929dbbde508e2bd5c6ceabd481cb7bd3696c7bc60d16abc3f2f60bc242858bc1d4022bc1ca523bb49c479bb2415dcba765521ba4d6184ba11dfdbb9fb3ed2b9720104b9238bb6b8b4c543b88ec8b7b848deaeb80431b8
  | 7, 17 => 0xd11efea4d10ff778d0e32412d0ac9008d094765bd092986ed008a737d00843b7cfd785f5cfb98d79cf73c5f6cf57e870cee27a34ce9afe59ce95b829ce8f36dcce52f9a1ce4058d3ce2cf911cdc6324ccdb8e0f1cdaffc61cd6d1f43cd4ee83fcd3ae17acd1c0494cd197cd1cc5e9a47cbcbe528cb8e127bcb877e07cb6cc003cb5012d4cb349801cafc3a61caf513c9cae7dc61cae24f8aca7074eec9f3d846c928a34fc8f2c84cc8e39c9dc8c9026fc85246a6c7fc6e05c7b58e37c796669ac78c45aec7807e31c77fa827c76ab8eac72a8082c722d832c722c4afc71e4066c6e637d6c6df3be8c6da70acc6d9a3e1c6d01dfac6af14d6c69e7be3c68d83fa
  | 7, 18 => 0xdc8e32f7dc7a461adc20ac21dbff3966dbc217ebdbb620e8db94eee6db94482ddb6dff49db39e041da8b8405da868036d9e0ee8ed9ae803cd959f241d93d87e6d92e8571d91a05bad8d386a4d8940a09d825c4b2d7fb9027d7dd9946d7db0a89d7cc8471d7bbce97d7899138d734ab98d716699ed6827ea1d666a11bd5fede1cd5f72ec6d5f52615d5aa7164d5a576d8d57fac65d57f7a4cd5335dd4d5220327d4f171c4d4da15bed4cd42abd45e380ed45bfe01d3b44c3bd3627602d35e167ad2e4209ed2d5e35ad2b65212d29d8d76d21a4e1cd20b4d0fd1e84d7ad1dca0f5d1aafba8d195e9f8d1816841d176bfb4d16ca0bed1566dadd1563e9cd130e37a
  | 7, 19 => 0xe6d3c175e6adf3a5e69551c9e6334511e61c5f1fe5e1b3ece5d3fff0e5bab4fce59b1104e5465ba0e542f83be53126b1e4f4edf7e4a63fcce4930f01e48f5f95e3fb0dd6e38f2d78e38d55f2e38ab7aee37f5dabe3128638e30df211e2d1c9bae2cbffe1e2c4d993e2a3a791e291fc44e28a04cae287a60ee26bca91e20f3f10e1e80fc0e1e47322e1d5d790e1842f02e16004fee1410c7ae1360107e12a643fe112c699e0e275e3e0addcd6e09b68ede0756c61e00dbdb6dffb111edff6760ddfce5343df99d6a4df96d62fdf4ac80fdeeaa3e3de9849e3de91cd35de8ede08de51811ade25f21addf86865ddc853e3dd6aec7fdd32f182dd22f5f6dd09945f
  | 7, 20 => 0xf1411580f100029ef0be3d76f0b6b375f0b61a27f09af7c6f05e0487f047ce9ceffa4072eff24528efae6c75efa703a7ef95be8def57b8faef4e4952ef335fc1eedcafc2ee8d2aceee803053ee36c9a5ee2ae944ee28865dee091011ee0296c1edf34286ed8d83bded105b43ecfd8260ecf958ccecd30ed8ecc5cb2aeca9c9afec80b68aec41d777ec3903c7eb222eefeb1daaa6eae36aa4eadc87a5ead47602eace13c6eabfde29ea6a2fdcea5edef2ea18a4d3ea043008e9e08265e9942c9ce9799f20e943eda8e93d90ece935373ae8eb87c7e8d36004e8bab8e2e8b32ee1e869473ce85a7ff3e811424ae7fb49e7e77177a8e75621b1e6f44342e6e489db
  | 7, 21 => 0xfe69f639fe24198cfe1daa88fdfd3b6cfd676c26fd414fbefd3ce5b2fd3824dafceac4e6fccb74fdfc28594efbc1bc8dfbbcb1d0fb88fb78fb870272fb50f6a5fb2abd33fb16a3affa80a179fa5d4e62fa3ddd05fa2b1dc8fa0187f4fa00f519f906a581f9008fb6f8eb63a8f8d9e37ef7c43d1bf7bb4c96f7813a1af760f6a9f75b3d8ef7153a95f6b5bc52f66671a5f635a2a4f60c94a5f6071419f55501a0f539d9bcf52540dbf4d2a7daf4cac546f4cac2a1f4b303e2f47849c7f41465ddf4081177f3dbc5eff3733036f35752b0f311152cf2f55546f2a6c099f280ddebf237bfbbf21c2967f20fcb3bf1fe0360f1da7bf0f1bbfcddf1af66a1f1a663b5
  | 7, 22 => 0xfffea3a6fffd9e4bffda8dd9ffb58b28ffa45b0bff945926ff63888bff4a5af6ff1f3ecefee319e4fedb8d19fed227d0feca0541fea4321afe9be3d6fe7e7e7afe6faf54
  | 8, 0 => 0x1d291e511d0c61251c7f660e1c1a73291c1160c61c02e4e51b2750f31ae55435196939d219179537180f157b179ba568178028051723715416ed244d167ebc1d161ad8331512820214b7efae147be17a147387c814445611141f8fdd140ddc3213b478a212b53745126ac74e11c9fc5911b6e00f111d5c611106cdc710dfc44d10af5719108a262d0f1c517e0ecd7e060e9187990de1f81f0d4c5b2b0d359d660cd4669f0cc27f900bedd9ed0b15b6280af1fed60a9f6c030a4a180909efeca509d69a710907828d088c92c207f0d024076954520766c93f0700687906d33f7404be9b5d046cf47e0451cc9a03e5727602c7e1c601dd076b01c0cf2f00f26ece
  | 8, 1 => 0x4307780a42a809fe41e4c453414c63494140373440f62fdf408d44063fd89f2f3eca17bc3d41059b3cc117773c8ae61d3c79d3023bcc4b8e3a9cdd1a3a2919be382614fb36fa74a836aa157735db23933578c84e352b3a5934bd92e333dbc03533c0c90033ac49493357dd273354954532c6a5cf3265f79931dfadd331c32ec3315f0dca30c2219f30b17a1b30a9414830797d6f30452eee2fdad6522f1583e82df05a092dbb214e2c9d909e2c8c60822c8995d12b3beed92ad2a9b42a5066c529ac839628a5bcb426ebfa1426dddbc726c74c0626c5dee7268e2ccc259565192547379b24f1d90e24ba3ed621f40ce02085ba6f1eb180c41dbf2e791d3ebfa8
  | 8, 2 => 0x6952e2d9690b8184690b0d3968b3dea4684ad96a67360e8c6716b47365962e4f655e0be164ede01564bb1a686438425e6430b85d63e033f763d8096f6271ccbe620d6f8d61b0ce8d60f5b64260c081b76091d258608a602b603fd0125f938c875ebd6c475e4f53365e4e7aea5e471a635bf8a09c5be34c245b8b47325b1760205a0f56b1595bb8d458bcfd2358871ddb55da7180555e780a53fb90b353ebb6ee5325690852b2351451a2f1b551726d4d5111b384509f8ca3509cfade4fc5f4ae4d2e4be94d2885244cd3f7294cae6cf64c8d80f44bba97004b550f714b0d46544a93910d48a30f484716cec646cd9c5044aae86243cfd02243cb072843a4cbbe
  | 8, 3 => 0x8b607f798ac1d3288969c355895dd9a188c8f86088ad1ada877f470c87052ecb86bb277686ac8c4885b3ccb185a3bc0f859d96c68513d73f84fccbd184d0ab2d83b31a7d836a9b7e83490ab082fc9636824f20f6824ebd768128f3f381127705810644fc80e1781880d5b09b8077f719807372d07dc3c7c37db0481d7c3a52057ac297f57a98c0657a076bf279fc07f679e8d72b7985c0977937382478e4f5a278684e62780e408477cbd182779b444e773a3b4c76b73a47768bc931759045d8752fd48173e927a173a4843a7278be2071e3fb21711403f870227bd66f36b6b86ea16f056d7b8cdc6d6ed5cb6b3d020a6afb3f026ad542766a314b076986998d
  | 8, 4 => 0xadcd7c31ad7136f2ac719787ab2fae5aaaea7c7ea99d0106a8fc3611a8aceb64a888922ba831e22ca77db8c7a7420870a6ea9da8a64e8b36a61c3eeda558841ea54e664ba4c9dd97a4234630a3ac4ce7a38fee89a304b735a240ba31a156df12a1232981a0c6aa12a08ce91fa039bc459f574e1a9ef0436e9e9b8e0a9e86591b9dc6e8679ce2885c9c26fc249bed4a379bce994c9b0132a19a7f96a999ca9ecb97e4107297a2ad88979476b896f519d9958aec4595546bd0950b535294ea21509406f9df92e1305c923c767591ffdd07917f8e97911bcb6190dec3a290970119906c6bd98f95124e8ed4acb68e3118c78d452c7b8d29a2818c27a7848c0b847c
  | 8, 5 => 0xd3bd1fd5d304bc80d2c7c583d24ac501d1c37e0ed118e234cff609b7cef2f817cedaf033ce63f497cdef810bcddc3d11cdc8ba32cb78c448cb41d630cad7f953ca8c625dca5896e9ca1e5d15c9d81675c98e47ffc88323f1c7abb727c66c1ee5c638f60bc634e73dc58557c3c5825014c52d073fc52293c1c3827a75c3753fb4c2d474bfc242cba7c2157f87c1ad5ec7c18ac36bc02871dec026c9e4bf75efa6be769f18be2c3e52bd880469bb553d6fbab4727ab9fc0058b9a45e1db806c79fb7f96484b7794bf6b772dcf2b6c9277eb6c414e4b6b375dab3c7f7b0b399a266b25ec8e9b141b29ab1107f00b0b62913b0b06ff8b03b1c5fb0316723ae08364c
  | 8, 6 => 0xfffdfc59ff123350ff0a3806fdf4a2a0fc4e4806fb32252bfabb6945fab21684fa359d84f98cef47f8efc2edf87f3071f8037aa5f7a272fef6b00b97f61649e1f4da989ff42e45c1f2c5148df28c5bebf1dccc71f183bd6ff0715766ee9a4055ed6973f8ece046c1ec4ae460eb406b8feace13c6eaac3b0bea15debbe9a376e3e9877a69e892c0b4e6fe5703e68136c5e62388c3e50d18f3e44b50b2e286305de27df1c3e2760958e2182b15e173acfee03fa7b4dfcb65f5ddb2f137dd44ebefdce9ce0ddb9c4d56da70651bda025fd3d7c1c93cd7a6873cd71460e3d6a4388cd6494dafd6363344d5f72ec6d5be2d13d43a869f
  | 9, 0 => 0xf92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc68acfd0c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa42346308ff96af68f8b65ae77cbd18269904ec95d017f515a785beb3ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e017a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00aa55aa55ffffffffff000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaffaaaaaaff000000ff000000ff
  | 0, 1 => 0xffffffaaffaaaaaaffffff00ffffff00ffff0000eeee0000ffff0000aaaa0000ff00ff00ff00aa00cccccccccccc8888ffffffffaaaaaaaaff0000ffff0000ff
  | 0, 2 => 0xfffffffff0f00000fffff0f0fffff0f0ff00ff00ff00ff000000000055555555fcfcfcfcececececf0f0f0f0a0a0a0a0ccccccccc8c8c8c800ff00ff00ff00ff
  | 0, 3 => 0xffffcccceeeecccc0000000000555555f00ff00ff00ff00ff0f00f0ff0f00f0f00000000ffffffff3333333333333333aaaaaaaaaaaaaaaa0000000000ffffff
  | 0, 4 => 0xffffffffffaaaaaa0f0f0f0f0f0f0f0ffffffffff000f000fff0fff0fff0fff00000ffff0000ffffffffccccaaaa8888f0f0f0f0e0e0e0e0ffffff00ffffaa00
  | 0, 5 => 0xf0f0f0f0a5a5a5a5000000000fff0ffffffffffffff000005555555555555555ffffff00aaaaaa00fffffff0fff0f0f0ffaaaaffffaaaaff000000000f0fffff
  | 0, 6 => 0xaaafaaafaaafaaaf00000f0f00000f0ff0f0f0f0f0f0a0a0ffff0000aaaa55550000ffff5555aaaaffffff00ffaaaa00ffffffffff00ff00fff0fff0fff00000
  | 0, 7 => 0xff0f0f0fff0f0f0fff000000ff0000000333033303330333a8a8a8a8a8a8a8a8ffffffffaaaaaa00fff0fff0aaa0aaa0ffffffccffcccccc000f000f000f000f
  | 0, 8 => 0xfff0f0f0fff0f0f05050555550505555ffffffffffffaaaaaaa0aa00aaa0aa003333333333332222ffffffffffaaffaaff00ff00aa00aa00ffff0000ff000000
  | 0, 9 => 0x303030313131313ffffccccffffcccceeee0000eeee00003333333333303330ffffffff50505050fff00000fff000005454545454545454ccccccccccccccff
  | 0, 10 => 0xaaaaaa88aaaaaa88afafaaaaafafaaaa55555555555055500000000005050505ffffffffaaa0aaa0ffff0000fff00000ffffffffffff0000ffffffccffffffcc
  | 0, 11 => 0xf000f000f000f000afafafafafafaaaaaaaaaa00aaaaaa00ffccccccffccccccf0f00000f0f00000ccccfcfcccccfcfcccccccccddccddccaaa0aaa0aaa0aaa0
  | 0, 12 => 0xfc00fc00fc00fc000f0f0f0f0f0f0f00fffffffff0f0f0f0ff00ff00ff000000cfcfcccccfcfccccfcfcfcfcfcfcfcfcf0c0f0c0f0c0f0c00000555500005555
  | 0, 13 => 0xf0f0ffffa0a0aaaaff00ff00ff00ff55aaffaaffaaeeaaeeffccffccfcccfcccfffffffffff0fff0fcfcfcfcfcccfccc5555555055555550ffffffffeeeeeeee
  | 0, 14 => 0xfffffffffafafafafcccfcccfcccfcccfff0fff0fff0f0f05550555055505550ffccffccffccffccff00cc00ff00cc00ffff0000ffff55550000000055550000
  | 0, 15 => 0xfffffff0aaaaaaa0000f0f0f000f0f0fffaaaaaaffaaaaaaff00ff00f000f00000000000000055550000000000ff00fffffffcfceeeeececffff0000ffee0000
  | 1, 0 => 0xf0f0fffff0f0ffff0000f0f00000f0f0ffffffffaaaaaaffa0a0aaaaa0a0aaaaff00ff00cc00cc00fcfcfcfca8a8a8a8f0f0f0f0f0e0f0e0ffcc0000ffcc0000
  | 1, 1 => 0xaaabaaabaaabaaabffffffffccccccccfffffffffff0f0f00000555511115555aaaaaaa0aaaaaaa0ffffffffeeee000030303333303033330000ffff5555ffff
  | 1, 2 => 0xe0e0e0e0e0e0e0e0f0f0f0f0f5f0f5f00033333300333333fff0ff00aaa0aa00ffffaaaaffaaaaaaaaa8aaa8aaa8aaa8ffffffffffeeaaaa0011555500115555
  | 1, 3 => 0xffaaffaaffaaaaaaaaaaaaaaababababffffffffa8a8a8a8333333333333330000ff00ff00ff00aaaaaaffffaaaaffff0000ffff0000aaaa0000333311113333
  | 1, 4 => 0xf0f0f0f0f000f000ffffffff55550000ff00ffffff00ffff0000ff000000ff005555554455555544ffccffccffccccccfff0fff0faf0faf05550550055505500
  | 1, 5 => 0xff000000ff555555ffffccccffccccccffffffffffffff00ff00f000ff00f0000000555500555555ffff0000f0f00000ffffffffafafaaaa0000000055505550
  | 1, 6 => 0x55555555545454540f0f0f0f0e0e0e0eababababababababffffffffa0a0aaaaaaaaaaaaaaafaaafffffffffffcc00000f0f0f0f0f0f0a0affeeaaaaffeeaaaa
  | 1, 7 => 0xffffffff55555500ffffffff00005555aaaaababaaaaababfffff0f0fff0f0f05554555455545554ffffaaaaffffaaaaaaaaa8a8aaaaa8a8f0f0f0f0f0f0f0ff
  | 1, 8 => 0xfff0fcf0fff0fcf0000000000000ffff5555550055555500fff0fff0fcf0fcf0000f000f555f555fffff0000ffaa0000cccccccccdcdcdcdc0c0ccccc0c0cccc
  | 1, 9 => 0xcccccccccccfcccfffffaaaaeeeeaaaafcfcfcfcfcecfcec3333030333330303aaaaaaafaaaaaaaff0f0f0f0f0f0f5f5ffffffff55005500fff0ff00fff0ff00
  | 1, 10 => 0xffff0000cccc0000fff0fff0ffa0ffa00000ffff0000fff0f0f0f0f0f0f0f0a0aaaaaabbaaaaaabbff00ff00ff55ff550000000055005500ffffffffffcccccc
  | 1, 11 => 0xf0f0f0f0f1f1f1f1f0f0f0f0f5f5f5f50000000050505050fffffffff0f0f000fffffcfcaaaaa8a8f0f0f0f0f0f0f0000000000000550055ffffffff55505550
  | 1, 12 => 0x5555545455555454aaaaaaaaaaa0aaa0ffffff00ff000000ffffff00ffaaff005555555555555500ccccccccccccddddaaaaaaaaa8a8a8a8aaaaaaaaaaaaaa00
  | 1, 13 => 0xffff0000ffff000f00000000555555000033003300330033fffffff0fffffff00f0f0f0f0f0f5f5fffff0000fffa0000aaafaaffaaafaaffffccfcccffccfccc
  | 1, 14 => 0x3333333332323232ffffffccaaaaaa88f0f0f0f0c0c0c0c0f0f0f0f0f0f00000000000ff555555fff0f0f0f0f0f0e0e0ffffffffaaaaffffaaaaaaaaaaaaaaff
  | 1, 15 => 0xfefefefefefefefeeeeeeeeeeeeeeeeeffffffff54545454ffffffffaaafaaaf0f0f0f0f1f1f1f1fffffccccffeeccccfafafafafafafafafffcfffcaaa8aaa8
  | 2, 0 => 0xfffffffffffff0f0ffffffffffeeffee0505050505050505ffaaffaaffaaffaaccccccccccffccffffffffff0000ff00f0f0a0a0f0f0a0a0fffff0f0aaaaa0a0
  | 2, 1 => 0xffffffff0f000f0000ff00f000ff00f0ccccffffccccfffffffffafafffffafa0000fafa0000fafaffffeeeeffffeeeeffffffffffffccccccccccccdddddddd
  | 2, 2 => 0xfffffcfcfffffcfcffffaaaafafaaaaafffcfffcfffcfffc0000333300003333ffffffffffffffaa000000003333333300ff00cc00ff00ccffffffff00ff0000
  | 2, 3 => 0xfffffff0f0fafaf0f00f0f00000f0f00000303030303030303ffff0f00ffff0f00ffffffffffccffccfffaaaaafffaaaaa0000ffff0000ff00
  | 2, 4 => 0xfffcff00fffcff00ff0fff00ff0fff00ccccccccccc0ccc0fcfcccccfcfcccccfffffffffcfcfcfc00fc00fc00fc00fc0f000f000f000f00fffffffffffcfffc
  | 2, 5 => 0x111111111111111100ff000000ff000000ff00ff00ff0000ccfcccfcccfcccfc00ff00ff00cc00ccfcfc0000fcfc0000ffff0000ffff0f0ffffffffffcfccccc
  | 2, 6 => 0xfffffffffffffff00000fff00000fff0cccccccccccccc00fffffffffffafffaffeeffeeffeeffeefffffcccfffffcccccccffccccccffcc000000000f0f0f0f
  | 2, 7 => 0xfafaaaaafafaaaaaf0f0f000f0f0f0000f0f0f000f0f0f0000ff00ff00aa00aafffffffffafa0000ffffaaaaf0f0a0a00000ffff0000f0f0ffffffff0000ffff
  | 2, 8 => 0xf0f0f0f0a0a0a0a00000000000f000f000300030003000300000000000033330f0f0f0f0f000f00ffffffaaffffffaa0f0f0a0a0f0f0a0a0000fcfc0000fcfc
  | 2, 9 => 0xfafa0000fafa0000fffff000fffff000fffafffafffafffaccffccccccffcccc0000000000330033ccccccccccccfffffffcfcfcfffcfcfcffccffccaa88aa88
  | 2, 10 => 0x11111111f0f0f0fff0f0f0ffaaaaaaaaaaaaffff000000330000003300f000f000f000f0ffffff00fff0ff00fffffefefffffefe00ff00ff00f000f0
  | 2, 11 => 0xf0f0f0f0f0f00000000000003030303fffaffaafffaffaafffff0f0ffffa0a0cccccccccfcfcfcff0f0c0c0f0f0c0c0fffaff00fffaff000f0f0f0f0c0c0c0c
  | 2, 12 => 0xf0c0f0c0f0c0f0cfffffffffff0ff00ffff000fffff000ff0f0f0f0f0f0ffff0f0f0c0c0f0f0c0ccfcccfcccfcccfccfffcffccfffcffccffffffff0f0f0000
  | 2, 13 => 0xffeeff00ffeeff00fffffffffcccfccc0000000f0000000ff0f0f0f0f0a0f0a0ccccddddccccddddaaaaaaaaaaffaaff00001111000011110000005500000055
  | 2, 14 => 0xffffffffffffffccffffffff0000f0f0fffffffffafaaaaaff00ff00ff0fff0fff00ff000000ff00000f00ff000f00ffffff0000fafa0000fffffffffffffafa
  | 2, 15 => 0xff00ff55ff00ff550000ffff0000cccc0000ffcc0000ffccffff00f0ffff00f0f0fff0f0f0fff0f0f0f0f0f0f0fff0fffffffffcfffffffc0000000000000f0f
  | 3, 0 => 0xffffffff000000fffff0aaa0fff0aaa0f0f0f5f5f0f0f5f5fffefffefffefffefffffffafffffffaff00fff0ff00fff0ffffffff00f000f0f000ff00f000ff00
  | 3, 1 => 0xcc00ff00cc00ff00aaaafafaaaaafafaffffff00f0f0f000fffffffffefefefefffffffffcfc0000fffffffffffff000ff00ff00ff00ffffccccccffccccccff
  | 3, 2 => 0xffffffffffffeeeeaaaaaaaaafafafaff0f0fff0f0f0fff0fffffffffffffcfc000003030000030300000505000005050005000500050005ffffffff000f000f
  | 3, 3 => 0xffffff00ffccff00ffff0000ffff00ff00110011001100110000eeee0000eeeecccfcccfcccfcccfffffffeeffffffeefffffffffaaafaaaffccffcceecceecc
  | 3, 4 => 0xffffaaaaff00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x38803e1501a8101c030107940c1d0106436a070e008321050a87004190da81006190d001406020c80030a170b0540414503818161301a81c0c12088414080f0700c04a070682c060250383016030528240e080180940e060280c04a040180802005
  | 5, 0, 1 => 0x2038560301289c080e0186944e0e0180830a0415038041950203806020a28101c190d09940e290400c04a0e010644c185048582a0214281c10030100544e040180800a2504818481a502008322600289412240108d41c030c86830a07110182a215
  | 5, 0, 2 => 0x2038640301281c0c0b10809462161800832a07030545e0250400c04190da81c3e060580d42e090b05434a09038183a025020ac0c030128240e150e00940e08010644ca0903090042e5138101c021328b412160a80940e150e00858a070400c321a5
  | 5, 0, 3 => 0x12818483a012810120e0186942e090b00820a090700c04185020e41c030ca8941206010e1408030106400a070a8482223502038060200a81c0c1d010dd42e090a8086ca040480c040050383016350128940c240105140e340a80c04a070a80c04335
  | 5, 0, 4 => 0x40483804265038183a190d281c3a020c88d40e150e06434a041901806025
  | 6, 0, 0 => 0x5c0e160a86434c000311c2a020c86d800070305404461330008a0703054260360001c2a030111046c00038182a030c90d800420381882021330000e0e2000c042c60001c0c210106420c000481c0c3f0a8098000e1f00c321a0db000120703054063d60001c0c021e09820c00038182a0200899800070300c34100a3000760703054061a6
  | 6, 0, 1 => 0x5c12150180846c000305406021b86d800511894006020cb00006190d040461b60001c3e060a90406c000481c0c1508899800040700c0419003000120703054064f600000080e010644ca0027054064d0c86d80007030540619263000124b0305406026000240e162505404c000481c2a350108d800070a80c044911b0000e060a80c90196
  | 6, 0, 2 => 0x5c12060a80c34c000481c2a130188d800062e05432260db0002a5b010646c1b60001c48152d06446c00038182a032c851800511883806190d30000e4e0193432106000182a022c09836c000385406022b88d8000703054ac1a1330000e060a80c045560001c0c1509008a8c002981c2a030108d80009038182a350d30000e520180832106
  | 6, 0, 3 => 0xec0e060a8084cc000300c043c0806d800060a80c04010db00062640180832236000004e040700c04a000481c0c1501969800150180832230c30000c150198c321b6000100c15018083cc0003054c4610c86d800070a80c9a023030000c5f01064701b60001c0c15011784cc000381806021b84180053038182a030d30000c15011744c1b6
  | 6, 0, 4 => 0x1c0c03011b420c0003838c8020c89980007031b02a19133000d60703054d41960001c0c1501808d2c003401c44060a80d800070300cc6190830000c150186434186000000e080180832a00070f804191306d800071219c041911b0000e060a904420260001c0c1501064ccc00021941c0301065800072d80832101b30000e060109820146
  | 6, 0, 5 => 0xc40c300180832c000481c2a760188d8005118818ea020cb0004e070a80c0423600058b6020c84036c000385406023a08d800090381816030530000e730a80c782360001c0c73390644cc00038ac0c3e01809800070f8182a030a30000e710a80c047060001c2a6f0180846c00021401c03010658000903818dc030130000e060180802106
  | 6, 0, 6 => 0x101c620180832c0003818fa150d099800090381806110830004e0703054061a60001c0c15019d034c0003890f8020c88d82e07031cc2a620cb800ee0703054241160001c181501808f6c000201c06020c801800510700c04193d3000041913040461b6000240e790305406c000b8242c150106580009039e02a03013000ee070a84804236
  | 6, 0, 7 => 0x18c80301064f4c00288c49c7301865800512000c041908300012070305502026000184815010f036c00038182a210105180053038182a021330000c190d098201b60013900150186436c0003818dc0301065800073f8182a030130002e070a80832366000182a020c9f836c00038ac0c150180980077038182a120d3000a2310700832266
  | 6, 0, 8 => 0x1140e150180910c00020182a190d09980006399c806190db000620632008322660001c0c470a80828c000aa1c04194306d80085038182a030130004a0703008323860001c2a2c0d09846c00039482a0301161800060a80832260c30000c1501809081b60001ce6830186446c00038181603010518000703208060208300008060180832006
  | 6, 0, 9 => 0x5d1c060a98832c0003a1c041908219800040305406020a30000c1501808921b60001c485f0c86846c000b81c2c020c841800070a80cb42c11b0011a040700c041960001c1c030106430c002281c3e0c0a80d8007d0a80c04230db0000e060a80c048c60001c2a030122c46c004501c9c1501865800070305432891330000c1501808881b6
  | 6, 0, 10 => 0x9c0e060a8084cc000481c0c1531085800074981806020830008e1501064461b60001c2a030124846c00038182a023a09980091038182a030130000e0639854782660009c0c150180830c00031f42a030d06d800070305406024830000e060a80c048f6000100e0e0186434c00038187415018098002702054060211b0000c15011584c1b6
  | 6, 0, 11 => 0x240e3e0180800c000311c2a190d06d80017470582a020cb0000e060aa5804146000380c030106430c0003880181501809800070305432264ab0000017048582a0250001ce6670186446c00128242a030108d800060a80c04570db0000e06011584c1060001c0c940a80c04c000481c0c350104180027020182a030d30000e060180892106
  | 6, 0, 12 => 0x1c0c150186538c000481c2a1a1308d800090381806024db0000e150180934996000240e150182846c000385406191e88d80009038182a1208b0000e520a80c042c6000240e060a80d30c000a80c581a1186d80025048182a030d300012070b054b61a60005c12060180820c00288940c2401065800060a9892e190db0000e061205504026
  | 6, 0, 13 => 0x1c80030106400c000481c2a032d08d80007032842a120130000e060a80c04a060001c062c0d04046c000481cb8150188d80007070f8060200b0000e061a808321060001848670106436c0003a7c2a030108d80007031892e1908300012070304c06106001140e0c0580c04c00038182a03012798009d03854060211b0000e0e0400c04196
  | 6, 0, 14 => 0x1c06020084046c00038182a03012a1800070305406631630000e0601808329b60001c0ca70106470c00530182a0301051800063e85404260db00012075280c04a460001c2a5b010b06cc00038182a030128d800060a80c04740db0000807070083226600018e615018f036c000203806020c8618000751054061911b0000e0639a0c32266
  | 6, 0, 15 => 0x1d5c060186420c000a80858261186d800270201c1c030130015a040700c041960001848ac0106436c000b054b6021606d800770381824020830000e060a80c22146000240e0e1f00c34c00038182a03012ad8000703090be020a30000e165500832106002a40e060a80c04c00138100c1501099800070304c06190830000c15018652a1b6
  | 6, 1, 0 => 0x240e060a8284cc000380858260808d800242f80832230db00012070186820236000182a2c0d09836c005901c9c1501865800070b0c02a020cb0001207030546a0a60001c2c5b010b020c000481c0c15012c58000715854060211b000120727054064d60001960150180836c00038182aaf01809800060a9d806190db0001207030902a136
  | 6, 1, 1 => 0x1c0c2c0d09820c00039390015018b1800060a98c32260db0000c242f864341b6000240e062e0544cc000481c2a5b010d9800b403854060211b0000e06010dc4c1060001c0c9f0a8084cc000305406024586d80027020380c03013000a2070a80cc61960001c56060a80c34c004e81c0c1501099800512005406021630000e060a80c04b36
  | 6, 1, 2 => 0x1c0c155c00832c00288c42c24010658000703054041958b0000e060a80c04b760001c0ca20a8644cc00038181003010658000703054821301b00012070305404b6600144620e01808bac000481c0c150198d800070a80c04b511b0000e063985504036000240e060a988c2c000a80c04841186d8000903818be021c3000ca070a96832236
  | 6, 1, 3 => 0x1c0c151a80828c0003af00c020c841800070aa1c042c4330008a070f8182a03600018e6670186436c00038182a03012ed80017038582a021630000e080180832006000000e060a84822a000481c1c3e010998000701809081011b0000eba0600c041060001c0c630c89820c00038182a03010dd800070a80c04b911b0000c1501809241b6
  | 6, 1, 4 => 0x5c0c150180828c00022381c03010658000903858b6020830000e060a80832b66001140e0c0a80c34c001881c0c243506580000020241c030128000e060a80878386000240e4e0305442c000a80d80191186d800bf038182a0301300012be03054060260001c7c030100400c0003818483a2f809800070305406025eb0000e3a0a80c04236
  | 6, 1, 5 => 0x254c060a80c04c003401c0c0b01809800400a80c04196330000e060a80c044660001c2a030131446c0003b102a020c88d8000701b00321011b0000e060a80c04c36000240e021304046c002281d84150180980009038182a0360b0000e060a80c04016000187e150106436c000305406191e86d80003010b020230db0000e061d054061a6
  | 6, 1, 6 => 0x240e4e4005406c000481c0c1565009800090387c2a0311b000120703054047e6003240c150180828c000481c0c030504180045038182a210130002c4a0a808321b600018062c0d04036c000381990733106580007158182a021330000cc70a808321b6000240c15018085cc00038182a1301851800070307404191c3000a2310700c042c6
  | 6, 1, 7 => 0xc42e160a80832c00680101c0301065800250381848190d30000e060a80d9e1960001c04191304046c00038182a0360865800511881944030cb0000e1625008321060001d9c060180820c000001c2a1c0106540009038182acd01b0004a0712008322360001c0c1501b1434c000385406196608d8000703054060265b0001207030684c106
  | 6, 1, 8 => 0x240e151080846c00038182a7601851800d8038182a030130000e4e6b80c321060001c0c156500832c0003054065a0c86d80045038302a350130000e066b104060260001c2a0301065aac00038182a030117980009038182ad40130000e060a80c04d3600018b8150186436c000001c0c1d0106540009038550e024330000e066900c04d16
  | 6, 1, 9 => 0x1c0c240e80832c00038582a020c8a1800090391c2a0211b000620e0180832c660001c2a032c06846c000481c16030108d80017048580c150130000e0601968321060001db6060a80c04c00038595415010b1800070317c04371c30000e061d054042660001c0cda0106420c000381882030136580045038302a021330000e3e0186434006
  | 6, 1, 10 => 0x2e82a032680836c000481c0c153125d8000703030160301300008090a80c04236000240e062385434c00038ac0c0301041800090381816030d30000e060a8098a2660037012060a80c04c0003ab80c15018b1800153b00c32230db0000e1501974342360001c2a021e09846c0003818ce020c8e1800070a80c34230a30000c0216098201b6
  | 6, 1, 11 => 0x182a03012e436c00020240c15018698000703054060271b0000e0b01808322360014462ae0a80c32c000481c0c1501b89800070a80c04e111b0000e066110406026000240c150180830c002894c0c1501809800090387c0c151330000c15018096a1b60001c2a030138046c000381816030900980009038182adf0130000e060ab7804dd6
  | 6, 1, 12 => 0x1140e0c0180820c0003818485f010dd800070a80c043711b0000ce80a80c321b60001c0c156f80832c000381958020c8e180009038182a1301b0000e060a80c04e760001ca41501809ccc00038f8041913001800040739406020cb0000e06018096a1060001dc8062080c04c0003ae8064d0104180007031f004191c300012060a80c04286
  | 6, 1, 13 => 0x240e060a80d2ac005481c0c1501099800075e0182a0216300096060a80c041460005406021e08c36c00328ec0c1501809800250305406020a30000e15011604c236000240eea0a80c04c00038582a5b0105180007030e806020830000e060a80dc41960000008030106400a00038182a03013a58000703054c62c1330000e162505404586
  | 6, 1, 14 => 0x1c06021e04046c00038182a03050518000703054de030130000e150180802236000240e060a84c42c000305406022b06d80009038181602133000a2317600c041960001c181501808c0c000397c04191c08d800070a808ba2611b0000e060a80c6e1a6000240e06058d404c0003854042611851800060a80c04c50db00012070305404eb6
  | 6, 1, 15 => 0x1dde150180832c000381806022b041800090387c0c030830000e060a80c021a60001012060a8084cc0003818b81501851800070305406027730000e060a80c78ed60001c2a030111846c000385406c01608d8004203904060211b0000e062f86434386000b40e160a80832c00288c5781501065800070a96c321a1b30000e060a8684c146
  | 6, 2, 0 => 0x1c0c1501809e6c0003818d4030c8418005103854c61913300012070a80c222360001c0c0b010644cc000b054b6190d06d80009038182af20130000e0e1f064342660001cc8030106400c000481c485f0108d800f10385406024cb000840703104061a60001c0c1501809e0c00038181635010658003e0180832000db0000e750a80832236
  | 6, 2, 1 => 0x11d80e0180832c000481c0c1501bdd80017048182a62013000120703054c626600000080e0186434a000481c0c242f869800077b0182a030130002a0301160461b60001c0c24010645cc00038387c0301051800070710006022eb0000e1625054042c600054321a1308c36c0003818c4f50c841800070b3d00419083000000e0180832185
  | 6, 2, 2 => 0x240e060a80c86c0003819f01501809800070305404371330000e154100c042360001c321a1304046c000481c0c2101041800150196832230db000a2040700c041960001c3e060186420c0707018487331065c0000128240c240128002a0301174461b6000240e4e0685406c002e05406191186d800070b16c321a0830005a090305406026
  | 6, 2, 3 => 0x29406020ca9036c003401c0c154100d800060a80cba1a0db00012070305404fb6000182a021e09836c000380c04101185180007070ac7c0301300076070a80c042360001c0c15018083cc00020241c0601809800511880c04190030000e240a808782360001c9cd70a80c58c000481df4060a80d800060a80cb01a0db0000e067c84804106
  | 6, 2, 4 => 0x70305406197bb0008a0706854060260001cd8150186446c007e81c0c1501809800090385406c011b0008a0706054060a60001c065a0c84046c007e01c0c15018098000703054321a3f30000e1501809cc236
  | 7, 0, 0 => 0x240e0601848041070001d74060abf8042670001c0c156f00c041970001c0c1501808322e7000240e1f03054060270001c0c150180802007001440e061217c04197000240e060600c04107000580c152d808321b7000000ebc0305404196002b40e0e1f00c04197001940e150180858237000004e040305406026001440e4e3985406197001940e1501064468670014462061200c04197
  | 7, 0, 1 => 0x4102a0301064461b7000182a3e010644c1b70001c0c1501c0c04197004080e1501808322370001ce61501808582370001dd8060a80c321a7000182a020c898461b7000240e4e031cc2a0370005c0e060a80c042c7000240ea50a80c04237000000c470a808321b60001c0c038080832107000240f000305406027000240e060a80cbe1a700010ca060a80c04197000240e060abfc06027
  | 7, 0, 2 => 0x1440e0e3200c04197000004a090305406026000c40e030106446a470041812070305406027000240e030106420237000240e060a80cc20270001c0c153200832267001940e060a80c581a70000012070b054b60260005406020c898461b7000c40e0e0300c042c70001c0c7d0a9880602700000080e0300c04196001a00e060a90406027000240e060a80c05057002380e0639854062c7
  | 7, 0, 3 => 0x240e060a8084c107002340e060a80c041970001c0c1501c2004147000000e1501b00322360001c481501864342370041c0e1501808322370000012070a8084c236002380e160a96c041970001c0c1539008322670001c2c062d8083210700018c40301064201b7000c40e930305406027001382a0301064461b70010812070305404267038380c730a98806198000002a03010b0461b6
  | 7, 0, 4 => 0x2b40e060a80c042c7000182a030c8684c1b70001c0c0301064210e70001c0c1501808583670001c1c060a80832267000240e1501c3404237002380e15010644c237000240f0c03054060270001a081501864341b70001c0c020c89820237000240e060196c041070001c2a0301064470b70001e141501808322370001c56060a80c04197004240e060180832107000240e067c80c04107
  | 7, 0, 5 => 0x1c0c1501bf8331470001c0c0c01808321070001c9c0301064202370044c1207030540602700000120703054060a6000000e060a80c323d60011412070605406027000000e03010b020236000000c15018b0341b60001c2a0301064471270001c0c470a988041970001c06020c89820237000240e0601864341070001c0c030106421117004400e060a80c041970043c0e060a80832267
  | 7, 0, 6 => 0x2380e060a988062c7000240e060abf80426700018941501808321b70001ce6153100c322370001c2a620180858237000240e061d054060270001c0c1501808b03870001c0c030900832107002380e4e0300c321070001e2c060a80c04197002e80c15010644c1b70041c0e060a80c321a70001c0d150a80832267001440c1501808327a700114120703054060a70000012070305434266
  | 7, 0, 7 => 0xe06018b0341060014462060a80832267000100c153100c041970001c0c15010644cc67002380f170305406197001940e061200832107004180e060a80c04197000001207031702a0360001c0c1501808331870001c0c030c8684c107001440e160a80832267002380e060a80c04587000000ece03054060260001c9c060a80c32ed70001e2e150180832237000550e0301064461b7
  | 7, 0, 8 => 0x182a0301066381b7000240e160305404267000380c3e01808321b70001d7406010644c1070001c2a032d00832237002380e060a80c045d70001e36060a80832267000000e15010644c236001940e160a80832237002380e062e05406197004680e150180832237000580c1501808581b70001c9c060a80c04b97001080e060a808322670001c0d190a80c04197000000e162505404196
  | 7, 0, 9 => 0x1c2a0301066422370005c0e1603054041970001d0e030106420237002e80c1501bf8041b7004800e060a80c041970001c0c1501808331f7001a00e060a80c04147000240f1e03054060270001c0c4a0180832107000240e061205424027001440e060180858107001440e0e018083210700144624e0a80c041970001c2a0301064460070001c0c150c8684d1d70001c9c150180832c67
  | 7, 0, 10 => 0x48c0e060a80832267000000e4e6b854061960001c0c030106421227001ac0e060180832107000001207070f806026000240e0e0300c041072881c0c730a98806198001940e1603054321a70001c2c0601808581070001c0cc83980c04197000182a7601808321b70044c0e060a80c04197001140e0c0a80c041970001c0c154380c042c70001c2c061205404587000182a6201808781b7
  | 7, 0, 11 => 0x2380e0e1f00c04197001440e060a8d4041970001c2af901864342370001c0c1501809346070001c0c150186434007000240e152080c04237002340e0623854041970001c0c3a0a80c0419700018481531008321b7000182a6201bf8321b70001c0c730ac90061970001c2a8301808322370001dd8060a80832267000c42e060a80c04197000240e730a80c04237001140e060a80c14197
  | 7, 0, 12 => 0x240e060a80c045470001806020c840461b70001c0c6201808781070014462063200c041970001c2c242505404197001440e150180832367000240e060aca8060270001d740601bf8041070001e52060a80c04197004a00e060a80c041970001c0d270a80c041970001c0d260a80c04197001940e060a80858267001940e060a80e4a197000182a7201808321b70001c0c030106638107
  | 7, 0, 13 => 0x182a03010650c1b7000240e060a80c6a0270001c0c243100832107000240e060a80c043670001c0c6201bf8321070001c9c1501bf8322370001a0815010644c1b7000240e060a904061a70001c0c730a808582670001c0c0396008321070001c0c0301064212b70001c4815010644c2370001c0c035380832107001140e060a80c04147000100e1501808322370001c0c150180828dd7
  | 7, 0, 14 => 0x1c0caa0a80c042c70001c2a039880832237000c40e0612188041970000012070180820236000000c15010b04c1b60001c0c03010642130700144620e0300c041970001a2a1501808321b70001c0c0c0a90406027000240e06010644c107000182a03010665e1b70001c06020c8425c2370001c0c1501808332d70010812070300c041070023408060a80c041970001c0c150180832187
  | 7, 0, 15 => 0x4d012070305406027001940e060a80c04e670001c0cc80a80c042c7002380e0301064202370001c0c240a864342670041c0e060a808322670001d74069985406027000100e060a80c321a7000000e0e2000c041960001e64060a80c04197001940e060a80c221970001c0c150180858387000240e0606854060270001c0c152080c24027003400e062e05406197001380c15010644c1b7
  | 7, 1, 0 => 0x1c2a0301065da237004e00e030106420237001940e0636054061970001c0c030106420867004dc0e060a80c041970001c0cd70a80c042c70001ca01501808322370001c0c030c868212e7000c40eae0305406197000000e2b03054060260001c2a0301064473670001e14060a808322670001c0c1501808322870001c1c060a80e6a197000240e153100c04237003c412070a80c04237
  | 7, 1, 1 => 0x1c0d150180832107004e00e060a80c042c70001c0c240a80c04147002380e060a80c32ed70001c0d330a988061970000012070300c341060005406024d064461b7004e00e0e0a80c041970001c0c15010644d127002380e5003054061970001e74060a80c041970001c0c03010665e1070001c0c1501808ac1970001c0c150180833397000240e1f0305406197000240e060a8084d217
  | 7, 1, 2 => 0x1c1c150186434237000240e0601808213c7000000e153b00c32236000c40e068a80c04197000240e0601bf804107001440e154380c041970001c0c470a80c321a70001c0c1501808325470001c9c06010644c107001a0120703054c4037004ec0e060a80c04197000000e06010b04c1060001c2a670180832237000240e060abe424027000000c242f808321b6002e80c0301064201b7
  | 7, 1, 3 => 0x1c06024d06420237003b00c1501808321b7000240e060aa1c060270001dd8060acf804197000182a622d808321b70001c2a030c868468670001e2e060a808322670001c2c0612054042c700144620601808321070001c0c030106420c670001c0c730a98832267000240e1501808461470001c0c15010644d3d70001c0c15018b034237001440e1601808321070001c0c1501808591d7
  | 7, 1, 4 => 0x240e060a80c341470001c2a030106447407001a00eba0305406027000240e060a80e100270001c0c240a988043c7004d00e060a80c04197000000e060a80c04b56000240e060ac9006027000240e060acfc06027000240e160300c04107004680e060a80832267288c40c153100c041980001c0c240a808331c70001c0c5c0a80832267000000eba0a80c9a026000000e030106420236
  | 7, 1, 5 => 0x1c0d040acfc06027000240f4203054060270001c2a7c01808322370001c0c622d808321070001c0c730a80c33147000240e060a88404197000902a0301064461b70001c0c0c0a80c04147000240e060a80c047b70001c0c15010644d4170001c0c150180859147001dc12070a80c04237000240e0699854060270001c2af9010644c237000c40e060a80e6a1970001c0c15010644c007
  | 7, 1, 6 => 0x1c0c1501808334370001c0c240a808333070001c2a030c86820237000008a070605406026000240e060a80d2e027001940e061205404587001440e1501808332e7001a00e060a988061970001dd80601808321070001c0c150184804147001dc120703054061170001c0d150a80c04927001440e060a9d8061970048c0e06018083210700018e61501808581b70001c0c240a989fc197
  | 7, 1, 7 => 0x1c0c1501808334670001c0c150180833457001dc120703054061a7001440e060a80e6a1970001c2a030106446147000c40e150186434237000000e061d054060260001c0c150180833447000182a0326808321b70001c2c060a80832387000240e060a90404267001940e060180858107000c40eec0300c04197000240e060a80e7c0270001c0c154180832267000240e063985404267
  | 7, 1, 8 => 0x4e00c150180832c670001c0c1501808334b70001c0c4a0a80c045870001c48030106420237000240e060a80c04387004280c1501808321b70001dd8060a80c048b7000100c15018083218700018481501864341b70001c0c1501d28041970001c0d492e054061970001c0d150a80c043c7000240e06a405406027000240e060a8084d477000240e060a80c052e70001c2c066405404197
  | 7, 1, 9 => 0x1440e0e0a80c045d7000c40e063980c042c70001ca0060a80c045770001806020c898201b7001940e060a80832367000c40e2401808322370001c0c150196c041470001c0c1501864346070001c0c157c80c04147002b40e060a80c04e070001c2c060180832107000240e066405406027000c40ebc0305404197000100e060a80832267000240e06a6854060270001c0c03a600832107
  | 7, 1, 10 => 0x1207030084c106000000e1501808782360001c0c020c89820387001dc0e150180832237001440e150186434237001440e1501808331d70001c0c032680832107001380c0301064201b70001c0c020c898212e70001c0c150186434147001ac0e060a80c04587000000c03010b0201b6000240e151f00c042370041c0eaa0a80c041970001c0c1501c20041970001c9c060abf832267
  | 7, 1, 11 => 0x182a020c89a3a1b7001dc0e060a80c221970001c0c030106421507000000e060a80c04c560001c2c060a80c048b70001e14060180832107000240e060ad3c060270001c2c060a96c042c7000182a6201808581b7000194a1501808321b70001e9c060a80c321a70001c1c160a96c041970001c0c2401864341070041c0e060180832107001440e1612054041970001c0c1501808327b7
  | 7, 1, 12 => 0x240e060a8f8061a7004240e0639854061970001c0c15010b04c2370001c1c15010644c237004240e060a80c042c7000240e060a80c34237000240e060a80c051d70001ea4060a80c04197000240e060a98804267000c40e061200c321a70001c2c1501864342370045c0c1501808321b7002380e06010644c1070001ea2060a80c0419700018e6153100c321b7001940e153100832237
  | 7, 1, 13 => 0x48c0e060a80c043c70001c0c1501808335470001c0c240a988045870001c0c15010644d477000000e060a80c045660000012070f8182a0360001c2a03010b04c237001dc0e060a80c321a70005c0e060a988041970001c0c15010644ced70001ca0060a808322670001c2c06010642153700018b81501808321b7000240e16030902a0270001c0c241d054060270001c0c030106421127
  | 7, 1, 14 => 0x1c0c020c89a3a107000004a07030900419600054065b01064461b70001c2a032f864342370001c2aff018083223700055f20301064461b7000182a0301064001b70001c0c620180858107000240e060a80c049a70001c9c1501808582370001c0ca501808321070001c0c150180832387000240e0601808215370009c08070305406027001440e150180833147000b40e060a80c04197
  | 7, 1, 15 => 0x1c0c15ab00c041970001c2a03010660a237000240e060a8084c147001440e060a80c043c7001940e1655054041970048c0e0612054041970001c1c060a86434267000182a0301066421b70001e2e060180832107002380e4e03054062c7000240e060a80c04dd7000240eba0a80c042370001c0c150180aaa197000182a0386808321b70001c0c733100c321070001c9c730a80c32237
  | 7, 2, 0 => 0x1c1c060a80c04147000182a0301066a61b7000100e0e0300c04197000000e06010644c1060001c1c060ab6804197000240e060a80c05577001940e160300832107001940e0612054042c70001c2a0301064467a7004680e0601808321070001c2c152d80832107001a012070305442027001ac0e060aa9c04197000240e060a80c051470001c2a030106447187000c40e063998806197
  | 7, 2, 1 => 0x1940e06121f0041970001c0d590a80c041970001c065b0106420237000240eba03054061a70001df20301064202370001c2a020c898202370001c0d150a80c045870001c0c15010644d587000000e3e01808320060001c0c030106420007000182a032d864341b7001140e068205406027000c40e160a96c041970001d75040a80c04237000182af901864341b70001c2c060a80c043c7
  | 7, 2, 2 => 0x1c0c1501d6c04197000182a03ad008321b700108120703104060270001dd8160a96c041970001c0c15018086e1970001c0c4a0a80c042c7001dc120703054042670001c2c0612054041970001c1c4a0a80c04197000c40e15010644c237000000e160a96c321a6001440e0e0a80c042c7000c40e0601808320070001c0c037a008321070001e181501808322370001c0c038680832107
  | 7, 2, 3 => 0x1c0c15010644c607000240e060a80e020270001806020c8425c1b7001440e064f854060270001d740682054061a7001380c1501bf8321b7000000e150c8684c236000240e063980c041070000012070305442026000240e200305406027000000e1f03054061960001c0c153e008322670001c0c1501864347a7000184815010644c1b7000240f5c03054060270001c2a870180858237
  | 7, 2, 4 => 0x5800e060a80c04197001080e060a80c041470041c0e061205404197000240e150180846a47001444a060a80c041970001c0c1501808335f70001e18060a80c321a7002380e060a884041970001c0c1501808335e70001c0d5d0a80c04197000000e1501808b02360001c0c032d86434107001ac0e060a80c042c7001440e160a96c041970001c0cf901864341070001c0c150c8684c107
  | 7, 2, 5 => 0x1a00e060a88404197000188e1501808321b70001c0c15b1008322670001c0c730a80c331c7001940e060a80832387000000e5c0a80c32236001440e15010644c237000000e1501808461460001c0d610a80c04197001ac0e063e00c041970001c1c2b03054060270001c0c15010644c147000c40e060a864342670001c0c2401808327a7002380e063e854060270001c2afe010644c237
  | 7, 2, 6 => 0xc40e060ab68041970001c0c730a988063c70000012070302c06026000000e150196832236000182a03010b0461b70001c0c150180833577000382a0301064461b700019001501808321b7001440e0651054061970001c0c24010644c1070001c0c15b200c04197000240e1603054b60270001c0c15010644d6370001c0c150180820147000000e1501808ba2360001c0c03ad00832107
  | 7, 2, 7 => 0x240e060a8084c2370001dd8060a80c045870001c0c1501808021970005406020c88d0c1b70000012070311c2a0260011412070302c06027000c40e061200832267000182a0301065da1b7000000e060a80cb01a60001e2e060a80c043c7002380e060a80c04e170001c0c037a80832107003400e060a80c041970001c9c0601bf832107001400c1501808321b70001eca060a80c04197
  | 7, 2, 8 => 0x240e15018084c237000240e1f030302a037001440e060a86434267000000e060a80c341460001c0c2439854c4197002380e0623854041970014462063980c041970041c0e160a96c04197001440e060a80c141970001c0c240a988042c7000182a6701808321b7000240f040a80c04237000240e060a8f804267005980e060a80c041970001c0cc88200c04197000240e060a80c04887
  | 7, 2, 9 => 0x1c1c030106420237000240e063100c04107000240e4e0a80c042370001c0c150180828d17000380c1501864341b70001dd8060a80c045d7001440e060a80c04587000000c153b00c321b6000000ea50180832a46000000e060a80cba1a6000000e060a808782660001c0c1501808593070001e2e0612054041970001e2e060a80dfc197001dc0e060a808322670001c0c1501bf804607
  | 7, 2, 10 => 0x1c06020c84046867000c40e0e2000c041970000008090305406026001440e062e05406197002380e730a80c322370001dd84a0a80c041970001ca0060180832107001440e060ab68041970001c2c060a864342670001c481501808b0237002380e150180858237038380c243980c041980001c0c03010b020237000240e0650854060270001c0c1501bf8041470005c0e150180832237
  | 7, 2, 11 => 0xc40e060180832ed7004e00e150180858237000240e060a80c34267000c40e500300c04197001a01207270182a0370001c0c15018086e3870001c0c15010644d677000240e060a84c060270001c9c069985406197000240e060aa0806027001440e060a80c045d7001940e150186434237000240e0682054061a70001c2a0301064473970001c2c060a80c04587000c40e0e0180832237
  | 7, 2, 12 => 0x1c0ca50180832007000182af9010644c1b7000240e060a80c221970005c0e060a80c321a70001c2c060a80c045d7000000e0e1f00c321a60001c1c0601864341070001c9c060a808582670001d74060a98806fe70001e2e160a96c041970001c0c1501808336870001c2c060a80c041470001c0d150a80c042c7001940e0601064215370005406020c840461b7000111c060a80c04197
  | 7, 2, 13 => 0x240e0625054060270001c1c150180832c670001c0c150180ad41970001c0c150180833697002b40e150180832237001440e160a80c042c7000c40e0e0300c321a7002b40e400a80c041970001c0c153100832387001140e060580c04197000240eba03054042670001c0c240a80cb01a70001c9c063985432267000240e060180820147002280e060a80c041970001dd80e1f00c04197
  | 7, 2, 14 => 0x1c0c1501808336d7000240e060a80ed80270001c0c15010644c7a70001c0c150197c041470001c0c1501dac04197000182a030c868201b7000182a0301064c01b7000000e520a80c04196001440e0e1f00c04197001ac0e160305404197000240e154380c042370014462060a80c042c7000002a030c868461b60001c0cc80a988041970001c0c150180858c6700144620e0a80c04197
  | 7, 2, 15 => 0x1c0d6f0a80c04197002380e153100c322370001c0c150186434367000240e0e030f806027005b80e060a9d806197001dc12070300c041070001e18060a80832267001940e060a80c043c7000000e4e0a80c9a196000c40e0301064202370001d74060a80c052f700114d00703054060270001c0cf9010644c1070001c9c061217c041970001d740682054042670005406fe01064461b7
  | 7, 3, 0 => 0x1c0c730a988b61970001c0d490a80c041970048c0e060a80c042c70001d74060a8d4041970001c0c030106420607000582a0301064461b7000240e060a80c04997000000e060a80c04376001a00e4e0305406197000000e030c868202360001c2a020c89a42237005380c1501808321b700018480301064201b7000240e060a80c051c7000182aac01808321b7002b40e060a80c321a7
  | 7, 3, 1 => 0x1c0c620106421537000240e0612054c4027000240e060a98806fe7000000c1501808781b6001440e030106420237005c0120703054060270001c2c060a808333070001c0c030106420147000000e060a808b0266000c40e060186434107000240e060a9d8060270001c1c060a80c04c57001080eba03054060270001c06fe01064202370048c0e0639854061970001dd8060a80c042c7
  | 7, 3, 2 => 0x1c2b3f01808322370001c2c030106420237000380c15010644c1b70001c48150180858237000000e062f808323860001c48150106446867000000e060a808ba266000580c1501864341b700054065f01064461b7000000e062e05432266000000e152d808323660001ca4240a80c04197000000e060a8084c1460001c0c150c8684d2170001c0d260a808322670034008060a80c04197
  | 7, 3, 3 => 0x1c0c150180828707000240e060a80c048670001e66150180832237001940e15010644c237000240e068205404267000000e060a80c04016001dc0e060180832107001440e060186434107000182a03010b04c1b7001440e4e0a80832267002380e060ac90061970001c0c150180833727000240e06b8854060270001c0c1501808ba007000000e060a80cc6196000240e060180820237
  | 7, 3, 4 => 0x840703104060260001c0c1501808329970001c2b730180832237000240e068a854060270001e84150180832237001940e063100832107001380c730a80c321b70001c0c240a80c04377002942a0301064461b7000182a032f864341b70001c1c0601808327a70001c2c730a96c04197000182aff01808321b7000240e060a80c052f7001380c1501808581b7001a012070a80c04237
  | 7, 3, 5 => 0x2380e060a80858267005d412070305406027000182a0330808321b7004400e0601808321070001ce615010644c237000002c152d808321b60001c0d740a80c04197000182a03010660a1b7000000e0e1f008322660001c1c06010644c1070001d26060a80c04197000240e4e03054042670001c2c0601864341070001c0c240a80c581a70041c0e060a80c042c70001c2c060a80c04b97
  | 7, 3, 6 => 0x1c0c730a80c33127000002a020c898461b6000c40c150180832c670001c0c1501808591270001c0c150115832267001940e060a864342670001c0c03010b04c1070014462160a80c04197000c40e0e03008322670001c0c15010644ca470001c2c150180832c67005c00e060a80c04197000240e060a8d404197002380e0639854322670001c1c3e01808320070001c0c240a808b0267
  | 7, 3, 7 => 0x4300c1501808321b7000240e2203054060270001c9c063980c321070001c0c242f80832387000240e15018093423700018065b01064201b70001d4a0301064202370001c9c060a80c045770001c2a0301064702370001c0cff018083210700019f20301064201b7000182a020c898201b70001e84060a80c321a70001c9c060180858107001940e060a80c04587002e80d040a80c041b7
  | 7, 3, 8 => 0x1c0c15010b04d1d700000120703054061160001c0c03010660a107001940e062e05406197005dc0e060a80c041970001c0c0301064202370001c0c4001808321070011412070a80c042370001c0ca50a80c042c700054070d01064461b70001d90150180832237005d80e1501808322370001e9a1501808322370000000040700c0419500000120703090be026000240eba0300c04107
  | 7, 3, 9 => 0x4680e060a80c042c7000000e020c89820236001a00e150180832237000000c150c8684c1b60001e2e063985406197002b40e060a808322670001e2e060a80c042c7001440eec0a80c04197001940e060a80c045d7002740e060a98806027002380e061217c04197000000e162d808321060005c12060a80c04197000c40e4e031cc061970001c0d4923854041970001c0c730a988062c7
  | 7, 3, 10 => 0xa2400a80c0419600114120703054061a70001e18060180832107000182afe010644c1b70001c0cc80a80c321a70001c0c152080c041470001c06020c840460070001c1c1501808ba237000c40e060a9a806197000240eec03054060270001c0d4d0a80c321a7001940e1603054042c7000000c1501808b01b60001c0c730a80c041470001c0c150186434387000240e060a988b6027
  | 7, 3, 11 => 0x1140e060605406027000240e060a80c053c7002380e060a988322670001c0c1501c34042c7005d40e060a80c04197001940e060a808331c7000000c5c0a80c321b60001c2a032d80858237000c40e06010644c107000240e060a84c061970001c0c1501808580070001ca0060a80c045d70001c2a62010644c2370001c070d01064202370001e2e060a80c04b970001c0c153180832267
  | 7, 3, 12 => 0x1c0d7b0180832107000000e060aa0806026000000e060c8684c106000000e4e40054061960001c0cd20a80c041470001c0c153100c33127001940e060a988043c70009c12070305406027000000e060a808327e6001140e060a80c240270001c0c15bd00c04197001940e0e1f00c041970001ef2060a80c04197000000c1501808ba1b60001c2c240a808322370001c0c150180833787
  | 7, 3, 13 => 0x1ce2060a80c041470b81c0c730a80c04198001440e160abd004197001140e1501808322370001c0cfe010644c1070001c2a0301064477e70001c2a0301064477d70001c0c15010644d4370001c0cc80a80c044470001c1c060a80cba1a7001dc120703054240270001c06020c842a62370001ef8060180832107000240e240a80c04237000580c15010644c1b7001ac0e520a80c04197
  | 7, 3, 14 => 0x18481501808b01b7001cc2a0301064461b7002380e060a80c33147000240e060a80c04d97000001c3e01808321b6000380c0301064201b70001c2a03c000832237000240e060a80c9a0270001c0d7f0a80c04197002b40e063200c041970001ca00e1f00c041970001c2c0612054321a7001440e06010644c107000000e060180820146000240e066b05406027001940e060a989fc197
  | 7, 3, 15 => 0x1dd8060a80c04197000182a0301065481b70001c0c150180878237001440e4e0180832107000940e1501808322370001c2c06010644c107000240f0a03054060270001c0c240a80858267002c80e060a80c041970001e64060a9d806197004680e060a988061970001c0c240a80e4a1970001c0c030c868215370001c0c5c0a98806197000240e0612054061a70001c0c153100c04147
  | 7, 4, 0 => 0x1440f170a80c04197001ac0e060a98804197001940e068a85404197001a0120703054042670001c0d330a80832267001440e15010644d1d7000240e06018084c107006040e060180832107001440ea50a80c04197000182b2a01808321b7000000e154380832866001940e030106420237001140e060a80c321a70001d74150186434237000002e070b054041960001c0c0301064212d7
  | 7, 4, 1 => 0x1c1c1501808582370001c0c800a80c042c7002380e063980c32107000000e7d0a80c04236001dc0e060a84804197000940e060a80c321a7000240e150184804237000240e065285406027000182a03010646c1b70001c48150180832237002380e0601808581070001ce60301064202370001e84060a808322670005c0e060180832107000240e0c0a80c04237000240e4e0300c04107
  | 7, 4, 2 => 0x1c2a03010b0468670001c0d2a01808321070001f041501808322370001c0c150180858ed70001c0c156f00c041470000006020c840461b6000c40e061200c045870001ca0060a80c042c7000240f170305406027000000e060a80c04496000c40e7301808322370001c1c3e3100c04197001940e060186434107000240e0639854c4037000240e060a8084d1d7000000e930305406026
  | 7, 4, 3 => 0xe063e854061a6000240e060a80c241a70001c0d4d0a808322670001f06060a80c041970001c0c15010644c3870001c0c150180832d9700054c40301064461b7000240e0606054061a70001c9cba0305406fe7001141207030546a0270001e18060ac0404197001440e1501c3404197000000e060a808ac266000240e062e05406027000001207030546a026001440e150180832007
  | 7, 4, 4 => 0x240e150196c04237000000e470a80832236001dc0e060a80c04147002b40e060a80e6a197000182a020c89a421b7002b40e060180832107004240e150180832237000240e157c80c042370001c9c060a9d806197000240e060a80c0400700000a2310700c041960001c0d840a80c041970001c0c1501808335070001c0c0301064203670001c1c060a80c581a70011412070305404267
  | 7, 4, 5 => 0x1806fe01064201b7001a00e060a808322670001e18160a96c04197001440e063e854060270041c0e060abd004197000240eba06054060270001c0d860a80c04197000240e1501864342370001c0c15c280c04197000240e066105406027000002e0903054060260001c0c3e0180832007000000c030c868201b6000240e060a80e1a0270001c2a030c86846a470001c0c153100833307
  | 7, 4, 6 => 0x240ee40305406027001440e060a80c04e07000240e060abe4061a7002380e063100c32107000c40e520a80c04197002380e4e0a80c32237000240e060a80c055370001c0cb00a80c041970001c0c1501e20041970001c1c060a808ba2670061c0e060a80c041970001cc4030106420237000240e060a80c04707001940eec03054041970048c0e060a80c04e170005d1c060a80c04197
  | 7, 4, 7 => 0x1c0c153100c32ed700018481501808581b7000240e060a80c42027000c40e061229c04197001440e4e0a80dfc1970001c0c1501808b02370001e081501864342370001c0c151f06434267000182a8701808321b70000012070305426036000c40e15018085823700000081501808322360001c0c150c8684c237000240e060a80cb61a70001c0c1501808333d7000000e0623854321a6
  | 7, 4, 8 => 0x1140e060a8d404197000240e060a80eb4027000000e15018b034236000000c1501808321860001c2cba0a96c04197001940e240a80832237001440e060580c04197000c40e06010644d217000182b2401808321b7000240e1501808469970001c9c060a80c332f70001c1c060a80c040170001c2a030c8684c237000182b3f01808321b7001440e0301064212e7000580c0301064201b7
  | 7, 4, 9 => 0x1c0c150180832007000240e0601808212e7006280e060a80c04197001140e060a808322670001c0c15010644d5f70001d7415010644c237000240e4e0305406fe70001a661501808321b70001c0d890a80c041970001c0c151f00c041470001c0c1501808ba237001ac0e060a80e4a19700114840703054060270001c0c150180846147001440e062385404197000240e061205404267
  | 7, 4, 10 => 0x38380c240a98804198001940e0612054321a70001c2a030163832237001440e500a80c041970001c0c15010644d1470001c0c1501808334170001f1a060a80c041970001c0c8701808321070014c0e0612054060270063012070305406027001440e150180858237005080c1501808321b70062c0e060a80c04197000c40e060a80c581a70000008060a80c321a6005800e060a80832267
  | 7, 4, 11 => 0x1d74060a86434267001ac0e061217c041970001c2a030163c32237001ac0e150180832237000c40e061200c042c7000240e0e0a80c042370001c2c150180858237000240e0640054060270001d74060a80c141970014408060a80c04197000240e062385406027000182a039f008321b700018e615010644c1b70001c0d2401808321070001c0d3f0180832107000182a034b808321b7
  | 7, 4, 12 => 0x1ac0e060a80c04e670001a9a1501808321b70001c0c240a808323670001c0c7301808327a7000240e060a80c05477001440e060a80c581a7000182a0301064701b70001c2a030106638237000240e150180846867001440e0e0a80c321a7001a012070300c04107000240e060a80c04ed70001dc8060a80c04197000240e500305406027001940e06010644c107000182a03010665c1b7
  | 7, 4, 13 => 0x240e0669054060270001c0c73010644c1070001c0c150180833917001940e060a988042c70001d74060a80c041470001c0c034b80832107000240e0606054042670001c2a620180878237000000e060a80c04746000000e1655054041960001c2a030106446997001140e060a80dfc0270001d741501bf80423700019901501808321b7006400e060a80c04197002380e060a80c331c7
  | 7, 4, 14 => 0xee0703054240260001c1c060a808582670001c2a760180832237001940f170305404197000240e160a96c04197000000e063e85404266001ac0e060a80c321a7000547c0301064461b70001c0c150180833927000240e0e03054061a70001c2c060a80c581a7002380e060a988063c70001c0c039f00832107001940e0639854c419700000120703054ec036000004e070305406026
  | 7, 4, 15 => 0x6300e060a80c04197002380e0612054c41970001c0c030106420387000182b4f01808321b70001c0c1501808339370001c0caa0180832107000000e060a80c32956000240e7103054060270010812070a80c042370001c48153100832237000000c020c898201b60001c2a6201bf832237002380e060a9d8061970001c2a020c89846a47000c40e0639808322670001c2a640180832237
  | 7, 5, 0 => 0x1c9c0639854062c7000c40e060180832387000182a032d808581b70001d4a150180858237000240e1501808202370001c2b950180832237000182a030c868461b7000182a03010663a1b70011412070300c04107000182a62010644c1b70001c0cc80180832107000000eae03054061960001c2a030106447307006500e060a80c04197000380c1501808ba1b7000240e15010644c237
  | 7, 5, 1 => 0x240e06cc05406027000000e160a96c042c60065c12070305406027004240e060a80832267000240e060abe4042670001c0c1501808333670001c0c400a80c042c70001c0cd701808321070001c1c150180832237000c40e066400c041970001c1c400a80c041970001c0c150180b2c197000580c240a808321b7003c412070305406027000182a3e01864341b70001c2d040a96c04197
  | 7, 5, 2 => 0x12070a80c3423600664120703054060270001c0c1501864353070001c0d4f01808321070001c0c1501808587a70001c2a03010665e237000182a0301268321b70001c0c150180833477000240e060a864342670001806020c842a61b7001a00e060180832107000ec0e0e03054060270001e0815010644c237000240e060a80c14197004e00e06018083210700108120703054061a7
  | 7, 5, 3 => 0x1c0c032d808581070001c0cd20a80c041970001c0c030c868202370001c0c03010663a107001440f4e0a80c04197002380e068a854061970001c0c62010644c1070001c9c15010644c237000240e060a80c34107000240e060a80c046070001c0d151217c04197000000e15010b04c2360001f34060a80c04197002e82a0301064461b70001c0c240a80c047470001e2a150180832237
  | 7, 5, 4 => 0x1c0d040a864342670001c9c060a80c33127000c40e060a808582670000008060a80832266000c40e060a80e4a1970001c0c300a80c04197001440e063a854041970001c2a038680858237000000e0658054060260001c2c0612008321070001d9c060a80c04197000182a0301066281b7000240e1501bf8042370001c0c1501e6c04197002380e4e0305432267000c40e0e0300c045d7
  | 7, 5, 5 => 0x1d74030106420237002b40e060ab6804197000000e060a8b034266002e80c1501864341b70001c2a0301064479c70001c0c0301268321070001c0d040a80c04607000240f4e0305406027000240e061200c04107000240e060ab78060270001ce2060a80c04197000c40e160309004197001940e063e85406027001080e15018083223700144621501808322370014462400a80c04197
  | 7, 5, 6 => 0x1c0c150186434c67001440e0e0a808322670000008070700c041960001f3c060a80c041970001c0c15018084c147001440e160a80c321a70001c0c030106421147001940e060a80c04e170001c9c060a80c045870001c0c1501808339d7002b40e060a80c045d70001c0d040a80c04147002f80e060a80c04197000240e160a80c04237001140e060180832107000000e242f80832236
  | 7, 5, 7 => 0x1d740601864341070048c0e150180832237000240e150197c04237000240e2b0305406027000380c1501808581b70001c9c060a80c045d7000182a0380808321b7001940e062385404197000000c7d0a80c041b6004680e4e03054061970001c9c060a80c04147001080e060a80c321a700018e60301064201b7001440e060a808582670014462060a80c321a70065c0e060a80c04197
  | 7, 5, 8 => 0x1440e4e0a80c042c7005b80e060a80c04197000240e0e0305404267001940e520a80c041970001c2c060a80858267000000e1501809082360001f40060a80c041970001dd8061217c04197000000eba0605406026002380e060a988b61970001f3e060a80c04197000240e1603054061a70001dd8150180832237000000e060a98c322660005406020c88d481b7000000e061217c321a6
  | 7, 5, 9 => 0x1ac0e060a80832267
  | 8, 0, 0 => 0x1440e060a80c321a70481c0c150180832268000240e060a8f806027038580c1501808321080381848153100c04198000240e060a80c04237000c40e061200c041970001c2c1501808322371881c0c1501bf8041980001e9c060a80c041970001c0c2401808321072881c0c150180832108001440e1501808322370001c0c150180832147000c40e060a80c321a70001c2a037f00832237
  | 8, 0, 1 => 0x3818e6157c80c04198038380c1501808320080381a081501808322680001c1c060a8083226703bb02c060a80c041980001c2c060a80c321a703d0974060a80c041980001c2a032f808322372881c0c1501bf804198001940e060a988041973281c0c157c80c041984701c0c151f00c041980481c9c060a80c041981881c2c060a80c04198001dc0e060a80c041974701c0c150180832238
  | 8, 0, 2 => 0x1c0c400a80c04197000240eba03054060270001c9c063985406197000182a032d808321b70001d4a1501808322370001c0c150197c321a70001c0c157f80c04197000182af901808321b70001c9c060a80c042c72881c2c060a80c04198039380c1501808322680001c0c150180858267359940e060a80c0419803818e6150196c04198039380d040a80c04198038580c1501bf804198
  | 8, 0, 3 => 0x3281c0c1501808333080001e18060a80c041970001c0c032d808321078381c2c060a80c041980001c0cf901808321070001c0c15010644c1070001d74068205406027000000e15010644c2360001c0c1501808327a72881c0c150197c04198839440e060a80c041984701d74060a80c04198000000e160a96c0419603c280c1501bf8041980001c0c1501808330570001c0c150180832237
  | 8, 0, 4 => 0x381a2a730a80c04198000380c1501808321b7000000e062e05406196039401c060a80c04198001440e060a80832267000000e060a80c0414603c5c2c060a80c041982281d74060a80c04198038380c730a80c041980001c0c157f008322670381848150180832238000000e060a864342663281c1c060a80c04198000c40e060a808322670001c2a0386808322378d0c40e060a80c04198
  | 8, 0, 5 => 0x1ce61501808322370005c0e060a80c04197000000e0e1f00c041960001c1c0601808321074701c0c1501808322683b81c0c157c80c04198000240e4e03054060274701c0d040a80c04198000240e060a80c042673281c0c150180832108001940e150180832237000240e068205406027340240e060a80c04198001440e4e0a80c041970001c2c060a808322672881c0c1501bd004198
  | 8, 0, 6 => 0x381a2a153100c04198228240e060a80c041983281c0c1501bf804198000182a0301064201b70001c0c159500c041971881c0c730a80c04198000002a0301064461b6919940e060a80c04198038380c153100c04198001940e060a80c321a7000c40e0e0300c0419703ae80c1501c0404198002380e06398540619703ae80c240a80c041980001c0c240a80c04587002380e060a80c042c7
  | 8, 0, 7 => 0x3c300c157c80c041980001c0c15010644d217839940e060a80c04198038580c730a80c04198002380e060a98806197038182a620180832108000c40e0601808321070001c2a620180832237000182a037f008321b72881c0c730a80c04198000000e0301064202363281c2c060a80c04198038182af90180832238000000c1501864341b6002b40e060a80c041970001c0c150180832367
  | 8, 0, 8 => 0x39380c240a80c041980001c0c159200c041970001c0c159f80c041970001c2c0601808321070001c0c240a80c042c72881c0c153100c041980001c0c154380c04197000182a032f808321b703ae80c150196c04198001440e0601808321079181c0c153100c041980001c0c037f00832107000580c1501808321b7000000e0601864341060481c0c240a80c041981881c0c153100c04198
  | 8, 0, 9 => 0x1c0c1501808323870001c0caa0a80c04197000000c15010644c1b60001c0c1501808332e78481c9c060a80c041980001c0c730a80832267342380e060a80c041988d01c0c730a80c041980481c0c1501848041980001e84060a80c041970481c0c0c0a80c04198001a012070305406027038380c1501808322380001c0d330a80c04197001940e060a80832267038580c153100c04198
  | 8, 0, 10 => 0x381a08150196c041980001c0c15a780c041971881c0c150180832238000000e06010644c1061881c0c400a80c04198001a00e060a80c04197004e00e060a80c0419703c5c0c153100c041980383974060a80c041980001c2a3e01808322370001c0cd70a80c04197038182a0301064202380481c0c150196c0419800114120703054060270001c0cc80a80c041970001c0d4d0a80c04197
  | 8, 0, 11 => 0x381a9a240a80c041982881c0c1501808322380001c0c030106421537000240e0612054060270381848150180832388038182a037f008322383281c0c730a80c041980001c2c0612054041970001c0c151f00c321a7039380c157c80c041980001c0c150196c042c70001c0c1501864342370001c0c1501808331d71881c0c1501808327a80001c0c1531008322670001c1c060a80c045d7
  | 8, 0, 12 => 0x5681c1c060a80c0419884a380e060a80c0419803c302c060a80c04198001940e0601808321070001d74060a80c321a7000940e060a80c041970481c1c060a80c0419800018e61501808321b71881d74060a80c041980001c0c150180833147039400c730a80c041984701c0c240a80c04198001140e060a80c041970001d741501808322372881c0c151f00c041980001c0c150180934197
  | 8, 0, 13 => 0x385974060a80c04198000000c0301064201b6210240e060a80c041980001c2a030106446a47000c40e063980c04197038389c060a80c041983281c0c153e00c041980001c1c060a80c042c7000000e063e85406026000240e060a80c240270001c0c240a80c04197038380c1501808322680001c0c7301808321072881d74060a80c04198000240e0606054060273281c0c153100c04198
  | 8, 0, 14 => 0x1c2a03010644c2374701c0c150196c04198000240e060a80c321a74701c0c157c80c041980001e081501808322370001c0c151f008322670001c0c15010644c2370381a9a157c80c0419803c2974060a80c04198000240e060a80cb6027000000e062385404196004240e060a80c04197000240e060abe4060270001c2c060a96c04197000182a6201808321b7000240e150180832237
  | 8, 0, 15 => 0x1940e0612054041970001c0c1501864342671881c9c060a80c041980001c0d040a80c321a7000c40e060a80c042c70000008060a80c041961881c0c150180832268002380e4e0305406197039380c1501808321083b9940e060a80c041980001c0c6201808321070001c0c0c0a80c041970001c9c150180832237568c40e060a80c04198000000e150180858236038182a03010644c108
  | 8, 1, 0 => 0x3281c0c151f00c041983281c0c150180832238038580d040a80c041980001c2a8701808322372881c9c060a80c041980001c0c4a0a80c04197001440e060a80c042c7038380c1501cf804198001440e0e0a80c041972881c0c1501808322680001d74060a808322672881c0d040a80c0419803d081c060a80c04198569440e060a80c041980481c2c060a80c04198000000e060a80c581a6
  | 8, 1, 1 => 0x381848157c80c041980001c0c153b00c04197000182a3e01808321b7039380c150197c0419803c289c060a80c04198000182a0301064461b70001c0c153100c043c70001d74060a80dfc0270001c0c1501808331c703818e61501808322384701c1c060a80c041980001c1c061f00c04197038589c060a80c04198001ac0e060a80c04197000240e0e03054060270001c2c060a80c042c7
  | 8, 1, 2 => 0x3ae80c730a80c041984701c0c1501808321080001c1c060a80c04197002380e1501808322373581c0c240a80c041980001c0c030106420237000240e060a80c041070381a661501bf8041980000012070a80c042360001c0c1501808333073281d74060a80c04198000240e060a8083226703818484a0a80c0419800108120703054060270001c0c240a988041970001c0c153100dfc197
  | 8, 1, 3 => 0x14462060a80c041970001c0c150180832c67001440e160a80c04197000240e060a80dfc02791a380e060a80c041980001c9c060a80832267000000e060a80858266002e80c1501808321b70001c0d150a80c0419700000120703054061a60001c0c1501808332f7038182a3e3100c04198004e00e1501808322370001c0d040a80832267038182a62018083223803c5c9c060a80c04198
  | 8, 1, 4 => 0x1dd8060a80c041970048c0e060a80c04197000240e060a80cbe0270001c0c153116c041970381a2a240a80c041980481c0c730a80c0419803ae80c153100c041984701c2c060a80c04198038380c240a80c041983401c0c1501bf804198000240e160305406027000000e061217c041960001d74060180832107000000e1501808322360001c2a030126832237001080e060a80c04197
  | 8, 1, 5 => 0xc1501808581b61881c0c240a80c04198000240e060180832107039409c060a80c04198000182a03010644c1b70001c2c060a80c041970001a081501808321b70001c0c730a80c042c70001c4815018083223703818e6150180832268229440e060a80c041983281c9c060a80c04198001940e060a80c042c74701c0c150197c0419803ae80c1501808326083281c0d040a80c04198
  | 8, 1, 6 => 0x38380c150196c041982881c0c240a80c04198038380c157c80c041980001c0c1501808331270001c0c03010644c10703818481501bf804198002380e060a808322670001e14060a80c041978d2380e060a80c0419803bb00c240a80c041980001c0c240a80c321a70041c0e060a80c041970481c0c153100c0419800000120703054042660001c0c150193404197001380c1501808321b7
  | 8, 1, 7 => 0x1940e160305404197849440e060a80c04198004680e060a80c041970001c0c5c0a80c041970381a66730a80c0419803ae80c1501808322380001e2e060a80c041970001c0c730a988061970001c0c15010644d1d7038580c240a80c041980001c0c153100c042c70481c0c1501808321480001c0ca50a80c041970001c9c0601808321070381a08153100c04198000000e060180858106
  | 8, 1, 8 => 0x358c40e060a80c041980001c0c150196c321a70001c0c157c80c321a7000240e060a90406027000240e0639854060271881c0c150196c041981881c0c157c80c04198038182a032d8083210803c3174060a80c041980001c0c1501c34041970001c2a032d808322373b8240e060a80c041980001c2af901808322370001c0c1501808320073281c0caa0a80c04198000000e060a80832266
  | 8, 1, 9 => 0x1c0c800a80c04197000240e060a988060270001c0c470a80c04197002380e0601808321070381a081501808322380000012070300c041061881c0c1501a9c04198038580c157c80c041980001c0c0301064212e70001c9c060a80dfc1972881c0c150196c041980481c0c1501808322380001c0c240a808322672881c0c157c80c04198000100e060a80c04197038182a030106446a48
  | 8, 1, 10 => 0x3ae80c1501808322682881c1c060a80c04198000000e060180832106038380c1501bf8041983281c0c240a80c04198000240e060a80c0414703bb01c060a80c041980001c1c060a80c321a7000000e060a9d8061962881c0c153200c041981881c1c060a80c041980001c2a0301064468670001c0c150180832ed70001ca0060a80c041970001c0c1501808582370001c1c150180832237
  | 8, 1, 11 => 0x2881c0c150180832c680001c0c1501864341070001c0c150180832607000000e15018643423600018481501808321b7001dc12070305406027038382c060a80c04198000c40e1501808322370001c0c157c808322670393974060a80c041980381848730a80c04198210c40e060a80c041980001c2a030106420237
  | 9, 0, 0 => 0x1c2a030106446c07070182a0301065c0e060a80cb6020cb81c0c157c80c041970381848150180832e00038182a030106591c070305406020cb80012070305406026039380c150180832e00038182a03010b180e060a80c041913381c0d040a80c041970481c0c150180832e075d0182a0301065c0e060a8f806020cb81c0c150180832237
  | 9, 0, 1 => 0x1c0c153100c041970001c0c030106420c000305406020c86d80e063985406020cb9940e060a80c041970001c0c15010644cc0703054065f01065c0e160305406020cb9440e060a80c04197038182a037f00832e00038182a030c869862070305406020cb81c0c150180832107
  | 10, 0, 0 => 0xe060a80c04196
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
  | 7 => 76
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
  | 0, 0 => 0xff0000000000003fff800000000f1c600f0627fc000000000000f001f803fe0003f071c0f87ff0e3800f3ffffc0000000fff
  | 0, 1 => 0xf00e3800f39d803fffffff000000ff800000000038e000000000000000f0000003f00000e06ff0e3800f39dbfc0000000fff
  | 0, 2 => 0xfff000000000003ffffe00ff8000001fffc00003c71ffc3189000fc1c703fdc000000000e70000e01c003e1bfffff8000fff
  | 0, 3 => 0xff9c703e1c03c71ffc3189ff0ffff80001fffc0001ff00700fffffffffffffc0f8e3f078f00e3800f39d803ffffffffff
  | 0, 4 => 0xff0e3800f39dbfc3ff81ff007ff0001f80000003c007fffff8ff0001ffffffc0038e0000e06000001c003fc003fff803c000
  | 0, 5 => 0x1c6070f9c403fff81ffffffff00000000003fc71ffc3189000e3800f000003c007e00ff8ff0e3800f3ffc003fffffffff
  | 0, 6 => 0xff0ffe00f39dffc00001ff00700f00000039c00038e7fc3189fff1c600f39d80038e003c000ff0001fffc00003c000000000
  | 0, 7 => 0xff0ffe07fc01c000000000000fff03e00fc1e0003800000e76ff0e3800f000000000003ce70000fc1c703e1ffc3ff8000007
  | 0, 8 => 0xf001f803fe03fc007fc3189fffffe00f39d800000003c000fff03e00f01c3fc38e7fffe7600000000f0000000000000000
  | 0, 9 => 0xfff03e38fc02003ffff1c0f87000ff80000003ffc000e3f078fff001f80062003c00000000000f1c1ff00624003f071c0fff
  | 0, 10 => 0xe3800f381bc03ff803ce760ff001ff0c6200007181c3001ff000000f39c003c000000000fffffe000000003ffffffff87
  | 0, 11 => 0x1f800003fc3ff803ce76000e3800f0000003f071c0f8700f0000000000003f07fc0fff000fc1ff0fe1c00000003ce70
  | 0, 12 => 0x1ff00003fc3ff81ff000fff001f803fe0000000000000000fffc703e1c03ff07fc0fff000001f803e003c0007fc3189
  | 0, 13 => 0xff000000f39d8000007fff189ff0ff800f3fdc003f07fc0f87fff001fffffe0003f07fc0f8700f1c7ff0c623fc3fe71fcff7
  | 0, 14 => 0xfffe39f8f3ff8003f07fc0f8700f001f803fe003c007fc3188000fc1ffffe1c0000071c000000ffffff0c62403c718000000
  | 0, 15 => 0xe3800f39c3fc3ff81ff007f00e3800f39d8000007e00000000001ff0c62403fff8000fff000ff9c703fdc003fe0000000
  | 1, 0 => 0xfff001ffffffc000007e00ff8ff0e3800f3fffc0000003ce76000001c700000003800000e76000001f803fc0003f00000000
  | 1, 1 => 0xff0e3e00f39dbfc3f071c0f87fff001f803fe03fc01ffc3189000e3800f39c3fc3fe0000000fff00038fc1e3ffc71fffffff
  | 1, 2 => 0x1c003fc003c007fc3ff8fff03e38fc1e000000003c000f00e3800f39d800380003ce76ff0ff800f39d83fc01ffc3189
  | 1, 3 => 0xf00e3800f39dbc038f803fe76ff0e0000039dbffc0f8e3f000fffffe00039dbfc38e7ffffffff000000f39dbffc018e3f078
  | 1, 4 => 0x1f800003ffc718000000ff0001ffffffc000007fff00000f1c7ff0c604003f071c0f8700f001f8f3fe003c007fc3000
  | 1, 5 => 0xf1c7ff0c624003f071c0f87fffffffffc000000007e000000ff1c7ff0c62403c000000000ff0ffe00f39d803c007fc3188
  | 1, 6 => 0xff1c1ff00627fc3fe01fc007ff0e3e00ff9dbfc000003ce76f00ffe00f39dffc3f00000000ff0ffe00f001bc03fe003ce76
  | 1, 7 => 0xfff1c7ff0c003fc0007fc3189ff0e3800ff9d803c007e00ff800f1c1ff0c627c3fff803ce76000e3800039d803c007e00fff
  | 1, 8 => 0xf001ff03fe0000007ffffff00f1c7ff0c00003c007fc0ff8ffffffff0c63c0038e0000000000fc7c70fe1c0000071c0f87
  | 1, 9 => 0xfffc703e1fc03fe003ce76000fc1ff03fdfffc0f803f000ff0e3800f39dc03c007fc3ff9ff0001ff0c00003c007fff000
  | 1, 10 => 0xfc00000000000007fffe70ff0001fffffe003c007e00e70ff0e3800f39f803c71ffff189000001ff0c003fc3f071c0f87
  | 1, 11 => 0xf007f80ffe003c71ffc3ff900f001f800623ffc007e00000000e3800039d803c007e0000000f1c60000627ffc007fc3188
  | 1, 12 => 0xf1c7ff00627c0000003ce7000000000000000038e7fff0000ff1c7ff0c000003f07fc3f8ff00e0000039dbc038e003c000
  | 1, 13 => 0xfffe000001c03c71ffc3000fff03e00001e003fffffffff8ff0ffffffc63c03f8e0000000ff0ffe00f3ffc003f07fc0f87
  | 1, 14 => 0xfff03838f01e00038e003ce06000001c003e0003c000000000fff1c7ff0fffc03c007000ff0ff0e39fffffffc038e003cfff
  | 1, 15 => 0xf0fff9fff3fffc03fe71fcff7fff1c1ff00627fc3ff803ce77fffffe3ffc03c003fe71c0f87f0fe39f8f3ff800380003ce76
  | 2, 0 => 0xfffffff803fe3fc3fe7fffff70f01c6070c007c038e7fffe7600ffffc703ffffc0007fff00000f00000039c00038e0000e70
  | 2, 1 => 0xff000007fc00003fff8000ff8ff0fc1fffffffc3ffffe3cffef00001f8f3ffbc3ffff1fcff7ffffffc703e1c03ff1ffc3f8f
  | 2, 2 => 0xffffff03fffc3f8e003ce7600ffc1ffffffffc0000e3f078ffffffffff9d803c0f8e3f07800fffe0003e1ffffff8000000
  | 2, 3 => 0x3ffc03f8e7e00ff8000ffe0000003fc00f803f00000fffe07fc003fc3f07ffff87f0fe3800f39dbfc0007fff000
  | 2, 4 => 0xffc1fffc000003ffffff000000001c703e0003ff071c0f87ffffc1ff03ffc03ff00000fff00000007fc003ffff07ffffff
  | 2, 5 => 0xff006380c02003fff8000000fffffe000000003ff071c0fffff0fc00003e1c03ff0000000000fffe07fc01fffff071c0f87
  | 2, 6 => 0xfffffffffffe0000007fffff8000fc1c700003fff8e7fffffef00ff9fffffdc03fffffc0f87000fc1ffffe1c003ff81ff007
  | 2, 7 => 0xf0fe3800f39d803c007e00000000ffe07fc003fc38e0000e76fffe380000003c3c000000e70ff0001f803fe3fc0007ffffff
  | 2, 8 => 0xff0e3800f0018003ff8000007ff003e0000000000000e3f078ff000007fc003c3fffffffe76f00ffe00f0018000007fc0fff
  | 2, 9 => 0xfe38000000003ffffe00000f0fe39ffffff803ffff1c0f8700f03e00001e0003f07ffffff00ffc1ff03ffc00380003ce06
  | 2, 10 => 0xf006380c023ffc007e00ffff00e39ffffffffc000000007800f0000003fe003c007fff000f0fffffff3fffffc000000ff8
  | 2, 11 => 0xff0ffe00000000000f803f000f0fe39ffff9d803fff8000e70000fffc7ffe1c03c007000f8000fe39fffc003fc3f001c0007
  | 2, 12 => 0xfc007fc01fffc007fff000fffffe000001c03c007ffffff000ffe070001c003f071fff8700ffc1ffffe1ffc3ff8000000
  | 2, 13 => 0xff9fffc003fc3f07fc0f87ff0000000001c000007e00e700f0fc1ff0fe3fc3fff803cfff0f0000380c0203c0000000189
  | 2, 14 => 0xffffffffffe1ffc0007e00ff8fffe3800f39d8003ffffff007000001fffc003fc3ff8000fff00fe380000003ffffffe3cffe
  | 2, 15 => 0xf0001fffc627fc00071c0f87000001ffffe1c03fff8000ff800fffff803fe003ffffe00fff00ffffffffffc0000001ff007
  | 3, 0 => 0xff00000003ffc03c00003ce700ff001ff0ffe7c3ffe7fffffff0ffffffffff8000007fffff8fff0000003fe0000007fff000
  | 3, 1 => 0x1fffc003c038e7e3cffe00f001f800003ffffe7ffcfffffffc00000003ffffffe00000000001ffffffffc3f071c0fff
  | 3, 2 => 0xffffffc7f3fdfc03ff81ffe7700f001fffffe3fffffffc0fffff000000fc0003c00001c30010f01c60000007fc3ff8000007
  | 3, 3 => 0xfc1fffc00003fff8000fff0ff0060000023c000071fcff7ff0fffc703e1fc3fffffffff7ff0e39f8f39d8003f071fcf87
  | 3, 4 => 0x3c0000003c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8925248a53623fffa4914a04424516df8a4bff36dedb394d22f249f823fe044bf071c4f87f31e3849f3dfccc000000094d
  | 0, 1 => 0xfcdfbfffff9db33fffffff6b288bffc8241282227cf0010420444493fffc84844bf071c4f87ff9f3d6dfbdfccd124a49194d
  | 0, 2 => 0xfffb6db48b7b6abffffe99ff8444493fffc84801830a48108033bfc9ef33ffc8a4825a08f78112f41c513e1eeeedb0000ded
  | 0, 3 => 0x99bffdc753e9c008100000080994925f82085557c9225664a70076dadb75acbbb40f8e3b078f01e3849f39d800c92124c6b2
  | 0, 4 => 0xffdfbfffffdff7436d81f7007ffc925fcaad759bdb6ffffffa7700016dbad7e667cf5154f2722b249e823fe333fffffff6b2
  | 0, 5 => 0x22928b6a27de000db680d54a2ffffffb6cf7b43f871ed83189cc9f3d6df98cbbbfffffbbff8f35ebadbf7dfc0012492dd212
  | 0, 6 => 0xf91f3c49f39dd54000016600722f249f823fe2227cf00104207760c3ffbef7f337efffff632ffcdb7fffed7d9bdb6edb3de8
  | 0, 7 => 0xdd4db697dc01c01124a491000ee903e00cc1a0c0782124ce76ff9f3d6dfbdfd9a5865b7ef7addeff7f7dfe1e642490000005
  | 0, 8 => 0x22f6dbfa67fe01f8106d02189ffffffffffffd00586127c632eed03e38ec1e3ff7effffff7f4404116df884a2336da491000
  | 0, 9 => 0xcc403610cc00267ffff5d5fa7803ff88241283bb40f8e3b078ffe965b48a73403db6a4914a003e1c1b60062444bf071c4f87
  | 0, 10 => 0xd01e3849f38dbe07ef92fde760fe1c7b60c624000208081000ff9f3d6dfbdfe23fffa4914a0ffffffb6cf7b777ffffffffb7
  | 0, 11 => 0x4001f820843f47ef93ffe77c01e3849f18c845bf4f5d5f8700f2489001280ccbf07bccfdf116fc3d717e1d80586127ce72
  | 0, 12 => 0x4481ff3084b7436d81f7007fffb6dfcabff511124edb3000992ff7c757e1ccfff27fccfff006241f823e401c0004902109
  | 0, 13 => 0x7792096dbbdfd11124ffff212fbbf7c49f3ffd55bf07feef97ffffffffffffccfbf07fccfdf0ee1c7b60c623fefff7bfefff
  | 0, 14 => 0xffff7dfdfbffc45bf07fccf9766f6dbfeeffe01b830ed83188556fd3ffffe5c01124f5d520288fffe924528001830a481080
  | 0, 15 => 0xee9f3d6dfbdeb742490166007f05ebadbf79d9110007f2a210000000000000000c9200004a0bbbffdef73ffe23fffa4914a0
  | 1, 0 => 0x77f249fdbbffc880005a08b58ff9f3d6dfbdfdc0482126ce76440481e798808ce7c25b4cf7f22f249f823fe001bf4a491480
  | 1, 1 => 0xf81e3c49f39dbfebf979e6fcffffffffeefff41d000cd03109e01e3849f39cbfefff69b2ded66d00838a81e1dd830ffefbdf
  | 1, 2 => 0x203249c823fc08bcb2fe89ff8ee902c28a81e1125865b7e632f8dfbedbf79d9c0786127ce76ffffffffffffc3e0014902109
  | 1, 3 => 0xf45ebbffff9dbc078e927de76ff9f2d6dbbdffbb40f8e3b078bbbb6c00037b7dc78e5b7ef7f7700016dbad7d990008e2b058
  | 1, 4 => 0x22c001f822d63ffa79eda39cd774493fffed7d100005b6e2120de1c7b60c60555bf4fdf7f8766f659fdfbfe813830ed83080
  | 1, 5 => 0x64d2924420267bfdf5d5f87ffffffffffffc01124fe99210072041240862623edb24004a0ff9fbf6fffdfc01830a481080
  | 1, 6 => 0xfe1c5b6086277436d01f6007fc1e3e49ff9dbfe6cb5b6ef7ff01e3849f39dbffbfdedb3dcddd0db607dc01fc1ffeb6fdef6
  | 1, 7 => 0xffe9e7b68e737fe249492294df41e3849fb9daabffffe99ff807e1c3b60c627e3fffb6fdef6b01e3849739d88bc927e08ff8
  | 1, 8 => 0x22f6dbff77fe800000124c2120ce1c7b60c2019bdb27feeffa9969e69204216237efa491420112fc3c717e1c448907144f87
  | 1, 9 => 0x112fc1c713e1fe2fff32fcef633ffc9ff33fff3340f8433020f11e3849f39dc8bc927e08ff8ffc9a7b68e53513db6ffff6b2
  | 1, 10 => 0x88afe482012019b5a6fffff7a7700016dbad7c8bc927e08ff8f21e3849f39f911934ffff2920040829204003ffbfdfdf7fcf
  | 1, 11 => 0x22f24bf827fe08bcb2fe89ff80060409000203ffedb7f2affdbb9f3d6d73dfc8bc927e08ff80020400000203ffa79eda39cd
  | 1, 12 => 0xbe1c7b604627c078e127ce76cccdb7b6cc003337efffff6320fe1c7b60c62444bf071c4f87f01e2849b39dbc078e127ce76
  | 1, 13 => 0x88fffe924528001830a481080aa902c00001a3bbfffffffffadd0db607dc01e23fffa4914a0fb1f3c49f3dfc45bf4ffddf97
  | 1, 14 => 0xeed03c38e81e3767cf5b7ef3722a241e003f208bc926c00de83360c292067348bc927e08ff8ff9f3d6dfbdffc078e127ce76
  | 1, 15 => 0xf3fff9fff3fffc4ffe73fcff7ffe9e5b68a737fe7cf5b7ef7fdd4db617dc01e67ffff5d5fa7f2fe79f9f3ff9de7c65b7ef7f
  | 2, 0 => 0xfffffffeefff7ffffffffffff0d0186060c007d17aeffffe76113fc9c713e9ffe2495b6eb5f20f248d823bc2aa7cf5a18f78
  | 2, 1 => 0xff8db727de53eaaedb0000de8772fc1efbbf7febffffefdffe72000169b2d7be7ffff7fdff7fffffff7dffbc45bf0f5c5f87
  | 2, 2 => 0xbbffffff77fffe3fdf367cef677ffdbffffffd980000a2a058ffffffffffffc01406861903099bb6c0003697feedb4922ded
  | 2, 3 => 0x2abfdf7e18ff8880db602440033000d8033000ccfffe97dd28bffbfdfffffdff0fefadbf7bd9dc0005b6eb5f
  | 2, 4 => 0x44ffdbfffdacb3136dffff212112fc1c713e1c47ff275c4fa7ffffedffbbffcceed20000ded44049207dc00bffffffffffff
  | 2, 5 => 0xec006300c02222edb00004a0bbbb6c00037b4ceff271c4fefbbab64000373403ff224804a088fffe935528bffffb7de6fef
  | 2, 6 => 0xffffffffffffd980005b6eb5a112fc1c713e1ffffffffffffff57ffbfffffde67fffffddfb7552fc1efbbe5c0012480d5002
  | 2, 7 => 0xf0fe78d9f3bd803c927e086b0cc0db607dc00aee6cb0000d6dffff7db4cb7b7e3edb3628ef47700016caad77fe2495b6eb5f
  | 2, 8 => 0xdd0d3405d801c0000000000008800240000000000000208010dd0db607dc01ff3fffffffef6d80db603d4018cc0005b4cb5f
  | 2, 9 => 0x80fe78904128223ffffe996b0f6fefbffffffa66ffb71c4fa7001008000008044bf073ccf9733ffdbff77ffd543c45b7ef17
  | 2, 10 => 0x40021004000cfc927e08ffdf01e3849f39d888000000004822b24800037a333fffffff6b2fbfffffff7ffeeeedb0000ded
  | 2, 11 => 0xdd0db606cc014000048011000f4fefbffffbdaabffffe99ff8112fd3c757e1c03c927400fa0c4fefbfffdacb7436901e6007
  | 2, 12 => 0x550d9207dc01fffffffffffff99fffe92452948bc927e4cffa990db6075401d54bf4f1f7f8755ffdbffffedffe36dc9b394d
  | 2, 13 => 0xc47ffbfffdacbffbf97feefdf11000000000148b4827e08f78172fc1e71be3fc0f9e127cef606000020080200c0000000109
  | 2, 14 => 0xffffffffffffffe2495b2ab5dffff7dfdfbffd11124ffff2124400016db884aec249000094d88ff7c9041283ffffffffffff
  | 2, 15 => 0x474493fffcc6ddc0005966b4f5500016dbac5eabfffa491de8aafb6df823fe08bc927e08ff8ffffffffffffc000000044002
  | 3, 0 => 0xff8925248a53583db6b6fdef227f249fc2bfe7dfffeffffffffeffffffffff999124ffffb5affbb6d248b7b5110007f6e212
  | 3, 1 => 0x440481efb884bc878e5a7cf7eccfb6dfca9ac3fffff7ffefffffffedb68b7b7fffffffbbffd444493fffc848ccbf071c4fcf
  | 3, 2 => 0xfffffffffffffc07ae92fde7666f249fdbbfebffffffffffff44000000880001400001020010901040000007fe249492294d
  | 3, 3 => 0xcceff7fffda4a23fffa4914a00a80040000021c4000536cb57992fe5c713e1ff7fffffffff7ffdf3dfdfbdfd54bf47bfef97
  | 3, 4 => 0x3e336db6fda56
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 417 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 417 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 417 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 417 then wireAt i else 0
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
  | 5 => 73
  | 6 => 1496
  | 7 => 3712
  | 8 => 875
  | 9 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd9359145d3ed4a53d0640b90cae4e0b5cab2cdb9c9fb01e9c898c82ac4354508c06c3163bc5e2c91bc44dfb0b41e0a6db3dd53f8b2259f46aef8f6ceadc21c24a9f9087fa84fa75da7fed1d9a1ba0f559d92500298073df491dc7e79857ec1678354ffc67fe4f69f7d4f84c8767bbec76cef4e0f6b06901067256f2a667a4ef56537237e600895e35e81508e5e326cd05359b28d4a7584eb4885f862434d08e1430bd46541909ef93cf59fa73936224a3493319d31eddf7d317ecfd02e87eb252cd9dffd1a547e2c1a38ff9c1758dc1216367d6d10d4e62f10c00e3710bec6f50f6550100d8b41190c64472b042c47540385579302e1b2bc02395a1301bc44c7
  | 5, 1 => 0xf88a611df4e3c551ef739596eaecdff8e52b3b7ae125f69de01056e3de709c6ddb196c60
  | 6, 0 => 0xab1918c0aa1e3fc0a5e03e80a5d7ae80a247bf209fa4f0909ec05400924d84808d7f62e08a115d8089a6d3008816f3c087ab52b08398e84081dc8340807682c07fdaf1307f0940f07e8a2d707c45d50072b874506c07c4406bd92c3067fb8c50661e8aa064e55dd063eb569061b231405fcea2e05f3752405e6aeb004b2efae04ab0cbb049949b00496165b0484aa6f043b317703df1df8039791cf039208d6036fb926034bff2d0324a24a02e58f2b028c2f0b0276619a025f1085021e56b001ed2ce501c3bc7d01a42988019fe3bc01925d2d0188392a0164ad4a014ff8f2014789b1012c0b21012097fc00c2068600bf18a700a0b27c0091daa400598859
  | 6, 1 => 0x16f8a2b716f7446b16d6d09316bb4fdc16597d23164cdf491636356e15f28d411568391a155c002a1553398c153dc90f153a04721536c423153315f2152894da14c27d3214b3ba6d148b7e5f1447a38e1407801813f2ead7134452dd12f697c812bedf7a12b4ecaf1263f20b1234e5271212da8d1182c6e9115dffb711478da0110d263310fdcf4610d1afae10b6dc021074c1391047a0260fc472130fb71aff0f4905d20e79a70c0e33c7b90e2146200dff31450dee402b0dcf85ae0dc885e60da501c20d70a1550d5babb30d587b960d4e1cbc0cf9cfce0cf03a770cdf040e0ccca2390c432ff80c09bccc0bd88d5a0bcd61570b9c4c600b78f2cf0ae213d9
  | 6, 2 => 0x1ff2102c1fe10dfc1fd528dc1fbeed5e1fb935101f92d47b1f32b6a61f0f08451ee09f6b1eb46e121ea30bc11ea293401e5d01b71e472b6f1e4279271e1c2d021dccc0fc1db2fe211daf23d21d5b97f41d4bb1b41d4a39ee1d116eb11cc7102c1cc6354b1c70d18a1c660f9a1c3b6f351c374f331bb9f6c01b9ec4e81b9341671b73f0641b59c8011b45c8371b32c92d1af499641aed1ce81ae554351ad45e081aace10f1a97ec0a1a46ab791a23d4d419ec87bf19c3a55a19a4c687196a9ab8192dc7d3192ac7d91916829d1909f3b318e3578118a79c2518a28870185ae160183ccb26182be3b61823fdfb180126b817d4073617ba9f93178028051728727c
  | 6, 3 => 0x2cf5eb502ca7cc942c7ecd862c225dae2b8976e12b6a58a12b4fd7bb2b0af04f2ab3b9702a6152ea29fedfea29f45ed229cdbc9d29c07ba329bd53ce2991a4db297ff0d929711cf929475b412916daf828edfff128da21d6287020492838a0e3282a191f280bfd84280866d627ded557275b78492758d89b26ebfa1426d20e7c26c5dee72684ecf6267b850c2620acb92608ac4425fe2e6a259d79a62591c76d25441cd724f7fe9d248fac642402d8e523f376fa23cd54fa23c1c19123a42b1a23631553232f66fe230c3d4b22c34837227c8dde222775ab220c1d1321f40ce021a84b1b215a0dca211229e82110947b2100902d20e84c7220d3e93f200fd9d0
  | 6, 4 => 0x382bf0e737f46bb037ce508337b13a9837aeca81379a7acf374712233713bbb936c0db3e36be49ba36b456ef369f127c365527443607cbd43605cedd358231293520161f351e06e5351634a534d8372634cd0a3c34bd92e334bd11df34b9a36934ac9cb634ab51283490825e3484ff0834702ab8340c0ddf338dd473330bd1fa33030687328f4bb13204226431fe9b8531e978d131b943cb317f07fd313b8def3112c04d30b17a1b30882ee730194887300c4a2230010cad2f98de0c2f63aa312f56ea4f2f27ccae2f1607bd2ee5b6912ed593102ea6177d2e9f17e82e9bfc242e6a101f2e2b44da2e24c0572dccd9ee2dc6c6a42da924992d8a3db72d676a9a
  | 6, 5 => 0x41fa49d441d7788e41b294a141826078417a81cf411fa1cd40fc523140c8f13b40c436f040b6534e40903154404972343ff145fc3fb432003f8467413f2774f63f25fd303e58abd83e50991d3e4e12dd3e1d34483e12c7723dd8fe073dcea8cb3dcc21b53d707cb33d09a9933d08f82f3ce2c1c13cd5cb623ccb55323cc117773cc096733cb986ea3cb6c2103caddb5b3c80a6b73c58a0dc3c0a0b453be6efd13bcc4b8e3b8702443b1fbe673af245df3ae98cec3a835f673a73d1d73a63c54f3a4c49893a2c1a463a02204639fb5db839efa32739ec9a3e39bda60439a7776639544d8338ec4e9938e746f338e28d5138dee90f387a9dbf384a469a382e8b05
  | 6, 6 => 0x4d1d0ecc4d1602674d0d8a934cee0e5b4cd1cab54ca174084c9ca0254c8dc35e4c4a84764c4635e04c276a5d4be139d94ba0153e4b9917104b7caab04ad631a34ac7e3654ac5524f4a41375d4a22f7524a08fd6349e161e449a7c8fc4988d31c497e066348facd014897fa7b48893a7a4886dea6486d7c4e482840474802432547b74cd347b02abb476d8aaf476c87f44719eefd46e3b40b469286c646909b674671e38e466769b345b3e4064559780a4546b16c453eb60d45187524450b2a404503f0ff44e7b6b244c8243544aedc31447ce3554459c9ea4439919843cfd02243aebfc6438f4b5b42d4bebe42cfc30942ad9c654258771c42500903424b275e
  | 6, 7 => 0x5737fc8656b04e3b564852af5629f48555b7355455a88e4555a857cc5597600d55717cc5553af82f5511616d54703f9a543c03fd5406794953e0171353da5ec753d9178553b99fda539da6c45363a758532cafce532475d0532180925302a98252adb8d252a7cfbb52a581bd526c8abf520c81f751a88ed95192e74b5180c89d514a18ff5108d17e50974e52508cbf0e508a2435508a1b2e5088ef99505b59405057000a503948c54ffeec8c4fe790584fb16c0a4fa6b3264f9ce3ad4f780cbc4f25f0ac4ea87ca94e8a104e4e838fd64e7d4c254e7be19a4e4498bf4e3b60b84e2ce85d4e2b60a64debc70e4de47fa54dc98a5c4d76225e4d7087394d35b9f3
  | 6, 8 => 0x62adf758628562b161da81d361c7d3d96175ee9a616ac2cf6108626f60dc4fec60c081b760a1bfe56083c5da600895e36005e0c45fba1e575fb4c1495f513ba35f31b6b85f23888e5ed604015e817e555e46b5315e29680e5dc081505da3704d5d97b4845d6eca4c5d6449345cfc72835ce1f7915c54356c5c2e9e815c2df5455c0439a35bdde3885bc292175b93b0aa5b6c088b5b1531f45af745555ae31dc35ad1c1b55ab6fb955ab5e2cb5aa924fb5a8a50e75a5c0a245a1ab8765a049ca959fa5b2859b7e4e959aa387f595024ae593c3f64590d64085904cc1958bcfd2358b75d3c5896ffd458901a31587efe8c58178a2957ec096e57e1921f574e865e
  | 6, 9 => 0x6ceb68816cb379da6cad05f76c7dc06b6c76c0d66c56b28e6c4f95f06c1be5e86bf0de9e6be68d116b5bd0276b50b1166b2822246a66d3f36a4ef8b06a3546e16a10d7266a0dc06169f50b9369a151a269904ec9698d51ba6951f911689ffc9e689eda76687d845a68746304686e66a3685ef49468155dca67f9a3d967f4e96a67bb5db467b8508d67ae2a066796f16a677ea6c86769982f67353b4c6713a8e7670e256766fd441266ee411566ed77e766d2137966c587c466c379f46691b594665c0eb16657e15c661467a165fcb673656c212e6564ec676555a33e653d59ad653cabba64b228f8641d25ff636ce749635e23ba635783f26352954762ec9c33
  | 6, 10 => 0x771c89bc76f1123b76db8c4b76d375d976c0e1d0767bbec77658642675e10f4b75b35efb7575c01175400d0875320d7375319faa75083bbe74e32b4f74ca074b748a841d7484140c74823eaa747a456a7429f3ee73f7241873dfb6cc73c232857397e2387382772d737912d673706ce4735f26467343e9c272ef6dca72d8b95872a7e6e9728f9bea7289d0a07259fb0871eb314e71bdbdbd715d624a710c43997065cd79704395357030e9957020915d701d6163701232276ff228d76fdbd14e6fd531076fcee2026f9881506ef1c5a96ec709386eae16b86e953a286e8b596f6e89a2ed6e6707666de0cc246db944fb6d98c1b16d96c7aa6d7385ff6d2d356f
  | 6, 11 => 0x85226f7c84fccbd184855b87843a131f83ee054e83b42b8983a276fb836590688341e6cc8305193682e425b18267cea0823172d881a2da8d81a22ec2814c780080f7592b80d5b09b808661d7808545538030200a7ff33fb47fea7edb7fdd4dc87f85c0f17f54654f7f0317fd7ef826717ebdbad37e09b8877dffcae67dabbaee7d9630af7d5bca797d196f827ce152ef7cb518ce7ca540a67c9e395f7c63c4d37be1d5977bd61e6a7b9cc4ae7b7dc8c77b63ddbb7b3424817adbcf907ab6d2f37a98c0657a4ae74b7a47474579cac48379c7ccb079be1234798bb64b79290d7c787c221078684e62782b7f6f782415f177efbb2077b3bd137729337e7720ead2
  | 6, 12 => 0x8d927a558d6206c38d59a8068d54e35e8d46de9a8d42fff58d2a1b628ceac1a68ceaabab8cc3adcc8cb8c27c8c95ff338c848aed8c810a2e8c4297358c2aa94d8c0b847c8bcc4db38bc342ba8bb7bacd8bb335ec8b8de4ab8b7e11088b7b53878b392fdd8b1f4eda8b11d1038b008f088adbf5a08a7b5e8b8a7a9db88a44b6498a34f76c89f5a01189ea70d589b5ee048989ed488971fa638970bffe89432fe4891bddfe88ef6c2988bcbace88add6bb88ad1ada889ce5d18888c9e7885b30ab87d987028781cbe3875d8dfa8755af5187191cef86b5752f86a1e68586946032866fa369865ac4aa864aef5b8614f6c885d6dadd859813ff854e98f9852c487a
  | 6, 13 => 0x9a4836519a0742b199d2048498adf3bc989e750f986ab616986194e0983a4b049833b31297e3c06d97a78488975e9086973d0dbb972a7c9e96f179e096b396249678ca889674031d9669206d963e5cd895d3b89595c1e2b795bb7a0e95b0622e959d340c94f8e30594f4d47e9442585893f7505993f1ac0093c6f49093a4b7de9391693f933cb47193095e8692f9ae4292e6bdbe92d5827f92a3305092890d2d927cc259927b1180926671a691de223791db2e5091aaa544919631ea9172f03f90f9298090ab0478904fd7db900724428fbc8f668fb5df208f9e4d1a8f93f4a68f921aab8f85af878f66dace8f170df78ee07a6c8ecbc10a8e2dca3e8db20639
  | 6, 14 => 0xa54be240a4e0dc78a477b472a46b4488a463c125a45a024ea43b8d1da41997e2a409ce84a409a3e6a406231da3a0b96ba38ee10da350e64ea2d8c2dba2c78c72a2babde2a25eb2dda25e444da257e7d9a25732d5a1ba0f55a1a7b70aa18f0c01a13443f6a1310022a1232981a1213679a11d0016a113f979a0f0b55fa061a222a019fb329f7d33079f67cab99f5088be9f4667b09f42fae99f41cd6a9f055aa59eb63d339e6b4bf89e69b9029e3f88159e2dbe589de3facf9dd91c739dca5ceb9d9609859d87cc6d9d132a089cdd57e49c567dba9c422da39b7b9e5b9b7b193b9b5bb1f19b3c76da9afff91c9af07c7b9ad260839aa49e809a8c171b9a87489e
  | 6, 15 => 0xae809003ae7a07f8ae4fac10ae41bf00ae0e0b74ade9db15adb731a7ad9ea9e0ad92c7ccad59d44aad39db32ad03e4aeacad40fbac420587abd8c14bab99d814ab8d387eab66b3b5ab28508daab5f8c4aa9eb152aa939139aa594a4daa33b18aaa11a354a9e6c288a9d951eaa99d6bb8a98398f3a968d785a93e4e04a93db95ba930ebd0a9306a62a9262211a91e50d6a9144644a8fc3611a8bcff48a8b1c6dca8a1ee7ba87024eaa85d3337a84145e1a831e22ca82bb8c1a8207922a801fc3aa7ed6f8ea772bcdea76c1020a75f3ce8a6ff52c9a6f43b1ba6ece51fa691012aa679a082a65948dca6508615a61bfdc1a5f22df3a5c1ad00a58ff97ba563ffd6
  | 6, 16 => 0xbab6ad22ba95af62ba787e02b9ef37f4b9ba2042b98347cab93a53c8b9381ff4b931e345b8d1ed15b8cf2807b8b8baf5b8838ba5b864fe22b848deaeb7e2414eb7ab1b3cb787fed5b76a8c4fb7571715b727496eb7078743b6f5e1bcb6eb9488b6de4355b6807c4ab66e9401b6096ff8b5e1a8aeb5da9890b5d94968b5cee40bb5cb4dddb4d45df0b4acb127b49266e8b4906b40b48a7b3eb4458a1bb441f038b3b54960b3aa4332b371f52cb2d68814b26ad728b26a8af9b22b9b1db22b98efb219bac1b174d2fab0b62913b0af902bb09c6291b092519eb06e2521b061798eb04c36d4b03b1c5fafe72911afaf0090af197be6aecbdfe5aebaa8b3aea33b67
  | 6, 17 => 0xc64c35a1c6456ce1c621d4a3c5fd5fd8c5c9a184c5c10ca2c59dc6bac5981038c58686dfc529e424c52293c1c51c6a56c4b4861dc4a34fb4c4229849c41efd68c411d2c4c40bf038c3bd291ec3b3b1e9c38a9c63c34ff2fec345d1f0c34137aac2ef1902c2d474bfc2a4d4e0c2613d87c24bb30ac246d6eec2153dfac20d7555c203810ac1f2a3d0c1c5ae3cc1438dfbc1329cbdc12cb971c1181ed6c0c020cbc0920075c05fca4bc050b0ecc021bcacbfb71b14bfb4dfb5bf2420eebf232b17bf131bf8beff635cbefce039beedf817be42ed08bde12489bdd81e3ebd7f55ebbd2c0e3dbcd131e9bccc3fbdbbc1cc9abbb19b2fbba463c7bb95a876bae3eb25
  | 6, 18 => 0xcfd82b8bcf994254cf933ecbcf76de94cf69d78fcf57e870cf54d149cf4d6758cf4250ebcf38a02ace8f36dcce7800bdce401871ce364cb6ce1dc8c9cdb1f210cd830333cd736896cd30c81acd2cb4f0cd258c51cd150e54cd0c1883cceeb6e5cce6f5a6cce06379ccc26fdfccb05aa4cc795271cc60d628cc22a61bcbb7367dcb780b12cb50c3d9cb4ad41ccb1fda0bcafebd09caf6822ccad7f953caa10b41ca67c116ca58b31cca535851ca365a8ac9dd8f57c9c932d0c99101b8c96d19adc9683370c962914fc91c2e00c83dbf24c83d361ec82d8d10c8232b82c8190222c81312a9c7b5263ac7a6aa59c784aacac7807e31c77b2eadc77747e5c6fa342c
  | 6, 19 => 0xdb7868cbda9c7996da9c60adda432960da3d7edcda19d691d9f9fb5ad9de078ed9a5df70d96d85d5d96cba8ad94b064dd90b4821d8e66236d8e35709d8dc5774d8886d67d8415a78d840ff80d82f887dd7627b17d7533556d7378e82d6b1f1d8d676779ed666a11bd62b055dd5e3d7ead5ceae93d5ce2eafd5c3a60ad5910ca2d57b62cad540a216d521d7f4d511025ed4d1b38dd4cef92dd4a4b519d49bccd1d478a116d4446f90d43a869fd3ef1c24d38e7c74d37e4266d3315ec6d32ec631d316ce88d2a224bdd2746b7bd24da9f0d2412940d2033f2bd1ca8305d1c5a1a2d1940456d18e0737d1793065d169122dd0fb6d0dd050206cd02b6f52cff0dcf8
  | 6, 20 => 0xe65dcb42e634dc25e634770ee60cdf95e5f2df5be54ede62e542f83be4743979e45921bde45732d2e3fb0dd6e3d70c28e39955eee36347ffe34e3b70e3128638e2ba5319e26bca91e24eeb9de242f70be20f3f10e1fd7feee1e74470e15b5a4ee112c699e0e275e3e0dc94bae0db269ee0b06bc9e0addab3e0a44614e0a203c4e073db1de042936edff51ae1dfc1d3bfdfc129fedf88a49adf7d6ca2df4942a5df1576b2def53288ded18057deb61762de95f45ade812543de5dfc2ede0e9bb4ddd670d9dd9c4776dd82b20add1e109edd017510dcf50e73dcbf5e85dcb9649cdc8627fbdc6779cfdc53f80adc07e931dbe06c38dbcf9ab3dbcd1d99db850cc7
  | 6, 21 => 0xf1f7fdc9f1f32301f1ecc207f1d39cfff1b3eecdf1954d76f183bd6ff1750596f1224bbaf11fc202f09e1a1aefbff551efa703a7ef959e75ef4c7be8ef44e89def014f93eef5ec6cee9955b2ee807901ee676a8eee3860b9ee36528eee2d6990ee2a5d94ee297679ee0895d9edec1ea2eddb106dedbf932aed29d796ed07d967ecf50c61ec97d44eec4582deec31097aec1967eeec127ce9ebe74499ebacee1deb9cda82eb68ae9beb412c1eeaf3f912ea7e49e6e9fcca18e9977a78e961a733e91330abe8fdfbbce8fa658ee8f5fd1be8e92337e8bc4712e848b8b0e7fb49e7e7c6ce44e7347e91e71abdcee6fe5703e6fdcaffe6e88ecce68fcdb0e67b3c6f
  | 6, 22 => 0xfb10cafdfb0f9e05faca5bb6fab15c18fa8b67affa80a179fa34f964fa316b9afa1d1dbafa1cc2c2f94c4774f94acfaef9400c56f901dbacf8e255aaf8b52b37f87d7e56f86f02c3f8617b9cf85db49af852326af84d177af7f37b49f7da785af79ec67bf79d8584f794d461f760f6a9f756f1f9f7560a7bf75143c9f72e3071f6e949bcf6e568f1f6d4f3c8f69881caf692f59ef66bdb2af6403441f61649e1f5e4fda0f5dedc51f5502820f52035f3f4fbb1fef4c60bb9f4c57374f4bea8a3f47e4c9ef46b8f9df450ecc4f3ff75e0f3f04738f3ef80fbf3d718b8f375eaedf35752b0f314027af2d53a07f2a12b09f27161c4f2680a05f237bfbbf1fe2fb9
  | 6, 23 => 0xffc43803fe9be3d6fe8511c5fe5516a2fe43b8d5fdf9659afdf4a2a0fde3ac73fceac4e6fce9bc85fce5cc76fcd5b925fca2e857fc813e75fc697111fc6580f1fc42960afc3a1644fbada986fb940d3bfb8a67dbfb3b3221fb375a9afb301086
  | 7, 0 => 0x46f3483046cf47e0451cc9a043502bc04297839040ee78f040486150402104d03f5a31803ef618d03e863b503e0152903afd0810371beab0354cea90336944e0331cac602f5fddb02e65fec02e42d5302dd53c802db817802d338cd02c7e1c602b98421028e4848028c367e0265ec620263fddc024b5a41023e56a50229321f02253f14020a3495020343d901fde65c01f9a20601e7038d01dfe0b301ddb6fe01c0e86001b60d15019f51af019520ef016d7b82012d94cb01271ba701189fc60118105d010c7f3d01035fe800f26ece00d64fc300bcc889009978f50095b9cd00400e47003b0509003aa60a00252651001c45a100161144001528ba0010041b
  | 7, 1 => 0x82d470a0828fed7081475360812e9d208028ac807f8a01807cb813407c6446507b7fb5607a1618d07a0920907983db6078cc032078c51520766c93f07540f08074e4c28074e33b207493bb10740f978073325e0072330e4071ebcc6070b6e270702e5550700687906d33f7406b6b95906b4747606a947f10694c2350682030e0674bcee0672c3e80634607c0626d8910613f48205f6b71805ee8e6e05dba0bf05c6c8a205b8ad5a05b329cf05aa69090573298d056af0ba0567fa51056404970563ee9c0533fba60532d2370529ce7f0524aa2c050cdc2205050e0104fa6d9d04f5e95404ee497a04ddb57304d064d104c05c350482adbf047e8d1504715e16
  | 7, 2 => 0xc10da480c0ce0890bd00f4f0bb6ced80bb355150bb25d320bac83940b8caf690b8bbf6b0b87a54f0b7a8be00b7770420b70e1e80b66943c0b619aaf0b56d81a0b388be20b236e970b1096c10b0d46330afcab140af6227c0ae68dfb0ae4e73e0ad79ab60accf95f0abdb32f0aa4f3ca0a9cd3050a75aa570a6bfc7d0a61674a0a5db90d0a5a90450a5146f40a4a18090a3f15330a3a77c00a2d480b0a2632930a1c88f40a0f27a80a0eeb570a01adfb09d41c9d09d10c4509a425d0098a34cd097b206e09646595095537f9094cec42094a91aa093db6800931d263093090f1090422d808e66cda08d775d308cb9ce108a584ed0895d51908915f04087d4564
  | 7, 3 => 0x108d2ef010873aff107eac711072fc5e1056c74b104dd56b101cf3100ffd599a0fe3bfab0fe2f5fd0fe10b760fb9c5eb0fb89c5c0fb172a50fa21c940f998de60f7d0cdf0f52f7e70f232de10f1d523d0ef2837c0ed51c0e0ed4fd100ed4b88e0eabbbcd0e8ac5720e8ab2870e86711a0e68f5ce0e6190cb0e61175a0e499dbe0e41de8b0dfa82c30de1f81f0dda1f680dbf311e0db6ae630db3a33c0db338d30da7ea060d8147990d6f1a4b0d5babb30d52fdb80d4b6ee40d3c03aa0d37803a0d359d660d2f75e70d11308e0d0bf7290cdf0e9d0cd494d50cd3e9650cbb9b490c9328990c7d955a0c76b2fc0c7515ce0c26e5a30c2225300c1b94cd0c153122
  | 7, 4 => 0x15653d6815613a26155737d015554fd015522f70154ef378153315f215303b88152b3c711502270914eee25d14d1b9a314c1c47914afea85147387c81460b59214572b6314529040144ddb3d1441040d1425a52613fda56313f695b113e9376613e81e5613c54b9e13b13c8e13ad7a42139e8f96138bc72e1383ce7913602ce51345c7c513181fe312f5bc5712ed65f812e4a74a12dd98a112a5b21f1288b046128628ed12778f14124c5a831227f09d1218d9d311c9fc5911a51dd6119a20571194d57e11932b791158bc8d114bc14c1149f222113fcc38113c00b6112ec5f5112b6c901100bba210f31c5810d730f710ae9f6f109aa943109959ad10987933
  | 7, 5 => 0x19bfab7f19b45c24198dc9d61983ef5b1957081119324a891929eff61927cfa0191d9692191c88071909f3b318f7b2bb18f5ed8f18f5929718f4e10a18e3923218721382186b8f5c185ae160184e84e3182077a41805cbd217ecd99c17e0543f17d900ce17c2485d17bee38a17bc20f017af592817a485a017919cb61783d36c17802805177ed4541769b970176707ad1714a0de170706f51702826616f8c3a616df301f16c4ecbb16a7a1ad169ad4dc168319a41681c069167ebc1d1674e95d1673e5761656f99b161b6076161ad8331609134215eaa8c515e3d4b915dc7c8415c20c2115bf0bfb15befc2915ac8e7e15aaf6f51599514b1585bdc9157fbb2e
  | 7, 6 => 0x1d859dc01d844cf21d3526381d2535041d1a31a91d157a921d0c61251d0839f91cf060ab1cd264771cc80f721cbc6c011cb356241ca711891c7f660e1c7c854d1c6ef0421c54452b1c3dc4361c3b866a1c2a84421c23fbfb1c217b6b1c1b70571c1284641c1160c61c0377111c02e4e51bf4b44a1bf318101be8573c1bb8628c1bb5a1481baafe811ba9074c1b9b06e31b96e8611b8f4bc21b8240731b5236211b47721f1b23c71b1b0cee2b1af0de741adb9ef91aa0a2381aa077081a9516701a939d131a76b50e1a41add11a370f6f1a28899f1a2448241a1c165b1a190bd81a1673fb1a0fd8341a0a201f1a0397ba19f1274919ed676819d6e25419d36066
  | 7, 7 => 0x221d14c821f40ce021ea349621d6d25821d2836121c27e8f21aa2ec12195a69b2185dc3721677a512161cccc2125b1672118d8ca2116a4f621125065210d82f720fbeb1e20fb4f1320e5768320e3556c20d3d93220bd10b420b6d82820b14afe20814bc42059c65c202d9691202b40b2202745e320044b421ff874121fde30151fd1f4941fcef5c61fce16b31fce055d1fa9b9161fa102d01f72fc451f3e23d61ec8cee61ec8b1a91ec8714f1ebc9cbe1eb906901eb1f0a11eb180c41e9a33da1e82e74f1e6e6ef41e6d8bf11e56cbc31e4f8fcf1e282b9f1e1b2e8b1e0c97d61e0058df1de04d2a1ddc6ac51dc7c5df1dbf2e791db3e6c31daf8ff81daa8895
  | 7, 8 => 0x26144d36260c689226099ed52608ac4425cd4ba525c5d19325c5372925bbaabe25b9cf3c25b7586925a5a00525a2fee725a22a7f259918d0257d279f25720095256ad9fc2565128125613c152556bbb6254920962539909d25271dcb25029ba324f1d90e24d5ba0324d0b13d24cde72424c4815c24bff09524bc32c92494566b245dbecd245634cc243fea49243eccea24394782242a74e0241a19e723f4b53323dff6a623aeb2f123a42b1a2380f572237b121b2379a87f2372b9f22371f15e2363757d2343ced9233bab09232fdfb72305e8be22f2103122eebb1f22a68d3b229b1a9e228611c7227061a42254b62c225227cd223fc74c22340de722272e9b
  | 7, 9 => 0x2aff1c0f2ae40dc42ae3339f2ad2a9b42aca669f2ac5b9242abf74ef2aa75ad22a8cdf2f2a88612a2a7f6c962a71ab6e2a71985b2a6a8d172a3e986229ebfa5729e31ab929c9cb4929c9501129b7a5ed297400f829688374296764912955d397293af780290c466228e13c0c28e07b2128d4f63b28acf73c28a5bcb4289b7f93289b69732898a3ce2885da4d28708577285eafc828443fae2841347c282f07aa282ec36b282e0aca27ded55727c003a927bf8f0327bc39d027a95ed32794709c2773e4862749cc47273c4f3c2737a5c42726dd4726ebfa1426c8b86926c8b5c626c74c0626c65b7f26c330b526bbad50269d0485267c853926716826261f4193
  | 7, 10 => 0x2ff0c8502ff00c9c2fd90f922fcef3112fb224de2fa0d4092f9ebac62f903c322f7e31ac2f76da822f244e602ef590472ee9e7722ee5f83b2ee11b4d2ea15e5e2e80ed852e79a6882e65c3952e46958b2e2cb24b2e11824d2dffefc02dfd8d012df05a092ddbe4da2dd5e4112dca65fb2dc41def2db947482db8ca292d6782ad2d48cd4d2d189d522cfd4cb22cf45da32cd48a3e2cc6b4a22cbb319d2cb458b02ca863242ca651be2ca409f32c9d909e2c9c3fd02c93efd32c8637172c7d24fb2c60eef42c35d6762c16b4d62c13df762bdf030a2bd7f9582bce9e2d2b85f8632b84ea3c2b77caf02b6d142c2b6692a32b5379482b3290202b2a190d2b08aee7
  | 7, 11 => 0x346473883457b942343e0ef53434cfff341c5d50340c055d340164af33f8bf9833f8b6f933e033d933b8069c33b3dc6c338c9ad23357dd2733513a60332ee49d331102a83302747932d4864e32ac8e8132a1551e328aacd0326f284232681bf43228445631f3ad7631eb022d31e569ab31dfadd331da1a7e31c427d731bdaf9d31b30d7c318eb2df31755128316e3c87315f0dca315708a131558eeb3146060b3107d3ae30fab30230f40e0b30f28d1230ec4ec230e8222930da716d30d3ff1530c2219f30b17a1b30ae889130a94148309c69e3309c69a1308f3f3f308ead5a3074800e306461c7304e4479304644a53044b910302a880b301c9a442ff39f24
  | 7, 12 => 0x3873d4223872f2083865c14c38495668382d8f77381d549c380acf453809d1e037f723b837dbfef837cf64fc37c08b4037ba5ddd37808de0376a4f6937410a95374100aa373557a137223166371be0213705812c36fc687836c151b136b9fac336a0ff7836817d7636727dff3668da8b3661bf253651a62f364e29083629f56a362670f83620a030361a581035fccdd635db239335d968a535c4726635ac22d835a99669359b882e359ae37e3592f58435907712358f846f3578c84e35747c403564cd08354c0f9d353f36783537a44435277ccd3509393735043b2234ea9d8534d1c21a34c730bd34c3851934bd92e334aeaf2434a5df6934a16be0348ee9a3
  | 7, 13 => 0x3d084ce73cfa499c3ceaa2313cc314d03c771e663c5fea2a3c4b2c0a3c2cf4da3c1fe1e43c1ed1c23c05e1c63bfbc27a3bfab7943bf553763bed95723bd23dc43bbb8b303ba453603b8ce1873b6fd6b23b6671ed3b1fa0fa3b1437703aefec363aa1aa6a3a9deb413a9cdd1a3a99cd023a987e5d3a8e31643a8927f03a6372fa3a5731083a46f6ad3a38a9443a2919be3a1fbb533a1a85c33a046aa139f5ae2a39c2e4c239bb472c39ad638a39a4d20d39965848398b1c6a3977cb6c397265ef395f96ae394c1bb53935d5823928b26a391f6c3e38f9c94538e99df938de45a838cd6f3938c12eb938ab9cc138a997b93899b8e13897499a3885f2d0387cf532
  | 7, 14 => 0x418508004184918f4183d8244177f9114173da3e41588a44414e7062412aaad740e6327b40bd4a3540ba3bb340811af0407b21bb405e5f214053abe3403843f4400b1532400015073fe1dd833fd89f2f3fd81e2b3fcfecc43fc6f07c3fbcee743faa68c13fa021c53f96f1e83f91c0c63f8979b43f664b983f5b35893f5076ed3f4dab573f36e8fe3f313b653ef2c9303eecfcd43ee60e733eadf8b13e51fe3b3e4848ff3e4191e33e4085f23e2a98cc3e294fff3e2424c43e1e12d33e19f81b3e1749ac3e1439d73e098a5f3e066e433e0301fa3dccbcab3dc8296e3da22b0c3d7b3eea3d4d45463d4337b83d3c97f43d38ae153d35d18c3d1bf2473d1bc860
  | 7, 15 => 0x459ded534591ff1b458c1b08457ce10245750b404566e491456621344561370c4559b20f454de4cd4541e848451a90dd451526ee450bc69044f0fb4f44e3171544c58ca544c1894744b0b53e44aae8624488eff64476dde044637b7c4430796e442d00d1442c5ec64421a80f43f9671443f8d80a43cfd02243ce667f43bdd24743b50de243a70ae543a5743a4357527d434d3af7434740f1433fa33f42fc4e1d42e4851042bfc82842b870d042a809fe429bb670428d32cd42856e2f426dd9344266f78e4258c7cf425044cd424b72b2423f8f0e423b0fde423aaae64222f01b4203092541eec1fc41d3439141c5f7d741c3487d41be98b941a9c89f4197cdb1
  | 7, 16 => 0x496451b7495faea7494f193049493c1349486086491357a7490b118a490997204902b95548ae4b2648acad0948a30f48489e7dbe489cb018486c40614869a69c4860daab485d290d4852601f483e372a483be767483a13a94828eedb481be0844816b57647f6dbed47ef23c547e5621747dc3ca447c65c0e47c2ddf347c0936847ae2d7e478cd288478a6e5d477912bf47594c1b473a9da3472f49f7472615a14712418846f8474e46f3f1d646e5d29f46da15bd46cd9c5046b17d4546a5aa934697f60b4646e00c46343225462698db460863bc45f94b6d45eb319d45e42abb45e12de845de9edc45d63c9845d5b36a45d1eda145c90f8645b5059c45a4de7d
  | 7, 17 => 0x4d7df7ce4d6207e44d5516414d5415874d2885244d194e6b4d0e53624ce710f94ce69ba94cd4e6414cd3f7294cd1a6274cc8d41e4cb59cef4cacc4fc4ca9aba14ca53e9f4ca0b7c64c9ad3b34c980e0e4c8d80f44c7f88724c7de44c4c74d9df4c3d8b974c2f2f0b4c2e2dab4c2c62d34bfbeabe4bf1bf454be04c804bb6a0f34bafb81c4b9db8d34b9c124d4b9779ef4b92cec84b5abdb94b550f714b4480574b3060ba4b2460544b17c2144ac781234abb17904aacdde34aac3dc34aa74b354a97a0934a93fdf64a8e4a264a7c52f94a4cbebc4a43c5f64a2198354a04c69849d837ae49b6faac49b03c2b49a68b8149a50a4549a0cb71499f41ff499b5245
  | 7, 18 => 0x52996d67528cf08452652dd5525ccee852368d01520551e451fb152a51e1ba9751e0511051db4f1a51d54e5151cea8ce51c24eaa51bb968e5192c0e751726d4d516ca5ba51529dc45127dd3450fcb6f250fc017750e9e2c950d50cd450c1bb7d50b9f53e50b5442c50af841c50a37433509453695073a025506f7319505da39b5047ce895047705c5013ea854fd43a464fce462c4fcdfcf24fcde3704f47ef4c4f36880c4f0819274efc444c4ee851ed4ee29ddf4ed160d14ebdb7684eabf50f4e99d6554e8e76284e7e3e764e5d1adb4e5aaf8b4e5a8cf94e47f1844e3c11704e2ff7f04e2e2ce84df19fb44defa2b84deb64974dd9ec3c4dcac8c94da171e7
  | 7, 19 => 0x56cabbf056ac910056abf8c1569e151f56590b9556415b8a56382b025638135156337c84562ecd41560409b255fdc57d55f8209255e3586255ca845455c913fe55b1570a5597600d5593c9de5593c31055825803557f6657557784d6556da6c755627fea555e780a55590dfe555672e15543a067553eb09b5529dc49550f9dbf55073dee54f2807b54e78c6954d4e52b54ac508054920a80548e179a54617bf954552b865450c524544daeb9540efd8e540139a353f8e5f453dc75bd53c7ae8f539fb7ea539e25065390ad19538571565359b3fb5340037453376968532862f053272c7c530f7a3a530dd69552e9b53252d27e1452b2351452afc25752aa721f
  | 7, 20 => 0x5ac11f715a9cf1fb5a96d7c95a889fcd5a7c05d15a785beb5a7232805a656b815a3cffa55a295faa5a24f22f5a1effc55a06035559d9b65859d8d2e559d2e09259cb15b459c808ea59a5928559a1e0795982a76f597460c8595c2f3c595bb8d45943b16559166efa58fc5c9c58f9f4ac58d6963f58c7437a58c37ad758c2ef5958bd7e3858bcfd2358b5a95e58a7d39958a7c81058a5bb2858a549a958a0143c589f243d58871ddb588647da58832e4158612ef1583f9659581aec8e5813abce580aba2257f89b7457f84be7578e79015789f01b578258d0574a3c0757323b6f571a96485718f8f75710d06857106ce856fb2fd856f0d13556d73f1f56d3c255
  | 7, 21 => 0x5f66e6445f6459b65f4a5e6d5f16df6a5f165cf25f13a1b05f0fe0325f084a655ef7b5895ed0c0195ebfc50c5ebaaa545e88f3ec5e6d15f35e4f53365e3d32e05e3722815e349bbd5e1f89135e1eb9435e1717b35e0f95415e053f7f5e0044cb5dee6b6b5de69a595db7a25f5da496675d7ee7f45d7e13575d6eca4c5d42352f5d317bad5d1815015d0c7e285d017f515cfc72835ce099635cd503df5cc5a5c95ca778a05c90af7e5c4850ef5c4051925c3510c85c2df5455c2518f85c21af005be34c245bd0ba145bcd8fcd5b8b47325b799ad45b791fcb5b6d297d5b5840ee5b4c7f215b3c84195b3983f85b212d615b1b4a615b1760205b04eb6c5aedd26d
  | 7, 22 => 0x639144e46360cb42634d1597632afeaa62fec6b962ddcc1362d8cb5d62d4eeda627b547b6271ccbe626b7b6162626a1b6245d47962415fa3622d0e09621675d86205d88361fc111a61e6730261d9161e61b265a161b0ce8d61a1ead6617ef17b616dfee3616c449161597ca76151516d60fd5a8260fb4c5660e5b79460dd91ac60d6c19560d35735609ba710608f0109607ce25b606e412060656e9f605ea918605c2bfe60548533603fd012603482b5602ebcf1602bde88601ec3da601d50b96013f455600e0d0060078b9c6001d5a75ffed7895ffbf6b95fecffb25fe54eea5fdec53c5fdb6b925fced2ec5fcd68955fae7b465faa2c4f5f8feac15f83829a
  | 7, 23 => 0x6802b2e767f8c41b67e20fe067d44f0c67bd3c8767adb0e3679b211f679a9a756793dcd06780426e67796d5c677670876773c1ad676e54196767de4a675290e66742a7d3673d759c6732691f672e59816722ad00670425a966ae513366a930f5668b46c36684cbfb667cc29c6678e4496673126166606e586658320f6653a3d9664bccff664606fd664278a8662ffffd6608c41365f62382659a5792657665f0656f6b2e6564da55652df3b56526b9a264ef0a7e64b7656c64a6aa8e649434126493563e6487385b6483cd406455bf086438425e6430b85d640c7b0763ff7f4763ea40ce63e43a6763d45e7463a8245363a5592a639d7a816397fc7263965c28
  | 7, 24 => 0x6c4a4ff06c41a47e6c383a706c1e65046bf88c416bee9c076bb6c94b6bad69396bab9a0f6ba8875c6ba70ca76ba0ff156b9d21576b9b9cb66b80cd876b78b4ba6b6f4ef26b5844706b504f2a6b3017626b024b4d6afd64966afb3f026ad97ffd6ad963c86ad542766ad0e44d6acf45106aca05646ac4e77d6ac0491a6abaf32d6aa680f36a7bb2e16a41b0736a3a5f1d6a19fa6c69f194fb69de091c69da458569c1909169be6e3d6991695b69904ec96986998d697e6e45696fc92569658b746954d60169548d24693c5b7b6930df5d690b0d3968ff83c268e6746468ddca6368badc8d68b3dea4689777d868930505688c5c7268832f4968377a746821124f
  | 7, 25 => 0x7160043b71541dde713d5d89713cd90c7135fb6f7114f9d670f7a15070e8ab9670e551cc70e541f070d1106770cbec1270be61217098f8c1707dcbb8707653cd704a6590701734246fec830e6fd9346f6fc727d96fc2e55f6f93c2616f6d0f5f6f4576b16f43ea976f172c546edf7c9c6ecf3bf56eb4585a6eb17b956eac48236e991aae6e98553f6e7696f56e74d7686e6656486e1b253f6e09f0ed6e07b1dc6dff1bfb6df9a8166df1abd96de631ae6de2735a6dd70a656dbdca856da035b16d9722a26d4f0de56d4dd02f6d2752cf6d1b550a6d025b646cfa59176cd1684b6ccddb9f6cb4bf456cb455396ca5bfe46c9bff746c96dad26c66891b6c649cd2
  | 7, 26 => 0x753745407506c33e74fb6bb774f8aee274e94d0974e4177e74d9cfda74d9759b74875b7074730a65745b7d897440f11774391d8f74360b7a7419a07b74125043740bdf8c73ff5c9c73e5a4f873c4e75773ba132f73b7125c73b11193739f2b3973964a8973944620738b1b167357c9947353abfd734e54747348088d732cb9517328641772d87a3472bc21e472ba3b1172b32e9c72b04c0372ab5f4f72a7aeda72a6417172800926727f3775727e079d72796bc37278be207255cf7c724243a37233e9a8722f6230722b99a17224cbf97218c06d7206812871fe46de71ece1b871d3a02871cee00e71afb55271a437ce7199924471809f90717d774a7162f439
  | 7, 27 => 0x79f15f8f79ee01c979c81d3079c53e6079abc8717976ef16796641d9795af5387952a44e78f5751a78ebe05e78e4f5a278ba6f2e789e7b0c789627c67881ab0478684e627862d6897860e639785ddb12785978f078101b43780e15a17806e96477f91bf477ed3bed77dfd53c77dbdffd77cbd18277bda0e777b2125f77af7d4477a34c837791cd227772dcd177496a0977478b11773a9c7c77323623772d50a8771196b776e3013076d0c1e376c34fab76bd979876a6eed2768d3e1e768bc931768b955476883f0f766a83c47669dadc762971fb76010ff075f001ec75e78e8a75c5f8b175bace9775b101247594b5087590c5d17581b5ae7579e848753c1a05
  | 7, 28 => 0x7e67938a7e37c5be7e151cff7e09b8877e0700227e04ecbd7debd82b7de629e77dded1907ddb6c327dc7732a7dc3c7c37d9e80da7d945c937d87da7a7d87996f7d841d297d6ef37c7d6e9ad67d6c1f477d6b8e997d66c07c7d291a647d2554457d22d1117d0c8cbb7cf70da37ce0aeae7cd3c63a7cb55eb97ca36db37ca027e27c9f7e7c7c8289ae7c7f02d67c78ad607c4a3e2d7c488c9b7c3f68397c3a52057c2395e47c1ebfe47c1e32fa7c0522ec7bd8a2127bd6da417bb3936c7b8055d47b7c8fb07b62a7bf7b50240a7b32e8af7b2874407b103aa87afac6a87ac3e1087a9eb29b7a98c0657a8d2c777a810ceb7a6bf5b27a32e6c479fd2fbd79fc07f6
  | 7, 29 => 0x8236f38f81c8c2f481c56c0881a29664819b4b0881976bb081975c23818890e58171508381704eb88168cc8a81684513815478fb814c09da8148b6178130b740812d3dbb8128f3f38121403f8119fa02810ac0a180d5b09b80d3e75480c5100980b185228095723c8084d4d28080ab1d8077f719806c43f7806943d1805199b4804f9fa3804dee4d803bcb2f8032d812803070bd802b755c80231ba07ff529237fca39d47fb49baf7f8f4a8d7f8349fe7f7cb5047f6c93bd7f5b88137f5292427f348d087f295a5c7f2619507f1dbf9e7f18940b7eee8de77eeda02d7ee6282e7ee5c4647ec9c7b37ebec0dc7e9f37be7e9e811e7e9acbe47e9642097e6c3229
  | 7, 30 => 0x863c78f2863595e3862ef221861a5c81860c2be685e7ee4185db428985cf5b4385c3ded685bbaa0485b3ccb185b1d8b385a4cbd1859d96c6857aead48577d88585721f6a851f22be8515b8cd84fccbd184fab69684f3169584d2c17584cdc56e84c8f4028488c06e847ad7f2846480f1845b963e844bb496843e65c4841e33b9841cbaf984135e9584013fe783e67b1b83e19bc583b647ca83b31a7d83aa5eb08369a809836650848363c3f68352a48683461925833dca22833c7e9483324e8f832a835983114e2f830a5b7d83079e278301bbc582c9e5be82af94f8829f1014828b485b828ac9e3826ea9e0826c8033824f20f6824ebd76823fe56f823c15fd
  | 7, 31 => 0x8b414eb68b3625d88b34a47b8b2f2b7f8b226ac38b1d15ca8b0074e58ae474e18adf88748addff2e8ac1d3288aaa1a038aa94f158aa2abe88a224c288a1656d289fb74e689d0fe838998ffc98997b887895abefd894e9e1a892848738922029f89148cd388f50c2b88d6051288c3bb4f88b6d63c88ad1ada88a299c2888b0dc6887c2bf1887b09918869664f88522a648833f5518826a0348820d241881a721687f2185f87c248c387a82a1f879112a4878389bf877e346f8778745f875e584e87567512874f8de9874a584a87499d3087299de487276c6e870c485c86e6c53d86a3d11b868a89588669f43a865fd91e865f7def86489b9786453eb9864345b3
  | 7, 32 => 0x8f6eb9328f69047f8f577a9f8f533e868f2f8aec8f295bc48f215ec08f1133548efac92c8ed6728c8ed4acb68ed298248ed0cc8d8ecc8e8d8ec7b0ec8ec451bd8eb6e2ca8e95d4808e9215948e902fad8e5910f58e3d634f8e29d7d78e26e5f78e032ec18dff31bb8dfa8a278db72a9c8d9ebf6c8d9225708d915f9c8d8425078d7aed198d792ab98d4289378d28b2708d145d498d0f09468cefa32f8cd297818cb5433f8c83f89b8c839dfd8c7cbb378c6c2dc88c6c29718c5fd6378c120b358be93fc38be58ad68bd6858c8bbc70aa8bb1328c8ba622f48ba2ee7b8b9a7c8c8b8ad6f08b82defd8b793b1c8b67488a8b66f8ce8b607f798b5cebb78b51c3df
  | 7, 33 => 0x941fa722941f45fe9413414f940b257293e29c4493dc1d7d93da0a2093d352ba93cfe37993c41c0193a98caf938b73e2935a14d4935399559350940a934f2dc493492a3b9340ec70933339f89327034d92fb6e8992dcf08392acd3a99274a528923b94a0923924e792352ad9922628d291ffdd0791ecb7d991e1923691d7069f91b629f491aeb73491869cbe915a52129144f6149132cadd9126bd0f911fadd9911bcb61910a752e90f2ef9690eb9e8f90cd29dd90aa020d908d554b90880b65906c6bd9906c0573903b5a4390312b62902375e7901bee029007e3a19007a5c38ff96af68ff3586c8fb464b68facd3798f94fa008f8b65ae8f7bf8f38f6f7fe2
  | 7, 34 => 0x991a12f1990ffb6b990e95b298ea6f1298c68592989a6e7d985348ae984429e79811ba83980f33cf980954bf97fd6b5a97d2aaca97b4d8af979e95799773f442976c891397680ef19754ba51973563649728c2da971329b996fce5c696f519d996f179e096e89d9396d72ef996c5104b967edfc89677bd2a964ecda796305e1095feb81b95dce18f95d69c0595c7433b95c62ad9957a9ecf9575de8b956b6c6c955a7cc09556de6895546bd09553881e954d6df6954a07bc9549664b95290c0c9522500395128dda950b535294ea215094e8795694dbd1b494c22cfc94b701b294acc95294945a099492ddb2948722919485d351947cc7b29437e56394279e19
  | 7, 35 => 0x9e08b2919e0665df9df4f9a79debb0569deb9d439de50c1f9de491ff9d7c221c9d7ab2e49d7453f39d59a4a99d4e037f9d4057b29d3f16bb9d3e8f329d1c0c8f9d14bd429cf729b79ce83a339cd5fbe69cc95d1e9caed7489ca75a479c8fa1819c69df519c6395789c5935c29c31e4e49c14133a9c13384c9c0a3ca09bea9eb89bd8f2ff9bd4a9df9ba41e079b6c59759b65def89b52b2589b2f55399b2dce579b0132a19aeb76b19ae77c9a9ae20b659abf7b549ab8455a9a9d4eb79a8d7d6a9a7d7b9d9a78a26b9a56ee569a4815a89a3b7aaf9a399e549a2a447c99c5d28899bb987e99b7a33f9994f8869986c4ba9972845b996bf05399675f0f9937be1a
  | 7, 36 => 0xa240ba31a23d3a6aa2328996a21f7fe7a21667e8a214873fa2066a62a1d1a3aea1bcf586a16b8987a1607947a15c9565a14a8c27a14a76b7a14856ffa13bd84ba138fd27a12c4feda1232981a10bf6fba0cfbfc5a0ca5129a0b0d0eba081f3eea072054ba06ff038a06a0ba9a05bb1f0a057b4f4a039bc45a028cb9ca0230024a022680ca01eb416a01d9d3aa006866a9ff231709fbed9729fb5b7039fa3366c9f97f4469f8a2bb69f7bf9f09f31eb719f2debc79f2bf38e9f1dec7a9f0c24059ef0436e9ee59cb49ed2f5449ed16a8f9eb1c3c19eab00239e9b8e0a9e7b41be9e722ac39e68ddc59e60f45a9e5944149e5912e49e36b0469e33d4ec9e2dbe58
  | 7, 37 => 0xa6ea9da8a6d679d8a6d0c780a6c90998a6c7a8e9a6bea662a6ae84b7a699bdbfa697cd48a672bf8ba64e8b36a640a41ca6375980a6365dcfa612076ea5ef34eaa5ef21d7a5dd0329a5cd1972a59d7b87a596fabaa574db23a566c168a54da927a54d45cba54213c6a53f8738a530e5c9a51841d6a4f94880a4f8a110a4d4300ea4d35194a4c81c85a4a067c7a497a2f7a4484375a42ac53aa4234630a4232d48a4151595a3f6f2dea3de66afa3bd8ff3a3b74bbea3ac4ce7a3a3d1d9a375a935a35b4c3ba333f748a32d150fa3285326a31cb54da317fe4ba3057808a2fae475a28636cea2785d63a26fa34ca26f432ea26b9c69a26ac316a24f97f8a2428056
  | 7, 38 => 0xaafefbbdaaf7e2b6aadb85f3aacb7f58aaaa4cddaa939139aa71ec05aa6e8fe7aa6baa8baa687f22aa6547cdaa4263d7aa229dbaaa0163e3a9dab0efa9ce7a41a9c34916a9c2e99ca99d0106a9907e58a987160ea98515b7a977f993a96fccbea9622045a9536d8da930a090a902c6c2a8fc3611a8cd2faea89a1b07a894d850a8948f16a8928b78a888922ba8866956a86f31f2a862bd1da8615918a8612d33a85b9c23a84a90f6a84315e6a84135a5a8255610a82101fba80feb7fa807e656a7e1d616a7db6d6fa7c13258a7ad4c0ba76199bca74b4787a74520ada73eccc8a73369e3a72b3a68a721479da71daad5a7153f15a715035ca70c7473a7070867
  | 7, 39 => 0xafedb434afec201eafe9653dafdef203afd5efccafbe655dafbbda67afb9872eaf8ad50eaf7e5c2daf6a54ceaf4a1baeaf470c66af359018af163707aee9412baedd696eaedbeef0aeb8f7e5aeacd1bbaea831bfaea402e0ae8e3c58ae77b64fae49084eae448bcfae43e66cae3a7babadfd644fadf95653adf473f8add35f78adcd7a96adbb5be8adb0dd5dada685f3ad81abe0ad543dbdad4fc582ad208070ad1aed5facf6fa26acf4fbe3acbf819aacb391a9aca5b365ac9b3570ac8550d0ac72a514ac719787ac477421ac203c81ac1de386ac08d977ac08012babf9e0bdabea86aeaba7945fab7c776eab49c28aab48556bab3462c5ab28cf69ab04c9dd
  | 7, 40 => 0xb3c24a54b3842a74b371f52cb36c5df6b3686ebfb3562109b353e1adb341adeab341a868b33dffa7b320141eb313de72b2fb45c9b2fb2ce1b2ed14c8b2e61f3db2a359d7b2a179deb2a00218b29c2d66b28f99edb275c1e6b274a0a9b272d08db26a3914b255aec6b2466a4cb243cf5eb23ccd8fb22e5d43b2069b61b20383f1b1f1e989b1ea3e9eb1d56b86b1d2b0c0b1cb87d8b19e29acb1918fb0b18896bbb1838f47b176d427b165918ab158ad0fb14a7c74b148adb3b1200722b1107f00b10ed706b0e0351cb0c810ccb0c74a2eb0c4a235b0b62913b0b06ff8b09b9061b09a7092b08e6291b081d339b04fd04ab03b1c5fb03a9b5bb0316723b02a2632
  | 7, 41 => 0xb7d97460b7d2bcfab7a8f6efb79ae05fb791368db7901f62b77e2effb77c5827b7794bf6b749d50ab7491c53b7401fceb72f4b60b71846b9b711d461b6fad8c9b6f1867ab6e2d1dcb6b2555ab6b0f2bcb6af85aab6967739b68ad78fb66db2f5b66d152eb66a5d36b657f013b6468ad3b645a547b63e8ff7b6355c70b62871f1b611e5eab60754e6b5ff4747b5e0fc76b5df9bc7b5ca4c10b5c668b8b5c304a7b5b77e2ab5b4afceb5b461f1b59e2c06b59cf503b5902909b58b1f69b581834bb54a1540b5449823b523cd87b4fddd0cb4bbb986b46b6fb3b464d06fb4603763b45d4cd6b45c3772b448d8a7b4265a72b41f3c63b40a363cb40748eeb3ef1ffc
  | 7, 42 => 0xbbb190d4bba2f3c3bb9f5d81bb7d0bc4bb7c85dabb7be6e9bb6bf353bb68a802bb688f1abb5f66ffbb5318c6bb35131dbb151e4fbb067030bafab8a0baeb4c1abae78f97bae435a9bac02397baa52b5cba9c640eba958e8eba8add51ba64e0c5ba535459ba506113ba4894cfba47a138ba35e8acba2fc850ba1aaad3b9f6f76eb9dd9279b9cec865b9ca7d3ab9c6ad7bb9b21282b985498cb97a58bbb96455b7b9645222b954389eb93a9098b91f90c3b9125b9ab90d0024b8f64ab0b8e01286b8db78a7b8db3bf4b8cf998fb8b8baf5b89f0619b89bc33ab893c449b8852f28b839de42b82ebfcdb826e967b8110090b7fafb32b7f0e2c8b7eb87e9b7da53ab
  | 7, 43 => 0xc0b58cbbc0ae4188c0aa5d7fc0a7fd53c07672c3c060915ac030aca8c02871dec00e3379c006457ebffe53a6bfd73578bfb0bb14bf851e63bf653cc4bf52f044bf487896bf1f539ebf1361a9befb92b4befb649ebef99761bee9f73abe9f0fa5be65a8ebbe652655be50368bbe3ae4efbe390894be29aebcbe274891bde1a13ebdbb02bebdb59ca2bd82f315bd569d44bd3004cebd266794bd1ab141bd197d31bd1857eabd16353ebd015e10bcfe4169bcf80b4bbcf03cf9bcc92f26bcc3dd08bca4c4f0bc885194bc878051bc7ca571bc4e049dbc3b9256bc1d1430bbfcd59abbf2c5fdbbecc5edbbe6e79bbbdea910bbccaad0bbbe62dbbbbb2494bbb4f983
  | 7, 44 => 0xc58557c3c5825014c57c39f0c53b428bc532c1fdc524134fc52293c1c51c6308c50fba8ac4fbbb8dc4f3c18dc4e571b1c4cca2acc4c8bfc2c4c331fbc4a52cf7c49270edc48f4f70c4828b8bc4755f1fc46e9559c46975e9c44c184fc4475fabc43bc065c40d2383c406c3f6c405f0aac3fef898c3f04a81c3c143e6c3c03851c3b890c6c3afd2a5c397c206c38bd864c35a0575c3583e79c3401241c33155b1c3101f35c2e7ba3dc2df4887c2a44bffc285d157c278184cc2742114c25db730c245b8f5c23da4f7c23b429cc2157f87c1fd94bec1fb3cc6c1f9607cc1a44739c18ac36bc1739970c157bd32c124aa0ac11b76cfc10adb92c0e7a473c0c437da
  | 7, 45 => 0xca011952c9fb379ac9f8ee7ac9e8e892c9ad816cc98e47ffc9791836c94318e6c93615f1c8f98b0cc8f8b2c0c8f6461cc8e5df4ac8e2cba9c8da031cc8d96904c8bad4eec89e0ee1c89c9934c895517ac87c4895c825829cc81b12f1c81824b5c8122111c806908cc7e4a5b2c7e4a317c7db80e1c7b9162ac7abb727c7a25d6cc7a0b93ec75c52b8c758fffbc75463afc746e14dc72fa268c71fc81ac716f002c6fa342cc68acfd0c677c7a3c673f56fc66f5291c66c1ee5c654fc98c6456ce1c6357f08c6303997c62acd25c62abf24c62a8d91c629c73fc5f87b2fc5e83e0dc5d82793c5c2adb8c5b84604c5aeb032c5945edcc58eebc9c58dfe2bc58686df
  | 7, 46 => 0xce07748ecdfbffc3cdefb0f9cdd100f8cdc8ba32cdc18071cdb6e80bcd8357a1cd6d5593cd52d7cdcd4803e3cd43454dcd43284acd359d45cd2585cccd18a10accffafb3cce560cacce31d9cccce8c07ccc52a17ccbf29a0cc86101fcc7ec6e8cc7a28d9cc6e980bcc684041cc67d89bcc646e27cc5b0663cc4e89a5cc414862cc32a41fcc2a050dcc1411e4cc0fc2edcc0a1f19cbfe672dcbf05c1dcbc9f054cb9f0c58cb957383cb7d8f0bcb7d4e04cb78c448cb76685acb69ce5ecb5b9707cb50d9e6cb4caac0cb3a78bdcaea07e8cad7f953cac05273cabe2c2bcaac0d7dcaa8f2f0ca9ce0aaca809efaca802be9ca546425ca4f6eeeca17292dca04774e
  | 7, 47 => 0xd2d8a8ffd2d82b2fd2d4b27bd2c7c583d2a6e32cd28da698d28c47b6d2824f4dd25bba20d257e8b9d24ce525d24ac501d248728ed23c8d64d23889ebd230adecd20a21c3d207a687d1f4f67fd1cce4d6d1c7e360d1bac628d1b1b30ed1a0f434d1967357d18d030ad17fd6a4d1793065d175aa0ed111535ad0f8ecdcd0f46623d0eed897d0b92cb0d0b2fbe9d0757920d06fa9abd062548ed02c02fdcff609b7cfbba1b6cfb93b24cfb83305cfb6afd6cfa211b3cf81410bcf65523ecf645d57cf5eaabbcf2e0516cf007177cef74cf6ceeaf2eecedaf033ced1b316ceccc617cea83e58ce9c234ace9bbdfbce846d20ce8368cace7c0c76ce6b0b63ce317d5a
  | 7, 48 => 0xd64054a2d6363344d62472c4d61a4d78d5fe0fffd5f4e3d1d5e6dcbdd5e0d53fd5d51448d5b41e40d58552ccd562cf69d558a97bd5443201d520732bd51f7162d51d6919d50030ebd4f0f799d4eb7512d4e7b833d4e60e6fd4dfb9a3d4a7688bd466f399d45296d2d43a869fd430d163d42939e3d41e742ed41890d1d4138bfad40a27d4d40806fed3ff0dd7d3fcff7dd3ec676dd3eac63ed3da6768d3d3e2c2d3cbe778d3c51035d3bd1fd5d3b5450fd3b4ff11d39eec29d397cbacd37f1829d379eceed36d52f2d35f5289d35d4250d3571d07d342f70ad342b7c3d338bdb8d32ec631d32414ffd31e59f0d300b4fad2f50777d2f274dfd2e051e1d2d954e0
  | 7, 49 => 0xda50817dda3d7edcda2eb777d9fa4268d9c9b650d99d9646d98f9349d984ba31d9646d49d95bb36bd95b6233d92ea3f0d9137c0cd90ccea5d8f58235d8ed43cdd8df48fdd8d69c0bd8c69522d8c624d8d8c3bfbfd8bf10e2d8b7b395d8a30321d89c90c3d88dcbbed874624dd841a5abd8316a54d8192466d80abb2ad809fbf4d801ed6ad7fdd228d7f9dca0d7f5b952d7eea344d7d7b214d7c698f7d7c3a15ed7bcbfb8d7ad4458d793416cd7809995d76dd3b0d74112a8d73f0427d71e836ad719f753d71460e3d6fafcddd6faf2c0d6e2b88bd6e1497fd6de9e40d6d828a2d6ca8d5ed6c4d20ad6b2b35cd6b13ff8d6a4388cd69eb6ddd68c982fd64732f5
  | 7, 50 => 0xdeb1fadbde97d81dde94f8cede7a3adede644b05de53bb01de4e3778de4dbcd2de49630fde3eec65de3e5131de165839ddea6151ddde2f58dddd946cddd031a2dd9fe76fdd82a33bdd580b4fdd4c907edd2587bbdd193586dd1246badd076004dd06e3d7dcf66048dcf61870dce195a4dcdbea6bdccedae9dc990143dc851221dc56894adc47429bdc4333a5dc15be7adc0b8b92dc054a56dbebff0fdbe62a3adbc0f0fcdbbe3bcedbaaaeb5dba8edfedba270bddba1d926db812237db7824f2db73afb5db61cf48db3dab48db27b5cbdb24685edaf3b57ddae88803dae3d806dae1e332dad3c4a1dab6ff36daaf4034da9ee4ebda7ab10fda6f878bda61dd2c
  | 7, 51 => 0xe40862a6e398d376e37b7f5ae364a704e3588c76e31c1bb0e3106e12e30d24a9e2fe9cfee2f73a11e2d452cfe2d0f16ee2c64f63e2b8785ae2b50a36e29557f5e283c095e27b5cc0e278fb6ee2785dd5e2760958e27552aee20cac3ae20b1b97e1f74cd8e1f35799e1edd638e1e4d452e1b9431ae186202be173acfee16bb0c1e1560784e142c0b8e12ddecce1284933e0a73a57e08a5211e07f22d5e0783363e065c2a8e04d6edde03bd2b0e016a831e010dfbadffb16f0dfd0b776dfc60d83dfb96348dfb23614df85cadedf6b7fc2df604d6adf453defdf4022ffdf38302cdf382235df138139df130c3cdf10be02df0bc77bdeeb28eddee4c313ded551a2
  | 7, 52 => 0xe967877be964c3aee94bd022e9060583e8e13f4fe8cf8ba4e8c7fbc5e8a202a5e881f5cbe8538ae5e8391ceae8336057e818f2fae80761dfe7f44a52e7deeac6e7bd6f55e7baf5ffe79d5b38e78ddb80e78c552be784250ce76c92fde74840b9e73ba6c9e72b167be71705cde7001d28e6fe5703e6ed781be6cd35a2e6c57e21e6936f92e67125ffe669c3c7e645392be6343ff9e6341ff9e62b425de62ad4fee626c786e625a1b7e604fcffe5f2c308e5d8f550e5c458a1e5a79be1e59d96b3e5728106e55176fce54ed277e54da510e529538ce52648e8e521b1c7e50d18f3e50cd6afe4c24696e4aea01ae4a9c7bfe4966ad9e46f7636e44ca77ae414a759
  | 7, 53 => 0xedf00c4cedecc577edacebaced8629efed6973f8ed4f7212ed41d198ed365528ed27dc13ecf6989eece2a26cec99ef6dec96075bec88b23eec87d0bfec83f7cfec72facaec6e369fec65e546ec6372d5ec61ae47ec55144bec4ae460ec20b13cebf3dd49ebdaeb21ebaed3bfeba52384eb9e1ad9eb9e1840eb9a23a6eb8bafeeeb7e1f2aeb706397eb5bbcf8eb4ba032eb49207aeb406b8feb0226c4ead54e4eeacca4d1eab44034eaac3b0beaa78c21eaa60f99ea9fda69ea9c0e9dea90c059ea8f881aea8b3a97ea8706daea698b8eea659074ea4e9f6fe9fa5532e9d791d3e9c3c2e1e9b130b1e9a376e3e9877a69e985868ae984f115e9840b59e97494e8
  | 7, 54 => 0xf21bf636f21939acf1f56646f1e406f9f1de31ecf1dccc71f1d06b38f1ce1097f198f40df195bf85f183bd6ff1784439f170600af165d328f156304df1350785f128ad4bf11de759f11cb99bf1195156f1175549f0f73096f0d31038f0c49457f0ba83bff09b91cef0857a5ff07b02c5f0759b76f05ab396f04f03a7f04df3e5f041e202f02d76b9f0296f4df01bde68f019c018f0100574efcf3ea7efc95a94efa360c0ef7f27d4ef7db586ef502352ef4cb8caef3f8a25ef2e9b0fef035c2bef015542ef0000a9eef7c7d6eeca28f2eebc63c2eea09446ee9d8395ee8ca3acee894606ee813f2cee60f2f9ee459ecdee2d6990ee12c54dee0d2566edf6151d
  | 7, 55 => 0xf6fb34a4f6f4ac3ff6f4507cf6c05a35f6a9cb55f68924aaf65e2a99f644b462f642186cf61f6178f61649e1f60f6f16f5f16f3af5e40d98f5e05daef5dbf51af5c74da0f5b4f1e4f5967a7cf581bfe3f54a0a26f542c7dcf53bd081f5373f08f517e2e5f4fa1d32f4f34cebf4ea1d6ff4cb7685f4c930adf4a423e9f4a1f9dcf48e01d5f488d54ef4782ca3f46ab02bf46969daf42bd9dcf42435d0f41c0488f3f82decf3eb797df3e6b4a2f3de0afdf3caa704f3bb6f76f3b8ae5ef3afeee8f3a8a818f3a1c7bcf396896af375d4f4f37209e4f36d449cf367d1f7f3031826f2eb2fbaf2d02965f2c5148df2afb1f4f2a8dc51f2810ca6f27b317ef25261f5
  | 7, 56 => 0xfba57992fb9c1d90fb795988fb71c623fb6b568bfb56d375fb3e6e67fb32252bfb31eed1fb2e4632fb2d2338fb185e60fb0e3fb5faf397f8fae284f3fad792e2facfb439fac3d065fabea793fab21684fa9321d7fa63f832fa4e962dfa2bdd19fa28cdd3f9c44b15f9b38880f9ab8732f995223ff98fd556f98c3fcdf964d1c6f9611aa0f9554771f9552142f93c4d6af92dd199f91c22e6f8fffeabf8e9349bf8dbc959f880c6d4f848f742f8456696f83c89b3f83c1c2af833943df82e5cddf82ca004f821a1bdf81aa65df8037aa5f7f54a0af7e8759bf7e23b98f7c46fa3f7a84e94f79cbb55f7712f20f75ed51bf7568747f72e3071f70ee5b3f708134d
  | 7, 57 => 0xffff0634fff69ef7ffbf4028ffbc9c1dffb3f673ffaa18f5ff86098aff640b3dff58e3f3ff4da10aff3d1588ff123350ff0402b5febb539efe9ebb85fe9bb05efe935de6fe82066dfe813061fe6b4daffe554becfe19f26afe1789befdf4a2a0fdf36211fdf0164bfdeaed64fdaefc54fdaa8cb2fda51dacfd99ff10fd90ee05fd87d69ffd73f514fd456c53fd43650bfd03f230fcecae0dfcd4c3e5fcc3aa8ffcb0afc1fcaa14ddfc90b708fc8bca0cfc73cc8dfc697111fc4e747bfc4e4806fc457a4bfc30d494fc2978a8fc27dba3fc20dd5afc02cecffc010040fbfba3a5fbec75b6fbe92245fbdefb6afbce9b1dfbc7748afbc60337fbb3721efbada986
  | 8, 0 => 0x12d88d1712a036a6122bc8a911f546a6117fcfcb116093e11101c9f510eee49c10bcd6ce109989db108a8de8106602d20f970d4b0f88aeee0f52f7e70ed133ec0eccb7400eb2ba8a0e532e160db6ae630db3a33c0d31a8270d2e3d660d2c2e290cf6d6570cda57470cd29d6b0cc838990c9500f20c5bdf350c041eab0b8bbf6b0b203b970ae68dfb0ae213d90a5133e10a3f153309c8d28f0970372308cb2a3508719fb80801277907a389060790ca2a07852a5a076d9aca075d3abb07540f0806940e550626d89105a02dba04e56c620499b2c10426a5410402104d0327c54502fbbdeb02f5fddb020fff7e019bcd0d0193adbd01737d88011dc737002f4827
  | 8, 1 => 0x240356ad23d4986c23a42b1a23937e852358f6eb22b3913a2232fccd2209c1492205790021a9023c214b27412136416c20bd10b4204508b51fbe639e1f96edc61f505e561f28e87e1eaec2be1da3c2791da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c3bd1d81b9b06e31ad3e37a1a6beff41a52295d1a51558f1a507ec01a3039c41a28899f19edd2a919b15e6819959b0d1983ef5b19728323196926bf1957081118ed5c0818bc18ae18b98c20189246be1867ad141803566017c2485d17c0281517a485a01742223f174164871703b38d16c885cc169f5cd9167506e1155b070714f312d414c25be714755aa71439cce413ec0a33133606d9131d3b54
  | 8, 2 => 0x3a1aa6c239c95bf039a4d20d39559c2f392a12193889bf72387f886f386dc6753860df7e380b1a5e37fc88ca37c1649337a8b67b376a4f69375c328c36c151b13661bf2536209e1535d7bc18358f846f3573656434d1c21a34bca48e33e83ed833513a60327c9e7a3263f9b831b30d7c313507a63116eaad307f0a653069bd2d2ff1212a2f21b87a2ee9e7722ee5f83b2ea7d59d2d7c3bfb2d6782ad2d2b64b72cf45da32c33b3742b5379482aa9504829e93d17292e66d92900b4f727ded55727d93e0027a4a97827928aca27819342267c853925e0085925029ba3250036df24c639ab24c4815c249d63ef24923197248349f2244d7067242a74e0241a19e7
  | 8, 3 => 0x4a258bc54a0c99e049e5240849dfd61949c137dd490e14d748be36e9482cc71147e5621747aec13b479295b946f3f1d646e757da46d95771465f78f845d1eda1455fb1d04541e848452bb7f644efaef6449d41de448b58424433319843cc4196436b49e542ed440f42de0743424b4c7341cd32dd41a234a6417604ab412582f0411da5b740fd5c8940b9cff8409f8ab4409e34a4400015073fd242ec3fc0243e3f9ad3953f643da43f521ef63f1911403ef2c9303eb72f933e51fe3b3e22f7d83e0da1cd3d9f9c853d9cd9ed3d88f5423d7b1e3a3d0bb5b13d084ce73ce83b323ce7d84a3c5cd0913ba453603b9517d93b8c25f93b76d13c3b6b92a33a4a87f9
  | 8, 4 => 0x5c6c86d75c5597f65bcd8fcd5b919bb95b8a9b545b7badac5ab5abb15a9a33625a910ab55a785beb59bf3e1358652e3d572b3dcc56a65876567ab1f456713ef9564fc878563d6c9d562852a05619d07f560409b255fdc57d552f3dc75516b86d5514da2a54bb116253fc1e2653e9ff7853d9433553ad13b65390ad19538ed0be537f76e6532b31af5310cae852d41b9452c6dafb526f455b52652dd552377d0751f0701b51bfab725164663951529dc45123e01950c1bb7d5046c4424fed6a864f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34e7e3e764e31041e4de98c734dcff4e94d2f3c8a4cfebf194c50a0f34be20cd84b43cfa04b36c4a0
  | 8, 5 => 0x700149d46fef2b266f1f7e7a6ef35e706ee55b736ebd78496e3ca8b56e04382c6d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26bf88c416bf5ec266bf2d3266be3cd786bd02c766bbf6b7e6b58cb236af4746f6aeac5db6a866f276a75398c6a20792e6a0e5a806999900369904ec9694152886874221a685bd80f67e36ec267af13ba679e3ab86722ad0067108e52664b1a33664a2e4d6608c413655be55d64d6e24c644d152063ff7f4763e020e463ce023663716914630363cc62a89ff7621b7fc561fe3406619f6a456167758561318505611f665760364b426013f4556001d5a75ff63ef25fecffb25f6ce3e65eec2d245d017f51
  | 8, 6 => 0x84d2c17584135e958402ce3784013fe7836cb1a68302b3d681f4635f81a2fbbd816c4ed88130b34b8124f5e7811ec7de80b18522805efbd8804dee4d801c3ae380067e947fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7e67abc27dd7bdf57d57e2b57b9abeb87b7c8fb07b4367897af98ef17ab727867a7938dc7a51c30479ff8fe978ba6f2e78a9357976abcfae7673e45e7663a7c676518918764d3db5764401fc76374ac775b7bbb075a337077596bf2d7584e273751d0c7d74e1c74f749f06a7749a204b745985b3742c1b0373f742fa73eac0f873be14ec73ba132f739f2b397391a15173793d24733d135672f58c2c724ff73c712a2db970e422b0
  | 8, 7 => 0x95f9626495cb9afe95b97c5095a70165956af0e49542aab194ffe11f94dbd1b49492ddb29452b81d9437159c94213f9093a06ffc93080b4c92bd4609928a05769242763791c994b791869cbe91505196913e368f90c13cd39094369190761323903af60b902d5b0c8ff96af68faa1b9f8f8b65ae8f87e3d58f66a91b8f0950aa8f0252678ea1b5b78e349d828dbf9f568d8425078cb80d3c8cac4f718ca877188c90870c8c83f89b8c5ba5cf8c53b6888b9a7c8c8b3625d88b1d15ca89941c668911bc2488f2ca4188c3fb8588a3b6dc8899f1fd881c49d687abe57287a8462487263362868acfaf8646d6de861b4d85861a5c8185db4289857f3777851f22be
  | 8, 8 => 0xa8f48ae1a7de7870a7787976a7697e48a6bea662a643b4c5a5ef21d7a5dd0329a57263d1a4ef5610a4c92733a42a80b8a3dc3944a3d3d878a3bebdf8a3bd12ada2729855a1ea2ffda185d949a0e18795a0bdc985a04f7c21a022680c9ee8568d9e34edaf9deb9d439de491ff9ddb52d89d717a869d3b975e9cee05e09c6b500d9c4dfd449c0a3ca09bea8a5f9bca85189b87d20b9b4c7f429b237b579b0e75849a8d182a9a80d3c49a7af97c9a02cdee99d4553f999e3acc99661cd8991cda3d98e639c898c8770b98a7fe43989ed4679839f57d97de4ccf97b7adba97b3be8397941ecf9790a9e0977c745d97181da9966e67f096608734964fc4fc960bbbd9
  | 8, 9 => 0xbbe6ae2bbb5f66ffbb32f41dbaa031c9ba7a062eba47a138ba322c81ba2b822dba11faf3b981579cb96ac126b9653685b940c30cb93140c9b8db3bf4b8b93da7b800f691b7f0e2c8b7acf0edb7aa7e56b750509fb749d50ab5f481dbb5e0fc76b57d0e0db535655eb523cd87b41a71fab40748eeb3ef6d88b35ff266b1f1f8aeb19e29acb1914e94b1838f47b158ad0fb14a7c74afabcd08af99e6ccaf8e44b8af359018af1d0a4eaf0a244eae9fb3e9adb8d1c0ad70b361ad48081dad1f9a1cad052152acd99b96acab5189ac584a90aba7945fab858806ab75d046ab7128a0ab2b8525aabb0592aa7319c3aa70fe3da96bd003a9536d8da906a98fa8fdcabb
  | 8, 10 => 0xd0bc3a17d0ab1f49cf7791e2cf54f589cee4c42bceca0d03ceb7c1d8ce904c00ce16f6e3ce0e84ffcd79adfbcd52d7cdcccd458fcca5cfb7cb694c08cacb121cca965058ca94fea2ca93785dc9ad816cc972257ac9123a57c90dcec6c8f91191c8bac5fac82a4e78c7fd48dcc77d5d96c76b3ee8c74aa3c2c708d5a6c6dc9e7ac68acfd0c6579413c6457565c629c73fc613a061c5ca4838c5af49adc5547d17c5164b1ec4cca2acc492f2f4c43bc065c33bcbb0c169a7a0c1522335c11b76cfc0edcc81c0a94172c088584ac060a091c016ba9bbfd6d0e9bfa320febf942fc8bebd2cbbbe620e8cbd95ab3dbd4946fdbd15572dbcc844cbbc41653bbc1d1430
  | 8, 11 => 0xe3a3bb46e3412cc1e1f09bdde1edd638e1c02f6ee183f5d5e0b0bd65e042b81de010dfbadffd34dddf5c7d15df1b03fddf0b1436defad26fdeae0fc1de7c5035de2570bcde139a83ddce86eedd93ff54dccedae9dc851221dc5b1b28dc06615adbff73e2db7c6105db747efcdb2c04c2db27b5cbdae1e332dabcacbbdab6ff36da067d68d9e2caf7d99ad6ebd982c8fbd963f390d80e38fad7fdd228d7cf11d9d7c3a15ed753c3f4d749a837d6dad02ad676da41d58f793dd544585fd5053b33d50030ebd4c65289d48d31c6d428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d277431ed271ba71d23eabb7d20f18d0d175aa0ed111535a
  | 8, 12 => 0xf13196a3f071128bf05ab396f029aa86ef7f27d4ef2e9b0feecba126eeca28f2eeb98278ee18b783ee12c54dedfb11d3edacebaceda087bded71f1d3ed070007ed03ec8becf3ebfdece124ddeccf062fecc677f9ec9f0221ec85e6b5ec663512ec01c0ebebf3dd49ebeba476ebe13684eb8687baeb7d2b56eb6b0ca8eb5881baeb1c83beeacf38b1eac36ef1eab44034eaa4dc92ea5d0618ea3d5493ea36d74ae9f6ba3be9e3dfc4e9b88a37e8f3ed30e8a9e5dbe7baf5ffe78c552be76e1fb8e7311744e72b167be7125d9fe6c3db03e6a45857e6918e0be6527f1ce5f93c5de5f2c308e5856fa9e5685c65e5563db7e4ee680be45de151e4386609e3cc9162
  | 8, 13 => 0xff89d50dff652815ff33d146ff257e59fee73185fee14d72feceb7ccfebb539efe971ab2fe96364ffddc089cfd76da79fd1304b1fcd4c3e5fc453af5fbcfa734fbadfa39fba0a51cfb3c38d9fb1f7172faa3a2ccf9dd0963f9554771f92dd199f8ec2452f8a2ddc1f8437cc5f8350b36f779aaaaf75ba0adf63e7977f542c7dcf4ed8e48f46969daf3c7c4c5f36e4cfcf303e5cdf29f8f19f24622c7f2084b3af1de1c4af198da04f179c596
  | 9, 0 => 0xfe971ab2f9554771c708d5a6c43bc065c0a94172a0e187959437159c8302b3d662a89ff74e31041e46d9577144efaef6448b5842196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8a992641838010c028810008601c4080034002204c220207183800000084080000000006000000a102a228a8098380000000000000000000e855110130700000030810010d0288129aa220260e00434022040021a03102000000000040000000008000000000500280869020000003840800002022061a5110130704288049820014440481d928a99060e0000000008000000000100144404807088081460e0000000006
  | 1 => 0x18a0310200000028404008680440e004040e204002a06490200145230810000020220200500852040018a051020010901881000030144120021406209002100710200140234810006201440e001041220900000000068004041481c004290840e00000121030028840902000c801881c0000000014004041220400000000060000000002c000701440800214022070020205103800020488240086a184080034012204
  | 2 => 0x708480002028824000102440e003241220400014011020000a03881c0000014206004140a207002908090200000018404000000420200414502040001c091048000a038824004288040e002140e2040000060084800c93208100084a10408001500220700004071020010103881c006281c408000000e1010001c09103800c1018824004081c408000080e2090010a051020000000002400050244080040406204
  | 3 => 0xa00110200144024810008280c40e005150c2040018209104800120088100084824408004040a2040010a01102001090288100048920408000181220700182071038010d340810000100c408000000e1030010a091048014032481c0006818408000080a207000288690200105008810006480c40800018122090020242903800c804881c00a6a0240e000500a20400004031038000a04882400010244080040406207
  | 4 => 0xc0710480002028810002081441200510c920400282861048010d03881e2a6499061200314c4209001920510200144434810008090840e003144020700182031020000e0088128aa220260e003240e2040010a0910380145320810000a10a40800304122040028082904800002144240060814412001040e209000008688200000100404008480440e002400e204000aa071038000e048810008288040e0031412204
  | 5 => 0x1a809102000410488100084804408000588520900102011020000004840400a010a40e000181220400228649020000602881c008281c40e004040220400020071020014943081000a40224080020441209002888090480101040810006080c40e004240e2040000403104801450408100000182202005210d20900282681020000a04881c000301c40e002348c20400282641038004043481c004281440e00314c4207
  | 6 => 0x1800510380109240810000301440800500c9204002828610380144404810002020240e005250c20900180091038000203881c008280440e00304c0209000286490200141410824008481440e005050c2040019209104800c9008824008281440800324c82070011809102000c5008810002090a412003040a2040028a041020014532081c000000c206000280e20400192071048008501881c006080440e005110d209
  | 7 => 0x20a09102000c1008824000a80c40e0005412204001826010380144344810008099040e000180e2040029268102000c1038824006480440800204062040021a071020001640481c008281c408004340620700102091020014041481c0048004408003240620900080051048008403881c002081440800415042090028a6810200040048824008a88040e002140e20900290869020000902081000a620240e00404c4207
  | 8 => 0x29880902000c0048824000401c408000480a20400290689020010c01881000608044080041406204000a8071038010100881c00860244080021012207000008608200012038810008682440800454c82070000068082000d401881c008481c40e001000e20700000090820011403881000a021a412005045020400102051020014540481c008681440e00500c52070010a0910200144044810000009a202001040e204
  | 9 => 0x288469020000030041c00a60244080053011204000a80510380048038810004280c408003040a207000800510380148014810002601440800104062090010a0110480000124430006082440e0020408204000a00710200095430810000a0244080010012207000aa071048004100881000a811a40800000801010021a861048000031440400689a0408000441020400180051048004c048810008480c40e0010006207
  | 10 => 0x212031048000042041000628244120000105107000008288200000204410000001420e000001210700000030848000042442400000042080000104109000008488200000018410008a81c40e0000002109000006488480000314410000021821200000c8107002826410480000048424000018820e000000e10400000208838000001841c000001c20e000000a1090018809103800d40188240003004408002140e207
  | 11 => 0x808838000030441c0000182212000010d1090002a0710380108008810000008221200320062090000062883800c5028824000000420e00000401070000042883800c503881c0000188212000010d10700192641048008521082400001022120050484209002024090380000040410000008220800000c8104002022090380094018824000020a212000000a10400000848838000021441000001922080000101109
  | 12 => 0x1920710380000230410006282440e0000050104001900710380105008824006201c40e003500a207001280310380114028810008281c41200454c82090000080882000d4028810006280c40e00000901040028a64104800840488240000182208001500a209001900910480109028824006290a412000008010300000068820000000840c000b102412001541220400000420838000032441c000012220800000c5109
  | 13 => 0x12a09102000000204100042882412002140a209001920910380108018810008098240e0020406209001020310380105028824002080c40e0042012204000000488200101018824000a81c41200525012070021a03104800c901881c008a81c41200000811070020a0310480000030410004081c412002040e2070008207103800d4028824008081c41200434022090012807104800c502881c008681c412001500e209
  | 14 => 0x1920110380000014410004a01c40800310022070000068882000c5008824004a01c40e00424852090018a0710480095038824008098a40e003048120900190031020000043041c000018020600424812090018801104800810288240064024408001040a2070018807104800940488100080814412002041220900102091038004104881c008290a41200314022070021a051048014840481c006481440e003240a209
  | 15 => 0x190212000008410900108011048010132481c0064004412002100e2090018a03104800c8038824006a82440800404812090021201104800c4028824000011a208004240e2090000008882000c40488240000082206002540e207
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x980c24000883008100183c1c00018341a0c0582812020401c0206000140004018080200
  | 5, 1 => 0xf074061b09854381a0506c1e040182c001a0506032190003430040b84c1c030b054280d
  | 5, 2 => 0x1f0c030422009800301f
  | 6, 0 => 0x6024660d168c8620d180bc5c2d160ac541a138a42a151409c1a16050244c19128904622
  | 6, 1 => 0x2210c842701828002f209004e291f80c7c270c8f4783b0b0e87238138dc6c091a8346815
  | 6, 2 => 0x28834a003278989c2226930324b251241a302405832471791830100b05852452089c1842
  | 6, 3 => 0x1382400192e970325b1396806590b03832582b95884000615408542514c2a27149481a15
  | 6, 4 => 0x16190260d268f882132598c1a0306888ba03210100062309804e5f0a9640019019789a3b
  | 6, 5 => 0x389c0c46f06108081337098166d361ac4e59350381c69021a02c67210642a27331844e65
  | 6, 6 => 0x3d038f24e07108707821108ee5a0c0100842211d806703a80c1874361cc0c0d001103072
  | 6, 7 => 0x421a02c0341810be0d4100006810683400390fa001c7f138342c03249f84e42149f4f87b
  | 6, 8 => 0x4689c5860020343e8c1088472390680c0c8b4508458424489d101643908320d432086c85
  | 6, 9 => 0x130b124914812c302710980d00c478104c3506028380047208600c050d44c262e898720e
  | 6, 10 => 0x4e868ca0d4e26d340c23a39320c0188d30394b96400043b89c84964a934142704a512600
  | 6, 11 => 0x138380ca5298384ea404824062651a88060c312843e0d500113e23212381e164f00c9a82
  | 6, 12 => 0x5aad166b213ac560035794d5cad0000c1aac072ad54a95427d4ea62380c0642220601c06
  | 6, 13 => 0xb0e426005eaf02c00018649c0b5d9c1740305061722917ae16e0d292784e220680c92b6
  | 6, 14 => 0x13b0c2c5e3e02d843907018c01960858060d0609c2a62139b84ec05f8e17c095c0886e42
  | 6, 15 => 0x658014aca0b0659203003201a56639c15423023194e030d14488030cb140016063113221
  | 6, 16 => 0x6a1c1a6d2073144c00688e072191c9c01ad0090bc26cf1c9dc1a412caa4c4aa6733406cc
  | 6, 17 => 0x149c14cd90ab14080d62085b003021f0a4066b8b1980e3483808276b00daa190000c720e
  | 6, 18 => 0x9860e8270b011be260b0411cdc2089cbcd00b04c889717b7916dd6e36db44d2d21408c5
  | 6, 19 => 0x680130e7732b000040aae5ca0d059a1c87c660001c0d21001c62752b882ae113819c026
  | 6, 20 => 0xb1d4c57480ce02765024324709a7c000374098b2090d194120d0c061ba030189cb803
  | 6, 21 => 0xb3bc00393e00c32ee03068060076bb0321521054d2eb1d810720400029b8425c038c27c
  | 6, 22 => 0x790a43e164cbc8425673bcc0883370182c44413c8067078928064826b41e05a2982d72ab
  | 6, 23 => 0xa94c00067b0d484ae13a7c181334000e01813ac8422205149ea5926920420e06065e839
  | 6, 24 => 0x1a828a6dc5300c584e5000c08820cbe4bc1a04b316c627c030e0247ba649003079384e39
  | 6, 25 => 0x2c324ac395eb144e5626838008206a94c490113f5f8130191c08185d034841901becb4fa
  | 6, 26 => 0x2d0f8063e0300c00ec01830262c5c00c00971103482427c3fc4c0d16bf806ea678640009
  | 6, 27 => 0x14c14000d06835e442160553edd034101c30818541b027b89c12c506b18069810c0600f8
  | 6, 28 => 0xcc38830d860244ea35583412c585c29e00684b1520533e06013082c909ff070f9da0c27
  | 6, 29 => 0x994884217a825dc18624407c4207068901e3389d0227018641c0301800f4034600c070f
  | 6, 30 => 0x26824e687019a1fa030c93a18037924c4e1523318000a8880058540011c2c214da9414c0
  | 6, 31 => 0x32d84c27079a0060b138304204621d206d60193434c5018644c590b108f31389340123e
  | 6, 32 => 0xb45c52bd134596c4a669c83204069090400360609c0d8abe131140c9480000069043209
  | 6, 33 => 0x25068b31b00149f0392421806420d285bc398d3285e036289c08198c9ac5e2f8c3745206
  | 6, 34 => 0x353763c8235b241a042f3581a9f13c1414190c33416151c884000c5d0323a03681341d1c
  | 6, 35 => 0x180c34ef1b039a8880a834b6c8383cd74b2080b02cba01c8640a90194e3e390b0011a28
  | 6, 36 => 0x13a6406290940cc4dc001d24b2401c8c8429240548003680004e139100cb22713838840e
  | 6, 37 => 0x2198e2e270a89ce2b501a8c1803119c14c0d620e0a32656831e9140680164d316264303e
  | 6, 38 => 0x4c348406308341a1e0639d3e04952083453948541a0e0000dbc5d9449c1ca60b0580688
  | 6, 39 => 0x2a89c901511028a600379642c000fc45ce42501800016698b4852b000318827133541af1
  | 6, 40 => 0x68101e4e9700e212d018241c607f8184e03381c06b2c550580698251c0a004388a5ac00
  | 6, 41 => 0x134b008785cbd588094d89a60273a2c98e133b00d003d01949c82701935b92f5d0022215
  | 6, 42 => 0x214d93c19554d5700e5b0841a4206c1e681501909ed339900c4c27790e0f292988344e1a
  | 6, 43 => 0x211e8005c9d0991c6c9c8e04c0c4f85414169c10c1c0013cddee19138d81a00240340006
  | 6, 44 => 0x722030d64682d6452002ac060201cf0070988024004e9a2bc1a04000a5ee2701a384f3b
  | 6, 45 => 0x68604d42139c80642119c02c5390d04d20ca04fe7c0e0031494031cbcdb8480b42e7a68
  | 6, 46 => 0x13c98081a049a08e1a0509c240d2718c84992701807437ab140003
  | 7, 0 => 0x791c032000cd2e8a4fa5358014901d228f46138541a5f2fc2c0945a20342c5a0c838c70b
  | 7, 1 => 0xab038327c005542a190b036a815a554c1d522f10aa2ada853e890b0ad1a9d4d87d31886c
  | 7, 2 => 0x4f54a94150b1540604b057d4d520180cbe56af576b80421062b95bad066b2baac526af0b
  | 7, 3 => 0x51d64be032910aa49f13d5c33640758e174507588060d85832a54587d84000e0709d5670
  | 7, 4 => 0x535ae9165068104f6ab48668d4ab4066ce0e070557419020342a04b35941d534c1a02a0d
  | 7, 5 => 0x6656ee027a2586df4ba356c9070b252adc0eb6890735801db0be2fb1834f80305518730a
  | 7, 6 => 0xa9086ee150cd661619b6855a019b4d540976245d6e97387dc87d710c89ea0180a84c3553
  | 7, 7 => 0x6b101910bd5d48f5301d844e152989ee1640c836a15317861565901de41d78ab8001b5c
  | 7, 8 => 0x68382d7042df6fb4662da01c0406d5e880e005887c0dbe4567d58bdd3eae19213186aa0
  | 7, 9 => 0xa35570380b780c3242455210f736b09c4f7d06098017fbf2941b620a8643377215283403
  | 7, 10 => 0x70382644bbd946f7701d601a420a8661619000668d131603434b20aa7b05480a9c0002f
  | 7, 11 => 0xb184d0e0ea6d64088a01c2e8945bf85aab7988034bf1a2d44c1d5b27e0d7e52b244eb164
  | 7, 12 => 0x2a9c2eb4a06d102d840cdc6bd58000642b612a97c1355abdcc160dbfe0d0461bf176c203
  | 7, 13 => 0x858e43200315fb008a450369d31ace187d85135540c60b656ef34b0751216592c8117827
  | 7, 14 => 0x48284f57a221c320006d86b2427b572c8421e802b74a1183a9019075209470a2c4eee19
  | 7, 15 => 0x1cd180945240e6bd712811ca4157c038e2030a89e9e290ad101a5fb1800e152b2530c6f2
  | 7, 16 => 0xb0390f450190a900eaf538842dbb9230f5ab2000be007509c437db21082a0e0a9200018
  | 7, 17 => 0xc3620b20e0017eb20e210321763075a00815b0832da27b2524900dabd5e9545a44e2c952
  | 7, 18 => 0x220581a5ec580e94d085d4c8550a3064138aa799d8a0e2a8641a0db25de9070a78641b89
  | 7, 19 => 0xaae328a0eab098c227451587d4831064082843b33015ba4066af7fb084cac0ec18b10e15
  | 7, 20 => 0x1838be15a800c01520c839110b0703b1a0dac15833570a90884034380e1615a35901c00
  | 7, 21 => 0xb41091560b485a8a0c07166b58e0cd5c4e983500c9027000542b4eb23bc8ec513802e159
  | 7, 22 => 0xb2526910ba289d1c702f902a698b01281d91c80671e1959520205f07064000da2056f958
  | 7, 23 => 0xaca7c01453a5402a2713594d1600521c32150c00c26189f6342d47b142f240d45066ee27
  | 7, 24 => 0x72e80793a416a8a271c89c09530690a92560cd803c270c836c2f421520c30b2a92a7d4a
  | 7, 25 => 0x898029842620345287ac8e6fe42ac93aa042ac8542d0b2e00c3239a710ae3530a8e0730b
  | 7, 26 => 0xb203884000d5cf04030c8698a8abfd22b85fa406408191383884490498c840e020372952
  | 7, 27 => 0xb2543015cb15d4b2ba5b1801b620cda090711a9081a0355d94a4420c8650f591780e9c74
  | 7, 28 => 0x2fd541c150cdf294422fd301b52cb0f8098c119a589954f00c4e0d070648404a95d6c945
  | 7, 29 => 0xb2057300e14e1890420c8570d7516d2c1d4abfd145945bce084f7c2c838be060c8e72e16
  | 7, 30 => 0xbadd4840db200e9456050548c0e070001c0e5b51433992100c125ea463484000c8028958
  | 7, 31 => 0x340613e48019d1c8350700e1762cd0329f580003aaf530ad22c63e2c90a161904d641c4a
  | 7, 32 => 0x85834060e210341c270ac2e8d0ba2d128950a4098061306bca900eb766e8c0307530bf90
  | 7, 33 => 0xa2d3c5803136701a27b15fc1b4806e0c2a0e6b1581b4607000060e068640959138344e42
  | 7, 34 => 0xbe90a8a150700c4f45a9054017e2c8033a0dce0641819056401d530adf80018b230c8559
  | 7, 35 => 0x68344e27a489e9003ac80ee39f1c834159eb8869560e4500cb3330cdb2c80e01e00008a
  | 7, 36 => 0xa3033400d0c8343215ce0391d06a328031452f8301c27bcd604c5929da42b443c1082c35
  | 7, 37 => 0x2e89ec80d528984f450cc1ce81943832977fa506617572fc2c73440c0699d34006840604
  | 7, 38 => 0xabdb4c16201836ae5a0686401530c8556aa30651afe0da90bc4e2706866a0192153f4403
  | 7, 39 => 0x2100c2659abd682c0d295401d0b5310ab1596800cc40d0a810bf6404d180600018884e55
  | 7, 40 => 0x659084150c854c04406866fe420cd4c0848a854ad35c0ce929c4213e8cbe130c8244e0c
  | 7, 41 => 0xc9b34a0eae1081b4d06d902b5a13d956d7da642c1c0316012ff5eab6001a42858f8069e
  | 7, 42 => 0xa85570150c8244e27bf9ec077f630380004c9e3c1a0e0c8a5716fbadc28d4ab22292f13
  | 7, 43 => 0xd394c1d46858d433a6a4064840ea5000e14c0189ea0b27905858152fe082a0004864065e
  | 7, 44 => 0xa91228d6e275802a296b03616422410a9da82fdc01b0b0555c1d5225dfc1d7fac2e88404
  | 7, 45 => 0x89d22ae0e5d03a916a0ad3e160030eb02d58d5da2fb47ba5c40619baeaaf8ba8bea42b14
  | 7, 46 => 0xa85881a39a244c1d8f0ae001a27ba9c008891612832a9a283a2146a75c42d94a35282b57
  | 7, 47 => 0x66034ac8a300f88416a809e276dc9834a4e1531583200a85d69c000603aae271109e8d0b
  | 7, 48 => 0x178c01819ac83454153bd8026422f83812341f1c41dad1f120330bac58432040c8bc0964
  | 7, 49 => 0xa89c09aa0703406792fdf485440683a9145385fc07751f5bef9460717e9cd001a081c00
  | 7, 50 => 0x50588bd4ca500e90190a864320e000582aecbfd17287013d781c27380a48404c0064085f
  | 7, 51 => 0xad97d0f551c90a4c0a0a8575c26acde4322cb252aa5451e09c2a0e0cd181d4a138641c00
  | 7, 52 => 0x75106c190aa1e8c19018113ac52fd20076d0c9a13016118554b6a7c09aaa032128c0019
  | 7, 53 => 0x1856ae4db200c320d01ebc843eb2315405a0ae4c1815211154d450c8001c1613d6ef227
  | 7, 54 => 0x1de6ff48aa838180e0ad104e230c90a776aa98342b440c83af219b40e760704fe4eb242
  | 7, 55 => 0x14b190eba7955eb20daadc0c54fb8c2c840e0cd416c41c18369e0ea956c907db0866fb7e
  | 7, 56 => 0x559287c15a3586a05f13908bf480c8b084262f834335c0cd5efc4225d204e23240d48270
  | 7, 57 => 0x51865ac190c533628779036c80e215fd642d0057294700c90a934a1350290900700d8b75
  | 7, 58 => 0x7203adb75ac05a876013ecc1a0dbab74320d858557400a295b1a27ba010014a2fd3b650b
  | 7, 59 => 0xa28fa21acaad2eaf6ca5000060d4389f07770c8001cca060640000210388427b84393d64
  | 7, 60 => 0xdbd5ec819db1989027056d4d0190b1beaf49bf834185fb9d58060022054120e2f967695b
  | 7, 61 => 0xb08382b44c3036b2422fdc2b35506d16a403a2108345fdc17eaf0d0aa298a7c31836aa0e
  | 7, 62 => 0x689c0027ac8c4bf45ab578834a0a8299f33bf86616001f5feca0d0ca381a55a500d3d52
  | 7, 63 => 0xde17ea165bf5202c0dadc2e8c0ddd98ec5501786446040cee885b9bfd928a15ac8642b93
  | 7, 64 => 0xaa8a6a60eb144c1b50ac90ab0482a83afe0385e4c8e04b751b7d45025871a35ded86de42
  | 7, 65 => 0x2c94f7e42a86b08419b683aae1606d6ab6c46e8544e70a942c5f55a3138854a245142d0b
  | 7, 66 => 0x10d90320db1030b3591380c328a0a8568c1943a6b21610480ef816af5904e760c90b8027
  | 7, 67 => 0xbe89f006207708b4162109e16560b5fd8b4a0a97c1c425c10b83ac06a9aaf4813d494b75
  | 7, 68 => 0xa68382a5fbf010322701dbac35721556fc48ba8250f80a517c08150ac2eb159138383370
  | 7, 69 => 0x461202c04bfd669c4f5b17e9470858554a192900c2a4f0003a8a190c8668948a808b865f
  | 7, 70 => 0x4109c1a0e00512937d85f110f494554a1e041389afb8f25208300e3816326150a8648427
  | 7, 71 => 0x6aeb8f48a500e2745a4b1aa70b06d438c9fa510a1750e28005f64025c6fe42ac056d05f
  | 7, 72 => 0xa615aae2701c2c1d480c8393e27075fea0c5c6d839027a42eae65e005cc1b0bd6034bb0b
  | 7, 73 => 0xa400e91940718c260d0a967976ce5239f05f0d09e16c2a2b144e60e4835fe5f0cd5d2600
  | 7, 74 => 0xc3349062ad0e030cd4832045c5141a27075908555b1d184e191cc442a18b25088419
  | 7, 75 => 0x85f380660048387c0d2410aae16365189d48a25203219e683b075a01f30c409a209c8513
  | 7, 76 => 0x68e6e619e7d62c42713d404e0dab92c32272fd600003a809d4027aadfe940e0b5c00757
  | 7, 77 => 0x1617c4e0d5286484dc2105617d101c3c322dabc2e8ca007f41141906d172003abc842a19
  | 7, 78 => 0x222e2b0560cda290482103752033874c06262154c13570185ba40d14d931f64aa8541a48
  | 7, 79 => 0xba904ab593a56eb8a3149742c031355c4e26b25f2904201d18a427a2e4efe19bf8582bd4
  | 7, 80 => 0x5832150cd1a8cacb211ebd48a45fe1753c6d3c06190c83a88030b03ab00385908be03
  | 7, 81 => 0x62864322c3403b280438154000e0c80ee20e38056955b2c8540964a2dd40194b2582a157
  | 7, 82 => 0xcdc401460caf89e195d026b3452f5142a15b857884150b3c00619adddc33450a9081a0d
  | 7, 83 => 0x5b03ac80e2120c1c04ae0569c16a20e7aadd0c908074c13525e42701d4c0803aad140747
  | 7, 84 => 0xb280eaf5762834b40db094c322601df40615a4d5c2c4206036c80d075498d93068342c87
  | 7, 85 => 0xa280e900d0a80c6a1901d640145b08344e4206a3ea419c117ef85f07315e4420055c5358
  | 7, 86 => 0x1f5d406440700ccac80603433652fd629c00c68345e556b0541a593e174be0aaaac0bf7d
  | 7, 87 => 0xc3038be41661643353b9d4e201906d5401570b21c840cac1082d6d0180c84606204cde00
  | 7, 88 => 0xb0d383203a25843200ac284335b0c8000823018575944a553a8950b2540a558ab90ac956
  | 7, 89 => 0xb9d4c8557aa83ac8f5a403ab20d0c8642b53070648e6e13b3427482103aa000a69b2b77f
  | 7, 90 => 0xb0f5d301526f5ab34f075a02404135f598030703b78ba0185694092fd88420e138581c15
  | 7, 91 => 0xa25cea0562f8f85e1522000004201d12f9d8068641d7fa5038660eac80e8c042d5428d63
  | 7, 92 => 0xa97efe39a500c1c5fa21089016acaeab042b98641a00a26093e41688342b745d03ade55
  | 7, 93 => 0x2b510840013df472c4e951999594ad169179b260306870c0a4b56c2ff66e22c018984e0e
  | 7, 94 => 0xb2520b219baf701d77049d01c0e06a8caa390b164015700038188ea9dcef25feddffb570
  | 7, 95 => 0xa8056b563020d4ac42898f82b4ca3776ab8f071085eab413754c190180c1a0eacd1013b8
  | 7, 96 => 0x75287d70a20584e1a2f90aa63e0652a500d1f5669016a2812bd502f8668cba2f934075b
  | 7, 97 => 0x1397ed8270b77a94d01617c1c190698aff6413866ea150c838080d0b066c800068569087
  | 7, 98 => 0x503853596309c4f5e5b054584200164a619a8516d5562110885450252cf80e2452aab05
  | 7, 99 => 0x13d401d4d74d1a8d480183aea0301d8c3345c6be01d570183833640254c9400380344f61
  | 7, 100 => 0xb489c06d6a20602b5e1383a07e1a249b1f4a02781700e0c9a3be272f90a88155bcae9155
  | 7, 101 => 0x709eae0eab835642252a08855ca2642c21913e0ab36001d141a0db21088579048381c0e
  | 7, 102 => 0x55836262701dbcbe21f198c84230c8381b100b00c2d62ad0018a03f152a997cb28f8e616
  | 7, 103 => 0x742c2a0eca6028e0e0c8d4019c068e4004441558846c07184120d0c356920ef200e1e19
  | 7, 104 => 0x189806f10c9c000394fc4c2a0da803833460cd1006f8f2dc48419b4c2c2d5729ae80661
  | 7, 105 => 0xb9854841abcd2bce423a3cee842000b48555be5900750a2df90e19f35628819a45542d77
  | 7, 106 => 0x37d6030c97c1a70e405699520c81b060dbe0b3d45f0afa45f57027a0335913934e215
  | 7, 107 => 0x6832ae27240e41b61c1d602c52bfb8104261f154c556075cf05580cadaae22a28321639
  | 7, 108 => 0xac056aef90721c075721037260d1c80eb20e1380c078307108725fa28544c550c8343227
  | 7, 109 => 0xa28a6b2c5006081d80b77b41d500ad142b46ae7b0be2cbfe02881385d916c2c5c836c800
  | 7, 110 => 0x45538080da200eb30b4381216420a80d150b2f3f1f1582f97eb08001f3aab65a90113041
  | 7, 111 => 0xa45561619138642aa5b98be90420a8653f6d62062d17f0c83807500cd651403b11342d48
  | 7, 112 => 0x6e856ea000a89c337f258389159a51281c41f791eea70385845e00c1036da0da355fdd53
  | 7, 113 => 0x80036b20eac898d15aad088320eb56081d46a503aa50ba9000916d072f6aea9210103363
  | 7, 114 => 0x205a900eac51ad01a018037ca5301082d6106964850b4c5401d63130a4685f1f0003203
  | 7, 115 => 0x29ddc1c42e910d3f0bb9865bb5962908470b07528074e2458c0745a35d42d57b100c3369
  | 8, 0 => 0xb197c8442069080642ac8548573a57c2c145068541a0e0adb432190190806870ce4c3215
  | 8, 1 => 0x6de41b5006854337fa65948442a2d101b48215583359858544f5a45582c20d0c83a8946
  | 8, 2 => 0x2103afb75068382a4206e342b4a2151aae0eb48640777d65f08427b690aa5641490ae00d
  | 8, 3 => 0xb45e4857d0a80c1b490ad5c33f0a210a920ea38128d83a9d72fc0ebbd6eab8007056c96d
  | 8, 4 => 0x2fd6c3357bfd3ab2030a80e8c42ab8541a420ca2ac2040c8641b5e01866c55ac68648548
  | 8, 5 => 0x20391583438341a150a856c00d075d406190ad1afe422110b59820c8642b64077c42a0d
  | 8, 6 => 0xac837040db2d16e35e0c90ab4420ad1c84151380c854f215701c2613908840d0a8382a0d
  | 8, 7 => 0x210542a030a836954e0c8641a0e0a836900eb6c2eb015b99081b63068382df10ad80845f
  | 8, 8 => 0x1dcc337e450341c19f88bc841906d102b77215a48442a61081c4206d16b20da95c01c15
  | 8, 9 => 0x455f01b68215f88400210341b7d0758aae42c18341c150742ea642b083a9e87bc802ff48
  | 8, 10 => 0x190aae15a854884420c8580842a35581a0e07054335e2103a89482117e160e070641a15
  | 8, 11 => 0xc054c1a150ad30000ca2d78017fad0643219be00c1a0c0ad26e347210348569be90ac815
  | 8, 12 => 0x2103a2750b07c2d0420a80eb975bc85a26420cdc68c428590aca42a2838000ed67c4bf73
  | 8, 13 => 0x755c4f640c9081d93438540771210641c0306d3b0442a7908095801d4cbf7e0689c2a15
  | 8, 14 => 0xab522c40485d642b7f0c9088544a297e915ca48569f47b18344d6007054840301d648442
  | 8, 15 => 0xa25941a15ba9081a5fa905485460703758030adfc320d450029403210541c1521066c642
  | 8, 16 => 0xb803aa155bb80f0042b6d929c0e215f41b8d06066ac190a80c335706da6e17c0aa1c8415
  | 8, 17 => 0xb10541b4c075168948148370019215a084044560fe015be0643242075283393a9e081b5b
  | 8, 18 => 0x75fec8190cd128c0dabdcc320e0adf6996306836260db242c1c15f80548559b8d16f242
  | 8, 19 => 0xb40641d710690884420680c1c0dbbe4eae0d01836c00e0b0541d4606dc0841506df82a0d
  | 8, 20 => 0x717e16150a83adb7f020644e420690ab957b28541a150ada706192100e9e2f0a80e160d
  | 8, 21 => 0xa86345f6db9d3c2a15ba83aad46a303b594406836ca5fac5fe95590700e9df189d241b47
  | 8, 22 => 0x21517001906908322f0700f000db15f2c2030c8382b792156f2642a4555140d01d92b344
  | 8, 23 => 0x1836a00e2f83408420cfc29042ae036ac0e0a83af215070382a19a206704150717eb144
  | 8, 24 => 0x6001a15b890afe42001083215ac83a8b6d06d62937ca3838844206d58840d210382a15
  | 8, 25 => 0xf80341a4206d66fa19add541b7fab83abc16ad03aaf640a8541c030c8643216d610b1b63
  | 8, 26 => 0x685433f10c8542b822f8381c150a908842714ddc84420744e890bb8533e21506d142a5f
  | 8, 27 => 0x5faca1521066af4f21036c383
  | 9, 0 => 0x342a0d210542a4221054840d0a908840d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 7 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 8 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 9 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 10 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 11 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 12 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 13 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 69 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 69 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 586 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 586 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1425 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 1424 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1425 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))) (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))))) (range_split (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 (range_split z7_1168 z7_1184)) (range_split z7_1200 (range_split z7_1216 z7_1232)))) (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split z7_1392 (range_split z7_1408 z7_1424)))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 445 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 445 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18446744060822595584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_111896__k12_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_111896__k12_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282366920932418557575368785640030208 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem upper : HasCircuitSize 7 target 12 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340282366683216083670369789380229376000 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18446744060822595584 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 10) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_111896__k12_aux.BaseMask_aux.target 10 at h
  have hk := PEqualNP.Outside.V_meta_111896__k12_aux.BaseMask_aux.lower 10 h
  omega
theorem lower (h : HasCircuitSize 7 target 11) : False := by
  have h0 := PermInputs.relabel_size order target 11 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 10
    ⟨fun i => (40 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (11 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_111896__k12_aux
theorem PEqualNP.Outside.V_meta_111896__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932418557575368785640030208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920932418557575368785640030208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_111896__k12_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_111896__k12_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
