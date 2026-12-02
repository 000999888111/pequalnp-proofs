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

namespace PEqualNP.Outside.V_meta_128751__k11_aux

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

end PEqualNP.Outside.V_meta_128751__k11_aux

namespace PEqualNP.Outside.V_meta_128751__k11_aux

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

end PEqualNP.Outside.V_meta_128751__k11_aux

namespace PEqualNP.Outside.V_meta_128751__k11_aux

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

end PEqualNP.Outside.V_meta_128751__k11_aux

namespace PEqualNP.Outside.V_meta_128751__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_128751__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_128751__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_128751__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_128751__k11_aux.BaseMask_aux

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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xfff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0fff000f0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x77cc008877cc008877cc008877cc008877cc008877cc008877cc008877cc0088
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5ff000f05ff000f05ff000f05ff000f05ff000f05ff000f05ff000f05ff000f0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfffc00f0fffc00f0fffc00f0fffc00f0fffc00f0fffc00f0fffc00f0fffc00f0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x57fc00f857fc00f857fc00f857fc00f857fc00f857fc00f857fc00f857fc00f8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 4), (12, 4), (8, 24), (12, 28), (16, 20), (16, 24)]
def r1sG : List Nat := [0, 12, 8, 12, 16, 16]
def r2sG : List Nat := [4, 4, 24, 28, 20, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [13245880730628]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (2, 3), (2, 18), (11, 3), (8, 24), (9, 25), (10, 26), (16, 18), (16, 24), (17, 19), (17, 25), (27, 19), (27, 25), (27, 26)]
def r1sG : List Nat := [1, 2, 2, 11, 8, 9, 10, 16, 16, 17, 17, 27, 27, 27]
def r2sG : List Nat := [3, 3, 18, 3, 24, 25, 26, 18, 24, 19, 25, 19, 25, 26]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 35
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5cc28788
  | 4, 0 => 0xfe59022bfdb06b34f72357e0f68cf4d7f27bfa63eea815b4da243d1ed908d78dd8d7dd0cd8b08dced5474334cb9141e8c8c35970c4171feec1bc9e2ac0b3abc79d277db19ad1e5af989f25a88debeb8486753f206a5fbd6e61f1a7515d2c8f4b5854dc5a53f91fdd49f520c839a061353734731c2543baa621e5304121b3afde1b9f7aa40d9cccbc06d8a0f2
  | 5, 0 => 0xfe59022be0c836d4dfc18511de06fcd5c60a764cc0b3abc79dfa85c59d824dfa9d277db17ce430df7ca810b76a603d986a5fbd6e5ca6efbe551e2d114dec476039a06135256ff9442543baa61a9db4f60650cdc405d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa080a08c0c0c0ca0a0a0a00f000f0000f0ff0c0000f000f008080808
  | 0, 1 => 0xf0a0f0aa000a0050505053030303f0f0f00f000000a0a0808f0f0000
  | 0, 2 => 0xc0c08087070707f0f0c0cc0c0000b0b0b0bf0c0f0cc000c00e0e0e0e
  | 0, 3 => 0x4040404f000c00f0f0808f000a00f0f0a0aa0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x418044405ac4418a444068040980344066c444a254406004098a3443cce4404cd44040c45a8c54404c94404c74314834
  | 4, 0, 1 => 0x404dd4419a44470c54d84c54448204104c54468c54c84d84415844406e54404d64099a34404c04404c54095834a86854
  | 4, 0, 2 => 0x404ac4d84c04404d34
  | 5, 0, 0 => 0x404c562d501315408098a88098b85404c522a0262b54083148880a8c55448262aa026895401314688784c55020266a2d01315501315ca8098a05
  | 5, 0, 1 => 0x8095899404c55404c51aa026a15501818aa0404c04
  | 6, 0, 0 => 0x404c54
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0a384ef8a478701ff800e1e3808
  | 0, 1 => 0xf9e782807587b1ffe3800f823f80
  | 0, 2 => 0xe0207f7ff3b800fee787ee123e6f
  | 0, 3 => 0x11b848fe23828fea7e00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x78aeacf78aca8f002fff4d5c0a0b
  | 0, 1 => 0xfded4208751530ffd357078afff4
  | 0, 2 => 0xab3f5f4fffeac47ceffff8103eef
  | 0, 3 => 0x8313570ffff570fffde20
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (12, 4), (13, 5), (8, 24), (9, 25), (12, 28), (16, 20), (16, 24), (17, 21), (17, 25), (29, 21), (29, 25), (29, 28)]
def r1sG : List Nat := [0, 1, 12, 13, 8, 9, 12, 16, 16, 17, 17, 29, 29, 29]
def r2sG : List Nat := [4, 5, 4, 5, 24, 25, 28, 20, 24, 21, 25, 21, 25, 28]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3575fd28249aa5d2c07a431
  | 4, 0 => 0xfeb33991fb4375fcf247dfc6f14439d2ecbbbbbeec73bb34e986bec9e8a74740e20582c4de9ba60edc9a0b92cf82c5d1b92fedd6b90d8ca9b850764db47ed7fdb293a696af3b1c26ade290bdaa5271b9a9981060a89ed4e6a4e6fa87a28c6df79fa33eb08a321c1e82d36d7a803cf6fd655230a262cb867d5e3cd1d1592c997757a08a9151258c104ea4f45b4a8944d047863ffe418dae9a39ba17a0378d27972d9855e72689c0c61fed79860b029ccb04c5217501dfbd3c019a55a4
  | 5, 0 => 0xe14b216bdc9a0b92d7564fbba05e836f9d29867a95e373678ff03746872b0d7a865805667f3a6b597940bfa574bc40266b7d44eb68219fae64e0fdab5e3cd1d157a08a914ea4f45b43d60cad29faf0d10a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888880003300c0c0c0c2020333300cc00cf3330000cc00cc020302030
  | 0, 1 => 0x8080808111111110c0c0c0e22233330000cccc0333333cc0000022220000
  | 0, 2 => 0x880000033003000cc8800010101010cccc00cd111000088cc88ce2002200
  | 0, 3 => 0x440044033333300ccccc0c30300000c000c0033300000ccc0ccc23232323
  | 0, 4 => 0x32323232cccc888b3223322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x114430800cc20403
  | 4, 0, 0 => 0x8115240451cb404915040811cd404540b4085443408140d408114c40853c3408538340491cd404734b404530b40451ca404914840451c64
  | 4, 0, 1 => 0x2451c340453cb404914e41470cb408160d40813cd404538b40873434049157408138d409614745411474085203408115444c114740491474
  | 4, 0, 2 => 0x8115f404520b408120d40811514789147474170742456c740996c74081158468114740851c34085403404914f44c51c3409904f4
  | 5, 0, 0 => 0x990451d420621475081147354008114748420451d4008115047420451d4204914750811470d420451cb50012451d000451cb40020473502045707500204521028011475
  | 5, 0, 1 => 0x8114f40021470d0008114e47820451d420456c75
  | 6, 0, 0 => 0x811474
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8a807ce13387f1e0ff80e1f3808
  | 0, 1 => 0xe0201d51ecfe7f01fc7ffe003e00
  | 0, 2 => 0xe00384cf800044fe0c180feaf828
  | 0, 3 => 0x153ffcff33800e133800e1f3fbb
  | 0, 4 => 0x3e6efeabe7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x78a8000ab3ca0f2a3fff0d5c0a8f
  | 0, 1 => 0x282a1d554c1e2f003ca8fd5c1e20
  | 0, 2 => 0x5083570fdc20c5fffe1d07abd420
  | 0, 3 => 0x8543ff0fffeac08103ff0fffdf3a
  | 0, 4 => 0x3eefffebf7a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfde970b7f0d483ace14b216bd7564fbbcaa7a18cb71e77d9b25d3a2c9a44d010865805667940bfa57184a9af652761e9618f5570593118514ae13dab2d78590c29faf0d1159ce3aa
  | 5, 0 => 0xdf04d5e29655067c8c6034cc2e4aa4b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 16, 18)] (by decide +kernel) (by decide +kernel) low_28

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (2, 18), (11, 3), (12, 4), (13, 5), (14, 6), (15, 7), (8, 24), (9, 25), (10, 26), (12, 28), (14, 30), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 25), (27, 19), (29, 21), (31, 23), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 2, 11, 12, 13, 14, 15, 8, 9, 10, 12, 14, 16, 16, 16, 17, 17, 17, 27, 29, 31, 27, 29, 27, 29, 31]
def r2sG : List Nat := [4, 3, 5, 3, 6, 18, 3, 4, 5, 6, 7, 24, 25, 26, 28, 30, 18, 20, 24, 19, 21, 25, 19, 21, 23, 25, 25, 26, 28, 30]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [34218524804100]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 4
  | 4 => 183
  | 5 => 1300
  | 6 => 1807
  | 7 => 414
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf3c16be4bf3b61c9b3724a610e50159d
  | 4, 0 => 0x56fd6745554f675a553bcf8252ec15725162cdba505576824fd317674fbcf3cd4e395d764d855db14bc788af4a321a5a48e8415348c19e9d457dc4d244ce777b43ea741d42d0a234428fbbad41d23c4441a0500840baa813406a88ea3fd7e2943e90df8b3d95fe923cb840033bd73dbd382e97ba364de37235c524863564181734355667336f386432057eef2dc1c1322afe15e129e8f65e27e3cc7c247defae2190f03a1c77b5a01a1a7abe16ccc5291584354d1506a4dd146237381303c67d1242fcfe112da3151122c93c102242ee0e5a292c0be47ecf0960997009119089088c73f8080a0a08076a9a4e06b49e690661892904b1e2590478f36f043b2ad0
  | 4, 1 => 0xa41c272ca3ec4291a3b404c9a3788343a33ec58fa2863185a0bf7cf0a0a243caa04c9b779ffc588f9f02294b9e1965599dde98799cc731b39b0f0f4f9a38de5e9950905f95f86e4b94ee1cba947f2c4c9393644a92c368a0901595de8f9711e68f3843eb8bf9db388bc3b5a988af7ff1888e61ba8776a976840cc7ef83beef978315fafa81ffbd39813aabc480b972b780765ad18038b1627f08be2e7ba7ea467a16e96879bb05537863c25f77a748f1772ef66275c8fa147264f2b870f6da2d6c897c2569880a4068bb608267f5427f6689053465c6e9d265abb0b864360f8163b53f6161ef28f45f841ffc5b9231305b1107cb5903f9c957b5aaca5701ab05
  | 4, 2 => 0xfedfaf66fe0b01a0fd35b4d9fd1063f1fc81b514f6e77bc0f4bf485af3bd68e2f33a0dbff1504414f1360a9eeed606b6edf92f12ebeff827e65e6d51e5f64e44e4a14e14e3adade8e2620dc5e107594edfdda548dd7708a4dd243c31dc688cd8da6090e0d964ca10d4deb85dd383ffedd29d423ad264a294d21d87ebd02aca8cd01eaaf6d00c8ecdcad383dfc8c14417c82fe9f2c4264c16c3be4e06c2b00334bd13a7ecbb90a99cba4ffc9bba050840b97324f7b96e8d65b39b2aabb2efcb3cac548b44abba8a58a8f73e0fa81d4f9da8010fe2a55cd42da5445aff
  | 5, 0 => 0xd24b9650d1e60bd0cc5b3ad0c3949180c365eb10c2c30240c23cb570bfa56ac0ba51b510b4ef3390a76b3c30a4c0ed90a3507ea0a02a5a509f7107e09d5ba3409cf936109c7d8c50969d2190964c2780927e71a08beeedb080a0a0807b46844075f75ba06fd5fe00654025306361385061d46d5061c828d0575abf205694688054395b605043e8204bfb48a04a3f55804571b0203dff22303c76ef6039b75a5038ee03e037a4b930359846e0351988f033b48af03225b980255ed2c025404860208c12901ef78a801cd519d01c11a8a01bc6dcd01a81e1a019afb7d01616e04012aba0d012878f100ea772800d6aac400d0122800c18c4c004eeded0001052c
  | 5, 1 => 0x1708ca3b16d0831216cf477416befe5e16b6fca01687e1941683eee816512d141635d70416127399160f421515f62aea15d9d3f315bd11d21592b94a14f8d13714a22a651475e0ca144a4b0c144924ce1436133013f8ba5a13f3514f13eadcaf13adf67a13ad80e71393dc5512cc641b1278d2a5125f697111eb79c911e920e611d49edc11a051f5116cd01c1164209f116372fd115068d21132e2df11140a0e1113a30111031c0010a7914010350746102d5028102615240f63135e0f607bf80f27ce780f0f3d380ef46d2c0edaf4dc0ed2d0010ec84b370eac3e2f0ea2469c0e8bd3a40e5f608f0e224eff0e14aac50ddf0daf0dd368560d8651310d6222be
  | 5, 2 => 0x2257a0c62251bee121c9885d21c1343821bab696218832a3216f29752154a44c214b354f21289702211ede76211a21692119fdf020f794a420ec3a03202ae5ed201f18971f846af71f3adfc51e996f3c1e6452a81e515afb1df9b2db1ddc60011d9e8ce81d7377e91d1ad80f1d08be131c8854931c77b5a01c6f91051c2044d01bccbe621bc5a7da1b8dafaa1b8521741b715bc21b595a311b08513e1a7521cd1a1fd7d419cf4b14193ff249192aa748190dec05190788a318e9462e18e6bd6218c81c7118a9585b18a6c868189e6d1b18716efd1837655d1808b74c180820f817d856f817d007f617bc7c881785fdf41753195f17371abf172b1b941717da86
  | 5, 3 => 0x2f836f042f5caaa62f4071892e889b642e3627db2df1af672db9676b2da2906d2d6bc62a2d655bc22d1dfd832cd467172cb94fad2c777ff42bfa79942bba40c82b7be5e52b603b652b4eb6922b3d818c2b2c57a22ab563692a8eeb532a87689729f2270c29e0a4ac29c02239296e1990296b7fa328c08867285aadbe2856501b27c017da2797486c277fb2b62762896b275ce42726b5479226a857dd2654be4f2645edd1260ea05825f8324425f1a8ef25ef624b25e005d02570493a255c654324e460aa24cc34c12455d3492451832a244e9dae244b658624236c58232430f9231d8dd223158a7e230f3d5122df830e22b7a5d122b70e46229fae7522752347
  | 5, 4 => 0x3b74ecfd3b18e0c53b12a7533ab354803a8e0deb3a8658bf3a753cdc3a4844483a3b7f2839b6fabb39791ff139331ebb391f30df384c8cfe381c6c6937d7a2aa37c61c9737bbec963752b625370dcaac36a9105435fc237035479667352deccf34ced1ce34a4a0b23494c2f9349213dc347dd2ac3477745d34689cce343a82f434192a3e33ecb4c733a4c78433485427333462153330b5d432c232433284041b327feb523277e5d93216112f31e9092331c363f6317c0cbe316e60713169a6ac31615da5314a41dc3148918331321a91313123f3312aba4430a553cc309d7a6b307e91613070b6c43059554930581947304326912ff431502f995ffb2f8584ba
  | 5, 5 => 0x4ba0a1944b88cda54b82c7964af6e6ac4a84f7d64a71afb14a2c7b124a25def649e8234d49a0739f499c448a497ffe88496549c8496048f04925923248c53d7d482db17a482b9f5a475c97d74722ac3f46c07aba46a19e7746838a2c462d48f645f0ca8e45df01234589261b4566479544ebc63444bb116144b26e3044a97db944969d4e44535bfe4447b6a54446e1e6437a94c14358da1c4344a080431ef37242e7369b420c5b4c4201637841ea1f6d41811dba416a812e4037ce663f6c90783f560ce93f4a22b03ee297bb3eac2cff3e9450533e44a2c83e2d4ed33dc18f783d979aa43d5087ed3d3663583cb8897a3c798fb53c3a17b23bf1a36e3bcebb45
  | 5, 6 => 0x57e43e7a5794e26557932cc55760a6905753a4195748709756f0d55956e914d156c8d16d56af85df5691039656787d3756473e535633d049560ad31955d13f6a55c5cfa354daf05554c5a94a549f29ed5497fa9b548b7b29545a21e8540d26ac5408ee535384632d5312f68952fdbb1152f7486d5279406b5269520652626a1c5241c50a51df8e9051c0c86e51befa83518ec82e5165f71951650580514d7c045149633b5127bdfa50d572f750a5144a505f85984fa7669a4f651e9e4f53af014ee139414e7c6f474d8f02024d799e8c4d6f50494d6cc77d4d5e99354d33388b4d2477364d1bef3d4d030b484cfc108e4cddaee94c90cc8e4c8d555a4c86c1e8
  | 5, 7 => 0x65ce9b9e65c6e9d265bca5e165b72e0e6591d552656a323e65671a19654a13396531747864f6c0df64f6b13064ee854c64abf0c163d329e163b77bff6384703462ffd8f462eafcc462d93a2562a54bbe623af1c061e5e85661d03d786166f457613af93760fd8a0f60f6b0a460ed763860cc5d9f6037ba8d6029414f5fe8f0595fc38ba75fafe6cc5fa954035fa45de15f841ffc5f4cf7385ef0ca405ee128d05e656ddb5ddb475d5d4762405d0e5a0e5cdc5a365c5e30a95c40683b5c34c9a05bdfb6c45b6760725ac2083d5a32c5ba5a3250025a21619e5a10f95359e9038759e26f5e59a049c8592b5c95590138e758dbdd645881b659580ab8e457e8a8c8
  | 5, 8 => 0x75611ce674fa679c74f879b974f517be74e8bb4b74bf6d71748de9f6746f6af173fa474073f8f315737455167368a1d672612f1d725d544f7236d334722928e172228713721dca06714f3d657136f291711f100f71179f3f70ea0848701d5d316fc927016fb7990e6f937f2e6f7eee606efaab236edf986c6ea603c86e7347406e3a6ae66dfadde86dcc18906dca4a0c6d8218fb6cdceb0d6ca276846bf3d0826b78ca6a6b6c81886b34fb566aff016e6a943b576a4a9f1c6a20dc14694bb8906933e934692c34206903dcc768e505e06836e2ba6828421267f5427f67d2f01167be902b675a18bc674312b06709486666dfdbfe668425db660e6b0d65d46837
  | 5, 9 => 0x8109cb2680da54c480a2d5e28070fc6a8026abaf801092d9800ed7c07fb790857f4c6f1c7f302d437ed3f2167eaf2d6c7ea37bec7e8c38287e46391f7e33957a7dfa9cf17de077d77d9e8cd87d5b26ea7d51e3697d10f6647d0c09887c920cf17c7656dd7c62d8f97c5ccf197c534f727c4429057c2ab3557bb44f857bab92177b26bc7f7b23a28b7b206d8e7ae43b8b7abb30357aaa67817a8b0dec7a57636f7a0a21617a010c4979f1e29179bc5e5179640ce3795ec75e79548196794fcb1a793a55e57928b66f78d9661978cdc0c078c91c827899244a7891e9b07834679c7733a18277025acb766e1d40763c43c87625adee761ec3d875cad35e75627a32
  | 5, 10 => 0x8d5d63208d5404928d4cab148d23d42e8ca568e18c6981df8c4efcb68c1479d38c0137c38bce7ab28ba5719b8b8622bc8b1d705c8afe87528aba227b8a8174fb8a36c75889fd224f89f82f5089e02a28894e4f2f88f2f63188d8348e88c0f0ca88becae888bbc9418832c437882367e68811734987c4547187aa80ba8791c27c877d71da875e6c70871ef88c8714730c8621afb7861acf548589869a8515425e8502432484e5e56784a0fc3e845b4d3b8459218283f8cbce8398c58583835ee883631977833ef0f5833ac30f8302796282ecb1c08298f4bd827fb55b81ffa8a781d4e1dc81a12308818239fe817e47528145c14b813fe327813c596b813992ac
  | 5, 11 => 0x9bfdda639bdb68689bc3e3ff9b7958649b59a9e99b4040e59b2c50e29b0363f59acf63169a5327d099b28c4699582c9398f1019398c498b998bc199c98680049975b94c296ec444996e7562d96c320a59637d9f695f86e4b95d1542095cd250b95bdd301956cc340955896d4953eb8f69524140d951de2d694d3d8d49448491d942ce7f2940d1d8a93fcf7f793d55bfb93c3df8593bef62e93abba66938d660b93618f09934848c692a917ef92a3b71991bf6dc791bf2e44914f16b99120a26890f2a0ca90c6725690baf30d90995f2d9056685990490ecc900702048fee56508fc68d2b8eba78e58e9cf4b08e984e8c8e7f07338e5cf7178e2f2b748da52afc
  | 5, 12 => 0xa6eec87ca6d377f0a691ab80a68cb6eda68b6779a65af893a6561068a629152aa627e459a6272335a615d5bea608c396a5f89ca1a5e5ef04a5c0e79aa5b49586a55dca85a556e2c5a53aaedca484c52ba46ad70ea45176b3a3fa14c2a3dd0af1a383301da365a287a306468ea2f9515ba2c07501a2a134c8a2825281a26fbc2aa1fd90bba1e1590ca1dc0180a1bf3146a176d243a14070aba125311aa0e3dfc0a062d929a03e072da03676049ff77f959ff3598a9ff28ba39fa0826f9f64f7ad9f5c99e69f0591119ef4cfa09edeee3b9e9f13b99e86392a9e36c7f79de8c3b39dc496719db147499d2a03989cf727dd9cf3539d9cc414da9c8c76429c3e511f
  | 5, 13 => 0xafe6ce8bafcf3097afcc4520afb82eedaf974c27af8f8683af894d11af413a50af33ded8af1e904daeda17d9aebd4df4aeb224e6aeac9eb4ae77ecacae68dd50ae452cacae3f3e54ae2bee29ae0d3039adb7e8bfad963d55ad7c86e4ad4410d8ad182a25ace9ee98acc8871facc68825acc6097dacba27fbaca3e85fac931227ac80eee6ac699edeac3cc255ac30c32aac035e76abea8af4ab69660daaec474eaac2b968aaa486fcaa8b7b4caa865f4daa661367aa61e452aa484d42a9fb48ada9e72701a9817ebca97b8860a95ee374a8f15e3ca8a59408a8a43251a896d562a82d0d83a82a5caea7c38bb4a7ab40e0a734bfc8a70ef858a6faa9d9a6f69110
  | 5, 14 => 0xbb288787bb1c7a50baf6ae0fbac65767ba8676c9ba590d03ba0f90b5ba0e9a90ba0997d7ba064e49b99b366bb92beaafb92913eeb9270659b90d430cb8e15756b8b4fe51b8ae4890b88da9d3b873f6f6b858f19fb840030bb7e7217ab7a5560bb72861c8b701cabeb6e54a9bb6c6fad1b65667dbb6154e85b58b8d4cb54afc16b4d4e6e7b4d2c674b48818d1b475af0db4720355b46c0b8cb41bdfa3b3b6375eb32ef4e1b3202310b2e98c8bb2c79f6ab2bb2748b25b4e50b23ea1d4b21322b6b20e65a9b1fbae57b197fa9ab138d1aeb125ec66b11c096fb1173457b1083092b0eb22f8b0cb4f70b0c869e9b0bc4a53b0b0bd70b08ac90aafee697cafe94e28
  | 5, 15 => 0xca636c80ca4d3dfdca41891ec9c98ba2c94fd736c8b80b2dc8b1af6cc86d98c3c85e5313c85e429ec8020eecc72f415cc6eda944c6da0f2ec6d4ae5bc6b4bd81c62cb9e1c5c008f9c58438f7c54c18b5c52ec734c52ca86cc51f6948c51bba08c46ee6eec41e0c58c379855ac346a26fc33bc0b4c32cdc03c2dd4d63c2b00334c24f573cc21bda1cc1fc036fc1da0eadc191beabc172d5a1c138a7a6c12b72fcc0faa813c0b74711c065e2fbc0545e28c049bfc4c01b467abfd8f8f1bf4ee65abefe8685be85c198be1e772abe1047a7bd9eb2e0bd4bf88ebd366a57bd3036b2bcfa6968bc97fd90bc7cc722bc02e5f0bbf51149bb927da8bb72d268bb317e45
  | 5, 16 => 0xd7d59837d7b05496d79da1ead71202e2d6f65520d6d72778d69b586dd685e80dd67028c4d646e336d60c8de1d600ac5fd55fca90d4cf4850d4870785d3e2a401d3c555eed3b4f99cd3392061d30c4345d26fd8d1d264a294d21ea1b6d2170710d20b94b4d1bf7822d124c639d118e18ad112805dd0f8fc5ad0d4d667d0bd8b9bd045ac4fd0446ba3d026da95cfdfb404cf93b581cf8c0055cf38e708cf307268cf2b5153cf154c38cec62274ce5fa945ce52c4face26aad6cdd2e9a8cd62629acd609298cd4fbe42ccdd4a40cc7983edcc63a51ccc5f7504cc40c86ecbc3ca02cbbeb9d6cb895779cb52f633cb4ccc3bcb2f60b5cb253de5caf5eabaca6bf1fd
  | 5, 17 => 0xe49402efe46537a6e458e3afe434ae4fe4234e40e4177529e3cffe7fe3cb2931e38c421ae31ca986e31836aee2b110a4e2933a54e27be5a0e2726f13e25b8d4ae1ca1af3e18e96b8e16f9977e153c9d8e13c2d0be05b7550e05258b6e028842fe026c21cdfefd6afdf834526df27ec5fdef088b3dea8d399de9c50cbde8482e8de4b8671de2a2af5de0354d9dd7f0300dd6316cbdd2b9e23dd182270dcc5c1bedca8b4b7dc81a795dc3535e9dc25f7f1dbcb3114db7fee24db34f506db2c03a6db17b59bdadd0943da8ecdb1da783d48da087b10d9e0d7fcd9c0b8f7d9652b0ad943ef6dd938f92cd934ede0d8b38029d8a23147d84a96b6d80fe31dd7eb2092
  | 5, 18 => 0xf1431696f13a1ea1f0bacec3f0a50b3ef046b8eaf04261cef02af543eff857ccefe79079ef9d623def3d2161ef2d29b6ef210d3feed606b6eece3ad8eeab48baee77b207ee629467ee40cad0edc670d8ed8b5f5ded7f9e63ed7eb67ded38ddeeed2e9edced1a01cfecd1d7fdecc1a277ec93b9aaec899cd4ec6ba0feec55b7e1ec38891bebffdb9bebcfa48deb86357beb366f15ea3a2fe1ea324ed7e9597aa2e8fefd24e8fbd87ae85f8753e8469213e843cbaee7c6c942e79a3ab5e77ee801e7181937e6ff1759e6eb51a7e6d35016e69fce9fe6946fc4e681b872e6543769e60a575ce5e36cc7e5a4459fe592de9ce54e6628e53e453be5295faee4fb64b3
  | 5, 19 => 0xfc1f49b1fbd5122efba6e0cbfb3195f1fb2abf82faff7a9ffae544d5fabcd5a4fa917512fa782c0ef9fc6875f9ce305df9a12a52f971da03f92511acf8e0015cf8d1f2f9f86f1a39f86a9ce7f865bccdf84e5cfcf83eb144f7acf5f5f76d9690f763577ef7409956f72bc598f709ddf5f6f65b19f6da314af6ca1d75f6c8ac77f6bb9c52f6a059a0f60458bef56c72fef54fb65af5423ce8f4d512d2f4bd4376f4aa0577f48a43e6f486d8baf48495f6f478b474f468b707f45e0064f4529ecef413012ff40edca8f402ec32f31fa8fdf30300e5f2f9a89bf2beea3cf2b43ef1f2a48145f29aa8b6f22f3d77f1d1cca8f1c7ba96f187c346f17f5471f17c41b5
  | 5, 20 => 0xffecdcf4ffa16badff83a182ff2fade9ff049fecfeef2228febb915cfea3bdfdfe9c6790fe87be75fe840129fe4fc883fde1b931fd37b987fce85656fca86a51fc77d302fc5fc052fc5ed108fc2f8fee
  | 6, 0 => 0x8beeedb08b75fcf08a531cc0885383d0854effc08389f52083235a3082f08e2080ea58f0769a8450752e6ef06fbacaf06eb4e7b06c9f03806a0db5a0654025306525fae06453238063034fb06289bd10626599c0619abba060de8970608a86305df0b85058e1c03055409fa05346cec05237d17051c014404ace4b004987103048f495704482837043c24ca042f0bce042ea1fe0407a18803c6217203c1d05603bef123031865eb02b3f8ad0298a881028055bf0276661b025ffa9d01fbbb0701fab9ea01e69cb301e1ae9701cee01701c0ae8f0188737c017db7bb016c7044011fc83800823a3a006d7ba200487229003911600032d15c002ac17400123c0f
  | 6, 1 => 0x12ec640d12a60e9812864391123fed9d12399d131233ad231201859111e920e611be62ea11b0f6881129ec27111ab21911031c0010f82fb010d02a8710bb40041091d0ad108c470f0fe263470fc6631b0f67519f0f666dd70f39111d0f23e7c80f0ed4fc0f0a69570ef46d2c0eaea8060e8e852b0e6640d60df4d7b40d94723f0d85a96a0d5e3aea0d3003ad0d2fcd240d2b81f70d2267870d02b7ca0c94b33f0c5fb18f0c57b3560c3b303a0c3ac9150c1535fc0c14f5d50bc198860bbd2c1e0b8aa38f0b768e190b4b2d6b0b1f2fca0b04c0d00aea6c850ad9dba80ac433dc0a921cc00a8ea0600a6110d40a5a15d809f7608009e2bbbd09c259b108d8769f
  | 6, 2 => 0x1b4f32041b3ab03e1b2572bc1b21ea4c1b13165d1b12d3491ae126f51ad11bdb1aa6397b1a4778321a18e8b71a0e1e0119f7eb2f19e98d6119d4704319cce36a1995ae56197e4e851951ac10190788a318dce77e18906699180a22d317e28e2a17d8bf0b17a8e170179e40c9178b7249175b5c7a17371abf16f24c1216e0048016dbe4e816b44a1e15d9d3f315b85b3815b4877f1542f2b815397972152a45d1151f252714fd117914ef78f114e17f6b14d453bb14a74cdf1495c976148c04f21475e0ca1434b78c14334030141be86d141bd5751417c37213f7c29313f6e81613f09929139e8abb137692ce137112781359a39413557bfe12fd38ce12ef47ae
  | 6, 3 => 0x220d77ad2204c09821bab69621831cb0215f04ed21343c62212704b42115b8de21109d8a20f67ff920f4d36120dbc1fc2085e5b62075e4d5204a8044200e01ba1fc5c33c1fbc84251fbb84811f8aed321f33bf081ef2cb391eed030f1ebd8cb71e7a2b731e50a10f1e43dc321e3f79871e3dd9b21e2ba0b81e1fd7b91e0bdc631dfffae11dedd7871d85073f1d7d509c1d65457d1d58128c1d39514a1d2aadd81d263a771d0d7b201d054f551d010e751cd1c9521cb304fc1ca642361c9469691c6b95021c6200b61c47feca1c2455471bf31b8c1bd0cad71bb5ea671b9e18ad1b9dc5711b8933b41b8521741b85147c1b6fba831b6f9ca41b6957791b51cb74
  | 6, 4 => 0x2bee805f2bcde77f2bcd24a92ba71cdc2ba3d6cf2b8bef982b603b652b4eb6922b42ebdb2af7ca4e2aeb8bb02ae745dd2ac7ba1e2ab52ec12a71bd9529c3318f29363f6329215307290aa01128febe8f28c7924328a8ac5c289c950728990b4a27ba270627b7aca6279c250d278cba4626cf288c26b54792267c5f24264f9a5c264e62df261ab9cd2611cae625c401ca256f68e0255ea0d724df474624daf21d24d52ca624b7dc3424ab7caf24818a18245240ba243c5d79243665a4243602792426431924236c582422d308241cb7b223df3a66239b773523838b212362081d235ed6af2313128022f7a82222a99ccf228ff7fd2253f8802243e269221a68b1
  | 6, 5 => 0x34fef27334e36e3934d8e965348dccf23482e1623481939a3465002634637c9f34542b653426bd3133eec38a33752c43335d1f833315315032fc675632d7035d32d0437e32a4a80d325ff708325e67cb31baf9be3100485330e4b5d730cf62dc30c1ffdc3084056f3057c0013032d7f4302ceae63005b71f2f7e16752f74ce902f61f1a42f541d1e2f4c3cfd2ed06dfa2ec602422eb642ba2e9aa8242e71161b2e6b1e462e440af22e322e792e27346d2e0b8d202de8fde22dbf4cf22da416842da2906d2d7ff8962d5ca2672d57fd142d2a35522d15bfd52cebc6e82cde55712cdaf2f52cd467172cce0db92ca7a2c42c9a21ca2c3300102c2031902bf1e0f1
  | 6, 6 => 0x3ebaa2903eb4bd733e4de2e03e3b14603df8dc6a3dc9c80e3daaf50d3da0d34f3d7199d43d5453633d0f6cfb3cddc8b33cbda1333ca4834a3c9950b13c6b10cb3c6008eb3c27e7bf3c22e08b3bfb0d3c3bb685e83baf056f3b9213353b8abbe23b6583fa3b49ff043b0cbf523b0397a63ae322263ab073193aa316733aa2f04d3a8e0deb3a3aa2ca3a3a6fc13a33b4c03a16aeeb3a0388bb39d9c7e539b568b438d448ec38b94b3a3899dbd338584ab238386ec03824e1f737d7a2aa37d3d8fe379c315d3764d5a937540943373ac0c6371eb29c36920d293691b31d365740493646b8aa3628c2c0359c7ee435708143353dd47c3524cb4e3515855535128af2
  | 6, 7 => 0x4875d3e0486f7f73484262f7482544d747f97f3c47f71c9347f5801447bf0a5b47ad376f4710e0c4470e5997470d064d46ec485246c36a1246bf607e469afa8d46995043468606aa466123a246265c10461b49e6460b69b64589261b457eb7a6456bffb4454cef754541e64544ce56ea44bbfa9a44bb11614489945a445f6f7a442da84d441f3da143f9f7b943add89343664e29433e56724309018e42f73de3429785274255ca4a423dd65e420c5b4c41f0a53841d8989441790f1f416bbb054169a659414e29f7410ccd0b409c6424409afff0407841f94052a0b5404bf4d73fe00d1e3fd9bb9f3fd137863f7076a03f40ca6a3f1d5b413f11d7743ec60b8a
  | 6, 8 => 0x51ebccc751d491ee51aefe8d51900e37518ec82e518b59705179a8185155c69c512422d9511a87ca5106517050c9518450ac411250aa9488505f827f5043c4b65013b9c55009fca54fef61944fabd24a4fa4d6cc4f8e5b594f5e53984f1b7b1b4f1921214f05e9d54ecdcc364ea78a134e94281c4e87629d4e52ed854e308bdf4d6cc77d4d4d47534cfe04f64cf0c5dc4c8ec1674c7b51494c6898454c5e32404c5353084c2ed2744c1113e34c024c344bbe3d314bb056664badc7c14aa78e7f4a9023c44a891a5f4a4e74df4a210feb49f33c6049a8209549a52f4249851081497edb5248fdad4348fce79948fa91e048f3200048d9ec3548ce0ab348795b6a
  | 6, 9 => 0x5d2650f05cf6ce0f5c9dbf805c6f876b5c48d24e5c3d6f005be3b72f5b6ba0875b4f406c5b26a9a75ac6024e5a87ab0d5a4a0be55a288e6659f696eb59dc1f3c59c0120a59bc7fc259bc2a84594c5df2594c10d558fdc3c458fa937858ef21d358dbdd6458d652b458c2679458b1525d588eb700586544815820b81f581fdb78577b86cb57791dc55750104b5731a6be572c446e56cb950156b4c51e569e04d65640c0b155eebcc455dd4111559567db55865aa8553fcd6754f74de154c4ef5e54940bd55487e91c5415aa6253f9558e53db913b5382dcac535acad1534617a153322eb4531f795752dfe3515261157c524ef521522e37de522a38b6521213c0
  | 6, 10 => 0x65b72e0e65b1934865b0c45f65868292655e10cb6554e91f654f3c7a653a5091650a0f8a6501c49264f6c0df64f441c664cff18e64bfffb664a6390c648bc13a647a3b6b645d4c31642b4f8d641f6a1663f4caac63a9b735636015376352a3c0633877d8632e64f462ffb6df62f7203662ef09f862eb0b5a626c702a623f7186623763e461cc5aa061add66761a76a836169b13061534b9060e60be460e3049660a891c260a495d3606420b16006e24d5fecd8325fdbe46d5fd2981c5fa419185f8bfe035f681a325f60a3c25f3ff98c5ef880515eb2aebf5ea605df5e9061f95e434cd05e2e75555e2bfaf55e10735c5db524615d91efa65d6197275d5fd87d
  | 6, 11 => 0x6f7717e56eca9dac6ec079dc6e708f1a6e48274d6e3765ca6e10e3056df593456dd999856db928d66dae51176d9812066d2604896d1fe5ee6d065b786cda959d6ca276846c9318b86c74259d6c7363206c67d5ac6c520ee46c26d4606c26ca016c10cd336be4cf926b9f7b706b7492206b4d37b46b36c96b6b1cb35a6ae6fd386add4a646ac879b46a83b4256a6259386a4e82cf6a0750be6a024e2c6996699b698d0c2f68fd7e7868f6c7c068d4455768cb0d73688dd1356874cda56871987e681f898a67f7baa967f5f4af67d1900067bc97e967b21269679d2b4c67640716672d546966f5d4c366b75111669f7d9c6695dfaa66918b2f65fb51eb65c68ed7
  | 6, 12 => 0x790fcc1b790be5057901c01278f1ea3878cdc0c0786c5310782a4be77824af4277ccec0c7766b25877482e0c772040dc77145f5a770f4e3f770d0514770aa11376ee757676ec904876a9937476a29e16767260c5764585d575f59ad375efb07475e2efe375a40bc0757e6a64757c6c3675611ce6752a8495752967dd7526e48e751566f174f8dff874a19af574833b717480d3d0743e165d742f38d773e88d2773e5e82373c8a1b27368a1d6734be3597332371a7331ef827316c80a72f94ceb72885be1727696507234ab51722aad5171cf7cf071763d4f717242037128548e70e5b83f70b54f4070adf1da70a8eaa670181d50701636b96fd0091f6f9eeae0
  | 6, 13 => 0x8209a743820981b281549f8a814d6486810ccc0380fd68ae80a2d5e280a193678070fc6a806261b17ff892137fb323067f9e50c17f977a487f95d5887f5f3d377f45d4007ef39ffb7edcbc927eab3e337ea71a067e667ce37e4c08c77e2bb0037db5bc987d9926df7d692b8c7d2e058d7d12b4f97cfbddfb7cf5898e7c8f98357c7b8a2f7c6365397bfde6a97be04e037ba6faa57b29f5077b27a8927b2007d97af0c72d7aef28277ad3bdc97ac6224a7a96cf1a7a6c2fa37a6c092d7a61aa097a618ea97a5b4e1e7a56e92b7a48a0db7a19de637a19631f7a04c1c179f82a8c79ec51b079e08f5b79deb1d779ac54f9799dd880796a729a791d512a791ca769
  | 6, 14 => 0x8a13effd89a9734e896ca201894bb36589288a94891a9e158919d9c18915e108891053d388f7575888ee81b488e3cbea88c9cc3288c0f0ca88bd0565889bf98a887fc6ce887d4c6e887c0e0a88625c368860987f88526af68846d21688406b9d8833a9b48815307987cc21bc8781e4798727aedc8718e5e386ee49ea86e44a1286c1c6db86b042d1868808148671d6e2863508a8863346628629e34f86202099860be58985fd3bc7856a2932855d62928553ae0b8547cc898508766b84e3e5cb842ae0e783fb34b183daabfa83c113ff83bbea138398c58583409da78328a24d832851d28302796282dce69482c7a15782b2a30282abb2fc82941f7e822f41f2
  | 6, 15 => 0x92b47f70929678d7928f46e1924fe664924c2a679223d5e391ee814d91c980f691b98f3d91b69d1b919ce0359169c34d9115123790dd643c909cdcb59090b510906ac0ad9069c14a902695cb9021cb459014be6b900a95118fcf85108fb866108fb24bea8f8ba20a8f78aa5d8f6a5c6f8f21023d8eae9daa8e66ee7e8e6481688e3f7ac88e3d52ef8e1b32d68db166b08da3f5398d6f7bb18d56f94e8d296d798d2689288d05ac678ceea0998cb4ff0c8cafea5b8ca9227a8ca5e5938c692c978c4efcb68c44f81c8c1936e08c0218078bc702ed8bb41bb68ba6bf108b4d05908b375d5d8b2aefdc8afe87528aa5ce2c8a74c6df8a51f6aa8a1c62968a1b71f6
  | 6, 16 => 0x9a7dc76e9a754b229a59b1909a3f4db39a17df6d99d5469599c03c8199a901a8997d9f7d995bcc949934b36498f9c12d98ca0b3698b9276698b3bfd598aff4a3989ce8d798993a0a9878d25b984feb78982aeafe97e10d9897d8addb9785e30f977c0db1976d3d339757acf1971ce0119716b1ad96a2d67c9683b4a5967f193f966c79cc9667ae849637d9f695e579eb95d4f211959e892d958d3cf79580bac29578d28c95746d649572b4e8956fb057955267ba953c154d9530690a952a9fee94b3aab19461285e94322a3f942d19c8940192f093de5da893c603a7939c72a9936bf54b9356b94093481939930b009092f0d13192eaf62692dc413192dc2d13
  | 6, 17 => 0xa32084f0a2f9515ba2eab358a2c07501a26a994aa231298da20ef659a2082316a1fd7e78a18c6593a170ade8a15198b3a1408462a13de1c1a0acd41ca0a87f69a096d74ea083fa08a07c35afa0458302a0448d3da01f23b89ff28ba39ff071979fbed8099fbc9a729f811cd59f66b86a9f5dd5099f12f8d89f1172df9f098a4b9ee91bf49ee863539e8f67d69e8dd39b9e7a7c519e5c2f539e37399c9e36bcbb9db788b79da0aded9d8340fb9d7a49429d7373099d41e0da9d13db509ce1902a9cd2ec1a9cc58c569c588e859c56ae089c449a469c2e52649c2602879c0360049be3302e9bac9a199b63c69c9ac5089d9ab69df19aaf928f9a9aa99e9a982f3e
  | 6, 18 => 0xad80b2d4ad18f2d0acaa6cb9ac63fec3ac61695fabdaa3e2abcee371abb16684ab63599aab4eba27ab45de67ab40601faacb8ff0aac3c736aa24ccbdaa0f5366a9e72701a9d9fb51a9b4fafaa99b710ca9839c6ca951d62ca9462b81a945778ca8fc8faca8af38b8a89d62efa8832d17a87d017ca874f356a862a6f6a8602c96a82f9c78a802226fa7ee1a2da7e69052a7e004aca7a82baba798fb65a726cb2ca6f4b12fa6e55450a6e0e9aea6689ba4a63e9811a6319f7ca617e8d0a5da95dfa5d19baca5bc125ba59d6edda58b3ec4a5814571a562fc09a54079a0a4e4dd69a478d841a46ad70ea4198949a3fe6b2da3f289aba3a7da93a39a52d8a3937d15
  | 6, 19 => 0xb70e2ae5b70b8c48b7065085b6f7520eb6e56e8ab6056d2fb5fd69edb5f80412b5d38b86b58372c9b5279d82b526a223b4eee7b7b4a1e423b49acc09b4969cf4b48a7366b41bdfa3b3d47379b3848d44b381053cb36f17c4b36b98bbb331484eb32af961b3116ecfb2e81e35b2b1ba1eb2b16c8fb2aa25b7b21b48f4b214bd4eb194ffe4b13a7099b0f079f8b0d9598db0d6726db0cb377ab0b0bd70b0a7c1b5b084cadfb07d5c4bb0717212b0644c5fb05d3702b0521c6cb03e20e4b0328fe8b025ab2dafacc69aafa611f4af803354af621250af59c7e4af2241d5ae83f61bae77d74fae39d6e3adf88df8adf59f28adcd3cabadb5d25ead88ada9ad86d561
  | 6, 20 => 0xbe09b4eabe04fe4bbdcd39d9bdcc94cebdc4202ebdb4f801bdb4a4bcbd965deebd69c5bebd629839bd430f80bd0d0e0abd0b59f1bce62531bcc7f0f6bc9a59fbbc9688f7bc7024fabc3a7208bbe11a43bbac4738bb36063cbb2df633bb0f72afbac393ecbab98381ba8c992aba879852ba58a92aba240f09ba1fb20dba1b872dba13798bb9ff81bdb9fa705db9ec8cdfb9b88c03b9b4ebf6b99cf09cb9968efbb98e8086b91f48aab8e15756b880b8e1b873f6f6b867afb3b849fba1b835eec8b830fd06b81a253cb81747b6b8064da0b7f5db25b7ebe12fb7cbaa7fb7c8edd9b7b3b732b7ae5bedb79533ccb793f47db7818fa0b759a016b73ff212b730771e
  | 6, 21 => 0xc73fe02ac6b79216c6a7b45dc6a4dd9cc6961994c5ecf8acc5cc6c5ac5c818f4c5c6ff0bc5b6bf5cc5820377c57cf72ec532e174c51bba08c507ef6ac4ba6a74c4b51486c4abb28fc48f78c4c46be923c451e493c41e0c58c3d0ab1ec3cea4e9c3cb479dc3bd64d9c35d3340c306ddf2c305114ec2e817d0c28c54e2c251d361c232085ac21d1095c2006321c1eb9f11c1e36d3bc1da0eadc1ad4a5ac1ac9343c1a9de49c18dc033c1842230c174aab4c135f476c12d900bc1118120c0baba4dc056389cc026438ac0067883bfb19975bf9be436bf8eec64bf8e2810bf81ba83bf2eb316bf077f16bef4b096bee8cf14bec30c54bebff4acbebcd173be1ec653
  | 6, 22 => 0xd0aa9e98d0a8a5b1d095f729d0617283d02401b1d0087832d0022ab6cfe24645cfb7028fcfa901b3cf6bbfd2cf404a60cefb553dceef2316ceed20aaceb47154ce9f394dce52c4face46469cce32d042ce03a998cde1aca9cdc2b693cdb7a12ccdabbfaacd5a72cecd3a3115cd1c2f1ccc8710c4cc6047d2cc0324bfcbc6b609cbb133a1cba2ea2ccb975ab3cb91ca09cb8c1155cb802fd3cb6d6048cb5a91c8cb28e097cb27f900cb09bec0caef72efcac7992acabde411caa1811dca52abf7c9c21f68c9b67325c93a6d6dc936b8d6c9192637c8bc31c7c878028fc8597d3cc8450049c831c481c82ddd8cc81824bbc7ce52e1c7c19d09c7b7d8c3c761404b
  | 6, 23 => 0xdb55503ddb1c88f3db17b59bdacfd239dabf0a27da9c9c8bda5913eeda368b8cda1d825eda0c5542d9c4f616d9c0b8f7d96e14f8d96d9faad9652b0ad95e321cd8f0e129d8b4d3b6d8a9f992d829a178d8205cf3d8072b60d7fce579d7f1f287d7d9ff22d7c9f8c1d792aaead6b5503cd68e697bd671629bd630e8c1d61e0092d6089645d5d7a2ced5d34023d5908825d57dd89ad55cb1a2d54e1fabd52e8984d5065664d4fa7943d4c8d4fbd44fe58dd4268c8ad41dce71d37dd545d36f260fd34339c5d3229a7cd2ccdcd4d2acbb31d2a2a0b3d26cad04d25e5f80d24f744dd1f7ab59d1d7174cd159016ad14cca72d0f559f6d0e0012bd0cdffdfd0bf6d1e
  | 6, 24 => 0xe46cd8a6e464cb04e44bc1d6e42122b1e415909ee3f723cbe3ee9ec3e3ed587ce392ef7ee31843bce30c623ae2f1a3e3e2d45d72e29a5e7de25e5a1ae2506cd6e22fdb2ee16e694ae1191c42e116bb79e0f07663e0ea08dee0de7b6ae05b7550e023c047e00fbf5bdfef7028dfeda4b3df66f12adf5a760bdf432365df082b79def1996edecda510deaad6d8de7cfeb1de7b2aa2de772eb3de55286eddea6fbeddb751e9ddb392f8dd93eb79dd809c07dd48dd1edd32d779dd1cdf7ddd196879dd093732dce83e3cdce55545dc7dd100dc52abc6dc4995cfdc333da7dc314afbdc16885adc14012ddc121738dbe010a9dbd74a58dbc7077bdb818314db71ee7e
  | 6, 25 => 0xed292373ed1de3ffed0f3cd2ece2f8ceecdca5d2ecda12fbeccf171fec8e4245ec47bcf0ec23eab7ec0bcdb4ebed7af3ebb33b2ceb9be386eb633606eb3170c3eb1943d4eaeab69eeab2f777eaad2e7dea902df2ea28707dea00c374e9fa74aae9e36613e9df7989e9cca712e9ca96f4e9a5969de99f47b0e99d8a4ce9721450e93e7ea3e93c3838e8bf70b9e8af1290e8a49d1ee862b0b2e85f32e5e82cfae1e80a975fe73776aae72fe04ce6f83f13e6f222c0e6d89aaee6d18551e6a6de37e6992cd1e6946fc4e640a3bbe61b09ffe6100aade5d3b07be5c16c43e5a71b7be50745d4e4f3c2c9e4f282f6e4e4698be4d98690e4980684e48cdc77e48154ff
  | 6, 26 => 0xf5a02696f5621124f554683af52f8880f517a149f50e4867f491a599f46f37d1f4621271f4317bb2f421ee51f4103972f38b728bf3801733f36a77b0f3536250f337c954f333b5c6f30c7d86f30bcbb3f27f2f05f20aa523f184ac2df16fe0c6f16c2f4cf156cc1ef14dfb11f137e23bf0fb9201f0f41a34f0e76b0df0d896bcf0cbe5cbf099be39f0985d58f088f00bf05d80aff05a6fdff054e802f04828edf0151b7cf009246eeffb4178efee38c1efcacb4eef96ad97ef7e24eeef5ae4dcef0e3f32eed83467eec1d21aee8b9605ee858bd8ee7932cbee54b3c8ee3f979aee3358eaee259996edb6f9f3eda2a1ffed934d27ed7a9ed4ed6aec17ed376bc3
  | 6, 27 => 0xfcf3f22cfcf3a2defc952ce0fc8dd8c7fc881907fc4b849dfc2b0dabfc0b2293fbfa5c59fbb54b77fb9b8740fb6a01fafb5d4ea8fb1f5158fb12fc03fb07798afaf120cbfa706788fa4e230ffa49d41efa35fe19f9ff83f0f9fa532cf9d2e8e6f9d19cfaf9d1818ff99168d0f937ab59f8e3ad49f8d29182f8c02d75f8b5fd1df8a656a9f863adf0f8584b56f8246ba4f82198a9f8055e75f7fd7fdff7eae06cf7c91738f7c8c0ccf785cf6ff76bd6d6f7687644f763577ef748ff19f73d0b7af6f65b19f6e9dcbbf6c3666cf6ab19b3f6a60d9cf6a1177af67fadd4f67ac6d2f666a4a6f638c300f63058a7f617c8c6f60924e5f5f8dfbcf5f608d2f5e8ac2c
  | 6, 28 => 0xffdef60bffbf9deeffae031bffa89875ff401c19fef1fc18feeefa58feb94e98fead6d16fe930854fe11b623fdd9677ffd90d141fd667dc7fd1e2e4d
  | 7, 0 => 0x2c4f21532c0bd98a2b7ff88c2b00d0ed2a7c12ed2a4d93002941749e28b679ec289999ce280cbdec27b9bfe12780884f25bdec56251e67732515df9724daf21d2311a02022fed1a02200a8ef1fe940211f7d4f3f1ea802361e69702e1e50a10f1e2ba0b81e2551cb1b8aa26a1b5ea4c91b578f6c1b2ce8521b0173181a79258e19b88af7184e1a8e1843313c1701e54116eb4bab151f252714e17f6b1495c97612d00b3f105d54731058cbbe0fb522fd0f837eb50ab6f2dc0a03e2b509e2bbbd0974d4bb08088c37078efde60755e2560752e6ef0728aace070d327e055409fa042f0bce03732ac503254368019d2ee600dfd255004cc024002ac174001d64ce
  | 7, 1 => 0x51db39285193853b513ae43350ce08e55081c56d4f6731104f3843994ea7eb694e94281c4e0ae47e4dc3a3e64cee56dd4c68984549a52f424975830c47dfadaf472264c64696b5484543d8694517dac844686d624428d305431efabb4318489242ec4af1428d03544207508d41fd8d2041cff5134188c1e540b192b83fdbc0b63fd137863fae35903fa539e53f4a3df73f1826db3c94afaa3befb2603b26db903b1e5a1b39a9873238df2825372727c736892dda3667b8b23654ea323623390134b0cb8f341309da33445ff7333f58b33333773132ab7192327a6bcf31c1c23630b117c62f96325f2e71161b2e578baa2d2c60c42cde55712ca7a2c42c554595
  | 7, 2 => 0x78a547bc7891b3b8788001d477a09d66778f0ba9770f4e3f764585d57619883475ff193a75d4341274efc0377308fdf9712a8d65704feb47701649ba6f92c96d6f89a1c16f54f8096f367d346f28fa686ec079dc6e245b706d5a53076c44dd8a6c18702d6b17bd386add4a646ad94e75696d303769676b8f67827171673bdbb8656abff264d14571648bc13a63f4caac62f7203662c36fa2620c88e161b03f6d618cfab16160fd106029e0ea6011f9b35f247df25e5072d55e2e0e305dd68d6a5c5b1f095b6e43635b4f406c5b21c40c5aa47af95a787d5858c267945876b19f586544815809953c5767f31d55e50f08551e732d545eb2a053b9c923522a38b6
  | 7, 3 => 0x9ee863539ea754479e13164a9d7cd1db9d5a4f729cf4740b9a610ae799c05aac990f53ed98e3564c989ce8d7981c81d197e61f5297d8addb97ab739f964b5a8895d2cc11959813a0956c15ff94c2c69793b7475f93788b2f932c0ffa92b47f7092b2051092967d77925b8bc49069c14a8fe463b18fd54a878d14c11b8c58e9438bd61a668b6ec794894af979887f5fa987cc21bc8765ed6c86b042d186981ddb863508a885b08dd785a091e58508766b849006c0839f2b3c82dce6948215fd6d8033d1dc7f95d5887f5bec7e7f2d989a7f162ddf7e17e89f7d809bfb7d2e058d7cfbddfb7cb1f2f17cab4ef27bec58c87b72526d7aa1ce377a04c1c179cc812e
  | 7, 4 => 0xc174aab4c13b0927c0a4267ec0662372c03a25d1c0049087bfced975bdd900b0bd32e713bd299b96bce62531bc666fa9bb0e122fbaa62ab4ba91efa4b9bba6c6b98e8086b8e659bdb7eab974b762f0afb74dab72b5e349fcb58372c9b41bdfa3b331484eb2b1ba1eb1734439b1419ff1b115a250b066581eaf753242af59c7e4af19960baef8a561ae36bc5dae051815ace40d3fab95585aab729a63aacb8ff0a9e72701a99b710ca8c42078a86bf23ea84f12f2a84eabcda7d24483a7b7f99da45b0436a385b72da2ce3168a25fa3a0a22f745fa1cb2f68a18c6593a15a2756a15198b3a1451a55a096d74ea06ad9ad9fd341cf9fcc52739f5f58909f4e83cf
  | 7, 5 => 0xeea19148ee9983a6ee807a78ee3af611ee32119cee22fab7ec4ef7f4eb723650eb6ff03dea902df2ea5995a1ea290f74e95dcf15e88e01bae884c7c5e7c60b1de6a1530fe5fc240ae5c07ab4e5514195e489b698e4063d6fe2f6cc52e20eb7c4e0ea08dee05b7550dc6c9a6ddc4db2cfdc0e4c9adbb99604db2a61e6d96ae784d946d8ecd8f0e129d8d3f1efd8205cf3d6950074d5d7a2ced5653317d55cb1a2d4876499d3b632b0d36f260fcfb7b15bcf3ca80ccf291408ceef2316ce8d4acece6c23d6ce52c4facd96d6cdcd39c9f0cd2be1a2cba2ea2cca5afc2cc9b67325c92456fbc7c55438c6adaa0ac522e6d0c4ba6a74c4821a33c41b66cbc228986b
  | 7, 6 => 0xffae031bfed8b612fe96cb13fd9f3052fd6f68affcb3e7a7fb43d8d8fb1c23affa8b0680fa7302c7f97e1a4bf96e2178f93a33a8f85151b8f8267fbaf7af5776f760da4af75132b1f5d9919cf53a7fdff414f67ff414322bf3d9f264f1e8a254f16c2f4cf12017d5f1063df3f0bec9aaeefb8f7eeeac7819
  | 8, 0 => 0xea902df2e39fa026d5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0aa9f924fa78f0814974979bd92b4184b8fd54a8762f72036599be9b234b0cb8f2c356191258c480e1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0ffff0000a8fca8f800ff00ffaaaa5555ff00ff00fcfcf8f8a8a8ffff
  | 0, 1 => 0xa8a8a8a85555555503030707f0f0f0f0ccccddddffff00fffcfcfcfcaaaaaaaa
  | 0, 2 => 0xaa00aa00ffcc000057575757ccccccccaaaafffa0000fffff8f8f8f8ffec0000
  | 0, 3 => 0xfffcf0f00000ff00ffffaaaaff00f800fcfcf0f0a8fca8a8aaffffaa00ffff00
  | 0, 4 => 0xaaffaaaa00fc00fcff03ff03ff0000000003fffffff0fff0aaffaafa0303fcfc
  | 0, 5 => 0xfffc0000aaaaf5f5aaaa0000aa88aa88fffff0f0fcfc0000aaaaa8a8f8fcf8f8
  | 0, 6 => 0xff00fc00fff00000fafafafaaa55aa5533333333aaaaffff00ff00fafcfc00fc
  | 0, 7 => 0xabababab0f0f0f0fffcca888ff00ff05aaaa8888f0f0fafaaaffaaff00fa00fa
  | 0, 8 => 0xff0000fffcfca8a8a9a9a9a95454545455aa55aafffca8a8fc03fc035555aaaa
  | 0, 9 => 0x55005500fffcff00aa000000fcfcf0f8fcfcfcf8ffff00fa0303ffff03fc03fc
  | 0, 10 => 0xfc00f80056565656030357575757000054545050ffeca8a8fefeaaaaffffff00
  | 0, 11 => 0xffaa0000fffff8f8aaa8aaa8555500000033ffff00000f0fa8fca8fc03030f0f
  | 0, 12 => 0xaaaaffaaaa0000aaaaaaa0a0fcfc0303ffff00aafc00fc00fcfcfc000000fafa
  | 0, 13 => 0xff00fa00fffcfff0aa00555500ffffff00005555fffffafaff00aa00fff0f0f0
  | 0, 14 => 0xffaafcf0fcf00f0f000ffafaf0f0cccc8888fefe0000ffee0000fffe0000
  | 0, 15 => 0xccccfffc000000fffffffff0ff00f000ccccc8c803030303cccccc88ffffa8a8
  | 1, 0 => 0xaaaa00aafdfdfdfdcdcccdccf5f0f5f0dddddddd05050505ccccccddddccddcc
  | 1, 1 => 0xf000f00550055ffccffccf0f000f0ff00ff03ffaaffaaaa00ff000000ffcc
  | 1, 2 => 0xfffffcfcfaf0f0f0ddccccccf0f0fff0ffff0033ff00fffff3f3f2f255445544
  | 1, 3 => 0xfffcfffca8aaa8aaf8f0f8f0f5f0fff0a0f0a0f0aaaaababaaaaaa8855550055
  | 1, 4 => 0xff000088cc8888cccccdcdfffffc00ffff030303030000ffffcccc03000300
  | 1, 5 => 0xccccffcc00aa00aa0000fffcaaaabbaaaa888888aa00aaaacc00ff00fcccffcc
  | 1, 6 => 0x333300338888aaaafcfcfffc88cc88cc55557777fcfcfdfdffccf0c0cccc00cc
  | 1, 7 => 0xfff00005000533332222faf8faf8fff0fcf0ffaaaaaa22332233fffcfcfc
  | 1, 8 => 0xaaaa050f050fffa8ffa8a800a800ffff555503ff03ffaaff00fff0f0ffff
  | 1, 9 => 0xe0f0e0f0aabbaabbfffafffaf0f0faf0ffffffaafcf0fff0aaaabbbbfafa0000
  | 1, 10 => 0x55775577aaabaaabf500f5000a0f0a0ffffafafa55555454f5f5f5f555505550
  | 1, 11 => 0x5757a8a80000ff00fe00fffffcf0ffffaa00fefcfefcfefefefef0faf0fa
  | 1, 12 => 0xff00fcaaff0055ff55000033333232ffcccccc55555544fcfcfca8fff8fff8
  | 1, 13 => 0x55444444000f0f0faabbbbbbff00ff0faabbaaaafffafff00011ffff0000fcfc
  | 1, 14 => 0xffeeffee00003333ffccaa8805050f0fccccffff55005555f2f2f2f2fdfcfdfc
  | 1, 15 => 0xfa00fa0000ff03ff03030202cccccfccaa00ff5555554444f0f3f0f3aaaaafaf
  | 2, 0 => 0xfdf0fdf055ff00aaffff000ffef0fef088cc00cccccc88cc00030003f3f3f0f0
  | 2, 1 => 0xfafaf8f8abaaabaafcfcffffff55ff5555575557aa00ffffaaaaaa00fefefafa
  | 2, 2 => 0xf0f0a0f0cccceeccaaff00005555ffffccccc0ccff050000fefefcfcccffccff
  | 2, 3 => 0xddccffcc5554555400000303fff0faf0ffffa80055555757f3f0f3f0ababaaaa
  | 2, 4 => 0xf0f0f3f0ffff88aa00aafffffaf0faf0ffff0003aaaaafaafffffaf0a8a8aaaa
  | 2, 5 => 0xccccddccfcfcf0fc00330033aaa0aaaafafafaf0f5f0f0f0f5f5f0f0ffff0011
  | 2, 6 => 0xaa88aaaafefafefaaaaaa0aa00ff00aaeeeeeeee55ff55fff0f0c0f0f000ff00
  | 2, 7 => 0x5500ffaaaaafaaaa5555ff55f8fcf8fcaaaa88aaf0f0f3f3c8ccc8cc5500ff00
  | 2, 8 => 0xa0f000f0fefef0f0fac8fac8aaafaaaff0fff0f000ff05ffaaaaaabb55555050
  | 2, 9 => 0xffff0505333333220000ffeedddcdddcf1f0f1f055ff5555ff00ffaacccc0088
  | 2, 10 => 0xa0a0aaaaf8f8f0f00000ff55f0f0f5f0ffaafaaa01010101ff55ff00fafac8c8
  | 2, 11 => 0xffecffecfffffa000000000faaa8a8a8ffeeaaaaaa880000fcfffcfffffffffa
  | 2, 12 => 0xfe00fe00fffaf0f0fdccfdccaaaaaaa8dd00dd0000000505ff05ff05ffeeff00
  | 2, 13 => 0xa0aaa0aafffefffefff0ccc0fc0000000707070702020202ffffa0aaaaa0aaa0
  | 2, 14 => 0xfffffefeccffccccfeccfeccffaaf0a0ffffee0000ff33ffffffccffff00cc00
  | 2, 15 => 0x110011faf00000fafffafff0fff0ffeecceeccffaaff00ffffeeeeccccccff
  | 3, 0 => 0xfa0000000000aa00fffaff00cccfcccfeeeecccc000055fffff0ffffffffaa88
  | 3, 1 => 0xaaaaaaffeeeeffffffaaffa00500050000aa0000eeee0000ffffffcccccccfcf
  | 3, 2 => 0x11001100fafafa00000f000000000055fffffffcffaaff88ff00ff33ffff0055
  | 3, 3 => 0xfffff0ffffffeecc00005500ff005500f0ff0000ee00ee0000ff55fffa00f000
  | 3, 4 => 0xfeaafeaafffaaaaa000fffff55555500ffaafffffca8fca8fafaffff11111111
  | 3, 5 => 0xffeeffcc0000eeeeffaacc8800550000ffccffff0000111100000033ffffaaa0
  | 3, 6 => 0xaafffffff5f50000fefecccc0033000000ff0fffffeecccc00555555ccff0000
  | 3, 7 => 0x330011110000ccddccddffccfcccf0f5f0f5f0f0f5f500ff00ccdddd0000
  | 3, 8 => 0x505fffffff0aaa0ccffffffff00ff55f0ffffff88aa88aaffffffee00333333
  | 3, 9 => 0x5500fff0f0f0fffffcccccffeeeeeeffcceeccffffaaffeeffeeffffaaeeaa
  | 3, 10 => 0xf00cdcdcdcdddddccccffff550055ff0000cccceeee550000000055ffff
  | 3, 11 => 0x5ff05ff00ee00eefffa0000cceecceeff00ee0005050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x30080a60602810c040101980802003
  | 4, 0, 0 => 0x60501c1840f858040f401004101e40e870020840106c1e12403030340440605032184030042e0440b0081815401030280340102426124010242200408008180f4030081c0d401030160340502410074
  | 4, 0, 1 => 0x158c010044178301e04401030282e4010045a124008200812415808542c41580854294030a04e044030881e2640605010184030884a0f401090100d4010301e23411058040f403024420440103010204
  | 4, 0, 2 => 0x1050803e403008223f401050063e41e808180f4030f012084010041e12403008181a415808543b4010247432403024723841b8a8180f41b008020840b0086a0f4030306833401004641240302410314
  | 4, 0, 3 => 0xa0207c184010041c12417888040f41b918180840f8bc040f403008184540e8045a04403008224440302418344030241843421008180f403104180840300812214178081815401090021740306c1e044
  | 4, 0, 4 => 0x3130100440112c10124158086008417808180f425024100442383028084158081e494030045a0440303010484158088c174010041012423830280e40300472044030085027406050681240605086124
  | 4, 0, 5 => 0x1580810554030082e0d401090360f4010246a544030080253417808220f429008180f4010300633415808a20f42809002084178086a0f403008024f4030041e04427090180f4030081213401090024d4
  | 4, 0, 6 => 0x3008025c403004100440102418404010301e5b40102418034010a81e5a406020661840300802394030d4b20441b8a818294030041c044030081e584010242254412004ae08403008185642809096084
  | 4, 0, 7 => 0x158a81e044010201a12431930100440b188180f412184180f40102464604030080232401090022d423850103e40312c1004417808220842f8080208412004100442f0088c0f4250081208415808545d4
  | 4, 0, 8 => 0x303028344158088c2d42f0088c084159181004415808126740500410044158085415401090020f42383028664158088c654011901808401118105a42f8089608404830101842f008540f417988185d4
  | 4, 0, 9 => 0x109096084030201a044238301033406050800440605006044010042e1240109002084010045a6b4350088c2d4011a4022d4158088c0f434008540f40e8085a0d401090020e42f00854084030086a594
  | 4, 0, 10 => 0x158bc040f40b0301e044238241808415808e40f4158088c084050080208438808180f438008180f4031bc02084158088c0e417988180f4031b8040f4340088c08401030286d401004106c4030085a0d4
  | 4, 0, 11 => 0x10246a004030a01004403050683e40307c040f403050863e401030e60340b188182c4
  | 5, 0, 0 => 0x6050106c3f29f40c7c04821456060106c1ea06061ec1004503088040f3d2808120c0a84940424061e410a7801118180f50103028323ba81804093b0394120c0701024a02060501018528090181416281828083a81145602048c810a1d01024e82d5
  | 5, 0, 1 => 0x300828871f281804860611140c37060501ca06010310a085030081284072858040c4183940c0204208f4a02120a8180f503008188104281804091a8ed4d41d010245aa06062001c04515874040907a9780c020482140c02061fc10a1d011cc5a3e5
  | 5, 0, 2 => 0x31a0040907a8ac48090401140c22049881ca00010302840403024c40847a81818140ba3940002060500680601118180e5030891a0207a9a80c020499540c8c0a02008a06458302808545030288909281804090d839404090602110a020605010005
  | 5, 0, 3 => 0x30081296042818040c4a83949c240483010a024a050ce125250081814042a4c04090602140c02150d41ea9204830101e50109018730729783a020082145e02060201ea0601244180850b00818144828acbe02048214f002150301ea060621c66045
  | 5, 0, 4 => 0x30d4107a02281804094e83d40c370605010a06012702808503051360e02281804090626940c020a2647ca024a05064085030081284042818040104049444020483c24a16010310608501030289809280908140704940c0c4002008a97010a86a085
  | 5, 0, 5 => 0x51808180851281812740401140c22450242ea5e3c0081208550808540c07a818040c0583940c25010301ea061283010a0515808a20904281818141381140c9f310d410a064a0501004501024108209280812080918140c02048313ca2f010246a085
  | 5, 0, 6 => 0x311c1814042818040c079e941409060214ea06011c8180f50e9a00409042818042a0883d40c73040f808a500a0207c6c503008182753280818141918140469061cc5aa0204830105450300818a5042a90480c0a02140c021a8b4f4a060111818085
  | 5, 0, 7 => 0x300818145628185e020603d40c020a2ac7ca5012030283b503008e62d1f2808120c5504951a0c5482024a06110081c7a51780818142ea80818730b84940c02041e91ea0206050ca6b501090187304281804a8060214040c398b4d6a6a0302410045
  | 5, 0, 8 => 0x31a0c414042818040c0789940c22010fcf4a0c58020081250e80818af04280848090d82143a0c168cc08a0242050101250302418395728ac3a02048394d406010245aa63060501c045030081895042818040c0a0fd40c02048e810a020605010ad5
  | 5, 0, 9 => 0x103028325b281804b506021412350401024a06010301608503008109b5a298c040c0a0e540c0c0a0a408a0601051663e52383028083f280848460602140c025903010a06588081208503008188048281828084d8114480c0a09c08a0604830ba045
  | 5, 0, 10 => 0x300812bc2ea8ac04240483d40cbb1b82410a1d0605076045031a00409072808123516849456ba0102410a060602172045030302834472a84440215021444620a02024a0606050ce045238901814042800181404061170021503010a060103010b75
  | 5, 0, 11 => 0x30088c35042818181460ab94140c580214ea06048310e0453183028080228098014042fd40409040497ea0c0a0e55c1250303010590228180409042f940414160f824a020a19c7c12503008180e5ea80818140408d4040c39820d8a780111818085
  | 5, 0, 12 => 0x30086a0f3d280994140404940c0c0a32408a6a010259008501030643363a81804090431940c020605088a020602c5a6b5030dc18083d28198a09063115860204830b8a061105010c253c008180f3d288804090704940c02062bc1ca02048211e125
  | 5, 0, 13 => 0x58040c07a28404460602140c02042d07ca06678501004503008127407a8081814169ad52602060519ca02048d464125158186e090428199a020a03d54202150301ca0266050101253e8d804090428acf0020483d59669060505aa2b0502410045
  | 5, 0, 14 => 0x102418082da818040c1f9e940c02060217aa0c0a21c0812515808181433a9a80c020483d40c0204831a4a06468086a0f503009a2146829c4040c0a0b14040915020b4a970300836085031bc18730429e0042a060214f08d010301ea060482008385
  | 5, 0, 15 => 0x1b824180809281976020482140c0c5821c08a2b03008123f546858040c07a858040c0a35d410331f01024a8a060502e1254b808540c14a81804090635940c226a8501ca06010315e08503008220f3d281828086a0114f002048302ea066980812085
  | 5, 1, 0 => 0x6e018040904280812350784943a0c0a30408adb3e030280850327c180f02285818141601140c02460501ca0601051203e50300828aa1f28740c010401140c6f060501ca1d012502808503009b40c07a874120c1681140cd90603c08a0601025b0085
  | 5, 1, 1 => 0x158084809072818040c0439140ce3010301ea060103028e250e818040116a81804e10602140c021504410a0670008120f501024180f6fa9e004090637940cdd0483010a7101050103e50e808127404289028081f1f941402061cc10a0206050643b5
  | 5, 1, 2 => 0x1024183f092940480c070cd40c226a85010a020a0ec7c12515808120874281804090885d40c020a020eaa060605010e750e808120c26a81804091ab7940c8a048d42ea060103028e65050302827022b941814070114140c0a21d4ea06011e4103e5
  | 5, 1, 3 => 0x1581804092228ac122a040114a024048301ea0611008125d5031bc181404281804940a03942c093103010a06010041817512024c20c0428184425041e940c021a838f4a160a0207c04501024220f092818040c221e940c090605408a0601031000e5
  | 5, 1, 4 => 0x33b004090429a80c020483945e0c0a02008ae506050100451587404010428180473070f940424061ec10a060103028eb50001804010ba019d402048214fa0601020f4a020605010e950300812116f2808120c1931d40c02049d01ca06010d47e7a5
  | 5, 1, 5 => 0x3088120f02281818144c01140c840a03808a0206051e41250333404090ba81804144d83940c140b8f91ca0601025e208503009e00c072818040c4002140c0206051dea060102410ee53c00818083d281804b54a02140c0206051daa061b83028295
  | 5, 1, 6 => 0x3008180e5ca8dc540c0a02142c0206020f4a501109012085032282e331f281812084101140c9f010302aa1d03008020f501031e62c09280812350704940c02060504ea0c0a0200888503009b20c0aa81804940a021404090611024a2b3c00812085
  | 5, 1, 7 => 0x30246a3902281828271f01140c0208820f4a06010a818295158580409042819ee020603d4042a06021eca0223830280850333514090baa34c40c040494fa020482024a2b4f8085408503008122d4128ac0409041b15ea02060505aa060102410f45
  | 5, 1, 8 => 0x300818fc04281908140401140c0206051f6a0c042d00812501090181413a81804090617540494040cc24a060102418fa501031600809281804f0060214a00c040ccd8a06010a8182c50300812f9042941740c0a13540c0204be010a06061cc2e045
  | 5, 1, 9 => 0x3138040c07a8ac0c6f0482143a22010245aa0637830f608503008181433a81844026c83d4d4021202410a0670008120850102418086fa818040c043f545602048a81ea060102418ce501090e6081f294048090603940c8d0602184a06060513c045
  | 5, 1, 10 => 0x30320408022818c40c0440540c091a8b408a2f01030280f501030e6080f2a7c5e620602140c020a35c7ca2b01020f41250300813000428199a097f82140c0c0a021fca064f888040f5158180401042818049457821456a301020f4a060103010b95
  | 5, 1, 11 => 0x3c008120c622c140c020482140c14160f808a061b830283b54903028aa0f2818600c0401140c028202410a0206050ba12503008280e6a280818147d04940c0c0440c08a0c0a2a80812503008120c43a9400c020082140c02058207ca060103010595
  | 5, 1, 12 => 0x1031e63b092818040c0a41943a06010041ca06060e568ae501030ce3309280818146704940c02048d588a06110081215515828040904281804091a93540c220483808a0666808107a503008181464a8081814139b14040e198f824a020484410125
  | 5, 1, 13 => 0x1030288709281804090626540c020603d44a0601031e60f5000080208092018040c5799d40cb83103010a06010246b0950300a100904281804091a975414920605010a060141c280e50300812081c2818040907a094c614040f808a020083010125
  | 5, 1, 14 => 0x61830285c022818042a060ed40c02060521ca970106c540850300a1a0c07a818040908b114d002048a810a060106c540f5010505a3e35a81804140435140c9f3b18810a068603028395060501e040929400c022582140c020483216a020605214c75
  | 5, 1, 15 => 0xe808181460a8008e0c0a02100c02060b0f4a064f808180f53c024180f0228ac04091503959a020482024a0204a50101250303028081a28740c02008214d4063782410a5004830106c503008130f0429f4a0240482140c02060a4f4a16010501c3e5
  | 5, 2, 0 => 0x17808181407280818144c84941402060504ea2b03008122c503008123527aa2828171f0494002f010301e8060102418ab5030246a0f02281804af040f940c028385010a2b010248c08515818040914ab2cbe0c0a05d4d4060100410a06010217a3e5
  | 5, 2, 1 => 0x3024183f02287404148a0f940c0c8982008a2b011a41208503050763e02287404240082140c02048302aa0686031004f503008120c59a83028080216d624020605010a0601444180f51203010333f294048091a82140c0c880204ca0611188280f5
  | 5, 2, 2 => 0x1024182c092808120c338494040c0a2ac24a02061cc5a12515808280824a819140c0a2254e28a060502ea02048305212515808120835a80818140722140c090883c08a0206458101250e818044b04287418148a81140c020483d1ea0c3982008125
  | 5, 2, 3 => 0x60501c04092c6c04090603d40c020483234a0206051661250e808123516a87418142681140c026c8d41ea0601464107a50300818148c29e13e020603d40d170a02008a2f01030280853c009b20c07a8180480070f9404c006050cea0204830000f5
  | 5, 2, 4 => 0x1030e63209281804083d16940c020605130a0601210280e501030280316aa84042a060ed4040c0a04c24a0215030111d503009281433a818040c871e952602060501ca92060501c1e50327c043507a80818140a84940d1c0102410a0a0605010075
  | 5, 2, 5 => 0x302418440228ac042a0403d40c0204820c0a7801024181550303028f20228bc12620602140c020605244a060100410045908180409042808120c9004940c8c040cc08a06010323e08503031600e022818dc0204821400060106c1e80601024191e5
  | 5, 2, 6 => 0x327c041107a81844620a03940c620a0211ea7001024180850300812bc04281804091a85545602048203ca0601200103e52809010331f281804d90883d40c0c0b8cd1ca06048d41c04591808120c04283028320231d40c37048301ea0601030767a5
  | 5, 2, 7 => 0xe808020c16ac98181404011526020605010a9206050101e50300812351ca9f40c090401140c020a09c7ca0601184180f51b0081873042830280802495456060102476a02063cc10e8503008120e68282818140729d40c68010501ea064502648175
  | 5, 2, 8 => 0x2809018144ca818040c0a26940c02048391ea06012102808538808120c0428880414078494480906020fca0206021681250e830288702281804090624140c020483154a06468315208501434180874281804240082149c240605010a0206052286b5
  | 5, 2, 9 => 0x15818042a07a9e044020483d4f002048305aa1d010b4663e50300813290728746e090602140c0c0a08408b280103028085030088c0c0ba81804090885540c0c138cc08a78048301004500074040116a01805270a02140c0c5802008a06860509e3e5
  | 5, 2, 10 => 0xb0241808022a5c040c0412540c02950501ca06010246a5c5158740446042808480c3985d40c0204821a0a0a0605010a7503008180f24aa5c560215021456023902410a0601032307a501024183b0928184437048214040c5782110a2f01030107a5
  | 5, 2, 11 => 0x3030285d0228315e080204940c0292020f4a0606051f40450302136330228180409042fd40c0c0a0e55ca0601050ce3e5158193e620428180430060215c6021503010a501203028ab50103028900928081814550494562f0102410a2b03020f4045
  | 5, 2, 12 => 0x1024180800298c0414040f94042a0603c24a0604820080750300813290428186e090603940c22010247ea0631030112d50300994140428081879040494040c0a4b024a06010265608503038663e0228181211040115240c578203ca1d01050763e5
  | 5, 2, 13 => 0x300a54140428183e020482140c023b020f4a0698850100458d808120c042830107a0204943a0c0a19408a2298050101250300828c91f287418731681140c010602008a06010325e0850322c120c04281a5c0c0401140c02048d464a0601024222d5
  | 5, 2, 14 => 0x1030fe08092808193307849456090401024a0645052643e50303028870228000c010401100c8d310301ea7d03008120f501030280e2da8180401060b54c60c040cc08a9f310301012503008130f14a8ac3a020485d4c60c0a05c08a06048302e8e5
  | 5, 2, 15 => 0x300818152228199a090401140c02422001ca02060526e12546050100409281805360482140c026c84410a064f83010c256589018140ba808182d199ad404099202024a06060526a0450300836083d280818730704940006010045a8060605073345
  | 5, 3, 0 => 0x32316008022818040c0a349586020605064a06064e41004503334040916a81818731c8114042a0a020b4aa41202418085060502e8e0928ac0c022302140c02288301ea1d01030293850308804092228193e020882140c090609c08a0611188107a5
  | 5, 3, 1 => 0x300818149f2818448d3102140c0206051aca2f01024185d501030293d092a2818171984940d3c0602008a0206050766b501024ec080928ac0c02079e942c020a0b07ca0606052760450b008120c07a80818140416d40c0c0a26408a060102674085
  | 5, 3, 2 => 0x3008120c6ba808121b04049528140401024a0a4605010a750e830282d022818d0093102146e0c0a02024a1d010302840572808280e1f2874040c0a45540c9f31030baa02061cc1012503008120c1fa808120c042b543a020605006a0601030293f5
  | 5, 3, 3 => 0x1118180809281804f04203940c09060a408a066e8302808503030280818a818040c0a10d4040c0583824a0601030105553c0880409042818040c0a505524940a0203ca0c0a09c081250300908800428bc040c0a0b1404350a03c24a06010241d405
  | 5, 3, 4 => 0x1030280e0928081814074954040c079e824a1d03008100d5280901879042818134304011444093102024a0604830580452803028080c287c2c020482140c0c0a2ac08a06061cc5a045030302808a12818040c0a0d140ce0010501ea02060501edf5
  | 5, 3, 5 => 0x1024180811a8081814162214040c0a0fc24a02048e81012511058040904283028085387940c0c0a2cc08a061b8246a085012a018080928ac3a02041e94040c0a02006a78010246a0f503234c40c0729f40c020483940c0204d1010a06010048c085
  | 5, 3, 6 => 0x3008183f07a81818b40701140c6f0602066a140426c081257280828081f281805460482140c8a0605068a63048301004503008130f1da81a18840a13d40c8a0605086a06010268a0850322818173d2859140c0a05d456020483c24a06060502a045
  | 5, 3, 7 => 0xa0387c0409281804095e0b140c140451c08a021d030283256581804010428ac5414040114a024060501ea060103028f2505030282753aa34040c078494040c0a35c24a0606050723851218418140429e004090603940c024602066a061102410c25
  | 5, 3, 8 => 0x6050ce0409281918144381140ccd010241ea0634008107a50103010b709281819480401140c221282410a06013c1080850300818f31628096a0c040494d4060111810a06011a40208501030283263a808180b0404945606450242ea060102411405
  | 5, 3, 9 => 0xa483028170928ac0c02071e942c02048301ca06110080208501050103e442808480c399354040c0a02024a0206050112550300812351faa4c040c0a0b15240c0a19c3ca061e0302808503008020835a9e004090883d40409060b4d6a0c0a0b008125
  | 5, 3, 10 => 0x303010a602281804090883940c22048204ca06060216804503009280819a818040c0a10140c02065301ca02062bc1c12515818043f3d2818054b0a02140c020605006a06010d42e7a50b3fc18140428081814a504944402041e824a064500802085
  | 5, 3, 11 => 0x4980828081f2818040c3993d52414040f83ca060a0e536ae5030081808a72818040c07c0540c020605042a0206050114d54f8bc040c07a8ac480931021596060112c10a8a048302e125010302844092818040c138cd40c220a03c08a780102418085
  | 5, 3, 12 => 0xe808120c8a2818120c1d81140cb0040f808a0206038f4125340081208092818042a06175542020602092a5012030e608503008020c0729a80c020485d4fa021202410a0604820085a515a84042a04281804730b8f969e060102410a06010301e445
  | 5, 3, 13 => 0x3008180fa92818040ca6021400060605086802062bc10125030302890022818181455011456020483824a060102136335a88901814072818120c0439d4040c1f9e824a02060217a12500018040107201804091a91140c0204d4010a064500896085
  | 5, 3, 14 => 0x3334040907280818140437d40414550f824a2b010a8280f503030f208022818040c338cd40c02048200ea060103028ce5032e0040c07a940480c0a0394c60c0a0e55ca0a0a0207ca750354c18140ba80812350b8494e20c0a02008a000303028344
  | 5, 3, 15 => 0x3088040916280828083a84942c02060201ea2b51808120853c0081235042a342c62060214181404012aaa9715030100450300aa8140428184402048a5418141d81024a06150301e0451580848083d2818040c798ed40c141c8f95ca1d0102418295
  | 5, 4, 0 => 0x3032660f02297c040c3c8214040c4003824b580300812085010302832aba81818149923940c0204d581ea1d01118182d503009e2083d2b2c480c0a42540c0c0a02030a02061ec10125a88901814042874f80c0a05d40c370483052a2f0483010045
  | 5, 4, 1 => 0xad8081814ad281804094a02140c099202008a02460501012537830280809280928140704940c0c3983808a50060501c6c50b008123504280848010602140c023a020f4a061100828155280901814042819c6620602140d59060204ca63060510e045
  | 5, 4, 2 => 0xaf09018140428dc122a060214480c0a02030a0601030e639501030282c2da8000424008210d40601020f4a0601024115d561808285c1f28180409079694f0020484410a0601024195c503008120c13a818040c41a4140c020a03d04a060a21c7c045
  | 5, 4, 3 => 0x281a0480904292818140401140c02008d410a020620010125ad808181416a81812760401140c16010301ea06378246a085012d528080929a0042a0a02140c0206174f4a1601030285d50e808180b16a808120c0a95140d0c048309ea060123160085
  | 5, 4, 4 => 0x3008120c14a818120c4f0114040c0a09c24a020a0207c5b53c030280f0228ac042a0a039404940a02024a5006050106c501031e608442858040c0a3394560601024baa021a820f4125000ac042a07a01818141a05d43a06010042ea06060527a045
  | 5, 4, 5 => 0x6050106c0c2a5c042a0603d6180c0a13c24a02398207c1250311818080228180409a182140c0204830cea0601030e65c50300a00083d2818042a0605540c350a03c08a1d01024105a50302436080228ac04460a02140d5f010301ea02049d010125
  | 5, 4, 6 => 0x31808120c04297c040c3982140c9f310301ea24061cc10045b0090181404281818140701140c220102476a2f01024180f5030088c0c16a818180f3d0114561d01024caa060609d4c0450e8505a3e0228740409060ed40c0906021fca6a0102410125
  | 5, 4, 7 => 0x103028290928180409063254bc06010241ea0601030e6325030301e04132808480c398b540c02048d628a1d010509a3e503008181409a818041407a3d456060483c08a06060507e04501050109b092940480c041e9404090617424a06b080812085
  | 5, 4, 8 => 0x3234c40c162818180b0401140c084dad008a63060507204501030280007a80818143384940c02460510ea06010241c5a5030081208b1281804099203d4a02b1202410a06468301e0450303028d70228193e023b02143a02060b57aa060102419205
  | 5, 4, 9 => 0x17888040904281844083d01140c0204c6410a06010246a29501050643e63aa5c44021502140c9f0106c10a78010241829506038660409281844021503d43e2f0102410a6306520100450b00818144ca8191409064c940c0c042dc08a024a2bc10125
  | 5, 4, 10 => 0x1030292009281804090643940c020485d04a0601030291e50300812351628193e22310214561d0482008a0646832c60e5388081814072874040c169e952e371503010a24060501c7e503008127607a8181814a501140c024203866a090603c08125
  | 5, 4, 11 => 0x4503029320928580409060b1646020605010a06b30081208501030280335a8ac3a02048b540c37060501ea63060505a0451581804d907a81818142201140c02b28301ca061100a660f517988181404280056022302100c0204832c8a2b010241c5c5
  | 5, 4, 12 => 0x31a01208022a48180819879404090603ca8a0601118180f501030280eaaa81810b41f01152e02150301ca061159c120850300960081f2978f0020483d4181416810d6a70010302808503008123599281804090d83d456064f8081ea502383028085
  | 5, 4, 13 => 0x10315e320428180484040cd40c9f310301ca06010301f2d5b48302808022818040c0a9e940c22049881ea2f01024180e501031e60f0928199a0204da15ca02048301ca0606038f40450b030280e022874de0c0a0b552e022303010a02062bcce125
  | 5, 4, 14 => 0x3c030280802280848090416945606010242aa220482008125030315e080228ac042a041e9456060483808a0646832c608538808181404280a1a0c0784940cc5048302ea02060509a6b51203028083f2818183f3d0114140c0a02268a06060217a045
  | 5, 4, 15 => 0x3230280e0229e044020a03d5422a0602008a06010241f6b515b6c040904281812d80401140c8d010302aa9f010301e1250e8dc181404281804099203943a020082024a06010307f6a5030246a17022818056506021404d90603c24a2b01024105c5
  | 5, 5, 0 => 0x3008188322287418148a0115ca020483010a50120501c3e501031543309281845300a02140d6e010301ea06b68081208515a34042a0428081814045554140c3982008a2b010241049515808136c0428095e081f0494140c040cd4ea0601051f43e5
  | 5, 5, 1 => 0x303072335728180414670f940c020483230a06110088c085
  | 6, 0, 0 => 0xe818040c0a0ed8000601032660f5000ac0c09040114a00604830100460303028080201d80d0c01024180e60300a520c0a02180c020605058046030081814079e980c0204988180e603234040c4182180c220498828086000193e620602143a0206050101e60303028080b81180c0c0a022de046
  | 6, 0, 1 => 0x15c01814040498560601024280f60105010171f04999606010302808650808120c0404980c0206020b83360103028082784980c020602c106b600018040c398395860601024180860143418140404980c090602008ae60300818083d5a980c021a830283266180818140704980c028882418086
  | 6, 0, 2 => 0x6d818040c040cd8561d01030281764f80818140404980c02120501c3e6b9818040c0a0218c602060501004665818d20c0a02180c020605011726b8818040c0a02180c0204830108e603008d20c0a02180c1f0103028086468581814040118c606010302808600018040992021404d90605010126
  | 6, 0, 3 => 0x1818140ba394a0061202418086030880409040b580c8a010241817603008480c0a0b180c9f01030100f60b0081814040b180c020602c280861583028080204992e060483010046030081814041ad83a0204830102d6035d0040c0a0218561d010301033603009b20c0403d800064605010045
  | 6, 0, 4 => 0x3009b2091a82180c02060c810336280302808020498000906020081258600818140704980c0c0a03808a760149018140404980c3606050100460338c18140401180c02065d8280860300818140707980c02ba83028086035b8040c0a02180c8a0103028086508740414040f98005012050103e5
  | 6, 0, 5 => 0x102418140784980c68010301033605018048c0a02180c2201050107a60300818140422580c9f010246a086033341814040119860206050101260300819780a021aee0601030280866d819140c0a05d80006450302e33565808480c0a02181814040115c12603228d20c0a02180d0c0102418086
  | 6, 0, 6 => 0xe818120c0401180c029d030280860322828081f01180ccd01030282d6158098014040498a02406050104d6010901814041ad80c02048301015601090540c0a0218040c0a0211c126000186e0c0a0214561d0102428086001e0040c0a03d40c09060201c0460300828081f1f9af21d01030282d6
  | 6, 0, 7 => 0x30086a0c0b8cd80c8a010505a3e64500818081984983b7a01030282d603008120c1c8218a02406050101264500818140b84980006011181808503008120c0717184402060206612603008120c1683980c02040cc7c1260001818141381145606010301c33603228120c0a05d80006010d4280f5
  | 6, 0, 8 => 0x18040c079e94a006010301c336011881814040498040c0a03824c76010302808328499420601030282960327c040c0a17580c9201030280e6508180414070f98000611024c4085000740414168f940d7d0605010046034cc28081f01183a0601024182d60300af80c040cd80c0204832f6086
  | 6, 0, 9 => 0x300818140750180c02049841808600008480c3982140c02bf03028086030081814071e980c6801024280868600818140404980c5f01030103360303028080229d82c0206050112d6030901808198118000601030280e503008120c0431d8a02406050110960300818140407980c1601030282c6
  | 6, 0, 10 => 0x1100812140404980c02062bc280860f858040c0a021800060a021360451581804090a03980c0206050117f60300818141f9e981814040380812603394040c0a0399421d01030283b6000ac0c020483d4a00601024180f60300818141d8118000601030283f5030090614070f98a006b803028086
  | 6, 0, 11 => 0x30090814040398040c0a038b81260300812621a821b000601030282c603228be0c0a05d80c021a830e608600018280e1f01140c02048d42817601030282d0704980c0204c9010176000191a020603d43a0c0a020081260300818140430991a02063cc1012600018040c0a35d40d430605010046
  | 6, 0, 12 => 0x1032f6140404980c026403010336031f01814040118a036010302808603008120c0417180d8101030280860103028390404980c2201024100f6013fc1814040498fa0601030280e600018040c0582143a0601030e61760300828081f1b180c0206052880860323419100401180c0215030107a6
  | 6, 0, 13 => 0xb228040c0a02180c02a28302808600008180e1984940c02060501182650818040c0a3258043a0605010126010301033090798441601030280864b81804090603d8000606050580451203028080229d9420206050106b60e80818141684980c02060518208603094040c0a02180c1601050103e6
  | 6, 0, 14 => 0x3614040c0a02180c02390302808603008120c0412580c0204db018086bc81818140401180c02066102808603008de0c0a02180c02a303028086158180409150218040c0a02024c7603008480c0a0ed80c0287830283b66d81804090602180c92010302808603008120cc182180c8a01030107a6
  | 6, 0, 15 => 0x3394040c0a0218002b0e808120850018c18140401140c02064cc107a6033dc181404011856064500812086030090614040f98560645030281760300818140450180c025e030282c603234042a0602180002048301e125000184402041e94040c0a0202586603234040c0a35d80c0c1c82168046
  | 6, 1, 0 => 0x1914090605d40006010302844503008120c0783980c020605010266035e81814040118a00611008120860323418141601180c0204830640860300b0e0c0a0218560212030103360e818040c070cd8040c0a0c81c1260300812357f82180c02062bc101e6030bc040c0a02180409060501c126
  | 6, 1, 1 => 0xe81804090603da9202060501012649008480c0a02180c0c0a454100460103028082e04980c02ac824180860300828088a0f98040c0a0205a1260e8081814190499860601030284f61581804099982180c0206200280e628019140c0a05d80c0c0a0380812603009aa0c0a03980c020662028086
  | 6, 1, 2 => 0x4b81844020482180cba010301033600018040c071e94001601030280e50300818140422180c02c5050103e6032e8040c0a05d8000634008120856d8081814040498040915030101260103306140404992e1d01024180864900818081984980002060505a6b5c4818040c0a0398a0021203010336
  | 6, 1, 3 => 0x300819100a03992e061b82418086030081235040b580c0206050111d60303028082681180c8d0a0207c04600018040c1f9e9400060103010bd5030081910044b585602120242808603008e80c040cd83a360103028086035e8480c0a02183ae3010302808645008120c0404980cf50103028086
  | 6, 1, 4 => 0x22818140b8494040c0a0215412603430040c0a13d8007801030280850303028080216980c5f0102418086000880409040494040c0a0c81012603090120c0401180006010315e0850323412620602183a060103028176a7818040c0a0218002b03008120e5280180409060398140601050103e6
  | 6, 1, 5 => 0x300818140463180c0c0a020098b60324818140407980c0c0a0e410ae63400818140404980c020620028086030082808160f980c0c0a0200812603009aa0c0a0218d40601030103367b9c4040c0a02180006010246a17503228040c0a5a180409064cc1012635018040c0a05d8fa021203028086
  | 6, 1, 6 => 0x300812740a02180c8a01030291461580818140704983a0611008120864b81804090603980c02a8030280860303028088481180c2501030107a603634040c0a021814060602066046030086a14041e980c2201024100e600284042a0602140c0c0a0389e04649818040c0a02191a1601030280e6
  | 6, 1, 7 => 0x1031e6141902180ce301030280e6010d418081984983a0212030281760300980140416980d530103028086015f01814040498040cc705010126010d418140b84980c022882418086060501004091f98001d0103029145030081814164b583a0645030281760001818141d81140c020a022643e6
  | 6, 1, 8 => 0x501818140429d80c020605192f6603334040c0a0398560601024107a603008120c042b98be02060501012603031e614040118480c0a020081260300818140401d8d40601024280862800818140704980002048301c125013001814040798040906020241e6030d8040c0a03983a021203010336
  | 6, 1, 9 => 0x18de0c0a02140c024a050101e60303028082781180c8a010501c3e603008120c0a1758040c0a022ae1260300818145504980c8d01030107a66181818140701180c0c0a0210e0460503028080229d80c020603866046030081814c782180c020a0207cf6600018040c400394040c0a0201e126
  | 6, 1, 10 => 0x3228040c0a0b180c0c0a0e408ae60344028081f011b2006010302808603009b40c0a02180c02048301e0460303028270229d80c2201030282c60300828081f4b580c0c0a038088e60336418140401180d7006050100460e81804090603980c140405c7c046013cc28081f049942060483010046
  | 6, 1, 11 => 0x49008120c040499960601050103e6000ac0424048214a002120241808603008102d198f9804c806050101260300a6614070f9ab00601030280860e8081873040498040c0405c661263e8ac0c0204821856064680812086010246a140404980c9f06050100463c008120c0403d83a023e03028086
  | 6, 1, 12 => 0x6050106c0204980d240605010046032e804090602180c8a0103029326010302808570498040906020f41260b0086a0c0a0218fa50030081208603644040c0a02180c0234850103e62800818140404980c02060501ca7603008480c070cd80c0206050728e6280901814040b580c02048d4100f6
  | 6, 1, 13 => 0x30081814078499420c0a020081260302418140781180006010d4107a5030086a0c3d82180c0206050115d6618181814040119420601031e60860300848090603d9421d010302817603648040c0a0ed80006010310008500140480c040cd40c020a0207c6b60343018140701180c024a03028086
  | 6, 1, 14 => 0x3008f80c0a0398a024048302808661818040c0a1718000601024e808546808120c0404980c020605076f6600018040c0a09d40c0c0a020088e64b80818140404980c0c0a0b408ae603008120c1f821b12160103028086030081235640218000601250280850300828081d8f983a02060501c126
  | 6, 1, 15 => 0x322818140b81181406048301004603008181416a3980c22060206604603008120c0711180c02be830280860303028390701180c220102410046031bc6a0c0a02180c0206050110a60300818143387980c0206020667e60e8302808168118a006010246a086c981804090602180c0204844100f6
  | 6, 2, 0 => 0x30302808328119740206050101260300818140465583a0606050720460300818140465180cc501024180f60300818140429daf20601030280e6001a80c02048214000686030284f5281a0480c0a02180c8a06020660463c01804090603d80c02060202e7a60b00818140405d80006011cc103e5
  | 6, 2, 1 => 0x1804090617543a0206050105a60e80848090602180c02cc0302808600074040c168cd40c0206050119760103028080704992e06010246a086011d018140404980c02cb030280860300818145482185606010241017603228040c168cd80cf701030280e60343018140401180c620605010046
  | 6, 2, 2 => 0x812350404940c22048501004603234040c880218d402060501012603050103e0229d80006010302829503228480c0a05d80c020a0207c1e66003028080204980d0c01030285c60300818140416d80c2201090120860e80818140404980c0206050119960300a860c0a02180d7a01030280e6
  | 6, 2, 3 => 0x503028080204980c02061cc1012603030280e2e01180c24310302808600018040c0a19d404240605010a7603088040c0a0ed80c0204830110160e808120c0a0b580c0c0a0b41c0464f8bc04090602180c026c830280f603008120ccd0218561d01030286565081804090603d80c02048301c046
  | 6, 2, 4 => 0x30081839042d180c0206020666c6032e8040c0a135800060603866045030081814044e180d6101030280860300812350403983a06060505a0460103028320431d8001d01030283b503032f6140401180c9f01030280f603228040c0a0ed80c0204830104460303028390401180cff0605010046
  | 6, 2, 5 => 0x300818140716980c02ce030280e600018120c0781140c020605011626030084809060398a02b12030280860e80818f30a0218d406010246a0860018c040c0a02141406062c010046032340414070f980d9b06050100460e81804091a82180409060202e126030086a0c0a45180c0c0a02008c76
  | 6, 2, 6 => 0x1030280e020498040c0a0c8102d603008120c043a180c02048302815603008120c0454980c0206050119d603091fe0c0a0218a00601020663e600018040c0a32540414040f824c760300818140704980c9201050103e60302418140701180d7a01030280860e818040c0a13580c22be05010046
  | 6, 2, 7 => 0x50819140c0a05d80c02063cc10f660103028083629d94206110081208615808122a0a0218000645030293250303028082e01180cb801024180860303028081681183a02b803028086508740409060218a09206050101260300818148a8218040ccd05010126030081814073e9800501202418085
  | 6, 2, 8 => 0x300818141931d80c02060502e82601050102d1f049b3e06060501004603008120c041f980c021a830282c61587418140401180c2201024116860300ace0c0a0219b606060501004603024540c0401180c0cc18501004603138040c0a021b3c0601030280860e818040c0a42585e220103028086
  | 6, 2, 9 => 0x3009800c040cd80d6601030280860300b380c0a02183a06010041808615874040c0a0b594606010302808603228120c0401180c02063cc280e60109018140704980d7c060501c04603008c40c0a03d83a0212030284d603008180819a098a00601030289961580818140717180c020a023403e6
  | 6, 2, 10 => 0x740409060b540c09064cc10046030081814043e98000601364180f50103028080204980c8a01024182d60001844090401140c0c0a0c810046010302808093a1b120601030282c60300b420c0a02180c020605010126030086a0c0a4c982c0206050105b6498081814044b580002040cc7c125
  | 6, 2, 11 => 0x193e020603d40ccd010302968600058040c0a0b140c0204038663e603009b20c0a03980c02b8030280e60356418140401180c68060501004605018040c040cd80c020a05c1c3e6000740c02008215420601024180e6490081814040798a0ba120302808628074040c0a0b580c02060501c4f6
  | 6, 2, 12 => 0x15818047c0482180c02062c01004603008120c4183980c0204850108263c01804090602183a0601020663e60300818146702180414190207c1260e81804140b8f980c9f01030280e60e818040c0a13d8a02406050100e60368c040c0a0219420601050763e60300b440c0a02180c2201024280f6
  | 6, 2, 13 => 0x109018140404980c35060502e046030081814046959140c0a02008126030081814076918560206050105c67b858040c0a0218042406050105a611030280802049800e501030280e503050103e0204985606060501c04628074480c0a02181406060510e046010302808091f980cc50102418086
  | 6, 2, 14 => 0x1804090605540c9f010a8180860308804620a02180c0204830106c64b8180409060a5856db010302808646858040c0a0b180cd806050100462801818140701180006048301c0450300a480c0a03980c02049d8c4086030d4180819811b120601050103e60300818140428980c02048d410046
  | 6, 2, 15 => 0x35b4040c0a0218040c0a020247760300818140413d94202060501c1260303028080781180da60103028086030086a0c168cd80c0243024180e6064cc2808020498001601050103e50300a1a0c0a02180c16010241808645008181416849814020605010a760317c18140401180c0c0a03808ae6
  | 6, 3, 0 => 0x300b4e0c0a02180c22010301c33603008180819a3d80c0204831060860300848091a8218560206050640860103106140704983a023a030282d61100980140404980c02062bc101260300818141cab980c0288050103e603008181413a9d80c020483010a06030081814072398002b0102454085
  | 6, 3, 1 => 0x605010040907980c0231030280e6030086a0c0a0ed80c020605011a4635074040c0a0b580cc80605010046468580414040f980c02048a8180f60e81818730401180c0c0405c66046000bc040c0a02140c8a010301c33600394040c0a02140c091a850100463e818f80c0a0218a00612030280e6
  | 6, 3, 2 => 0xd4018040c0a02180c0906020f40460e818040c398b580c8a01024180f60300a220c0a0218a00606050100460300812350a0b58040c0a020d812603008120c0445180c8a0a0202e3e603009080c0a0399460601030107a600030280e020494040c0a4501c1264500818141904992e02048a818086
  | 6, 3, 3 => 0x30081814046a9804d1060501c1261581804090416980c0234830103360001804840a03940c9f0498818086030090c09060218d406010302865665818040c040cd80c2201024108f665818040c0a05d80c0206020f41260b00818140404980c0c0a02008ae60e818040c0a19580c020605011a96
  | 6, 3, 4 => 0x5201804090602180c2201024280e62800828081f04985606010241012603008120c9983d80c0204850108f603008181404239b560206050101260000818140422140c0204830116a617a34040c0a02180c0204833140860338c0414040f9804c0060501c126c4818040c0a0ed8000611008120f5
  | 6, 3, 5 => 0x300818141c83980c027f830280e61203028080907992e060605010046010310614040498565f01030280860001804090420940c090602008266030081808199ad8562406050100460e8181814070118040c0a022d01260300818144381180c020605011ac60300818140b9ad856060130028086
  | 6, 3, 6 => 0x300818083d2898040c0a02025ae6030086e09060219240c0a020081260e818040c0a0e58a05f0103028086030092c0c0a0218a024060501004665819140c0a05d80c020483010296036b4040c0a0218a00612030280860300810331f01180c8a01030281760501804090602180c8d0483010046
  | 6, 3, 7 => 0x31f018140405d8561d01030e6086010302808410498040c0a0202460600018040c3985d40cba06050100460024c040c0a02140c141c821360460024818140407951a0206050108860308804091502180c02420302808603008120c040b194206010246a086000302808020494040c0a02228126
  | 6, 3, 8 => 0x300828081f29d80c0212020663e603008120c044c980cba01030282d603009b20c041e980006062c010045013441814040498040cc505010126030302808024d18000601210280850303028080701180c740605010046030891402048218a02406050107e603089140c0a05d80c02be050108f6
  | 6, 3, 9 => 0x3c008120c0a03d80c0206050720860001812350401141402060501012603008181407171942060103028fa6030880409998218d40606050100464683028080204980daf010302808628018040c3c82183a6801030280860327c040c041e993e1601030280860e81818140401180c8d01031e6086
  | 6, 3, 10 => 0x6d818040c0a03980c02048a8180e6158193e020482180cf701030282c60e818040c0a17180c021d03028086030081235042098a00606050106c6030081808198798000611188280850e818040c0a0b580c02062001c4f6030dc120c0a0219268d010302808601050100e1f049856060136412086
  | 6, 3, 11 => 0x4900818145504980c020605011b160103028085b04980006010246a2d503008120c043d98040c0a020581260e80828081f0498040c0a19c10126030336014040118561d01030280e60300812350a03d8d40601030282d60e8081814168118000a0605010a750303010330229d80c024a05010126
  | 6, 3, 12 => 0x1818141cab940c020605011b46000180414160f94a00601030280f6030081814046cd80c09060202e0460102418f30404980db201030280860322804090603980c023083028086000081814550494040c980501012605018040c5802180cb101030280860300812460602180c02cd83028086
  | 6, 3, 13 => 0xbc8180414040f98050d0483010126010901814071718000611008120e5030081814190398000601024108f50103028089904983a5f01030280860302419100401180c8a7f830280860e89018140401186a0c0a020081260305072081f01180c02048301e7a603088057c0a02180c0204830112d6
  | 6, 3, 14 => 0x33dc0414040f980c0206050105c6280901814041b1804d904830101260308804140403d80c02db030280e60e818040c0a0c99960601024180860e808480c0a0b580c6801030280e6010d418141684980c0204830283f615ae8040c0a02180c0204832660e60300b6a0c0a02180c02060501c906
  | 6, 3, 15 => 0x6d818040c0a0218040c0a02024bf6032340414160f980c020605010be60323404090603d8040c0a038246b60103010330931d80c9201030103364f808120c0404980c0206200104f64b818040c0a03d8040c0a05c24c7603524040c0a02180c0234824180860303334140401180c02060536e086
  | 6, 4, 0 => 0x4500818140704983a0264030280860300818140412583a0601030f20860300ad80c0a02184402060501c126cf818040c0a0218040c0a0211e1260300819b80a03980c0231030107a603008280e1f04980c021203028ab615818042a0a02180d7a01050103e603008120c041ad8a0a11203028086
  | 6, 4, 1 => 0x15818040c39821856060102410656000181814438114040c0a0225a12603050102d1f01180c021a8301c33603008120c040ed80d6e010241808635009900c0a02180c0206050581260300818140431980c0206050ce1260000818140784940c0c0a02009b960605010170204980c02be030280e6
  | 6, 4, 2 => 0x19140c0a05d40c02060501090601030102d198498042406050105c601032661407049aee06010241808603008181419021800c301030285c5010d4181419049856061b830280860317c040c0a03980c24060501c0463e8d8040c0a021819100a02008126158281814040118560601024c4086
  | 6, 4, 3 => 0x186e090602140c8a0605072046011a418140404980c02db03028086001e004090603d40c02ac83028086280281814040118a00601030e6086030302808020e18fa0601030103366580818140404980c8d01188180861581804090d82180c2201024107a60001810331f011542060103028996
  | 6, 4, 4 => 0x300818085a011b1206b803028086010302808091ad80c0204830284460001804091a83d4042a0605010126bc818040c0a0ed92e1d01030280865080818140717180c02dd0302808603009a20c0a13d83a0601030280f65087418140401180c020a0209a3e66d808480c0a02180424048a818086
  | 6, 4, 5 => 0x30302808021f991402060501012603009900c0a0398fa06110081208601050103e0204980c2246808120860e818040c3983980c0215030100f60300b760c0a02180c02066e0280860300812350a0399421d01030282d603544040c0a03982c0206050115a605018040c0a21d80cd30103028086
  | 6, 4, 6 => 0x28018040c0a03980cbb01030280860103064081984983a06010302e3364b8186e0c0a02180c0204830101e60000818140416d40c020a022123e6010901814190218040931030101260327c0409061758040c0a038241e603008198e0a02180c8d450302817603008280e278f98040c0a02076126
  | 6, 4, 7 => 0x3008122a1a82180002061cc101250e808e80c0a0218000601024183f50300819bd0a0218040c0a02112126030301033020498000601050763e5036f0040c0a02180c5f010302808603008120c0b83d80c2406050100463e81804090a02180c02048301c7a603009b00c0a02180c090602008a76
  | 6, 4, 8 => 0x30901814041f980c8a1a8302817603009e614040f98f002048302808603008120c04309804240a0207c12615808480c0a03994206060501c04650818040c0a2cd8001d060505a0450001804090883d40c02060205a7a60b0081814040b580c9f01030282c60322818141681180c02048307e7a6
  | 6, 4, 9 => 0x309404090602199606010302909603008120c07b7980c0c418501c046618180414070f980d510103028086030081814046fd8560601024102d6030081814046f980c02060519d2d60323404090603991a0206050105b6031c4040c0a02192e0601030280e65080818140417180c8a010246a086
  | 6, 4, 10 => 0x8181407049404090602024c76032480409060218040c0a020241e635018040c3982180c02048d666086030082808278f98001d01030284d54900818140704980c8d7f8302808603008a20c0a02183a0a060501004628008480c0a03980c8a01030284d650b6c040c0a02194202048a818086
  | 6, 4, 11 => 0x308804090405d80c023a030280e628018d20c0a02180c0c0a020d80460e81804460602180c2201030285d64b818042a060218560601050107a60300818141d84980cba01030280e603008e4090602180c0c0a0202e8e628018040c0a02180c020605011c060605010045384980c02b8050103e6
  | 6, 4, 12 => 0x300818140781180006010241844503008120c0409980cd1060501c04603710040c0a02183a0601030280e60300b860c0a0218040c5785010126033a8040c0a0218c60c0a02008ae6030302808e1011b82060103028086030bc04090602180c8a010302909603058181404011942020605064086
  | 6, 4, 13 => 0x3050103e022b980c0c0a022d0046618081814041ad80006010246a0e5c08081814040498a0060a0207c0460000818141931d40c020483011a06034300414070f980cec010302808635018040c0a03980409060205a1264680818140704983a0212030e6086af018040c0a021856020602066126
  | 6, 4, 14 => 0x300828081f2398000206050101250300818140471d80c0c0a09c1004603718040c0a0218a002060206612665940480c0a0219240206050101265080828081f04980c020605010ee6030d8040c040cd8a00212030280860501818140701180c020671428086030310614040119860601050103e6
  | 6, 4, 15 => 0x3008480c0a03d80c8a01030284f6010d418140704980c02060201e7a6030081274040b580c02048302e0e60e818040c0582183a020a0205a3e60303028088a01180cba01030280860300828390426d80ccd01030103360103028083d04980ccd0103028176000191a62060214007d0300812085
  | 6, 5, 0 => 0xe81804090605d80c221b008120861580812140404980c8a01020663e60300ae00c0a0ed80c0c0a0e4101760300819630a03980c0c0a02104046280184814040f980c020605011346508180409060ed80d5b01030280860322804140b8f98040c57820241e60e808480c0a03980c0204830111d6
  | 6, 5, 1 => 0x330018140401180c0ce4850100460302418080204980c020605010f460300818141f82180cd106050100460303314140401180c0c0a4c81c0460e818040c0a0218a08a1203028086001e0040906021404c006050640860001818085a01140409060c81012628088480c0a02180dc80103028086
  | 6, 5, 2 => 0x2809019330a02180c02060501c446c481804090602180c02048d4107a615858040c0a021b260601030280860333514020482180ccd45030281763e80818140404980d0c01050103e603008181416a098560206050106c6033344402048218040c0a023401261581804090403d80014040f808125
  | 6, 5, 3 => 0x65874040c0a0b580c027c830280860103028080922180c02061cc10046280081814041b180d6001030280860300818147c02180c02066c0280863c018040c0a03d80c14040387c04603008180819a9d80c0268830285c60333404090a021814060605010046030d418141c81180c8d01030100f6
  | 6, 5, 4 => 0x3730040c0a02180c020a0b41c3e601030100e1984980dcb0103028086e501818140401180c0c0a020580460e81828081f0118040c0a05c1c1260e808d20c0a0b58002b03008107a528018040c041e98a016010302808603009a214042098560601030f60860005804090602140cc501030280f6
  | 6, 5, 5 => 0xe8081808198498a02b03008120860300819630a02180c02bd850103e600018040c0a17540002062bc101250e80818140b84980c02048322008600018040c0a3e940dcd01030280860323404091a82183a021203028086030082839040f983a02060505a6b65080818141d84980c020a038b83e6
  | 6, 5, 6 => 0x3008480c3982180ccd7f830280864b818040c041e980c023e03010336490302808090798005012030280e50300828081f31d8140612030280860303028089901183a8a01030282d60102418080784985606378302808600018040e198f943a2201030282d635008480c0a02183a06010505a3e6
  | 6, 5, 7 => 0x3009b4090602180c020483010de603228120c0405d80c02060501044603364120c0401180c35060505a0460300818140440580c0c1c820660460e818040c042f5b1202060501012628019240c0a02193e2f010302808646858040906021800060103028ce550874040c0a03980c02060501c046
  | 6, 5, 8 => 0x30081814046e58040c0a0202e126030081814071f98040c0a0205a6b6030302808023d9a0a0601030280860300908140713d80c8d01030285d60000818083d0494001d01030286550327c120c0401180c02820302808600074040c398b540c0204830282964b8ac0c020482180c8a0103028656
  | 6, 5, 9 => 0xad858040c0a02180c0212030280e6063cc28080204980c8d0103028ce6030081808071e982c0206050100e6000ac0409040494a00204830101260103220140404980c8a060501c04615828040c0a02180c020a020b83e6030086a0c0a1358000601030288750338c04090602180c22060501c046
  | 6, 5, 10 => 0x303266140701180050120302808528028040c0a02180c020605010e86030081814040e180c02060fc107a60300818140454983a0601030107a60e858040c0a02180c02048301ec466d8180414040f980c02c1850103e60e8081814041b180c020603866126035e8040c040cd80006060501e045
  | 6, 5, 11 => 0x300b9c0c0a02180c02048d410176318181814040118000666808120854503028080b84980c021a830290960300812350882180cb8010302808603008120c07849996060605010046033dd140c0a05d804940a020241e603228040c0a0e580c02060501004603030102d198118560601024100e6
  | 6, 5, 12 => 0x300818140474180006450502e3e5030302808021ad80c0242050104f6030a81814040119960601030282d6030082832040f980c020605011cf6350ac0c02048218d40601030f6086b881818140401180c2201344280e64b808120c040498561d0300812086031a418140401183a0601030f6086
  | 6, 5, 13 => 0x3032ec140401180c0212030280860300a1e0c0a02180c02060505a6b60303028081d81180c8a06050100460300818081996980c020483010a760e818de0c0a0218fa50120302808628234480c0a02186c02060501012600018040c0a2655c6020605010126508186e0c0a02180c0206050107e6
  | 6, 5, 14 => 0x74040c0a0b540c8a01030285c60501918140401180c02060389e33603228040c0a0b58560601030282965080818f30404980409060201c12603058040c0a0399965f01030280860103010330204980c02060501c6c66680818140404980494060501012603024c40c040118d4063783028086
  | 6, 5, 15 => 0x10901814041f98a006010501c3e6000180409060a54040ce9050101260300818140774580c8d01030289960300818800403983a0260030280860e808120c040498560601030282c6030081814041dd800024a050101254500828081f04980006061cc10045001401814041b140c021a830284f6
  | 6, 6, 0 => 0xe828040c0a02180cc50103028086014cc28081f04980c8a060502e12603009b2090603d800060103028ab53c018040c0a0218000601030e62d5010302808850498040c0a19c241e60317c0414040f980c2201300280860309028081f01180c2201024101260308804d10a0218a0241a83028086
  | 6, 6, 1 => 0x15808d20c0a0219960601030f2086010302808538498040c0a0c8101e60109018081984980d7c06020660460300818140474d80c9f01024180f60e818040c0a5a180c09060e410046030081814191ad80ccd010246a08628018040c0a0b180c0204850105a6000180409060b140c240498818086
  | 6, 6, 2 => 0x38a28040c0a02180cf7010241808600018040c0a0554040c0a2a410126158081814041ad80c0206050106c64b818040c0a0a580006060501c04503228040c0a0c980c0c0a020081e600018040c0a2cd7125012030280860ea34040c0a0b580c680109012086bc81804090602194206010a818086
  | 6, 6, 3 => 0x8280e1f04940c0260030280e603008120c0704980414040f8241e6000ac042a0a0214d41d0300812086035e80409060218a0240605010176032340409060b180c0206020f40460b00818140401183a06011cc103e6030081017198f9ba80601030280e6030081808278cd83a060103029146
  | 6, 6, 4 => 0x81814160494000206050ce1251581804090401180c020a0207cae60e8086a0c0a0b58047c0605010126c4818040c0a2658e202064cc280860300818140475d80c020605011d16036ac040c0a02180c0206758280860300819d50a03980c9f01188180860300818140428180c8a01030f2086
  | 6, 6, 5 => 0x313804090602183a020605010f66bc80818140404980c020605011d86c0018040c0a02180c22013641208603008540c0a03d80c0c0a30410046030081814138218140601030280e60605072080204980c2406050101e603470040c0a02180c09060205a04603234181407011856060602066046
  | 6, 6, 6 => 0x3228040c0a03d9ee0206050101260300918140401180c0c040cc08ae60001818140401140c0c0a05c08ae603008480c041e980c9f11008120862801818081981183a06010501c3e60300ace0906021818140401024c7603248181404011942060a0207c0464b808540c0a02180c029203010336
  | 6, 6, 7 => 0x1581804240482180c02060502e8e64680818141604980c9f31030280865181804090602180c02ec83028086ea018040c0a0218040c0a0b424c760300818140418180c020483010c460e818040c0a0b180c0204988180f603008120c0413585e0204830280860303028083d011a42060103028086
  | 6, 6, 8 => 0x300819d50a021948060103028086010241808093a18560604850100460300819c90a02180c025e030280862838c480c0a02180c0ced050100461580818140407980c9206050107e64900828081f04980c0206020668e60001844020a03d40c35060501c046bd0081814040498a00212050103e6
  | 6, 6, 9 => 0x28018480c040cd80c8a010302e336030302808d00118000601024105a50376c040c0a02180c02048301e15606050102d0204983a06010302932603008120c0713d80cba01050103e615818040c0a0ed80c0204830105d60300818140734180c0c0a020082660102418080204980c8a9203028176
  | 6, 6, 10 => 0x28018040c0a0ed8000c040cc0812565818040c398218000601024183b50327c04090603980c0c0a020d81e60300813a2060218a00206050101e605018040c0a02180c0204c9028086030086a0c0a0e58fa0606050100462801818140429d80c02048301109603009b2090603980d590483010046
  | 6, 6, 11 => 0x300819300a02180c02060504e0460308804093b0218040c0a0209a1264680828081f04980c920103028aa60103028320931d80c22010a8280860300818140723d80c0234830e6086e5018040c0a02180c0206050ce0860322818140ba3980c0c0a02009dc6030081814073d980c021b83028086
  | 6, 6, 12 => 0x901814041f94140206050107e60343018140423980c02060501d2d603008120c0428980c0204831e608601091800c0a02180c0c040386604601090120c0404980c8d01031060e6030081873041ad80006010302890501090198a0a021800060103028aa5030302817070118040c798501c126
  | 6, 6, 13 => 0xe81818081981180c020486c54086060506408020498a0063e030280860e81818140b811805a106050101260308804093102180c2201030e6086048302808020499420601030107a65081818141d811814060a0207c046030322014070118007101030280850300a520c0a039804c00602066126
  | 6, 6, 14 => 0x15a840c02048218040c0a02212126030081839040cd80c0204830104f603009fe0c040cd80c020605010d0665818040c0a03980c0206038b833603648040c0a02180c09060201e04601030280e2784980c0286824180866181804090603992e0601030283b603228040c3982180c0206020f4a06
  | 6, 6, 15 => 0x3008540c0a03980097010a81808503008120c1683d80c8d01030289060000818141d84940ce30103028ab6c481818140401180c020605011dd60e8084814040f980006010a8180f5d180818140404983a06010305a3360300818146482180c0234830280e60300ae0090602180c021a830285c6
  | 6, 7, 0 => 0x2f80c0a020081260300a560c0a02180c8a01030280e60300b3414040f980c020a0387c046000bc04090602140c02048d4101260001818083d011400160605010045030088c0c0a02180c02d38241808638a34040c0a02180c020605010bf60300828084d81180c02060501c6b6
  | 7, 0, 0 => 0x180414040f808c06010241814040b5c560601030280832b8191a0206050112d700018040c0a020d6c0003008540c0a02180c0206050100e27b8000c0234830280860032c0c020605010c00030081808168cd800060103266140730000c0c880501004600018040c0a0225ac0000018040c0a03d40006060501017023000040c7985010126
  | 7, 0, 1 => 0x3008480c0a02024e2b030081814040b5ef2a103008181404381914021a8302808703008480c0a0209ae000303028080229d800000300818140728000c0206050101e60300818140401024e00030084814040f980c8d4500818140439f40c220103028087030891a020605010e0003008126206021800060103028081db0000c8a0103028086
  | 7, 0, 2 => 0xac0c020485010c5003008120c0a021c0006010d418140730000c0206050107a603228040c0a0202ee061100818140405dc005003008180819b000040c0a02024c760001924020605010c00508180414040f98a00601030280816b8000c0204830102d6000191a02060501cc0015818040c040cd80c0204830280807b8180435064cc28087
  | 7, 0, 3 => 0x8120c0a02024c0050818040c0a0ed80ccd1100818140438000c02060201c33600018040c0a05c1cc1d030081814040b5c0c221b0081814043818040c0a0201c5c74b81804090605010e06011d01814040b5c0000010301033092a840c020605010127001f40c020605010c00030081814046818000003050103e022800040c0a0205a126
  | 7, 0, 4 => 0x18040c0a0202eca10300ae00c0a021ca02b030081814043800000601030107a5000002c020605010a06468086a0c0a021c0c026003028080938740c020483028087006240c020605010c0601024181404039c00060605010040930000c0204830100f6000740c020602066c00010302832040498001d0300818140bb0199a8a0103028087
  | 7, 0, 5 => 0x140040c0a02024c0601030280816811c00000102418080928000c36010302808600019c6020605010c00158081814040498009703008120c0430191a02060501017700019140c0a0202ec0046858040c0a02192e2b030081814043e240c8d01030280870300818141c82008e00000ac0c02048214005003008120c0430000c020644028086
  | 7, 0, 6 => 0x3008120c0a02008e06010901814040b5ca01d0300818140438003a0601024180860001914020a0207cc067b80819330a021cd42b0300818140439400c0206050100e7000180409060201cc00030081808198118561d030081814043de40c02064cc28087030086a0c0a0202ee0003334040c0a02180cf74500818140438ac0c0206050100e7
  | 7, 0, 7 => 0xe818040c0a0201ce0000018040c0a0b140c02064cc28080938000c023e03028086031a004240605010e00000180414070f940c02be03028080238199a021a8302808700074040c0a02024c0601090120c0a021c0c8a010302808093818440206050101270000818140403824c000300818140429d8000601090180819b0000c0299850103e6
  | 7, 0, 8 => 0x33dd1a020605010e06010302808022b9c000606050102d0230193e22010302808728018040c0a02008e0003008120c040118000601030280e093018040c0a020241e70001af4020605010c0003234040c0a0b1856060103028080238000cf70103028086350740c020605010ea1030081814040b5c01790300818140430000c0c0a0e410046
  | 7, 0, 9 => 0x18040c0a02212c0645008181404239c000601030280e27b000040c0a0200812600018040c0a02024c000302418140401180c920103028080938000c0206050105a62801804240605010e00030084809060218000601030280826b0000c8d01050103e628018040c0a020fce2b03008480c0a021c000003030103302281804d9064cc28087
  | 7, 0, 10 => 0x1805700605010c5050818040c0a021c00060105010171f30014206010241808600018040c0a0209ec0601090181404039c00c30300818140730197402120302808715a840c020605010e000300818f30a021800021203028080930000d7c060501004603234040c0a02024e1d03008181404011c00000300818141da818040c0a0201c047
  | 7, 0, 11 => 0x284040c0a02024c060103028080b849c000601024181407b0193e8d01030280870030c0c020605010c00030302808022b980050030302808023000000604830100450001a1802060501cc000300a480c0a02192ea103008181404380056060605010046000193e020605010c1d03008480c0a021c0c021a83028080938000c026c83028086
  | 7, 0, 12 => 0x1a18020605010c000003028080204940c02048a818140438000c02310302808600018040c0a020caca10e818040c0a021c000645008180819b000a0061203028086000191402060502ec06013646a0c0a021c000611008180819b2840c0206050100e700074040c0a0205ac06450081814040b5c0006010302808473018440206050102d7
  | 7, 0, 13 => 0xc02048301ea060149018140405dc000601030280863b0000006010301c335000740c02060505ac0003008197b0a021800060103028390430000c027f8302808600018040c0a038b8c0601090181404011c000601030282d0730003a0606050100460001844020485010c00013001814040498000606050100e02301914020483028087
  | 7, 0, 14 => 0x15818040c9985010e5003228040c0a021c000645008120c0431400c220103028087030086aff0605010ea103008181404011c002b0e8081814043001b60601030280860001804091503010c000300819830a021856064500818140438000c0206050105c6659400c020605010e00030081814040b580006010241814073019145f0103028087
  | 7, 0, 15 => 0x228040c0a02024ccb0e818040c0a021c00220103028080930000c020a0207c126000ac0c02060501cc06010d41814040b5d42060109018140438000c68010302808628018040c9985010e0003008120c99821800000322818140ba818040906050107a7000000c220102410a000300818141902180c021203028083638191a0206050102d7
  | 7, 1, 0 => 0xe81914020605010e1d03088040c0a021c000601030280807b000040c998501012603228040c0a0201ce1d030081814041adc00062f8081814043018440206050100e700018480c0a02008c0a03008181404011c0050030081814073000000601024180e50001804350602066c1d03008d20c0a021c0006015f018140430000c021a83028176
  | 7, 1, 1 => 0x2840c0c0a02008c0601031e61404049cfa2b0300818140438ac0c8d010302808703008120c0a0202ee00030081814042b9800060102418083d3000a006010302808600000040c0a03824a0001030280809079800060132018140430003a0601030e60866d818040c0a0202ee000300818080b8cd83a060103266140438000c02048d428086
  | 7, 1, 2 => 0x740c020605010c0611008181404011ca006010d418140438000c0206050100e60001804740605010c06010d5900c0a021c00065d00818140430000002060501012500248040c0a02024c0028008480c0a0218fa500300818140439400c8d0103028087000191a020483010c004b818040c0a0218002b0109018140430003a0601030280e6
  | 7, 1, 3 => 0x7404240605010c00010d418140404980c8a0109018140439400c020605010177000180409060202ec1d03234040c0a021c0c220109018140438191a0206050100e70300819330a02008e2b0300818140405dc000a030302808023624a0060103028087000000c02048d410a0035018040c0a0218008d01030280809301914020605010047
  | 7, 1, 4 => 0x5081914020605010e0000140480c0a02154206110081814043800000601020663e5030081814040498ee0003008480c0a0398000601050102d1f3000040c0a0202e126035e8040c0a0205ae6a030086a0c0a021c3a06010d418140438000c02066682808600018040c0a03808c06010d4181404039c0c02120326614043a840c020605010f67
  | 7, 1, 5 => 0x15818047c0605010e0000074040c0a0b540006064cc28080230000c8a01030282d600018040c040cc24c0003008480c0a02180c8d0103028080238000c8a060501004600018440c0a02008c0601030280816849c00060103028083f301844020605011687002843a020605010c1d0300818140405dc00060103028080232840c0206050103b7
  | 7, 1, 6 => 0x18040c4185010c0601032201404011c0006010302808b43000a00601050103e60300818140405c08e0003009a20c0a03980c02120d418140438000c16010302808600018040c0a020d8c0000018181407011400060103106140730191a021203028087030086a0c0a02008e0601030283204049c0c02048302808093801420601030280e6
  | 7, 1, 7 => 0x414040f824a0003009800c0a021800060102418080930000c026883028086bc8740c020605010e0003008198a0a021800060103028084130180424060501017715818040c0a02024e0000018181404011400060103028088a30ac0c0206050105a70327c04090605010e061100818140423dc0c8d0b008181404381804d90483028087
  | 7, 1, 8 => 0x3228040c9985010e00030d418140401180c020498818140438184402064cc280870338c04240605010f8950818040c0a021c00060103028081630003a0601050103e60308914020605010e00030082808070f98000a0300818140431400c020605011097000191a0c0a02008ca1030086a0c0a021d96064500818140439400c020605010127
  | 7, 1, 9 => 0x64500818140730000c2201030280e600018040c0a0211ec00030081814043d983a060103028080938000c9f01024180860300818140403824e0003009b2090602180c8d0103028081638000c021a830282d6030081814040114ee06010d4181404209d42060103028080bb8000c020605011326
  | 8, 0, 0 => 0x28018040c0a02180006010241808515818040c0a02180c02048302808600018040c040cd40c0206050102d6030081814040498000601050103e50300818140405d80c021a8302808603234040c0a02180006010302808500018040c0a03940c02064cc2808603228040c0a02180c220103028086
  | 8, 0, 1 => 0x6060501004550818040c0a02180c0212030280860300818140401183a06010302808603008181404039800020605010125
  | 9, 0, 0 => 0x60103028085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0003fff0000ff00150003f003fffe3aae7fc0ffc0ff031f03fc0ffff
  | 0, 1 => 0xff001500007eab900fce0ff580c780ad03bbe7fff003fff039fe3ff81546
  | 0, 2 => 0xff005503fc0000000ffeafeb40a678ffe3ff18000ffffff031f03fc00000
  | 0, 3 => 0xff031e00000ffc0fffc551bfc0c7c0ff031e03fc00540ffffff1803fffc0
  | 0, 4 => 0xfffc55180000038ffffff1ffc0000000fffffffc0ffc0fffc551803fe7f8
  | 0, 5 => 0xff000003ff8efb9ffe00003fc01540ffff1e03fc00000ffe01503fc0c7c0
  | 0, 6 => 0xff039f03fc00000ffe35f1bfc7157952fd661fff8ffff00fc001bfc00038
  | 0, 7 => 0xfffc751ca7f387fff001503fc0fff9ffe01103580d7c6fffc55fc0380006
  | 0, 8 => 0xff0000fffc00540ff1c3504000e2b800e3aa1bfc00540ffff9f1c0071546
  | 0, 9 => 0x3aa03fc0ffc0ff000003fc0c780ff039f03fff000600fffffc0001838
  | 0, 10 => 0xff031f00038f2be00ffeafc03f000000030a03fc00540ffe0551bfffffc0
  | 0, 11 => 0xffe00003fffc7c0ff005500007000000fffffc000387fff0015e003f387f
  | 0, 12 => 0xffe3ff1bfc00006ffe01403fc01807fffc001bfc0e7c0ff039f00000d7c6
  | 0, 13 => 0xff035f03fc0ffc0ff03aae403fffff0003aae7fffd7c6ff005503fc0c780
  | 0, 14 => 0x3ff1bfc0e7c029fc00ffff8c780ad001103ff80000ffe00003ff80000
  | 0, 15 => 0xad03ffe0000003fffffff03fc0c780ad02190003f1807ad029903fff0540
  | 1, 0 => 0xffe0001bfc7eff9ad02b9e3580ef80ad1fbbe40072839ad0299e6b40eef8
  | 1, 1 => 0xfc00fc0070039ff03ffe35800000ff03ff1fff8ffc6ff03ff00000fff8
  | 1, 2 => 0xffff9fe3fc0c780ad0299e3580ffc0fffc001ffc0ffffd6ff5e18000eab8
  | 1, 3 => 0xff03ffe3ff80546ff031f03580ffc0d6001403ff81d47ffe055000070039
  | 1, 4 => 0xfc0002b400440ad02b9e7fffe7c0fffc601c03f0000fffe99e00001800
  | 1, 5 => 0xad03ffe003800060003ffe3ff85dc6ff001103fc01546ad03ff03fc0fff8
  | 1, 6 => 0x52fc001eb401546ff03ffe2b400478001feefffc0eff9ff031e02b400038
  | 1, 7 => 0x3ff00007003952fc441bfc0d7c0ff039f03ff8154652fc441ffc0e7f8
  | 1, 8 => 0x551803f283fff03ff03fc00540ffffaae403f183ffffc00ff580ffff
  | 1, 9 => 0xd6021c03fff1547ffe3ff1b580d7c0ffffff1bfc0ffc0ffe1771fff80000
  | 1, 10 => 0xffaafffff1547d603be00a7f107fffe35f18007e2b8d61fbee4000ea80
  | 1, 11 => 0x3eafffc00000ff03df03fffe7c0fffc5503fc0f7f8ffe3dffb5b8c786
  | 1, 12 => 0xfc00e3fff0039ff1c00014bf5186ff0299e0007eab8ff039f03fc0ffc0
  | 1, 13 => 0x288e003f387ffffd771ffc0fffffffc551bff8ffc0001ffffc000e7f8
  | 1, 14 => 0xffe3fff80005987ff005500007387fad03fffc000eab9d6e35e1bfc0eff8
  | 1, 15 => 0xff035f0003f183f00fc401ab40be78ff03ffe4007a238d6ff1e1fff83d7f
  | 2, 0 => 0xff03bf0003f0006fffc00fffc0f7c0ad0000e2b40047800fc001f5bfc780
  | 2, 1 => 0xffe31f03ff81d46ff03fffffc7fff900ffaafffc0ffffffe05503ff8d7c6
  | 2, 2 => 0xd6001402b40b778fffc0000007ffffad0218e3fc70000ffe39fe2b7fa67f
  | 2, 3 => 0xad03ffe0000eab80000601ffc0d7c0fffc1500007fabfd6037e03fff1546
  | 2, 4 => 0xd6037e03fff044600e3fffffc0d7c0fffc001fff83d46ffff5f03fc01546
  | 2, 5 => 0xad03bbe3fc0c7b800fc001ffc01546ffe35f03580c780d61f1e03fff0001
  | 2, 6 => 0xff00551bff8f7c6ffe0141803f0006ffe2ddf803feabfd6021803580ffc0
  | 2, 7 => 0x3ff1bfff1546001fffe7fc0c7f8ffe0111b580df87ad0219e0000ffc0
  | 2, 8 => 0xd6000003ff8c780ff035f03fff157fd6ff1e0003f283fffe0551c007c280
  | 2, 9 => 0xfffca0e54bf59860003fffab40eef8d6033e0003feab9ff03ff1ab400000
  | 2, 10 => 0xd600551bfc0c7800003ffe7580ef80ffe35f180070801ff1fff03ff88640
  | 2, 11 => 0xff03ffe3fffd7c0000000fffc00540ffe0551bfc00000ffff9ffffffffc6
  | 2, 12 => 0xff03df03ff8c780ff03bfe3ff81540ad03bb000002839ff1fffe7ff8ffc0
  | 2, 13 => 0xd6e0141bff8fffeff029903fc0000000fce0fc0381006fffc141bfc01540
  | 2, 14 => 0xffffdffab7fa678ff03dfe3ff8c780fffedd0003f59bffffe99fffc0a640
  | 2, 15 => 0x1c0007fc00000ffff5fff5bfc7bfff02dde3ff8ffc0fffeddfab40a67f
  | 3, 0 => 0xff0000000001540ffe3ff02b7fa67fffe299e0000eabfff03fffffff1540
  | 3, 1 => 0xffe055ffff8ffffffe3ff00000280000e00003ff80000ffffffe2b40be7f
  | 3, 2 => 0x12203ff8d7c000fc00000000039ffffffe3ff8ffc0ff03ff1ffff0039
  | 3, 3 => 0xffff1efffffb7780003aa03fc0ea80d6fc0003fc0b74000ffaafffc0c780
  | 3, 4 => 0xffe3df1bff8154600fffffc007ea80ffe3fffffc0e7c0ffe3fffc0074881
  | 3, 5 => 0xffe3ffe0000b77effe299000070000ff03fffc00048810000001ffff1540
  | 3, 6 => 0xffffffff5870000ffe299e003f000000fce1ffff8a678001faae6b7f0000
  | 3, 7 => 0x166000070000ad1e99e7fc0e7f8d61f1ee7580efb900fc00e2b470000
  | 3, 8 => 0x1ffffffc01540adfffffffc0fff9d6fffffeb780446fffffff803f5987
  | 3, 9 => 0x1c00ff580c7bfff0299e3ff8b77eff02dde3fff157ffffeddffff8b746
  | 3, 10 => 0xe102b47ae79ad1e99e3fffea8000fc0002b40b77e00000000007ffff
  | 3, 11 => 0xfca0fc038003effe00002b78a67eff02dd000070000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x76c1ed7ffff820076c1ffc1db07ff1fe04a47e24f800e76f9ffc1d807df
  | 0, 1 => 0x760153b807eab118906003192c795a5269beffffffffe76f9ffc7f8154e
  | 0, 2 => 0x18804003f6df820f89feac6949a67a1fe05f7c00007dfc76b1f7fffdf820
  | 0, 3 => 0xfffffed40000000fffff5bbe24f800e76f9ed41db056e1fec55b81db0020
  | 0, 4 => 0x1fec55b81db07fff893e003e24f80000001f7ffb6ff951fec5ffc6241fdf
  | 0, 5 => 0xffffe0807f817951fe04000768144afffffed79dbe0201fe0553b1dbc7ff
  | 0, 6 => 0xf893e003fb6f800dfeb5f7c62312b15ad966147f817df076c1fff9dbe7ff
  | 0, 7 => 0x1ff07538e6d386afdb7f1abe24f8001fe0512b192c7df1fec5ffc1da07df
  | 0, 8 => 0xf893ff7f9dbe56e0770353b803e2b1e773b53bffffd6ee0038003807ed6e
  | 0, 9 => 0xe013a003ffff820188040039dbe7ffe76f9ffffffffff18907f7c7ff1fff
  | 0, 10 => 0xe0038003e23f2b118906a47e27f820e00f8ac7ffdfd6effefd5bbffff820
  | 0, 11 => 0xfff3e003fffffff1fe0553b807e82002481f7c000004a076c1ffc624184a
  | 0, 12 => 0x1fe05538620154e1fe054139dbe020fffff5bb800e000e76f808000007df
  | 0, 13 => 0xf893e003fffffb518804a441db07ff00000a47ffffffff893e003fb6ff95
  | 0, 14 => 0x153b992e79539b4e1ab7fad795a52691abffbf020fff7e083ffff820
  | 0, 15 => 0xa5269ffc00007dffffffed7e24f800a52699e86241800a52691abffffd6e
  | 1, 0 => 0x1fe0553b9dfefffa536b9eb996ef95e53fbbec8052820a5269bef94dee7a
  | 1, 1 => 0x12401a800302b1fdb7f9eb192c795f893e003ffcfd4e18804000000065a
  | 1, 2 => 0xffffffff7b2d795e537b9eb192c795ffffe697e24ffdfdedb7e57805ea30
  | 1, 3 => 0xfffffffc1d8054ec64b1e57996ef9506481e547f8154e1fe0512b807eab1
  | 1, 4 => 0x76c0080149046aa52699ebffff820ffffe0806241800fffff9e86241800
  | 1, 5 => 0xa52699e81d8054e00001f7c7f8154e1da05128620154ea0028003949e67a
  | 1, 6 => 0x5ad96614148054ee76f9ffc149067ae01faed79dbe7fffdb7f8c2949a67a
  | 1, 7 => 0x1e5400100205ad964137fad7dffedbfe57ffcfd4e1ac84617fffffff
  | 1, 8 => 0x153884d286afff3f5380000000ffffeac47ff1fff1fec5fff192c7df
  | 1, 9 => 0x864a1e547fa15cffffbff7f192c795fffff5bb992e7951fe0573f7fad000
  | 1, 10 => 0xe25faed47f8154ee013a000669106afffbff7f807eab1e65fbed7806ea91
  | 1, 11 => 0xa441d80000f893e003fffffb5ffffe083ffbf7ffffefdfff1dac7df
  | 1, 12 => 0x76c1ffc7fb12b1f89fe0816b65985fdb7f9eb807ea30e76f95bbffeffdf
  | 1, 13 => 0xe017a8c0049006a1fe8573fe24f84a1fe8553bffeff9500081f7c00007df
  | 1, 14 => 0xfff7fdf80000185fdb7f1a8805286aa5269fff804ea91decb5e579dfefff
  | 1, 15 => 0xd88340001db07ff18906002949a67a18804a47807ea30c64b1e547f8154e
  | 2, 0 => 0xe65bbe579dfed6effffe1abfb2f795052419ea949a67a000000037b6df95
  | 2, 1 => 0xdfeb5f7c7fc1d4ee76f9fffe27fab1e01faac462017df1fe04003ffbf7ff
  | 2, 2 => 0xc64b1e56949a67a1fec4083807efffa52699ebe25f820ffefdffe9dba7ff
  | 2, 3 => 0xe537b9eb807eab100000003fb6ff95ffffe083807eab1dedb7e547fc1d4e
  | 2, 4 => 0xc64b1e57ffffd6e07601f7f7b2d795ffffe0807f8154efffffed41d8054e
  | 2, 5 => 0xa52699eb9dbe7ff024806147b0154edfeb5e57996ef95e65fbed7ffff8a1
  | 2, 6 => 0x1da0553bffaf7df1fe055381db056ebfe6ddfb9dfefffc64b1e57000c000
  | 2, 7 => 0xe013b5387f9156ee01faac71dbc7ff1fe0553b192c795852619eb804e800
  | 2, 8 => 0x6481e57ffbf7b5dda359687f9156ec76f1ed41db07ff1fe0573f807eab1
  | 2, 9 => 0xffffe0816b6590400001d7b94feefbc65b3e579dfeab1f893f53a949a46a
  | 2, 10 => 0x640153b1dac79500000a47192c795fff3f5380040800f89fe0837fad65a
  | 2, 11 => 0xfff7fdfbffff820000001287f8154efff7f5b87681000e76f9ffffffffff
  | 2, 12 => 0xf883c003ffeff95e537b9e87f8154ee013a0000000000f897e083ffdf820
  | 2, 13 => 0x760153bffffffffedbf843800e0003894e0806201000fffff5b87b01504
  | 2, 14 => 0xfffffffe9dba67afda7d9ebffcfd04ffffe0801db07ffffffffffe24f800
  | 2, 15 => 0x802077b2d000dfef5fff1dbc7ffbda6d9ebffcf800fffffdfa949a7ff
  | 3, 0 => 0xd88340000000000fffbe002949a67abfe6d9e800007dffedbff7fffffc6a
  | 3, 1 => 0x1fe05f7eff9b7fffff3f410804280007600002ff9b020fffff9ea949a67a
  | 3, 2 => 0x401120037fad000012400800000291ffffffffffcfc4af893e617ffffab1
  | 3, 3 => 0xffffffffffffe7a00000003e24f800c76f0082e20b000076c1fff620d000
  | 3, 4 => 0xffe3d53bffefd4e01241fff807e820fff3ff7f9d8e54edfeb5f7d0064881
  | 3, 5 => 0xfff7f9e8000075efff3f1280030020fdb7fffc000008100000617ffffd24
  | 3, 6 => 0x1fec5fff997e820ffefd9e80920000076c1fffffdfe7a000c0ac69dba020
  | 3, 7 => 0x10064800a52e9beff6dfe7ac64f1ed7192c795076c19eb94fe820
  | 3, 8 => 0x2014bffffb6fd04a76e9fffe24fa91c76f1ffc1d8054efffffdf80920185
  | 3, 9 => 0xc1fff192c7dffffff9ebffdff7efdb7f9ebfffffffbfeedfffffcfd4e
  | 3, 10 => 0x294dae7ae53fb9ebffff820e77fa082949a77ee013a00000307ff
  | 3, 11 => 0x277cbffc1d9077efffbe0029d9a77ef893e0008052820
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 478 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 478 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 478 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 478 then wireAt i else 0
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
  | 4 => 55
  | 5 => 953
  | 6 => 1777
  | 7 => 350
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8423430f34064b6eea749c9e693a398e08a32e3dedd6c9cd8c03d6dd8a23147d48262aaca9b46adca7e7866c9348a17c8961ccbc768b442c1fc036fc049bfc4b9f6c584b7d09a14abb5007da65fbe86a27af42498bc199c94ae7ffc8e5d0bc68d2f3bf587fcfcf48796469d845921827d02a2b67b2b44277855794b739a04da6e518f0769815f8a6910afff6245c97f5eccfea65a20ddb458a931da54adb7e553102b5251e8dbd64e091374441506e944052930400386bd3d979aa43c4086b03aeb2ead3599e3ad27c017da22caf27e169983bc0964c278013820cd
  | 5, 0 => 0x128d72bb12551c9311f8ae2e1161916311548380114c03a010fa012f10e473bd10af4ffa102861ba101af451100cb0bc0f300f710ef1df6b0e8e852b0e524d070df3a9c50dd64fbe0dd197230da269520c94a4800c712aad0c3ac9150c39d32b0bd2f7590baf0e790b23c34d0b1f2fca0a8768a10a279a3b08f047f808d8769f0890988f0873633a0871e9ba08075e120806fdc107c2237e072a9eee0673b0ce064c67ae064ac26e05d5cf5e05bc3f24059748260484c5db03fe57ff03bef12303ae1a7f038bc53802ff9af502d39cd502cab1ee02b77626028066a6025dc5c70251589d0244bc9901f6885101e86cb5015654f000541227004cc02400391160
  | 5, 1 => 0x21ddbcfe21bd1f102199a3bf210fa6ef20f84b8f20dbc1fc20b0c5021fcf3f511f16380d1efd050b1ef6f8651ecb2baf1e3ed4931e150b421d85073f1d5fe2611d0d7b201cfb4ef21ce357ca1ccc9c2e1c356ecc1bd5f2da1bcbe60d1b9ecde71b8460f61b45cb371b28fcef1ae126f51ad879271a9cb0b61a2a0b961a166b8119d5b5ea19d5588719d4704319cd888319ab081c196d18a9195ecc8b191ef3ca18e2dfc618902f07181f963117a2912216a5b83c167b6c8c15e0b84215b065b215a60354159d674015586b4d14e17f6b14d97ee714bcdf991485fcff14779be213ff38a713a2a15a139e8abb13906be1137692ce131d0cf1131397d512b68688
  | 5, 2 => 0x363afd1c3610e05d3610233435814d79357081433547be8734c76a0a33d9cda833a02fbf337649cc33752c43333f58b333337731330a91e832fc67563263e089325c579a321c7b282f7741842e84b78e2e27346d2e10e5d82dd8b5212da30b6c2d917d582d57fd142d24ee4e2d10a47b2ca7ac082c4578412c3e36a72c126c032c123da02ba6ba9a2b8b1f332a8d5bb929faba1b28febe8f28f7e97628e308c928bf11b628908be9282927e2280bc1a527c8468427b9bfe1278d35fe26da92c626d1f40e268d6d75261df1e125e942c725793304253d3cc7251c46042515df9724c0aa59247e61e7242643192325066823234472226b0f0522529dfb2210e8e9
  | 5, 3 => 0x443da54043ce883c4393fe1242f79b5f42b1ba1642a5ccb2429830834232488242235cc841fceb0f41f0a53840def64140bfbcd540bc53984070f6f34041f0c9403dcb08400610f13fc1c3783fa539e53f9c86d23f6496473f10d30c3f0a5db33ed1fd943e5bc44f3e4de2e03da161773d88b0413d6e5e6a3d68d77b3d2807493cb3caff3c6c4e583c41946c3bcfa4bf3b2b633f3b0b79223af9cef93ae3e8ac3ada0c6e3abec3053a8cb3db3a5bd9793a08ec9e39cd76f139b31a313977adbd3973e944393f003d39334f3938f3837f38dc9ae438bc4f4538b99a4638b90ae838930c33382f619d381c59b737d7c40e37795483370c5b1636b596153667b8b2
  | 5, 4 => 0x550d7fce54ffbf4254b6fc80549e9a5c5493d87754171fcb53f9558e53bb1ec3538d506651e5ec7c51d941e151be0d1351bccc645193853b5125cf8350d2d4e25041d6d24fe7760d4fd3f2874faf070a4fac029f4f8e8e404f8e5b594f6731104f307b764f2ff20a4efb926f4ed383dc4e8221ab4e759d1a4e6d6a054e6195274d8d92be4d2dcd814c8ec1674c70e2c34c6ed28b4c1ccbc74c0c080f4b4dcd364adade164ad8c72c497edb52497a1ed14945ee0e491436d048fdad4347c46cc847b3e60747a3170c4799a1f047895471472e25f746dca47746b2eecb46764d0e45a4e16f459f39e5458f874845800b4a45662dba44f1175844ad522c4441acb3
  | 5, 5 => 0x67ddaeb96782717166fc433565fe690465e5ed0a65893fbb647a3b6b6471a6b0641f6a1663fd4b9f63c67ba463c53abd639051b66344e096630a5c6162868bef6246bd9961fb1e7d61f99b7e61f821bd61312d65612db6236123fc82610a5f6860fbc06b5ff5f49b5fe07aa85fda0a6e5f84236f5f80e6155eabf4be5ea91dfd5e2e0e305e2782f05e0bbb295dd020605ca761985c3d6f005be893865b6173a15b4080625b1455405a9662035a5a12855a370d0f59dc1f3c5980792b59720a7158e9719658a222a75822529d57c72faf57b370dc57af030f57954a125750104b5735c4745724440a56f8fd8156cb415e56b0eb005674c9ae565fe3295640c0b1
  | 5, 6 => 0x785e46d8781a8ac3781a250a77ea0ab377a64943779f9ea8777f1efa772bd6cd7728930476ebca86767a5f40761988347618c1107608016376052b3a75fba605759f1eaf7569191b75249fe17513bf90745f33c1744372c274092f2473a16293739c5598733b82197332371a7328194e7321e0de724b4d5472468aca717fc771713ae1df70f2eff0707d3aed705f695e7025f9456ff632e86f9eeae06f4268d16ef8b0696edcf2db6e20a2916de086066db928d66d3f15036d1323596cf71e2b6ccdf38d6cad7bfa6c0e0aaf6be4cf926be375cd6ba26b566b0137bc6ab29c8b69b5a9046996bffa6990c2e2698e0d3569383ec068fd7e786827ab4367f7537c
  | 5, 7 => 0x8c5618148c4094108c36f1728c1936e08bd61a668b36f51b8b170db18ae482fd8addaa108ad4fafd8ab6c2ce8a4bd9be8a140cfe8958e7ca894bb36588e4ab8088d90502888bca14887f5fa9885a3acb884b20b287f2792287d841b1877a5a8f87231e20861a36a8858e97a18547d22b8536b9fb8459204283f7b9de83db6e5c83d9b91c83a540e383321eb082924d6a822c65698228c8b1821f53958217328381d26203810ccc0380f3cb4e809b275d801464187f95d5887f7f20ae7f1a58007f1653067e72e25f7e2582297d0cd4567c1ddc427bf28e157b42d40d7b2acea17ab1f38f7a978f4d7a93284b7a20643a79ec51b07977217379404e3078d56162
  | 5, 8 => 0x9d9640259d87e7f09d796ac79d7332579d7091849d19ac509cd919da9c9c9ecd9c449a469bd389e59bd118ea9bb367c89b371d1a9af35b7a9ac1e6ba9abdc0f99a96daf39a7dc76e9a17df6d999fffe4998a53a4989ce8d79871f40a9838f87b9822e94497e61f5297c14c96978c303c9785e30f976f6fdb976474d296baf38996855cb195e511e895de93c695a3099b953c60c294f4b06c94d532b19461d0e194519d4593f241e09327d44c930c9c469238b2c3922f10d6921a3dec9201709d91dd5c9591d5c1f090ab5b5e9095afed906e85c18feb91488f3774c18e96a0ec8e59c3998dcd68328d7250818d3e900b8d3645e68d1f65228d1575518cae0b1b
  | 5, 9 => 0xab87eba6ab19ee5dab0d4685aab9ce2aaa72c92eaa3c5ceea999ef87a96046e3a945778ca941d0dfa8537a75a7fa5f31a7f05cd3a7bc2e1ea7a79842a7282829a7130c81a70c652da6ee8b97a6ed210aa6de9af7a6d3b7ada6c65d3fa69a4794a66a8137a651ab36a6267871a50e0bf3a5034508a4e8e0c6a490e2e5a470de17a4599ddaa4198949a3b2afcba3371da7a2c62570a267b8d2a25222aba24f5adfa2082316a1d7e680a1afea60a1906916a18c8717a1819f15a0f5dd52a0cbb0b9a0a47151a0851588a077408da0711f52a06ad9ada0588039a0434265a03cdfb39effed109ea51bbb9e9409809e8f04729e82fd449e16ccfd9deda7119dbc1cff
  | 5, 10 => 0xbd52134bbce044e6bc9b8d81bc9049dfbc60c64ebc487b7abc2fae51bc284803bbd012cbbb9fb1d2bb0e122fbabc394aba2a4a74ba1b872db9e7f7cbb984d029b908786cb8bdc1cdb84db20ab82b4afeb81ecfa0b770b69bb72c6e29b7285fd4b70f3639b6d87b07b6976cceb65aebf7b5fede62b4969cf4b471e97ab469d263b4622b7eb44531f5b3d68d38b38f7a6bb33998dfb333bc06b32d23b6b31ab2d8b2e69389b2ab8c44b1c9bcb1b1c6c066b1b90ab0b1b7225cb12f1888b063380aafacc69aaf8bd2e6af37fdaaaf341f39af1d9968af1c1317aebdb845ae8e567cae335bd2adee537badebfbbaadea16fead95d69dad6018d5ac92ff75ac85e15e
  | 5, 11 => 0xcdd7bbaccdbeb27ecd6b09c2cd411603cd39c9f0cc79bda2cc5f4e86cc5ae438cc40ac2ecb8c780ecb722e53cb71e4d5cb498100cae38594caca33aecabde411caa75e71ca7e7866ca201100c9dea0efc9d0813cc959e2efc8f62b11c8ed4b0bc8e055ebc8b8a281c8ab600cc85b6616c831c481c7f27285c7e69db5c7ce52e1c7c1e2fdc773b48ec72f220ac6f83debc6bd5995c66e2efac66366b0c617682dc5c7cdadc523a2ffc4ce11e8c4b3933cc34ce748c32c3b97c31cab07c30c5d61c2ab95a0c2788669c1f28045c1e36d3bc1a9de49c1a56f3dc0b4d6c1bf96e840bf55ea1abf53a9f2bef96b9ebebe568ebebcd173bddc8d81bd8b7666bd76effb
  | 5, 12 => 0xe1191c42e10ba3aae0f7b15de04a6857dff191c7dfef7028dfc7c81cde307c6dde0768a0dd8aea58dd4626a6dd2c5e51dd2352b7dd1cdf7ddc9b5eb6dc314afbdc0873d5dbdc5494dacdbff8d98b59e3d96d9faad94ea49dd916ed00d8f0e129d7becdddd7b16a4ed6f8ebcbd686d6b2d552daebd5037913d4fece92d4a8200cd49fe70dd49d9112d47d89b0d44d339fd4268c8ad40a8e74d3f9e05ad3ebdf9fd38b2ae7d37aa47ad364f856d33d4049d33acc35d322fc32d3229a7cd2a494d3d2403858d1e23a57d1ca4b0cd19247afd15e700ed1363509d1250926d0617283cffea1f3cfdb4f3ecfd8195fcf2caff3cead46cacdf9046bcdde36aecdd8c321
  | 5, 13 => 0xf27cdb11f259368cf254a2d0f1df7281f1d33748f1879c22f0f96070f085f5ebf066d4f3f021cdc1f01a5ccdf0150e22efce0d66ef8018adef5ae149ef2a31dcef207daeef1bc730eedb8b61eecbd261eec8ee78eeb35c33eea19148ee6cd44dede504eaede184faeda7ca3ded8d6668ed8a31eeed3b086ced1501b1ecfa0111ebf878cceb9264c1eb86b05aeb0a4057ea902df2ea551263ea32783fea132764e9c1cc33e99d2395e96f1f77e9140821e7068214e6d01758e6992cd1e69052eee67a70c3e5b1879de5a2138ae55797bee4b4aea0e46cd8a6e4524f3be40a24ece3d621a2e37b44b0e2c5486fe2b2f8d1e2af9b60e2630d46e1b315e9e1570914
  | 5, 14 => 0xfffd138bffcf8b1bffb7171effb61d35ffb48858ffaad013ff6a7960fef98408fef1fc18fed3b5edfebc9428fead6d16fe6dc03dfe5b9c9ffe568b57fe3d3118fe358edcfdf8ba3dfd6bf6e3fd296940fcf3a2defc881907fc691ee0fc3e7a74fc3c1bfcfbb310b7fb97f14efb959e4afb878682fb27e18bf9b4d14ff9974d1af9428318f902f335f8d8e1a2f8853079f847dbedf8290d25f819bd8cf81003f7f7be3daaf6faaec3f6998661f617c8c6f5f8dfbcf5dedb67f5873092f516d0e4f4f8afeaf4eb6830f440b620f3d9b40df3c5a933f382e2a6f36708fbf333b5c6f30bcbb3
  | 6, 0 => 0x95bfb51090f6918090d6eb408e4a383087b0db00871e9ba086945a30839891f080ddb3707c0faa807a7e0cb07a337bc070c614a06ca58fd06c2d0250696a89d06851869067ebce30663b0240642b82606345db505f836bd05d9187d05b8196305920706058920430578eca70575ddce0517f4bd04ef4e1e04e68f9104ba366c0496729d0484ac0e04784b6d03d1223d03c88ca103732ac503700457035f4dfa033806b00336d243033350e50325436803110f500304abf702f8062202deea220292e66d02929a920283bb61025ecd3c025dc5c70244bc9901eff17a019d2ee60166476d015d8e5400f7b9a500ec9e3600e9e49100b2a15900548321001d64ce
  | 6, 1 => 0x13195c25130995df12b6868812b3d67912b1852b12a8ee7712a81bdc129dfe451288ee2a12564ce21221781d11f3001b11d18ee211ac64ea11929912117fcf9b10e9d43d107734ac1070a54c105d547310513b2f104f345f104bb8b9102cef5f10273c721008f6b60f5d0e780f28857e0f0d163e0f0bfb1b0ef61f850eeeef0e0edcab7f0e97e0e60e5bc2b20df3a9c50ddb4a700dc07dda0d6be9a80d59fc0a0d40b0f40d1e92700d1bbc8c0d01e4d30cd5b6210cc8b49f0c8745c90c4d842a0c230a090b5d31930afd82840ae321810ade87150addd8b70ab6f2dc0a9f88210a8d7b1f0a2eeead0a09a3300a03e2b509c39a78099e2858097b66250974d4bb
  | 6, 2 => 0x1c9ff0f71c6da9191c64bfeb1be11d8c1bdb576b1b984aa91b716d8c1b5ea4c91b578f6c1b55d9db1b4ac88a1ae9aed11ae49aed1a048a061a017b3719c0731a197de8f8197366b71949af1519435912191b5bbf19142d2018e7cd6b189da5cf18907b5418902f071867c24b183acace17e1c8d31792c8a71791d0991773a969176c4b5717544990173153cf171bb45e169d800b1696fe4e167f9671166c11a616458e30162a946a161ced5415fd83de15fb06b415e753a615b8324715b1772f156c1b60154f72301540d8ab14e6517814b338b4148d04a91469b9c61463a74f145e6d09144eea6d144dd2371424f7351406f3c513f52d3d134998b91337f341
  | 6, 3 => 0x25aee3fa25a6262e258c480e254f218d2549b4ee2515df9724ece7ba24b42ea3249be686249b183d2460e8412442023a24298d69240de2eb240d8b882404385c23d2dba623bafcd523a1d14b238e3d47236f827522f10c1322e05a1222de71be22c5a1b522b77649226b0f05222e1960221681752200a8ef21ed36e921c6893b21a8620b2180da6d21773b2e214bc1e12104986a20fd10f4209a6ae9205f4d0c204e41f820462c59202fbf561fe165191f8726571f55dfec1f3338981f223a661f16380d1ed23bd61eb56a3c1eae7a981e939a471e8bef141e69702e1e59afd71e33f1491e29e5df1d7f95801d6c0d851d368f5a1d2a299f1cd6d2541cc7e2d7
  | 6, 4 => 0x2eb518e42e9a8ca62e578baa2e307bf72e2fcfe22e0794482dc155d02dbe63ba2d72cfbb2d56fdb32d2c60c42ce584b82c9fc7a72c9d616b2c5e954a2c56ab272c4f21532c4520992c3561912c0bd98a2be4164f2b5199d62b28158b2b25634e2b0f472d2b00d0ed2ae8b2d22ad7de112ad53dae2a7c12ed2a4be9df2a0db92029d57b0529a354c3299c708c2956f308291f354b29141a6229062c1d28f3123128e3a9b428d75ccc28d54e4128c0a7b6289e87ba28526206284e892a2806214e27e2294927bebc3027bad9f227b9bfe1279535542780e5cb26d4a99926a62d4e267fe363262f66e0262e66162610100d25e1205725d2f9d425bdec5625b71e3c
  | 6, 5 => 0x362339013618cef13609956235f3e15035dae29e35d182b135c5a12f35a1d554357b66843574b175352f2a30352342d83515593b34fa32fb34f8b46c34b5192234b0cb8f34a462df3498462a3458dffc344d7aba344cfe7a3414ebf1340a509433f0837b33be143a339fd5cb337939623343e39a3333773132f3ca5832f3a6de32d3405c3287c0293253068532519b95324725033235091b321bd09f31faa9a731f5e56f315e8b56313b98a831255c9e3122761d30e9a17930c2261730b117c630a12d1f308f182f307af954306478043020bb00301dfb693014fc942fe39c9c2fd29bb12fc72f472fadeba62fa473fc2f9634912f2115aa2efbc28d2ed1494c
  | 6, 6 => 0x3fd749383fa539e53f6e5bb03f5d635b3f4a3df73f1826db3f04b6753efa01d13ee601e03eb8e7b73e759fee3e4f75373e49a4933de06abd3d8944ba3d867f143d67fb903d4075763d3d24ed3d0117cb3cf96d553c94afaa3c7656ab3befb2603b4fecb73b2e37d43b1e5a1b3b0b22843afe8c843ada0c6e3ad271c93acc6e253abfd7ba3aa6b79b3a07545339fbe7e939c572e839bef12b39ae5ff139ab209239a98732398e074e396c74f2396c5471395e67b739589ce03938a8d5391c7cb838e9325f38c0c70e3830ff1d37f60e7237d313a7378ab61237831b6d37813ffb376c07f4375e32e03759a6f03758a0b83739994c3654ea32364af261364724a5
  | 6, 7 => 0x4bc6e8d04bb75dea4b64397b4b0b41fd4ad7f59e4ac220864a50a71f4a3e3c6249e3e5ff4975830c48f1aba648e61d3f488542c24818da8f47a3170c4799a1f04788d3004784b64c476a423f4719465e46f2fd0b46a7f74a4656db68463eadf0462f84f646261df445ccacdf45ca2aa3454c0a15453ca481453969144535ec664517dac84478d07444686d62445890b94436478f43f9deaf434d718b431ade2a431901b142f19a6e42ec4af142e8a1c542da884a42d705b442973adb428d0354423a5b29423763e34220337241d1188c41caecdf41ae5c7341a49c8b4188c1e54182a54840edfcf240bec12e40a33cfc407e1a05405e82373ff7a8783fdc38a0
  | 6, 8 => 0x544d4f7b5425af39541ed8c053fd9cbd53b9c923538d0378538c6ae15387c6b6533565ff52ad0c84524d9331520444a35200147151be29725193853b5181ed3f5171b7b950ce08e550a7330d50a60a2b5080b85950746e07505e32f45051f028500a7aab4fe384424fe314354faf070a4f887b6f4f6731104f28e6a34ee958f44edb48364eb239ba4e7adee24e7173124e4baecb4e19270d4dd79d914dc7e76c4dc0d3ee4d9f0dca4d8d92be4d86df324d8640f64d2fc3374d23afea4d0a25b34d08c7c24d0299cc4cedcc664cc463694cbb10bc4c9f68ef4c8880ec4c71d22d4c7126934c67d2ee4c5fb0ae4c52d1e34c25c57e4c17dab44c134d964bd22be6
  | 6, 9 => 0x5df775df5d3e4bb25d0363f15ce091215cce308e5cc8b9795c865a945c56672d5c4f4d8a5befb5145bb39c3c5b3607505b0f668c5ae5dcc15aa3dacd5a787d585a6ef1c65a52c6e95a3f334d5a3d037f5a1964a059fe025d59f6b9fb59e8fc7159ce329359c346e2599be9b2596861d95968176d595f6189595e5af258f75aed58e6f25c58c905b058c15e0c58a222a7587b685958618538580fb5335809953c57f58c9057c0103057a841e257a41dad57a2a2bc57889aaf57715f43570257cd56e967bd569c8b9056832b8c5673f08656664a6855f5284855e50f0855e4566e55c6356e55b299f755ac9802556b85ef554f6acd550d7fce54ea5b3954985157
  | 6, 10 => 0x693f61486937535968dd3d4f68c5e9e4689bf8ba68548ee6684ee990684073cb67b2d6bd67827171672e18bd66d7558c66d4d2f866961f43666183d7662bd7b865fa337065e0e92a659e1c4b6583867d656abff26501036f64ecbd9864d1159d64ce36b564b538e364a4ca4664a41e316464de7f6432baff63fd4b9f63fc720b63da273963bda5ea639c9e6363534e51632c138f62c36fa261d8d64f61c0daf561af84596160fd106154184f612db62360c0382e609a90756095c1b2609487d060627d4560439dfb603fd900603956e36029e0ea6011294e6010bedb5ff03dda5fdbb6be5f9423af5f4013645f12d6095ef024185ef01b2a5ec2d7795e2e0e30
  | 6, 11 => 0x70bd1c9470909a587080afd07042acf36ffb054f6fe9a6886f92c96d6f8f97b16f89a1c16f82ec016f367d346f2ed5236f20099f6e9a9d966e5dbf0a6dfd2ce96df9f35f6df881726df25e8c6dccef076dc50a586db6b3716db314ae6da3b4166d8d57066d5a53076d58f2016d3f55556d3f15036d39f33e6d1f6a6b6cf60dda6cda53ae6cbf40b06cb92fef6c7935176c4f94846c4f30ed6c378b826c12b7dc6bef31f66b8784d76b6e814a6b18b12e6b17bd386ad94e756ac5ac366ab9cab46ab335c56a75b3fc6a735ba06a69d27a6a54aee36a4fc4256a3262896a14ae516a149b6f69efbea769cb0df869c608fb69bbe54869a14e6c69478eab694132df
  | 6, 12 => 0x79772173792fe1c678d3a66878cf563878ae8ddc78abb23278a547bc78848e68788001d478147fc577d957d077d8523677b5d474778f0ba9776eabe077330f7d772b8d68771a614f76fde26376db952e76c323a676a966e376a7fdce767716f7767564057627cb17761988347617c20e761754db75ff193a75d4341275cd510d753b0f24752d3606752947177525a761751eb6f17504223974e8015f74e1753d74c0f6df7481998e747db2937470036073eb4b3a73eaa06273bb450c73a7b608736c0bfb735aedcc731dd7b3731d9bc07308fdf9727bc01771d80282717627b57149d4f6713d99cb713d10907130a46c712a8d65710bd29e70dd6c9770da9bd7
  | 6, 13 => 0x82b2d6b1829619e2828ccf4c827ee24d8270e16c8261afec8260d1708243af018227ff8681f6ad4781f04f2081d69f5c81c7eef281c2b0bc81b3d79c81b182ff81788a918118530b80af5cd18099dd2e8033d1dc7fd3d7517fb829597f9d8c6d7f875d137f1640d77f162ddf7f0420dd7ecb07137eb2bc3f7ea9835a7e4cfddb7e33855d7defce0b7dd934a47dbbf3e27da1c2f37d809bfb7d71fc967d674b5a7d5298587d3134ca7d1d04f37d1a010c7cad49567c8480f57c6ca7c67c4446c97c0e738a7bd1b70d7bb5b46c7b72526d7b4ee99d7ac68b0c7abf87967a61f4577a2aeb8a7a22dde879f6bace79ec37d579d9cce879d2f99079cfef9c79c45053
  | 6, 14 => 0x8c305f5e8bd61a668b967e3e8b91934b8b766b768b703d3f8b53ba8a8b2dd0538b1189a78b0f0e208afd054c8ae9c8388acfdfff8a9281028a84cfe28a6210548a2025558a162a828a0bf74c89fc36f689c874a889a0e2df894af97989360db78924a1b68919d8be88c9e08488c5902b88c1c1b2888322bd887f5fa98861c4d5885a3acb87c94b2f878089a38765ed6c873d1d2386e0acd486a1606886981ddb86716164863d0f8f86327e638626eb7585fc5d0985a091e5859a2d40855da74385268809850ae46f84c7e0ed84c5da1d8402694883df523383b67d78839f2b3c839a8d86839453c9837308228338b1b88320c26b8313b73e82fada9482ccbb3b
  | 6, 15 => 0x96334bec960b80a895c75f9895bfd2c395b461b3956c15ff956a02a795646979950771c094fe2efd94cc472194c2b52494b988849498c35a9487764e9483b40294580ad793fd2d4a9398e0249387205f937b3edd9348e194932c0ffa93173b5d92ed4ba092e46e7292d27d9992b4184b92b2051092a4d7e892967d77928f8dbe927b3e35923bd70691c3320991ad2c7691a5913791a0bc9e90c370b7901e47c78fd54a878fd3afd88fc0962a8fa338c98f9a5f5b8f82ab368f5b40ab8f50941a8f3c5aa48ef61bbf8ef56faa8edce8648e8b1e028e878f0f8e8731c38e6844648e4314e28e1bc80b8d2f93368d14c11b8d0173dd8cefa1af8ca00cef8c675425
  | 6, 16 => 0x9fee74229fed01919fa9b9c89fa1db069f9ebb499f7e877f9f5f58909f4e83cf9f08c4f49eb8ccba9ea2b6679e99dd669e2758879e19f32b9e1510ae9e13164a9dcd98c69d7cd1db9d5eda219d5a4f729d4bf3ff9d4921479d3ca2d59c4c4a2b9c43ad669c35f1129be6aeb59be1e5189bd872909bd58d479bb4ab1b9b503fd59b383dea9b2f12d59b2987329a8154dc99cfb3d099c05aac99b6702099a5b105992ad4619911a10698ffa69b98f543ea98d8949f98bc47b1989978c6987a51009848ddc1981e408097b096a997aa50c997a18fab97526026974979bd97109229970c960a96f9cd2496e9d2bd96b4274f96af805e96a08266969ae38d96648c29
  | 6, 17 => 0xa98a2c54a8fad4d3a8f567c7a8c42078a86bf23ea84eabcda8398aa7a8225fb3a81f03bba7b89cd3a7b6aa4fa7ae2369a7a7eaf9a7a3a5dba78f0814a77f607fa742fea4a70bce57a7061d52a6d1576fa677c3b4a6406267a5d11e0ba5b4c229a55f001aa5300429a51dde64a517d2dda5034508a50043dba4fde125a4e03e80a4d30957a4ce50bca4c8b70ea4680df7a44ef804a44d0fd9a4343ebda3f496a4a3cd4050a3ae418da3817cdaa3650b98a3368cc4a30d4d41a2fd03aba2df275aa2a6acaca25fa3a0a23f864ca2003086a1db5db7a1b3eeaca1a57486a1992d74a18718c8a18460f6a1609fb8a144b377a0ca32eda06ad9ada034879d9ffc183a
  | 6, 18 => 0xb1d1db1cb1a00b27b1996a4fb19878c7b162c6d1b157e592b1474698b139065ab12d6053b11ffd2cb10ff66fb0c3d634b0c24ebbb0a9ddf1b09f39d9b066581eb059e5b7b002d1d9afc69275afaef8bcaf8ce8a0af753242af37fdaaaf19960baf059accaebc3a59ae8e567cae08a91fade2fa2fad9fdbb7ad99ae17ad8eaf9ead8a0331ad68e3cead6508b7ad4fe37dad476770ad31bc4dad150a27acd1de4bacba9654ac7950ffac6dc52bac6d0390abe8a74eabcfd18eabb91998abb03f0aab95585aab729a63ab66b8e1ab303c00ab00ae4aab00695baa9f924faa9dcc29aa226dcaaa187b12a9e39ea7a9e05a4aa9c1193fa9b34021a9aeac0da9acbe1d
  | 6, 19 => 0xbadd0adebaa62ab4ba91efa4ba250151ba21c001b9e75671b9e3b15eb9e33a9ab9d37fa3b9cddc46b9b34a3fb9ac9224b99bdf84b990ee8ab96ae3dcb880be6db8752a0bb8551f8ab8312347b81ecfa0b803f3d9b7ed3871b79d9c70b780f8d1b762f0afb74dab72b74d2a4db7310097b71c290bb6cf437bb6cc30d1b6c68947b6ae09a1b65e91e5b617019cb60a4000b5f5b0b8b5affb01b564f4a2b5624765b537f7ccb53566ecb5213178b51f196bb519f83ab51897aeb504667db4783a4fb3ebbbb7b3b209c1b34153fdb33cb148b32f8d75b31a485ab305b379b2d15bf1b2b60719b20ce5c9b207fa7fb202e6e6b1f6b96cb1eb62f1b1ead7eab1db4ce7
  | 6, 20 => 0xc402d5f7c3b6d0a5c39f8c61c3790ddec35c6de9c354f09fc32912cac31cab07c30d3bdec30c75afc2e30132c2d01e82c2c539c5c2b10020c2779b01c25297b5c1a56f3dc1a21ea2c1835c6fc15c52bdc13b0927c11dcf80c10578c8c0fb41e9c0cdf160c0b5dda2c08a78d1c057416cc03a5f9cc03a25d1c005b32cbfc20f00bfb5baf2bf9e4633bf93aad6bf8267b0bee00b0ebec1f6efbec1868fbe94372fbe5c9a9ebe3d997ebe24dce1be1a19c4be074fe5bdb6cc26bd983225bd3202dcbd2f2bccbce044e6bccee9c3bc789747bc6c70e7bc55e187bc279978bbb828babba1eee4bb858af9bb7d8dedbb6cf6debb502a77bb11a04bbb11735ebaee2e2e
  | 6, 21 => 0xcdb1c19fcd6672cccd588fe1cd411603cd37b6b5cd121c27ccfbb608ccf00397ccac53a3cc61330dcc59c83acbb7007dcba7757acb90755ccb8cd0f8cb6a665dcb63b748cb370373cadd1ad0cad39839caa7c88dca5afc2cca4256e5ca1b1847ca10c0f8c9f1bfa7c9eb647cc9ea7394c9d2fed5c9c7b516c9c6c6ebc982ef46c91a9387c9061393c8db3269c8d65271c8baece1c845fac1c83c42f8c81e09ecc803a936c7ca391dc79aa72cc79a72c0c757a961c734a526c71c8981c7181020c65bcc0bc6302838c6178718c5fd9e63c5cbfa1bc5876883c57ad8abc538edacc5375be9c5316579c522e6d0c4ec8049c4e94432c4d6283dc4b76331c459b9f3
  | 6, 22 => 0xd7fe89ead7f12d30d7e00117d7a134f6d740b82cd71220f7d70d1046d6950074d671f4bfd6614fe0d5f69d87d5e24e13d4f07d9cd496048bd4895efdd4876499d4698a68d44fd0e9d4460c51d431abc3d4201d1ed401f2c7d3e33b88d3c7c128d3afd9f1d377850fd37658d0d36907f1d34f4c29d32203add3150e8dd2f6c2a9d2e713e5d2e37ddad27d11ded1f69b9fd125a026d11cedf7d0e4eef8d09b624ed07ba496d05e7cabd058c2fdd04ae5f4d04335e9d034631ed029e6edd0233c5acff1c7a4cfd34420cfd2ad51cfc5b831cfc4bc01cfaf914dcfa6f5fecf6c4c43cf3ca80ccf018f7fcea74543ce900a5ece1e91c9ce1153ecce0cd204cdce9339
  | 6, 23 => 0xe122397de11d824ae0f83345e0c63a42e0bd0580e07af05de059f5b9e024dcffe01fffcbe0120207e00a309cdfeb37dedfdd9d34dfb5b321df821d39df7ade99df6f2322df07d568deb59d76de93520ade6f5347de666465de25e286de17f42ade0676fcddae43e4dd53e30ddcd8aac7dcc3a4f2dc8e7a96dc78b2b0dc6c9a6ddc576327dba8b14adb8bc212db830b27db59c1c8db2051afdb13ea21db02b6dbdaf08b52dae275f7da7a3d0ada68e4f3da58f374da246ceeda0a6872d9e50a35d9d43574d9c0029dd9b091b4d9a3e87fd96ae784d908a030d8e8c029d8d3f1efd898c7efd87e4608d84183ebd8344ba8d8239297d80d7bc3d80a6b6cd8048efb
  | 6, 24 => 0xe9e03ddde9be45b8e9b5a24ce9b3e61fe9a3dbc4e99cf978e941746ce8d55fb7e89ea8cae88eeaf7e83b2f9ee80ce7c8e7bfa2fae7a1aea2e7580b59e73aa1c6e73a01ade709ec39e6a1530fe65eb8bde63d2c77e639d22ae62d350fe5fe0371e5f84c08e5c07ab4e567d70be5514195e548a2c3e54858d6e5307e86e5059a75e4d5abeee4c86da3e4704c9ee40a1b75e4063d6fe3ee4215e39fa026e37ee6d2e36eb5c0e3613268e349d21de330a9abe32781ffe2ed9f4ee2c67b84e2bfe0fee27e9813e26c3903e269044ae24f00c1e225e5d2e21a3f52e20eb7c4e1e622f0e1e46545e1cf0aebe1a66e70e1a48a4fe174fc99e16d7a84e156fd5be14a65e5
  | 6, 25 => 0xefbb1891ef9c8fadef6314f9ef4cd18bef362d54ef1032abef08b4aaef01d74feeeea407eed660d1eed32eb5eea19148ee9983a6ee908421ee8b74abee807a78ee6d608cee573519ee3af611ee22fab7ee1c9916edb53f1aed4391caed3999afed3243dded2257f0ecfb3426ecfa0111eca0f1a5ec73071aec6a236fec600eefec4327faec1de212ec16e3e1ebf3701bebd942f1ebd4ade8ebc152bdeba9b53beba23326eb9b53f5eb7f1e87eb72751eeb60e8c7eb5a1574eb523aeceb397b52eb2cebe7eb26747aeb0c8c1eeb06b406eaec09c3eadbca4aeaa82de7ea5995a1ea43f6cbea1b1334ea170e87ea0d902ce9fae3e7e9f4e1f2e9eefb46e9edf865
  | 6, 26 => 0xf85151b8f82de6fef819bd8cf8071901f7d0dc11f7bcdf4af7af5776f760098ef74a156bf7175675f7071100f6b5e703f69224f0f686436ef67e579ff674e283f670c3e0f662a8b7f65e97f4f65e095df655f61bf62828bdf6056820f5a0ea9bf58854ecf53d8cc4f535d4def52bdc59f51bd128f51082ecf4d0e8edf489cb05f474bd4ff466fa6bf449afd7f43c0af2f43753bff414f67ff414322bf40871cbf4073968f3d1b21af3bc1a1cf34cf41af33826c2f2cb78d8f2c3a399f2b40e1df286b6eff26200d1f230784ef21f72fef20fcc9df1e8a254f1d35d17f1c4d2d2f18a05f2f13a74a9f12e937cf10dbaf2f1063df3f0a67010f068d891f015dc6b
  | 6, 27 => 0xffff9b07ffe3fa89ffcf2a13ff95499cff8ee1d6ff606df6ff52034aff2d688cff0e6f6bfef5663dfef4b794fedf6b98fedab076fed8b612febee044fea975f1fe92583bfe65df6dfe4d3641fdef90b8fd90d7d0fd67e372fcfb229dfcf6ad1afce8d9b7fcd8813bfcb3e7a7fc641bb7fc376dc2fbd848e7fbc0baccfb6ff64ffb5d9281fb1c23affb03cdaafad749dbfabfd776fa9d9133fa7302c7fa6a6548fa3008b4f9fc6be8f9b4d14ff9818a2df9541c03f93e7223f90b1973f8e4b083f881c38e
  | 7, 0 => 0x28220329281e720c26a5cf572649ec73264668cd2610100d258c480e249ff5e022f48f8c22474c8e2216817521c99be521c6893b21a8620b205f4d0c202fbf561fc249c41f16380d1e3bac671e29e5df1c27b8bd1b25f3a91ad5fb6f19d6483218808a7e17aab85b1773a969162c9838162a946a1600da7615fb06b41463a74f13f52d3d13d00c0b13622b7013195c25129dfe450fec26080fdbc44b0eeeef0e0e8cab400e7383530df3a9c50debe53a0d5df6510d59fc0a0d0dfe170c9385de0c74e5bb0c6da9dc0b9f98b20b13579c0afc43060ae759fb0a26f5fd090f6918090d6eb408f6698f08211c8607d6cfc007c232ef0675769906257e5f03558ff1
  | 7, 1 => 0x599be9b258e6f25c58af978457f58c9057647bd9573d8064569c8b905660260a564c93565606e488548f0387532816c452b9fb644f96a2a94f6aa5084da683cf4c67d2ee4c5a1acd4c17dab44bb75dea4ad7f59e47bdfd5c472e25f744e04f8d4490575343e767d243e3189343932059431deb0141690f40415bb280411917064093c2374043c9fd3f63e2d23e49a4933c148c7639fbe7e93845e13f37f60e723742f58d361f6a7a361a516835ca52d834a05d403414ebf133d80d6533c479613318625632d3405c3216e1eb3161aefe2fe39c9c2f36eac22ec78b8f2e0794482d4ee8da2c9fc7a72c3561912b490f6329bbdef92982f0a92956f30829014be2
  | 7, 2 => 0x90eed1d090a071368f9570a78f5b40ab8ee8f8598ce78f538c7d293d8c461a4b8c115cc38bf7695e889a1c76886ab2df87c4cf6d8687aeb385d40fba858d3dba840e858a8140b06480f7dc4880c5dacf80abcf997f5dffb97f482aa17eee0bb17e190e847ce14cc37ab5bcec7aa2b587776eabe075c4746c7529471773ba35cf736c0bfb6e312aad6e1e5c2d6df25e8c6da1c3b66c371f126bf2120f6be726d86be43cfb6ae1d4516a2a83696955366069478eab66bb133665894a34655ea3216410a77f63bbb514636bbcda625700df62446dd5620ace085f84236f5e59933f5d129b915cc2a3575c34cd135c2e03685bd2e1d65b18a81b5ab570fb5a9c45fa
  | 7, 3 => 0xb6ae09a1b6769e81b53566ecb4ae3198b3682c48b366aacdb32f8d75b2250ec3b1ed5575aec567e3aeadce76ae64744fade2fa2fadd8816dad5db9eead31bc4dabe51739abb91998aaecc24aaa9f924faa213212a9df3dc2a9b34021a9850e5aa8a88f5da78f0814a6f26c63a6a2b5e6a5a6b4aca56fde09a4a088c4a468a341a443a8c7a252f922a1454acba0d53b08a0a2af169ff48b659f9ebb499eb86ca49dcd98c69dbf89be9d4bf3ff9d0080ee9bd674b99a7d73b99a2d7b7f99dba3bb992ad461992a6f0b992a284c98630106974979bd965d278f954642499515d9ac94f8933b9496c8f69398e0249348e19492b4184b926774859241ef5391863ebb
  | 7, 4 => 0xe39fa026e2b34df8e269044ae251e373e225e5d2e214b9b9e201eb39e1d5ed98e1ae80efdf155b97dec5635dde666465de17f42adde07f51dc66beb4d9f44d75d97bde48d869ccccd8534a6bd8344ba8d6f12a17d6965d35d4eb50a0d33acc35d1e36423d1cf2b62d1814d14d160a645d100744ad0e8f364d0acc847d008aa5fcfaf914dcecfcd40ce7fd506ce02d0e8cd3587faccfd8431cc603af1cb3a316acaea9644ca575ac7ca3a6bcec9ea7394c75b9e0ac70ba5d0c459b9f3c3e14ac6c33ee7e2c276e94ebfe4b3a3bf55ea1abc767064bc20aa84bc0693bebaa807cfb9f51aadb9e3b15eb9ac9224b8ac05aeb8a22e58b87c77f8b7bebbd3b799c159
  | 7, 5 => 0xffbd0d8efde5dfd5fa9d9133f9818a2df93d6d4cf80397ccf7914169f62828bdf609668af51082ecf3dbecc8f2c3a399f114d409f0c4dbcff01d1233ef882dceeee94432ee994bf8ee6d608ced2257f0ecfb3426eba9b53beba23326eb523aecea15b027e9a3dbc4e8df144be631ca24e52543f4e4b9276f
  | 8, 0 => 0xe269044ac3e14ac69dcd98c67f5dffb9569c8b90564c935621a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4051018000003840c000918040600400c520000080051000004130080c002881c400000080620300108071000004002880c000301c40000304c0200000000708000100214800002801c40000324c82030008007101800852108000062180406003104020000188401018000000000c000801c400003400a200a888007181800100288000082182400d42144030000190201018000000000000000000040000000001
  | 1 => 0x18807101800c100880c006090040600340022030019060101800c001880c0000108206002100e2030002420101800002104000064014406003000a20300188201018001103880c00030144000031440200001a2051018010032080c006001c406003444020300024641018004001880c004288040600304c820300182601018008120080c0020880406003408120300004071018000a038800004800440600324c8200
  | 2 => 0x18a621000010831480c008010a406000080e2000010003101800c501880c0000100200002400e203001a2031018001220080c0064004406000080620000182031018000a03880c002080440600314022000010a05100000d021480c004090040000404c8203001a20510000040038800006400c40600044062030010005101800d02148000009080400003040620000004051000009101880c00000802060032080203
  | 3 => 0x10007101800c930080c006201440600000021000010a0110000084100800004881c40000100062000000c051018008402880c000018220000420c5200001a2201000010032480c002800440000144022000002205100000d120080c006281c40600000c810000210609000000603880c006201c4000010440200001a201100000c103880c0042880400003248020300190409018008402880000088144060014002203
  | 4 => 0x200800000031040c004801c400000440e2000008001100000c10388000064188406003144020300000600800008503880c006200440600314c02032a02205181800c502880c0042004406003100a2000018005100000c102880c004280c40600000c4100000820710000011018800008001c40000210022000018a401018008410080c008018a40600104062000018a62101800500288000000014206000000a100
  | 5 => 0x10818004102880c0062814400004000e2030010a07100000c910080c004280c40000000801030010a011018000030040c0000102200003204120300082011000004103880c006281c4000001802200000a2051000000032040c002080c40600314062000000064880000c532080c0042814406002148420300120011000004120080c006280440600244022000018205100000c40088000060804400001040a200
  | 6 => 0x19207101800c8038800006800440000204062000019205100000c8018800004001440000204062030000020880000c803880c006481c400003240620300100071000001003880c006000440000000c5100000006088180000214400006480c4000024402203000000308180080018800006000440600000c910300000408818008100880c000018a206001440a203001a2011018000010440c000010a2060000006100
  | 7 => 0x40804400003400a20300192011018001002880c006400440000204c020300000028800008102880c002881c406002040a2000018007100000c902880c0068100406003200a20000122071018008000880c004081c406003000620000102071000005100880c00648044000020002200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2000000000700000000000403000600050400000003000000000302000100
  | 4, 1 => 0xd00000c0a0b0a020000010000090000040008
  | 5, 0 => 0xa1f1e1d011c16011b14080a1a0019000a181716151402131211100101100f0e
  | 5, 1 => 0x1b012a012532313000012f1c2e2d2c2b0a2a29282701262524230022210a0f20
  | 5, 2 => 0x240013f003e143d3c250112280a3b013a1c3923383714021f37362b14353433
  | 5, 3 => 0x490a4b012c4a49010a01020148022322474600002c0043453b44434342034102
  | 5, 4 => 0x23483402015509485453014d28524e002c180a51504f4e2248014d250118004c
  | 5, 5 => 0xc26105d5c3c2f5b5a0201152b0134104100471059580a541c01515752015600
  | 5, 6 => 0x6968670001666564020e63025c023a4662311c0a4d00612260530a545f5e0002
  | 5, 7 => 0x5c53526a0a615e2c1f2710316f306e535b6d2c2202165b3a20006c6610556b6a
  | 5, 8 => 0x277270a052f017648437574017301720a4027710a0244022270013134220065
  | 5, 9 => 0x803a3765612b1f141d221202487f0a7e7d2e027c5e7b1c5c7a79786a024a1f05
  | 5, 10 => 0x525323010a01024a023484017f20020180814a60830a241b024d237182812701
  | 5, 11 => 0x732d8b338a2714896840008854015c1f22872785291e3d862c85272e020a4d71
  | 5, 12 => 0x457c436a2d5c8c5c028d354649022221008c27434001245f21001b462001153b
  | 5, 13 => 0xa401c948593180a6f4a92227c5d0c159113016b01271346770001908f353d8e
  | 5, 14 => 0x16f855e2c493a463b3d3243122202283c0543580a01960a436f95405813613d
  | 5, 15 => 0x5812985b4a020a1520480a0a1c2a970c0101238272124e00014d13770a252601
  | 5, 16 => 0x50a9e0202029d200202772f0a9c02124b1b47619b140a1b7f0056029a522799
  | 5, 17 => 0x5800a2a1a00102559f013e6a0132667f3a74730a2d0155150002600101025c3d
  | 5, 18 => 0x1f9f46a66a010a0a3a0a020502022ca521a412015c0a486514680aa35b1b180a
  | 5, 19 => 0x24666b02a6212d000101a8021c0f0a45004e0132487705344332268371a76f0a
  | 5, 20 => 0x2b714600529c419caa430a0080a9189f7128027402114881054628000f1b0a00
  | 5, 21 => 0x3202002a2e27024d202602400222028e01adac020a23010a0058020165ab3a14
  | 5, 22 => 0xb3290a802714026b6ab247b1b0854143350205123c6a262702af0221ae014d72
  | 5, 23 => 0x222227806a320f01260100104b012001340a3a0006010f54a1b4310214000127
  | 5, 24 => 0x173015d012f27529f480a0a0ab64d1601010a18738e18b534004a0231560143
  | 5, 25 => 0x14724024b0152161b238a4955b80027b7106b618e40020102b336050c740201
  | 5, 26 => 0x2602050a525c71223cba01774e007f7227450a5c5c5c02163e4a000100b90249
  | 5, 27 => 0x101d022712014bbc2e001c221c00012c0e8e241ebb2e220a1f325220580a150a
  | 5, 28 => 0xa8be013ebd0a01467f14836f5c775c40742e2101155d2d3e012f0200377352b6
  | 5, 29 => 0x29025b7c2701163d460a2435311a0223010a2c025f2d127277
  | 6, 0 => 0x80b680b602b681c0c113c0bf134b134181b6287c1313138141591e0013bf971e
  | 6, 1 => 0x10202c6811e1fb60ac5976c0a024102c4b8021eb6c320b827200281c21e007c
  | 6, 2 => 0xaa0cc0a81cb9f0ac52f3c0a0acac9b6b60ac80a0a8136974123c7b61f00ae80
  | 6, 3 => 0xacb41024d02810a0ac059a559a4ce0acd140a6c0a360a0a141e8013800abf02
  | 6, 4 => 0xc726341ec1c1c7416c7cb81ebf016f13b88141120a1e0a1ea69f1ebfbfbf8181
  | 6, 5 => 0x7cb60102559e0197bfc2abbf8101c8cf02b80a976c1e6c770a41060a4300437c
  | 6, 6 => 0x4131ae1302134102ce590a027c9700bf0ab875010a7cc80a810a0acbc0029e0a
  | 6, 7 => 0xd1010ac16c8001020a13529c77aad0c543b80a00520a80a90081bf59807c1e80
  | 6, 8 => 0xabf130a1302133a7c01027c23137f007c02b81ed26a7cae0a7759ae0002ab1e
  | 6, 9 => 0xa109fd31e02bf80cb02cf0a0a02020a1e0a02b601020a7502bf80591c011575
  | 6, 10 => 0x1e0acbd5ae80b6c7020213c12b01cbc841cbaf02020a970201bf02c0d48102b5
  | 6, 11 => 0x8101ae0ab1c046d7c5d0bf53011e970a01d601cb97aebf0a411302c50aaec00a
  | 6, 12 => 0x1b8010ac2c27c80aebf80807c972780b3b80a0a9f029fc581800a1eceabb20a
  | 6, 13 => 0xb81380026cae8001221eb60a0a26bfc7260ac281bf1359d09f01010a6c029f9e
  | 6, 14 => 0x75c2b55d00b6c0c8460a7c22cf97cf81b8137501018c2fb5c91c1e1fcfc081ae
  | 6, 15 => 0x10a58ab8181b50201ae1d02bf01aeb60a7cb5001e0a6c13750201008136bfbf
  | 6, 16 => 0x102318017cae1ed723d8020201b77710bf7c0213b61e2081007c7c1e807cae54
  | 6, 17 => 0xc212d00acfcb02aeaeb801157c80b8ae026cb8d01813597cbf020a7c817c9f6a
  | 6, 18 => 0x1ec8cb816b817cb80a8027007c0180c5560202026c01c797b6c0ae027c801e01
  | 6, 19 => 0xc70a027cb87c0acb4dc50180753980cb02bf13027cd0027502020aae7f0001
  | 6, 20 => 0x17c01bf018100b67c6c011e310149416cab1ece01b680bbd60a151fc8154781
  | 6, 21 => 0xc15c9fdbb6b80a1eb8b6b80113b6daabce0a9f0a010201015813d9810102b87c
  | 6, 22 => 0x9ebe80b88cbdd00900bf81351e80c04601c0b846c70080c71c02c1440a818100
  | 6, 23 => 0x6cb61e2f0a0ac27cae1a59800a18cb1e02b60281c03dcf0a75016a01025c3197
  | 6, 24 => 0x8181bf195980010101cb81ce00411e0213c0105280cb010159011e0ac1017cab
  | 6, 25 => 0x13020a180a801e1e4102ae7c0201138113130a13bfbf017cd01380816c01599f
  | 6, 26 => 0x97d727b6c77c8197000180dc0a01b6b5cf59010a9e02b51313b6b6bf016c7c
  | 6, 27 => 0xbf4dc0d7019712cb22b50200017ccb020ac5520a010a6c751e01974101005202
  | 6, 28 => 0x80de80b80a000159023a260a9701c1771f800a36c2d0bf1301c12d800281dd3c
  | 6, 29 => 0x599fcfcf32016c9a541e02418002217c80df0aae5401010a0112129f9dcfbf00
  | 6, 30 => 0x6abfcb7c20ae410201478c66b64e81ae02e0bf010abf229f6a0202bf0a4126c2
  | 6, 31 => 0xaece01bf31b5553175800a130a02017c9e54bfcbaeb875e1810a010a8c1eb60a
  | 6, 32 => 0x814d8002b86c26cf0201c19fe2bf0101abbf260aae010a51bfc1d781c5501e4f
  | 6, 33 => 0x21eb66c0abf80591c1c0a580a00e3130a13b67c028075c214136c0281b8020a
  | 6, 34 => 0xac10a01c81001137743e413c20a7c0aae1ec120327c311301bf01399f7ccf01
  | 6, 35 => 0x223cb97cfb8b80ae5bf01020252020aab75b6aecb0002c0805961417cb6017c
  | 6, 36 => 0x7c67bf80ae02b801c85c020202010ace01c0ae5c230a0a0ab5d70022810ad00a
  | 6, 37 => 0x7c80aecee602ab136d130102615980c5591441180a6c02810000810a8080d780
  | 6, 38 => 0x130ac71302bf5c00411e7cc501c58127cf021e011e029f39ae01b501cb01aeb8
  | 6, 39 => 0x8751ee6c234cbb8aecb36bf97020ac152c8020a02b602c001971ec0221e2270
  | 6, 40 => 0x54bf0a8001e913cb1ee813cfc7020ac19702c1018001c2c001e7cb021e410a00
  | 6, 41 => 0x720a9fb69f6c1e9f229f0ac55974a7011ea3811e1359bf02c57bea79d75954ae
  | 6, 42 => 0x23bf270a02010113cbb60a7ccf0013cf9f0a8eabce007c8002b8b8bfeb41770a
  | 6, 43 => 0x751021808cb51e0a020281aeb80000970280016c029702018080bfcb0a01b8c7
  | 6, 44 => 0xac80a02aecb2002810a00b897c1d74db54dc002c202c510cf1e02411836cb5b
  | 6, 45 => 0xae7c7c7c0aab021e418101c0596cec801e016c5c0aae1f00cb0213d723c002ae
  | 6, 46 => 0x6cc20114cbb67cb67c0acb80c04927805900010abf00138113c5b67c8b80cb27
  | 6, 47 => 0x15c008c2d01c20102ef023952b6c0bf1f461eeec8020a8101859fcb1eed81bf
  | 6, 48 => 0xc8c11ec57c000a0a02ae97c2ae43230101010201027cae02b5c0cf431f5cf001
  | 6, 49 => 0x114819781001cb87cf101001e92ae0ab815bf0a0ab602b8c05901ab02611305
  | 6, 50 => 0x1e4102a143bf008113ce0121b67513ab005e15bfd0f301019fb6b8f26cae0100
  | 6, 51 => 0x6a010243cb00183c13bf011313410113b6017cb6016a8113cf801e0a01cb96ab
  | 6, 52 => 0x101c001d0b875020a0002015939020080b87ccb017c97243513b66c81023ef4
  | 6, 53 => 0x1c1810a7cae80b513598113c046aeb63280b80a0202cb017c0a80751e0a8113
  | 6, 54 => 0x252ae80120a100080ce010a0213028fd7b8cb590a97cb00750a80b800bf2602
  | 6, 55 => 0xc001c01f41810a1313005bf57c010180
  | 7, 0 => 0xbf0a000a0ad70102b60a0a016c0a6c02b50a02c8c70ac10202c7c1c51e808000
  | 7, 1 => 0x1ce0a13c5ae0a0a0013800a8002020a020a0a0a0ad0d0cf01bf7c027c0abf1e
  | 7, 2 => 0x2020a0a0a0acf0a59aebfb8b6bf0ab8021e02d702810202c20a02c202c80aab
  | 7, 3 => 0x21ecb0a0a0a02ae02c0ae970ac80a817cc57c0a810a0ad7d70a020202b5c1b5
  | 7, 4 => 0x1302ab020a590a590202c7c1810213d01e02020a021e02cfcece02bf0a01cb02
  | 7, 5 => 0xb6750281b60ac2020a02c70ac1010a0a0a020ac8020a0a0100757cae1301bf81
  | 7, 6 => 0xa0a0a02970a0a020a0a02001e131302026c0a0a0a0ac0cfb802bfb80a978002
  | 7, 7 => 0x13bf1e02b8001e0a0a59c7c280c1ab02c80ac20202c80a6cc502d0c50001c502
  | 7, 8 => 0x2020281b501020a020ac0c097970a0a1e810a02b67502cf7ccbbf7ccfbf020a
  | 7, 9 => 0xa0a02ab0202ab021e020202818000b8b86ccb7caebfae0a0a0280cec201d781
  | 7, 10 => 0x2c70a80cb590a020a0ab5027575b6027c7cb6801e8113130a81ced0020a
  | 8, 0 => 0x20a0a0a0202020a0a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 183 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 176 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 183 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176))))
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
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1300 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 1296 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1300 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304))))) (range_split (range_split (range_split (range_split z5_320 z5_336) (range_split z5_352 (range_split z5_368 z5_384))) (range_split (range_split z5_400 z5_416) (range_split z5_432 (range_split z5_448 z5_464)))) (range_split (range_split (range_split z5_480 z5_496) (range_split z5_512 (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640)))))) (range_split (range_split (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 (range_split z5_704 z5_720))) (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800)))) (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 (range_split z5_864 z5_880))) (range_split (range_split z5_896 z5_912) (range_split z5_928 (range_split z5_944 z5_960))))) (range_split (range_split (range_split (range_split z5_976 z5_992) (range_split z5_1008 (range_split z5_1024 z5_1040))) (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120)))) (range_split (range_split (range_split z5_1136 z5_1152) (range_split z5_1168 (range_split z5_1184 z5_1200))) (range_split (range_split z5_1216 (range_split z5_1232 z5_1248)) (range_split z5_1264 (range_split z5_1280 z5_1296)))))))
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
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1807 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 1792 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1807 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)))))) (range_split (range_split (range_split (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split (range_split z6_1168 z6_1184) (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 z6_1328))))) (range_split (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split (range_split z6_1392 z6_1408) (range_split z6_1424 z6_1440))) (range_split (range_split z6_1456 (range_split z6_1472 z6_1488)) (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)))) (range_split (range_split (range_split z6_1568 (range_split z6_1584 z6_1600)) (range_split (range_split z6_1616 z6_1632) (range_split z6_1648 z6_1664))) (range_split (range_split (range_split z6_1680 z6_1696) (range_split z6_1712 z6_1728)) (range_split (range_split z6_1744 z6_1760) (range_split z6_1776 z6_1792)))))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 414 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 414 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def target (x : Fin 5 → Bool) : Bool := (1476133112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 5 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 32, dom_31.testBit r.val = true →
    roots_31.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_31.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_31, Avail mask256 roots_31 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_31 hfan 0 roots_31 roots_31 rfl hsup0
  set out := (execN C.gates roots_31).getD C.output 0
  have hout : out &&& dom_31 = goal_31 &&& dom_31 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_31.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 32 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_31 < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_31 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_31).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_31)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_31).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_31 &&& mask256 = dom_31 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_31 = goal_31 &&& dom_31 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_31, hd63, hout]
  have hncT : ¬ IsConst dom_31 goal_31 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_31 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_31 roots_31 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_31, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_31 roots_31 0 roots_31 from rfl) hwsD
  have hL := low_31 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128751__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_128751__k11_aux
open TableSearch
def target (x : Fin 6 → Bool) : Bool := (8610037994740580256 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [14, 15]⟩], 16⟩
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
def f0 (x : Fin 6 → Bool) : Bool := (6339943444827142392 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (1476133112 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 5 f1 9) : False := by
  change HasCircuitSize 5 PEqualNP.Outside.V_meta_128751__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_128751__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 6 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 5 f0 true 9
    ⟨fun i => (11 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (3 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_128751__k11_aux
theorem PEqualNP.Outside.V_meta_128751__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8610037994740580256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8610037994740580256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_128751__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_128751__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
