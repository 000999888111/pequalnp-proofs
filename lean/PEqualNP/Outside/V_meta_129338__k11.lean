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

namespace PEqualNP.Outside.V_meta_129338__k11_aux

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

end PEqualNP.Outside.V_meta_129338__k11_aux

namespace PEqualNP.Outside.V_meta_129338__k11_aux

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

end PEqualNP.Outside.V_meta_129338__k11_aux

namespace PEqualNP.Outside.V_meta_129338__k11_aux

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

end PEqualNP.Outside.V_meta_129338__k11_aux

namespace PEqualNP.Outside.V_meta_129338__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_129338__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_129338__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_129338__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_129338__k11_aux.BaseMask_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0x5a5a00005a5a00005a5a00005a5a00005a5a00005a5a00005a5a00005a5a0000
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00000
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xdadac0c0dadac0c0dadac0c0dadac0c0dadac0c0dadac0c0dadac0c0dadac0c0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf5a00000f5a00000f5a00000f5a00000f5a00000f5a00000f5a00000f5a0000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xff000c00ff000c00ff000c00ff000c00ff000c00ff000c00ff000c00ff000c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfda00c00fda00c00fda00c00fda00c00fda00c00fda00c00fda00c00fda00c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(1, 17), (4, 20), (16, 17), (16, 20), (21, 17), (21, 20)]
def r1sG : List Nat := [1, 4, 16, 16, 21, 21]
def r2sG : List Nat := [17, 20, 17, 20, 17, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [23180291936529]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc0b0ab08
  | 3, 0 => 0xda66e057c52c894e1b1e0bf711d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3388008b30000c000c110011c0000220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x82
  | 3, 0, 0 => 0x8e9bb8e1a71a3
  | 4, 0, 0 => 0x11d3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c7cc8ec30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x57faaaa95
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_21 == dom_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 17), (2, 6), (3, 7), (3, 19), (4, 6), (4, 20), (5, 7), (16, 17), (16, 20), (21, 17), (18, 19), (18, 22), (21, 20), (21, 23)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 16, 16, 21, 18, 18, 21, 21]
def r2sG : List Nat := [17, 6, 7, 19, 6, 20, 7, 17, 20, 17, 19, 22, 20, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [4475407369748]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 18
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb95ffa1fadbc351f34512b2e04155e8dfd5357fd9968e05d7d361aac3d4497d8c38632f885e113e796584186784440e5885da27425b3f9f1789ee8b160259fc13e0678d11c09a29
  | 5, 0 => 0xfe4b2921e75ece4ed0b7ba929907ccfb8a1670c089d416e187f6a35c71cc08d46de027f76874ab80521f5dd5435130c21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa0000aa00ffaa00aa0f000ff000f0cc00cc5500550000ff
  | 0, 1 => 0xfa0000aa00a0cf00cf550000ff00a0ff00f0ff0000f00000
  | 0, 2 => 0xfa00faa000a05500ffff00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48da5448c51480c47478c45448c4e44b4a4448c46448c4c458c454520454488244488e441a0474188c04114804188204
  | 4, 0, 1 => 0x188e044cc524
  | 5, 0, 0 => 0x9188a7548c4592a9231155231148a0488a4448d022a8123105009188e89188a054cc622ac123115403114089188a15
  | 6, 0, 0 => 0x48c454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc80327fc934d8fc9c0c0e36c807f
  | 0, 1 => 0xc803240363cd80ff03ff0fe03200
  | 0, 2 => 0xc9f724037fffcd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9a266df9b34689e5dac5e64c8056
  | 0, 1 => 0xfea66cdbb7d920ffb7ffffea7920
  | 0, 2 => 0xfffe04465dbfed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 3 => 1
  | 4 => 13
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x70e73625
  | 4, 0 => 0xf2651495f1e8f8faf0454731e3315e7bda1aaca9b98739f5ab9fd497785844d07638776c600ddce43c6a8404319304d213337068
  | 5, 0 => 0xc2772336bf0ce86ebe8db99ab98739f5b9049c2fa7c90e059b50d43d6433215021d5ddca155da402
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8410000018400000210000200400000a100000000021080200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x57332ac651
  | 5, 0 => 0x9249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 16, 17)] (by decide +kernel) (by decide +kernel) low_28

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 6), (4, 6), (4, 20), (14, 6), (8, 24), (10, 26), (16, 20), (16, 24), (18, 22), (18, 26), (28, 20), (30, 22), (28, 24), (30, 26)]
def r1sG : List Nat := [2, 4, 4, 14, 8, 10, 16, 16, 18, 18, 28, 30, 28, 30]
def r2sG : List Nat := [6, 6, 20, 6, 24, 26, 20, 24, 22, 26, 20, 22, 24, 26]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [4475525269012]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 30
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1bbf6dc8
  | 3, 0 => 0xf80b5ea1f230faf1e2020dd9d6b7f504d1c033bab8027d1fa75048179772317f95a358f94c5d9f5f3fc7faa1
  | 4, 0 => 0xf8650176def16efbd67a62ecd34ba273c454ac5ebbc10e97baf71e2bb8ae3f5eb2b307adaff159d4aade1eff9802d3cb87b37cba862e6efa7e451d3078fa6d6963a7ba1b5be5f90a470e29ed42626c794119577a3bc70fa5389e7edf2d73ec1c24531d1e1c40741919065d3c12a03f7007b98cf0060a9ab2
  | 5, 0 => 0xecbe9476e374b20ec9b6fb73bc639874aeb30c78ad69f779a757d74d8f106827586372364f93a7ba3c68d6453bc9e20836e74ff5075bf78b
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa008954015402a80000000550055aaaa000154011002a80280050504040
  | 0, 1 => 0xa0a0a08014145456aaaa22255555040aaaaa0a000015556a802a88d0505050
  | 0, 2 => 0xaaaaaa01515111100000888d5505550a000a00111111112aa22aa205050505
  | 0, 3 => 0xa888a889151515140088008d5555000aaa0000141014102aa2222255555544
  | 0, 4 => 0x50500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x402
  | 3, 0, 0 => 0x318f30c638cd048330620cb180318028c324830c81cc614030c010c30803
  | 4, 0, 0 => 0x34620a4603188421210a434614840d120440c6200400318035c521240c658840c1212419240a40c621540d44d2434320440d119043430884
  | 4, 0, 1 => 0xc621e42c681240c67c8434319040c679040c621d470621240d2404444620a46c621240c621a42cd18840d918843431804
  | 5, 0, 0 => 0x3212110b0c621250c6212294350621250c621241400c649040c614849431884d25006212290318881250c621211400d118845c318849403431884
  | 6, 0, 0 => 0xc62124
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf07c38f0003c7ff03c28f023c08
  | 0, 1 => 0xf0203f7ffa7fc8ff3803ff0fbc0e
  | 0, 2 => 0xffe3f29005bc3ef022b29fce43f1
  | 0, 3 => 0xfca6bf9031bfc8f003c08fca7ff9
  | 0, 4 => 0x3c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x353f2b0cac0d4fffd32b0cac0d4f
  | 0, 1 => 0x353f2b0ffffffffffc00bcac0d4f
  | 0, 2 => 0xffd2f6f0003fff0002b2beeef2b0
  | 0, 3 => 0xacafbbb1113ff4ffd090beeeffff
  | 0, 4 => 0xd44
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 3 => 3
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc8e0db8b47b352fa4119577a
  | 4, 0 => 0xf2e9efd5e2cb3b5ce17a4c91d3935756b23ca319943eba598dc4b61983abd69e3f3835163d4dffb62925c8be221fd8591455d90d09119128
  | 5, 0 => 0xe7827bf7e17a4c91c84f0f718908f2205afd4e8e571d9d084f658861360efcfa268f641116db9074
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000a100061000000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x40
  | 4, 0 => 0xc28c619691
  | 5, 0 => 0x9249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 17), (2, 6), (3, 7), (3, 19), (4, 6), (4, 20), (5, 7), (14, 6), (15, 7), (8, 24), (9, 25), (10, 26), (11, 27), (16, 17), (16, 20), (16, 24), (21, 17), (18, 19), (18, 22), (18, 26), (21, 20), (28, 20), (21, 23), (30, 22), (31, 23), (28, 24), (29, 25), (30, 26), (31, 27)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 14, 15, 8, 9, 10, 11, 16, 16, 16, 21, 18, 18, 18, 21, 28, 21, 30, 31, 28, 29, 30, 31]
def r2sG : List Nat := [17, 6, 7, 19, 6, 20, 7, 6, 7, 24, 25, 26, 27, 17, 20, 24, 17, 19, 22, 26, 20, 20, 23, 22, 23, 24, 25, 26, 27]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [4475407369748]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 144
  | 5 => 1505
  | 6 => 1848
  | 7 => 379
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcd8072a2
  | 3, 0 => 0xe85f058ebefcddd1a98911407a497f403e8eb8d63020f611
  | 4, 0 => 0x84bb6de48498f2cf846bc80883ac92787a3fcf4479b97ade796ba6a977165fb372ed75d0727d493f7113f572700ace8d6d22a22d64f2fa576344b45b62db303f6081090a5ce0ba575a4a926759e236a1596d4bc2573e3461559a182a557054bb528597b3521c13975122fc565113592e4e9764294d283e704c3844b549cac27f472a7b6d45ec6b1c446a818a420f423f3e9d73d13b1b65543a9cf5fb3697cbf93451ea8833d410a6325a92cf2c54c0b22a175fd629b6373b27f28d3327396f9726198668200bc7091cb633e718ab9194189cda7811a718fd10dfcdbb0fc1eab50f4702430f01de670c2994af0a94c24808a4f36306f4e14500a9d5d20020b113
  | 4, 1 => 0xe465ff13e2b22613e25feed9df23b715ded06a15ddcb0fd5dd522591da4d6891d87914c2d763c775d64af81dd4bfc535d308e41bd23515a2d16fc944ce37eda3cd1d0a37cb93eb63ca595ee6ca019e6eca00dcb3c9804f12c39e0cdcc35e4d91c034af49be008733bc5ded8fbbd9282eba0b8428b928460ab700944cb5116e9fb4b33cc2b4622c92b3d50329b04049c0afdc23a3aed33bb8ad7cf623aca168b5aa1ee335a80da187a6b049d1a56eac67a12f3c45a09eb4f6a0672673a02cfb139f9237f49e0533a09ce9bf2999e383409507132591240e908fe19a118e3ca6638cda88c08c9a93a98c98587f8b09c6c58ad25a838854aff688510174868b28f6
  | 4, 2 => 0xff109a98fef201c7feed55d1fedf6901fd5c046afbd82061fa52d7b3f9d5a5a0f83c4f0cf6e1a32ff4aab05ff462b236f01b375dea0e7757e862463de845fb28
  | 5, 0 => 0xaa1adcd0a89a2c80a548b430a2908ac0a094c250a08eed109df185b09a6e4c9097a7db00954ddba0937afed0920321108fb5dd408f8bb6108acce3c088bed7007ca001007c2237e07b4789907ae7c230790221e077e78640776a8b90767da30073a3ed10717744606a418cc065cf35b06366c8b06361385061ef40a06044d5205f4a20905c9bc4105bed5d90564ce1c053c2e1804bfb48a04aa00d904a98f4404a8690704a42edf04572ee6044269cd04281ca90417612d037c2f210345d4a0030b7c68030aa61e030610f0028c45e6027a0d2c025dc5c702507344020b911f01d7869e01c004ee0174bb5701316b8e012aba0d011ccebd008685010015b588
  | 5, 1 => 0x14debb2e14b313e114697993145bc5c2142b0ea313db9d6b13b2056313ad80e713a243451394d3dc1352fc15134e2f981329ee4e1278d2a512707004123acdde11dc549911bd14fd11846e701175c640113b414710fd08af10c4a84910a86bb110a07e281078bbb510355fd6102bab2d1010218f100fba990fa84cb70f95d9950f871b230f7fe0140f728d910f6b3d840f6648140f3e10640f23652a0eac3e2f0e9714b30e91a7d90e905b0c0e24eb630e1c97a60df8055d0d4d4e190d44f9f00d27d82a0cce8b510c877bd20c81a3040c74959b0c54fab00c021f4a0be40f840bce1b6e0bbc21620bb6df010b9df53b0b9448f30b4f98c10b321bcb0afa4678
  | 5, 2 => 0x206dea41202564bc1fe8dbe91fe20f7d1fb3e4f41f6a3b431f5c84fc1ecede531e8c84a51e2772d71e0e92601e0bf0701dc3cd541d7fe32c1d6f2a811d1dbc7a1d165f101d06b3cd1cf93dc21cf331e41cb882bc1c8b08821c7f253f1c5ed0671c5ab6791c4da7bf1c29ee5a1bdaba9a1bac92be1ba3af311b6020f91b3333781b08513e1ae4c5041a92a5a41a62b18d1a5b866a1a556abf1a449294194a7671188ba6101889e61f181e211c180895c8179862741780e7431742ab67171a6e401714de43170044ca16cdc9e5169bd2bd166b61fe1654419a1653b1fc1642315515ff479d15fb9b9115ad8526156d6bed1560b5c31550b16d153c0980151b00d8
  | 5, 3 => 0x2c52cb212c37a7012be336362bc73ea82b9accba2b7c82932b6a5eaa2af8d6a32ac3480a2a6a44cd2a5b9be12a2eca8e29beb93029bb8f7c29661bf2291ed2be28faffee28f7e97628bf11b628b3c3e228aa74e528aa25cb288a04ad287866c2286e01ab281b227a28142b2927db63be27bf9952278207822741a46c2727fe622722d185270a8b5a26fa16dc26d691cb26a5eef8269870fa268d3501267f508d26466e6f25eff3e325d57f1425cf94d2252dadda24bd575624aa235e2455d34923aaa9c5235f822e2354834e2346362e230d21f122d58ed822c05eb2229f0bae21da116821928606218832a32176fc5e21557f9e2110412320d08b5f20b0810e
  | 5, 4 => 0x35aea99f357d78d93572997f352deccf351ea76e351b53b034ff5c0b34f599f334daf44134b37b7534a72121346f12ba345a11283440060133f3be8e33ecb4c733c3354e33a916763397df463348542732f3ca5832df2d8732dd3ee932d66e5432adb6d232796cd8325a051a3248e3cb31f3a1e931984cbe3178f359311ff01c30f284e230e696d330c1c88130805f33307d12bc305f2a0e2fddef802fdcee3c2fcc2fc62fcb70302fb0b8e62f8ce7b52f7cff372f57a6382f3c7e9f2f1da2ff2ef580582edd58772eb8ac012e8040a52e0a90c42dcf63a82dbe52d92db9676b2da7c5fe2d8248312d5762692d0308b42d0026292cf1c4962cf0fa6b2c8971fe
  | 5, 5 => 0x3e31050c3e26794c3de7c1493de0a4a03ddc287f3da241553d8d36603d145a163d11f78b3cf080313cef0dc13c8c87453c5835723c4e555a3bfa6cfc3bf38b553b412bba3b40a5663b402e9a3b23bfb83b0f22e73af22c943ab2ab3a3a82c7723a7dc2f93a5531913a45eda63a1cdf143a11f61a3a0b937939e8790539daa08239d7b8d739ce6b5b39c481b73964cfb6392a38fa38841d3538807610386d3979386c629e3842267d3841242a382fa594382407c537e3583137c305fe37b75e5d37b24ea437911d0c378c1b0b376edf86376c276e37160e17370dcaac3709acd336f5e0e836f5a60136f5100236b05791368e43cd3652912135e34c2335bb2d69
  | 5, 6 => 0x4741bb99473049e547121a9f46b837a046b2eecb469e51fa467a3911466ff00746656cff46336c084618f861460a27e445f452fb45bcde3645b4b69b459faa6b4593673b4539542b451bdb7744f117584486e3ea4471035343e253b843cc04c343810f794378cf9c4300cf7c42f79b5f42f47a1442f10b4a42c4120942b0184b4292ac49427e0f784275957c424a662e423a2a3e41ee7dd341d238bc41bc543a41ac9c9241a6430c4183f7a24182401c413e1c5d41336e48412cc81d40fb98f540859489401fe26b400ad2203fbc47653fba1d9f3fac6c0c3fac56913f9bbfd53f6c90783f0face33f0a36c03ecc6fe63e89b7923e7d31653e6b06543e6523f9
  | 5, 7 => 0x524d898a524cfc11521f3fe4521375a551e7c38651c7fb2251bc70b6514c5f5850f7e0a850d6e3ec508ba2f15084f942505adc7d50467d585006e51d4fe5219a4fc1bb254fa2abe64f48fb384f3ecd7a4f2440a14ee57ec64e87bd044e67ed814e24f3fb4e08319e4ded81f24dd828c74da142c24d4b834d4d1b02cd4d147cba4c31c7304c21d3754c136d2b4c06f15e4bffc20e4b93ff5e4b889e9d4b144e394b05a7634af87f4a4ae726004ad84c9c4ad758524ac342024aa8d8334a22990a4a1b8b3a4a09222b49a916cf49875af6497a1ed1495ed4bf493c16bd492b40cb48a9312b48767b05484e648d484323c04811beae47f7a80547b4c2a947b30ae4
  | 5, 8 => 0x5f2b89015f1ec3345f15f0b15eb434ca5e45dc735e063fd85dda34f35dcab9835daad2395d8230c45d81f4e05d7d0f0e5d05f09e5c91a9d45c47d6cf5c2aed675c26afd75bf129585b8117fa5b726b9f5b580a7f5b563d045b3632b35b2693ca5ab605d85ab180585a92e62d5a319a445a2faca259fcc49659a0ee0a5987f8e85961662f595b8bde5934e5e1591a15fc590d813558dbdd6458c3ce2158a53f585859df62580ab8e457fcf0f9579ed40b5760a690573b3447571d1bc056ec70b856af85df5677fae256469e615623854a55f31b8155d6da1255b8e51d5533a33655265c2854db156a5433cf6553df2c92530016c152f6618d52746c3052545e91
  | 5, 9 => 0x6c48d6356c477b2c6c44e5766c3ef48c6bf5bc316be5b0726bc9a1be6b477a266b2c98166b0b711e6ab4638d6a71839b6a53b4ae69aa5fe3692c3420691b9dcb6916c0b269119dca68f51cd5689c8d97688c0f2c67a7ce1b670771c366ff5baf66f1610b66af7ba7663c175365d319f165cf8eb2659fee5a657e88486569cea764b47c3364959655647349f46469dd376459a012644a31d564249fce6407652063deadd4637d9b1b63518dbe632fd770632900bb630be36162fcc67f62889cb16259317c624f5cc8623f718661f69eaa61a315f261903cff617f6538616bb12761240ebd607466a6602fddcb601856d95ff6139f5fceca525fb1ef945f6c37c5
  | 5, 10 => 0x7532669c7513bf9075129b95750b602975005dc974f8b13d74d17679746052277433780c741a8a7b7412511473f13a8873b5bc99738d6836737de746732072a57309ceda72f6a95d72a805f772a1f461729e170d723cb2787211ccb071ac0c31719a643171837136717472e471194c74710ce09170f2114870d3a7ed70ccd64a705f695e705a3089702d09a27004212d6fed61de6fe1d10a6fce39226fb738ca6f9eec586f548cf06f4268d16f20e7516ea0ba766e99be716e84c3ad6e7745af6e2967136deade5e6dd2f2066dd1f3db6dab03e46d8fd1546d8218fb6d695e516d425cc36d370eef6d087bcd6cf065f56cdca99d6ccbaee76cab9dea6c5e1934
  | 5, 11 => 0x80ea512380ab6c2e80a7dd90809b275d80925f7e808fd989804ca60c804b09d780071e487ff011fb7fd72d777fb1aa7a7fa70ac57f7c97077ef63a4e7e8f2c467e8060e37e51b6687dce42337dc220d87d8d03ee7d385bc17d12a0497d03c11d7c7d70457c6fc5117c3599b17c1dbcd97c07f1c17bb64ef77bad8f1c7b9ad6927b8cf7e07b3edcc47b2a3ff37b23e0dd7b0cb80f7ab543097a68d1da7a6595ee7a1804bd79dca86879933ca67977217378f360df78f25dc778e168e178c49aa57891e9b07847a683784036be77c3028a77bf7e57777933b3777715657739cf9a768a3424767324ee76614b4975fba60575941cde7583fb327569191b754d408d
  | 5, 12 => 0x8d3c07ea8d3645e68d269c7a8d23d42e8cfa1dd58cd33b2f8c6d752b8c42225b8c2e5b2d8c1b203f8b727ad38b668cc48b3639d88b259b7e8b1154968adc67e78ab84e7e8aa073118a6ad33f8a698fd28a22f5788a140cfe89e614c889debab5899d27db899cebb58974c090896b14eb8916036488f9ffe388aaa5a08859286387b1290e879a9f3d87797da9875abf4f87583908872060378715f75686e41c9d868fb02c85a6e260857e30ef856f2c78855d09f784e4f6bf84d344d2844f94eb843f92728426bc9884194da6841779a384038e42839905e4833ef0f582f85cb382c753d1828b336882087a6f8201fd7381a716d38196725e81754b6680f3cb4e
  | 5, 13 => 0x97baafca97af5b599791ed7c978e496b97561ada9733cb4096a0973b9676dafd965e3ef0965605169606c99f95e4c05495df481b95b6fd7c95a70d339596eea495649d379546bd51951f693a9511b8409507132594901f9f945203ca942203739402c68393f241e093edff78939fc7a19373569a93618f0993434a0692ffd55f92f7a20192c11a1b92c089c09274a7e9927013b1922f10d691ed047191ec1d5f91d5dd5b91c261e491b7bcc991a96dcb90ef33f0905cd11a905c8bb7902be73c900be9aa8ffd6eca8f0d69fe8ef7d32d8ef6c5888ee5c27a8ed4d3428ed113b68eacb1808e7f07338e29ba1a8e2802138d89772e8d5d34da8d4492d58d4029b3
  | 5, 14 => 0x9f651ee69f4aa65c9f06d9db9f0591119ef1091c9eef8edc9ebd8db89eb8ae169eb332a99e8f04729dfb24929dd985f19db1fdda9d9896109d9195069d8b788d9d80c56d9ce7370d9cc00cc49cba202f9cb065a29c95c9b49c8e03f19c7c504f9c43dd019c36bbe99c3138e79c0be1e99bbf33649bb367c89ba9c0629b6a74ad9b679f639b476dbd9b4362c19b3779419b2e984a9b0b8d6e9af35b7a9ad847ea9ac688309ac47d6f9abfa8a09aae18cd9aa770659a897e049a6ec1f09a5c085d9a2c61fd9a0925d199e7eefb99c7752c99c5a129997114ce9959e11699354bb59932503f99033746988ccba9988bf17d9881d6b7986aecf9985b54d997dbb338
  | 5, 15 => 0xad12c6cfacc81938ac9370c3ac3874c7ac2015d6ac1f6d67abd610adab9f59a1ab85ab52ab74ac18aad3ff31aa8a83f2aa50faf8aa2564feaa0bcb1aaa0ba18daa0a054da9a698f6a95d2d56a9266c1ba9146e4da8f8b3eaa8e667bba8e14501a88ab02da871e298a858a3aba7ead89ba794ae5da780eb50a75fb3e3a70ea9b8a6f4c566a6da6687a6c2bc93a68b6779a65f5c87a6272335a5781b63a53ead8aa50e0bf3a4dc55cea48cc2b9a45fa8bfa4290cc0a4249164a3fa14c2a3ed515ea3cc2a66a37ace7aa36be347a358af0ba33b3544a2cbf7f3a2c92780a29b2a0ba23dd3ffa1ef686ca1c76e00a16a5a0ca0e562f0a05540579fd54cab9f8646b3
  | 5, 16 => 0xbbd44ba9bbd13c56bba2cfe9bb7ba5a0bb72e585bb5e890dbb4c1605baf95e56bad8b5b7ba9b0ae7ba7ef112ba6e339cba4ec043b9bf8550b995e6a2b96245ebb93713f3b93489a0b914ddebb8a1f5e2b884d6a9b8764bc2b80ac0adb7f173e5b7c60648b7960d7fb76ef9f4b75c5ea8b75c04b3b748ca8eb6dfb8feb63df75cb5d632f5b5902b9eb520205ab515e3a4b4db4d25b49a4ce6b481b360b4759cf4b41bdfa3b3c53155b3bc0155b3a0cb7ab39e7876b333bc06b2c79f6ab24e9560b1884dd3b16b6311b11350cbb1110a3eb102e39db038db0eafe6ce8baf341f39aebbe017ae4a9535adcc0811adbe6a73adbaa994ad861d21ad7867e2ad2e8632
  | 5, 17 => 0xc5c77017c588cabac585a3c4c5718686c564d1a4c52a050cc4f051f4c4ef4177c4e295d2c4d3aa9fc4cff119c4cc9c6ac4bb1d10c467a42cc45d951ec453042dc44e99c6c429832fc4146e66c4066febc3d18329c3b47802c39bb509c36bcc95c310385ac2bc3e72c275b68ec2388ccbc232353ec1e9ae85c1e6c922c1de4f12c1c233dfc199e9cdc17156fcc1103d6cc0d1327cc0cce63ec02dfba0c00aca74c00a90c3bff34bc8bfc227d1bfb82cd3bfa4d19cbf55ea1abf00b9b8bef33fe5bee9366fbec35afdbe875b11be8190f7be4d9118be247a54be22345ebe19b0b2be00a784bdd183afbdc542ecbdc526d1bd73a941bd47e5b2bd24d79ebd10e50d
  | 5, 18 => 0xcef4cc0bcef301a0ceed5a0bcee20c37cee04818ce964d8ace920670ce77f385ce35b28ace2072e8ce063bcbcdfddd37cdd7bbaccd5389e6cd39c9f0ccf0f714ccb7f63acca415e7cc91c2a1cc79bda2cc72f1bacc1e6727cbfcc8b6cbf2f2d7cbe807facba3ab44cb93c34fcb8cd682cb720739cb5dd492cb4ccc3bcb1afc8ccad18243ca5bf929ca364427ca2e260eca2d4a5cca2a2d6dc9c1f71ec9b5b2d3c974ba50c9395c04c935686ac92ab3d4c90b8e26c8f96624c8f2effcc8f2298ac8c6403dc885cac3c83b6292c8020eecc7e2e67fc75f3bafc74e8b61c6cffd27c67e9aefc6625e9ac64997afc64817b9c62e5a3cc62597b2c60d3344c5f82c78
  | 5, 19 => 0xd807bd75d7f0a7b6d7ed78bcd7eabe5fd7cbcd18d7b5bfe1d7a11a85d7076b6cd6fd6636d6c98ea6d6ab5b11d686d6b2d63915ded62d850dd601408bd5e4f89fd5d83b5dd5cfa5d3d5b449efd54c39d5d53e0d13d53c3910d49cb4b0d45d6286d3fbe5e5d3df92bbd3d365d7d382d8fbd363b6d5d35c6702d3545ec3d3025240d2f09e9ed2abaeb1d292ddf6d281ddf3d276960ad24a7ed8d2179f21d201ca2dd1eeb6b7d1b97ce5d1b46f75d19947b5d16fc944d15e5ddfd10a2a15d0c9e71cd09b66fdd09b1db9d09a46c4d09003dad064f7fcd03caf21d029e46fd00a62b1cfe7ebdccfbd835ccfb25c8dcf93b581cf3b998bcf3a4b89cf1ef838cef798fb
  | 5, 20 => 0xe26852b9e23b8ee3e2193ea1e20ec39ae20099d3e1e7fa86e194c4a4e1793d82e179339ee15508f5e152080de13a8640e11914c1e0e50e2ce0c038a9e08f7151e08f2cf6e05f135fe026d851e024e297dfdcffe8dfd0100edf5c654ddf559350df0f1ad7df04fc3bdec449dbdeb2ee44deaebe65de76a72ade61ce18de4f0fedde30e861ddea36bbdd3c7f84dd37f528dd320e62dd16fc87dcc385a4dc860069dc7244eadc5e850ddbc51050dba8ec5fdb7606dcdb2e71a2daec6704dae189fddacdbff8dac285ccda2d623cd9dd9c27d94a071ad92c53bed8fb9e0ad8ee4b87d8cd4a70d8c52eb7d8a55c4ed89eca51d894d366d88f8390d84fdb4cd82dc0e1
  | 5, 21 => 0xef23cd1aef0e2c95ef0dceffee6df569ee3a5497ee158e79ede184faedd6ba0dedc32dcfedc21d3ced69b2c8ed1501b1ece13720ecbb2a83ec9d1fe0ec55d34cec4a8144ebeb3b46ebd49f00eb3261a5eabe8cb3eaab46e1ea9a57f2ea76ef71ea3a7ad8ea2c03bee9d69568e9a88f7de8fefd24e8e2f3cce8d38174e8c0f49ee874da1ee81e926ae7fe1987e7ef2e54e7eae9bfe7c3477ce7bb4bc4e70401b1e6ed6b1ce6ad295de63c0f7ae5ea8fbae5afda86e538446fe52e334fe51225b6e4d700d2e4ce3414e4bc796ce4b7f648e4944a25e49402efe3e869f3e3c14422e38c421ae37ca7cfe35095f4e30802e0e3058497e2a164dae2946425e2810228
  | 5, 22 => 0xfb56e421fa907c19fa442d65fa35d663fa07c268fa04dfdef9f22b97f9ef588cf9e3bcd0f9e1b065f9a36b67f96f84cdf95f47a8f95c1caaf8d342bdf8578d44f83a821df8290d25f805302af7e8f55ff7d4e12af741348df74002b5f6e824f8f6aae2ddf68bd7daf67158bdf66cd33df5c358b2f58b835ff57f0ffbf57a0e3cf5573c97f50a9f99f4f3e541f4bd1c39f471df5bf40d2306f3e7f790f3521719f2cde042f25517b9f22d0c84f2277593f1d78eb6f1d1cca8f1bcd049f1b1d13ff17d6d18f1600116f14b6445f0fdffe8f0f6d0eef0f34302f0c30e92f086bf90f0724ee6f0434c11f03d9665f000c315efce0d66efb727eeef988dc3ef6dfeb2
  | 5, 23 => 0xfff81154ffedb846ff9a583aff93dcfaff7e4ddeff48b9b6ff1c5bddff092a8afedf6901fedb95edfe9a200bfe74df86fe6dc03dfe59236cfe5734cefe390139fe1c6848fdfac46bfdf1fa6bfde787d4fdbb2b35fd7c88b5fd6b32c6fd41f017fd296940fd1cbe87fc8f8c47fc2f8feefbdea22afbccdf7cfb9012a5fb77a0dcfb60ed37
  | 6, 0 => 0x7ff066807f5eb1507f5568f07efe3d707b4789907a0fc8607885c5b0776a8b90728aace0707fc4d06eb4e7b06e75c3a06ca36d706c9f03806c052ef06bfd1dc06b553670663b0240642b826063034fb061b20870618b5730601de9205f43a9b05ee31b205bfe30f05a968fe058842060578eca7056ab2370559aba1054f7d0a053c97140526ba67051e637f04b6df3104b21aa5049b4985049871030451a62a0447ab2c043905ff04362bd20427525d040405ed035f4dfa0336d24303110f5002f13d2002ed9b7902b3f8ad029aafff029025dd028c45e60276661b025dc5c701eff17a019ff3b8019b5fa40174bb570064c3c8004b0f580041b3c2001d64ce
  | 6, 1 => 0x11c976d111bd14fd11b0f68811a013d9111ab2191105ff4d10f82fb010e9d43d10e392df108c470f103905f41008f6b60ff451500fab6f6a0f67519f0f23652a0f0a69570edf0cf20eb9abc60eb86e870e6dbea10e5227780e24eb630e0ed8bc0df4d7b40de05abe0d87df2d0d826e550d7a72cd0d7021030d6284ba0cfd5be00ce9af980caec5ce0c5fb18f0c57b3560c2a1dd30b768e190b4f98c10b34ca090ad595070ad250e00aa481290a960b4e0a80f2340a4ea73a0a059f4d0a01324509f7608009b3068009b26f1e09a0ff5b0992e30409861b93097ba6cf095f6f72090255e7088bed700871e9ba086db9db0865ac39082f08e2080ea58f08004265
  | 6, 2 => 0x1bd0cad71b8e4c311b8933b41b6f9ca41b6438a61b53edab1b4de6391b3333781b2ce8521b184b811ae126f51aadf1911a7ccf611a6599201a1a3dce1a0e1e0119e98d6119d16ab8198936211966642e18ec160a18e7cd6b18c6607b18bae18f189066991813da5217c271a21791d099176b58e5171a6e4016b95e9f167e322716123c10160cc7a115ff479d15b4877f15b1772f1584dc5c15770a1f156b3514153c1ee2152a45d114b91bd514731b46145419761434b78c1434993813f6e81613f0992913db9d6b13db48e613cb17e413a37ca413827ff91359a394131b58bb12ffbc4a12d5b43412b9fd4d12a8ee7712864391123586001209022211d0c18f
  | 6, 3 => 0x2404385c23c38913237f2f132338e88322ef6c4822e05a1222c05eb22243e269222196ff22203dfa221a68b12210088221da11682180da6d217d7e27216c555f2155146b211f0f822104986a20fd10f420f4d36120d08b5f20cf24c82075a4c420305433202fd8b720150b2d200a80131ffc5d8e1fe940211fc5c33c1fbc84251faf58ef1f9db1c61f9888ec1f8914f51f8726571f7108561f33e8d71f33bf081f2ec3fb1f2ad39e1ef2cb391ee012e01edc3e811ed97be71e8abb0c1e2551cb1df1b5ec1dd985731d8a038e1d85073f1d65457d1d2eb7ed1ceeb5ef1cebad9e1cd6d2541ccad6f71ca642361c7accae1c6200b61c57d3141c401a721bd993cf
  | 6, 4 => 0x2d2a35522ca19f482c9d616b2c9a21ca2c8d97e02c6baf662c4f21532c4ec3cc2c4aca1d2c111e9f2beef5472bc73ea82bb994512bafaf3b2ba71cdc2b8d37462b7976c32b55bb882b5199d62b2a29442b0f472d2ad53dae2a62372b2a5fcc252a2f77b129ed984f29bbdef9299c2bcd298eddd42981b37b295db26d2951a42a291f354b29141a6228f7e9762877e84c28707105286e01ab28526206283c360527de7b3b27b9bfe12780e5cb27187daf27092e3226cf288c26b176d1269c9586267c5f24265255f82620df432617adae25b71e3c25a2f5162535f11e251eab4f24e9217024d52ca6245d29a4244485be2442023a243c5d7924360279241acfcd
  | 6, 5 => 0x34fa32fb34e7c59234d8e965349a0a603497bce43482e16234637c9f3427ef62339d4d58338d8dff3335c90a32fc675632f3ca5832df2d8732dd3ee932d9481332a50cd2325ff708325c8f2c32519b9532512a943248e3cb3235091b3225ed0c31f5e56f31c9382f315cb704313b98a8312a5c71310110d83100485330e3bb0230db0fd830c6730730c1c88130adda62308f182f3087828730820f0b2fede0a32fdcee3c2fd9e9472fce03092fc1dffe2fa473fc2f8fd72b2f8de88d2f7bd1d72f6d956d2f27f6e62ed1494c2ec9f9312eb3570b2e4f9ae92e4535fb2e440af22e36911a2e2c4abc2e1714ed2e0d60a82df3ec172dedd4952d5758972d56fdb3
  | 6, 6 => 0x3c04827f3bfb0d3c3bc056873b5826a13b125f053b0cbf523acc6e253aacb4f73aa316733a84d3fc3a7aac243a4dbb663a29a5ba3a0e2e943a0a103f39c2a12f39b568b439ab20923990a5f4398c5eda395e67b739555e6e3940bb69393824c039300af4392a38fa38d53c2738ce1df338ccfae438a8931b3851ce6a38386ec038338c053824e1f738114aad37f17a5e37d83cb637b700d3378c1b0b37892bca37813fc03764d5a9374b9daf36eca3b436eb9ab336e4961236da4f5e36bade8236920d293691b31d3673b324366c5fa336414f98363d087e3625859835f5a7f435edb46b35dae29e35d9cb4a359c7ee43574b1753548877d351a0ecc35158555
  | 6, 7 => 0x456bffb44545727f44b54cac4426b10044235b53441f3da1441894a943e699ac43dfabe243bb08bb43951abd4388078c4384dc3e4371aa2f434d718b433e567242f73de342ebdc7842e8a1c5427e0f78424b88f141f7bea041f4ff9c41e7a3f241d8989441c116e241ae5c7341a9ad3141a5b37b4182401c4158c1c241469f2f4127dd77411f0aa0404887b73fe00d1e3f682e9b3f0face33ee601e03ed3abbe3eb4bd733eaa30213e9cd9dd3e8a56bd3e733b293e63199d3e5ca3443e565d1f3e494bc83def5a113dc9c80e3da0d34f3d8ece203d29a1b63d1eaeed3d1433643d11f78b3cd6e4343c94afaa3c8a4aaf3c6ecbe33c5f44973c25a55d3c100afc
  | 6, 8 => 0x4f9df95b4f73bd3a4f3660e74f1921214ee958f44ee64c464ebb9c8c4ea169a04e7d78da4dd376be4dafb06a4d4d47534cfc48ec4cceb44f4c7936224c52d1e34c2ed2744c25c57e4c10f2dd4c06f15e4bd22be64b6c46304b621eb54b4d3b454b2130bb4b0b41fd4b00e9ff4ae97ad34ae8f0284ad758524a7d12704a4e74df4a3b27714a31210f4a0feb7e49f33c6049ad108549a10af34923ac0348b79b0248a3d541489b10c64868773a485174d3481aad2a48081ffa47b1f5f047ad376f473cff1747324908470d064d46e2e8f246aa7e04469194cd466d2e0f463eadf0461b49e6460b69b645ea42be45d8021d45ba7bae45ac4d16457f5c14456d0ba0
  | 6, 9 => 0x59684dd35934572e591a15fc58f6665358ef21d358dbdd6458bc75a658b8029958b1525d588eb700582f7ea75816d310580fb53357eef644577b86cb57715f4357557bc35731a6be57098e9e56c0347756bde1a756bd89a056b8d10d56ad6a625660d83d564c9356563441955624a1275606e48855dd411155d6da1255beed6e55b299f7559f0443559dfd26557b7abd556d1f4a55416cdd54e9a0655497372e5421c38b53f9558e53bd633d538d03785382dcac53426e3853044d5352a6c09a524272ec520444a351e7c38651dccc725179a8185171b7b950ff824c50a60a2b508ba2f150321f92502b5604500b3c2b4ff9d9264fc88c7e4fb6922d4fabd24a
  | 6, 10 => 0x62d40d9262b6f1306295ac0d626739596262ee0a623f7186623a5b1f623763e46208524c61cc5aa061c8fb6461b03f6d61abd64261a53b476186304461534b90612db62360e54bc360e3049660db790560bdb11c60439dfb603fd9006003cc5f5ffc20845ff246875fecd8325fdbe46d5fd200bc5fb4c41f5fb0335f5ef01b2a5eac9e9a5ea605df5e7940db5e55e4eb5e4c6f835dcd3ad85db722105db524615d75583d5cf6ce0f5ce473a75ca5ef9f5c45bcaf5c01ab2f5bf129585b8117fa5afd19275ae5dcc15ad7b1ba5a87ab0d5a6ef1c65a3d037f5a350a945a1cc7035a08276959f97e0359f6b9fb59e02fc659ce329359b0854359ad90de599be9b2
  | 6, 11 => 0x6b17bd386b101a886b0071cb6af269be6ada31c56a83b4256a0382f469c608fb69b3a4e269537bd669375359693359a3691d0f7d68f6c7c068f51cd568d4455768c7d0cb68b5839f68b1fc6168adf97d688783696885c406686f6762686050af684a147e6834528d682835df67dcaf5867b2126967a7a60767775da1677445a16764071666f5d4c366dc5ccc66d4d2f866b97edd66b42c9866aac5d46696d0446695dfaa66918b2f66706437661b91b66604257a65fb51eb65e403476594f8d2657d5f2e654234a96539c85b64b538e36499ad7b6469dd376421dd726420fcd3640cb6dc63fc720b63f4c9f46377fabe63635ded6352a3c0633877d862ffb6df
  | 6, 12 => 0x75215741749a33bf74541ad4743e165d7427bf0973bdd66573bb450c73ad215873a7b608736c0bfb735eb978735aedcc7346566c73121af072c755ff72a8d48d728e9027727696507262329a72470d287234ab517217d8af7206f16571fb98f6719a643171763d4f716248b4713d109070eefa7370e5b83f70dd6c977004d24d6f9e87496f7717e56f6d77376f12dc3e6f0dd68d6eca9dac6e708f1a6e3765ca6e312aad6e04fe886df59a4b6de4dcac6dd999856dae51176d8d57066d8a7e476d85f1b66d51c4fe6d39f33e6c88f8136c50b7806c4f30ed6c3d0aee6c1727276bba73116b8995356b5273996b4d37b46b41c1d26b3de04c6b36c96b6b1cb35a
  | 6, 13 => 0x7c209b657c0e738a7be04e037b848e5b7b7c68007b6c62b47b17bfe17af0c72d7ac68b0c7abf87967abbb4287a72ca7c7a70ff787a6d3b567a6c2fa37a61aa097a56e92b7a38d9cf7a3466c27a3344337a26226b79f82a8c79cfef9c799da7e979921ad9798e3d457985184c79772173796a729a795c347279369f7a792fe1c6791d512a790fcc1b78b8f74f78a547bc78a0a82a7832dcd8781c624178147fc57811934277ee2f9a77ccec0c77771565776eabe0775e66f377423cb0773e35ff771c5bb8771a614f770aa11376fc77b476e98373767a43a47661200d7627cb17759ed993759810aa75777330757525e475611ce6755e5ae5752967dd7525a761
  | 6, 14 => 0x8634428c863346628620209985ebe5bb855d09f78559de408502f1fe84e3e5cb84dfc21684b24d6c84461fa8843bd4ea83df5233839f2b3c8370973b833d4ca783311a818320c26b82edf79c82cfe66882ad89a9827a22108261afec820db39b82087a6f81f04f2081d4234481c2b0bc81b3d79c816ee9848162f71081549f8a814e9a04814d6486811c8b778118530b81174672810c947a80f5f3fb80f2dfb480ddd3b380c1fd5680a7dd9080873bc9800965c57f5343867f2a72647edd1f957ed9b5357ec4255a7eb924137ea3f9547e98c3ef7e8f2c467e6481407dd00c9e7dc220d87d692b8c7d5887347d5737417cd46ea87cad49567c74805f7c67e143
  | 6, 15 => 0x8fa47bc88f98d1dd8f6c3b358f3c5aa48f377cb78ef115148e994fda8e7130608e66ee7e8e4314e28e419dc98e3f7ac88e1bc80b8d938b508d73de9b8d4b149e8d38348e8d3482c68d2d1e438cb4ff0c8cabab228c5695ee8c4fd8088c2abe4e8bf7695e8be02d298bbfc83e8baad9788b90515a8b7ad0d08b727ad38b63b0f38b4d05908b2dd0538b2aefdc8b0f0e208b0515ed8aee9a558acfdfff8a5ce42d8a4434f48a39c65b8a23523589f056ad89ed8b5e89cd528889724cd8897091ff895ef200892458368919d9c1890081ac88cf90da88b7257f88a609a1881cc41c87fd534087d0bc9887b2db268783c456878089a386ffcfdf86be98d2863c1aeb
  | 6, 16 => 0x98b3bfd5987ca09b9849d621982814ca98204e1a9791ed7c977c0db1976d3d339716b1ad96df3a8896b3ecbb96a08266969ae38d96878fb09676dafd95bda07495b6fd7c9578d28c95685e6395646979950771c094d0b8a694c2b52494588b6194580ad794322a3f94109be593f241e093de5da893c4531f93a4cd4f939c72a99387205f9374fd1f936ca40193481939932784a193173b5d92d1c91592a4d7e8929678d792808702927b3e359271704f926e4a18924fe664923e4ecc922202d191c980f691c3dcdd91c33209913ad473911a8a3a90d6c9a690d388ec90d2f42e90b151ce908c962d90759de5906ac0ad905576f390304988902ac01b8fcf8510
  | 6, 17 => 0xa228c507a2117339a20ef659a2082316a1f8a34aa1f0efb4a1ef686ca1acc745a1937b13a0d53b08a07c35afa0448d3da00ccc989fed01919fe788d89f933e479f7122619f5dd5099f1f5f209f18d6f89ebfd3bb9eb8ccba9ea012109e51f6f49e1510ae9ded32839dd985f19db788b79d7cd1db9d726ce09d6b53cf9d59bf379d4921479d3ca2d59d048e5f9ceceafe9caebaee9c8c6f529c35f1129c2e52649c25a96c9c0cb8969c04db8f9bc5fa859bb4ab1b9bafa85c9bac9a199b776b269b5c9c6e9ad61cba9a8a2f959a77f82c9a35e5049a224f5099fb6a8c99efd8c299bcca2599833cc899763440995bcc949934b36498f1d36a98ee448198d6b55d
  | 6, 18 => 0xabb03f0aab63599aaaf8af75aaa6aefbaa36e940aa226dcaaa20978aaa187b12aa176d0caa0a054da9fb51d9a9f77ac7a9ec925da9e05a4aa9840ffca94d20c1a9495b66a93b927da91e6979a8fc8faca8afa923a8ad69c2a89d62efa80eb280a7fb45cba7e2a114a78f0814a75eb3a0a757589fa742fea4a6f6da65a6f4c566a6e0e9aea6c2bc93a6c1d13ba6baaef1a63e9811a634b9a0a6319f7ca6097b51a5d11e0ba5c391f1a59d6edda57d1fdca5781b63a5404610a52f8613a50886fea4e4dd69a4e2d16fa4d2a1aaa470233fa4380f2ca4290cc0a4249164a3ae418da3ac037fa3a56f0aa393a93ca3736637a2f36650a27861ada26a994aa22dc980
  | 6, 19 => 0xb32af961b30876f8b2e81e35b2df4680b27de8ecb27d65efb271b81fb2666856b1f8dcaab1f45d85b1d1db1cb1c68d48b1a4d66eb198aa64b144ac20b143bae8b13b1c43b139065ab12d6053b11a32e1b1178c07b0f90be9b0d6726db0d463cfb0c3d634b07d5c4bb066581eb05d3702b0525aefb04ffbeab0328fe8afd082c1af9859a9af621250af091b21af0625a2aee0f216aed351e7aeae3360ae9b7c94ae4d1aefae495408ae466457ae24336aadf59f28adf1bda0adc1e8b4ad99ae17ad97cc95ad8eaf9ead8641a3ad7867e2ad6fede6ad0cb583ad090f13acf8388dacebb1abace23b4dacd604feaca4059bac7e500cac3fdc60ac3f8de5ac355d76
  | 6, 20 => 0xbbb71e67bb8a0661bb36063cbb02a347bac393ecbab02339baa1639bba548517ba1b872dba13798bb9fabe3db9e0a4b0b9c3fe32b9b88c03b99ade82b98fdc22b96245ebb8cc6574b8aa08d4b880b8e1b83e9019b8064da0b803f3d9b7f6a156b7de38d9b7dddbd9b7c8edd9b74d2a4db748fa6eb73a8d19b7310097b72c1f9ab7267805b715b018b6f9e15db6ed92e8b6cc30d1b6cb246ab6b7f65eb68e57c8b67c3d19b60a4000b603f13db5c05b9db5bf711db545393bb5317649b526a223b5213178b515e3a4b4eee7b7b4bc87fbb4a768efb48a7366b4881d5ab3d47379b391219ab38ee2cbb381053cb36f17c4b362cfa4b33f016cb33d7c2ab337f607
  | 6, 21 => 0xc36d2b95c36bcc95c33c38b0c329d711c32584fec306ddf2c305114ec2f6c052c2e134c1c2b7420fc2992c75c290490bc26107e6c25dc08cc23c86cfc232085ac1a9de49c1a21ea2c1933f76c18dc033c17c8188c15c52bdc1309463c1118120c0f05a28c0d1327cc0cdf160c082c748c057416cc01c7639c017fe78c00ac0a4c004eb12bfce3db3bfb9be4cbfb5baf2bf8e2810bf74123abf67dec1bf55ea1abf49d619beeed109bec1868fbebff4acbe6997ecbe24dce1bdf0b9f7bde0572bbdb6cc26bdb4a4bcbd73ce8abd3d2f9abd002bf6bcdf327ebcd724dcbcc463c6bc9c243ebc676acabc503719bc2bcc33bc253138bc0693bebbfe3c36bbf2c874
  | 6, 22 => 0xcc912221cc75139ecc6e2d00cc6047d2cc3c7f4ecc1e6727cbea3da8cbdcd188cba969efcb975ab3cb7c2cedcb795abacb739af6cb370373cb0dc3f6cafd9891caa7c88dca72ce13ca3280b1c9ea7394c99102f7c9893224c941cbc5c93a6d6dc9192637c8f6e205c8ed28f2c8c74f6ec8bc31c7c8baece1c7c1c7bbc79a72c0c785df7ac715adffc6e9ec34c68bf342c64616aec6308b1dc5fd9e63c5df1223c5cc6c5ac5cbfa1bc5c7147ac5b6bf5cc5b47355c5b43df8c5b05e42c58ac792c5820377c57c679dc57ad8abc5734204c538edacc5375be9c5303db5c50f97f7c4f85bc2c4e295d2c4da8830c48378e5c45985f6c4146e66c3b34f94c3945c68
  | 6, 23 => 0xd5e24e13d5d6279cd5d2bc51d5747fe5d5664c04d54e1fabd50fe13ad50d85c3d5065664d5022ecfd4f6bd8ed4c26e0dd4842e67d4811c31d4725347d44fe58dd4427bcad431abc3d40bf634d3c573c8d39817fcd396e601d377850fd34339c5d3150e8dd2ccdcd4d2a2a0b3d2a22685d25e5f80d2179f21d201ca2dd1dc8bcad1d7174cd1cf2b62d1366fbdd12f3668d0c9e71cd0aa9e98d04fcfb4d0331386cffb98d1cfc5b831cfbd835ccfa6f5fecf0b94c6cef4cc0bceddbc7ccec848c5ce5cfd57ce5b0604ce4662ffce3c6e99ce32d042ce0cd204ce063bcbcdfaaec4cdf71ee9cdc2b693cdb1c19fcda4c8dccd39c9f0cd39339bccf0f714ccd46c49
  | 6, 24 => 0xdd986f77dd93eb79dd571c69dd370ae2dce55545dcb37b25dcab5fd7dca31d43dc9724dedc943f54dc8e7a96dc4bd9bbdc4a2e23dc121738dbe010a9dbce0057db772266db5aecaddb59c1c8db32cb6bdb2bc58adb1c88f3db0731badae7ba48dae5836fda9af8d0da7a3d0ada60938dda58f374da4eefdbda368b8cd9e7b486d9c4f616d9aee793d96e14f8d92212add8c8227ad8b5d319d8ab6ce0d898c7efd87e4608d8650584d80a6b6cd8072b60d7fce579d7eabe5fd7e00117d7df86add7d32a09d7d1a5a4d7c9f8c1d78a4004d788b724d73cbfc6d71220f7d70ded35d709582dd6950074d68e697bd65e6958d64ccc03d6467d16d62afe8bd61e0092
  | 6, 25 => 0xe67ee6c5e6775f4fe660231ae624985de6029b23e5c7e447e5c16c43e5632a44e54d7817e5307e86e50174b2e4ff80bce4f282f6e4e4698be4b9bc4ce4a27a01e471cd89e4704c9ee46cd8a6e464cb04e423c810e40a1b75e3ffbd87e3b0bed6e3a44e27e39b0094e36eb5c0e349d21de33c70e4e3331b67e325ab6ee316baabe2d54201e2c9db56e2738c1de269044ae214b9b9e1e46545e1e22b3fe1dd0a44e1cf0aebe1ba6e1ae17fc5d0e15508f5e11d824ae0f07663e0de7b6ae0c63a42e084ebaee0633213e023c047e01fffcbdffab633dff71dbcdfdfe77bdf9894eddf82e7efdf4e733edf03847cdeb59d76de666465dddf17a1ddcc9b42ddc4ca0e
  | 6, 26 => 0xee70eec2ee60dec9ee26e157ee259996edf2b51dedeaed76edc1ac3bedb6f9f3edb53f1aeda2a1ffed58c996ed4eb84ced1a2e86ece2ad3eeca71164eca1f8c2ec92cc0aec90cac8ec837c8dec6fa3d0ec6941eeec62f301ec600eefec47bcf0ec4327faebd1bea6eb9b53f5eb633606eb5fd85aeb5a1574eb523aeceb4987d9eb2c5725eb0c8c1eeaec09c3eaeab69eeab5abb6eab32b26eaaab60ceaa7fc35eaa4abd9ea7255dfe9b772a8e99f47b0e99d8a4ce96a8988e955ecb7e941746ce9204d74e904e64de904255ae8bf70b9e8af1290e868abd4e84815cee81e543be805798de7bfa2fae7716350e749c6cbe7198a1be709ec39e6a6de37e6924166
  | 6, 27 => 0xf8055e75f7f9802ff7f262d1f7c9302cf7c91738f7c2e13ff785cf6ff7772e5ef77033caf76b6942f74a156bf73d0b7af6b5e703f6a7c1a1f68c4563f66cd33df660e52ef640b194f61ff3e8f5fc5d66f5f76117f5e8ac2cf58854ecf5573c97f535d4def52bdc59f517a149f4b5daf5f4867331f46ca542f46aea69f46825acf4621271f45e6007f449afd7f4209027f3fb8d8cf36b39c5f36a77b0f35380cdf337c954f3371017f333b5c6f3336472f2d09d8cf27c52fbf26495b0f200743bf159500bf10f32e4f0d009e3f06984e2f05d80aff050a6c1f03d9665f0042a71effb4178efe49328efa9c60cef362d54ef211502eea19148ee9983a6ee89aa7d
  | 6, 28 => 0xfff81154ffc03c01ffbd0d8eff95499cff8d94d6ff859f85ff66e384ff19a0aaff0e6f6bfeeeb8fcfec2dfb9febeab89fe930854fe4f03a9fe47493ffdfac46bfdf2dd3afdbf33d2fdb3a113fd9f3052fd90d141fd71b48ffd6f0053fcf3f22cfcd585d2fcaeb751fc8998adfc881907fc403e86fbe0e24cfbd848e7fbcd4c98fbc0baccfbb44ba4fbb06d6afb9b8740fb630c48fb5d4ea8fae231f1fa8cc289fa8306c4fa1fa9f7fa133438f9f5da55f9c4bb66f9a9ed30f9629e73f8d29182f8b16a8af8a656a9f87c4b86f8584b56f8578d44f83a821df8328cf8f806ffa2
  | 7, 0 => 0x3134c16c30b117c62f7dd14f2eada7fe2e71161b2d2c60c42cde55712c56ab272c5545952c4f21532c0bd98a2beab2922b7ff88c2ab416b629bbdef92941749e292bcfa329014be2289999ce27d98ae827bebc3027b9bfe12780884f2726249d271f89a2266c889d2649ec7325bdec562515df97248a348c23c6bdde22fed1a022474c8e21c6893b1fe940211fc249c41f8275c41e69702e1e2ba0b81e2551cb1ceeb5ef1b578f6c1b2ce8521b184b811ad5fb6f199f5f931843313c162c98381463a74f1435eae711bd14fd0fb522fd0e6dbea10ae759fb090f691807d6cfc007c232ef0752e6ef0728aace072001d6042f0bce028c45e601d992f2001d64ce
  | 7, 1 => 0x5e2e0e305cc2a3575bd2e1d65b37eecf5b21c40c5a9c45fa599be9b258e6f25c58c2679458af978457aad714579c512c573d8064564c93565606e48855e50f0855a50e7655604128551e732d54b1cb1253b9c92352b9fb645171b7b9515a7b84513ae4334fb414b64f6aa5084f6731104ea7eb694e9ea6914e94281c4dc3a3e64cee56dd4c7a1e3a4c5a1acd4c17dab44a7d405947dfadaf4782c8ca472e25f746261df446018a244543d8694490575344686d6243932059431efabb42b0cbf64207508d4188c1e54119170640b192b84043c9fd3fd137863f4a3df73d11f78b3c94afaa39c2a12f393824c038df282533445ff732ab7192327a6bcf31c1c236
  | 7, 2 => 0x84691f64839f2b3c825980d98215fd6d81788a918140b06480abcf997f95d5887f5bec7e7e17e89f7d809bfb7d5c793d7ce14cc37cc348c97cb1f2f17cab4ef27a04c1c17909312678a547bc77f7b44a776eabe075cca94a74efc037748073fd736c0bfb736812457308fdf972ea3c4171afabd1712a8d657018bbe9701649ba6fb1379b6f92c96d6f54f8096efe5e576e312aad6e1e5c2d6c3d0aee6c18702d6b17bd386af269be6ae1d4516aba946b696d303768adf97d66bb133665871af3655ea321650d8ca264d14571636bbcda62f7203662ecbb3b62c36fa262446dd5620c88e1620ace0861b03f6d60f1b9816011f9b35fb0335f5f247df25ef51779
  | 7, 3 => 0xaf69b01eaf19960baef8a561ae7f34a8ae36bc5dae051815ade2fa2fab4232a2a9e72701a9d1b302a8c42078a78f0814a6f26c63a6a2b5e6a575048ea4a088c4a468a341a4249164a385b72da2b1593da25fa3a0a1e6fc1ea1cb2f68a18c6593a0d53b08a096d74e9ff48b659fd341cf9ee863539ea754479e97a5c29e3021749e13164a9dd985f19d7cd1db9d5a4f729d4bf3ff9bd674b99bc0cb719a8a2f959a2d7b7f990f53ed981c81d197d8addb974979bd95d2cc1194580ad7932c0ffa92b4184b925b8bc491863ebb90a071368fe463b18d14c11b8c58e9438bf7695e8af6b5f88a836d5f8a5ce42d89d3d45188a81302887f5fa9873417038508766b
  | 7, 4 => 0xdf948c29dec5635dde666465de40aed6dbb99604db2a61e6daff2ab7d96ae784d8d3f1efd8344ba8d783507dd74b0fead7376358d6950074d36f260fd35aa919d1cf2b62d0acc847cfaf914dce7fd506ce6c23d6cde80836cd96d6cdcd39c9f0cd3587facd02aab6cc603af1cb3a316ac9ea7394c7c55438c5375be9c33ee7e2c24fd42dc228986bc203e708c1ba8ce1c15b30a7c13b0927c12e99ffc0049087bf55ea1abec2c28cbd3d2f9abc666fa9bc0693bebaa62ab4ba91efa4b9e3b15eb8cdcf28b7f6a156b7eab974b6945b02b5e3d33db5e349fcb4ae3198b49b635db41bdfa3b331484eb32f8d75b1dd415cb1734439b115a250b0a6a580b066581e
  | 7, 5 => 0xffbd0d8effa3f415ff0af44ffed8b612fe96cb13fe66fc6bfd9f3052fd6f68affd6bc8b9fc6db732fc66f20ffc352cddfb6ff64ffb17a60ff96e2178f93d6d4cf7af5776f75132b1f65e095df62828bdf609668af5ee16f0f5573c97f53a7fdff4e7e3c8f414322bf3dbecc8f3c9e944f0c4dbcff0bec9aaefda1a80ef882dceef362d54eefb8f7eeeac7819eea19148ee9983a6ee32119cede85006ecfb3426ec4ef7f4ec16e3e1eb6ff03deb523aecea290f74e9d777ffe95dcf15e8df144be88e01bae7c60b1de67ee6c5e5514195e4568cdce39fa026e269044ae214b9b9e201eb39e17cb21ce05b7550
  | 8, 0 => 0xed53d943ea902df2e39fa026e269044ad7376358c3e14ac6b98e8086b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f5dffb967614a7962f72036599be9b2564c935638e260a02c356191258c480e1f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000d500c0f0f0f0f00000ffffff00ff002a2a3f3fff2aff3ff0f0ffff
  | 0, 1 => 0xc0c0c0c00055ffffff00f000f0f0c0c0ccccccccaaaaa0a0d5d5c0c00f0f0000
  | 0, 2 => 0xf0ff0f0cccc3333aaaabbbbaaaa0000f0f00f0faaaaaaaa33333333f0f00000
  | 0, 3 => 0xaaaaffffffaaf0f0ffccffccff22ff3355550000ff00ff330f0f0f0fccccc0c0
  | 0, 4 => 0xf5f5f0f0d0d0c0c0c3c3c3c3fffff0f0ffaaffaaff33ff33ffaa0000ff55ff00
  | 0, 5 => 0xfffa0000f0a0f0a0ff00ff0fccc8c0c0ff0fff0fff32ff32ffaaf0a000550055
  | 0, 6 => 0xccc0ccc000ff00ffffffffaa3f3f3f3fcfcf00000f0f3f3fff33f0300f5a0f5a
  | 0, 7 => 0xff30ff30c0c0ffffffaaffff00dd00ccffccf0c0f030f030aaaafafaffc0ffc0
  | 0, 8 => 0xaaaaafafffaaff0055555555ccddcccceaeaffff0fcf0fcfc3c3c0c0aaaaf0f0
  | 0, 9 => 0xf5d5f0c0f0f0f3f3cccc0000c0d5c0c0cccccfcffffafffa8080c0c0ff00ff3f
  | 0, 10 => 0xf0fffffcfcfc0c000cf00cfffd5ffc0f0f0ff0faaaabfbff0a5f0a5fffff0a0
  | 0, 11 => 0xd500c000ffaa0055f0f0f0a0f0f0a0a00055ffaad5d5d5c0ff33ff30f0c0f0c0
  | 0, 12 => 0xcccfcccff0c0ffccf0f0e0e00f0f00f0ccc8ccc8f0f0f0e000550000f0e0f0e0
  | 0, 13 => 0xccccfffffff0fff0ffcfffcfcfcfcfcf0000f0f0fffff0e0303030300000ffaa
  | 0, 14 => 0x22223333ff00cc0000003f3fff00fc00eaeaeeeef0f0f0f3ffff0f0fc0c0f0f0
  | 0, 15 => 0xaaaaaaff0f0f5f5fffffcccc32323232cfcfccccaaaa88880f0f0c0cff00ff03
  | 1, 0 => 0xc8c8c8c8fafafafaddddccccfffe0000aaaa0f0fffffc0c0ffff000500ff00f0
  | 1, 1 => 0xaaaaaa00aaaa0a0a8888c8c8eaeaeaeaaaaaaa88ffddffccfcfcfcfc55555500
  | 1, 2 => 0xcfcfcfcc0000fafa55555050ff00ff55cccccdcdccccc8c83332333233303330
  | 1, 3 => 0xf0f0e0efff0000033333030aaaaaa0affaacc88ff00fa00fafa0000f3f3f0f0
  | 1, 4 => 0xfff0ffffaaaaaaaaa8a8cfcecfcef0f0f0c0003000300f0a0f0a8888cccc
  | 1, 5 => 0xf5f0000ffaaffa000ff00ccf500f0000f0f0a0af0f0f000c0c0cccc00330033
  | 1, 6 => 0xfffaaa88ffccccccccc0ffcfcccc0303000000000f0faaaaff00aaaa3333
  | 1, 7 => 0x3333555544440005fffffafaaaaa00330030fcfcccccfcfcffffaaaa00ff
  | 1, 8 => 0x55555544cccdcccdcc88cccc30303333fffafff0f0a0f000afafafafffc8ffc8
  | 1, 9 => 0xff00fcffccffffc0c0cfcffafaffffa0a0f0f033333232c8c8ccccffaaffaf
  | 1, 10 => 0xffcfffccff0fff0000005555fcfc0000ffffff0f05050505ff55ff44aaaaaaa0
  | 1, 11 => 0xdd00cc0000000f5f0f0f0fffa0a0ffff0c0c0c0c55550505ff50ff50ffcdffcd
  | 1, 12 => 0x30300000cdcdcdcdff00ff11888888ccffccffcfff00ffffcfcfffffff88ffcc
  | 1, 13 => 0x33333f3ff0f0f1f1ffff0055ff00ee000000ccccaaaaaafafffc0000ffff3030
  | 1, 14 => 0xff03ff03eaeafafa0303fffff000f0f0ffaa0f0a3f3f3333c0c4c0c4f0a0ffff
  | 1, 15 => 0xeaeaaaaa0f0f0f00f0f0f5f5aaaababaaaaaeeee77773333ffaaff0aaaaa8a8a
  | 2, 0 => 0xf0f1f1fffffff00ffaaffbb00550050ff00fff0faaafafa00aa00a0fffaf0f0
  | 2, 1 => 0xffaafca8ffafffaff0a00000fac8fac8005500ffffccffc0ffaafffacdcdcccc
  | 2, 2 => 0xf0f5f0f50050005000000055aaaafefeaaaafffa03030303c5c5c5c50f0f0f3f
  | 2, 3 => 0xf0f0f0ffff00cf00000fffffffffeeeeaaaaababfaaa0000dcdccccc00ff00ee
  | 2, 4 => 0x55555550fffffcfcffc0ffcceeeeffffffaaff8833330000ff00ff30eeeeeeee
  | 2, 5 => 0xff55ff5000ff00faaaaaaabb0f0f0f0ccfcfcece005500445555545433333330
  | 2, 6 => 0x553377ff0aff0affff0c0cffffcfcffffaffaaff05ff05ff00ff05cccfcccc
  | 2, 7 => 0x5000500aa00ff00cc00c0ffeeffee5050000000550f5fc0c000000f5f0f5f
  | 2, 8 => 0x303333300320032ffff000fddddddccaaaaaaafffffffee3f3f3030cccccccf
  | 2, 9 => 0xfffcfffc000000f0fefefefefffffafaff0fffff00aa0088c0cfc0cfccc0cccc
  | 2, 10 => 0xfff0ffa0ccccccfffffffefeffffffccfffefffeafafaaaaccccddddccccfcfc
  | 2, 11 => 0xaaafaaaf00110011fcfcf0f0f0f0fcfcfafafaaa00005050000f000f000000ff
  | 2, 12 => 0xfff0ffc0efefefeffffaff00fefe0000cfcf0f0fffeeffccfff0fffffffffff0
  | 2, 13 => 0xfffffffaafafffffffffafaffafac8c8ffff050500000303afaf0000fff0ff00
  | 2, 14 => 0xcccc0c0cfafaeaeafafafa00000f0000ff0f0000fcecfcec0000000fbabababa
  | 2, 15 => 0xffeecccc000f00fffca8fca80000fcfcffff0303fffcff00ccddccdd00000505
  | 3, 0 => 0x3030f0ffefeccccfcfcfc00fcfcecec0000111100000033fff0ccc0fffaaaaa
  | 3, 1 => 0xfffffffcabababab0505fffffff0aaa0fefeaaaaffee000000003030fefeeeee
  | 3, 2 => 0x5055555fcfca8a805050000fffcffccfcfcfccc0101010100030003fffccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x60004980c12083038040a60702818c020502180c00023
  | 4, 0, 0 => 0x10014160e4038700a1f40f00c0a0b40e80c24174038700a1b40d0142c124068301614401858241940186024174018142c1540380c0a024068401e1440184c2411401830160e4018401e0e406830160a4
  | 4, 0, 1 => 0x1180c161740380c163041780c5c0f41684c161241080c202c4108ac200b41480c180b40388c540541480c200f4108880a10403888322840380c4e264018942404401800301f41208c441041080c20184
  | 4, 0, 2 => 0x982c243641080c16324018302c1240388444194018141204411888320441a88444054018003e3440184c160a406840300a4018cc24324038880a0e40388c620540184c1e1240682c24174038700a124
  | 4, 0, 3 => 0x38a4440540380c8212401800164041d80c201440388c7e194018307c1241e8880a04403814363c41d80c200a401848221740388c74194018001e3941c00c001f4018006e1f40184c161440684030144
  | 4, 0, 4 => 0x18003e4941200c0a0940003c3e364240147c1240184c161240184c164740381412364039187e0541101450044108680a0b41480c201840380c200940184c164541080c0a44401800860f40388c0a424
  | 4, 0, 5 => 0x380c9e054108880a0440d1389a1240380c0a4c4038fc0a2840e80c261240184c9612403928442e41788c440540183c3e08403814742840184c3012401814040440183c36084240001e1241e80c000f4
  | 4, 0, 6 => 0x182c281741181474044058482e364019382c124018001e1b401830661240388c0a55403950060540194c16124018001e5240182c141740380ca20b401814880e42808c440540183c241740e0143e044
  | 4, 0, 7 => 0x38f4440541080cb80f40684c1612401814165b40e014240440380c0a5a41180c260b40388cb205401800b01f4038847e0540195824574118fc0a0441080c1e57401840ac124018001e1f4038840a3a4
  | 4, 0, 8 => 0x1080cca0b406814164040380c121940182c241740182c246441780c5c6341080cc40b4068401e0a4038880a6141780cc00b40182c8a174108800a0b403814125f42f00c0a0b41080cba0f42400016124
  | 5, 0, 0 => 0x39b4462b0ca91806050781140e05258486ca0701814d812512034200b22a80c000b091ad40e030006024a240182c361953500c0a0b09281c8c03029a541a050584808a24018402811501814161f34280c200f0a01140e030299c28a030299824045
  | 5, 0, 1 => 0x283c283602281c06052585140e03028603ea240182c24325240141e123aa81ce8050591540e050a1a46ca241480c200b50380c243404283016121b011406053982c08a07019c8161253880c1e1204280c000b3804940e03061bc24a6e01800161f5
  | 5, 0, 2 => 0x38e006100a28900610059e940e1d0181436a2101814220450380c0a3908a81c0a123e0d940e033d84832a030602c2804501814de123aa80c96120c81140e2d0584832a070e80c187a50380cd8123ca81cf00505849406050f9dc08a073b03016455
  | 5, 0, 3 => 0x380c0a0b41a8001e121b011504030282ca4a0711884440554080c0a0b09281c0a0f0920140e032e06024a0701938164551200c161f0ca81c06053f8454480305848fca030803c3e0453e80c0a330929400605058a14a0030283c24a073604832365
  | 5, 0, 4 => 0x380c74120ca88c06050c01140e0305a2032a0701a185c8752808c060508aa08060f090c9406861702c08a07019b0361953e80c201809281c06850d865448230182caea840e80c0a1250388c400505a81c066c0a0654480308048d2a24018406e125
  | 5, 0, 5 => 0x380c0a3946a8840605059ad40e210181430a030602c3e04503814160a40289006104602d40e1d018143ea070182d1619503a2806050da81c065822865406000282c36a820184016125039d8167a0ca8141e1f1b011406000785008a0701a244a125
  | 5, 0, 6 => 0x6814301202281c060f0906540e230198816a071180cc61951e80c0a0f02281c0605078554480d05848aea070197124125018143e4902281c06050924540e030285120a240388c44055018141e8f02281c06052218540e030291050a030282d1c045
  | 5, 0, 7 => 0x120340a0b0da81c8c2b0586540e231681416a0701a60246950380c6e1204281c064e0584940e034b84832a030282c3e965038680a0f09280c0a0b4a81140e033607c32a0711a500a0b5120e0061009281c06054984940e0305864c2a820182c24575
  | 5, 0, 8 => 0x18000a1f50281c060b0927d53c030283c28a07018148a9d50380c169c0ca87406053d01140e3f0184832a071180cca0b5018000a0b0fa9d80a0b228114060f0902008a074d80c161954d2640a0b09280c000f0f81140e2301814f6a05438486c045
  | 5, 0, 9 => 0x381416a51b281c06a40906540e0d0904432a23019b032045038340a0f22aa080600058494e2030585010a070e80d464550380c16453ca81c200b0920140e030906544a241180c201851080c0a0b2ba9c41612040d940e231582d42a070182c14195
  | 5, 0, 10 => 0x12034201809281c42033606540e030a06550a030282c28a750008c440502201c52030283d4064e0904408aa601814160e5038e006120428901a050587d43a0300048d6a03058f8241950381414111b29a83a0302849448230197016a070181416475
  | 5, 0, 11 => 0x12034b80b09281c0a0b0a20140e0b090655aa0302a1c3e0450182c361904281d58050586d40007108880a82401840169554100c201809281c060f092ad40e1d019c824a2401aa8168f54100c0a0b0fa8900613058494fa03029343ea03028f952125
  | 5, 0, 12 => 0x1814c61202281c0605348a140e211581416aae01814160450182c243204280c0a0f291d540e0305848f2a0701814244250380c20121a281c060b228c940600058494ea2f1080c0a0b52500c5c0b02289046032e82d40e03028493aa231581416045
  | 5, 0, 13 => 0x182c3e1904281d68030284940e035503c28a071080c0a2c5018401e123aa80c0a431f03d40e030784966a2d0802c24b250380c0a0b58a81c06121a15d40e8a1000c0aa070181416b0553084060b0ca88c060505abd40605078a008a070282c2a365
  | 5, 0, 14 => 0x380d120f0fa80c0a0b1c811448030811422a0701a3822195018401e4502281c460302a9140e030282d70a070e80d161950380c161b0ca88c060505add40e030299c8aa03028496c0450380d54b509281c061805065442030297016a07018406e455
  | 5, 0, 15 => 0x18147c123aa81c0a45348d940e030284976a070182c243250380c0a1823a9b406120c811448760802c24a8201814d812501848681902280d52120c811406050587c80a073680c0a145038680a0b0a280c0a0f05011448035d03c24a0701ae41e125
  | 5, 1, 0 => 0x18301645022b00060509011442030282d7ea245700c200b50380c00121a281c0a0b3d2b540e760282d7ca12088646c04503874064e0928141e451b01140e030292c8aa230181416bd50381436111b288406052e82d4060c05848eaa2101af00a0b5
  | 5, 1, 1 => 0x380c3ea00ca81c3a030506540e030282c1ca501080c0a0b501850221902281c06056287d40605091dc08a070182c3e1950181424c402287406000287d406050923408a076180d840b53880cd81204281c70030811540e0305b0542a0701a185c0f5
  | 5, 1, 2 => 0x1815921f02281c06052591d40ec81681416a070181416c751200c201208a80c200f0901140e033611432a030003c247551d80c0a12022890060505855448035503c24a0701814ce1250388c060563280c200f092c940e030287c68a0701815521f5
  | 5, 1, 3 => 0x4f00c0a0b68281c30120c8d940e031b848aea070282c24cf5120680a0b09281c462b0582140e1d018148ea24018401e0a5018001e4502281d9c1a0284940e46018401ea070287c2236501aa8161259281c06056684940e036602d96a070181424ca5
  | 5, 1, 4 => 0x38f4060508a81c200f0a0d940e030292c24a23018158a0450388c06870ca81c062e05b494060b3d06408a24018482257503b44060505a80c200b052c94060f0915c08a07018141e9550001c46051d201c560b0c8a1448030603c24a0701814121b5
  | 5, 1, 5 => 0x3b640a0b14281c462b0886540e030286cd2a076c00c0a12501830161202281dae03028494061f0886408a0711b58161951080c0a0b6aa88406d40282d40e030c05032a2301815520456980c161204280c180b092c940e030291520a2401aa8160a5
  | 5, 1, 6 => 0x38340a0b0da890060c05829406055a84808a240181436115018141e1b02281c8c030602d406050587db8a0336049b604501848d21902281c1a050c029406370906408a841180c0a0b51200c0a0b20281cec6505849406102c04808a070181416da5
  | 5, 1, 7 => 0x380c9a1219280c00a9091ad4483b0184024a0701b84243250383016141b281c70030915d40e03000dc24a05058286c0450380cd8120cab8006050f81140e0542b7c36a070e80c247951180c0a0b6f281c060f0937541a0b0906408a7d019389a125
  | 5, 1, 8 => 0x388c060573280c0a735481140ee50282c24a0716814241150001c463f02a01c4003058654066c0784808a7d06814160a5039d00a0b52a80c000f0901140e03029fdc8a077180c0a12501a30161902281c44e20284940e230184030a0d02840160a5
  | 5, 1, 9 => 0x1200c0a1f08a80c0a0f0f811470030906408a070189c0a85503874061b0ca8bc46030283d4e2030591410a071c00c0a1b50380c200f47aba4060505851406052c05008a2f018141612501814860b02281c06050f9a55d00302849cea07018146e1f5
  | 5, 1, 10 => 0x3874061219280c0a100583940e032e0dc24a10058486cb250380c8a1954281c94031703d40e030982c24a07118ac0a0f53e80c66120ca81c1a100c04940eec0584832a033784832eb50380c0a0b752890200f090d943a03028e408a0706814161f5
  | 5, 1, 11 => 0x6a640a0b09280c006f0784940e030298c50a070183016be51200cb81208a80cb80f0901144803082d424a7d01814160e50380c24ef0ca81c06ee05849406002c04808a070282d1c3657680c0a0b30a81c700300049448030803c28a070181510115
  | 5, 1, 12 => 0x182d1c1902281c0a0b4a8d940e1d0187c32a03029603e045039d016120ca81c0605788a14480c058486ca071c00c0a1f5039d80a0b05289006aa0585144810058286ca2301814d204501815e00b09281c060c05a3d406100585164a070282c8a805
  | 5, 1, 13 => 0x1080c0a0f02281c1e12040d940e030283c72a710182c240851200c180b0a280c184d0901140e0302844c2a0706814301450388c440508281c0605361e940e2101814d2a7d01934247950388c060536280c0a1279011446030002cd6a6a1180c0a0b5
  | 5, 1, 14 => 0x388c067b0ca81c060f093d5406007a02c24a7d1080c1619506814200b0a281c060f0a02140e035503c8aa050586c6c04503bcc060505a88406100586553c030282c14a07018141e7f50380c9c0b0aa81c70032e0494900505848eaa070e80c0ac75
  | 5, 1, 15 => 0x380c0a6c7c281c462b0802d40e035182cf4a070ebdc0a12503814161240280c00055487d40e6d018148aa070d014164552808c060507a80c0af6058114a0030282c24a030002c3e1953e8340a0b0a281c344e0584954c290181416a0706814d8125
  | 5, 2, 0 => 0x181416be02281c060505bf140e030803c50a242300c200b5019389a125fa814161f1b01140e030591c32a0305bec320450380c0a1f7d2890061043849504030584864a7d019342432503be4060b0ca874060c0901140e0302a30d8a811180c0a0b5
  | 5, 2, 1 => 0x1200c20ff05a80c0a0b6801140e030602d16a3d01814160451204016141b281c06050585540e230181522a073b030167a50184c200b09280c8a110c81140e0307849fca036a03c24045039d00a0b3d281c06052204940e037e83c24a050fa806c045
  | 5, 2, 2 => 0x388c064e05a81cda030284940e1a0282c24ae90e80c0a1450380c200f05281c06124e8654462b0586408a071d80c0a0a53b02c241902281c06125006540e038101416a070282d010151e80c0aa002281cec050586d40e056f82c36b001080c200b5
  | 5, 2, 3 => 0x181430125fa81c200f228d940e0d0784832a07018161012553084060508a81c06053623940e211582c32a240182c24dd50380c161283a80c0ac90901160c030784810a078280c0a0b50380c0a0b82281c060c058a140e032702cf4b030180016125
  | 5, 2, 4 => 0x8480c0a0b02281c0a1809201406120886408a03029ec240450380c180b05281d680309065406050a84408a073b014161f516814161202281c06050590140e05078286ca03080f81e12503a6c060c05a81c06182286540e0302848aaa070282c72365
  | 5, 2, 5 => 0x39b406140ca890061005b4140e0d0582832a071480c0a0b50380c0a4307a81c760308049434050904408a072300c221950380cac1204280c16390c81140f0a0184832a071180d481951200c200b47a814d8121b011406650584808a07019581e125
  | 5, 2, 6 => 0x380c0a1f5b280c0a582281140e030287c22a760282cf4045038340a0b23a80c0a3a090114060505a2008a3501814160e50385022191b2b80060509011406054286c08a710e80c2408501814d814022919c40505811504033604832a070602c8a365
  | 5, 2, 7 => 0x18007c0f09281e1c0305a8554c030784810a078000e1a0b51180c0a6302281c76030285140e038604832a070182c320e50380c167a3ca81c4603059e54060505948eaa070602c24ad50380c161985a81c06050d9dd4060505a2c08a071180c0a9d5
  | 5, 2, 8 => 0x38340a124ea81c340526849406053607c08a078780c0a0b5018150a1f0228900605058e540e0b3d0646ca0707848ae3651200c200f22a81c060f4706540e0302a1c50a030282cc20450380c20b50928d40e231101540e030803c36a241684016125
  | 5, 2, 9 => 0x183c251202281c06058884940e0307850aea2401aa8164554d80c0a0b02281c067b0936d46a210182c32a03028f81e1f50380c16128828900605059fd406100591564a07118ac0a6c5039d80a6c09281c42030298d4061005848eaa030290c163e5
  | 5, 2, 10 => 0x3b5c06120ca81c060c0586d40e1d018142aa0706814304550181424a202283c24191b01140e032584832a07118880a2e501814160a02281c0a0f0d8d9442030803c24a07018143e7750380d1e110ca81c24690c8d947e030284808a0701a4824195
  | 5, 2, 11 => 0x383416140ca81d340b0906541a050904408a07019ec1e1250183c281902281c060c0939d40e290181430a070182db41950380c167a19281c06100787d40e230182c64a030003c3e1250380c28690ca890060c0591540e031b85032a0701840b0145
  | 5, 2, 12 => 0x1814171302281c06000785140e231f814d2a2401840162851080c180b09280c0a1454011448030803c24a030002c726b50380c247c0ca81c060f2282140e590181424a0300048226b501840164759281c000f090d94e2030002c24a070e8680a125
  | 5, 2, 13 => 0x1200c1e122ba890460308045446030803c08a0701c5c171651080c0a0b8aa80c000b091d540a0b092b408a0701830161f53e8a4060505a80c0a0b8a011600030802c24a030802c24b250388c562e05a81c0a0f0f8d9452030284016a071000c0a115
  | 5, 2, 14 => 0x1200c205809281c462b0786540e21018401ea2401830161250182c245759281c0a0b0946140e5c078486ca030787c320450380c24900ca81c90050784940e3d018141ea0710014166151780c16120ca81c4005058a140e380185032a07018143e495
  | 5, 2, 15 => 0x1200c160a2ba81424a01b01140e030784810a240802c8a3650388dee0505a81c168e0c8d94480d0804822a07018001e1f50380e340505a81cec4e0584940e230181496a7d01860241951200c0a0f0da80c0a1f5401140e0302c6436a070181416955
  | 5, 3, 0 => 0x38b40a0f09280d0e120c81140e210183016a07018142c12501815401b0229f434052684940e030282e36a1d018151604501841180f0229c442030282d504030584832a03028601404501814161b59280c180b3d011446030602c08a7d018149a155
  | 5, 3, 1 => 0x380cb01204281c060c3604940e032704822a23018001e0451200c16120ba884060508045448030283c3eb06018001e12503b20060505a81c06110c8a140e03361e832a460182c320450388c066c0ca81c1a0525849638210181416a071180c0a7c5
  | 5, 3, 2 => 0x380c14110ca89006aa0c04940e0d3604832a078f014d81250380c0a0f44281c060b5286540605058523aa030806024b25018000a1f08a81c5a0505829406000587d96a070e80c2510501814161f5928bc06051702d40ef30182c32a0b0a0646c045
  | 5, 3, 3 => 0x1200c201805280cb80b092c945e03028dc24a070282d7c3650380d186c0ca81c066c7c06540e0b0906500a073680c8a19503874060c0a281c071f07849406050fa8008a1d01814140451200cb80f09280c2018090114a0030584832a07018150e1f5
  | 5, 3, 4 => 0x380c0a0f30a81430121b011444030287c08a03002301e0450380c0a184aa89016122b8d940e7605848f2a07018148e11503c840a0b09281c8a110c8d9448030606024a2401840161b503bb0180b09280c0a6c2281145e0302c8016a0302b9824045
  | 5, 3, 5 => 0x181648a002280c0a180a01140e2d0802c24a0305a3c320454100c30120ca80d0c0b65811406102584964a23018150e04503c8c060b0ca81c060512849406050982c24a240182c285757400c0a1291288c06057802d4161f0c8d808a24018309a125
  | 5, 3, 6 => 0x380d52120ca81c340505855406100784810a000380c4a1240000c260b09201c420302a1d4e2230182c10a3d018158a045039d0180b09281c0605058e540e760585032a3d0182c32045038ec060522a81c060b0a86543a030804964a240282c36365
  | 5, 3, 7 => 0x380c1e452ba8f442030282d406053604808a240e80c1812501800301202281c702b028494481d0184014a073680c241950380c24113ca9f4060f0902140e1a0584832a070189425125280a4060505a81c0605059fd54c030003c24a2401840161f5
  | 5, 3, 8 => 0x1000c0a0b02281c06050794940f050d01416a7d1080c180b53e80c0a1609281cca0b090d940e4601814d8a0307848ae0854f00c16140cac98060c2684964a030284808a07019b11c19501830de1202281c0a7b090d940e1d018152aa073b02c24325
  | 5, 3, 9 => 0x380c660f092890060505af940e03229a432a2408060243650380c0a7b0a281c06372286540605268557ea0701814247750380c0a1262280c0a180f81140e030282e4ea0701840b04551a8a4060505a80c1e120c9d5448050587c6ca071681416145
  | 5, 3, 10 => 0x76014161202281c1a0505a9540e0d0591432a1d0181436045038150a1b1b280c0a39088114060f2286408a033d8483204503814d8141b289006d40784944203029bc16a070186c221950380c0a5805280c9a120cafd45a0b0906408a030602c24085
  | 5, 3, 11 => 0x380c241119289042030802d4060522aa008a070181417295038b4000b09281c52030586540e0302b243ea035182c240450380c0a12942890b80b090d9448030806028a07018401e125120f4060505a8680a4d092fd4d8120c8d808a070681414115
  | 5, 3, 12 => 0x388c340505a81c061f0886540e030284616a070182c252c5038e006450ca89006103604954c21018141ea071f81424a250380c0b2b09281c060f0915d448030002c3ea0701814172a50181424ef02280cd8140c81140e030003c8aa071180c0a445
  | 5, 3, 13 => 0x383416120caa080605378494060f0906408a070282c252e50380c0a6c47a81c060505cb540e03091a432a760602c240459300da80f092a08900507849406051ca3408a0701814220e50e80c0a1f02281c060c058494e8050584808a070d014167a5
  | 5, 3, 14 => 0x380c000f09281c462b3606540e0305be032a073b1b0241954100c1e1204281c06580915d46a210181422a032702c2404503918060f0ca94006861702d4066c0f86408a077000c0a1f51200cca0b0929c4060b470214481d0184028a030586450045
  | 5, 3, 15 => 0x380c0a580da80c18120881140f00018b816a0701814860b50182c14190228900610093bd40e030285144a2401814168851080c0a0b30a81c1e140c8d94480302a1436a2301844320454f00c0a370a281c94231101540f2f0181416a071f80c0a145
  | 5, 4, 0 => 0x1200c0a0b30a81c06059804940e030016024a2f01814c61250380d541809280c0a0b23811416450c8d808a243a04016125250bc062e05a81c1a050a045406580906408a070e80c0a3950380c16120ba81c06a305a3d40e030283c3ea071080c22195
  | 5, 4, 1 => 0x1814249d02281c060f4786545e030284822a070182d1c195038340a0b3d280c0005058e540e03029603ea240184024a8501814161202280c0a16092fd40e1d018308aa070282c28ad50380c201805280c000b0932d40f310282c24a071180c30195
  | 5, 4, 2 => 0x1200c16452ba9f406051f04940e0305a5432a0701970b01250e80d461202281c0a18050d940e0c059e86ca07018144c1b50182c247902280c0a0b1f07d40e239901416a07068602419503bb0ca0b09281c065d0784940610090d008a0701831c2125
  | 5, 4, 3 => 0x3874067a0ca81c06057b02d40e760282d4aa073b02c8a1951200c200b23a81552121b0114060505ac408a0701814d8285038680a6f09281d0e120c8d94060007848d6a0701814ac12501814304502288c42030803d41a050784808a070282c36365
  | 5, 4, 4 => 0x388c44050ca81c06a305a2d48c030284408a03000401e1259a00c0a3309280d720f09011406055485008a030002c1e1f501a241e1f022c280605090114a04a018b816b331080c0a0b50182c361902281c40030283d40e1d0184a58a711080c16195
  | 5, 4, 5 => 0x1180c200b59281c2018090d940a14088d808a2401840249d503814161f1b280c16121901140e0305bec32a0701814d80a511884060c05a81c3a0302cb544823018401ea7d018001e1253880c241104289006100584944805058495aa0d0282c14045
  | 5, 4, 6 => 0x39200a0b09294006050904540e3d0181416a241100c2012503814d8451b281c0ae6090d94060b0f86564a240182c2457501800243402281c06053d915504030283ca4a000388c441940184016120ba81c5a050591540e050fa806cb001180c200b5
  | 5, 4, 7 => 0x1814160e02289006100c11540e050904500a2101ae80a0b5018158a1f02281c7a0302a8140e760282c2aa078f1b0241950182c3e1902280c0a0b858114480d0803c24a0300030161250380c18129128000e030282500e030806028a2f1180c16195
  | 5, 4, 8 => 0x3ab8060b0ca81cda231581540e2d0282c8ea05059e86c045019b08a1902289006104603d406053384808a0d0802c24b25018143e3402280c2037090114070c0284808a0305848ae1751200c180b3d280c0aa90f811448230183016a030fa8032045
  | 5, 4, 9 => 0x380d0c0b9c2a08060f0915d40e030282e6ea0711cd81619512034200b05281c060f0c8a166a030584810a0711b640a0b50287c223602281c06620584940e050c0506ca070198c2419512428061009280d980b6581140e230183c10a2101814161f5
  | 5, 4, 10 => 0x1e80c0a1102280c0a6f0c049406052584808a07018142a115039d00a0b05281c5a050584940e032703c24a82018147c125038340a0b4aa88406050803d40e231101408a0302a3c2204502848d23602289006ba9c849406054904808a240683016125
  | 5, 4, 11 => 0x1200c0a0b0fa80042030803d0481d018408aa070e80d1c1950181416da022884060b0c811470030804808a070182c7219501814286902280c00050787d40e05360486ca03028dc280450002c243635a81e12030282d40e030904432a0701814f6125
  | 5, 4, 12 => 0x1800161435a81c067b091e540e467101416a0701a301e0850380c4e0b9da81c060b3f865406990282c3ea24018143ea051e80c0a0b34289006100c04941a050585008a9a0282c240450380c1e0a0ca81c060505ce940e1a0284822a071582c24a15
  | 5, 4, 13 => 0x39ec24191b281c540302849406001b84808a070184024ef54100c000f092a7806050a0454066c0906408a0701814168851080c0a0c05a81c702b0906540e030282950a071f80c0a4550000c000f0fa01c06053606d40605091f008a0701814d8145
  | 5, 4, 14 => 0x38340a4508a8be78030282d40e033d85032a07018498819500084060c05a00006050b04900e030602d4aa076000c24195018f81e120ca81c8c0336065448030c048aea2271014240450380c0a4551294046030586540e030283c8ea070791432365
  | 5, 4, 15 => 0x38a4060508a81c06a305851448030286036a0701814166151200c204b0928340a0b0f811406130584964a2f018150e12501814249002281cd8140c8d943a030a06408a240184124125018143e690228e006050a011406051b87c08a82018141e1f5
  | 5, 5, 0 => 0x12268200b0928e006000901140e461581416a2101a640a0b50380dc20f09281c06054b8494060b09020d6a0701860240850380c0a6c0fa890065d0584940e0302a143ea030002c3e6b59300c201809281c3a0351a2d45e460181416a071d80c24195
  | 5, 5, 1 => 0x1c00c0a1f02281c060c058554060505838c2a240e80c24575039d00a0b0a281c062e05cfd40e039584832a07168143012501814161257a81e46030602d40e030282e7ca0702849013d50387406055f281c0a0b22ab54480d0802c28a070183c24795
  | 5, 5, 2 => 0x380c1e1b0ca81c06055204940605088a008a072500c173851180c0a6c02280c0a0b092dd44803028603ea072702c24365a1084060505a81c060509505448200181416a03029bc3eeb50e80c3e1902281cec0c0585140e0302d0024a0701814149d5
  | 5, 5, 3 => 0x182c24193aa81c463f0284940e032702c28a07068141e0a50380c0b4444281c06050594940e034318016a000282c3e36503c7816120ca80c0a0b1f0494481d0181436a070181417435018141e3902281c066c4786540e035a84832a070d03016125
  | 5, 5, 4 => 0x380c0a0b8a280d740f0901147a030001416a030282c24bd5038b40a4b09280c0a0b5281140e030784864a0309065500450380c0a0b89a890065c0c049448035182c24a070181436a8503874066209281c4622028a140e0b050646ca071080c0a6c5
  | 5, 5, 5 => 0x3880060542ad1406050585140e030787c32a07018141f0b50380c0a1814281c3a033284940e0307848fca0701960281950282c248002281c0a0b238d94060c268497ea070e8b40a12501815524502280c0a0a08811406050586c10a030603c24755
  | 5, 5, 6 => 0x3814249d1b281c06100c11540ee31681424a07068401e1250182c8e1902281c62030284940e03430b822a07018143ea850388c060f2ba80c0a1f7d011448760602c24a07018158c12502914223602281c06050783940e030284a8ca240e80c0a1f5
  | 5, 5, 7 => 0x18158a1202281c06050a275446030786408a760282c280450382c24791b281c060f0951d406050585408a2401aa8241150388c06690ca80d540f0901146a21018141ea030804822b2512074065c092a08900505849406050587c10b230181416045
  | 5, 5, 8 => 0x3834180b092890060c090454060c0784808a070182c287953680c0a12022a08060b0902140e050c1146ca1a0282c240451200c200a08a81c06127906540605090d008a0701830246951200c200b52a80c24a00c811407020282c08a078500c20125
  | 5, 5, 9 => 0x380c0a0b0fa81c06052582940e032b04832a0302d20240450282c723602280c0a0b0937940e0b0d8646ca220184832045038340a0f0a281c46030003d40e0302a5422a240802c248050380d180f2baa1006050584940e1d01a8c28a071080c1e195
  | 5, 5, 10 => 0x380c0ae609280c000b229ad4060537aa424a0701816921250001c440514201c1612190d941a050591408a072500cc00b501a301e1902280c0a1b088114ec050587c08a07018143ea05018148a6902280c0a372281140e033606450a030282c80045
  | 5, 5, 11 => 0x382c3e191b281c066c050655c4030003c24a0701860245750388806050fa81c060b0a0c940e03002301ea2f01814162850388c065c07a9c4067b0902145e030283c24a29018141604501814860f0228bc46030298d668031984832a0701814d8455
  | 5, 5, 12 => 0x18143e1102281c06059228140e236b01416a38018148a0451180c0aa00228bc46030284540e033d91432a0701a1816cb51207406a309281c06aa07a3d40e0305af832a072500c5c635038ac0a0b14280c0a0b0905d448030804868a070e80d0c605
  | 5, 5, 13 => 0x3928062e08a81c06101b85140e23019741ea0701a8c164550388c560508a81c7a0302b15406180906408a000182c241740380c16d00ca81c7a030586540e0505ab694a2408048223650803c243602281cd8450c8d943a032286408a030287d6c045
  | 5, 5, 14 => 0x302848d2045
  | 6, 0, 0 => 0xa601c46030282d80f4b018141612601ae40a0b09011a3807019941612601a240a0b0f8118000701814d81250380d0c050587d800030002c246b51200c200b092c980e03029b09a1263e81c066c090658000d0282c240450380c206c0906580e1d01814245761201c460302861806053782c24046
  | 6, 0, 1 => 0x3814d8120c8d9800071000c0a0b50e80c0a120c811a781d018142404603814161f1b01186a071180c0a0f601d340a0b090118482301814200b63e80c00050584980e030283c8a1963e81c06050948980e03029ec241960000c0a8c0581140e03029b0251261200c200b09011806000284016126
  | 6, 0, 2 => 0x5300c0a0f0901180e0302a8c16126018142411022fda9e030282c2404603874060509349848030802e7212603c38460305865848030282c252268309006aa0584980e0309044d2196121f40605059e98487d1180c0a0b60380c0a0b0953994c0701814246960380d0c0573049848070681430126
  | 6, 0, 3 => 0xa601c1a050584980e035d01424116038f40605058118003801814240450001c3a030286d400241180c200b50001c060f2286540007019ec241950380da80505849848070181416956038a406050584994c0706814161260380c0a0b47811848a601814241160380c0b5005849a0c07018141e8f6
  | 6, 0, 4 => 0x3d4c0605058498000701a8c161259a81c060b0906580e030282ea41263881c0605078498460343014160460388c06051703d8480d0284016126038740605360498000736048323650000c0a6f093ad4001d01848320450387406000284980e0302d44161261201416121b01180e03029b028196
  | 6, 0, 5 => 0x39d80a0c058498002406840161250380c0b5605849aaa0701814161260388406860282d80e030287c241160001c066c0a06540e2b01814d81264100c0a1005849848030282c2804601816480b0f8118487d06814161263e80c0a1026849aa82401814161260388c068602a1d80007018148aa85
  | 6, 0, 6 => 0x181416121401180e030283c247560380c0a0b0c8a180e2d0282c24b260380c0a0f0906580f3c01814162860020806100584960c030282c280460380c16120cd6194c070e80c2419603a7806050585180e2301814160860380c0a0b0927580f5701814161265301c7003028498068602c8016046
  | 6, 0, 7 => 0x380c0a6709565800070183c241953700c0a120881180e0505b04243660380c24110c81180e23018161a0b61201c06052284580e0302aa8241160380c0a0f2281180e0327014161260001cec0c0584940e030293424bf60387406052e04980e0343014d81261200c000b09011800070e80c0a1f5
  | 6, 0, 8 => 0x3e81c060b2286580007019381612501d700a0b0901180e030282c141961201cec05058498002101814200b503c8016120c8d980e035d0401e1260380eb60505849848030282c3e0460380c200b2286580e030282c255a61180c0a120881180e2301814221960001c060b0c8a140e6e0182c28196
  | 6, 0, 9 => 0x8300c0a0b0f81180e03448401e1260000c00050587d40e030282c8b1260182d82120c811800071180c221950380c0a58090658fa0305848320860387406bc0284980e210181424116001f442030282d40e030283024116038fc0605091a5a0c07018148a1160184016120c82180ee20181416456
  | 6, 0, 10 => 0xe80c0a6f0901180e030283c24b260387406120c82180e035d030161260380c16120c9ad8489e01814161260001c0658090656a8070e80c0a1460380c0a0b095798e20701840161260001c060c0904540e050591432366038740605092fd800070182c141951201d5c030282d8075d0282c24046
  | 6, 0, 11 => 0x3d8406050584980e2301814160e6b001c06050591580e030282ebe1260380c0a0b1401180e6e018406e126aa01c06a3058498000701814164751201c06050904580e030283c240460001c16450c8d9400030282df60450380c660b0906580e2b0183c241960388c06890586594c05058486c046
  | 6, 0, 12 => 0x3e81cec050585180e0302b8416126038ac0605059158000302914220453e81c06050585584807018141e0a60380c200b090658e2070282c243663e80da8050584980f622300c0a0b603bdc060505849a4c073b014161260380d32050904580e034483016126039b80605338498fa079180c0a0b6
  | 6, 0, 13 => 0x3881c060505851848030802c241160380c181007849806100583c240460380cd80b2286580e030282c247967401c060505849a38070282c243660380c0a0b052c980e0302d8c161260380c0a670584980e2301814220460380d0c0f090658942301814160460380c0a10090d18fa070182c24196
  | 6, 0, 14 => 0x380d0c05092a180e1d0181424d560380c16122b8658e20305848320460387406d4028498000701814249d53e81c060c0784980e030282c14046001d80a0b0901140e1d01815461261a88c42030282d8fa070d01416126a787406050901180e030282c2512603d9406050584980e03b201416126
  | 6, 0, 15 => 0x9301c06050904580f530e80c0a1260001c3a035184940e03029bc1e126039b806051b85180e2b0282c255960001c060b091e540ee901814161260380c0a580901180e0302d98d812601a240a0b2281180e2301814166860001c0610090d140e0508048223660392842030282da0c0701814167f6
  | 6, 1, 0 => 0xaa01c06050591584807018401e1261201c76030284986a241180c0a0b63e80c0a4d092fd94c073b0141612601814163e0901180e030282c3619603d9c06050584994c030282c3e0460388c42030586580e0302840281160181416126581180e05059146c0460380c0a4b05849aa8240e80c0a126
  | 6, 1, 1 => 0x380c000b090658480701aa8161260000c0a0b1c81140e030282c243260380c0a1234b9d800070182c361950380c200b092c9a0c2401814168f60388c066c090658000302848220450182c2419023ad80e0305da424196039b8066c090659c40302848220460388c0605059ad80f680182c24196
  | 6, 1, 2 => 0x179b806050584980e03901b0241960380c0af405849848070283c24366121c406050584980e0302840167a60380c000554849848071180c161960388c060b0ca858000706814160a50380cd80b0906580e03029b1821268301c061007849800072300c0a11501ae80a0b090118487d3b01416126
  | 6, 1, 3 => 0x381416121b2c980e2301a180a0f61201c060c05849ad60701814161260380c0a0b0f86580007028502236501a240a0b0901185e2301814161260380c0a0b091f980e6d01814d8126039b8060509241800070182c2432501800160f090118480701840160a60380c0a0b095a98060507848086b6
  | 6, 1, 4 => 0x1201c1a0b09065806050583c3e04603928062e0584980e2301814165761201c06055a84980e1d0182c281960380c0a10091a5a980701814241160380c0a0b0fbad80e2315814161260391806890282d80e03028406e126018143e125001184807018141e1461247006050584980e6e1581416126
  | 6, 1, 5 => 0x121f40605090458fa030283c240460001c06050583940e032e02c241963e81c064d09065848070282c14366038ac060b0a06580e030282c28b260001c060b0f86560c0701830161260001c060505c2d40e0d02840161261200c0a1009045806050803c240460380c0a6c228658fa070181424696
  | 6, 1, 6 => 0x380c0a0b0951d848030282c8a04603874060509579806055502c240460380c0a104602d8000701814ce12503a1816120c8d980e030283c24286b681c060b0906580e030282c360460001c06101b8494060b0906408b268301c06050785180e890282c283660380ed80505849904070182c24196
  | 6, 1, 7 => 0x18142411910118e20701814d812601a180a120881180e230181416d261200d74100584980e030002c24b2601816480b090118fa070602c243661180c0a0b0c81190407018301e1269e08c060505811800070282cf436500090061009045400030803c240450001c066c2286540e030282c50616
  | 6, 1, 8 => 0x1080c0a0b0901180e053782c243660380c0a0b1c8498000702848d23650388406050586580e380181420126b001c06050c04980e035e02c241960388c0605088a1806050602c2404603cf042030282da0c030282c8a0469301c060c05849800351080c0a0b5aa01c3a035184980e9e0181416456
  | 6, 1, 9 => 0x3c0c06050584980e030584832bf60380c0b2005b498fa070e80c241960380c0a0bb704980005078486c0450001c0605258494480344840161260388c06053602d80e030282c2abf64100c0a0f091d5800230182c320453e81c060c0585180e23018000a0b64100c0a0f0906580e1d0184024196
  | 6, 1, 10 => 0x3874060509449848070802c243660001c420305865400071c00c20125039b8060b2286580e03029bc161460380d98050587d80e030282c3e0460001c06050a1a5400030602c240450380c0a120882180e034c014241160380c1ec10906580e2f1180c0a0b65301c06100784980e030282cfe126
  | 6, 1, 11 => 0x1c0605091f15da070181416126018000a0f090118a02301814161260380c0a6c091a580f4d0282c243660380d12d407849800070681416145019bc16120c8118a003028b8161260000c0a0f0a01140e030287d4004600208060f090654061005848086b6038680a0b092fd80e03029b024196
  | 6, 1, 12 => 0x380d32054384980e0302dc02469601a640a0b09011ade0701814161266981c06050584994c070283c243668e01dd8050584984807018150e1260001c066c0906540e3d01814161f61200c0a0b09011a0c24018141e1261201c06100585194c071180c161960380cd84d0906580ee90e80c0a126
  | 6, 1, 13 => 0x1c70030285140e0302aa8168f6aa01c3a030291580e1a018141612603d3c060505851800030003c240450282c2436021ad9c40300014161261a81c060b0906580e0302d98161265301c060c05849a0c030282c24b260388c06052e02d80e03434300a1261201c8c030282d80e1d0181428196
  | 6, 1, 14 => 0x3e81c06053784980e2101814160460284016121b011800030283c3e045121f4060c058498000701814249050392846030283da0c2401814160a60380c16120cb5580f001080c0a0b60380da80b090658060505850086b60001c3a030a0654002f01814161250380c0a6f0587d848070282c28366
  | 6, 1, 15 => 0x9300c0a0b0901180ec32300c0a0b61200c0a6f0584980e0305d48241960388c06052e82d8fa05058486c0463881c060f0906587a2301814160460380ee4050584980e2301af00a0b60380c5c0b0906580e1d019b0241964100c0a0f0901180e8602c8016366039b806100904580e030282c25716
  | 6, 2, 0 => 0x3881c06050591580e035e016400b60380c0a1208d618fa030282c280460e80c0a1f0901180f7301814161260380c0a6c090118060005848086b60e80d12050901180e030282cf4bf60388c060505afd8fa070e80c0a7a6038ac066c09065806050802c280463e81cec050591580e034484822196
  | 6, 2, 1 => 0x380c0a370956580e03431b0241960380c0a0b3fd6180e030282c2515601814161f021ad8000302a1c240450380d0c05091f18e2030282c240863727806050585180e6d01814161261180c0a6f0581180e03028f81e1260380eba100584980e230182c320862801c46030282d80e9a4301416126
  | 6, 2, 2 => 0x380eea050584980e0b60848323665301c065c07849800710182c240850380c0a102284580e030284832a861201c060505a3d848a6018141e1260001c0605088a160c2401840161260387406050a011800460181416045039b806050a045800071180c0a6c5039b806051b91580e030282c25746
  | 6, 2, 3 => 0x388c060505b5580e2301b500a0b60388c52030282d80005058486c0460182c24110c8118fa030282c3e0460001c06120caa145e034301416126039d80a100584980005058506c04501814200b0f81194c030282c24b261200c0a1809011848070181416d060380d740507849806053784808eb6
  | 6, 2, 4 => 0x3d4c46030282d80e0302848226b60001c0a0b09201406000282c28046039b80605059e98e20701814161261201c060b09021a4c2401840161260014006050584940e030284822e76a601c060543849a0c070181416d060380c0a0f0f8498000701ae81e1250380d1205058a1a98030282c24046
  | 6, 2, 5 => 0x1201c06120886580e030282c3e1160380c1e120c81184807018141e4560380c0aaa0784980e03bb03016126039b80605091a58480716814161260380c0a0b144598000702914223650181416126d81180e034483c2512603cc806050584980e030282c726b60387406050f811a0c240181416146
  | 6, 2, 6 => 0x1180c0a0b1401180e030282c257861180c0a0f090118068602a1c240460380c0a0b091d580e0305ddc241960388c06050786580e0305860241961207406050901180e030282c241963700c0a0f0901180e038b814162860380c0a100904580e1d0182c8a19600014161f1b01140e230181424696
  | 6, 2, 7 => 0x1cec050585140f4f0e80c0a146000f406050581140e03028301e1268301c0612088658000701814161550001c06aa0784960c07018141e45603b88060b0906580e890282c8a3661eb8806050581180e030284950046038ac060b22865800030282d1e0450380c0a0b22ac98e2070584832366
  | 6, 2, 8 => 0x3888060509065a982401840161260380c0b79058a1a0ce20282c240460380c16120cc498060505848100463881c060b0a06580e0302848225760001c46030786540e2101814162860380c16120c9e5806000282c3e0461229806100584980e03b182c2419603884060507849800070182c24195
  | 6, 2, 9 => 0x278060505851448a60282c243663e81c060c0591580e0302a301e1960001c44030906540e030282c8eb268301c060505a2180f7a01814161260388c42030284580e03029bc24bf60380c0a0b094e180e03b31b0241960001c060c0784940e030282c373b60001cda0302849400070d01416125
  | 6, 2, 10 => 0xc0a4d092fd40e034c8141e1260380c0a6f0591580e2301814175e60001c0605229a56c0070182c2419601814241134811800030283c247551201c0605058a180e1d01815821260380c0a1208b49a0c0701814168b603ae80a0b090d980f6801814241161201c060507849806050904432046
  | 6, 2, 11 => 0x380c0a6c0904580e030282c24ab60380d74050585180e6d0e80c0a1263e81c0610078498000309044320450001c1a050591540e0300014241160000c0a0f2281140f0001814161260388c06861702d80e030282c24b26038740720090658000701a301e1950001c06050d8456f6070181416126
  | 6, 2, 12 => 0x380c0a0b0fb2d80e030803c245760388c0610058658dc030802c24046039b4560302849800071480c0a0b50380cd8c109065848030802c1e1260380c0a1250011848070184016456250bc060505849848071180c0a1160388c06050781180e050587c24366018141612025f180e036601416126
  | 6, 2, 13 => 0x182c3e120c81180f4f01814164560380c1612910658068905848320461201c06052c04980e0302860241960380c0a0b0f86d80e6d019b024196038f40605058498fa070182cf41963e81c46030586580e0344814161b603814200f090d980e03be8141612603874060522865848710182c24196
  | 6, 2, 14 => 0x380c0a1007851800071c00c0a4550388c560b090658fa0701830161269301c0605078498480706814241165301c06650584994c1d01814240468301c06050582980e2301814171260380c16120436d80e6e1582c241965301c06120886580e2201814240460380c18100584980e030282c257e6
  | 6, 2, 15 => 0x380c0a6f058499d00701814246960380c0a8c0781180007018142469503da006100784980e030282c251d60001c06180906540e030297024116039d80a0b092fd800070803c24365018141645021ad800070e80c8a19503918060505c2d80e0b090646c0460001c06050f845448070282c8a366
  | 6, 3, 0 => 0x8e01c3a030284980e030583c2408601814200b22811800030282c500453700c0a0b0a01180e050602c243660000c0a0f0901140007018401e1450380c16140c81180e0302aa8161467100c0a0f0901180e86028482236603dfc42030282d8e2070e80c0a126aa01c060b0906580e030282c24b36
  | 6, 3, 1 => 0x1c180b090d940f8101814161263881c066c0906580e0302830161460380d7805090458060505848086863e80c0a0b2281180f8001814161261201c061005849800072300c0a0f51200d740505849a4c0701814160a602c8016121b01180e035c8141612612298065c0584980e0344814161f6
  | 6, 3, 2 => 0x387406052281180e6e018148a1160001c060c05851448070182c245760380c0a1208d6580e030286024b260388c066c0586594c0701814162860000c0a0b05011448030282c3e126b001c06051b84980e030284822bf60001c0a0f0a0d94dc030002c240460380c0a0b60b49800230181422045
  | 6, 3, 3 => 0x4101c0610078498460344814160463700c0a0b0f81180e990282c243661200c0a100784980e030587c3204601814de120881180e03430145c0b60380c0a60058498060505848086b60380c0a180901180e0309044320860000c0a580901140e03029ec24086a601c060507849800071080c0a115
  | 6, 3, 4 => 0x392846031702d8480305848320460380c0a0b096098000701a185c0b51200c0aaa0584980e2001814161b61201c06050586d806050802c24b260380c0b240587d80e0336048d21965301c4603028458480701814300a60001416451b0114487d018141e1261180c0a0b0f81180605059c024046
  | 6, 3, 5 => 0xaa01c0605059e980e030282c258365301c06052c0498fa030282c2404601816400b0f81180e030284a4469601814161f500119a6070182c241960380d0c05091a580e03028410e1261a81c06050904580024018401e12501814200b090118fa030282c24b260380c0a0b47d6180e2101a240a0b6
  | 6, 3, 6 => 0x8300c16120c8118002401aa8161258309006050591580e035e0401e1260380c0a4b092c999c030282c2404603a78060b09065a0c0701814161b61200c0a1208c8980e0d43014161261200c0a1005829800030802c24b25018000a0b22811806860283c240460391806050802d80e03b302c24196
  | 6, 3, 7 => 0x3814200b0a0d980e4a0182c241969301c0a0b090d98060505848ae046038740605092c99040701830161263e81c060c2684980e030284822d560380da8050904580e0344814d8126121f40605058298480302830161260388c0605078a18fa072300c0a0b60380c0a0b09185848070180016126
  | 6, 3, 8 => 0x1201c3a030282980e03c2014161264100c0a0b09065a4c0701814161461201c06100c0498000701814169553e80c0a4d090658480701814161f600090060c0584940e9b01814161260380c0a0f090218fa070282c283660009006100582940e03028b8241160380c0a107f82da680701814d8126
  | 6, 3, 9 => 0x1c3a03029e9406050584808966b400c0a0b0901180e0302848229d603dcc060b09065a0c0701814161f60001cec050591540e0336048320460380c0a0b0937580f4f0e80c0a4560001c060f0902140e1d01a1824196038e006860284980e1d01a240a1464100c0a0b091d5846210181416046
  | 6, 3, 10 => 0x3c3806050584980e6d0182c241960000c0a0b0d8114a023018145c0b60380c180b092fd8fa070e80c181261200d32050584980e2301814d819600208060b090654480701970161260380c0a87093498e2070182c8a196001f4064d090655c4030282c280464100c0a0c078498060505849a4046
  | 6, 3, 11 => 0x1201c06050c0518fa070181416be6a601c0a0b090d9ade071180c0a0b60001c46033606540e030802c24db6aa01c3a030906580e1d01814de1261208c06050581180082018301e1257681c46030282d806053602c24046121f4061005849806000282c240461201c0a18090d98e2030584832086
  | 6, 3, 12 => 0x3874074d02849a0c070182d1e1965300c16120c81180e4a018145c0b60e80c0a0b0a0118487d0282c243660388c06100784984882018141e1261201c3a030804980e6e018401e126000000e2311015048071080c0a0b612014200b090d986a071180c161961200c200b0915d80e0302840168f6
  | 6, 3, 13 => 0x3dfc060505849806052e02c240460380f0a05058498fa0302934240461201c06053604980e9e018146e12600090200b090d9400030282c3e0451200c0a10058518fa073b02c241960380d74050591580e034483c24196120340a0b090118002f1180c0a0b57100c0a0b0f81180605059343e046
  | 6, 3, 14 => 0xe80c0a12021ad80e8602a1c243660392806051b84990c05058486c04603ccc0605058498496801840161260001c94031702d40e2301dc80a0b63881c060b0906580e23018b816196018000a6f0584980007118ac0a0b50380c0a0f095618487d01814161460000c0a1f50011504030282c24046
  | 6, 3, 15 => 0x1c0605078a1448070e80c0a146039b806050785180e030282c24cb6039b806370906580e2301830161260380c160f0915d80e230181416c160380f0c05058498060b09065b60468301c060536049a38070182c24196039b8060c058498002401840161450387406053004980e4a01816400b6
  | 6, 4, 0 => 0x3b8806050904580e1d01a180b2063e81c06120886583a0302840240463ea08060c0584980e1d01814258260380c0a0b0961d83a030282c3e046038141612040d980e03080482219601af00a0b0901180f3c0182c241960380c0a100791580e030282c7c1260388c07200586594c0701814161f6
  | 6, 4, 1 => 0x380c0a1208c4980e030282c280860182c1e120c81180e030591432046039b406050906580e0302aa8164567401c060509045806050584808bf60181416120229d8fa0701994161260380c16120cbad8fa1d01814240460380c0a121a06580e030282c253f60388c060505c5580e0305848d2196
  | 6, 4, 2 => 0x1c0605059fd698034c814161268301c06a30584980e050904432366a601c065c05849a0c2401814301260182c241904011848070181424ef60380d74050584980e030282c24f56000840605058114000701814163953700c0a0b2281199c1d01814240460001c061007915406050584ab2046
  | 6, 4, 3 => 0x1c24110c8d9400070283c8a365039d90c050584980e0302850221963e81cec05059e980003029b02404501a180a0b0f811848073a01416126b027806050584994c2301814160460380c000b0784980e0302830164560380d120f0901180e030283c246b60001cda0309065400070184868195
  | 6, 4, 4 => 0x38ac06050904580e0302840162860380c0a100784980e1d01b04241961201c060f0906580e030282c1e1f603b580605058498000701830164553881c46030282d94c071080c0a0b60000c0a3e078496c00701814241161a80c0a0b09011a680701814161260380c0a1f09281800501180c0a0b5
  | 6, 4, 5 => 0x3a2416120c8d980e030584832ab65301c06053604980e6d0e80c241961201c0605092a180e030282c24fe60380c16120cac9806d40282c240460007406050a0114fa0701814162868e01c46030282d80605a802c240460380c0a0b09459848035e040161260380dfa0505849800070185022195
  | 6, 4, 6 => 0x3e81d36030282d80e0302c9016126039b456030906580e0302848680460380c0aa90901180e030282cf41960380c0a0f0915d80e230181420116018145c0b0901180e6e01840161460001c06100784940e038b814161260380c16120c811a0c070183c241960e80c00050901180e033604822196
  | 6, 4, 7 => 0x380c0a1234865a0c030282c240860381424111b011800070182cf41950388c42030283d80e03028dc241960001c060f0915d40e030282c295860380c0a102c04980e030283016126018143e1208811a4c073a014161260380d120b0a0658068902848220460380c0a1005829848070182c14196
  | 6, 4, 8 => 0x3e81c0a0b228d98000701840b01250380c0a140881180e030283c24d2603da00605078498001d018143e0450001c060c0584940e050802c8a3661201c06050591d80e0d0282c241961229806050c0498060507848320465301dd8050584980e03c4014161260380c0b790584980e03029b024db6
  | 6, 4, 9 => 0x38740689029158000307848320450380d74052684980e03000141e12603e2806050584980e0302a30161969301c06050591580007018141e1b50380c0a0b096258e2070e80c241960380cde0b0906580007019b024db50001c06123486540007018dc241950388c060505ce180e030802c246b6
  | 6, 4, 10 => 0x1201c0605092758000302849500450380c16122b9ad9c4030282c8a0460388406058682d80e03029b0240860380f160505849800070282c143651201c46030283d800030282c247551201c06050584980e030282c24a160380c0a6c07849ac00701aa81612603b00068602849800070682c24195
  | 6, 4, 11 => 0x3d3c060b0906580e030282cf40460380d0c100784980007019b01e12503cf03a0309065848230184016126038e006050906580e03a682c2419603c0046030282d80007018001e1250388c060505ac980f6701830161263e81c0a0b092b580e05058486c6b60001c068c058654486e0184016126
  | 6, 4, 12 => 0x380cf6120c8218480705848323660380c180b090c980007018141e1f50001c700309065448030282c255861201c1a0507849848a60e80c0a1263881c060505a39ac007018156a1260380c0a1f0881180e030282c286b60001c06052c0514942f1180c0a0b61201c44030284994c070183c24196
  | 6, 4, 13 => 0x1201c06054603d80e940181416126038340a0b092c980e2301a1816196038f446030282d80e0302848d20465301c0605092a180e03028dc24046039b8060505b4180e03029701e1260388c077d0282d80e1d01ae80a126a101c0605058498060b09064086b61201c06050c115848030848016126
  | 6, 4, 14 => 0x380c0a100586d80e030002c246b6018141618090118fa0701830167a6039280605318498fa071180c180b6b080c0a0b0901194c030282c240860380d0c0505b0580e2d01814161269301c06050584983a030282c8a0461201c060b0a06580e0d0282c240461200c0a120881180e860283c24366
  | 6, 4, 15 => 0x3e80c16120c8118487d018141645603a7806050904580e0302a3016046039b8060b0902180e0343480161963e81c06050586d8480706814160a60381416122b8d98061005848320461200c0a100591580e030282d1c1960387406050f84980007019701e1251201e14030284980e034303016126
  | 6, 5, 0 => 0x90061005915400070182d1c1950181416128901180e030282c285760380c0a0b0f9ad80e0305848322860008c06050781140e030282c258d60380d780507849a0c070182c2819603e30060505849a0c0302848220460388c06053782d80e03028309a1260001c4603029a540e2101814160e6
  | 6, 5, 1 => 0x1201c3a0302915846030282c08686039b8060507915a6807019b0241960282c24191b01180e3801814240460380c0a0f0956580007018309a1251201c46030802d8060b0915c320461080c0a100584980e030283c24bf6aa01c060c0584980e03449b0241960000c0a125001140e4a0181424116
  | 6, 5, 2 => 0x1c0a0b0d8d94002201814240450380c0a100587d806000282c3e12601814de0f0901180e2301848221961200c0a0b091ad8480701814301260380c1e120c82180e2301d340a0b6038141612690d980e03029bc24eb60387406120c8118fa210181416126039b8061208865800071080c0a0f5
  | 6, 5, 3 => 0x1180c0a0b021ad848070684016126c781c06050584980e030282c8a086b000c0a0b0901180e053602c243660387406050604980f6801814161460002c24191b01140e000282c243665301c46030283d8fa0701814161f60380c0ac10904580e030282f1c1260380c0a7b05849806050585032046
  | 6, 5, 4 => 0x3c38060b0906580e030282c8e1260380c0a6c058518487d01814161264101c0610058498000305850320450380c000505851856030282c240461a81c0605058a1848030802c301261a81c06050784983a0302c80240460000c0a8c078114480302840161260380eba0b0906580e2301814c00b6
  | 6, 5, 5 => 0x1201c060525849a38073b014161261180c0a100581180e0302914221965301c16120c8d980e030283c24d56018000aa9090118002401840161250380da80507849a0c240182c24196019b016120c8118480701815241261200c200b268498060005848320460001c3a030604940e0302a14161b6
  | 6, 5, 6 => 0x1c060505af940e052e02c2436601814161f0c81180f9001814161260380c0a2e058a1806050584a440460380c0a2e078498fa030282cf40463e88c060505811800070282c3e3659301c06050c04980f3c01a180a0b601815e80b09011848030282c245761a81c46030284580f8a0e80c0a126
  | 6, 5, 7 => 0x380c0a6c19849800240182c2457501814161f023ad80e3d7100c0a0b61201c1a0505851848074d014161260001c06450886550403028401e1260388c56050586580e2301814166160001c06d40784940e1d01a640a126039d80a0b0906580e2101814200b68301c06054784594c030284822046
  | 6, 5, 8 => 0x8301dc4050584980f4f0e80c24196039b806100591580e0302b9824d260380c200b0956580e030282c240860380d3005058498e20701814241160388c060517045800030587c320450380c00050587d80003028602404503928460305865800071e80c0a0b5000740605228114fa071080c0a0b6
  | 6, 5, 9 => 0x9006050586d4fa0701814d812603af00a0b090d980e6e01814160a60020806100784940007118ac16195b009006100584980e0302840d81260380c0a0b096458481d01840161260380c0b20058a1aa8030282c24046125a006050584980e234d80c0a0b60001cec0b0906544807019b024196
  | 6, 5, 10 => 0x380c0a650584980e1d01814201469301c3a030284980e030284822196b001c060505a3d80e030282df60464100c0a0c0584980e030282c8b5860381416121b2fd80e230182d821963e80c0a0c26849a0c07019b024196a281c06050584980e0302c3416126a101c3a030284980e034482c8a196
  | 6, 5, 11 => 0x208060c058494480343040161261200c0a100c04980e030291422046001f4060c268494000716814161251180c00050581180e030282c28bf63e81c3a030285180a6f058486c04603c3846030282d80605058e4240468300c00050584980e0b0906410366a601c06050c049ac0070181416d06
  | 6, 5, 12 => 0x380f260505849806053782c2804601b300a0b0f8118fa0701a8c161260380c0a0b095f180e0309044331260001c0a6c090d940e0305850320860001c06650584940e030282c2592612298060b090658487d01814301260001c061208865606030282c240460001c06053d84940e030282c29596
  | 6, 5, 13 => 0xa601c06054904980e034482c241960001c06054286d40e2b0182c240860001c06053605140e038f814161260380c4e050586d80e03bb01416126122080605058498480302970161260009006100c0494487d018149a126039d80a0b090118002401814161f50380d740b09065806053604832046
  | 6, 5, 14 => 0x3881c46030586580e030282c8a6b60001c06052c11540e6e0182c2457603dfc46030282d800073b014167a59a01c060b0906580e030282c240e600090065c0584940e05058486cd5603b500a0b090d98000701814741250380c161f090658000336048320450001c060505a2147a030282c3e046
  | 6, 5, 15 => 0x38ac06120886580e4a9e00c0a0b61207406050804994c231080c0a0b60380da8050585180e030284822b260380c200f09065848035e014161265301d340505849b1e070e80c0a12603ccc46030282d8fa073b03016126aa01c060505a3d80ed60182c24196a601c3a030284993c030282c24046
  | 6, 6, 0 => 0x380c0a0b1c81180e035502c241961a88406050584994c07019b0241960380c0a10092a1848030282c24bf60380c16120cbf980e4a018150e126121f43a030284980e0302848220462500c0a0b09011806053782c3e04603b880605078498fa070183c241960391806056102da98074d01416126
  | 6, 6, 1 => 0x380c0a0b091a1806050802c240861180c16120c811800240e80c201258e01c060c0584980f3c1180c161961201c0605050458dc030584832046931f40605268498fa0701938161260380c0a0f09449848070181416a563e80c0a6f090118000701814166151201c060b2286580e6e01814161b6
  | 6, 6, 2 => 0x1229846030282d80e030602c241960001c060f094494480701a241e1260181416c109011a0c070182c8a1960e80d0c0509011800074d80c0a0b53e80c0a0b0902180e2301814173f60380c241191065848070282c248060380d0c120886580f3c0e80d0c0565300c00050584980e050784832366
  | 6, 6, 3 => 0x1c06050928940e030282c3ed56018147c0f0901180007078483236501c8016120c81180e033604832db60380c0a0f0a06580e2301ae80a0b68300c16120c82180e030282c24e760181416a9090118fa0701830241160380c0a0b2295d80e210182c24196039b8060005849800071f80c0a125
  | 6, 6, 4 => 0x122981a05058498488201814301260388c06050587d80e030282ce01260001c060f0a06540e03028cc16126038ac06050784980e1d0181425916aa07406050901180e6e01814161f60387406050902180e03029bc241160380c0a0b091adac007018141e1261a8900605058498060505848ae086
  | 6, 6, 5 => 0x388c06050803d80e030802c301260001c06050a2a140e0302840161261201c060b0906580e030584832a1603da006050591580e033603c241961201c06100904580e030803c240461a88c060505811800030282c7c1250181416450c811848030282c24d569301c060505a95848036a01416126
  | 6, 6, 6 => 0x8301c06aa07849806890283c240460000c16450c81140e0300014164561a81c42030282da4c0701a241e1260388c060505c598480701814243468300c0a0b4781180e0302c80161f6039b8065c0584980e034c82c24196b001c06050582980e0336048320860380d1205091a580e030282c3ea06
  | 6, 6, 7 => 0x380c0a0b0915d8e2030282c240461180c0a2e05811800071180c200f50388c07170282d80e230182c32046aa01c060505a2d800070282c24ad503e500605058498e2030282c24b260380c0a6c05915806050787c2404603b3806050584980e0302b98161263e9d80a0b0901180e034301416286
  | 6, 6, 8 => 0x388c06050602d904070183c241960388406051702da38030282c240460380c0a0b0965580e100584832366018141639021ad80e2301a180a1160380c180b09011800034483c240453881c060b470658fa070182c24796038880605080498060509044086b61201c0a12088d980e05078486c046
  | 6, 6, 9 => 0x380c200b0a0658060508048220469301c060b09065a78030282c240460388c0605bc82d8480706814164561180c0b2005811800a61080c0a0b501814161f0881180e0302841180f63700c0a37090118fa0705848323669300da805058498480701814281160380c0a0f0a01180e0302830167a6
  | 6, 6, 10 => 0x380c0a0bb48498000701830167a5039b8060536049800071180c180b503b880605058518fa070182c28196b001c06100584980e030282c249663e80c0a120881180e0302a1c241960387406890906580e050584a243660380d0c052c04994c0305848320860181416120c81180e034302d82196
  | 6, 6, 11 => 0x380d74059c84980e2b01840161260380c0a0b0a44980ee20282c255860001c3a0302a2d40e030003c240460001c06104603d5c40305848320460182c9a120c81180e0302848222860388c06053604980e2101816400b603918060505865848071480c0a0b68301c06050a0458060505848d2046
  | 6, 6, 12 => 0x380c0a0f0f81180e2301a640a0b60380c0b2036049800072300c16195038bc0605058498fa070182c243260000c0a121a01140e0505850323661201c0605059e98000302aa4240450388c060505a8580e03029b0161260001c0687090654000305848320450380c00050584980f8a1180c0a0b6
  | 6, 6, 13 => 0x380c0a0b22d6580e1d01814161b60380d82120886580e033d82c24196b001c0605058518480701814246960380c0a0b22afd8000705850323658301c0605059e98fa070e80c0a4560001424111b01144807018146e1260380c0a100c0498480701860241960380c9c0b092fd80e1d0181420456
  | 6, 6, 14 => 0x1c3a0302829684071180c0a0b60001c06100c04940e2b01814161460000c0a1408811406053782c8a0460380c16450c8218000701814161f5039b016120c8d9a98070182c241960e80c16120c811848030283c240460380d32059002d80ee201814161f60380c0a0b2687d9da070181416286
  | 6, 6, 15 => 0x1b300a0b0901180e033602c281968300c0a0f09011848e201814161264481416121b0118487d0182c241963e81c0a0b3d0d98480701815180b6b681c06050584980e9e018141e1261580c16120c811806000284822046018141612022c9a0c0701814246961200c200b0906580007018143ea05
  | 6, 7, 0 => 0x1814161f6581180e030282d1e1961200c0a0b0501180e4a01814162860391806050581180e4a018141e1260392846030298da4c0701814167a69301c46030282d94c0702848223660380c0a870901180a0b0f8486c0460001c0605361154000701815cc125038740605091ada0c240181424116
  | 6, 7, 1 => 0x388c060b0c8a180e05058506c0460388c060f09065800030282cf40450380d0c8709065848070e80c241960380c0a5d0584980e1d01814161f601a1816120c81180e6e0183c2419601814161f0d81187a030282c240461201c70030284980e030282c2a1263881c060b09021806890282c28046
  | 6, 7, 2 => 0x18000a0b091adaa80701814161460380c0a0b0965d80ece0e80c0a1260380f2c05058498462101814200b60380c0a0f60849800030287c220450380cd83309065a4c0706814161263e80c180b0901180e030282c24bf60380c0a0b0929d80e4a1180c0a1160001c060b4786540e036a01416456
  | 6, 7, 3 => 0xc0a123481140003028dc240450380c16120c8218e2070184822196aa01c3a0302a2d8fa231080c0a0b62801c06050584980f940e80c0a126
  | 7, 0, 0 => 0xc0a0b0904408c000001c0605092a1400000380c1e120cad800e6e01814161270001c06050784832c000380d12050904580007018145c0b0930900e030282c241170380c0a0b0784808e000380c0a0b093558000701b500a0b09300000070e80c0a145000d40e030282c24c000001c060536049400a60388c060505b00006053782c24046
  | 7, 0, 1 => 0x380c0a0b09010d6e000381416120c8d9800070181416128930900e034481416127000000e23018141ea008301c060509045800077100c0a0b093000fa070182c241960001c06100584832c0003874060505915800240380c0a1208b0000e030283c240463e81c06050584832e0701814200b09065e387d0380c0a0b09381cdc034301416127
  | 7, 0, 2 => 0x380c0a1005ce424f060380c0aaa05849e4c0701a240a0b09380000070182c281950001c56030282c24c000000c0a12088114fa070181416120238000e1d0181640126000000e0302a301ea0701814d80b09065c0e03028401612023802c0070181416126000000e0b090646ca000380c0a0b0a06580000038880605092c180e034481416127
  | 7, 0, 3 => 0x1c06050585008c00aa01c060505849800000380c0a1809280000070e80c0a4550001c0a0b090d808c005301c060509045800030282c3e120230000e030282c252260392846030282c24e0001a240a0b090118007d0380c0a0b3d3000fa071180c0a0b603928dc030282c24e000388c06050802d80007019b016120cb01cdc9e0181416127
  | 7, 0, 4 => 0x122980e030282c24e000392806050584980e230181416120cb81e78230181416127039b806050584832e008300c0a0b09011800074f00c0a0b0930000007019b0241950009006050584808c000380c0a6c090658000701814161f02349848070181416127830900e030282c24e070e80d0c0505849c0e03000141612023a980e034481416127
  | 7, 0, 5 => 0x39b806050584808e001a81c46030282d8480701814160f0938000e030282c8a196005500e1d0181424c000380e400b09065800004100c0a0b092800007d018149a1250001c060505b0424c0003874068602849a0ca60380c0a0b09381c06059002c241970001c46030584832c00039b8060b09065a98240380c0a0b09381c06050802c24117
  | 7, 0, 6 => 0x1c460302c8016c0701814164d09065e98a60380c0a0b0938000e6e018146e126004700e030282c24c000001c068907849400710380c0a0b0930000e23018145c0b60380c0b200584808e003e81cec05058498000701a240a0f09300000070182c8a1950392806860282c24e008301c060505a3d800a601814161202301c46030282c24047
  | 7, 0, 7 => 0xe05090446ca070e80c0a0b09065cfa0701a240a0b0938000007018142434503d3cdc030282c24e0701a240a1005849c00000380c16120ca80006050583c240460001c06050591408c000380c164d0906580e035d014200b0938000e030282c24696001f40e030284822c000380c0a0b090658000701814201208b0000f3c0181416126
  | 7, 0, 8 => 0x3e81c06050602c24e001201c06050582980e2301814161214381c06860282c241970001c06050584808c008301c060507849800074481416121b30000e2b0182c2419603b8806050584808e0701814164d09011c0007018141612593000000701814281150001c3a030584832c001201c060507849a0c07018141612ac381c56030282c24197
  | 7, 0, 9 => 0x1e781d0181424c000380e9a0505849a0c7d0380c0a0b093800000701815180b5000900e030802c24d060380c0a1005849c0000018141e12022890fa0701814161270001c06053782c24c000001c0605091a54480701814200b0938000007018146e1250387406050584808e003e81c060c058498000701a1816120cb0000e034481416146
  | 7, 0, 10 => 0x1c06050584850c008301c0605058518007d0181416120230000e0343016400b60000c0a100584808c001201c060505851a4c7d0380c0a0b0938000e2301a180a0b60000c0a0b09010d6c000001c3a0309065400240381416121b300000071c00c0a125002980e030283c24c0003d3c060505849800070e80c0a120cb01c06860282c24047
  | 7, 0, 11 => 0x41848030282c24c00018000a0b090118000001814161402281c460344814161270001c075d0282c24c073700d120505849c00070182d82120cb0000005058486c0450380d12d40282c24e7d5301c060505849c00071180c0a1208b01c060505b04241975301c06050802c24e000387406050901180e03a6a180a0b0938000e6e0181424116
  | 7, 0, 12 => 0xe030284822a240388c060505849c48073700c0a0b093a980e0302970161271ac180e030282c24e000380d12050591580e231080c0a0b093800e2070182c241960001e9e1d0181424c000380c200b078498000001814161f0228000e4a1180c0a0b63881c06050584832e000001c06052284540e0302840160f0938014c070282c24366
  | 7, 0, 13 => 0x1b806050584808c000001c061007849400070182c2419023000480701814164560001c06055502c24c07018141612023adc007d0380c0a0f0930000e03028401e1260380c0a0b0906408f060380c0b2005849c0e034481416128938000e030282c3e1260001c06890282c24c240380c0b2005849c000701ae80a0b09300048a60181416126
  | 7, 0, 14 => 0x380d12860282c24e000001c060c0584954c073700c0a0b09380000070283c243650000c0b200584808c000001c46030586554c070181416126ab8000e2101814161260001c06050602c24c008301c060505915800070181424119130000e0343014241160008c06050584808c355301c060505849c00071180c0a0b0cb0000f3c1180c0a0b6
  | 7, 0, 15 => 0x3da006050802c24e003e81c0a0b090d980e03029bc16120238010407018141e126b00900e030282c24e2403874060505849c00070284016121b30000e2301814160460000006050591408a0701814200b0915dc000701a640a0b093000480701814161263e81c06050802c24e240380c0a0b26849c00000380c0a0f0a28900e030282c30127
  | 7, 1, 0 => 0xe05058506ca001201c06050c049a0c0701a180a0b09381c06050584822197000000e460181416a0701a19320505849c480701a180a0b0938000007018150e1250000006050584808a007100c0a0b09011800030282c9a12023000fa070181416146b04180e030282c24e00038740689028498000701814200b0a30024c070181416126
  | 7, 1, 1 => 0x1c46030282c50c7d0380c0a0b092fdc00071180c0a0f0930000e03430150e126000900e1d0181424c0001a180a0b09011800073700c0a0f0932980e1d01814161270000048030802c24a0701af00a1005849c00243e80c0a0b0935520c0701814161270009006050802c24c00a601c0605058498001d0181416120230000e030584822196
  | 7, 1, 2 => 0x1c06890584832c0701814212005849c00073700c200b09301c06890282c241973e81c46030282c24e00000740605090114fa073700c0a0b093800000701848221950388c06050802c24e000001c06050791540e6e01814200b0938000e0302848226960001c06050904432d4c0380d0c0505849c000701814161204301c06050584822047
  | 7, 1, 3 => 0x1c46034481416c240380c0a0b09065c000701814161235b000000701814b01250380c0a0b0f84808e0701a240a0b09011c00000388c060508a800fa0701814164560001c0b20058486cc000380c0a1005915800000380c0a0b1428000e6e0181416146000000e030283c24a000380c0a120881180007018141612ac30014c070e80c0a126
  | 7, 1, 4 => 0xc0a0b0906408c240380c0a0b092c9c000711884060505b01e9e0344814161270387406050802c24e073700c0a0b09565c0e03a6a240a0b0938000e030282c24576004180e030584832c000380d0c05078498007d0380c0a0b0930000e030284016126000900e030584832d060380c0a0b09065c0e0302840164d09380000070282c8a365
  | 7, 1, 5 => 0x1c3a030282c28ca60380c0a0b09065cfa0701a180a0b09380048071180c0a0b60380d0c050802c24e000380c0a6c0584986a071180c0a0b093c180e030282c2404700000060b0906408a000380c000505849a38a60380c0a0b093800000701814161b50000c0a0b09011d6c000380c0a0b0934980007b400c0a0b0930900e030282c24047
  | 7, 1, 6 => 0x1c3a030284024c000380d78050584980e030282c1e120cb81c06860282c24d270001c060b09065b6c0003a180a0b090d980e6e01816400b093801040701814161260001c06052e02c24c003e81c06052684980e030282c24196db800000701814161f5aa1f40e030282c24e001201c1a0505849800a60380c16120cb01c4603028b816127
  | 7, 1, 7 => 0x380c16120c821800004100c0a0f09280000071080c0a0b50001cdc030282c8ac000380c0a0b09565800070182c1e120cb0000e030282c24bf65301c06050584808e003e81c3a030284980e030282c241904380000230181416045
  | 8, 0, 0 => 0x380d1205058498000701814241150380c0a0b09045800071180c0a0b50380c0a0b09011800070182c241950380c0a0b09065800070e80c0a1250380d0c050584980e1d01814161260001c06050584940e030282c9a1260001c06050591540e0302c80161260388c06050584980e6e0181416126
  | 8, 0, 1 => 0x1c060505851400070282c243653e81c06050584980e0302840161260001c06050784940e030282c1e1265301c060505849800030282c240458301c060505849848070181416126
  | 9, 0, 0 => 0x70181416125
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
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
  | 0, 0 => 0xffff000003b8003fe203e00001ffffd00fc0114479fffe23fffff11fff
  | 0, 1 => 0xcc000c0003bfffff400301ff10180cc70cc75544050375dc30000ee000
  | 0, 2 => 0x770f8663819c6aa22efb5510000ff88f07d5445534ce3cce3ff10000
  | 0, 3 => 0xaa88fffffc407c3f5c3f1dff11ff155770007e807fc401dfc1f98e0180
  | 0, 4 => 0xffff0f86e800603301cf03fffe1f0ff88fe6ffc7ffc7fe20001faeff80
  | 0, 5 => 0xff880007fc40703f403f1f9800180fd77fc7ffc47fc7fe2038000ee032
  | 0, 6 => 0xcc00cc0017f81fffffff9a67ffe7fcc77000003bf9fffe3c3e00001e3d
  | 0, 7 => 0xff88ff866007ffffe23ffe00ee00efd700c07fc407c2aa22bfbfa01f80
  | 0, 8 => 0xaa88fa7ffc47e0155dd56598ef98eee88fff803bf83f301c30155101f0
  | 0, 9 => 0xfd770c07fc41fc731c000198ee180cc70fc7ffc47ff62000301fa01fff
  | 0, 10 => 0x77fffe63b860001dc01ffaeff80ff88fc7d5447dfffffc385fffe1c0
  | 0, 11 => 0xdd000c07fc400cbfe20381ff101400077fe6eebbae03fe3ffe1fa00180
  | 0, 12 => 0xcc77cc7fe807e3bfe2038000ee070cc00cc67fc4070001dc001ff101c0
  | 0, 13 => 0xcc70fffffc47fc3f5dff1f98eff8f00000f87fff8700ce200e00001fcd
  | 0, 14 => 0x2288338fe8066000003cfffa01980ee88ee7ffc407c7ffffc1f98001f0
  | 0, 15 => 0xaa88abf803bfaffffff31c6710471cc77cc75544443001df01dfa01f81
  | 1, 0 => 0xcc008c67fc457f775df31dfff0000aa88f07ffff8603fffc00405fe070
  | 1, 1 => 0xaa88a80554450362002319dd115cdaa88a867ebbfe3bffe33fcaaeea80
  | 1, 2 => 0xcc77fc7000057f555dc161fa01fb2cc70dc766384630ce20ce26710670
  | 1, 3 => 0x77e07ffc40000ce3c0e1551150dff88cc67e805603fe20001ff1e1f0
  | 1, 4 => 0xff87fffd536aa2229998e1f8fff880c0014401c00003c1b100198e
  | 1, 5 => 0x770007fc47f000bfc01dfa001800077a06ffc40603300331c051e071
  | 1, 6 => 0xffed4007e3b31c3301faef98e00070000000783eaa23f015510671
  | 1, 7 => 0x338aabba20801dffffff1154d028f0387ffc663bffe3fff551007f
  | 1, 8 => 0x5577541663be63b300331c6710671ff88ff87fc40602abffe9ffa01f8c
  | 1, 9 => 0x2ff03f7eb87fff3003f1fff11fffaa880f819c791c7300331dff11fcf
  | 1, 10 => 0xfd77fc77ebbfe000001565fff0000fffffc7803ba80bf5dff055511540
  | 1, 11 => 0xdd00cc0000078fc01dfcff5511fff0070c072abba80bf403f61faeff8e
  | 1, 12 => 0x3388000663bee3bf403f61100110efd70fc7fe807fff31dfffffa01f8e
  | 1, 13 => 0x338ff3fffc40fc3fffc065fa01d800000cc7554455f7ffe0001fffe070
  | 1, 14 => 0xfd07fc0f74457f4001fffffa001f0ff88f0699ff99c731c0305ff11fff
  | 1, 15 => 0xee88aa6803bf803fe217e5551157daa88ee7bbff99c7fe23f1b551150d
  | 2, 0 => 0x77f1ffffffe03fe23ffa00ee030fd00ff87fc457f40a20081ff101f0
  | 2, 1 => 0xff88ce67fffff3ffe20001fa0158c007703ffeb87e03fe23ffb98ef98e
  | 2, 2 => 0xffff0f9000000c000000655511dffaa88ffe8003980731dd70400efe7f
  | 2, 3 => 0xff880fffe807e0001dffffffffdcfaa88ba6ffc4000375c331c05fe04f
  | 2, 4 => 0x55775587fffe7fbf403f1dddf1fffff88fc619c78003f403fe1ddf1dcf
  | 2, 5 => 0xfd77fd8017f81f6aa22afa00efe0ecc77ec7803b800955dd164671e670
  | 2, 6 => 0x77339fe807e37ffff01dfffff8fff88fe6febbfe0bf403f0598ef98e
  | 2, 7 => 0x77001014401fc01c0001fff1fcf5500000003bf8ff300000000efe3f
  | 2, 8 => 0x7338814401c7fffc01fbaefb8eaa88aa7ffffff3ccffc0e198e198f
  | 2, 9 => 0xfff8fff000001c3ffe3bffffff5fdfd77fff8144003331dc31f980198e
  | 2, 10 => 0xff88fe0663867ffffffbfffffff8efff8fffd57fd53731c377d98e19fe
  | 2, 11 => 0xaaffaa7800380c3ffe03e1ff119feff88ae6800002c001dc01e000007f
  | 2, 12 => 0xff88fc0777fff3ffe23f01fff0000cc77f07fffc7e3bfe23fffffffff0
  | 2, 13 => 0xffffffed57fffffffffe9fff1118cffff50100001806abfc001ff11f80
  | 2, 14 => 0xcc70c077fc45737fe22b0000ee000fd770007ffc6738000001f771157d
  | 2, 15 => 0xfff8cc7003b81fffe2339800019feffff300fffc7e0331df37c0000a02
  | 3, 0 => 0x7f07fffc663bffe3301fff19ce0000118000001c7fe23301ff1154d
  | 3, 1 => 0xfffffff5547dd3401dffffff11540fff8aa6fffc000000000e1fff1dcf
  | 3, 2 => 0x775597ffc453001dc001fff1f8efff8cc700038800001c003fff198e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff1487d107d83e883ec00001d6f044f00500cd027c177c121f441f6
  | 0, 1 => 0xe200eb02d107dbc113c001f441f6ce70cef550cd5357f997ede0bbe09
  | 0, 2 => 0xf05dfefe7386022a866a9b54334090fa2010550cd534c63cc421f44020
  | 0, 3 => 0xaa19aeffd2eff7ff9d3fbde09be0155e651078227803c177c139ce19de
  | 0, 4 => 0x5fe65fb07d107d8f8b4fafffffffffa5dfa6f8e7f887e977c13ebcde20
  | 0, 5 => 0xfffff1485000513c113c019ce19def05df04f8e7f887e977e9a0b440b2
  | 0, 6 => 0xce60ceb07dd87ffffffedbe3bfe29fe7df04f82ef827c73fc43ebffebb
  | 0, 7 => 0xf1c6f100710075be977fbe1f641fefe74fef00c10082a866bbffcc9fd6
  | 0, 8 => 0xaa19aa6fd2ef82557995659fe59feae39aefff3eff7cf8b4faf54335df
  | 0, 9 => 0x5fe65fb07d107db39c30101f441f6ce70cef7ffffffc28003ade089e00
  | 0, 10 => 0xf05dfefff3eff7c38e43bfffcdff60fa2010550cd5342800289fffff6d
  | 0, 11 => 0x50445007d2efa6c3e882c81f4416405a20b22ff32fdbc73fc421c401d6
  | 0, 12 => 0xce79cef871007583e883ede0bbfdfce70cef07d107d816880401c401d6
  | 0, 13 => 0xce70cef7ff37fdbf9f7fbffcfbfdf00000eb7ffffffc06080400000144
  | 0, 14 => 0x2009200f82278000000001e089e00ae39aef87d107dbffffc521c401d6
  | 0, 15 => 0xaa19aeff82efa6fffffffe4316421fe7dfefd50cd537c177c13e089e00
  | 1, 0 => 0x8e308ef57ddd7ff7fdb7fdffffe29aa19a04ffffffffffffc521f761ff
  | 1, 1 => 0xaa19a04d50cd02628423bd5c735dfaa19aa6fffb7ffb3fcb3fcabcca20
  | 1, 2 => 0xfe7dfef800007595799565e089e92ce70cef67386778c63cc42630c620
  | 1, 3 => 0xf05df04fff37880c63cc435433409fa5dfa6f8227802beee8527f5e7f7
  | 1, 4 => 0xeb7ffffdb6a866a9bfcfbfdf0fa20fb00c10083c177c1314211de
  | 1, 5 => 0xf5fff14fd2efd343eec3fea088a00f05df0487d1008038803ac0316021
  | 1, 6 => 0xeb5508577b39c33bdfcfbfdf300d30080000002a8668135433409
  | 1, 7 => 0x2af32ac800003ad5f7756d018b010e7f967fb3fcb3fd54335df
  | 1, 8 => 0x55e65596738677b29433bc0304020fffffff85000003e977e9bfce9fde
  | 1, 9 => 0xfbb0ffff3a7f7838803ad5f775ff0a000eb18c7988638c23bdf4bbf4d
  | 1, 10 => 0xfe7dfeff82ef82400001259fe5828fffff14a8222803d79bd65543354d
  | 1, 11 => 0xd044d000000024bc177fbe14001d6c050c042af32883d79bd65fce9fde
  | 1, 12 => 0x1820106f3a6f7bc113c0114211defe74fef78227f5bf9f7fbff4a9fde
  | 1, 13 => 0x318f31087d107dbffffd77e089e0000000eb550cd77fffdbc51ffffe29
  | 1, 14 => 0xf04df00d71cd77cc034fae00001d6fa5df04f8eff8a438803ac14001d6
  | 1, 15 => 0xae39aa6f82ef8243e883ed543354daa19aefbaf7b887e977c13543354d
  | 2, 0 => 0xf05df04fffff8a7e977e9a0b440b2f044feb550cd77c286429bfffffff
  | 2, 1 => 0xfa5dfa6fd2efd3428000015c615de05a20fb7f3a7f7be977fbfbce9bde
  | 2, 2 => 0xfa20fb02d102c8000012554335dfaa19aef9806980579917ade0bbe09
  | 2, 3 => 0xfa20fb7822780000643bffffffffaa19aa6d50cd0273fcb3fc1f761ff
  | 2, 4 => 0x55e65597ffffffff993faddcf3ddffa5dfa698c79887c113c01dcf3ddf
  | 2, 5 => 0xf5e6f5907dd87fea866a9be0bbe09fe7dfef82d102c95799564631e621
  | 2, 6 => 0x5a2059782ef827ffffc53ffffffffffffb6f8227803c113c019cf39df
  | 2, 7 => 0x50c877c38c03bdfcfbfdf05a201002d102c83880001ebffebb
  | 2, 8 => 0x300d30080c58087ffffc53bfedbfeaa19aa6ffffffffc77fc539ce19de
  | 2, 9 => 0xfff6fff0000075bbfefbffffffffff05dfef850c853438e43bf9cc19d6
  | 2, 10 => 0xffe6fb26738677bffffffffffffffffffffffd2efd3739c33bd9ce19de
  | 2, 11 => 0xaa19aa680c100833fcb3fc1f441f6afbbab680000248006401200001d6
  | 2, 12 => 0xffe6ffb7f3eff7fffffc53dff7c29fe7df04ff3eff7fff9bfedfffffff
  | 2, 13 => 0xffffffffd2eff7fffffedb5f775fffffff1480000003e977c13ffcde20
  | 2, 14 => 0xce70c0457ddd7febeee8520032009f05df04e73867780000001573756d
  | 2, 15 => 0xfe7dfef800c877f294329800001d6fffff14fffb78a33fcb3fc0000000
  | 3, 0 => 0x300d300f7fdf7ff3fcb0519fe59fe000000000000003ff9bfedfffff6d
  | 3, 1 => 0xfffffffdd0edd3541117adffcdf64effbeb6ff3ef8240000001dff7dff
  | 3, 2 => 0x504454967f965b14111401ffedffecff2cff080208000024003ffedffe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 408 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 408 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 408 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 408 then wireAt i else 0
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
  | 4 => 65
  | 5 => 1886
  | 6 => 2793
  | 7 => 507
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa023a23f3b2a824ef0a35a6ecd434e9e9adaceee7a7d377e636b2b3dd5ccaacdc9749bdd541d43cd53e0d13cef301a0cb07806ec467a42cc465e5c4c3849970bc33c529bb627323a7cace36a379da46a0b802f8a0b62ef59a6cf78599d58a509161d1648d5f385e8adcff9e87b2db2685f1dc258320c57482f46fb080e2082d732aabb56f9678a86d447ea06b3b0b806aa5da89634f5976608bae255e79619e582e562b52f38d17501f93b64e24a69d4a814be648dbed5142052cfb415281a34150ada0368e43cd28656b72221a5fff2189ddf52016c1511ee5dbb51da872741d874b7c1404227e10bb158f0fc785e10af98ce20420103100c7afb3000462f6
  | 4, 1 => 0xff63ff6c
  | 5, 0 => 0x7efe3d707d0325507af86a407af7bb907a0fc8607885c5b07376f06072001d607029b2606fc123f06eeed6106e163a806d74b6b06c7af9f0664da89065b5e8a063bcc63062e8f75061d46d505dcae9105c5f66c05aa645405a39b9f0526ba67050a9bd9050654bf05014d5804c3cfaa04acaa85047424c8040405ed03f032c103c6528503bb7a2003a1e334038bc538033caef102ffa83202ff9af502b7762602aa7d63026699990258ef44023078a601fb84ff01f43f1101e1fbc001c11a8a01b9b60e0180d0ae016a565c011777e001006aa300f3c90200df43ab00de3f3a00cbfe6700c90cfc00c27d6200974c4500708c180067ae6200514ec9000f134a
  | 5, 1 => 0x13521a42133091d7130cd2d312fcbeaf128152bf11bf599811bbf7ff11aebffc1189791e1153bc5c11189bfc10a5eeba10422a62103905f410387ff2102e466e0ffa40a60fbfe1520f96b97f0efebce70ef46d2c0ec5805f0e91291a0e408c470e0a277f0dfb70ae0de343b40d9bdfd10d8db9000d7b182e0d71b4850d7096180d34c3f90d2eab190d1fa9600cfc36010caec5ce0ca1d35c0c8224540c6320730c2358a60bdfbb5a0b2713d40b14ddeb0ae43ee10a6c841f0a56e97b0a537df90a506d070a4223b50a35ad750a30ab630a26e99b09edfa8109b7d77109b30680090b319c08b2d8e30873633a0871e9ba086db9db086746f0080da19307f90293
  | 5, 2 => 0x1aed38f11aadf1911a9e3b1e1a7521cd1a3592711a2ef6ab1a2e259a19deafaf1992053c18c6607b18b6735d1838123d181f96311808b74c17deac2917c271a217a558c61786cc471786785e1774fa9d17637d98176036bb173bccc5173b28e617372f141735f9b31727832316fcaa6016f130b016ce99aa16befe5e16babfbc169b26a01683eee8166abd44166370b81663584d16514e37162e3cf816003df015f62aea15c06a0015b47d8415a9feb615a60354158aa0351588beae1584dc5c1568e69a154402da14fd5b8514f8cc4c14dc348d14b91bd514a8b8b2148791ba14532fab1435eae7141da2f113ff38a713eaff3413a5073f13827ff913699a0b
  | 5, 3 => 0x222b239f21f847cd21d8537021bf05bf21b4afdc21aa4a0621a9b33f219f2ea2218c135d217755a1216d25192161528d20bbf5ec20afd7ed20abe0a32099be9b208eb1c7206a0eac20652655205ed32a2039cb2420305433202bceb31fb5758c1fa39cbc1f87dcae1f8275c41f5c066e1f2e8eac1f16380d1ef2e2fa1edb55471ec944271ea5a0c91e5c4ace1e22a65b1e062db41defc9e91dd02e801db02e6a1dab422e1d9f67871d85073f1d76bfb71d4bf0701d305f901d21f03a1d02a7fd1cfaa18b1c7d2c121c2b28101c1ccce41c12587f1c0598d61c054c721bc388371b8081521b4c07b71b45cb371b4282631b40e3ea1b34dd501b28fcef1afc10a1
  | 5, 4 => 0x29e34f3629c6656829a01b61298e92492981b37b29759005296fa1e82928bbb0291c8cc82918293428d3511a28c095bf2870ee4c2858066b283918f92800e81827fa51c727f113f627e8b10c27d98ae827bfb29427b9bfe1277fe58b276b1f3d273c9894273511e72722e239271f89a226b5479226b1e4b426ace83a26aa060c26a8439d267aee61266210b22658e1772649bcdd25e381e325821d4e256f32c325500662252c6b412515df97251288082509ecc824dc2c3124cd12da24a8a5cf24940be124903f0c244e9dae24366b8b2425be1d241912c323c6bdde23a4d434237f2f132368ec29234b210422f267e622a2cc5822948b3e228054772247466a
  | 5, 5 => 0x319c3ea6318664cc317e3823317c0cbe315cb7043143f01930be1c5e30aee52030a0656c3068c0cf3046a037300ab5662ff4ed182fe3d31c2fc1ad942fa9a0c02f7dd14f2f6b57592ef55eb62ebe94dd2eada7fe2ea73a722e8544682e6ed2b52e69077a2e563b682e416d952e2689162e0f18a72de7c8382d99b8842d8a760a2d4ea88c2d440e0c2d42bb612d1f312c2cd638e42cd467172cc4e55d2ca7ac082c8a10b92c2cabb82c1305e02bd52ab52b998a8a2b7dc2442b5754b12b4e32362b41e8122b2be5792b1eeb432b121cbe2ad933792ad8eebc2abca5122aaaaedc2a95895d2a835de52a4706e62a38e43d2a29b8882a26947f2a0a06c82a052e87
  | 5, 6 => 0x3ae367bb3aacb4f73a7f014d3a7aac243a78543c3a5f799e3a34a7013a2a5d503a29a5ba3a2106c739fc7cc639dccaf939da462039a9bcb43990a5f4398cac64398c5eda397ef46d3976d1e6394e3e80394bf6bc39300af439171f4638dc9ae438a596b1389227b53888a8d1387e1883386d94d93850f3de3802edf837f7d98d37f3c48637e5020637bbec9637b700d337a7c944374d877a370c5b1636eca3b4367e1501367d2b96366c5fa335c527f9359935db3548877d3547be8735290d293515cbe434ad4f8834877f96347a1a24344f23313444e045342f79843393229c332f20f232c033c232b15d4a32aeb7a632043ad031d462da31cfc9dd31caf46a
  | 5, 7 => 0x45574416452bf8d54510c048450555b94502d8c144f3d72544f38a6944bb11614472058c43ee729343b9c0e24397c50d43910d544390e341434cf846434bd7e84344a080430acbdb42fa314842c13def4298308342766d9941f7bea041f550754194ff274143f4874127dd7740817025406774254036de83403015f9402f025f402e2763402a20ca4025bcaf3f97022f3f6c52513f4f968e3f14726f3f093b4c3ec04c513e8178553e6740d03e22ca723dcf5a943d9e9b013d5de08c3d4e10283d3224633cf7d7373ce90c383cbfc0683c6db55f3c6d7e8a3c44adcb3c3794953c04827f3bcfa4bf3bab49193b7ec8323b61becb3b51b00c3b2cab113af74033
  | 5, 8 => 0x4f87f7ef4f82ebdd4f6731104f451c674f14b0104f07ef164eda9d7f4ed383dc4ec2b80f4ebfe7704eae9da04e859a864e6724b44defb6da4de21dfd4dd7cbe74dd376be4db76f974d99d8d54d87b32a4d8270544d7c87c94d2dcd814d1612de4cfccfc94cc88fe94c9b4f6c4c63d0034c440a934c03e4b84b7a333f4af5a72d4ae97ad34ad8c72c4a8df1144a635bfd4a46a2254a1353a54a0d9da549bfcdc349a0739f499a2b9c48e8c914483986cb480b4e6d47d8245d47a7bfd64782c8ca475d61fd4734c63f472e25f746fc2ed846e1d58946cff4f646c07aba46a8cf6a469b71834699b7ec4656ea4f4610a13345e001bb45b2cfb44598a9814593d3dc
  | 5, 9 => 0x57d80a2157c9cded57bdcf6257b42f0d57502bb6573f7f9856f8fd8156d1d7fc56b200f4566ffdcf55f1d68355cf13bd5547486d550d7fce54f9d83a54f2e93354b1917b54b155885478dd8a545a367e5417b6e153885b93537f314053611e51535cce8753512adf533bbbe6531eb52b52efeea252def88352b9fb6452964945529252b7523252ae5211040d520c2a035204fe47520226cc51fe18ec51befa83518ec82e5184b9f1515040d6514071615103362d50d6ffdc50c6304350bcfc2650b8cc4750aa32f0507bac3150461ba5503af64350329cd9502c43514ff178d24fec76484fc88c7e4fc282044faf070a4fa04bcb4f8e8e404f8e5b594f8e506e
  | 5, 10 => 0x60f1b98160bdb11c609d3f43608ce36f6079c87c602eab06600d840e6003cc5f5ff5f49b5fd5b8075fc916445fb774a35fae663c5f8a91ca5f84236f5f5e21575f5a4d3f5eb170a75eac9e9a5e6cd9fb5e63cc595e4c6f835e2e0e305e221b615e0bbb295dff3a805dba9b265d4762405cd8e5355cb4b8dc5ca2244b5c8c02595c75ae7c5c45bcaf5c2ffbab5c2f64e45bb714a75b4e68af5b37eecf5b1e71ad5b1742365b1455405adeeb925ac85ae55aa641275a5f25e25a294e615a1e25845a09f1b55a08276959ec8f2e59b0c453599c3652599be9b2598c43de59684dd3596209025938970e59010a8258f770b158bc75a658841860581ca8d657ea620c
  | 5, 11 => 0x697b2f9d695a83ec69537bd66932b6e568d1e8bb68b9bab768b5839f68ac3abb687b669f6876e11f68402b8c683dcf4e682842126827ab4367e07a3467b3d576679f9f516782717166a9de58668425db666ed22a65d3e3db65b1971e65ab117f6530608164fdc97f64f02a2564ef030064e6925764b9fe0f64b5a36664b0a15464ab67cd64a63faa6471a6b06450ab42640ec9ea63fb41aa63c53abd63b90b9263b85c5b6394b5bd634f082d6344e096632adc6c62d06ac262c0b9ef6208524c61f8ef9761f0d0e261ca937561a53b4761a44cf0618ec69b61863044617b598a614ef15d61461bc3613af937613796596130f361612db623611172e760fce6c8
  | 5, 12 => 0x72e4d0c472b8082e72b6cf2d72a9d42372a8d48d7262329a724329f47219e7eb7216b7ce72088d3d71ecc13071dbbc1271c69bcd71c237b271bb1ed77155b6f471249000711f9992711c544971179f3f70f715c170ba3bf5708d1318705cc754704a39d67025f9457004d24d6ff0b7d56fb6077e6fa302a56f9e87496f5e82266f5c39c96f03fba86efe5e576ed77bb16e2afa1f6e23c2b76e04fe886d9720886d4b7d3f6cdb51786cce95706c848f076c6f13c16c3d0aee6c1727276bfca53e6bee216c6bca417f6bc02e716bbd81ca6b7353806b1f68df6b100df26af269be6ad4c4a16aba946b6a943b576a57cb846a2523d46a15eca36a0382f469efc89f
  | 5, 13 => 0x7c248f097c12f6b07c0683b27b5fd62b7b3aa15e7ac35fb87a93f6377a9031ff7a7d94ca7a7329ad7a485cc87a38d9cf79f725cd79cb099479a7c97079662103792596ba78e9e3cb78e450317878c72d786fbfda785e46d878351d3b781f5d7877f845f177ea0ab377d3c1cd77a6494377a1e62b777f1efa767c6613763c43c87624b7cd7620a4e07620424a7618c11075cbfda875c77b1075c69ced75a5aeff754025dd750e4a0674fe05e174fc4aaf74f517be74d10c5674cde69274cd8f0874b58862747865567478283a745ea5a073fd515573bac11273927135737a7e4273681245735c96f97346566c733476667321e0de730b7e8072ea3c4172e63e8f
  | 5, 14 => 0x82d9049382d86d3f82b5046382b16ede82a6157f82924d6a8274b8268265aa02825dd602825980d9822de4f982084dad81ffdb7c81f02b7e81e313a281d7714681c2cba181b3d79c81803bbd817e47528155a69b813e571a8129066381162d9480cd90658070fc6a8065b3608052efcc80458e5b800966738002133f7fd64b9a7fa44ca87f98b0177f95d5887f8c06697f89e2b97f6819a07f65f7997ef2981a7eb7720f7e9237117e3605ca7e0a78a77df212a57dd1898d7d8a34257d86d8ef7d6831ff7d50e6be7d1109297d0642d27d004a687cd6ad037cd46ea87ca911da7c9b141a7c84ef827c770f937c7656dd7c5ccf197c3f37a37c3efbb07c2ab355
  | 5, 15 => 0x8c8430c18c7968688c4fd8088bd5f27b8bd149888bca4c578bb8114c8baad9788b88e7d28b43c5c78b2edb118b2aac9d8b1988bf8addaa108acfdfff8ac1f0778a7e95308a5ce42d8a42d10c8a1402138a11cc0489e0341f89cd7efe89cd5288898da0bb89748524896aafdc88ca86ea887f5fa9886fe5dc8856fc138846397f8836beb787d1c805879f271d8714730c870a06aa86effa8086c80f6586b832ee869fe1c3865520a686184a3485a849fb8547d22b850067ca84cbf8fe84b5238184b24d6c849e951d84465b59842ecdba840e272483e926e083d6e63283cedcb683a00059836f177f8363197783511de183321eb082f5616882edf79c82d92057
  | 5, 16 => 0x947240d394605769945c5a92944f3bd694426236942a128794109be5940636ea9405026293f6c7d793ce347193b4560e93b0803f93abba6693a4cd4f938d660b9351035393389c72931883339308e5939302031c92d5bc2892b4184b92aa21219284d4899231c0b39200225691f3b19091c00c9391adbec990f1bc4f90d6cdab90c8a0479093931b902151338fef022e8feb91488fcddb368fa874698f95c1d58f9570a78f8e644b8f417b9e8f30abc28f2d45798f2ce7f58f10ca3f8f09194e8ec7a6cd8e4bd1cf8e408e988e13225a8de303d68db3136f8d99c66d8d9832398d938b508d770b418d74f4d58cf3f1128cc055338cb804538cb3bd398cb36e8b
  | 5, 17 => 0x9c34c01f9c29fe959c25a96c9c05ce629bd4a3029bac28919b9245df9b82986d9b776b269b48673a9ada78d19acec3579ac971ba9ac21c8e9aab11509a7a20849a751dfa9a56526e9a5327d09a525c3199efd8c299e3d2fc99c4dd0f9989313d997b753199763440995b8b309944443e99310a1c991da4c998d6b55d98b3bfd5983e66769838f87b981e90f2981b57f298139eea980b18069804c0fb97b6753397b21a54970d5e4a9706aef896d5dbf096ca515696781a4a96718f45964d1c5795d38be395d261fc95bda07495a57b95958fe1c79582bdae95635dac9531001194fef73e94dba47e94d204aa94b5e7e694b0383394a99e7b948701ab9483b7e4
  | 5, 18 => 0xa46c4adba43c3bc4a431b149a4193636a3c5d8e7a3997b1ba383013ba364b444a329fdfea2ec24cba2c62570a2b1593da2a5666ea26937f0a20ce42ea2082316a1f9681ba1e6fc1ea1c328b3a1afea60a1a95adea19bacb5a192f8d6a15fa4e3a152afc3a14070aba1078812a0f3c72ba0dfc7bba0b1dc2ca071f659a0619e99a012d7189fb0b2c89fac212c9f85ec199f717f379f497b9b9f1a89fc9f165fde9ef4cfa09ef1fb7d9ea827da9e7df8c99e488f1a9e1c73499e1c1c6a9e10d9329dfeb6b19df470609debd3409de47ea59dc496719dade8729da80f3c9d84558f9d7bc0129d3355279d24dcf39cdcd7619cbdd4849c78908d9c5b8cba9c411a6f
  | 5, 19 => 0xac599f26ac41745bac2de2f9abdb6899abd8e7a6abc06752ab7dce0eab69660dab605520ab0d4685ab038617aafcbda7aaed6013aaa6aefbaa661367aa5e5fb9aa0c3adda9e72701a999ef87a99762fea9840ffca97bd0bfa978c88fa912655ca90de1e5a8d541e1a8d51735a8a49bf0a890ca83a87fa504a857c1d8a84edecba8127a69a80cb72ba807a91ba7f05cd3a7c7453ca76878aba7680dc9a763f1c2a747f63ca73f0635a6f381f9a6d3b7ada6b80c96a69a4794a69781efa68cb6eda67bf1d6a661b02da61c009ba6097b51a57d1fdca575048ea559d208a5433dc0a53249a5a5049c22a4f7fe00a4e2d16fa4b1f613a49c0892a493c984a490cf1b
  | 5, 20 => 0xb4ba262db4abcc26b4a94452b49b635db48c2aa6b4881d5ab469d263b44dfb5bb3ec98edb3973d5ab35ea322b357f27fb35636c2b33d7c2ab33998dfb326cdcfb2a5ba77b2a2ddf0b27f4b3bb2597109b20a8f09b20178b6b1d3fcf9b1c8d2d3b1c65416b1c2b8ebb1affa79b19e8e42b198aa64b167a59eb1406d65b0b0bd70b0a34f74affd312bafebf2a9afcc21edafb7b22baf92aa2baf8599b5af83260faf81fc54af178664af11876aaeec914aaee40e29ae97acd2ae90b106ae3075f4ae2bee29aded8202addcc478addaeb8ead6fede6ad3db9d3ad2f85c8accefedaacb77915acab8d40acaaf650ac9c6973ac84f438ac83bb19ac7e500cac616db7
  | 5, 21 => 0xbca93bd9bc66ef02bc573a0bbc5240efbc4ea3b9bc253138bc115e0cbbe37ac7bbdce1febbb78c4abb9ce90ebb9168d8bb76049bbb20a908bb1d3534bb0ee1c3bb08f0e6baf9be6dbaf6ae0fba94590eba88a8d8ba4c6778ba3f7d71ba20438dba1b872dba0389fbb96cab02b93ba220b930e9b4b92a2597b921b422b8ef936db8cdcf28b8cc6574b894313fb876e033b86473d3b8524019b850a524b84b4572b84a3a56b813701fb8110c85b80f843bb80c8a94b803ead4b7e999b5b79821beb7913b96b78a7be3b73b0e7eb72c1f9ab720c5bfb6f7de9eb6af5ad5b698a855b68e57c8b6370a98b621f21ab5fd4430b5e3d33db5bd9a6cb553970ab5213178
  | 5, 22 => 0xc533fc4fc521bf6fc4a530c6c48378e5c4455ad9c3c26647c364a046c350388fc34ce748c33a39f0c32c3b97c32c30acc305114ec2e94eaec2cbfa7fc2c76c3bc2992c75c283ec3bc25c697fc255c6f3c22f6a18c226c246c20d7f32c207c6acc1ddf640c1dadb13c1da0eadc1d9958cc1d431cbc1aec9a7c1a9de49c174138cc1528337c12c5ce7c1286e71c0f9a1eac0f965f7c0e93158c0e01a26c0c0edf9c0b8adeec0b5dd1ec0a95944c04317f5c04024b5c02af74cbfe8b388bfb05672bf417500bf39f400befc64f3be7b379bbe38736ebe2a3131be14abaebdf0b9f7bdd24ba2bdaad25dbd8b7666bd5eb638bd2278a3bce70b4fbcdf327ebcd490a1
  | 5, 23 => 0xcde80836cdce2250cdcac32ccd422ab3cd062e11cd02aab6ccfd5fd8cce67db4ccda4720cc9550efcc912221cc796335cc63a51ccc3c7f4ecbd7abfbcb97be19cb73458dcb3a31e6cb232cd0cb1a3416cad72230cacacf8fcaca33aeca7ce603ca538cdbca3a522cca266e9eca201100ca1253bbc9feea08c9bb0bf5c9b0d7a9c9a277f3c95e3fe8c9463f64c8ed4b0bc8e8f638c8e055ebc8dd7d49c8ab600cc8aa0220c87c892ec86d6de3c8697151c85a313fc7dfd566c7af1146c791b583c785df7ac7585d7fc734b9ebc7159877c6f83debc69b7241c6808357c6782353c64b6c7fc64616aec6308b1dc5edcca0c5d032ecc5b05e42c59342dac59155d0
  | 5, 24 => 0xd783507dd77c98c4d7376358d7205053d71617d5d706de4ed6fe4232d6fc8092d6ba86dbd6af8af0d67d7619d63e266dd63563ead61b302dd5dc7ea3d57b282ad541b7a3d52cfc65d529aacfd4bd7d8ad49a73b6d44fe6e2d40bf634d3ebdf9fd3e91189d3e7afc0d3c917f5d3a27e8fd375bf09d369d9bcd350e7f0d32e6e7ed31af26bd3150e8dd3133fb8d307b207d2e365dfd2d21372d2cf1cdcd2c4181bd2bf6669d2b0fe35d2a22685d1eeb3ced1450f49d1250926d10e0714d1073711d0ea13f4d0a0b04cd0593d88d015936cd013393bd006ea9dcfaaf9becfa0f312cf8693d7cf7dfbd2cf4bca8dcead46cace760c0ece52c4face109403cdf71ee9
  | 5, 25 => 0xdf773667defc75dedefae885def088b3ded672dddec1ed69de40aed6de216f3bde08b2e0ddfbc127dde096f9dddbba21dd986f77dd8aea58dd82f807dd370ae2dd3164cfdcf8bb63dcf4b0e7dcee4c5bdcde0780dcddcbf3dcbd011ddcbc4388dc94bc9bdc628c99dc33d64edc2c6b03dc215e5adc08e73cdbfe1f10dbe5b059dbd59c8cdbce0057db996a4cdb71a258db59c1c8daff2ab7dae7ba48dae7503edae5a951da9d5b0fda9b5545da733140da6754e8da4183b3da053b21d9c0b8f7d99ee148d9622d46d9509912d943ef6dd93ccebbd92212add90fb511d8fc4bb8d8f0e129d8995dc3d88fa03cd88a6e98d8846856d8517f7ed84753fbd7893004
  | 5, 26 => 0xe773e703e737fa44e6a54fffe6946fc4e65d4ab4e655e86ce64a60a7e645bf55e6364447e62f9111e627e776e624985de608ddc3e60012d8e5e2eff0e5c3bbd9e5c3bbb8e5c1bf02e5aa2ad9e5a5c6bee5997eb0e597422ae5632a44e541e668e534325ae52fc3e7e4ec5c60e4bdaf8ee4b4aea0e4791a88e46cd8a6e4405660e41bcfd3e40457d6e36974dbe33c6787e319b5e2e2cbda27e2b6b4a8e266bec4e2630d46e22d9c9ee1fded14e1edbf6ee1c146ace1654f10e145426ce115f701e100c1fce0fed241e0e5bd12e0af2babe05b7550e0464826e03682f5e03311bae00cf3ffe0019ec9dffab633dfef7028dfc7c81cdfa110d6df98b057df7c86d5
  | 5, 27 => 0xf024d0f6f017b29ef0150e22eff2fd65efe75475efe49328efc8edc2ef6f0438ef3fd7d2ef317dcbef207daeeefde6aceef924f8eecbd261eec8ee78eec25827eea19148ee91eb74ee696fe9ee2e123dee05c97bedfd1847ede85006edc84c2cedc83248edc1ac3bed8d6668ed8b587ced630e94ed54074ded53d943ed2de3dbed1c41b2ecfc55ddecfa33e6ecc1a277ecb9b037ec90cac8ec71927fec6fa3d0ec4e8478ec41090eec1085feebfe13bcebcdf2c0eba5c498eb366f15eb1d92a1eb05bd32eb00eaf0ea9071f5ea551263ea388955ea132764e9c1cc33e9b4686ee9b2644be9879694e95e5a8ae9479cbee83d80f0e8330960e817d66ae7bfa2fa
  | 5, 28 => 0xfb47f8eefb2bf726fb2a8ad6fb213188faaec3e7fa8ed545fa315f97f9f4aa96f9d2ca1ff9bb98bbf90865a2f8d8e1a2f8822429f877ba1cf8125cc6f80c9279f7f89598f7ccf0a8f6f65b19f6eca0a7f6a9f486f61ff3e8f60f0cd3f60d2cebf5fbb640f5f76117f5bb0052f5a65aadf5428c13f50e5a7df500c6adf4fba960f4ef85eaf4b3e2dbf493d439f46f4e8ff468b707f463c8edf45aa78ef43992ebf40edca8f3c8e07af3c5a933f39362b8f3728191f333b5c6f30369f1f2fc91d8f2f1c167f2da04b0f2af3936f298d5d7f2899c79f22f3d77f207dd84f20589fff2045f14f1c0c023f1bae14bf1b6e6f2f186a4e9f09491dcf06984e2f02db380
  | 5, 29 => 0xfff94fa8ffa3f415ff9b3e67ff2a7d36ff0af44ffefa912cfed96a34fed2b95afec248ccfea3bdfdfe87be75fe4fe948fe45ced8fe3d754ffe3d3118fdc2d9b0fd7adeb8fd786f61fd581430fd3b3427fd108ddffcd6ace9fc881907fc66f20ffc3bbe66fbe42918fbb6a548fbaed3ebfbae2016fba9e537
  | 6, 0 => 0x7c8b25707c0faa807963e160702ce1306ffb00f06c75cb906c5a29f0696a89d066ea0530658a6ad0633afa806289bd1060de89705e30c74059058260589204305810450057047e9056e5bb90532dce4051e6fe40517f4bd04ef4e1e04c01d730496729d048f49570489c3900488fe39048389a7046c5910043c24ca043b7792042f0bce0426ac8b03b86fbb03a5cd2f03a3a09203732ac5035dee4d033f2260033350e50318e95c03074d0d02dd02100292e66d0279aee4025ffa9d02361e13022ec3ca0215ae9b01fab9ea01c0ae8f019d1e4d016ad401012e0fde0110e19200f7b9a500e9e49100b2a15900712d2f005db61600247b98000301880000d8fa
  | 6, 1 => 0xd7cdf9a0d6df93c0d6be9a80d59fc0a0d2b81f70d02b7ca0cd5b6210cc31d990c8fcc2c0c618c760c3ac9150c14f5d50c0c30e30bdfbb5a0bdaf46e0bc438440bb4cae70b4b2d6b0b36f4e30b2af09a0b12f7dc0b10d9d80b04c0d00afd82840af1d0190aea6c850ae759fb0ae321810ade87150addd8b70acda9380ac433dc0a71277e0a6110d40a60b3610a4b64010a2eeead0a03e2b509ec53e709e8e43009e2bbbd09d84c9c09c00d9a09a64313097b66250979ac6b0974d4bb096bd90a091444e6090d6eb4090b319c08f13c0a08ef343008d8769f08d4d93208c7cfc108beeedb0890cd08087b1dd7086a275f081087f607f93d8a07ef234a07d54001
  | 6, 2 => 0x13521a421337f341130cd2d3130995df1302018512fcbeaf12d69c4612a81bdc12a60e9812857e3a1272023712564ce21233ad231220b9c9120ed02d1201859111f9599011f3001b11ec0d5211ce01b211a2b32b11929912118907dd117b8009113a267a1116c04910d0c2cf10d02a8710caa48a10774246105d5473105287fc102a31f010273c721016b7db100ec4450fe263470fc6631b0fbd7c770f85a7240f77052f0f528fb00f138ea00f0dfb0b0f0d163e0f0bfb1b0f09a4000ef46d2c0ed8df920ebdb6db0eb40c5b0ea5cec30e98986b0e97e0e60e93418e0e83f8d60e4c8d730e063a530dc639c10dc07dda0dbdf4850da184080d94723f0d809658
  | 6, 3 => 0x17ed666517e28e2a17b54efa17b3244217a54eba177f4ca21752c815174e84161743637d171bb45e170b7d6b16f7a78616f49d6616f24c1216e0048016dbe4e816d5dec316c814e516babfbc167f9671166c11a616331aa2162b9ae9161d4ee515fd83de15f7363e15e7d96d15c7025915c06a0015982d791577328c156bc72d1566c4a3153e8797152b456715144a8f150f85d114e8bbe114e3a3de14e17f6b14d7b51a14d4992f14a587d11495c9761469b9c61463bf2a1463a74f145d2d561455f85e144f3efb144ed87b144dd237143f2b5a143340301424f735141bd5751417c3721406f3c513c9711013c5760f138543d6137692ce1371127813706bb7
  | 6, 4 => 0x1dfb34611dfa2eb11df12b021dedd7871dc1954c1da8463e1d8beb3d1d6c0d851d39514a1d11a3431cf16bfb1cd471691cd1c9521cc248731cacec851c9ff0f71c9469691c90e6aa1c53e64a1c37d7fb1c27b8bd1c2455471c204c9e1c1d492b1c15f5f71c06c39f1bba387b1ba5bb851b9dc5711b716d8c1b4ac88a1b3ab03e1b13165d1b0ec2551ae49aed1acb54c71aabfae81a937f741a90f43e1a4a54ff1a189c761a017b37199abba71992053c197de8f8197507f61949af1519435912191b5bbf191596d419142d201905eeca18d71ce218aef6d218a4dea5189da5cf186ec5241862f3a61838123d183324fe1826d968180e40ae17faa3b917f4141f
  | 6, 5 => 0x2396de95236f8275235ed6af2346e1472340fd4e2316471122fe75af22fa79c022f7a82222f10c1322dbf21d22db91ab22d6efac22c3274a22b7764922a99ccf2221f28522149fc221f76a5921ed36e921cb459b21c6893b21c0536b21b3d47f21a8620b21975b1f219348c1217bff2c215f04ed214bc1e121316302211f045b2115b8de21011c2e20f79c9a20b7367d209e5cd7205f4d0c20462c59202bceb3202bc0f71ffc4ecf1fc156e81fa39cbc1f8275c41f55dfec1f3c707c1f20328d1f16380d1f0baa1b1eed030f1ed749601ebe9a781ea518591e8bef141e69702e1e50a10f1e4e019a1e3bac671e33f1491e2ba0b81e29e5df1e22b53a1e069e72
  | 6, 6 => 0x286f9245282de87027d98ae827bebc3027b3f4b827aacd0c27a80995279535542757a87f272d6b772729d2b427249392271f89a226ed38ba26d4a99926d38d2826cd6db326b5479226b1e4b4268bc142267fe3632658e7dc264f9a5c2636464826332dc6262f66e02627e4cb26178d9e2611cae625f416d725dd5cc925d9f26225d0caa025bfc91825bdec5625b95ee125a21d0f258c480e257b7e52257b219a256f68e0256ea389255a75d725500662254918ad251a9bf72515df9724f8de6224daf21d24c6014e249dc94f249b183d24903f0c248a348c2463b4342460e841242c3fe624298d692422b03e240d8b882405684623d9e94023d00b4823c6bdde
  | 6, 7 => 0x2f30798a2f1339232f0915632efbc28d2ea9cb292e9aa8242e917f212e71161b2e66b1202e61f2092e2fcfe22e2689162e2044852e0794482dc1c4a52dc155d02dbe63ba2da820352da2906d2d9c54012d7ff8962d49553e2d2c60c42cde55712cdd901a2ccea50d2cce0db92c56ab272c4e14922c3561912c3517152c0bd98a2bf3be612beab2922be4164f2b8bef982b5ec1a52b25634e2b00d0ed2ab416b62aaaaedc2a726e492a4be9df2a344c6a2a297d062a01ccb429d57b0529d07e6929c3318f29aba70229a354c32992f3a629759005294bb8b0290f041828ddbdec28d3472a28cbdc1928c7924328b3b17b28a8ac5c28a52ac728a46805289e87ba
  | 6, 8 => 0x352342d8351d094634f8b46c34f2cc3e34a6e37234a462df349b33f63461f64d343eb3263416a49c340a509434073bd233eec38a33ed459233d80d6533c127b333be143a33a45a8a33937db83387c6703343ef3c3343e39a32d3405c32bbea883294f1a6327fc01f32559be5324f4c7a32459d3f32326be2321bd09f32100236320ffb4d31faa9a731efdee731d5e04331cf5b04319d99df319386a43179ff713164d712315e8b563152f94b3143f0193134c16c31255c9e310730f830f87bda30e5e76230b117c63084056f3055042e3020bb003018df953014fc942ff6bcfd2fe39c9c2fe0ddd02facb0e42f9634912f7dd14f2f61f1a42f4c3cfd2f43fc84
  | 6, 9 => 0x3b1c905e3b0eb6053afe11df3aa0dc143a8e0deb3a88b32d3a78543c3a3a53b33a35cf363a33b4c03a21de313a1a6a8b3a1299693a0388bb3a01d00539ae5ff13999b5dc396c74f23961516039589ce03940cee839398c84391c7cb8391aeb9a3916efab38f835a138f0115738e260a038d448ec38a6ef7738a0ea4c38888d09385a00c338584ab2381cc9a237f7c94b37d3d8fe37cb182937ba001a37967b253773a45a376c07f43758a0b837540943374ec3e53737592a372a479836d177ef369147d236872eec366e0d2336663ee9366091fc364af261364724a536348a5036263e9335f3e15035e7b92135c68cc7354f30d8354ef4e535464692352f2a30
  | 6, 10 => 0x3ff7a8783fed4d073fd9bb9f3fd137863fa421893fa373bf3f8a14e93f63e2d23f4a3df73f40ca6a3f3e42403f1d5b413f0e78d83f04b6753eea90063ee2082a3eb949263ea91bc93ea71ab03ea655593ea108873e759fee3e6432263e5633f33e5478f63e546a2a3e4f75373e39e60c3e2b7ed43e0d4ad33df8dc6a3deed8d13dd06aa33dc742f73db884113dac77f33daaf50d3d867f143d5665d53d5453633d4e10283d32f6343d256a6e3cfed65e3cf96d553ce90c383cdc84473cb1320b3ca4834a3c9cfad33c8fe01c3c7273ec3c714a063c3f67b33c22e08b3c15c8033bf165523be4d1283bccd1823b92b1ce3b6583fa3b49ff043b2e37d43b2b2d80
  | 6, 11 => 0x4788d3004782c8ca472e25f746f2fd0b46ec485246e1dd7f46cff4f646b20ed7469950434696769c468606aa4666bf6e46525a2d46261df44622d3ba4604727f45e001bb45b6db25459a9e37457eb7a645665d144535ec66452f2576452bf8d5452392f24520b7a1451864d144b001fb4494497a4489945a4483270b44803f4944686d6244674596445f6f7a43932059438f5a224384c70243664e29434bd7e8431ade2a430178df42f19a6e42e8a39f429af6de42973adb4293bad6428d03544220337241f0a53841992b20418ae4c34188c1e541887fb8416c24c44169a659411e4eee40a33cfc407b7965406f0e4a405a526d4050bb404021dfb73ffa69e2
  | 6, 12 => 0x4ce81bff4cc11eab4c9f68ef4c8ec1674c8880ec4c7a1e3a4c71d22d4c6898454c5fb0ae4c2d6f414c17dab44c1113e34c079e4e4c0581404bf12aa94be30a7e4bbe3d314bbc3e6a4bb056664b9420f54b6ba6c34b64397b4b2ab3e94b273c964b04c1e24af656f14ad7f59e4ac220864a9023c44a7d40594a320d914a14f2c849c04ff549afc52f49ada04949a52f42498510814975830c49492b114943688048fa91e048efa41d48d4e29648c7eb20489c5013488542c24866d0b7485001e4484e13f4484262f7483d3eae4833aab3482bbd39482544d747f930a847f675d247ef068147e1d63d47dfadaf47d8245d47bdfd5c47b69bf247a8c8d8479cd075
  | 6, 13 => 0x51c7b8e551bfe72751be297251aefe8d515a7b84515040d6512422d95105428d5103362d50ce08e550c9518450be142250b0460f50aa94885093d71a5076ed48505e32f4503c3ed250329cd9500590284feb27d24fe315494fbbc8ce4fb62bc74fb414b64faf070a4fa4d6cc4f8e5b594f8e506e4f8c1a5f4f6aa5084f6731104f5a4ad44f1b7b1b4f13abd64effc1504ee970cf4eb239ba4e94281c4e7adee24e4f22b54e4e345e4e3017b24e1f2d914df8d8cb4de114844dd79d914dc7e76c4dc0d3ee4db270fa4db10d124da5ea784d9f1c664d9f0dca4d9cde6d4d9ba0ef4d89b3e34d8640f64d6b39d04d67988a4d2fc3374d0e9fcf4d08c7c24cf28076
  | 6, 14 => 0x57a2a2bc579c512c579754e8576242ec573d8064573b9771570f908c5708c94756d997ef56cb9501569c8b905684d0bf56832b8c5682e3735673f0865670abdd56664a6856514cbf563ab13655fd634455e5a24855a81a555587181b556b85ef554f6acd554def97554dca36554c25625531ac8d550d7fce5500f15154ea5b3954c7fe4b54c4ef5e54b1cb1254a1f24e549af0b2547ab0c5544d4f7b5441f528543adcfd54206d4c541ed8c053fd9cbd53fd7c6d53cf60ba53b9c923538d46145389b1ec534617a15334a87753326c6753322eb4532d61ca52e83ce452b9fb6452ac8b0d526e3f6d524ef521524c26c0523b009f523252ae5200147151ebccc7
  | 6, 15 => 0x5c366f4f5c2e13b05bf268a55befb5145bd38bd65bb39c3c5ba44ac45b80af095b54ea785b4d11615b4cf7925b37eecf5b2530895b1047ab5b0f668c5afd0c095aef5cb35ae5fc255ae4feb15adeeb925ab570fb5ab2d7be5aaee5f65a80ceeb5a7c92f35a52c6e95a288e6659f696eb59ec8f2e59c346e259c0120a59bcb09159bc7fc259a371cb599d6019596861d959667616595e5af25958d55559362dbb5916668a58fe586858fdc3c458f770b158f594fe58e6f25c58e44f6e58d652b458c905b058c2679458c15e0c58c10e9558c0b2f758af978458a866df587fe056586544815861853858246f7c57f58c9057ea620c57c0103057b46a9a57a41dad
  | 6, 16 => 0x621ddb1a61bc9c5761af845961a44cf06169b130614ef15d6135a2276128975c60f1b98160c0382e60a891c260a495d3609914646085dbc9603956e36011f9b3600061665ff5b7315ff03dda5fd924e85fd2981c5fa419185f8bfe035f60a3c25f5fde6b5f5e21575f52bbfb5f4013645f3ff98c5ee600e35edbaede5ecaa8dd5ea6a27c5ea5dd255e9a7f7d5e434cd05e3495f55e2e0e305dca18cd5db6bff15d98e1e15d6197275d5f48ec5d4222545d3e4bb25d2650f05d1d5c4c5d0a1a1c5d06ad025d0363f15cfe4b205cfdc3685cea13945ce172e85ce0dbe25cce308e5cc8b9795cbcde265caeb9bb5ca83fc25c865a945c80fd535c4f4d8a5c4cd6fd
  | 6, 17 => 0x687537226874cda5686acf246857185368548ee6684073cb682a51de682968fe67d1ce11679d754467827171677af32f6767c98267614a79673ac156670424d266d7558c66bb133666b4829a669bb37b6686bed36676b324666183d7664a403f664646cd6645411d6634c0d86633fb81662bd7b8662b309f66164f1165e0e92a65d9036665cfffb765bcbe4665b1934865b1089e65871af365868292657c7ef9655e10cb6554e91f654f3c7a6525e0c6650d8ca264ecbd9864cff18e64a6390c64744e666472cb296464de7f6432baff6423b4916421cea563f4caac6396c1a46338a860632c138f62f7203662ecbb3b62c36fa26294c3f26294660f62446dd5
  | 6, 18 => 0x6de254fb6dccef076db314ae6da3b4166d8493bc6d6979df6d60f2036d58f2016d5692376d4cbe696d2604896d1f6a6b6d065b786cdb4d8a6cd7b3176cbf40b06ca53dfe6ca34cf36c9fb0bf6c6f13c16c12b7dc6c11d04a6c10cd336c0bf1076be43cfb6b82c1936b6e814a6b5cce1e6b50b8c06b26a4176add4a646ad2e5696ab335c56a9a31786a93e6d56a694e416a6259386a5f52f46a54aee36a4e82cf6a3262896a119ba76a06179069fe6ca769fbe99b69f606b969f3747769bbe99a69aa175969a14e6c69938491698d0c2f6980947169803d496967b87b69402742693f6148693aca896925c4b468ed33c568cb0d7368c5e9e4689337f6688d45ed
  | 6, 19 => 0x740e9d5073cf4bd473681245734be359734b5860731d9bc07316c80a7308fdf972f94ceb72ea3c4172e523c272b8082e72b31aef72a9d423727bc0177231c7707225db9b7204dca971dbbc1271c1b52371bf1e1071afabd17186f17d71724203716879bf7155b6f47152ff1771417353712e6b7f712a8d6570d2825170bc92a170b86222709d44d67063068f7018bbe97009ce9c700961326fe9a6886fd0091f6fca06c96fb1379b6fae699c6f92c96d6f89a1c16f841bfa6f7137096f367d346f2ed5236f20099f6f0c402c6f0625746efe5e576ecf34ec6e9a9d966e5dbf0a6e48274d6e322c9b6e120c296e10e3056e08fec26e0705906dfd2ce96df9f35f
  | 6, 20 => 0x7ac6224a7aa047407a914a957a9031ff79f92a8d79eed6eb79ecf7be79e6dcc379d9cce879bc666d79a99dc2798ca74e797185df7924cb76790be5057909312678fc2a3278f1ea3878d526dc789c38d678722e17782eaf087824af4277e97cf777d9bdef77d957d077d9124277d735c577c8e3bb77c30889778f0ba97743d1ef77145f5a770d05147701c1ae76fde26376d8e6f276bc288776a7fdce768d6778767716f7761d9dcf76185745761754db75fa3c4375f7304d75d4341275cca94a75a40bc0757c663f75746e58752a8495752947177521e3447507507c74f8dff874e8015f74a1bd9374a19af574a13adf74984b0e7481998e7480d3d074700360
  | 6, 21 => 0x805527ed804eb4bd8033d1dc802af6ab801559427fdc75967fb829597fa52bf97f95d5887f5dffb97f2d989a7f162ddf7f1210f17f0e7fa67f091c4d7ef39ffb7eb9dba97eb4797a7eab3e337ea9835a7e667ce37e57e9cd7e3107127dfee3927ddb75157dc255087dc0f33f7db5bc987da39ca67da1c2f37d901ce57d809bfb7d674b5a7d1d99587d12b4f97cdb95bf7cd6ad037cc348c97cbcd5de7cb578857cab4ef27c8f98357c8f18667c8480f57c6330817c61f1177c4e63367c4446c97c40495c7c231fd17c1d87db7c1096687bd1b70d7bb6d0e67b8599947b51a12d7b4ee99d7b268c217b1e52c87b0a79f97b0042dd7aef6ad47ad7c9307ad3bdc9
  | 6, 22 => 0x86abf7a286a160688673f0458673b452863d0f8f863b3c5486201bae860be58985d7628f85b0658e859b2726855da7438526880984fcb60b84f4fd6184c5da1d84a972f784691f64843351ee8431b14a842fe39484112cbc840e858a83fb34b183c4157783a47f8c835a943b8328a24d832851d2831a2243830c1c1682fada9482dce69482d9049382b2d6b182abb2fc829619e2827ee24d827c2777826787e2825dd602825980d98243af01822f41f2822e7a7d8227ff8681f6ad4781d79e7081d69f5c81c7eef281c3ead281ad61688187b92381788a91816d2eab8164aaf6815fcf54815dc9228143a69f80ef5b5480af5cd180abcf99808cfd408070fc6a
  | 6, 23 => 0x8ca5e5938c692c978c305f5e8c1d49ee8be655358bde32c58bb90c868b967e3e8b766b768b68fd6d8b594bf88b53ba8a8b2aac9d8b2542c58b23c6678af6b5f88ad815c08ac04c328aa5ce2c8a9281028a836d5f8a7c14168a51f6aa8a404ee78a3286158a31b18c8a2ba6e88a162a8289d3d45189c874a889a17a5f896ca2018955ca54894af979893bb0b289360db7891a9e158902a5c788ffc9fb88f7575888e3cbea88ca86ea88c1c1b288bd05658884cfc3887f5fa9884648da8833a9b488215294881c49f287c94b2f87aef53e879550638772b6c7875c3b86873d1d238728a2e68727aedc87267b9a871dd8fc87104e6186ee49ea86ed849386b042d1
  | 6, 24 => 0x9227074a9223d5e391ee814d91ea2d7e91e023d391c0957891a59137918cb8dd918c12cf91516de0914b60a391223d35911ff50291120c7490f51d3a90e087ed907475b6907426619069c14a90431d7f9041883e9031bdab902dcbfa90090fc88ff82e178fd54a878fcddb368fcb41cd8fc598fb8fbc1fb38fa338c98f9a5f5b8f8774f18f7dc7218f7ba52a8f7938638f78aa5d8f123c0c8ef56faa8ea5022f8e91f7428e878f0f8e8731c38e6481688e4c9c908e44bb3e8e2254d98e1999df8df8ce198df0f1508dc9ca128da3f5398d7ddced8d296d798d14e7978d14c11b8cf55cdd8cef0e2b8ce78f538cd5268c8cd2abda8cafea5b8caf08468ca88fe4
  | 6, 25 => 0x98e3998d98e2567298aff4a3987a51009878d25b98780d04982aeafe97ff272297f0acb797e0a93897d8addb97b5b77497a18fab978fcbc19757acf19752602697509669974979bd9726b217970d5e4a96bf5da496ba7eb896b4274f96a2d67c968d9872960b80a895ea203695e579eb95d4f21195d38be395bfd2c3959e892d958fe1c795782f0b95464249953e7b00953c154d951af0cb9508a91e9502199794cc472194b5e7e694b3aab194b020449485d0589461285e940192f093d0ea5493be07ee9337e706932c0ffa9326e5689306114b930355a692e46e7292dc2d1392d559b992c852c592be425292b47f7092b4184b92b362bf92719c5692685561
  | 6, 26 => 0x9ee91bf49ee863539ee79dfc9ed49efe9eb86ca49e97a5c29e929a049e8f67d69e7a7c519e4291d29e3547f79e3021749e13164a9de1a5ff9dc13b0f9da80f3c9d7a49429d5a4f729d4bf3ff9d2cc44c9cfcdd7e9ced33c39cdfe11f9cc58c569c9066309c588e859c4c4a2b9c43ad669c31fe879c2768ba9c2602879c2406189bf9ff8e9bd872909bc42bb39bc0cb719bb874c89b59d0529b56ccfe9b44b3249b2987329b050dd09ad8fe889abc05fe9aa3f92a9a8154dc9a7b68d69a59b1909a40c5f59a2155249a1c3c8e9a19d55499d7b0e199c05aac997d9f7d997cc6bd9977d2a099635fe49961fe1b9928377a99191b519917451498f9c12d98e9d27a
  | 6, 27 => 0xa3650b98a3383f36a3368cc4a317220ca3008367a2fd4662a2e6c6a8a2ce3168a2ca16efa2c505cfa2b1593da2b11961a2a221aea278bd41a25fa3a0a25b67a8a252f922a24706d4a240e7eea23f864ca23bc8b1a231298da22e84c9a205625ea1e6fc1ea1db5db7a19bacb5a1997a9fa1984a4fa1786d6ba1729185a13215ffa13204c8a11e24b4a1052cd5a0faa9f0a0b056eda08e387ca06bafefa064466ea05eb50ba0409efca03ce3c9a001313b9ff777af9ff48b659ff071979fec81f59feb42ca9fe763989fdb09e49fd341cf9fa9b9c89fa17c999f8892d09f67e70d9f66b86a9f5f58909f57753b9f52cb529f4ebd9a9f1172df9f098a4b9ef30d3a
  | 6, 28 => 0xa87d017ca85d0c1fa84eabcda830a9fba81f03bba818b9e6a802226fa7e69052a7e004aca7d92971a7ca9076a7b89cd3a7b6aa4fa7b112ffa7a7eaf9a798fb65a78e95c0a766c1dca7119325a704faeba6b6bb62a690eba1a690455ca6857731a684b1daa679209ca677c3b4a671209aa63a8704a61242dea5d19baca5b4c229a59a5aa0a5895e1ea5764ce2a575048ea562fc09a55f001aa54e765da543833ba53e18ada53027a0a51c5f71a51b5f31a519987aa4fde125a4fc6b94a4f6d530a4ce50bca4a9bac7a4a17999a481d9e3a479261ca478d841a46ad70ea44f95f2a44ef804a44a7c06a41e1f3da3d60708a3c35e71a39ffce4a383013ba3817cda
  | 6, 29 => 0xaf7cdf1eaf7c15c1af4313e3af19960baefaa6b6aee3df58aebc3a59aea6ea80ae7f34a8ae4f56abae2bfb96ae2415d2ae08a91fade2fa2fadd10a05adbba341ad7a49fead6508b7acbaf690acba9654acaa6cb9ac82a389ac7dcd6bac6dc52bac6d0390ac63fec3ac559560ac3fdd18ac18a758abff9dc9abeb148fab58e170ab4232a2ab40601fab38800dab37cda7ab303c00ab287fcdab247934ab201519ab0e820eaaee65c8aae4cee4aacb8ff0aa9aa165aa8f8041aa708fc4aa66aabbaa24ccbdaa0f5366aa09cd9fa9e72701a9e39ea7a9baa4bba9acbe1da99b710ca990787ba985995fa961993aa8fad4d3a8cf18a6a8cc6cd5a8c7aab2a8c42078
  | 6, 30 => 0xb5b4eaa6b5affb01b58372c9b5516de4b544dae3b53566ecb4f7810fb4c0d8f9b4ba262db49acc09b4830305b47d250db456dbe7b44c1b18b443d97cb42f4f67b41bdfa3b3c5dac2b3741973b36b98bbb349dc6bb3429a87b34153fdb331484eb32f8d75b3285cd0b324b125b305a6d7b2ffd647b2f4600db2effe1cb2d4e185b2d15bf1b2b16c8fb29fc14fb2942e12b26530efb25bb59cb207fa7fb1ed5575b1dd415cb1a2b578b19878c7b194ffe4b15e9897b157e592b12d12abb11e88b9b115a250b10af99db0f079f8b0cb377ab0b0bd70b0aa4aa6b0a6a580b084cadfb0717212b04c58fab00ac050b002d1d9aff50db8afb1a27eafaef8bcaf803354
  | 6, 31 => 0xbabcda6ebaa62ab4ba91efa4ba8c992aba88a8d8ba62ffe1ba240f09b9ff81bdb9ee386fb9e3b15eb9dfd45cb9d4f5e9b9cddc46b9c36b8ab9bf24e6b9b34a3fb9a23065b99e89fdb99cf09cb99bdf84b9968efbb98e8086b9759fd1b94db0a7b8e666bcb8b48be6b894313fb88ccfaeb8849537b8840c4db8752a0bb863ce55b841db44b7fc4a07b7f5db25b7ed3871b7e835e7b7e6f9c1b7e17cfab7df3eddb7db4d7db7d4b42db7cf2e66b7b3b732b790d9c6b785d43fb7818fa0b780f8d1b74dab72b73b0e7eb72d8d5bb7181c92b7065085b6f8ecdfb6cf437bb6ae09a1b67e85eab66a9c17b6655ed6b642691db5f80412b5f774d5b5e3d33db5cc5f10
  | 6, 32 => 0xc15b30a7c13b0927c12e99ffc12d900bc11dcf80c10578c8c10144cfc0baba4dc0b5dda2c06f7163c023acc6c010fe4dc00b660dc0067883c005b32cbfb60a7abfabadf2bf9be436bf8267b0bf6209bfbf6167a7bf43df29bec30c54beb7bba7be94372fbe79597ebe3f0657be09b4eabdfc7284bdf5a666bde16c97bdcd39d9bdbe2cbebd983225bd8cab21bd8b3859bd753545bd629839bd2f62d5bccee9c3bc9a59fbbc9688f7bc7024fabc59e33ebc4daddcbc137680bbc95844bbb324b1bba88d4dbb858af9bb7fb67bbb7d8dedbb76049bbb588e26bb541065bb502a77bb38d55cbb354eadbb332932bb20a908bb11735ebb0f72afbae55b08badd0ade
  | 6, 33 => 0xc79aa72cc77b0e82c778ab06c76d40f8c761404bc757a961c71c8981c6cbcbf0c6b18f4fc6a52421c66432ecc6431e27c63a2983c6178718c6119aa0c5ecf8acc5c818f4c50e5b35c50c824bc4f6615ec4e94432c4ba6a74c4b76331c4abb28fc49baa93c46be923c465c9f3c4577aa2c455e448c451e493c44707c0c4420536c42d5c2ec41e0c58c40ed5f0c3fc93c4c3e14ac6c3d0ab1ec3bac07ac399fc09c38935e6c3790ddec36d29b6c367999fc351f4f4c34e2422c32912cac2e817d0c2d2628bc2d1a0f8c251d361c24fd42dc2449abac2250e00c203e708c1e81418c1e337b0c1d7ff42c1ba8ce1c1a38aa1c197d21bc1960006c1835c6fc17a8724
  | 6, 34 => 0xcc76609acc6f0993cc5997f6cc4d77c2cbf70149cbf4772acb936ccecb873bd9cb867495cb7cf76dcb63b748cb3a316acb3968f0cb2d2f49cb1de9facaf755a8cad88098ca84ea34ca5afc2cca52abf7ca3a6bceca35f6dfca18818dca10c0f8c9f619c8c9e0f250c9c7b516c9c39cfdc9b67325c9ad9785c9a0fae6c99b33b7c98f7be4c98c361dc982ef46c942eeb4c936b8d6c925f077c91a9387c90d3286c9061393c8e5be9ec8bcfecec898fee2c87ee448c87e7fbec877e7c5c83c42f8c837e57dc831c481c828dd53c803a936c7e0e7f4c7d33d9fc7ca89f1c7c19d09c7bf2b63c7b6a933c7af22c2c7a9973fc7a91225c7a7d25cc79c0d3bc79b7cfb
  | 6, 35 => 0xd2635f6ad1c1fb18d1accf75d1960be5d159016ad12f1942d11a8567d0bf6d1ed0a7fa5ad09b624ed07a3234d050f464d03ebd06d02401b1d0234ea9d0087832cfdad01ccfd34420cfd2ad51cfcbf3eecfaffbd0cfaf914dcfaaf9becfa901b3cf8cbd3dcf6bbfd2cf5b60cdcf462603cf1d738bcf15c8b1cf07779bcf018f7fcefb553dcef70a0eceed20aacee33047ce9f394dce8acc57ce535139ce4bbfb5ce46469cce40a2bece1e91c9ce0904b8cde80836cde1954bcd87efeecd5388d7cd405072cd2c2020cd108c71cd0485f0cd02aab6ccfd70e1ccfbb608ccf8e065ccf6b593ccf00397ccb6f4c1ccb6db6dccb431d0cca49da1cc84d29acc8472d3
  | 6, 36 => 0xd908a030d8e8c029d8bf5300d89cd7c6d883e43ad8534a6bd8344ba8d829a178d8239297d8205cf3d7d9ff22d7d09b3dd7b7651fd7b275f1d799626cd792aaead76592c4d74d0a4ed7376358d70d1046d70ce76dd6f874abd6f0149bd6ba86dbd696fe4fd671f4bfd671cc5ad6614fe0d643e085d641ec57d632a430d5d7a2ced5908825d57dd89ad55fd974d55eb02dd532a1bfd4fa7943d4f07d9cd4895efdd4698a68d448e408d42b46f5d4268c8ad3e33b88d3afd9f1d39fa8e7d38d7c40d37dd545d378bab7d37658d0d375bf09d36b307fd3551ccdd341c864d33820add32feda0d3229a7cd32203add2e37ddad2ce7fcbd299f7bbd27d11ded26cad04
  | 6, 37 => 0xdfcf816cdfb5b321dfb1d0b9dfafe0ccdf948c29df821d39df7ade99df6f2322df66f12adf56bc58deef0f63deed3e1fdec41102dec0d8f7deaad6d8de9af5a9de95aa1ade869307de7b2aa2de772eb3de6f5347de577193de40aed6ddf9607edde0f463ddda8a2cddb26098dd9154b5dd53e30ddcfc1d68dcfb5811dcfb32b0dce77dd3dcddcbf3dcd8aac7dcc3a4f2dc94bc9bdc7dd100dc1bfcc0dbe50b9fdbcafc70dbb17c38dbaae4e7dba86a6ddb9cd32adb79a6e5db71ee7edb655a49db55503ddb2051afdb13ea21daff2ab7da88289fda820635da6b93a9da246ceeda21d43ada157a7bd9c98d56d9a63d4bd976e3a4d96d4fa1d96ae784d924fb31
  | 6, 38 => 0xe65eb8bde65e28b6e63f3c10e6331b58e62d350fe5f2f030e5d3b07be597066be56f12bfe56ef505e567d70be5570a1be5514195e5237dcee50745d4e4c86da3e4a25571e49c514ae48cdc77e477d672e4568cdce42d04d5e4287099e42724bfe42122b1e41fef24e40bdddde3a94ebbe39fa026e3829bb8e36c8681e36a1844e35cc65de330a9abe32781ffe319b5e2e30acc9ce2edd61be2d45d72e2d36aace2c67b84e2a14885e29c3e95e2730130e26c3903e21a3f52e1fb1143e1ad067fe1a66e70e1a48a4fe16d7a84e116bb79e0f83345e0d2d8d4e0c65612e0bd0580e059f5b9e024dcffe0120207e00cf3ffe00a309cdfeda4b3dfebd1aedfdd9d34
  | 6, 39 => 0xec16e3e1ec1085feebf3701bebd4ade8ebb2e719eba8f1bbeba23326eb959488eb60e8c7eb1d7df1eb1943d4eb06b406eafc6ba9eaf8dcd0eaf46ba7eadbca4aead6ce00eaad2e7dea9e0b8eea902df2ea8616c0ea843b23ea7b076cea7abf5dea7077c5ea686ed5ea6559f3ea380d36e9edf865e9e36613e9df7989e9d777ffe9ca96f4e9bda3f1e9b3e61fe9a9ca77e9a5969de99cf978e99b2abce9905d37e97fb6a1e97bb9e0e9742496e971f524e9022af6e8e99c1ee8d3de3ce8d24311e8c12fa2e88eeaf7e85025f7e83f9dd1e804c7e7e7fcf376e7faa2d2e7a1aea2e739541ae731a007e72fe04ce7037f10e6ed46b2e6d289cfe6d18551e688ad6b
  | 6, 40 => 0xf1a627b5f16fe0c6f16c2f4cf15ab7cff1577fd3f14f7910f13b3dadf13a74a9f137e23bf133bb46f12d7115f117387df10dbaf2f0d91000f0cbe5cbf099be39f0985d58f06a1627f054e802f03d7a9deffd7a0befdb8e8fefda1a80efcacb4eefbb1891ef96ad97ef4cd18bef40b3c3ef1032abef08b4aaeedc8d8ceebcb49bee573519ee3af611ee263956ee160984ede85006edb5bf10ed9f3f8eed7a9ed4ed6a26c0ed53d943ed4391caed3b4ea2ed376bc3ed3243dded1de3ffed079d84ecfc55ddecfbfdd8ecfb3426ecfa33e6eceae294ece2f8ceecda12fbecd1f6daeca7b9d2ec794d9dec73071aec6a236fec4ddb83ec37cfe7ec2950bbec21b6e0
  | 6, 41 => 0xf65e095df655f61bf638c300f62e0c9bf629337bf62828bdf609668af6056820f5d9c643f5ce48e6f5b03748f5aed30ef5a02696f56f3b73f563c5d3f51bd128f5166acff50e5a7df4e7e3c8f4c13847f4b8d797f4b815fcf4b3c3f2f499cb45f497fb18f491a599f489cb05f466fa6bf43243c9f414322bf4073968f3e584f2f3db4258f3d3624cf3bc1a1cf38b728bf384a771f3801733f3536250f33f8566f338b215f31ce87cf315485ef30e1867f2cb78d8f2c3a399f2bd09bcf2b40e1df2a01a82f2997f87f230784ef222fb50f21f72fef2132860f20fcc9df20fc1b2f20d8ba3f2045f14f1f7d089f1e8a254f1e68378f1d47fcbf1bf0421f1b45ff2
  | 6, 42 => 0xfd6bc8b9fd1e2e4dfd10c980fce8d9b7fce675c9fcb62b4ffc66f20ffc4bc64afc352cddfc2b0dabfc0443defb7c5abafb7a9fe1fb6ff64ffb6a01fafb5d9281fb1bf6a7faf7c734fadeaafcfab3b63afa944c5dfa901a3ffa7302c7fa706788fa6a6548fa3867e1fa35fe19fa3008b4fa279de3fa2131cdf9fc6be8f9fa532cf9d2e8e6f99168d0f960b4bcf93d6d4cf9386295f9292ce6f881c38ef843de63f8246ba4f80f4001f7e96695f7d0a10cf7a364a7f77e892bf76bd6d6f7687644f764a877f75bb3d3f717e83af7071100f6f65b19f6e9dcbbf6dc3d9df6ca4714f6c3666cf6b5507af6ab19b3f67ac6d2f679fddaf6759575f670c3e0f66fec4e
  | 6, 43 => 0xfff94fa8ffe3fa89ffdef60bffb6ba41ffa89875ffa3f415ff9c2c8cff8ee1d6ff64fa8aff52034aff401c19ff1d6a28ff0af44fff026e97fef91c0dfef12041fedab076fed2eb3bfec88cdbfea975f1fe9f9424fe8d3640fe87c34afe7f12c2fe699101fe675af2fe66fc6bfe44338bfe2d218efe214d9dfe213dd2fe1ea221fe0a96c3fdef90b8fdd414e0fdd26602fdce8535fdbb7285fd91be54fd90d7d0fd807958
  | 7, 0 => 0x1a79258e19f4ff2019ef57cd19d6483219b88af71949af15184e1a8e17b54efa17aab85b173a35821701e541162a946a1600da76151f252714e17f6b1495c97613f52d3d13d00c0b13c9711013622b7013195c2512d00b3f1288ee2a119c9bfc117fcf9b116b79041070a54c105d54731058cbbe0fec26080f837eb50ebdb6db0e7383530de11f120d59fc0a0d0dfe170c74e5bb0c6da9dc0c2c5d320b9f98b20b13579c0afc43060ae593d50aa4161f0a26f5fd0a03e2b509e2bbbd0974d4bb090d6eb408f6698f08211c8608088c37078efde60755e25606257e5f055409fa045f3668045c568503732ac50325436801b9b60e019d2ee600dfd25500030188
  | 7, 1 => 0x38e260a03845e13f37f60e72377f2b04372727c7361f6a7a357eca0434b0cb8f34a05d4034868e873467e4ca3414ebf1341309da33d80d6533c4796132db405e32d3405c3216e1eb3161aefe315e8b562fe39c9c2f96325f2f36eac22ec78b8f2eb518e42e6782202d4ee8da2c3561912b490f632b00d0ed2a4d93002982f0a9281e720c26a5cf5726a2e5b7264668cd258c480e251e677324daf21d24da2cc6249ff5e02429127223aee45022f48f8c22d997472200a8ef21c99be521a8620b20bc0fdd202fbf561f7d4f3f1f436d281f16380d1ea802361e50a10f1e3bac671e29e5df1e22b53a1dfa2eb11c27b8bd1b8aa26a1b25f3a91b0173181aabfae8
  | 7, 2 => 0x5e5072d55dd68d6a5d129b915d0a1a1c5c5b1f095c34cd135c2e13b05c2e03685b646e915b4f406c5ab570fb5aa47af958debd545876b19f57f58c905767f31d57661a9f57647bd9569c8b9055eec41155b03962545eb2a0532816c4522a38b651db39285158812050ce08e54f96a2a94e7cf4224e0ae47e4d9ba0ef4c6898454c67d2ee4bb75dea4ad7f59e4acb0bbc4975830c48d4e29647f675d247e1d63d47d8245d47bdfd5c472264c644e04f8d4428d30543e767d243e31893431deb01431848924298ab7f428d035441fd8d2041cff51341690f40415bb2804093c2373fdbc0b63f63e2d23e4f75373c148c763b748a9e3b26db903b1e5a1b39fbe7e9
  | 7, 3 => 0x807787027f5dffb97f482aa17f2d989a7f162ddf7e71ad8b7e190e847d2e058d7cfbddfb7bec58c87b72526d7ab5bcec7aa2b5877aa1ce3779cc812e799176c17891b3b877a09d66770f4e3f764585d575ff193a7529471773ba35cf70b86cf87068b423704feb476f89a1c16f841bfa6f367d346dd75a7a6da1c3b66d5a53076c6f13c16c0b39fc6bf2120f6be726d86be43cfb6add4a646ad94e756a2a836969f3747769676b8f695536606894e69f687ad1c26782717167614a796674f84b65d9036665894a34656abff264ecb138648bc13a6432baff6410a77f63f4caac63bbb514625700df618cfab16120650360d41ead5f9423af5f84236f5e59933f
  | 7, 4 => 0x9eb86ca49eb2691b9e973ce39dcd98c69dbf89be9d2cc44c9cf4740b9ce146989b6916489b291c169a7d73b99a610ae799dba3bb992a6f0b992a284c989ce8d798630106965d278f964b5a88959813a0954642499515d9ac94f8933b94c2c69793cd9f9493b7475f9398e02493788b2f9241ef53921eebfc91c7c61d91223d3590b3b74b8fd54a878f9570a78f5b40ab8efce0908ee8f8598df8ce198dd2e6d98ce78f538c9e72d38c7d293d8c461a4b8c115cc38b2aac9d894af979889a1c76886ab2df87cc21bc87c4cf6d87104e6186981ddb863508a885d40fba858d3dba858b4ca8840e858a82dce69481f029b7812d730c80f7dc4880c5dacf808c3863
  | 7, 5 => 0xc2f4f898c2e94eaec0a4267ec0662372bfe4b3a3bfced975beb7bba7bdd900b0bd32e713bd299b96bce62531bc20aa84baa807cfba88a8d8b9bba6c6b9ac9224b98e8086b8e659bdb8a22e58b89736d7b7e418d8b799c159b762f0afb6e4533cb6ae09a1b6769e81b64ae254b6166fd6b53566ecb366aacdb2b1ba1eb2250ec3b1ed5575b1419ff1af59c7e4aeadce76ae64744fadd8816dad5db9eeace40d3fabe51739aaecc24aaacb8ff0aa9dcc29aa213212a9df3dc2a9a1731aa99b710ca8a88f5da84eabcda7d24483a5a6b4aca45b0436a443a8c7a43b2752a4154404a2ce3168a252f922a22f745fa15a2756a1454acb9fcc52739f9ebb499ee79dfc
  | 7, 6 => 0xe2b34df8e251e373e20eb7c4e1ae80efdf155b97de17f42addb26098ddad7359dc94bc9bdc6c9a6ddc66beb4dc4db2cfdc0e4c9adb979d40d9c98d56d97bde48d951a140d946d8ecd8f0e129d8534a6bd850eaa1d8205cf3d64b112ad5d7a2ced5653317d55cb1a2d503f40fd4eb50a0d48ddcfbd4876499d4201d1ed3b632b0d33acc35d1e36423d160a645d12f1942d100744acfb7b15bcf291408ceef2316cecfcd40ce8d4acece52c4face02d0e8cd2be1a2cba2ea2ccaea9644ca5afc2cca575ac7ca3a6bcec9b67325c9a0fae6c7a91225c70ba5d0c6adaa0ac67374c4c57b2755c522e6d0c4fad20fc4ba6a74c497b883c4821a33c41b66cbc3e14ac6
  | 7, 7 => 0xffae031bfe213dd2fe156072fde5dfd5fc4bc64afbdae057fb679e49fb5f741cfb43d8d8fa9d9133fa8b0680fa7302c7f9818a2df93a33a8f8267fbaf80f4001f80397ccf7914169f760da4af51082ecf414f67ff3d9f264f33668d9f316a25cf2c3a399f1e8a254f16e0cbcf12017d5f114d409f1063df3f01d1233efa3cb61ee994bf8ee22fab7ed53d943ed2257f0ecd1f6daecace8f6eca7b9d2ec678715ec4ddb83eba9b53beba23326ea902df2ea15b027e9a3dbc4e8bb4ba9e884c7c5e73aa1c6e64e4f98e631ca24e618ab32e5c07ab4e4fb2e48e4b9276fe4b6bed7e4063d6fe3828b93e2f6cc52
  | 8, 0 => 0xd5d7a2ceceef2316b762f0af9dcd98c68fd54a87569c8b9034b0cb8f21a8620b202fbf56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x108100000000000006019040000304c020000108051000000202880c000000000400000061040000c011000010d10080d9082182606002040620400000000008000602880000681024080000000004a418a601800000001840400401084040021080201001200310030108314c00006000c400000180e200000000508080000028408000000420200000061020000042080800842008099042180600c032084300
  | 1 => 0x420810000021040c000018820800100062030010807100000c9320800004081c40600410812036a8800318180100314800000101c40000420c5200001a00510000011038800000000000600340022000018005100000c82108000080192400003040a2030000405100000c9300800004281c400003140620300014071000008101880c0009180400000000e104000004008100000200404006490840000410c1203
  | 2 => 0x182031018000a018800006400c400003240a20000004031000000602880c002001c40600044062030018a011000000603880c0062080406003140e200000a207100000c00388000028814400003140e2030021062901800c8300800000501c406000000e1030018064900000d021480c0068908406003140a2000010801100000d0204800002001440600420c12030012220101800c0210800002800440600210c0200
  | 3 => 0x10a60100000c903880c006281440600020062000b1a22018180108038800000500440000324482000001001100000c132080ea2620806060032406200000004088200009020800004081440000324022008420860981801010388000068012400d1310403030018242100000c5300800000801c40600314c4203a21a24098180085028800000101c4060041081200001a204100000c400880c006481c4000042006200
  | 4 => 0x1220710000048028800004080c400000000e1000010201100001043248000009102408000000a1000010a01100000c002080288688806060000006103000100710000041038802886081c606001400e20300212601000000201880c00040144000020408200001a240901800483008002c82182606001200e20000210601000001220480c0062804406000440a2000018862901800913008100020814400002440e203
  | 5 => 0x200629018009101880c0000182206003040a2000010242100000c80088000020804400c5410c130340a0860981d10c1028c0c0040980400002400620300102071000008131480c004081c40800000061000018042900000c103880c006201440600020842000018a2010180051008800006409040095048c130300000050818001230480e886080460600414c02000009001100000c932080c0020980400004140a200
  | 6 => 0x6208180000320400000019220600000c110000000600800000000840c008010a4060021484200001a22010180000300410000019220000000c810300182071000010132080ea0608146060030481203001a20310180010028800000018a200000400e200a218260181800c401880c0064014400d5410c130300182031000009003880000608044000032406203000a2071018000013440c00409884060021484203
  | 7 => 0x242010180050038800006800c40600000051000008207101800c4038800006881440000000851000018a421000009100880c000001220000304c02030010a03101800c910080c0000010200000004010300000208800010121080000208044060000048100001a2421000000020440c000000420800000851030000040880000122108000000004200000000a104000a00510000000210400000008220600000c5103
  | 8 => 0xc41000000060081800850188000068004406003140620000180071018004101880c006201440000324022030018a60901800c403880c000800c40600204412030020262101800003204100042880406000440e2030019007100000c001880c0062988400004148120300182011018008503880c006800c400001040a20300182201018008500880c00000922000010440203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6828020700014080f008341c0400834180a0302c1400048041007030080a04018080200
  | 4, 1 => 0xb83414160a8340404068501a010384c240d060402207050180002080340a08068280c0d
  | 4, 2 => 0x2
  | 5, 0 => 0xc024582b1508c52280989c4c251206446190f08842081001c401f0f074381b0d0642618
  | 5, 1 => 0x1d8f0263b1d0140e391c0dc6c351a0b416241a0cc6426098c40830178b8262d098700e22
  | 5, 2 => 0x1186c5e461d1007e45220403e041f8808642189045e04110fc803f1f0f41c24138140a2e
  | 5, 3 => 0x2691420191e930322d0181c3619258d0260909928480e0f04c7e0b249202025110641647
  | 5, 4 => 0xb94c5e52101447a132804c3c230293c0e120987844241f88c443f1f820460e0387c9c13
  | 5, 5 => 0x3001c7e5f2f02cba5c2d86c265a18868b23d110a8b0572b154642f020b8860e2a9506c10
  | 5, 6 => 0x249680c67110f00c1e10198ca2429074302d32038743f1198c7a0712014c43f30810b413
  | 5, 7 => 0x99a89a2b1d84c3c3d09878746b2c00cd4101e82c7e2e0f018d251099a07619188c46010
  | 5, 8 => 0x390e846192782c366e081544e06389c0826f37084ca2e3682c10041a1485e131f9b0281e
  | 5, 9 => 0x28480c410484c3e76099d4b01e099d02623200fce6561f8200a51270bc461026064463d
  | 5, 10 => 0xe9404c043d8788606029e848793c0188e580c1445c302c994647703088803f111382634
  | 5, 11 => 0x3f90cfc271719072123e84c3c06028b472060801c16051c860d45c290c00e7c1b01c4424
  | 5, 12 => 0x98f4b63b121283227292083232110702606408ac3c064004c8e203196026231308c823f
  | 5, 13 => 0x293c78590701c44550c01ca8181b0885e131710008041704c06681f8ec0c83340fc6a3d
  | 5, 14 => 0x1d89048342c890e005440c872090e0110e132e218203f30944647f09a143e0831a104613
  | 5, 15 => 0x9840d44429914641e468645a571a0bc8c192d0fca23f0ca30328b110b5143920224b03d
  | 5, 16 => 0x290ac4a4e1e91026611489426571d8c474101880c20360804d1c681f8f492070c8e80822
  | 5, 17 => 0x23824ac520e0792456158e0a4233987c5c5a2684d222f02240082e0c8d8748f0c1102619
  | 5, 18 => 0x32584458029cc68190f2543405099443c061384cca051da147e05028f40c941887c6293
  | 5, 19 => 0x31c83455188780e3f190fcaa0736a60742420148541e029504634178b92e06111082022
  | 5, 20 => 0x2a8f408480211820471d838203a4d9cc0a100f86c209a1a1583c440f8643298170d13210
  | 5, 21 => 0x3284c0888090887e2409860aa10471483c130c0b89c3243178109d1a880329c1c8c84645
  | 5, 22 => 0x509392063168152e133ea047e31028c840591fa80d4181c9d0269f080fcac04190913c51
  | 5, 23 => 0x1304c5c132c96146122a04ca23d2b020d407290c43aa218960a24a3c8800c1316814a406
  | 5, 24 => 0x2c890203111a9c843253084a2a50f0ecaa73080d048222aa903210188ec10631f8d83022
  | 5, 25 => 0x20934a2ac0488860ab28888c2aa1e8f4a410029d06c1e0206c20a91c01c10a8230c87e3a
  | 5, 26 => 0x4d0100e94038d00e2a1b228081e570809c3a040642661008145a3a13818766a569607632
  | 5, 27 => 0x3160e034582bca231110fc1e3a0984c5c402686c0a4e2c8407a294504c0a13120146835
  | 5, 28 => 0x88e84e315984c20b20584c5a0534010f81e0f8fc261958a68d0091883826120d11c6a4d
  | 5, 29 => 0x2a9fc9a1221064080b2b1356a3f03919682e1e860061e020c07e563527008ab111907655
  | 5, 30 => 0x20800c8e038686823048d444102d07044861e8fc103f5b0947e5c0c9a46c2109894981e
  | 5, 31 => 0x1cadd188e1688c0698028f0101e0d8e8742f430c816270c0787e46288fc6810328704604
  | 5, 32 => 0x461a07e133404c6292188c80e311a84c9c3f2d090623f0809894134184c7e48350bc5c31
  | 5, 33 => 0xc08026400d888a4421d0180c410f1f4aa9f11884d82311064ca040cae03c1e1f8e82022
  | 5, 34 => 0x189940c381f8fc7a3f30840bc2e1f8dc263f22a80304f0f0600e4f2c86426ab1e9183222
  | 5, 35 => 0x1009872130210c3251470146c222915c202211038ca341101514071e8901c3f5c88cc612
  | 5, 36 => 0xc8f450a3320c49c402624c26060b810c052289a826632681d3419181c06038270c57445
  | 5, 37 => 0xc94478275e1b42630098e84e3b5d84c605f1d09c701e2a8409409341945c470986c0a13
  | 5, 38 => 0x120b4a4361f8883c55058c83c041a038241e280d8e4130c1642019271817a2e110e8643f
  | 5, 39 => 0x111b87a040281c442c0593c12691f8612e3d2a9340e05028c80c0b018fc7a3f0c9989a06
  | 5, 40 => 0x207848311501c0c32288ecd42d2281d520b0c824a41d0d9583606028bc7651039048079
  | 5, 41 => 0xf0780e591e8ecd05722064261f0c8640c131198c9e20591289c51348b4082e2a8b4324c
  | 5, 42 => 0x26820ea31110e8d219120843ebf2894468bb1696898405f268a8581e8183807188403c68
  | 5, 43 => 0x30960327b24090442f238181a88328400c13250204e090f0903c59138886c3f2513c2034
  | 5, 44 => 0x51900b01b138388a5c5091c2621180b4c0350f81ce6070c861243f0201d803c099d0ac22
  | 5, 45 => 0x292688c242a8806c04470402608470c45e521e8e844440f0a95822018b4a6101f81826c1
  | 5, 46 => 0x1f84c465b179a07e120304026101f868643a6116836194c1553058098f53034049207e19
  | 5, 47 => 0x404c6406019647e20118487a98618f41c3c228ec8425098c87439020f44a05248107e10
  | 5, 48 => 0x1d1a0301e2521848281f8401624138144639150c078040c878201c2c018481a098790c20
  | 5, 49 => 0x1a8d0b2071786588100801c0c26098d0085b130d008131e8908e061789c7a070f0ec2630
  | 5, 50 => 0x302c5a410c0206c05030c830100804c44c61fb144606098e8266a18afc2607288187a30
  | 5, 51 => 0x390747a5a2ca8110220204c644e0c81cf204040f4da4f639307e59188882eab0c0885e31
  | 5, 52 => 0x65890863f0f11c0c2002329645c030b826c9640481c19268f45c6a3a0fc0a31268144648
  | 5, 53 => 0x2a14860cc1f99426221898c0c2e0388880092c9a030181d93c32521e144783f2b104ac9e
  | 5, 54 => 0x152fc62351f8801c3f28b35286318064ac0e1ea6830354f09c26700804c484d210e4d024
  | 5, 55 => 0x118889a31350907e0e2e338cc131a0900c3b13a7cd2132c09c6204020f4741b1b0fc62a9
  | 5, 56 => 0x70d8062e2781d0231040fd7e9a370207ecf021f4321328934ce13049583c30041145e06
  | 5, 57 => 0x538fc3206170605e0768b409068021c0084f1f86538581c8f444bb471943618022349e09
  | 5, 58 => 0xb2100f84ca4221f8fc5a2b0f04da63d03944481302348542e038d44a090300cb044
  | 6, 0 => 0x6e815b8586db6832416d065b29c6c06498d70235862d56a1a494522609c2619083502005
  | 6, 1 => 0x70b8128130c81820df6d270262b6e37960986d81138132c04c48124c150b247080f4ac1e
  | 6, 2 => 0x4c0d5c6e2038c43c131884044d56c389303119079b61010a61be10538143c10080402619
  | 6, 3 => 0x987862310f39c20130f2f5b44d0804026981327086df0cb9898dd26394201008391aede
  | 6, 4 => 0xca5020194c3a020e22a84130384c041ca1e73b89aa8e2a839603d1684c2698583597a13
  | 6, 5 => 0x5386820040f06478194a2c0328e4e36d4c4c7304c26190981032e70c86430e10487d3010
  | 6, 6 => 0x9b5dc4eb0ca50403108145a81e0825048e5710f08a4c750a5b4500996c20e90ca503c45
  | 6, 7 => 0x75135c4097104ddeb008271cecd772503ce009a18201376a70269403b3426ec09841ca13
  | 6, 8 => 0x6a04c320b5838898136d8643c131f06420df19838488b6d8c5ca984e26128042c381bcdc
  | 6, 9 => 0x6e04026190804de418040c5d4f126041e094020b878100837862641d84138dc598c5ba4c
  | 6, 10 => 0x7036c26e04c0c5e610711042013711a0081e188a83cee7607928b02607d60194e0403c3f
  | 6, 11 => 0x7a0643c944c06476e26d04068f16f388324c09bc17a24782600a0b18bc098e27793032ef
  | 6, 12 => 0xcbb9aa5909879e013260c1e01009bc1301926378324c0ca5020067a811d4cd0d84da0b0
  | 6, 13 => 0x8375289809bdcb4691e06c56070801528181213032ec083d9603f099684e104e0782013
  | 6, 14 => 0x4c334629802381b4de72b6cca134c0403c860cb89d210098643c193286432f00284d3035
  | 6, 15 => 0x228c5aa1909898209c710780cb078079b6134c078989840325b44c19041f010538c5b4bd
  | 6, 16 => 0x5f84c3210743e426196c878321926064201909b3560197004cd0ea18b54b404080793810
  | 6, 17 => 0x2bc128e24c3e9b6de0984c62984e27020ea2b065e0100c84138f82f84020130f149e8eb
  | 6, 18 => 0x6d96c729c7d87c32510ca9c48e86c2add6186d84c26340201c20e22a8403c10712700ce9
  | 6, 19 => 0x98788a100f0603210192505e1928b0c20e508261ecfd4e04d30526d84d301e53a514efc
  | 6, 20 => 0x709a820f04a04d306509b5432db0984026197c04ddc3d1026130194a36dd4980229c62ef
  | 6, 21 => 0x583c1789c2c021aa106f16dbce553a6026985d86472db7884dc4f00c84c20ea2c0e91cea
  | 6, 22 => 0x4a3c098980c84c26190cb5420136f84c32b018ac1b69874010b29c190397aea5e86420e7
  | 6, 23 => 0x8040202453a60320438041f01066a5032130cb3538a71f84c32100822d7ee10817db6de
  | 6, 24 => 0x7a305281e5eac03c1b580f5e0196b84c4c1939a9d38ea582c026f00c84128316d3c0b0d7
  | 6, 25 => 0x783e138da6f3701c4c4a37d281e4a01424ea6d2c1d4316dbf83c130c86160a73eb3432d7
  | 6, 26 => 0x2889de0384a01c98050c3a82610083a848ef098b832ff0f01498da4e0c4fe13098102619
  | 6, 27 => 0x9a6130a778b69c2a709879c2f04a381c41018b6c263108354321366a5130314e0402094
  | 6, 28 => 0x9935c4131725026a7751457a101a0617a241ea9d7c19260c5be102c07862d60236dca9c
  | 6, 29 => 0x340419e310807934e21e3547cdb1884033010f065ca3f70a61c41e72901eb0002261b89c
  | 6, 30 => 0x263a938107840820136f0403c980c8903c560c930242209861301818b9032100829c62da
  | 6, 31 => 0x20251aedf09b5426df73ac1f0106b0414e10800d128104a0642607758c524bd080646ae2
  | 6, 32 => 0x3bb8321e4c2c1fee2070c5301009af5ae3e6a840261309b883c947a0640ce54a2c12810
  | 6, 33 => 0xc8ec56ea7006534946d0686ae51204c3298710400c137001498561784c46080f0402019
  | 6, 34 => 0x804db6e809b851cea7095c3c10700c538dd3204c6231220413819728c538e27c0653098
  | 6, 35 => 0x8271b61380271b0bd6a84062f0098c4329a18a51604c58270ba196e1cc72e56ab809810
  | 6, 36 => 0x18878b0ca4e041d4dd2d2602013083b062df7e3e1389c0cb35ba1e74060ca946e37a0698
  | 6, 37 => 0x8391b8102084d30272cb6498b06d860320e6db9c601e482c1ca414c0643264123c538e2
  | 6, 38 => 0x78131ae984c35c20a76a3a9bce10f3c1de941d04036a70816528188204c20da6aba8481e
  | 6, 39 => 0x193d130da2c271aad572b883c4c0338808106d861ca106d3c05c4c0c84138d7753e1fe19
  | 6, 40 => 0x30c5be100827062384a064883a1307862e04a10c204c6d079c49718864623128899c01e
  | 6, 41 => 0x833a820310c879f0d5748183ce80984098dd66b1c3019190c5c0d909c14a4100c8c46213
  | 6, 42 => 0x7208024470ca7026e8583e0201e09b543ed6039cc269809bc020d70804138130810420a7
  | 6, 43 => 0x6c88862d60c8c9bc104e0403c3166a51d6076fc2538066dbaa10266f36d38dd02c1c40da
  | 6, 44 => 0x53bc1d29c1f01478184a1311c982c135ce59098c4163b188400e1909b6ca2db26a50829c
  | 6, 45 => 0x80c5c49c85078489c6da603c04070790c1e4e35528106da9d60122384078076e0199adf
  | 6, 46 => 0xf0c420101c89862e0700658cb021b69b60802a7216736f04dca1012065d4317115856a7
  | 6, 47 => 0xf0643c226e26098132604c325c0f355b6f85836d3ede1e9cc32d86a864200673b68470c
  | 6, 48 => 0x712fc62192608026104a36938ea73b95b6ec71041ca4c713515ce10993020d553a61c4e2
  | 6, 49 => 0xc130ca04082c1bc3f09891c498783c01c060da2c62227806530da780c432ea0804c0e13
  | 6, 50 => 0xf36db4ea6683848ec0804c98e77b37c3ce508041c04c098e820cd6db35cc310804dbc22
  | 6, 51 => 0x9ac826313282498cd6bb78981984a61a8310c04020104e260329c6f3a808062d3c026da
  | 6, 52 => 0x82c026107525032196f064b0310c8c430d36d04026040c879ce1009b6d38230f3343c10
  | 6, 53 => 0x4e1303cdc4a26032df13889aaef4e43460195eb81bca7710f43ccd6d93026df6e3c17a19
  | 6, 54 => 0x304dbe04188c4aa1e0c04d7eea26041890e58065b6da09b7032f01a879d41009a515c55
  | 6, 55 => 0x4e0f426394a39472310cb6dc4410802c98eb6d041c4195e8c9d4da4c01c20e87536c26ea
  | 6, 56 => 0xc86448f013a60e645100c848132c0c4241e0c8c03cf14a2f54e3f0c84c32231dbd43262
  | 6, 57 => 0x72a61b4ea03bbdbaa74a38820e918840621e031cd4ef0100bc3c07772c12808083a938da
  | 6, 58 => 0x4e29dc4e22638820107c2605c1e1fa61c4f04e120784c09bb0209c0802dd407123be1edf
  | 6, 59 => 0x75ac07acd2636db45508090261318b78b0136e3940c190f218623e18879b69c1941c263f
  | 6, 60 => 0x6c395d4f028b69d0105eb89f05a0c07862ea7c04c989826119be947008c20df188180aa7
  | 6, 61 => 0x78395a8db1013026de0f07826ea082f5e0984e0c0aadc17064109c1227032e21208c7a19
  | 6, 62 => 0x6bbbc6cf46bafc1c9c0f079e0986f3c128b018931e0de2636c984c4a29dd6f04a33462db
  | 6, 63 => 0xcb8138940f3940e1e0c860a41e4a1a840660cb681c28538c5f0511ea70404e132700c98
  | 6, 64 => 0x8040321e359680e19883bdc2db0f3d8a2982601820056d36daa2403b883210083a080de
  | 6, 65 => 0x6a931c44c3884c9c940f9a1bc9470994b6106d87930190836d28100c37826dd0c84db606
  | 6, 66 => 0x8395601008158481316400989c0c84c98e80ca9d28e588c0de06819065e0580986c32e5
  | 6, 67 => 0x80143c181884c98946d8f44ecd75839c4a758271bcb08929c08e7099d1bf0018a702613
  | 6, 68 => 0x780ec2613263a898ec72b3420101886c3231760c5c4184e3a97e136dc25bce85839de010
  | 6, 69 => 0x6b93d60187fb4020ec0fb9026101e04032b018b6d28e5583c046980981062192637de0a7
  | 6, 70 => 0xf1cc341e538411cf00f35856134e04c26dc713946219782700c100804076196a8144819
  | 6, 71 => 0x7535626310f3a820135807872e07b130d0316da51608e6db7820dc09ba9c41011bb84839
  | 6, 72 => 0x260b05c5839b54d0f11204020317281160dd0c84c981e08092021909a5160191fb6c20dd
  | 6, 73 => 0x8a27032a708261beda038c43e8e7c0bc0c08420f820310cbb832100fc00b21971218321e
  | 6, 74 => 0x12130306518931cadb02904681318b65cede4e04d28b05807c7b157829de013082617a13
  | 6, 75 => 0x6b84ddeb07c049e80e752683ce678261382f0f39410b00c8fdc4e57716462da8b16480f5
  | 6, 76 => 0x6d84e301e098411c520381c204718a5026a709a9c6a536d0e02717738c5c2190f3347a06
  | 6, 77 => 0x827134cd7c04cc2de72a9c62044c0483c190c8f43c107804dd426138c43243080e464f0
  | 6, 78 => 0x26864620b4e36832130db79c8e26d88dde194a2e820192ab54e6197284138940cb71caf0
  | 6, 79 => 0x6f251be137884138138c864630071040761319068e61e0c87820940986426f009ac128db
  | 6, 80 => 0x188c4321018bb9c0a76d8c54e9c4c04d4e100984c483128be03cf0710243006083582664
  | 6, 81 => 0xf8783c137e395be9c6a95820db1d06560da070189aef77865aae82b3e1cab06d0140ad5
  | 6, 82 => 0x1c1443ca77fbbc3cf04c251c4238d079d4857786528104c04c629c0804c26944e2f53019
  | 6, 83 => 0x83c5d4de5837c2018263a426310f04dd42408261aa1e0f0c5b6061a131383102a5020f1
  | 6, 84 => 0x6d131f0182b36862040f2f4981973ba930e566bac3d094e2707419538783e1a0584c98e2
  | 6, 85 => 0x66930a2650c90d38106f335c49c0337db4ad26064481909878627e4c1cd3a1372a61b8dd
  | 6, 86 => 0x720ad30db58130323e1886462e273b88209c08061d6b01e8c4461984991d41e09a9d4e4c
  | 6, 87 => 0xf06d2702081080bd4e24
  | 7, 0 => 0x18ba862981884032e80c8c56010740c462980f04c32e170065301e08079b4310f0783210
  | 7, 1 => 0x188c5bc134e041c0196d07862317c078621e0984c201308270321009ac020980f0c43ce2
  | 7, 2 => 0x753a862d50f04c98db080403c310f0c462318d8c4631b18ba098b00807820106eb35c219
  | 7, 3 => 0xf37032100cac1e03178079b43166842361e4e0c4261e18b856031080c4623109b68621e
  | 7, 4 => 0x728c4331b583c1e01018b69f0ef098403c136eb89601318878321e700402010753a862ea
  | 7, 5 => 0x6a84c3c1e0c87928f00ca9d281e4a27020d54a0403ce28e2f5be1e188783c19753e0264c
  | 7, 6 => 0xf36c62944c2703c1318b703298188c43c19081306210188c4989c73b343cde188643c13
  | 7, 7 => 0x6d040621e18840621e18af462df710c5d010260654e1e1884dc4100f3703cf04a0782031
  | 7, 8 => 0x188c462190846dc49808040263177878621e080c43ce20f0c42013188414eda0f04c3210
  | 7, 9 => 0x4a470201e0cb6c631c4a04138cd70b78323170841d41e6d04db41e6d39dcacd6f04c2098
  | 7, 10 => 0x8078621309865bae16eb9c3c1e70065d49c703686231188783cdb1884062e8083703c1e
  | 7, 11 => 0x80c43cdd0f07820ea77b803c31188783c131887826310807862b02646c20de263bc3c10
  | 7, 12 => 0xf04c32ea09ba0621e7c2f43d1c263943294082c098130ca5062f009879e0e50f0c5de10
  | 7, 13 => 0x8078329c6a8786219188c4261e738c5e0f0713546298780c4201e0f079311c0f078624c
  | 7, 14 => 0x6eb703cda0f250263153bc020e2098414e9c0f064321e0c84c20bd0f0c5bebd0c8c5bee7
  | 7, 15 => 0xc462b00984032e20813020ea188797a315eb7c20f8080c43cdf0f079281e
  | 8, 0 => 0x1e0f0c43c310f0c46231
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 144 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1505 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 1504 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1505 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352))))) (range_split (range_split (range_split (range_split z5_368 (range_split z5_384 z5_400)) (range_split z5_416 (range_split z5_432 z5_448))) (range_split (range_split z5_464 (range_split z5_480 z5_496)) (range_split z5_512 (range_split z5_528 z5_544)))) (range_split (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640))) (range_split (range_split z5_656 (range_split z5_672 z5_688)) (range_split z5_704 (range_split z5_720 z5_736)))))) (range_split (range_split (range_split (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split z5_800 (range_split z5_816 z5_832))) (range_split (range_split z5_848 (range_split z5_864 z5_880)) (range_split z5_896 (range_split z5_912 z5_928)))) (range_split (range_split (range_split z5_944 (range_split z5_960 z5_976)) (range_split z5_992 (range_split z5_1008 z5_1024))) (range_split (range_split z5_1040 (range_split z5_1056 z5_1072)) (range_split z5_1088 (range_split z5_1104 z5_1120))))) (range_split (range_split (range_split (range_split z5_1136 (range_split z5_1152 z5_1168)) (range_split z5_1184 (range_split z5_1200 z5_1216))) (range_split (range_split z5_1232 (range_split z5_1248 z5_1264)) (range_split z5_1280 (range_split z5_1296 z5_1312)))) (range_split (range_split (range_split z5_1328 (range_split z5_1344 z5_1360)) (range_split z5_1376 (range_split z5_1392 z5_1408))) (range_split (range_split z5_1424 (range_split z5_1440 z5_1456)) (range_split z5_1472 (range_split z5_1488 z5_1504)))))))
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
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 1840 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1848 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)))))) (range_split (range_split (range_split (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 (range_split z6_1056 z6_1072)) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 z6_1248))) (range_split (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312)) (range_split (range_split z6_1328 z6_1344) (range_split z6_1360 z6_1376))))) (range_split (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488))) (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)))) (range_split (range_split (range_split z6_1616 (range_split z6_1632 z6_1648)) (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712))) (range_split (range_split (range_split z6_1728 z6_1744) (range_split z6_1760 z6_1776)) (range_split (range_split z6_1792 z6_1808) (range_split z6_1824 z6_1840)))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 379 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 379 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 5 → Bool) : Bool := (265945280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_129338__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_129338__k11_aux
open TableSearch
def target (x : Fin 6 → Bool) : Bool := (5903924220370415616 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [14, 15]⟩], 16⟩
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]
def f0 (x : Fin 6 → Bool) : Bool := (1142226283797332160 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (265945280 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 5 f1 9) : False := by
  change HasCircuitSize 5 PEqualNP.Outside.V_meta_129338__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_129338__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 6 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 5 f0 true 9
    ⟨fun i => (14 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (6 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_129338__k11_aux
theorem PEqualNP.Outside.V_meta_129338__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5903924220370415616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5903924220370415616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_129338__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_129338__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
