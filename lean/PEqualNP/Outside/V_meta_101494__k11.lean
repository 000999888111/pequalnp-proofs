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

namespace PEqualNP.Outside.V_meta_101494__k11_aux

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

end PEqualNP.Outside.V_meta_101494__k11_aux

namespace PEqualNP.Outside.V_meta_101494__k11_aux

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

end PEqualNP.Outside.V_meta_101494__k11_aux

namespace PEqualNP.Outside.V_meta_101494__k11_aux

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

end PEqualNP.Outside.V_meta_101494__k11_aux

namespace PEqualNP.Outside.V_meta_101494__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_101494__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_101494__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_101494__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_101494__k11_aux.BaseMask_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0f00000000000fff0f00000000000fff0f00000000000fff0f00000000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffcc000088000000ffcc000088000000ffcc000088000000ffcc000088000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffcf00000000000fffcf00000000000fffcf00000000000fffcf00000000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffcf00088000000fffcf00088000000fffcf00088000000fffcf00088000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 44), (20, 52), (24, 56), (28, 60), (36, 44), (36, 52), (40, 44), (40, 56), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 20, 24, 28, 36, 36, 40, 40, 48, 48]
def r2sG : List Nat := [44, 52, 56, 60, 44, 52, 44, 56, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44135892923436]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30e3343b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaeb757b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 27), (18, 50), (19, 27), (19, 51), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (34, 50), (35, 51), (40, 56), (41, 57), (42, 58), (43, 59), (48, 50), (48, 56), (49, 51), (49, 57)]
def r1sG : List Nat := [11, 18, 19, 19, 24, 25, 25, 26, 26, 34, 35, 40, 41, 42, 43, 48, 48, 49, 49]
def r2sG : List Nat := [27, 50, 27, 51, 56, 27, 57, 27, 58, 50, 51, 56, 57, 58, 59, 50, 56, 51, 57]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [53958095353906, 53983764492856]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe00f03fc1e7c433c7e546d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff5afffff5e7d573d7e54ed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_60

namespace S_63
def pairsG : List (Nat × Nat) := [(11, 27), (12, 44), (13, 45), (14, 46), (15, 31), (15, 47), (18, 50), (19, 27), (19, 51), (20, 52), (21, 53), (22, 54), (23, 31), (23, 55), (24, 56), (25, 27), (25, 57), (26, 27), (26, 58), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (34, 50), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [11, 12, 13, 14, 15, 15, 18, 19, 19, 20, 21, 22, 23, 23, 24, 25, 25, 26, 26, 28, 29, 29, 30, 30, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 49, 49, 49]
def r2sG : List Nat := [27, 44, 45, 46, 31, 47, 50, 27, 51, 52, 53, 54, 31, 55, 56, 27, 57, 27, 58, 60, 31, 61, 31, 62, 50, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 59, 50, 52, 56, 51, 53, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [54044298587188, 53975342331954, 42945765913644, 46343506113580, 54061410954296, 52905897171762, 54001011470904, 54044298193972, 42979992410930, 31985447219739, 47403807484984, 25353849547803, 21075658222642, 52905897433906, 53975342330930, 54044080090164, 54061411085368, 41910680099628, 45239716295724, 43005760973876, 32010881217580, 47464408298028, 25354017714715, 42946203759148, 47344250008108, 53975577212978, 31951087481371, 41910545488690, 33114452405292]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 8
  | 4 => 90
  | 5 => 729
  | 6 => 1750
  | 7 => 823
  | 8 => 49
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec0fecb9df4d1f02ce832292946048fa90d68c8a6d20daee44657e050adc2fd5
  | 4, 0 => 0xa92131fea5dbf302a3a3c194a092cae7a01a05249ca1f40b9ba759e19a1bd6a6948f7afa905fbe568db3942787464a8a85dbdda884dc11b4802c172a7ae864ab77fa577574dea2906f6e54406ef1373a6ebbc56168f49daf66574aaa643f7f01636a459561ff853a604ede8c5ed71fae5e9c6f9c5b09a5e057fb1e865703effb55e9d2ac53f4e9ea53d481fb51225c174f4df66844cf4a8543f73eb9415f167b3cc31f2d3989254038c884b63797b1a23795bb8c33c27cf031ed6e1d2c24d2ea2ab630d1285d6c7428090c4e20c678ab1fb1b7841e5281f41d98330619ea670815c4a838104e4e680edef3a60d501f9f0cea1d5a09f3ee2b06538c7702b8afaf
  | 4, 1 => 0xf9002af6f3322f20f29b84baf1b64d5aef63d53cee00216be26b3c22e24f1d17e06b78aedebb68ebddc69b2cda188c16d869a570d771464ad6e71863d3534944cc6759c0cc243dbbc9da88efc41e5c0ebd27da81bd16a254bbe6c335b72ceb94ac3b778baabd0129
  | 5, 0 => 0x1736735916e2ff4416c12d3e168579851684f092133b263512150e8711fc284911b9f2c011849b65111ec04a109ae0ee1076447410760cf4106e95b1104d4c68102d98361013c0200fce16a20fbdb7b20f9331b70f297aac0e0bf3500df51b5c0dd75db70d501f9f0d213aee0cebbfa20cced28e0ca3b5de0b7802c10af573960adde11d0a839cf00a70538a0a64f070097748b20925786208a55f83086cc4170830d45e0824ec5e07f9ed61073a1d720720508c06fd3aa506e2e2c2066e3afa0667a66e0663b15e061a24e805179da304da9da504a171d803980e750374a4e603230c58031f120502c31dfc01c5a24201b7c9d40172fc9500f9c5f4009c58f2
  | 5, 1 => 0x31a1ff67317b501b3113a3463009f1452f91e0f92f5c11f92ef5301e2e8e911c2e20cec92dd0c0a32d95fa8e2cccb9832c6cdec82c1491612b864aed2b652f912abccf052ab0b76e2a46d45f2949efe728e8e2b328af2188282542b228152c9327f216ac27e431fe27a427ce27588d65262cc45a25fec2b5257fcfa1253fab1424d3bdbe24b6201124b5f705249bc332248cea7c24576f5323785223227aa822226ab17722698f3f21183c7820d57953202215df1fd755f21f91c7021f850c241f5510711f545cc81f4464221ec4b1d21e8875261cb293ef1c9398391c8c0dd21c2d95f41c221aad1a18931b19a309fd190ad5b618e08bbf17cd7c6617c6e7da
  | 5, 2 => 0x46ca985f46778674461ed5ab45e2a40f459e941a4596c09e457a831344d4e3934448f3cd444552814444029c4418903742eefe6142ca61e741ca555a41b2c6d54130e6b740fc0b9b40f2ce7d40cc31f9404938cf3ff141983fe698b93fadb8fd3f3141213e7401e03e08ee0d3dcc20343dbe3c923d994fce3d3683273cdc796c3c8652093ba6ceda3b7926bb3b6c80293b31ce463aad35a83a0e62f43977a9dd38bbc3e1386d78a9385982523801728637b1086237a2068937a0e50e377c4b01374c84e836ad79e2369f5de935fb874b35d7d1123580b2a8352829f234fb78d3347a5e043377af973375a22733165e2332ff186e32dec133324a58f331f9db07
  | 5, 3 => 0x59ef075759df37c5596dc5ae5931890258a5e4695829d9cb57d74a8d576fbc885743bd5456f819fe5648c00d560dfa0455fcb37b55cc6f9655c55e8f55a835395551656954e8272954a56f3654a529d15474d98453d3ab2953a5d60b533ab75352f2ff4f529423e65237c85651e5f5ac515210cf5145da25513580e251341637511b212050954b184fd3c5f94fc55e6e4fadc8374e7bebfc4de3b8224d4a998c4cf898464ba9d3944ba737124b9808bb4b856b3b4b39026a4a857cc44a790b3f4a3ecbee4a1bb37b49cdd9ee49ae801a48cc9dda48aedbe0484edd314828b0ef480e8442480e3371480bfd504790dc0f4706d50b4700504146f40b7046dff414
  | 5, 4 => 0x6cf36ccf6ced970b6ccc60806c2a47396c1f9e5a6c07f1dc6b6a56b46afc36306aec098b6ae600106acfea806ab981176a5e1bd66a4d1e7a6a0525d56a0153b26925d21a69232a2468451f6967fb913b67a8017967a047b06756bf12664768956616b1c365efa62765c9bf9a65b585c06456e10664046d4863f101d66387dbf763453718633e65cf629357a3625bf14761e0210b616e2f9b61207aa260dbe3ac60cc7ea160ab8414602ce8f05fed757d5f9dcd7b5f0be8235eb5ca915e7849fc5e57d9b25e32e0a85e2aa5105e06d2a95ddf01dc5c6c61775c20ea175bd416ad5bb7bbd55b8e559f5b7af4e75b0dc1865acb13665a9ec8295a8c7c2c5a142d17
  | 5, 5 => 0x80b9308a807d3eb6806af7648028df887edc135b7ed3dde37e632f467e34afd47e2cd47c7e2ba1ec7dff3dfb7d9388a27d7edfc67d4d68107cce50b97c7a8b6b7c45417c7c0db02f7c029d8d7bc6bb357af7843e7ab4225a7aa6ee8c79a9e6047985edf7791b11f478db131877d770c77772080b7714c72c76cfc1907692810d76312b407628127576223a9775e82ff275b35efb759ac344747706d773fb5f4f73bb32b373b848f67393bf5d730d3409727731aa723034ca720ffd27714cb6e97142fdd47081f96e7042829b6fc158e46fa0552f6f84d57b6f6e54406e1e1a426e1a98486e18a2326dcd442e6d802b836d7cd1ef6d7744266d1ca3c46d0335e3
  | 5, 6 => 0x987954dd975225f29717169e96d1c532965378e89526b992951f564294b00eba948480a3941ddb899370fe3a9359595e92a02000924192f092027a0e90cd0b8490a8fa8b908e68e08ffa79458fc270b28f9531948f7912898f4176b68ef2ca0e8e1d812f8de48e488de273128dca070f8daac7d98d962d9b8d5a1ee28c8a26a58c684a8a8c526fab8b6ece178a7a5360897ecc46895d142988e0b94d88b46a9d889cdd80881475fe87c0b4da87a582dc878753e1876311d1873dd00f8704190785970d3684eb354f84a0d2fb847d91018476edca847648b8846c7575843a131f83917c7e82b7a6ee82b534d18263415b81e13ada81183bb180ff969b80ccf06f
  | 5, 7 => 0xaef0ac8faebef7e0ad31980cac788701ac31d569abddb0f3abc5f013ab543f8dab23472dab0f6a75aaf0ba4eaa9b796eaa813939aa2b8e3aa9474614a92d3d9da88499a7a87c2fe8a876580aa82065a9a7fed1d9a7d2e8d8a6f4ae83a6da9366a5dfe605a5c45ddba57d1cf5a561517ca4bcaea4a4b89acaa490f813a3d2f394a361bb7aa32808bea2ff1743a2d616e1a26b3471a1f472a2a175e0fca16caba6a126071ea11675f3a1160ebd9fa336f09ef9cf499eb9604e9ead19189e4ed1599de286c59d16b85f9c8d737f9c8c5fb19c702c259c5302cf9bef1ee59b9bca939b1945959ade0db29ad965d099df231e99d9339599bd0b2a98f1820698801179
  | 5, 8 => 0xc5820f85c5754b3cc5527967c510acfec473b81cc4477cb1c446c359c4147fafc39c7020c3361a64c2f2f18fc2728301c24e96b8c14be045c0526d0fc0402112be90d978be8c39b1be77bc5bbe3b7fafbdc2eb8abd9116d5bd5ad3d5bd47ded6bcf42e10bce3faecbc434a59bbce3735bb97cf13bb7ef025bb57f9f7bb3f82eebababe14ba4120aaba346190ba319601ba0079c3b9e65e0db8f2d9e0b864aa98b853efefb8495ae6b8364e4ab7eb2aa9b7c4e3f2b7239f47b5e4a9c6b5351ca0b422ce19b3753a70b2e83b45b284bdcdb27541aab123d17bb0ef554cb0c8cb5bb034eb42b01469e8afe7a615afd64381afb77d30af90996baf900758aef32ba3
  | 5, 9 => 0xdeafbd0cde85f2dcde64330fddd97ac3ddbfa2adddb1b1e6ddacf7bbdd773fd9dd4eb7d5dd1b4630dbebe6bddb8f8bc3da9fc423da7ab51bda2aabbdd94e29dad948cbf6d8f31100d8e98450d8e161fed8c44284d8aa590dd8422a7ad82f7f7dd7d4a673d715b18dd69a128bd5b1f3fed4ce6d2fd461583bd44fd415d43d6599d3876c06d35eb637d342972cd26365c1d1fd637cd1ce756fd0ceeee5d04112f4d0044998cf9ac11bcf06d471ce087972cdf06e1dcd2f8663cc773cb0cba49ca0cb884f28cb5daea9cb514f75c9627484c9131cfec900d5c7c8cb6a51c89282cdc88c0870c834e664c7eee86ec7d1240ec793cf94c7822092c671f8fcc670642e
  | 5, 10 => 0xf5c9c284f583a156f5046ff2f4b95fe9f4b37a23f4978099f434445df39bedbcf344145bf2943e85f23ea49ef1aeb4bcf1a6d964f19295b1f16a8c5ff04a6048efde307cefaef148ef38bc2fef1ee419eed68145eec9f38bee7af591ee36ebe0ed61dec4ed2dd1a9ecfe88a0ebaf030aea8052a3ea5b9cafea2ed722ea28adb7ea164823ea0c8910e988f7cce980e477e940cb60e93c1ee8e9195588e8ec4e05e8c958a8e8674823e7b9f368e62a90fde5ba9dc7e53c58b8e534fe83e4914c27e422c19ce3f85d0ae298cc7de296c1dee26b3c22e26a664ae258cf16e23a5d8de22d262ae1dae01be1474916e134fd19df973953df4d89eadf46ab94df3a0bef
  | 5, 11 => 0xffc071a7ff97bbd8fe6a24fffd602fdffd07f486fce8ee90fcacb1e4fc5c1c9ffb8c7e36fb7ca330fb1f87c4faa142b4fa4305e1fa3f696af9d63e05f96f7801f946ca00f92aaaf5f917670df911121ef8262e42f78a5516f77204a3f6cc7cc8f694c540
  | 6, 0 => 0x7fe25ca0784074c0773d6a107650a630754e4d40740f164073fa10a0737955b071ebcc6070b6e2706b57d3d06a21a96067c5815065b0304063e36ac063a9410061ec7a9061a24e8060d989a05eabb9705810d2f0573298d056eee810567fa510558271f052a2be70514ad120502b60f04da9da50462e13503c64a0c03bc6c10039208d60377bcf7035871b40339c4640336944e03230c580320d5bf0306fda90304b6b403016c4b02eade9e02d338cd02be9ad50296a28d027e3c1b0257c0010223cde4021284da0207ae4701df652201925d2d01766d81015344400115eb3900fc8e2b00dd6098009d8fbd0091daa4007745680069f9b30012918d0010041b
  | 6, 1 => 0x128b84bd12482a4a11bbe65411ac0b4e1182c6e9111976c611066f1f10fdcf4610fb426e10ea986710d42f91108dfb001085e98d104d4c68104829731044947410425b50102fa06b0fe9d28f0fb57c4d0f7f57400f7412130f6fde560f407a3c0f3e595e0f03ea410efe74480ee9c9e20ee65b990edb34720e9a082d0dee402b0d8888730d5babb30ce919930cc42d5e0c5be1980c0e0fa50c07fd990bf0773e0bcd61570bb425640bb309740ba3dd290b7da8eb0b7802c10b6542880b33d8100b2c0ca20b1419d90a9746080a70538a0a66127e0a0aa76c09cb55da097f42550915f232090ca4c608a115d8088b9c370868352708461754082d4bde08161621
  | 6, 2 => 0x1af56c211ae554351acf5e891ac9352a1aacf82a1a81704b1a4bcaee1a2fabe31a1ebdd119f58fc019af0e9619ae9b4c19ab6e3419705f181923c09e191430311909f3b318e348b818d7b42518a2887018917f94185ae160180afcfb17e8d81d17c0f1eb17b900e117a2a4131795353d1783d36c1782dbd417744cf8176864f8176408fa1756da801746a36f170ddf2616e540ac168ad2ca165cf864164ad478160d769415e96fda15a8913a15626a95155d9d82154ed0c31536cb6115258b781517a7d614ac726014a0bc121497411e148b7e5f143593321429475b1415241213b13c8e13812d7f13375ca412f1e78d12e6d71512dc1a0212b7be211295c328
  | 6, 3 => 0x24b3bac524b1481724a77ca42448a6742443e0cd2424837a23ff9126238b7e94235fe5c222e4e37422d3c4e0228dce74224f4f822233307721f40ce021e938f621de173421dc168d21d7edd521d6d25821a76adf21a14174219fa33e2199873d2191fc752149ef8c2127453220fd6b5a20c3fe2c20a7df2120a75a51202745e31fe205301fa853fa1f601c511f4ed7a31f4a28031f43fd461f118f3c1eda63d71ea7e76f1e4f293e1e3c4e0f1e04fa621dfc4fb01decf46e1decddbf1de8a87b1dbd9dd81d815c911d77454e1d3ed48e1d1399921cd705891cb6d7d31cb356241c9da3181c970e8c1c9398391c512d171bfc0c921bdc203c1b59c8011b086a1c
  | 6, 4 => 0x2e5a705a2e1a16992e1671db2da924992da362162d7eac952d31b1902d25dada2cfd4cb22cce2c512cb458b02c6e01d62c6de4ae2c6cdec82c25485b2bb595f62bac739c2b9976eb2b917ff32b652f912b409edc2b24b8172b0aafa02aef28452ae868082ae33e892aa4a6182aa184d62a2da8412a1cd3222a188dc629c07ba329bfb17529afe01a29676491294cfc672931561629301617292033572907779428e9a92228da21d628af218828a3a1412896304b284abd29282404592807b7dc27bf8f0327bc39d02791efa126cfdb0926ca490c26c5dee726aab89b26a5ac922663ca882611ef1a25fec2b525eb7b9e25e91c8225a5a0052591c76d24da8a1d
  | 6, 5 => 0x3827a0bb37ba2455379ef89d3759a624373e2dd7371fff31371b197a37128ea336e7a06836e64155366617b53614440c35e23bea35bd9f7035823129355a432635389f9734fa509a34bd92e334b7dd4434aec5c534a173d8349a12a73471866a3459aef9342f54953417365833e1110033bf6f8233b2438f3385f82633744924336f489633489dc63320574d32f13de132c3ca6c32a7b16b32a284ca32243258322057b631fe05c63194ef333187f2b3317e025631373757312efe5b3107956630bf5dbd30b17a1b30a33eb2309c69e330955b10305bb512304a722b300d79e52fcf65772f6b818d2f40034a2f3aa9432f0f0a0f2ef7ff242eb5f01f2e87dcbc
  | 6, 6 => 0x417c1248417ae7e741655cc941623a3240e5780140e4f4a540e3342440d780fb405097573ff141983fea2dc83fc476753f7127c23f6a061b3f610f843f39563c3f3151133ede89a63ed8603b3ebf5c103e20bc5c3e12c7723dfa0a1c3dd349113dcc20343d6144fb3d3209773d239e083d232ade3cc117773ca4f86c3c812f143c5d338d3c4fdf293c4b44353c116b333bea3d1f3bda3af93bd217023bcc4b8e3bb02c833b7d446e3b5809fb3b4c225a3b43052f3b1db9713b05bce13aefc9ab3a8301cf3a48ea8e3a0e62f439efa32739cae74639ba304139a7ba4139a255f5395f96ae3936b2b93911179338f97f9d389f1170389bf4763838d30b3834fd72
  | 6, 7 => 0x4b9921f24b6031614b3060ba4ad794c24ad4adef4a5305234a4de9fd4a42026b4a21af014a150f5e49e5b89349cba35549b1cb3f49a50a45499b524549802fa6495d70bd491965c148bfad1f48b115d748a38e14484fbd0c482de42047f6dbed47edb25c476d8aaf47610a6f475adaba472212fe470401f346f8474e45eb8b7045eb319d45d63c9845c4616d45b3e406459be4e1458dcce545701e22456e18424526af7245166e0d44e31715448e9c834479c3844448f3cd443ef16d4421a80f43d6f19a43cfd02243bdd69e43bdc42543b78a8843b3b11743a1de0c43a131a543957a59433fa33f429c46e64295cc4e4203092541dfa2604197cdb1417c5d42
  | 6, 8 => 0x571325725629f485561600d755eb47d255db648e55a835395597600d557784d6554b0bd85536eee05417daf853f9c23853e619e853ddd8b053cecfb753b9ba09538a35da5363b5f5535c08d15302a98252fee48852f8508252847686520d5c24520d3c2051e93d2751a88ed9518ce16f512328c850fcb6f250da5c0050c083ea50954b185094b836506f91935069a20a5051ca7b4fdd30bb4fcc0b1b4f780cbc4f5a6fd74f0d95034ef131974ed4afe64ec086674e42782b4e34e1ce4de070804dce2b674db9c2c54db2e7a14d4c66a74d4787444cfd03cd4cf01bbb4ce69ba94ca2469b4c7d48184c2526b84bff8ba74bfbcd8a4bd052974bc4983a4bb01ac6
  | 6, 9 => 0x60a462ac6078f97c604f4969604b1b996010d57360050ef15ff648c45fdde8385fd8c3b25fae7b465f8a69be5f54b1dc5f1f3ab55f16df6a5efeee205ee0b70c5edaf67f5ea41ea85e63574d5e3dec605e2f9e935e0da7bf5e01afb45dcecf725dbb58da5d83daf25d339d2a5cfa007d5cf8635e5cea7fbc5cb3a9a35cb20cc55c9ba2565c70547a5c64fbb55c086b185c04aede5bebd32c5bb170c25b4948f05b45a6f85aeaafac5acb13665aa8d6f95a7c7b045a785beb5a7232805a58a22c5a2cc3f45a28d6055a10c0b459bc83d9599cb52359539e31594090be58c2049758bcfd2358a7077758a4fd8f58a0de1857ee9b9757c3df59579565fd57856266
  | 6, 10 => 0x6a26dc516a10d27f6a0e41c869b423db6962f98c6915d84d6913de8c68fa1d1868f9a96968d2339168a6a9c368a4a5e5689eda76685238756821124f68155dca6805512f67b43ff067a1484c676ecbc267637e55675939d06724a55566bd33c36695368e6628a8c86624260865c7f1e1653bde566539ae466511d4aa650de750650679ec65033ab064f9f6d464dc587464b5915964afc7f863e8e7d063e3b7f26365f149635dd82c634870ae63280064631723c3630d350062d8cb5d62b5130262af288e628562b1623bc46b623677e9622d70af622c5a9961f9a54b61ded86661a039b76175c9e86107ea8760f6988460f2734e60e01a6060c081b760aa8c0b
  | 6, 11 => 0x71faf6d871c71b6c71c3938171bdbdbd71bba27f71b8b9ee71a9c5f07197b2e1715da114712399a570b75d1f7081f96e7063f33c70439535703bd37270259ab4700ff73b7008d5c36ff228d76feefcae6fce7ffa6f8f69a76f60f1206f57c94a6f1a9a466f0cb6a46eefbaa06ee7eb306ed9c95b6ed9bc0b6ed54c876e89a2ed6e7d846d6ded6cf96db1357f6da70e656d9722a26d80c7d46d70ac7d6d19a2926d163e776d11c6576cfe7e6f6cca8c826cb766a96c78282b6c5e9d666c5dc4a66c3b45806c11f35b6c0979fe6b80cd876b725bdd6b38251d6b178f476afb346f6aec098b6aca05646ab20ffa6a8b03dc6a4ef8b06a440ab26a3e48dd6a36bc49
  | 6, 12 => 0x7ba34c1e7b9a2c997b94d03d7b73fbfe7b62a7bf7b59935b7b1c54007af261497a98c0657a7ca15a7a5d11257a2f82257a2be2bb7a2788177a2269da7a13631a79f7169d79ebed4279e9142179e743ee79bc3e82799e547f798360047976ef16796125a8794f76a67929215c78b94480788b59657834c3957808017977a5651f779f2444776a2b53773f09d577095f3476f1123b769d1140765ab4a2761cdd9b7603a2dd75aa92f975a2ccba758c4baf755c77a174f8b2c074ed017d747f65287452eaad74391d8f73d404d773cb755b733e19d27318cf6c72f1474472d87a3472d59ec472ac622e7260638c72505235724a28ca72444481723ff34272249111
  | 6, 13 => 0x8363d7778341e6cc82ee16fb82d742e782be7ae082b7a6ee82b51ed7829b46c1828f827b8285088f8278793082771924825f1476824f0678822f08d3822b0cab81ec98b581e13ada81b47dff819b4b08817986fa8173ad6481684513814c2608812efbb88115682e80f5fc9980db865f80d5b09b80bbacc680b9919080ad4d1480a2987a806d753c806137ac804efc0c7fed9d407fcabe0d7f7faf457f77153e7f5b88137f5292427f48b3307efbe1d87edbeb347e78e3fe7e7658d47e6b005c7e43cc007dffcae67ded3f657dd684707dcc80047da655b47d88ebb87d7f8f387d76b7087d495f677d19276c7d0b23917cbabcc07c8d51b07c1151667be4edde
  | 6, 14 => 0x8e0cc9d18e06d8e58da3b4098d9298038d7585e48d6263cc8cf96e058ca614038c90e0aa8c848aed8c577a938c51a2b58c4262738c11c9538c1152138b6e36028b5128c98af19b8f8ac8737d8ac53f3f8ab2318f8a7a9db88a0a542789fdde5689d75f6489a3748f897d0b8e8947147c893c9c27892c9bde88d6051288c0db5088b703e68870f9d08861a33087a34c4387872d3887846d87871ae9a88701134586b580a586b1618c86acf24a86ab382185f2594c85e423d285cfbd4d8589573c8577d885857534288534d07984fccbd184d893f984c9baf48498e7e784937bae8490d644844bb49683fd490b83db047683baaf4383ac3a0d8387d6b4836fb0fb
  | 6, 15 => 0x975d7703973f85cc971839ac9714711d96e3c84d96d5b934969cba0096793360966662c7965fcdcc95e9fdcf95ad355f95a7389d957fb4a3956d0eeb951c56ce9500463c94e5345a94ca9ff794a14a1a9492976494852b0f945db537943d66309432f5d99419aea493c2f0c0934f2dc492f9ae4292b07e8692890d2d923eb6ba920a199592027a0e91f6280391a6b9f59180cfe5917016bd914ada4b913fc95190fb286990cc7c9790ca7edc903b2ca08fe63c128fa6d0d78f9531948f93f4a68f8cf8c18f6a7ab58f648a5d8f4a7a128f1e607a8f1d7bc08f1475508f0bf6cb8f017dab8ef2c1468ebfedf28ea119658e8f081c8e6f71098e4e62f08e26e5f7
  | 6, 16 => 0xa0bf4597a060bf17a0584744a044e52da01f2f5e9fae34649f67cab99f4dbd529f4d72d69f1bbe409ef465699ed629319ea6c2f29e99692d9e5d4db69e2dbe589decb6329dcb64409dc1a8b89d70937f9d51e9419d1ecbc39d0d7fa99d062d6d9cd00f1e9cce248b9c9828259c7f14889c5302cf9c38e0e19c2b8ac79c2645f49c224ca49c18e74f9c17abc19c0747819c029e899bdaf8b69bc675549ba4cf5f9ba41e079b6f6d719b6995939b61e6769b5bb1f19b52b2589b1a9d6d9ae116e29a799d4d9a28cc569a201cbc99e33bc899e0140699b1d5d8995be1e199428cac9920f1de99179fc8989e750f985f075a98386ffa97db35429779960e97680ef1
  | 6, 17 => 0xa9ff358fa9e38e12a988c17ca95bdd3ca9534a23a8fc3611a834faa0a831e22ca82bb8c1a826a19ea8255610a8251c4ca7c38a13a76b4f4da750f76aa73aa27aa70aed3fa6d7987ca6d1c606a6839148a67e52b1a6768364a66877f9a65f87a8a655fa48a64c58eea634e156a629e163a5e581dda5c45ddba5b518c7a54674b0a52e65f8a524a2aba50b6406a4a14780a40acc15a406231da3e292d5a3c7f93da3aa8a42a3898700a389303ea37f1985a361bb7aa32a17dca2dae39ea2d616e1a2d4afa7a2b476d4a22d274ca1e3989aa1c17aaaa1ad9b2ca19e3635a18855f8a172db3aa15b6acfa14374d4a1247672a1232981a121d625a11d0016a0fdb8f1
  | 6, 18 => 0xb13c9edfb135d172b13008a7b0cc814fb0bba015b0af902bb0a2373ab09a0a08b06c031fb053a6d5b045c333b03b1c5fb0380c7ab02a2632b01efd54b01640e3afd73875afbb196aaf81c9c5af4f6175af3e8a8faf3e270eaef32ba3aec62742aeaa0837ae81d745ae809003ae7a07f8adfd644fada61f2eada14ab4ad9249f3ad81abe0ad818e10ad51179fad467ebcad40cc1bad408c3aacf145b3acd99b96acc127e2acbd7c8bacb66c0bac614bdbac5a30f9ac40584eabe61769abd8c14bab94a992ab84c9f8ab6b67d5ab4f9e0fab49df0eab48556bab43e898ab40bcb4ab2b6e7eaade6832aab832bfaa9730b5aa939139aa8c938baa4d43a7aa38d087
  | 6, 19 => 0xbaa876aaba39020eba0c8d3cb9f18b5cb9eb5792b9d3eb1bb9806c5ab9720104b95247afb949177ab901aa68b8f3fceeb8e62801b8bcfe3cb8a2345fb8a0b45ab88abeaeb884954fb85d1f77b8448a1db83b910eb8239183b7c5596ab7bf5769b7beecdcb76c0b6ab763de43b72aa130b72a27efb7015b77b6d8ead6b6d49f09b6b3a03eb69e88deb6705d8eb60ddc0db5a0a8acb57d0e0db541d441b53b688ab533f09fb4cbe6d7b4c8bb29b4892d2eb464d06fb4576ebcb451dbfbb3f09e54b37f716ab369e4f5b358c21eb34bd9ffb3343808b334208fb320bc16b312af53b2d0bf70b2a2b640b2a00218b26a8af9b23f27e3b223c772b194ccd3b148adb3
  | 6, 20 => 0xc55adcc7c52293c1c51c6a56c51047c4c40ad401c3bbccc0c3b29bafc379a479c364193ac361002ac3372a83c2d474bfc2a67a92c2613d87c255bf95c23ae89fc1fd94bec1f7f2dcc1b8ba44c18b2b00c18412e0c16ba4dec1558437c1438dfbc1140b65c0da4fbbc0c020cbc0b151afc0ab680cc0526d0fc025b034c01d00d3bffe8abdbfc3819cbfc27170bf30ed24bf2dac83bf1ebb21bf06a4a6befd328cbe656f86be5f5b8dbd8092a1bd575833bd47ded6bd263ec9bd2416a1bcff855dbcf80b4bbccc3fbdbcaf6157bc9b692fbc95c3fcbc6660adbc5e719abc55608fbbf3c5f9bb6094a6bb5c03f7bb3a4e15bb37a523bb14f8c3bae78f97bab6ad22
  | 6, 21 => 0xcf2241fecf104267cef8c0f4cea42585ce8f36dcce4e19d9cdd001aacda5fffdcd5c2f22cd4223a3cd353455cd15e7facccc8a9ecc3c097fcc1fea74cc1812c0cc1411e4cc0a1f19cbfd5241cbbf5154cb8faf96cb6484becb514f75cb3e4944cad7f953ca9b7291ca8b1e7fca82fb88ca523637ca33ecfcca2828fbca0622f2ca011952c99101b8c949a14ac929d6a7c917a363c8d25efbc8cb6a51c8bad58ec86c96d2c853f637c85246a6c8357b33c81312a9c802f5cdc783f4afc7807e31c75cace6c7581aaac74f6e12c7230208c71ebd6ac70a293ac7085c8cc6ddbaddc6ba65efc6737248c5fe88ccc5f6023ac5d66989c5b2b6b8c572457ac56ce538
  | 6, 22 => 0xd90b1697d901646ed8ab21d0d854acfdd851463bd82f9641d8137736d811c6ecd7e28531d7e1cc10d7d5fb67d7cba9b5d7c8ad1bd78489b0d77e46d1d7773867d6f13860d6d828a2d6cc26a4d6c5992cd6c3fa7ed6afcb8ed66f8930d636b048d5d4d297d5a65f81d5881eb6d583480ed55cd284d51a3e9fd4c0e151d495f201d46ae7cdd4283aa2d42490f3d41e6794d415981dd40dec75d3e6769dd3b9cfd3d3979247d38a3bf3d35eb637d32ec631d30f4657d2fc86a3d2b65212d278f308d25cd3fdd24d01efd23889ebd2355e25d2303464d20aa978d1ddd35fd1d3623fd1a7ae52d19c7125d19c6925d12fa949d0ceeee5cfe4965ccfc235dfcf7c0201
  | 6, 23 => 0xe2860fc6e2017376e1dd0834e1b613aee1abb9bde1989ce6e164f719e1474916e132f00ae1314d6ce125a909e112c699e101c0cae08bcb3fe054cacfe00a7292e0081713dff1c629dfd5a71edfafae44df81f6c4df7b1fc3df4a8428df4942a5deff5c9bdefad26fdef4a904deb61762dea4208dde6e0245de3a34dcde236814de1e508cde02a816ddc337b2ddb188b0dd71a4dadd580b4fdd3c8588dd0a9b62dcb029fddc95ac6fdc742200dc72fefddc7108e7dc5d34addc5802f5dc49930fdc28f74adc103e16db8dfd38daff2ce3dac87343da9ee4ebda7c779cda605891da3fbdddda38e2b9da2aabbdd9fdeee2d96efa81d94fbfb6d931b023d912a137
  | 6, 24 => 0xec452a34ec41d777ec3052a1ec1879e4ec127ce9ec000843ebde02d9eba5cec5eb9e1ad9eb6474eceb412c1eeb34d81feb2f5f57eaf6325ceaaf0122ea90c059ea63a1d8e9b06a39e984f727e95e0499e94e5ccee92aeb21e905455ee8f2e84ee8d0d6dce8ce8d80e8a7455ee867207ae85bc3b8e807bb1ee7e5867ae7b08fd8e7a0bce5e787037ae785a314e76d2b64e765b1e5e74e08bce7209538e7181f0de6fe5703e6f82d98e68f2b45e60e1546e5877c0ee574e9d2e56d2de1e545b809e542f83be50d3a86e502bd0de4c23ccde4ae4b03e4876e55e45b3a36e458c67ce3fb0dd6e3f69acae382daabe366bba0e2e3ae77e2d1ce32e2cae4a0e2a22ed1
  | 6, 25 => 0xf570f4d8f550c622f52ebca3f4fe1661f4ae572ef478771df43ebc84f421cbc3f40fad15f408e2e1f3ef0acbf3e584fbf3a6a7f7f378519af36d449cf31a1c8cf316c07ef30bc607f2ff857ff2f32f8ef2ac77e9f2aa2120f25d2aa4f1f4aca4f1b3eecdf1aeb4bcf1a56a3df19c47b0f1679e64f1630055f15d8e07f1376121f0aa1d39f0089112eff49053efa703a7ef8bcdfbef54b629ef3db384ef11659cef0d7a60ef000f84ef0000a9eedf8033eedcafc2ee9658e8ee8a242eee5ee79bee58be30ee3274feee2d6990ee12c54dee0895d9edf6a642edf4eddbedf335a6edae615bed49f77bed2163cbed1a245fecc97b8eecad5c83ec69267aec5ebeca
  | 6, 26 => 0xfd0da833fd03f230fcaa01f9fc91d61bfc27dba3fbee9450fbe9098ffbe655c0fbc71e78fbc388e0fb7bd62efb494808fb246421fb1f87c4fafde7b7faf4f30efad792e2facfb439fa9321d7fa2d097df9fa5aa8f9c3cb3df959c0bdf946ca00f919a8dff911121ef90e8362f906e9cdf8dd333df8d39dbaf88e5610f87e45e7f8750f20f871b900f86c146ef84619ccf80cd142f80adb2cf7eebc21f7c102abf7c0730ef7aac0bdf7646537f760f6a9f75ed51bf72e3071f7198568f716d0b5f710fef4f70ed2fdf6fbf0e3f6e2da10f6b5bc52f6af865bf68924aaf661fe79f6605e4bf631abd6f61649e1f5fa2ad6f5dd3d9ff5d8d152f59bd365f585ad9e
  | 6, 27 => 0xffccaf82ffc21017ff4b81f0ff0316fafee65ea4fee319e4feb1f8a9fe6faf54fe6c20c9fe6ba077fe30dc64fdf4a2a0fddc9df2fdd88395fdbc5e20fdaefc54fd90beb6fd79a0e9fd76da79fd74b260fd6e64c1fd5abb6e
  | 7, 0 => 0x14c25be7149e7b5a147be17a147387c81444561114352eb4141f8fdd140ddc3213b478a2131d3b541295c328122bc8a911c9fc5910ea9867108cbea2106602d2104829730f8db40e0f88aeee0f52f7e70f407a3c0f1faec60ecd7e060eccb7400e43a0310de1f81f0dbed9ef0db6ae630db3a33c0d359d660c56f7340b8bbf6b0b5d6d290ae68dfb0ae213d90a8cc0a20a6e47250a5133e10a4a18090a3f153309d82e5009d69a71093db68009213d850890a29b088c92c207852a5a0766c93f07540f0806d33f7405a02dba0564122f04e60c590499b2c1046cf47e0451cc9a0402104d0320d5bf0306fda902fbbdeb02c7e1c601dd076b01c0cf2f00f26ece
  | 7, 1 => 0x258e4d12257200952566d73a2563fe192538d78525029ba324f1d90e24c4815c244dff91242a74e0241a19e7240e55d523bebf2123b78f4823a42b1a2358f6eb22d42c9422b82bf6225227cd224f4f8221fbdc2d21f40ce021a76adf216e7aa2212bd53220c3fe2c20bd10b4200a811b1f601c511eb180c41e586d1a1e08fcca1dbf2e791db36f6a1d0c61251c7f660e1c1160c61c02e4e51b9b06e31b96e8611ae554351acafc521a507ec01a4bcaee19f5b22a196939d219570811193ae90618b98c20186b8f5c17a485a0178866951784d0fd1780280516ed45d516ed244d169ad4dc168319a4167ebc1d16629d12161ad833155d9d8215303b8815128202
  | 7, 2 => 0x3889bf72386dc6753849566837c16493379672ca37890e22375c328c36de1e2235db239335d7bc18358f846f35895b043578c84e35736564352ef43834bd92e33471866a33ac4949339b920633513a60333c765832c6a5cf32a7b16b31dfadd331c32ec331b30d7c315f0dca30fa978930ecf62730c2219f30bf5dbd30b17a1b30a94148304644a52ff00c9c2fdad6522fd3ed912fcf65772ee9e7722ee5f83b2eb1aa0b2df05a092d6782ad2ceb381e2ccf19132cc710002c9d909e2c8c60822c6e01d62c4612372bb595f62b5379482b3f852c2ad2a9b42aa95048290f7cbd28ca102528a5bcb427ded55727c93ad127928aca26c74c0626c5dee726b60929
  | 7, 3 => 0x4b550f714b0d46544a21af0149d837ae48bfad1f48be36e948a30f4847e5621747c09368479295b9477294e6475675db46e757da46d9577146cd9c5046bd3866469d1ebe4633febd461f18e845a22c6045900db24541e848452bb7f644aae8624448f3cd4433319843dd8b4143cfd02242d860fb42b7c1be42a809fe429c46e64167ad0c4140373440fd5c89409f8ab4408d4406400015073fd89f2f3fbcbaf63f39563c3f1911403ef2c9303ede89a63ed6aa253eca17bc3e51fe3b3d99f5103d7b1e3a3cf2573b3cec2ddc3cc5c4433cc117773c05e1c63bcc4b8e3bb15d483ba453603b8834553b5dde5d3aefec363a9cdd1a3a842e223a2919be38d4e1af
  | 7, 4 => 0x5e4e7aea5d017f515ce560465c8aa9605c7f4a465c31ff3d5c0fa18f5be34c245bcd8fcd5b8b47325b1760205ac80da45a910ab55a785beb5a7232805a24f22f5a0f56b159bf3e13595bb8d458bcfd2358871ddb57b2449a56a65876563d6c9d55ffc22955fdc57d55e7a0d655a83539559741d6557b785e555e780a54f6116554d9f8a653cecfb75390ad19538ed0be537f76e65310cae852b23514526f455b51b439c451726d4d51529dc450d632f750c1bb7d509f8ca3509cfade50637a8150429db54f1c75a54df67c844def43ed4de98c734dda5d794db2e7a14d2f3c8a4d2885244cfebf194cd3f7294cae6cf64c8d80f44c50a0f34c1021324b8b4c2a
  | 7, 5 => 0x73f1936973eac0f8739f2b3973125d127278be207260638c71e3fb2171cfa26f71631f67711403f870c45de36f630e776f36b6b86f014b916ef5db166ee55b736da70e656d7b8cdc6c96dad26bf88c416bee9c076b2bced16afb3f026ad542766aae48df6a8b03dc6a75398c6a48894c69da458569904ec96986998d69742fbe690b0d3968d753bf68b3dea467dd5901679e3ab867108e526608c41365962e4f65870c20655e0be1652df3b564bb1a68644d15206438425e6430b85d63ff7f4763d8096f62df65216285b1696271ccbe61c88a1061b0ce8d61279f2a60c081b7608a602b603fd0126013f4556001d5a75fd8c3b25faaa4325f8e85275e4f5336
  | 7, 6 => 0x888973eb87a34c43878389bf86fb326786b1618c861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c6857f3777853493fa851f22be84fccbd184937bae84135e9584013fe783b31a7d83490ab083199136824f20f6824ebd7681684513813e6f728128f3f380e1781880d5b09b8077f719807372d07e2b63ca7dd7bdf57dc3c7c37db3707d7db0481d7d4e05b97c3a52057b901b097b7c8fb07b6389707a98c0657a6a09bf7a5bb7ea7a2f822579ff8fe979fc07f6795af53878e4f5a278c21ab1780e408477cbd18277afb277773a3b4c770282c076d9479776cf8eee76a492f1769d1140768bc931767b7133764d3db575aa92f9745f98b1740bdf8c
  | 7, 7 => 0x9ce2885c9c31e4e49c26fc249bca85189b5cbbda9b4c7f429b0132a19a7f96a99a7af97c9972845b98eb5129986d76a998548f0597e4107297941ecf9779960e9738ceb896f519d9966e67f09613053595feb81b95c9546a95bedaca95ad355f955b050b95546bd0950b535294ffe11f94ea215094dbd1b494acc95294a14a1a9492ddb292c42ceb91ffdd0791c994b791869cbe9166f956911bcb6190dec3a290943691902d5b0c8fdd4beb8f8b65ae8f6f46a38ee1a5988ed4acb68e6f71098d8425078cac4f718c83f89b8c51b90d8c0b847c8b9a7c8c8b3625d88b3305c98b1d15ca8afce0bc8af19b8f8ae474e18ac1d328895dd9a1893a84f288c8f860
  | 7, 8 => 0xb0b62913b0b06ff8b03b1c5fb0316723b01efd54afd73875af3bb977af359018af0a244eaec62742ae08364cad7136f2ad052152acd99b96ac584a90aba7945fab6f0361ab2fae5aaaf0fd8baabb0592aab832bfaa8c938ba99d0106a9536d8da8fc3611a8f48ae1a8aceb64a888922ba831e22ca7eb8b52a7de7870a77550a7a7697e48a7420870a6ea9da8a64e8b36a5ef21d7a5dd0329a59a5c9ea4ef5610a4e7f955a48e9f99a42a80b8a4234630a4072725a404d723a3bebdf8a3ac4ce7a304b735a240ba31a1f4e361a1232981a0c6aa12a08341eba039bc45a022680c9f57d0349ef0436e9e626cf09e60f45a9deb9d439de491ff9dd97e959cee05e0
  | 7, 9 => 0xc58557c3c5825014c563420fc52293c1c4cca2acc3753fb4c3101f35c2d474bfc2157f87c18ac36bc182a07dc11b76cfc088584ac060a091c02871dec026c9e4c00c52d3bff74d00bfb0bb14bf75efa6bebd2cbbbe871248be769f18be620e8cbd15572dbc9c95ffbc1d1430bc00f525bbc46b4fbb67b744bb5f66ffbb389c78bae78f97bab4727aba84354eba11faf3b9daa94fb9653685b95ca379b8db3bf4b8b93da7b8a0b45ab7f96484b7f0e2c8b7eab95db7794bf6b772dcf2b749d50ab72db5ffb71d7a82b6e02c80b6270e0bb5e0fc76b57d0e0db523cd87b40748eeb3eb29e3b1914e94b1838f47b158ad0fb14a7c74b13c8e04b1107f00b0bd8805
  | 7, 10 => 0xdb9c4d56db2c04c2dae1e332dabcacbbdab6ff36da7c779cd982c8fbd8a4034ad830d4bfd82f9641d7fdd228d71460e3d6dad02ad6a4388cd6363344d5f72ec6d5a65f81d51a3e9fd43a869fd42490f3d41e6794d35f5289d358ca24d2c7c583d2b37aa2d278f308d271ba71d2598addd24ac501d175aa0ed111535ad05c4bd1cff609b7cf1a6defcedaf033ce54a77fcdef810bcde6a237cdc8ba32cd8ac59ccd52d7cdcd1a8d36cc3c097fcb78c448cb5da1a9cad7f953ca94fea2ca58f0c3c9d81675c9ad816cc98e47ffc972257ac90dcec6c8c510c0c87c4895c82a4e78c7abb727c76b3ee8c708d5a6c6ecb69bc6ddbaddc66eb0c5c66da089c66c1ee5
  | 7, 11 => 0xed5a8c58ed36436aece24713ece046c1ecdb2a90ecc97b8eec663512ec61777fec4ae460ec01c0ebebf3dd49eb7c0bb4eb5f51f7eb406b8feace13c6eac36ef1eab44034eaac3b0bea982129ea57a2c0ea3d5493ea15debbe9a376e3e9877a69e9430aa7e92497e1e8f3ed30e85619d1e78c552be7311744e72b167be6fe5703e6f82e66e680a6d9e6527f1ce604fcffe5f2c308e5d6a3fde50d18f3e382daabe3412cc1e2fd486de2a22ed1e27e82b9e2760958e183f5d5e173acfee069de67e0501feae0404e8fe010dfbadefad26fdee0cbf0de53bb01ddb2f137dd93ff54dd91b2b0dd44ebefdd3b2710dcf66048dce9ce0ddc95c869dc742200dc06615a
  | 7, 12 => 0xffb3f673ff123350ff0a3806fee73185fe83ae67fe7afba7fe6ba077fdf4a2a0fdbd35ccfd76da79fcf71076fcd4c3e5fcbe9363fc4e4806fc327fb3fc0ab35bfbeafeb8fb32252bfae9475ffae4e9d8fab21684fa7850b9fa4e329afa359d84f92dd199f911b28ef8ec2452f80adb2cf8037aa5f7601a9af61649e1f5fa2ad6f5a51193f5669d9df46969daf3caa704f341db47f2c5148df2628577f1dccc71f0ef3257f074c606f071128bf05ab396efb3e998ef7f27d4ef2e9b0feeca28f2ee9658e8ee18b783ee12c54dedfb11d3edf6a642edacebaced6973f8
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e92497e1e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa7eb8b52a4234630a0e1879595c9546a9437159c8ff96af68f8b65ae8302b3d677cbd18269904ec969742fbe62a89ff75d017f515a785beb4e31041e4df67c8446d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000fcfcf0f088880000ff00ff0088000000ffff0000ffff0000ff00ff0088008800ffff000088880000ff00ff00ff00ff00fcfcf0f000000000
  | 0, 1 => 0xcccc0000cccc0000ffccff0088000000ffff0000aa000000ffccff00cccc0000f0f0f0f0f0f0f0f0ff00ff00aa00aa00fcfcf0f0cccc0000fcfcf0f0fcfcf0f0
  | 0, 2 => 0xff00ff00aa000000ccccccccccccccccf0f0f0f000000000cccc000088880000ffccffcc00000000ffff0000ff000000ff00ff0000000000cccccccc88888888
  | 0, 3 => 0xfcfc0000fcfc00008888888888888888aaaaaaaaaaaaaaaa0000fffffffffffff0f0f0f080808080cccccccc0000000000ff00ff55ffffffffff000088000000
  | 0, 4 => 0xf0f0f0f0a0a00000cccccccc88880000fcfcfcfc00000000f8f8f0f088880000a8a8a0a088880000aa00aa00aa00aa0003030f0f3333fffffffff0f000000000
  | 0, 5 => 0xff000000aa000000ffffffff00000000ffffff0000000000ff000000ff000000cccccc8888888888ffffffff88880000ffff0000cccc0000ffffaaaaaaaaaaaa
  | 0, 6 => 0xff00ff00cc00cc00ff00ff00cc0000003333333333333333fff0f0f0fff0f0f0aa000000aa000000ffff0000aaaa0000ff00f000ff00f000fcfc0000cccc0000
  | 0, 7 => 0xf0f0f0f0f0f0f0f00ff00ff00ff00fffafaf0f0aaaa00000000ffff55ffffffff00f000ff000000fcfcfcfcccccccccfcfcf0f0f8f8f0f0aaaa0000aaaa0000
  | 0, 8 => 0x5555555555555555faf0f0f0aa000000fafafafaaaaaaaaacccc0000880000008888000088880000cccccccc88008800ffccffccccccccccffffffffaa00aa00
  | 0, 9 => 0xff00ff00ff000000cccc888888888888fff0f0f0ff000000ffffffffaaaaaaaa00ff00ffffffffffffffffff88888888fff0f000ff000000f0f0f0f0a000a000
  | 0, 10 => 0xf0f0f0f0f0a0f0a000000000fffffffffffff0f0fffff0f00f0f0f0faaaaaaaaf0f00000f0f000000000ffff0000fffffffcf0f000000000fcfcf0f088888080
  | 0, 11 => 0x3333ffff7777ffff0f0f0f0fffffffffcccccccccc00cc00cccccccccccc000088cc88cc88cc88cc0000ffff5555ffffccccc0c0ccccc0c0ccccffffccccffff
  | 0, 12 => 0xcccc3333cccc3333cccccccccccc888800ff00ff00aa00aac3c3c3c3c3c3c3c3fffcf0f0fffcf0f0ffffffffff00ff00f0f0f0f0a0a0a0a000ffffff00ffffff
  | 0, 13 => 0xf0f0f000f0f0f000ff00ff00ff55ff55fc00f000cc000000f0f0f0f0ffffffffffcccccccccccccc00ff00ff55ff55fff0f0f0f0f000f000fffcfffc00000000
  | 0, 14 => 0xff0000ffff0000ff0000ffff0000aaaa88cc88cc888888880000ffff7777ffff03030f0f03030f0fffff0000fafa00003333333377777777ffff0000cc000000
  | 0, 15 => 0x8888ffff8888ffffffaaff00aaaa0000ffffff00ffaaff00ff00ff00ee00ee00ff00ff00aa00a000f0f0f0f0f0f00000aaaaaaaaaaaa0000fff00000fff00000
  | 1, 0 => 0x88ff88ff88ff88ff00cc00cc00cc00ccffffcccceeeeccccff00ff00aa00ff000000ffffffff0000fcfcfcfc88888888fff0f0f0f0f0f0f0f0f0f0f0aaaaaaaa
  | 1, 1 => 0xccccc0c0c8c8c0c0ffff0000aa8800003333000077770000cc33cc33cc33cc33ff00f000fa00f000cccccc00cccccc008800880088008800ffffffffaaaa0000
  | 1, 2 => 0xf0fcf0fcf0fcf0fcfffff0f0fafaf0f0f0f00000a0a00000f0f0f0f00f0f0f0fcccccccc88cc88cccccccccc8888ccccffffff00ffffff00f0f0f0f0c0c0c0c0
  | 1, 3 => 0xff00ffff00ff00ff00fa00aa00aa00000000005555ffffff00ff00aa008800f000f000f000f000fcfcfcfcfcfcfcfcfffff00000000000ffff0000f0f00000
  | 1, 4 => 0xf0f0f0f0e0e0e0e03333ffff3333ffffffffffaaaaaaaaaaaaaaaaaaaa00aa00ccccffff8888aaaaaaaaaa00aaaaaa0000000000777777773333333322222222
  | 1, 5 => 0xffccffcc88888888a5a5a5a5a5a5a5a5ffffffffcccc0000ccccffff8888ffff00ff00ff00ffffffcccccc00cccc8800fff0f0f000000000ffffccccaaaa8888
  | 1, 6 => 0xfffff0f0ffff0000fffc0000fffc0000fff0fff000000000fcfcf0f0a8a8a0a00f0f0f0f0a0a0a0aaaaaa0a0aaaaa0a0ffff0000ffaa0000ff00ff00ff00aa00
  | 1, 7 => 0xffffffffccccccccccccc8c888888888aaaa5555aaaa5555fafafafa0000000088cc000088cc0000ffcc0000cccc0000fff0fff0faf0faf0f000f000a000a000
  | 1, 8 => 0xfcfcfcfca8a8a8a8c0c0c0c0c0c0c0c00f0f0f0f5f5f5f5fffccffccaa88aa88cc00cc00cc00cc00fffc0000cccc0000fff0f0f0faf0f0f0ffcc0000ffcc0000
  | 1, 9 => 0xfff0fff0aaa0aaa0ccccccccddddddddffff0000aaff0000ffff0000ffff5555ff00ff00fa00fa00ffffaaaa00000000f0f0f0f0f5f5f5f5ff00f000aa00a000
  | 1, 10 => 0xff00ff00a800a80088cc888888cc8888ccccccccc8c8c8c8fff0fff0fff0fff03333000033330000ffffffff88008800aaaaaaaa00000000cccccc00cc88cc00
  | 1, 11 => 0xcccc0000cc000000aaaaaaaa55555555ffffffffffff0000333300002222000088cc00cc88cc00ccfffffffff0f0f0f0fffff0f0aaaaa0a0ffff00000000ffff
  | 1, 12 => 0xffffccccffffcccc00ffff0000ffff00f0f00f0ff0f00f0fffccffccffccffccfcfcf0f0ccccc0c0ffcc0000ff000000ffffffffaa000000ffff888888888888
  | 1, 13 => 0xcccccccccc88cc880f0f0f0f00000000fafa0000aaaa00000000000055ff55ffaaaa0000aa000000f0f0f0f0f0f0a0a0ffffcccc00000000f00ff00ff00ff00f
  | 1, 14 => 0xccccc0c0cccc0000ffffff00ffffaa00ffff0000eeee0000ffffff00aaaaaa00ccccffffddddfffffff0f0f0aaa0a0a0ff00ff0000ff00ff0000ffff00ffffff
  | 1, 15 => 0xaa00aa00aa000000ffff0000a8a80000ffaaffaa00000000f0f0f0f055555555aa55aa55aa55aa55f0f0f000f0a0f00000ff00ff77ff77ffcccc8888cccc8888
  | 2, 0 => 0xf0f0f0f0c0c000008c8c8c8c88888888aaaaa0a0aaaa00005555ffff5555fffffc00f000fc00f000cccccccc333333337733773377337733ffff0000aaa00000
  | 2, 1 => 0xeeeeeeeeaaaaaaaaf0f0f00000000000ffccffcceecceecccc00cc0088008800000000fffffffffff0f0f000f0f0a000ffffaa00aa00aa00ffaaffaaaaaaaaaa
  | 2, 2 => 0xfafafafafafafafaa0a0a0a0a0a0a0a077770000777700000f0f0f0f0f0f00005500550055005500ffffffcc00000000aaaaffffaaaaffffbbbbbbbbbbbbbbbb
  | 2, 3 => 0xffccffccff88ff88f0f0f0f0fff0fff0f0f0f0f0f0f0ffffffaaffaaffaaffaaf0f0f0f00000f0f00000ffff0000cccc550000005500000000000000aaaaaaaa
  | 2, 4 => 0xff00ff00faf0faf0aa00aa0055ff55ff55ff55ff33333333000000000000000055555555aaaaafafaaaaafaf0c0c0c0c0c0c0c0cffff0000ffcc0000
  | 2, 5 => 0xffeeffeeaaaaaaaaffffaaaaffffaaaa0303030333333333aaff0000aaff0000aa88aa88aa88aa88aaffaaffaaffaaffaaaaaaaa88888888ff00ff00ffffffff
  | 2, 6 => 0xfffffffffafafafa5555000055550000ffffffffa8a8a8a80000000088888888f0fff0fff0fff0ff00f000f000f000f03333333333330000ffffffff55555555
  | 2, 7 => 0x5555444455554444fffff000fffff000afafafafaaaaaaaa00ff00ff00000000ff00ff00ff00ffffc8c8c8c8888888880000555500005555ccccccccffffffff
  | 2, 8 => 0xff00ff0fff00ff0fffccccccffccccccccccccffccccccff3333333333003300ff00fa00ff00fa008888aaaa8888aaaaffffffffaaaaffff3333303033333030
  | 2, 9 => 0xffffffffff000000aaff00ffaaff00ffaaaa8888aaaa8888fffcfffccccccccc0000ffff0000000000000000aa00aa00ffffffff55550000ffccff00ffccff00
  | 2, 10 => 0x8888cccc8888ccccccccffffccccccccffffffff0000ffff5555555555005500f0f0f0f000f000f0aa00ff00aa00ff007777777777777777ffffff00ffff0000
  | 2, 11 => 0xeeeeeeeeeeeeeeeebbbbbbbbaaaaaaaa88aa88aa88aa88aabbbb0000bbbb0000ddccddccddccddccff00aa00aa00aa00aaaaaaaaffffffffa8a8a8a8a8a8a8a8
  | 2, 12 => 0x33003300330033ffffccccffff8888ffffffff00ff00ffababababababababffff0000fffffffffcfcfcfcf8f8f8f8ccccffccccccffccffffffffeeeeeeee
  | 2, 13 => 0xfa00fa00aa00aa00ffffffffffffaaaa0033003333333333fffffff000000000f0f0f0f0f0fff0fff8f8f8f88888888800aa00aa00aa00aa0055005500550055
  | 2, 14 => 0xffffffffaaffaaffff00000000000000aaffaaffaaaaaaaa050505055555555500000f0fffffffff5544554455445544aabbaabbaabbaabbffffff00ff00ff00
  | 2, 15 => 0xff88ff8888888888fff0fff0ff00ff00f5f5f5f555555555f0f0f0f0f3f3f3f35555550055555500aaa0aaa0aaa0aaa0fffffafaaaaaaaaaaa00aa00aaaaaaaa
  | 3, 0 => 0xff00ff000000ff000000fff0f0f0f0fffff0f00303030303030303ffffffff550055007700770077007700cccceeeecccceeeeccccccccccffccff
  | 3, 1 => 0xaaffaaaaaaffaaaaaaffffffaaffffffccffccffccffccffbabababababababaaafaaafaaafaaafafefefefefefefefe44444444444444440f0f0f000f0f0f00
  | 3, 2 => 0xff00ffffff00ffff0000ff000000ff00ffffffff000000ff000000000f0f0f0f00ff00ff00ff0000ffffffffcc00cc00ccccfcfcccccfcfcbbaabbaabbaabbaa
  | 3, 3 => 0xffffccccccccccccffaa0000aaaa000088888888aaaaaaaaaaaaeeeeaaaaeeeeff00ff00ff00cc00aa88aa8888888888ffffffaa00000000ffff000055550000
  | 3, 4 => 0x55005555555555ffff0000fff00000a0a0a0a0aaaaaaaaaaaaffaaaaaaffaaaaaaaaaaaaaaffffff00ff00f000f000ccfcccfcccfcccfcbbbbaaaabbbbaaaa
  | 3, 5 => 0xaaafaaafaaafaaafffffffff44444444ffaaaaaaaaaaaaaa0000cccc0000ccccffffffffffaaffaaff00ff00ff00f000555555554444444400000000aaaa0000
  | 3, 6 => 0xffff0000ffff00ff000f000f000f000f3333222233332222bb00bb00bb00bb0000000f0f00000f0fffffffffaaaa8888ffffeeeeaaaaaaaa0f0f0f0f0c0c0c0c
  | 3, 7 => 0x555550505555505000000000fffff0f0ffffffff00000f0faaaaffffaaaaaaaaaaaaaaffaaaaaaffcfcf0f0fcfcf0f0faaaa00aaaaaa00aaaa00a000aa00a000
  | 3, 8 => 0xffff0000ffff3333fcfcccccfcfcccccfffffcfc00000000ccccccccccccffffffccffccff00ff00000000000000ffff00000000ffffff00aa00ffffaa00ffff
  | 3, 9 => 0xff00ff00ff33ff3300000000cccccccccccc00cccccc00ccdcdcdcdcdcdcdcdc00000000f0f0f0f0aaaaaaaaaaffaaffaaeeaaeeaaeeaaeeffeeffeeffeeffee
  | 3, 10 => 0xffffffffaaaaaa0000ff0fff00ff0fff0000ffff0000ff00ff00ff005500550000000000ffff0000000f0f0f000f0f0fffff00ffffff00ff00ff000000ff0000
  | 3, 11 => 0xff00ff33ff33ff55ff000055ff0000f0f0fffff0f0ffff0000f0f00000f0f05500ff005500ff00aaaa0000aaaaaaaaff00fc00ff00fc00aaaaaaaabbbbbbbb
  | 3, 12 => 0xff00f000ff00f0a8a8a8a888888888f0f0f0f0fafafafa33333300333333005454545454545454fcfcfcfcf0f0f0f0ffffffffaaaaa0a0aaaa000088880000
  | 3, 13 => 0xffffffffaa88aa88f3f3f3f3333333330000555555555555ffffffffaaa0aaa0cccc0000cccccccccccccfcfcccccfcfffff0000fcfc0000aa00aa0088008800
  | 3, 14 => 0x5550555055505550fff0ff00fff0ff000000000055005500aaa0aaa0aa00aa000f0f0f0f0f000f00fffff0f0f0f0f0f0fc00fc00cc00cc00ccccddddccccdddd
  | 3, 15 => 0xfffafffaaaaaaaaaaa00aaaaaa00aaaa0000333300003333fefefefeaaaaaaaaff00ff00fc00fc00f0f0f0f0fcfcfcfc0000ffff3333ffff00ff00ff00cc00cc
  | 4, 0 => 0x33333333aaaabbbbaaaabbbbfff0ff0000000000aaa0a0a0aaa0a0a0f0f0f0fff0f0f0ff0000aaaa0000aaaafcccfcccfcccfcccfffffafa00000000
  | 4, 1 => 0xfaf0faf0faf0faf0ffffaaaaffff0000faaafaaafaaafaaa00000000555500005555555555550000aaaafafaaaaafafa0505050505050505fffcfffcfffcfffc
  | 4, 2 => 0xffaa0000ffaa0000fffffffff0f00000ffff8888ffff8888ff88ff88ff88ff885555555500000000ffffc0c0ffffc0c03300330033003300fffffafafffffafa
  | 4, 3 => 0x5050505050505050fafaaaaafafaaaaaffffffffc0c0c0c0ffffa0a0ffffa0a0f8f8f8f8f8f8f8f80f000f000f000f00ffffffffffffff00ffffaa00ffffaa00
  | 4, 4 => 0x30303030303030300f0f00000f0f0000fafa0000fafa0000fafaf0f0fafaf0f0fffafffafffafffaffaaaaaaffaaaaaaffffffaaffffffaaffffffffa0a0a0a0
  | 4, 5 => 0xfcf0fcf0fcf0fcf0ffffcc00ffffcc00ffffffffffffccccfff0fff0f0f0f0f0ffa0ffa0ffa0ffa0ffaaffaaff00ff00fffffffff000f000ffaaff00ffaaff00
  | 4, 6 => 0xa0a0a0a0a0a0a0afffffff0fffffff0fffffffffcfcfcfcfa00fa00fa00fa00ff00cc00ff00cc00fafafafaf0f0f0f0ffffccccffff0000fffffffffff0fff0
  | 4, 7 => 0xff00aa00ff00aa00fc00fc00fc00fc00ffffffccffffffccffc0ffc0ffc0ffc0ffffffffffccffccfffffcfcfffffcfcffffeeeeffffeeeefffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x340e02cc0d0300b301c0a024c0701408301c01018c0401400301003000c02004003
  | 4, 0, 0 => 0x8010541a401c010900f401c0102423401c0102422401c0107421401c0502c1640800107c1e4004090741c40080106c1a401c0b0581940600105416401c1702c16401c01054144008130040b40481102c10401c0502c0f4
  | 4, 0, 1 => 0xb8320040640b8310c01d40341102c0f40b42f02c1640100306c1a405c0b0581c401c010901640b8020040840b42c02c2b401c1705416401c1702c2640a8040040040a4010001d40a00700409401c0109c264010030940b4
  | 4, 0, 2 => 0x1c170583f40080302c1a40341102c16401c090743e401c010e83d40440b0583c401c3b0e81d4010030541a40b80200439401c01024384010370001d40a807004084010360001d401c1702c3540b43405833401c0a0540f4
  | 4, 0, 3 => 0x1c010244540341102c4440b80401408401c010004340b8040040640b42c02c104034110541640b83107c1e401c1709c16401c0102443401011054424034410440b401c360201d40601102c164100040300b40b80400c084
  | 4, 0, 4 => 0xb804028094034110583f40b44d0581d4080010c01d401c01054264130070040940b8320040940340b0584b403411120164128040040040341102c3540b4490581d40101112042401c0102447401c0111816401c0c02c224
  | 4, 0, 5 => 0x341102c424010510041e4008010940b401c1702c0f40b8040045040b83b0c01d401c010241d401c010241e401c4f02c10401c4f02c4e4
  | 5, 0, 0 => 0x2e0c80115c165000040281505856500007004150583850002e0a40102c1050002e0100302c16501007104010541d60002e1540a14c1650002e01c0102c2650002e0100b0403e50002e01001058545000200c4530581d50002e010010001e5000070043a0543850002e0100b1383e50002e0101702c0f50002e0040b098525
  | 5, 0, 1 => 0x4f02c160741c5000620101102c1050002e0100a1841650002e0340102c0f50002d02c160746050002e0c80102c5f500007004160e05e500004044151741d50000713c0b1701d5000070043d054165000200045303c1d50000402c5b0f85650002e0280b0585a50002e028160fc5250002e0100a02c5950002e0c80102c585
  | 5, 0, 2 => 0x2e010011b01050002d0100102c105000070d80b0581d5010071ac010541d60002e010610586a50002d0b00b0583850002e0100a0d43f50002e0c8011a4165000041a00102c1e50000001c1702c1640002e0040b19c1d50002e0100a02c6650002e0100b0406550002e010011901d50002e0c80a02c1650002e010630041e5
  | 5, 0, 3 => 0x2e0100110c7350002e1c801184165000040040b1c4565000700440b0581d5000320040b0d45650002d0b06f0581d5000040040810c5650002e0100502c0f50000713c0b0582250002e1540107c1e5000121041102c1d50002e0c80b0586a50002e0c86e02c1650b804004091b41d60002e0c8010503f5000400101102c165
  | 5, 0, 4 => 0x290042502c1d50002e0100a1a4165000070440b03c2250002e0100b1c43e50002e0c80b0d43e50002e0104100c0b50002e0101702c1650002e0100b1d43e50002e010010541450002e0100306c1650002e0100810c3e50002e0040b0587450002e0080102c355000070041503c4350002e0100a02c5850002e0100a15c165
  | 5, 0, 5 => 0x70047a058795000201e0010581d50002801c4f02c1650002e010010983f50002e1540114c1050002e0040b03c5a50002e0c83102c165000120440b1741d50002e010010545b50004a010010683f50000713c0b0743550000a02c161485650002e1dc0b0581d50002e0280b0587650002e0100b0581950002e0040b0583c5
  | 5, 0, 6 => 0x2e0c80102c4e50000d0041102c165000320040b0505650002e1c80a02c1650002e0107c02c1050002e0c80102c0f500040010410440b50002e0040b0405a50002e004100fc525000040280b0d4565000070300102c1d500004004150405650002e004080785250002e0340102c16500012044150581d50002e0107b02c165
  | 5, 0, 7 => 0x7004450540f50b8072040103c1d60002e010030541650002e0100102422500004004800585650002e010150403e50002e010010742150002e0040b03c7f50004a0100302c1a50002e0103702c1050002e0100502c1650002e0080102c1450002e0c80102c105000071f80102c1650002e1f42f02c1650002e01001184105
  | 5, 0, 8 => 0x2e010010242350002904c0102c1d50002e0040b0505250002e008010583f50002e0c88b02c1650002e0c80102c8a50b8040041f02c8960008801c0102c0f500007004150584350002e0100b21c86500032004160fc5650002e2140102c1450002e0108402c1650000102c160748350002e0c80b0503e50002e010012080b5
  | 5, 0, 9 => 0x40010110541650b8040042c0204360002e0c8160fc3e50002e0600102c1650002e01c010241d50002e0c80102c8f50002e0100a02c0f50002e01c0102c1450002e0100115c1050002e2380102c1650002e004090745250002e0100102c8d50002e0c80a054165000120440b0582250002e010010900f50002e0100b2301d5
  | 5, 0, 10 => 0x2e0100109c2650002e0100b24c3e50002e0040b2485250002e0040b0407650002e010011a41050002e0040b0585a50002e0c8010e80b5000070041503c4750002e0100b03c6a5000040040b0985650000713c160743f50002e0100a02c1050002e2442c02c10500001054160e01c500029004900681d50002e0040b16c525
  | 5, 0, 11 => 0x2e0c8011843550002e0100b0983e500098004150583850002e010970783e50002e258012541650002e0c41f0581d500004004940581d500004028160fc5650002e0c80102c1650004a0100b0683e50002e01001054425000070047a03c1d50002e0100b0406a50002e0106e02c1050000102c101485650002e0080302c165
  | 5, 0, 12 => 0x2e1c80102c1050002e0c8010200f50002e02c100f85250002e0c8011e81650002e010170541650000401c010241d50002e0109c02c1650002e1e09b03c1d50002e0c80102c715000040dc2502c1d50002e0101702c26500020010012681e50002e01001184715000120440b074355000990040b0583850002e0100a02c8a5
  | 5, 0, 13 => 0x2e028610585250008801c0102c165000020040b058565000a50b42c02c165000120440b058a450002e0100102ca350002d0b00b058a25000040040b068a150002e0c80102ca050000402c160749f50000700415058795000200109e02c1650002e00c0b058525000070040902c1d50000d0440b0581d5000070040b0589d5
  | 5, 0, 14 => 0x3202c160f85650002e0c8010540f50000702c16074ab50002e0100a02caa5010072a4010581d600007004150e03550002e2a00102c0f50002e010010901650000713c0b0583850002e0100302c3550002e034010541650002e0c80129c1650002e0c4531641d50002e0100a0e80b500007134010581d50002e0c80102ca65
  | 5, 0, 15 => 0x2e010af0040b50002e01001058ae50002e0100a02c7150002e0c80a02c3550002e0c8010541050002e0100a1843550002e0080b0583e500029004150681d50002e0080102c1a5000400440b0585250002e0c801240165000ad010010001d50001202c160744b50002e0103102c1050002e0100102cac50002e0100a02c165
  | 5, 1, 0 => 0x2e0100a02ca050002e010012081550002e0b06f03c1d5000400101102c3550002e2c40a02c1650002e0340102c4450002e0c8410040b50004c01c010540f5000070440b0583350002e0c8340041650002e0100a0200f50002e0100a1e81650002e0100b0586a50002e010010503f50002e0c8011841450002e0c8b002c165
  | 5, 1, 1 => 0x2e0100a29c1650002e05c0b0585250002e0100a02ca65000320046c058565000b701c010e81d50002e2d80102c1e500007004270583850002e0100116c3f500007004300541d501cb50040b0583860002e010012d00f50002e0c801058b350002000453058b2500020010010e81d50002e0040b1085250002e0280b160525
  | 5, 1, 2 => 0x2e0100107873500032004bc02c1650002e0100b2ec3e50000705c0b0583850002e0100a2401650b8042d49b0582260b8042e8010541d60002e0100a0540f50002e01c1702c165000040dc900681d500004004100fc5650002e0c8010201650002d0b00b058475000040040807856500012044160743f50002e010b92e0165
  | 5, 1, 3 => 0x2e0c80a02c1450002e010340281650002e0c8c10041650002e004150585a50002e0c8010e81550002e010080783e50b804300010541e60002e0b06f2281d5000070041503c1d5000bf0c80102c1a5000070041503c1e50004001011120165000200100102cbe50002e0101702c3550002e0100a0541050002e0040b058bd5
  | 5, 1, 4 => 0x2e010010243850002e0c8010541650000404c1530c1d50002e0c80102c2650002e0c801058c550002e010030583f5000000341102c1640002e010c402cc350002a0b8040040850002e0a4010201d50002e010100fc3e50002e010410280b50002e0c80102c5d5000070040f0745e50002e3080102c1d5000400100b0584b5
  | 5, 1, 5 => 0x4004090745650002e0c8013241650002e0c80a0583f50002e010c802c1650002e0100131cc650002e0103b0e81d5000040040b0505650002d0b00b03c1d5000040286c0585650002e0340102c3550000401c1702c1650002e0c8010585e50002e01001120425000070040903c1d50002e004610405250002e0100a058b35
  | 5, 1, 6 => 0xbf0100a02c1a50008801c0102c2650002e010011e81050002e010012d016500040010110583f5000040040b16c5650002e3300a02c1650002e2100b0585250002e2444d0581d50002e0c80102c5c5000120440b0583850002e0c8cb02c16500007004090541d50002e0100a0201650002e010cb184165000ca0100a02c165
  | 5, 1, 7 => 0x2e0280b03c5250004c0b42c02c1650002e03401120165000040dc150681d50002e0100a02c5d50002e2c40102c1050002e0c80102cce50002e010090743e50002e3340b0583e50002e010c10281650002e010010e83d500032004610585650002e0100a0e8155000ad01c010201d50008801c010541650002e0100b0503e5
  | 5, 1, 8 => 0x2e0c8610583e50003200461058d150b8072e80102c1d60002e0c45303c1d50002e0280b0405250002e0c80102cd050002e0100a0585e50002e0100129c1050002e01c0a02c0f50002e0100b16c3e50002e010011083f5000070040003c1d50002e0100a0541650002e010cf26c1650002e0100a058c550002d0b00b2281d5
  | 5, 1, 9 => 0x2e010b002c1050002e01001184d550002e0c8d426c1650002e0100a02c5c50002e0c80102cd350000400c0b0585650000d0440b0582250b8073000102c1e60002e01001240105000880040b0581c50002e0c8010e41650000402c100f85650002e0100a324165000d2010010541650002e010170583f50002e010150586a5
  | 5, 1, 10 => 0x2e034010583f50002e3640114c165000320280b0585650002e0100a02cce50002d0b00b0581d50002d0b00b0581e5000d80040b0581d500004028610585650002e010d702c1650002e0100106c1050002e0103400410500007004090581d50002e0040b0d45a50b8040042c0201e60002e0c80102cd550002e0100b3583e5
  | 5, 1, 11 => 0x2e0c80102cdc5000320280b058d150002e0c8010403f50002e010370201d50002e0100b36c3e50002e0040b28c5250002e010360201d5000040046c040565000070047a1701d5000da0c8010541650000700415074a650002e0c80103c3f500007054160e03e50002e01001040b350002e0c80102c3550002e0100302c1a5
  | 5, 1, 12 => 0xb8043880102c1e6000e101c0102c165000040040b108565000bf010010001d50002e0040b2b05250002e0280b0585250002e0480a02c1650002e3300102c1050002e0c801268c650002e0100a02cd350002e3800102c0f5000400101102c425000120440b37c1d5000040040b058de5000dd01c0a02c1650000713c0b058795
  | 5, 1, 13 => 0x2e0100a02c35500020004530583850002e004e50581d50002e01001054105000010540f0741c50002e01001040c550002e02c161a85250002e0040b0505a50002e010010544e50002e008e40040b50000405c0b0585650002e010010244350002e0100138c1d50002e0100a02cd5500004144010581d50008801c0102c355
  | 5, 1, 14 => 0x2e0100b0d46a50002e010013241050002e0100a0403f50000713c0b0584750002e02c16074e65000400341102c165000200c80102c1650002d0d02c0581d500004044691741d50002e0c80102c145000da0100a0541650002e010010405e50002e010011841450002e0100a03c3f50002e0100b1083e50002e0101709c165
  | 5, 1, 15 => 0x2e0101516c3e50b8070d00103c1d6000320040b03c5650002e0100a268c650002e0c8013a81650004a010010940b5000990040b03c1d5000e90041503c1d50002e010e80581d50002e01001200165000980041503c1d50002e004160fc5a50000d0040b0585650002e010cb02c105000070041503c2250002e39c0a02c0f5
  | 5, 2, 0 => 0x2e0c80102cef50002e0080102c1050002e0c801058ee50002e0340b0583e500007004ed054165000040440b058ec5000320040b040565000120440b058eb50002d0100102c2b50002e0100a12016500004004610405650002e010010004350002e0080102c0f50002e0340102c4250002e008012680b50002e0c8010583f5
  | 5, 2, 1 => 0x2e010f20041650002e0101102c425000043c40b0581d5000990b00b0581d50002e0100c02c225000dd01c0102c1050002e0c80b0403e50002e01001024455000200100a02c1650001102c16074f05000dd01c0102c4e50002e010610403e50000713c0b03c1d50002e0100a02c1450002e0c8e402cc350002e0c80b03c3e5
  | 5, 2, 2 => 0x40280b03c5650002e3d02c02c1650002e010010547150002e0c8010543550002e010d426c1050002e0100a3a81650002e0c84f02c1650002e0040b0405250002e0040b3cc5a50002e0480102c1050002801c010540f50002d0b0150581d50002e0040b1385250002e0100111816500007004151701d50008801c010583f5
  | 5, 2, 3 => 0x2e0100a02cef50002e010160fc6a500007004153dc1d50002e3d82f02c1650000102c161685650002e0100a058ee50004c01c4f02c1650002e010312681e50002e3d40a02c1650004a010130040b500012044690581d501007390010541e6000040280b0405650002e0c80102cf350002e0100a0583f50002e0c80a184165
  | 5, 2, 4 => 0x2e0c80109c1650002e154010c01d50002e0080102c1650002e02c5b0f8525000200041f0581d50002e0c8013e8165000320040b058565000070041702c1650002e028150585250002e0341102c1650002e0c8011bc1650002e0100b058f950002e0c80102cf850003201c01054165000da010010541050002e01001024475
  | 5, 2, 5 => 0x70ec0b0581d50000713c0b0581d50000713c0b0581e50002e0c81702c1650002e0c8010541450b8010b01f02c1e60002e0c80b0583e50002e010013f0165000ca004150583850002e0100a0543550004a0100106c1a5000120440b0584750002d0b00b0582250002a01c0102c0f50002e02c160f85a50002e0100b058fb5
  | 5, 2, 6 => 0x200100102c1050002e0100a02cf850002e0040b1c45250000401c0a0541650000713c7a0581d50002e4000102c1650000713c0b058ff5000620c81102c1650008801c0109c1650002e01c010204350002e3f80102c165000040341102c16500020004531641d5000323f40102c1650000404c010541e50002e0040810c525
  | 5, 2, 7 => 0x8801c1702c1650002e010013a81050002e0100b4043e50002e0c8011b01650002d0c80102c1650b8040042526c1e6000120440b03c1d50002e0c8011840f50002d0b00b0743550008801c0b0583e5000070043d02c1650002e010310e81d50002e010e400c0b50002e0c80b058655000040280b0585650002e0100a1bc165
  | 5, 2, 8 => 0x2e0a40a02c1650004a010010541a50002e0080106c1650004c0b8040040950000001c010241d4000290dc0b0681d500007004150590450b8040040840c436000040040b4081d50b8042a40103c1d60002e010010403f50002e0c8011841050002e010011383f50000402c161a8565000070047a0583850002e0100a02c425
  | 5, 2, 9 => 0x70050703c1d50002e0280b0d45250002e2dc010c01d50002e004150405250002e0100302c0f50002e0c8010e41450002e010032680b50002e0109e02c1650002a01c0102c1650000705c0b0581d50002e010014183f50002e0100105426500007004150583350002e01001040ee500007004150590550002e3d40102c105
  | 5, 2, 10 => 0x2e0c80a02c0f50002e0104f02c1050002e0100a1b01650002d0100a02c1650002e0100a1840f50002d0b00b058335001090101102c165010010442502c1e60002e0105b0fc3e50002e0340a02c1650002e0100302c1050002e01001418ee5000070041503c3850b8043000102c8960004c0481102c165000124201102c165
  | 5, 2, 11 => 0xe10101102c1650002e0c80102c59500032004150585650002e004610585a5000400101102c0f50004a0080102c1a5000070d80b03c1d50002e0c80a02c1050002e0110d02d0c50002e0100a1841050002e2442f02c1650002e010010241d50002e3340102c1650002e010010241e50002c02c160750b50002e0100a428165
  | 5, 2, 12 => 0x2e0c83702c165000040040b0405650004a0b8040040850002e010011bc1050002d0b0160743f50000401c01054105000040040b138565000120440b0581d5000120440b0581e50002e244340583350002e0c8011841650000401c010544e50002e00801054165000070540f0743e50002d0b10e0581d50002e0c87c02c165
  | 5, 2, 13 => 0x70ec150581d50000713c150581d50004a0040b068525000d20101102c1650002e0c8150583e50002e010011c43f50002e0c8010d43f50003200415058d150002e0c80102c665
  | 6, 0, 0 => 0x2e01c0103c1d0fd8000b80102c164405260002e010010581d4518000b804004150591360002e0a00102c16149800448040040b0581d60002e00415059111498000b80d0040b0581d60002e010410040b0e18000b80404c0102c1e60002e0100102d1034d8000b80402d0f0583e60002e0100102c5811d8000b8040d00105838600004004900581d1598003680105416074526
  | 6, 0, 1 => 0x2e01081004160758000b8040d80b03c1d60100704c0102c16075c000b8040040b059196000040040b0d4564618000002e0100b0403e50002e010011b0160758000b4040040b0581d60002e010011b0160798000b80402c1d2983e60002d0100102c160798000b80445c164583e60002e010011840f0758000b8040280b0585260002e0100102c164558000b80400448058226
  | 6, 0, 2 => 0x2e010014741607580000007004150583850004c0b8040280b03d800010410040b0745660002e0100a02c1611d8000b8910b00b0584760002e010070280b0598000b91c02c16088526000040d0010581d1598000b8040dc0b03c1d60002e0051b0581d1498000b8040dc9a02c1d6000000b80400c0b0594000b80102c160751a60002e0c80102c0f0758000b8040282c02c166
  | 6, 0, 3 => 0x2e010011a41611d8000b8320040b0401d60002e258320040b0598000b8043901530c1d60002e0c80102c950598000100147816074566000ad01c0102c16075800010011b0160e0566000da010010541d0d58000b801268c60745260002e0101503c1d0f98000b80102c162905260002e01001184100758000b8040c4530581d60002e0480102c162918000b8040049a02c106
  | 6, 0, 4 => 0x2e0100102c0f48d8000b8040040b059226000200100102c160898000002e0100a1841650002e010010783f4858000b829004900581d60004c0b8040280b0418000040b058471485660004a0100102c161598000b8040045c0743f60002e0a0040040b0d58000b9200040b0581d60004c0b85500453059800080040040b058b260002e0111f0040b0418000b804240160743e6
  | 6, 0, 5 => 0x400b80102c161498000b8040d0160743e60002e2d80102c160758001302e0107c02c166000044a00b0581d49d8000b80102c164105260002e010320040b0518001302e0040b0585a60004c0b8010583f1498000b804005260541660004c0b8040040b1658000b8040040b054106000040040b059251598000002e0c80a02c1650002e0100102c1e4918001300400415058566
  | 6, 0, 6 => 0x2e4b8040280b0598000b804004150752d60002e0100b0592c0f98000100102c164ac56600004004080581d1598000100b0592a0f85660002e0040b058331498001302e010011841660002e1e00102c0f0758000b8040ec150581d60002e0100b058870f98000b8040040b0412360002e01c0102c164118000b80413c150581d60002e010e40040b4a58000b8041040b0743e6
  | 6, 0, 7 => 0x4c01001054163458000b8070040b0583360004c0b8040040b1998001302e0103702c1660002e02c1611c3e1498001282e0100b0583e6001300100102c161598000b8044bc0102c1660002e010010e8150e18000b8040040a02c166000040040b03c221598000100102c470d45660004a0b8040040b069800000400101102c1650004c0b8320040b0598000b804004162c83f6
  | 6, 0, 8 => 0x2e2442c02c0f0758000b8040044502c0f60002e010010581d1cd8001002e0100102c356001350b8040040b0598000b80102c0f0e0526000041b0160743e1598000100102c161593460002e011330581d4c98000b80402c164943e60004c0b804054160f98000100102c16444566000200040b0581d1498001302e010010d43f60002e0100102c1d4c58000b804004160883f6
  | 6, 0, 9 => 0x2e1540114c160798004dc2e0100102c106000040040b1741d1598000b8070040b03c3860b8043000105416075c000b80400416088ee60002e0c91c0040b05980001c010541603c1d60002e0100102c161a9800010010e815074566000880b8320040b0598000b804004164d83f60002e01001054160e1800188041041102c1d60002e01032004160fd8000b8040280b03c1d6
  | 6, 0, 10 => 0x1300b80402c160f98000b8040280b0401d60002e0100b03c220f98000b8551e0010581d60002e0100b11c350f98000b80102c160e1396000000b8040040b1094000b804004160e05e60002e0c80102c160fd8000b80402c164ac3e60002e010011a40f0758000b8040040b4e01e6000dd01c010581d0fd8000b804020160743e60002e0104f02c5c0758000b8040043d054166
  | 6, 0, 11 => 0x2e0100b059110f98000b8010581d0fc5260002e00415058221498000b8010581e0fc5260002e0100b058224f18000b812004160743f600004004150581d15980001001054160785660002e0100102c16285800080040040b0743560002e0113b02c160758000b804004150593a60002e39c320040b0598000b8040041d34c3f60000102c0f074521598000b804004153e01d6
  | 6, 0, 12 => 0x2e4f80102c160e18000b8040c40b0584760b8040042c0200f075c000b8041040b30c1d60002e010012680b4a5800010010581d1785660002e380040040b0598002fc0402c1a0743e60004c0b8040040b1618001302e0100115c166000000b80405c0b0594000b80102c1644c526000070040b03c1d1598000b8041f00b0581d60002e010010593d0fd8000b80102c160745a6
  | 6, 0, 13 => 0x2e0114302c160758000b8320040b058c660002e0c80102c160758000b804004164f4ee60002e0100b1741d0f98000b8320040b0581e60002e0103602c160758000b8010581d3b8526000bf0a40102c1a0758000b8040040b1614260002e01001184160798005042e0100102c1660002e0100102c1d5018000b8040e8150743e6010070041102c16079c000b8040040b0593f6
  | 6, 0, 14 => 0x2e01001054220d58000b8040040b5141d60002e01001078350fd8000b8e402cc30745260004c0b8040280b0598000b8044200a02c1660002e010010541a0798001302e2442c02c1660002e0c80102c161598001002e010011201660002e02c0f0743e1498000b80413c0b0582260002e0103702c160758000b8040dc0b0581e60002e0100102c1d511800010010583f159186
  | 6, 0, 15 => 0x2e010070040b1398000b8040042c02c1060004c0b80102c161d980001001054160741c60002e0a401054160758001302e010011a41660002e01c0b03c1d0f98000b8040040b0405260002e0100102d130d58000100102c5c0745660002e0040b444351498000b8040d09b0581d60002e010150581d0f98000b804054160783e60002e01001074350fd8000b8910b00b2281d6
  | 6, 1, 0 => 0x2e39c0103c1d0fd8000b8044700a02c1660002e0114702c160758000b8045180102c1e60004c0b80402c161a98000b8040040b059236000620101102c5d0758001302e0106e02c1660002e010070040b0418000b804004164403f6000000b80d0040b0594003740713c0b0581d60002e01001074353b98001300102c161485660002e0a004004160fd8000b8040581d1783e6
  | 6, 1, 1 => 0x400101102c1608980018804044150581d60002e0111c058220fd8000b84f02c160745260002e0101102c164958000b804004150594d60002e0100a02c160fd82e010c00040b0582270002e0c80102c163458000b8045300102c1d6000000b8320040b03d4000b80102c160e14b6000040040b058565298005242e0100102c1660002e010010540f10d8000b8045200102c436
  | 6, 1, 2 => 0x8801c0102c160758000b8040040b1601e60002e010011bc160898000002e010011841050002e010e40040b54580001007004150582260002e39c040280b0598000b9500b00b0581d60002e0100b1701d0f980053c040440b0581d60002e01001054164a98000b804004162903f60002e00415074351498000100102c162c85660002e0100102c165398000b8a50100102c166
  | 6, 1, 3 => 0x2e0100102c3834d8001302e1c80102c1660002e0100b0585b0f98001302e02c160f8526000990100102c1607580001001058470fc566000e901001054160758000b8040c40b03c1d60004c0040b058d114980001098004150581d60004c0100102c351598000100102c16088566000dd01c0102c160e18000002e0c80102c1050002e01c4f02c160758000b8040040b1601d6
  | 6, 1, 4 => 0x2e0100a02c160758000b8910b00b0581d60002e0100a02c1607982e010070d0010581d70002e2442c02c160798000b80413c0b0743560002e010d426c160e18000b804004164103f60002e0040b058381498000b8120040b0583860002d01001054160758000100102c164d8566000040c80102c161598000b8040040b0595260b8042d40102c16089c000b8040440b03c226
  | 6, 1, 5 => 0x2e01001058330fd8000100102c1d34c5660002e010011a4160798000b8040280b0585660002e01037240160758000b8070040b0583860002e0100102c165518000b80454c160743e60002e0100b058b20f98000b8f40100102c1660002e010020040b0598001002e010010583f60002e0100a02cb80598000b92e0100102c1060b80401c410040b075c000b8040280b058c66
  | 6, 1, 6 => 0x43509b0581d1598000b8040440b1741d60000102c16074521598001302e0100b0d43e60002e0100102d560758000040b0581e148566000070042c054160758000b80402c160883e6000120040b0581d15982e01cc00040b0581d70002e010011e8161e58000b8011bc160745260002e0040b0581d1d980055404004150581d60002e0040b3e01d14980001c0105416074526
  | 6, 1, 7 => 0x2e0100102d5b11d8002fc2e0c80102c1660002e010015680b05980001c010440b0583860002e0100b059360f98000100102c165651860002e01001054165618000b8040c80b0583e60002e0100c0040b07580008004004160743f60002e0a40102c160898000b80102c1655c5260002e0100b0581d1a98000b8041b80b0581d60002e0101611c3f0f98000b80400415440356
  | 6, 1, 8 => 0x401c010541d0d58000b8040280b058d16000000b8040280b03d4000b8040043a02c4760002e0100102c165798000b8040049a02d5160004c0b8040c40b0598000100713c0b0581d6000dd01c0b0581d0f98000b8d90100102c1660b8040042c02016075c0036804004150583860002e0100b0595d0f98000b8041043702c1d60002e0100102c165718000b8040040f0e03f6
  | 6, 1, 9 => 0x2e0480b0581d0f98000b80102c220d45260b80401c6b0040b075c000b80102c1a0785260002e010015880b0418000b8040040b5841d6000620101102c160898000100102c1d0d4566000040040b078351598000b855010012681e60002e0107e0040b0598000b80402c1d34c3e6001600b8320040b0598000b8042e80102c1d60002e010010555f0798000b8040046f074356
  | 6, 1, 10 => 0x2e010c00040b0798001302e0100102c0f60002e011080040b03d8005940402c160753c60002801007004150598000b8040040b0596460002e0100102c5b0f98000b9630040b03c1d6000000b8040280b0414000b8320040b0583560002e1c80102c160758000b8040040a054166000040040f0743f1598000b80b0581d0f85260002e02c160783e1498001302e0c801054166
  | 6, 1, 11 => 0x2e010011b0160898000b80402c160896860002e0100102c1e59d8000b4040040b0582260002e010011141503d8000b9660100102c1060b8073500102c160e1c000b804004150588960002e01001059130fd8000002e0040b0585a5000040040b059101598000b801059110fc5260002e0340102c160898000a0040040b058566000040046c054160758000b8043900102c1e6
  | 6, 1, 12 => 0x2e010010c00b0758000b80402c1d0d43e60002e010010541610d800188120440b0581d60002e010011e81611d8000b80402c1e0d43e60002e0040b0594d1498000112802c160885660002e010015a80b0598000111c02c160885660004c0b8040040b0418000b80102c0f10c5260000402c160f8564618000b8040049a26c1e6000e70040b03c1d1598000b80402c164a9696
  | 6, 1, 13 => 0xda010150581d0f98000b804390c30743f60002e0a40102c1d0d58005b82e0c80102c1660002e0100102c1d5b582e01c010b00b03c1d70016c0100102c160758000b8070040b03c4360002e0100f0743f0f98000b80102c164a8526000040049a3181d1598000b8040056b0581d6000040040b058a41598000002e0c80102c165000880b8040040b03d8001881102c16074526
  | 6, 1, 14 => 0xb8043880102c16075c002fc2e0100a02c1660002e0103102c160758000b8044700102c1060002e0103102c160798000b8040040802c1e60002e010cf0040b0598000b8910d02c0581d60002e0100b059100f98000b8280100b0583e6000bf0103702c1a07580401cb50040b0581d70002e0040b160471498000b804004151641d6001550040b0581d52d8000b8040056f02c166
  | 6, 1, 15 => 0x2e0c80105416075800100040040b058566000620101102c1d0d58000b4010b00b0581d60002e01001240164a58000b8040040b0597260002e0100102c165c580401c01044150581d70002e0101102c160898000b8040040b0403f6000040040b059041598000b8011b0160745260002d0040b0581d14980013004004160fc5660002e39c0b03c1d0f982e5c0070040b03c1d7
  | 6, 2, 0 => 0x10070057605416075c000b8040040b0597560002e010012680b0798000b80413c160743f6000040040b058331598000b8040dc150581d60002e0100102c165d18000b804268c60743e6001600b8040280b0598000b80402c162903e60002e0100102d2a0d58000b8e70100102c106000040040b0581d5cd800080040040b0583860002e3300102c1648d8001302e0100102c8a6
  | 6, 2, 1 => 0x220070040b0594000b8040040b161116000400b8040040b1098000b8120040b37c1d60002e010012401611d8000b804004150597a60002e0040b440351498000b9790100102c1660000402c1611c3e159800010011b0161591860002e010010540f11d8000100102c165e05660002e0100a02c160d58005dc2e0100102c1660002e01001054160418001302e0100a054166
  | 6, 2, 2 => 0x2e1540114c162c98001002e0100b0583e60002e010011e80f0758000b8040040b0597b60002e010010541648d8000b855010010e81d60002e0c8d40040b0598000b8120440b0581d6000040040b03c381598000b80402c164103e60004c0b8040583f0f98000b80102c165605260002e0c80102c1605180013004004163443f60002e010011b01d0d58000b4040040b074356
  | 6, 2, 3 => 0x16e0b8040280b0598000b8041040102c4760004c0b8040043a02d8001302e004610585260002e1540114c160898000002e0100a02c1650002e010340041611d8000b80102d5f0785260002e0100b058330f98000b80102c5803c1d60002e01001054162898000b8040057d0541660002e0100102c10159800188040440b058a460002e01001058380fd8000b8040057c0581d6
  | 6, 2, 4 => 0x620100b0581d12d8000100102c1644c5660002e0100b03c380f98000b8040040b0589d60000102c164445215982e0117e044150581d70002e004160883f1498000800402c160743e600004004160743f15980001001054160885660002e010013241648d800010010581e0fc5660002e01001054580758000b804004160e0ee60002e0040a02c161498000b804004f80743f6
  | 6, 2, 5 => 0x2e0100b0592a0898000b804004691741d6000040046c058471598000b801054160e05260002e0c80102c161698000b80102d810745260b82d0100102c16079c000b80102c162245260002e0100102d800758000b80400415058796000000b80402c161a94000b8045fc0102c1660002e010010240b0758001302e0100102c1660002e011080040b0598001282e010e40040b6
  | 6, 2, 6 => 0x1830b8040040b0598000b8040040a02c356000400b80d0040b0598001302e0100102c7160002e0040b058431498000b8040040b0598260004c0b8320040b0d58000b80402c1d16c3e60002e0c80102c1608980058c0102c160e05660002e01001054164618001302e010011843560002e0100a054160758000b8910b0150581d60002e0100118416089800010010581d3b8566
  | 6, 2, 7 => 0x2e010160783f0f98000b804134010581d60002e01001088350fd8001302e010010200f60002e010010681e0fd8000b8040d0310581d60002e010012400f0758001302e010011e8166000880b8040040b059800010e402cc3074566000040481102c160758000b8040c8011841660002e0103702c160898000b804004c60758460000402c0f0743e1598000b80700415058386
  | 6, 2, 8 => 0x4c0b8b10040b0598000b82c02c160758660002e0100b0783e2198000b80413c0b0583860002e0101102c162918000b80402c1644c3e60002e010410440b0898000b8320040b1841660002e02c164443e1498000b80102c590745260002e01c0102c1610d800004150581d1485660002e01001614160758000b8040040b3392360002e010160743f0f98000b804054160883e6
  | 6, 2, 9 => 0x1700101102c160758000b801184160745260002e0040b161421498000100102c160750b60002e01016074ee0f98005042e0040b0585260002e0100b0581d2ad8000b8043500a02c1660002e0100102d5b07582e080040040b0582270004c0b80102c581498001302e0100102ca060002e01001054380d58000b8f60100a02c166000040440b0581d61d8000b829004160743f6
  | 6, 2, 10 => 0x400415074351598000b8040040b058ec60002e010010594d0fd8000b83702c160745260004c0b8040040b2998000b8120040b058eb60000413c0b0581d1598000b804004150598960002e0100103c430fd8000b8040043a0544760002e0100102d2a16d8000b804004160758860002e010340040f0758000b855004530743560002e010010e80b0798000b80400415059296
  | 6, 2, 11 => 0x2e0040b058380718000b8040040b160226000bf0b8040040b0418000b92e004150583860002e0040b03c471498000b804004164a83f6000400b8040440b0598000b8150581d0f85260004a0b8040040b03d8001282e010012680b60002e0040b058101498000b8040058a02c1e60002e0041d0d43f1498001302e0280b05852600062010110581d0fd8001302e0100129c166
  | 6, 2, 12 => 0x2e01c0102c0f11d8000b80400461074356000040046c03c1d1598001300402c160f85660002e010e4004150798000b8040040b6303560004c0b8040041503d8000b8040440b0583360000001c010540f0754000b8043509b0597a60002e0c80102c530598000b804004150584760002e0040b0597a1498000b8320051702c1660002d01001438160758000b80402c1662c3e6
  | 6, 2, 13 => 0x2e0103702c1d0d580401ce4004150581d70002d010010581d0fd8000100102c160e0566001600b8040040b0418000b8040040b0599060002e0040b0585248d8000b8320040b0743560002e01001058471798000b80402c1663c3e60002e0100102c166398000b8040046f0583860004a0b8040040b0418001302e010012401660002e0100b6341d2198000100700415058386
  | 6, 2, 14 => 0x2e010010c0150758000b8040541d0d43e60002e0040b6441d14982e010b50040b0583870002e010015a8150598000b8040c49a0581d60004c0b8040280b0d58000b80402c0f4a83e60002e0100a02c160898000b8910b00b0582260002e0c80102c1645980001c0102c150583860002e0040b0581d3c18000b8040047a0581e60004c0b804004150418000b80102c16288526
  | 6, 2, 15 => 0xdd01c0102c161e58000b8b10040b0581d60004c0b8320040b0518001302e010340041660002e010320280b059800010011bc1607456600020010d4004160758000b80400469058226000040040b3e01d1598000b8b7010010e81d60002e0a0320040b0598000002e0c8010541650002e0100109c160e18001302e010b002c1660002e0100b0581d64d800648040440b0581d6
  | 6, 3, 0 => 0x1950100102c1607580001001054160759460b8040041f02c16089c000b804005100d43f60002e0100a02c610598000040b058221485660002e010b90280b0598001300402c163443e60002e0100102c0f4458000b8980040b0583860002e0040b1601d1498001302e010410040b60002e010414200102d8000b80102c580785260002e0100102c1d2818000b8040056f054166
  | 6, 3, 1 => 0x2e0a40102c160e18000b80a02c160745260002e0101702c160e18000b8046600102c1660002e0044502c161498000002e0100102c1050002e01011054160898001302e01001058b360002e65c0b0581d6598000b80402c160e03e60002e0040b059521498000b804004165603f60002e0040b058791498000b8040c4150581d6000000b8040040b1394000b8040040b0d5236
  | 6, 3, 2 => 0x2e011480040b0798000b8040049a0541e6000040040b0681e1598000b8011a4160745260002e0106f0581d0f98000b8041040102d9a60002e048011a4160758000b8040055f0783f60002e0100b3e01d0f980001007054160743e60002e01001054165d1800664040040b0581d60004c010011b0161598000b8070040b0587960016e0b8040040b0418000b80102c16149186
  | 6, 3, 3 => 0x2e0100a45c0b0598000b8320040b0581a60002e01001028160fd8000b804004900581e60004c328040040b0598000b80102d560745260002e02c160883e1498001302e0c8010583f60000402c160743e1598000100b0581e0f856600155004150581d1498000b8040041503c1d6000550800114c160758000100102c220d45660002e0119b02c160758000b8040041503c1e6
  | 6, 3, 4 => 0x2e0100102c166818000b8040044502c3560002e01001054100758000b99f0040b03c1d60002e0119e0040b0598000b8043100102c1660002e0040b0e0351498000100102c16674566000200100102c5907582e0042c07c0b0581d70002e0040b0599c149800188040440b0583860002e0100103c1d1798000a40102c160745660002e0100a02c530598001302e01001020166
  | 6, 3, 5 => 0x2e0100102c1668d8000100102c0f10c5660002e01c0102c380d58000b8040280b0591660002e011a202c1608980001013004150581d60002e0040b059291498001302e3300102c1660002e010b002c1607580013004004bc02c1660002e01001058890fd82e01c0107c0b0581d70002e244320040b0598000b8040280b0743560002e0100b6841d0f98000b8910b00b074356
  | 6, 3, 6 => 0x2e0100b0681e0f98000002e0100a0541650002e0100105416545800374070040b058476000040040b0594d1598000b8040040903c1d60002e010410040b0758000b8041040102c1e60002e0040b059891498002fc4c0100102c1a60002e010011a41d0d58000b8320040b0501d60002e01034004160758000b8040041b0581e60002e01034004160798000b8040040b059a46
  | 6, 3, 7 => 0x2e0100102c164b18000b9a60040b0581d6000040040b0592a1598000b80102c164443860002e01001478160758000002e0100b16c3e50002e010011b0160e18000b4040040b0583860002e4f80102c0f0758000b80102d610745260002e0100102c1621d8000040b07435148566000040046c059a51598001302e010010e81560002e01001058430fd8000b80402c220d43e6
  | 6, 3, 8 => 0x2e010d426c1611d8000b804004590743f60002e010010581d2cd8000b80102c1611c5260002e010d40040b0418000b8040c40b058b260002e0480102c1611d8001282e0100102c1660002e0a40b0581d0f98002fc040042502c1d60002e0a40102c1a0758000b8040040b059a96000040040b058566a18001302e0100102c5d60002e0100102c4734d8000b8040040b059a76
  | 6, 3, 9 => 0x2e011aa02c160758000b80402c0f10c3e60004c0b8070040b03d800010011b016074566000040046c0581e1598000b8040040b5783560002e0103102c160898000b804004152281d60002e01001024150758001302e010010541660002d010011bc160758000b804420010541660002e0100102d5c0d58000b8e40040b0785260004c0b804004163158001302e0040b03c526
  | 6, 3, 10 => 0x880b8040040b0998000b80402c164a83e60002e0100102c166bd8006b82e0100102c1660002e011ad0040b0598000b80b074350f85260002e0c8010581d0fd8000b8040041f02c1e6000200100114c160758000b80400469058a460002e0100b0594d0f98001302e0040b0405260004c0b8040041617982e010010949b0581d70002e0040b1601d6b18006ac2e0c80102c166
  | 6, 3, 11 => 0x400b8040280b0598001302e010cb02c166000040040b440351598000002e010010204350002e0040b03c1d52d8000b8040040f11c3f60002e0100a02c160698000b804004160403f6000ad0b804004080758000b8041ac0102c1d60004c0b804004c90598001302e0100a0583f60002e0100d0040b0598002202e010010541660002e0c80102c160f98000b8040dc160743f6
  | 6, 3, 12 => 0x2d0100b0581d0f98000b83102c16074526000040040b059581598001302e0100102c5c60002e0100102c0f4d9800540070040b0581d60002e010010581d6c18000b8040280b0590c60002e0c8010bc0b0598000b8040c80102c0f6000620b8320040b05980001c0113c0b0581d60002e3300102c160758000b8040040b0591160002e010010597a0fd8003680400415058476
  | 6, 3, 13 => 0x2e0100102c1d6d58000002e0c80102c3550002e0100102c166d18000b8040040003c1d60002e004530581d6cd8000b804004160fd2360002e010010e815079800374070040b03c1d60002e4f82c02c160758000b81102c16088526001b20b8040040b0598000b8910100a02c1660002e2442c02c160cd8000b8041b0160743e6000000b42c02c160754000b9b10100102c166
  | 6, 3, 14 => 0x2e0c80102d5f0598000b8040c40b059b860004c0c80102c161598000b80102c0f0745260004c0b8040040b3398000b80102c0f0785260002e0049a02c1e1498000b8120040b03c1d60002e0100102c610418000b9b70040b0581d60004c01001184161598000100102d5f0785660002e0109b0581d6d98000b8040c80102c1060002e01001058a20fd8000002e0100102c715
  | 6, 3, 15 => 0x2e01c0102c0f0798000b80102c5844452600004004160883f1598000b855004530583860002e0100102c166ed8003742e0c80102c1660002e010016e80f0758000b8040c40b0743560b8043000102cc3075c000b804004580743f60002e0100b059b90f98000b804004150581e60002e0100b440350f98000b804004ed02c166000040040a02c161598000b8043509b03c1d6
  | 6, 4, 0 => 0x2e004160e03f14982e0b4040040b058227001ab0b8040280b0598000100102c0f159186000040041505838159804004110940b0581d70002e01001058790fd8000100102c16075be6000040040b058891598006f4040040b0581d60002e0100102c166f18000b80102c100745260002e010010581e1798000b8040440b0883560002e01c0102c0f0758000b80402c165603e6
  | 6, 4, 1 => 0x4c0c80102c163458000b8040040b059bf6000040040b4e01e1598000100102c1610c56600055004530581d1598001282e0100106c1660004c0b804184160f98000b804004160fd186000bf010130040b0758000b804004c90581d60002e0100a0581d0fd8000b8320040b058c360002e2442c0581d0fd8000b80402d5f0783e60004c01001184163458000b8550c80102c166
  | 6, 4, 2 => 0x2e01001184160e1800368040041503c1d6000dd130070040b0598000b8040280b0583e60002e01c01058380fd8000b80432c0b0581d60002e01001024160758000b8040040b14c1060002e0101302cc30758001302e0c80b0583e60002e0100145c0b0418000100102c16075c16000000b80a02c161494000b8040040b059c06000070041102c0f0758000b80102c16544526
  | 6, 4, 3 => 0x4c0b8120040b0598000b8040282f02c1660002e0103702c160e18000b8040041543c166000620b8040280b0598001302e0100102cd36000010581d0fc521598000b8280100102c0f6000040040b1641d1598000b804058220fc3e60002e0c80102c160e1800714040040b0581d60002e0100102dc40758000b801054580745260002e011c30040b07980001c0102c16075c26
  | 6, 4, 4 => 0x2e0040b059421498000b80400415074a66000bf010012401a0758000b804054160e03e60002e0c8010440b0598000b804005c602c1e60004c0b8043509b0598000b804004380d43f60002e0040b2281d1498000b8280100102c4e60002e0c80102c9b0598000b80402c162243e60004c0b80102c16149800010070440b0582260002e4200102c16149800080040040b058476
  | 6, 4, 5 => 0x2e01001059890fd8000b8047200102c1e60002e424040040b0598000b9c70040b0581d60002e0100b058430f98000b85514c160743e6000320040b0581d1598000b8040047a1701d60002e0100102cce0758001302e0100102cd560002e010010e80b0898000b804004164a43f6000000b8040280b0d54000b8011141505852600004004610581d1598000002e01001054105
  | 6, 4, 6 => 0x40046c0581d72d8000b80402c160884b600004054160743e1598002202e0040b058526000040040b0581015980001001074350fc5660002e0080102c160758000b8040280b57c1660002e0100102c167298000b8020040b0581e60002e0100102c16169800130040280b0585660002e0100b059c90f98000002e0c80102c1450b8073500102c0f075c000103702c16074566
  | 6, 4, 7 => 0xb8040042c02c0f10dc000b804390010783f60004c0b8040040f0fd8002202e01c0102c1660002e0100102dcc11d8000b8040041611c3f6000dd0b8040280b0598001302e0100102c3560002e011080040b0d58000100102c165e85660002e4b801058380fd8000b9700b00b0581d60002e0104f02c161e58000b8160743f0f85260002e0100b1641d0f98000100102c0f11c566
  | 6, 4, 8 => 0x40040b4e01d7398000b8040046f058a26000200103102c160758000b80402dcd0743e60002e0100102c580e18000100102c16159236000400b8040040b03d800220070040b0583860b804004112680b079c000b804184160743e60002e0100102c164d980001c110b00b0581d60002e2440b0581d1818000b8040c80102c166000da13004004150598000b80400445054356
  | 6, 4, 9 => 0x2e7440b0581d741800130040280b058d160002e010011e8160898001302e010010403f60002e011cf02c160758000b804004000581d60002e01001058473b9800374070040b0581d60002e0100a02c1630d800374070040b0581e60002e0103702c1a0758000100102c16288566000e10b8040040b0598000b8550100a02c1660002e0c80b0581d0f98000b8010e80b074526
  | 6, 4, 10 => 0x2e0480102c160758000b8120040b0581e6001630040b0581d74d8000b8280040b0583860002e0a43702c160758000b80402c0f11c3e6000000b832004160fd4000b8040040b074d360002e0100102c1e34d8000b80402c160403e60002e0100131c0b0598000b804074350fc3e60004c0b8e70040b03d8000b80400416075d260002e01041004150758002202e0100102c356
  | 6, 4, 11 => 0x2e0040b0581d7558000b8010541611c5260002e244040040b0418001282e010010541660002e0040b160221498000b8040040b0593d6000200100102c0f0758000b8043509b0581e60002e0100102c161fd8000b8040280b0583860002e2442c02c160e18000b80102c16074526000040040b1601d1598000b80402c165e83e60002e0040b0581e1498000b804005d402c166
  | 6, 4, 12 => 0x401c01114150598000b8040c4160743f60b80401c8100416075c000b80402c160f92360002e01001054164958000100102c161e45660002e0100a0440b0598000b8040040b059d860002e010011a4160e18000b8040280b26c166000040040b058d148d80075c2e0100102c166000dd01c011e8160758005e4200100102c1660002e0100b0581d7598001302e01001268c66
  | 6, 4, 13 => 0xca01001054160758000b80402c165383e60002e01063004160758000b8010200f0745260002e0047a0581d1498000100102c16159186000040280b0581d1598000b8047640b0581d6000910b00b0581d1598000b804044160883f6000040044502c16159800048010440b0581d60002e0100b058a20f98000b8910b06f0581d60000102c160e0521598003482e0100102c166
  | 6, 4, 14 => 0x2e010010540f0898000b8040040f0783f60002e010012681e0fd8000b8040041511c3560002e0100b1601d0f98000b87d0c80102c166000040040b059da1598000004a0100102c1a500004004690581d1598000b804004150592b60002e0104f02c1611d8000b804054164a83e6000070040b0583815982e0117e004150581e700088010070040b0598000b8040440b058896
  | 6, 4, 15 => 0x2e01001054164458000b80402c16075df60002e0100102c0f44d8000002e0100102c2650002e01001240160898000b8040040b059de60002e0040b03d111498000b80177416075dc6000041a00102c1607580036804004150581e60002e0100102c1676d8000100b058220f85660002e01c010200f0758004c02e010010541660002e0110802c160898000b8040040f0743f6
  | 6, 5, 0 => 0x2e00517059161498000b8041140b0583e60002e010011e81d0d58007842e0100102c1660002e0100103c1d3b98002fc04004150681d60002e010010401d0fd8000b80b058380f85260004c0b8040040b0518000100102c380d45660002e0a40102c167818000b8040040b6403560002e0100b058790f98006ac2e0100102c1060002e0a0040040b0598000b80102d0f058526
  | 6, 5, 1 => 0x2e01c0102c1d2998000b8041040102c2260002e010690581d0f98000b8040d0010582260002e01c0b058380f98000b8044a00b058226000040040b059891598000b804004151741d60002e0100102c100f98000b804005e202c1e60002e0100b0583e4618000100102c164a4566000000b80102c101494000b80102c1d2985260004c080040040b0598000b8550041f0581d6
  | 6, 5, 2 => 0x12e0040b058381598000b8040046f0584760002e010013b41505980001007004150584760002e0100102c1d7918001282e0080102c1660002d0100102c1628980002c160743e148566000620b8040040b0418000b8010540f0745260002e0100102c1678d82e010070040a02c167000da0b8320040b0598000002e0100a0583f50002e01001059510fd8000b8040040302c166
  | 6, 5, 3 => 0x2e0100b059290f98001302e010010583f60002e01108004160fd8001302e0c8011841660b8040040840c0f075c00010e40040b0785660002e01c010540f0758000b8040040b680d360002e0100b0e0350f9800130040040b03c566000a50b4040040b0598000100102c1611c5660b804004110e80b075c001302e010013a8166001630040b03c1d1598000b80124016074526
  | 6, 5, 4 => 0x2e0100b0581d79d8000b80102c166905260002e0a40102c164a580018804044690581d60004c0100102c101598000b80402c166243e60002e0104f02c0f0758001002e0100102c1660002e0c8010280b0598000b8040043a02de66000040046c05822159800010070047a0581d600004005e5058564618000b8040040a1841660002e010012281d0fd8000b8323900102c166
  | 6, 5, 5 => 0x2e4b80b058380f98007b02e0100102c1660002e010012401d0d58003742e0100102c1060004c0b804004163b98000100102deb074566000000c80102c161594000b855004531641d60004c0b8f50040b0598000b8040c40b0583860000402c1d0d43e1598000b8040040b7a81d60002e1040102c1d1498000b9e90040b0581d60002e0103702c167a18000b83400416074526
  | 6, 5, 6 => 0x4c0b8043900b30d8004c0040040b0592360002e0100102da00d58000b8043900b0783e600040010010440b0598001302e0100b03c3e6000000b8020040b0594001282e0040b0585260002e0100b058470f98000b804004151701d60002e010011b0164618002202e010010583f60004c0b8040040b3bd8000b8040040b059ed6000910b42c02c160758000b8041e09b0581d6
  | 6, 5, 7 => 0x4c0b80402c100f98002dc070040b0581d60002e0040b03c1d0718000101102c160885660002e010340041d0d58000046c0581d1485660002e0a4e40040b0758000b80102c164945260004c0b801054161498000103102c160745660002e154040040b0418000b8700040b0581d60002e0a40102c1611d800080040040b0581d6000200100102c160798000b804005ee0541d6
  | 6, 5, 8 => 0x40040b03c1e1598001282e0100102c356000620101102c1611d800010012680b0785660014f01c0102c160758003682e0100a02c1660002e0040b0592b1498000b80400415058b260002e004080581d1498000b8040046f03c1d60002e02c164a83e149800010070041503c1d6000000b83202c160f94007bc2e0100102c1660002e010010e8150898000b8040040b56d136
  | 6, 5, 9 => 0x4c0b804004150d58000b832004610581d60002e01001054160898000b804004160783f60002e010010440b0418000b8320040b0580f60002e0c8012680b05980001c0102c1503c1d60002e0100102c9b0418001302e0104f02c1660000001c4f02c160754004c02e0040b058526000bf0b804004080758000b80102c0f0885260002e0040b11c351498000100102c0f074566
  | 6, 5, 10 => 0x2e01001054164d98002fc0102c1a0745260002e010e40280b0598000b8040c8010541660002e01001184160418000b804004160885e60004c0b804028610598000100102c100745660002e01c0102c0f0898000b8040040b0591360002e010fd02c160898000b8a80100102c166000040046c074351598000b80102c164445260b8042d40102c0f075c000b804004153dc1d6
  | 6, 5, 11 => 0x2e0480102c5d0758000b9630040b0583860002e0100b4a8350f98000b8040040b7c01d600004004160e03f1598000b80400416074ee60002e010010581e3b98000b8010e8150745260002e010011b01611d8000b8e90040b03c1d60002e0100105c0b0598000b8320040b0581060002d0100102c1611d8000b8f50040b0581d60002e2600102c0f0758001302e0c80a02c166
  | 6, 5, 12 => 0x2e0100102d110d58000b812004150581d60002e010011841648d8000b80400415074d36001770b80402c160f982e01c780040b0581d70002e0100b03c1d0f98000b80402c0f0783e60002e0100b059750f98000b8042680b0783e6000000100a02c161594000100102c165445660002e0040b1741d1498000b8320040b0541660002e010010bc0b05980037407004150581d6
  | 6, 5, 13 => 0x4c0b8040046f0598000b80400415059f460004c0b8040040b3e18001300401c010541660002e010010581d7cd8000b80402cc30756760002e0100a02c161a98000b8011601d0fc526001f201001054160758000b8320040b0592360002e004150581d1498000a82e0100102c0f60002e0a40102c0f07582e010010e9f10541d70002e004150581e1498000b8290049a02c1d6
  | 6, 5, 14 => 0x2e0102c1bc160758000b80400c0b0581d60002e0100302c160798000b8040040b6d0356000000b804004080794000b8040052602c166000040040b2281d1598000b80102c166f05260002e004160745e149800130040040b058566000044200102c161598000b8040050f0583f60002e011f602c160898000b8040046f2281d60002e0100b0401d0f98000b8040040b059f56
  | 6, 5, 15 => 0x2e0104f02c160798000b80402c165443e6000620101102c0f0758000100105416159186000dd01c0102c5c0758000b80102c16075f960002e0100b0581d7e18000002e010010403f50b8040041f02cc3075c0001c01054160743860002e01001074a60fd8000b8040040b059f760000400445054161598000b8040040b0598f60002e010160e03f0f98000b8040d001058336
  | 6, 6, 0 => 0x40581d0fc3e1598000b80102c5c074526001370b8320040b0598000b8040043a02c3860b97001c0102c160e1c2e010b50049b0581d7000880100102c161598003740102c160741c6001370b804004610598000b8040040b0752d60002e010010541d0d58000b804004150783560002e0040b059c01498000b8040040b03d2a60002e0103b02c160758000b80413c0b0581d6
  | 6, 6, 1 => 0x2e01001054164418000b8040046c03c1d60002e0104f02c163fd8000b4040040b03c1d60b80401c015680b059c000b80402c8a0743e60002e0a004004150598002202e0100109c1660004c0b80402c160f98000b8044200b0583e60002e0c80a02c160758000b8040041d0d45e60002e0100a1841607580001001614160745660002e0100a02c1603d8000b8040289a02c166
  | 6, 6, 2 => 0x2e010e40040b225800010010e80b0745660002e010010940b0798000b8047ec0b0581d60002e39c010540f0758000b8040280b0581060002e01045054160f98001302e0a40102c1660002e0a0070040b03d8000100102c1669456600004005fa0581d159800010070043a0541d60002e0b42c02c160758000b80413c7a0581d60002e01c0102c5c0758000b8044340a02c166
  | 6, 6, 3 => 0x2e0040b058b21498000b855004530584760002e01001054162918000b80102c167f85260002e010410041d0fd80401c010940b0581d700004004150581d74d8002b4070040b03c1d60002e0040b03c1d7f5800100040440b0581d60002e010017f00b059800374070040b0582260002e010010f40b0598000b804470150582260002e0100a02c15059800130043f40102c166
  | 6, 6, 4 => 0x62011080440b0598000b8120040b0582260002e010d40c4160758000100102c160745660002e011ff0040b0598000100102c160785660002e0100a02c1648d8002202e0101702c1660002e214320040b0598000b8043900102c4360002e0100102c2234d8000b8040046f0581e60000401c010541607580001007004150581e60002e0100102c1e6118002202e0100b0583e6
  | 6, 6, 5 => 0x4c0b80402c161958000b8040dc0b059296000000b8040040b0514000b801058470fc526002000100102c1607580001007004160745e60004a0b804004160fd8000b8043509b05822600004004150584715982e010073900102c1e70002e2442c02c1628982e010010443a0541d70004c0b80102c351498000b80102c160885260002e010011e8160e18001884c0101102c166
  | 6, 6, 6 => 0x400b80400415059800080040049a0581d6000da0b8040040b0418000b8041b80b0592360002e010010e8157998000b80402d2a16c3e60002e0c8010b00b0598000b80102c580e05260002e0103a02c1d0f98000002e010010241d50002e01001059250fd8000b804004150590460002e010018040b0798000b80102c164d85260002e010970581d0f98000b8320040b058526
  | 6, 6, 7 => 0x2e0040b074d31498000b8040040a02c0f60002e0100180c160758000b804004150583360004c0b8320040b03d8000b804004150590560002d0100102c8a0758000b8320040b0584760002e0c8070040b0598001302e010011b01660004c0b4040040b059800010010200f0745660004c0b8040046103d800010011e8160745660002e0040b059118098000b80400461058476
  | 6, 6, 8 => 0x2e01015058470f98000b80400415059e660002e0100103c220fd8000040b1601d1485660002e0100111c350fd8000b8550c4530581d60002e010e40dc0b0758004dc2e0100a02c1660002e010010200b10d8000002e0100102c5b50002e0100b0581d0f98000b80402c160783e60002e010010592b0fd8000b4040b00b0581d60002e010164a83f0f98000b8040dc0b058476
  | 6, 6, 9 => 0x2001001054160758000b8040040b4d83560004c0b8320040b0418000b8040c80102c3560002a0b8040040b0598000b8290040b0581d60002e0a40102c160798000b8043900102c106000da01001054160898000b80405c0b0581d60004c0b804004610418000b8d426c160745260b8048140102c16075c004c02e010010583f60002e01034004168118000b80102c161fc526
  | 6, 6, 10 => 0xbf010010681d0fd8000100145c16458566000dd01c0102c1d0d58000100b058380f85660002e0103102c590758000b8040041503c3860002e0100141c0f075800000120440b0581d50002e01001059110fd8000002e0c8011841650002e010010280b0418000b8040040f0747360002e010012680b2258000b8040040b05a066000040040b43c1615982e01c015d80b03c1d7
  | 6, 6, 11 => 0x2e012080040b0798000100102c1a0760760b8045202c02c0f075c000b8ca0040b0583860000102c161485646182e010010b00b03c1e70002e0100803c1d0f98000b8550045303c1d60b8040042c2680b079c000b8040049a02c4360002e0107a0581d0f98002dc07004150581d60002e01001240160e1800000040040b040565000040040b074a61598001282e0100302c166
  | 6, 6, 12 => 0x40041503c1d1598000b8043509b07435600004005e50581d1598000b8040040b0592a6000dd0a0070040b0598000b80102c1d0d45260002e010011b0166958000b80102c1e0d45260002e0040b05a0a1498000b8040041645a0960002e0480102c1d0d582e010070049a02c1e7000620101102c160758000b8042a4010581d60002e010011741d0fd800188040440b0581e6
  | 6, 6, 13 => 0x2e0100102c168318000b80402c160746560002e0040f0743f1498000b8040040b05a0b60002e02c580743e1498000b92e0c80102c166
  | 7, 0, 0 => 0x2e0040b058c30745270002e1540102c16074527000dd0b8070040b0581d70002e010010440b0582270002e0100102c9b0582270002e0100102c1d0d52470002e4f8040040b0581d70002e010d402c160743e70002e010010c40b0581d7000000b8040046c0581d6000000b4040040b0581d60002e010018340b0581d7000dd0b80102c160745270002e0100102c16075237000620b8040040b0743570002e0040b57c16074527
  | 7, 0, 1 => 0x2e010011140b0581d70002e0040b0581d0e0527000000b8040040b0595860002e2dc04004150581d7000620b8040040b058a470004c0b8040040b058477001370b8040040b0581d70004c0b80401c0102c1670002e011480040b03c1d7000dd0b8040040b0743570002e7c8040040b0581d7000000b8040040b4403560002e4b8040040b03c1d70004c0b8040042c02c167000040040b0581d0885670004c0b8040040b058527
  | 7, 0, 2 => 0x1302e0c80102c1660002e0100102c530583870002e0100b0581d0883e70002e0100102c160754b7000001302e010011841660002e0100145c0b0583870002e24404004160743f7000000b8040040b57c1e60002e0100102c161591870002e154040040b0743570002e01c0102c160743870002e0100b0581d0f88670002e0041102c160745270002e0040b26c160745270002e010e40040b0592b70002e010010581a0743f7
  | 7, 0, 3 => 0x2e010010440b074357000000b8040040b058896000040040b14c160745670002e65c0102c160745270002e0100102c9b074357000bf0b8040dc0b0581d70002e010016280b0581d7000040051702c160745670002e39c040040b058477000dd010070040b0581d7000000b804004160883f6000da0b804004150581d70002e0100102c1611c3f7000000b8040040a02c1660002e010010e80b0581d70002e0111c0040b058477
  | 7, 0, 4 => 0x40040b0581d4585670002e0100102c16075d370002e010010b00b0581d70002e010010b00b0581e7000000b8040040b058436000000b855004530581d60002e010e4004150581d70002e0100102c160760970002e0100183c0b0581d7000ad0b8040040b0581d70002e0100102c160745270002e0100102c160785270002e010120040b0581d7000000b804004150583860002e838040040b0581d70004c0b92e0100102c167
  | 7, 0, 5 => 0x2e0040b160160745270004c0b8040040b0401d70002e840040040b0581d70002e0100b14c160743e70002e0111702c160743e70002e010010581d0fc3e70002e0100102c1611c5670002e5c0040040b0581d7000000b8010581d0fc526000000b8040040b1641d60002e010e40040b0741e70000001001054160745660004c0b8040040b03c1d70002e0100102c160758770002e010070040b0581d70002e010070040b0581e7
  | 7, 0, 6 => 0x55080040040b0581d7000000b8040040b03c4760002e848040040b0581d7000000b804054160743e6000000b8040040b058106000000b8040041d0d43f6000001302e0100a02c1660002e0100102c0f0743f70002e0100102c16076117000000b8040dc0b0581d60002e0100b0581d4583e70002e0111c0040b03c1d7000000b8320040b0581d6000620b804004160743f7000000b804004610581d60000401c010440b0581d7
  | 7, 0, 7 => 0x2e010010541603c1d70002e011480040b0581d70002e01001268150581d7000040040b0581a0745670002e0101102c160742270002e080040040b0581d70002e0100157c160743f7001650b8040040b0581d7000da0b8040040b0582270002e4b8040040b0581d70002e0100b0581d0f93c70002e4b8040040b0581e70002e0100102c160744b70002e244040040b058387000000b8040040b0597a60002e39c040040b03c1d7
  | 7, 0, 8 => 0x100102c16088566000bf0b8040040b059297000000b8040040b1601d60002e01001058c30743f70002e0100102c0f0745670002e15404004160743f70002e0100102c1611e1370002e010e40040b0582270002e010012680b0741e7000910100102c16074567000000b8040040b058a260002e244040046f0581d70b80401cd40040b0581d8000dd0b804004160743f7000000b8040040b059236001920b8040040b0581d7
  | 7, 0, 9 => 0x2e2440402c160743e7000000b8040044502c1660002e854040040b0581d70004c0b8e70100102c1670002e854040040b0581e7000000b80102c160e05260002e010340042c0581d70002e010010581d0e03f7000000b8040040b0587960004c0b8040040b0583f70002e0100b0581a0743e70002e012140040b0581d70002e012140040b0581e70002e010410040b0581d7000da0b80102c160745270004c0b8044700102c167
  | 7, 0, 10 => 0xb80402c160883e6000da0b8040040b074357000620b8040040b0583870002e0100102c16075967000000b804004690581d6000bf0b8043900102c1d7000000b8070040b0583860002e010d40040b0597a7000bf0b8040040b0584770002e01001044160743f70002e3900102c16074527000000b8040040b0591860002e0100102c160e03e7002160b8040040b0581d7000000b8040280b0581d6000000b8910b00b0581d6
  | 7, 0, 11 => 0x620100102c160745670002e010e40040b0743570002e860040040b0581d70004c0b8040040b0585670002e01001114150581d70002e010012680b0582270002e012170040b0581d7000000b8040040b0e0356000040040b0581d0f85670004c0b8040040b058c670004c0b8040040b0581d70002e011080040b0581d70002e0100107c0b0581d70004c0b8040040b0581e7000dd0b80413c0b0581d7000000040b0581d148566
  | 7, 0, 12 => 0xb92e0040b0583860002e0100102c150582270002e0100102c160783f70002e010010e8150581d7000000b80b0581d0f85260002e011280040b0581d7000000100102c1d0d4566000dd0b8040040b0583870002e0111c0040b0581d70002e0111c0040b0581e70002e0100102c16444527000880b8040040b0581d7002190b8040040b0581d7000000b8040040b0598960002e0100102c16075b37000000b8040040b059296
  | 7, 0, 13 => 0xbf0b8040040b03c1d7000bf0b8040049a02c1d70002e0100102c16074ee7000dd0100102c16074567000620b80402c160743e70002e0040b0580f0745270002e0049a02c160745270002e154040040b058387000000b8043900102c1e60004c0b8040040b058d170002e39c040040b0581d7000001302e0100102c0f60002e39c040040b0581e7000040040b57c16074567000000b8040040b058476000910b4040040b0581d7
  | 7, 0, 14 => 0x2e010010440b0583870002e0100102c164a83e70002e0100102c9b0583870002e01001054160744770002e01007004150581d70002e0040b05416074527000040040b058c3074567000550100102c16074567000000002e0c80102c165001630100102c160745670002e010010b0150581d7000000b80402c1d0d43e60002e01c0102c1603c1d70002e01001054160745270002e010010581d0fe1a7000001302e0100102c106
  | 7, 0, 15 => 0x2e010017740b0581d7000040040b26c16074567000000b8040440b0582260002e011c30040b0581d7000000b8040c40b0581d6000040040b0581d0e0567000dd0b80402c160743e70002e0100b634160743e70002e870040040b0581d7000040040b4e0160745670002e0100186c0b0581d70002e0100186c0b0581e70002e010012680b0743570002e0100102c160745670002e0100b57c160743e70002e0100102c16078567
  | 7, 1, 0 => 0x2200b8040040b0581d70002e0100102c1611e1f7000000b8040040b03c1d60002e0100102c16075277000bf1302e0100102c167000000b8040040b03c1e6000000b8040049a02c1e60002e0100b058c30743e70002e010017180b0581d7000040040b059590745670002e010018780b0581d70002e1540402c160743e70002e010d40040b0584770002e0100102c150743570021d0b8040040b0581d7000040041102c16074567
  | 7, 1, 1 => 0x2e0100102c16088527000000b804004160e03f60004c0b8040040b0583570002e0101102c160743e70002e012220040b0581d70002e0100b26c160743e70002e884040040b0581d70002e010fd0040b0581d7000000b8040040b0401d6001601302e0100102c1670002e0113302c160743e70002e0100102c160741c70002e0100b0581d0e03e70002e011c80040b0581d7000da0b804004160743f70002e4b804004150581d7
  | 7, 1, 2 => 0x2e0100102c16075b670002e3a4040040b0581d70002e010980040b0581d700000010010581d0fc5660002e0100102c16075d070002e010070040b0582270b804004112680b0581d8000620b8040440b0581d70002e010010b00b0582270002e0040b0581d1494b70002e0100102c16076137000000002e0100a02c1650000401c0102c150581d7000000b8040040b0595160002e010e4004160743f70002e0100183c0b058227
  | 7, 1, 3 => 0x2e010290040b0581d7000bf0b8040040b0581d7000bf0b8040040b0581e70002e010018900b058387000000b804004450541660002e010d40040b03c1d70b8040041102c150581d80016e1302e0100102c1670002e0b4040040b0581d70002e011f60040b0581d70002e012230040b0581d7000000b8040040b2281d60002e0100102c1611d367000001302e0100102c166000000b8044200102c1660002e0100102c16074d37
  | 7, 1, 4 => 0x2e01001268160743f70002e0101102c1630c1d70002e4b8040040b0582270002e244040040b058a270004c0b804004150581d70002e010018940b0581d70002e01c010b00b0581d7000000b8040581d0fc3e6001600b8040040b0581d7001550b8040040b0581d70002e0040b0581d11c5270002e01c0102c16074527000002202e0100102c1660004a0b8040040b0581d70004a0b8040040b0581e70002e0042c02c16074527
  | 7, 1, 5 => 0x2e0100b0581d0f93270002e012280040b0583870004c0b8043500102c1670002e0111c004150581d70002e0100102c1d0d62770002e010070040b0743570002e0100b0592a0743e70002e15404350010581d7000da0b8040040b0583870002e010010b00b074357000000b8040043a02c1d60002e0100102c530584770002e0100145c0b0584770002e0100102c1d0d45270002e0100102c160762670002e010010580f0743f7
  | 7, 1, 6 => 0x100102c160e05660002e0100102c16075fd70002e7440402c160743e70002e010d40049b0581d70002e010011b00b0581d70002e39c04004150581d70016e0b8040040b0581d70002e4b80102c160745270002e0a00401c0102c167000000b80400415058476000da0100102c160745670002e010e40040b0583870002e010017880b0581d7000000b8040040b0581d60002e0100102c164441d7000000b8040040b0581e6
  | 7, 1, 7 => 0x2e0100145c0b03c1d70004c0b8040040b0582270002e0040b0581d149ac70002e0100105416074567000da0b80402c160743e7000000b80102c580745260002e4b8040040b0743570002e0122a0040b0581d70002e154040040b1641d7002290b8040040b0581d70002e01001054160741e7000000b8040040803c1d6000043900102c16074567000bf0b804004900581d7000000b8040047a0581d60002e0100102c1d0d6117
  | 7, 1, 8 => 0x2e010012680b0583870004c0b8040040b1841670002e010d40040b0581d70002e010d40040b0581e70002e010e402c160743e70002e0122b0040b0581d70002e010010b00b0583370b80401c010440b0581d80002e860040040b058227000000002e0100102c1050004c0b8040c80102c167000000b8040040b074a66000000b80400517059166000000b80402c160e03e60002e0100102c5303c1d7000000b8040040b43c166
  | 7, 1, 9 => 0x2e15404004530581d7000620b804004690581d7000040049a02c160745670002e39c040040b0582270004c0b80102c16074527000000b804004900581d60002e0040b0581d14a0270002e0100102c160883f7000000100b0581d0f85660002e0100105416074d170b80401c015d80b0581d8000000b8040041503c1d60002e0111c0040b0582270002e0040b0581d1499670002e0122c0040b0581d70002e244040040b058477
  | 7, 1, 10 => 0x2e010010581d11c3f70002e01007004160743f70002e0040b0581d0fc5270004c0b8040040b074357000040040b054160745670002e4700102c160745270002e010010b0160743f7000000b8041040102c1d6000dd0b8040040b0587970002e010010581d0fc5270004c0b8040040b14c167000000b8040d0010581d60022d0b8040040b0581d70004c0b8040051702c1670002e0100102c15058387000040040b0580f074567
  | 7, 1, 11 => 0x2e244040040b03c1d700000010011b0160745660002e8b8040040b0581d7000000b8040040b059256000001302e010010541660002e0100102c1611c3e70002e0100b0580f0743e70002e0100102c160753670002e0109a02c160743e70002e010320040b0581d70002e39c0102c160745270002e0100102c1611d1370002e0100102c160885670004c0b8040040b059167000000b80102c1611c526000001282e0100102c166
  | 7, 1, 12 => 0x2e0040b0581d1485670002e39c040040b074357000004c02e0100102c166000000b8040040b03c226000000b8040040b11c3560002e0040b058c60745270002e0040b0581d078527000000b8040040b0592b60002e0100b054160743e7000000b804004080581d6000000b80402c164a83e60002e0117e0040b0581d70002e0100102c1d0d43f70002e0111c0040b074357000bf0b804004150581d7000620b8040040b058477
  | 7, 1, 13 => 0x2e0100102c1d0d4567000000b8040040b1741d60002e005dd02c160745270004c0b8040040b0581a70002e0100102c16074607000000b8040043a0541d60002e010780040b0581d7000dd0b8040040b058477000040040b0581d159187000002fc040040b0681d60002e0100102c530581e70002e0100145c0b0581d70002e0100145c0b0581e70002e01001054160743570002e4b804004160743f7000000b8040040b059116
  | 7, 1, 14 => 0x2e010010b00b0583870002e244040b00b0581d70002e010e40040b30c1d70002e0100102c160e05270002e0a0040040b0581d7000000b804004150581d60002e0100102c0f0743e7000000b804004150581e60002e244040040b2281d7002300b8040040b0581d70004c0b8910100102c1670002e010010940b0581d70002e154040040b0584770002e0040b0581d3445270002e010018bc0b0581d7000000b80102c0f074526
  | 7, 1, 15 => 0x2e010018040b0581d70002e010018c80b0581d7000040042c02c160745670002e010010440b058477000bf0b8040040b0582270002e0100102c9b058477000040040b0581d1485670002e010012680b0595870b80401ce40040b0581d80002e8c4040040b0581d70002e010070040b058387000620b8040040b03c1d7000000b804004160745e60002e0100102c160758470002e0100102c160753c7000000b8070040b03c1d6
  | 7, 2, 0 => 0x2e0100b0581d0f85270004c0b8040040b0583e7000400b8040040b0581d7000001302e0040b0585260002e0100102c16075947000dd0b8040040b03c1d70004c0b804004160743f70002e010018cc0b0581d70002e154040c40b0581d7001ab1302e0100102c167000000b8040040b1701d60002e540040040b0581d7000040040b0581d11c5670002e0100113c0b0581d70000401c0102c16074567000040040b0581d159d37
  | 7, 2, 1 => 0xb8040042c02c1603c1d80b8040042c2680b0581d8001550b80102c160745270002e0111c004160743f70002e0100b0581d11c3e70002e0100702c160743e7000000b8040040b058b26000621302e0100102c1670002e010012680b30c1d70002e154040040b03c1d70002e0102c02c160743e70002e244040040b0581d70002e244040040b0581e70002e010d4004150581d70002e4b8040040b058387000bf0b80102c16074527
  | 7, 2, 2 => 0x2e010010440b03c1d70004c0b8040040b57c1670002e0100102c9b03c1d7000bf0b8040040b074357000000b8040040b059366000000b8040c80102c1660002e39c04004160743f70002e0040b0581d0d4527000000b8040041611c3f60b80401c012680b0581d80012e0100102c160745670002e012080040b0581d7000001302e0100102c356000000b8040040b0582260002e0100102c1d0d4d370002e4b8040040b3e01d7
  | 7, 2, 3 => 0xb8043509b0581d60002e4b80402c160743e7000000b80102c160745260002e0040b05911074527000000b80102c16078526000000b8120040b0581d60002e01001054160742270002e010010581d0783f70002e010018d00b0581d7000000b8040040b074d36001ab0b8040040b0581d70002e0100102c16075c27000dd1302e0100102c16700000374070040b0581d60002e010130040b0581d70002e010010581d0fcee7
  | 7, 2, 4 => 0xb8040040b0783560002e0117e004150581d70002e0100102c160752470002e010d40040b0582270002e010010581d0fd217000000100102c161591860004c0b8040040b058387000620b8040040b0581d7000620b8040040b0581e70004c0b8040040b058c370002e010010581d0fc5670002e0100102c160743e7001650b80402c160743e70002e0100102c160783e70004c0b8550100102c1670002e0100102c16075137
  | 7, 2, 5 => 0xb8280100102c166000da0b8040040b058477000880b8040040b0583870004c0100102c160745670002e010110b00b0581d70000036804004150581d60002e0102c02c9b0581d70002e010010581d3443f700062010010440b0581d7000000b8040040f0743f60002e8d8040040b0581d70004c0b8040041102c1670002e011080041102c167002350b8040040b0581d70004c0b8040040b26c167000000b8040040b074356
  | 7, 2, 6 => 0x2e154040040b0581e7000000b8040040b058a460002e58c040040b0581d70002e010e40040b058477000000b8044700b0582260002e39c040040b0583870002e3500102c160745270002e0100102c16075687000000b8e70040b03c1d60002e0100102c160e03f7000dd0b8040040b0581d7000dd0b8040040b0581e70002e0100145c150581d7000000b8040040b0591060002e0100102d8d0581d70002e0111c0040b058387
  | 7, 2, 7 => 0x2e010d40040b074357002380b8040040b0581d7000000b8040040b059046000001302e010010583f60002e010014cc0b0581d7000e70100102c160745670002e0100102d380581d7000000100102c1611c5660004c0b80402c160743e7000040040b0581d0fc567000dd0b8040047a0581d70002e010010581d0fe377000044a00102c16074567000000b8040049a3181d60002e154040040b0581d7000044700102c16074567
  | 7, 2, 8 => 0x2e0100102c160760770002e0040b0581d0885270002e0100b0581d0fc3e7000040040b058c6074567000040040b0581d078567000000b8040040b0583360002e0100102c165641d70002e0111c02c160743e7000bf0b804004160743f70b80401c010b00b0581d80002e010010440b0581d70002e010010440b0581e7000001002e0100102c1660002e0100102c9b0581e70002e0100102c160e05670002e8e4040040b0581d7
  | 7, 2, 9 => 0x2e8e8040040b0581d70002e010e40040b03c1d70002e010010581d0fe2670002e0100102c530582270002e010012680b0584770002e0100145c0b0582270002e011970040b0581d7000000b8040040b03c3860002e010010581d0d43f70002e01001054160681d700000080040040b0581d60002e39c0402c160743e70b970010070040b0581d8000000b80402c1611c3e60002e010015d80b0581d7000da0b8040040b03c1d7
  | 7, 2, 10 => 0xb8040040b059136000000b80102c16444526000000b804004160743f6000000b80400415058226000000b804004160783f60002e0100b0581d0f85670002e0100102c150584770023b0b8040040b0581d7000040040b0581d344567000000100102c0f074566000040040b0581d1592770002e39c040040b0594d70002e011460040b0581d70002e0100b058c60743e70002e0100b0581d0783e70002e24404004150581d7
  | 7, 2, 11 => 0x4c0b8043900102c167000000b8043900b30c1d60002e0040b0581d458527000040040b0581d159ce70002e0100b0581d3443e7000000b80402c0f0743e60002e0100102c164a81d70002e0100102c580745270002e010010200b03c1d7000000b80400416074ee60002e0100102c160761a70002e0100102c580581d7000da1302e0100102c1670002e0040b14c160745270002e0051702c160745270002e0100102c16075867
  | 7, 2, 12 => 0x400b8040040b058227000620b804004150581d70002e744040040b0581d700000130040040b0585660002e010410041102c1d70002e2dc040040b0581d70002e0100102c530743570002e010012680b03c1d70002e01001054160743e70002e0100145c0b074357000620b8040040b1741d70002e010018900b0581d70004c0b8040040a02c167000bf0b8040040b058387000000b801054160745260002e010010dc0b0581d7
  | 7, 2, 13 => 0x2e154040049a0581d70002e010010555f0581d700000130040040b058d160002e0123c0040b0581d7000da0b8040040b0581d7000da0b8040040b0581e70002e0100b0581d0f9d07000000b804004150743560002e328040040b0581d70002e0100102c1503c1d7000000b80413c0b0581d60002e244040040b0582270002e010d4004160743f7000bf0100102c160745670014f0b8040040b0581d70002e010011b016074567
  | 7, 2, 14 => 0x2e010e40040b0581d70002e010c00040b0581d70002e010e40040b0581e70004c0b804004610581d70004c0b8040040b0580f70004c0b8040049a02c1670002e010340040b0581d7000bf0b80402c160743e70002e012280040b0581d7000000b8040040b058386000bf0b8040040b0681d7000dd0b804004150581d70002e0040b0581a0745270002e010012f00b0581d7000040040b0581d0d4567000001302e0100b0583e6
  | 7, 2, 15 => 0x2e010012689b0581d7000000b8040046f0581d60002e010010541630c1d70002e0100102c16075677000000b8040040b3e01d60000001007004150581d60002e010010b00b0584770002e15404004150581d70002e8f4040040b0581d70002e010010280b0581d70002e244010b00b0581d7000bf0b8290040b0581d70004c0b8320040b0581d70002e0100102c1611c5270002e2440102c16074527000040040b0581d159cb7
  | 7, 3, 0 => 0x2e244040040b074357000dd0b8040040b1701d70002e0100105416074387000040046c02c160745670002e010b50040b0581d70002e0100102c160883e70004c0b8040040b0541670002e0100b0581d0d43e70002e010018f80b0581d7000000b80102c160885260002e010070040b058477000000100102c160745660004c0b8040040b058107000000100102c160785660002e010010581d0883f70002e0040b0581d149dc7
  | 7, 3, 1 => 0x2e0100145c160743f70002e010012680b0581d70002e010012680b0581e70002e4b8040040b058477000000b8290040b0581d60002e0040b0581d0f85270002e010d40040b058387000000b80402c160743e6000000b80402c160783e6000000b8040040b088356000000b8040040b0681e60002e0100b0581d0f96970002e010010200b0581d70002e01001044150581d70004c0b8040040b059237000620b8040040b058227
  | 7, 3, 2 => 0xb80102c1d0d45260002e010070040b03c1d700000188040440b0581d6000000b8040040b0594d60002e010016880b0581d70004c0b8040280b0581d7000043500102c160745670002e154040040b058b270002e010010b00b03c1d7000000b8040040b03c436001371302e0100102c167000ad0b8040040b03c1d70002e0100102c0f074527000620b80102c16074527000dd0b8040040b058227000620b8120040b0581d7
  | 7, 3, 3 => 0x2e67c040040b0581d70002e0100102c1d0d43e70002e0100102c160753970002e010018fc0b0581d70002e154040040b0582270002e0100102c150581e7000000b8040040b0592a6
  | 8, 0, 0 => 0x4c0b8040040b05982e0100102c16074d170002e0100102c0f07582e0100102c160745670b8040040b058c6075c2e0100102c160741e70b8e70100102c16075c000b8040040b0584760b8040040b0581d0fdc2e0111c0040b0581d71302e0100102c16075c2e4b8040040b0581d70b8040040b0581d11dc2e010070040b0581d70b8040042c02c16075c2e0100102c16074527
  | 8, 0, 1 => 0x1882e0100102c16075c2e0100102c160743e70002e0040b0581d1498000b8040040b0582260b8910100102c16075c2e0100102c160681d70002e010010541607582e0100102c160751670b8040040b14c16075c2e0100145c0b0581d70b8040040b0581d089c2e010d40040b0581d70002e0100102c160758000b8040040b0581e60b8040040b0581d0d5cbf0b8040040b0581d7
  | 8, 0, 2 => 0xb8040040b0580f075c2e010012680b0581d70002e0100b0581d0f98000100102c160745660b8043900102c16075c000b8040040b0583863682e0100102c16075c000b804004160743f60b8040041102c16075c2e0100102c9b0581d70b8040040b0581d0e1c2e0100102c1630c1d70b8550100102c16075cdd0b8040040b0581d70b8040040b57c16075c000b8040040b074356
  | 8, 0, 3 => 0x2e0100102c150581d7
  | 9, 0, 0 => 0xb8040040b0581d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000000000003fc00318003fc00000000fc0000ffffc003fc00000031fc000000318003fc00ffc03f0003fc000000
  | 0, 1 => 0xc639c003fc00000000fc000031800003fc00c639c00003fcf83e3e03fc003180350003fcc639c00003fcfe3ffe
  | 0, 2 => 0x3fc0031800003c3c3c639f90003fc00000000000000318003ffc3000000fc0000ffc00003fc0000000003c3c30031b1
  | 0, 3 => 0xfe3fc00303020031b1e3333231b5b503ffffffffff0003fc00303003c3c3000000fc03ffce7ffffc0000000000
  | 0, 4 => 0x3fc30340003c3c300318003c3ff0000000003fc003180000330003180033000318035fffc0339c63ffc03fc000000
  | 0, 5 => 0x318000ffffff000000fffc00000000000000ffc00003c3020031b1ffffff003180fc0000c639c0ff333231b5b5
  | 0, 6 => 0x3fc00c6003903fc00c60000fc3c3c39c6060003fcfffe3e000000318000fc000031b580000000ffc03e000000c639c0
  | 0, 7 => 0xfffc0307c1c1fc03ff003fc0e003fc31b58003ffffce7fff000000ffc00003c3ffc639f90003fcf83fbee0000031b580
  | 0, 8 => 0x1ccccdce4a4a0003fc318000e333fe31b5b500000000000000000000318003c3c300003103ffc3c639f9ffffff318035
  | 0, 9 => 0x3fc00ffc0000303020031b10003fcffc000ffffff31b5b5fc03ffffffffffffff0031b1000000ffc0000003fc300034
  | 0, 10 => 0x3fcf8343e000000fffffffc03fcfffffefffc0331b5b5000000f83e0003ffff00003f0003fc0000000003fc0031b0
  | 0, 11 => 0xffffffffce7ffffc03ffffff03c3c3c6003903c3c3c639c00303c30039f103ffffce4a7f0003c0c639f803ffffc639ff
  | 0, 12 => 0x3c3cc639c603c3c3c639f1fc03ff003580fc3fc0c1f8380003fcfffffeffffffffc03f0003fc303434ffffff003fff
  | 0, 13 => 0xf83e3e03fc00ffca7f000000c600000003fcffffff03c3c3c639f9fc03ffce7fca0003fcf8003e03ffff000000
  | 0, 14 => 0x3ffffc00003ffff0000350303c30031b103ffffffce7ffffc0301c001fc0000f9bf80fc3c3cffce4efc0000c60000
  | 0, 15 => 0x3ffff0031bfe3fc0031b580fffc00fff5bf03fc00f7803d03fc003180340003fcf83e00e3333231b580000000fffe00
  | 1, 0 => 0xff03ff003ff10003c30039c0ffc3c3f7bdf903fc0031803f03ffffffffc003c3ff0031b10003fcf83e3e0003fc31b5b5
  | 1, 1 => 0x3c0c039b8fc000031b180fc0000ffce40ffc03cc60639000000f9803e03c000c639f9030000000031ffffff31b580
  | 1, 2 => 0x3fff83ffefc03fcf9bfbe0000003034000003fc07c1c103c3c30039f103c3c30031b9fffc00ffffff0003fcc03838
  | 1, 3 => 0xfc03ffffc03f033000318035000000ce4a7f03fc00318031000000f8003e03c3fffe3ffffc0000000000fc0000f83e00
  | 1, 4 => 0x3fcf03c3cffffff39c63fffff3231b5b5e3333231803503ffff0031b5e3300031b5b5000000ffce4efc3c3c318404
  | 1, 5 => 0x3ffc30031b11ccf31367474ffffffc639c003ffff0031bffc03ff003fff03c000c639f10003fc000000ffc3c331b5b1
  | 1, 6 => 0xfc03fcffffc0000000ffffc003fffc0000000003fc3035b4fffc03018181e0033031b5b4fc0000fff58003fc00ffc035
  | 1, 7 => 0xffffffc639f90303c20031b1e0cccd31b58ae333fe0000000000000039c0000000c639c003fffcf9be3f000000300034
  | 1, 8 => 0x3c3ff3035b50003c0c03838fffc03cfcbcb03ffc331b1b503c000c60039000000c639c00003fcf9be3e000000fff9c0
  | 1, 9 => 0x3fffc31b43503c3c3ce7bfbfc000031bfc0fc0000ffffca03fc00f9803fff33320000000003fcfe7e7e000000318034
  | 1, 10 => 0x3fc003000350303020039f103c3c3c039b903fffcfffe3ffc000039c600ffffff000031e3333200000003c000c631b9
  | 1, 11 => 0xc60000e33332ce4a4affffffffffc0fc00003184000003c30039c0fffffff83e3efc03fc31b5b4fc000000003f
  | 1, 12 => 0xffc3c3fffff9fffc00003fff03fc03f83e0103ffc3fff9ff0003fcc639f8000000ffc000ffffff318000ff03020031b1
  | 1, 13 => 0x3c3c3c631b9fffc03000000e0000031b580000000ce7fcae000003180000003fcf83e34ffc3c3000000fc0003f801fe
  | 1, 14 => 0x3c0c639c0fffc00fffff5fc0000f7bdc0fffc0031b5b503ffffce7bff0003fc31b43403fc00003fc003ffff003fff
  | 1, 15 => 0x33000318000fc0000303580e3ff320000000003fcce4a4a1f30cd318a75000000f8343efc03ffffffce030302c639f1
  | 2, 0 => 0x3fcc0380003c3030031b1e0033031b5801fffffce4a7f000000fe003e03c3c339c606fcfc3cffc60efc000031b400
  | 2, 1 => 0xe3f3f331b5b500000000000003ffc3f7b9fd03c0000000310003ffffffff000000f83e34ff3000318035e3ff3231b5b5
  | 2, 2 => 0xe333fef9bfbf000330303434fc0000ffce40fffc0307c1c000cc00ce400affffc3000000e3ffff31b5bfff3f3e39f7b7
  | 2, 3 => 0x3ffc3fff1bf0003fcfffe3f0003fcf83e3fe3ff32fff5bf0003fc00003e03ffff000039000000ce400000000031b5b5
  | 2, 4 => 0xffc03f0333fc318035fccfffce7fcafc3c3c000000000000ce4a4ae3ff3331b5b503c0030601c1fc0000fff9c0
  | 2, 5 => 0xe3fff331b5b5ff3332fffff5fc3c0039c606fc000031bfc003330231b1b5ff33ff31bff5e333320031b103fc00ffffff
  | 2, 6 => 0xfffffff9bfbf1c0000ce4a40ffffff3035b50000000031b1fc03fff83ffe0003fc003e00fc3c3c39c600ffffffce4a4a
  | 2, 7 => 0x1cc0c1ce4a48fc0000fffffeffff3331b5b5fc03ff00000003fc00ffc03f0303c20031b100cccd00000a03c3c3ffffff
  | 2, 8 => 0x3fc03ffc03f03c3c3fff9f903c3ffc639f9fc3c3c39c006033000ffc03f0333320031b5ffffff31b5bffc003c39c606
  | 2, 9 => 0xffffffffc000fc03ff31bfc0e3030231b5b103ffffc639f903ffff000000000000318035ffffffce4a4003fc00fff9ff
  | 2, 10 => 0x3c3c30031b903ffffc639f9ffffff00003f1ccccdce400a0003fc003e0003fc0031803ffcfcfdffce4efffc00ffffc0
  | 2, 11 => 0xe3f3f3f7bdfdff3f3e31b5b5e303320035b1fc000039f78003cfc3ce79fb033000318035e33332ffffff0303323035b5
  | 2, 12 => 0xfc003c000600ffc3c3fffff1ffffff003fc0ff3f3231f5b5fc0000ffffff03c3fff83fbf03ffc3c639fffffffff7bdfd
  | 2, 13 => 0x33000318035fffffffffff5fc003c39c606fffffc0000000003fcf83ffe0303fe0031b1e003320035801c00cd000a40
  | 2, 14 => 0xffffff31bff5000000000000ff33ff31b5b51ccc01ce4a4a03fc03ffffff00ccc1ce484aff333e31b7b5fffc00ffc03f
  | 2, 15 => 0x3ff020031b103fffcffc03f1ccffdce4a4a0003fcf9fe3e1ccc00ce4a4a03333031b435ff33fe31b5b503300031b5b5
  | 3, 0 => 0x3fc00003ff0000000003fcfffffefc3c0001c000ffffffce400a00fc00ffc00e03f3f3c639fd03c3c3c63ff9
  | 3, 1 => 0xff333231bff5ffffff31bfffffc3ffc63ff9e3333e39b7b7e333fe31bfb5e3f3ffffbfff00c0c1c60848fffc0007c1c1
  | 3, 2 => 0x3ffffffc03f03fc0000003fffffff00000000000007c1c1fc03ff003fc0ffffffc6003903c3ffc639ffe33f3239f5b7
  | 3, 3 => 0xffc3c3c639f9e0000031b58003030231b5b5e3f3f331b5bd03fc00ffc0390333020031b1ffff32000000fc0000ce4a40
  | 3, 4 => 0x1c00cdce4a4afc0000fffe0000033031b5b5e3ff3231b5bfe3333231b5bf03fc00f8003e03c3ffc63ff9ff333239f7b5
  | 3, 5 => 0xff333331b5f5ffffffc60848e3333231b5b503c3c3000039fffffffff5bf03fc00ffc03e1ccccdc6084800000031b580
  | 3, 6 => 0xfc0000ffffc0fc00030001c0fc303039c604033c0039c03703fc03000001ffffff31b5b1fff3f331b5b5fffc030601c1
  | 3, 7 => 0x1c00ccce4a4a000000fffffeffffff000001e3ffff31b5b5e333ff31b5b5fffc03c7f9c1e0033231b580000000318034
  | 3, 8 => 0xfc0000ffffc603c3c3fe3ff9ffc3ff00000003c3c3c639ff03ffc3ffc03f00000000003f000000ffffff03ffff31803f
  | 3, 9 => 0x3fc00ffc63f000000c639f90003c3c639c003c3cfce3bfb000000f83e3ee3333231bff5e333f331bdf5e3fff3fffdff
  | 3, 10 => 0xffffff31b5b5ffffff003fc103ffff00003f03fc00ce400a000000ffffc0fffc030001c1fc03ffffffc0fc0000003fc0
  | 3, 11 => 0xfc03ff39ffc6fc0000ce7fc003fffff83e3f0003fc00003e03fc00ce403fe0000031b5b503c000ffc03fe3333239f7b7
  | 3, 12 => 0xfc03fc003fc00303320031b10003fcf9bfbffc3c0039c60600c0cdce0a4a03c3fff83e3effffff31b5b4e00000003180
  | 3, 13 => 0xffffff31b1b5fc3ffc39c60600cccdce4a4affffff31b435000000c639f903ffc3c639f9fc0000fe3fc0033000000031
  | 3, 14 => 0xccccce4a0a03fc00fffe3f000000ce400a033330318035fffc0307c001fc03fcf83e3e03c000c6003903cfcfc639fb
  | 3, 15 => 0xe3fffe31b5b5033332318035003c3c000006e3f3ff31b5b503fc00fe003f0003fcfe3fff03ffff39c63ffc03ff0039c0
  | 4, 0 => 0x39c606e33f3e31b5b703fc0000000000033031b4340003fff83e3e03333200003503c3c3fe39ffff33fe000000
  | 4, 1 => 0x333fcf9be3fff3332ffffc0e33332f9b5bf000000ce4a401ccccdce4a40e333fe31b5bf1ccc0106404003ffffffffff
  | 4, 2 => 0xe00000fff580fffffff83e00ff0302fffff103ff02fff1bf1ccccd000000fc03c0fffff8003c0039c006ff33feffffff
  | 4, 3 => 0xccc80a0ae33332f9bfb5ffffffc03838fc0330fffff40303fef83fbf03fc0007c001ffffffffffffff3000fffff5
  | 4, 4 => 0x3c380606fc000007c1c0e00000f9bf80e003fcf9bfbee3fffeffffbfe33332fff5b5ffff32ffffffffffff303434
  | 4, 5 => 0x3c3fcfe3e3fffc000fffff9fffffffffff903fffcf83e3e03ff30fff43fe3ff32ffc03ffffffff8003ee3fc00fff5bf
  | 4, 6 => 0xe33002018181fffffcfffffffffffffe3fff033000f9803f03c000ffc039e333fef83e3effc3c3ffffc0fffffffffe3f
  | 4, 7 => 0x33000ffc03503c000fe003fffffc3ffffff03ffc0fff83ffffffffff9ffffc3fffffffffff3f3fffffdfffffffffffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaaabad6f406fd7fffebfff93fd54ffd0bffeaaabffffd193fd54ffd0bffeaaabffffd193fd54ffd0bf6fd7ffac2f6e
  | 0, 1 => 0x268283d6b9d1b7ffd7fff9fffeaaabffffd1b7ffd7fff9ff4957fcf83e3e93fd54ffd0bf6fd7fffebfff6fd7fffebfff
  | 0, 2 => 0x93fd54ffd0bf27c3c3d6b9f94957fca82e2e268283d6b9d1b7ffd7ad696efeaaabffffd193fd54ad402e27c3c3d6b9f9
  | 0, 3 => 0x6e82abfebfd123030252b1b1e3333273b5b50155545290bf4957fcf83e3e27c3c38429686c02ab002f40feaaabffffd1
  | 0, 4 => 0x4957fcf83e3e27c3c3d6b9f96fd7ffac2f6e6b57fefabfbf63133272b5b58331107390b5902800014000ffffffad6f6e
  | 0, 5 => 0x92a800ffd091ffffffad6f6effffffad6f6e92a800ffd09127c3c3d6b9f9fffffffffffffeaaabffffd1ffbbbbfffff5
  | 0, 6 => 0x93fd54ffd0bf93fd54ffd0bfd83c3c294606dbfffcfffebf822000739091feaaabffffd193fd54ffd0bf6e82abfebfd1
  | 0, 7 => 0xb6a80307c1c16c02ab002f40eb77fefbbfbf01555400002e93fd54ffd0bf6fd7fffebfff6fd7fffebfffe2222273b591
  | 0, 8 => 0x1ccccd8c4a4acb77fcfbbebfeb77fefbbfbf268283d6b9d122020252b19127c3c3d6b9f9b7ffd7fff9ffffffffffffff
  | 0, 9 => 0x93fd54ffd0bf278383d6b9f1dbfffcfffebfffffffffffff6c02ab52bfd1ffffffffffffdbfffcfffebf4957fcf83e3e
  | 0, 10 => 0x4957fcf83e3e000000529091ffffffffffffb6a80357d1d14802a8f83e1001555400002effffffad6f6e6fd7fffebfff
  | 0, 11 => 0xd97d7c29462eb6a80357d1d127c3c3d6b9f927c3c3d6b9f927038352b9f101555400002e27c3c3d6b9f927d7d7d6b9ff
  | 0, 12 => 0x269697d6b9d727c3c3d6b9f96c02ab002f40916bc0d17838ffffffffffffffffffffffff4957fcf83e3e6d57ff002f6e
  | 0, 13 => 0x4957fcf83e3e93fd54ffd0bf03d554fe90bf4957fcfabebfb7ebc3fff9f96c02ab002f404957fcf83e3effffffad6f6e
  | 0, 14 => 0x92a800ffd09101555400002e27038352b9f101555400002e902800014000feaaabffffd1d83c3c294606feaaabffffd1
  | 0, 15 => 0x23575652b1bff3ff76fff5bfffffffffffff93fd54ffd0bf93fd54ffd0bf4957fcf83e3ee3333273b5b5daaaa8fffe91
  | 1, 0 => 0x6f03ab52bff1240283002940ffebebfffff993fd54ffd0bf0155545290bf6fd7fffebfffdbfffcfd7e3e4957fcfabebf
  | 1, 1 => 0x27c3c3d6b9f9feaaabffffd1d828282946004bc168d696b993fd54ffd0bf27c3c3d6b9f90301005290b1ffffffffffff
  | 1, 2 => 0x6d57fff83f7effffffffffff4802a8f83e104957fcaaaeaf27c3c3d6b9f927c3c3d6b9f9ffffffffffff4957fcf83e3e
  | 1, 3 => 0x6c02ab52bfd193fd54ffd0bf00000000000093fd54ffd0bf015554f8103e6fd7fffebfffffffffad6f6efeaaabfd7f50
  | 1, 4 => 0x4957fcf83e3ed97d7c29462effffffffffffe3333273b5b527d7d7d6b9ffe3333273b5b5000000000000d83c3c294606
  | 1, 5 => 0xb7ffd7fff9ff559b31747474ffffffffffff27d7d7d6b9ff6c02ab002f4027c3c3d6b9f9dbfffcad6e2effebebfffff9
  | 1, 6 => 0xfffffffffffffeaaabffffd1dbfffcad6e2e6fd7fffebfffb6a80307c1c1e3333273b5b5feaaabffffd193fd54ffd0bf
  | 1, 7 => 0xffffffffffff27c3c3d6b9f9e2666673b59beb77fea92f2e26028352b9d1b6aa83fff9d1dbfffcfffebf015554f8103e
  | 1, 8 => 0x6fd7fffebfff0143c0d03838b6a80307c1c1b7ffd7fff9ff03c140d690b9feaaabffffd1dbfffcfffebfb6aa83fff9d1
  | 1, 9 => 0xdbfffcfffebf27c3c3d6b9f9feaaabffffd1feaaabffffd193fd54ffd0bfffbbbbad6f644957fcf83e3e93fd54ffd0bf
  | 1, 10 => 0x93fd54ffd0bf27038352b9f127c3c3d6b9f9dbfffcfffebfd82828294600ffffffffffffe3333221252427c3c3d6b9f9
  | 1, 11 => 0x268283d6b9d1e33332212524ffffffffffffd8282829460026028352b9d1fffffffd7f7efffffffffffffeaaabad6f40
  | 1, 12 => 0xffebebfffff96d57ff002f6e4802a8f83e10b7ffd7fff9ff6fd7fffebfffb6aa83fff9d1ffffffffffffffababfffff1
  | 1, 13 => 0x27c3c3d6b9f9b6a803054140ea22aafbbf91000000000000e2222273b5914957fcf83e3effebebad6f68255557f8117e
  | 1, 14 => 0x27c3c3d6b9f9fffffffffffffeaaabffffd1ffffffffffff27d7d7d6b9ffdbfffcfffebf93fd54ad402e01555400002e
  | 1, 15 => 0x8331107390b5feaaabffffd1f3ff76ad652e4957fca82e2e8f3199739af54957fcf83e3e6c02ab002f40278383d6b9f1
  | 2, 0 => 0x4957fcf83e3e27830356b1f1e3333273b5b51ddddd8c4a6e03d554fe90bf27c3c3842968d8fc7cad460efeaaabffffd1
  | 2, 1 => 0xe7f3f3f7bdfd4957fca82e2eb7ffd7fff9ff03c140d690b90000005290914957fcf83e3effbbbbfffff5f3ff76fff5bf
  | 2, 2 => 0xeb77fefbbfbf411330703434dca8a9ad4e40b6a80307c1c110cc448c400affffffad6f6ee3777673b5bffb3f3e7bf7b7
  | 2, 3 => 0xb7ffd7fff9ff4957fcfabebf4957fcf83e3ef3ff76fff5bf4957fca82e2e01555400002e1088008c4000000000529091
  | 2, 4 => 0x529091cb77fcfbbebf7cceef8c6f4ad83c3c294606000000000000e3333273b5b52680030681c1feaaabffffd1
  | 2, 5 => 0xf7fff7fffdffffbbbbfffff5902800014000ee22ab73bfd1a3331273b1b5ef33bb73bff5e3333273b5b593fd54ffd0bf
  | 2, 6 => 0xffffffffffff1c88898c4a40ffffffffffff0000005290916d57fff83f7e4802a8002e00d83c3c294606ffffffad6f6e
  | 2, 7 => 0x1cc8c98c4a48fffffffffffff7bb3377f5f56c02ab002f4093fd54ffd0bf2343c2d2b9b900444400000a27c3c3d6b9f9
  | 2, 8 => 0x93fd54ffd0bfb7ebc3fff9f927c3c3d6b9f9d83c3c29460693fd54ffd0bf23131252b1b5ffffffffffffd83c3c294606
  | 2, 9 => 0xffffffffffffee22ab73bfd1e3232273b5b1ffffffffffff01555400002e000000529091ffffffad6f6eb7ffd7fff9ff
  | 2, 10 => 0x23434252b1b927d7d7d6b9ffffffffad6f6e1ccccd8c4a4a4957fca82e2e8375547390bfdcfcfdad4e4effffffffffff
  | 2, 11 => 0xe7f3f3f7bdfdfb3f3e7bf7b763032252b5b1fa2a2a7bf79137cfc7def9fb93b910ffd0b5e3333273b5b563133272b5b5
  | 2, 12 => 0x480028000600ffebebfffff9ffffffad6f6ef33b3273f5b5feaaabffffd16fd7fffebfff27d7d7d6b9ffffffffffffff
  | 2, 13 => 0x837554fb90bfffffffffffff480028000600ffffffad6f6e4957fcf83e3e6b57fefabfbf6002220025000c0089000a40
  | 2, 14 => 0xffffffffffff92a800ad4000ef33bb73bff514880104404000000052909114ccc58c484aeb333a73b7b5ffffffffffff
  | 2, 15 => 0xb3ff56fff1bfdbfffcfffebf5ddffdac6e6e4957fcf83e3e1ccccd8c4a4ac3333073b4b5ffffffffffff8331107390b5
  | 3, 0 => 0x4957fcfabebf902800014000ffffffad6f6e90fc54ad400e27d3d3d6b9fd27c3c3d6b9f9
  | 3, 1 => 0xef33bb73bff5ef77ff73bfff6fc3ebd6bff9eb373e7bb7b7eb33ba73bfb5eff7ffffbfff04c0c1840848b6a80307c1c1
  | 3, 2 => 0x93fd54ffd0bf01555400002effffffad6f6e0000000280816c02ab002f40ffffffffffff27d7d7d6b9fff33f367bf5b7
  | 3, 3 => 0xffebebfffff9f2aa22fff59123030252b1b1e3737273b5bd93fd54ffd0bfa3331273b1b5ffffffad6f6efeaaabad6f40
  | 3, 4 => 0xc0089000a40feaaabffffd141133072b4b5e3777673b5bfe3333273b5b593fd54fd503e6fc3ebd6bff9fb3b3a7bf7b5
  | 3, 5 => 0xe7333373b5f5ffffffad6f6ef3bb32fff5b5014140000028ffffffffffff93fd54ffd0bf1ccccd8c4a4a000000529091
  | 3, 6 => 0xfeaaabffffd1240003000140d83838294604933d147bd0b7000000000000fffffffffffffffbfbfffffdb6a80307c1c1
  | 3, 7 => 0x1ccccd8c4a4a000000529091ffffffad6f6ee3777673b5bfe3333273b5b5b6aa83d7f9d1e2222273b5918331107390b5
  | 3, 8 => 0xfeaaabffffd16fc3ebfebff9ffffffad6f6e27c3c3d6b9f9b7ffd7fff9ff0000000000000000005290918375547390bf
  | 3, 9 => 0x93fd54ffd0bf000000529091268283d6b9d12fc7cfdebbfb000000501010e3333273b5b5e733b373bdf5f7fff7fffdff
  | 3, 10 => 0xffffffffffff6c02ab002f4001555400002e93fd54ad402e000000529091240003000140feaaabffffd16c02ab002f40
  | 3, 11 => 0x6c02ab002f407c8aab8c6f404957fcf83e3e01555400002e11dd548c402ee2222273b59193fd54ffd0bfe3333273b5b5
  | 3, 12 => 0x6c02ab002f4063133272b5b54957fcfabebfd83c3c2946060cc4cd8c0a4a6fd7fffc3f7effffffffffffe2222273b591
  | 3, 13 => 0xffffffffffffd97ffca96e2e00444400000affffffffffff268283d6b9d127c3c3d6b9f9feaaabffffd18331107390b5
  | 3, 14 => 0x18cccc8c4a0adbfffcfffebf000000000000c3333073b4b5b6a80307c1c1fffffffd7f7e03d554fe90bf27c7c7d6b9fb
  | 3, 15 => 0xfbfffeffffbf8331107390b5001414000006eff7ffffbfff93fd54ffd0bf4957fcfabebf01555400002e6c02ab002f40
  | 4, 0 => 0xe3373673b5b7dbfffcad6e2ec3333073b4b54957fcf83e3e01111000002427d7d7feb9ffffffffad6f6e
  | 4, 1 => 0xcb77fcfbbebfffbbbbfffff5e37776fbb5bf0000000000001ccccd8c4a4ae3777673b5bf148801044040ffffffffffff
  | 4, 2 => 0xf2aa22fff591fffffffd7f7effababfffff1b3ff56fff1bf1ccccd8c4a4affebebfffff9903c14294006ffffffffffff
  | 4, 3 => 0x844cc880a0aeb33bafbbfb5fffffffd7f7effbbbbfffff56b57fefabfbf92a80007c081ffffffffffffffbbbbfffff5
  | 4, 4 => 0x48143c280606b6a80307c1c1ea22aafbbf91eb77fefbbfbffbfffeffffbff3bb32fff5b5fffffffffffffffffffd7f7e
  | 4, 5 => 0x4bd7fcfebebfffebebfffff9ffffffffffffdbfffcfd7e3ed3ff74fff4bff3ff76fff5bffffffffd7f7ef3ff76fff5bf
  | 4, 6 => 0xa22002038181ffffffffffffffffffffffff837554fb90bf93e940ffd0b9eb77fef93f3effebebfffff9ffffffffffff
  | 4, 7 => 0x93b910ffd0b503d554fe90bfffffffffffff93ffd4fff8bffffffffffffffffffffffffffffbfbfffffdffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 576 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 576 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 576 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 576 then wireAt i else 0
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
  | 5 => 58
  | 6 => 520
  | 7 => 256
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa4800e7f631abd6f52bed31f2cbf45aeff49053e71c7a0fe25fab27df81f6c4dbbf2451d68e1624ce68f9b0cb893f64c4e6c507b9f18b5cb7bf5769b65b6108b4761083aee2a8b5a7ad92a0a6e3c571a4f954bc9ce8635a988fad699809a333923eb6ba900612ba8d9298038aac42608608ee0180a0ca18808855d47d0fbb9278f29593769d114074ed017d69deff0b669c3056659f96cd653baaac5f136afc593d74ec53f8d3fa5355aada51de37f74aeb8d523caef2b4336c51602b38acfd180afcfb17b68ffe16be3c621161224609cd7dd007b26120061ec8a405c67d19015f293a00042b8d
  | 6, 0 => 0x1a7d95a81a5d572719b9c868199b9aa81987414b1916943218c510ff1848ced11807907d179512581784d0fd1780280516fb0aa116a36f17167e970115e9c5231560c54415197df214f39302149e7b5a149cfcf8146fd006146dd6781398b10a138fa7f9131cc8501317d7c612e6087512587603124c5a83106d9edf1050454c0ffb26fb0fc1a4240f39231c0dcbac3b0db0d3410d8687440c76b2fc0c4503120b163f130ae213d90a9129d40a5e03e80a5a9dcf0a22b85e0a0a89430995e033096402b709213d8508c07176080a58d50740f97806b6b959066209e805eea27605a617bc0524aa2c0434951c02e4ce8d013b890c00deecc100cc74db006237a8
  | 6, 1 => 0x3d7b1e3a3ca9a0453c378e453b5606a73a8d85f33a842e223a4ffc3c3a31a2f239e1a61938d4e1af3862798b36de1e2236b7087835ab7128342dc75f340c055d33d66160338dc01b3342e2e6333c765832f45bef317d6208313a78a130fa9789304644a52f89bd162eb1aa0b2ea6c05d2e80e4e22e346ced2ddb3bc92ce177942baf016a2b366719292c7c6e27ded55727c0bc972675e9362608ac4425c16ca2246ff36723b5113223a8da9423a42b1a22b82bf621fbdc2d21e14bf52112502420d3d932204bcc6a2014b8841f8294af1eea5bdd1ec9a2f71e97d0ad1e7df9bb1e586d1a1df6b6081d5790ab1d3b0f6a1cb701811bbefd001acafc521aaedd47
  | 6, 2 => 0x5e0cc5375dd275755c7f4a465c3029c65c2fca875c29e2115bc4aaa55b3dc6955ac80da45ac04dda5ab36b705aabee9959f16d3b59e1e4e4595aae74592638db589b9a1a58814a3c58720d47585b32aa581cef3257cc0cc356d50a275627b54e557b785e54feaba054aaacd3547454f752b7de0e51fc716d51b439c45199ffc251981ab9507c18da50042a014f5855754df67c844dda5d794db991244b3d20a54b34366b4ab096b749aef55f4940b5f647a969a64798997146b6d1e445f7656044e67cd944867775444fe8774424bde943a5743a436dc34d428f057f419ab8da4153f3053ff4e9a93fa021c53f47b0193f313b653ef14fff3e51fe3b3d9d81a7
  | 6, 3 => 0x7bb3936c7b901b097b5eaecb7acc2fde77a0ef12772dbff5772d50a8767b7133765f5228764d3db57618c00975985b987541984c74f651ad740bdf8c736c3eab73241c62730ae2ca71ae6c22715db15b715349d870ea26566ff14a9a6fb5626e6f9933846f630e776f46ef6c6ef5db166e73c30c6d89a1566d55df3e6d2e51f26c6f73a86c5be4026b6160226b09d96169904ec969742fbe6961d5b4693c5b7b6915364268a9c0876785dc5d66bc1b0d65505649653e573e652df3b564ef0a7e644c16fc63b3ba086383c832631e22566258019b61c65e3561b6be2f61b265a161113cc260804f1e5fced2ec5fc3552a5fbe902e5face2155f71edf25f0a84e1
  | 6, 4 => 0x9f20049d9e626cf09e464de59dccd3d09b535b409b3c76da9af07c7b9aa8ebcf9a5f456a99234a2d990e05fe98d0b39298548f0597e8032695fe324095c9546a95bdb7e2952250039508b3e094eb372494e7b02b947f003c94759ec393f233f192d67fed92c42ceb92ba60e292a80de091d7069f9166f956902d5b0c90113c01900f764d8f92ad8e8d3569708cf107ab8ce6acb38c83f89b8c51b90d8c0b847c8b34a47b8b3305c98afce0bc8ae0c1b18a36ce648a008a59883db46386fb3267868e67f08655f82c863a31538478c23d83a89c888377463b820143b280d7cbd1801b2c617fb988fb7f4d8c4d7eed42a27eb41dca7d9e80da7cacf5f97c6b304c
  | 6, 5 => 0xbe50368bbd15572dbcf93822bcdd587fbbf2accdbbf07120bb67b744bafd75fcba991f48ba0e68efb9653685b80fdac9b749d50ab72db5ffb6187b80b5b5d604b502db71b4d6adbcb40a363cb2a179deb23cb867b2368c45b1c9a275b0b62913b0041179b000d2d2afedb434aee36e06aedc9593aeb1faadae129a99adf67b8eadee4a0cadbe4b00adac92cbad2b3e7bacc407ebaca39ab9ac191658aa4ba25ea9dbad5ca9c96fcaa89a1b07a88ad9f0a85cec60a7eb8b52a63ffba9a5ae1eb4a59e3740a59a5c9ea56dac4ea45d7abba4333b0ba413b9c7a3773edca334fe9fa3235a76a19076c3a143d813a090e939a074b5ca9fdf0d1f9fcde4ff9fbbdaa8
  | 6, 6 => 0xdb2c04c2db0fe5b7da5c56bcda3d7edcd9a8cf76d96a2915d8ec8c0ad8cca263d8b666fdd847802cd83c1955d7bf8d9ad5b5c953d5ae2676d4b4b8a8d43a869fd3ca8f6fd1793065d148d45ad14882dcd11f6974d0c799fdcfd82b8bce889795ce766a17ce12a4a5cdb603e9cdaeeba2cd8ac59ccb5b9707cb0bb8d7cad5cd5ccab8acd7ca523962c978dbe5c9581d45c8c510c0c83f717cc7dce7d7c75463afc6fd772ac6fa342cc5867703c563420fc4c74f8ec406c3f6c3fc8378c3cecc72c3b8384fc3a49482c369c7e8c32a1f31c3248b03c204666bc1c565cdc19cda02c0eb8503c0c5fa01c060a091c0448186bff74d00bf92bc18bebd2cbbbe69df7c
  | 6, 7 => 0xfccebbc2fc961bd4fc89bda6fc697111fc02cecffbeafeb8fba0428cfb7093b6fb1a918afad3ffe0fa1b5c1bf997bd61f904a915f8fd18b4f6f07e03f65e2a99f60fba4bf5ece40cf5a51193f5669d9df4e87bcaf46154b6f353e2dff322257ff2f600f9f21f4530f1bc0bc8f0cfaa24ef8cabc4ef697676ef484194ef1e0be6eef7578fed7595abed36436aecdb2a90ecbf0b85ebb2e6e3eb03f5d0e92b2b22e92497e1e74afc48e6deae5ee6527f1ce59a4bdce50e62f6e4d69ac5e3e26edde1e260f1e16de63de15d3e31e1471e0be0b0c46fe03c95e6dfd42396dfbd870fdece8b76de81e920de3480bcdd9e38b0dd9dbfbfdcbda979dc0a71e8dbe1a6e5
  | 6, 8 => 0xffbc9c1dff3838bffee3c363febbdd1afd93ab53fd5cace3fd2b3ebafcf71076
  | 7, 0 => 0x4488eff6417604ab403d8a8a401f2b8a3e22f7d83d084ce73c5cd0913b9517d93b8c25f939dbea5037b083fa376a4f693661bf2534d1c21a329731d9313507a63092a0e2307681d72e10e0672d5b5aee2cfda1512cf45da32955dcb1292e66d928f2496d28f185fd2370825c22f2b3902232fccd21da3c202075d0ad200eb3ab1c91f0b51c75d1aa1ac1d9641a28899f19e4b47719b15e681983ef5b19728323196926bf194d07b418bc18ae189246be17c2485d17722258159b56a613ec0a3313cb5eb411f546a60e62c7b30d31a8270c11c00d09c8d28f08012779069778ef064069db0626d8910544cdf60346c6ec02f5fddb0296fcee0122554d002f4827
  | 7, 1 => 0x87263362868acfaf8547b55084d2c175842625b5834aeb7f8302b3d682e694cb8130b34b80b18522804dee4d7f2d59fd7ac3e1087a5ac63378e9908978ba6f2e789d435776abcfae75a33707723042997128b4976f1f7e7a6cb455396bbf6b7e6bb76e036941528868f8c50e6874221a686021f668364bbd67e36ec267ce1d7a679b211f6768e1916722ad00664a2e4d6640f86d62a89ff7628c80ec62125aeb5fecffb25eec2d245db7a25f5ab5abb157c4634856713ef9563a3637560409b254bb116252652dd5516466394f85907a4f2308104e31041e4e14e5134c9baf514b36c4a049c137dd470ecdb246f3f1d645d1eda144efaef644d38feb448b5842
  | 7, 2 => 0xc629c73fc5ca4838c54d108ec483f80ec43bc065c41fa15ac3827a75c169a7a0c0a94172c09467eac08d2267c08ae272c0701b3dbc327097ba47a138ba2b822db7aa7e56b5c668b8b4800872b275c1e6b19e29acafe37ca7af99e6ccadf473f8ab7128a0ab5d1858aa7319c3aa6baa8ba8a1ee20a837e8f9a77db8c7a749c9a5a6bea662a6bb5e7fa50f6f2da4fa95a5a3dc3944a103dc80a0e18795a0c5688aa07a6a93a06d97749eadcef39ca6bdbc9c0a3ca09bea8a5f9b0e75849a31aaa69a2c967399d4553f98fd6fd79839f57d967edfc8956af0e49437159c941af6919353153f92a935379244de83924276378ff96af68f0950aa8c8c40a78b2532c5
  | 7, 3 => 0xff33d146ff047dfbfee14d72febb539efe971ab2fdcf547afd1304b1fbadfa39fba0a51cfaa3a2ccfa34bf9ef9554771f9392866f8a2ddc1f75ba0adf542c7dcf303c3f4f2c3d571f29bf981f27fda76efb5a3deef9984d3eee8ad45ee9b0dd6ec58a0dbec3c81d0ea5d0618e9e3dfc4e8ce564ce8a202a5e7baf5ffe5f93c5de45de151e4386609e399ff01e23ce90fe23775cde1f09bdde1edd638e006d2d7df3cc41edf1b03fdde7c5035dccedae9dc851221dc5b1b28dc1c8248db7c6105db4ac3addb27b5cbda5e734eda49f4c9da067d68d916e5cfd80e38fad7c3a15ed702273cd2925225d0bc3a17d07dc621ce16f6e3cdc54d36c8357a45c68acfd0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 5, 1 => 0x0
  | 6, 0 => 0x4a00118440211941
  | 6, 1 => 0x4405068009290125
  | 6, 2 => 0x8948290106018050
  | 6, 3 => 0x4080102046458555
  | 6, 4 => 0x204015020404984
  | 6, 5 => 0x5a18008801a14841
  | 6, 6 => 0x1052410840105912
  | 6, 7 => 0x6568101100880252
  | 6, 8 => 0x1410104111468114
  | 6, 9 => 0x41180186818a0020
  | 6, 10 => 0x55401494500000
  | 6, 11 => 0x4160190584264000
  | 6, 12 => 0x1450610a40800846
  | 6, 13 => 0x10a1220280111
  | 6, 14 => 0x810412942164142
  | 6, 15 => 0x100151420402a00
  | 6, 16 => 0x5091
  | 7, 0 => 0x5288519140520458
  | 7, 1 => 0x1126001256024581
  | 7, 2 => 0x4181a152a51402a1
  | 7, 3 => 0x8285196201842406
  | 7, 4 => 0x8040508414050086
  | 7, 5 => 0x285101a080980520
  | 7, 6 => 0x80482aa869561016
  | 7, 7 => 0x980a80625505149
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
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
private theorem z4_80 : ∀ i, 80 ≤ i → i < 90 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 80 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 90 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80)))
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
private theorem z5_720 : ∀ i, 720 ≤ i → i < 729 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 720 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 729 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352))))) (range_split (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432))) (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split z5_496 (range_split z5_512 z5_528)))) (range_split (range_split (range_split z5_544 (range_split z5_560 z5_576)) (range_split z5_592 (range_split z5_608 z5_624))) (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split z5_688 (range_split z5_704 z5_720))))))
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
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1750 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1744 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1750 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split z6_928 (range_split z6_944 z6_960))) (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072)))) (range_split (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296))))) (range_split (range_split (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408))) (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split (range_split z6_1472 z6_1488) (range_split z6_1504 z6_1520)))) (range_split (range_split (range_split z6_1536 (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632))) (range_split (range_split z6_1648 (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)))))))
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
private theorem z7_816 : ∀ i, 816 ≤ i → i < 823 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 816 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 823 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))))))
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
private theorem z8_48 : ∀ i, 48 ≤ i → i < 49 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 49 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18445882058875076608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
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
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_101494__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_101494__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282264320158522495125179974438354944 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![6, 0, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340266465553899161907897533393323163648 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18445882058875076608 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_101494__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_101494__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (52 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (27 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_101494__k11_aux
theorem PEqualNP.Outside.V_meta_101494__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320158522495125179974438354944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282264320158522495125179974438354944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_101494__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_101494__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
