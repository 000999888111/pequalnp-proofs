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

namespace PEqualNP.Outside.V_meta_128322__k11_aux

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

end PEqualNP.Outside.V_meta_128322__k11_aux

namespace PEqualNP.Outside.V_meta_128322__k11_aux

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

end PEqualNP.Outside.V_meta_128322__k11_aux

namespace PEqualNP.Outside.V_meta_128322__k11_aux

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

end PEqualNP.Outside.V_meta_128322__k11_aux

namespace PEqualNP.Outside.V_meta_128322__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_128322__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_128322__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_128322__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_128322__k11_aux.BaseMask_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x555500ff555500ff555500ff555500ff555500ff555500ff555500ff555500ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff33ff00ff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x5058f8f05058f8f05058f8f05058f8f05058f8f05058f8f05058f8f05058f8f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x115588ff115588ff115588ff115588ff115588ff115588ff115588ff115588ff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x505000f0505000f0505000f0505000f0505000f0505000f0505000f0505000f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x30f000f030f000f030f000f030f000f030f000f030f000f030f000f030f000f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x105888f0105888f0105888f0105888f0105888f0105888f0105888f0105888f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (17, 1), (8, 24), (17, 16), (25, 24)]
def r1sG : List Nat := [8, 9, 17, 8, 17, 25]
def r2sG : List Nat := [0, 1, 1, 24, 16, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf19af2b5e0be1cc3da2724dfc1fdaca6c0299e3da1488645
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000303030000c000f03000040404070003008080808000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x22e7113d09c34e266883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd3f53426bd8b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x385f8e68187
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (8, 24), (26, 18), (26, 24)]
def r1sG : List Nat := [8, 10, 8, 26, 26]
def r2sG : List Nat := [0, 2, 24, 18, 24]
def mpG : Nat := 0x1f
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

namespace S_28
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (8, 24), (20, 16), (28, 24)]
def r1sG : List Nat := [4, 8, 8, 20, 28]
def r2sG : List Nat := [0, 0, 24, 16, 24]
def mpG : Nat := 0x1f
def pool6G : List Nat := [30907054424064]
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
  | 0, 0 => 0x62d9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

namespace S_23
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (17, 1), (6, 2), (19, 3), (5, 7), (6, 7), (23, 7), (17, 16), (20, 16), (19, 18), (22, 18)]
def r1sG : List Nat := [4, 5, 17, 6, 19, 5, 6, 23, 17, 20, 19, 22]
def r2sG : List Nat := [0, 1, 1, 2, 3, 7, 7, 7, 16, 16, 18, 18]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf51379f65332ada1
  | 4, 0 => 0xd3bc31ecc57cd5f7b98739f5a7c90e058a1670c087f6a35c70ab5b18435130c221d5ddca
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffc000c0aa00aaff0000aa0088f000f0aa0000880088
  | 0, 1 => 0x3300330f000f550055ff00cccc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x42332103
  | 4, 0, 0 => 0x285144250442854425c4485b4428a4942542857442654
  | 5, 0, 0 => 0x42854
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6b8c85b6f94594aeb594490
  | 0, 1 => 0x327514a49fdccd8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0e00f6f000f00e00000f0
  | 0, 1 => 0x307f1ff09ff8cf8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (17, 1), (10, 2), (19, 3), (8, 24), (9, 11), (10, 11), (27, 11), (17, 16), (19, 18), (26, 18), (25, 24), (26, 24)]
def r1sG : List Nat := [8, 9, 17, 10, 19, 8, 9, 10, 27, 17, 19, 26, 25, 26]
def r2sG : List Nat := [0, 1, 1, 2, 3, 24, 11, 11, 11, 16, 18, 18, 24, 24]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 7
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63e079c4b9c1bc9e2aadb2047621b3afde205d852e06d8a0f2
  | 5, 0 => 0xe0c836d4dfc185117ca810b76a5fbd6e5ca6efbe39a06135256ff9442543baa61a9db4f6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f00f000000f0a0000f000f00c0c0c0ca0a0a0a00f000f0000f0f
  | 0, 1 => 0xf0f0a0af0a0f0a5050505f0f0000c0f0c0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x93a149482443a0498214763245432432104
  | 5, 0, 0 => 0xc943259432059432150932149463250432049b43250943a4794325
  | 6, 0, 0 => 0x94324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff900fc539ebb66175618500eb
  | 0, 1 => 0x3f56fffe8a9fc52f9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff83020c0831e037601d6387c1df
  | 0, 1 => 0x3ff6c7dbe29f880fdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 4 => 14
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd5474334cb9141e8c8c35970ae28ec0e9d277db19ad1e5af86753f207b8303835128d93e4ac3a74a3734731c366700bb24ecb6e61978a7c2
  | 5, 0 => 0xfe59022bde06fcd5c60a764cae4ac3c69dfa85c59d824dfa9d277db17ce430df6a603d98551e2d114dec47600650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000a10000001021000000085100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1d24c55c688
  | 5, 0 => 0x124925b259
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_25

theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 24, 26)] (by decide +kernel) (by decide +kernel) low_28

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (5, 1), (9, 1), (17, 1), (6, 2), (10, 2), (19, 3), (5, 7), (6, 7), (23, 7), (8, 24), (9, 11), (10, 11), (27, 11), (13, 15), (14, 15), (31, 15), (17, 16), (20, 16), (19, 18), (22, 18), (26, 18), (25, 24), (26, 24), (28, 24)]
def r1sG : List Nat := [4, 8, 5, 9, 17, 6, 10, 19, 5, 6, 23, 8, 9, 10, 27, 13, 14, 31, 17, 20, 19, 22, 26, 25, 26, 28]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 3, 7, 7, 7, 24, 11, 11, 11, 15, 15, 15, 16, 16, 18, 18, 18, 24, 24, 24]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 4
  | 4 => 99
  | 5 => 1025
  | 6 => 1623
  | 7 => 420
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf399885db5733649c2f91930729e9fd
  | 4, 0 => 0xa390d3c9a132df65a0b62ef5a04c9b77a02dfb4e9d46a8de9bfea9d89b841f3d964af02794c349b490f90b288ee068048ca2acb28c119bfb88cd99dd84bf5e53834718b282ec8c067ba7ea467b1be02577025643709bd0dd704f3b176e652f376d4b69ee67b558e766c118e065addd625cfa21585b923130595a7d03587a184b57b5aaca54dcdf7851a85c1c4c46646c488bb5624807eea6476757a0466bab57428fbbad4192904741062031406d3f9d3faa4685364de372363886fb33f7093030b997d02f666ba220eff1781f0578451da87274184cc048167ea17a102187bb1012e1390f01de670da24b8b0c9143c50997e3af08d213dc080a0a080478f36f
  | 4, 1 => 0xfe07b8cbfd35b4d9fcbb007df8f21d53f79d051cf6e77bc0f6bc413cf4b9d3aff17cbff1f050ab58eb80c4a4e9a4c0b1dfdf25b1d964ca10d4deb85dd383ffedd272f827d26f9b85d20d06bcce6454a6cb07806eca093fdec43490eec37470b5bfd737e2b9fa86f5b950df10b83061dab40b1fdbb1fbac60af70343dae7216c9ac00789babb24a57aa04a7d0
  | 5, 0 => 0x10182b850fa18da80f6b85110ef1df6b0e2932040da567fd0d97099b0d8a68940d8008e20d71b4850d1639dd0cfc36010ced55af0ce849070c79c7e50c5feb820bd99faf0baf0e790b9b908c0b04b19c0af493e30aa4c6450a094c2509cff4d30964c27809615530095732a6091547a7090bf6f308b7e6630873633a08647e7c084b891b080a0a0807dc3e880783f05306f9024206a67d73069ee348066c338406601e1f063056a0054ff1da048243ad0458d0d703f4796203e80a0603d1c14503a9abe6038ee03e036c9cd0031d95f802c2d7870254048602205a8a01c4e5f901c11a8a00fb41dd00ecf65400bdace700583f6c005412270024a3590014923a
  | 5, 1 => 0x2229e1402208fb2621d2fd9821911299218832a3216e13d8211d62f72119fdf020b4fce120719d2d1ffdf7ab1f277f351de4b8f21d9e8ce81d85073f1d4784ef1cf5816e1cbf7c521c7237e61c217c871bf1425d1be4d0ad1b8521741b8460f61b1c9f491b08513e1abfaf4b1a3340901a1fd7d41973deee18e2dfc61896417618541d751808b74c17af69801773434c1755f98c16d9f66316befe5e16b6fca0165845ba1610fd3815c6fd6415bd3e8915ab7c001592b94a1592822914f9e42514a22a651496c09013f3514f13c1738713b000501393dc55133b76641278d2a51192a17f116e2d0c116b35d5115068d2114c03a01127663010e0d8461078bbb5
  | 5, 2 => 0x2d90a7812d6a81ad2d36d6a52ca7ac082c6f1c412c4d89152c123da02bffd1ae2bf5c7252bc135dc2b9c00ba2b8b1f332b4eb6922b41350a2b23f9292b0200902ae9b5832ac015912a2d7f0a2a003ab529e0a4ac29d5eabc2995f0a62942eb482908c2e828a41c04287630ce28142b2927b9bfe127a524962720742627076f982706555b26cbd55126b5479226559cc7263faa6b2631b94125f1a8ef2570493a254998952540c7e1252e722e24cc34c124c4613f24b9253a24855d5024698b082467f9322455d349244e9dae23e4607c23da19db23ca467823aaa9c5237cfa752335c90b232430f9231d48c2230b9f9823047dae23021e0322db5dc3229d2d04
  | 5, 3 => 0x3b71a7823b46eb223b41b1263b402e9a3b1d5e643af23d9f3ab48d493a8658bf3a701a5c39f4642e39dc0b803978e33e396a36ff392a8feb38b6725738aaf8683844b75637e1254e37c305fe37bbec96379010fc374d877a373d77fa370dcaac36c2aea635fb64ee35e8b1ff35aea99f358895773547be8734fbcd17349643e53490134f33ecb4c733d3238f33485427333aa94a3333839c32fc675632d5f4643248e3cb3242ffcb3242f22d31e9092331c8fb23318e08a8317c0cbe3179ce2d3126cafb30e6f81530d9c37930bd84fd3081f706300199012fbe7f8f2f8f77aa2f6a1e862f4762a62e84b78e2e3a54952e1f57362dc7b2da2db9676b2dac6cac
  | 5, 4 => 0x4c536ece4c1169f24b3d765b4af6983a4ac659724a43533e4925923248ed336a48db7cc648c0c43d48b833dc4883b3aa48654d2c484fa52e47a13c5047998099471a819f46c07aba46b15fed466810d145d15260459b7a374570bdd7456df0c245662dba449e1dc7440b57ea43edc2e14393fe124391a898434cf8464344a080432577e3430beae842b763ab42235cc841d6c1684182401c40daec3140d8701d408a7f22406d3f9d3ff1a0cf3fd23da13fa41d833f919f6a3e617cfd3e55815e3e44a2c83dd9018d3dc081443db6c2693db541273d8c06093d88b0413d6c83ae3d5b47813d4c98053d1de9413d195c823ce5c8fd3cb8897a3ca3ddfe3ba47ae1
  | 5, 5 => 0x5e2e0e305e0bbb295dd2d6275d9683215d7d661d5cf12d0f5c1a4c9c5bdfb6c45bbc31685ba779ab5b1455405aa0678d5a9257435a1ef8145a0bbab859912f96595b8bde5921ea2958dbdd645899c28e586a6a97580ab8e457fe800357f768c457954a125789017f573b3447573a856456f8fd8156cdc5f756c06dba56af85df56872d2d567b1d0e560ad31955feb254557713f1553aeae7552922f6545c113e53f9558e53ab5f4c532c05ed52e3179452663e8052418ad1522702ea51acec745168594c512afc2d511274c2510dd06c5059e1f7504dfdf04fcdd02f4fb974494fa2a9644f66a4964efa78fa4ecf27324e6509ec4d7e9f5a4d5e99354cc3e1c3
  | 5, 6 => 0x706c9d2d705c787f7055a6937025f9456e7347406e45a8aa6e283e156e03bdab6ddbd9a56d99eea66d84d40f6d8218fb6d681b736d36fcf56ceedf076cecf2696be74ebe6be746c16b7bbe006b4353026b1efbc36b0137bc6a943b576a103ce069d98ebb696c0435692c342068d9e0dc68d470116828421267f7537c6731d34c67112e54668425db664f053e65d4683765c6e9d265ab117f657d9758656f67286531747864d6387b63ec75bd63caff4162ffd8f462fed65162cb7f0c62a8f91c62a40f5362868bef623fef22618e5f67617f6538613af93760ba38e2606d22ad6068f6425f7184e85f1e89c15ef3cd615eedaad75ecc106a5e741ee75e5c84d0
  | 5, 7 => 0x81d2620381c7124281b1c4aa81a4b252815a9023813aa7c1813992ac80f3cb4e800b53547f59f8a47f1653067e64566d7e39b57a7e35cece7e0dcee87da7dd7d7ca9d7317c7656dd7c5ccf197c3c362b7c2ab3557c21be9a7be23f117bdb30b07bd7c6747ba55ee27b9fb0957ad8370e7a5e639f798782fc79581082793a55e579235c5a78c91c8278b82d0377e258e07787f02f7705ef1f76c883777695e8f6768c9d2c764ab22d763c43c87632064a7577ef4475611ce674f517be74db0c8874c6dd25744528507401162c73cbfe8f73927135739112747365438372d9c17d729fc18471b7c0e971b47ce971b2e8287198ee1771668bee7136f29170ea0848
  | 5, 8 => 0x933207f092beddfd92b80e2c9210227391d5f12e9081c9019068a7f08fe254ef8fd2cf1d8fcfda2d8f0394138ef4ecc38ee76ad98eba78e58e9592528e7f07338e37eec18d99c66d8d4214468d269c7a8d23d42e8d1fcca98c6ec4c88b8f48c58b85b5598a3c37698a2dd0fb8a088b1089fd5c6289d2bbb889c6a011897748ea895b9ecf88b5d92088a07a2f888c663488238e818818fd1d88117349880bb3fb8714730c86ef123286d956a286ce30bd8616f7b38515425e8509121984ef4291847e4922841779a383a0fd8b8369bc8183631977835f406d835e7703833ef0f5833e361f82f626bf82eb140782ce9aee82520a798226edf582101f7a8208e411
  | 5, 9 => 0xa3632d56a346fbc2a2825281a237d064a19e0fe5a1714abba160c469a15c24e6a14070aba11d0ff1a10e33eba0e64d7ba0d4b6e3a0b1b0e3a057ea23a03fbf3fa01f9160a00cfebf9fa0826f9f6968aa9f1dc85a9f0591119ef4cfa09ee9bdb69eb332a99e8795c19e86210c9e44360d9e1237cd9deea9fc9dc496719db3cf1e9d71d3709cf1ca2d9c41b5c89baf86949b9b1f3b9b30c0529af35b7a9ac1e6ba9abfa8a09a5599709a5327d09a0787bf99d85f8199c5a129998a53a498e4ffa798c498b998b3c21598463ad398149be09805d97097d9446b97810609974e865d9672576c958ef14894790953939b942c938d660b936ff06a93618f09934848c6
  | 5, 10 => 0xb1110a3eb102f88cb0edc154b0b0bd70b08ac90aafe6ce8baf04ae56ae88cb46ae56e6f1ae3abf69ae1d32b0ad8ba58ead7c86e4ad3d7be0ad2e0a3fac8d00f3ac413a53ac031623abf1f016abec3d93ab8bf93aab87eba6ab78e691ab69660dab634061ab047d3eaaa49eefaa8b7b4caa83bdacaa784f6ca9e72701a9ddd524a9a28f8ca999ef87a90bd3f1a8f15e3ca8ed19b9a89192dea88303e7a7cb2845a7ab40e0a73514b6a7169ec0a70e019ca6bd876fa69f2096a69a4794a6561068a651ab36a6272335a5e43f36a5cfd7dda508c4e3a4ea2731a49c8c64a49431f8a492c0b4a470664da46ad70ea4599ddaa44b742ca40829e8a3dd0af1a3bea633
  | 5, 11 => 0xc07ccbabc0545e28bfede864bfabfd65bf77822abf2a6dd4be85c198bd59acffbd427f0cbd3036b2bd23942dbc2fe1a6bbd01048bba69d06bb799c2dbb660755bb58f35fbb3f1c8ebb08f0e6baf6ae0fbab861ddbaaaa033ba8676c9ba60fd00ba0e9a90ba09d52db9d2c552b9ce9e00b9bb4911b991e285b98f776bb964ed6cb87d3260b858f19fb840030bb82c1a86b715ab72b70fe9f1b703a494b6e54a9bb6a94bc1b6947779b6722b30b648fef3b637cec5b5ef8a32b5ceda6fb5c0b1dcb5be9fb0b532ba70b520205ab41bdfa3b3f66243b3e78bd4b3c53155b363bd5ab2ea6088b2da9c5eb293d903b27c7644b25db9e8b24b8137b16b6311b14063ab
  | 5, 12 => 0xd38918fcd2e365dfd219c2a3d1363509d1196db4d06c75aed03826a5cffea1f3cf8c0055cf38e708cf281064ceba40f2ce88ea2fce779a4ccde48288cd669464cd59b76ecd4fbe42ccf6fa82cce6cce4cce3ab11cc95b892cc79bda2cbbe5bf1cb895779cb4ccc3bcb3a31e6ca60284fca4d3dfdc8e5fd0fc82319cbc8020eecc7a57e4ec759dfddc74e8b61c7421fccc6ec962ac6dcf63fc6da0f2ec5db55a8c593964dc58cafadc584578fc52ec734c522b47dc4a6eae9c3a3eb40c3911ed4c34089a2c3263c69c2dd4d63c2b00334c2ab1ddec29d19abc2702943c23c1153c22a95e4c219783bc1d37b7cc1c81e61c1a9de49c1a78697c18b6c1cc10d5dd0
  | 5, 13 => 0xe1c98c7ee1bcb5e9e18e96b8e168b24ee13c2d0be13b1b31e13a8640e12c5eb4e0f7b15de0bd28d2e05b7550e05258b6e0353db1e02e4783dffc3fd0dfd5b608dfd0100edfc7c81cdf58fa7adf29f635df26441ddef088b3deb23f92dea2441cde61ce18de0354d9ddf132b7dd8c372add7f0300dd68f35bdd2c9a9cdd0909dddcc5c1bedc95a7b9dc59dbcedb962947db4ffefddb241218da7e14efda7bd726d9c0b8f7d9923677d93d8c2ad87ba762d82b1f79d79c2ba9d7490772d706628fd6fd6636d6f65520d6aa4e72d6814d0ed6790760d676166ad55fca90d53c3910d4e5d36cd4974700d48d3964d473e50ed42ae34bd4127f0bd3ebdf9fd3dad999
  | 5, 14 => 0xf0466381effdd97defe1ef17efd5a908efb31efeef8a59c9ef488030ef40d100ef23cd1aeedb8b61ee7692a1ee4b7269ee14ade1edf07f29ede184faedd4a95dedd2c2e2ed4c62e3ed2e9edced2d6708ed0a77e4ed08c5c8ed06bb5decc1a277ecb8ff92ec84ea3aebd2c13deb93a23deb366f15eabfec32ea73c595ea5037cbe9c1cc33e9a88f7de974a92ce96619f7e90d94c9e8fefd24e8d8a2dbe8b330e6e87c6c5ee843cbaee7b4b1fae79ef66ae798f3a1e79833b3e6ff1759e6d2c7c3e69633dde5685191e55f14b4e5295faee4db8412e4b7f648e4af0db8e49402efe4798493e434ae4fe4177529e3fa0f9be3d432c5e3bbc687e3280611e2a130b4
  | 5, 15 => 0xff09babbfeef2228fed73e51febc9428feab7255fea3bdfdfe5c18e7fe4fc883fe3d3118fe21f596fd5014b5fcfb9901fcd53630fc881907fc4fa3f7fc2f8feefbf36392fb23c4e2fb05cb7ffae1d9e3fac74ef9faa55382fa555dbcfa4d8b0bfa0a61aaf9dbe011f9b4d7f1f94ee686f91b295bf8b0cc8af89ee433f8496683f76a0e2bf7691d32f763577ef6c8ac77f6696d95f663ab68f5facdf2f5d6a957f58b835ff52020ecf516d0e4f4f07e62f4bd1c39f4772c7ef40edca8f3eb4ccdf35a6de9f333b5c6f2e488d0f2d3848ef2b12500f2830db3f27cdb11f259ac2ff22f3d77f22eb8f4f1d1cca8f196aa6ff17c41b5f0e16846f0bd806af046b8ea
  | 5, 16 => 0xffa2a32d
  | 6, 0 => 0x9c74d5109c39a78090bf6f3090b6c480904989008d8769f08beeedb08bd84eb089f8e90087b99ec0871e9ba08543588082f08e2080ea58f07909dff0752e6ef074d60e107073fc506efd96a06eb4e7b06c6516106a9defe067813d806525fae0642b826063034fb06289bd1060de89705b5a65105587d840546449e05346cec0532dce4051c01440504599f04987103048f49570484ac0e043c24ca04362bd2042f0bce042ea1fe0407a18803c6217203c1d05603bef12303acc9ec0367ee9f033771d5032912c4030ef44a030457fa02d39cd502b3f8ad025ffa9d01fab9ea01c0ae8f019c5a75017db7bb0145c582012e0fde00fbf8c200dfd255001d64ce
  | 6, 1 => 0x1337f3411309aa7e12b1dacc12a81bdc12864391123fed9d1233ad231210f72a11f92a8611c976d111b0f6881172c5c9113bf867111ab21910f82fb010f0241610d02a8710af3b90108c470f1008f6b610031d4d0fe263470f8fa2030f8d191e0f67519f0f4735f20f347ce20f0a69570f054af30eb9470e0ea27fb80e7e97d60e2932040df4d7b40d94723f0d5e3aea0d1bbc8c0d02b7ca0ceb28720cd399c30c94b33f0c5fb18f0c57b3560c3ac9150c14f5d50bf46c9c0be223f90bc8767e0b8848780b768e190b5954f30b4b2d6b0b04c0d00afd82840aea6c850ad9dba80acb1e670ac433dc0ab2c1070a8ea0600a6110d40a2eeead0a09a33009f76080
  | 6, 2 => 0x1d037c301cd1c9521c9469691c6b95021c6200b61c401a721c3abc151c2455471bd0cad71b9dc5711b8933b41b8521741b6f9ca41b578f6c1b3ab03e1b13165d1ae126f51aa6397b1a4c1fca1a14691b1a0e1e011a017b3719cce36a19c0731a1995ae56193517d318f67cb61890669918035a5517f89e0017e28e2a17d8bf0b1761b854175b5c7a17273acf171bb45e16dbe4e816d439ea16913a86167f967115fd83de15b639331572a7d61542f2b815397972152a45d11523aed814e17f6b14d97ee714a74cdf149d8c76148d04a9144dd2371434b78c141be86d141bd5751417c3721406f3c513f6e81613f0992913eda60c139bd2e7137692ce1359a394
  | 6, 3 => 0x24daf21d24d6feba24d52ca624a93af3248b0cbc24818a182467f932243c5d79243665a4243602792401b1b123e8e29223df3a6623c3e23b23ab5ea223941154236f82752360bd6d2352eb7d22f7a82222b7764922a99ccf226849532243e26922262aa02221f285221a68b1220d77ad21c51df821bc96ca218ecfe321690c5a215f04ed215b2480212175372115b8de21109d8a2107de2720efd0ef20df8a3820ade5f02075e4d5202bc0f720212b091fe97d201fc5c33c1fbf2e5a1fbc84251fa0c2631f33bf081ef2cb391ebd8cb71e91d2b11e69702e1e50a10f1e43dc321e2ba0b81e1fd7b91de4b8f21d85073f1d7d509c1d65457d1d58128c1d39514a
  | 6, 4 => 0x2e9e43aa2e9a8ca62e71161b2e6566102e440af22e3ae20c2e322e792e2fcfe22e0b8d202de0f8792da5b6192da2906d2d7ff8962d6a81ad2d5201642d36d6a52d2c60c42d2a35522d24ee4e2d13d0a52cfb8f1f2cde55712c4ec3cc2c2b7ae22c0bd98a2c0031742bf9d69a2beef5472be6697f2bbf75e62ba71cdc2b9b68322b8bef982b7976c32b7961da2b4eb6922aeb8bb02ae9b5832ae840ce2ac7ba1e2ab6a8f62aa655cf2a7333a029c3318f297ffbfb2921530728c7924328a8ac5c289e87ba27dc23ec27ba270627b9bfe1279c250d27953554273f8b9d272a3a10271440af26cf288c26b54792267c5f2426713e11261ab9cd25b71e3c256f68e0
  | 6, 5 => 0x38eb64a038d448ec388fb776387dca3e38584ab238386ec03824e1f737e1254e37c560233764d5a937540943371ea65236fd189536920d293691b31d364959493646b8aa36348a50362c6c3636099562359c7ee4356747933536b9323515855534fa32fb34eccfe034e36e3934d8e965348c46db3482e1623466de1434637c9f3435e7d833eec38a33a3cea333752c433353134433423e763315315032fc675632d0437e32c4a247327696f4326dc000325ff7083248e3cb31faa9a731efdee731a41b0d31a1edec319386a4316d73a8310ccc4f30e4b5d730c1ffdc30b117c6309912702fd269712f85b4322f7e16752f541d1e2f4c3cfd2f2115aa2ec60242
  | 6, 6 => 0x445f6f7a441f3da1433e5672433914d24315d1d5430e50b54309018e42f73de342973adb423dd65e41f7bea041f0a53841d898944182401c41790f1f41735fca4116bd6b40b2036a40a33cfc409afff04064de823ff7a8783fe00d1e3fd9bb9f3fd137863fa373bf3f7076a03f40ca6a3f11d7743eb4bd733e759fee3df8dc6a3dc9c80e3dacf2873daaf50d3da4bff73da0d34f3d7199d43d5453633cf96d553cec4ac63cbda1333caa5fc73ca4834a3c6008eb3bfb0d3c3bc4adb93bb685e83b9309713b66ce183b6583fa3b6203ae3b49ff043b0cbf523af23d9f3aef42e33aadc6d83aa95a153aa316733aa2f04d3a6bdbd93a33b4c03a0388bb391cb616
  | 6, 7 => 0x4fa4d6cc4fa2a9644f8e5b594f3d70c54f1b7b1b4f1921214f0dc48f4ecdcc364ea169a04e94281c4e52ed854e308bdf4da94ea54d9faeb44d08c7c24d032f8a4cceb44f4c8ec1674c71d22d4c6898454c630ab84c5353084c52d1e34bc1aa0c4bb056664badc7c14ac220864a9023c44a891a5f4a7d12704a4e74df4a3b277149fea11049f33c6049ac97fc4985108148fdad4348fa91e048e2c85248e1fe8f48d697f548b94b804873b027482544d747a13c504790002347724a18471a819f4710e0c4470d064d46ec485246995043468606aa466123a2465259b1463ec612460b69b6457eb7a6457012c1456bffb445697909453ec32444ce56ea44b0685e
  | 6, 8 => 0x5ba42c935b7d508b5b4f406c5b1f599e5a87ab0d5a288e6659f696eb59c0120a59bc7fc259520aa65945cad358ef21d358dbdd6458d652b458c905b058c4057b58c2679458b1525d588eb70058654481580113c757b357fc578f8348577b86cb57791dc55731a6be56f27c5d56cb950155e50f0855dd411155c5811255ac98025587181b5578abe55550ff5a55154a47550c351d54c4ef5e54bf7fc9544d3e62542c699f53f9558e53b9c92353ad8950534d1c0e534617a153322eb452f8ecac524ef521523093155200d9c851d491ee51aefe8d5181ed3f5179a818512422d9511b88ee511a87ca500b3c2b5009fca550060b024fe6b6624fd368f44fabd24a
  | 6, 9 => 0x667f883f664f053e661e1d4c65dc324d65b19348659fabec6586829265606307655e10cb6554e91f65204af264f441c664bbdad164a6390c64a41e31642b4f8d63f4c9f463d1810a639fdcc26370377a6352a3c062ffb6df62f720366294c3f2623f7186623763e461cc5aa06192fd1c6169b130612db62360e3049660a891c26085dbc96011294e5fecd8325fdbe46d5fc73f255fa419185f8bfe035f60a3c25f456e175ef69c755ee7f2835ed2d30d5eaf91a35e7723c85e5aa9175e2e0e305e18be185e10735c5dfd86045ddee13a5d91efa65d6197275d3e4bb25d2650f05cf6ce0f5cd9d5885cd956705cae00ca5c6f876b5c6152335be3b72f5be0ef12
  | 6, 10 => 0x716248b4715e6c8f713d109070fd67f270e5b83f70affebb70758be7701bf5a86fd0091f6f7717e56eeed1cc6eca9dac6e708f1a6e3765ca6df881726dd999856dc791a46db314ae6dae51176d1ab2f46d065b786cda959d6c8e16466c4c2b476c37d5ca6c26ca016c10cd336b7860cf6b6e814a6b4d37b46b49d4cb6b36c96b6b17bd386ae466b06a83b4256a75fe226a75ecd76a6259386a505ce06a4e82cf6a2402bd6a14f3d06a14ae5169d196bb698d0c2f698d0b776925c4b4691c4e0068f6c7c068d4455768cb0d736874cda5684073cb67d1900067b21269679d2b4c678271716764071666f5d4c366db544366be2549669f7d9c6695dfaa66918b2f
  | 6, 11 => 0x7a56e92b7a3f244b7a19631f7a04c1c179f82a8c79ec37d579cb096d799dd88079829f04797185df796a729a791d512a790fcc1b790be50578fde19978f1ea3878a547bc787a614c7824af4278171e577810924777ec505977ccecd477ccec0c77981bf1776744b077145f5a770d0514770aa11376fa8a3776ee757676a9937476a966e3767260c5759f1eaf757e6a64757c0c8275611ce675407d35752a8495750f596874833b717480d3d0747db2937477aaea743e165d74064f5d73e5e82373cfa74d73bb450c734be3597331ef82731d9bc07316c80a72fdc9cc72f94ceb728af66972769650724a2a057234ab51721ebf4d71f09f2f7172420371668bee
  | 6, 12 => 0x84d40b6f84a5c945842ae0e783fb34b183c113ff83777dd98373082283409da78328a24d832851d2831a22438318dd7e82dce69482c7a15782abb2fc827d4cd481990d45815dfe6b81549f8a81529e24814d648680c155ce80af5cd18070fc6a805e63cd7fb1a4a27f9d03447f977a487f95d5887f9118fa7f89cb857f875d137f7535d77f5f3d377f2669e77ef39ffb7ebbcbf17eab3e337ea9835a7e667ce37e3d893f7e35cece7db6e41e7db5bc987d809bfb7d692b8c7d47ab107d12b4f97c86b6f97c464a557c40495c7bec798b7be04e037bd1b70d7ba6faa57b3a8f197b29f5077af0c72d7ad3bdc97ac6224a7a7c5f5e7a6c2fa37a61aa097a5b4e1e
  | 6, 13 => 0x8e66ee7e8e6481688e3f7ac88e17a12c8dd5b62d8da3f5398d86bc138d64633f8d2d1e438d296d798d1fcca98d19ced28d0353908cfe2eef8cb4ff0c8c86c31b8c44f81c8bcd4a2b8b967e3e8b766b768b7641e88b4d05908b0f0e208afddda28afd954c8af6e8698aee9a558aa5ce2c8a51f6aa8a43345a8a162a8289a9734e896ca20189288a94891e5fbc891a9e158919d9c18915e10888ee594f88c9cc3288bd0565889bf98a887fc6ce887f5fa988625c368860987f8833a9b487cc21bc87c78375876ee0df87314ec886ee49ea86a2dc17863508a886334662862020998616f7b3860be58985fd3bc785ed697085b1064885998ad0856a29328508766b
  | 6, 14 => 0x9934b42c9934b36499220dfc98c20b4498b3bfd598aff4a398993a0a9878d25b984cc0f3982ebefa982eba5a982aeafe97e827e797d8addb97ca190497a18fab9785e30f9757acf19716b1ad970c960a96334bec960aad7b960202cd95fc58fa95e579eb95d4f21195c3d84995bfd2c395ba6dfb959e892d953c154d94b3aab1942d19c893de5da8939c72a9936bf54b9348193992eaf62692dc2d1392c55fc692a4d7e8929678d7924fe6649223d5e391ee814d91c980f6913123a79115123790b919b99086dbd8906ac0ad9069c14a900a95118fe3ccb08fcf85108fb24bea8faca99d8fa338c98f9a5f5b8f95943d8f8ba20a8ef56faa8ec44c2d8ebad20d
  | 6, 15 => 0xa44ef804a44d0fd9a3f289aba3d3f07da2f9515ba2e90406a2e1b633a26a994aa25fa3a0a231298da20ef659a2082316a1db5db7a1bd0710a18c6593a1045275a0baf7ada096d74ea08d358ca07c35afa0691387a034879d9ff625819faed0d29fa9b9c89f9a13039f97b6d89f66b86a9f61367e9f5dd5099f18a5ac9f1172df9f098a4b9ef40e179ee91bf49ee863539e7a7c519e37399c9dd04cce9db788b79dabfe989da0aded9d8340fb9d7a49429d7373099d70ef5e9d53b6389d02677b9ce1902a9cc58c569caef3309c93ef839c588e859c2602879c1bdc9e9bc214ae9bb7dd679bac9a199a59b1909a3f4db39a0787bf99a901a8997d9f7d995bcc94
  | 6, 16 => 0xae4d1aefae0433c1adf59f28ade6ed50adc8cf52adb5d25ead88ada9ace23b4dacba9654ac62a60aabb15019ab9306e8ab84d78cab63599aab56e019ab4eba27ab40601fab1bb390ab00ae4aaac3c736aa2eda8caa24ccbdaa0f5366a9f9b51ba9f3047fa9e72701a9839c6ca9462b81a9442769a9132252a8fc8faca8fad4d3a8f79e95a8e5a23da8bad9aea86bf23ea81f03bba802226fa7f7e523a7e69052a7a82baba7a3a5dba78e95c0a724a716a70465daa6f4b12fa6de26b8a6d8c5e5a6419ffda63e9811a6319f7ca62f18d1a5ed2dd2a5ec9609a5e43f36a5d19baca59d6edda569857ea562fc09a4e4dd69a4943875a480a4d6a478d841a46ad70e
  | 6, 17 => 0xb504667db4f20967b4b01e68b48a7366b433be17b41bdfa3b41018d2b3ebbbb7b3b3a3eab3848d44b381053cb36f17c4b36b98bbb34153fdb331484eb32af961b32780e6b3116ecfb2e81e35b2e23786b2b7bc89b2b60719b2b497abb293d903b2848e91b27a7cd0b224cc9ab21b48f4b1abb857b194ffe4b13a7099b1391e7cb1178c07b0f079f8b0d6726db0cbaacab0cb377ab0b3729ab0b0bd70b0aa4aa6b07d5c4bb07d558db0717212b068492cb05d3702b0328fe8b008ff98aff45f29afa285aeaf803354af7f6884af621250af59c7e4af4482a7af3e2219af3d7d85af33b28faf19960bae9b7c94ae8e567cae8c0102ae83f61bae81962aae77d74f
  | 6, 18 => 0xbe1952d5be09b4eabe04fe4bbdf5a666bdcd39d9bdcc94cebdb4f801bdb4a4bcbd629839bd430f80bd3be33bbd2f62d5bd0b59f1bd047297bc9688f7bbac4738bb858af9bb751c4dbb36063cbb1bb44cbb0f72afbac393ecbabee3a6ba9d01ceba91efa4ba6fbee4ba240f09ba1b872dba13798bb9f46104b9e75671b9b4ebf6b99cf09cb98e8086b931e05cb91946bfb8c989d1b8925b26b8805fb8b8752a0bb8604ecab8064da0b7f5db25b7e73786b7cbaa7fb7c8edd9b7b3b732b7ae5bedb79533ccb793f47db74d2a4db73a8d19b7065085b6cf437bb6afcd8ab66eb3f0b637cec5b617019cb5fd69edb5e09a3eb5d38b86b5cba51eb5c0b1dcb526a223
  | 6, 19 => 0xc9061393c8bc31c7c7ce52e1c7c08a2bc7a00261c757a961c737dbe1c72601b6c6178718c6027b62c5cc6c5ac5c6ff0bc5b6bf5cc59abff7c5820377c4b51486c46be923c455e448c451e493c41e0c58c3ddcfa9c3bd64d9c3b4bf7ac35de0dac32912cac30efed3c305114ec2e817d0c2a39b74c251d361c232085ac1eb9f11c1a9de49c18dc033c1835c6fc15c52bdc12d900bc11311cfc1118120c0ff7e30c0e7bd30c0d4d7fec0d25153c0ce47bfc0baba4dc0b782a9c08a78d1c0651786c061bbdec05bd56fc056389cc0354351c02a3127c0067883bf8eec64bf8e2810bf830239bf81ba83bf2eb316bf1a2271bee8cf14bedb229bbe7247febe2b1ae5
  | 6, 20 => 0xd4dbdabfd44fe58dd4268c8ad41dce71d3e33b88d36f260fd34f4c29d348f00ed34339c5d3229a7cd2e37ddad2ccdcd4d25e5f80d24f744dd241265ad1d7174cd1d1ef69d13b2bafd0f940b0d0bf6d1ed0acec17d0aa9e98d095f729d095da14d02401b1cfef4a4fcfe24645cfa901b3cf9541e9cf6c4c43cf6bbfd2cf4eb4a8ceed20aacedba38bce9f394dce54734acdf10c36cdc5d776cdc2b693cd6b09c2cd6672cccd3a3115cd1c2f1ccc6047d2cc5f4e86cc59c83acc0324bfcb975ab3cb64adddcb27f900cafd9891caef72efcaa1811dca52abf7ca22a106ca18e22bc9ee25cbc9c21f68c982ef46c956dd3ac93a6d6dc936b8d6c91a9387c9192637
  | 6, 21 => 0xdec13e08deb59d76deaad6d8de93520ade92b2d7de8922acde7b2aa2de5f9bedde02e40fdd93eb79dd7da8b0dd10ba39dce55545dcc3a4f2dcbc390cdcb5ee4cdca85ba7dc7dd100dc314afbdc2d41f7dc26aafedc16885adc121738dbe010a9db71ee7edb2051afdb1c88f3db04c413daed5317dacfd239da9c9c8bda29a31bd9fc0fefd9e82710d9dcb49bd9c4f616d9c0b8f7d99584f7d96e14f8d96d9faad96ae784d922967fd9076792d8f0e129d8d3f1efd829a178d8072b60d7fce579d7d9ff22d7c9f8c1d792aaead6e1ad6fd6b52663d6950074d68e697bd6799b5dd671629bd632a430d6089645d5908825d57dd89ad54e1fabd4fa7943d4e5d36c
  | 6, 22 => 0xe95eaed7e8df24a4e8bf70b9e8af1290e8a49d1ee87c6c5ee80e565de80a975fe7a6f947e7a42f9be73291f9e6d18551e6b44918e6a6de37e6a0a0b6e631cd46e61837fce5d3b07be5c16c43e5a71b7be5397cb5e4f5e479e4f282f6e4eb63c7e4d98690e4d6e55ae4d5abeee48154ffe479940de46cd8a6e464cb04e445cf29e42122b1e411f9c5e32781ffe315ea33e2f1a3e3e2d45d72e2c67b84e29a5e7de25e5a1ae2506cd6e22fdb2ee2259e68e20eb7c4e1a66e70e174fc99e116bb79e111e868e0f4e8fde0e21896e0de7b6ae07247aee05b7550e00923b2dfef7028dfeda4b3dfdd9d34df6f2322df66f12adf4911b2df3ba27ddf032907decda510
  | 6, 23 => 0xf3801733f36a77b0f337c954f333b5c6f30c7d86f30bcbb3f2b1347af2b12500f23fbfcff1e96a9cf1dfb71af1d3af0cf1c88927f1c4d2d2f1c282c9f15c0ec3f156cc1ef137e23bf0fb9201f0cbe5cbf0985d58f05d80aff054e802f009246eeffb4178efcacb4eefa62eabef0e3f32ef01d74fee9510b5ee7a9e2fee58cf6dee3f979aee259996ee1b11b1edf07f29edb6f9f3eda2a1ffed7a9ed4ed6aec17ed4391caed033c7becc16aacecab8c05ec8e4245ec4327faec39910debde6431ebd4ade8ebbed021eb3170c3eb08d422eaeab69eead1be38eaad2e7dea0d902ce9e36613e9df7989e9cd7e32e9ca96f4e9b772a8e9a5969de99f47b0e9721450
  | 6, 24 => 0xfc2b0dabfc082dd1fbab1b50fb9b8740fb6a01fafb63005afb5d4ea8fb1f5158fadcad59fa706788fa35fe19fa0a61aaf9ff83f0f9fa53f4f9fa532cf9d2e8e6f9d19cfaf9a66189f99168d0f98feabcf9273501f8d29182f8c02d75f8a656a9f8584b56f8496683f83e9928f82061f3f8055e75f7d0a10cf7c91738f7bcdf4af785cf6ff7811b85f763577ef748ff19f73d0b7af7071100f6f65b19f6d60a2df6c3666cf6ab19b3f67c7ce3f67ac6d2f674e283f670c3e0f66fec4ef6538abaf63058a7f60924e5f5f5c232f5e8ac2cf5d3dad9f5630cd1f5368fd3f517a149f4b6a8caf491a599f4621271f4317bb2f3ec0e42f3caac49f3bb3c3af38b728b
  | 6, 25 => 0xffd04e84ffc03c01ffbba740ffae031bffa89875ff97c573ff94c38dff8ee1d6ff401c19ff390ce1ff142226fee14b95fe7de9f7fdef90b8fdd9677ffd9f3052fd90d141fd48bec1fd1e2e4dfcfde81efcb7c655fc881907fc7f1f64
  | 7, 0 => 0x2780884f266f74b725bdec56258c480e251e67732515df9724daf21d242c38c622fed1a02200a8ef21c99be51e69702e1e50a10f1e3bac671e2ba0b81e2551cb1b8aa26a1b578f6c1b2ce8521a79c0ee1a79258e1a37d5ef19d6483219b88af7197bee94184e1a8e1843313c1701e54116aba88315fb06b4151f252714e17f6b1463a74f13f52d3d13d00c0b12f23d8d12d00b3f1288ee2a113bf86710de97a0105d54731058cbbe0fb522fd0f837eb50f7afd400df3a9c50d59fc0a0b13579c0afc43060a03e2b509e2bbbd0974d4bb08f6698f08088c37078efde60755e2560752e6ef070d327e042f0c96042f0bce03732ac50325436800dfd255001d64ce
  | 7, 1 => 0x4ad7f59e49a52f424975830c47dfadaf47bdfd5c472e25f7472264c6472103684696b5484543d8694523fb8544e27f7a44686d624428d305431efabb43184892428d03544207508d41fd8d204188c1e540b192b83fdbc0b63fd137863fae35903f4a3df73f1826db3c94afaa3b1e5a1b3a490d1238df28253845e13f3759a6f0372727c7361f6a7a351cf9703414ebf1341309da33445ff732d3405c32ab7192327a6bcf31c1c23630b117c62f96325f2f36eac22e71161b2d2c60c42cde55712c56ab272c5545952c4f21532c0bd98a2bf9d69a2b7ff88c2b5c14482b562dd92b2489912b00d0ed2a7c12ed2a4d930029d57b052941749e28b679ec27b9bfe1
  | 7, 2 => 0x75ad19717529471774efc03774064f5d7308fdf9712a8d657052d5ee704feb47701649ba6f92c96d6f54f8096f367d346f28fa686e245b706d5a53076c18702d6b17bd386add4a646aba946b6a2a83696972d9fb696d303769676b8f688f61b967827171673bdbb8656abff264d14571648bc13a6410a77f63f4caac62f7203662c36fa2620c88e1620ace0861b03f6d6011f9b35f247df25e5072d55e2e0e305dd68d6a5c5b1f095c56672d5b4f406c5b21c40c58c267945876b19f586544815767f31d573d806455e50f08551e732d54b1cb12545eb2a053b9c92351db3928513ae4334f6731104ea7eb694e94281c4e0ae47e4dc3a3e64cee56dd4c689845
  | 7, 3 => 0x9bd674b99a610ae799c05aac992a284c990f53ed989ce8d7984c59ce97d8addb97bb74b5964b5a8895d2cc11959813a0956d8c0a9515d9ac94c2c6979398e02493788b2f92b47f7092b4184b92967d77925b8bc49069c14a8fe463b18fd54a878d14c11b8c58e943894af979887f5fa987cc21bc8765ed6c863508a885a091e58508766b849006c0839f2b3c82dce6948215fd6d80f7dc4880c5dacf8033d1dc7fd3d7517f95d5887f482aa17f162ddf7e17e89f7d809bfb7d2e058d7cb1f2f17cab4ef27bec58c87b72526d7aa1ce377a04c1c179cc812e79238a6e78a547bc7891b3b877a09d66778f0ba9770f4e3f76c2cee8764585d575ff193a75d43412
  | 7, 4 => 0xbdd900b0bd32e713bd299b96bcfb3232bc666fa9bb00636cbaa807cfbaa62ab4ba9d01ceba91efa4b9b42126b98e8086b8a22e58b7fd87f4b7eab974b762f0afb74dab72b58372c9b53566ecb41bdfa3b331484eb32f8d75b1734439b1419ff1b1391e7cb066581eb063d173af59c7e4af19960baef8a561ae36bc5dae08a91fae051815ace40d3fabe51739ab95585aaacb8ff0a9e72701a9df3dc2a99b710ca8c42078a86bf23ea84eabcda7d24483a7b7f99da5ec9609a583720da45b0436a385b72da25fa3a0a22f745fa1cb2f68a18c6593a15a2756a096d74ea031119c9ff48b659fd341cf9fcc52739ee863539ea754479e13164a9d7cd1db9d5a4f72
  | 7, 5 => 0xea902df2ea5995a1ea290f74ea15b027e9a3dbc4e937e1a9e88e01bae884c7c5e73aa1c6e6a1530fe5c07ab4e5514195e5397cb5e4c561d7e4063d6fe39fa026e2f6cc52e20eb7c4e1ae80efe05b7550de17f42add7da8b0dc6c9a6ddc0e4c9adbb99604db6fe451db2a61e6d96ae784d946d8ecd8f0e129d8d3f1efd6f12a17d6950074d55cb1a2d4eb50a0d4876499d4201d1ed3b632b0d36f260fd33acc35d1e36423d008aa5fcfb7b15bcf291408ce8d4acece6c23d6ce52c4face02d0e8cd96d6cdcd39c9f0cd2be1a2cba2ea2cca5afc2cc9b67325c92456fbc7c55438c6adaa0ac4ba6a74c41b66cbc33ee7e2c228986bc13b0927c0049087bf26c209
  | 7, 6 => 0xffae031bfed8b612fe96cb13fde5dfd5fd9f3052fd6f68affb43d8d8fa8b0680f93a33a8f8267fbaf7af5776f75132b1f609668af53d8cc4f53a7fdff414f67ff414322bf3d9f264f2b12500f1e8a254f12017d5f1063df3f0bec9aaeefb8f7eeeac7819eea19148ee9983a6ee6d608cee3af611ee32119cee22fab7ecfb3426ec4ef7f4eba9b53beb6ff03deb58bc37
  | 8, 0 => 0xea902df2e39fa026d5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b8fd54a877f5dffb962f72036599be9b234b0cb8f2c356191258c480e24ae7990202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888fff0fff0fafa5555cccccccc0000ffffffff0000fcf0fff0aaaa8888
  | 0, 1 => 0x5050f0fffffffccfcf0fcf0ff00ff00f0f0f0f0ccccddddaaaa5555aaaa0000
  | 0, 2 => 0xf0f0fff0cc00cccccc00cc33aaaaaaaacccc3333aaaabbbbfafaf0f0cccc8888
  | 0, 3 => 0xffff0055aa55aa559999999900ff00ff000ffff033333333ffffccccfafafafa
  | 0, 4 => 0xffffaaaafafa00000f0f0f0f05050505ccc0ccc0fefecccc55555555ffaa0000
  | 0, 5 => 0xccddccddcc00ff00fefe0000cc33cc3300005555fcffcccc000f000ffefaccc0
  | 0, 6 => 0xffffff00ff888888eeee0000cc88cc880000aaaa0055ffffffaaff00ff0000ff
  | 0, 7 => 0x3333ccccfffffcfcfcfceeeecccc0000ccccf0f0ffff0000fff0fafaffff
  | 0, 8 => 0xfff0000fcccfcccfaaafaaaffffafff0fffaaaaaaaa5aaa59999888801013333
  | 0, 9 => 0xffaaaaaafff0aaa0030f000f5555aaaafffff0f0fef0fff0eeeeddddfef0ccc0
  | 0, 10 => 0xf0fff0fffa00fa00ff000000ffccff00ccccc8c811113333ff00cc00cccc0000
  | 0, 11 => 0x33003300fefefcfc5500ff0033773377faf0faf0fff0ccc00000ff00ccccccdd
  | 0, 12 => 0xbbaabbaa22222222f8f8f8f8ffff0005000000ff000500ffffaaffaaaa00aa00
  | 0, 13 => 0xfefefefe33303330fffa0000aaaaffaa050f050fdddddddd44444444fcfcffff
  | 0, 14 => 0xfcf8f0f0ffff00ff005500ffeeeeffff3332333200550055cc00cc00aaaaaa88
  | 0, 15 => 0xaaa0aaa0ffffff88aaaaaaa0fffffff0ccffccccff00aa00ff33ff00cccccdcd
  | 1, 0 => 0xffccffccaaaaa8a8f0f0f3f311110000fc00ff00eeeeaaaa5050f0f0fffafffa
  | 1, 1 => 0x33aaaaffff00330033ccc8ccc8fff00000333322220000ffaaffaaffa0
  | 1, 2 => 0x11111111ffee0000fefef0f0f0f0fafaf0f0faf0ffffffaafaf0fff0aa88aa88
  | 1, 3 => 0xfafff0ffffaaff88ffff000f3322332233ff33335555ffffeeeeeeeeaaff00ff
  | 1, 4 => 0xccffccffff11ff00ccccccc0aaaaaa0000cc00ff555544443333323255555544
  | 1, 5 => 0xfffaff000000888800000f0f000a000acccccc000011ffffaaff88ffff88ff88
  | 1, 6 => 0x33330000aaaf000fccc0fff0f0fff0f00005000fffccaa88fafffafffefcfefc
  | 1, 7 => 0x770077eeeaccc0ccddcccc33003333fffcccccff880000ccceccceffff2222
  | 1, 8 => 0xffff555555550000000fffffffff4444000f0000fef0fef0ff00ffffeeaaaaaa
  | 1, 9 => 0xffccccccfafaf8f855505550bbbb3333f0faf0f00000ffcc00550077fff0ffff
  | 1, 10 => 0xbbbbddddccccffcc0000ffeecccccc880000cc00cc88fff0f0f055557777
  | 1, 11 => 0x88ff88fff0ff0000faf8faf8ffff0011eee0ccc0aaaaababcc888888aaaaa0a0
  | 1, 12 => 0xfcf8fcf8fcfffcfffafafaf0f000ff00f0f8f0f8cccccc88f0f0f8f8ccc8ccc0
  | 1, 13 => 0x33ff00fff0faf0fa55555454333333304444ffff3333777755555550ffff8888
  | 1, 14 => 0xf0f5f0ffcccfccccff22ff220000000f00555555f0f5f0f5aaaaaabbf0f0f5f5
  | 1, 15 => 0x333333220000ffeecceeccccbbaa0000ff00ff88ccddddddee00ff0000007777
  | 2, 0 => 0xffeeaaaa01010101000500050f0f000ffffffafaf0f3f0f30055005f4444cccc
  | 2, 1 => 0xaaaaaaafffaacc880000fffacccccccfff55ff5555005500ffff0033f0f0f0ff
  | 2, 2 => 0xcc88ccccff88ff00cccdcccd33222222ffffaaa00005ffffbbbbaaaaffeeff00
  | 2, 3 => 0xffff00aaeeaaeeaa00ff00f0f5f5f0f0ccc0ccccff00ffaafffe000005050000
  | 2, 4 => 0xfffefffeffeeffaacc00ffff003300ffffaaf0a0ffffaa00fffcfffcfffcf0f0
  | 2, 5 => 0xff00f000ffffeeeeffeeffccccccccfffffffefe00aa00aa00ff0000ffeeffee
  | 2, 6 => 0xfffc00000000aa00ffffcc00000055ffeecceecc00110011ff55000055555050
  | 2, 7 => 0x8888ffff00aa0000aa00aaaa00000303eeeceeecddccddccf500f500cccccfcf
  | 2, 8 => 0xfffffcfcfffffaf0ff00ff33fffffffaa0a0aaaa33333300aaaaaafffffaf0f0
  | 2, 9 => 0xffffeeccff44ff44ee00ee00ff005500000005050033ffff00000055aa00ffff
  | 2, 10 => 0xffccffff00001111f5f5f5f5f5f0f5f000cc00cc55555500aabbaabbffaaffff
  | 2, 11 => 0xffccf0c08888aaaaeee0eee000ff00aaff00ffcc0000fafa0000eeee00550000
  | 2, 12 => 0xfffafafa00fa00fa00ff00ccdddd0000f5f50000ffff33005544554400330000
  | 2, 13 => 0xff00ff55ccccffccffffffee00333333aa00ff008888ccccffffeeaaff55ff00
  | 2, 14 => 0xaaaaafafaaaaeeeefffffffcdd00dd00aaffaaaaaaeeaaee000f0f0fff00ff0f
  | 2, 15 => 0xffffaa88ffff5500cccceeeeffff00cc000033fffffcfcfc00030003ffeeeeee
  | 3, 0 => 0xee00eecceeccee00880088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8200e60602810c020001980802003
  | 4, 0, 0 => 0xf82c081e40102c3a1c405810281b401004281a40602c260040c8042803403060200340b858280340102c2a1440602c261240302c08094010182210401030200f4070081a0040602c080940602c14094
  | 4, 0, 1 => 0x58103c034008500e0340c8185a1440102c5821403098082b4010a8282940101850144138184c234060101225401018202440b88c28034008102803403088280340102c3c1a400810420341005c08144
  | 4, 0, 2 => 0xc808021441b8081a0040602c121a40105c2c144010602029406034000341b03016354138184c1a400810280840105c6814400810283340b810283241882c080941802c082140102c5e1e4058b800034
  | 4, 0, 3 => 0x60440809401004082140584c281c41801028254010882829401004283f40604420034058b8100741002c081e4008f8283b4030f4000340602c7809400850063b40088c280341d08c28394030e008334
  | 4, 0, 4 => 0x25010280340602c262140102c681e40602c920940102c5c004010042807401018901442382c08144010608c45400850340340111022104218184c0440102c084240105c4614401030164140101828404
  | 4, 0, 5 => 0x602c3a03401004283b40602c200940313c4c044031384c044010f4002941389808294058b028034138184c104020509a0341802c281a405810981c405810121c401044201c40601416044258304c104
  | 4, 0, 6 => 0x10184c104010103c2540b8d028034
  | 5, 0, 0 => 0x1030220b082808180b2c051404570581000a0203158281a518954163c0a289c18100409540c0b0200006a541002c081450102ca6140e28080c0b0a14940c380205006a1f0602c281a501030220415a838a20b2805140c3a0a06806a0c0b81028335
  | 5, 0, 1 => 0x1b808681412a800180b0202506e020588c42a27010c42204500008181108207cc20b02181418170205010a0b1e050380350103016002fa8080c5e1e0514040b0b05038a0b02050ba0350102c285c0e2830b6041080d404062d0f428a200581028595
  | 5, 0, 2 => 0x101822230a2830166a3480d40c680205006a020602cce66510030ca040a28301a041080d4c80c0581028a0205858286350003016042620302c141280d404060584042a0205840282951882c081401a8184018020514320b2808438a020581028625
  | 5, 0, 3 => 0x102c68603929900c0b0205149e0c020204aa0c05940000350616c081401a8dc400b0a069418180584006a370102ce2705031bc081401a808161437071432061e85006a6d05810281c50104478140e28301604360cd4400c05850b8a0206050346b5
  | 5, 0, 4 => 0x10c016040a2984b6040a00d404100a09438a062d8102803501030167b10a830f40b080214f20b0205006a020602cf014510030ee040a2808ae140d0a54ec0b02050eaa020602c1421501030167403a82c5c140380d416230a00cb2a020602c28735
  | 5, 0, 5 => 0x10030168202289c16080d071404040a20438a312a8440814506044080319a880180b021fd46e550581000a0206040102554002c087f01a8080c0b0a1cd40c181185006a022202c461453f00816340a28301610040ad404060588cfaa7c1002c08145
  | 5, 0, 6 => 0x1b8081a0410a8640c0b1a85140c2005810fea871002c68145138080c180828080c570a0694040c0582828a0c2882ca000508810281c01a8081604430714180b0204810a0c05810423251802c081431a8080c85020514040c0581d08a830581028035
  | 5, 0, 7 => 0x10c4281a12a9f016230a00d40406058d042a02058d028295060e808141ca8089c0c0c011404060582828a020602c428a50602c082144a8083004108a5510200581028a020c010fe1c501030167b0a280816040f1c94180b1086806a611002c087f5
  | 5, 0, 8 => 0x602c08141928081604090714180b4706866a023d8504a1c50102c681446a87c180b178514180b4605006a020302cf61450102c8c2114a830160a040ad40c0b1086806a0b020b8283350322c4c040a2880180410895416140d0a406a270106008295
  | 5, 0, 9 => 0x10189c18022838040b388014180b0202056a7c4582c281a503250081401a89c040c08869418930205006a923d02c08085010184c140d283122040a00d4400c0581120a0c008102803501110bc040a280816710a23d40c560205006a022b82c421a5
  | 5, 0, 10 => 0x602c081444a8f408141480d44e060588c10a0605810283254b03016044828c49e0b02021416041705010a0605a3028035010189e180228080c2d02051404040a094eaa020602c8c2150602c281a01a8080c950205140c3a0205072a02030f478145
  | 5, 0, 11 => 0x1ba2c160410a80816460a0a54400c020504aa0b28050383f5010d028250e28181604040ad4180b03a5c06a020588c421c54583022040a283016340a0c94c2200581120a02058d40e1c501030161445289c163c040714c27a0581010a061e81042035
  | 5, 0, 12 => 0x602c6a141fa8080c0b0a2294040c0a0681ea0c058f0420350302c081444aa74040b11851404610598138a0205851361c52783016044d2808c20b1798146e5505a640ea7c458f4081450102c089810a83008143580d4281a1287006a020302c8c215
  | 5, 0, 13 => 0x10030681412a808180b0a285404060885034a020602c08a050127c22040a293c180b1a8114040b0200038a5702050520350103016460a29f0040b119f54180b1a05112a9606010282551002c281a0e28191611020514aa040a094c6a9e1002c08005
  | 5, 0, 14 => 0x102c581446a8080c0b230514040c05884dca372a82c421a50102c68142ca9b4180b020854082e0a09406a0c020004a03506088161401a8dc040b460514040c0a1484aa8b0602c087d50581028322ca808180b510694c20b1a18006a0205a64001c5
  | 5, 0, 15 => 0x2222c16040a2819160b021f5404a805a9c28a0c05a9428035100301604002830163c0a00d4040b11850c6a020605c082150129816040a28640c3d0a0214f88b05a9428a0205811487251380818111e280816140d28d404610591828a020602c20245
  | 5, 1, 0 => 0x1030202112a80830460a0a540c180a06806a022202c281a50102c08455628080c0b3e86941c5505aac28a311002c08215010181621372818ae040a00d4020b0205006a0205850dc29536818160410a83016040a2a94da0b0205052a020581152005
  | 5, 1, 1 => 0x101874230a2830163e0a2b94040c0c11828a02059a8d21c50115c163c0a29b4180b02051404061185048a0605a94280350302c781401a80002040a00d04e110202038a0c1301028ad506098160415a864040b17051404360602d32a200602c46145
  | 5, 1, 2 => 0x3681816040a2808c2600d09540c260205006a0258810282952b82c082101a808883d02051404061e810faa0c08810420350102ca0000e28080cb002051404180584038a061002c46145059c4288d01a8c408141280d55e550581028a02021804a725
  | 5, 1, 3 => 0x4b0c416040a280816040a2cd4180b0a27006a0205858285950602c5e1401a8081646228515640c0581010a0b17050063b53683016340a2864182d058514f802058d028a4f0602c101a50118416143728080c1823051462200581028a270604408035
  | 5, 1, 4 => 0x102d721414a92c4c040a0714040605a94faa0b1f0b8283b50c8080c6f0a2ae0180b0a2dd4040d02050c6a02058116c14506044081401a82c08b50a00d46220058d028a020c010fe2950f82c08210e2864040c06885418170a06806a025a01028295
  | 5, 1, 5 => 0x1044ae040a2800040b160510040c050504aa025d8187a1451b95416a50a281822040a00d46e55058f028a375d02c081450102c421a0e2838040b1a0514c2202d81028a200602d3207501030301437283008140780d44e060582034a19060d428255
  | 5, 1, 6 => 0x602c087d01a8080c0b5f0514040c0581024a1f05810281c501030f61412a830421a1280d404060c050dca7c4582c087d54b030169903a9b40c18020514040c05af428a02032d0081450602ca0211fa83016145e00d4040c1a0844aa0c0581144035
  | 5, 1, 7 => 0x102c281a0e2a1c16711080d55e6d0581028a2701110220450102c082e10a8090e0b160514400c0588434a0c058f80003527830163c0428081623108a54320b2800038a0b020517e0350581028a301a808168c0a07144e061e81010a02058b8283f5
  | 5, 1, 8 => 0x102c080014a80816074b8714400c05a3028a0205850347550602c241a01a8300808128ad53a0b0205186a0c61010280354582c081431a8098217020514880b0205006a0605810fa035060102825192880180b60011404060581024a610581148035
  | 5, 1, 9 => 0x6402c08141caa48400b021814400c0585034a020605114255000c016040a21b4180b021fd44e0c1302c34a0c020504a8950102c08140f280816230a0e5400020602c3a87c3682c081456382c08c60e28dc16040a31546e0b1a05006ac40602c08a25
  | 5, 1, 10 => 0x101870040a2818400b0a069416710a00d94a6d0302c087f50101874140d2a58180b0a0694aa0b0a068c6a020581028c951b95422040a2b0416040a0e54180b021c006a06458e80814501018281a12298408601280d41855058d40ea02058f0421c5
  | 5, 1, 11 => 0x278302204042809000b230514162e0a06806a0c058003403505840281c01a8080c6f02085418ce0205006a0237810282950c8080c3d10a864043d0a0a5404060c0119aa02020004a1c5008105c1401a808440b0a0714180b6605006a0265810281c5
  | 5, 1, 12 => 0x102c78143aa808b6040a0a5404790581042a06100f4081451b95416043ea984400b1a18141c0b3885006a0202260282556783016350a28c4aa0b020854040b5285038a0206034283f51b8081634522808163c0a0714180b0802006a963082c08605
  | 5, 1, 13 => 0x602da41401a83016040482144e020306046ad1060980814513808c25b022808162f1087143e0b02180e4a02031a00814501018302310a80830230a0a55820b02084b2a370585828035060f0282501a82c08210e00d4180b0234006a272b82c08085
  | 5, 1, 14 => 0x1882c281a01a8dcaa140d0954040b30068e4a372782c08085058111c1c19a808162e0a01d404110208438a020588c28595060e0160419a8c41604040ad5aa0c0581000a0203060082b56a03016d30a2880180b1e0514620b0205064a0c058411c035
  | 5, 1, 15 => 0x61541650002830b6140d00d4040b0a27038a0c0581042d756202c08210e2808162f0a0714180b0226856a190602ca01250120016143728080c5e020514040c05b58d2a0b3d850380354b030163c0a2808f20b0205144e020881038a4b138304c045
  | 5, 2, 0 => 0x1060084514a808180b098514040b1086852a374582c461451b95416043828080c0b6d8514180b1e00006a020602c08da50602db21401a82c08143a80d43e0c0581042a7c0102c46215030e8082101a8c440040a095474040a0a406a0c0c011b0035
  | 5, 2, 1 => 0x10030162f0a2808081407871416040a37c06a026f010282956a8c416040a2808180b002dd4183d0580006a44368440814513830101a12a82c68140e00d4f20b0a06806a0c6e810280350104408140e2b70180b02051404560205052a0e0c8081a145
  | 5, 2, 2 => 0x1003022040a290c180b020214040b0a2f038a6d0602c461450102c08a20e287c180b020514023e0205006ac405810281c5010f4082114a81808141200d418e10205006a020302d182150111022e00a2880180b0a2714040b4605052a020881028755
  | 5, 2, 3 => 0x2181816040429b40c0b1185143e060581028a02030f4283f503060080319a809c6040a0714180b0a14806a31058f0280351b880160410a80816043e871404060608828a02030600845562030160463283016e20a00d4180b3880006a02108684a1c5
  | 5, 2, 4 => 0x602c202101a831ce040a00d404e60205052a0c72810280350602c281a19299408140e00d4ec310581028a020308808145368c416040a28dc040b6c85143e0c058d028a022b8104229503390081401a838040b389c14040c020484aa2705840101c5
  | 5, 2, 5 => 0x3e00830230a2984400b022914fcba0581028aa805810420350602c082175ab0416160a1654180b280487ea0c05851d403501030160474a82c2c140e00d4180b0406856a371002c081450113c180b1e2864180b098514180b1e01c06ae805810101c5
  | 5, 2, 6 => 0xc808180d002831ce340a00d4040b021c038a02058bcc0725013b8081414a808180b023b558e0c058111ca0c058f81007501030161476283016140d225404060c08434a020c0503429501018ae0410a9841604300c941604301c806a441002c08145
  | 5, 2, 7 => 0x102d98140e2864040c6105144e0c0581012a02020b8282550101816a510a89c040c0884146e20058d028a0205a94282953082cc01a01a808180b0a1014040b1e05052a370102ce200510030281a12a89c04060c0694040605811d2a0205851de1a5
  | 5, 2, 8 => 0x602ce80701a808180b023c55500b0205006a0c0581028eb505810422901a8080c18119fd404ce0205038a02033c00814518844081401a98416043022544e0b0202038a02059c4428d501018161476293c180b6c82144e0c0581098a803682c087f5
  | 5, 2, 9 => 0x138080c260228301650000fd4180b02021e6a372a82dc4145010f48c1414a81816100a00d4f88b0581042a2705810107550102c20080e28084c040a0a546e0b1185006ae8010302204530880086012a8080cf2020514040b0006838a0c0582842035
  | 5, 2, 10 => 0x13d416142fa808180b10a714040b4c05034a021e0504a1c501030162f10aa590e0b38851404e62305052a0205811a01c51ba2c16140d28dc04e70205140002030882880c05810280950102c46147a2a7816040a00d4180b0208406a022b82c20145
  | 5, 2, 11 => 0x36830168c0a2808ae460a0a54f80205a3028a0c058111c3350602c141401a81042250e00d404af0585034a02278302204505be4081401a83022040380d4180b02021f0a0c058f0102b50118416040f2aa016340a00d404f70581028a0205bd828295
  | 5, 2, 12 => 0x1044081414a89c040c0203d4da0c0585034a0c05810280351002c08210e2808162e0a0ed4180b098507ea02030f48c1450602cf61401a81874040a0cd44e020604408a020581000c951b809ce340a28dcaae5020514040c05bd828a0c058d042035
  | 5, 2, 13 => 0x106008d80e280818170a0694040c0581098a2701018220457d82c081401a808180b7d0514040605bd828a020602c0809536818168c0a28319c040000d46255020504aa06058111c3350103016144e28080ce6230514960c0584010a020602c5e145
  | 5, 2, 14 => 0x1018162f0a28c4400b0a0694da6105810c0ac1020504a5953681816140d28c416040a1654040c05851fea02058116a1450602c08147f2b54180b1e0514040b1e00038a0205810fe7250102dfa140e2818aa26020514180b7e05034a061d01028085
  | 5, 2, 15 => 0xc8080c3d00283016144500d40c180208406a1802050520350102c087d14a808163c4c0514043d0580038a271302c081c50137408140e28dcaa0b080514040b0205202a3706810280350101816144e283016218000d404062b91828a020581042bf5
  | 5, 3, 0 => 0x6044281a01a9f116180205152c0b0205038a000102c081e41002c081431a9b40c3d02051416460a0a406a0c08810102b506194082101a89c0c180200d4400c05b6428a020602c28bc501030160451282c08147780d4400b02050eaa06058d028035
  | 5, 3, 1 => 0xf830081412a8640c26020514180b2305006a020302c08a250101a04040a28081614290714040c058f800a0c05852000357400818ce02280816040a28d4400b1a05038a0205b88281c563830160a0a283016161080d4ae0b0a06806a370102c68215
  | 5, 3, 2 => 0x5811301401a880180b71051404800588cfea06059182803501018307f0d282c6814019654040c0584834a37058102832549154160452283016530a00d416230a07006a020316c4614506010290401ac0c180b080214040b02240e4a0b0200038035
  | 5, 3, 3 => 0x10199e3d0a2938180b020214040b021fe0aa0205851d41c51380818ce022abc16040a00d5160b02051e8a02058f00e1c50605c082101a808161010871404e70205038ad506044081450139408140e28c4400b1e0514180b0a17006a270302c20085
  | 5, 3, 4 => 0x602c286e01ac1c180b0202140406020520ca02738d0281c506044781401a80816710a32944e0c0582810a000602c26144278301604042864162e0a00d46e20020504aa06058582803507008167110a89c1604040a54163e0a07076a020881130145
  | 5, 3, 5 => 0x1030161063281816143700d4400b02180e4a00010301a0040102c5c140d28080c561185140c4f0581010a02308d0c02550605c081401a8080d0802051404440885034a062702c08085030e8461401a809000b1a1814400c7381028a0c0208502035
  | 5, 3, 6 => 0x602c081486a82d32070e00d40c170205006a02059ec421c513818182602289c0808128714c20b021fc06a200639c6814501030170c0a2c2c16048500d4f80b020518aa87058d02803506040282501a830160a0a02161202059c428a6d0604408145
  | 5, 3, 7 => 0x1018161004280886060c0114400c0584028a8805810280358815416040a283008144080d4040c058121ea370102c2c1458703016500a289c1826058414040b0208438a02030307a0051b80816142e29842e040a00d416160a00cb2a611002cc01a5
  | 5, 3, 8 => 0x1b954ca040a281816040a435516310581028a270602c108a589808181802283016040a449404110201c38a0c058110c035102a016040a2808180b08239418550584010a020302e181450103017113328081604109d5462200881028a19058d4281c5
  | 5, 3, 9 => 0xc8301650512808180b8a851404571185052a0205811be2154f08016040a282c421a0e00d46e6d0581028a0c0c010fe03510030160410ab54180b021c14040b1a08438a023c82c421a50103016148a280822040a2cd4040b0505038a020302c090f5
  | 5, 3, 10 => 0x1002c081414a8080c3a0208552c0c0581042a270101808245010e8081414a8099c04000714c20b0224006a5505810426350c8301a1401a910da0b02051440a8058d028a208b02c08145060111c2519a8080814120a5626020306008a060581029125
  | 5, 3, 11 => 0x10305e1412a80816a70a2fd416040a07064a200602c682150116c08143928c4aa0b0a069404010205006a020302e2a1450602e2e1401ab50180b280514044405b8028a060c010fe03503080160410a80816040a1d54180b0204806a4f0609816045
  | 5, 3, 12 => 0x8d02c08142ca82c281a0e00d53c0b0200006a27010c4163c51003016040a282c082e1080d41cd5059c428a020316c281a505810101c15a89c16044c0216320c0581028a0203010291851b8c016040a2809000b461fd4040c0a2704aa0c05810122b5
  | 5, 3, 13 => 0x8c81816040a2808023e0205152c0c0581028a0205851141c50102c681431a82c08140e225418340a09406a5505810287550602c462101a8081826058414180b1a81c06a024002cfe1a50602e361401ab042e040a00d5820b0a068b2a020315c46145
  | 5, 3, 14 => 0x80c3d00201816231080d44e020639408a0b11850520350009c0c2602211022040a00d40c0b8d85006a0b02084ba0351003016340a282c4614018e5404110a06838a4b06098281a50602c289b01a880081412871404650208438a061002c08145
  | 5, 3, 15 => 0x1b864040d0a289c16044d0714620b0208406a960602c681451b03016040428dcaa04108954f88b0588c28a022d0307a1450602c7c211da83016990000d404061308c28a064b02c08145012007a043fa83016040000d4040b0a40038a020601144255
  | 5, 4, 0 => 0x61002c68145
  | 6, 0, 0 => 0x101816040a0fd8040605810283960000818e502051404615402c6814600008ca040a0714186805810280366383016041080d84e020602c080060102c08140e475896020616c0814601032380b020518044f0602d320464583016040a02199e0c05810280860103016040a2358180b1f01028036
  | 6, 0, 1 => 0x13808180b11851a3e020602c081460118416040a0a58186f05810280360614416040a00d800020602c780750601028601280d832020602c28b7649008180b020518320c1e82c28036010301614630698180b020521403601030160a0a0ad800020602c202151b808171e02051804441882c08146
  | 6, 0, 2 => 0x118416040a235804610602c682160103016040a491805230602c081460322c16040a021800025402c082150101816040a235a44020602c281a60602c281a018fda420c058102803601030aa0410895924023d02c081460302c7c040a00d800060588c2803501018c20b02085805200602c08146
  | 6, 0, 3 => 0x490080c0b020518040b02050d21c6000c416040a00d4040605850101a601498180b02051800372a81028255000081604301c94040605a64082160101816230a0858040b4c8102829600030163e0a0ed404540602c0821601030160a020518960b02050380360602c09250a00d8040c05810282b6
  | 6, 0, 4 => 0x49008180b1a0518040c05a38281a60615416140406986e0b02050380368583016041080d86e020602d320760102c08210e4a58185b0581028036138080c0b118518048b05810281c60c83016710a00d8040c059ec08146010301604109658180b0208434036014a10e0b38851805270602c08146
  | 6, 0, 5 => 0x30b6040a00d4040c020504a6369709c180b02021804d10602c281a6010301604631a58048005810281c60101816040a0ad8052d0602c781466383016040a00d8040c05cb00814695808180b02051800023082cc01a505810281c9500d832020602c426961b808160410c29a42060581028036
  | 6, 0, 6 => 0x11847a0b021818040c058bc28726010310a0b020518040c05940283f6000081604108a540461020504a1c60149c0c0b020518000218844081452583074040a00d8040606060082163083016040a0c98180b02050e40360103030040a0a58c220058102860613808180b1e02184e021882c08146
  | 6, 0, 7 => 0x102c281a3307184e020606016106064bc16040a0218001905940281c53083016140d00d84e310602c080861b95416040a00d800370102c4614501030bc11020518040c05918282960303016140d00d84e02030303004601184180b1a0518040c0a0684a03625808180b10869804061e81028086
  | 6, 0, 8 => 0x301a040a00d46e550581028a460101830040a0a58180b1f0500e0360003016990380d46e020602c421a60602c0821018cd8180b02051b00360c808180b022198040c05884345f601304180b020858320206010422560102cf6140e4a584e020616c081460009c18040409540499020504a1c6
  | 6, 0, 9 => 0x101816460a0a58040c05810001c600064180b1a85140487059c42803601030160410cc1804063082c681460102c08450a0a58040c05850349c60602d32140d00d8c20c0581028896000093c0b02051404d1060f4081468583016040a00d804200602c281a640080180b02051800020602c08215
  | 6, 0, 10 => 0x80821128714180b020204203613808180d020518040b23010282961382c08140e00d81c020602d56146012d016040a07184e020602d32076030307a040a00d80002060440807501150c20b020518040c05810293263088018040a0958040c05810288a60581028210e00d805310602c08216
  | 6, 0, 11 => 0x1b864040b3885184e0c05810100360135418040a0958180b9981028036010304c0b0a069804060602c8c14600008180b1a08546e8b0602c0814601320180b020518185605810280363e008180b02085800020602c1414501030160422851804870602c082160602c08216300d804611002c08606
  | 6, 0, 12 => 0x9a808180b02085a5c0205810281c6010301646020518040c4a82c0814606154163c0a02186e020602c281a60602c0814018cd8040c2a82c0800601304180b020518040c1e82c7814600008180b3d8514000c05884340350103016040a4d1832020602c081260625016040a00d8180b0a06806596
  | 6, 0, 13 => 0x14a016040a07186e0205810287263e0080c0b02085896023082c086060103016040a4c180406058108a146010190e0b020858f80205810282960121c16040a0a58180b02050073660101816230a0718044f060601604601018c21802051804af0602c081460c80818990a0958040c1682c08146
  | 6, 0, 14 => 0x102c08140e0ed804060c264081461380818110202184e020602c421a60c80816140d0718180b02238420360c8093c0b02001805370602c08146011841865020518040c0581042b76060f416041080d805310602c081460121cc20b0208586e064582c081460000818ce02001404c80302c08146
  | 6, 0, 15 => 0x602c08140400d86e023082c281a61383016044700d8046105850345f6010181646020518040c05ce8082160003016040a0c94040b020843803601032720b020858040c05ce0081461b8080c0b0a06980c0b0205006336010c416040a071804066082c0814601184180b0a1718180b0205010ad6
  | 6, 1, 0 => 0x602c08711080d805370302c081469103016040a00d8000c05850340350602c78040a00d8180b0205006ae6010c416040a1d580037010340814501018aa0b118519820c0585034036000301604040ad41c020602c082160602c7c040a0cda340c05810280360c83016500a0fd8180b020518c036
  | 6, 1, 1 => 0x121c0814128718da060602c0814601018173b02051800020602c288a501030220b0a0698000c0581028895000080c1802085404312a82c081460101816040a25d800020c010282950302c08140400d804b20602c0814694080180b020518044f0602c281a60103016040a3298040c1a81028256
  | 6, 1, 2 => 0x13808180b0a0698040b0205038ad6000081865020854002701018300450602c7c040a0218180b022382803636984180b020518f8023082c081460c808180b02001862200602c081460121cc20b02051804060602c286e61b8080c3d020518045705810280860103016040a4f18960206060281a6
  | 6, 1, 3 => 0x8ae0b0a06946e5505810281a60102c08140e00d896020602c7814681808180b0a0698000206044281a594258180b0205190e0c058503403601184180b021fd800271882c080850c808180b4c8018006105810c00350602c08149e80d8000205918282950001816140d00d400200601028255
  | 6, 1, 4 => 0xc8080c0b0200186e020602c781460103017110a0698185105810280860c8307a0b0a0218040b02051481c601220180b0205181c020602c08146010181614108698040b02050c029601184180b41011a12020602c081460102c08140e4f9804c10581028596010301699038719a20c0581028036
  | 6, 1, 5 => 0xc808180b8f051816040a0700663601018c20b021fd800270602c089a50121cc20b1a05181855088102808613808c20b021818000205810001c5010307a110205184e020302c281a60302c088e0a00d8c2311002c081462583016041080d800020602c8c1450c984180b2805186e020602d4a146
  | 6, 1, 6 => 0x103016040a475800020588c281c53e0081818020518040c2a82d320761b83016041080da80200602c08146000187a040a00d4048b0602c082160602c281a5b80d8960b02050101c60133c180b02085818180585034036258081826020518040c1d01028ad60602c08149f80d8180b3a01028036
  | 6, 1, 7 => 0x1304180b0b05198e0205810421c60c808620b02051804061e810282160103016210d0718040c0581282146010300814128fd800020302c8c145000dd160b020514040c05810243f601200180b0208581c023082c081460101816230a1fd8400c05810280360102c7c040a07181c020302c08146
  | 6, 1, 8 => 0x10190e1802051800025782c0814501030081412a35804061d010280360102c08210e1c98046f05810281c600030163c0a00d46e0205810e221601019160b0208584e02030f408146060f808141280d832021e82c281c60122c16040a0a58046106010422560602c0814a180d8040c0581029426
  | 6, 1, 9 => 0x609816040a00d832020616c08146010313204108958040606060087f6a2008180b0205184e0c05840280360602c28600d00d800190602ca0215012000c0b020858183d0c010280360120016040a0a58052105810281c601184180b0224183e020602c081463e0080c18020518040c5802c08146
  | 6, 1, 10 => 0x1b809a20b02051804cf0602d321460102c08210d0718180b020525403613808180b1e0518040b0a068388d601514180b020518040c3d010282561b83016040a00d8180b02050be03601030160410ca58040c2a82c421a61b95416040a0219240206010282560c808180b280018040c0a02034256
  | 6, 1, 11 => 0x1383016041080d8320b02050380360103016040a3d1a88020302c08146258081811020519d00c05810280366380816040a071832020602c7c14697008180b080518049e0602c0800600008180b0a1b9400372a82c281a5010300814128ad8006d0602c081450142c160410871800020604478145
  | 6, 1, 12 => 0x103016040a5218040c05850346361382c0814040718040c9782c082161b9547a0b0205198e020602c08c661b80818110205186e610581028036010301604000fd8040b02050387260102c081414b0da8e0c05810280361b81816040a00da8c020616c0814607354180b02051804066782c08146
  | 6, 1, 13 => 0x11101811020518040c058102949600008c20b021fd65c020602c082160000a160b024294046105850341c61b808400b02051804800602c681460101816040a3d18163e020b82803601030167b0a4a58040605850341c6000c4400b02051400020302c286e50c808186f058518006d0302c08145
  | 6, 1, 14 => 0x25808180b021f5800270602c101a50102d32140d0718180b020504203600009100b020514181105810280360602c7c14018ed80461060d028256014a0180b020858050b05810281c6000081699038714040b02051b01c62783016040a00d804060602c462160103016040a30d8040c0588c28296
  | 6, 1, 15 => 0x101028250e4a58000c088102803500008180b02219404060581029296010300814129658740b020503803601018aa0b0a0698040c05810294a636830300b0205184e0c058102803601031680b02051804310602c08216012a1740b020518400c05810287260c808180b108698960c0c01028036
  | 6, 2, 0 => 0x1184180b02001970020602c281a60302c08141080d8040c05840280360102c082163071804cf0602ca014601018180b0200184e0c1e82c0808630880180b0a0698040b02020421c61b808180b021f5804061e810281c60015c16040a00d404060581028c360101816230a0a5a060c0581028036
  | 6, 2, 1 => 0x1184180b1185184e022b82c081460101916180205184e0206044081461b808c20b022918040b0205038336012a016040a00d84e020602e3c0461381816040a00d8000205884341c597008180b020518000206060087f50115c16040a08584e0205810101c60602c088e0a0cd8400c05810281a6
  | 6, 2, 2 => 0x103016041080d804c10601028256010f4160410871804310602c0814600008c20b0224140019010301a145012000c18020518040c0581042ad601032980b020858040c05810294b601018aa3d0205186e4b2a82c08146014a0180b0205180487060104225601030163c0a071804d50602c281a6
  | 6, 2, 3 => 0x6883016040a021804069402c081460102c081404071804063082c461461bb0416040a00d8180ba68102803601030160410a898180b02084380360602c088e0a021a5c020302c08146000080c18021fd46e02060503425600008180b02049418040a0940633607064180b280518040c0599c281a6
  | 6, 2, 4 => 0x102c08141480d8040b1e010281c601018620b02051800024f02c08005a7808180b0205184e020602c08a46014a0180b1a051832023082c0860601030163e0a0fd86e022782c0814601018186f020518040c2a82c781460c8080c0c1e8518054e0602c082160102c081463071804ba0602c08146
  | 6, 2, 5 => 0x8180b11885400020602c6a0750103016140d09186e020602c087060009c180b1e0214040c020512e256010301604470cd818040a0204a0360c808180b998518040605850fe1a66a080180b02051804611882c081460102c0814041d5804873082c089060101816041080d8000205850341c5
  | 6, 2, 6 => 0x401b4180b020518f8024002c08146012010e0b020518400c05810280860102c088e0a0718040c1c02c081460103016040a00d804790602c0814600030281a1280d4040c1d02c281a601500180b020518f8024582c081462589c180b020218000c05940283f501030163e02085818550581042036
  | 6, 2, 7 => 0x121cc2040a095800200602c281a5000080c0b11885400020588c2829501200180b021fd8000222044081450103028210d095804f50602c281a601030de0b020858040c2882c082160101818181185183202060f41621662008180b0208586e270602c080860121c16140d0718040c0581028a26
  | 6, 2, 8 => 0x101028250e00d8960205810421c61b89caa0b020518180b02050066360021c16710a00d4040c1e810282461380818140d0958040c05812a214600008180b0200141804470504a03601484180b02085804061e810287f601018de990205186e55058102821601540180b02051832020601000256
  | 6, 2, 9 => 0x1030163e020518400c1e82c081460103016040a315832020602c781460103022040a0718c20b02050380360103016340a00d8040c058104352601018160410c2981c370102ce214601184180b4c81d800021882c082150302c08140e00d9006d0302c081460602c08143300d800020602d32005
  | 6, 2, 10 => 0x102c08710a18d84e024382ce214601030d00b02051800020302c080050108016040a0718040b02084392a6014840c0b0208580521058102829600184400b02181404ee05810281c61b808160410871832020602ce22160102c281a5b8718041805850341c6012000c0b021fd81c020601028256
  | 6, 2, 11 => 0x3e008180b118518040c2a844081460103016140d0fd8320b02050101c60303074040a00d80406058f8081460315416040a00d804060581028c56010301604109c98045a0602c0814600008185b020854180b02050068960c83016041080d804430602c081460121c180b02001816990205038036
  | 6, 2, 12 => 0x110c0c0b020518180b1f0503403601184180b108698043d0c010281c605810281ca980d8f8029782c081460103016142f99986e022a82c0821601030160492851804060602c421a6a383016040a0218040c05850342960103030040a2b58040c0c02c082b60602cd4041080d80002058f0281c5
  | 6, 2, 13 => 0x8180b351a54040c2f02c0814600008180d020854040caa02c08216258081818023618000b020843803563830aa0b020858180b022684203601018b40b020518040c05810295268189c180b020218040c05850348d60009c1811020214042605810281c600008620b0205144e0205840281c6
  | 6, 2, 14 => 0xc83016040a00d80002031bc0814581808180b023618960206010282460006404061e85143e610602c081460101816140d0a5924020602c281a601484c20b0205189e0c05810280866a83016040a00d84e020602c08d860103016040a23d8f8020302c4614689808180b0205184e020602c20086
  | 6, 2, 15 => 0x1b83008141280d8320c05a6428036010307a040a0a58040c0581028726ab83016040a00d800020602ca00051882c08140400d804cf06010282567400816040a071804610602d18146060e816041080d81c020602c080060103016040a5598195505810420360101830040a00d8040c3d02c281a6
  | 6, 3, 0 => 0x898080c0b020519d0020602c080860602d04040a00d800312a82c08145a380816040a071a5c190602ca01460602cd4040a00d8040c328102803625880180b020518040c05850342b6138081604108718180b02050fe0360121c620b020518040c058102958625808183a0205180406060f408216
  | 6, 3, 1 => 0x63830aa0b020518180b02051340360c8081811020518180b0205007596000080c5b020515820b020503803605810a0140e00d86e200602c081460c81816040a00d800023c82c081450103016160a00d924023082c0860601184180b0a0698050e0602c08146100301604698518040c0a0684a1c6
  | 6, 3, 2 => 0x14841818020518040c058d0287260602c08141200d800024002c087f50602c081401d698000203060461450581028070e00d800c105810285950302c08143f80d804061e810282960101816040a1c983202060f4301460002c08140e00d400023096c081450c808ae0b020518040c058f828076
  | 6, 3, 3 => 0x1b984400b020518044f0602db214601030081412ca58040c2a850342560113c180b02021896020c010281c60602c08080380d8195505810280360602c6a040a00d8040b02050395c6ad83016040a00d804063082c281a60102c0814108718041105810281c61b95416040a18d832020602c285f6
  | 6, 3, 4 => 0x1018ae040a0a58040605d7408146014840c1802051818040a0844a0360121c160410c298040c0581042c660c808180b02289a060205810281c60000822040a07150e0b0205038036014b4180b02051804060588c286060012c1826020514040637860081461b808180b7105184e0205810281c6
  | 6, 3, 5 => 0x602c0814af00d8040c1e82c283f627880180b020518180b02051200361383008141280d8180b021b028036060601604018cd84e0c05810101c60102c281a0e4a58040c0b8102803691008180b02085800020602c421a5014a0180b0224184e020602c08c660103016140d16584e020602c08086
  | 6, 3, 6 => 0x103016040a581804060581042c660103016140d2298180b022380e036011e416040a2dd804d40602c081460c83016500a00d8400c058102821601018c23d020518040b02050102960122c180b118518180b72010280360157c180b020519500c05810280360602c08ab0a00d8040c0581028f36
  | 6, 3, 7 => 0x1030440b020518040c05810436169700818040a095800020302c421a50000816140d0a54040c058111c2160615416040408584e020302c0808601200180b1185184e200602c081460007c180b020514040606060281a6001f0040b118514040605ccc081460c02c08140e00d800061d01028035
  | 6, 3, 8 => 0x1184180b1e051804064582c46146014a018040a0958040c0581028c6601032c60b02085804060602c7814613808180b0223984e0c2a82c080860103016710a0fd8180b020402803600064180b280016c4020602c281a601344180b02085804870602c421a61b80818e5020518040c0581028f86
  | 6, 3, 9 => 0x13808180b7105180c0c05810420360602c08141480d8040c05d90082160103008211280d8043106010282561b864aa0b02051804800302c461460602c0814018fd8180b02050063960103016040a4158180b02084062b60602c281a018cd804c10602c281a60615416040a0cd8051a0602c08146
  | 6, 3, 10 => 0x31c180b02319404200602c082163e22c180b02051800020602c0e9750121daa0b388518040606098081460101816040a31980002030f4082150602c08144680d804040a0204a1c601031605b020518040c0588434b76000087a040a0a54040c0c02c421a60102c08140e5958c20c0581042036
  | 6, 3, 11 => 0x302c08141480d9240c058102803691008c20b020518000206010286b500008281a12871432020602c087060103016040a5858180b0a02034036910080c0b0205180406058f0081460302c0814018e58180b4c810420360101816040a4158040c058111c146138081818058698320c2882ca0146
  | 6, 3, 12 => 0x159c180b0205181c022882c081463e019160b0205186e025402c081460602c0814018ada5c020602c080060121c16040a1c9804a80581028bf600008180b1e0854040c7802c08146061e816040a00d8040cb182c08146000dc400b0205146e020602c201460102c08140e5998f8020602c281a6
  | 6, 3, 13 => 0x602c08140000d8f8020302c281a60102c08140e18d8c20c05810280360601028250e00d84e020602c2021600008ae040a0a54040c7902c081460c80818ce020518040c05d9008146010307a1802085832270602c08086015a0180b0208580406058111c1460315416040a021832020602e9a146
  | 6, 3, 14 => 0x1380818260581186e020602c0821601184180b178518180b47050340360103016041097d84e020602c28ea600008c20b1a18144e02060f4300460c808180b000698040b02050cc1c60121cc20b0a0698180b02084065960103016040a4fd8040c059d008146b4808180b020518040c0208614256
  | 6, 3, 15 => 0x7008180b0a06986e5505811561466a83016040a0219d0020602c082160003016100a00d41c190102ce21460103016040a2718040c058bc081460602d32040a00d8180b02052d60360102c281a0e00d8000206010002550602c0814b500d80002060881614501080180b02051804610602c289c6
  | 6, 4, 0 => 0x3083016340a00d804960602c08146a3808180b0208586e020302c082161b80816040a0a5800020602c78145002a016040a00d404550581028636010307c040a0958046106044081460615408141280d8320205810421c60101818110205180c6105810280360c808180b023418002705810101c5
  | 6, 4, 1 => 0x3088016040a071804200602c68146000080c180a06944e020602c201460602c08340a00d924020602c08a460302d32040a00d8040b35010421c6015a0180b020518180b02052a60362a03016040a00d804061002c081461b808c20b020858040c05810288461003016040a0c98f802030f408146
  | 6, 4, 2 => 0x102c0814301c98320605810280860602c08071080d8040c05810296c601344181802051816040a0725203601030a2040a0958040c0581028bf6060e816040a0cd8000c058104203581808180b080518040c02052142560115c1699020518040b02260280866083016041080d8180b0214042036
  | 6, 4, 3 => 0x1018180b021f584e020302c20146b6808180b020518040605850c01a625808181802085804610602c08a460135416040a0718f8020602d4a1460103016140d509804870602c781460602c78140400d8040b020b828036000080c0b1e0514040c058100003613809500b020518044f0602c08216
  | 6, 4, 4 => 0x74008180b4c8518055505810421c60001816041080d4056f0602c0814613808180b0208584e02060441604601485000b020518000b02050520350302c0814019658320205810281c60103016230a00d80002059c4288d50000862040a0954180bb7010280360303030040a00d804440602c08146
  | 6, 4, 5 => 0x1200180b4605198e0c05810282b66403016040a00d800022b82c082151b8080814128718320205a64281c6000301604470cd418551302c08146015c0180b020518183a058102808681808180b020858000206044082154383016041080d8960c05850340363082c081401965896270103030046
  | 6, 4, 6 => 0x102c09720a0718040c05810297160122c180b0a069832020602c78006001f1160b02051404cf0602c281a60102d04040a0718002701030220450102c0814108a58f8020302d4a1461b808180b1a0518040b35010281c6000080c2602051404040a094392a60102c08143f87186e023082c08146
  | 6, 4, 7 => 0x121c16710a23584e020302c082161380816040a0a58040c020504a7260101816230a00d8000c0581028035011100c0b02051a5c020602d320760102c7c04170518040b025cc281c601138180b0205186e0c0585034036490dcaa0b020518180b0a068be0366083016040a00d8320c020504a036
  | 6, 4, 8 => 0xc808183d05801805070602c0814601030163e0a0ed832200602c081460606016041080d8180b4c8500e036012000c0b4605199006058102803600008180b0a271405280602d3207613808180b05051800c40602c082150102c08144d071804061e8102860600008180b17851404800602c281a6
  | 6, 4, 9 => 0x102c6a040a07184e020602c0814613830300b0200d804062702c081460330416040a00d86e023082c6814601019160b0a069816040a070063b61888016040a02180461060503425601030a20b02001804310581028036010301774020858040b02050481c61b808aa040a0958040c05810295c6
  | 6, 4, 10 => 0x602c08160a00d8000c058d028035ba808180b02051804062782c0814601200c20b021818f80c0581028036012000c0b0a0698000206044081454383016040a00d86e0205810681460602c08144b80d800040a09438035010e816040a07186e0205810295360102c0808038718055505810281c6
  | 6, 4, 11 => 0xc808180b38801924270602c0808601032040b020518040c05812221460602c081401b298040c05840281c601440180b020518040c05812ee146010102821128718040c05850352960000818040a03d4180b025d82803601200183d020518040c2d810280361b954169902051896d50602c08146
  | 6, 4, 12 => 0x604408140400d8f8060581028036015e0180b020518000203044081450321c16040a00d8180b0a084340360102c08144807184e02020504a1c60602c0814040fd8180b021804203613830f40b02021832020602d041461bb54180b02051a6a0c05810280360c8304c0b020518002005810281c5
  | 6, 4, 13 => 0x8180b02289404bb0602c081460c80816500a0718180b020516e036138301604040ad8048706044081460c83016040000d90e61058102803613808180b1a051a8e0206060081461b8080c1802051aea020302c0814601030082163095804a805810281c60102c08ab0a07180406458f408146
  | 6, 4, 14 => 0x10325e0b0a069800020602c087d56082c081401965800372a82c082154e80816040a0a584e610602c08086010301a040a00d8040b0205052ac60103016990380d86e0206194081460000818210d09544e060602c08086012000c3d0205184e0206010102561383016140d00d8040c9981028256
  | 6, 4, 15 => 0x90e0b3888553a020602c081460009c180b080214960c058d408146012a0aa0b02051a5c020602c281a6061e816040a021804bb0302c081460102c08100a071832020602c6a1460103016040a5e584e020602c288a60703016040a00d800020581028bf51b809820b020518040c2a82c20146
  | 6, 5, 0 => 0x101816040a5e58046105810421c63e008180b021f58040c020518c2560133c183d058518040605810421c60001830040a00d400022202c08145000080c0b021f54040c0581029656014a0180b0a069800023082c08a450103016041098d8180b02050102b60602c08213480d8040b02050383f6
  | 6, 5, 1 => 0x102c28080d0718000c05858280350102d32041087193a020302c081466083016160a00d800370102c681450103016040a419800e80602c080851b954160428051a440206010282560103078040a0958040c058843403600030ca040a00d4040b02050388d6010c4180b0a0698163e0205038036
  | 6, 5, 2 => 0x13808186502051804062a82c082160115416040a0a584e020602ca6146818080c18020518040c8402c081468f80816040a0718f8020302c087d63082c08143000d8180b02050b2336015e8180b020519240205810281c6138080c180205186e550581028076014a0c20b0218180c0b02050c0036
  | 6, 5, 3 => 0x25809100b020519160c058102803600008180b021c159e0c05810280360102c08210e54d8040c05810286360602c08143480d8c2200602c082160103016040a0c98000230810c02551b864180b280518040b02050382b601030088e0a0958040c058102875606154081404095a06020602ca6146
  | 6, 5, 4 => 0x1354180b02085924200602c081460602c281a0e00daf80205810281c60103016040a5ed8040c05850340364003016040a00d8180b02050105960605c16040a00d804790602c281a60102cf6040a0718040c05810102b60102c0814000718040c0585034ad63e0dcaa0b020518004f0602c08085
  | 6, 5, 5 => 0xc8093c0b0205180c8b05810280360118416040a18d8040c0581028896000302e040a00d4040606010282463083008141280d8000205840281c50c808180b020858000206338081450101816040a18d800270602c080850102d32040a0718040c05886141a625808180b022198320c058f828036
  | 6, 5, 6 => 0x3080180b020518046105810c003600008180b080214040605850340364001816040a00d8180b02052900360108018040a09580406060e8081461b954300b02051800020602c001a51b808180410895832020602d32216014b4620b020518180bbe810280360121c180b021c186e0b021c428036
  | 6, 5, 7 => 0xc80816040a0a58040c058f8281a60602c08149480d8040b020d0281c65c008180b02051800270302c080850615416140d00d8000e0102ce21450115016040a0718040c058111c2b630880180b020518960c05850101a60626408141280d8180b0a068cc03613808620b0202180461058d0281c6
  | 6, 5, 8 => 0x101816230a0218400c05a64081460102c08143f8a5a8e020602c0886600008183c0a0954000205810421c50c830081404095800020602c08d05070dcaa0b02051816040a068380360102c08501087184e870602c08086010d8180b02051804310602c781460c8080c0b02085924020602dc4146
  | 6, 5, 9 => 0x6010282501965804061e8102803601030a20b0a06980c611002c081461380818100a0958040c0a180342560602c0821018edafc020602c082160103016148506984e020602c089a64b184180b020518040b1e050101c601354180b02051832270602ca01460102c0807108718180b020b828036
  | 6, 5, 10 => 0xc80818ce020018192f058102803607008180b021c192c0c05a64081460c808180b4c851804060c010281c60155c180b02051804542a82c081460103016d6020858c2200602c68146070090e0b38851804610602dc41463f009500b020518000c020844a03501030740b0208584e020602c08246
  | 6, 5, 11 => 0x8167b0a07146e024002c081469703016040a00d8040c0581029186bf808180b02051800200602c082150f83016040a1c98040c05812e614601019aa0b02051800021882c281a501030ca040a0718048705810421c61003016041a0518960205850341c61b809160b0205184e020655416046
  | 6, 5, 12 => 0xc808180b2808586e023081028256a3008180b02051804a80602c082169403016040a00d832020302d321460102c281a0e4a98040b02050398061b80816140d07184e02060104225601030163c0a00d816040a070063360303016230a00d804c105810281c60c8080814128718040c2d82c281a6
  | 6, 5, 13 => 0x102f02040a071804c1058102863601030aa65020518000205810287556083008141280d8040c0585034726010601604108718620c05810280360102d321403871800020606008d8500008185b0a0694625505810280860602c0808018cd8320c0585034036010c47a0b02051804062a86008146
  | 6, 5, 14 => 0x10307a5b020518f80205810281c61b80816040a4a586e022a82c281a60102c08144b8718046d0602c081460581028080e00d8044f060102825625808180b020018040c0581042cd613808300b020718040c05b580814601030160403b198180b4c850063b60118418e702051800020602c78005
  | 6, 5, 15 => 0x102c08140e6098040c05810423f61b808180b020018000b0a0683803549008180b0805180002060f4160053f008180b02051800200602c081450615416040a26980002058d0281c50009c182605811400023c82c281a50000818dd020514400c05810a0146013d4180b020518180b8f01028036
  | 6, 6, 0 => 0x103016100a0ad81855058d408146011b40c0b020518180b1f010420360118418e71a051804060581042cd6000080c040a09150e0c020504a0360103016145b9998180b0223806336010301604108a58040c3d02c20146010c41811020518400c0581028076010181635020518046105810c0726
  | 6, 6, 1 => 0xc80816040007180002030e80814500258180b020514040c8e02c08216060e816140d00d8320c05940281c60015416040a18d4041102050101c60142c16040a1c98040c05810428d6010c4400b020518040b0a084341c674008180b020018040c058111c0761b808180b11851818550581010076
  | 6, 6, 2 => 0x1278180b020518320203060081460602c08218500d800020602ce200543880180b02051a8e020602c0800601184180b0805184e0205850341c6058111c140e00d800061002c081450121c18dd020518f8022a82c08146060e016040a00d8040b020516e1c61e82c08140e00d832d50602c08146
  | 6, 6, 3 => 0x700816040a07186e020302c4614601185500b02051aa00c058102803613808180b04069800020602c28525010301604090518040c3d02c0821600008620b1e0514180b020514803601030ac0b0a069800200602c681450103016040a33580406058104229649008180b020858040c058858c1a6
  | 6, 6, 4 => 0x102c0821348718040c020844a1c60103016990a0fd804790585034b760115c16040a00d8040c08810280360c830aa0b2805192c870602c081460103016040a0fd8040c058102839601030bc0b1e0518040c05810422b60c808180b0a25d8000b020b8280350003016040000d496021882c08146
  | 6, 6, 5 => 0x400c0c02c081460003016230a00d46e021882c0814601184180b020858040ca6810282560101816040a33590e611002c08146
  | 7, 0, 0 => 0x1184180b020500ee000103016040a001800023083016040a3000040c020504a1c601184180b0214028e02060f416040a021c96020602c08146c38090e0c05810288d700008180b0205056c020602c081410c29c00020302c081414b00124020602c0814600008180b0a02034c0001030169902085800020602c081446b000180b1f01028036
  | 7, 0, 1 => 0x3016040a06806c0001030160428085804870602d32040a3800040605a64081460103016040a07006e0001150180b02051800023083016340a300000025402c08145000081855020504ac0243984180b02051cf8020303016040a38080c870602c08147000080c610581028c0000008180b08051400020602d32040a30dc040c05810281a7
  | 7, 0, 2 => 0x1b808180b0205010e000121c180b020858004b0103016140d300000020302c0821501030300b4c81028e000000816040a0a544e020602c08140d380818550581028037000080c0c0c01028c4b0103016040a021e5c190103016040a3808c20c0c02c0814700008180b1e05010c00010301604038858000205810281c94b00000020602c08215
  | 7, 0, 3 => 0xc808180b0205006e0000008180b1a0514007c0103016040a300004870602c0814600008180b020512ec00000080814128714000c05810280801b0004e0206060160461b808183d0581028e0001030300b02085800020602d321403b0006e020602c281a60003016040a00c66c000103016140d17d800026083016040a300032020601028256
  | 7, 0, 4 => 0x8180b020516ec0240184180b02051c000c1e82c081401b00032020602c08006000090e610581028c0240018180b02051c0002060440814043000f8020302c08146000080c870581028c0001030161410869800020602c086010b09c040c0581028087004d4040c0581028c020322c180b02051c040c058102821633800000c0585034035
  | 7, 0, 5 => 0x70090e0c0581028e020615416040a069c00000101830040a2800040c05810426960c80818510581028e3725808180b02051c000c05810e21401b0090e0c0c02c0814701030740b0205006e27010307a0b02051c000e0103016040a3008183d05810282170103016040a06838e000102c08140e00d800270103016140d3000180b0223828036
  | 7, 0, 6 => 0x8180b0a06838c4b13808180b02051e5c020602d32040a380004800602c08146014a0c20c0581028e4b0103016040a085c00370602c081401b008180b02050101c700009160c0581028c000133c180b020518004b0602c081401b00004610581028606000080c0b02050c0d4725808180b02051c4e020602c08710a380000020619408145
  | 7, 0, 7 => 0x816040a06838c000103016040a4a5800020615416140d3000040c4c8102825600008180b0a068ccc0000064180b280514040c1e82c08140e380004800302c0814601030aa0b0205010e3713808180b02051c00370102c08710a300004064582c0814600008c20c020504ac0294030169902051e064b0103016040a38dc040c0581028217
  | 7, 0, 8 => 0x25808180b0205038e000c808180b0a069800029403016040a340c4e020602c08147000080c0c0588c28c190103016040a021c012e0103016040a309c040c05810282170103016990205006e0000008180410895404800606016040a38004e0c058102803601030aa3d0581028e023083016040a00dc04060602c081401b800180b0205042036
  | 7, 0, 9 => 0x87a0b0205038c026083016040a00dc040c05810a01401b800040c0581028ad6000090e0c020504ac370103016040a18dc96020615416040a3800000205850341c501030de0b4c81028e029421c180b02051c00020602e3c040a3000040b02050101c6014840c0c0581028e000103016041080d8040c0581028032cb80004310602c08146
  | 7, 0, 10 => 0x8180b1f01028c000615416040a00d800000103016230a2808c20c05810281a70012c180b0205010c024383016040a00dc4e020602c08140e38000406058102803600000040c0581000a020602c081410871c00020602c0814523008c20c058102872700008180b0208614c020602c08140380dc000c05810281c01b000040c0581028036
  | 7, 0, 11 => 0x64040c059c428c0001030160410869a8e190103016040a380000021882c081450012c040b0205038c0001484180b02051800000101816230a289c040c2a82c0814701030300b0205006e0001030de0b0205186e190103016040a3800040c02050c025600064040c1e82c28c020615416040a085c00c701030160410b12c32020602c08147
  | 7, 0, 12 => 0x80c0c0585034c190103016040a085c00270602c0814043008c20c058102808700008180b02050e4c020303016040a021c000001030b6040a2800320c05810280360103016040a18006e0290a1c180b02051c00c70103016040a3000040b02050392a60000a42060581028c001b80816040a0718000285830160410b000040c2d82c08146
  | 7, 0, 13 => 0x9c040b0205038c0001018183d020518000c1d02c081401b000040b02050421c601184183d0581028e000103016990a06986e020602c08ab0a3800050b0602c0814600000040c0681028a000002c08140e00d4000001030169903a800040c0581028d860c89c040c0581028e0001184180b0a069800370115416040a3008186f0c02c08147
  | 7, 0, 14 => 0xc808180b0205038e0091008180b02051800000103016140d2800040c058f00814625808c20c0581028e000103016040a319924370103016040a3800040c058102808600008183d0581042c0230880180b02051c00020602c081419b00000020602c421a50009c040c0581010c0001030173302051800020602c0821633000040c0581010216
  | 7, 0, 15 => 0x103016040a00c76e1901030aa0b02051c00026883016040a300004870602c281a61b808180b4c81028e0000008c20b02181400000101816140d2800040c058111c14600030aa0b0205010c024383016040a021c96020602d32040a38dc04610602c08147000080c0b0205010c2701030160408051c6e020303016040a3800040c05810e2216
  | 7, 1, 0 => 0x138080c0c0581028e000602d32040a00d804610602c081410b89c040c05810282b700008400c0581028c020303016040a085c003701030160410b0000002030f40814500008180b0a0696ec0001030300b0a06984e02061e816040a3800c20c05810280364909c040c0581028e000303016040a00d8000206010282501b00096020602c08216
  | 7, 1, 1 => 0x258090e0c0581028e02060f416040a181c6e020602c081403b800040c05810292a6000dc040c0581028c000003016041080d46e020602c08500a3800180b02050065960000818260581028c0013808180b08051800020602c28600d309c040c05a640814700008183d0c01028c0000008180b1e051400190602c081404309c04610602c08147
  | 7, 1, 2 => 0x818110581028c000113c180b020518000c05810280701b000000c058102803500304180b0205006c000602c08500a00d8f8370103016040a38dc04870602c08147000dc04610581028c00a3808180b02051800370101816040a30004e020602c0821600064040b0205038c020602c7c040a00dcf84b0103016040a3801d0020602c08146
  | 7, 1, 3 => 0x121c180b0205042e020602d32040a071c96020602c081430380004060581028216070dc040c0581028e0000008ae0b0205144e020602c081403b80206020602c0814600000040c0881028a004383016040a00d800000302c081401a8004e020602c0814613808180b0214028e002580818180205186e020606016040a3800040c0581028216
  | 7, 1, 4 => 0xc8080c0c0581028e000000818140d0954040c05810280319b800040c2a82c082160000818040a0204ac000602c08143000d804310602c0814043c0c040c0c02c081471380818180581028e00010301604108718040c2a82d32040a3808180b02050340370c808180b020507ee000606016040a00d84e024383016040a38004e020302c08146
  | 7, 1, 5 => 0x8180b0a06806c000118416040a0718040c2a82c08500a3800040605810281c600008180b02050ccc020602c08140400dc00020602c081431b00000024382ce21450c808180b4c81028e020602c081403871c04060602c08143fb89c040c05810286070c808180b0205000e1901184180b02051c00001b95416040a2808180b02140281c7
  | 7, 1, 6 => 0x1030aa180581028e0001354180b020518040c05810e21401b800000205810421c50000816040a072a6c0030880180b02051800020602cd40410b008181805810281c70103016044705006e0001018aa0b020518040c1e82c081401b80032020602c0821625808192f0581028e000009c180b020214000205a6408140e300818550581028077
  | 7, 1, 7 => 0x40b0205038a000103016040a269896020602c081456b86404870602c081470000816042805038c000c8080c0b02051804060602c081414b8090ed50602c0814700008180b4101028c0001030166a02051800020602c08143fb0006e02060102825600064040c05a6428c00010c416040a0218000206554160410b00032020602c08146
  | 7, 1, 8 => 0x1b808180b0205148e000121c16040a071832020606016040a3a4804610602c081471b808180b0205006e000003008141280d40002060e816040a3000040c05810100760000819550581028d2e13808180b02051c00020602c6a040a3000180b02050063b600008180b0205048c000102c081403871896020602c081401b800040605810287f6
  | 7, 1, 9 => 0x8180b020507ec270103016040a00dc040c05810282101b8090e0c05810289070c808180b02050c0e0230830169902051c00020c02c08140e30080c0c05a640814700064040c0594028c00012a0180b0205181c190103016040a3800040c05810289060009c040c020504ac0203184180b02051c00001003016040a2800040c0205042256
  | 7, 1, 10 => 0x8c20c0581042c0001018180b02085800020602c081414b008c20c0581068147
  | 8, 0, 0 => 0x8180b0a0694040c05810280860103016040a0698040c05810280360000818040a0954040c058102860601030300b02051804870602c08146000080c0b020514040c058102807600008180b020514040c05810a014600008180b020854040c05a640814601184180b02051804060602c08146
  | 8, 0, 1 => 0x205810281c50c808180b020518040c2a82c081460103016040a07184e020602c081460103016040a0858000c05810280351b808180b02051896020602c08146010301604388518040c1e82c08146
  | 9, 0, 0 => 0x20602c08145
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
  | 0, 0 => 0x491203ebff6fafdbbcd7366e0006edbffe4490daffdbc964490
  | 0, 1 => 0x500e12bfffefadaf9d97c3f84a8ae1c95736ee325dbbcc964490
  | 0, 2 => 0x8aefdbd43626050d851496d59c5cb763c96dd9faff1ed5724480
  | 0, 3 => 0xff91ac4aad229869320c3c07b5056effe8c991fffd9bc2bfd7bd
  | 0, 4 => 0xffb5672be4490751e36940284258d9983ff66f0da4a98fd64490
  | 0, 5 => 0x5ed9b8543f84aff912414f6155004a98f7f66f00500243ff66f0
  | 0, 6 => 0xffff36bd244807d912415364c0002443029bb6ff5ff36bc24325
  | 0, 7 => 0x2643d73ffefdef9f95f766f000489822bbf6f006edbebfffff
  | 0, 8 => 0xfa910017766f025b5673ffffffffb567082d50c869120000990f
  | 0, 9 => 0xf5b5673ead50c250024368910cfff1ed7ebff6f7ddbbcfeb6660
  | 0, 10 => 0x8fe1ed683d008f090003f3fcca5cd1a8208990ff0d8101724480
  | 0, 11 => 0xa02602bffe7f5d06e12aac9b3faaf5cb7eb6660006e1297366e1
  | 0, 12 => 0xa5b767884911c8ef1e97fe44900000c94000325f5ff77882d008
  | 0, 13 => 0xfffdff688990fff9124097fdde550a34b7b6ee358489837bffef
  | 0, 14 => 0xdef1e97fe47b50a00c95f7ffffa32647c28022150d810096d498
  | 0, 15 => 0x20b5433fffcda25b5673ffffff5fd9bc3c2d008f3fe169736ee2
  | 1, 0 => 0xfcffba896c5948ae7cbe080000d0fe129f6d59c8a60c97ffffff
  | 1, 1 => 0x41497ffff03004557366e0fa910028c911c006e53bd7fdde
  | 1, 2 => 0x820200ff64490fff1ed62b972d8ae5cb7fffddeaaffdbc92d488
  | 1, 3 => 0xaff1ed7d7fcdaff9124284991eaf2767f69bb6f7dfdff0be47b5
  | 1, 4 => 0x5fd9fd7cbf84a5cd9b8096d4980c01e97692260a324477692a62
  | 1, 5 => 0xffff368000000000e1281400905cd930009bb6f2f91ed7d3fcca
  | 1, 6 => 0xa30004096449058ffdbe3f87b50000003f2d488aff5ef7fbf7ed
  | 1, 7 => 0xb00cd5f766f05ed9b8280990ffed9b83d244805dd9bc3fed59c
  | 1, 8 => 0xffdbbcf680000056efffff66f00500243ebf76df0fedbdd6d59c
  | 1, 9 => 0xfcd9b82bfc7b5da4a98e9edd9f8fe1ed401ba6a0a00c97ebff6f
  | 1, 10 => 0x2643f7b66e0fc91203f766f05491201436040faf1c9769bb6f
  | 1, 11 => 0xf91ed63e0490aef5eb7fe449178d998096dd9e549120096c594
  | 1, 12 => 0xdef9f977fe7f5aff5ef603b84a8ee1e957364c08ae1c957366e0
  | 1, 13 => 0xaf01ed63f87b5da489868c991f586edbe8dbb7fda4a98ffe4490
  | 1, 14 => 0x8ae1c957766f0f1fe5780000000a4a98e2b872525b56762baf67
  | 1, 15 => 0xa32647801bb6e5dd9bc2964490f0fe1297b6ee370fe12801bb6f
  | 2, 0 => 0xfdb56700008020000001d44090fff5ef62f87350a00885612260
  | 2, 1 => 0x25b5673d764d0006edbd7366e0fafe9af412842ff916562b8725
  | 2, 2 => 0x54d9b83d3fcca5cd9b8284911cffb567001bb6fa7b5673f7fcda
  | 2, 3 => 0xff91651d7f5dc0f01ed76b872558d9983c3f94eff91241400000
  | 2, 4 => 0xffffffff7fdde50fedbc0c0335f5f1653fed498fefffbffbc7a5
  | 2, 5 => 0xf0f0003fff7fcfdffbe97367e5fffdff41405940f01243f7fffe
  | 2, 6 => 0xfe91200009008ffd9340012b677cfdba0080001fa90003690221
  | 2, 7 => 0x4fffbc14049020b443000180a7cfdfb3736ee2d0ea109737eea
  | 2, 8 => 0xfff9fd7ffd7bdf0fe53fffffff00a54328c981a25b5ef7ffc7b5
  | 2, 9 => 0xfffdbe3e3fa6a70fc123c36842000a1080dbb7f000088483fb6f
  | 2, 10 => 0xfcfffbc000803daebd9f6baf670c01a8369284227b5677d7ffff
  | 2, 11 => 0xfcf1a8012d58c78fddb03c0594f0fe9a801932d006cdb0280000
  | 2, 12 => 0xfff5ef43c07b50f01ac37a4480da81003fedc9ad84a9880c0010
  | 2, 13 => 0xf0fe9ad73feeaffffff80c991f20fe1281366e0fffd773ebf84a
  | 2, 14 => 0x25bf77897f7fcfffffff4368422fb5670b6d7bc050e36bc3f84a
  | 2, 15 => 0xffb5263ff6cd25cfdfb3fe46b00026cbffbe7e50100043f7f7fc
  | 3, 0 => 0x3407b45dd9fd0100480
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfde0383ff00000018c73f7e000fdffffc080000fdc0003f780
  | 0, 1 => 0xff1e3ffffffe000fdc0383f80000e1c0073f7e3000018c000000
  | 0, 2 => 0xfdc0003f7e000fc07c03f79c1c0007c03f79f00e1c0073f780
  | 0, 3 => 0xff0218c7ff063e3ffe0c7c07ff1ffdc038c081ffffff8003f79c
  | 0, 4 => 0xffffe70000000ff1e3fffc086300fdc0073f7e0ff0218f800800
  | 0, 5 => 0x1ffdf8c03f0001c000000ff01f000018c7ff7e01f003fc03f700
  | 0, 6 => 0xfffe00383ff801c0000003f78000fde707ff7ffe0fe003800fff
  | 0, 7 => 0x7c73f7ff1cfdf8073f7e000fdf8003f7ff00fdc0003f7ff
  | 0, 8 => 0xe0023fc7ff7ff1ffdfff83ff00e0ffe707ff763e3ffe038c081f
  | 0, 9 => 0xe0ffe7383ff00ff023ffffff9cffe3c0003f7001cfdf8c03f700
  | 0, 10 => 0x1fe1ffc03f000e002003f3f8001cfde038c081fe0fe000700000
  | 0, 11 => 0xe00200073f7e0e0fe003fc087f00fdc0383ff0000fc00073f7e3
  | 0, 12 => 0xe0ffe7000001c00fde03fc08630001ffc7c07ffe0ffe7003f000
  | 0, 13 => 0x1cfdff3800800e00200003f79cff023ffffffe31c0018073f7ff
  | 0, 14 => 0xe1c03fc0fff1f01ffc73f7ffe0020707c006300fc00003f780
  | 0, 15 => 0xfdc03ffff8000fdc03ffff001ffdf8383f800e3fe00073f7e3
  | 1, 0 => 0xfcfff8003f78000e1c7f8c080000fc00073f79c00e1c0383ff9c
  | 1, 1 => 0x7c03f7ff030007c03f780e0020038c081c00fde7383ff00
  | 1, 2 => 0xe30200ff008001ce1c0003f79c00fdc03ffff9c00fdc0003f780
  | 1, 3 => 0x1fe1fff83ff80ff023ff80081cff0207fffffff1cfdff07c07ff
  | 1, 4 => 0x1ffdfff8ff8001cfdc0003f0001c01ffffc0860e302073fc0860
  | 1, 5 => 0xe0fe00003f780001c3fc00009c1cfc0000ff7ff1ffdfff83ff80
  | 1, 6 => 0xe3020007c00ff00fdc007f87001f003fff3ff801ffdffc73f7e0
  | 1, 7 => 0x1f001fc03f7001ffdf8380081ffcfff838008001cfdff3fc081c
  | 1, 8 => 0xff0218ffc08001ffdffffc08601f0000003f700e0ffffc03f79c
  | 1, 9 => 0xfcfff8003f780e0020038c081f00e1c0003f7e01f001ff83ffff
  | 1, 10 => 0xfde7fffffe0fc02003f3ffe0000000003f780e0e3c03fc087f
  | 1, 11 => 0x1ffdffc7c000000fde03fc080300fdc0003f79f00fde00038700
  | 1, 12 => 0xfde007ff7ff00fdc0003f00000e1e0073f78000fde0003f700
  | 1, 13 => 0xff03ffc03879cff021838c08001cfdfff8c087fff02003ffff80
  | 1, 14 => 0x1fe1ffc7ff7e0e0fe0700000ff1f0018c7f876300fde7c038763
  | 1, 15 => 0xe30207003f7fc1cfdf83800800e0ffe007ff7e300fc00000007f
  | 2, 0 => 0xfcffe738c08031f0018ffc08ffffffe700f871f1f003fc73f7e0
  | 2, 1 => 0xfdfff83ff8000fde7073f7fffffe18f800800ff0207c0387ff
  | 2, 2 => 0xfdf8383f8001ffdf8f80081cffffc007ff7ffe3ffe73f3f800
  | 2, 3 => 0xff03e7003f79c1f01c03ff8f0000fdf8383ff9cfc02003fc0800
  | 2, 4 => 0xfcffff3f3ff9c00fdffc0c07ffe0e3c03fff800fcfff83f38f00
  | 2, 5 => 0xe0e2003fffffcfcfff8073f7ffffffff000079c1f00003f3fffc
  | 2, 6 => 0xfc0200003f000fffe0000007ff1cfdf800c0003ff02003fc0800
  | 2, 7 => 0xfdffc00000000fde7000001f1cfdf83f3ffe0e0e200073f7ff
  | 2, 8 => 0xfffff83ffff00e0fe07fffff9c00fde738c080000fdfff838f00
  | 2, 9 => 0xfffff83f3f86000fc003800800000018c0ff7ff000018c03f7ff
  | 2, 10 => 0xfcffffc000003ffe3d8f838f001c01f83fc080003fde7f83ffff
  | 2, 11 => 0xfce3c0003f79c00fdc007c079ce0fff8003f79c00fdff07c0000
  | 2, 12 => 0xe0ffe7000079c1f01f83fc0800ff02003fc0800fc021800c0000
  | 2, 13 => 0xe0fe18c73f7e0ffffff00c001f00fc00003f7e0ffffe73fff800
  | 2, 14 => 0xfdffc03f7fcfffff8383f8001ffde7073f7fc1f1c3ff83f8ff
  | 2, 15 => 0xffffe03fc08001cfdff3fc0fe00001ffff3ffe0030007ff3fffc
  | 3, 0 => 0x7007fc1cfdff0000780
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 387 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 387 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 387 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 387 then wireAt i else 0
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
  | 4 => 86
  | 5 => 1372
  | 6 => 2448
  | 7 => 444
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1fc036fbb627323b82743e9b0d02aa2b095bb48aea78debadeb56c0ad7a7948acf8ecc5ab679807aaa49eefaa97823fa91f2d2ba7101f2ca66102a6a61f17a7a06fe64da031b7949e7227629a924a9b9993532d96b28fd69100ceb3849329f68180bc2980fef4617f6e37797d6e1dfc7d02a2b6746062496bd294a36a3978316984b74061d61cea61bddea85be91992575f7949540327fe531412f150b38ea24f6af4be4a0480c148987d09459b62de43ea741d392e38162edfca232e9ddf2429221c1e2729cd0d257e96f31c77b5a014e64555148ce3d113f015780fc1eab50efd03fb0a9c876d0964c278093cb4f406f90242063fd31205d7a1fa0564f957
  | 4, 1 => 0xfec197a1fbf36392fb7b197cfac74ef9f901f4acf8423430f6dbc480f310d853f148273bebede1c1e73de706e3d7826fe12e6acae094257fdff1ec42db962947db1c4a9adad47a93d573fd28d43cb342d1f29910cbed196e
  | 5, 0 => 0xafd77660adf58270a279a3b0a1ced91099ab9cb099a3938097c82d609584e39094f3b7d09465c0208beeedb08a735cd0899d9800885eb9c0871e9ba0857d54b082bb2f908075e120806fdc107f0bb6707e6787d07c2485507c2237e07805d56077aa0330762764e074d774c06fa793406a9defe06a4bfca06415e2c061631ca05db8a0b05bc3f2405999f0c05587d840558607c04ee8c0a04c3cfaa04bfe0c6049e93d00473d7700459886804578e2e0441ccc403dc8edf03bef12303ae1a7f038bc538037a4b93030ef44a03093b3202d39cd502cc4642026978fc025dc5c70208c12901f68851013a846900d29e8700b058ab00551d1500370b890020719c
  | 5, 1 => 0x1946476a1945fb98193517d3190ed45118e54d9218b6b8fb1837d44a17f8b54a17f20b8417eb3fac17a881b617273acf1662e82a15d8494115a603541572a7d614e17f6b14d97ee7149b88a8146676d2144dd2371446016a13ff38a713eadcaf13c71fb313c4fd0513b26aca137692ce12a81bdc1278f540126ee916125636cb122bfa8b11972ef01181560e10de97a01043ce5c103ad6210ffa40a60fe743f90fe522eb0fc643ca0fbfdbbe0f4bf5c00f4b48030f2a57110eac3e2f0e5ba5d30e3222bc0e304d250e0a2b3d0e031ba80dff8c9c0df3a9c50dbca4380cf2822d0c94a4800c3ac9150bf8a72f0bc7d3530b3def340b23c34d0b087d990b075729
  | 5, 2 => 0x2515df9724a2c64224953d8724687af0242ecdbc2406296a23fa6b2823775b2e232d4de12328ac7222eb719d229e914b227b6d76225b211222529dfb21d756de2198a64d218ecfe32154a44c20f3c96320e538c62091913f2041fecf200d9b281f7a55081f7346d31f16380d1f122c491ed0414a1ecd59561e9ff3171e9c1f5e1e6336a91e5a345f1d7377e91d1ad80f1cf440ea1ccbe4801cc81af11cbe6a311c8854931c3abc151bd3f9401bcbe60d1ba705991b3256001b28fcef1b1b4dc01b07e9c91ae126f51a79c0ee1a7521cd1a71c06a1a500f261a37d5ef19f7215819e613ba19d16c1c199729e319821f74195f6136195ecc8b19513f5b19503da1
  | 5, 3 => 0x33bcd58d33abbfee33752c43331f106232fe338a32cf182831e2e26c313215763121624b30c8a66a3059be4d3046a037303119292fd85bf32fcf7f942fa143532f8f2d3e2eaa22502e9e43aa2e3ae20c2de0f8792da2906d2d917d582d5201642d24ee4e2d11d3942cc03fe52ca1df012c91411a2c7e54e62c6568bf2c5960b12c466e8e2c126c032b9ede372ab364e129c3b2d7297e7a7c29491ec22946e4eb2916a3da29112bdf28de811228c8fcf828bf11b628be402e28bab70b289cdcbb282cbf4f282927e227ef54dc2755609327337772272a3a102727116626d56f66266f74b72654e857263718a825fa1b2c25f8324425e942c72579330425500662
  | 5, 4 => 0x3fb0e52a3f6e3d783f621edc3f4f968e3f1d3b313f0a5db33ed1fd943ec27a7d3eb2e39a3e51d6f23d8a95c03d7ea3f33cf96d553cf4bd783cb3caff3c76361a3babeeaa3b99d9eb3b66ce183b3933743b321e8f3a96f6853a68c7b13a521e133a45eda639fae14239e7e03239d5fbf539aeb8c239ae806d3938a035391482c5390d6dc638dedaf238dc9ae43899fe8b38540fd83849898337f3c48637f1b88137e35a6c37c5602337baac843759a6f0374efd103744a0de373ea72836f4f88736f099c436d7ea1736b5961536a20efc3647a9b73610e05d3599dd0c358335b035625efe351cf9703452875a343a82f4343931b53423b29834159c6133f89647
  | 5, 5 => 0x4d030b484cc076bd4c96a8cf4c8ec1674c630ab84c4de6084c126d2c4bae31344b7a333f4b6449454b4dcd364ad8c72c4ac220864ab41cfa4a88cef24a5352e44a394b544a2c7b1249e54cad49a6bdcd49a6590d490c2a0648868f944844fb3a47f4c0bd47cbf6c347c46cc847b988c447900023474f97d6472e25f74635120e4632f94d462c481645b120294534a24844fa605f44f1175844bb1161449d80534412413743cf39be43bbb1a943a575284373e8834348e6bd42fcf3bc42f79b5f42cadd904291aed8424fc3d9422e521641febc6a41f7bea041f0a538415ff0f3412f90a3411914944108ea00408a2c4c402e2763402859cd3ffd2ec43fde2f29
  | 5, 6 => 0x5bdf327f5b6af34a5b2034ca5afcea865a4d8a005a1e25845a1b17dc5a03685459fb165f59eba97d596e46c35938a3005928d05d591d808758f4640458dd9f7158d646c958b19686580e1840580113c757dc09e257b357fc57af030f57a83942571620f2566e7711565fe32955d85dbb55269cdc552015eb55166a5354ffbf4254b9c3c55477d8c6544167be53d496e153cea5d853ccc52d53a57629538d50665389c749535c4b1b52f2a91151d988e151bb74e15105d4a650f5e74750ef402750deb47250d2d4e250805243505317aa50486fb350060b024ff8597b4f8e5b594f6aadd44f6731104f0db5d34ed383dc4e8221ab4e6d6a054d4c278a4d2dcd81
  | 5, 7 => 0x65dc324d65d7ef0865c8290065a96ad1659fabec65893fbb65666965655f80a8654fb62665381de46505fd0664b0a15464959655643c0129642830f2641581c56396abaa63551ca2634a3d5a6344e09663305d9a63249b5e63058f6962eafcc462e3c11562cc413c623f718661f99b7e61d61cea61a70a4f612db623610eebfc60f3848460ed763860a11cb9609467d1607ddb456011294e5ffcdb395ff5f49b5ff5046c5ff4b1245fe5253d5fdcae095fc73f255fb774a35f9374335f80e6155f78bdc95f78830d5f5a50715eee7c675ddee13a5d9b5d555d5f80dc5d4b997f5d4762405d34e75a5d13b6025cd18a985c6117535c3d6f005c327a425c0e4f60
  | 5, 8 => 0x70ba3bf5709464267052d5ee7048a79e701d86766ff95e206f588e666f491bb66f4268d16ef5466e6eeed1cc6ee2e9ca6edbae1b6ec195f66eb48f836eb149096e252f236e22e1526dfadde86dbc3fc66d815a236d759c356d2383e86d1ab2f46cce95706c8016f06c62eb366c37d5ca6c1e374b6b78ca6a6b4771526aba946b6ab688a76a48e2d769f4a52369d196bb692770df6923f54f691c4e0068f1d38368dd221968d7d5b968806fed6866aa1e684073cb68402b8c683e8d596827ab436825398f6800fc2667f0335267d7b30967b21ebf679a469e67827171672ae4af6714db3466c5f7a666c5ce24669235af66481b76663405d5661e1d4c66161cc8
  | 5, 9 => 0x7b3760327b1245307af575337a69c8837a47bf3c7a0fec6d79ec37d579c5047679a37afe79933ca6797721737959df2279238a6e7899244a787a614c786891a2785e46d878549831781a250a77ea0ab377b814bc77a64943777f1efa7735e7c577168c5777015c7d76acd48876869f9a76717d1376218b1d75fba60575ec7fbd75dfa01e759f1eaf759af8837569191b755c6058751f2361750c010b74eb414974cbf0a37487134f7486861d7477aaea745f33c1745bad9a7419248c74064f5d733b82197328194e731b7dd872ce966e72b6cf2d72ada0da727b8f1f7266d6f3724b11c87226fa2571fce97371a57b4171088454710075e970e2e62b70dd8c8e
  | 5, 10 => 0x8608735b85f6cf2485b106488594e135854afd188547d22b848e07f3847c77de8470498d843cfaf6843249a183f38b4783e7591d83db904d83d393fc839099e0838db03083835ee883656f9e832af95c830c413982de52ad829cf6a68265aa02825051f68215b1c881f02b7e81a03344819b5f2381852f758178f9e4816c2647816aa06781529e2480e0b96980db1590809b275d8070fc6a805643bf7fd3d7517f95d5887f9118fa7f8479587f482aa17e8c38287e179a8b7e00d3257df6885b7de077d77dc6feea7d9e8cd87d8932d47d34cb497c8f4de77c7d70457c41a8667c07f1c17bec798b7bab92177b84b6357b7c4da67b5f8c077b55cefb7b42d40d
  | 5, 11 => 0x9424d4eb94156832941287bb93e49d2b92b4184b92b00c879286c56c922dcfdc91e58af791dfa93891c3e08d91c11e0491aab2bc90f4739690c1594990bb04c490b0e30e90abbb4e909048649028cfab8feb91488fa719ef8f9a5f5b8f10bc518f0e83548e9b505f8e8d52a28e17a12c8d938f368d6680db8d3e900b8d1575518d0353908cea01278cd2f8118c86c31b8c41112d8be272738b5eecbb8b3123778addaa108a8bbca78a776ada8a140cfe89df992e8980f73e893e6bd48910881488d4f59d888bca14887f5fa988775f2588654393884b20b287f9173a87afe2ce878f71af877a5a8f8733a0a687231e2086fedf9b86ea55a486e8bc5d86383273
  | 5, 12 => 0x9f51e5ae9f462f469f2f99d09ed9e27a9e9e3ae59e74d4d69e606a6b9e5a4cc79df3c0399d8c4f4f9d87e7f09d796ac79d68a03b9d529f949d48c03d9d1e24929ce92acf9ce4c5299cbd96539ca4d78d9c1e3d479c05ce629bfed33c9be9179c9bd389e59bbce83d9bb7dd679bb367c89ba8fb5f9b58519f9b24efa39b0b8d6e9ac81a4e9a96daf39a4cf0ca99fbce9a9901768398b7584998b3bfd5989ce8d7986492df9863ffd3984c59ce9838f87b982f20c097f67f0097b6398c97b3df8997884e6e9785e30f9777eabb96f2299496e9ca1b96c320a59650d61996172b1595e511e895a3099b9550f45a954eec049532a0de952cb02194f4b06c94d532b1
  | 5, 13 => 0xa8d49970a8b267a1a8ace656a89aa95aa8652ddfa84ea085a846f06fa7f05cd3a7aa12b4a7a06499a78a4e46a7802121a776ffb5a7554893a7130c81a6fca88da6d5b928a6839c8ba615d5bea5ed1d4fa5ec9609a5d607aea5c0e79aa53d71b3a53aaedca533e20aa52b4545a515ea43a4be7215a4abc392a4574860a4367c68a3c12816a3b9ea5da3a1ffa5a30267d7a2f9515ba2e61f19a2c62570a2bcde74a24f5adfa222a32ba21c9676a2082316a2019c53a1bd0710a1afea60a17ed8b7a15b6f78a1501eeaa13b7858a0f3c72ba0c2ce8ca0b1e758a0b1dc2ca0a3cef1a061e3f2a05fc951a05fb8a1a031119c9ff899859ff625819fca70b89f881a45
  | 5, 14 => 0xb8846e9fb882ee63b83b6091b818b923b809d9b4b7cad225b7371f22b72b1eeab6008aafb5e09a3eb5555d0ab53da976b4b75675b4b1ae41b471e97ab469d263b417d3dfb39c492eb38f7a6bb33998dfb326cdcfb3072a99b2b7bc89b2658bbcb20178b6b1cef4b2b1c6c066b1b7225cb1abb857b186c6e5b147c475b12f1888b0e057bab0cbaacab0c8275cb0bc1d0cb095bb48b068492caf95691eaf7f6884af5004edaedc102aaeabcfcaae8e567cae8c0102ae119e68ade6e208ad4f9977ad1cd2dead182a25ad0fc1e6acfaede9aca709c8ac92ff75ac232e94abea8af4ab84d78cab42911eaae2811caa6bf8d5aa2a0dd6a9bcd2e7a97a7386a941d0df
  | 5, 15 => 0xc4703a28c455e448c437c1f1c41ebdaac41e0c58c35b99efc34ce748c346a26fc345084ac32c3b97c305114ec2d424bec259a016c1f63e78c18fc3d2c16395e8c1437b0dc0baa434c0b612bac0b4d6c1c09d7670c01552e0c000eaf6bfe42989bfd8f8f1bfaaabbbbf96e840bf895346bf7c2cf6bf55ea1abf19a9b9beeb891cbe4c8c81be2b1ae5bdd955cabdd67f96bd8b7666bd76effbbd4a783abd3be33bbcbc0b58bca4d247bc9b8d81bc762fbfbc7288c1bc487b7abc414867bc284803bc01e039bbf3576cbbd84fc9bb78dbc1bb751c4dbb73edcebb00636cba9d01ceba4b8a3fba424a01ba1b872db9cee451b9b42126b8ea69b8b8bf0f52b8bb8073
  | 5, 16 => 0xce4495c4ce3b3bfdce330f2ace1ef3c8cdd7bbaccdc5d776cd6b09c2cd39c9f0ccf3fca1ccd6833ecca14f60cc93052acc8c6549cc5f7504cc5f4e86cc40ac2ecc094466cbfaa01dcb9ef405cb722e53cb677b17cb5f32e0cb551b63cb0e829fcacc97a0caca33aecac372d4cab940bcca82fc53ca428b58ca201100ca18e22bc9ee25cbc9ed10a7c9b0d7a9c9ab25a8c99d7581c967c23ac95b8a82c956dd3ac93ed94bc9061393c8fe130fc8ed4b0bc8ab600cc89d52d1c85b67d2c850fbc7c7ce52e1c7890535c74b698ec70b64adc6dbbc90c6d4ae5bc699d191c645282bc5eeec1dc576411cc557bcd9c523a2ffc509e0a1c4c7e6ccc4b3933cc4aecfb7
  | 5, 17 => 0xd9ffc678d9bfbe97d9bece0dd9a327e9d96d9faad9652b0ad922967fd8f0e129d8ac53e0d87c8e4cd869e337d84a96b6d846d2ebd809dae4d7ea2e9ed7b31797d7127751d6a53fe6d664b955d64bdff1d63d8f0cd5d489bad5ac01a4d54e30c9d5433b41d5327dc7d4d0521bd4c46428d4a8200cd44fe6e2d43cb757d4268c8ad3f9e05ad3e11da0d38f606cd33acc35d3034b45d2b0fe35d251ed1bd234b2bbd20b94b4d1a284c0d19247afd17cc178d13d0768d0ffbc9ad0d59789d0d4d667d0b019e4d0a77cabcff1813bcfdb4f3ecfaaf9becf8c757bcf674b16cf4ced22cf307268cf04e651cefbf604ceedddddcedba38bcec78507cead46cace52c4fa
  | 5, 18 => 0xe60a8931e5d979d1e5cd97a8e5b1bb21e591edeae587b1abe55797bee5201e19e5067c20e4b6ab6ee4b53f36e4b4aea0e46cd8a6e45e14b4e4491c4de4414535e41db4c4e403d5e7e3283f62e3185156e2b4efb8e28cb20ae2053dc8e1a0b558e19043c8e1894cb7e15eca59e11be387e0d9f888e0b89332e0a8271be07247aee069f0dbe05374cce04a1dd3dfef7028dfe2e041dfd4d026defab244dec5d331de8922acde7c8314de5f9bedde292effde15d642dde3725edd8aea58dd8178f4dd6f76f9dd580709dd3adc87dd1124d5dc42b8b5dc3535e9dc314afbdc0873d5db5ff085db2051afdaefea90da941b16da87620bda5ca5abda3a1e77da146eb7
  | 5, 19 => 0xf0198eb6f0150e22efec5a85efce0d66ef8018adeef7a28ceecbd261eea19148ee58cf6dee41b38eee388e89ee2e77f3edf42ca1eded3254edcc016aedc0f2d4edaf63d5eda7ca3ded8d6668ed3d6e2eed328879ed1a4efced1501b1ecc16aacecb89fa0eca2bcc5ec7609e8ec667eb1ec248c83ec18418aebf878cceb840555eb7d30e2eb6ecd16eb515c6feb509c29eb15251aeb145bc8eb01d731ea9d3991ea902df2ea688fe3ea551263ea294074ea132764ea0e8d12ea051a29e9c32f2ae9994cd9e96f1f77e9683b7ce95eaed7e93cfeede9140821e8de747fe8da3e77e89d4b00e8608f5ce8158b28e7efc358e7a42f9be793d085e65a816be62eebe0
  | 5, 20 => 0xfb9d5ba7fb97f14efb878682fb63005afb610d3ffb4e08e6fb42c656fb27e18bfa2efb11fa0377e2f9b4d14ff98feabcf91adeeff8da3ba8f8a40d36f8894918f83617b3f8290d25f787b967f7811b85f777f89df760caaaf6f65b19f64d0ba1f6025f42f55d5b73f513432cf4db07faf4991cfbf413fa11f40ca446f3f423fdf3f110f0f3d0d00cf3c5a933f3a2e9b0f338417df32ef938f30bcbb3f2b82969f2a54108f25d35adf259368cf24957def2290c4bf1f3b8e3f1e96a9cf1dfb71af1df7281f1d7e83cf1d3af0cf1c88927f1a2b6f3f17682d6f1431696f13497d7f134500cf12e47b8f0ee6f73f0c9fc47f0a7f4b7f0664be3f021cdc1f01a5ccd
  | 5, 21 => 0xfff701efffecdcf4ffcf8b1bffbc0958ffb48858ffaad013ff556610ff4d12d2ff282c3fff0fc09cfedb95edfed3b5edfe87be75fe8347e7fe6dc03dfe358edcfdc2d9b0fd83361bfd1c2316fcf00a1bfcd04998fcb7c655fca55faffc5ed108fc5a6263fc4e6563fc3e7a74fba6e0cb
  | 6, 0 => 0x75c367d0736c062072cd911070c614a06ca58fd06b0cf6f0696a89d0694998f0663b02406500fa2063becaa06345db505f836bd05df0b8505bc3f2405920706058920430578eca7056afecc055409fa0517f4bd04f9a3bc04ef4e1e04e68f9104e1bbb804d8e2510496729d043b7792042f0c96041b88120416ff2c03ed241e03d1223d03b526d203732ac50371216d03464c4b0336d243033350e50325436803110f5003074d0d02f920e90292e66d02929a92025dc5c7025bfe2e0255b9570248b06901eff17a019d2ee600f7b9a500ec9e3600eb2fab00e9e49100d726f000b2a159009ec55d009500600078d9480060527e004872290035d2b60007bd27
  | 6, 1 => 0xef61f850edcab7f0ea7aa9b0ea5cec30e97e0e60e5bc2b20e3a9bb30e02b9ac0df3a9c50ddb4a700dc326010dc07dda0da5da0f0d917f0d0d59fc0a0d2fcd240d2b81f70d0757970cf0b1620cd5b6210cc8b49f0c8745c90c76efe10c6790470c5307ff0c4d842a0c3dc2c20c3b303a0bc198860b9dbf440b892f340b84a2130b82f8fa0b0757290aedc22d0aec4b7d0ae321810ade87150addd8b70a921cc00a80f2340a71277e0a03e2b509f00a0d09e2bbbd09d43ae409c96b1c09812c10098022c7097b66250974d4bb095bfb51090f6918090d6eb408e4a383087b0db0086945a3084bb8820835f53307f93d8a07c3664707c0faa807b800cd07b7eebd
  | 6, 2 => 0x15b1772f159d9b0a151f2527151de8a714ef78f114b338b41495c97614731b461469b9c61463a74f143340301424f73513f52d3d13db48e613cef1da1391fb78138beb48137112781370c19e133c9b87133a9fba13195c2512fd38ce12f23d8d12b1852b12a8ee77129dfe451288ee2a12564ce21201859111f81ee911f700f711f3001b11ac64ea11972ef011929912118a288b117fcf9b1170431010e9d43d10e5309510de97a010bb40041085d3c3107afb55107734ac1076c8981070a54c1068a5c21066ab5e105287fc102cef5f10273c72101042ad0ff245720f9c24380f85a7240f7afd400f666dd70f528fb00f14f6730f0d310e0f0d163e0f0bfb1b
  | 6, 3 => 0x1b716d8c1b6fba831b6957791b55d9db1b53edab1b515d381b4ac88a1b482b181b2ce8521b203f881b12d3491b0358021ae9aed11ae4c97a1ae49aed1a9cf7a01a937f741a79c0ee1a2e0af91a048a0619fbe8d219a62834198d6ec0197de8f8197366b7194b83c11921524b191b5bbf19142d2018e7cd6b18d1621618b19da818a6615f189da5cf18907b541867c24b183acace1837d44a18363fc818212fad18208ff317e1c8d31794e3431792c8a71791d0991778d12f1773a9691754a7a1173153cf16f91c2e16f24c1216e0048016aba88316959df9167e3227162a946a1629253e1616dc9b160ccec115fb06b415f595f615e5c17715b85b3815b4877f
  | 6, 4 => 0x235ed6af2316471122f10c1322e05a1222de71be22c5a1b52200a8ef21fd905021ed36e921c99be521c6893b21c0536b21a8620b21a6895d2180da6d217bff2c214bc1e121275ba6212704b42104986a20fd10f420c529d5205f4d0c204e41f820462c59202fbf561fe165191fd31f2c1fd200791f8726571f55dfec1f4b137c1f3338981f16380d1f122c491eed030f1ee872551eae7a981e939a471e8bef141e800eee1e59afd71e3f79871e3bac671e33f1491e29e5df1e2551cb1dfdc1241dee9d271dedd7871d7f95801d0beaec1cc9ffed1cc7e2d71cb304fc1c9ff0f71c8aef6d1c6da9191c47feca1c43ea061be11d8c1bc2d5ed1bb5ea671b934837
  | 6, 5 => 0x283a92522806214e27ebf4a727e4231227d05d1227bebc302798ea722788fc002780e5cb2761dd682756ff732740a38e26d4a99926cd6db32683fb59267fe36326792b22266f74b7264f9a5c262f66e0262e66162611cae626059d5525f78e8f25e1205725de6ddc25bdec5625b95ee125aee3fa25a6262e259d6aed258c480e258322892554ed5e2554d96425500662254f218d253ca26b251e67732515df9724df474624ae799024a3f6c2249be686249b183d248bac87248060422463b4342460e841245240ba2442023a242c38c624298d69241cb7b2240d8b882404385c23e90af723dae3b423d40f6823d3edea23d2dba623c3c58623bd934e238e3d47
  | 6, 6 => 0x2eb518e42eb3570b2e9aa8242e6b1e462e3e75972e307bf72e1d47382e0d60a82e06a5902dfaf5b52dbe63ba2d5ca2672d56fdb32d4a72622ce584b82ce1ff0a2c9d616b2c9a21ca2c5e954a2c59d0092c56ab272c4f21532c4520992c3561912c07b63a2bf1e0f12bee805f2be4164f2ba3d6cf2b6aef7b2b64e8492b5c14482b562dd92b5199d62b42ebdb2b3724822b25634e2b2489912b0f472d2b00d0ed2ad53dae2aa85f2e2a7c12ed2a51d5e52a4be9df2a3778832a0db92029e7804929d597f229d57b0529c47a4929a354c32946e4eb291f354b29141a6229019eb528fc757728f3123128d3472a28d0d80028c0a7b6289c95072864cd1828526206
  | 6, 7 => 0x3430a742341abc953414ebf133f86b7933d80d6533be143a33a5a22b339fd5cb338e9e3b3343e39a3333a51c32f3ca5832f3a6de32e2b45332d7035d32d3405c32b833233287c02932519b953235091b321bd09f31f6b43331f5e56f31eeecaa31e8e3c131e762d631dd621c31bba53331931c04318131ad3164d7123152f94b313b98a831255c9e3100485330f455cb30e9a17930d5ae1230a9151d308f182f3084056f3057c001302ceae6301dfb693014fc94301454703005b71f2fe4f52f2fe39c9c2fd29bb12fc33e692fb02f062fadeba62facc25a2fa473fc2f9634912f6dbc882f61f1a42f43fc842f3184522f1339232efbc28d2ed1494c2ed06dfa
  | 6, 8 => 0x3abff9ab3abfd7ba3ab073193aad9abe3aa6b79b3aa0dc143a490d123a3a6fc13a0d0ac83a07545339d5fbf539ae5ff139ad2d7439ab209239920361398e074e39704ee8396c74f2395e67b739589ce0395462873938a8d5391c7cb838e9325f38dedaf238ce1df338c0c70e3899dbd338732e39386b81df38540fd83830ff1d37d3d8fe379c315d3790eb58376c07f4375e32e03759a6f037591b9a3758a0b836f4f88736954212366d54c236574049364af261364724a5363680b9362339013618cef135dae29e35bf71f4357bde1f3574b1753571e9f435307702352f2a30352342d83515593b34dc3e0734b5192234b0cb8f34a462df34a01d1834650026
  | 6, 9 => 0x4379337343664e29435d77dc434d718b431deb0142f19a6e42e8a1c5429af6de428d0354427796c5422cf12d41caecdf4188c1e54182a5484169a659414e29f741270f56410a3bce40edfcf240c64b0240bec12e4016226a3fe951c63fd749383fcdcd153fc1772f3f6e5bb03f5d635b3f4a3df73f49acf13f1d5b413f1826db3f04b6753efa01d13ee601e03ed1f0e53eb4be3b3e8876823e7614283e4f75373e49a4933e46b2983e394eab3e24096e3de06abd3dcfb6f13d8944ba3d867f143d67fb903d64f1813d4075763d3d24ed3c94afaa3c90c78d3c7656ab3c27e7bf3c22e08b3c0a08393bbb7a843b3db3a93b2e37d43b1e5a1b3b0397a63ad7f4a5
  | 6, 10 => 0x4ae70df94ad7f59e4ab7a8c24ab78cf24aa78e7f4a92d8dc4a50a71f4a00aee549c04ff549a52f424975830c49637c2f48fce79948f1aba648e61d3f48b62c8448a849eb48868f94488542c248848bcc48795b6a4864eb234818da8f4814f2e947f71c9347f5801447dfadaf47bdfd5c4788d300477f83b94742e037472e25f7472103684719465e46f7e27b46f51e0846f2fd0b46b5bb4f466697ff4656db68463eadf046261df445d2b7cb45ccacdf45ca2aa34579fd4845660e98454c0a15453969144535ec66452a050e4523fb8544e27f7a449d80534489945a4478d07444686d62445d3f6a444aea394436478f43f9deaf43f3dca143e1e61643d192ba
  | 6, 11 => 0x514f9f6d51315a28512c9b1d50ce08e550a60a2b5096caee5080b859505e32f45051f02850321f92500a7aab4fef61944fe384424faf070a4f887b6f4f6731104ee958f44edb48364eb239ba4e7adee24e54ed4b4e4baecb4dd79d914dc7e76c4dc0d3ee4da435f84d9f0dca4d86df324d8640f64d77ef324d67988a4d563edf4d2fc3374d23afea4d0e9fcf4d0299cc4cff96324cf43a724cf280764cf0c5dc4cedcc664cd30c164cc6677a4cbb10bc4c9f68ef4c8880ec4c7b51494c7126934c67d2ee4c5fb0ae4c35739b4c2ed2744c25c57e4c17dab44c1113e34c0eaff04bd22be64bba0b6f4bb75dea4b6449454b64397b4b4dcd364b0b41fd4aeff2e2
  | 6, 12 => 0x58ee850b58e6f25c58c15e0c58a222a75863421558618538581fdb78580fb53357f58c9057c0103057a841e257a41dad57a2a2bc57889aaf57715f43573d8064570d194556832b8c5682e37356476d7b5606e48855f6747755f5284855c6356e55b299f7557356a0556f7f58556b85ef554f6acd550d7fce54ff729354ea5b3954bd879454b1cb12549851575493a5435487e91c546401a0544d4f7b541ed8c053fd9cbd53db913b53c34f71538c6ae15382dcac52e9ba7052dfe35152c804ba528be3cb528619bb524d9331522a38b65221ae8b521213c0520444a35200147151ebccc751d85a0651be297251b5d46851b01c37518b59705171b7b9516e3138
  | 6, 13 => 0x5fcc59ea5fcb76255fa977605f9423af5f6814875f4795795f4013645f3ff98c5f3e21595f2e69495f17e1e75f12d6095ef024185ef01b2a5eee7c675ee600e35eb2aebf5eb1ea6b5e9699eb5e7f33df5e434cd05e2e75555df775df5df5c83a5da5d0005d8dce135d41bc025d0363f15ce091215cd5c1e75cc8b9795cc09c6d5c865a945c56672d5c4f4d8a5c3d6f005c2dad305c1b24f65c0faea35befb5145bb39c3c5ba44ac45b9f260b5b3607505b0f668c5ae5dcc15ad882045a52c6e95a3f334d5a3d037f59fe025d59f6b9fb59ce3293599be9b259939b60598f691f596861d9595f6189595e5af259580b3c5928d05d58fe586858fdc3c458f75aed
  | 6, 14 => 0x660dae8f65fb51eb65fa337065e0e92a65dbdf7e65c2226d65aa3b36656abff2654f3c7a653b4973653a5091652c6532650a0f8a6501c49264ecbd9864cff18e64bfffb664ba79b564b538e3648bc13a6464de7f645d1c32645b2caa6432baff6415375963fc720b63f4caac63f00e1e63da273963afa3d763534e51633877d863356a9a632c138f631ac11562e888ed62c36fa262505590624a135a620b40ca61eea8b061d8d64f61d85d4c61c0daf561af845961add66761952c5d616585706119b3ab60f5265c60e882ea60c5e0fd60c0382e60a495d3609a90756099146460627d45604b6eaf60439dfb603fd9006029e0ea6016cbc06011f9b35ff03dda
  | 6, 15 => 0x6e3b71716e179b4e6dfd2ce96dccef076da3b4166d6b3d3c6d5a53076d58f2016d50ea206d4cbe696d39f33e6d252f8b6d1f6a6b6cbf40b06c79498f6c74259d6c6f970f6c4f30ed6c378b826c2212d46c12b7dc6bf2120f6bef31f66bd84e7e6b9f7b706b9bbfd36b8784d76b18b12e6b0301756aecf1536add4a646ad94e756aa05b016a5f52f46a4fc4256a41a7816a3262896a149b6f69fd200269cb0df869c608fb69762fd46972d9fb693f6246693f61486937535968db6d0268c5e9e468ae632a689bf8ba688f61b968548ee667f5f4af67b2d6bd67b21ebf67674e6b674880f066dc5ccc66d7558c66d4d2f866961f43666183d7662d9669662bd7b8
  | 6, 16 => 0x751566f17504223974f958b374f8dff874e8015f74e1753d74cebeb774c13beb74b84b2274a19af57458bb5f7449aafa73eb4b3a73deaade73cf4bd473c8a1b273a7b608736c0bfb735aedcc731dd7b37319fd2f7308fdf972f2948a72e4ffec72c460437251cb87724fc853722aad5171d80282718a5392717627b5716885b9713d99cb7130a46c712ff39d712a8d657128548e71265f4c71108a34710bd29e70dd6c9770c6070870a8eaa670909a587052d5ee703f56ee6ffb054f6fec7b066fe9a6886fc5ad996f92c96d6f89a1c16f7c9c176f2ed5236f28fa686f20099f6f0b1b7e6ee345c46ec079dc6e9a9d966e7a13b86e5dbf0a6e48274d6e463b00
  | 6, 17 => 0x7a7f9d9b7a61f4577a3d11b77a0de84479f6bace79e159db79d9cce879cfef9c79ad3afe797b96b679772173792fe1c679238a6e79044d7e78f970cf78d3a66878cf563878aecc5a78ae8ddc789d9796789c38d67891620578848e68787e4e1b7837384078147fc57814049977e97cf777d9bdef77d957d077c30889778f0ba9777e3bf4776eabe07743d1ef77330f7d771a614f770f4e3f7705f40c76fde26376c8e5ef76c323a676c2cee876a7fdce7698795b767716f7764585d57635c57e7627cb177617c20e761754db75ff193a75efb07475d4341275c90bd475ad197175a40bc07543be88753b0f24752b0af0752947177525a7617521e344751fd6a6
  | 6, 18 => 0x80e72b20807ad9d78072e420805643bf805527ed804c2b988033d1dc7fd3d7517fb829597fa9ad2a7f999a6f7f68311f7f5dffb97f482aa17f1640d77f162ddf7f0f2a6c7f08ad717ee785237ecb07137ec9f7187ebf556f7eb4797a7eb2bc3f7e6d820a7e6481407e532fa97defce0b7dd934a47dbbf3e27db72e867da1c2f37d9af01d7d81be7a7d71ff727d674b5a7d508f357d3134ca7d2e058d7d274d2c7d1d04f37d06ed637cfbddfb7cad49567cab4ef27c9623e67c8f18667c89fc9b7c7bae787c7b8a2f7c6ca7c67c6365397c4446c97c41c29e7c0e738a7bfde6a97bb5b46c7b975abd7b72526d7b6c75957b4ee99d7b455af47b352e8b7ac1889a
  | 6, 19 => 0x867efea98671f8998671d6e28649e7528642b3f2863d0f8f863bde838626eb758626ce6886226fca85e05f6285cc135f85c8e4a285be3aa285a091e5856c18d4855da74385505a078526880984f6413c84e06c2484d3b3ec84ae6f628489654e847c77de84551aa58431b14a840e858a8402694883df523383da8bdb83b67d78839f2b3c839d54cb8320c26b83087a8d82fada9482ccbb3b82b2d6b182aaeb53829619e282941f7e827ee24d8270e16c8261afec8243af01822f41f28227ff8681f6ad4781f04f2081da549f81d69f5c81c7eef281c2b0bc81b3d79c81ab3e8c81a6b50d819daa1a812578e18118530b810a93f080fd68ae80f7dc4880ed5e9a
  | 6, 20 => 0x8da0b6f98d56f94e8d3d332f8d2f93368d14c11b8d05ac678d0173dd8ce78f538cd1af488cafea5b8cab0a7e8ca5e5938ca00cef8c8d19dd8c6754258c4efcb68c4884548be86a2a8bdaf5758ba73e2d8b8ae4e98b703d3f8b38d3688b2dd0538b2aefdc8b1189a78afd054c8acfdfff8a9281028a84cfe28a2db18d8a0bf74c89f42a4d89c9f2cd89c874a889a6c70d89a0e2df8998e6f2894af97989376cbf89360db78924a1b68911d95088ee81b488c1c1b288c0f0ca8861c4d588526af68843845d88406b9d8815307987c94b2f87930d7b878089a38765ed6c87603075874b060f873d1d2386e0acd486b73c6386b042d186a1606886981ddb86901dcb
  | 6, 21 => 0x94565f73944d7aab9443772c943d43b2943c432894305a06940192f093fd2d4a93c603a793b50f759398e0249390dfa0936d46a093173b5d92ed4ba092e46e7292d27d9992d02fcc92b47f7092b4184b92ad029e92967d77928f8dbe927fd0d6927b3e35926b179f923bd706922dcfdc921641fa91c3320991ad2c7691a5913791a0bc9e91516de090da40b190d794b9909cdcb59031bdab902695cb901e47c78fd54a878fd3afd88f95f8598f8774f18f84adbf8f7fb5ba8f5b40ab8f3c5aa48f377cb78ef61bbf8ee33afc8edce8648ebe1df08eb851138ea5022f8e878f0f8e8731c38e74d5998e71b3988e4314e28e1bc80b8dfb57d88df0f1508dd37bf8
  | 6, 22 => 0x9aaf928f9a9aa99e9a80f6729a754b2299d5469599c05aac99c03c8199b6702099880915995767a7993121a7992a284c9911a10698ffa69b98ef36a898d8949f98bc47b1989ce8d7989978c6987caff5987a5100984c59ce981e408097c4344e97bb74b597b096a997a16e9c978b9984977c37b997526026974979bd972e8731971ce0119710922996e9d2bd96dc18d296b4274f96af43d996a2d67c96a08266969ae38d968d9872966c79cc96648c29960b80a895c75f9895b461b3958d3cf79578d28c9572b4e8956e6ad3956d8c0a956a02a79564c11c95646979954642499530690a952bac7c952a9fee950771c094e2be2394c2b5249483b4029461285e
  | 6, 23 => 0xa2003086a1f2bacda1f0efb4a1eaf22ea1a57486a18718c8a18460f6a1609fb8a14a98e5a104baa7a10419b0a0e38957a0d53b08a0acd41ca0a7753aa08716f79ff48b659ff071979fee74229fed01919fd341cf9f9ebb499f5f58909f589c2f9f44bf6e9f12f8d89f08c4f49ef9f4869ef920ff9ec315e49ec269cf9eb8ccba9ea2b6679e8f67d69e19f32b9e1510ae9e13164a9dcd98c69d7cd1db9d735b439d5a4f729d4bf3ff9d4921479d3ca2d59d1fdb599ce61ad79c9edf3e9c55d9d49c4c4a2b9c43ad669c35f1129c2e52649c115c009be1e5189bd872909bd58d479bc42bb39bb4ab1b9b503fd59b4eb96b9b383dea9b2f12d59b2987329ade83cc
  | 6, 24 => 0xa7d92971a7d7c7cfa7b89cd3a7b6aa4fa7b2cc2fa7ae2369a798fb65a78f0814a7893137a77f607fa742fea4a71d4e9ca7061d52a6fdc67fa6a7219da677c3b4a671209aa66d7c8ba6406267a63a8704a6338bdea625a067a5e19ac9a5dc0beaa5d11e0ba5cce71ca5bc125ba5b4c229a58ccce8a583720da5764ce2a56b8352a5404610a536fccca526d570a50043dba4fde125a4f79a13a4343ebda4325869a3f88ba0a3cd4050a3ae418da3817cdaa373bda2a365cc1fa3650b98a34fdd95a315135ea30d4d41a2f290f5a2ec10eba2e43582a2df275aa2cddac5a2b67b30a2b11961a2b0a5f6a28a1009a288ad07a252f922a240e7eea23f864ca21206ea
  | 6, 25 => 0xaee844beaebc3a59ae8829a4ae5c61fbae4f56abae08a91fade2fa2fad99ae17ad8eaf9ead68e3cead6508b7ad18f2d0ace159bfacd1de4bacaa6cb9ac7950ffac6dc52bac6d0390ac63fec3ac63008aac55ac28ac27736fabe9507eabd2c887abcfd18eabb03f0aab95585aab8ca2e0ab3caaa6ab38800dab303c00ab287fcdaaf7872eaad88793aacb8ff0aa9dcc29aa226dcaaa187b12a9e39ea7a9e05a4aa9c1193fa9bcd2e7a9aeac0da9acbe1da99b710ca990787ba98a2c54a985995fa9728fc1a92b5042a8e75cd3a8e0c5cba8c75daea8c42078a87ec007a87d017ca8602c96a84eabcda846f06fa8398aa7a818b96aa8087fffa7eb3aa5a7e004ac
  | 6, 26 => 0xb58372c9b57842fcb56f6a56b564f4a2b5624765b5504ffdb53566ecb5213178b519f83ab4eee7b7b4db6cefb4a0b177b4783a4fb44642d4b43d2af9b40e5b24b405ee3cb3fe1beab3d47379b3d45a29b3b209c1b3a0eaa2b3500133b33cb148b32f8d75b31a485ab30bbf8db2da921cb2b1ba1eb2b16c8fb26ca639b2327244b214bd4eb20ce5c9b207fa7fb2054513b202e6e6b1faded0b1ed5575b1eb62f1b1e8acacb1d1db1cb19878c7b148808db139065ab12d99ddb12d6053b10b5ab5b105fac7b0d0c190b0a9ddf1b084cadfb066581eb063d173b059e5b7b032cb16b00ac050b002d1d9afda0442afaef8bcaf8ce8a0af4e51faaf059accaeee350b
  | 6, 27 => 0xbbb68917bb87298bbb7d8dedbb502a77bb11a04bbb00636cbaee7d32baee2e2ebadd0adebacda86fbab98381baa62ab4ba5ad742ba250151ba14113eb9ff81bdb9ec8cdfb9e3b15eb9cddc46b9b42126b9b0afa0b9ac9224b9a23065b99bdf84b9968efbb9965d6db988b9aeb91f48aab8c7cef8b8c1dbc3b880be6db849fba1b8312347b8221b1db803f3d9b7ed3871b7c7080bb79d9c70b799c159b78596f8b7818fa0b780f8d1b762f0afb74dab72b74c0c2eb7310097b71c290bb70b8c48b6ce7e24b6cc30d1b6c68947b6bbcb3fb6b9fa98b6ae09a1b67e85eab65e91e5b61107a9b60a4000b603f13db5fe99a1b5f80412b5f5b0b8b5affb01b5a9aa59
  | 6, 28 => 0xc402d5f7c3f72515c3d0ab1ec3cb479dc3bac07ac3790ddec3416b38c30d3bdec2c539c5c2be9111c2779b01c274cb66c2672b46c25297b5c2006321c1a21ea2c1a0df75c1939d8dc17e9032c176736dc13b0927c135f476c10578c8c0fb41e9c0cdf160c0b5dda2c0726f83c057416cc03e6c37c026438ac01657ebc005b32cbfe4b3a3bfb5baf2bfa6035cbf9be436bf8267b0bf55c6a0bf44d3a7bf26c209bf02e8a8becae1dbbec30c54bec1868fbebff4acbebc2d59be94372fbe62f14bbe24dce1be074fe5bdb6cc26bd983225bd928d6abd3202dcbd2f2bccbcfb3232bce62531bce5ecf5bccee9c3bc7024fabc55e187bc464b24bc279978bc19eab5
  | 6, 29 => 0xcb0ca58bcb09835bcaef5cd6caea9644cadd1ad0cad12f2fcabb2853caa7c88dca5afc2cca4256e5ca3a6bceca10c0f8c9f1fb76c9eb647cc9ea7394c9c7b516c9b67325c98c361dc90ff82ac8ed28f2c8db3269c8d65271c8baece1c898fee2c845fac1c83c42f8c828dd53c81f8cf0c80e0e6cc80af000c7ca391dc7c5bc2fc7bc2b52c7b6a933c79f2d50c79b7cfbc79aa72cc79a72c0c734a526c71c8981c708d75dc6d98ae9c6d34aaac6c74799c6a4dd9cc6302838c5fd9e63c5cbfa1bc5c818f4c5876883c57b78acc57ad8abc538edacc5375be9c5303db5c522e6d0c519dc0dc514b683c4e94432c4ba6a74c4b76331c4abb28fc469f4bcc4104127
  | 6, 30 => 0xd2d20b73d2a2a0b3d27d11ded159016ad1467602d125a026d11cedf7d1107532d0e4eef8d0d272edd0cdffdfd094d42dd082d7c7d0827189d06269bdd05e7cabd058c2fdd04335e9d0379550d034631ecff4476bcff33dafcfd34420cfd2ad51cfc4bc01cfaf914dcfaaf9becfa6f5fecfa65f92cf8cbd3dcf82b517cf6f896bcf404a60cf07779bcefb553dceef2316ce84910bce52c4face46469cce4495c4ce32d042ce314065ce2adf72ce1e91c9ce0cd204ce03a998cdd4847bcdc11ed6cd78d5cfcd69b212cd48b6b5cd39c9f0ccf00397cc84d29acba2ea2ccb936ccecb90755ccb8cd0f8cb7833afcb663000cb63b748cb3a316acb370373cb28e097
  | 6, 31 => 0xda0a6872d9c0029dd9b85ea1d9b091b4d9946026d99286abd97caf91d96b521ad9652b0ad908a030d8e8c029d898c7efd87f5568d87e4608d86ff49fd84183ebd8344ba8d8239297d8048efbd7f9c7bdd7e93771d7e00117d71220f7d70d1046d6f54de3d6b5503cd66ab8b5d6614fe0d65ebe66d6485fc0d61d1fd9d618137ed5f69d87d5e40901d5e24e13d5d7a2ced5d34023d5ccf633d5b9f9add567ffb9d55cb1a2d5433b41d51406c4d4f07d9cd4c8d4fbd496048bd4895efdd4698a68d44e1709d4460c51d431abc3d43163ddd42b46f5d421c949d4201d1ed3d22e23d3c7c128d3afd9f1d377850fd37658d0d3551ccdd33acc35d32203add2e713e5
  | 6, 32 => 0xe14a65e5e143984ae1240395e122397de11d824ae11be387e0f83345e0ea08dee0d9f888e0bd0580e0a5703ce059f5b9e03c4506e035c01fe024dcffe01fffcbe01b9efde0120207e00fbf5bdfeb37dedfb5b321df821d39df7ade99df082b79de772eb3de6f5347de666465de17f42ade15d642de0676fcddfa0f2dddcc8d2bddae43e4dd8aa22cdd72e98cdd30df78dd2d21e5dd22f152dd05e924dce56ee9dcd8aac7dcaa560bdc943f54dc8e7a96dc6c9a6ddbea9b31dbd74a58dba8b14adb8bc212db830b27db79a6e5db6fe451db55503ddb13ea21db02b6dbdae275f7dae162e6dabf0a27dab83a49da90a935da7a3d0ada58f374da483e24da246cee
  | 6, 33 => 0xe83b2f9ee82cfae1e80ce7c8e80145cde7bfa2fae7a1aea2e78694c7e73e27abe73aa1c6e73a01ade73776aae72fe04ce709ec39e7003ee6e6f83f13e6a1530fe689e382e6824a61e65eb8bde63d2c77e639d22ae61b09ffe6100aade5dd5612e5ca819be5c07ab4e59dc49ce58f5aa1e567d70be5514195e548a2c3e5307e86e50ee491e50745d4e5059a75e4f3c2c9e4e4698be4c86da3e4c561d7e4c3a4fae4704c9ee4063d6fe3fea5e8e3ee4215e3e147f2e39fa026e37ee6d2e36eb5c0e349d21de330a9abe2ed9f4ee2ececafe29c6d76e26c3903e269044ae22cc3e9e21a3f52e204dbf0e1e46545e1cf0aebe1a9acb8e1a48a4fe180f804e16d7a84
  | 6, 34 => 0xed3243dded2257f0ed1de3ffecfb3426ecda12fbecd2e349eca1f8c2eca0f1a5ec73071aec6a236fec600eefec47bcf0ec399492ec2e0940ec16e3e1ebf3701bebd942f1ebd56dfaebc152bdebb94ceceba9b53beba23326eb7f1e87eb633606eb60e8c7eb58bc37eb523aeceb509c29eb397b52eb2cebe7eb0c8c1eeb06b406eb00188eeaf8dcd0eaf46ba7eaec09c3eae98318eadbca4aea902df2ea8616c0ea60af26ea5995a1ea0305dbe9eefb46e9edf865e9e29ce8e9e03ddde9c240f4e9be45b8e9b5a24ce9b3e61fe9a3dbc4e99e7ef2e99cf978e971f524e96583b3e941746ce937e1a9e8ab22afe89ea8cae88eeaf7e88e5ac4e889e97be8778f9d
  | 6, 35 => 0xf236beb5f230784ef22f501df2235551f221bd0ff21f72fef2170da8f20fcc9df20264f2f1f85072f1e8a254f1e73977f1d35d17f1c6ac2af1c64403f1af2564f16fe0c6f16c2f4cf13a74a9f12e937cf1292fc0f10dbaf2f1063df3f0ea7c6ff0e5a9dff0ada2fcf099be39f092e9cbf068d891f04937f7f015dc6bf0073d1beff1d724efbb1891ef9c8fadef96ad97ef800749ef7e67e9ef6314f9ef5ae4dcef4cd18bef1032abef0a36a7ef08b4aaeed660d1eed4e445eea19148eea02188ee9983a6ee8b74abee858bd8ee7932cbee6d608cee54b3c8ee3af611ee3a7d0eee388e89ee22fab7ee1c9916ee154bdbedefab71edb53f1aed92bcb1ed376bc3
  | 6, 36 => 0xf7d0dc11f7c8c0ccf7af5776f780e3d7f76bd6d6f7687644f74a156bf7151687f70470cff6e9dcbbf6b5e703f679fddaf65e095df6594525f655f61bf62efa94f62828bdf609668af6056820f5f608d2f5a02696f58854ecf5861511f54f70eaf5434efef53d8cc4f535d4def534d130f52f8880f52bdc59f51bd128f51082ecf4b459e2f489cb05f474bd4ff46f37d1f466fa6bf4567f68f449afd7f43c0af2f439d2cbf43753bff431c529f421ee51f414f67ff414322bf40871cbf4073968f405a20ff3e8b1b9f3d33794f3d1b21af39ad299f371b78ff366cd84f3536250f34cf41af34684fef3336472f2bdb016f2b40e1df2aa3b38f29375a9f24566f4
  | 6, 37 => 0xfed8b612febee044febade98fea975f1fe930854fe8d7fd2fe8b380afe65df6dfe4d3641fe41165efe137b9ffde9933bfd9f5a84fd90d7d0fd4526d0fcf3f22cfce8d9b7fcc384a7fc96c96efc4bc64afc376dc2fc190ba6fbe30f09fbd848e7fbc73c17fbc0baccfbc06a40fbb0aaabfbab3b78fbaa41a1fba1a80dfb6ff64ffb5d9281fb232815fb03cdaafadeaafcfad5ce47faa8c46ffa9d9133fa82850bfa73895dfa6a6548fa4e230ffa3008b4fa2f0ec9f9fc6be8f9b4d14ff9ad3802f9ac73aef9818a2df93e7223f90b1973f8e4b083f8cba5f5f881c38ef85be51cf85151b8f8445a51f82de6fef8246ba4f8071901f7eae06cf7daeb27f7d9bdd8
  | 6, 38 => 0xffff9b07ffe3fa89ffdef60bffcf2a13ffbf9deeff95499cff844679ff64fa8aff52034aff225b9dff0fc09cff0e6f6bfefee09efef4b794fedf6b98fedab076
  | 7, 0 => 0x2429127223c2276222f48f8c22c1e95422474c8e2216817521c6893b21a8620b20bc0fdd205f4d0c202fbf561fe940211fc249c41f7d4f3f1f436d281f16380d1ea802361e561c021e29e5df1c27b8bd1b25f3a91b0173181ad5fb6f1949af1518808a7e17aab85b1773a96916eb4bab162c9838162a946a1600da761495c97613622b7013195c25129dfe4511f81ee9119c9bfc116b79041070a54c0fec26080fdbc44b0e8cab400e7383530debe53a0d5df6510d0dfe170c74e5bb0c6da9dc0b9f98b20ae759fb0ae593d50a26f5fd090f6918090d6eb408211c8607d6cfc007c232ef0728aace0675769906257e5f055409fa03558ff1019d2ee6002ac174
  | 7, 1 => 0x4c5a1acd4c17dab44bb75dea4acb0bbc44e04f8d4490575343e767d243e3189343932059431deb0143111aac42b0cbf64298ab7f41cff51341690f40415bb280411917064093c2374043c9fd3f63e2d23e4f75373e49a4933c148c763b26db9038732e39377f2b043742f58d36892dda36233901361a516835ca52d83523d7dd34b0cb8f34a05d4034868e873467e4ca340a509433d80d6533c47961329985ba3216e1eb31cda3143161aefe2fe39c9c2ec78b8f2eb518e42e0794482d4ee8da2c3561912b490f6329bbdef92982f0a929014be2289999ce28220329281e720c280cbdec2740a38e26a5cf572649ec73264668cd25c800d924ae7990249ff5e0
  | 7, 2 => 0x6c44dd8a6c371f126bf2120f6be726d86be43cfb6ae1d4516ad94e756955366069478eab66bb133665d9036665894a34655ea32164ecb13863bbb514636bbcda625700df62446dd5618cfab1612065036029e0ea5f84236f5f342b355e59933f5d129b915cfcbd5c5cc2a3575cc09c6d5c34cd135c2e03685be4d4d95bd2e1d65b6e43635b18a81b5ab570fb5aa47af95a9c45fa599be9b258e6f25c58af978457f58c9057b612d9579c512c57661a9f57647bd9569c8b905660260a564c93565606e48855eec41155b0396255604128548f0387532816c452b9fb64522a38b650ce08e55081c56d4f96a2a94f6aa5084f3843994da683cf4cd0e5334c67d2ee
  | 7, 3 => 0x94f8933b93cd9f9493b7475f926774859241ef5391cd3e9491c7c61d91863ebb90eed1d090b3b74b90a071368f9570a78f5b40ab8efce0908ee8f8598ebe1df08ce78f538c9e72d38c7d293d8c461a4b8c115cc38bf7695e8b6ec7948acd7796889a1c76886ab2df87c4cf6d878547d786b042d186981ddb8687aeb385d40fba85b08dd7858d3dba84f6413c840e858a81f029b781788a918140b06480abcf99808c3863807787027f5dffb97f5bec7e7f2d989a7eee0bb17e71ad8b7e190e847cfbddfb7ce14cc37c8480f57ab5bcec7aa2b587799176c1776eabe075c4746c73ba35cf736c0bfb70b86cf86f89a1c16ec079dc6e312aad6e1e5c2d6da1c3b6
  | 7, 4 => 0xb33def40b2b1ba1eb23d38a1b2250ec3b1ed5575af223068aec567e3aeadce76ae64744fade2fa2fadd8816dad5db9eead274997abd556e2abb91998aaecc24aaabbcf99aa9dcc29aa213212a9850e5aa8a88f5da88cdbbea84f12f2a78f0814a6f26c63a6a2b5e6a5a6b4aca56fde09a4a088c4a468a341a443a8c7a365da49a2ce3168a252f922a15198b3a1454acba1451a55a0d53b08a0a2af16a05fc2c49f9ebb499f5f58909ee7200f9eb86ca49eb2691b9e973ce39dcd98c69dbf89be9d4bf3ff9d0080ee9cf4740b9ce1bb409ce146989a7d73b99a2d7b7f99dba3bb992ad461992a6f0b98630106981c81d197ab739f974979bd965d278f95464249
  | 7, 5 => 0xd97bde48d869ccccd8534a6bd8344ba8d6965d35d5d7a2ced5653317d553ec49d503f40fd1cf2b62d1814d14d160a645d100744ad0e8f364d0acc847cfaf914dceef2316cecfcd40ce7fd506cd3587faccfd8431cc603af1cb3a316acaea9644ca575ac7ca3a6bcec9ea7394c9798c49c75b9e0ac70ba5d0c573413cc522e6d0c4fad20fc4821a33c459b9f3c3e14ac6c2f4f898c276e94ec0a4267ec0662372bfe4b3a3bfced975bf55ea1abce62531bc767064bc20aa84bc0693beb9f51aadb9e3b15eb9bba6c6b9ac9224b8e659bdb8ac05aeb87c77f8b7e418d8b799c159b6e4533cb6ae09a1b6945b02b6769e81b5e349fcb4ae3198b3682c48b366aacd
  | 7, 6 => 0xffbd0d8efe8b380afe156072fc4bc64afb5f741cfb3be1aefa9d9133f9818a2df97e1a4bf96e2178f93d6d4cf85151b8f80397ccf7c77553f7914169f760da4af657140df62828bdf5d9919cf51082ecf3dbecc8f2c3a399f16c2f4cf114d409f0c4dbcff01d1233ef882dceeee94432ee994bf8ed2257f0eba23326eb723650eb523aeceb509c29e95dcf15e8df144be80145cde7c60b1de64e4f98e631ca24e5fc240ae4b9276fe489b698e3828b93e2b34df8e269044ae251e373e214b9b9e201eb39e17cb21ce0ea08dedf155b97dec5635dde666465dde07f51dc66beb4dc4db2cfdb77fd26db0dc7e6d9f44d75
  | 8, 0 => 0xe269044ac3e14ac6569c8b90564c935621a8620b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42014406000384150807101a44c0203801924060000841400070818000e10464990406c130080e0062901b000e2036000c406c021080e00629023140220362814406c002880e0860901b140e203000000060000840000030800000000400014200513008140000003000801000000000400000014000000080000000
  | 1 => 0x30144060603880d0801101800491000100c406c100880d20011018280e20300108208c901880e0840901b40022030018020a8510481400020820080a203000142088121080c0407101a000e2034281c4060031441000050828008d10528980406d020480c0003082000021040010a2008100880d0205101a4006203
  | 2 => 0x801c406412148150a05101a440e203030044070530080d0207101b2402203648144069003880d82071018004d10400180206c803880c0001081800411030018a206c101880d0a01101b000420428814406c801880d9242101b04842034080c406003244159207101a048020364108406003004100005081b040a203
  | 3 => 0x6800c4065002880c8220101a140620320804406c521080d88051019000e203600044061103880c2005101b1406203488804060032440d220110180085103001082064102880c0040881b14c4203429084060032040c0020882800061030018a20a002144140040081800c11034000c406001004119001101b200a203
  | 4 => 0x20081800c41036201c4060001440c82071019400e203680144065100880c8203101b44022030800c4068000880c80011019440e2030000c20a5000880c8005101b1002203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa0b00030e03070d03030a0c010b0a0906030608030007070106050403020100
  | 4, 1 => 0x80201030b0903120108010b0011100f01010a04040109040404070103010403
  | 4, 2 => 0x3040216150314010400030404010904010713010303
  | 5, 0 => 0xa02091d051c1b0b1c1b000b01011a020a010505090301191817030300040309
  | 5, 1 => 0x6010204050a05090100240101231e010303050401221521001a0b20051f031e
  | 5, 2 => 0x1022c02042b03171e2a00290b28012720010703000226031625190105030702
  | 5, 3 => 0x20506162334020208051a03333204052d0730311e1c302f01142e162905002d
  | 5, 4 => 0x509000708033303181a01303309301a0a302d01070538370736031e01160835
  | 5, 5 => 0x3829030e3a0300072a050b03230503071a0518030305052901050b393004010a
  | 5, 6 => 0x80306051a1a1e0b050b010b3b000700010505001e080101022602180a0a1002
  | 5, 7 => 0x1503052605262701031e050b0342410340033f030518153e05093d081e1f163c
  | 5, 8 => 0x10244160808031e0b170602030205431e03030501030202010b01000b050403
  | 5, 9 => 0xa002e1e4604170c020303031a030c0047460145000324031d02010204032900
  | 5, 10 => 0xb2715052e3808080103020102050307300a0905080025160a24330b1d331e1d
  | 5, 11 => 0x250349030500020303000830294830080e0703030700020b440d03072043020b
  | 5, 12 => 0x3b3f050b0a29490304430d33010303010803030303380105032d0b070b240009
  | 5, 13 => 0x1d012605330205330309463c023104170037330505020229010b330815010115
  | 5, 14 => 0x240305073305041e002605050203020533034a052e110018002c0504081803
  | 5, 15 => 0x9000b040103030100031a071b2f020231031e052619290403243e030b051e1e
  | 5, 16 => 0x3d0703053e3f0505012b03011e4b013e09034b3e080105081a07050525113d07
  | 5, 17 => 0x1f051d030346014a2d0b0500030301020500013329074c044b0000420301031d
  | 5, 18 => 0x380a4619054f333d2701010508001805030f07234b4e084b17270303034d0a01
  | 5, 19 => 0xa0109091a01335108261917080450020233150403040a3901230307292d3e1c
  | 5, 20 => 0xb4403073018520238080402240300000a030901030b200a2642042901034a07
  | 5, 21 => 0x303534701090302030a4401010534080301200300040a200520262608070007
  | 5, 22 => 0x490006190134070217383315050309031a05031e05031a185403080542031c09
  | 5, 23 => 0x55000b3e3b0102110203010408011c52041b3e160133330042013b23010b03
  | 5, 24 => 0x46040105051a3f0801033e3e05231a0801050037032f050b020b030004030b56
  | 5, 25 => 0x30f011e050101010901031037460101083b520a03035801055705072606093d
  | 5, 26 => 0x60501051e0507080202230401010b030501033d1a1c1f3d1f42460b03310010
  | 5, 27 => 0x7020501050541151c150003015a035942051803051a07261800160704000101
  | 5, 28 => 0x53001020b05492d1a0507290101010501014609030218080106020a090b0305
  | 5, 29 => 0x53325030803010101030b03050504162d03033804011703260003095300000a
  | 5, 30 => 0x2d42220744030301013d0303050300440b01440a1e0b3805050738543816043c
  | 5, 31 => 0xb05010024015b2f08043b013103050b0a1a00033f02030101030353050b0126
  | 5, 32 => 0x1b3b023f4d055d055c1a1e3b3f3b3f05034903160a2f0942050a0a0711030c2f
  | 5, 33 => 0x20a4b0b3846053e293c092313240744021d03030839010a0917050505030401
  | 5, 34 => 0x30a0b0204020501010b0a034208010a0301152502003505240505051e003f08
  | 5, 35 => 0x5f0a011829080505000b05240403014e5e3005050101312900291805051e0105
  | 5, 36 => 0x7180305093303051603460500052d00030304295a09330a0133040501012403
  | 5, 37 => 0x2703090026012d09020b052d2d010437020305090303380a0305096160044201
  | 5, 38 => 0x25e300b0501513338002d0138622d381e05012a1a0900560404030003052701
  | 5, 39 => 0x6338031503011e380501021e140d01231c18171703053e030a1c01000a000353
  | 5, 40 => 0x10003030803040b0113031e15232916034946050561186005033b29050a0315
  | 5, 41 => 0x20903033305010f0231021155051505052d0019160118334402033a40004b3e
  | 5, 42 => 0x1250b0203050500040b1b02084b3f054b6100010118652500640309
  | 6, 0 => 0x30d03510019680319033f41031925010519081e086519330a67086605000003
  | 6, 1 => 0x41a03020b330b020b691a0303080205170b030800011e030208410841334629
  | 6, 2 => 0x66020208020241086c6b05410802290b026a41050b0b0308034200021a00020b
  | 6, 3 => 0x5020b006e03022a02296d000b6602000802690263030500051501080805086a
  | 6, 4 => 0xa710270070b05360202000d0216000235000202160002016f6d08021a024102
  | 6, 5 => 0x1903086f25020874021e071a1a0700020008730272022550440b02026818020b
  | 6, 6 => 0x9027502020000033005033005510229050108050007510208621a6a04010a
  | 6, 7 => 0x52f08006f09720968030008030341053751080507000a0b0809036a1e6a1c00
  | 6, 8 => 0x30b5108660802516a02010241024f006501025141020851190308010b51180a
  | 6, 9 => 0x83f0241090351641e0241000b023f371905010b19680b7065020b0751515301
  | 6, 10 => 0x200030200000341010b030219021a023808766409004f000023010030184f03
  | 6, 11 => 0x29036a00080b51020700410b511e0802050225096518080b0365727877050202
  | 6, 12 => 0x720b250264700b031508243d3e2664260a02641a0b190b3508041e0051081a19
  | 6, 13 => 0x20001081a2c036f080141240b3b02020b010b030219020b002f240508014605
  | 6, 14 => 0x190001010502020025000002530124080b0500080b086800000802190b0b6d08
  | 6, 15 => 0x1a1a0202196f0b00024168027a2f1e0202454103000b007219000800000379
  | 6, 16 => 0x708032941021c1e6f08021807020008050c080b4f02025100050002081e0218
  | 6, 17 => 0x5052f0103026508020502510a410003664151530303417b0200030802070802
  | 6, 18 => 0x41053807417c0b02026a05010802036d44700200190865082f31080905080801
  | 6, 19 => 0x410005680b02387d250319056d1a18082a03150207020203051e410b6a052408
  | 6, 20 => 0x6d0301461e087e6a190b0205030d01291a510d466a0801006d02010803180002
  | 6, 21 => 0xa29270108626d6d6c08250508050b0b0302511a007305730824500202081e02
  | 6, 22 => 0xa0000510b0509080b0500331817080351510b014151084f3b3d02001e087205
  | 6, 23 => 0x1016a4f420a65517f03080b51295107082d0a03511e500302000b05503b00
  | 6, 24 => 0x416f05022500004f0208020b0105080a1a09050803083e511800412951080b41
  | 6, 25 => 0xb190008032908510241030351054102000b0209686524036801020b5141511e
  | 6, 26 => 0x5102000881665344008068054164020b0319514f640b4602021e030002020805
  | 6, 27 => 0x541000b53293e0801080524083e68020164001908080335350029020b000302
  | 6, 28 => 0x420508014101033300030303510800020300000b3f24081e6a42723e080a702b
  | 6, 29 => 0xb007002720870050800080b25010518080019240503000b0b51180805021a07
  | 6, 30 => 0x8020309411501084e825327002d0257023319650103080319000519334a0272
  | 6, 31 => 0x2021e2902000507426f2d003f090808010f4f035f02250501050329010a1841
  | 6, 32 => 0x50205700102020551022f336f0202050201500808414f025303080a0383094f
  | 6, 33 => 0x1841030a0505654f00010800030802250b1968170341016f016d0a0108660542
  | 6, 34 => 0x2190a0919087202000370051c51082919086a0518655002010525501a840805
  | 6, 35 => 0x96d050204011a6a2302190b081933020003020700000702030b00026f250505
  | 6, 36 => 0xb666f295103080105190847686602010b24050133016d186501056502000b0a
  | 6, 37 => 0x330019370505026a23086a020205536b1e0205420b6c03026c415350162903
  | 6, 38 => 0x19510b03341a1a004408500553002f386d0b7d03055100706d05010001080202
  | 6, 39 => 0x850b180201000202026205016402050009033068001c532402310202004f191a
  | 6, 40 => 0x5003b66051a05190205020056080301000808521a4108010202030208056500
  | 6, 41 => 0x2718030b51080268022f0208030000080802014267080155003b0b410b1a0202
  | 6, 42 => 0x81e05080800080b0529026f0508410b6f86010508650203380000190b706c03
  | 6, 43 => 0x81c02000203083b08001a1e72582502050108025103026800411a0265005117
  | 6, 44 => 0x240a50003f641810196b005d70243f01010108531a003f681808246405195101
  | 6, 45 => 0x2f084108086a080564000a020500090a0308050005681a024203020226050b03
  | 6, 46 => 0x201035919021902510b41646502012600161907030b2905000b020329444168
  | 6, 47 => 0x17516f023f050a056605000b0b01051a02010b076802416a66081503030b0015
  | 6, 48 => 0x6f08020305410505532f30130800197d190251020b02420287414200026f006a
  | 6, 49 => 0x6f001a051a0b080b6f027203051e00831e0b03020b0246010b08016800031e68
  | 6, 50 => 0x26f08026d500338250b4f0218020b20420500030853272400250803051a6601
  | 6, 51 => 0x308531e024150418824010205082d0b0b0805020b02000870081c1c6f2d6f
  | 6, 52 => 0x1056d0b056502050751707019010708026f65014f72650002164f0a02020308
  | 6, 53 => 0x803002d030b1e510507020003000002080501000b0042051e0b016d08246a05
  | 6, 54 => 0xb020b03460b02662f680553006838087d388a8927197d020219264f010b1a73
  | 6, 55 => 0x505001e054102038b070164051a090801680019035100532401020807466808
  | 6, 56 => 0x23b020841025164410101190003830119080b02410853510853000a05190009
  | 6, 57 => 0x50101081e530938652a39000005084053510208192f3b0b004d025c6401233b
  | 6, 58 => 0x1021e0202510319086f19050002727025031b51410b00086601142441010805
  | 6, 59 => 0x346020b0541080b530b684108056805181d076c03020b0208056f410b043329
  | 6, 60 => 0x188c0808330808020000690a6801016f1e014168023e2402080302190b684118
  | 6, 61 => 0x680902080d084f00176808000b0805020353050002534468000b020005006808
  | 6, 62 => 0x5356808016b050208001a65086a2119036a2d730268020b25000b191e026802
  | 6, 63 => 0x503000850032a030803191966000005518d03080251720b0824020901316d02
  | 6, 64 => 0x54127310227032983260b0705292f680516036a18510302032400050068702f
  | 6, 65 => 0x50201052d510308411e08000b33050b028e08080468030025720b2900050251
  | 6, 66 => 0x73080d080100052919510b030802020b5300300353050b0151016d680230002d
  | 6, 67 => 0x508030b19090305020824183e05080502080202330101050265030805720b19
  | 6, 68 => 0x1021d4f7203080000050205030505351625532951036f02154f6b5161000801
  | 6, 69 => 0x6441241e08003e058307720101050b3a30000803291905090365190b72033e51
  | 6, 70 => 0x107050901530b0830036f51030b190019050801330851030203240203070a2f
  | 6, 71 => 0x41510553052f1a050772515153701e0b08081933026a08197d00250303012905
  | 6, 72 => 0x29190500051a6805194f190805640b020401510308026408240b6f0303080700
  | 6, 73 => 0x510041512f241902081819200b000b050b026824085141082602410118641e02
  | 6, 74 => 0xe68038f00000205038325032964020164410303036f0b0b0853000802000808
  | 6, 75 => 0x510823050064020b180229080041490a036d02020205020b01190b050b02000b
  | 6, 76 => 0x36818050168091e29020b1901032f22
  | 7, 0 => 0x302020202020250050302086a6a6d020b0002000b0b00001900414108030808
  | 7, 1 => 0x680003911941410b900b02000b08020b080202024f004f02050351080b510208
  | 7, 2 => 0x8530b02000203020b0b500b0b020b000b000b0872000570010b021900000b02
  | 7, 3 => 0xb5102025050020b0b0b02686f016d006d0b0b0b02020b080268650808030502
  | 7, 4 => 0x80500080b0b190002910b91020b080b686f909008530b080808720b08080251
  | 7, 5 => 0x86502650b0b0800080b0b194f900b0b020b086f080b0b64700070020b510b00
  | 7, 6 => 0x800000268000b0b0202020008050203086400516a02190841190208080b7202
  | 7, 7 => 0x30201534191020b050b640b410203080202000b020b0800084f080b08080502
  | 7, 8 => 0x20802080b536f0208020b020202000b08010b0219190b0b6a0200080b0268
  | 7, 9 => 0x6f0802500202656d00410b720b02000002080b6a0002080b4f000305000b0200
  | 7, 10 => 0x9101020b9008080802080b0805640b51000851085105680868196803010b0803
  | 7, 11 => 0x656a00510308086f6f0b41700b05500b080b0b6d050b680b7068680b53530208
  | 7, 12 => 0x51411908190b00700b00024f08020891020b720b7290080b0b0b410308020208
  | 7, 13 => 0xb0202020202024108010b0865000200020b08026d0b086464030b51
  | 8, 0 => 0xb0b0b0b0b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 4 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 99 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 99 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1025 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 1024 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1025 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496))))) (range_split (range_split (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624))) (range_split (range_split (range_split z5_640 z5_656) (range_split z5_672 z5_688)) (range_split (range_split z5_704 z5_720) (range_split z5_736 z5_752)))) (range_split (range_split (range_split (range_split z5_768 z5_784) (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))) (range_split (range_split (range_split z5_896 z5_912) (range_split z5_928 z5_944)) (range_split (range_split z5_960 z5_976) (range_split z5_992 (range_split z5_1008 z5_1024)))))))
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
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1623 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1616 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1623 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592)))) (range_split (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))) (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)))))) (range_split (range_split (range_split (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896))) (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))) (range_split (range_split z6_1104 (range_split z6_1120 z6_1136)) (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 z6_1200))))) (range_split (range_split (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408)))) (range_split (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split z6_1472 (range_split z6_1488 z6_1504))) (range_split (range_split z6_1520 (range_split z6_1536 z6_1552)) (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616)))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 420 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 420 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 5 → Bool) : Bool := (17139855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_128322__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_128322__k11_aux
open TableSearch
def target (x : Fin 6 → Bool) : Bool := (5911341739049215 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
def f0 (x : Fin 6 → Bool) : Bool := (73615116767395855 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (17139855 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 5 f1 9) : False := by
  change HasCircuitSize 5 PEqualNP.Outside.V_meta_128322__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_128322__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 6 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 5 f0 true 9
    ⟨fun i => (7 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (4 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_128322__k11_aux
theorem PEqualNP.Outside.V_meta_128322__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5911341739049215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5911341739049215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_128322__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_128322__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
