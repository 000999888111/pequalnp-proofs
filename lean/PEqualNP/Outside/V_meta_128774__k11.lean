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

namespace PEqualNP.Outside.V_meta_128774__k11_aux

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

end PEqualNP.Outside.V_meta_128774__k11_aux

namespace PEqualNP.Outside.V_meta_128774__k11_aux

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

end PEqualNP.Outside.V_meta_128774__k11_aux

namespace PEqualNP.Outside.V_meta_128774__k11_aux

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

end PEqualNP.Outside.V_meta_128774__k11_aux

namespace PEqualNP.Outside.V_meta_128774__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_128774__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_128774__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_128774__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_128774__k11_aux.BaseMask_aux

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
def goal_25 : Nat := 0xaa55ff00aa55ff00aa55ff00aa55ff00aa55ff00aa55ff00aa55ff00aa55ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57fd57f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xeaea7f7feaea7f7feaea7f7feaea7f7feaea7f7feaea7f7feaea7f7feaea7f7f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xc0ead57fc0ead57fc0ead57fc0ead57fc0ead57fc0ead57fc0ead57fc0ead57f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (9, 8), (24, 8), (16, 17), (25, 17)]
def r1sG : List Nat := [16, 9, 9, 24, 16, 25]
def r2sG : List Nat := [0, 1, 8, 8, 17, 17]
def mpG : Nat := 0x3f
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3c1fdaca6c0299e3db3730ed1a148864587169f23
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000d010101c0c080b0003000000c0f030000808080a000200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x14268f3531d84e166883
  | 4, 0, 0 => 0xa13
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
  | 0, 0 => 0x459fee1b99a6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccdc8c3f0c80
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

namespace S_15
def pairsG : List (Nat × Nat) := [(9, 1), (7, 3), (11, 3), (7, 5), (13, 5), (7, 6), (7, 15), (9, 8), (11, 10), (11, 15), (13, 12), (13, 15)]
def r1sG : List Nat := [9, 7, 11, 7, 13, 7, 7, 9, 11, 11, 13, 13]
def r2sG : List Nat := [1, 3, 3, 5, 5, 6, 15, 8, 10, 15, 12, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x15963399
  | 3, 0 => 0xf8a7d843f17a5e96975bfc6f7a9feacd5d3031ee3979476608f0813c
  | 4, 0 => 0xdb2daeb8d5ebc126cebe47797a9feacd57e3d3b0508a7f9139f0172516bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccca0a0c0c000ffff00aaaaaa008080
  | 0, 1 => 0xf0ff0f055553f3f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x3593521332833523716352433203
  | 4, 0, 0 => 0x372b43a794a7214035233a724372643a524a7244
  | 5, 0, 0 => 0x3a724
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x36ec7a06a06af95ffff9506a
  | 0, 1 => 0x385c7a000f95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb66a58a6003ffc0a5fa40a40
  | 0, 1 => 0x187e785a059f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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

namespace S_23
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (7, 3), (20, 4), (7, 5), (7, 6), (7, 23), (16, 17), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [16, 18, 7, 20, 7, 7, 7, 16, 18, 18, 20, 20]
def r2sG : List Nat := [0, 2, 3, 4, 5, 6, 23, 17, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 16
  | 4 => 42
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe153eaf6d1590fe6cfd93497cbf868d19cae785c9c2ba5409258eeb56b1de1c36767a6fc4674d05a422e720439327d193130a94412e4818f12436ce4109ddb6b
  | 4, 0 => 0xf2651495e8028f05e153eaf6dfd5357fdda4a71ed7d361aad4dbb12ec73d6f91b98739f5ab7ca56f9e04dc119cae785c90363e948a1670c087f6a35c785844d0712b92956dd30b4365dcdb2a5885da2757a870bb541eaf3a4dfe2a684ba2125c435130c2422e720441ed9eeb3c6a84043be0ba2e35b6383c2a15022c257ae9c81bd46ad0186a300817eb013413e0678d1333706812e4818f1261e3c911c09a29066c47c7002f8e5c
  | 5, 0 => 0xfe4b2921be8db99ab98739f5b9049c2f9907ccfb8a1670c089d416e187f6a35c6de027f76874ab8064332150521f5dd5435130c2155da4021475c3a912e4818f066c47c7
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00a0c000c0aa00aaea00ea800080ff00005500553f003f
  | 0, 1 => 0xea00aaff00c0c000000000ffc00080aa0080ff00aaaa0000
  | 0, 2 => 0xf000fc800c8880088f000f0f000a0cc00ccc800c0ea00c0
  | 0, 3 => 0x330033ff00cccc00c0fa00f0ff00f0ee00eecc0000fc00fc
  | 0, 4 => 0xf00000fa00fa300030f300f3
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8604c2445309014c500c318530c23c6338d14c604c308b14c218a308500c918830861cc218530840cc20403
  | 4, 0, 0 => 0x946954094745409c485409214046c21854086143409a1854099185409818544855cc409458540021853086155451204c409218540934854
  | 4, 0, 1 => 0x86140400614c348614c4092157409448140857d74094161408614140a04854092057408614840a015f43821854794645451214c40021403
  | 4, 0, 2 => 0x86157408418540021813254488408634540944874092181408614c409448542421854
  | 5, 0, 0 => 0x9851215400944854094485554251215750024855d025234855002512050251214c50a2512155e0944855242512154051214c40944861542512141500008614c00921854
  | 5, 0, 1 => 0x25121485
  | 6, 0, 0 => 0x944854
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x74074074074074f8bf8bf8b
  | 0, 1 => 0x74fff000074074074fff000
  | 0, 2 => 0x383074074c7cc7c376074074
  | 0, 3 => 0xc89fff376c7cfff376302f7e
  | 0, 4 => 0xc08c7cc08cfd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5d0a605d4ff4040fc0a2b59f
  | 0, 1 => 0xfd4fe0a4003fa405c0fd45c0
  | 0, 2 => 0x187b64144e78e50b66b60fe0
  | 0, 3 => 0x499fe6b60ff8ff8ff6b40f7e
  | 0, 4 => 0xe40ffc418ef9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 36 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 36 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 36 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (18, 2), (7, 3), (11, 3), (20, 4), (7, 5), (13, 5), (7, 6), (7, 15), (7, 23), (9, 8), (24, 8), (11, 10), (26, 10), (11, 15), (13, 12), (28, 12), (13, 15), (16, 17), (25, 17), (18, 19), (18, 22), (27, 19), (20, 21), (20, 22), (29, 21), (26, 30), (27, 31), (28, 30), (29, 31)]
def r1sG : List Nat := [16, 9, 18, 7, 11, 20, 7, 13, 7, 7, 7, 9, 24, 11, 26, 11, 13, 28, 13, 16, 25, 18, 18, 27, 20, 20, 29, 26, 27, 28, 29]
def r2sG : List Nat := [0, 1, 2, 3, 3, 4, 5, 5, 6, 15, 23, 8, 8, 10, 10, 15, 12, 12, 15, 17, 17, 19, 22, 19, 21, 22, 21, 30, 31, 30, 31]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 41
  | 4 => 593
  | 5 => 1737
  | 6 => 1300
  | 7 => 277
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfeb3f59af5e6151df4b62a0df1043cbbebb15c7be9cbcf4ee93785dbe652a02de42b560be30bf35eda80e747d8bb78a2cb92f9a2c5596878baf119afaea8dedbae5b784e955a93078ef48194840a26d57e69ad92776e8507768701986f868edd6f6770ce6ec1009f6d32a2236a532ba4640a45c85601b62647f55f43477b172644752aa040a93df83ef1a52638a8bf4a2d9557aa1470f6030ba1a8ab05e26dc5001128d1
  | 4, 0 => 0x1784537a178054921774ef1a17479c361734b13d16c14ece16936b82161fa04a1600462814e209d214cc0d8514bb3f8a14a542051456a1591448d7b4136167971341b0fb12c073e712b26127128546d811ef84a611a716e11190151911448dc71120077b10866aab106af1e80fa363a80f02fb410effed0d0e59e8010d77d3d10d4b9bf00d3cc0b70cd6aa230c57d8e20bee088e0aa2f5650a742a4a0a30f07f09e8e6d108fafcc90891ac9a084a87ad07e2c36507df537d07a6ae6f07595e6c06eb834106a7705406899f72067fff9f0677d76e05f7cc70056fcbeb0478f36f03c6f16603a2511c037a2a9802ba43a50299cc9a022290a9006e3cc30043b3e0
  | 4, 1 => 0x2b6adaf72b42c8e12b32743b2b2e10202b2020b12ad51a3e2a94692f2a19095329e581c829c7ca2229a1a491294622452915c19228fef8b428eef2932843e99a27d189e0275d8834272fbca22705624726d7f97126d1382d25e96518259a2f5c24d1cfe124c88b1f2427dd4923fc113723c6ca3f23c59006239ec8e123933372232f61e22327482f21a9a7bc21a7a12a20a0619c206f8411205fb08d204f5dca1fcc826e1ef8ae871eb5623d1e8b59fb1e7d90561e705a9b1ce719c91cb260f21ca340cf1c6392491b7946691b282eec1ae3031e1a93d27d1a40cb10196a103f195e7ad018dcade118a268e4188ea0a31861ee47184634ff17e9d67417ac8c73
  | 4, 2 => 0x47ec2af547bf1027471a4ba046df403745edc089453694fa44e228414402039a43861a1a42e6a20c428fbbad420a43c341b1260b40e72857404e47ef4020ab53400c2bae3fba91503f7c69fa3efc943d3ece94b33e8fdc293d54735d3c818df93c6ff7163c3a7b5e3c332c3f3b45a3333a1addb139ee39bd39aa32313945a86638a8dd68389e4735386fca4538297fb437afd8f437a74942370104c3368679b935a95174350c16c23474e5c033d3f3e4337adae7331c338d32a6696c320643933183d702317f523e31647544313a1ae930d00b89302e67a42f9770502f7bf2b92f666ba22ebf56142e46ef182deb7beb2c9e44fb2c875ea82c164ce42b88b3e6
  | 4, 3 => 0x604b799c604a68ac5f547b825f3752c05f001bab5e6b8be35e4684365e1e29f35df2d4285dcc2c605da6df625d66caa55cf6a1c55b9c882d5b4e0abd5a7fb91d5a2e937e5a0ebc8c599448c659906036594c6eba58f1471458029a5557f8acbb57c0e9fe57455e5f574184b65711a1df5693fab9568f969e5631695256302a47557128f155580e17553bd78954528c895436d3415430114d542e917653df62145374f1bc53039a7152c1e923528409c451ff629351c157c04ff9dadc4fde3e044f6048c84f465d7d4f3c35944f1e2f424d80b35b4d4168174d10a5bd4d0b2e3a4c3efc654b2355754afa71a64a5a350549aaa972499d8ca5489a918c488ec64c
  | 4, 4 => 0x7dd009517dc6489a7d44271b7d17769e7ce856d47c620ed87c3ee6317bf2ed5a7b6e2fc27a9dbc127a29bb287a0a802d795ca5a1790d8b85780cd73c77e2bba77716fdd976afdd6b76711292764dec9674a4b6527484ff8c747f62de744e2f2673fff12e72816f26724e84ac72163c6071d8b5d671be34b871362f8e708c5d5c704b916c6f1cfa026eabfb816e4a07936e3821116d9b325a6c5326dc6c01ff786b3b4c4b6887369968532fae6819cc0a6794b2bd67368571663040546628e5a1662654b06616d8ca65fbfcf364e841606498b87763b3c13e6378134b6291ac3461fd389461fd02356197a4dc6158bfc461465a8160d451196081090a606621f4
  | 4, 5 => 0xa0329fe89fa89cfb9f83944b9f6177ac9e0710119d5804749d009bfd9c2a74809bad17ea9ae07d7999a5be7499a3fd65993c8360982b3ea69797fcae965aaaeb95f0101d95495b7694c7c85393e94afd9335a825931f09199258cefa913d4c2e9128286291029602905167e08fd802408fa72a418f9fe2008f7105d28f1547bc8f07cabe8ed999c98ebfe8708ea380dc8e8159b38e12ae588d2cee3f8c35d7978bfcc1838b14a2d48ad25a838a6d87e58a6c365b88f10a5b87cc0a0986739ed385c9c3c1858e2ae784ea867b848b2fce846ec83a843f38cf843203148349ea1a8314acb480e2c21d80b3991e807040ad8038cf437fc665ef7eb9b82e7e7b4940
  | 4, 6 => 0xbaed428fba1e5cfcb9b6e6dcb9105348b89030f0b86e98c6b7bb3ea4b7638be5b72436acb64e12fcb56500bbb4d22a04b3fe561db3f6ef27b2efb7adb29de4a2b2791f27b256136cb1c2207cb17308c4b1169820b0d1c309b024731daea014b2ade7c71eadc85599ad9fbf1ead9dba5fad7cf623ad659668acff842baca0e8b0ac3098ffac2ddc2dabb73a91ab958e7bab38596eaab5c333aa499256a9e146e9a92ac06da849dd52a83bc8b3a8215acaa812c735a7cc0cd2a78cbd16a731e8c4a72d84a9a6d48ec7a6b69e4fa5f984a3a5cdd427a59eafcba5594f3ba5317b1fa515361ba40a9d48a36901bda3319095a242684da1ccb550a1b1c8a3a048c941
  | 4, 7 => 0xd76a0927d70425e8d6f714f9d6f6f02dd6db8c96d67f2da6d65bc51dd5f91b80d39d4f31d383ffedd33e1769d33cc10bd2936f42d230dddbd1fd49c9d1e5a0c9d1e0c9a4d1113134d0c4d140d0270eb5cfc23f1ccfb50961cf503aa9cf0fa75bce941a8bcddb7483cd8907ddcd440befcd18c6a4cd093a22cccf6d46cca10e58cc9ce85fcbf1e8cdcbc462decbbf9b9ecbbda9c5cb942666ca5a80e9ca1e0925ca02f4cfc862227bc7beaaaec7ac1102c7677ce6c721ffc9c615ceb9c5f586f7c58d867ac54fd23ec3cb3f17c37a8bafc33ca93bc30f534dc2b678a6c261a867c22785c7c142c68bc1111964c082cb9ebf06e2a6becd71b8bd829277bcce86c9
  | 4, 8 => 0xf4081215f3dce445f3d5a284f38ec7b6f3713379f3385d34f232828df1be69fcf150da74f037da8aefe22656ef146df3eebf2dffedf763b2edd82a5fecc2614bec4b05f5ec29d354ebb5e482ea89315ce9da8949e958341fe80064d5e7789ec2e736a9ede723c05ae557cd24e4d4dc90e4bf89ade49c9d26e49a1b19e486ab22e479c108e441dd2ae404a602e3dbe42ce37232fce26b5114e223b751e2164d53e1f51ab2e12e6b8be10454a4e0f1e841e0b3e648dfb652c4df5fdc9bdea80ebade405b21dd1dcb30dcb88d22dc32026bdbf4f408db45e9d6da8ad10bda665ecbda51f280da450866d9b0c153d9a653ebd908940bd8e49269d876fe8cd8102d25
  | 4, 9 => 0xfe9e4789fd24a5cafd186af5fc72b7b2fb187500fb1622b9f920294cf8d9c89df8858b03f87dbae1f7d2efd5f70ee830f6c43e7bf65812ccf60efb3ef56bc98af42c137f
  | 5, 0 => 0x5f9848f05bef68605affd9e059dcdec0588ced1057aa3040563be07054adb5b0546750f053e0454053134ad050bd5b504f5922804cec5e304a912d804a42edf046df181046b22af045673e1044269cd043d80ec04298f1e03d3f84b038ee03e035819f803533d7f03369e9c031db916031c54880306b2b9030610f002f2ea5602d6b46f02c0d1b802b1d45102a726b90293f972025cc9f90254048602440df0021b06ed01dedb0401c11a8a01bc14db01b7c0a10183d51f01490c60013aac4a01231dc201168e9e010fc754010f9b72010eb03400dc815b00ac164500a14d42009238a70081f603007a24820062f087004d9da40047ea790043b3e0003ed891
  | 5, 1 => 0xcf640a30cf58a5a0cf385cd0cf1a0d40cdeee6b0cae87510ca76cf30c94a4800c8b09710c78497f0c7669dc0c5bf00d0c5415520c3b8f5b0bfcb3fa0be3868c0bceb49b0bb17e220baf0e790bab56430baa0bde0ba90b810ba250530b7bbdd20b57d6640b23c34d0b1fb4e40b1c53f10b0e7b020afcc1140aa2f5650a97a9290a62eacd09ed6a5b09a6e4c909a10d860931559508f6c29d0873633a086f293d086ae9ce083f35f6080a0a080806fdc107f9aaac07d919ec07bef49107b27ea0079f541b079b1bed07976a34077e78640769942b07539f090720d80d0717744606f2564c06a77054067dcb28066de701066baae4066074890600a56b05fee20e
  | 5, 2 => 0x144487ba140bced813ff38a713fbc1bf13f3514f13db9d6b13b9d2ea13b20563139bf1c6138fb252131294e712fbd5d512ec087212e0332d12ab8ee012a92dcb12a228651299d0b31278d2a5126af2dc12657ee6124e287f122e634e11ca8778119a0dd61172728d115590af115068d21136b715112b0e861109279310f9be2c1095f7c91078bbb5106371fa1053e137103571050ffa40a60fd5505f0f87b3bf0f72bcf60f65a7aa0f2a4aca0f0a7e420f037e850ef35e530ee9ff420edd16190ec569bc0eacc8f40eac3e2f0e78c2c70e407eed0df252d40dd5186e0dd05af90d8281d80d6976350d6809610d3cc0b70d3b6b5b0d1f80340d0b6d110cfd76f5
  | 5, 3 => 0x1b8521741b6b0aef1b28fcef1b07d4a31af39d7f1ae4c5041a982a9c1a93fcc91a93426f1a933a321a912d001a6d3b741a05e83f19a36d8019908f2f1980f5031902cb2c18fb415818e19b2018e1819618dbf4a218d218ce18c88fb118b7f98f1874999e1861ee471844ff0d183bb3901808b74c17ff6fb117ac8c73175438d6175170b9173e509d171e89801719bc4f1710b938170670d017055e90170044ca16c05c3416ae7d6d16a688f7169bd2bd1671b190167047fd16661cb61649a7b815dd92cb15a87704156e840415671892155c8aa615556f971550702e153fc7c9151ebb61151b00d814f46dac14ef54f714bba901149bc0bf148826a41467dc94
  | 5, 4 => 0x2266566a224ec5682247d73322331277222436d2221e8f16220c352221bee2ed2190aea4217fc4e2214e74f121486b66214571da212214ef2119fdf020fec0cc20fddfe220ebe74c20e3360f20ce927220a5ed69207e64d52063325b205d3f3f2034feca202c5c781fe4e53f1fe0f0a81fd560261fcd92a31fcc826e1fc7ed6d1f9bd1341f7ddee61f23a5b61f16665d1f00f5941ed079611e9c95361e7fa19f1e40877a1e35d2441e2772d71e0545991de402571dcc69261dbf8cda1d96fd5d1d85073f1d7fe32c1d7b85fb1d63fe3d1d3cdc471d20c1141d1f2d561c9fc53b1c9fab7e1c6f36b91c6ad29e1bdda78b1bcec6781bcbe60d1bb506231b9cc548
  | 5, 5 => 0x2976207b296b7fa329585e58294b1eff294a1b2c2940cfaf293830e929302b102929997228ed51dc28d3511a28d183f628d15b8328cad4ae28c2735828b45a412894245b288b7b20287ceae1282927e22821302328142b29280f9c2b27d9db9127cbb5ff27833983276855ca275075fc274512d327368ac827254f6626adf00a26a5cbac2696d3a62684a4d7267f7f7e2623ac9b2612602d25e9bec525bf047625a7fc54258d42c32582b9a2256567d7253187d2252dadda24f3cdd524cd12da24c88b1f24a7d5002496465b24953d87247134302458770d2444c6fe242a661923ef5af423989d502327505b232430f9230dacf322e4c7482286af7e22860038
  | 5, 6 => 0x31803d71315cae18315a0808313a1ae93133afb230da844e30d19e8d309f8ad230930bc130595549305883063051f6e42ff3bd182ff155772fd227272fb772442fae98042f8d8ce82f5bcce12ef580582ecff5b52ecfc4f22ec8655d2e8d2faf2e797fa02e5616012deac48d2dc3b7652db9676b2d9407d52d899b652d6feebd2d6c1a9d2d5c00d12d2d935b2d0a17ab2ce2c3aa2cb25e232cae1b722ca7ac082c37a7012c126c032c123da02bc005122b9a5dd92b5cfcad2b4eb6922b34965b2b3298842ae7998c2ae26a452a97eafd2a94692f2a593da02a3b2c022a3b1f532a013b1029e110c129ccdf6929c7ca2229a9490029a7e77129989caa29932ba2
  | 5, 7 => 0x3a6421a239c78f7739c2458a39ba8d2b399d481b39727388395a34b63914b84a39047d9438d9ad3338c3fab938c1b0dd38b2471738964c18386c629e385710d8383e57383826016e37dd296d37c305fe37b392b33750cfaa37177c4c3707dc6436f7dd8236e716c536e602b236acbbcc366abc4136443f703636a3f135dcb14a35c04a6c3578c93d3554d95334f320ab34f17bae3490fe0c34812bf534400601340ad8633401980b33cab316339b2ab8339530e93348542733338a303323ab3533220a7e32ff8d5032cb1aa932c033c232a6696c329049f8327d86bb327b22ba325ef71d3248e3cb31e8bbad31e2e26c31dfd62331dcb34b31cfc9dd31b6cf85
  | 5, 8 => 0x4211e20f41c4bb674190a2404177790f416dbd6e41509fb9414aa010413c9506413454c740e246cc40d878e440ce3cd240c3d8a940b76e2f4065e928401ed92a400c2bae400ad2203ff21adf3fd9ed713fc3b5f93fad81df3fa7f3593fa04c243f7a3d4b3f6c52513f32423c3f2c52d03f2147693f1f10393ef0d4543ec5b6ae3e8aa3ea3e6341563e49c3303e44a2c83e222b513e07d8313de163133dd231933d757f123d6946f63d5fcdec3d4721033d3870993d37bbb33d103d703cc521313cb659a33c9f79f83c90ea9a3c4256e53c1fde783c148ec53bf38b553beff0c93be61d023b58d1b83b5469ba3b4048213b402e9a3b2234ac3a86c27e3a86af86
  | 5, 9 => 0x4b690d694b1573514af8914b4af5a72d4aec26d14ae8d5944a801d274a5838334a2e679d4a2d19484a2b53b44a118ecb49f86e9b49d7702549d5030f49aef5ed499b4438499327ad4974efd34962a9d44953c8db4947d25649355d4a48ec180948e7b3ee48cee1cf4899ef2048506ac9484f456b484c1e2648483198483f85cf481c2cc947d7086f47c46cc847a460db46c3f40d46c0883246bc2417469e51fa468ae904465b938c4653421645f9b11a45daf69645b3b601458970954589225c4586ac29456e879945173bc944b2312c44a1ac9544597d8c43ef45cd43d2467c43a72c2a43a018ec436a01ac436136a6432f4b914300cf7c42e2fe0642965086
  | 5, 10 => 0x52f664b652c82e9852c2e1cd52743e71524fbc2f52111397520c29bd5207522a5201901651cc3f1051befa8351b0ddb9519d0b2d517c22f251460dd9513a275d5137656b50e7573b50df3b1a50dedb0450bfa1a6504dfdf050259b6050242c585021fab9501341ec5007e55d4fd1aa054f6731104f4edf4f4f3c35944f3273be4f0cf4504ec06ed84e8e4b154e87bd044e5c5f724e59babc4e2a2d064e15598f4e06ff1e4e06fa7e4e0315bb4dc0680b4d94578a4d10a5bd4d1009624cd800f74cc0bfd24c9b40c64c8593de4c8540234c6ed1d64c44bc8d4c2bc06d4c21d3754bed6e5b4bceb0314bae31344bac31b14b9d78864b7b16b84b7b019a4b7a333f
  | 5, 11 => 0x5a7a0bf25a3c9dff5a23ed0e5a1df0205a06730c59ffe97d59f71c9459eeb62d59ecd00d59859255595b8bde5934e5e159280a5e590adb9458e3f4b058d6999158cad11958ba4fa9588e735e585ee5a8580ab8e457fcf0f957f0e5f057c9102c57c140365760afab57455e5f5741df8057226d68571d1bc056f8fd8156a0bfa95684b70b5659fc3d56224fd955f31b8155f1ef2755d40c2055afcf5a55af85d45562f5755558e68b55319f5f5515e90454f2ed1954f083bc54b805e254b4d5c954a5350b54a10d665498d82d54528c895432e201542e91765409bbb153df6214539b6ca5538c3a2d5374f1bc536a15ec53698a37533be47853039a71530193f9
  | 5, 12 => 0x635711f96344e09663272bf66318ad52630be36162ffd8f462fcc67f62a6e1c86279f72162760084626532d661fa5cf361f99b7e61f5f8d861af19b861a22123613af937613153ff612ee6fa612b7d5161151cec60bddb6c60941b40606621f46057087b6020b51e60182c006008c4c26000e8965fdb58b55fa134615f97ae175f5eb9795f1ec3345e6b8be35e63e7f75e5237da5e4e29e05e4468f25e1525815df98e985dedf9295dd025475dcc2c605dc1ae2d5da9aa5e5da8cc955d5a07b25d4294b25cf79a6f5cf15cca5cbb8e865cb8c2665c8a54f05c753c4e5c6f17cc5c3ee9725c3c0acc5c13d1d35b725b945b6c1e0d5b0a94aa5afb14175aaaf35c
  | 5, 13 => 0x6aca498b6ac8d3e26a9268a56a75e65a6a65d7586a45b5c469f6d83b69f4a52369bd9c96697da449696620cf69614e3a68f3d7b368d9657568b75ba268ad106b68acae14688ddb4168550e5f682e473a6822b1cb681e72726814667e68005efd678c51616782c303677615436747a380670ab4d966a9f4f066a0bda766712ff1665e02aa66012ed165d46837656a36c26569cea76557a8a86554204e6550dbf1654dde57653cb3ac652ef974651c13a965123ca0650589f764f9b7e064ef2ee664de668464b471bf64959655643b2bae641e10916418dd4764133ca163f02bd663ec75bd63de0ffd63d1f55f63d15d4b63882ce06381275c6378134b6372a416
  | 5, 14 => 0x73396f80732b1eae731d86417313c84772e128ad72d66d7172d37256724cb1ea723cb278723812557211ccb071c5c7bf71c481f271c10a0371b4e444716b3e1370eaa8da70d5764970d2c90c70a5cb3d7064f8f6705a30896ff4bca66faf9f0a6fae4b4b6f6e9d916f61e55f6f5302246f50cc4b6f23e7886ef186e36ecf48676eb04db56e57487b6e47f5436e350bb36e3122ea6e2cfaf96e2519526de32ce16de223396d8bca9b6d7427196d5be4986d561a196d4020dd6d280bdd6cd146876cc253c26ca926546c704d5d6c60fb9f6c1e374b6c016b226bedddf26bc24de46bbd8eb36b7353806b639f9c6b6035f36b4135fd6afe357a6ad293f76acd229e
  | 5, 15 => 0x7dfaf2777d5a98677d385bc17d2dc58e7d15e14f7d12a0497cfe41da7cfa38177cb627c87c9e11b27c9a6fc37c8b6c2a7c6265107c40f59f7c27c52f7c05bcc87be2222f7b69cfde7b5d72c77b4a9fbc7a9dbc127a7caf9c7a1fcc6979c0e12079b4f9c8797a369179757ff27966280d792579a879252663789fe47c787c824478722c3b78280ef478272fe9780fd0f877c6632e77b3298e77a8a3167735e7c576a687e37695c1ec767324ee7658bc45763623c47634159375f7197e75dc43ed7565d4ef755d0e867559f519751631ef7513bf9075107c6b74ff022d74b24f1f748d171f7484ff8c7446762173e609db73e5abb273bca8767392a278734ed46d
  | 5, 16 => 0x856977f7855d69b284ddc64884b029ac84aaef1484a73a7d8497be978489a7de8473e9b284486e0d84470106842cb36e83dbf38a83c06c2683acc49f833d2e74830f8f1582f6a46682ea270782e7b39a82b13ae682a6e4dd82a526cd82564e6c823947af8230df32822c7b178224471781e3f1b681dd5bb8818d8e86816e3b37813cee018139096b8131b7198127076a81110c5280f9cf0380f7ea2a80eaa56880e75e2d80c9f9b780c8b0698093326b804340a08010fc8f7fc6955c7fc665ef7f73579e7f4aea917f429d7c7f4244a47f41d5357f39fe667f2de6807f0627427ef25edf7ecc1e1a7eb9b82e7eaa5c0a7e8df4e77e775f997e5899777e06a786
  | 5, 17 => 0x8eba78e58e7f07338e7bb9a88e3d5e7b8e358e858e2346d88e05353a8dd9622d8dbff5f48d8e915f8d5e60288d5d34da8d4029b38d2a0fe58d14db958d068d8c8cab1dcd8ca132dc8c6e00518c61c79c8c51f0b58c46f4198c4223518c1b203f8c0c65ab8bd9a5638b8c79cd8b556aa08b3304308b177abf8ae851c08a233c848a22dfdd8a2280c78a0fbaf48a066f778949bd93893adfe48933383a891c415188e79da088ca0a27889f7b59887e7262887a842388159873880aa54087d93e6887d1c80587c10f0287372a13871b2ea68714730c86fd529f86eb7c1686cafa5e86971db286739ed3866e1a3886625f568652e28b85d16ab3858e2ae78573edf2
  | 5, 18 => 0x9794bc4e96fc43b996dfd66f96c1bc71969347069692b6f896830c50964053e096403f99962eeec5957aea199570407d953d4d16953577bd9507132594efa4ff94d9328594d0782b94a3a16a94447396943b281993f989f693e94afd93d76c1793d3711693cf5de393cbb3ed937e7635937b0fe49370cf9e934a80c9933c2cfb933a7a6893319736932ad64193246d6e92c2654a92880b7a9269548191feeb2291f94f7a91bf1d8991b994fc91a02416918e8239916f626691169a6f90f18de690e5018c90d72c6c9080312990611e5c905c037890599ba38feb91488fc2e3898fb786c18fb2d3ce8fa4d8888f8f26db8f8e05258f0bc3a58ee9b35e8ebfe870
  | 5, 19 => 0xa211d4b6a1e186f1a1c5dfbfa1c13fc7a1a55626a197aa42a18a9287a10e4643a054eb32a04a0837a031d8fc9f9d7fe69f3c56ed9eb332a99e0829b89e0416859ddcbaaa9da588409d9195069d8ac0f99d87e7f09d80c56d9d52ace69d4a95ba9d20a2929d150bf69d1278239ce57e409cd250f99cb8bf169c9fd6259c8e03f19c7d4fdb9c05e7e99c05ce629bf7fde29be1dcf59bd4dcb89bc22ca69bbca4719ba120389b6ad9dc9b2646889b0531fe9ad44d1b9ac1e6ba9ac04d8a9abbfc599ab64a6f9a8d2f3f9a5b6069998e817799405340993bef2598dd85f598d9841098c62b2198766acb986eab42983374b29804701597dd1c1497d6519f97c34a01
  | 5, 20 => 0xad330470ad2cb30cad238d9faccb6025aca94a63aca3d66dac575f73abda0ec8abd66beeabc603caabb0ca14ab9557cdab72830dab552756aadcb08baab863faaaac710faa8b7b4caa7ec0d9aa410b44aa258150a9e9b472a977bfb9a92ac06da8ed1c28a8e14501a871bfa7a8433f97a811734ca80791a4a7bf799ba7be08e7a7a660e8a799d262a763f1c2a749c498a7340ae4a72d84a9a7212a8da6f954c9a6d48ec7a6272335a6187ddca5e83e1da5d5d8daa5d5944aa5cdd427a5897959a5646438a55e7a0ca53b189ba515361ba50ec699a4edfb49a4dbcd10a351b081a3380c9ca2f54e27a2cf83d1a2856e85a2825281a2682d54a23dd3ffa22f99ed
  | 5, 21 => 0xba4b321db9ec5911b9dd4026b975cedfb9147de5b90152e8b88eaff4b8264f73b7efb974b7d2bc10b74c3873b7327bebb70018c7b6de0305b6b35963b6a5bab9b627fb27b5e0e92fb5d632f5b5ab94ffb57d2205b5702658b56ad4d3b5421ea1b53104feb4cf8487b43acf0cb3cee6b6b3c53155b3ad67cdb38f7a6bb377872db33998dfb32d60f1b31b5ba0b2fb7970b27a0b17b256136cb246e89cb2345f9fb233e813b0ee253bb0e818f3b0daa11cb09586ecb041c5a0afe6ce8bafd3686dafd29418afcacaa4afbe31fbaf8b6765af6b6972ae955096ae327264ae263bbeae21b621ae100d06adf80ffbadb0add5ad804e44ad727ee6ad60e08ead3eadb5
  | 5, 22 => 0xc4e72877c4a2455fc4979527c4798389c455e448c42111b3c410e3adc40fd259c3f766b4c3eb9f7ec3d18329c3c9dcaac3b47802c37f2736c2c36896c2bffcbbc2bb98a0c2bb4268c25f87aac255c6f3c24df3b2c1a0b6a2c17c7ab0c177d52dc1178246c0ec4791c0ce648ac09c4922c082cb9ec0545e28c0392104c008f2aabffdae1bbfb8c50dbfa4defabf96e840bf8b255bbf38f295bf06e2a6bef3d045bedac549beae24fbbe95c50fbe642efabe5d33bebe4adb6fbdd07c44bdcfb837bdbb18a2bdaf6994bd2d0100bcfbe880bc69bdd4bc66ef02bbc0b3dfbbb397a0bbafbc32bae35f8bbadd6aefbad8966ebabcbc5cbab22c35ba767e42ba62b5df
  | 5, 23 => 0xcf78a00fcf4657a5cf3de6fccf18a6b9ceecb248cee2301ececfb0a7cecf2e0bcec034c1ce2bf899ce24cce8ce1f20a6ce090a9dcd9c7fb6cd1094d3cca4ac17cc493b66cbfcc8b6cb97be19cb45d206cb031d2ccafe5c25cad4be11caa95a7aca7aeafeca59421aca39e763c9cc4459c9b716d4c9939dd8c969b036c91aae27c918ba72c8e2dd9dc8cd8bdac8c1816dc8bc0697c898e79cc88b803fc836d367c80534e6c80470d9c7efd144c7d96873c7d4494ac7c834fdc7753f19c76ad409c723a272c6d6bf02c6c60540c687cd06c6754277c6503b59c6137e1fc5f56c81c5a615c6c59d012ec5724076c567e227c543e76dc5119f03c5094341c4eb8c92
  | 5, 24 => 0xdd7f1dc6dd7df954dd6a4b8fdcb88d22dc92acabdb45e9d6db2d05ccdb198091dab707f0da8211cdda0aa711d9a653ebd98fc60ad92c53bed8f4ed63d8d570c0d8c5fda0d8a198ddd878c956d860b13bd86082d8d74d7f46d6f9b55bd6f527e6d6d964b9d6ca0071d626a16fd6021b8dd5d9a4f4d57e9fa8d527dab0d4df4e72d48e17f6d4123535d400842bd3e6c1cbd3a3cbb2d3530fd1d34f66c9d34d7314d34940b2d344edbed33737ddd321e1f1d3025240d2a22cb1d28f0b27d230dddbd227138ad2078a95d201b492d1f7b261d185f250d1585b14d1363509d1113134d10a2a15d0d80469d0a9fb19d088c878d0520112cfdace68cf9442b6cf8c6a14
  | 5, 25 => 0xec29d354ec1c3b6febbd0302eb594f1eeb505313eb431d58eb3d990aeafe9e34eaf635d9eac798d2ea3c9d0eea33cd9aea01ba48e958341fe9558ea2e8d04508e88062c2e8533439e79f0431e788ee36e75497f6e7179e83e6d1e6a6e5fae86ae5f912dfe5f6844fe5dbb383e5d979d1e5bca4ffe557cd24e48dc693e41312a4e3c47eace3a1015be2fab642e2d448c2e28ec250e28d9cf2e225c939e2164d53e20dd033e1feebc8e1e782cde1e5bcdfe1901a56e18b3b74e12e6dfde10f5992e0fd72b1e0b3e648e007e46cdff1ce67dfc7c81cdfc4d6fedfacdf20df20d600debe58aade597071de353ccdde20382fddb46410dda85933dd8aea58dd842368
  | 5, 26 => 0xfb13a58afade6a6dfada268dfaacbbccfa956002fa6a8378f9cb0b6af9bb326ff98bcae9f9585058f8ff8da4f8e3d45cf8d54272f88dd476f88da296f85a5c16f8470198f7ef7ab2f7e7efe7f7b2e862f7aa2262f78307fff76b8ee3f7310adff6f719edf6d3fdcdf67d40f9f65812ccf622c6d5f5ac301ef577d5faf45a7f9af444ca93f444641bf440afacf3ff06f4f3f736fef3b400e1f3a8f067f38cecc1f365f757f22f3d77f1bda6d8f19bb5dbf1895098f11922a5f10d008bf060a760f051540ff046b8eaeff74f93ef921701ef8018adef45418cef087a9eef01ea89eecad502ee8bb2a0ee12ede3ee05c97bedd82a5feced9b4eec4b05f5ec4a8144
  | 5, 27 => 0xffcff121ff72ce0efe798335fe3053bbfd0c8cf3fc68b442fc4abcfdfbf30a3efbc4cbed
  | 6, 0 => 0x8e4a383088bed70085ed88408543588084c3d56082f08e2081afafc080ea58f07d919ec07d09ed2078da7d007885c5b0776a8b9076589210752e6ef074b16f906efd96a06eb4e7b06ea866e06b55367064877450642b82606345db5063034fb05f836bd05e7fa2c05aa6454058b6904056ab237055bbb7c0559aba1053e04540532dce40508c39b049871030489c3900407a18803c1d05603c0838b03bef1230369a981033f22600325436803074d0d02f3ad53029aafff02929a92025ffa9d025f369002440df001fab9ea01eff17a01e54b1c01bc14db018d9f7000f5f82900dcd0a900b45a10008ccb6e007fad96007e900500712d2f00548321002afb3f
  | 6, 1 => 0x11b0f688115590af111ab21910f82fb010d1396b10cfecb4108ef4d4108c470f10273c720fd2868e0fa202c30f72bcf60f38d8d30f2a4aca0f0a69570ef61f850edf0cf20e5bc2b20e063a530df4d7b40dd05af90da838cb0da335370d94723f0d8529070d8096580d6e3ce40d4bbacf0d2865f50d27a2f80ce68cf30cdbdf5b0cab65da0c94b33f0c93ef320c5fb18f0c57b3560c1608bd0bfa52620bdaf46e0ba5ca8e0b174b5f0b04c0d00afd82840ad605e40aa685e20a2eeead0a2c7f870a186d100a0678140a04a9c30a03e2b509f7608009d365c609caa88209c39a78098d674e097ba03d0976a6d0096fea06094869530934258d0931c3b809049890
  | 6, 2 => 0x1a017b3719d16ab819c0731a19b7590919470f1119435912192ad82718e1819618906699187640241866fd7318405ef117f89e0017e28e2a17dcf16d17d8bf0b17cba0b0179e2ed71794e3431791d0991714cc6b1713a70d16f24c1216dbe4e816c05c3416bfc21316ab227e169245b3167f967116511e9c15fd83de15e7d96d15d708f515922b3a157a04071574bc1c156782c2153b63ae15397972152a45d114e17f6b144dd2371434b78c1432e93b141be86d141bd575141104d114081e6813db9d6b13d5c628137692ce1359a394135058171337f34112f83b3112b8615112a81bdc1286439112644ccf122e634e121ad4c911f3ad3311e7374211c976d1
  | 6, 3 => 0x2460e841244dacbf243c5d79238cbb82236f8275232440b22310ad4422f7a82222b776492233f8212221f285221f2ad6221a68b1220e9c1f21fd217121879886212704b421109d8a20db419920d08b5f20bfb0d120462c592041c7181fdd2fa61fa974be1fa8feea1fa33ca61f8129261f5e99151f55dfec1f33bf081ef2cb391e8bef141e45bd731e36d2841e33f1491e1f44631e19824f1dedd7871d8a96521d85073f1d58128c1d557bf91d20c1141c9ff0f71c9469691c8dd94a1c6200b61c401a721c204c9e1bec3d921bca72991b8933b41b8521741b716d8c1b6f9ca41b4de6391b23670e1ae9aed11ae126f51a94ff991a4a54ff1a18f41d1a0e1e01
  | 6, 4 => 0x2e440af22e2fcfe22e1b102f2de50cfb2dbafafa2d2c60c42d2a35522d22df802c9b0f0c2c9a21ca2c186c8f2beef5472be711222be4164f2bbc57212ba71cdc2b7d24082b4eb6922b33796e2b2a29442b25634e2b034b142b00d0ed2af74fa92aeb8bb02ac579b02ab31d772ab1f8be2aaf2e282a7c4cb82a013b1029c3318f28f56f2828cad4ae28c7924328c0a7b628839e512853fd05284e3af127de7b3b27b9bfe127b03e9d2799a7bb27953554278a349b2788f1d4277e2ae22763c71b273096f426d4a99926b5479226a5cbac26550540261ab9cd25e1205725a6262e259b0510255a75d7254fd089254918ad253c8d45251e677324e6b17b24a4d9d5
  | 6, 5 => 0x36f0bca236e2d414366c5fa3366b36cf364d2531362b343436263e93362585983618cef136124fde35fdb04935cf167b359c7ee435754368353d02d5351585553515593b34d8e96534aec923348df6423460e1c63427ef623421955a3415c96333c7e44433be143a337e1a08335d42dc32ff8d5032dd3ee932c6247d325ff70832519b953248e3cb3235091b31faa9a731efdee731eaf027319386a4316f9ae1316b436a3165628e3164d7123140830c3139c50d3100485330f8abec30da844e30c6730730c1ffdc306041de2fd9e9472fd29bb12fb772442facb0e42f85b4322f7e16752f0b3d8d2edc8da22edaceb02ed1494c2e9aa8242e797fa02e4f71bd
  | 6, 6 => 0x3fd749383f69a4e63efa01d13ef8ff1a3ee601e03eb4bd733e9cd9dd3e8300eb3e4d683b3df8dc6a3daf63bc3daaf50d3da0d34f3d8944ba3d867f143d83e2e73d1eaeed3cf96d553cb171303c714a063c5f44973c5ca76f3c4d27a93c3888bb3c365c763c04827f3c0214b73bfb0d3c3ba453833b6583fa3b3f81133b0cbf523b06572f3b028c233abfd7ba3ab0e68c3a86af863a85e1593a5e8d583a475b0b3a3bae773a33b4c03a07545339ba8d2b398e074e398c4b013989902b39886a46397438ee395e67b739589ce0392a38fa391cb61638d448ec388e854d38842a5f38386ec03824e1f737f575b037960e3f375cda6f37540943373ed04d3737592a
  | 6, 7 => 0x4b54e5584aeff2e24aec26d14ac6e7464ac220864ab7a8c24a9023c44a7d12704a7a0cb54a5391cc4a3b27714a1b43a649f33c6049a6cea849a10af3498510814953c8db48ccff4548b14063488542c2487e7bd2485001e447c96aea47ad376f476632c84736a5124733400d4702cc6846ec485246d4329a466d2e0f462d7f5f45ca2aa34574b887456bffb444dd7d8b44ce56ea44bb7b204489945a445f6f7a445df9d1443e6f2d44024c6743ef45cd43a72c2a43929476433e5672430e50b54309018e42f8b35b42bb6df942a595e742973adb41f7bea041ef805041d8989441a58a4f4172ab264111138c40fc73f7409fef714078f8124050bb403fe00d1e
  | 6, 8 => 0x557b7abd55692149555f6b0d54f2f05354c4ef5e547fd5945461d1ea54528c8953b9c9235382dcac53053a435285236b5250fba4523093155201901651d9197d51cc3f1051aefe8d519aeb6a51434db8512422d9511a87ca5107c7d850fc903050f540d450f0dcb950de898d507304e55051f028502b5604500b3c2b4faf333d4faf070a4fabd24a4fa3403b4f9df95b4f8c3f6d4f6731104f13abd64eb239ba4eb01e754e9fe0464e308bdf4e06ff1e4dcc0d6b4dc0d3ee4dbc69e64d8640f64d10a5bd4d08c7c24cfc48ec4cf6c0624ce81bff4cceb44f4ccb09284c7570c34c6898454c6886b04c5f53774c4e72ea4c46d37d4c2ed2744c10f2dd4bda42f1
  | 6, 9 => 0x5f831bd85f7d59c45f69bd775f27a8f55ef638d45ee58d7f5e87452b5e7940db5e10735c5dd025475da9aa5e5d9ff6065d9249855d8abfb15d6197275d4777e85d3bb10f5cfce73a5cce308e5ccaa8fd5c865a945c3c0acc5c3648b85c0758f55be3b72f5b95ef295b94dce95b7ac67b5b3607505ae5dcc15a80ceeb5a5a54025a58e4fa5a17d5ee59fe025d59cae207598397f1592b3f1858f75aed58ef21d358d652b458cad11958c905b058a5a925588eb700585f3793582b701f57a2a2bc577b86cb577430f95772bb5057455e5f5731a6be570cb99956c0347756bde1a75634419555dd411155d3997955c6356e55beed6e55ac9802559dfd265598a5ec
  | 6, 10 => 0x6aca498b6ac8d3e26ac07f3a6a4e82cf6a14ae5169f2685769b5a43769a73e04697599bc69537bd669375359692b51fa6925c4b468f6c7c068d44557686f676268281ba967dd853767b2126967797d86676899bb675598e066f5d4c366d7558c66c290d0669bb37b65eca3b865b1934865a7143665868292657b65a565606307655e10cb6557a8a8653d09e464ecbd9864bbdad16464de7f6452a8c26434a21f6387c664635ff7ba6342c62a633f9436632c138f630f1ff862ff89bb623f718661f5f8d861c3901461c0daf561b03f6d61aeabaf61a8e99b612db6236117365360e54bc360bdb11c60b96fad6085dbc9605c445960439dfb5fcb85dd5fa41918
  | 6, 11 => 0x791b4c0d7900b54078f99bba7869c455782aa9117824af4277a8dfbb778f0ba97735e7c5771a614f76ee757676dddef6767260c57618897675e4c75275611ce674ff022d74e8015f74e1753d74c7d1ae74a13adf749235c974833b717463de68743e165d741c875574116a5e73ecf99f73eb4b3a73b25ceb734b58607341052072d3725672c755ff7217d8af71fb98f671724203716248b47153cba3713d99cb713d109070c9dee270a5e893701eb33f6f9e87496f8c614a6f7717e56f71e89e6f50cc4b6f23e7886eca9dac6ea746ff6e4d95e96dd999856dd04e086dc7af426d5a53076ce3c5e06c0175ef6bd6d9c56bd0a38d6bb00eb06b6e814a6b36c96b
  | 6, 12 => 0x8919d9c188e8fbe588a609a18875de658861c4d587bec9ea86ee49ea86a1606886971db285fd3bc785cc135f858823d7856a2932854c98eb852cd6fc8526880985142e9584f567818487038283f599c283b0c5c28335d5df831a224382cd394a82a6e4dd827c277781549f8a810b4a3e80f2dfb480ee5b0480e50f8780af5cd180a7dd9080a2cf6e7fe3e8137fcfc67a7f1640d77f0627427ef39ffb7dbbf3e27da436a37da1c2f37d991a127d5fd7507d5379127d512f367d4880e97d3c18587d31829b7c816a8c7c6ccaf77c6ca7c67c43110c7c0e738a7be04e037ba6faa57b975abd7b898f247b536b357b5289c27ad3bdc97ac6224a7a56e92b7a26226b
  | 6, 13 => 0x93cbb3ed93a4cd4f939c72a99348193993173b5d92eaf62692e9391592e487f992d433fb92b9ab5f92a4d7e8929678d79223d5e391c437bb91a02416916bcf4f9115123790f51d3a90ebd1bd90b8f82290b151ce90879b2d907cecb4906ac0ad900a95119005211b8fc2e3898f8e6b918f7ba52a8f75db6e8f123c0c8f1214c28f07afc78edfa7b68ebbbc248ebad20d8ea8a2548e7d26af8e6481688e419dc98ddae3c98d71e7168c33df348c20a6848bc3b7d08b967e3e8b63b0f38b2dd0538b2833028b1a675d8aee9a558ac7eb0d8a892f738a77f9428a4e29868a2920d98a2290ba8a18a0b589fe05f289fdcc7589bb0ef089768dd7893adfe489271781
  | 6, 14 => 0x9ff071979f0530cd9ecc1c589e95f1659e8f67d69e1e039f9e1510ae9dcaa05d9db788b79d7f396b9d7373099d726ce09d5a4f729d1df1b79d075d319d048e5f9cee64019cb4345a9c9b0eb49c588e859c2f5f949c2e081c9bd4dcb89bcbf6f79bc5c1ab9b9f10869ad8fe889a2fe30f99e997db99c2bdc7998002159934b3649928568698b3bfd598993a0a986a47279857ff7a982aeafe9804701597f6b19497dd1c1497cb62d19791ed7c9785e30f9757acf197526026972b7f6f96df3a88969ae38d96555f2695d4f21195cea45b95bfd2c3954f1fff94b3aab1949763b694696109946162d0944473969443b9d0943b2819942d19c893efc79293de5da8
  | 6, 15 => 0xac2ead31ac1bcfbaab3fac7dab303c00ab00ae4aaaa86008aa6c1125aa36928faa09cd9fa9f9fbb0a9f9b51ba9f3fc07a9e72701a96de4dda9495b66a8fa3b6aa8e2271ba8caaa07a8a2bafaa8a02c64a802226fa7e69052a7e004aca7c86c30a7bf799ba799d262a7876588a71a36e2a7061d52a6f31f27a6c2bc93a6b13428a6857731a63aa08ba6319f7ca624ffd8a5c0d258a5239999a4eb0311a4d09464a4c1e7e1a470233fa46ad70ea4382292a40f10b4a4022dafa3fe8361a3f5496ca3ae418da37d755da2f36650a2e1b633a2ab236da2682d54a25fa3a0a2384aeea211d4b6a18718c8a180db23a130fc5ba0ce67cba0c7ffa8a034879da0124f01
  | 6, 16 => 0xb9963dafb941cd78b9147de5b841db44b8064da0b7c8edd9b7bcd4f2b770a706b762f0afb7584641b6f9e15db6e787e9b6dc3043b6cf437bb6cc30d1b6b45a7fb650885cb5fabc6cb5f80412b57cedcfb57a2733b564f4a2b5624765b539d295b4dea31fb4dd18aab48a7366b3fe1beab3970161b3522835b3515df8b33fcc0eb2d7739cb2c1b458b2b497abb29f53efb21b48f4b214bd4eb207fa7fb1ce8b04b1910fe5b138a4adb0f079f8b084cadfb083c8ffb0328fe8b00a4cecb002d1d9afb9abd0af6d5004af65800eaf621250af59c7e4af4c6e6faf04ef83ae865694ae4d1aefadc5e35fad3c2c6dacba9654acadf0cbac90997cac4974e3ac355d76
  | 6, 17 => 0xc757a961c734a526c6b3c570c66cc4adc66b0a24c5f56c81c5cc6c5ac5c0278fc52b65f0c4f174fec4e72877c455e448c402d5f7c3d21bd5c3d1538ec3d0ab1ec3c1f2a2c3bd64d9c395a59bc3790ddec32912cac306ddf2c305114ec2e817d0c2c36896c2bb98a0c25b0815c1d7ff42c1a55fa8c1a21ea2c12d900bc0baba4dc026438ac004eb12bfda1e15bf9f8d75bf8e2810bf2d3a6bbf0c2df5bec30c54be95c50fbe505f79be09b4eabe024282bdb4a4bcbd629839bd501442bd4a1499bd2f62d5bd01aa94bcfbe880bce34b6cbbf03f13bb466eb3bb36063cbb34153fbb1e84c2bac393ecbab98381ba8697d7ba4937b9ba1b872dba074cbab9ec8cdf
  | 6, 18 => 0xdc3bfe6fdc3ad9fedb8bc212db22c55fdb0854dbdacfbdf2da86b9b4da0a6872d9c4f616d9c122b6d8cb80dbd7d990d5d7c9f8c1d7b3ebc7d6e6847cd68e697bd68b7f30d5ff7610d5e9a735d5810c3fd5747fe5d5171986d4811c31d3f10c25d3b3b2e3d39b41fed34f66c9d33820add30b3801d2ccdcd4d24f744dd19b1611d1960be5d16b885bd1585b14d0520112cfb410d0cf4657a5cf408db2cecc4dc9ce9f394dce063bcbcdd8556bcdca5e3dcdc2b693ccf4b55dccf05142cb8cd0f8cb4c45f2cb269c0bcb25a4a4cb0dc3f6cb031d2ccafd9891ca60e90cc93a6d6dc936b8d6c9273cf0c90f7debc8d67f5fc8ca7db1c84fea7fc83c42f8c76822bf
  | 6, 19 => 0xf304fdaaf24c76a6f20fcc9def921701ee3786deee1edb94ed4391caed3243ddecc37af2eca0f1a5ec2950bbebf3701beb06b406eae83082ead5d70eea3c9d0eea18f7b2e9edf865e9e197c2e9ca96f4e976349ee9558ea2e951663ae83b2f9ee7eba09be7c5c73ce7bfa2fae6a6de37e6a1530fe69c816be671054ae5a97512e59dc49ce53fd383e4ebc092e4e4698be4d98690e48154ffe470f194e44402c9e42cfe3fe426fb93e39284d0e37de53be30a2962e26c3903e1b42dfbe1a48a4fe1a1f67ce174fc99e12f547ee12e6dfde129e088e0956642e036d42fdfb5c4e1decda510de9052dade6f5347de0676fcdd05e924dcf9c580dc6c9a6ddc65967d
  | 6, 20 => 0xfe88ca39fe75684efe2befa0fd1e2e4dfb41b92dfa706788f9fa532cf9a9ed30f91d9f42f8ff8da4f8070586f7d631e3f7c91738f7414c83f6d3fdcdf6c3666cf499cb45f4621271f44db054f38cecc1
  | 7, 0 => 0x2c4f21532b7ff88c2b00d0ed2941749e29014be228b679ec2822032927b9bfe125bdec56251e67732515df9722fed1a021c99be521c6893b2149850d1e69702e1e67a1dd1e50a10f1b578f6c1b2ce8521b04a5561a79258e19d6483218808a7e1843313c17aab85b1701e541162a946a15fb06b414e17f6b14db3e841463a74f13f52d3d13d00c0b13a4a2a813622b701288ee2a11bd14fd117fcf9b0fdbc44b0fb522fd0df3a9c50d59fc0a0bc258120b13579c0b11894b0afc43060a03e2b509c6edc508f6698f087301b608088c3707c232ef07ae8cc4078efde60755e2560752e6ef042f0bce03732ac5035257e403254368028c45e601d992f200dfd255
  | 7, 1 => 0x5e87452b5e59933f5dd68d6a5c3648b85c2e03685b4f406c5b21c40c599be9b258e6f25c58c2679458654481573d806456832b8c551e732d54b1cb1253b9c92352e5f90552b9fb6451db3928516b5db4513ae4334fa971294f96a2a94f6731104e94281c4dc3a3e64cee56dd4c6898454c2438f24c17dab44b45cc2e4b312c9947dfadaf47bdfd5c472e25f7466d415d461d1dc94543d86944686d624428d30543932059431848924207508d41fd8d204188c1e5411917063fdbc0b63fd137863e959a683d11f78b3c94afaa38df282537efb39c34b1055a34a05d403421955a33445ff732ab719231c1c2362f96325f2f7dd14f2e71161b2d2c60c42c554595
  | 7, 2 => 0x9a2d7b7f990f53ed966897d695d2cc119432be9493efc79292aa970792967d77925b8bc491a0241691863ebb90eed1d090a071368fe463b18f5b40ab8d14c11b8c58e9438ad78810894af979878831b4863508a885a091e58508766b82dce6948215fd6d8033d1dc7f95d5887f482aa17eee0bb17e190e847b72526d7ab5bcec7aa1ce377a04c1c179cc812e778f0ba975ff193a74ff022d736c0bfb7308fdf972d37256712a8d656f92c96d6f8c614a6d5a53076c18702d6af269be6aba946b68adf97d66bb1336663c1197656abff264d145716432baff6410a77f62ff89bb62c36fa261b03f6d61a8e99b6011f9b35fb0335f5f9423af5f7d59c45f247df2
  | 7, 3 => 0xd36f260fd0520112cfb7b15bcd39c9f0ccf05142c8ca7db1c885181bc7366336c730a122c70ba5d0c57b2755c5533d64c47df05bc228986bc12e99ffc110e8e5bcfbe880bb6d5d4fbaa807cfb9ac9224b99a38b0b98e8086b8ac05aeb87c77f8b762f0afb5e349fcb574651fb53566ecb4ae3198b41bdfa3b1fd24d2b1ce8b04b1734439b127d7c9b066581eaf59c7e4af58523baeadce76ae36bc5dae051815ade2fa2fac6d0390abe51739a9e72701a7d24483a78f0814a600af99a5a6b4aca45b0436a385b72da25fa3a0a22f745fa1cb2f68a15a2756a096d74e9ff48b659ee863539ea754479e7872729e13164a9dd985f19d7cd1db9d5a4f729bd4dcb8
  | 7, 4 => 0xffae031bfb43d8d8f65e095df51ce924f3dbecc8f12017d5eefb8f7eeba9b53beaca1ee4e89e8f0de73aa1c6e6a1530fe5c07ab4e5577e01e05b7550dc6c9a6ddba040fddb2a61e6da86b9b4d8f0e129d8d3f1ef
  | 8, 0 => 0xea902df2da86b9b4c730a122c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f0814974979bd8fd54a8762f72036599be9b2564c93565051d66b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff55ff550000d5d5ffff0000c0c0d5d500aa00aaff00ff00eaea5555c0c0c0c0
  | 0, 1 => 0xc0c0d0d0ffff2a2a3f3f3f3f3f3f2a2affffaaaaffd5ff00c0c08080aaaa5555
  | 0, 2 => 0xff00ff55ea40ea40d5d5d5d5ffffff55ff55aa00959595950000ffffffffea40
  | 0, 3 => 0xffff555555555555ffd5ff55c0c03f3f00ff00ffffc0ff00aaaaaaaaea00ea00
  | 0, 4 => 0xff55ea4095950000ffd5aa00aa00aa00ff15ff15002a00aaaaaa0000ff00aa00
  | 0, 5 => 0xffffc0c0c0c0c000c0c00000f0f0f0f0ccccddddaaaaaaa0ffffc040ff55ff00
  | 0, 6 => 0xaaaaafafff15ff55eaeaaaaaffffa0a0aaaaaa0000ff00eac0c05555cccc3333
  | 0, 7 => 0xaaaa888800ea00aa55555500ccccccccd5d500003f3f7f7feaea000000005555
  | 0, 8 => 0xaa0000eaeaeaeac0c0c0d5404040404040ffff0000ddddffff002aff00ee00
  | 0, 9 => 0xaa80aa80d5d5c0c0ee00ee00f0f00000ffd5000000ff00aafff50000ffeaffaa
  | 0, 10 => 0xf5f5000080808080ffffaa00aa80aa00fa00fa00ffc0aa0015155555ffaaff00
  | 0, 11 => 0xaaaaaaaaaaa855550000fa50fa50ffff2222aaaaa0a0d5d55555ff55ff50
  | 0, 12 => 0xffffff00ffeaaaaaffc0ffc099999999ff11ff55f0f0a0a0c0c0d1d1ff05ff05
  | 0, 13 => 0xffaa0000aaaaaa80aa00ee00ffff404000fa00faffaaffaaff00ea00ffffaa80
  | 0, 14 => 0x55445544aa00ea00ff00ff15a5a5a5a5ff11ff11153f55ff2a2a2a2afe00fe00
  | 0, 15 => 0xbfbf00003f3f15151515ffc00000ff50ff50bfbfaaaaffffeaeaff555555
  | 1, 0 => 0xffeaff000f0f0f0fdddd5555ff01ff01bb00aa00af05af05aaaaa8a800ff00ee
  | 1, 1 => 0xea00eaeac0aa0000aa00ffbf00aa00f1f1f1f1ffd55555eaeac0c0555555ff
  | 1, 2 => 0xffff000aff55000055555550aaaa3f3faa00af00ffffaaa0c0c0c4c4ffc0ff40
  | 1, 3 => 0xaaaaaabbf0f00f0fc0c0c3c33f3f2e2eaaaa8080bf15bf155555555f55554040
  | 1, 4 => 0xff05ff00c0c0c080ff00ff05555550502a2affff003f00fffdfd0000ff00fe00
  | 1, 5 => 0xc0eac0ea008000805555557fffffd5d5c040c04000af00afffff00aaff40ff40
  | 1, 6 => 0xfe00fe55557f7fee00aa00ea00aa00c0eac0c0ffff0a0aeeeeaaaaaaa0aaa0
  | 1, 7 => 0xc1c1c1c100155555eaeaea00aaaaaabf003f003fffff808000fa00aa55555f5f
  | 1, 8 => 0xc0c8c0c0ffea000055405540ff80ff80cccccfcfc0ea00aad555d5552222ffff
  | 1, 9 => 0xaaaabfbfeaeaeac0ff800000c0c3c0c3c080c080aa00ff55d5d5d555ffd5ffd5
  | 1, 10 => 0x55555540ff15ff00c0c0404000bf00bf000000ff005500ffff55ff40eaeaeaaa
  | 1, 11 => 0xe0e0e0e0ffffffccffcc0000557f55ff3f3f3f2affc0aa80aa00bf003f3f0000
  | 1, 12 => 0xf050f05033333333fafaaaaafffffcfcfafafafacccc0000f5f5555532323030
  | 1, 13 => 0xff00fa0050505050f3f3f3f388888888cccc8888ccccc8c8cccceeeefff5fff5
  | 1, 14 => 0xffffeeeec8c8c8c8f0f0c0c0f0f0f0f3f0faf0faffff0022ccccccddcfcfcfcf
  | 1, 15 => 0x32323232ffeeffee0000eaeaf3f3f2f2aa88aa00000f00003333222200000055
  | 2, 0 => 0xcccc00000a0affffccccfffff0f0ffffaa88fafafa0033337777f3f3f0f0
  | 2, 1 => 0xa0a0a0a0f0e0f0e0dddddddd44444444f0f1f0f1cecececefffffafaf0f0f3f3
  | 2, 2 => 0x33323332ccc0ccc0ffffffaaaaaaaa88eeeeeeeec8c8c0c00e0e0e0efcfcfcfc
  | 2, 3 => 0x3030303000000f0f00000505f0f0f5f5cccccdcd1111111155557777ffffffc0
  | 2, 4 => 0xf0f0e0e333330300a0a0a0a55554444cececcccf0f0f7f7ffeac0c0cfcfcfcc
  | 2, 5 => 0x2a2a0000cfcf8a8aeeeecccc333300000000ffc000008080c5c5c5c5ff880000
  | 2, 6 => 0xf0f0a0aff33ff000a0afffffffaf0f0f5f5f5f505050505cfcecfcefff0fff0
  | 2, 7 => 0xc0c0eaeaccc4ccc4000000aaffff4444aaa8aaa8ffeaffc00000f5f5dddd0000
  | 2, 8 => 0xaabbaabb000f00ff0c0c0c0cfffcfffceeee0000fffafffaf2f2f2f2fefefefe
  | 2, 9 => 0x1515c4c4c0c0f0f2f0f20f0f5f5f0000f0f022222222ff2aff2afff00000
  | 2, 10 => 0xc4c4c4c4ffeaffeacdcdcdcd55555577cccfcccf0000a0a0eeeeeecc0000c0c0
  | 2, 11 => 0xee44ee44c0c0f3f30055005500003333ffff8888fff0ccc00000ffaafffaaaaa
  | 2, 12 => 0x550000c0c0cfcf555555442222000000000033fefefcfcccccc0c0fafa0000
  | 2, 13 => 0xccccccc00000eeeec0c0c8c800ee00eec0f3c0f3ffaacc88cfcfcccc33303330
  | 2, 14 => 0xf0c0f0c0ff00ff11ff00ffcc000f000faa800000eee0eee0aaa00000f3f2f3f2
  | 2, 15 => 0xfffaffaacc44cc44ff88ff88cccccc00f0f0f000cdcdcfcfeae0eae0ffeeffcc
  | 3, 0 => 0x50005ff00ffaa0f0f0000f1f1f5f500007777fefeccccf0faf0f031313131
  | 3, 1 => 0xd0d0d0dffddffddffccffcc3f0c3f0c3f3f3f00cceeccee008800880000fff0
  | 3, 2 => 0x11110000ffee000033223322ffa0ffa0f0a0f0a0f0f5f0f50f0f0f00f0f3f0f3
  | 3, 3 => 0xeeeee0e0fffffff0c0d5c0d5f0d0f0d0ff00ff3fffffff80fffff5f5f0f0e0e0
  | 3, 4 => 0xeeeeee00ff00ff0f3f3f3030ffff1515ffffffee00007f7ff0f0505000770077
  | 3, 5 => 0x33003305050f0f3f2a3f2aff3fff0000002a2ac0c0c0ff0f0c0f0cfff0aaa0
  | 3, 6 => 0xfffcccccf0f0d0d0eaeac8c8bbbbaaaaffeeff00aaaaeeee55775577fffffffc
  | 3, 7 => 0xaabfaabf01010101eeeeececffff000f000a000a00030003ffff1111c0e0c0e0
  | 3, 8 => 0xfdfdfdfdaaaaeaeafff0ff00ffaac080002a002acccccc880f0f0f0af0f0f0ff
  | 3, 9 => 0x7f007f0c0c0f0f00150015faf8faf8cfcfcece11115555ddddcccc33333330
  | 3, 10 => 0xffaaff8815153f3ffff0c0c0afafaaaaffffff88ff22ff22557f557ffafac0c0
  | 3, 11 => 0xfefe00003a3a3a3a0000003ffffffefefffefffee2e2e2e2003f0000d0d0d0d0
  | 3, 12 => 0xffff0055ffffffeaaaaaaaff00000303ffaaff80ffff003fcccccecefffc0000
  | 3, 13 => 0xffeeffaacc88cc88ffccff00003300ffffaaf0a0cccc444415150000ff00ffc0
  | 3, 14 => 0xfac8fac8f0f0fafaffffddddaaafaaaff0f0f0c000110011ccccccffffffffa0
  | 3, 15 => 0xaa88aa88ffff0505ff0aff0afafaf0f0ffccaa880000ffcc00008888eeeceeec
  | 4, 0 => 0xff00ff33fffffffa0a0a000033333300555f555ffafac8c8ffaaffa0ffff0033
  | 4, 1 => 0xff0fff000000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1416054c1404c0030380d00cc0503003301413024c0204811300808034c1001c0030080f020c0e01c0d301407030c0b02800300809020c070000630140400cc02004003
  | 3, 0, 1 => 0x1423048c0501c04302c00088c1701021308000020c0e01c00307c13000c020701e302c1d000c000201b30701906cc050481b306804064c0506012301c04044c17000083
  | 3, 0, 2 => 0x509c00309400064c0002024300812098c250001e307019090c020100830380000cc05090123
  | 4, 0, 0 => 0xd0020003340141903403401400064324008000c41940b0300642440bc020b81e4014070542d40082c0ac084014020a80d40141703c1940a4020001e4014280640d402c0508c00401420010194014230001e401402010194
  | 4, 0, 1 => 0x80007842407c0501c00410402000194014400003f4014000643e401423000194014170640d4014070003d40802c0f008407c020ec004014020783a402c200e400400804084384014000dc244014360d400401416000194
  | 4, 0, 2 => 0x1407054444014190344a4124020001e402c000b40340380006424402c4806800402c0203c21405c0007811402c0700021402c0000c4740084602411402c0000c11401402114194008150ec444008000784340001e00c114
  | 4, 0, 3 => 0x2c53000214008000644240bc070b41e402c5200019401400090514014500004f402c0908424407c021380040144d0780d401440024194008000a81140084c010194014200643a412c070001e40ec000781b400021090384
  | 4, 0, 4 => 0x145c0001e416c0006424405c00064114014530005a40141d1640040901e03411402c200840d4014580001e401c570001e401439090564154000645440080006443402c020840d402c020840c4014180780d40001900c114
  | 4, 0, 5 => 0x140f0641b4014200241e40bc070b4194008590ec004008570780d401402184194014600001e4008190840c40141e0341b4014070005f4014020005e412c070001940ec000641b407c001741b41240200019401435000034
  | 4, 0, 6 => 0x1a0020002140142311856400800078064134000781140145c00019419c66194004014071640040142c134644014200003f40642403411401463000194014131883c4014000cc4f4000191281140145800019401c57000194
  | 4, 0, 7 => 0x14730640d40140006472401407034714014071180d4014700001e4008570640d40146000019402c6f0080d4014190301b4014020006e4000191b41141b0000781b4014190346b40386a0080040600007811401469024194
  | 4, 0, 8 => 0x14021e8714014040642440080006406413400064114014730b0644038190341b41e4020e456402c650b81940142c1901b4014071e000401407000774000191d8114014750001940143c09074419c0b01c00400815110114
  | 4, 0, 9 => 0x140006480407c05000034008000787f4014350600040140205409402c39000244014020b86e40b4190907e40bc1f01c004014020247d402c1a1a800419c7c0640d41b0000641b4008090843840147b0001e401c00044384
  | 4, 0, 10 => 0x14350001b40140020c19402c000645440144606009401466008094014070004f40140020819402c000840341cc000641140140020424401c4600011419c020640c4000191ac11406800064384014650b81e40b03c020244
  | 4, 0, 11 => 0x14400640d4014002301940140222c644014460241b4008561f41140148a00800401489090564014190903a402c0200088402c870080040083c0208640141d0001e41e4020242140140721400402c1700021401484000194
  | 4, 0, 12 => 0x14900001e4014190348f402c0501c00402c8e0001940140203c1e40145a0900d4014070001e40bc2d0640340141d000194014000788d402c020ec0040140000c5f4014001501e402c210900d402c000844a40146a008044
  | 4, 0, 13 => 0x1402064124014000648d400800064944014020780d4014020780c400839000384014000fc24401400064544014530001e40083b0001940283b0001e4014090901e401400064934248020002140089107811411818158114
  | 4, 0, 14 => 0x891064114014020009940142003c19407c020009840148e0001e41000006411425c0200019402c180002141185606c1140140700019401446058004050960001e40140d1c403401446034034014200780d401402000954
  | 4, 0, 15 => 0x1923c114014200640c40080f08438401402274194014020487d4014020640c40005a090114014020649c402c020000841b0020001e40149b0900d4014002681940283b000194014180005a4014690640d4038020780d4
  | 4, 1, 0 => 0x82103438401c1e03411400800064084008a10001e4038020640c402c07130004014070540040d000084244014a0000194014151101b4014020009f407c0725800405096000194014070007d42783c0641b4014200640d4
  | 4, 1, 1 => 0x1c19034114008a10001940009b090114008a6064114014a5000194014360001941a400064114014180009b401400090a4400819034a3402c00064a2415c000781b41180000c114080000781140bc2d0781b40140704c004
  | 4, 1, 2 => 0x1402054ab414c19034114014200d400401400078aa4014590001b4014280001e4014181587d402c020542d40140711856401400078a2415c000641b42a400064474014660080d42a000078114014a70001940082e0647e4
  | 4, 1, 3 => 0x2c8000641b402c400002140142011809401402298334014072c4004014561f41b4014170001e42a00006411401407000b0402c05000034014af064ae40ec000901e4014480005440143600051401402000ad42b00501c004
  | 4, 1, 4 => 0x1400064b94014240780d401400090b84014000784a4014230780d40ec0006424407c000905d401400064b7401400090b64014b50001e4014b40001e4014b30640340a4070001e4014020002a401428000194014020d4154
  | 4, 1, 5 => 0x1b0000901e401415000034014000644a4014230640d40142e064bb405c000843840142e0644f4014001f40340241906c114008040781140089e0f01e40a40700019402c020e40d40140f0642442e80200033401417000194
  | 4, 1, 6 => 0x38190900d40080406411402c02164004014180001e401402000bc402c022982141e4020b49b407c0501c0d402c69000214014350241b40083c1d01140bc02070194014190900c401400064224124070001e402c4c000034
  | 4, 1, 7 => 0x2c0501c09408c0006411402c0504c00401446158034014070241e4014130001e4014070003840146a0005440640d00c114014000786b412407000194014022f45641b000064244008040b419412c020001e4014b4000514
  | 4, 1, 8 => 0x1407118004008570001940146a0080c4014350003e40143500024419c7c0001e401402118124014690009b4014000646b40bc2d26c24400800078c04014022fc19407c0700011412c020001940bc690b419401402000be4
  | 4, 1, 9 => 0x1417010194038000641b4008000203841e40501c0040143906056414002000384014200009b407c0201019401402164004014b1000034014070241942c8020001e401407304004008190e81140141300019401407000714
  | 4, 1, 10 => 0x14c40003342c802000194050130b03c4014001441b40140711815402c090841b40083c0000840145302419402c50008094014021b80d40002106c38400800064c040089e30c194014c20001940386a0080d401446024244
  | 4, 1, 11 => 0x2c0202433402c02010214014400001e402c651400040000207019302c022f4004008000cc3840500b01c0040601903411400809078114008190340640780d06c11401c000445f405c2c0f00840000500812301407000c54
  | 4, 1, 12 => 0x1c3b0001e41541a000194014023240040000200008302c050008f4014c82ac1e4014c7064034080090641140080406421402cc6008004014000788f4008090641140640d06c114008001b811411824158114014652ac1e4
  | 4, 1, 13 => 0x14023301940bc2d0901e419c960001e40148c0640d4014040641b402c050240341c0000641140084632c11402c390600040140000c384014150904441ec00078114014200d409401400064ca402c6500033401407058004
  | 4, 1, 14 => 0x1ec00064114014070780d40b41906c7e4008d000011401c3b00019407c070005d401402024334014022981e40140033c24415c000901e401402338564014c82ac194014690001e419ccd0001940083b0780d402c020843a4
  | 4, 1, 15 => 0x14170241940083b0640d41e40500003407c021740d402c02000d24038020001e40141711800419c96000194014090640340b03c0201b402c020e456402c0501c0d4014001c4034014200001e4014d10001e402c390001b4
  | 4, 2, 0 => 0x14190e81b419c02010194014a80001e4014d100019401c150ec004014070640d41b0070001e40145900024400800078a340140a0001e401402054d540140026c24401400078d441942e0641141f000064d3415c00064244
  | 4, 2, 1 => 0x140a00019402c070001140800008438402c210341b42e800084244008620f0084014241587d401c0007811402c1a0001e401400090984014231587d402c500080d403802000194014090644a4000030445f4014460004a4
  | 4, 2, 2 => 0x1c0006411402c1a0001940bc023541e403802064d8401402000d740081e034114014461588f4014070540d402c2002421402c070002d402c02024214014070347d41b007000194014d600019407c9600800400800064a34
  | 4, 2, 3 => 0x14691185641bc0200038401407054ab419cda0001940081903011407c130b03c401400064d9402419090114014070d40040081c0647e401402054514014180241940140232c7d402c020cc0d401466008004014090781b4
  | 4, 2, 4 => 0x14160001e401400064dc40141e034034014070003340082d0787e40142011856402c1f01c004014280780d401c1500011401402064db402c6f008094014350242440141a0001e4014020101e4080190341140bc020b46e4
  | 4, 2, 5 => 0x2c05034034
  | 5, 0, 0 => 0x14e839c3c0794021883c08438500019090e604542f014020006e5014e50b03c00d4e400800064115008e30640d045405388000901e5014073842c0f1405064210900d5014020b0193814050081e0347d51b0020001907940b008df0f021500005008040650de37402000195
  | 5, 0, 1 => 0x14000901e3b940501ced078e6502c020002d079405000243b01e51e4050001909140b000190841b502c023ac212194050088b0f019500862064e60454050083b0001950142c3a81906d4050f019218035008150ec00065405000090642450bc050640d06d405008e9000195
  | 5, 0, 2 => 0x1420188090654050802c3c01950f00006403045405008f40f0195014f30001900d4600b03c0641153c8020b03c0654050082c3c41950142c0640d00d4f00642421811501402000190314053bce300019502c020b039001405008150780d50142c30c1906d4050081e034d85
  | 5, 0, 3 => 0x14070540006540500800064fa501402188193e54050802c3ac1e5014170f019219405008002ac1e501402000193e14000082d0647e41e4020e40006540501c2c078e65014200001903540b0083c0840d53dc05008000794050084e0001e5014600b0f60654f50f01906c115
  | 5, 0, 4 => 0x1402408000654050802c06501501500064e606d4050b0193fc1b502c0501c2c39940508c2c000195014fe0080007940230c1921811501402000193f540001419034034014023f0193e54050082c0646450000b0083900100500800064fb5014000645a06d40b00800084565
  | 5, 0, 5 => 0x14021e81903541f014070b0005014024203c079405140020001e5014020001e41d405008000650654142c3881e06d468014020001950140238c3c1d1504014020002a5000020b03c0211030082c0f0215014020001e1f9402000190781150d0050080007940537c3c0781b5
  | 5, 0, 6 => 0x140238c002c14050b03c064ca50082c4350c0454050090b0f01950150a0648606d467014000644f5014530b01e399467014020002a5014e839c3c06541f0082c174e65410050001900d509008000641150146a008000e1400064240445f50000508c00065005008190347d5
  | 5, 0, 7 => 0x144d0f01944540501ced064e650144d000190854050b03c00c385014020d4000794df0f0190901151b0050080007940b00910000215014000841e06d40b008000643350143c0780d06d4050b03f090e650140738c3c43d47b0b03c0781150090e0f01904540b08000064115
  | 5, 0, 8 => 0x2c200002d06540538c000901e5014020f11421940544c4d0640d502c051a8020254050083c0241e50143c064861294050b03c16824502c6a008e2001405000560781b50142c4481909140007c0501c00401402054190354050001e1741b501400064243b946701400064bb5
  | 5, 0, 9 => 0x45405008090654050082c06517501407130000794672582c0f01e5014000641b17d4050082c4582a50142c0f01923d51501402118005014070b01939940b0b03c3880353dc050080006540b014020d40050140213800065405180020001951c02c0f01904540506000064215
  | 5, 0, 10 => 0x1402000194754050091c064e65014020b11b0654570b03c0901e5000190905604542f0001906c11501402000191f9405000190911a54140501c0007943c06424034115014fe008000654050082c0ac1e50140244c000fd4050b03c0911953dc0508000065518014020b8195
  | 5, 0, 11 => 0x7c070b03c17540205400078115015100001e06d40548402000195014eb0648606d405009080f019501402024190e140500920064865014200001921940e014020640d50142c0651f00d40238800064385014020001e47940500819034d3501402118000e14670bc020640d5
  | 5, 0, 12 => 0x2c050084602543c0901e218115014020001e4954050080007924501402118000fd40b0803c0848650bc020b41926d4051a80200071502c500082c39942c3d81906c1150140248c192194053bc620f0195014024883c06540501d0d0001e5014460601903540b07c020001e5
  | 5, 0, 13 => 0x1528008000654051803c0001950142c1183c00d405008df4341e5014c8008000794050a0000641e50147b008000794050083c065275014200b03c07940501cf50f01e501402000330794050082c079265014020f0001b947b0b03c064115014000649b06d4051a802024195
  | 5, 0, 14 => 0x1400064244b15100001909011500800064114ad40538c00064245414050081e03540b0140200033500800064114a9505014000fc245014024a40006540002c020840d4015130640d06d504014190900d502c2c084e606d4b20090a0648650000006403045005000191741b5
  | 5, 0, 15 => 0x14020b02b06540b0082c0f0d250143c43d3206d4023b41e398115014000641e00d4050093106486501407130000654054c0e70f01e5014020640d4bd4050084606471501489000190914050082c4b8195014200f0090654790146a008005014623ac190914054b4000641b5
  | 5, 1, 0 => 0x82c078e60455040089e0f01950f0000781b0454050802c0ac1950153400800065405008000651e502c050001900d4024cc570f0ee515c2c0f0190914050640d1c41b5014460640d06d4050090d0780d54140501c000654054cc3c3b81b5008570f01e219402000191f4115
  | 5, 1, 1 => 0x140200019491513134000641150082c0f01e4e54024e03c0788650080032c1904540501d0d00019502c1f00800065467008000785d500815000190454050b03c26c24501402000194dd4054d8020001951343c000190454053d43c0fc2450082c0f01e4d54053a0070001e5
  | 5, 1, 2 => 0x14020542d07940b01417000195014073d43c065405009400001e5014024fc000654051883c0901e5014070b13e079405008000653d5000051341903513c014020001e50146a0084632d40b0083c08537501402000194ed4180f000064115000050780d06d0054e802000195
  | 5, 1, 3 => 0x1544008000794790140202419501402000190a95050145300019502c020b033399400014180640d41a8020001117d4050b143134ec5008000b819045405374020640d50140237d0d065400014020241e4014c80080006540550802000b05014020b01e3e540500941078e65
  | 5, 1, 4 => 0x190900d0450020001e0454b5008000654a04540b0082c458215015490080006542f014070001e5410050001e06d4050f0192186b50b03c00c1117d4051c1130001950bd48008000654020b02b0843850140200147065405008000654650f0195141b04540500835000515
  | 5, 1, 5 => 0x1c2c0f01e04550401418000195014020001953d4051cc3c064865014020b14e0794050090d0640d5008570f019219405008000783d5014025343c0654460600006411516c020b03c0794050083c0794c501402064b003540b1bc020f0865000050d4b400100b0082c0851f5
  | 5, 1, 6 => 0x802c0f0210e14050095507886500005118241590050082c0f15452c82c0f0190914050082c54c1e5014190901e0354ba00800064115014e801c00065402000190455250142c44cec00d4050082c544ec5014600b0000654b20083c078865014070b0f607940500019091505
  | 5, 1, 7 => 0x142c554190914053bc2c3ac1950082c0f0194e54024e03c06486544c000641b0455040001909011502c05000191294050b04d0f03f507c960082c0f140501c2c55c1e5014025550f4c9405008ed064f9502c070b03c04541f014020001e50155600819035467008000645d5
  | 5, 1, 8 => 0x14020542d0654055680200019501453000194c940501c2c4f81950000518000065005000240780d502c050642403540200019045595000050640d06d105008000781150091c0f01e045400014020006e4008460001117d405560020001950802c064e60454050b0f00901e5
  | 5, 1, 9 => 0x2c050080057540001420024194014200b0193e54530b03c0781150090d0001e0454050a02c078e6502c020002107942c3881906d5c50142c0791f06d4050082c3a81e50082c3b11a045405008190353250bc050081e03555b00800064215014020b0193e54020640d0447e5
  | 5, 1, 10 => 0x15600001906d4050b15f0f01e53dc0250c000654023d43c078115014025780006540500815078445008460645604542f01407000195410050001906d405198650080050b04d0001904542c0f03f090115064e62181b045405009430640d5014530b0f60794460001906c115
  | 5, 1, 11 => 0x143c0653706d4050802c584195014070b0f6065400134000641140b0190911f0454070b03c064115000000781b0450050b01e398035414400b0e20654053bc2c0f01e502c020001917d405008001681e501402000190f550902c020002150144037c3c06545b0082c0f0195
  | 5, 1, 12 => 0x14070b15706541f0140200019502c050b0e600d40500955064865000051ec00079005008000844f502c05008001694050080006563524805008000654050082c54c195014024001e39940500962000195410071303c0794050090a065115014020b01e3fd5181f002000195
  | 5, 1, 13 => 0x142c4b4243b14020ec3c0001e5000051c00006515b014000641b50bc0514c0006540501c3c0794550144d000190794050082c598195194020640d0454024703c064115014620241909140b0140700800542405008001694050082c0f1655014020001959140006000064114
  | 5, 1, 14 => 0x1402000191514050802c3a81950146a01c000794050082c0796850146038c000654e4014000641b50090d000190454054c0070001e50142c064244054050a02c064e650142c4281909140b0144d000195014180001907940b014000781b500800064b004540500800065675
  | 5, 1, 15 => 0x800064115b9556008000641150142c57c3c06540501c3c0001e50082c5b4190454050b03c0796c5014025ac000654000642407811501402054191114055a802000195014000901e21940b08000064215015690642421940b014180001951bc020b03c0e14053b419398035
  | 5, 2, 0 => 0x14025c03c06542f00800078115014480083500142f14002000195000193b01b04550401c4c0f019541402420e206545b0082c064f9502c0501c3c0014051f0020640d50140744c0007940b000190901150082c5bc1904540500846158115014020001e17d405008000645a5
  | 5, 2, 1 => 0x5d4020001904540506424034d85015300081e035405008eb07886502c000b4190914050081903574501402000194655040096000019501402000195cd40b07c070b03c5015600f02443d4050097200019501402000195c542f0082d0641e5014020640d571402000194c8115
  | 5, 2, 2 => 0x50d40006d0055d82c0f01950140203c190e14050080033c19501407078e62194020ec3c000195014070b03c0cd41f0083c0005d501407118000794020b0f607811507c050081500142f000190841b500857000190794051a8020780d5014203c01921940501c3c065455
  | 5, 2, 3 => 0x146a01c0006540500979000195424050001906d405008590001e50157800800065405008390640d502c051a8020354054c0070001950082c55c1e045405009290653250143c0003f0914050082b03c195014075dc3c0794050080026c1e53dc050001909140514c3c0001e5
  | 5, 2, 4 => 0x97c0001904540500024078115015080f01909140b0f021090865014000642441d40b0097b000195014070f0000654050092d0001e50142c0f0195b1515014020640d501400064241f94050082c5e81950d005000190914051003c06486502c050080026d405009130780d5
  | 5, 2, 5 => 0x157f0080006540501c02054005014020b11439946702c020001e5014020640d0e14050081e034715014021181e03540218800064115014075f800079467014650640d519d5b0080006540513000064035014025ec3c0a957d008000641150b113090ec04540501d13000195
  | 5, 2, 6 => 0x2c500083c0014056043c064035014020643f0354050f0090642450146a0081903542f00800064335014020b01e60140b0140203471502c05008460354000083b0001e402c6f008000654050002d0901e50143500019091405080df0f0195014600b15506540500800078985
  | 5, 2, 7 => 0x82c55c190454050083c0640c5014075dc3c0654053bc2c584195014020001926d40505d1c0f0195014150001e06d405080eb06486501418000191f54050b04d078e65014020001960d40b008ed084e6501407064e621940500982000195014020001e1dd40501c46000195
  | 5, 2, 8 => 0x142c0ac190914025043c064115015860080006540b0f0000841b50142c0f0370914053d43c064035014730b1133b1405000196141b50145344c00065405009840f019502c020b1433b1405008590001950140008424159405008570001e50d0020b03c0cd4050082c5bc2a5
  | 5, 2, 9 => 0x8000657404540501c2c0f03d5414050095e0654050097b0001e5014000642447940501c00078ee501407000ec079402000190455c5014024b4000654020001904588501420000191594050080006587500800078110e1400014070001e4014200f0190354020f01e514115
  | 5, 2, 10 => 0xbc1f008000794051002c0f03f50142c0003f09140500019091255014075f80006545b0082c0652c5014530b00007946a00800078115014070543c00140514c46000195014072580007940b00960000195014020f01e219530008000781150000b0140700100508c2c0f0195
  | 5, 2, 11 => 0x1f008001750051bc020001e50158e008000794050080006498502c6a00800045405000191f41b50142c0642449942c0f01e00c1150083c0001e04541f014070b03c5014ef0b0ea065405634020658c5014020640d62d4053b41e3981b5014200f01e2194050b18a065895
  | 5, 2, 12 => 0x4540200019045405000193601b50142044000065400014020780d402c2c0f003045400014000fc24401402000191dd40001400064544009130001e045405008193998f50000514c000790050082c06580501402064561f54052c4b5000195000020ec00065118014020006e5
  | 5, 2, 13 => 0x142c584240794026403c064115014000901e111402420e20655c50001906c115414170b03c0781150140215c0006540b01c2c0f0215014730b01e399479014020640d502c6a008000b540b0b03c00c475014024b81921940b130000641b52e80200019085405054000641b5
  | 5, 2, 14 => 0x41005008000794050b04d3b11a501407000193b940501c00064ec50081e39886045405008000659150b03c084240e140200019044385008460001e045467194000641150000501c000650490082c0f01e5038020640d1c54050091c0001950082c3881e57140b0083c000335
  | 5, 2, 15 => 0x8000643f04540501c96000195014e30f10f1ad4050080013c1e507c0500024079405009600001e51883c0641b04542f0140006403502c021180004540264c000641150082c0f02a045405008f50f114501402648000654025dc3c078115014280080007940b0091c0f0215
  | 5, 3, 0 => 0x142c064e61ad405638020001950000b140020010050b0f606403500005024190910050b019090f95014022140007940550419090e65015400001909142c0f01900c11502c530b03c08540500800078bb50bc1f00800065405000195281b502c02024190454020002d064385
  | 5, 3, 1 => 0x146a00835001405130000781b5000050081903100b0144000019501402000196554ba014000641b50141a000191514200f000064115014580b03c07940715c2c0f01e500913000190454001b0020001e4008190341117d40001453000194015940080007940511818064565
  | 5, 3, 2 => 0x83c084860e14b201402000195014280f0000794070f01e21811501402000192895050144d000195014e314c00079400014200640d401400064241114f701402024195000190901152d4170b03c06411502c050083502540002c000841b402c05008910654051cc2c064e65
  | 5, 3, 3 => 0x150d0001e06d4050082c0f05e566405008000794050a0020001950b0f00641b04541f0b03c1741b5009980f0190454b20f0190908650083c064864d54050088b44cec5014020001965d402000191c41153dc020b0eb0854021180006411501596008000654e4014020001e5
  | 5, 3, 4 => 0x4100508000065400038020640d4410021303c0a941f014000642450159b008000654053c0240788650500501c000794051cc2c3b11a5000050082c1910020f019219395000190341b04559a01402000195014070b03c17d4000148e0001940000501c1500111501402000335
  | 5, 3, 5 => 0x1e4020001904546700800064d8501402064f921940500800065a05014f50f01e06d400008000781140140267c000654050001906d4b50080002419045405118191581b567805008190354050f00007803501402674000654050099c0f01e519c05008a60654051802c0f01e5
  | 5, 3, 6 => 0x2a4050001900d4050095e0655c50b03c0644a0454051602c0f019501c570b03c06540b0001908424501402000d5079405008460845650090d4e0000794050b0ea0642454104c0f01900d40b0143c0000350bc05064240354050088500019500800078ee045402000ec078115
  | 5, 3, 7 => 0x2c050080007940538c5300019569005008000654054703c0641b53d43c06424045405194020006e50000b008000cd0050082c1911a501530008000a942f008000841e568c05008000654050802c0f03f50140200019689405009a10001e5014630b03c0654051002c44cec5
  | 5, 3, 8 => 0x14024383c07940b014200001e5014020f0000a941f00800064385014020b1a73b140501c620f01e5015a600800065405000191682450082c0ace206540b00862000215014280f0000654070f019218115015431340006540537c3c0656c5014170080006550401402065a55
  | 5, 3, 9 => 0x1417000190e14050082c0f06e50500501c000655050b0e20901e50b03c0646d04540b014071883c5014b10001906d405008fc064e65014190341b045405434000641b5014df0f0240795990140200019501402224190354050b019090ff50bc020001917d4050802c0651f5
  | 5, 3, 10 => 0x15130001900d402000193b8115014025440006546702c070b03c50002f0b41906d0050082c4a419501465140000654051c02c0f01e519cba0080006540500800084b050083c065a9045405008bd0001950143c0001900d4051802c0f0195015a80080006545b0b0193981b5
  | 5, 3, 11 => 0x14000653206d405000241581e5014170f00006542f014000781b5014000901e17540501c2c0f07750140200019079405000210901e5000192181b0454050f0240780d50140230c1921940b0146900019514c3c0648604540243538000195014026a80006540008000064114
  | 5, 3, 12 => 0xbc050600006540500800065ae5014193988600d40501c2c3c01e5014ef0f0192194051180006403502c0500800065405080000641e501402000196b5400014280001e4015ac0080006540500800065ab50001906c1141d40b01402298195014070641e03540501c780b03c5
  | 5, 3, 13 => 0x50001e00d00b008000b8195014c60080006542f0001909011501402000196c542c0603c0641150142c55c1e06d4051ec2c0f01e56c005008000654070b03c044385014020001e6154050096b065af5014071883c06559e00800064115014000642417d40501c000780d5
  | 5, 3, 14 => 0x2c50008620f14050f0000644a5014530b15506541f0146a0080050000b0140000d00b00800064d35014026d400065405440000901e5014eb0642421951502c020002150140264000065405008006d0195015b300800065405008000dc195008006c81904540215c2c55c1e5
  | 5, 3, 15 => 0x143c6e01900d402188eb0641150142c0f01920141f0142c0f00350140006424175405188000641b5015b70080006540519400064335000050001928900b00800084385014531883c065405009b60f01e5014020001e1f54050083c001145014000649b09150400819034115
  | 5, 4, 0 => 0x1402000333b140501c2c3c01950152d000190914670081903411502c02130000794052a0000641e502c6a00800085405008150001e5014020001e36140b1883c0841b5000050a00006502c0f0191ac11502c05008001f5504014ef00019502d300080008540544c190900d5
  | 5, 4, 1 => 0x1402000196e94050083c5ac19502c05008150014050802c44cec502c2c0f02100d405508020640d56e405008000654050f02443d32501439060000654050b03c2042450140238d290654050603c0001e5008000781154140501c000640d501402000cb079400014020002a4
  | 5, 4, 2 => 0x15410f01906d4670140211856502c200f00008541f01402118005008570b1570654000140006403402c0244c00085405008000b81e501407000ab0794050642403471501446064240354050001900d8950142c0f0820654050b1570641b5015330f0243b94050b05a090e65
  | 5, 4, 3 => 0xbc6f00800065405008460015d502c170b03c0854052102c0f0195014020001e34d4020001908438501c000641e0454050001906d5c519c2f008000794021883c078115014070001e2195bc0140200019501402000194ad405000193b003501402000196ed43c00024078115
  | 5, 4, 4 => 0x2c026603c085518014020640d5014020640d03140506800064a2502c02084e6219405009bd0001950140255c194c940b0084600021501402000191f54000141700019467805008000a9405008001e8195014460600007940550070000195000050901e03500b008000654b5
  | 5, 4, 5 => 0x2c020000908540500839064565015130001e06d504014000901e5008570f0000794050081500019501402000196f940b3740200019502c021883c0cd4050e4000641b52e8050080007940b01446060005014020001914540b0082c0f0885310020001904540b00809064215
  | 5, 4, 6 => 0x9380f00007942f0096000019501407000ab06540544c1800019507c0501c3c2194000084615811419c0506800065405009c0000195015560080013d4020641e034115014070084600140b0804c0001951e40b00800085400014b5000194000052d000065005008006fc195
  | 5, 4, 7 => 0x82c70819045405078e62181b501407000192194050001906c385014460001e06d4020001e03411502c020640d0454050091c3ac1950140200019349405194070001e50082c0ec3c0794020b0f00781150082c5541904540b0b03c0844a5014020f0197054051a8020005f5
  | 5, 4, 8 => 0x2c6a1bc0200140500800065c3501402054191f540b014460001b5080620f01904540519802000195424021303c169400014190900d40bc6a0082d0654050b03c0788d5015981343c06540e014020001950140211856079513000190901150142c0f00317d400014000644a4
  | 5, 4, 9 => 0x4546f00800065446000190901153dc050081903540b7140200019502c6f0083c001405710020001950b0e206424571542008000641150142c0901e47d4050f0000646b502c050084615940501c2c0f01e5424053bc0006540b014090641b5014530b0eb06540501c00078115
  | 5, 4, 10 => 0x80071819045405194020780d5014021180017d40544c000641b541005000190914054003c0641b5000050600007900501c460f0005014070002d079405320070001e502c0501c2c0f140215c3c00019506424398860454ac014020001e5014dd0080007947900800064215
  | 5, 4, 11 => 0x86202419045405008002c01e5009380f00006543c0648600c115000000901e045005008000652f500005008151110023a4000641150000b08000085005008190347e502c02000213b14055800006424501400064032b940500800065595000022783c06507901418000195
  | 5, 4, 12 => 0x2f0082d079005558020001e519c053100006540b014620f00350146a0080d1c54051a8021180d5014af0001900d405068000641e54600200019045405008b10001e5014000647106d4050081e034115014530b03c0794050090d0001e5014500081903540519407000195
  | 5, 4, 13 => 0x19c7c0f00006540b014000901e5014020b16f07940200019044fd519c2f0082e06540501c2c0f0195014000241906d4790bc020b4195050960b03c0794050091c0ac1950140700019045405634025ac195014021180026d4020b019404115014190840d06d40b01402010195
  | 5, 4, 14 => 0x140271c000794ac014020001953c0192181b04540500800079325014020b1c20cd4400b03c064115015c500800079405008620f0335134df0f0190454050001e3b81b53900500019091405000ec0781b51e4050001906d40b015560080050000215c000790020001e218115
  | 5, 4, 15 => 0x140243400065400064243b01150142c000191ad46702c02118005014070001e1114051883c064035014530001904540500800065ca50140255400065405009c90001e516c0200019529467008000643851e4050080026d4050082c065c85014070002d06540532007000195
  | 5, 5, 0 => 0x14171883c065405008000656e50001906c1117d400014000646b4014020100006542f000190842450140206433035405008461587d5014023380006540b1f00200019519c0b008090654051200200019502c020b03c02140500819034115014020b1cb06540b008623ac215
  | 5, 5, 1 => 0x142c4481906d42f014020001e50140218800079405000193b81b500800064111f9400014071180040d02c0f021091434008000641150000215c000650050082c0f09f50000b1bc0200101f01c960b03c5050960b03c06546500800078115000050d40009101f014070001e5
  | 5, 5, 2 => 0x142c3c01900d4020b03c064085014027240006546a008460001150140200019735405009cc000195008a10b03c0794000140216400402c020e4000654024203c064115015490081903540b01c2c1303c50140271c0006540501c2c0543c501402000194c94e314c3c43c115
  | 5, 5, 3 => 0x15d2008000654020f0090641150147c0080007941f014020780d515c2c0f01e06d4000645606c115014020001974540501c0006444501402740000654200b03c0781150f0190341b04540500800065cf5014000640d00d40500819399ce514c2c064e604540501c130b03c5
  | 5, 5, 4 => 0x14020001e5d14050b03c090a4507c0501c000654050083c75125501556008cb06542f0146900019519c79008000654055005300019574c05008000655041303c16824519c0b194000654051883c0644a501402000192054051cc000651a5014025043c07940b014020643a5
  | 5, 5, 5 => 0x440000641b04550537402000195014020e40007940500800065d65410050640d06d4002c80200019402c3c0002109140538c000646b5014070001957542f0140026c24500005008561f500575402000195014400f000065405054000901e50f01e2181b04540019c7c000194
  | 5, 5, 6 => 0x140222419159402000190cc1150082c065260454024fc0006411519c05008001b940501c020780d5454050080007940575c0200019502c201883c085405224000641b5014021180013d405188eb0641b50082c0c01957142f0142000019502c020b1c208540508062000195
  | 5, 5, 7 => 0x140264c000794020001e110115014000648600d405008190355d5014280b03c07940500800065885014020001e0e1467014650001e50143c0001923d405000190907d50bc020001934d4670140202419507c05008190354570b03c0641b501423000191f54a90b03c064475
  | 5, 5, 8 => 0x14070f01e035405118000648f502c02000210354050083c0001e502c021880908540b0082c3c021502c0500809079400064240455050140244dd807940b008190840d50142c0f01e2a940001446060564014620f01e06d40b13000064245014150001909140500019090d85
  | 5, 5, 9 => 0x14070b03c2c14620f019090115014070081903540b0082c08501501402768195294051183c000035000190341b04500500800065d95014200f00007940501c001581e50140244c0007940501c000785d545405008a6065405009000f01e507c020001e04540501c000841e5
  | 5, 5, 10 => 0x140211800079400014461581b42c82c0f01906d40b1002c0f0215014190780d06d54400800064115015560084615940501c2c2c43c5014a8008000794050001906d505014170b03c0794051002c00019500002024190450020b0193e411500941064e604540250000064115
  | 5, 5, 11 => 0x2c050084600140508000064385014000780d06d40b014190341b5014020b03c0a9402000191101150146a008a60654ba01400064245014690f000065400014400001940142c3c01e06d405008090641e50142c5541906d5040001906c11501402000190e140500800078715
  | 5, 5, 12 => 0x1e405008000794670140234000502c05080460014050001900c11501c020001e0454050f00026c245014020000907940b01402024195014020785d03540002c000842440142c2d43c07940576c020001950140744000079405008210780d502c6f008620f140b01402000715
  | 5, 5, 13 => 0x150d0002407940501c000645650b0f00642404541f0b03c0905d5014020640d17d40501c000645d5014480680006545b009410f019507c020001904540501c00064215014070f0190354050b03c064b7502c05080090655dc01402000195014352d0000654050001900c475
  | 5, 5, 14 => 0x1402000191b94050090800019502c0200021219400014000648f4014170b03c065405118190905650bc020640d04540508113000195008000655d0454050b03c064b9501402400194994050097e0001e5014691180006540006424034115014000b41900d4050b03c0784a5
  | 5, 5, 15 => 0x140744000065405008190840d5014020001977540508019398865014020649b0354051a8020007d50083c000210e14050804600019501c3c0001e04540500800078c554602f0082d06547901469000195014620241906d405008000658b5014074cc3c3b9405008460541e5
  | 5, 6, 0 => 0x1420000090654050092d0640d502c020f0090854050082c4481e50146a00815001479014020001950142c0650106d400014070780d40082c064ff0454f70144d00019501c020001904540b068020001950000500800079005008191740d519c051942e0654020001e0445f5
  | 5, 6, 1 => 0x14cd00800065402000190847e5124070b03c0794052c400064245014190900d0454000641e06c1150142c0f019129405434000642450149600800079405008e3065de51e4050800006540e00800064715014000788606d4170b03c084385000051180000d000014200001e4
  | 5, 6, 2 => 0x19c0501c000794050640d3601b50142c0603c07940500800064c5502c000b41906d400014690001946780500800079402000560781150140211815065405008193607150002f0b4190910020f01e03411519c0b0081903540b0001906c1150147b0001907940b19402000215
  | 5, 6, 3 => 0x1420000193b1405258020001950142c55c24079400014a80001e40bc020b4191f9400014070640d40140277c0006540500021090ec50141a00800079405198020f000501402118391594000140026c244014070001e00d4050082c48019501c3c0001904542f014000901e5
  | 5, 6, 4 => 0x146f008190354000380200019419c050081e0354020001926c1150b1133b01b04542f1f002000195014000781b045405008890001e5014020b1e106546a00819034115124070b03c065405008623ac1e5015e0008000654050001906c7e5009100001e04553000819034115
  | 5, 6, 5 => 0x14070001900d4050f0090641b519c0501c0006540518800064245014000b41e06d4050d4000641b500002000210e100001c000781140146a0084615940506000064115014130b03c0795e201402000195014070b03c0e158600800064115678050080006540b00800065505
  | 5, 6, 6 => 0x1402010190e14050081913c0d50142c55c1909140b014070001e5050050080007940500800065e4507c070b03c0454020640d1c4115000050080014500211819034115015e3008000654f70082c50cec50bc020e40006540002c0202421402c620f02109140b014130b03c5
  | 5, 6, 7 => 0xb0680006500504c2c0f0195014070b0460f14050686a0001950083b0001907941f008000785d5014020001e54140519400064d350146a008b10014670bc6500019519c0500819035405080623ac19519c020640d3614000081e0341140140222400065405310020001e5
  | 5, 6, 8 => 0x19c651f0000654020b03c020385014020003315940501c000641e5014020b1c20794500082c0f038519c02000191f940508c0200019502c050081e0354050e4000642451e405008461594050082c5541e500005198020010050083c01019500007000190450050b0194981b5
  | 5, 6, 9 => 0x7c050001e06d4050001915803501424078e62194050001909038501446000240795e60140200019501402001e506540000819034114014000642100d42c0f02106c38502c0501c0006541f01407008005050050080006540500846000b0519c020001e0454050001e1101b5
  | 5, 6, 10 => 0x15ac008190355e8008000641150142c20c1939942f008190840d5014020ec000794020543b0001e579c050080006540b01409064245000050241906d005008190780d5015400001906d4000141a0001e402c051180009146702c0200033507c020001917540500800064b65
  | 5, 6, 11 => 0x14da0080006540b014200640d5015100001900d402000192ec115014000644406d4050080006488501487008000654054003c06424546005008000794020001913c11502c050081903540b014020640c502c02118390014070b03c0445f5014020640d6b5405008620241e5
  | 5, 6, 12 => 0xb0080007811502c500080006541f014000641b501400064241c540508c4600019501402000197a54020b03c0cc3850500b01c2c0f140501c150001e5
  | 6, 0, 0 => 0x14070b03c0841e6000050088b0f019502c050082c0f03f6410021303c0651e60146a008460f0006000050f01921803500000014000901e4014023b419084e66014020f00007811619c0b01402000196000000141a000194014500083c00019602c050083c065376460050082c0001960140238c3c0850f60151337c3c0641b6
  | 6, 0, 1 => 0x2c050082c458196014fe009770f0196009400b03c0641160082c00019078116014020b019174e66014020b02b0643860011801402000195000050082c3ac1e50143c000190841b6014020b0190791f6014020b1130f01e6014020b1160641e6014070b03c0785d63dc05009980f0196014020b143064ec607c020b03c078116
  | 6, 0, 2 => 0x14020b03c065ec6015eb0082c0f019619c051942c0f019602c020b00006411600005000193981b50082c064e60455c6014020b12d064e66510020b03c064116014020b03c7a81e6014020f019514116000050082c428195014e30f00006424602c050082c0651f60142c0f0190914a60140238c2c5541960000501c2c078e65
  | 6, 0, 3 => 0x14020b03c7b81e6000053c0192181b50153000800064116015ed0082c0f01e60140222c3c0651a6014020b02b0f019600005134df0f01954102c0f01906c11600002000190781150142c0642439811602c0500862064e66000050080007886500005009690648650146a008ed0f0196014020b03c064386014020b0460f01e6
  | 6, 0, 4 => 0x1542008e300019619c0b0082c064e660000b00800064115014020b03c0643f6015db0082c0f0196014074402c0f01e6014020f0000651e60142c0f0194301b6015131343c0648667c0050082c0f019602c050082c1183c60142c1303c0901e601465009130001960146a00800064116014200b03c064386015ef0082c0f0196
  | 6, 0, 5 => 0x140244c0006411607c020b03c064116014070b03c064216014020b1f10f0196770050082c0f01960146a008000b41960142c0f01900c4763dc050082c00019602c200b03c3881960142c0f01900c11601c020b03c07811619c050082c44cec60000538800064245414050b03c0901e60082c0f01e3981160000b0b03c084245
  | 6, 0, 6 => 0x14020b0000647e6014020b03c5f81e6014fe0082c000196014020f019218d36000050b03c1682450142c4343c0901e6014020f0196152563dc0b0082c0f0216014020f000064336014650082c0001e6014650084600019602c05008000641e6014070b03c0645d60000500819034d850000b008000b41950000500019090ec5
  | 6, 0, 7 => 0x4c0020b019398116000053f80200019501402064e6218116410050082c078e66014021180006411600005194020001e54240b01402000196014024202c0f019602c020b03c084866000050802c3ac1950142c0f0190914b60000501c2c064e65014200b1130f0196000f7014020001950082c0f019574116014020b10d0790c6
  | 6, 0, 8 => 0x5009080f019500005140020001950000b0083c084865015130f0192181b6410050f0190908660142c064e65281b6014530b03c0642160000538c530f10f5001050b0e20641b51a8020b01939811600005008ed0f01e500005008000647e5014025dc3c06411600034014020001950000537c3c0641b5014020b153065746
  | 6, 0, 9 => 0x514c2c064e65014e30b0000642460140250cdf0f019607c050083c0001e63dc050b04d0f0196000051a80211800501c020b03c0641160146f0082c064e66000050082c0f01e5000020b1133b011519c050082c078e6600005008000781150082c0f01e0445f60082c0f0191681160158e01c2c0f01e6014074402c0f0196
  | 6, 0, 10 => 0x14fe6340200019600005000191581b5014020b1133b01e60142c0f01e2181b600005008000b41e50000500835000195014024343c078866014020b03c078a46000050802c0f01e500005000190841b5000050f0190341b5015444c002000196014020b01939995602c6a0082c1303c60082c44c193981161e4050082c0f0196
  | 6, 0, 11 => 0x378050082c5f0196014020b0000651e602c050082c44cec60147b0b03c0641e601402501130001960140238d600f10f6014020b10d0650c60000538c00064245014020b03c065f260142c2c43c0642460d0020b03c06421619c05008000b8196014020b03c064f960b03c0641e06c1160142c4343c064246014960082c0f01e6
  | 6, 0, 12 => 0x15300082c54c196014023842c0f01e619c05008ed064e660082c1303c064386678050082c0f01e6000050082c0ac1957d4050082c0f01e6014020b03c7d019637805009f30f0196410050f0000641b6014020b03c0791a6000050f01e2181b519c0500800064d360146a0082c5841964100501c2c0f01e602c2c0f01906c116
  | 6, 0, 13 => 0x14024cc3c0788660158e01c2c0f01960b03c0642404507600005440000641b5014070b03c078036014070083c0001e6014027dc2c0f01960142c0f019091326000020b01e398115009f60b03c06411619c0501c2c0f01e600005008000651e5014020f01e219326014dd0083c0648660b03c06424218116014025802c064e66
  | 6, 0, 14 => 0x14024343c064866014020b03c064a460000500800064335000050082c065265414020f000064116014020f0192c08660146a008000655d60003c0642421811507c050083c0001960142c0f021090ec6000050080006525501402000193b01160142c50c3c064246410021303c0645a63dc050b03c0641b6014020b1530f0196
  | 6, 0, 15 => 0xb03c0001906c1164100501c2c0f01960142c0f01e06c11602c020f0000642160142c0f01906d0760143c0642407886600105014020640d502c050082c078e66414050b0193981b60bc05008000649b6014020b03c0792c6014020f0000655d6009100b03c078116014200b03c064ec60d0050b03c0641b601402054000641e6
  | 6, 1, 0 => 0x14020f0000645a6014020f019219326000020b03c084385000070b03c078115014023842c0f0196618020b03c064116014020b1f80f01967d4050082c0f01960146a00800064e66014020b0f606421602c050f019090866000050082c5841e5000023b419398115014020b03c0651a600005008000784450142c1343c064116
  | 6, 1, 1 => 0x2c021883c0641160001f014020001e5014020b03c065fa6014024cc3c064866014023b419078e66014070b03c064036014070083c0001960146a008f0064866000020b0193981150003c0001906c1150bc050b03c0642460082c0f019045f9619c0501c2c0f019641105014020001960142c0f0193980360142c1883c064246
  | 6, 1, 2 => 0x1402024194000050082c064f950000500941064e65410050b0000641b642405008e30f10f60000500940000195014020b019078e660143c000190781b6014027f02c064e6619d0501402000196000051883c0642454100514c2c0f019602c05008ed064e660140244cdf0f01e600000014190341b4015fb0082c0f0196
  | 6, 1, 3 => 0x424050082c064e66634020b0193981163dc05008620f0196014020b0890f0196014020f0000841e602c050082c064e660142c0f01906d1e602c050f0000641b600005510020001957f8050082c0f019602c0501c2c0f01e6015300082c0656860156014c2c0f0196050050082c0f01e6015fd0082c0f0196014020b03c065e46
  | 6, 1, 4 => 0x414020b000064116016010082c0f0196391050140200019619c05008f50f019607c020b03c0785d60005b0082c0f01950142c0f0194941b60146a0082c2c43c6800050082c0f019602c050802c064e6600002000190454b50142c0f0190915c601542009930f0196014020f0197fc86600104014000641b5014020f0000785d6
  | 6, 1, 5 => 0x82c5ec3c064116000050082c54c195014e30f0192181b64146a0082c38819619c050082c5bc1960142c44c3c0656c6014020b1b4064e660000501c020001e5000b20083c064865014020f0000645f6014020b116064b06015400b04d0f01960146a008df0f0196014028082c0f01960143c06424219856000070b03c064115
  | 6, 1, 6 => 0x14020b03c066036008e30b0193981160142c06421090e6600005000190900d50142c44c3c0901e6414053d43c0641b6014070b03c0641e60010500800064115000050b0f00642450083c064864941160bc020f00006411619c340082c0f01960001f0140200019500005008f0078865014020f019085456410020b03c078116
  | 6, 1, 7 => 0x146a008000645660000b00800064215000050b01947c1b5014070b03c0001e602c0501c2c0f019607c0501c020b03c601402130000641e6678050082c584196050050082c0f01960146a008000642160146a0083c0640d60002f014020640d519c020b03c07811600005008000655d50153000800064216015480082c0f01e6
  | 6, 1, 8 => 0x2c050091c0f0196015300083c078866014020f01921a056000023d43c064115014020b03c06604607c050b03c0781b60142c0f019090386014020f0000645d6014020b03c794196014020f0192195c60142c0f019084036014020f0000649b641405008000641e6015420082c0f01e6000530b03c064115014020b0000645a6
  | 6, 1, 9 => 0x1906c11402c2c0f0e2064246014020b03c064b86014024b43c00019600005008000645a5014530b03c0641e601402434000641e64102f0140200019619c0b0082c0f03360146a0083c07886607c020b03c0645d60000501c3c0001e5014020b0193b11a60140244c3c0651160140244c000642164140b01402000196
  | 6, 1, 10 => 0x3dc051002c0f0196001050082c3881e502c0514c2c0f0196014023d43c0641e602c051a8020f0866014600b03c0653260143c0001909011600005008df0f01e519c050097c000196000050082c064ff52c8020b03c06525679c050082c0f01960000501c02000195014020f019219af60142c0f0190fc246015400b03c0641b6
  | 6, 1, 11 => 0x14020b1130f1ff6015100b03c064036014020b03c064886014025dc3c0642160b03c0641b0454b6454050083c06486602c05008f50f019619c0b0083c00019600005000190781b5014020642139886601402118000642160140244c3c078866818050082c0f0196014020b01e3994a60146a0091000019619c2f01402000196
  | 6, 1, 12 => 0x7c050b03c0641b600005000190908650142c1183c0642460142c44c4d064e663dc050082c3ac196000050082c06568500005008001581e5014020f01921838600005008000785d5650020b03c06411600005008000841e5000050083c0780d5014070b03c0001960000b014000641b519c050082c3d8196016070082c0f0196
  | 6, 1, 13 => 0x14020b0e90f0196410050083c0001e6390020b03c064116014e314c2c3d8196378dd0082c0f019600005008000645f5014020f0190fc86602c020b03c07811638c530b03c064116460051940200019602c500082c0f01960000501c3c000195000050b03c0656c502c020b03c065076014020b03c06608656c020b03c064116
  | 6, 1, 14 => 0x51a8020640d5014f30b03c06403619c050083c0001e600005009100001e5000054c0020640d5460050082c0f01960146a1bc02000196014ef38c2c0f01960142c0f024078ee60142c0f0243b01e601402000190341161a8020f00006411602c2c0f0190841b60002f00800064115014020b0f00641164c0020f000064116
  | 6, 1, 15 => 0x4546701402000196014020b03c064fb600005008000649b5014020b10a065256000050b1133b01b5014020b12d0001960142c0f0191681b6015300082c4581e6009130f0000641160000514c3c000195014020b1160657460bc05008000641e6014020b03c064f860146f0083c000196000020b0f60641153dc050082c0f01e6
  | 6, 2, 0 => 0x14070001e4414050082c078e66410020b161064116410054c002000196014020b0f60641e6410050082c0f02a600005009130640d50140237c3c0651a60082c0f019078116410050b019090e660140200019084ec60d0050082c0f01e60bc0b01402000196014024082c0f019602c050086200019600005008000645d5
  | 6, 2, 1 => 0x50083c43d325424020b03c06411600005000190901150146a0082c0f03860b03c064240445f6000050083c07886502c050082c3d81960082c0f000078116014020b1570641e6008460f000064116014500082c0f01e6000050092d000195410051a802000196014020b03c07907619c050083c065456014020b03c065066
  | 6, 2, 2 => 0x1f014070b03c50142c0f01e1741b60142c0f019090ee6410050091300019602c024402c0f02160142c0f0210781b602c020b03c064336014020f0000644f6000050081903471500005008460640d5014025803c00019602c200b03c06411600005009330f0ee5424050082c3d819619c050082c0f02a6410050b03c064036
  | 6, 2, 3 => 0x410050082c0001e64100500846000196014650082c0f01e6014070b04c0f01e60142c0f01906c5f619c0500913000196000050b04d064e6500000014020780d43dc050082c0f0196014600082c0f01960142c44c19090ec6000050002d064245014020f000064bb616c050082c064e66000020f0000781150006702c02000195
  | 6, 2, 4 => 0x14020b03c0791e602c050083c0001e6014e314c3c0001960000001407000194014020b03c0651d6000020f019514115008e30b0f6064116014020b03c0647e64c0020b0000641160158d0083c07886602c021883c064216014020b1130f03f60146a0082c0651f6014dd0082c064e6601402000192181163dc050802c0f0196
  | 6, 2, 5 => 0x6a008000641154540b01402000196014020b03c0792560146a0082c1183c60013000800064115014070b10d0f01e602c1f0082c0f01e619c05008193988660083c064860445f600104014020001e5379050082c38819619c0500846000196015100b03c0781b616c020b0193994a6014200b03c064866410021303c0641e6
  | 6, 2, 6 => 0x2c0500800064386000051bc020001950140238c3c43d32601530008000641e60140238c3c0788660002c0f01900c115000020f00006411500067014020001e50142c0f0191741b6014280b03c0641e60147b0082c0f01e6000050803c064865014020b03c0cc1e6425040084c0f01960082c44c000641160000514c2c000195
  | 6, 2, 7 => 0x142c0f019078036014020f0000641e602c051883c0641b6014070b04c0f019602c054c002000196014650080006411600000014020640d441405008f50f01e60142c4b43c0641b60000244c0006411500000014530001940146a008000641e60142c0f0190912c64402c0f01909011602c050082c0f0336414050b03c0fc246
  | 6, 2, 8 => 0x2118000641150146a0090e0f0196014020b143064e66014020b03c0651e602c050b03c06403602c050083c000196000020b0e20655c50140244c000641e6014025802c000196000050082c0791f5000050b161064245000050082c4581e50bc020f000064216678050083c06486602c051a802000196014020f019468866
  | 6, 2, 9 => 0x14025002c0f01e6000000080007811401402118000641e6014020b03c0653d64f0050082c0f01e6014020b03c0653b600005008000644f5000050096000019502c050803c000196014070b10d0f019602c0500913000196000025dc3c06411502c1f0082c0f019619c020b03c0785d6001040140200019500002064e6218115
  | 6, 2, 10 => 0x14700b1130f0196000056500200019502c0500819398866014e314c2c00019602c050084600019619c0500800064ec6015440082c0f01e6014020b03c0642a64140514c2c0f01961a8020b03c0445f60151337c3c064246015420082c0f0b060000500800064bb5014020641e39886602c0505c2c0f0196015d20082c064e66
  | 6, 2, 11 => 0xb014020001e50000538c5300019502c0500800024196014020b03c0783d60146a0082c44cec60bc050f0000641b6634025dc3c0641166790401402000196410056340200019600005130000641b50082c0f01e0454b60143c000190842460082c0f0195281160143c0648606c116410050b03c0781b602c05009980f0196
  | 6, 2, 12 => 0x50f000064035000051802c0f01950082c0f019045596014070f019078866000053c0190908650b1130f01906c1164102c0f01909011602c050b03c0644a607c050082c0f01e667867014020001960142c0f000064036000e4014020001951e40b01402000196014020543c0001e60142c064e64b01b6378050083c064866
  | 6, 2, 13 => 0x5008000641e5424050082c000196014020b1610651e602c050082c0f15d60082c4343c078116678050082c4581960140238d6000019602c020b03c0841e6014020b0193995c619c0b008620f019600002000193b011541005008e3000196000053d43c0641b500000008000641140155a0082c0f0196014530b03c065326
  | 6, 2, 14 => 0xb0140200019502c020b03c0645f6014020b03c1681e60146a0080032c1960140238c3c06525600000014020d4004014020b03c0643d6014027f02c448196015600b03c0641b60140200019078ee601402000190840d601402000193b01e63dc020b1430f01960002f00800064215014020b0f0064216014020f0000647d6
  | 6, 2, 15 => 0x15130f01909086601402118000647d60142c064243994a6001050b0e206424502c0501c020b03c6424050082c0f05a60000537c3c06424507c050082c0f0196000051ec2c0f01e5410020f019218116248050082c0f01960000b01420000195014025882c0f019602c0500800064ec6014020543c0001960002c0f01e06c115
  | 6, 3, 0 => 0x14460603c0001960000500019084245000050f0190900d50146a01c2c0f01e60146038c2c0f0196015420083c064866390050b03c0641b60082c4343c0641160153001c2c0f01e6014020f000064d36014024cc2c55c1e619c2f0083c00019602c050b03c0781b60082c0f0192c011619c020f019218116014020b0c30651e6
  | 6, 3, 1 => 0x500800065855000050f024078865014070b1130f01e602c2c0f019090116014020b03c0785f600005008150001e50082c0f0190456e602c020b03c0002160b03c06424078116014020b0190fce6641405008000655c600005000190905650142c0f02407886602c200b03c0642160002f014000641b5014fe008df0f0196
  | 6, 3, 2 => 0x14460f0000641b63dc050b03c064246014024343c0001e60000544000064245008570b03c0641e642405008e30001965d4020b03c06411602c05008623ac196000000140006403401402000190848660082c0f0194c81160000b0083c000215014023c019218116015130f0000641b6410050f0000642460b03c064ec06c116
  | 6, 3, 3 => 0x2c020f01921811602c020b17b0f01960146a0084c000196000050f0000781b5014020b12d0f01e60d0050b03c0642460083c0641e2181160146a01c2c0f019600005008000647d5015780082c0f01960153001c2c0f0196014024cc2c55c19619c050082c708196014024281921925619c05008620f01960142c0f0000781b6
  | 6, 3, 4 => 0x153000800064b06014070b03c5f81e6015480082c458196000050603c0001950142c1303c06403600002000190455050140237c3c064116014dd0083c0001960b03c00019090116014070b1130f01960142c0f02407811641405008000643f602c05008620f01e60000b0084c00019500005008150001950000500800064d85
  | 6, 3, 5 => 0x19c05008000640d60000500800064d35014024343c000196014020b03c065836000670bc02000195000021883c064115014020b03c07877619c050082c3c0196014020f000064b060003c0001909011519c0b0082c0f01e6014024cc3c0001e60146500800064216014020b019398f960bc020b03c0641160082c1883c064116
  | 6, 3, 6 => 0x15860082c0f01960142c44c000641b6410050b0000642460143c000190901e60142c0f0196141b60000511818000195014530b1130f0196014fe0083c0648660140215c2c0f01e6014020001915811600000014190900d4015561a802000196014020b03c0649b64606701402000196014023d43c0643f6014020f019034116
  | 6, 3, 7 => 0xb014070b03c5000050084c0001e50082c0f0195d0116014020f01e218116014020b17b0f01e6014500083c064866014070b03c078ee602c050f000064246000ba01402000195014070b03c3b01e60082c0f0190455c60082c0f0190458860082c0f01e044386014021883c0641e60000501c2c0f01e5015560083c000196
  | 6, 3, 8 => 0x140244000064116014024cc3c0001960143c064212181b602c05080620f0196014020b01e3992c6014070b03c5f81961a8020b03c078116014072582c0f01e6014020f0000653260000002c020002140000544c000641b50bc050083c0001e6001040140006424502c050082c70819602c05008620f01964c0020b03c078116
  | 6, 3, 9 => 0x14204402c0f019600005064e62181b5014020b03c06477600005118000641b500002000190341150082c44c3c0781160000514c2c0f01e5014e30f019090866000050090d0001e50142c2c4b50f0196000020b0f00641150001f0082c0f05d50146f0082c0f01e60158e0082c0f01e6015560084600019602c6a0082c0f0116
  | 6, 3, 10 => 0x14070b03c064ec6194020f0000641160bc051a8020001960082c0f019044386014020f000065ff6000050b0190911f50000501c2c0f019500000014000781b40bc054c00200019601402000190780d6014020b0f00641e6014dd0082c000196414053d43c064246000050084606456502c2c1303c0641b6454020b03c064116
  | 6, 3, 11 => 0x14020f0190cc86600005194020640d5014072582c0f019607c050b03c0901e6014025802c0f01e600000014180001940082c64c3c06411602c05008000640d6014026482c0f01960000537402000195014280082c0f01e619c0500800064866410050082c0f01e6014070b03c064ee602c050086202419602c050082c3c0196
  | 6, 3, 12 => 0x142c1303c0781b6410051940200019602c051002c0f0196014020b03c06595600005008b100019500005008190341150082c44c3c064116015940082c0f01e6000050090d0001950158e0082c0f01960000b140020b03c50000500800064b05015400b03c064246000000001909011402c050082c0650160bc0500913000196
  | 6, 3, 13 => 0x82c1183c0641160000b01400064245390050082c0f01e60146500800064bb62c8050082c0f0196014e314c2c0f01e6000000bc020b419401465008000644f60000555802000195014020b0000653260000b0b03c0841b50bc050084600019600005000190901e50147c0083c00019601530008000657460158d37402000196
  | 6, 3, 14 => 0x14020b03c0644f607c050b03c0642460500501c2c0f01e61e42f01402000196454050082c0f03360142c4343c0781b607c050083c0788660146a0083c0001e600005008000653250002f014020001e5000057140200019500005000193b01b5014020b12d064ec6015300083c0001e60000200019218115014020f000065746
  | 6, 3, 15 => 0x50082c55c1e50082c435380f01e60140244c3c0001e60082c0f01e3b81160082c0f0ec078116014024cc4c0f01e6454051a802000196014020b03c064bb60140200019078866014020e43c000196014020b03c065a0602c051a8020f0006000020b03c078115410050802c0f0196410050082c065266014020f000065af6
  | 6, 4, 0 => 0x140211839000196014020f000064386014021183c0001e6014170082c0f019602c050082c0f01e60146a0099300019619c051943c0001960000b0082c0f0335015300082c0f02a6014fe0090e0f01962a4050b03c064036014020b01939a04602c2c0f01908424619c0500800064336454050083c00019602c0500800064866
  | 6, 4, 1 => 0x500501c2c0f019601530009130001960142c2c43c0641b602c050083c0241960142c4343c0641b607c050083c06486601542008e30f10f60002f0140200019502c05008460f000602c050802c0f01e607c020b03c064386014070083c078866000050b113090ec5410020b019398116000650080006411502c020b0620f0216
  | 6, 4, 2 => 0x82c435380f0196000200b03c06411502c020f01908486602c05194020001960142c44c3c0640360082c0f0193b8116014020b1510f0196014e314c3c0650f60140238c00065326014024cc4c0f0196014020f0192195d6014020b03c084b060146a009130001960000b008620f021501465008000641e6014170b03c064386
  | 6, 4, 3 => 0x14020002d0641e6014200b03c0641e6000050a02c0f01e50bc020b03c0642160146a008193988660142c0f0194c81b60146a008460001960142c0f0240785d6014020b03c0641e6000051f002000195015300082c0001e601530008460001960142c0f0210901e60082c44c193b01160b03c0648606c1160140200019078116
  | 6, 4, 4 => 0x82c0f1b2064116000050b03c078035000050083c0001e50140200019084566014020f0190840d6014020b1130001e66c0050082c0f01960140244c46000196000051a8020001e5678020b03c064116014070083c0648660142c0f0190905f6000054c0020001e50003c0648606c1150000500800065745014020b03c065ae6
  | 6, 4, 5 => 0x14020f021078866410050082c30c19607c051a8020b03c6001150140200019502c050f0192181b60000b0142c0f003502c020b03c064d36014024cc3c06532600005009130001e5015100b03c0901e64540b0082c0f02161e4050083c000196014020b03c0dc1960143c0641e2181b600005008390001950000b0146a008005
  | 6, 4, 6 => 0x1e4050084600019602c6a0082c0f0216014020b0150f01e60140244000064216014020b1133b0116410053bc2c0f0196000050081e39886502d300082c0f0216000050080006438500005008460001e500067014650001950bc050b03c0641b60142c0f0190905d60142c1883c0641b602c020b03c084386014020f01e174866
  | 6, 4, 7 => 0x3dc050082c064e6602c020b1130f02160142c0f01900d8960146a00800064ec60083c000190445f60000b01402024195014020b03c065ba6014200b03c00019602c051883c064246000051883c0641b50000b01402118005000050082c0f02a5014020b03c0ccec60142c4b43c06424602c020b04c0f01e6014020f0192185f6
  | 6, 4, 8 => 0x7c05008000641e6014020b03c0647d6678054c002000196424050082c5841960000505c2c0f0195678050082c0f02a6015401c02c0f0196014020b03c078d360082c0f01908438601c2c0f019078116000050803c000195014070b03c07886600005009130001950142c0f0193b0036014020b03c065bb60140200019078446
  | 6, 4, 9 => 0x146a0082c0f05f600005008003b01e5000790140200019500000014020001e40bc050f00006424600005008190840d50158d0091300019600005000190341b50142c44c3c0781b6000050b0f00641b5678050083c000196014020b0150f0196014020b03c065be600005008000647150000500846000195014020b1bd0f0196
  | 6, 4, 10 => 0x143c0001906c116014022243c0001960140238d13000196014070b03c07811602c6a1bc020b03c60142c118180f0196016090083c06486601407008000641e63dd05014020001960b1130f019090116000050b03c0644a519c2f0082c0f0196014070b03c0648660142c0f01906c386014020b03c064d260000500800078ee5
  | 6, 4, 11 => 0x14070f0000641e602c051a8021883c6014020b03c2c01e60002c0f0240781154602f014020001960000b0802c0f0215000000140200019402c020b03c084ec6014020b03c06559600002000190445f5378050083c00019619c05008000645664546f0082c0f019602dc50082c0f019619c050083c0640d6508020b03c064116
  | 6, 4, 12 => 0x390050b03c0642460142c0f0ec0781b60000215c2c0f01e50019e01402000195000020001915811502c050b03c0901e6000020f019034115014070b03c064116454050082c70819645405008620f019619c0500910000196014020b1134341e6014020b0b10f01e60142c1183c0641b6014020b10d0f01e60000001420000194
  | 6, 4, 13 => 0x14020b03c065ca601556194020001960000506802000195014020b1550f0196014020b1c90f01e60146a0082c70819601402000191581e60146a008620f019619c020b03c06438601402000190785d601402000190841e6014020f0190780d60002f014000642450140271c2c0f01e6014021883c0643860142c0f01e3b81b6
  | 6, 4, 14 => 0x7c0501c2c0f01e6014020b03c0656e6000050001906c1150b03c0641b0445f60bc05008000647e60000500889000195015560082c0f0196014020b11343419619c020f000064116015421a8020001960000244000064115410050b0193981b6014020b10d0f019602c05008000645660b03c064243b011602c050083c0640d6
  | 6, 4, 15 => 0x5310020001950bc0519402000196014020b03c0648160000501c000641e5000050f0000901e50146a008000640d60142c44c193b01b602c0500910000196000050002d0641b50140271c2c0f01960bc050082c0f01e6014020b0620f01e601402440000641e60142c0f0000901e6014460f00006424600067014020640d5
  | 6, 5, 0 => 0x67008000641150082c0f0190cc116454050082c0f01e6015420082c00019600005008000780d50000b014020640d5014200b0620f0196014651f0020001964402c0f01906c116000000140211856400005008190780d5014070b03c0655d6194020b03c064116014020b03c07974607c0501c2c0f01960000000819034114
  | 6, 5, 1 => 0x19c05008000641e600005064243988650000511800064245014020b03c078386
  | 7, 0, 0 => 0xb0082c0f0e20658051a8020b03c388197000000142c00019091405009100b03c064217014020b03c00019045c00014650083c000196410050082c0f019169c05634020b03c065af7000050082c0f0190e1800454050082c0f0196000050082c0642139980000005008000640d5000050082c44c3c079800000050082c3c01950000b0146a0082c0f1800014020b03c065af6
  | 7, 0, 1 => 0x50082c0f0e2079805634020b1130f0197000050b04c0f0190918050082c44c3c0651a7000057b4020b03c0658000000500800064865000050082c1183c06581f014020b03c0641e7678054c0020b03c065c00000050082c3ac195000050082c44c3c065800000000140006424419c050082c0f019399c00014020f0000641160146a0082c0f0193b1c00014020b03c0643f6
  | 7, 0, 2 => 0x1402000190454000082c0f0190445f600005634020b03c079800410050082c064e66000000146500800065405008e30b1130f019702c050082c0f019399c0501c020b03c0641e73dd05014020b03c065c050082c0f019078e670146a008e30b03c065c00014020b03c078ee6000050082c0f0ec079800000050082c0f01e5001050142c0f0190918000082c0f019398116
  | 7, 0, 3 => 0x24402c0f019045805509300082c0f0197000050082c0641e3998054c1480082c0f019719c050082c5ec3c065c050082c0f0190785d7014020b03c06421079c00000020b0193981150019e014020b03c065800014020b03c0651a6000000143c0648606d467014024402c0f0197000050082c44c193b18000142c0f0192181b600000014020002d06540019c050082c064e66
  | 7, 0, 4 => 0x50b1130f01909180000005008f0064865001040082c0f0190458e4410050082c0f0197000050083c000190858000140244cdf0f0196014020b03c00019085c00014070b03c0641e619d04014020b03c065c056340238c2c0f019702c05009100b03c065c05009100b03c0641e700000014020b1610654000142c0f01906c1160000b014020b0193998055086a0082c0f0197
  | 7, 0, 5 => 0x5009130f019219800014020b0193994a600000414020b0e206540000005008df0f0195000000142c0f02407946702c050082c0f0197000051a8020f0192198053f8020b1130f0197000054c0020f019219867014020b03c0641e74100b014020b03c065cf7014020b1130f019700005508020b03c0658051a8020b03c064867410050082c0f019079c0019c020b03c064116
  | 7, 0, 6 => 0x67014020f000065800000050091000019502c050082c0f019079c000142c0f019090ec6014020b1130f019045c00410050083c00019619c050082c0f000065c00000050083c0788650000b0082c0f0190458051a8020b03c064117015300082c0f019045c000082c0f019078116000000140200019159400014020b03c078866000000140200019085400000050083c0640d5
  | 7, 0, 7 => 0x50081903500b014020b03c000197014025002c44c3c065c00000020f000064115014020b03c00019079c000142c0f0190841b6015444c0020b03c065c00000050083c064865000020b03c00019045800014020b03c07811600005140020b03c065800414050082c064e6600034014020b03c06590902c050082c0f0197000054c0020b1160658003dc050082c0f0196
  | 7, 0, 8 => 0x105014023d43c0658000140238c3c0648660000019c0500800065400014020b03c0643360146a0082c0f019575c00014020b03c065256014020b03c064ec045c000010401402000195000054402c0f01906d800014020b03c0651e60000b014020f0000658000158d0083c06486600104014020b000065800014650082c0f0196000050083c00019079867014020b03c064d37
  | 7, 0, 9 => 0x146a0082c0f019085c00014020b03c0655d6015300082c0f019085c0007c050082c0f01960000501c020b03c0798000000b01402000195000020b03c0641152d800410050b03c0641b6000000140200019079400015440082c0f019600005009400b03c06580000000008000641140001f014020b03c079904414050082c0f019700000014020b01947d400000050082c458195
  | 7, 0, 10 => 0x146a1bc020b03c065c00000050f019090865000050082c0f01917d8000142c0f019090866000050082c0f01e175800014020b03c0841e60000b0142c0f01906d8000142c0f0190781b60146a009100b03c065c00014070082c0f0196000000b03c0641b045400000050082c44cec5014020b10d0f019079c050082c44c3c0642170000b0082c0f0190858050082c1303c0641e7
  | 7, 0, 11 => 0x14020b03c06486045c67014020b1130f01970006702c020b03c065904014020b1130f0197000050b03c0642404580002c05008620f0196000000143c0001906d400014020b12d0f0196410051a8020b03c065c000000501c2c0f01e5410054c0020b03c065c050082c0f019084ec702c050082c1883c065d1519c050082c0f0197000050b03c0001906d800014024402c0f01e6
  | 7, 0, 12 => 0x2c051a8020b03c065c0b015300082c0f0197000020b1130f0190458051a8020b03c0641e702c050082c0f0190e1c054c0020b03c0641e700067014020b03c079800014020b0193992c60006a0082c0f01904591502c050082c0f01970002f014020f0000658004c0020b03c064116000000140213000065400014020f01921811600104014020b03c0798000000501c2c0f0195
  | 7, 0, 13 => 0x67867014020b03c065c00015300083c000196000e4014020b03c06580002c050082c0f01e60000538c530b03c0658051a8020b03c00019767904014020b03c065d040158d0082c0f0197000050b04c0f01906d800015940082c0f019619c050082c0f0193b1c00000020b03c07811502c050082c44c3c065c00410050082c0f019600000000050001906d0050082c44c3c0641e7
  | 7, 0, 14 => 0x14020f00007940002c050802c0f019602c050082c0f0193b1c00014020b03c0001e600005008460f00006580002c050082c0f0196014020b03c0641e3b9c050082c0f0193b01e7000050082c0f019079805008e35802c0f019700005009130f0000658000082c0f0193b011641005008e30b03c065c00000020b03c064115000051a8020f0000658000002f01402000195
  | 7, 0, 15 => 0x50082c0f01934d80000000014020001e4015300082c0f0192c1c0000005008193988650000001402118000654000000500913000195000054402c0f019091800000050b03c06403500000014020f0000654050082c0f019084867000050082c44c00065800000051a802000195000000153000800065505014020b03c0655c7000054c0020b0000658000142c0f019084246
  | 7, 1, 0 => 0x19c050082c0f0190cdd150146a0082c0f0197000050b03c064ec06d80002c050b03c064246000050b03c06424079800014020b0b10f0196000050082c4343c065800014020b03c064b06000000b03c06424045400000050b03c0781b5000050082c4343c0798000000500800064ec5014024402c0f019045c0000000014020001940000002c020b03c0854000142c44c3c0641b6
  | 7, 1, 1 => 0x146a0082c0f01e6014020b03c0641e045c000bc050082c0f0196000050b03c000190918051a8020b1930f0197
  | 8, 0, 0 => 0x20b03c06411519c050082c0f0196410050082c0f0196014024402c0f0196014020b03c064216014020b03c064116000050083c064865014020b03c064866000050b03c064245014020b03c064ec6000050082c0f0195014020b03c388196000050082c0f01e5014020b1130f01960146a0082c0f0196015300082c0f0196
  | 8, 0, 1 => 0x50b03c0641b50000001402000194000050083c000195014020b03c00019602c050082c0f0196014020b03c0641e6
  | 9, 0, 0 => 0x50082c0f0195
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff16e00001d23ffd28128000074800000e91f25fe24aa48000000000748
  | 0, 1 => 0xe91ffffe2dfffffc5bfffff8b7ffffffffffffe2dc00003a454900000
  | 0, 2 => 0xf92ff1255256a2495b52bb6fffff8b7fffff16eada95db4002d7ed7ffff8b7
  | 0, 3 => 0xfff4a04aada94097ffffc5b8005a89206d00edbf25fe24aa4ad7ed5495a892
  | 0, 4 => 0xfffff16eada94097ffffc5bd495a892fffff16e00001d22a4800007c97f892
  | 0, 5 => 0xfff4aeda000000000000000670707e831c1ceb95256bf6bffd2812fffff8b7
  | 0, 6 => 0xa92b5fb5ffffe2dea4ad7ed7fff57eda92b51240da01db4000000018e54886
  | 0, 7 => 0xa9214eb000001d215b5281298e0e75c56d4a04bffffe2dea48000000000000
  | 0, 8 => 0x15256bf6800003a400000000000b5fb400029d63ffd2812fc97f892
  | 0, 9 => 0xa92b5fb4ada95db6e4af44967020020fff4a04a0da01db7ffd2812fc97ffda
  | 0, 10 => 0xded4a04a00001d23ffffc5bd495a892e92f5125f25fe2495b52812fc97f892
  | 0, 11 => 0xb5fb55256bf695b52812f797a8b2fffeb14f52541f215b52812fffff8b7
  | 0, 12 => 0xfffff16ff25fff6be4bffed338ab779ff3ff1679c1c1fa000003a47cfff897
  | 0, 13 => 0xf924a0015256bf6aa4ad4497ffa502506000ed1f25fff6be4bfc497fffffff
  | 0, 14 => 0x50c4a0095256a24be4bfc494c6d57cdff3ff166ada95db6a4ad4497c97e892
  | 0, 15 => 0xb5fb40016a2495b52812fc925000ff2ff165ffffffffffffffffffa5025
  | 1, 0 => 0xf92ff12463e3e05ddf52812fc9ff893e92f712573f7e25ea4ad3ec0368076d
  | 1, 1 => 0xe915256a24800003a47c97f892ce1e2fd3ffe94096a4803a42b6a576d
  | 1, 2 => 0xfff4a04bffe940955b52812d495a892a92b5125fffffffc00003a47c97f892
  | 1, 3 => 0xa92b5fb59c0aa0c800007a57ffff8b7a9200e91ffffe2dd5b52812ab6a5025
  | 1, 4 => 0xf9fff12e00001d23e4bfc492b6a5025a92b5fb40da01db7ff52812fc97f892
  | 1, 5 => 0xe9000001d215b52812fffa576d0000000001a01d37ffd2bb6fc97f892
  | 1, 6 => 0x6c00ed8adbfe2dee4af4495495a89200000e91ffebe0dee7af7ef5495afda
  | 1, 7 => 0x102e920da00096a4ad4495495afda06d0004bffe95db418003b42b6af837
  | 1, 8 => 0xe91f249400140128007c97ffda31c1debc00001d215b52812c415afda
  | 1, 9 => 0xa92b5fb55256bf6be4928000008074900000e915256a2495b52812ffffffff
  | 1, 10 => 0x56d4a04bffffe2dc00000000368076d00000e900da01db7ffffc5bd495afda
  | 1, 11 => 0x880a0f91ffffffffe7928022b6a576dfffff16ff25fff6aa4ad4497ffa5025
  | 1, 12 => 0xce0e01419c7c628fbcbd7fd7ffff7fdef2f5ff4638100137b52812e71700a0
  | 1, 13 => 0xf92ff1248c08008338f8ff59080a75831c1ceb863839d70c72f7ef7fffffff
  | 1, 14 => 0xfffffffe42029d6338103b4670707e8ce0e0fd1ffe94094c7073ae18f8ff5f
  | 1, 15 => 0xce2e1145f3dfff78002d7ed671f1feba92b512401a0001738f8c5180000000
  | 2, 0 => 0x14eb00002a04bffd7bbeffff57edffffffffde5ea2cb38f8c51e71f17e9
  | 2, 1 => 0x880a0f91901c1f21df57bbe88604004ce1e0fd263c3bd7bfffffffe7070fea
  | 2, 2 => 0xce2e314462039d63fffffffd495afdab9ebdfbc42001d20c78740b7fe7e7fc
  | 2, 3 => 0xce0e01400002a0480000000670707e831c1ceb88c2840855b7ac53ffffffff
  | 2, 4 => 0x31f1f02f9c7c428484854092b6a502531e1ceb99c1c3fabe492ba418f8ff5f
  | 2, 5 => 0xa920000063e3fd7ee7873ae671a1021000b5fb400001d204342ba6fc925000
  | 2, 6 => 0x31f1f02ffe7fe2cc84ad7ed7f9757e8dedeafda21a14014c787faf7f97fffa
  | 2, 7 => 0xb5fb463839d7000003a47ffa5025a92b5fb5f25fff6800283e43bea5025
  | 2, 8 => 0xaf3b5ff601a01d34c70700a7ff7fffeb9e08009fe5fffeb38b87f57ff7effe
  | 2, 9 => 0x21811d3338383f418f8f817000a0f911054220be4bfc497f925020
  | 2, 10 => 0x10c08e99f25fff68c747baeab6a502531d1ceba00141f22e7af7ef00000748
  | 2, 11 => 0xb9ebd12c00143f281b4001280050882fff5eefbfe4bdde0002d7ed7f97fffa
  | 2, 12 => 0x6d0004a0002bd695b52812c410000000000001ffdf9ff0c7023a677920020
  | 2, 13 => 0x31c1ceb80016bf6800053ac0060074c06100ed3f24bdd60c7c7baee71718a2
  | 2, 14 => 0xc80e0f91f25fe24be4bffed00680005a92000017257bf6aa48000067171fea
  | 2, 15 => 0xff2ffff463838053e4bffed18e0e014ce0e014063a3fd7ea4ad7ed7cf7ffde
  | 3, 0 => 0xd0000bf25fff68c7c2802e70f17e9000a1105ffcb9df338383f4670f10a1
  | 3, 1 => 0x31d1e02bffffffffe7bffef7cf7f896fffff16e63839d7000003a40005afda
  | 3, 2 => 0x46142043f3c9401320b8c417c97ffdac80e0f919dbc1fb4c7c7c0be70f07e9
  | 3, 3 => 0xb9ea8f99fffffffc1b403b6e70707e8f92ff125fffffffffffabf6e70707e8
  | 3, 4 => 0xb9ebd12df25fe24bfffa852fffa5025fffffffe0016a24b381001003680025
  | 3, 5 => 0x610004221a3e05fe4bfc497ffff8b7000b512400001d20c787c0b7f97fffa
  | 3, 6 => 0xffe5eef99c081da2a4853ac779fbffbf9eff12d5256bf695b52812ffffffff
  | 3, 7 => 0xaffb5ffe00204006e7af3ee7ffa50250000000000200007ffd281280000748
  | 3, 8 => 0xffdfeffb5256bf6bfcbfc597c9257480000000063839d70c7c7c0be70707e8
  | 3, 9 => 0x6d0004a6383a0581b40012f797affa31f1febe8c284085df57bbee71f18a3
  | 3, 10 => 0xf92fffb4adbfe2dffc92bb45cfdffdffffffffff25fe2495b52812f7920768
  | 3, 11 => 0xffe48049de5ea2c800000007fffffffffeffffd10543f281b40012a3020768
  | 3, 12 => 0xfff4a04bfffffffea4ad7ed00000802f92fffb5ffe94094c7077af7ff25024
  | 3, 13 => 0xf9efffbc62039d63e7bfc4b03080769f92eaf90638100115b52812fc97ffda
  | 3, 14 => 0xe92f5fb59c1ebfebffd7bbed4fdafdfce0e0fd00c200084c7073ae7fffffff
  | 3, 15 => 0xa92b5fb5ffe94097e4bfc49779707e8f9efffbc0016bf6800053ac5cf5efde
  | 4, 0 => 0xf92ff125fffffffc8480000671f18a356d4a04bde4a9de3e4bffed7ffa5025
  | 4, 1 => 0x3e7ffc4b80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf48ff64a001fec97ffc02007a47ff250b7009b5e01fe803ffdbe92fa448700
  | 0, 1 => 0xf48f0e41ffe013682ddbc7f85b800dafff90db5e91ff803d22430055bb7d25
  | 0, 2 => 0xf00ff64be9120c03d23ff92ffffff25f4890401401ff894003fdfffffc8700
  | 0, 3 => 0xfff6fa4aa90de497d23ff92fa437cff0ff00bffe91ff802ade436d78048200
  | 0, 4 => 0xf489060140001003d22430050048200f00ff44a16e0036aadc020078048200
  | 0, 5 => 0xfff90e01e9121803d2002007f4787e0f5cffe7b56f21b03ffe43807a47fa00
  | 0, 6 => 0xab79fdbfe01fec97ffe436d7ffc86c0ab790c001fe0176bd21be92fae31ce3
  | 0, 7 => 0xab790c301fe01369521bc007ae4e71cf480080016ede7ffffc020000037925
  | 0, 8 => 0xb700801fff21f6bd224392aa400100548ff7fe001fecf7ffc026d7804e200
  | 0, 9 => 0xa0090c01e9121c03c0271007f400400f48008001fe0136bfa002007ffffeda
  | 0, 10 => 0xfe80080140121803ffe430050048600f00f0401e9121800001bc92fdbffe00
  | 0, 11 => 0x905b556f21b6152000007a478320fff0098556f21b03d21be92fa47fb20
  | 0, 12 => 0xfffffc01fff21b6bd23ff8050a79e39f00ff64bfd121b03d23cf90f807fa05
  | 0, 13 => 0xfb70080156f2180280271007ff805000ff00bf5f6fffb6bc0241007ffc8600
  | 0, 14 => 0x5486f20940120803c03fd12d504fec5f00ff44216ede7fc2dc006d7807e200
  | 0, 15 => 0xff5fe000de3fc001bc12fa400400f48ff64156f21b6bffe43ed7a437925
  | 1, 0 => 0xfffffc0002e1e07fd71be92f807fa01a00904014013e816ade436c07f805de
  | 1, 1 => 0xff00bb5e91218002dc02ffd0048200fe8f3fc3e90df497ffe43802a4379ff
  | 1, 2 => 0xfff00835e9000001521bc9055bb7cffa009f401fff21b03d2273827a47ff00
  | 1, 3 => 0xab790df7fd01f07fd224f8185b860deab790c01401fe895521bc9faa400100
  | 1, 4 => 0xf00ff401e9121803c03fd02aa4301200b7ff7fe16e007ffff002007807e200
  | 1, 5 => 0xfff90fb400001001521bcffffffff25f489060016e0137fffc026d7a47fb00
  | 1, 6 => 0xff00bfca90de7ffc02410078048200fff90e01ffe0106bffe436d550486c0
  | 1, 7 => 0xf4893e02000de497ffe430055bc86ff0b7001fffff218003fc026d2a43793f
  | 1, 8 => 0xf5c90e01ffe01001521bc807807fe00f5c9fe3fffe0136bd23fd92851ffbff
  | 1, 9 => 0xab7ffdfffff21c03c0002007a5c8703f0090c01401fec97d23ff92fa47ff25
  | 1, 10 => 0x5486f201e01fe803d20028005b804ff000003fe090007ffd23fd807ffc86da
  | 1, 11 => 0xfe890f81fffffc73d7002002ffb79ff0b76f1b5e9121802803fd0005b80000
  | 1, 12 => 0xf48f0640146c638fffe436d7fffe7fcffff0ff5eb801003fa1be92851b00e0
  | 1, 13 => 0xf00f0400a90c0483fafcff1d0a48618f5c90c31eb921c63d7273ef7f47ffe5
  | 1, 14 => 0xfff9cfbdeb921c63fa243807f4787e3ffff0ff5ffe0130bd72739efafcff1f
  | 1, 15 => 0xa3601c5ffffff7800241ed7f5f87e2a1490c0002e0000028c006100000125
  | 2, 0 => 0x9c6380000006bffe738e7fff87e0fff90c31fffe180028dbcf3ff5f87e0
  | 2, 1 => 0xaa090d81fd1e1f03d73ff9eaa406104fe8f0fc3ebf39c7bfffc3fd7f479fe3
  | 2, 2 => 0xa3631c5e9139c03fffff6d55bc8618fff9cfbdeb921c0005c300f7fe7e7fc
  | 2, 3 => 0xa0601c00001e07c0003c02ff47ffe5f5c9fe3a000c6085521bcf3ffffff00
  | 2, 4 => 0x170c03c146c038005c000d2a406104f5f9ce39fd1fff9fffe43807afcff1c
  | 2, 5 => 0xb700001ebf2186bffe738e05180000000ff60000120803d227f82f8a00400
  | 2, 6 => 0x1700035f47fe80005ffdffffff87e0fe8fffca0001e017d7e7f8f7f47ffe0
  | 2, 7 => 0xf4890fb5e9139c10000006d7ff86504ab490db1fffffc00003fdf2fae00400
  | 2, 8 => 0xab790df602e007fc050300e7fe7fffcfff00801ffffffebfafc3f17fffe7fe
  | 2, 9 => 0x6f04be9121c03fafc3f100bb793f000f07c01460030bedffd6d7f400400
  | 2, 10 => 0xf489ce09ffffff6bd727f8eaa4379e7f5f9ce3e00120b03ffe738e00048300
  | 2, 11 => 0xf489c609e91e7f8c1200092800318e3fff90c31fd139c00003fd6d7ffc86da
  | 2, 12 => 0x4800001e913fc7d521bc8205180000000001c7ffff9ff3d7243807ff80400
  | 2, 13 => 0xf5c9ce0000138f7bd22438c07f805defeb90fc7f6f39863d7e738e050318e0
  | 2, 14 => 0xf48f0e01e01fe887c03fd8e00b8001fa0000801fd139f02a8002007f5f9fe2
  | 2, 15 => 0xfffffdb5e9138c13c53ff0c7ae4e600fe8f0c01eb93fc7ffa243e07fffff1c
  | 3, 0 => 0xbe01feb6805c00007f47ffe50006f3cffff39c73fffc3f0050318e1
  | 3, 1 => 0x140f03beb9ffcf7d73ff8e00a3781c0b76f001fff39f78050020c0007fbe0
  | 3, 2 => 0x1ffe0100028d8c617d07fec0fa0f0d81fd1e1f9405c3c007f5f87e3
  | 3, 3 => 0xfff90f81ffffff83d224392fa478720f00ff5fffffff803ffffff2ff4487c0
  | 3, 4 => 0xfff9cc01e01fe87c2dd80707ffb7c25ffffffbc000de7fffa18290075801e7
  | 3, 5 => 0xa3001c60001e07c2ddbc6d7dbffa00000001b5e9121ffc0503c0e7f4486c0
  | 3, 6 => 0xffc9ce39fd1e1c83ffe438c55bc86dafffffc0156f39f797adbcf3fffffffc
  | 3, 7 => 0xab790dfe00006007ffe73ee7ff8041f017000340060000fffd8e10ff4487c0
  | 3, 8 => 0xffcffffb56f21f6bfa3ff007dbc86000b7001b5eb93986005c3c0d7f4787ff
  | 3, 9 => 0xff003fe0281e07c0000012ffe787f8f5f9ce3c000de497d72738e051b18e0
  | 3, 10 => 0xfb7ffc30000de3fffa2438055bc86dafffffc31f47feb097fdbcfffffc8700
  | 3, 11 => 0xfff0080016ec03e8000007fffffe7fefffffffdfd721f082dc00007a478720
  | 3, 12 => 0xfff00a4bffffff6aade43ff80001803fb7ffc01ffe013ffd72738f7fe00400
  | 3, 13 => 0xfffffdb5e2939863d73ff00051801fffb7f0d81eb81941000000007807fb00
  | 3, 14 => 0xf5cf0e31fd1e1febfffff9ed5bc86dffe8f0e0000000087d7273fffffffec0
  | 3, 15 => 0xa1490c31ffe1f017c5ffd0d7fff87e0f5c90c30001fec70002410c7fe4e7dc
  | 4, 0 => 0xf00ff5c7ffffffe805c0000051b180055f6f27ffff21c63edfff607ff804e3
  | 4, 1 => 0x3c5ffd000000001f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 522 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 522 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 522 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 522 then wireAt i else 0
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
  | 3 => 4
  | 4 => 432
  | 5 => 1955
  | 6 => 1881
  | 7 => 320
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd2c9f0e1c4d5441f7986f3eb0e6c9eba
  | 4, 0 => 0x234a4bfb2302774721f4a782217bc93621486b662147ca49214238942059488f2034feca20214c48201d22551fedf9561fcb49e41f9891b21f81daba1f68ed801f13c8bd1ec4a3891e71b3db1e334a551c5df7df1bdf43271b64367e1a437df818f198461852b44817cf179f1681d9691456785713bf5fc413300d3712c6653c11bbcf5e0f1806360ee8dd370dc3d2180cde98330c4d20c70be53e460bc258120b364cff0abfd1570a70750b0a3618210997dd5f098aa7220964c27808e24bad08b1573908a4f3630791c880066baae4063fd312054adb5b0529784d047e71c6046e2eea038f1976021ff69201c8c56e01bc5e4d018d9f7000b6b33f008ccb6e
  | 4, 1 => 0x3fdc183e3e3068033e25968c3d4039443d203da83cdb220e3caa14533c594dd83c11f99e3bb1f9783b21671f3b06572f3ad37bbd3a809cb8393a5803379b34fc36ef7d33369b50483667683736569ee3361e06c035ff76133570ce2034b11a863480f33634399e2933e035673341a78b3323ab3532779278321be2e7313f9b9f3139997e30d19e8d30d06603305393e12f02f2dc2e005f102de570b92d5c00d12d2b4be42c9fbe952c6006bf2c20f74b2b7d24082b54228a2b50ed152af6639c2a013b1029ce5f9e29c54b70292c864728f95c2b287ceae1286b52af28442e2c280df3bb262ac1f42598ef20252928c4248d36eb23fd379e23dff25c23a5c21c
  | 4, 2 => 0x6557078b64b471bf64b25286646885d163782ac262a5416f61bcf0fb616fe82961259d0f60b918995f6428335ed039935e87452b5da9aa5e5d92f9045cf15cca5cba2c2a5cb8c2665c104fc05b0368805a8e47b35a6551475a4a92675a33cd2f59a3a1555935181857b56bfd57621538571d3a8d568b1c0f567e10dd5485ea595451eb6c540d6a7e536369b252f664b652cb10c752730ea351dc52945191bff5516aa1ed51672d625115fd3c4fda818f4fab58904e5f0c144c71b14f4b405bd44a5131b7492eb110490dd6fa48cee1cf48832c3b482ffbf946a1a51e44b5555a4421ae3943fc4bbb438da9f2436f10a542e7bd8b4164a24e40811da94052bf62
  | 4, 3 => 0x8ae851c0893d875788fd73ec8880ecea886eba618759f42786f9d92086f30a69848d56e582ddd1f582ab9ee882a6e4dd7f3bb75a7daffa2d7c4bf2d17bbbf3667b9e0c8b7b6ebda17b69ae6d7b654a527afeba757aad07947a7bfbe37a643d2d7a589e43795c0bda789d1f1a78722c3b76b08f63768f597475ea382975a7133d7495e09d749235c9743399ee738f09ca734fdc1272e6396172e3178d72a040ac719273c171795fe07105572070321d84702a5ecb6f8c614a6ee9a0886d56a5526d139d8b6cb625ce6c4b7b906bd5b5046ba309176a90daf76a69a18269f99e5669f6d83b696e5a5068824cfc682256ac6800e50267c7b1a66788e2656557a8a8
  | 4, 4 => 0xb102044db0e818f3b065954dafd3686daf427283af0af52bae770701ade215f5a9997a97a8f4594ca8b13460a832241ea7f75aa5a753e775a6c9dfdaa67dd970a600af99a5cd2d06a5c4bff9a522b885a503d4d2a4eb0311a49f459ea2e99860a2778a12a17ee8c1a136a64aa0c7ffa8a04173dc9f5657709f49c0849e695abb9e2ac2a69e1e039f9d5cdd759d46da149d1f2ed39c9fd6259bcbf6f79b3276999b01bf089ab64a6f99c727989973d68099035004985c614d98313f4a96f3e4ab9693470696830c5095927304951507e294d2aeed946162d092aa2d0d8fc2e3898ec05cce8e2cfb288dff06c68c46f4198bedb8198b5dba628b437f0d8b177abf
  | 4, 5 => 0xdc0de513dbdebc14db233cc6dab9b0f5da86b9b4da3ce1c9d9bafcf0d9445ffdd904570fd80df5f5d7dfed8bd7cf520ed7541c3ad74d7f46d511d344d3628d2bd333642cd2e475f9d2aaa9b9d28f0b27d197512ad0520112cf62de3bce72832ccd1f41a3cb45d206cab241afca5e809dc93083bac8b5e0d1c8878b8bc82789f0c7033f6bc59d012ec588a01dc52e2599c44d68e4c42f7082c40cb725c3eb9f7ec324d918c3051418c1142e76c0bc5c29be167244bdfd1e22bb627323bb0f9b76ba9e96b6ba9c649eba5fa3cfb9f9756bb9b6507fb9608d44b95564cab9522044b8d05b76b808049fb72c4a66b6a6f4e3b4279696b2cb7f64b200b169b1db0635
  | 4, 6 => 0xff52fc49ff4a71b7fdf2e7c3fd8ca371fb99a207fb68b702f892c140f886cef2f7eb3df0f75b8b75f7414c83f7296330f6f719edf68c0461f65316a9f5ea9d24f5c0071bf541c007f467afeef3e1f8dcf38cecc1f31ffab0f21f07a1f1c63a5af1322e09f0c48ab3f0402ad8f021ca8eefb70728eee5adeaed3ff1b1ec1d710aea5df40ce9b6d4a5e8e509aae8691148e7b8aa31e781b2d3e6ed45c4e36293cfe225c939e1e343ece1ccb7d7e0e0cae1df73983cdf1db453de6005c0dc65967d
  | 5, 0 => 0x5926bc305622ae805224c0e04c3cfaa04a869070493f3ee048ec75e048428b2046e2eea04607607042b779203f6f03403f24ef303f032c103d2107e03c4f92703c0838b03bef12303be500603bb11aa03a65c06038bc53803895c360381fec8036601bb03612aec035257e40331ab4b030def3402cfce4c02c5026402c4f55802ad80be028f14b8028c45e6026b1b4b025073440209d1ea0208b31c01fb84ff01f6885101e3799c01df733d01d1a54901ab02b801969f9b018d9f700180d0ae0160b58c016062c7013d2e860137649b011ee826011ed88e01067c0c00f921ba00ef394d00ad474a00a9eabb009634b5008ccb6e0054122700478dac003aa276
  | 5, 1 => 0xb13f74a0aa4f1780a89a2c80a7c3be70a747bbc0a3e4ddd0a39d09f0a2c7f870a2a67b20a19af590a04a9c30a048b4809f7b9f709e5864709df185b09d77fdd09d43ae409bda3f209bd967909b9916809b306800997dd5f0952c2f909481f38092780430917b507090f9e0d08fd433b08dbdf9608d3d8c208beeedb08a044de088bed700887e249087b1dd708731b73087301b6086147830838a824082bb2f90803af7107f9029307f6253907ebd2f007e1a83a07d8549507d6e24a07d0325507c3d4af07bbba2b07885c5b0762764e0727df91071e496806fa4c0806d4bb2206c89e4006993984067d843a066db8fe05f5cf1a05ecdb2605bc3f2405aa6454
  | 5, 2 => 0x11aebffc11871222117529f81165a9ef115a905710dc079610cfecb410a86bb1108b9285105adce0102c85120fd2868e0fbf90790fbb82dd0faf5ba60f6e1e640f6982fc0f3b67670f0fe11f0eedfef60ecd3f000ec876840eb699480ea2b05b0e7884b90e6030340e06c9200dfbd9750df3a9c50dd6734f0dd1f2910dc3d2180dbe14d80d8db9000d7774cd0d77194e0d71b4850d7096180d6ce9590d5c4e6e0d58514f0d2eab190d27a2f80d2204da0ce68cf30ce239600cdee6380cdd2eb60cdbe0050c9ffb110c9560260c86071a0c3e8a8c0c2358a60c1d40100bdfbb5a0bd6c10d0bcc9d5d0bc258120b9f63a00b97dc270b7677290b5405e90b1ff0c7
  | 5, 3 => 0x171ac1141714cc6b1713a70d16d4bf7216babfbc16b21ca8162dd9c016275ef01625a99415fd21e815f82cb415c3489015ad85261599100d15745aaf1561d2001548afec153b63ae153093b115300baf1526d24f151f95b614e17f6b14e1514314d0300f14cfe33014cdbec0146e456b146811091466470b144dd2371432e93b13f871b713f25c9413d5c62813c0af0013912a3c137692ce13660e371359d6591343c664133091d71323315c1318c38912f91c5612e99f6c12e60fdb12c6653c1297aa9f127f19d9126a0c5b12644ccf1244af2b124339921242d68e123c16a812396fe21238681311f3ad3311e7374211e2112311d6cc0f11bd14fd11baf5f5
  | 5, 4 => 0x1e67a1dd1e5ef0821e4898ab1e2cbf171de6bb961ddee2691dd771831dab422e1d8901481d62f6411d530f621d4c245c1d1e580e1ce879d21ce5a86e1ce3821f1cda32d71c95e4681c8fbca11c8a9ad71c53863d1c1913691c15177a1bddc71b1bdcfd9f1b783b6c1b6138e91b60bf811b1b4dc01b04a5561aebd40c1ae126f51adc9bfc1ab4eb0b1ab07b331aa569e11a8899d91a84622c1a2ef6ab19e7e55119c0e80519b3ce7719ac5015198a757619702009195ecc8b189b42761896d297188b84df187337b418270b76180a066d17f20b8417c6e8d417ac2d6f17a558c617a00fbd179e2ed71782a0591780e7431764285e17611917176036bb17482a3b
  | 5, 5 => 0x2570493a25668513255aa3fd25500662254918ad253d53c3253c8d452515df9724ffe64724fd8dd624e6b17b24c8b56b24b0a8e924a2c642246b20d22459f5d6244e9dae24409c08243b8f1a24165f002403169523e54f4c232861d62310ad44220fff432206615121c248fd2198a64d2195d1b92190c853216bd39221516ad12149850d21173b01210ea24720fc769b20f514d620db419920d08b5f20bfbe2120af90ad20842d6a205cb360204d165d20467ea6203dcd4b20305d0b201cc6242016bab3200d9b281ffc42e11fdd2fa61fa33ca61f7f95331f654c531f578ff01f5050da1f4039891f16380d1ec325671ea8f97f1e894f341e7792311e703886
  | 5, 6 => 0x2b70399f2b553bce2b53a08a2b408ac62b33796e2b2a9ff02b24c4732b1ac2592b1340442b034b142aff18672afb953c2af894642af3395e2ac3480a2abbbec12ab31d772a908b462a76a71b2a30fb8329d35b8229caa2bf29b8a8f429a05e952988a1d6296dae902958699e293f5c86292cfd47291ed2be2914e8e2291435bd28fa82f728f95c2b28bf11b628aa74e5287ae27f2876dd1f286802f72862a5ed285e41b4284b1744282fc2572829affe280bc1a527f4457c27e9cb3627bfb29427bf995227b9bfe127b03e9d27814eda275b92462747820e272ff9a326b5479226abaee426a5eef826883edf2672c2452656d71d25d2dadf2598ef20257c767d
  | 5, 7 => 0x32765316326b4e7531ee1c1231caf46a31a64725318df25f317c0cbe316f9ae1316b436a315f3cc8314d3d8b3144b5b931210a1b3116e301311206d230fbda5f30d32c3b30a05af4309b063c309629083088d2413069619f3046a0373042506b302346d22fe158542fcc9ea72fca0b062fc3c3fa2f86bcfd2f7dd14f2f6467232f1b6a1d2f1837af2edc8da22eb98a1b2e96835f2e8e1d672e8749b12e86ab212e84b78e2e69ce922e34e1ea2e29117d2e2214272e0a90c42dda7abe2db3bfe12d63d3182cfca6d02ca0235d2c96ab512c7d578b2c6c41442c4dee3e2c25419b2c1305e02bffd1ae2bf65dfc2bf3069e2bb7f4fd2ba486e32b87f0ff2b7d2408
  | 5, 8 => 0x3a45eda63a1a050139d6fe8a39c4037739c208fd39388749392a38fa39263e3f38dc9ae438c2071e388d869a3877289c3854ddcb37e8788337d3e6e037bf382537bbec9637b0cb0337a3143c373ed04d371eece836f5100236e2d41436e1e2a836e080ba36bff362366c5fa3364724a53610e05d35e7ed4435d93f8535cf167b359935db357d78d93568ac33355f58923554090c354ab3153518618f3514348534fc21e934f234e534daf44134cbec9b34ae99e2348df6423481900a346eef43343a82f43415c9633414d32b3400a0c233ef7e6b33c7e44433bd5a7833bd00c93399642533752c4333577b1c334296a133109cb932ec9ead32dd3ee93284e101
  | 5, 9 => 0x4111138c410e3c04410ab71041005d7940fc73f740ae1eee4078f812406d37b24059d4964052bf624021f0b5400d51203fac56913f97ac953f8e71ec3f815d283f73729c3f634b8a3f6089c13f4f968e3f0face33ef67f263ea19c283e9923f43e98d3793e4d683b3e4c2fb13e3d3ce23e1c34a33e069b893d88b0413d1b59b83d1ade253d11f78b3d0b8bd33d0369063cf96d553c8d0d1e3c6be68b3c56a84b3c509b893c3888bb3c0a4a7e3c04827f3beb09ce3bd29ef43bc793fb3bb8e1893ba4db873ba453833ba0e5c63b8dc2cd3b5305873b4e1f093b4965e43b0fd9423b06572f3acfbede3a9e94e43a9c04c63a95e5e03a7dc2f93a4fb81a3a4f8574
  | 5, 10 => 0x47961feb474f96c74739cb4b472e25f746e0bee646d4329a46c07aba469b71834677020c466d415d464bdca646370c72461d1dc945f55189457c78f34565d63e4553b0ca45366001451c49c7451bdb77451b802c4511648644c5171844bb7b2044b5555a4489b485446db397445f536b44435597443a4dd943deead343d11a2643b009c743a16e4e4393fe124373e8834344a080433ca3634336d74c42f1dd1c42f10b4a42ed23f442d2cd4e42ad9eca42a1484d42512e7b4222de20422138a84220c478420b8b1242089f8241f7bea041f219f641ef805041e14e0a41d238bc41c33c6c41a58a4f4194ff27416c128d4164a24e4144715c412fd1c74117b78a
  | 5, 11 => 0x505cba9a5051f0285051d66b503de4bb5003dde04faf070a4fa3403b4f828b4d4f6717bf4f668ff34f10c9314ed383dc4e780e394e54f0194e2501174e1a257b4e000f654dfa1e074dc67e074d87b32a4d46b07a4d2dcd814d24a8f74cd600ef4ccb09284c5dedd74c4043b44c2438f24c0e0d0c4c0befc64bda42f14bda07194ba0cb2f4b5aa8f24b45cc2e4b4006b74b312c994b1080004b0ae9684afb293d4ad8c72c4ad84c9c4a669d664a3e0fab49dde3bb49c7233d49b615ca49a10af349918b024973b09b49626e87495fa563491476e0490d02c048fe100048fdad4348b8a09248807636487c07ae48795b6a48762e0e4871f58447f65e1a47a0e105
  | 5, 12 => 0x57c3dd3d57b56bfd579ed40b578bf333575b9057573abbdb570cb99956c6f804568ba4c056563a55563a617d561d15f95612ad4955f9840655ca333755b32bac559ba188557713f1556c13d25530dc535526f1c754f3be6f54ee212454c3ee1a549032455485ea59546615a1544916465448c2385409fa6d540750625406d69453c643a453b7f6465390adff536369b253611e5153492f825315afc652d1701752b9fb645285236b528113d05255bbd85231df145216dff7521358235211040d51e49f4e51d9197d51cb9fe6516e83ed5133a12751126d3f50f540d450f0dcb950e8b0b250e72f3950dc9f2050da844e50cc731650ac96f450a8289650638739
  | 5, 13 => 0x6051ce9b603bd45c5ff3b4d75fd05a2a5fce8e455fb28ad35fa4c0645fa3a9275f62b8095f6208585ee43f495ec331a75eaea9005e87452b5e7dcee85e0bbb295dff3a805ddcf7475dd6ad6a5dc566a15db20b0f5d9cadd65d81169f5d0ee0645cfce73a5cd1215f5cceb33d5cc405a55cbd58305c81c60a5c6d16225c5e95f85c46e5be5c3648b85c15b6f45c0758f55bf7989e5bd9952e5bc678975b7ac67b5b563d045b1157c25ad73a115ad1b8255acfda375a5a54025a599d9b5a58e4fa5a22983959fad26359a971ad599be9b2598397f1595d73935928d05d58fe2ee958cb2685589f9e45589e32145859df625856edde585614c6584b9b7557dbae42
  | 5, 14 => 0x66b0e1c6668425db6658d73a663c1197662c514065d8782165d24b0365a7143665954e6465893fbb6534df7a652a6bff651d3fc4650bf2b36505fd0664d39a0364b0caa164b0a15464a6fe3c648591fc646d1153646885d16452a8c2644bff3b6434a21f642f68b6642830f2641fba5f641acbe563f74b1363ed832363deadd463d7f04a63c3108063be1b476384822963452e63633f943663097d0c62ff89bb62efe22662ea178762b37f5162ab393f6287542f6280fc376273a00c623f718661f2490061dbd37d617698226170cfdc61421d5361419fb2613c1d3761379659612db623610b17f160f10eec60ed763860e6ce8960bdb11c60b96fad6085dbc9
  | 5, 15 => 0x6f3a42996f38baa96eec6dfd6edc1a626ea1c9f56e8aca016e84c3ad6e4d95e96e21ee366dfadde86d695e516d432e956d425cc36cfad1086cdff1e16cb5b4d96caaf2406c9de1fa6c9971346c4f628f6c38756d6c213f176bfb0faa6bd6d9c56bc02e716ba934206afda75b6af269be6ac9a86e6aba946b6a7f26b26a761c736a53b2d66a3d23e96a286d7969ed200b69db26b469c2e303693fe5da6926540568fdfd3468f92f5068ec4c0968eacba568d21784685d810a685931cc684ced90682842126827ab436826bf19681aee60680f31c0680a116167dd853767d4806a67c7b1a667af96dd67865521674053356714db346705da0166fbcd5766e0909f
  | 5, 16 => 0x767ff456764d8c8576491cfc7620a4e0758f16877583fb327570036475611ce67546cfcf752be6d3750710a274eba825749235c9748e9a3d747841c174244f287421d8ad74066be873b25ceb7392713573443de0733c2c26733b8219731a00d8730e1e1773015b6d72fe2fe372d2d13972d0cfca72b6cf2d727c0def7270d1327269f91772491f20724405ac723fef61722a4aac721929d671f3cfce71d513e2718ba7a471862220717df803714bdde871475c0771440d2d712f3cee7110531570f3f47070e8c4a370c4066970c0d52870a5e893705f695e704b4b41703bddc66fb6c47b6facd5986f9e87496f8c614a6f766fe36f5e0c316f54a9ba6f4746e4
  | 5, 17 => 0x7e0f72b67dc9d65c7d70e4c87d5fd7507d50e6be7d4880e97d428fbc7d05886c7d00f7e57cdc698d7cd908ae7c90d5397c7656dd7c2cde2f7c2ab3557c12f6b07bed89967ba23bc47b93a3f57b8442d17b7b95e57b654a527b2acea17b1ebd0f7b1685037b0c65dd7af23c2a7af1b4287ac7ff227a9f34bd7a8f67397a7ff9707a7dd3367a5950bb7a4e4a5d7a3a2d457a0319537a004c7979f1682879e9db2579db14aa79ba1a307972dd23795124a7794098df793b9557792bdb38791bbade78f0db8778c91c82786fb3c0785e46d8784840217829c826781c5d4478070a9e77e0a6a177a8dfbb7777e73777423c117705892176f70c6476dddef6768a3424
  | 5, 18 => 0x8675488e8631f75e86184a3485f0ac0885d7a51d85d6f46685c32d9e858517808581429f8547d22b8526f4cc8501e20284fcb7c484e1c0368496f940848d56e58484cde08446d418841c808083c2e81b83b4cba283835ee8836d238d834494e2832cf3be832199288314b7db830b28d382d23c2682aa224b827cf8c38267f6308265aa0282155f4382084dad81d4b49381c9228881a0a9df81753075816aa067813992ac8129066381162d94810b4a3e8103a3b980f2851e80e8cc3180ae597e80a2cf6e8059c5d9804177d1802aec1b801c34367fba1c8a7fa74c987f95d5887f8e8dff7f482aa17f3bc9447f2b42217f0390677e92c5437e5b36387e1d89c6
  | 5, 19 => 0x8ee239b88ecbb1e28ec59e748eb3bb6c8ea8a2548e7d26af8e3885988e3455fb8e13225a8dd284bb8d8c70528d74f4d58d71e7168d42f7538cd8a5a88cce4a8c8c936b178c8b070e8c187f968bf3a7f28bd8e00c8ba3952d8b9483588b88e7d28b4d47428b4a0dad8b43c5c78b19835a8adccdea8ad788108abf364f8a77f9428a6bd6e48a65fe5d8a646ebb8a5fa4bd8a2cc94b8a028c4389fb4dfe89debab589c022bf89b6c84389a351e98992f73a89768dd78927178188ea874f88c40a7e888bca148875de658874a5db882b660988153a4687fe8efe87f02ee487e4b2cf87c5849e876031dd87136bd386cef70786c58ddb86c024cc86987aa78697421d
  | 5, 20 => 0x989ce8d7987bf193986a47279857ff7a97ee52a797caa9fa97baafca97b6753397947598979318ca9791ed7c9785e30f9777aff59767ef9e97561ada97549a9f96e2b29496dcc13c96c823b996c5d1e496b8758c968ee0ec96453aa29643c509962f8bce95f438aa95927304958eb7f0958e472095640a18950962b694e005a7946162d09435fcf794330db794325d9193d82b1f93a4cd4f9394143e933bf2de932ec70e9327013e92d433fb92b5aa7892aa970791c17a2791c00c93919b45d4917e4f1091671f2e91482475910109cc90f1bc4f90e7186a90dc6ad290879b2d906afaea903f16038fcfda2d8f7a516d8f6ca8b48f53bd2f8f0104ff8ee5c27a
  | 5, 21 => 0xa16381b8a1443222a13b0342a130fc5ba1289d4da0e562f0a0c7ffa8a071f659a071c4d3a0644470a063049da04070189fe13f219fb862ba9f9aee089f49c0849f378b929f378ae89f300f489f10c42e9efffada9ef4cfa09ed9e27a9ec34b889e2796009e1e039f9dd985f19dc7c8ca9dc496719d9ea2f19d9200619d7f396b9d70ab809d5dd3f99d1aa3469d163b519cddfc2b9cbae78c9c7c504f9c3c36829c2e081c9c10c3579c0c5f3c9bf632c99bd2f0649bcbf6f79bcabe6d9bb367c89bacb3299b9eba4e9b955ea69b61a48e9b1557e29b1432849b0513e79ad035d79a242be99a062bc199fe271199c2bdc799b48b819919239599046d2098e7ee5b
  | 5, 22 => 0xa9e685e4a9d1b94aa9961b3da941d0dfa903c695a8f8042aa8f15e3ca8e73cf2a8db6dbea8b40c06a8b38595a88e65a6a85f7b48a84a94a2a807a91ba7cd3032a7876588a7827ddca77d0667a731d464a71a378ca712b4cda6f20908a6efa02ea6e25be1a6d4e7afa6d3b7ada6c2bc93a6aaaf8ba68cb6eda63aa08ba61b7d0fa600af99a5e9953ba5ca1748a5965d30a57e11d3a52ec75fa50923a8a4eb0311a4c1e7e1a4ae1f1ea46c75b7a432dfb3a40f10b4a3fcce58a3f3a68ca3c5d8e7a3b065b8a39d7c88a365d7caa35fb7eca33037bea32f6e2ca2ab236da2a061f3a28943f0a23928b7a2347cc0a22d4a8ea22b5faea1ef686ca1cf3a64a180db23
  | 5, 23 => 0xb29118c8b28ee4d1b2880eb4b266dcc0b260dcc9b25a5e62b1d80d07b1ce8b04b1c8d2d3b1bb996ab198aa64b12f1888b0d957f0b0c7188cb09b9a83b083c8ffb065b677b065335db031b9eeb00a4cecb0022740afd668f9afa02987af8ec6caaf81208aaf7608e3af6529d6af5009efaf06bd10af03d68baefbf432aed98747aec3e3f7aebd75c1ae8a7cffae865694ae75c79fae36345bae3186faae02b744ade215f5ad78df4aace0626dacdcb0f3acc81938aca863e2ac9dbb2eac599f26ac39470bac2ead31ac2068aaac1a7401ac194ea3abc569a9ab7a7998ab27d633ab072f3eaa8cc305aa4e5782aa43f2b5aa2a967caa15ee14a9fbf652a9e72701
  | 5, 24 => 0xbc6ceb19bc683b4cbc2caeb4bc115e0cbc0cc5a9bbac746abba3d618bb7e0533bb550122bb1e84c2bb1c6a9abafbd12eba859693ba4937b9ba1b872dba074cbaba0389fbb995e777b95fe409b93fadcdb93f06dcb921b422b90b005cb8ce7295b89717d2b8731df2b86473d3b7b12294b77a0721b7584641b74e362fb70c08e7b708680bb6dfb8feb6ce1428b6a738fab69b794fb68fd2ffb6805b5db66365d3b5b692f3b59f9070b59d87c9b546eb77b5219592b510216bb501ea77b4f797cbb4c17ba7b4261beeb41bdfa3b3f5f40fb3c8ccfdb3b89721b3ac785bb394ed4bb38e5a19b38d8a41b375e01cb3522835b31bf594b2fd1078b2fa8daeb2a65882
  | 5, 25 => 0xc650a640c64f08bcc5f00bc7c5ee476bc5e474d4c5d1927bc5aae9bcc588a01dc5533d64c539ecc3c5392a45c52e2599c4f174fec4cc7cf8c4b7dd63c47df05bc42f7082c3783bbec34ce748c3493687c3393fd4c3386f1ec305114ec2eef670c2d088ddc25b0815c215ee77c207c6acc1cc75c9c1ac6e51c17e6a3ec12ae931c0f9a1eac0c48ba1c08e0eddc03c2647c0318567c01b4614c01962b2c0113799bfe440b2bf9f8d75bf5986e7bf3c85edbf36a319bf2d3a6bbf28f162bf0b7a3cbf07c5a5bec922dfbe7ef38fbe639f5abe3a85e9be247a54be05490fbdf1720abda6a238bd8b7666bd501442bd4a1499bd2c9d73bd01aa94bcfb4763bc9f12ab
  | 5, 26 => 0xd07c6584d0515ff5d04836c1d040cf2bd017ce86d00e9883cff3f645cfc33b88cfa6f918cfa3c1d7cfa156a6cf6769bdcf62de3bcf3a7970cf0b74dfcecc4dc9ce891dd3ce72832cce3ef849ce36a805ce063bcbcdd7bbaccdcd05b0cdb06f44cd720738cd6df876cd47fd9acd39c9f0ccf4b55dccf05142ccb74965cc85ce39cc40ac2ecbe126f3cb9c5baecb895779caf114cbcad98c9ccac80b2fcaa9b6ecca7c7cc2ca650028ca5e809dca509a53c993fd18c94bcc17c92ab3d4c920c11ac90f7debc8ca7db1c8c2a85fc8ab600cc87f9411c8733971c785777cc73d2edac7366336c7321a2dc730a122c6f93ed2c6e9a1cfc6bbaf12c65ccd24c65aee2c
  | 5, 27 => 0xdb560f11db22c55fdac8b91bda86b9b4da307edfda164a40d9f17b00d9e37448d9c63885d9c122b6d9b8f978d9a4863bd99c225fd98d1515d974a273d9622d46d9445ffdd8f0e129d8d2ad99d8c303e6d83e89c2d8307332d80df5f5d807dbd9d7d49cbed799d2d3d759b13fd749baf9d743438ad728fef8d705b5a6d6f12629d6d1fb8ed6ab31e5d686d6b2d685aee2d6839804d671ba23d64c57f7d625c638d616bb22d5fd863fd5bcf982d5750badd56e7e11d5545ee8d54e30c9d416185bd400fcfbd3e67d00d32b06cad312fd79d2bc7981d2a4b245d28e851fd26c9ab9d19ee62bd19b1611d16b885bd127e756d1250926d0e6452ed0d68c66d084bdca
  | 5, 28 => 0xe680df8ee6742b83e669160be6383bc5e62fb507e5ec9494e5d888c9e5c2578ce59e4869e568eeb3e55cfec4e5577e01e5514843e52f33b7e4ebc092e4e0cef8e42633a2e3e738f0e3e61392e3d93edde3ca9e4fe3c1cdb7e30a2962e2bc5a45e2ad81f8e23e8ec9e23c947be1ec5bcee1dba885e1c5f218e177f06ae14c65d7e145eb4ae138832ae12f547ee129e088e11f65a1e11bae42e11a5872e0dfea87e0b55993e0a672c5e05b7550e05a3cc6e045ae4de036d42fdff0e1e9dfc1f4f2df913d61df4fbc0dde9bef41de974a41de7d6210de1a1e76de0354d9dd5e57fbdcb5bb51dc65967ddc49e299dbe6667cdbcfceb3dba040fddb8f9558db836304
  | 5, 29 => 0xf582e795f57e837af57251acf547e77ef4a6740af462e6c6f3d4cad3f39a7384f3445aa5f341b09af33db736f304fdaaf2f662fcf2ea874ef2cb0e37f2a2556cf222c73cf2028ed0f20029fff1ed62d3f1b91e00f0db2bd3f0214d36f00d416beff7102eefed8bc6efd7653cef5f4531ef1fb132eee5adeaee85b2f7ee677bf7ee530b4aee3786deed8d6668ed36b2dced0fc79eeceef9a1ece3df71ecc37af2ecc1a277ecab9469ec909f80ec5a2320ec55377eeb640d20eb42eb18eb2bdc1ceac49ec5e9e197c2e9a79fade97c0ec7e9131214e90c7e2ae8cd240ee8c77f5ae8a9fd8ce893e49fe854f0d1e84ed718e7d2f5e9e78acb01e756b522e6e50334
  | 5, 30 => 0xffc3a1efff2e150ffeef2228fea996d4fe45ced8fe2befa0fdf00b9dfd2c66affce990c6fcda2800fc57324ffbedd6a2fb60c5dffb31f8d6fa8ddce8f9eee1edf9b4d14ff98fa1fef950fd12f91d9f42f8fc378bf892c140f89049c2f82e7c6bf8290d25f81504f1f7a26104f7414c83f7025d2cf6ba80abf69eb97bf6902fc2f5f45b45f5da8933f5d59f59
  | 6, 0 => 0x4fbdbfd04ef4e1e04ec246404cba4a004aac46d04a0b5f20496729d048f49570488fe390476a4c50471b339046c5910046bdf2d04481645043c24ca043905ff04362bd2042f0bce0426ac8b03d8893503d1223d03c6217203beb3d903b86fbb03b526d203732ac50358a138035257e4033350e5030ac9c002f920e902e6912702e5a3b302c5026402b3f8ad0292e66d028f14b8028c45e6026b4001026605b6025dc5c702362091020736ef0206f84301f2975a01df929b01d992f201d719a601c0ae8f019b5fa401969f9b015176a90132efe5012096a600f7b9a500e9e49100e2cf8900bc2d0d00b2a1590050d134001d64ce000ff5a5000301880000d8fa
  | 6, 1 => 0xa19af590a09a33009e2bbbd09d84c9c09d43ae409c96b1c09c8a89e09c867e509c78f6009c6edc509bda3f209b3068009aa0cfb09973697098c88ff098022c7097b66250974d4bb095bfb51090f6918090d6eb408f13c0a08ef343008d8769f08c7cfc108beeedb088bbdd5087b1dd7087301b60865eee5084449ff084166da081cc6e107f93d8a07d8549507c0faa807ae8cc40786af880736c0620727df91072394f506ca58fd06c5a29f06ac11290696a89d0663b024063becaa063b8d6306289bd10618b573060de89705eb9aff05d1290605c0402305bc3f2405920706058920430578eca705661106055409fa053c9714051e6fe40517f4bd05035f86
  | 6, 2 => 0xf8d490a0f85a7240f77052f0f690af50f67519f0f528fb00f14f6730f12129b0f0d310e0f0d163e0f0bfb1b0eedfef60ee911b70ebdb6db0eb7d8420ea5cec30ea456d70e98986b0e97e0e60e6dbea10e6030340e4cd1600e3a9bb30e2dfebe0e24eb630df3a9c50df36c7b0ddb4a700dc07dda0d9aba5d0d59fc0a0d5226b80d42a7d60d0757970d02b7ca0ce239600ca729e20ca62a4f0c4d24140c3e8a8c0c3ac9150c14f5d50c0f33c10bdfbb5a0bc258120bc198860b768e190b6c1d3d0b4b2d6b0b40bbb40b11894b0b10d9d80b052bb40af6a9760aedc22d0aec4b7d0aea6c850ae321810ae024990addd8b70adcc96e0ad595070a6110d40a4b6401
  | 6, 3 => 0x148d04a91485d73114731b461469b9c61463a74f1455f85e145419761433403014288b0d1424f735140c7b241406f3c513f6e81613f52d3d13f25c9413e7334613db48e613b31c9b1371127813660e37135bcc22134ce7431332264d131afadd13060a661302018512f7b37912f3b78a12d874c412d4fd8012b9fd4d12564ce2123fed9d12386813121652b0120d0d37120282f31201859111f3001b11e674b311c4836511bd14fd11a013d911972ef011929912119098e9117fcf9b10e9d43d10d02a8710ada10b1085d3c3107734ac107181681070a54c105d5473105784cf105287fc102cef5f102916811016b7db1008f6b60fe263470fcf34470fba94b2
  | 6, 4 => 0x1b80a4821b578f6c1b3ab03e1b2ce8521b13165d1b12d3491b04a5561acb54c71aadb2ae1aa6397b1a937f741a8c3d711a6599201a1853281a048a0619c0f47c19862302197507f6197020091966642e1944f67a191b5bbf19142d2018eceb6618ec160a18e7cd6b18c2ae5e189da5cf18907b5418831d381867c24b183acace183324fe18324eb518270b761826d968180e40ae17c271a217ba852317ad328217a54eba1792c8a717614ff5173153cf171bb45e16fc191216e0048016dae2f116babfbc168cdff3168929c2162e6484162a946a1614fca015fb06b415b4877f15b1772f1548afec150be3dd14e3a3de14db3e8414d7b51a14b338b414a74cdf
  | 6, 5 => 0x2104986a20fd10f420f514d620cf24c82075e4d52071cbb2205f4d0c205d32df204e41f8202fbf56202bc0f7200ae3ce1ffc42e11fd522041fc156e81fbc84251f9db1c61f9888ec1f8914f51f8726571f654c531f5837741f2c36bb1f29b7541f16380d1eed030f1edc3e811ea518591e8abb0c1e69702e1e67a1dd1e5feeea1e59afd71e50a10f1e3bac671e368da01e2ba0b81e29e5df1dc782861dc1954c1d7d0a881d7b4faf1d52823f1d39514a1d254e251cfd7c581cec3c2a1cc248731c6da9191c6d0f211c53e64a1c27b8bd1c1e2c9f1c1d492b1c0c14c41c06c39f1bd0cad71bc5518b1bbe79cb1bacb3431b9dc5711b9a62911b9533ff1b867510
  | 6, 6 => 0x262e66162627e4cb25dd5cc925bdec5625b95ee125aee3fa25832289256f68e02554d96425500662254f218d25486ea22535f11e251a9bf7251647102515df9724df474624d7ed3624d52ca624cb56f324a3f6c2248060422463b434243665a4240d8b88240568462404385c23df3a6623d9e940236c0a422346e1472338e8832316471123129021230f157222fa79c022f10c1322dbf21d22ac5d5f22a99ccf228d9d7e2278fde922630c56224ed9af2243e26922203dfa220d77ad2209400021ed36e921dcc1cb21da116821cd1b8a21cb459b21c99be521c6893b21c0536b21b3d47f21a6895d2195d1b92180da6d217bff2c2149850d2137ddb02115b8de
  | 6, 7 => 0x2c4f21532c4520992c3f6c082c0c064a2bc06cee2bb994512bae8beb2b8d37462b8bef982b8867472b55bb882b42ebdb2b0f472d2b0e19942ae8fefb2ae745dd2ad4dd982ac7ba1e2aafc30b2aa85f2e2a7c12ed2a790baa2a6807222a51d5e52a4be9df2a30fb832a2dc6c22a01ccb429ec7d1d29d597f229d57b0529bbdef929a354c32994dd17298eddd4291f354b29141a6228d3472a289e87ba2864cd18283a925227e4231227aacd0c27a80995279c250d2780e5cb276293b62757a87f274504e8272d6b772729d2b427092e3226cf288c26cd6db3269c958626883edf26792b22266b26de265255f8264f9a5c264dcc0b2649d01c2640cd66262f66e0
  | 6, 8 => 0x33d7f857338d8dff33752c433315315032f3ca5832df2d8732d3405c32b83323327fcfe6320ffb4d31f5e56f31b6077c3159032c3152f94b31255c9e30e9a17930e4b5d730e4729830e3bb0230adda62309f38d8308f182f3085ebbd3084056f3074fbd030647804301b09f6301454702fe68ad12fe39c9c2fd869492fd269712fa473fc2fa29ac92f8fd72b2f8de88d2f7dd14f2f7bd1d72f61f1a42f541d1e2f43fc842f2115aa2f1b6a1d2f1339232eb518e42eb3570b2eb286f02e9967be2e917f212e81b44c2e71161b2e6b1e462e4535fb2e307bf72e0d60a82e0b8d202dee809a2da2906d2d5ca2672d56fdb32d4a72622cde55712c9d616b2c56ab27
  | 6, 9 => 0x395339d5391c7cb838ea2b2238e9325f38e7d91338d6d8eb38ce206038ce1df338ccfae438c0c70e38bfee1a389e8734386c5fa23864492c38584ab23851ce6a384ab29d3830ff1d37efb39c37dc872f37d3d8fe37cd358f37967b25378dfe0c376c07f436e4188f36b9db8736920d293691b31d36663ee9365ffd38364c4bfc364af261364724a536348a5036233901361b6f993609956235f5a7f435f3e15035dae29e35d93f8535a4f2413574b1753571e9f4356aaa2c355f5892352f2a3035286340352342d83501f86834fa32fb34b1055a34b0cb8f3497bce43482e1623466de1434637c9f34333bdf341abc9534073bd23402355f33eec38a33d80d65
  | 6, 10 => 0x41790f1f4169a6594144916140be72bc40b751ec40702b12400fd0b83ff316f03fd9bb9f3fc1772f3fa95cff3fa373bf3f5d635b3f4a3df73f3e42403f2f0ad93f1d5b413f1826db3f0face33f0f42f83f04b6753eb949263e959a683e8dd0803e8876823e4f75373e186b5b3e0d4ad33def5a113dc9c80e3db884113dad1d9b3d9f28423d9ac4273d8ece203d67fb903d5867423d11f78b3ca4834a3c9cfad33c94afaa3c4f4f863c22e08b3c157a063bc056873b49ff043b2e37d43b125f053acc6e253aa6b79b3aa316733aa0dc143a9e1a413a88b32d3a67fcef3a490d123a1299693a01d00539c2a12f39ae5ff139ab2092397fe85d3974f096396c74f2
  | 6, 11 => 0x4a31210f4a15233d49c04ff549b615ca497bb2cc495fb3e0495de7694920a53548ff6b5b48fdad4348efa41d48795b6a48618ed7484ddcdf4818da8f480ef47a47f5801447dfadaf47bdfd5c4786c8a6474f96c747324908472e25f746f8507046995043468606aa466d415d466697ff466123a2463eadf0461d1dc945d2b7cb45ccacdf45ba7bae4580ef2f457eb7a64579fd4845665d144540cac045396914452f2576452a050e452392f2451864d144686d624436478f441894a9440a9e1d43f9deaf43d0438643951abd4388078c43664e29433ca363431deb0142f73de342f19a6e42e8a1c5429af6de423bbe3942089f8241d7ccde41a3ec6e4188c1e5
  | 6, 12 => 0x50ce08e550b0460f50a60a2b5080b859505c1bb65051d66b5033483e50321f924ffb9b964fef61944fa971294fa4d6cc4f9a8ee04f2a3b854f27c9064f1f64004f1b7b1b4f1921214ee958f44e94281c4e780e394e2a544d4dd79d914dc7e76c4db270fa4da435f84d9f1c664d9f0dca4d67988a4d63571b4d3dc03b4d2fc3374d0e9fcf4d0299cc4cf280764cf14d594ce3515e4cd600ef4c9f68ef4c8880ec4c7126934c67d2ee4c5fb0ae4c4b38844c4ab3e24c4043b44c25c57e4c2438f24c17dab44c1606ac4c06f15e4c0581404bd22be64bba0b6f4badc7c14ba0cb2f4b64397b4b45cc2e4b312c994b28b7dd4b0b41fd4a6f4e0f4a616fe94a4e74df
  | 6, 13 => 0x578d8adc57889aaf57791dc557715f4357647bd95746f660573d8064572d8006570e983256f98ab456d997ef56cb950156832b8c5682e37356664a68564c93565616907b5606e48855fd634455f5284855edf56055b299f75587181b556d1f4a554f6acd55416cdd550d7fce54ea5b3954e9a06554c04dc854b1cb12549b5608549af0b25493a54354876ca5544d4f7b540d6a7e53fd7c6d53d1a57953c643a453bd633d538d0378538c6ae15352e92253492f82534617a153322eb452e5f90552ac8b0d52964779528af8d9524d9331523b009f520444a35200147151f95b0e51ebccc751be297251b5da2151b1833351760b4c516e83ed5124de7f51089547
  | 6, 14 => 0x5f4013645f3ff98c5f30fdbb5ee600e35ec872b65e434cd05e3eb30f5e3c09045e19f3cf5dd672665dc566a15d4fd0015d41bc025d0363f15cc8b9795cb5cc725c56672d5c4f4d8a5c45bcaf5c2dad305c1330bd5c07d4df5befb5145be0ef125ba44ac45b4bb1635b3cd41a5b0f3cf05af77d575ae5fc255ae4feb15adce1385acc23335ab570fb5a87ab0d5a3d037f5a22eac25a14a11c59f6b9fb59ef448359ce329359c0120a599be9b2596861d95966761659362dbb5928d05d59256c6658fe586858fdc3c458f6665358f5c56458e6f25c58c2679458c15e0c58bc75a658b1525d5880c133587fe0565865448158618538580fb53357f58c9057d344bd
  | 6, 15 => 0x660e4dd06604257a65fb51eb65e0e92a6594f8d26591b3b9656abff2654f3c7a6545eef2654234a9653ad061652a6d366513abc3650bf2b36501c49265008e4664a6390c64a27ce8648e2edb648bc13a64744e666432baff6421dd726421cea5641911046412a1bb63fc720b63f4caac6395b1f46352a3c0633877d862ffb6df62f720366280541762446dd5623763e4622d68c86213378d61e28dbb61c770af61becc7461add66761a7760d61948f6c6169b1306135a227611f3afa60e3049660e05fb060cbc01b60b622a860a891c260a495d360991464604765eb603fd9006011f9b35ff0b7425ff03dda5fb42a6e5fb0335f5fa0cc745f6c1a555f60a3c2
  | 6, 16 => 0x6e223bc56dfd2ce96db314ae6dae51176da3b4166d8493bc6d4cbe696d43d89a6d39f33e6cf224466cedc00d6cda959d6cd4d3896ca34cf36c4f30ed6c10cd336c0a86e36bf2120f6be255f96b8784d76b5cce1e6b17bd386b101a886afe3f8d6afab7366af269be6adcad596ada31c56aba946b6a93e6d56a6faf356a694e416a6927086a6259386a3691936a09bebe69d4f5f6698d0c2f69762fd469402742693f614868db6d0268cb0d7368ae632a68adf97d688ff5c56874cda568548ee6684073cb682a51de682835df67dcaf58676407166745d88966d4d2f866bd75ec66bb1336669f7d9c6696d0446695dfaa663c1197662c5140662bd7b86629d46a
  | 6, 17 => 0x7635c57e7620754575ff193a75d4341275a40bc0753b0f24752c286d752a84957521574174f8dff874efd72274e6905174dfdeb174cebeb774b2c52b746281a27459895f7456db647449aafa7427bf097421d8ad73f79ba573cf4bd473bd534173bb450c73aae87673a7b608736c0bfb735eb978735aedcc731dd7b3731d9bc07316c80a7308fdf972f94ceb72cbdbb272c460437280dbd471d0dc3a71aac0c971a69f32716879bf710cd5e470dd6c97709f8130703f56ee7017e5a06fd0091f6f92c96d6f8e96c06f8b13956f6d77376f367d346f2ed5236f26e0316f20099f6f0868366f0625746ec079dc6ea1c9f56e9a9d966e48274d6e312aad6e2c03b5
  | 6, 18 => 0x7f609f757f5f3d377f482aa17e5187567df20be37defce0b7dd934a47db5bc987d901ce57d771ab77d502c3a7d1d04f37d12b4f97cc93c4b7ca1cdae7c6365397c40495c7c14a8257bd6a5197bac68117b8599947b848e5b7b72526d7b6fff137b3f5b1c7b17bfe17b0042dd7a776b9d7a6c2fa37a33443379f82a8c79eed6eb79e457ac798ca74e796a729a7934ee7c7924cb76791d749b78cf563878a368ba789c38d6789a1d3d787efcc4786fe0357856a6d87853d085784c7f227811934277e97cf777e6f97577d9bdef77c30889779471447777e737777715657743d1ef7721e0b077145f5a77098c2b76fde26376f70c6476a5356c767716f7766d2e0f
  | 6, 19 => 0x87c655a5878831b4878089a3874282e68730c6a687136bd38707a73486e0acd486b8db1b86b042d186981ddb86907a1c867efea9866ca535863d0f8f863508a886325d3f8627377b85d6f46685d3efb585a091e5855da7438526f4cc8508766b8501e6e884fcb7c484b16f0e8494d8a2843bd4ea8421976383fb34b183df523383b1bc038385dd49835a943b83311a81832851d2830bc18f82dce69482ccbb3b82cc1fb182abb2fc829619e282879e0a827ee24d827cf8c3825e80c881f04f2081da549f81c7eef281c2b0bc81449e6d811c8b7780abcf99808cfd40805527ed804eb4bd8033d1dc8030641f802aec1b7fb829597f95d5887f8be8727f875d13
  | 6, 20 => 0x90cd33499069c14a905576f390431d7f903049888ff7e6408fd54a878fcf85108f95f8598f81b3588f550adb8f26b4578ef61bbf8e91f7428da3f5398d69b20e8d481eeb8d296d798d14c11b8d05ac678d0173dd8cd127ec8cafea5b8ca88fe48ca224948c8b070e8c59750b8c305f5e8c259e448c1d49ee8bf7695e8bf10f598bcb27eb8baf183b8ba9e9178b792c068b703d3f8b53ba8a8b2aefdc8b0515ed8ad788108a9995af8a84cfe28a6f58a78a5fa4bd8a2db18d8a1a92ee8a0bf74c89fb4dfe89c346a189aafe8589a0e2df894af97989360db788d7ef8a88c9cc3288b646aa889c6349886e05d88860987f8843c8d0883f882087d0bc9887cc21bc
  | 6, 21 => 0x99b67020998875d199833cc8997d9f7d997cc6bd98e9d27a98d8949f989978c69847749f97d8addb97c4344e97a18fab9777aff5974979bd972a17ab9714a1c4970d5e4a96b4274f96b0705f96a65e5096a2d67c966c79cc966897d696391f75960d98ae95bda0749593986a956a02a7953cc10594e2be2394b75a93949ab6ff9461285e94588b619432be9494314cf693f4db6193c41e5093be07ee93bc9c3b936ca4019337e706930355a692e7044b92c354b992be425292b47f7092aa970792967d77928f8dbe928087029273feb6926e4a189261abbe924d93da9240449e9208978791d62ed39194ea7f91657f48914d98119148247591412ba690cfc20d
  | 6, 22 => 0xa4e14cf4a4ce50bca48831faa44f95f2a4380f2ca4343ebda432dfb3a3f23662a3c35e71a373bda2a3736637a3383f36a3368cc4a30d4d41a2f91411a2b7fa48a2b11961a27861ada2662bc3a254e4faa23928b7a1ef686ca18c6593a16b6315a1609fb8a0e38957a096d74ea08716f7a062d5369ff48b659f66b86a9f5bcd119f1172df9f0cddc49ee91bf49ee863539e7a7c519e7872729e4291d29e13164a9dd985f19dc2651a9d8dad429d7cd1db9d7758c99d70ab809d4bf3ff9d4921479d2db06d9cdb19ce9c6b2c9b9c2e52649c0c5f3c9bf632c99bd872909aaf928f9aac94529a8a2f959a69cd8e9a59b1909a3f4db39a35e5049a19d5549a0a0043
  | 6, 23 => 0xaf5926c7af58523baf4a740bae6aa50dadb5d25ead7a49fead6e730fad6195ddacfedcf0acf152caacaa6cb9ac8555b0ac6d0390ac63fec3ac55ac28ac3f1536abcfd18eabb03f0aab95585aab40601faaf8af75aacb8ff0aabbcf99aaa6aefbaa59c5d9aa24ccbdaa1cf9c0aa187b12aa0f5366a9ea2c3aa9c25514a9acbe1da99b710ca9506a22a9462b81a8fc8faca8f8042aa8c42078a8af38b8a8aa4a3ea87d017ca867533ca84ee598a798fb65a78f0814a77f607fa757589fa74af3f3a73ab798a712b4cda6f4b12fa6e071e4a6bb98cba6b9fd39a6b50909a677c3b4a63e9811a600af99a5d19baca5ca1748a5965d30a5764ce2a562fc09a54a1084
  | 6, 24 => 0xba13c2a5ba0b219bb9e3b15eb9dfeff4b9bb652cb9ac9224b99a38b0b9968efbb98e8086b97b267eb94db0a7b907c01ab8e666bcb8dfea56b8bd6f4db7b3b732b790d9c6b7818fa0b780f8d1b7310097b70b8c48b6bbcb3fb68e57c8b67e85eab66365d3b64f2ca3b5d38b86b58372c9b57842fcb574651fb53566ecb4eee7b7b4c17ba7b44642d4b41bdfa3b405ee3cb3c47a89b3741973b36b98bbb349dc6bb331484eb32b42edb31a485ab2e8124db2d15bf1b2bb820eb2b428efb2b16c8fb26530efb1fd24d2b1f8dcaab1f2b5b1b1e76df7b198aa64b194ffe4b16f703ab13a7099b129d22db0cb377ab0b0bd70b066581eb038e9daafaef8bcaf8d25b4
  | 6, 25 => 0xc7366336c730a122c7101a59c70c771cc6a4dd9cc64609cdc59777a4c5820377c57b2755c5533d64c524a216c4e94432c4ba6a74c47feabfc47df05bc4577aa2c41e0c58c3e14ac6c3cb479dc3bac07ac3475167c2f6c052c2992c75c27db425c274cb66c251d361c1ef55a9c1960006c12e99ffc10578c8c0c48ba1c031ba1dc005b32cbfa6035cbf9be436bf8e127ebf81ba83bf2eb316bec61198be94372fbe9297acbe79597ebe44fd7fbe156fc9bd398e3cbd3307bcbd2f4650bcf21e2fbce37de8bcb0328bbcabdb9dbc9688f7bc7024fabc676acabc0cc5a9bbc1cd86bb7d8dedbb763537bb6d5d4fbb550122bb33c53abb0f72afbadd0adebab02339
  | 6, 26 => 0xd1d275acd1c61017d1a7592bd1467602d1227016d11a8567d08fa6ced0855ee2d04836c1d024c469d02401b1d0064b1dcfd34420cfd2ad51cfc4bc01cfa901b3cfa6f918cf6c4c43cf62e5dfcf62de3bcf4eb4a8cf07779bcefb553dcee67be9ce8acc57ce84791bce4bbfb5ce46469cce408ce6ce32d042ce0cd204ce09d88bcdd3c7f6cd6df876cd5388d7cd505a33cd39c9f0ccf55b32cc3c7f4ecbe126f3cbc5cdf3cba2ea2ccb5ca7afcb3a316acb27f900caf4005ccadd905fca6672bfca52abf7ca3a6bceca210bcaca10c0f8c9e404fac9b67325c98f7be4c98c361dc9713e8fc9144c39c87e7fbec879b621c84a286bc7a43634c7691e86c73ee17e
  | 6, 27 => 0xe2ad81f8e28ae4c4e260a7bce23c947be22e214ae21c391ae14a65e5e0a672c5e05b7550e04b73c4e024dcffdfb55106deb3aa42de651133de3ad42bdd93eb79dd0b6fecdce77dd3dcd8aac7dccb34a4dca0f79cdc7dd100dc4bd9bbdc4a2e23dc072e4edbf76df7dbcfceb3dba040fddb59c1c8db55503ddaedd0e6dac393dedabf0a27da9a2934da1883ddd9ee46d5d9e7b486d99c225fd96d6260d92a3558d8f0e129d8d3f1efd8807857d80aefced6fb2411d6ba86dbd6967550d671f4bfd5f69d87d5d13d5bd5908825d5290c9ed4fed83fd4fa7943d4f8be86d4698a68d409cfc6d3e33b88d3551ccdd32882a9d2a2a0b3d2967c02d26c3efad21beeab
  | 6, 28 => 0xf6056820f5c0538df5bbef72f5af732df57251acf5235c87f51bd128f491a599f38b728bf3536250f34cf41af2c5b2b4f26a385df16fe0c6f16c2f4cf13ad47ff137e23bf119bbd6f1109777f054e802f0214d36eff7102eef96ad97ee8b74abee810114ee259996ee1bf192ed6aec17ed1de3ffec73071aeb7f1e87eb640d20eb633606eb4987d9eb1f4fbceb0c8c1eeaca1ee4eaa7fc35ea902df2ea5995a1e89e8f0de854f0d1e84ed718e82cfae1e804c7e7e73aa1c6e72fe04ce67ee6c5e67e9b3be65eb8bde5ec9494e5c786b0e5c2578ce5c07ab4e5be14a7e5577e01e54d7817e4fd71bde42633a2e40a1b75e3eb33f1e3d93edde338c330e2d45d72
  | 6, 29 => 0xffae031bfe930854fdcf2c26fdce8535fcf3f22cfbfd23fbfbe7c49afb9b8740fb1f5158fb1eb737fadeaafcfa35fe19f9b4d14ff99168d0f950fa00f92c8e49f891565df8584b56f7eae06cf6f65b19f6e9dcbbf68edbc2f65e095df63996a6f62828bd
  | 7, 0 => 0x20f514d620bc0fdd205f4d0c202fbf561fe940211fc249c41f7d4f3f1f436d281f16380d1ea802361e3bac671e2ba0b81e29e5df1ceeb5ef1c27b8bd1b8aa26a1b25f3a91b01731819ef57cd19b88af7199f5f931949af15184e1a8e1600da76151f25271514dd3b1495c97613f25c9412d00b3f120d0d37119c9bfc116b79041070a54c105d54731058cbbe0fec26080f837eb50ebdb6db0e8cab400e7383530e6dbea10df36c7b0d0dfe170c6da9dc0b9f98b20ae759fb0ae593d50aa4161f0a26f5fd09e2bbbd0974d4bb090f6918090d6eb408211c8607d6cfc00728aace070d327e06257e5f055409fa045f366803558ff1019d2ee6001d64ce00030188
  | 7, 1 => 0x4acb0bbc47e1d63d472264c64696b54844e04f8d4490575343e767d243e31893431deb0142b0cbf64298ab7f41690f40415bb2804093c2374043c9fd3fae35903f63e2d23f4a3df73e4f75373c148c763b1e5a1b3a490d1239c2a12f38ce20603845e13f377f2b04361a516835ca52d8357eca043523d7dd34b0cb8f34868e873467e4ca341309da340a509433d80d6533c4796132d3405c329985ba327a6bcf3275c69a3161aefe315e8b562fe39c9c2eb518e42cde55712c56ab272b490f632a7c12ed2a4d930029bbdef9298cf0162982f0a9292bcfa3289999ce2780884f266c889d2649ec7324daf21d249ff5e02429127222f48f8c22c1e95422474c8e
  | 7, 2 => 0x776eabe0770f4e3f77098c2b764585d573ba35cf704feb476f367d346ec079dc6e312aad6e245b706e1e5c2d6bf2120f6be726d86b17bd386ae1d4516add4a6469676b8f673bdbb865d90366655ea321648bc13a63f4caac63bbb514636bbcda62f72036625700df62446dd5620c88e1618cfab16029e0ea5f84236f5ef517795e5072d55d129b915cc2a3575c34cd135c2e13b05b18a81b5ab570fb5aa47af95a9c45fa592eb58e5915558a58debd545876b19f57f58c9057b612d957aad714579c512c5767f31d57661a9f57647bd9569c8b90564c93565606e48855eec41155b03962532816c4522a38b650ce08e55051d66b4e0ae47e4c67d2ee4c5a1acd
  | 7, 3 => 0xadd8816dace40d3fabd556e2aacb8ff0aabbcf99aa213212a9d1b302a99b710ca8c42078a8a88f5da70fd270a6a2b5e6a56fde09a2ce3168a23928b7a18c6593a0a2af169fcc52739f9ebb499eb2691b9d4bf3ff9bbcfe5f9b291c169a8a2f959a7d73b9992ad461992a6f0b989ce8d798630106981c81d197d8addb974979bd959813a094c2c69793b7475f9241ef5391cd3e9491657f489148247590b3b74b9069c14a8fd54a878dd2e6d98c9e72d38bf7695e8a836d5f8a5fa4bd88a8130287cc21bc8734170386981ddb858d3dba81788a918140b06480abcf997f5bec7e7f2d989a7df20be37d5c793d7d2e058d7cfbddfb7ce14cc37aa2b5877891b3b8
  | 7, 4 => 0xfd6f68aff760da4af62828bdf0214d36eff7102eeeac7819ecace8f6ea902df2ea5995a1e95dcf15e7c60b1de67ee6c5e17cb21cde17f42adccb34a4dca0f79cdc072e4edbb99604d97bde48d951a140d6f12a17d5d7a2ced55cb1a2d4876499d3b632b0d0e8f364d008aa5fcf291408ceef2316ce7fd506ce52c4facd2be1a2ccfd8431cba2ea2ccb3a316aca6672bfca3a6bcec9c2cb20c9b67325c92456fbc84a286bc4fad20fc4ba6a74c41b66cbc3f01dcec3e14ac6c0a4267ec0662372bfced975bec2c28cbd32e713bd299b96bce62531b9e3b15eb9bba6c6b8e659bdb7e418d8b6e4533cb6945b02b64ae254b331484eb2b1ba1eb2250ec3aeff2d8e
  | 8, 0 => 0xd5d7a2ceceef2316569c8b9034b0cb8f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x689a042181000000084058242004604004048420080a004218112100314c09aa80108605510180a302421a00118140412210c080000080202d4048843020010807100540c1210c080000000000162100e3020000442100000000284040008108401412100e302001a2421010008400880804091086054134084302000900110021002038c08000000c202000388420000024421000008400880108600046040000000001
  | 1 => 0x422006298125441210c0890480046044804841302088204218134448200c0a82420046048424002302689082018100000204404824200460400400842000a9a04218105084038c090880192604d540484302609080718134412210c0a284200460414210c03006090860181000d02108090809182604c104884302a09884218135484008c098009108604c130084302a01a2421810008430080000601084014134484302
  | 2 => 0x18a6210100000210400180810860000210c02026890801181000022108080060908400d440084302002024210135101210c0a8a60908604003000220268108011810000c21080282640906054034084302a810801181000d02108008260908604c140484302001a2421000008403880a80421806015121002302a49822418120448038c090209090604d52100e3026a10801181500c9120c082c420046041640484302
  | 3 => 0x2002410100048038800006290840000304c02020012203101000c12108080000004204000000000248890601810010402480800640904048404841302000002408000084100800902801c604002100a20200200629010010032480882091086040010484202000140710100002028808000810840400048842020009007101000840288019224004604002148420200208609010004800880800841824040004848202
  | 4 => 0xb0900718100085210800006010840400204802020009003100000c1038808008219240400000061000020042101000c10288080040890400003000a202000224210100108314808000301c404001040e2020018a4210150084038c08824201c604000080e20242080071810000002840000240804040000002100000000208000000020400004080440400240062020000860100000480288080064890404001400a202
  | 5 => 0x1a0241010008410080800408144040034002202621080118112080008c09080801c604000180a202240a00118121010028c0800050044054940448302000824210000008120808006880440400240412020010224101000c932080902240046040000806202001020710100048028800000001820000000c01000009040101000510288090a42004604163448430200082201010000912080800281024040004848200
  | 6 => 0x1204101514c9120c080020180400d41048430264890071810000c120800900101c604d02100a3026482424181000002004000409090604002040620200202241011200a038c080048004404000000e100a01080118114484008c0828091086040031084202001084010100000100400004090840400120c0200000904010012012314c0800608044040021448202000900310112002018c0aa242180605502100e302
  | 7 => 0xa007101000c9008808000800c4040010406202001000710100000124408002898040400244022020002007101000003204080068014404000004010200000628810008503880800001882040000085102000004088100000300408000010020400000061020000024081000000384080000014204003140e2020000020881000003244090a4201c60400210062020001804100000c1120808000010820400000c1102
  | 8 => 0x12204003140a2020018801101000800088080064814404001400220200090601010000002040800428044040002806202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x18080200
  | 4, 0 => 0x20542a180285c2c1500050261206808221007838000d0000c180b050240408038180a04
  | 4, 1 => 0x1287048120f04846120a88842210b0800a12040783e1e050003a1c0d06c3417000083200
  | 4, 2 => 0x118186415188c044120f0bc5c00068b4062c0805406000006c562a0a87c52280f0784e26
  | 4, 3 => 0x680876281b000042b1b0e80010110e470130f0dc20361a8d056020f80856130600c0c33
  | 4, 4 => 0x140281202090943c43028208427040246031048243c021b1044e40108fc7c3d07000363c
  | 4, 5 => 0x178d804061791c1c1b158780c2b00118042b1c8541c23068081c060a818000d228e48818
  | 4, 6 => 0x118203c020000c6c151205490221b0383c1f08020002b010202c1e158202a460000c3c06
  | 4, 7 => 0x260ac3c120484856100012c6c4a000e42a1e2483000000781856150f014560a010482a12
  | 4, 8 => 0x2183044232781c0c2b0e8083e06110a80a1d030789c010e80836100a0ac140e0a8083c4d
  | 4, 9 => 0x18878102a0c87406001405450061213ca41b0294406050900c361e1b12c68101180ca023
  | 4, 10 => 0xac000a2b0280a552580860022a07c220e178202621178282a08010d82a1e18078a62e
  | 4, 11 => 0xa8542412030001800118602a59120c02627040d810570f01814581895c100a000580403
  | 4, 12 => 0x2d08c180508078241500148240304008361b040204210048540016010bc3c2b15854082f
  | 4, 13 => 0x18002a222e97000220116c00020288c6c00
  | 5, 0 => 0xf000001533194bc0e3215cc6020f000140000054040a02988c215051803c000017cbc00
  | 5, 1 => 0x341bc166e001b4006c05000126b31878140005878c600001a80469051a000670518c0000
  | 5, 2 => 0x2800f01e339dc0076051d42a742f188001e399c03c1e39028bc71001c02c570a8780000
  | 5, 3 => 0x4800fc0e301f41c7c0e1ccbc15308380060001e4f61500178100e08128f4100a854f262
  | 5, 4 => 0x10790a3642189064a00208064a1b0002a000d8002a1e409bc00003d178942a40000fe00
  | 5, 5 => 0x37088f6013d20414000012800630005400000a879107900054265e071a0140043a182a68
  | 5, 6 => 0x301e0b87300228e61525014bc2b2f16cbc003d9d5021e0a1a0f48105a240005112040012
  | 5, 7 => 0x981c0000000006c2a150a8bc003323400220c15c0c050a8d918362ba2cd029001281c02
  | 5, 8 => 0x3386502110882d0890000f80022341f0d08f470d0005c3c1b0f01e2f014180533878ea2a
  | 5, 9 => 0x252512603000000092341a0f4152d8142a7a39a442a1501018c41e3c1a02a6744128d86a
  | 5, 10 => 0x1500006153c1700064250542a1529258001e2f014146b0000094150f04cf013070000095
  | 5, 11 => 0x3e01400110f0481c6b0019c3c003d01410994c25cf4973e128a40005164001e000d80000
  | 5, 12 => 0x250003c072f27400643a8280a5e4e044d80500244940a11054d08800039369a02928f499
  | 5, 13 => 0xf02c100a000983c054f800b8153c0001c000a800f40a2b80c0a4a0f0380005002780a00
  | 5, 14 => 0xe66736129021e51829440050a80161e399b02a00250383c4a07028ea00000780000
  | 5, 15 => 0x71a14c0002854d60a1b15c3c7f3425c1c4a00178045e00294f0802f0792e1540a90bc15
  | 5, 16 => 0x14fa0b54800006c059ec0e34001a000150017854150f298044a540454e15531783c7d
  | 5, 17 => 0x704d3a053d038e67a571a07e154b0015a00561783cab2baa8bc150015c0a00518000000
  | 5, 18 => 0x10006c6c441cd603625078be0058800548807028f480408796015250095e0e250380678
  | 5, 19 => 0x11a000970f014f470029b0b86807028061e3d9782a983997800b33d028ae1e252c8be15
  | 5, 20 => 0x5b18522005a9787405028002a1c051b12e3605029680000078141e3d008000200170d012
  | 5, 21 => 0x321783c115c97970002b8011000462dc006a001b0220029170505e2b984bc00350ac0002
  | 5, 22 => 0x1800b8020019c061135001748f44928bc0e011a86c00012a42a79320000000578082aaf
  | 5, 23 => 0xa878f0003d078940e202581c0e35000b88800000009632014a45c0012d2e000015c045e
  | 5, 24 => 0x2f1e83c68490082a15000883c1c5e970941e0a9e8ae000012800004ea2578bb3da3c3c00
  | 5, 25 => 0x110013c1e0e02c1c5e540541c07310005e1e0f2643cbf5f1655e1f341a0001e000781210
  | 5, 26 => 0x128bc0a0f3085496001e00c7241054944a05b04006b3380000812f1e82a8a0f300c481
  | 5, 27 => 0x38558a00422bcbc151b15d7c1525800008c398d988346180cde052e0286c150a8003c6f
  | 5, 28 => 0x50b1cbca60599d8c0000000000a028281c0e5780022152500000054c02d0879070782a0a
  | 5, 29 => 0x51f0464a001c02a68253286c0e2c9283c68540380600011292e033985400c9641881466
  | 5, 30 => 0xd8f0093d0246c5c34330007a05204ae1535a44067a00001964a2f0280a3f0f0280015
  | 5, 31 => 0x7a250001c1505228fc1e0f1f0140a65978f40305178000007178f4003d128d0b3
  | 5, 32 => 0x3c0002a0d000159a002515c005e0004d34054e9780a2a070399057000140a4a138354008
  | 5, 33 => 0x511d42a05001f8d88c5182814700015c44a30c000bc6e57b38c6af001d4c27a0f2981457
  | 5, 34 => 0x1b330ae0b251f0bc750018000cf44164062a07220f8001c988946c0f054001000000f400
  | 5, 35 => 0x3459c150002c2a003d088d01e5c15da0a6001886c4a0a800f057001e80c15030acd000
  | 5, 36 => 0x42000fcd2098001400440001c5e0a84cf82a3531cf00a57800166b05000140e0002cbc03
  | 5, 37 => 0xa97800003429cc40541014942225128c4001117854000a9a8966c0f0d0f40015054ae57
  | 5, 38 => 0x50282a4a040212e0e0512800683980cae7a37828ae9c699e06857000781413000001469
  | 5, 39 => 0x1881c5905b593a57029e8e600250283c7b240a82a5c6a800941e2f350e07a5f1acce5e
  | 5, 40 => 0x2f3041a2a3a81c1c1e001e80075250280a68059793a02000d82a5740b5cdc15340282ad0
  | 5, 41 => 0x3c23cae0e250380e05058441c882e054bc0034128904a341e028680b800bc6c4ba5c1615
  | 5, 42 => 0xa6c829140d0a80000cb0a828ae0e1b014041e0f000bc2a3d3603c002ba9c0405
  | 5, 43 => 0x3436c00cb3d038941e2514cfa1b153684a5c0d854384a1b2201c8c5795cea57461e83ccc
  | 5, 44 => 0x251e804005f1cc6c5e2ba582a0005025189600170207c2f1a0004a151e00a0339998007c
  | 5, 45 => 0x4d0ac261125a30c61e2f1842a0a05955340b3a8552edc0d99cbc0a57a700a0e059e0f415
  | 5, 46 => 0x6f028bc7c070d8121b000d0944a072052e075807826022f04c00dd32028202200038568c
  | 5, 47 => 0x1a03c4a0f128140053078001e0507800a3151f0ea4a2f0782600001a00a5e1b0001456
  | 5, 48 => 0x52800a0007074d00034014161c340000c004b80d22000995c22812b8552a860002c141e
  | 5, 49 => 0x34038f41e050c0061f2f0293a000f988d670000145c7a4e8446c604b9783c5e3f8a85459
  | 5, 50 => 0x381e81c1502928c27a059e8bc8c03380f47c001b12e1e30a7846153637cbc7a3e1e4f468
  | 5, 51 => 0x50a83c00000192e0025014bc0a02970d0670513c3c110f2e03c570ab85701e2b878f44a
  | 5, 52 => 0x32391427c2f054ae4b00110147a7181400683d00094b808a8894033c1e894150a929c40a
  | 5, 53 => 0x5f1e800682e000005e3c39406020502c0668002740a5e53340f85e250002a0000000001e
  | 5, 54 => 0xa80800154e808d07a0115c942b0a8540a000000190573e000f2a75f0783c1c0f000d00b
  | 5, 55 => 0x9230144a4b8540400001786c5425008d8c500044ae754b984d0092f0000a03018004436
  | 5, 56 => 0x25001100e0f12816022b97918782f0383c7c62970ae6801809184b059e814b900000bcc5
  | 5, 57 => 0x30038ae5c00028040a2e0006c6b2f07854150187800780000816003c048d0a82500cbc5e
  | 5, 58 => 0x380295c00029e0687e4615c440a2e045044a2e128d0cb250401400000a8005e0f088ae43
  | 5, 59 => 0xbc00070442ac507040b897000d0680334164f4680f1e92e0225008004a0a978f44b
  | 5, 60 => 0xaa68ae780182894680025c1c0a3400000680f02c001e34221880a00014149e5e3340000
  | 5, 61 => 0x7d34d0
  | 6, 0 => 0x4b800226400000000008b9cb80034045c0e1730000000000001c6b003803c6c088000000
  | 6, 1 => 0x75a61d21575381d2e83134c000000014d61e08b80005e08a303ce000261ce00000540a00
  | 6, 2 => 0x75800c400708555800000000000000003c5e35045c0eb70bac00117480000780280000ec
  | 6, 3 => 0x39cf00000014220075844f2004e0d82a00323a5dced3c00102e92f1e46c7875800b800
  | 6, 4 => 0x70a1dde00058280081763a89400709e130e175000bc600a80000783c800f2050000118eb
  | 6, 5 => 0x3840015088443c61003a4007970badd600001cc0a0034270000000000bc0574b8400ea
  | 6, 6 => 0x8b8400eb003a83c0e000000a0000078000078000007c003b1d2790000000004c3a4bc00
  | 6, 7 => 0x650000000073ac00f27887800ac44220f04a07000f00002844bc00789e094eb40b843c00
  | 6, 8 => 0xa600001500075b9c0005753b4f00a003a4bcf40f3843c1e071a1e8737980000ee
  | 6, 9 => 0x89e5100077001c28476221c27900000f8810a8000000003d41c6800044d0e900385da00
  | 6, 10 => 0x45d836753c51e002f179ec916b3840000653980000002843c0008800f60055971500e
  | 6, 11 => 0x45038f0007b854005e00001c200052a00011001cce61e251e55ee13c1e00078003b0bce1
  | 6, 12 => 0x280000eb0024814882f000000008800220b07044007800001d200420000005709cc2ae6
  | 6, 13 => 0x769ac00e607078001151845f4e108801c2e9451e822ef7c87822f8799c000ee00000005e
  | 6, 14 => 0xf028e68a00039181e3c0011e05088380070541c0d4004c260005e7a3a8e6ec253ac0005
  | 6, 15 => 0x7001d8003d1ccbc0e7480000ec00384bc11003b800783c855100a07029dc001b078f000
  | 6, 16 => 0x54e61e00000f0ee0028c0000000015e1e2f001d478003ec00ed3c3a8f2000f0440011
  | 6, 17 => 0x2500022e0001cdd4007080000e154014007977000000070a2816ec70801d2792f04400e9
  | 6, 18 => 0x7001c2780028c000007000000000380161e000000098001e0228a088443c1e74929d411
  | 6, 19 => 0x2f3a5c21e768000000003f1c2e17085558732f000bc2a073b94cec028a854116824800ec
  | 6, 20 => 0xe143001e00008801d2ea399e42200003f514113200000785300000796838400e9
  | 6, 21 => 0x3cba8008070978f65e4b0382a91003d9ec153c9e0e60074abdce000000000ae00044221e
  | 6, 22 => 0x44000007931800001e000000099749e000e1770000000001780011003400000578006cef
  | 6, 23 => 0x13000001e400003c80110003c80000002f000227b7f3c000e144044f200
  | 6, 24 => 0x780aeb00385d4f6089e43ce9003840a000f38400000f028f25e7f97800e9089780011
  | 6, 25 => 0x3c078001e089e1d698709e000e974bad5e0035b401c11748541ce73a800f0000f054001e
  | 6, 26 => 0x3a800000070a48005e0700000e12f34022e1531e5d61100000f21e753a494ea088002ae1
  | 6, 27 => 0x4562057097800a73c39800e600000f000542600a5433801c2003c801d2ea00001c2a7
  | 6, 28 => 0x7080022116617800eb08a300000000000000001e000ea0722200004500000ee0287822ea
  | 6, 29 => 0x489e1d698071e0006854178000e02800be003c000000539ac1ec110f178f4cc0aa480000
  | 6, 30 => 0x753add298431cdc0004b9e0169708a642a882e1a0b88c3c839d60e748541ce100001d48a
  | 6, 31 => 0x61814000000001dc780a9cc005e0a928d4e1088000079508000000003a510ea073401c11
  | 6, 32 => 0x2f3a90c15003a83c7800001c0000002dd464751900000450001ceb001e4001170801cc00
  | 6, 33 => 0x70839c011000000011443c1ec79053bc0a7970801d87950844001500001d67370800008a
  | 6, 34 => 0x73398f28077bac940025001d41e0a8000079001e02a0074ab8ae0075b80f05e0f01422eb
  | 6, 35 => 0x28d8f27874bb1c28839c040057003a422000abac0000341a0220a4c00000112f001c2ea
  | 6, 36 => 0x3c001100000054006c002043c8170b85d400003b400111b000001e07045c200000003ce1
  | 6, 37 => 0x7084400e07084400e000385ac6f5c15dd68508b85c2e1000442200759cc0000089cc2278
  | 6, 38 => 0x2ba5c0000703acf21e81baa04eb0015dd600000443ce10880108e10f1e5c00a7b3a8d8ca
  | 6, 39 => 0x3c3a40a153c828d0e7001e0f0000f0011488708d9d6ee4401494e007129dc5e073857011
  | 6, 40 => 0x1c2be3c4140000749ea087a7098c00000038552ee088002a7c001781411051e00011
  | 6, 41 => 0x708443c0008baddc117a178005e830011015780443c7808b85d2eb00000b878780000015
  | 6, 42 => 0x8801d400708140067070015c0000180f0e108800005e002f800002f1e0007874b8400e1
  | 6, 43 => 0x7a38422ef000003c1e70045e65f70800bc150001400ee75001c0e130000010702a8d02e1
  | 6, 44 => 0x352c1d4ea3580000ea39badcc8a00001ec050a9e5cc1100385d894441cdd69a088000005
  | 6, 45 => 0x8800bc00000440036339e01c7300000bc0000001e0113c1cddce13c800f21e002611800
  | 6, 46 => 0x75184d48875044f0a83c8d800780880000e13c99c227300384000008b85d45e00038d600
  | 6, 47 => 0x703bdd6e077380f4792f3b4f0e2769e000793c000f079001e00000313a8bc00843b0e611
  | 6, 48 => 0x70801d478029d5c075751a00000323ac2a7953385a0000a801d27976801d211001843ce0
  | 6, 49 => 0x3400000e13c8780079089e14ca800179c2e97b3a5d8003c000e60000179a078088001c0e
  | 6, 50 => 0x56000f01e461f0bc00753d83c1e70855c2001b128f0e70f001c25e00015c05e00425ec05
  | 6, 51 => 0x3c00000780017800110038560113c801d6003c800f00e00000000a002282a7075878f479
  | 6, 52 => 0x7001c05e0017800000a9e400003cbadc2783cbb000e9003a8004a752a0e00000380160b
  | 6, 53 => 0x3cb85c28715001c2e100001d44a74bb000e03c3d000e175038f068001783c78250000000
  | 6, 54 => 0x5e001d6eb029780a7808b9c002a2f0011e0008801104a00398bc0e0a9e41ce1028281411
  | 6, 55 => 0x3c15cae683c000f25e3c9791061701b0d8883c03800e170ba800883c0540000003a9c2e1
  | 6, 56 => 0x28002a9870044f0113c800bc7839845d41170800141e053b4bcea00384bc00001e1c2b8
  | 6, 57 => 0x5e0025c22113c9e0f211759e0f0be730a97cd070b85e07c70b4000113c800f211
  | 6, 58 => 0x79001e0f01e4b84422c52e045a800461e0f65e68001d4ea708000000
  | 7, 0 => 0x3a4f0003c3addc0000001d20000001d800001e1d2003c00000113cba4f000089e02200
  | 7, 1 => 0x3c000000000000f0003c1e1d81108800001179801ecea0000022f03c1e0f078753ac22ec
  | 7, 2 => 0x3cc000078ba8001100000f0110004422003c84400783c04400110004422000039c0011
  | 7, 3 => 0x8801e0ee73800007800001c278001e000ee0004400003c1e0000070000f2f400000f078
  | 7, 4 => 0x731e00078000440078003b4000075001e8110039800003c00000e178844f0783c3c0f200
  | 7, 5 => 0x89e1c27870b81d278089e422007484422ea701e422003cba9de0008bcc00113c1e0f000
  | 7, 6 => 0x3c1e1def6001e1c20008845d20000001c20008800f0000000000003c38400783c045c2ea
  | 7, 7 => 0x3c000780000022ea08800f01177000f01108b80f0f1003b40000751e1ec78000002200
  | 7, 8 => 0x3c9e4007876001d41100000f2e73c000f0783c045cee63c000f078003b00000089e00000
  | 7, 9 => 0x8bc000e1708440078088000011089e1c2e13c045c2e17a1e0f07808bb9e8e03c000f011
  | 8, 0 => 0x3c1e0f078
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 41 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 32 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 41 → Z 3 i = true := (range_split z3_0 (range_split z3_16 z3_32))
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
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_448 : ∀ i, 448 ≤ i → i < 464 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_464 : ∀ i, 464 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_480 : ∀ i, 480 ≤ i → i < 496 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_496 : ∀ i, 496 ≤ i → i < 512 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_512 : ∀ i, 512 ≤ i → i < 528 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_528 : ∀ i, 528 ≤ i → i < 544 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_544 : ∀ i, 544 ≤ i → i < 560 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_560 : ∀ i, 560 ≤ i → i < 576 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_576 : ∀ i, 576 ≤ i → i < 592 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_592 : ∀ i, 592 ≤ i → i < 593 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 592 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 593 → Z 4 i = true := (range_split (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128)))) (range_split (range_split (range_split z4_144 z4_160) (range_split z4_176 (range_split z4_192 z4_208))) (range_split (range_split z4_224 z4_240) (range_split z4_256 (range_split z4_272 z4_288))))) (range_split (range_split (range_split (range_split z4_304 z4_320) (range_split z4_336 z4_352)) (range_split (range_split z4_368 z4_384) (range_split z4_400 (range_split z4_416 z4_432)))) (range_split (range_split (range_split z4_448 z4_464) (range_split z4_480 (range_split z4_496 z4_512))) (range_split (range_split z4_528 z4_544) (range_split z4_560 (range_split z4_576 z4_592))))))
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
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1728 : ∀ i, 1728 ≤ i → i < 1737 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 1728 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1737 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848)))))) (range_split (range_split (range_split (range_split (range_split z5_864 (range_split z5_880 z5_896)) (range_split z5_912 (range_split z5_928 z5_944))) (range_split (range_split z5_960 (range_split z5_976 z5_992)) (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)))) (range_split (range_split (range_split z5_1072 (range_split z5_1088 z5_1104)) (range_split (range_split z5_1120 z5_1136) (range_split z5_1152 z5_1168))) (range_split (range_split z5_1184 (range_split z5_1200 z5_1216)) (range_split (range_split z5_1232 z5_1248) (range_split z5_1264 z5_1280))))) (range_split (range_split (range_split (range_split z5_1296 (range_split z5_1312 z5_1328)) (range_split (range_split z5_1344 z5_1360) (range_split z5_1376 z5_1392))) (range_split (range_split z5_1408 (range_split z5_1424 z5_1440)) (range_split (range_split z5_1456 z5_1472) (range_split z5_1488 z5_1504)))) (range_split (range_split (range_split z5_1520 (range_split z5_1536 z5_1552)) (range_split (range_split z5_1568 z5_1584) (range_split z5_1600 z5_1616))) (range_split (range_split z5_1632 (range_split z5_1648 z5_1664)) (range_split (range_split z5_1680 z5_1696) (range_split z5_1712 z5_1728)))))))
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
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1300 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1296 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1300 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960))))) (range_split (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120)))) (range_split (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 (range_split z6_1184 z6_1200))) (range_split (range_split z6_1216 (range_split z6_1232 z6_1248)) (range_split z6_1264 (range_split z6_1280 z6_1296)))))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 277 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 277 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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

def target (x : Fin 5 → Bool) : Bool := (3236615551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_128774__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_128774__k11_aux
open TableSearch
def target (x : Fin 6 → Bool) : Bool := (17447783518589911039 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
def f0 (x : Fin 6 → Bool) : Bool := (13901157945211289599 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3236615551 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 5 f1 9) : False := by
  change HasCircuitSize 5 PEqualNP.Outside.V_meta_128774__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_128774__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 6 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 5 f0 true 9
    ⟨fun i => (7 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (0 : ℕ).testBit i.val, fun i => (7 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_128774__k11_aux
theorem PEqualNP.Outside.V_meta_128774__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447783518589911039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447783518589911039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_128774__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_128774__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
