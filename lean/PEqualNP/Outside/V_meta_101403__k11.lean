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

namespace PEqualNP.Outside.V_meta_101403__k11_aux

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

end PEqualNP.Outside.V_meta_101403__k11_aux

namespace PEqualNP.Outside.V_meta_101403__k11_aux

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

end PEqualNP.Outside.V_meta_101403__k11_aux

namespace PEqualNP.Outside.V_meta_101403__k11_aux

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

end PEqualNP.Outside.V_meta_101403__k11_aux

namespace PEqualNP.Outside.V_meta_101403__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_101403__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_101403__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_101403__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_101403__k11_aux.BaseMask_aux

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

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00cc00cc000000ff00cc00cc000000ff00cc00cc000000ff00cc00cc000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff0a00000000000fff0a00000000000fff0a00000000000fff0a00000000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff0cc00cc000000fff0cc00cc000000fff0cc00cc000000fff0cc00cc000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfff0ec00cc000000fff0ec00cc000000fff0ec00cc000000fff0ec00cc000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_58
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (18, 26), (24, 26), (24, 56), (34, 42), (40, 42), (40, 56), (48, 56), (50, 58)]
def r1sG : List Nat := [10, 10, 18, 24, 24, 34, 40, 40, 48, 50]
def r2sG : List Nat := [26, 42, 26, 26, 56, 42, 42, 56, 56, 58]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [26431903509018]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831c36e27
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcb9dffe6f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(13, 45), (20, 52), (21, 53), (24, 56), (25, 57), (28, 60), (29, 61), (36, 52), (37, 45), (37, 53), (40, 56), (41, 45), (41, 57), (44, 45), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57)]
def r1sG : List Nat := [13, 20, 21, 24, 25, 28, 29, 36, 37, 37, 40, 41, 41, 44, 44, 48, 48, 49, 49]
def r2sG : List Nat := [45, 52, 53, 56, 57, 60, 61, 52, 45, 53, 56, 45, 57, 45, 60, 52, 56, 53, 57]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [54035674380340, 54052787139640]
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
  | 0, 0 => 0x7ff80f00fc1f1e431f3e1b55
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffadfd5f5e575f3e3b55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (14, 30), (14, 46), (18, 26), (20, 52), (22, 30), (22, 54), (24, 26), (24, 56), (28, 30), (28, 60), (34, 42), (36, 52), (38, 46), (38, 54), (40, 42), (40, 56), (44, 46), (44, 60), (48, 52), (48, 56), (50, 54), (50, 58)]
def r1sG : List Nat := [10, 10, 14, 14, 18, 20, 22, 22, 24, 24, 28, 28, 34, 36, 38, 38, 40, 40, 44, 44, 48, 48, 50, 50]
def r2sG : List Nat := [26, 42, 30, 46, 26, 52, 30, 54, 26, 56, 30, 60, 42, 52, 46, 54, 42, 56, 46, 60, 52, 56, 54, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [30847196998170, 41841943910954, 55096212986424, 48439114340906, 11210505204762, 41876168776244]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2bc9b0b0
  | 4, 0 => 0x42cf989f37625805
  | 5, 0 => 0x9e7b792b85d3f3cd4e683ff44a759e84482da8f11a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00ab5555555400000002aa82aa82aa82aa8550055005500550088888888888888895554000155540002aa82aa8000000004400440044004400
  | 0, 1 => 0x22222222222222220001555400015556aaa8000000000005050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6250421434
  | 5, 0, 0 => 0x6248b506483a50625435629483606248050628375
  | 6, 0, 0 => 0x624835
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0fff0000fefef0f0f0fc0d0dff00ff00fe00000000f
  | 0, 1 => 0x3f2f200ff00ff000000cecec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x50a0a0fffaaaffffffaf5f5fc5d5dffaaff5fffaaa85555f
  | 0, 1 => 0x3a2a2005500afaaaa05cecec
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd8a06880a92b75240c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(10, 26), (10, 42), (11, 27), (11, 43), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 26), (19, 27), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 56), (25, 27), (25, 57), (28, 30), (28, 60), (29, 31), (29, 61), (34, 42), (35, 43), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 42), (40, 56), (41, 43), (41, 45), (41, 57), (44, 45), (44, 46), (44, 60), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [10, 10, 11, 11, 13, 14, 14, 15, 15, 18, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 28, 28, 29, 29, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 44, 44, 44, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [26, 42, 27, 43, 45, 30, 46, 31, 47, 26, 27, 52, 53, 30, 54, 31, 55, 26, 56, 27, 57, 30, 60, 31, 61, 42, 43, 52, 45, 53, 46, 54, 47, 55, 42, 56, 43, 45, 57, 45, 46, 60, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [45144891464234, 45248339784749, 25353849809434, 48598245783604, 48439130659626, 45299677344824, 27535726881306, 56200036358712, 42979992148532, 45248339520045, 45204785207864, 41841960753962, 31951003331098, 55139481759028, 43005896825389, 54035674380340, 45144890743338, 12314059093034, 45145260562986, 11210522438938, 31951003593242, 45247970685997, 31951121033754, 48598212680248, 31985312999962, 25353933108250, 31951002872346, 24250043149082, 11210252301354, 48439131446058, 32010880757018]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 4
  | 4 => 30
  | 5 => 413
  | 6 => 1539
  | 7 => 736
  | 8 => 44
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda52a398d2edf528aa52594229b74393
  | 4, 0 => 0xf0d0b27fd8e30398c48bfb99c267869da3286c05a29550439ea3e7d09ba77beb956c318c940d5214897e639d845a10f17e1ab2667860eb0975d1df8c60e2c7b75f8ac3055ada632d54ed2da4472ff35525add1c01d0797021b33f8ae184dcc5f15a2e89211e84ee90fe461d40df0122a0be70d89006c3bc4
  | 5, 0 => 0x27d607d127563eab273a75b426d3b89426ad3436269b1c9f260d3f3d2606a08f257fcfa1257e9f112522951024b5f70522ee54862299ca8d227aa822224bacab213a39ef21183c78202215df1f9a5d1f1f7a58061f627c331b6eb7cc16857985145fff211447cd8f133b263512ea2aa011baa74c11b9f2c0119a03aa10b6034d0fce16a20fc36a820f7caaf00f1501bb0df5b9800d213aee0ccd90650cc2e2050ca3b5de0b7d9c190adde11d0adbf49109c47064097748b2086cc417084147320830d45e0806491007be988e07bdc88007117d27066ab22d05355b7f04bf5d7102d056d1020454b301bd51050194d21b00fee3660093379c0039208f0002c47c
  | 5, 1 => 0x5237a80f515f90cf50871c23506f3dfa4fadc8374f6d964b4de3b8224dd2cdd74bfca0014bd18b024ba9d3944ba12c154aa0b9ac4a9dc08949007baa48fee02248d6684f4883978f4700504146a2501145ddf1fe457a83134497f19143fe7619425e27e34139eabd41123bde4080d3303f9dd6533f069f373ed9f53f3e08ee0d3d3683273bd2fc833b4f59503a2b32123958e9cf384e3a2837a20689377c4b01376999a835fd760534c043b834b57b4934ab20db330ca91932dec13332c4e3c732476d8331df7745305ae0fd2ef1597e2e9ea1332cecb9172bf70ea92b2676e22a1021352a09a9b62966dcf128c62663288a31372875522128662f9f2816bd2b
  | 5, 2 => 0x7590c580752c756a746ea83a73de07d9734937b57326a7fc7316b3f472e6b64f72b3bbeb71afae777042829b6fbb48c76f182f276eecf18b6ee6f3eb6e972d846e3289eb6da2c3fd6d15a3366d110f406b0fd0766afc36306ad068ff6a760b4469a79e89690053f467cbc8c366a6fc8265efa627658b7e4665121ea2647569166456e1066410800b63f101d6635c2a6b62d9530b6103cfd15fb4bd235f937b245f5389eb5e095e845d4978c85c6837255b728ca55af29b255a7c68465a57c4cd5a3b2ca35a348d9e59c564ae59ab2cba5981a2a35925beb8577df6a5576fbc8856bc5a8456736bef564825d155fcb37b54a56f3654404f98536daf9b5237ea60
  | 5, 3 => 0x9978a02d991ebe6598ca441398a8812798801179964a6b7c961c7a2e95e33047957a898b956a3b239491fda0948480a3947c9a8293e24c63937ede1692bc82e091f96d3d91c655dd919f1302914558899017ae248f9531948f4176b68f1007858db638828d7e484c8d0f4c2b8cdd82d88c5eaa188c01dc568b40f3fe8af30db18908f57988a4c6bd885a88c68690ca6e855a1afe854025e0853528a383b2380c82c5cbcd828f06a3819a332980f48cce80ccf06f8028df8880065f947f18ddf37ef205657e55f9797d71f91c7d3fbc977c38a0bf7b8f8b417b804df87b1c6a0e796f594779686d54781ecd2f7802db0077b69b8a76360e7f760dcfad75ae9850
  | 5, 4 => 0xc5a903aac52eab63c5238176c500c70fc468735cc410d131c3500cc5c2f2f18fc23fa141c15b7b7ac0befbf0beda7ff6be2392f4bdd818a3bda97202bd542b66bd4d9033bbce3735bb57f9f7bb15de73baa427acba99b64fba346190b957f6e6b87d09c1b8495ae6b57e9820b515b525b44eef18b3d95368b3d5c246b3332f4eb2e1b3cab27f8d01b020ca81afa8b1b2ade7606aad992771ad7cfa9ead085fb9ab543f8dab23472da9e88b07a935feb9a82065a9a7fed1d9a76120f4a6da9366a671365ba66e41f3a5dfe605a5a338c0a500f1bca2ff17439fc89ee89f3a8c389e6d312d9e1ffec29c5dc4679bd9c28e9b57ae319aaf92109a02608499cb3b8b
  | 5, 5 => 0xf01c11e4efd22c5cefacb620ee184f9fec93d382ec496f75ec190acbec092fc5eb93229cea56e65ce8c373b1e8ba8200e7a8f72ce5771313e561f2e8e48539a4e445eae1e4359040e2db2f86e26a664ae22d262ae08fa81edf24cfe3de01953fdd4eb7d5dce84308dbaeac6adba1dff3db45cdabda82ac00d8c9c793d8c44284d897b062d87f7e8cd8422a7ad6c2457ed69681d0d650c685d62cfa80d5c35987d405a30fd35eb637d21dff70d1efc20fd19ddb47d0942bced018203acff146fccedb5324ce4c2f42ce087972cdf66d2ecdf06e1dcd65d29ccc6bf7f0cc335707cc0f7fbac9bc5035c94e4a3ac939d439c8bc0c12c6e7b483c6e09e67c6672289
  | 5, 6 => 0xff97bbd8ff28b71ffe147330fd8d190bfd72fc52fd53bd84fd2d7c53fbf6abb4fa7b49cdfa3f696af9664835f946ca00f8c28c4af8bdd225f7f44163f7cbdd06f6cc7cc8f62f130bf61d5d3cf4bc5daff4a5a62ef4894d21f28402b9f26f7ce8f211795ef1f11e72f16a8c5ff10e4efcf01f9ad2
  | 6, 0 => 0x88b9c37085f2513083a62ce082a043d08161621077e2f7107650a630756736a0740f9780740f164073fa10a0730cf00071ebcc607103883070b6e27070723410700674a06e984f906e845d506a21a96069139bb063edf00063e36ac0629e3f6061ec7a905fe04c005f572fc05f0b8a105c54fb805b74e7d0574c1520573298d0558271f0514ad1204ee497a047724df0464bb470462e13503f8974c039208d603413e150320d5bf031706ff0306fda90253055d023e59480207ae4701f0378001df652201d24d15019467fd01925d2d01770a7301766d8100d4b60800a0b27c0091daa4008d0c0d006538810056d6c5004e52560046fbbf0012918d0010041b
  | 6, 1 => 0x14409076143683af1429475b142861a113e9ada913b13c8e13115dd91305c50112d28b1a12bf73eb12b7be211226c115121e890a1217275511cb6ff6119a03aa1182c6e91149d8ca108dfb00103477ae101b730e10009c120fb57c4d0f856abc0f7412130f6d16f40f491b790f47b66e0edb34720e80c1580df4b8f00db0d3410d5babb30d344b5d0d15547d0ce919930cdbf8f60cce62560cc2e2050caa62900ca4f57c0c908a7a0c7aa9730c5be1980b781d8b0b697e550b62009d0b5c9e590b1419d90b0f9f020a8238c00a5b29360a47d1450a3edfed0a37fac90a0aa76c09c47064097f4255096a479e09318c3f090ca4c608ee83a708ec55a008a115d8
  | 6, 2 => 0x1eda63d71ea7e76f1e6c83fa1e43f85c1df766ad1da1be511d76f6611d7550671d3ed48e1cd705891cb356241c66a8791c512d171c44150a1bdfc2701bdc203c1bb968751b7721b91b59c8011b4f49211b1e7a201ae554351acf5e891acabce91abd9dc01ab002d21a81704b1a5d9a741a4bcaee1a3d0b5f1a2ff4b41a20168419cef48a19af0e96199e25b2198a28e31987414b1982af9c1928061a1916943218d450f918a2887018917f94188acc7a186392a0180126b817c0a24a17b900e1178dfc021788ef501783d36c17744cf817709b881746a36f1736d9ea1702112816f8a2b7168ad2ca16452b981623e9991606bed515f4674f15b473981447cd8f
  | 6, 3 => 0x274a42c52728c9152727f69a2703085a2701443b26aab89b268aa00e265652fe2652e82125eb7b9e25e91c8225e1b8d825db464a2591c76d25776260255e109a24e7ddb024da8a1d246ee1062443e0cd24367886243332722422761e241a1c8a23f30f8223ea833723d557bf23d0090123c61433235fe5c22352cdb5233b416722e6249122e4e3742279c58122756ab9224f4f82222ad20a2225bd2e220e8aa621f40ce021e938f621de173421dc168d21d6d2582161b76a215a0dca214a2d02210d82f721090dae210679b920fd6b5a20d1f9c120ca8e6920c3fe2c20a75a51208e510e20171dae1fd586631f4ed7a31f4a28031f11a54f1f118f3c1f04e662
  | 6, 4 => 0x33ad93b2335d73ff331278fa32c3ca6c32a284ca323bd5343231cd2032243258322057b63216e77831ffc3f7317c00153161e8d8310afcac30b6f38d30b17a1b305bb512300f6c343003045b2f89bd162f40034a2f0560702eeab7a52eb2f45a2e3e0f752dedd1902d7eac952d31b1902d20c41f2ceb62442c9e3e222c8fd8572c7da6542c39cd0e2c3375952c32132d2c25485b2c03c04f2bd8dc532bc998c72b7d99b12aef28452ae868082ae33e892ad82ba32abba3112aa4a6182a9101a72a4d8afd2a44c0c92a2da8412a2941c22a21adcb2a1cd32229d9a62a29d5074629afe01a294cfc672916daf82846b0ea281aa24227bf8f0327bf34902792899b
  | 6, 5 => 0x3fe5fcd83fddda9a3fc27db23f8979b43f6a061b3f610f843ed9fec53ebf5c103e471fb43e12c7723d9545a13d292cba3cf58d303cc1d84a3cc117773cbe633f3c5d338d3c4fdf293c39a1b33c0310b83bd217023bcc4b8e3b7841ae3b1ea6523aefc9ab3aa1aa6a3a4b0b373a3b06ec39a255f5395f96ae390e7ca23903212e38ef18633859bf82383ffab637ee6b11379ef89d37495683372107ca3710c81936f0090f36ed2d8536ba470a36abc34b3699b745366617b53651d89e364194093640709b361a740f3582312935688fdb35389f973506da8334fa509a34d5806234bd92e33465e45b346309de3461b8743459aef9340feda733e1110033d82919
  | 6, 6 => 0x4a4de9fd4a42026b49dab08a49cba35549b1cb3f499b5245495d6e66490b118a482f817747f6dbed47b0275a479a797b476d8aaf47610a6f4710061746f8474e467786b7465d31f0464aa448463570df4619389b46120bbc45eb319d45d63c9845c4616d45701e224559780a4555d85f4516d08945166e0d44e3171544d77e7344c1e7d344aa8ae14495af1f448e9c834479c384444b6e1f4421a80f440eb6c143cfd02243bdc425439cf8a64357dbe9434e492e4311031b4309704442d714a7425e27e342588bbb424d1f39421d8d7541e6b4da4197cdb141837c26417c124841623a3240fb2d0a40ea21b540e81f6040dbef8c40d12eb84050975740437f4a
  | 6, 7 => 0x53ddd8b053b9ba09535e580c5302a98252b0740e52969bf852144beb520d5c2451df5f6351af8c1e51a7fdc351a7e82b518ce16f5154845a512e85d850fa6a2b50e906c750da5c0050c083ea506de619502c152350090ea24fcce5404f5a6fd74ed4d1d34ed4afe64ebee0054eb0c7724e78d8a94e5bd89b4e50368c4e4a17d14e1ebec24e1590504dcfc02c4db9c2c54d96b5c94d8440ef4d8203174d595cf34d4c66a74d24b39b4d0678c84cfd03cd4ce69ba94ccd68b54c7d48184c708b194c4ad1124c2526b84c1f8ee84c11b54a4c030bc04bf008b64ba07d3a4b3060ba4b0d08f74b08190f4afdc56b4af290644ad794c24ac7ada64a8eb9b74a530523
  | 6, 8 => 0x6078f97c605add076058ae2e604f4969603b2bc3601ccd3f6010ab1d5fc4a3aa5fc3745d5fae7b465f903a615f8a69be5f77abee5f71edf25f31b6b85f1f3ab55f16df6a5ede85a65e7132cc5e2d95755ddeb8575db7d40d5da9a92c5da62f275d7c96365cea7fbc5cb20cc55c70547a5c7050cf5c64fbb55c1ba14a5bf5441b5b9160315b59c6745b45a6f85b13189c5a7bc2d35a2cc3f45a28d6055a1bbdf85a17dc6559452015594090be5923049658ec8b5b58dbfe4c58bcfd2358a70777589b9a1a5896ffd45893c352584258bc583c4213580f57e75711314456ab69a85697767c55ff2e3755e38a7e5597600d5575c0ad555007d854b65dcd54552b86
  | 6, 9 => 0x6adf5d8d6a9ddd186a85f1cb6a7ad6976a74f2846a69c1dd6a4ef8b06a4a0e886a3e48dd6a3a3f936a36bc4969fdfe6a69db693d6933682c6915d84d68fa1d18689eda76684ad85f6821124f6805512f6802a6036785dc5d676ecbc267353b4c672649d66724a55566a1b75366a04080665cb1ba665218a56650239265c7f1e16594d10b657ed0ec6539ae46651f5e41650679ec65033ab064ef0a7e64dc587464b5915964519a75644dff79641f25de640ebfb863f6147763e8e7d063b2ef386383c832637f2716632aacbf62ef45bf62d8cb5d62d66d5562b51302628b0288628562b16251bbfe624689f4622c5a9960f6988460f2734e60c081b760aa8c0b
  | 6, 10 => 0x75cd0a4575985b987590a84d755c77a1754c51fd752f1d1a74fcc201746887187452eaad74391d8f73f21cfd73ddfea87398bb7d7394cc8b73241c627318cf6c7317046472d43c137289d0a072472a7e71fe05ed71faf6d871e7969571deedd171c71b6c71b8b9ee71ac95c371a64ce87198ee0471898f427183ab2f715db15b7148469c70539c7b703bd37270259ab47008d5c36ff442ca6fddc38a6fd76ce56fb0589f6f6877c96f3cf8956f2dc9df6f0cb6a46ed9c95b6e9fd2286e8e9c7b6e89a2ed6e7d846d6e1a15ca6db1357f6dab05176d6919666d49bcf46d11c6576c5e9d666c55d0e46c26b92e6c11f35b6bb673cc6bb174bc6ba6239a6b0f7057
  | 6, 11 => 0x80a2987a808e312780867bdf8041186a803ce6ed80004ef87ff4ae5b7fdeb8af7fcabe0d7f7faf457f5b88137f5697167f4c7a877e7658d47e6b005c7e55f9797e43cc007e1f7e6e7de56a837dd684707d19276c7cb55c377c9ddea87c8d51b07c6b304c7c0994bd7c01d0737bf5a1917b804df87b6ea1597b62a7bf7b1c54007b0e48947ae0c2057aaad3e87a98c0657a980be87a67c9f27a2788177a2269da79fe46b679eb1b2979e743ee79cf4e7579bc3e8279836004794fea9c78d00fb678c1b50e78c0ffaa78b9448078a727947891b1e478888f6678684e627820b7ff77dda36877daf17977d78c9877171f0576b7804a7692210f7603a2dd75d742a0
  | 6, 12 => 0x8a269ba189c7d8fd897e3b2c896b338588e731cb88d6051288b703e6888a4536884f57a2882e49bc880be35d87d2994587a34c4387997d83876245c98739bb5087347efa8701134586f5a70786acf24a868e67f0864973c88600359085bc2eb185a0c5fd858cd2d18587d0488581ade9855e7e3f854780948534d07984e7af0584bceff1849fcae68498e7e78490d644848895c784554478844d313284224d3684075be383fd490b83f6411183eb4a3b83e9bdfd83db0476839c2c8e839ae2d88341e6cc82ee16fb82cd4fca82be7ae0828f06a382771924825f1476822b0cab8223170d819b4b088160873d81536f3080f5fc9980e01cf380d5b09b80c3e09a
  | 6, 13 => 0x9419aea4940855f693f89705935f6e7193157a5292f9ae4292f5b0a692b0680f924e073f920875dd91e648fb91d7069f91b1507e919d96c19180cfe5917c4a27912cd91491131a7590857e20903926a68febf4d98fbe19f28fadb0348fa6d0d78f9531948f93f4a68f8cf8c18f648a5d8f5a36088f1d7bc08f1475508ea119658e9d47588e9053338e7a40d78e5c568d8e4fc69d8e1f5cec8e19b6d98d8b54dc8d52b3f38d4d1ccc8d2051f08ceb33998ce19b978ccae75c8cac7ac18c917c328c848aed8c5c99298c50b5c68c4249a68bf6bda28bee730b8bc0dc318b6e36028b6da3778b5be9dd8af30db18af19b8f8ac8737d8ab2318f8a7a9db88a5f3d6c
  | 6, 14 => 0xa0a63845a078558ea073a566a06fa8c1a044e52d9fe39e249fd6c4389f67cab99f39f7ff9f1bbe409ed629319ea6c2f29e9842f79e2dbe589e209c369d0683be9cd00f1e9ca21a769c9854c09c86972a9c7f14889c72a3fe9c4db9bc9c18e74f9c029e899be6e58a9b6f6d719b5bb1f19b29ce359afff91c9a8bc5439a7b49239a5080a49a4cbdd799cced0999b6e7dd99234a2d991f47cd98f06b2698e8341898e2708598e0281f9891466397ef796d97b07d6e979e7853979436cb9794217297680ef197349756971839ac970f1e1d970397c796e3c84d96ccd29d966428179582637995500026951fac0194afff55948c81099485ee7f94831296946f1f6a
  | 6, 15 => 0xa8dca043a8ca7341a89c4f66a8758606a8527f85a84c9b72a826a19ea8251c4ca7ebf9c1a7dfe943a7c38a13a7741fd7a76b4f4da70aed3fa7097df3a6d1c606a69ed299a6768364a655fa48a651a406a65095b0a64474bba61023fba5e581dda5ce4d1ba5ae1eb4a5ac6c54a5732f1aa57157dca54674b0a540426fa538771fa50b6406a502c4fda4dbedc0a4d93d1aa4c34adaa4b3be5da4a15403a4a14780a406231da404d5f4a3e4c9d5a3dcfb7aa3c7f93da3c502e8a35679daa32441f7a3209d3aa317abf2a306ec2da303ad69a2dae39ea2d4afa7a29b5c30a2981476a279624ba22d274ca218a61ba2060fe6a1d0719da172db3aa11dae43a0c6eead
  | 6, 16 => 0xb354387ab334208fb312af53b2786b4cb2614162b24f30ddb23f27e3b1fdac51b1cdb263b16c7579b13c9edfb137f4a1b135d172b1001cd8b0fc2df8b0ce6252b0cc130cb0af902bb09b9061b0790a9ab061798eb0560419b0502006b04fd04ab03b1c5fb02a2632b00b423fafedb434afd73875af81c9c5af5aa227af3e8a8faedafd7baec12565ae865e5aae7a07f8ae1a8a93add0281aadc67693adb0a893ada61f2ead81abe0ad40cc1bacf145b3acd99b96acbf8180acb66c0bac614bdbac5ada38ac472fcaac1f603dabd72b8dab94a992ab857edeab84e26aab59fe6eaaebb425aade6832aa9730b5aa939139aa5dbcceaa57abf3aa25c833a9310235
  | 6, 17 => 0xbf30ed24bf2535d1bf131bf8beff635cbefd328cbe9b8988be8bda16be86f9c0be63ddfabe4feae4bdeeac33bd661093bd575833bd040086bcaf6157bc90b0a3bc77d7dbbc6660adbbf71f93bba6d0a2bb6563aabb37a523bae78f97bab6ad22baaf0255ba62f125ba39020eb981ff13b9720104b96ffa0db960c546b957f6e6b95247afb906c6e1b8f3fceeb892642bb87632c3b8679c3bb864fe22b8448a1db7beecdcb7b293d4b7809a34b77fc725b763de43b75e26bbb73bf9d9b72aa130b723a611b71c2859b71ac2efb69c3b95b6632867b5f971cdb5a0a8acb53b688ab533f09fb4be85ccb4892d2eb464d06fb4576ebcb42846ceb3e42bf9b3bd8432
  | 6, 18 => 0xca2828fbca21f1c1ca1294d6c9f55571c95e30c1c949a14ac8bf9ccbc889fe93c85246a6c8054533c802f5cdc7fe9fe5c7dc65bac7cdaccbc794af50c783f4afc7807e31c77924bcc75d6f1fc74f6e12c7230208c69f7bf1c69f0e1cc69ee3fec660c4d6c646c6bec621d4a3c6062cb0c605f2aac5fe88ccc5c733adc572457ac55ca894c55adcc7c49a790ac474c93ec4730332c45e967bc401210bc3ef848ac3cd2713c393d79fc34137aac3404222c33a4fc1c305d83ec23ae89fc2252c64c18412e0c17b45e8c15b7b7ac1558437c152b6cdc1438dfbc10a2705c0c020cbc04eb674c0415b97c013389bbfc27170bfb71b14bfa6987cbfa11cd6bf7654e6
  | 6, 19 => 0xd732ea92d71c8b9dd6d828a2d692535fd668ef51d660aba2d5ef5dfbd5994774d55cd284d473ac8ad454066cd42af41fd3f3c708d3b530abd398fd13d35eb637d329cf76d2b65212d25d976dd23889ebd2303464d228ce82d1ddd35fd1adc1ced19c6925d1956e06d11f6974d0d35e2ad0654eead0473762cfad373ecf9e104ecf933ecbcf8a30bdcf844caacf5e52d6cee1f3a6ce8f36dcce889795ce870f6dce68f660ce5d270ece4e19d9ce09773ecdb5318bcd95c2e0cd15e7facccc8a9eccb940fdcc9e6ccdcc7e25e8cc669043cc5b6dadcc276f8bcbfd5241cb975c33cb86109bcb7a0fdfca9b7291ca6697cbca4f699fca33ecfcca2c631eca285eb4
  | 6, 20 => 0xe1989ce6e164f719e12616b9e122b797e112c699e0db269ee08fa81ee08bcb3fe077ba9fe077421be02bae26dfef47acdfbcf95bdf4a8428df26eacbdf03824fdeff5c9bdef69e14deb9fbbcdeb61762de6e0245de6c73e5de3eef08de3d101ade0db141dd77a033dd71a4dadd580b4fdcf9d80cdcbda979dc91ce6bdc798579dc742200dc6ba1d7dc103e16db7f9394db027fb3dae1d3b3dad631a4dace1da0dab3238cda929287da6bd1c7da611c01da3fbdddd9745255d96efa81d912a137d90b1697d8f58235d8ec8c0ad8d7a20ad8d685acd8bdf00cd8ab21d0d82f9641d8282992d7e28531d7e1cc10d7c8ad1bd78dd8bfd788c4a0d78489b0d753a2ba
  | 6, 21 => 0xe9b01367e95e0499e95c8b58e95479fde94e5ccee92b2b22e8ce8d80e8a7455ee87b3f33e85bc3b8e85192bee8436f09e834cf64e8197b1de807bb1ee7e5867ae7da0a89e785a314e74e08bce723bfc1e7209538e6b4aae5e64094aee6368eece60e1546e5fdaed1e5ee6b45e5d33ac0e57ab028e574e9d2e54da7b3e54b94f9e542f83be50d3a86e4ec07f4e4db98e8e4c24b84e4b59193e49c39aae4960501e48f096be474f25ce458c67ce44e1440e3b99fd5e382daabe34e74c9e33164c0e3128638e310200de2e9b739e2cfb7e9e2a7a904e2a3d352e2a22ed1e289fb3ce253cb3ae23f74c0e1ff0cbae1c3edb6e1c1dc37e1b92312e1b4a468e1abb9bd
  | 6, 22 => 0xf52ebca3f4cd7418f479d4dbf43ebc84f40d7516f3c0d3f9f380647cf378519af353e2dff3370c2af2962ebaf24e8cc0f237bfbbf1d651a4f1a8011cf1600fecf13044f4f12be168f0b188acf0666687f038ea50f02f611ff0089112efa703a7ef8399a5ef6fa679ef6b2279ef5ef613ef594c6aef0d7a60ef0000a9eef1cdc0eebc20afee3274feee2d6990ee1eed6dee12c54dedf20b3fedc89ad9ed74304eed652011ed4c8873ed0c677cecfd23f0eccd7a93ec452a34ec2bbba2ec1879e4ec163579eb9e1ad9eb9344b2eb6d3430eb5cccebeb54f661eb44c7c5eb34d81feb13a4a1eb087d1aeacb88d7ea0ae772e9f58d21e9db1cb6e9ce492de9b828fc
  | 6, 23 => 0xff52eed6ff0316fafee6ba51fee319e4fedd227bfeb28dccfe6faf54fe6d91adfe6ba077fe42c9bdfe30dc64fe2b67cafe265f62fdf4a2a0fddc9df2fddb6aadfda08b11fd90beb6fd76da79fd74b260fd6e64c1fd43762efd03f230fcf84dfafceac4e6fccebbc2fc89bda6fc6939e5fb7bd62efb7093b6fb3db981fad792e2fac0f34cfa99b34efa9321d7fa6851c8fa4f80c9f9cec881f946ca00f92f65fcf89f95e4f88e5610f836f4d9f835e5d8f80adb2cf7f33148f7917120f7751f32f760f6a9f731329ef7198568f710fef4f7032598f6ddcdfbf6b5bc52f675da86f63f4529f61649e1f5dbd6bdf5d8d152f5ad2c0ef59bd365f594d846f585ad9e
  | 6, 24 => 0xff99db15ff66d6c4ff63888b
  | 7, 0 => 0x167ebc1d161ad833154a76851512820214c25be7147be17a147387c81444561114352eb4141f8fdd140ddc3213b478a2131d3b541295c328122bc8a9108cbea21038dfc110009c120feca8e60fb8102d0f52f7e70ecd7e060de1f81f0db6ae630db3a33c0d359d660c56f7340bacb27f0b8bbf6b0b697e550a8cc0a20a6e47250a4a180909d69a71093db68008bba70d082a043d0801277907540f0806d9735906d33f7406a906ea05a02dba059994e10564122f052b8f990499b2c1046cf47e0451cc9a041be4ce0402104d0396e73d03490f6b0320d5bf0306fda902ded44202c7e1c602b75e6a01dd076b01c0cf2f010559c400f26ece00e84b5e00653881
  | 7, 1 => 0x2bdf030a2b5379482ad82ba32ad2a9b429a772d9290f7cbd28a5bcb427c93ad126f8d6fa26c74c0626b60929267c8539265c550425db464a258e4d12257200952566d73a2563fe1925029ba324f1d90e24c4815c2472ac89244dff91241a19e723f30f8223d0090123ca24ee23bebf212385f93e2358f6eb22e094e2225227cd224f4f8221f40ce0212e1271212bd53220c3fe2c200848ee1ed403561eb180c41e75c6c31e586d1a1e08fcca1dbf2e791d1de2b21d0c61251c8b4a7a1c7f660e1c1160c61c02e4e51b9b06e31b96e8611b2750f31ae554351a4bcaee19c3701b196939d219570811186b8f5c17a485a01780280516ed45d5169873f5168319a4
  | 7, 2 => 0x40fd5c89409f8ab4408d44064066f10e4027bccd400015073fd89f2f3f11611b3ef2c9303eca17bc3da2639c3d99f5103cc5c4433cc117773ca8ff913c847ce43c2af9bb3c0c48d03c05e1c63bcc4b8e3bb392b23b458d6a3a9cdd1a3a43de833a2919be3a1913043922a4603913ae5c3889bf72386dc67537b083fa37890e22376a4f69375c328c35db239335c89bc935895b04358261573578c84e352ef43834d5806234bd92e33471866a33ac494933513a60333db17b333c7658323532a731dfadd331c32ec331bd3e1b31b30d7c315f0dca30c2219f30b17a1b30a941482ee9e7722d6782ad2cfda1512ce9fef52cc710002c9d909e2c6e01d62c461237
  | 7, 3 => 0x57c8fa5857b2449a574ecf15563d6c9d55ffc22955fdc57d555e780a54d9f8a654552b8653a5b30e538ed0be537f76e65310cae852b23514526f455b51e678cd51529dc4511c8af050d632f7509f8ca3509cfade50637a815062e4424fdd6dec4f2308104def43ed4d2f3c8a4d2885244cfebf194cae6cf64c8d80f44c50a0f34c1021324b8b4c2a4b550f714b0d46544a7e3c9549dab08a49d837ae49134c5c48e4e5c048bd6fe848a30f48487c560147e5621747a4f907479295b946e757da46d9577146cd9c504633febd45a5e83045900db24541e848452bb7f644aae8624433319843dd8b4143cfd02242d860fb42b7c1be42a809fe422b9d8a41837c26
  | 7, 4 => 0x6ca96ae46c96dad26c322cc86bf88c416bee9c076be2999a6bb673cc6b2bced16afb3f026ad542766aae48df6a8b03dc6a75398c69da45856986998d690b0d3968e6a66067dd590167d73bec679e3ab8673423ef67108e52668b0c22660e5a6c6608c4136601c8f465962e4f655e0be164da14d46438425e6430b85d63ff7f4763d8096f63b2ef3862df65216271ccbe61c88a1061279f2a60c081b7608a602b60546a1f603fd0126001d5a75fc170aa5e8da9895e4f53365e4e7aea5d322de45d12d4cb5d017f515bf5441b5bcd8fcd5b92ecf35b8b47325b7844285b1760205ac80da45a24f22f5a0f56b159bf3e13595bb8d458bcfd2358871ddb583d6cc1
  | 7, 5 => 0x85b3ccb185a3bc0f859d96c6853493fa84fccbd184013fe783b31a7d83a643c383490ab083199136824f20f6824ebd7681555e53813e6f728128f3f380d5b09b8077f719806485287ff4ae5b7dd7bdf57dc3c7c37db3707d7db0481d7d4e05b97c3a52057b901b097ad078527a98c06579fc07f679a3e8de795af53878e4f5a278684e6277cbd18277bcf310773a3b4c76cf8eee76bb42fd75cd0a4575a33707754c51fd751d0c7d7437449d740bdf8c739f2b3973125d1272c2fd627278be207244f78c71e7969571e3fb2171bccea5711403f86f7c68896f36b6b86f1f7e7a6f0e63416f014b916ef5db166ee55b736ecdfb846ebd78496e13b8366d7b8cdc
  | 7, 6 => 0x9b94a72a9b5cbbda9b0132a19a7f96a99a7b492399cced0999ca9ecb9972845b993e76f198a6ec6898548f0597e410729794217297941ecf96f519d996ccd29d966e67f09668f5c095feb81b95c9546a956af0e4955b050b95546bd094ffe11f94ea215094acc9529492ddb2940855f6938a468192c42ceb91ffdd0791aceac491869cbe911bcb6190dec3a290dbaaa2902d5b0c8fbe19f28ef731fc8ee1a5988ed4acb68e82677f8d8425078d48f9728d44af8b8cac4f718c1ee6088c0b847c8b9a7c8c8b1d15ca8b02f4388af19b8f8aeaa0708ae474e18ac1d32889bfb9c8895dd9a1893a84f288c8f86087a34c43878389bf87052ecb861a5c8185db4289
  | 7, 7 => 0xb158ad0fb14a7c74b1447d4bb0b62913b0b06ff8b03b1c5fb0316723afd73875ae5dd3faae08364cadacd301ad7136f2acd99b96ac911da0ac584a90aba7945fab2fae5aaabb0592aa6b1466aa51426ea9bb98f1a99d0106a9536d8da8fc3611a8aceb64a888922ba7de7870a77db8c7a6ea9da8a68bd339a64e8b36a60dcd63a5ef1c78a5dd0329a5cfa42ba4e7f955a42a80b8a4234630a404d723a3ac4ce7a304b735a1d0719da103dc80a0c6aa12a065672ca039bc45a02c3f05a022680c9fab6f719f52e13b9f439daf9e9b8e0a9e626cf09e60f45a9de491ff9dd97e959da346aa9cee05e09ce2885c9c86972a9c6b500d9c26fc249bca85189ba011c3
  | 7, 8 => 0xc82a4e78c7abb727c75b6fd1c708d5a6c66c1ee5c63fb68ec5a6a101c58557c3c5825014c575c09bc5112fcdc4cca2acc3827a75c3753fb4c35ead5cc3101f35c2d474bfc2c42a54c238e3d9c2157f87c18f9538c18ac36bc182a07dc0d361dbc0b770c8c088584ac060a091c02871dec026c9e4bfb0bb14bf75efa6bf1a8222be769f18be620e8cbd90d5bfbd15572dbc79815cbc1d1430bb5f66ffbae78f97bae239e0bab4727aba11faf3b9daa94fb9c4a930b9653685b8b93da7b83becbbb7f96484b7809a34b7794bf6b749d50ab71d7a82b6e02c80b6c9277eb6270e0bb5e0fc76b5c668b8b492f31bb40748eeb3bd8432b2a876d2b2383e46b1838f47
  | 7, 9 => 0xde8d3599de6a2f18de53bb01de1a1845ddc41370ddb2f137dd91b2b0dd44ebefdd3b2710dc742200dc06615adb7c6105db2c04c2dabcacbbdaaf4034d982c8fbd8d84504d8b7c90dd8b0cf2cd82f9641d7fdd228d7ca020fd7992ac6d71460e3d6a4388cd6363344d62a8a16d5f72ec6d5a65f81d5994774d43a869fd42490f3d35f5289d2c7c583d2a1a93cd271ba71d27030e5d24ac501d175aa0ed0926277d05c4bd1cff609b7cfe49c9ccedaf033ce16f6e3cdef810bcdc8ba32cd95c2e0cd52d7cdcd1a8d36cc669043cb78c448cad7f953caae28b9ca94fea2ca86cefdca5b3b4dca373dc7ca32ce43c9d81675c9b1feafc98e47ffc972257ac87c4895
  | 7, 10 => 0xf341db47f2937f2df2628577f1dccc71f0ef3257f07125e4f071128bf05ab396efb3e998ef7c4fd9ef6fa679ef2e9b0feeca28f2ee9658e8ee18b783ee12c54ded6bfb6ded6973f8ed652011ed36436aece24713ece046c1ec663512ec61777fec4ae460ec01c0ebebf3dd49eb7c0bb4eb54f661eb406b8feace13c6eac36ef1eab44034eaacf0eceaac3b0bea57a2c0ea0c25f7e9a376e3e9877a69e8f3ed30e8c274a3e85619d1e78c552be75e7b1ce72b167be680a6d9e604fcffe5f2c308e558f2b9e50d18f3e4bfa865e382daabe3412cc1e2a22ed1e27e82b9e2760958e183f5d5e173acfee149ac2be069de67e0404e8fe010dfbadf3cc41edf3078b4
  | 7, 11 => 0xffcabaaeffb3f673ff9fd6b2ff123350ff0a3806ff047dfbfee73185fe83ae67fe6ba077fdf4a2a0fda0a089fd76da79fcd4c3e5fc8f5eb8fc4e4806fc327fb3fab21684fa7850b9fa4e329af92dd199f8da05a4f80adb2cf8037aa5f79c521ef7278333f61649e1f601b9b0f5a51193f4cd7418f43dcd05f3caa704f3b2e47f
  | 8, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e5f2c308df3078b4d43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430ba47a138b91fed18b749d50ab40748eeb158ad0fb03b1c5fa7eb8b52a4234630a0e1879595c9546a8ff96af68f8b65ae77cbd1827319db9a69904ec962a89ff75d017f5149134c5c46d9577144efaef63ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e01957081117a485a0167ebc1d154a7685
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000fff00000ff000000ececececccccccccff00ff0000000000fcf0eca0cc00cc00ffff0000ffff0000fff0fff000000000ec00ec00cc00cc00
  | 0, 1 => 0xecececec00000000ffff000000000000ff00ff00ff000000f0f0a0a0a0a0a0a0ffffee0000000000ff000000ff000000f0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 2 => 0xcc00cc00cc00cc00a000a000a000a000fff0fff0ff00ff00fff0ff0000000000a0a0a0a0a0a0a0a0ec00ec00ec00ec00ffff0000cccc0000ff00ff00ff00ff00
  | 0, 3 => 0xffffff0000000000f0f0a0a0f0f0a0a0f0f0a0a000000000ff00ee00ff000000ffffcc00cc00cc00aaaaaaaaaaaaaaaaff00ec00cc00cc00fff00000fff00000
  | 0, 4 => 0xffff0000ff000000f0f0a0a0f0a0a0a0f0f0f0f000000000a0a0a0a000000000f0f0a000f0f0a000fcf0fcf0cc00cc00eeeeeeeeeeeeeeeeffffcc00cc000000
  | 0, 5 => 0xfffff000ffffff0f0a0a0f0f0f0f00000ffff0000ffff00000000ffffffffeeaaeeaaeeaaeeaaff00a000ff00a000f0f00000f0f00000eca0eca0cc00cc00
  | 0, 6 => 0x3333333333333333ee00ee00ee00ee00a0f0a0f0a0f0a0f0aaaaaaaa00000000ff00aa00ff00aa00aaaaaa0000000000ffffeeeecccccccccccccccc00000000
  | 0, 7 => 0xffffeeee0000000000ffffff00ffffffcccccccccc00cc000f0f5f5f00000000cccccccccccc000000ff00ff00ff00ffeeeeeeeeeeee0000cccccc88cccccc88
  | 0, 8 => 0xf0f0a0a0fffffffff000f000f000f000ff00f000ff00f000cccc3333cccc3333ffffcccc00000000ff00ff00cc00cc00c3c3c3c3c3c3c3c30000ffffffffffff
  | 0, 9 => 0xffff0000cc000000f0f0e0e0f0f0e0e0f0f0f000f0f0f00033ff33ff33ff33ffffffa0a0ffffa0a0aa00aa00aa00aa00ececececececececff00ff00cc000000
  | 0, 10 => 0xf000f000f000f0fff0a0a0fff0a0a0ffffccccffffcccccccc0000cccc0000ff0000ffff0000ffffffccccccccccccff00ee00ee00ee00aa00aa0000000000
  | 0, 11 => 0xcc00cc00cc000000ff00ee00ff00cc00ccffccffccffccffcccccc00cccccc00eeeeeeee00000000fcf0eca0fcf0eca0ffffaaaaaaaaaaaaa0ffa0ffa0ffa0ff
  | 0, 12 => 0xf0f0a0a0f0f00000ffffaaaacccc8888ffcceeccffcceeccff00ee00ff00aa00ff00cc00cc00cc00ffffaaaa00000000f0f0f0f0f000f000ff00aa00aa00aa00
  | 0, 13 => 0xf0f5f5f0f0f5f5fcc88cc88cc88cc88aaa0a0a0aaa0a0a0cc33cc33cc33cc33ccc0ccc0ccc0ccc00000ffffffff0000fff0ff00fff0ff00ffffeeaa00000000
  | 0, 14 => 0xf0f0f0f00f0f0f0fffffffaa00000000ff00ee00ff00ee003300330033003300e0e0e0e0e0e0e0e00f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0ffffa0a000000000
  | 0, 15 => 0xff00ff00ffffffaaaaaaaaaaaa0000aaaaaaaaaa00aa00ffffaaaaffaaaaaaaaaaaa00aaaaaa0000ff00ffff00ff00e0f0e0f0e0f0e0f0ff00ff00ff00aa00
  | 1, 0 => 0xa8a8a8a8a8a8a8a85555555555555555fff0f0f0fff0f0f0ffffffffcccccccc00ff11ff00ff11ffffffeecc0000000000001111ffffffff00ff00ffffffffff
  | 1, 1 => 0xffccffcc00000000a0f0a0f000f000f0ffffaaaaff00aa00aaaaa0a0aaaaa0a0ffffaaaaffffaaaaffccaa88ffccaa88cccccccccccc8888af00af00af00af00
  | 1, 2 => 0xf0f0a0f0f0f0a0f0ffffffffffff0000f0f02020f0f02020f0f0a0a0ffffaaaaf0f0e0a0f0f0e0a0ffffececccccccccf0f0e0e000000000f0f0e0e0e0e0e0e0
  | 1, 3 => 0xffff00000000ffff0f0f0f0fffffffffcccc8888cccc8888ff00aa0000000000fc00fc00fc00fc00ffffeeeeffff0000ccc0cc80ccc0cc80ffffee00ffffee00
  | 1, 4 => 0xffaaaaaaffaaaaaaffaa0000ffaa0000fcf0a8a0fcf0a8a0ffa0a0a0ffa0a0a0ffffaa00ffffaa00f0f0f0f0f0f00000fff0fcf000000000a0a0a0a0ffffffff
  | 1, 5 => 0xeeeeeeeeccccccccf00ff00ff00ff00ffff0f0f0ff000000ffff0000eeee000000ffff0000ffff00ffccffccffccffccff00ec00ff00ec00f0f00f0ff0f00f0f
  | 1, 6 => 0xffffffffff00ff00ff00ff00f000f000a0f0a0a0a0f0a0a0ff00ff0000ff00ff0000ffff00fffffffcf0fcf000000000a0f0a0f000000000fff0ffa000000000
  | 1, 7 => 0xccccececccccececaa00aa00aa000000fcf0fcf0fcf0fcf01313131333333333000f000fffffffffff00aa00ff000000f0f0a0a0e0e0a0a0f0f0f0f0c000c000
  | 1, 8 => 0xeeaaeeaacc00cc00000000fffffffffffff0fff0fff0fff0ccc0ccc0cc00cc0000005f5f00005f5f00ff55ff00ff55ffcccccccc33333333ffffecec00000000
  | 1, 9 => 0xffffaa00ffff0000eeee0000eeee0000ff00ee00cc00cc00ffffff00ffffff00aaaaaaaa88888888a0f0a0f0a0a0a0a0f0f0f000000000005f0f5f0f5f0f5f0f
  | 1, 10 => 0xf0f0f0f0ffffffffaaaaaaaaffaaffaa0f0f0f0f0f0f00005500550055005500ffffffcc00000000ffffffffaaaaaaaaeeeeeeeeaaaaaaaafffffffff0f0f0f0
  | 1, 11 => 0xf0f0f0f0f0f0ffffeaeaeaeaeaeaeaea0000aaaa0000aaaaf0f0f0f00000f0f0aa00aa00ffffffff0000ffff0000cccc1313131313131313fff0f0f0f0f0f0f0
  | 1, 12 => 0xffffffffcccc0000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fcfcfcfcccccccccffaaffaaffaaffaaeeeeaaaaeeeeaaaacf0fcf0fcf0fcf0f2222222222222222
  | 1, 13 => 0xffaaeeaaffaaeeaaaaaaafafaaaaafafffff000fffff000f2200220022002200ffff0000ffcc0000ffffaaaaffffffff5555555500000000f0f0f0f0fff0fff0
  | 1, 14 => 0xaa88aa88aa88aa88aaffaaffaaffaaffaaaaaaaaafafafaffffc0000fffc0000aaaaaaaaeeeeeeeeff00ff00ffffffff00000000ff00ff00aaaaaaaaffffffff
  | 1, 15 => 0xffeeeeeeffeeeeeeccffccccccffccccf0fff0fff0fff0ff1111111111111111fff0ffa0fff0ffa03333333333330000eecceecceecceecc1155115511551155
  | 2, 0 => 0xffaaaaaaff000000ddddddddccccccccfefeeeeefefeeeeefffff0f0fffff0f0fff0fcf0fff0fcf0ffffeeeeffffeeeeffffaaaaeeeeaaaa0f0f0f0f00000000
  | 2, 1 => 0xff00ff00ee00ee003330333033303330afafafafaaaaaaaa0000eeee0000eeeef0f0f5f5f0f0f5f50000555500005555000055550000ffffff00ff00ff00ffff
  | 2, 2 => 0x55555500555555eeeeee00eeeeee00ee00aa00ee00aa003333333333003300ffffffaaffffffaafafaaaaafafaaaaaffccffccccccccccffffffffcc00cc00
  | 2, 3 => 0xaaaaaaaaffffaaaaffaaffaa00000000ffffaaffffffaafff5f0f5f0f5f0f5f05050505050505050ff00cc00ff00cc00ccccccffccccccffaaffaaff00000000
  | 2, 4 => 0xcc00cccccc00ccccafafafafafafafafcccceeeecccceeeeffeeffeeffeeffeeffffff00ffff0000ffffffffff000000eeccaa00eeccaa00000055ff000055ff
  | 2, 5 => 0xddccddccddccddcc5555555555005500ffffffffeeeeeeeef0f0f0f000f000f0f0f0fffff0f0ffff0000550000005500afaaafaaafaaafaaeeaaeeaa00000000
  | 2, 6 => 0xfffaaaaafffaaaaacc00cc00ccccccccffffaaaafafaaaaa0000333333333333ffffa0a0a0a0a0a0ccffccffccccccccffffffffffffaaaaeeffeeffeeffeeff
  | 2, 7 => 0xeeeeaaaa00000000ececececa0a0a0a0fcfcececfcfcececfcfca8a8fcfca8a8000f000f000f000fffffffff00ff00ff00ff00ff00000000abababababababab
  | 2, 8 => 0xcccfcccfcccfcccfaaffaafffffffffffffffff000000000aaa0aaa0aaa0aaa0ececa0a0ececa0a0aa00aa00ff00ff00f0f0f0f0f0fff0ffffffa0a0ffff0000
  | 2, 9 => 0xaaffaaffaaaaaaaafff0fff0f0f0f0f0afafafaf000000000f0f00000f0f00005544554455445544aabbaabbaabbaabbffffffff0000ffff0000ffff00000000
  | 2, 10 => 0xffffaaaaf0f0a0a0afafaaaaafafaaaaf0f0f0f0f3f3f3f35555550055555500ffffeeaaffffeeaaeca0eca0eca0eca0aa00aa00aaaaaaaa0f0f0a0a0f0f0a0a
  | 2, 11 => 0x3333222233332222f0f0f0f0fffff0f0ffffeeeeffffcccc0303030303030303ffffeaeaffffeaea030f030f030f030feeeeeeeeffffffffccccccccccffccff
  | 2, 12 => 0xffffff00ff00ff00f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0aaffaaff00ff00ffee00ee0000000000aaaaaaaaa0a0a0a00000000000ff00ff000000ff000000ff
  | 2, 13 => 0xfffffffff0f0a0a01111111133333333aaffaaaaaaffaaaa00cc00cc00cc00ccaafaaafaaafaaafaeeeeeeeeee00ee00ffffaaaaffff00000f0f0f000f0f0f00
  | 2, 14 => 0xff000000ff000000a0a00000a0a0ffffffff000000ff000000000f0f0f0fffff0000ffaa0000ffffcc00ffffcc0000ff00ff00ff0000fffafffa00000000
  | 2, 15 => 0xccfcccfcccfcccfcbbbbaaaabbbbaaaaaaaaeeeeaaaaeeee0000aa000000aa00ffffe0e0ffffe0e0ff00ff00ff00cc001100110011001100ff00ffffff00ffff
  | 3, 0 => 0xf0f0f0f0a0a0a0a0000fff00000fff055555555505050505555555544444444ffff0000fff00000a0a0a0a0aaaaaaaaffaaaaaa00000000aaaaaaaaaaaaffff
  | 3, 1 => 0xccccffffccccffff0000cccc0000ccccff00ff00ff00f0003322332233223322ffffffff000f000feecceeccaa00aa00ffff5555ffff0000eeeeeeeee0e0e0e0
  | 3, 2 => 0xf0f0f0f0c0c0c0c11ff11ff11ff11ffaaaaaaaa0000aaaaffccccccccccccccaaaaaaaa88008800aaafaaafaaafaaafffaaaaaaaaaaaaaaa8a0a8a0a8a0a8a0
  | 3, 3 => 0xf0f0f0f0f5f5f5f500005555ffffffffaaaaaaffaaaaaaffffff0000ffff00ff1133113311331133eeeee0e0eeeee0e000000f0f00000f0fffffeeeeaaaaaaaa
  | 3, 4 => 0x55005500000000001111555511115555ff00cc00ff000000fffffcfc00000000ccccccccccccffff000000000000ffff00000000ffffff005555505055555050
  | 3, 5 => 0xaaeeaaeeaaeeaaeeee00ee00aa00aa00ffffaa00aa00aa00dcdcdcdcdcdcdcdcffff0000ffff3333ffff5050ffff5050aaaaaaaafafafafa8888aaaa8888aaaa
  | 3, 6 => 0xff00ff00ff33ff33ccccccccffffffff00000000ccccccccccccddddccccdddd00000000f0f0f0f0aaaaaaaaaaffaaff0000111100001111e0a0e0a0e0a0e0a0
  | 3, 7 => 0xaaaaaaaabbbbbbbb0000ffff0000ff00f0f0f0f0f0f0a0a0ffff0000ffffffff00000000ffff0000000f0f0f000f0f0fffff00ffffff00ff00ff000000ff0000
  | 3, 8 => 0xffffeeeeeeeeeeeefefefefefefefefe00ff00ff33ff33ff0000f0f00000f0f0fffcfffc00000000ffffeeeeffffaaaaffffececffffececff00fc00ff00fc00
  | 3, 9 => 0xffff0000fcfc0000aeaeaeaeaeaeaeaeaa00aa0088008800ffffaa0000000000a0aaa0aaa0aaa0aa3333330033333300fefeaaaafefeaaaa5454545454545454
  | 3, 10 => 0xff00ff00aa00aa00eee0eee0eee0eee0eeeeaaaacccc0000f0f0fcfcf0f0fcfcffff5500ffff5500fffa0000fffa0000ee00ee00cc00cc000000555555555555
  | 3, 11 => 0xccddccddccddccdd11111111ffffffff0000ffff3333ffff00ff00ff00cc00cc555055505550555011111111000000000f0f0f0f0f000f000033003300330033
  | 3, 12 => 0xaa00aaaaaa00aaaa00003333000033330000555500000000ff00ff00fc00fc00aaa0aaa000000000f0f0f0f0fcfcfcfcfffffafafffffafaffff2222ffff2222
  | 3, 13 => 0xf0f0f0fff0f0f0ffffffeeccffffeeccffeeaaaaffeeaaaaffff1111ffff1111fff0aaa0fff0aaa0aaaaaaaa00aa00aaf0f0f0a0f0f0f0a0f0f0f0f0e0e0e0e0
  | 3, 14 => 0xa0a0aaaaa0a0aaaa5555555555550000ffff0000aaaa0000fff0f0f0000000000000000033333333111111115555555500000000fff0fff0eecceecc00000000
  | 3, 15 => 0xffffc0c0ffffc0c0fffff0f0ffff0000fffffffffafafafafffff0f0f0f0f0f0fafafafafafafafa3333333300000000fffff000fffff0000000000055555555
  | 4, 0 => 0xffccffccff00ff000f000f000f000f00ffffffffffffff00ffaaffaaaaaaaaaafcfc0000fcfc0000fffffffff0f00000ffccff00ffccff00fffff0f000000000
  | 4, 1 => 0xfcfcfcfcf0f0f0f0aaaaffffaaaaffff3030303030303030fffafffafffafffa3333000033330000ffff0000f0f00000fcfcccccfcfcccccffffffffc0c0c0c0
  | 4, 2 => 0xffffffffffaaffaafffcfffcfffcfffcfcccfcccfcccfcccffffccccffff0000fffffffffff0fff0fcfcfcfc00000000ffffffffffffccccfffffffff000f000
  | 4, 3 => 0xffccccccffccccccfffffcfcfffffcfcff00000000000000fffffffffffff0f00055005500550055fffffff0fffffff0fffffffffcfcfcfc0c0c0c0c0c0c0c0c
  | 4, 4 => 0xfcfcf0f0fcfcf0f0ffffffccffffffccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffffffffffccffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c06000c060100530080400cc02004003
  | 4, 0, 0 => 0x81405c13401c020400340800d0241a407c0a078084008040741740381c02408406c0d0241a401c0205400401c0206409401c1805c164008150100540500a02013400801048084044100240f40380d03008402c0a024084
  | 4, 0, 1 => 0x8040882b40080104005409c0407808401c2a0a417401c18048084008040942840380d07808409c04098084008040940040180402024401c0604005401c0a08c1740080408821401804020134
  | 5, 0, 0 => 0xe034090ec1a500007078080e82d50000e040090e40850000700833024385000020401e0dc2c500007060090d80850001f0280908408500002040080d42c500027010090203450001f008330240850001f028090203250003100810024305000070400804c2f50000201025084175000020402e0202c500010078080b42c5
  | 5, 0, 1 => 0xe120090201a500002040470202c5000070604605c1a5000070081e0dc3a500002004450201a500007040091101a500043008420241a500007008080d43a500007008101041a500007008100741750000d02408068405000020040804c3a50003f008100240850001f024080683e500002010250f41a500007008100203c5
  | 5, 0, 2 => 0x7154101385450000e034090683750000714c090201a500007148020401e50000714802144095000020102505c50500007008101383750004f010090201a5000070404e0202d500007008330241750001f0284d0201a500007008100784c50000712c100a43750000e034090204a500007060100201350000706010124085
  | 5, 0, 3 => 0x7060100201650000e0340917c1a5000070401e05c2d5000070085e0240850000700810174355000020400c0202c500007008100785c500052008100245b500027010250201a5000070284d05c1a50000700810168175000590380d0240850000e03409020135000070080816057500027010090f41a50000715818040085
  | 5, 0, 4 => 0x68008100240850004b0080104008500007040670202d50000701810020135000070080c0203a50000700810024285000070081005c35500014028090201a5000020041005c13500066008100243050000700865024175000070086402408500007008630244a5000620080d024085000020106105c1a50000700860024175
  | 5, 0, 5 => 0x11040710c01a51c002040040240860001f0280905c1a500007040081bc2d500007008100786e500007060100206d500027010090204a500007008091b01a5000070081019c3750003f0081009408500011040090c03450000700851024085000070081008821500007060101ac13500010024080686a5000070086905c135
  | 5, 0, 6 => 0x27010090201350004b040290202c5000270100906837500007008330244c500002078080e82c500002040770201a500002040040940550007600810078085000070087502408500007008100dc6f5000070081007874500007008330941750000106010020135038040280902050600002004101cc0850000e03408068725
  | 5, 0, 7 => 0x20404e0202c500007008090d87450000712c290203a50003f040090202d500027010090207d50007c09c040240850001f028090207b500007008100301750000700810094005000071142905c1a500002024080687a500007008790203a5000070087807808500007018100202450003f008101380850000e03409084085
  | 5, 0, 8 => 0x70084e0203a5000070080902083500007008330245c5000070600905c4a5000820081002408500007008100942850003f0081002437500011040250c01a50000204009020815000070081c02408500007008100786b500027024080688050000e024080687f50000e040090ec7e500007020350e82d50000709c10098085
  | 5, 0, 9 => 0x1f0280902086500007008172207250002701008068725000070601002087500002004100780850000700856040085000020102505c865000020102205c1a5000070601004c37500007008100783d50003f1541002454500007008850d80850008400810078305000070cc0905c2d500007008350dc3a500007040090142d5
  | 5, 0, 10 => 0x2040670202c50008d00804024085000070081e05c3a500007008330246e5000070082a024175000070284d1701a500002004100208c50008b0080409417500007008100783b5000070088a024175000070081e1743a5000620081002489500002108710c01a500007008101e45d5000020401e05c2c50000204004074085
  | 5, 0, 11 => 0x2040940202c5000070081024c1750003f008100207250000b0081002408500002010250ac17500002004090d8085000072480204009500084008100240f50003f0081024408500007148020409050000223c2505c1a50000712c100a41750001f22c0a02408500007008082383a500027010090840850000700875094085
  | 5, 0, 12 => 0x70083305c72500002004100201350000200410124085000072600a024085000020044605c1a500007008970203a5000070401e0202d50000709c1007808500007008101381750000700810168085000960381007808500002040081bc2c5000760083302408500007008670203a500002010250d80850000700810254375
  | 5, 0, 13 => 0x71d4090202d50004304009150345000071541007854500007040250142d5000020501002013514802040040941a600007060461ac1a50009a0381002408500007008040781750000700810078375000070087513808500007008100789950001f028091701a500002108250c01a500007008081bc3a50000e0340905c1a5
  | 5, 0, 14 => 0x204025020a0500001060460201a500006010090201a500002020350e82c500007008750243750001f028090201a50009f040090201a5000020500905c1a5000270100902050500002010170689e50003f008100249d500007148020400c5000070089c024175000070609b0201a5000070081011c085000020102505c1a5
  | 5, 0, 15 => 0x2010330940850001f02809020345000020cc0905c2c50000e040090ec3450000e034090207e50003f008090203a5000180400804c2c500007154750245450000728c0a024175000070081019c17500002004100201650000e040a20ec1a5000020102505c345000070400a08c08500002284100201a500007040230202d5
  | 5, 1, 0 => 0x7008aa078175000070401d0202d500002010610f41a500007008a9024085000270100905c1a500007040a80201a500002004101ac135000070081005c6f50001f29c0a024085000070600804c3a500007298100780850000700810294175000070441002449500007290100a40850000200410020245000070081008c375
  | 5, 1, 1 => 0x8b0380d024085000022c0100780850003f00810078085000070088505c4a5000070080d0780850004300810024af50000700810074375000070087502072500043040251501a500007008ae0201a5000022b4040201a5000ac0400916c0850000e034090208650000702408068ab500007008100882b50001f2140a0201a5
  | 5, 1, 2 => 0x2010250684c50001f028250201a50000e040250ec1a50000205404020135000070083307817501c4b00804024176000022d0090201a5000020401e0202c500007008170d43a50000402408068b350003f008100241750001b008040241a500002010b205c1a500002010220201a500007008082c43a5000070085d0d43a5
  | 5, 1, 3 => 0x7008750249d500062008780240850000712c18040085000010400804c2d500002040250142c50000700842024495000070441007808500027010610201a50004f0100905c1a5000070081e0203a5000022d82505c1a500007008082d43a5000520380d0241a500006010250201a50003f00875024085000070601005c135
  | 5, 1, 4 => 0x71a40a0201350001f00810078085000270100902086500007008100d43750001f028090204a500002010b805c1a500007008250143a50000700815040055000020041004c375000110400916c085000020102505c4a5000070401e0dc2d5000b70080407808500007040080d42d5000021d4090202c5000020040905c4a5
  | 5, 1, 5 => 0x7008230203a500007008102f4af50000e03409020be5000020540402024500007008332f41750000700810094bc5000020400804cbb500007008ba02417500007008100783850000e034090201a500007060101cc085000070402a0a408500004094170682d500002040230202c5000020041002087500007044102e4085
  | 5, 1, 6 => 0x20401d0202c500062008100243b501c700081002417600011108090c01a500002040093041a500007008100781750001f0280902013500068008100241750001f028090683750000e03409020345000c00081002408500007040092fc2d500007008100785d5000020102505c1350008b09c040240850000e034a20201a5
  | 5, 1, 7 => 0x7008c5048085000070081003037501c0203810094056000070087502417500002010253101a5000070081d0203a50000700810078895000070084207808500007008090d85d501c0204009048546000070400c0202d5000070087507808500002094170688050000704029020c350009603810030085000070080905cc25
  | 5, 1, 8 => 0x20049b0201a500007008083283a5000070081008c1750001f028c90201a5000020102505c245000070601007808501c70008100a408600007008083203a50003f1480204009500002120250201a500007008102f4c7500007008791743a500002004461ac1a50000a02408068c6500007008102500850000700810294085
  | 5, 1, 9 => 0xe034250201a50009606c100241a500007060100208c501ccf008040241760003f04009338085000620080402417500007008cd024085000073300a07808500011040090c0cb50001f02808068725000070080905c88500027010090201a501c0202809048086
  | 6, 0, 0 => 0x7008100940835180001c8b008250203a60000704410024080d180001c59040090202d60000722c02040371c980034c02040090201a6000d201c020401e02180001c02040bd0208660000700809344080e980000815010250201a600007008100243602180001c8b008100248960008401c020400912580001c8b0084202408600002040710201a0b180034010094080682d6
  | 6, 0, 1 => 0x2214100201a0b180001c10370080682d600007008a7024080e98000081005c1a1c82c600007008100240836d80001c1002408068da600007008100240836580001c02360100201a60000700829020130e980001c02040d70201a600007008100240835980007c02040090201a60000700809068740e9800008010400806872600007008100201a3558002586200810024086
  | 6, 0, 2 => 0xb700804024080d180001c0238c100780860000700810094e202180001c10024081f42d600007008103841706980001c02040373807260000709c10024081f580001c02024730203a6000070081037c0806980001c7c09c100240860000700810024490dd80001c02040090480860000704009378080b5800008100102502024600007008100241737580001ccc02809020866
  | 6, 0, 3 => 0x73ac100240806980001cea0081002408600007040092bc080b580001c620081002408600007008710201a0e980001c10024340dc2d600007008aa0941706980001c02024083a43a6000d2008100245b021800008103a0080682c6000e7038100240806980001c021741a1c83a6000d0008100941a0dd80001c020100905c13600007040e63941a0b580001c02040e4094216
  | 6, 0, 4 => 0x700810024083b980001c10020720b4dd60004300810024080d180001c8b0601002408600007008c50401704d80001ced040090201a600007154020401e02180001c11040710201a6000000fc020400902140004009020860b42c601c020100a0240804dc0001c02040091d0ec600007008100ec1a1c980001c02040090208860000728c020400905d80001c5900810024376
  | 6, 0, 5 => 0x7008850201a0e9800008010400908408601ccf0081001009021c0001cf4040090201a600062008100100902180000810024083cc2c60000001c02020350e940001c02040d702034600007154100245404d80007c02040090203460000700817068720e9800008f202408068f1600002040d7020f00b180001c02040250840860000722c02040bd02180001c023bc10024086
  | 6, 0, 6 => 0x7024082183a0b580001c0204009020f860000204009218370b180001ccc22c0a02408600002040040942102180001c02040091741a60000204009020f70b1800008100246b0682c600002024083d83a0b1800008100242105c2c60000700810024af0dd80001c0204009020f56000070080d094080698000080e0100905c1a600007008100840827980001c02040091f4376
  | 6, 0, 7 => 0x8b040090202d0b180001c02024170688060000235c080683a0b180001c023fc100240860000700810024fe06980001c023f4080685760000704009020fc0b580001c4b0081007808600007008fb0401e02180001c8b0081018408600007008100241a3e980001c02024211743a60000700810078080b180001c4b008c504008600002040093e4080b18000000706010020135
  | 6, 0, 8 => 0x7408020402502180001c020246b0683a600096038100201a1c980001c02034090ec1a60000700809084170e9800008100243d0682c600007008e30243602180001c02040090e408600007404020400902180001c020400812900600007008100941721980001c020402205c1a60000704009020160b580001c02040bd05c4a601c020400402449021c000000700833024175
  | 6, 0, 9 => 0x7008093e4080e980001c02420090201a60000700810094083c180001c020400917434600007008aa0241712980001c0241c1002408600007008100250602180001c02040091707b600007008104140902180001d04060100201a60000700809218370e9800008100245b0202c60000712c020400905d80001c0240c100201a600007154021d40902180001c02024083dc3a6
  | 6, 0, 10 => 0x7008100241a43980001c10024080902d600007008100210d1c980022c02040090dc2c600007040090202d43180001c100201a1c82d600007040250204a0b580001ca30081008c086000070081042c0842980001c02040a205c1a60000709c100201a1c980001c8b0081007408600002040250201a0b180001c10024080682f600007008100240842580001c02040090dcfc6
  | 6, 0, 11 => 0x704008069000b580021011040090c01a600007008101382102180001c102f4170682d60000744c020401e02180000810024173c02c600007008104480905d80001c021d4090201a6000070091102417069800008100201a2782c600084008090c01a0e980001c02040092184c60000704009020d40b580001c8b024080e82d600110008040241706980001c0243c090201a6
  | 6, 0, 12 => 0x7008100240845d800008091741a0e82c60000722c020402505d80001c02034090204a600007008100251602180001c020400945408600007008420240806980001c0204009069146000070080916c080e980000810024373802c600007314180400804d80001c020400843500600007008090f41a0e980001c02314101cc08600007008480240806980001c18040460201a6
  | 6, 0, 13 => 0x700810124081c9800008100243b0682c600096038100242102180001c020402905c13600007008250201a0e980001c02010170687260000204009078080b180001c55044100241a60000700810068371c980001ccc028091701a600007008100944a0dd80001c02040094641a6000072a80905c1a0b58000081009408068f160000704009388080b580001c0204009021186
  | 6, 0, 14 => 0x10024080b4dd0b180001c020201a2783a600007040080d0720b580001c11040250201a60000747402024080e980001c8d0081002408600007008a70400905d80000801024080683a600007008100240842980001c020411c020d460000204025020340b180001c020403302408600002040090211b0b180001c02040093503760000722c02024370e980001c02468090204a6
  | 6, 0, 15 => 0x7008101c41706980001c02040bd05c1360000722c020400913180001c02040090211f600002010250201a0e98002dc02010090f41a60000700810024173a580001c023144608408600002024170683a0b18002580e034090201a60000700810068374018000091e040250201a60000704009084080b580001c59008100207260000709c100242102180001c02040091cc176
  | 6, 1, 0 => 0x700842024080d180001c4b008100a40860000704025068370b580001c020241e0203a600007008100252102180000810024082302c600007008100942b05d80001c0204009021206000b7008040940806980001c0d024080682d6000071480204009219800210070081007808600007008090dce00e980001c55040540687260000700810020134018020381001009020347
  | 6, 1, 1 => 0x7008f20241706980001c02040af0207260000704009494080b580001c02490090d8086000070380d0240806980001c100940804c2d60000700825020340e980001c020240846c3a600007008100d0371c980001d23028090201a600007008090ec1a0e980048802010090201a600007060100240806980001c022a80905c1360000700810094083d980001d0200810138086
  | 6, 1, 2 => 0x70080d0241a0dd80001c02040094a0176000070400949c1a0b580001c02040091708660001f00810094080698003400204025084086000020400409408141800210020400916c0860000204008498720b180001c020401e0203760000204008218720b180010c02040250201a600007008040242105d80001c090203a0b4dd600007008100943602180001c022141005c1a6
  | 6, 1, 3 => 0x7008100252f0218000081035c170682c60000700810094130dd80001c02108710201a60000700810024084b98004b4020400916c086000070080d0240804d80001c024b0080683a600007008090208c0e980001c020412b0201360000740810024080b580001c02040090212a60000700809174f60e980001c02040084a4726000070400905c860b580001ccc028090201a6
  | 6, 1, 4 => 0x13101c020401e02180001c8b0401e0202d60000700808218720e980001c02040bd02034600002314460201a0b180001c100284d0201a600007008040243d069800000070081007808500010024080682d0b180001c02025300203a600007188020402502180001c180400902034600027040090201a0b180001c10024083c02d6000070404d0201a0b580001c5222c02040096
  | 6, 1, 5 => 0x7008650400902180001d35008100240860008b00810020720b180000810010610201a600007008101800902180001c0204009069346000071c0020400902180001c02040083f0726000074cc020400902180001c020400905cf7600007008100253206980001c02024173d83a6000070080d0245f06980001c11040090204a600002010250201706980001c02021261c83a6
  | 6, 1, 6 => 0x709c090201a0e980001c100244a0dc2d600007008100945d06980000804024170682c6000b70080402408129800008100241a0dc2c60000722c10024170b580001c02040093c037600007008101341a0dd80001c0238c330240860000722c020400917180001ccc02809020346000020380d024080698002580e024080683a60000740802040090dd80001c02040093e4176
  | 6, 1, 7 => 0x1c020402501540001c8b0081042c08600007008100245b05d80001ccc29c0a0240860005900810024080b18000081035c250201a60000740855040091518004e8020240806939600010024080d02d0b180001c020400902138600007009370400902180001c8b0081007837600002040094d81a0b180001c8b0400933808600007024080683a0b580000810024490202c6
  | 6, 1, 8 => 0x1c021d40902140700804468090201a700007008690400804d80001c85060100201a600007008100253f02180015410024540682c600007008100941706980001c02040d70204a60001f008100240812980001c85040290201a600007008100253e02180001c020413d07808600007008104f00902180001c020400804d3b60000700810020d41c980001c8b008081c83a6
  | 6, 1, 9 => 0x700809124080e980001c10024081402d60000204009021420b180001c02041410201a600002040090207d0b180001c100242b05c2d6000b7010090201a0b580001c02040170689e60000700809068370e98002dc27010090201a60000204009378080b180001c022901002408600002004100241706980001c02314100780860000204009020a00b180001d4000810094086
  | 6, 1, 10 => 0x70080a0241712980001c020400951c1a600007024080d03a0b5800008100102505c1a600007008100240851980000810024af0202c6000d0008250201a0e980001c022a81706872600007044100241a0dd80051402040090201a60000700810388081c980000810024340dc2c600007008100246b51180001c10024083d82d600002040e63941a0b180001c020400950c086
  | 6, 1, 11 => 0x7008100240852980203810010250201a70000700810084081c980001c1035c080682d60001f040090201a0b580001c55024540683a600007008100241e05d80021043008100241a600007018100240806980001ccc2140a0201a60000704025020240b580001c11040090201360000716402024080e980021002108090c01a600007040090d8080b58005241002408069486
  | 6, 1, 12 => 0x7060100246b06980001c02040093d8376000070400905c2d375800000070081008c08500007008690241706980001c020100905c5060000700809378080e98002dc02010090683760000700810094170d180001c02314100208c600007008100241746d80001c020400804d4c60001f0400a0240806980001c55008420241a60000700810024861d180001c02040090214b6
  | 6, 1, 13 => 0x700810024360dd80001c02024af0203a600007008100840840180001c02040090214f60000722c02040091b980001c10024130dc2d60000700810024af0c180001c02024340dc3a6000070080d0201a1c980001cac04009084086000b7008040240804d80001c02108250201a600007008e63941a0e98000094e040250201a600007008090207d0e980001c02040090214d6
  | 6, 1, 14 => 0x204009020fc0b180001c02040d70683760001f008100241a0dd80001c020400954817600007008100940842980001c0204033094086000070080804c3a15d80000809020860e82c60000718810024080b580000810024085442c60000700810094240dd80001c8b008100215060000722c02040a202180001c02040091744a60000700810025301758070080402809020507
  | 6, 1, 15 => 0xb700804024081f580001c02041550201a600007008c50243602180001c0204009021546000070081035c0804d80007c02040090201360000704025084080b580001c27010090201a6000070080e0400c02180001d130083302408600002004100240851180001c18040e60201a60000704009020870b580001c020400905c8c600007008100243413180001d5300810024176
  | 6, 2, 0 => 0x700810024870dd80001c020400902156600096038100241706980001c02034090840860007622c020400902180001c02040083c072600007060100940806980001c100245d0682d6000070401e0201a0b580001d02008100207260000718802040090dd80001c0221410020866000070081005d261c980001c8b00810024746000070081005c861c980001c52008100241a6
  | 6, 2, 1 => 0x709c100241706980001c10114290201a600007008100255806980001c8b008101c40860003f00810024210218002dc02024080688060000204009020d40b180022c02024080e82c600007008100247438180001d57008100240860000704008128720b580001c02040250843760000700809020fc0e980000418040090201a60000204008068720b180000810094081282c6
  | 6, 2, 2 => 0x7008103941a57180001c8b0087802408610c020400402408069c0001d5b008100240860000714802040090d180001c02040170695a600007008c50404902180001c020401e06837600007008100255902180001ccc028250201a60000204008069000b180001c02040610f41a600007008c5118170698000081035c082182c600002040bd05c1a0b180001c10024170682d6
  | 6, 2, 3 => 0x7008ad0400806980001c020410b0201a60000722c022141002180001c020404a0dc7260000700809020580e980001c025381002013600007574020400902180001c02040091ac8660000001c020401d021400008aa024170682c600007008100245d04d80000827010090201a60000722c02040171c980021002040090c0cb60000204009388080b180001c02108090204a6
  | 6, 2, 4 => 0x7008100243b1f980001c020401e0209d600007008100256302180001c10024085882d600002010090201a58580001c020404d08408600007044100201a1c980001c3f0081002408600007028090201a58180001c02040090215f600002040080d0720b180001c02024083503a600010094080682d0b180001c020415e0201a60000700808068720e980001c02094081283a6
  | 6, 2, 5 => 0x1c020100a02417069c0001c10024170d02d600007410100a41a0dd800340020402505c1a600167008040240806980001c10598080682d60008400810024302198000081002408068c660000700808069000e980001c02040091703460000204009021650b180001c022f4170683a60000700809021640e980001c020400912417600007008090201a1fd80000810024210202c6
  | 6, 2, 6 => 0x70401a0dc720b580001c020402b05c726000b7008040201a1c9800008100941a0dc2c601c020381002449021c0001c02040090f486600007108090201a0b580001c02024e20203a60008b0081035c080b18000080d024080682c600007164020400905d8004083f0081002408600007008100256a02180001d690081009408601c020400a02449021c0001c0204008069686
  | 6, 2, 7 => 0x7008102c81706980001c10024080b50a60000722c02040091ad80001c100cc090202d6000070400804c720b580001c02040220201a60000704009021440b580001c02020341c83a60001f008103240806980001c02040bd0204a600007008090216b0e980001c02040095883760000204025020130b180001c18040090204a60000700810020f61c980001c250201a0e82d6
  | 6, 2, 8 => 0x7040090207b0b580001c02108090683760016f01c020401e02180007c020400806872600007044100242102180001c02040090216e60000700810024af05d80001c02024085b43a600007008091741a5b180000801040090208660000700810078080c180001c02041660683760000700809084080e980001c020400905c7d60000706c020400906980001c0204036020726
  | 6, 2, 9 => 0x700809174860e980001c021080902013600007008090201a5c580044002010090201a60000700825068370e980000970040090201a6154020400409408069c0040802040090202c60008422c02040090c180001ccc0081007808600002040040940821980001c0204008069506000073300a0240812980001c1002408068b3600007408020400927580000810024172182c6
  | 6, 2, 10 => 0xb7008040242102180001c620081002072600007040bd0201a0b580001c8b008100243d60000731418118080698002580e040090207e60000204009020f00b180001c020940804c3a6000075cc100240806980000810134080682c600007008100243742980001c020541002013601d720081002417129c0001c0204033024376000070081004c371c980001c0204009510376
  | 6, 2, 11 => 0x7008100241a1d180001c02040091ec3760000700809020350e980001c10024081f82d60000722c020402502180007c020400902032600007040090202d5d980001c06040250201a600175008100240806980000810094080697460008b00810078080b180001c02040250684c60000700810020881c980001c10024210dc2d600007008100243b219800040090204a0b42c6
  | 6, 2, 12 => 0x70412b020130b580001c02040d708408600076008100240806980007c020400908408600007060100241a0dd80001c022281002408600007008a70400902180001c020400905cfc600007008180400804d80001d02008090203a60000722c020400827980022c02004100240860000700810024085e580001c02024172183a6000075e0090201a5dd80001c0204029124086
  | 6, 2, 13 => 0x1d720400a02417069c0001d7b0081002408600007008101741a1c9800008090201a0e82c600007008100a80902180001c18040090201360000204009128370b180001c025e8090201a60008b008100102502180001c02024083c03a600007040610201a0b580001c02010bd05c1a6000070084d0201a0e980001c27040610201a60008b00810024170b180001c4f0400905c1a6
  | 6, 2, 14 => 0x700810024085f980001c02040250ac0860000722c02040090ed80001c52040091501a600007040090217d0b580001c02020f60d43a60000700810078080e980004410024080682c600007008100247e0dd80001c8b008091743a600007040090202d5f180001c8b0081e0203a60000001c10078080b540001c02040bd020136000d2188020400902180001c090204a0e82d6
  | 6, 2, 15 => 0x7008100240860180001c52008100941a600007008100241709180001ccc028090201360000001c02040080d540001c02314101ac136000070081005c1a1c980001c020402505c4a60000223c100940806980001c100240832c2d600007008780240806980001c02040090d0746000b701c020401e02180001c020257f0683a6000073300a0241a0dd8000000200410020135
  | 6, 3, 0 => 0x760c100240806980000810024083d82c601d72008100241704dc0001c02040e80201a60000001c020401e0dd40004009068370b42c600002040d7021820b180001c020244a0dc3a600002040090ac170b18002580e0400902086600007008100241735180001c8b0080905c3a600007008101841a0dd80001c026041002408600007008850400806980001d69040090202d6
  | 6, 3, 1 => 0x13a008250201a0e980001c10024080698660000709c100240821980001c11024080683a601c020411a02454069c0001c02040094a0086000100240804c2d0b180000809020340e82c600007008100240861580001c11040090c01a600007008102e0170698070080e040250204a7000070081005c1a40180001c0204009021846000075a40e0400902180001c020400903c086
  | 6, 3, 2 => 0x18b008100240806980001c02040251701a6000070081035c083c180007c020404d0201a60000700810024cb0dd80001c020400962808600007008100244a13180001c10024084982d600007008100242117580001c020401e0840860000204025020240b180001d890081002408600104008010400806980001c020400962008600007008100201a61d80000810024360202c6
  | 6, 3, 3 => 0x7008090ac170e980001c02040bd05d906000070081005c341c980001ca3008100940860000204009020db0b180001c100258f0698e6000070098d0240806980001c02040090698c60000722c020404e02180001c10094170682d6000070080905c1a4e580001d690081002437600002040d70201a0b180000810024083582c60009601c020401e02180001c020400931c176
  | 6, 3, 4 => 0x700994040090698002588b03810024086000070240804c3a0b580001c020100905c86600007008100241764d80001c020401e02017600002004101180806980001c021080806872600007410020401e02180000810024130dc2c600000008040941706940001c02024083d83a600007008100240864980001c0264410024086000070241a0dc3a0b580001c0221410020346
  | 6, 3, 5 => 0x7008100207242980001c020400902196600007008100cc081c980001c020340905c1a600007040090684c0b580001c0204009020c360000704009021950b580001c02094080903a600007008150400809180000804028250201a600007410100a42102180001c02024360203a6000ea00810024080b180001c02040094983760006200810024080b1800008c500410020136
  | 6, 3, 6 => 0x2040d7020340b180001c020402505c1360000704021020720b580001c8b008c51180860000204025084080b180001c8b040090202d6000070088529c1002180001c0235c080683a60000007c0a0240806940001d98008100240860001f008090201a0e9800008100240821c2c60000722c270400902180048c0e040090201a600007008100201a65d80003810034090201a6
  | 6, 3, 7 => 0x7670100240806980001c020400916c08600007008105982102180001c02024130dc3a600007008750242102180001c02118080693b600007268020400902180001c52008100244a600007008100101e02180001c02040090219b6000b7008040240814180001c550400915086600007408020401e02180001c020400966808600007040290201a66580001c0243c09084086
  | 6, 3, 8 => 0x700809020870e980001c020400904c4c60000204008128720b180001d02008100241760000722c020100905d80001c02040090219d60000722c02040090dd80001c021080908408600007060100201a1c980001d690081019c08601c02038100940804dc0001c62008090203a600007008100246b0d180001c10024083802d600002040091741a0b180000810078080682c6
  | 6, 3, 9 => 0x70400905c4a0b580001c02040251b81a6000020400905c1a0b180021002040090c034600007008100245c12980001c020400905cf060000700810134170698003408b008100940860000712c020402502180001c02040090219e600007040090ac080b580001c02094210203a600007474020400902180025852038100241a60000700810084371c980000801040090201a6
  | 6, 3, 10 => 0x70088f0241706980001c0204009124546000071548b0400915180001c020245d0683a600002040090201a68580001c02078080683a600007008100243d0d180001c0204009021a0600104040290201a0b180001c020409c024086000070081067c0806980001ccc028080687260000722c020401e05d80001c52040090682d600007008104f40902180000810010250201a6
  | 6, 3, 11 => 0x1c02041a502408069c0001c180400908408600007008103987302180001c02024fe0683a60000700810094d102180001c8b00810398e5600007008040242b05d80004008068720b42c600007408021d40902180001c020204a1c83a6001a4008100240806980001c020400968c1a60000205010024080698000381002408069a260000204025020f00b180000810010080689e6
  | 6, 3, 12 => 0x7330020cc0902180001c5500810138086000076a8020400902180000810024086a42c600002041660201a0b180001c10024086a02d600007008040243602180001c0204009021a7600007008100240869980021002040710c01a60000001c020400c02140001c0204025068746000070080905c1a0e980001c100245c0682d60000200410024080d180000810024085882c6
  | 6, 3, 13 => 0x76b4020400902180001ca30400a02408600007008100245d3d980001c02040096b0086000075a402040081c980001c020400954808600007008a70402502180001dab040090201a600007410290201a0e9800008100102502034600007148020400904d80001ca3040090202d600007008102883b06980001c110400905c1a6000020400905c340b180001c02040253101a6
  | 6, 3, 14 => 0x7008c50241712980000810068371c82c60000700810024086c980001ccc028090840860000700810024086c580001c02040096c01760000700809174340e980001c02024086bc3a60000700810398092bd80001c02040096b808600007148590081002580001d0104410024086000070081018c0906980000842024080682c60000754c020400902180001cc50400804c2d6
  | 6, 3, 15 => 0x7008101842102180001c02024085883a60000700810025b402180000810024084282c60000204033024080b180000810020131c82c60000204009021440b180001d67028090201a600007008100243b0d180001c02040094c0086000070080d024081f980001c02040090dcdd6000070201a1c83a0b58000081035c08069b360000700810094083a5800008250201a0e82c6
  | 6, 4, 0 => 0x7008102f41721980001c023141004c37600007008100243605d80001c020245d05c1a600002040096d81a6d5800008100240847c2c6000070400905c130b580001c02024170d03a60000728c02040090dd80001c02598080683a60000e0100a0240806980001ccc024080683e600010024210202d0b180001c02040091701360000700810024173d98002dc020100905c1a6
  | 6, 4, 1 => 0x70081035c1706980007c020400905c1a600007188020401e02180001c02068371c83a60000722c02040081bd80001c02024084603a601c020381002408141c0001c020400849900600007008100201a6e980001db902408069b8600007009b70240806980001c020400821900600096038100240806980001c020402505c24600007008420243006980000810024081ec2c6
  | 6, 4, 2 => 0x1c020381009408091c0001c02040090210d60000722ca60400902180001c02024080e90a600002040bd0201a0b180001c020cc090203a6000070080804c720e980001c023141002087600007040090201a0b580001c02024085103a600007008100243757d80001c022a80905c8660000709c10024080698006f01002408069bb600018040090201a0b180001c11108090201a6
  | 6, 4, 3 => 0x712c10024080b580000810024081f82c60000700810024086fd802038100100902050700007024210203a0b580001c020401a13072600096038102880806980001c02040080695a601c520081001009069c0000810024210dc2c600007040090201a6f980034007008100780860000704025020860b5800008f2024170682c60000722c02041bd0218004c46200810024086
  | 6, 4, 4 => 0x7008100942105d80001c8b008102f417600007008100214d1c980001c020400905c8760009603810024080d180001c022a81007808600007040a20201a0b580001c02700090201a6000cc028090201a0b180001c100246e0682d600027040040240806980001c02024081ec3a6000073300a1340806980001c020400912874600007188020400905d80001c8b00810020726
  | 6, 4, 5 => 0x270c100240806980000801040091ac1a600002024081283a0b180004009020f00b42c600007708020400902180001c10448090202d600007008bd0201a0e980001c020402521837600002040610201a0b180001c8b0081002100600007008040241706980001dc100810024086000070080d0240821980001c18024080683a600007008100946b06980001c02094083d83a6
  | 6, 4, 6 => 0x704009068740b580021002040250c01a60000722c10094080b580001c020401e05c1a600007008107187302180001c02024081f83a600007164020400902180001c10024d10202d60000722c022a80905d80001c4b0081002437600007008090201a71580001c02040253e4086000070412b0201a71180001c02024210dc3a60000709c10024080d1800000020401e0202c5
  | 6, 4, 7 => 0x7008850400812980001c02040b20201a60000729c10024080b580001c520081006872600007008100943d0698005a402040090202c6000070400a0a40804d80001c0204009020a0600002004103980806980001c02040171287260000771c520081002580001c100a40804c2d60000204009020cb0b180001c020400905cf8600007008102881a0dd80001c020402b020726
  | 6, 4, 8 => 0x7008100241a72980001c10024083a42d60000001c02078080e940007c02040090207b6000070081072409021800024080683a0b42c60000700804024170d180001c0204009021c8600007040091cc080b580001c020402516c08600007008100240850980001c02184080683a6000071f0020400902180001c020cc0902017600002040093c0370b180001c0204112024376
  | 6, 4, 9 => 0x700810024131d180001c020240832c3a600007008100780815180001c020402904c37600007008103981e0218000fc8b008100240860000001c4b0402902140001c020240872c3a600002004100940806980000810024084982c60000700810021561c980001c02025320683a600007410100a41706980001c8b0081009437600007040710201a0b580001c8b0080d024086
  | 6, 4, 10 => 0x7214100201a0b580001c020400905d9060000700810024730dd80001c1104009020cb6000b7008041840806980001c1005c1a1c82d6000075a402024080e980001c55040091503460000700810024084a580001c022a8090d808600007008a7040090dd80001c0201033024086000020402505c1a0b18000081035c081282c600007730020400902180001c020405c068726
  | 6, 4, 11 => 0xcc07c0a0240806980712c020400402408700007008105981706980001c520081002421600007008100246b12980001c020407106837600007008251741a0e980001c02040093a4376000020241a0dc3a0b180001c02040080d43a60000773c100240806980001c020400905d6260000728c02040081c980001c02040250dce060000700810021ce1c980001c0210809021cd6
  | 6, 4, 12 => 0x722c020404d02180001c10094080b4dd600007008420241706980001c0204009020fc601c020411a09408069c00008100241a1302c600007008100257e0dd80001c02024084983a60000774c020400902180001dd2040090201a600007008100943b06980001c020400974408600007008100780842980001c0204009021d0600007008100cc1e02180000809020130e82c6
  | 6, 4, 13 => 0x7041d40201a0b580001c0204033024176000070081005c131c980001c020400905d4460000722c020cc0905d80001c022141006837600084008100243012980001c5900810030086000070c4020400902180000810084081c82c60001035c080682d0b180001c02094170683a60000001c020404e02140022c02040090202c60000713c100240806980001c1104009020866
  | 6, 4, 14 => 0x771c020400902180001c10024860dc2d60000204009020e00b18002dc020100902086600122038100240806980001c02314461ac1a60000704009020f70b580001c100246b0682d600007024083d83a0b580001c100242105c2d600007008100243d12980001c020400975808600007008850400804d800008102d8250201a600007008100241742980001c0204009754086
  | 6, 4, 15 => 0x2040d7020130b180001c020041002013600084040090c01a0b580001c180400905c1a600002040090ac080b180001c02084081c83a600002004100240812980001c8b008090203a600002040d7068370b180001c02040090210c600002054040240806980001c020241a1303a600007040093e4080b580001c02040090205860000700810024171ed8000000e034090201a5
  | 6, 5, 0 => 0x709c100243d06980001c023149b0201a60000700810024f70dd80014802040090682c600002040040940812980001c020406e06872600007008093d8370e980001c0204008069006000020400905c4a0b180001c02040d70208660000710c100245406980007c02040090208660000722c110400902180001c0204009021646000072b0100240806980001c4b00810020726
  | 6, 5, 1 => 0x7040250201a0b580001ccc0280905c1a60000709c100940806980001c020400931c0860000700810024f90dd80001c020245d1283a600007008094c05d0e980001c02040e4024216000070400916c080b580001c02040091ac1360000700810024171f980001c02024083803a600007008090214f0e980001c620081007408600007040090f41a0b58002580e040250201a6
  | 6, 5, 2 => 0x7040080689e0b580001c020406105c1a600002314011180806980001c02040d102072600007008101345c06980001c020242b0203a600001040090201a0b580000810024083742c600007008102f40864180001c8b040090dc2d600007008100201a76580001c0202417069d86000b722c020100902180001c02040090ec4a600002040083c0720b180001c0275c0905c1a6
  | 6, 5, 3 => 0x7040090201a77580001c0202408069dc600010010250201a0b580001c02040bd05c34600007008100240876d80001c52008090683a60000001c020401e05d40001c02040090216d600010024170682d0b180001c020401a1d0726000070080905c4a0e980001c0204009021da600084008100243004d800008100245c0682c60003f154020400902180001d0204009338086
  | 6, 5, 4 => 0x7008a7040081c9800008c50400804c2c600007008100281e02180001c52044100241a600007008100240877980001c8b0081035c086000070080d0240806980007c8b0081002408600007008100243d04d80001c10024373802d60000204009564080b180001c020401e0202d600007008100245b0dd80001c02040080d1006000a300810024080b18002580e040090ec1a6
  | 6, 5, 5 => 0x20201a1c83a0b180001c100243b0682d60000706010024085118000fc02040090201a600007008100245d21980001c022a80905c346000070080e0401e02180001c02040a208408600007008100241732d80001c020402512408600096040090201a10180001c100241e0202d600007008040941706980001c02040250683760000700810025df06980001c091741a0e82d6
  | 6, 5, 6 => 0x700808068350e980001c0203409020be600007008091701a0e98000080104009020136000071640204025021800188020400902030600007008090203a37580001de00081002437600007008100683727980001c10094080d02d600007040090211b0b580001d69008100241760000700810020e91c980000810578080682c600002004100241a0dd80001c02040ba024086
  | 6, 5, 7 => 0x1c020406702140001c02790090201a6000020400905c130b18000080104009021e3600007154100945406980001c02040090f47d60000204009021820b180000810788080682c600007024170683a0b580001c1f028090201a600007784020401e02180001c8b0081002438600002040040941a0dd80001c69028090201a6000070080d2880806980001c0e040090ec1a6
  | 6, 5, 8 => 0x700809174130e980001c1002454069e660000715402040092bd80001c020400908474600007008100241e0dd80001d02008100240860000700810094050218002580e040090204a600007008c5020130e98000080e0400916c0860000700810024174998000081001025020136000e7008100940806980001c02010090684c600007008100240879580001ca3008090203a6
  | 6, 5, 9 => 0x722c02041e902180001c27040090204a600007008c51140806980001c10024370b4dd600002040090201a0b180001c02040090ec1360000700810094af02180700810034090201370000700810024083c180001c022d80905c1a60000700810094340dd80001c020400946c37600007008107a02102180001c10024082302d6000070080d024080d180001c100240879c2d6
  | 6, 5, 10 => 0x7008101c42102180012c02040090202c600007260020400902180001c10021261c82d600002024210203a0b180001c02040083d835600007008420240832d80001c10020861c82d60000722c020400917580001c8b0081007808600002040090201a2ed80001c020cc0905c1a600007009eb0400902180000810094082182c6000073300a024081ed80001c02024087a83a6
  | 6, 5, 11 => 0x7008107bc0806980001c8b0081002417600007008450241706980007c02040091701a6000070081002408309800008040242505c1a60000001c02040081bd40000810288080682c600007008100248c0dd80001c02028090d808600002040091b81a0b180001dee0081002408600007009ed040090218070080a0240805c4a7000077b0020400902180001c020241704c3a6
  | 6, 5, 12 => 0x7314460201a0b580000810094080688060000700885040081b580001c02094082183a6000074108b0402902180001c66008100240860000700810218371c980001c02214100840860000204112024080b180001c02024080683a600007008040241712980007c02028090201a600007008101ac1a1c980001c02020f61c83a60000700810084171c980001c0210809020866
  | 6, 5, 13 => 0x2040090201a7c580001c020246e0683a600096038100241a0dd80001c8b040081c82d60000204009068740b180022c02040250202c60000009c040240806940001c4b008090203a60000700810094083f180000810024d10202c60013a008100940806980700804028090204a700007044100240806980001c02040f90207260000700810025f002180001c02041260dc726
  | 6, 5, 14 => 0x7008101d40902180001c2704009068376000b7008040240806980001c027d0100201a600007008100f41a1c98000081035c210202c600002040090c01a7cd80001c8b008750240860000229c10024080b180001c022a80905cf760000700810024087c98002580e0400902013600007008a20201a0e980001c55040091504a60000204029020130b18002100204030068726
  | 6, 5, 15 => 0x204009020e90b180001c0204009021f660000704009124080b580001c8b7d410024086000074dc180400902180001c020405b02072600007008c51181a0dd80000809020f00e82c60000700810024083d980001c02448090203a6000961640e0400902180001c04024170682d600002040091cc080b180001c100241a0dc2d6000070081035c0860980001c8b00810598086
  | 6, 6, 0 => 0x1c18040090208660000709c100240804d80001c10024087dc2d6
  | 7, 0, 0 => 0x7008c5024080683a70000714802038100241a70000700810114090201a7000b701c02040090201370000204004024250201a70000001c02040d70201a60000007c02040090201a60000700810024081503470009601c10024080682d7000070081039809020347000070081002408069f87000b701c02040090683770000001c02040250202460000704009084080682d700007008100240804c3a70000001c02040090d8086
  | 7, 0, 1 => 0x1fd01c02040090201a70009601c0204009068377000077f002040090201a70008401c020400905c1a70000001c62008100240860000700810024210683770000704009020170682d70000001c020400904c3760000741010024080682d70000700810024080b4dd70009601c0e040090201a70000700810024290840870000700810010090204a700007008107ec0908408700007008100241a0ddfa7000077e402040090201a7
  | 7, 0, 2 => 0x7008100240805c1370000001c02040091741a60000001c020401e0201a600007410020400902013700007008100240806948700007330020400806872700007410020400906837700007008090201a0e96c70000704004024080682d70000704009118080682d700007008aa04009020f770009601c02040090201370000700810020300687270000001c0204025084086000077f802040250201a7000b701c02040090207d7
  | 7, 0, 3 => 0x700810024080682d70000700827040090201a70000001c020400905c1a6000d201c8b0081002408700007008100100906837700002040090a4080682c7000075e010024080682d70000700810024460683770008401c02108090201a70000700810718090201a700002041fb024080682c7000071540204009020867000960080e040090201a70000001c0204008128726000d001c02040250201a70000700810390090201a7
  | 7, 0, 4 => 0x7009fb024080683a700007008100201a1c83a70000700810024082182c70000759c02040090201a70000722c0238c100240870000001c100201a1c82d60000000810094080682c6000073300204009084087000070081002408069617000070080e040090201a7000070081002408069bb70000700810028090201a70000001d04040290201a600007008aa040250201a7000070081001009020137000e701c02040090201a7
  | 7, 0, 5 => 0x1c02094080683a60000001c020401a0dc7260000700810028090203470000700810024080687470000001c02108090201a60000700810024080d02d70000001c020400905c346000b701c0204008068727000071548b008100240870000001c02041660201a60000203810010090201a7000070400963c080682d7000070081002421020fc70000778402040090201a70000722c020400902072700007008090a4080683a7
  | 7, 0, 6 => 0x700810398250201a70000204009020300682c70000780002040090201a70000700810084080687270013a01c02040090201a70000722c0204009020e57000d001c02040090204a700007008090201a0e93970000001c02040090210a60000001c02040330240860000001c020400804c72600007008100240806880700007008c50400905c1a70000715402040091501a7000070080e04009020347000077fc02040090201a7
  | 7, 0, 7 => 0x1c02040bd0201a60000700810020170687270000001c18040090201a6000074100204008068727000b701c020400908408700007008aa040090204a7000cc00810024080682c700007330020404d0201a70000700810024210203a70009601c02040080687270011001c02040090201a700007008a70400a0240870000722c02040090202c70000001c10024210202d60000700810094081501a70000700a01040090201a7
  | 7, 0, 8 => 0x7008c5040090214470008401c02040090208670009601c0204009084087000070081001008068727000072a810024080682d70020201c02040090201a70000001ccc028090201a60000733002024080683a700007008850400a0201a70000700809020300683a700007008100242b0201a70000001c02040090843760000700911040090201a7000d001c10024080682d70000000810024081282c60008401c0204009020cb7
  | 7, 0, 9 => 0x7008100240821837700007008a6040090201a700002040090201a0e82c70000741002040090840870000700a04040090201a7000d001c0204009020137000070081080c090201a70009601c02034090201a700000000070081007808500000040090201a0b42c60000001c02024081283a6000d001c0204009068377000070081002408069777000075c8020400905c1a70000001c02040610201a60000744c8b00810024087
  | 7, 0, 10 => 0x7008100244608408700007408020400908408700007008f2040090201a700000008100241a0dc2c600007008100242905c1a700007008107ec0905c1a70020501c02040090201a700007008aa040090201370000700810024080699970000001d69008100240860000700810024213380870000731418040090201a7000b700810024080682c700007008aa040090683770000700810024081504a70000700810398090204a7
  | 7, 0, 11 => 0x700810024080690070009600810024080682c7000b701c02024080683a700007008102f40905c1a700007008e3040091b81a70000704009020540682d700007040e6024080682d70000001c02040090212660000715402040090201a70000204009084080682c700000008100240804c2c6000cc07c02040090201a70000700810390250201a70000001c090201a0e82d60000700810010090840870008401c8b00810024087
  | 7, 0, 12 => 0x700810024080682c70000700809084080683a70000700810024083d83a70000001c020240804c3a6000070080e040250201a70000704009094080682d70000204009020170682c70010400810024080682c7001bc00810024080682c70000700810028250201a70000001c020241a0dc3a60000703810024081501a70000700810094080682d700007008100201a1ca0670000722c02040090203770000001c020402505c1a6
  | 7, 0, 13 => 0x20801c02040090201a70000204004024080682c700007008104ac090201a70000204009118080682c70013101c8b008100240870000001c02040210207260000700a07040090201a70000001c8b008100240860000700810024081501370000700810398090201370009601c02024080683a70000715402040090203470000700809174080683a70000001c02040090684c600002040096d8080682c7000070081039809068377
  | 7, 0, 14 => 0x7008fd024080683a70000700810024210d80870000700810024080684070000700924040090201a7000d001c02040080687270000722c02040250201a70000700810024080d02c700007330020400905c1a70000700810024d10201a7000070081002408068f170000700809020170683a70000700810824090201a70000204009020f00682c70000741002024080683a700007008c504009020867000070081002425068377
  | 7, 0, 15 => 0x7008100245d0683a7000070080e040090204a70000722c0231410024087000b701c02010090201a70000700810028090204a700007040090201a0b548700007008aa040080687270000700810024081282d70000001c52008100241a60000001c020400905c4a60000700804024080683a700007008a7040090201a70000700809118080683a70000744c02040090201a7000070091e040090201a70000001c02040090ac086
  | 7, 1, 0 => 0x700810024170683a70008401c02040090201a70000001c10024170682d60000707c02040090201a7000d001c02040090840870000700869040090201a70000700810010090205070000700a0c040090201a70000001c02040091701a600007008100240806a0b70000700810024080693b70000710c02040090201a70000700a0a040090201a700000008100201a1c82c6000070081002408069b870000722c0204009078087
  | 7, 1, 1 => 0x700810398080687270000000810024210202c600007008040240805c1a70000733002040090207b7000d201c02040250201a70000703810028090201a70000001c020201a1c83a60012d01c02040090201a700007008aa040090840870014901c02040090201a70000703810024080682d7000b701c020400905c1a70000001c0231410020136000070400a024080682d70000700811040090201a70000001ca300810024086
  | 7, 1, 2 => 0x70080e0400902013700007008e3040250201a70009601c020400905c1a700007008100241a0de0d7000070081002809020137000070080e040090683770008401c020400902034700007008100240804c2d70000700809020f60683a700007008100242105c1a70000741002314100201a70000700810028090683770000001c020400905c13600007008100241a0dc2d70000700810024080694c7000070081002054068727
  | 7, 1, 3 => 0x1c4b00810024086000076e402024080683a70000700810024080d037700007008c5040460201a7000070081035c090201a700007410020400905c1a70000001c02024210203a60000715402040250201a70013101c02040090201a70000722c10024080682d70000716402038100240870000001c0204025020866000d000810024080682c7000070081083c090201a70000700810024088381a700007008090201a0e8577
  | 7, 1, 4 => 0x7008100244605c1a70000000810024083c02c60000722c02040090683770000001c02041120240860021001c02040090201a70000722c02040090a4087000022a810024080682c700007008100245b0201a70000722c02041fb0240870008401c02040710201a70000001c02040a20201a600007008100241a0dc74700007008103980908408701c020400a0240805c1a80000001c02040091b81a6000070081002408069e67
  | 7, 1, 5 => 0x1c0229c1002408600007008c5040090201a70000722c02040090209d700007008aa024080683a701c0203810010090201a80000001c02040290201360000001c02040090687460000700810024080c08670000001c8b0081009408601c0204004028090201a80000700810024250840870000001c020400934408600007040090201a0b58e70000700810094080682c700007008100100905c1a7000d001c02024080683a7
  | 7, 1, 6 => 0x21101c02040090201a70000722c02040090203070000001c02040170687260000204009020540682c70000741002040290201a7000b701c02040610201a700002040e6024080682c70000715402040090204a7000d201c10024080682d70000001c02040710201a60000001c0204009020e9600000008090201a0e82c600007040090201a0b57770000001c02040091cc086000070094e040090201a7000073300204009020867
  | 7, 1, 7 => 0x7008e6024080683a700007009f5040090201a70000715410024080682d70000700810024081282c70000001c10024082182d6000070080e0400806872700007040090201a1c82d7000073308b00810024087000d201c02040090683770000204009094080682c70000738c10024080682d700007008100280806872700007008c5040090203470009601c02040090207e700007008100201a1c82d70000001c02214100201a6
  | 7, 1, 8 => 0x704009020e50682d70000700809094080683a70000001c02040091ac1a60000001c02024083d83a60000001c02040090841760000700815040090201a700007008100241a0dc72700007008107180908408700007008e3040090683770008401c02040250201a7000b701c0204009020867000000081035c080682c6000075c802040090201a70008401c55008100241a70000700810024082183a70000700809020540683a7
  | 7, 1, 9 => 0x700810024080683e70000700818040090201a70009601c02040090208670000722c02040090203a70000021002040090c01a60000001c8b040090202d6000070080e040090840870000700810094080683770000722c020400806872700007154020400902013700007040090201a0b42c70000001c02040093e40860000700810028090840870000715402040090683770000700810024210202d70000001c0204009218376
  | 7, 1, 10 => 0x7008aa0400905c1a700007008100240804c2c70000716402040090201a70000001c02040250201a600007008100240805c8670000733002040091701a70021301c02040090201a70000700810848090201a700007410020400902086700007008102f4090201a700007008100241a0dc2c70000001c020400916c086000b701c8b008100240870000001c02040090f41a6000070412b024080682d7000d001c020400905c1a7
  | 7, 1, 11 => 0x1c02040090dce060008401c02040090204a700002040090201a0b42c70000700810398090208770000000810010250201a60000000810024170682c60000722c02040090840870000785002040090201a700007008c5040091ac1a7000d001c02040090216270000001c02040080689e60000700810024080695c70000000801040090201a60000700810024080693970000733002028090201a70000001c8b00810024376
  | 7, 1, 12 => 0x74108b008100240870000001c02040250203460000001c02040090211b600007008c5040e60201a70000001c02040090ec1a60000748c02040090201a70000700810034090201a70000203810024080682c70000001c020400907808600002040090201a0b1bb70000700810854090201a70000001c020245d0683a601c5500810010090201a8000020400a024080682c70000700810010090208670009601c8b00810024087
  | 7, 1, 13 => 0x74088b00810024087000070080e024080683a70000231401040090201a700007008103980905c1a7000070080a024080683a70000733002040090201a700007008c5040250201a70008401c10024080682d700007008090201a0e82d70000001c02024170683a60000700810024081283770000700810024080697470000001c10024080b4dd6000d201c02040080687270000722c02040090201770000700810468090201a7
  | 7, 1, 14 => 0xd201c02040090840870008401c02040090683770000700810024080c034700007008100242505c1a70000001c020400849872600007154020400806872700007040090201a0dc2d70000001c02040082187260008b00810024080682c70000700a16040090201a700007008100241a0de0b7000070081002408068fc70014901c10024080682d70000722c020400402408700007008e3040080687270000722c0204009118087
  | 7, 1, 15 => 0x700810024080683a70013a01c02024080683a700007008e3040090840870000001c02314460201a60000722c02024080683a70000001c10024080682d600007040090220e0682d70000001c27040090201a601c0203810024250201a80021701c02040090201a7000073300204009020347000070081002408069a27000002580e040090201a60008401c0204009020137000070088f040090201a700007008100201a1c9007
  | 7, 2, 0 => 0x786802040090201a70000001c020100905c1a60021901c02040090201a70000001c02040090683760000700815040250201a7000070081002408069fa70000700810398290201a700007008c5040090204a700007008100201a1ca1870000700810024e20201a7000071540204009084087000b701c02040090201a70000001c8b0081002072600007008100242102072700007008100240804c37700007008100201a1c82c7
  | 7, 2, 1 => 0x731410024080682d700007008100240806a1b7000b701c02040090203470000001c55040091501a60000700810024210202c70009601c02040090201a700007008100245d0201a70000001c59008100240860000700810024080d03a7000d001c0204009020867000d200810024080682c70000700804028090201a70000001c10024080d02d60000034002040250201a6000b700810010090201a70000001c0204009124086
  | 7, 2, 2 => 0x810024082182c60000722c62008100240870000700810024170682d7000d201c02024080683a70000001c02040092bc08600002040090201a1c82c70009601c02040a20201a70000001c02040090d0376000074085500810024087000023c810024080682c70000001c02040e63941a60000741002040090201a70000238c10024080682c7000076f002040090201a700007008aa040090208670000001c0204009378086
  | 7, 2, 3 => 0x7008e3024080683a70008401c020400806872700007008c5040090201370000700810010090201a70000740802040090201a70000700924040090840870009601c020400902034700007008c5040090683770021c01c02040090201a7000d001c8b00810024087000070080e0400905c1a700007008103f4090201a70000700810024ce0201a70005500810024080682c700007008100280905c1a70000700810025b60201a7
  | 7, 2, 4 => 0x7008100201a0dc7270000700810094080c01a70000001c0204009020fc60000715402024080683a70000001c02024082183a60000700810024083c02c70000700810874090201a70000722c020401e0201a70000700810024211cc0870000722c022a81002408700007008100240805c347000070081002408069f3700007410020400902034700007008090201a1c83a70000204009020e50682c70000700810024083c01a7
  | 7, 2, 5 => 0x7008090201a0e82c70022001c02040090201a70008401c020400908408700002040090201a0b0f170011001c020400905c1a70000700a1f040090201a70000700809020e50683a70000700810010090203470000733002040250201a70000787802040090201a70000722c020400905c1a700007008100201a1c94c70000700810024081508670000700810398090208670000700978040090201a70000022c02040090202c6
  | 7, 2, 6 => 0x722c020400902054700007008100242b05c1a70000722c02040e60240870000001c020400806900600007008100240806a067000070400a024290201a70000001c02040bd05c1a600007008100258f0201a700007040090a4080682d700007041fb024080682d70012d01c02040090840870000700810024080696070000001c0204009020d460000001c8b008090203a60000001c02040080687260000001c02040250204a6
  | 7, 2, 7 => 0x722c02040090210a70000722c0204033024087000077f802040090201a70000722c02040090940870000001c02040080d07260000700810024290683770000700810094080683a700007008107ec09068377000b701c02040090f41a70000001c10094080682d60000700810108090201a70000700810024360201a70000001c022a80905c1a600002040090201a0b1b570000001c02040093880860000700810024083d81a7
  | 7, 2, 8 => 0x1c020402502013600007008090201a0e9b8700007008100242116c0870000001c02040250683760000718802040090201a70000001c02034090201a60000733002040090204a700007008c5040080687270008400810024080682c70012201c02040090201a7000d201c020400905c1a7000070081035c080682c7000b701c02040250201a7000076e402040090201a70000700810024080c04a70000001c0204009084086
  | 7, 2, 9 => 0x7008aa040090201a700007154020400905c1a70000700a22040090201a7000d201c02041660201a70000001c020400905c8660000700885040090201a70008401c02024080683a70008401c02040090c01a70000700810024170687270009601c02040250201a70000704009020300682d700007008e30400905c1a700002040090201a0dc2c70000700810094210201a70000700a21040090201a7000d001c02040090201a7
  | 7, 2, 10 => 0x7008c50400908408700007040090201a0b5c470000001c0204009020f060000001c020404d0201a600007008100940805c1a7000070081002408069d870000700810028090208670000741002040250201a70000788c02040090201a7000070081075c090201a70000733010028090201a70008401c11040090201a70000001d02008100240860000700810024082182d70000733010024080682d700002040090201a0b1b37
  | 7, 2, 11 => 0x700810010250201a70000700810024170682c7000b701c02040090204a70000733002040090683770009601c02040090ec1a70000700810024080c013700002040d7024080682c70000700801040090201a70000700810024081283a7000d001c02040090203470000001c8b0081007808600007008090201a0dc3a7000070081026c090201a70000001c10024081282d6000070080e040090208670000000810024080682c6
  | 7, 2, 12 => 0xb701c10024080682d70009601c02040090204a7000b701c27040090201a70000700810398090201a70000722c02038100240870000001c11040090201a600007040090201a0e82d70000000810024080d02c60000722c020400a0240870000001c02024080683a60000722c02040090202d70000001c02040091283760000001c8b0081002417600007008aa040090203470000700810890090201a7000073300204009020137
  | 7, 2, 13 => 0x1c100240804c2d60000714802040090201a70000001c02024080d03a600007008100241a0dc3a70000700810024080690a700007008100240805c4a700007008100cc090201a70000741002040090204a70000001c0204009020f660000001c100241a0dc2d60000001c02040090ac176000002dc02010090201a600007008102d8090201a7000077848b008100240870000231410024080682c70000741002040090208c7
  | 8, 0, 0 => 0x700810024080698070081002408068377210070081002408069c0001c8b0081002408601c02040090201a0b1c0700810024083941a701c550081002408069c0001c020400902086601c02040090201a1c9c07008e3040090201a7348070081002408069c0722c02040090201a701c020381002408069c0700810028090201a701c02040090201a0b5c0001c020400905c1a6
  | 8, 0, 1 => 0x1d040081002408069c9601c02040090201a701c020400908408069c0001c020400902013600007008100241a0dd8b701c02040090201a701c02040090201a0e9c0001c10024080682d600007008100240812980733002040090201a701c020400902030069c0001c02040250201a601c02040090a408069c07008107ec090201a701c023141002408069c0001c0204009020346
  | 8, 0, 2 => 0x1c020400909408069c0700810024081501a701c02040e602408069c0001c02024080683a600002040090201a0b1807008aa040090201a7340070081002408069c0001c020400908408600007008100201a1c980700810010090201a701c020400911808069c07008100240805c1a7
  | 9, 0, 0 => 0x1c02040090201a6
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
  | 0, 0 => 0xffffff8000000000001fe0000f000fd8079fbc03fc000000000000cc00007bffc0001fffe0000fffe00000000000000001ef
  | 0, 1 => 0xf000fd8000003fc000000000000ff007f80000000331819190ff1c000000000000001fe000000e0fe787e7c3c003c601e7ef
  | 0, 2 => 0x7bc00000180019000fffe7f807fc03fc000000000000cc60646400000018001ffff0000007980003fc01fe01ff
  | 0, 3 => 0xffff000000000000331e1f9900000cc0000000007001fe0000ff000000007bf30733599959c00000000007bc000001fff800
  | 0, 4 => 0xff00007f80000000331e1919000e0fe0000000000330000000000000787e6400383f80001effc1cfde67dffffc0000000000
  | 0, 5 => 0xffffff8001ffc000331e1f9f000ffff80007fc000001ffffffcc1ccd66657fc000001fe0190000000787e0000003300001ef
  | 0, 6 => 0xfff0e7f860400070019801ff0000fe607e643307334000000001c007f80673307000000000ff1cfd8079fbfc003c6000000
  | 0, 7 => 0xff1cfd8000003fffffe01fffff000f180007bffffcce000000f000f18079803fc03fe01fe00fc1cfde67d803c0030401e7ef
  | 0, 8 => 0xcc7fffffc038001e001f000e0007f807c3c3fc3801e610ff00f1800000003fc000001ef0f1ff007f878003ffffffffff
  | 0, 9 => 0xff000000000000003f1e1f9f000e000787e7c3fffffffffe10ff00cc7fffe4000700198019cf000fde07dffc03fc00000000
  | 0, 10 => 0xfe007e000000331fff990ff00f1fffffbfc0000001e6000000ffff80003fc03c601e7ef001c0066007fc007000000000
  | 0, 11 => 0x7001fe01efff00ff807ffbfc0000001e7effc1cfd8000000000331e1f9ffff1ccd6665673fc03ff81ff90
  | 0, 12 => 0xcc787e003fc733401e78cf01cf1fff9ffc007001fe019c00000000007bffc733400000000e0fe78007c000700198019c
  | 0, 13 => 0xffff3387819bf0003040185ef0000cc66646403c00380019ef0000f000787bc03fffffffe0000ff007ffe7fffc7334000000
  | 0, 14 => 0xe0fe078183fffff34000000001c007f807fc03fc01fe00100000fc607c7c3fc7c061e060f00e0fe0078783fc0330000000
  | 0, 15 => 0xff00ff807ffff307335999400cc1ccd6600673fc7335ff959ccc1c006665673fc03fffe01ff0000fe607e7c003fc01fe019c
  | 1, 0 => 0xc000cd6065670cf8cca666a6300e0fe7ffe7c3fffffe01e7efffe3ff807f803fc73c600000000e3027fffffffc03ffffffff
  | 1, 1 => 0xf0fff180000000003f801f800ff1ccd7f80673300331999590ff1ccd7fffe73c07305ffe79cf000f18079e30007c019e019f
  | 1, 2 => 0xfe787e643fffffffffe0000000c787e040000331ffff9c0000cc787e7c3fc03f601e7ef0000fc00000000003f181f1f0
  | 1, 3 => 0xff000000007fffc7c07fffffff000c10079e3000700000000000e00078007fffc73f7fffe000000c000787bffc7001ffffff
  | 1, 4 => 0xcc1ccd7fe5673300001ff94000000cc787e670000331ff9190ff1c007fffe700383f9e1f80000e0fe0000000000331ffffff
  | 1, 5 => 0xfc1cfd8079fbfff8007e007f000e0fe7f80003fc000199f600ffff00007ffffc3ffc7ffe7ff0000007f807fc007c07e1f80f
  | 1, 6 => 0xffffffff807fc03fc01e001f00000cc607e64003fc0001fe0000ffff807fffc0383f80000000000fe000000003ff30000000
  | 1, 7 => 0xf000fd8079ffc00700198000000e0fe787e7fc3ffc09fe1810ff0001ffffffc007001fe00000000cc607c6400383f80001e0
  | 1, 8 => 0xcc1ccd00007bc0003ffffffff00fffe7ffe7fc0003c00001ef00ff3380001bfff8ffe01fe63f000f1ff86043fc03f6000000
  | 1, 9 => 0xff1c007fff803f0000199f600001c0000007bffffc01ffffffcc1ccd00616300003f981919000e0000000003fffc067e066f
  | 1, 10 => 0xe0fe7ffffff307335ff95ffff1f018781800038c00660063fffff18000003ffffff99959cfc1cfde665673ffffffe1f9f0
  | 1, 11 => 0xe0fe787e7ff3073f599f5fc001ccd00006700383f80001f0001c007fffffc03fffe0001ef0fff021f820000383f9e1f9f0
  | 1, 12 => 0xffffff8079803c383ffe1ffff0000f00078783c383fe01e7efccffcd7fe57fff0733599f79cff1f018781fbc307031981010
  | 1, 13 => 0xcc1ccd7fe57ff307f3799959fff0001ffff800007001980010ff00007ff9803fc7335ffffff33e33280000000383f9fff9ff
  | 1, 14 => 0xc01cc16661673fc73ff99ff9ccc1ccd67e5e7fc00001fffe00cc1ccd667dffc03fc01ffffff0000007f807ff307335ffffff
  | 1, 15 => 0xfc1cfdfffdffffc03c601ffefffe0fff87ffc00f8c0866080000ffcc7ffe7fc3ffc39fe1800f01cf1e679ffccf8cca666a00
  | 2, 0 => 0xcc1ccd7f80003cf8fce01e7effc1cfdfe7ffffff83f9fffff000e0fe7ffe7fffc73f7ffffffff1ccd667de73fc7c06000000
  | 2, 1 => 0xff0066007fc03fc39fe1810ff1fcde6656700073f60001ff00e3fef87e7cc038cca00006300e33280007fc03fc01fe01ff
  | 2, 2 => 0x33e332801a98ff0700199f7ff001c0066006703ffc39fe0010ffffcd7ffffff307335f9fd9cf0fff18079fbffffffe0001ef
  | 2, 3 => 0xcc1ccd7fffe7333ff34000000ff1cffffffe70038ff9e7f9f300e032181a180000001fe01eff000ff8079fbffc73fe000000
  | 2, 4 => 0xf180007bffc7f379f979ff01cfd8079ffff3fff7fff7ffffff007fff803fffffffe0000f01c006679e70038ffe000063
  | 2, 5 => 0xf0e3f199f9fbccf8cca660063ffffffe67dffc0383f801f80000fffff87e7fc038c00000063cc1fcd67e567f307334000000
  | 2, 6 => 0xcc1ccd7fff67000000001e7efff1ccd7e7f67003fc39fe1810ff00cc6064643fc03fe01e7efffffffffffe73fc73ff99ffff
  | 2, 7 => 0xfc1ccd0000003c003f7819190f000fdf87ffffc00335e1ff9cff00018001803fffffe01fe00ff00ff80000033c7f359f959c
  | 2, 8 => 0xff00f18079fbffc73fffffffffffffe000000000733199919cf000cc607de40007001fe01ff00e0fe787ffc3fc0331fffe00
  | 2, 9 => 0xff1cffe66567003fff9e1f9f0ff1fcd8000003fc00001e060030e330999898f3c733d999d9cffffff80007fc03fffe000000
  | 2, 10 => 0xff1ccd787e643fc73359f979c00e0fe7ffe7c0cf8c00666a63ff1ccd7fffffc0003318191ff001c006665673fc70041e060c
  | 2, 11 => 0xf1c0c7f860400383f9fffff0ff1cfdfffffbc3c7c001e0000ff1cfd7fffff3fc7c061e0600fc1cfdfffffffc003c601ffef
  | 2, 12 => 0xffff007f807fc0383f98191900000cc787e7c3fc73fe01fe00001c000000003307335819190000000007f8000003fe000000
  | 2, 13 => 0xfffffff87e6400f8c09fe1810ff1ccd667fe73c003c601e600cc1cff667f673f073f79801ffff1ccd7fff803fc7c001e060f
  | 2, 14 => 0xff0000007fc000330000190ffffff80000000000001e060fff00007fe5003fc0001ffffefff00ff807f80333fffc000000
  | 2, 15 => 0xf000ff807ffbf3c7335ff9d9ccc1cfde6657fc00700000019cff00fc7ffffc003fc01fe01ef00e300198000003fffffe01ff
  | 3, 0 => 0xff1f01860103003fff80001ff33e332981a180cf8cca006263ff00007ffe00000033199959ccc1ccd00000033073359995ff
  | 3, 1 => 0xf0ffff8079ffc0003c60001ef00ff007f807c033fc31fe1010ffffff8001803c073c798019cffe332ffff803f073f781f1f0
  | 3, 2 => 0xff1f01800183fff8ffe67fe00cc1ccd0000673c003c601e7efcc1ccd0000633fc733799979ccc1ccd666567000033181919c
  | 3, 3 => 0xe0fe79fefcc038ccbffffffcc1cffe665673fc0001fffe000fe30e1986003f003f199f7f0001f01800003ffc73f799959c
  | 3, 4 => 0xe30000000000f8cca6608630000007f80003ff83fe000000f000f18079ffc0000000001ff0000007fffffccf80c8666a60
  | 3, 5 => 0xfc1cfde67de7000700198019cff1c006600673c383ce61efefff00007fff843ff80c9fffe60cc1ccd7e7f7f300733401859c
  | 3, 6 => 0xff007f867ffc003c7ffffff0000000079fbfc38fce01e7ef000000787e7c330733599ff9c00e30200000000003318191f0
  | 3, 7 => 0xcc1ccd7fe767003fffe0001ff00e0fe787e643fc0001ffffff0000007fff803fc7c0600060fff00ffffff803fc000001fe00
  | 3, 8 => 0xff1cfde67dffff3f3fff9ffffff00ffffff8400383f80001f0f0ffff8000003fc73f7ffff9cff00fdffffffc038001fe01ff
  | 3, 9 => 0xff0000787f803f0733799979f001c000000633fc7000000000cc00cd60656403ffc01fe1810fc1ccd7e7fe70c380ca606a63
  | 3, 10 => 0xff0066006700073f199f1fffc1ccd00798000383ffe1f9ffffe3007fff98f300001fffc00001c0000007bc038cca666a63
  | 3, 11 => 0xf300f3807bfbc0f8c09ffffff00ffffff867fffc03fe01e60000e332199a18c0f8c08000000ff1f01878003c3c0038001800
  | 3, 12 => 0x1ccd660067003fc3800001000e332800000003fc01e001ff001ccc00000000383f9e1fffffffcff7fffff3fc7031fffe10
  | 3, 13 => 0xe0fff87e7c3fc73c7fffffffc1ccd7ffde73ff8c09fffe00001ccc7ffe67330733401940000e0cc787e7c00383f981f1f0
  | 3, 14 => 0x1ccd6064670cf8cca666a00ff000066650000383f80000000000007f860400f8c08666a630000007ffe7ffc073c6000000
  | 3, 15 => 0xff00f07ffff83ff83f9fffe00fffffffe7f7f3ff83f9e1f9f0ccfcff7e7f7f03ffc38000000ffe0007ffffc0000000666a63
  | 4, 0 => 0xf0fff1ff807fc007c001e000ffffffffffffff33ff3599959cf00000787f803ffffffe1f800f0ff007ff9fffff83f8000000
  | 4, 1 => 0xf0e0fff87e7c333ffff9995ff00e00e780604333fffdfffdff0f00007f86003fc0001e1f800f000f1f87ffbffffffe01e1e0
  | 4, 2 => 0xffffffffe57ffc3fffffffffff0e0f1f879ffffc03c7fffe00fffffffffe7ffc383fe000000fffffffffffbfffffffe001f0
  | 4, 3 => 0xf000f1fff9fbfff83ffffffff0000000000003fffffffffff0330032801a803fffff9fffffffffffff87ffffc0000600060f
  | 4, 4 => 0x3c383f9e1fff0fffff1fffffffc00001ffe60000fff07ff87ffffffffffe7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd55656bfe4aa9fffea5f46dfdeafdffeabfd5754015af5edfffaffffffe4aa9fffea5ffffffd55656a81b557aaa7ff
  | 0, 1 => 0xf46dfdc05456bfe4aa9555800aaff55ffa9ffd56a3b9c1d990ffffffd55656aaa4801fea6a555e8fe787e7c3c117c6abe7ef
  | 0, 2 => 0xa04551aaa9fbc00a111808190fffffffffffffffffff55595a4428cc606464281b557aaa7ffff92aa7fffa96abfd57fea7ff
  | 0, 3 => 0xffffffd55656956a3b9e1f9b055a8ee5056442abfd57fea7ffffd7fbfffffbf30f33599959caaff55ffa9ffffe4aa9fffea5
  | 0, 4 => 0xff92aa7fffa9556a3b9e1f9b055e8fe505654110a33101111055a8ee787e6c3d7b7ffebfffffc7dfdeefdfffff5fefffffef
  | 0, 5 => 0x6d55800056956a3b9e1f9b0006d558000568000000aaa6a5ec7dddeeedffeaae911fea7b55580aa787e28391b777abb7ff
  | 0, 6 => 0xfba0e5506042a1f557baa7ff5528ee607664330f335111118aabe457fa9ef730f335111118fffffffffffffc117c601414a
  | 0, 7 => 0xffffffd55656955b7fe01595af045f1aaf9fbea95c4614004af045f1aaf9fbd5402a8015800fc7dfdeefdfffc117c6abe7ef
  | 0, 8 => 0x55a8ee7affed403a151e0a1f0aafa547fa9fd7c0a290abe6b5ffd7fbd55652aabfd57fea7ff5a52f02d7878001b556aaa7ff
  | 0, 9 => 0xff92aa7fffa9557a3f9e1f9f055e8fe787e7c17eeab9555810ffbaee7fffed620f11598859cf46dfdeafdffeabfd57fea7ff
  | 0, 10 => 0x5500aa0056003feebb9ffffb5ffd7fbfffffbfc00280abe6a5aa92007fa9a97ff5fefffffefaaff55ffa9ffe20f115100118
  | 0, 11 => 0xa04551aaa9fbeabfd57fea7fff545fbaafffbfc117c6abe7effc7dfdc45456bd7b7ffebffffffbeef777767154a3b981d990
  | 0, 12 => 0x55a8ee787e6c3fefbbdffffbdfafff5fff9ffeabfd57fea7ffaad751ffa9fbffefbbd55591855e8fe787e7c2aaf915dc859c
  | 0, 13 => 0xaa5711878193f811746aba7efcc38cc666565295156eaabfeff045f1aaf9fbc01b556aaa7fffffffffffffffffffff55595a
  | 0, 14 => 0x55e8fe52d7d57ffffff55595aaaff55ffa9ffc2ae8115400105468fc687c7c2a85c061e060f55e8fe787e7c3feebb9555910
  | 0, 15 => 0x5500aa005600330f33599959ccc3ccd6665673fefbbdffffbdcc3ccd66656715402a8abfea55568fe687e7c2abfd57fea7ff
  | 1, 0 => 0xc42ccd6265670cf0cca666a63fffafe7ffffd7ffffffffffff5500aa0056003ffffff55595a0000002aa9a955402a8abfea5
  | 1, 1 => 0xfafff5d55056954a3b9015910ffbeef7fffef730e331999594ffbeef7fffef7eafb95ffe7bdf045f1aaf9fbea8fd179e879f
  | 1, 2 => 0x55a8ee787e6c3ffffffffffff55a8ae787e2c156a3b9ebffb555e8fe787e7c3ffffffffffff55e8fe505654157a3f9e1f9f0
  | 1, 3 => 0xff92aa5556002a85c06bea6aff004e12af9eb6aaf915540118a0ed55faa9ffffffffffffffff045f1aaf9fbfffffffffffff
  | 1, 4 => 0xeebecd7fedef7ba4a21ffb6a5f5acef7affef7baeb31ffb7b5ffbeef7fffef557a3f9e1f9f0ffffffd55656910a331abb7b5
  | 1, 5 => 0xfc7dfdeefdffc03a151e0a1f0fffafe7ffffd7fe4aa9fffea5556dff805656bebffd7ffe7ffaaff55ffa9ffd5616afe1f8aa
  | 1, 6 => 0xffffffffffffeabfd57f4a1fa5528ee6076642abfd5754015a006d55800056bd7b7ff41595a5528ee4056443ffffff55595a
  | 1, 7 => 0xf06df5aaf9ffe20f11598859cf5edfffaffffc2e48085408000000002aa9a96aaf915fea7bd55a8ee787e6c157a3f9e1f9f0
  | 1, 8 => 0xec7dddeeedffc000000aaa6a5fffffffffffffc117c6abe7ef00451180001295506ea015842f045f1805052bffffff55595a
  | 1, 9 => 0xffbeef7fffef7f042a1bbf6a5aaff55ffa9fffffffffffffffcc3ccd666567154a3b981d99055e8fe5056542ab5c467e266f
  | 1, 10 => 0x55e8fe7afffd730f335bbb7bdaa1701878183c8b0c42662263ffffffd55656bffffffdddddefc7dfde67577bfffffff5f9fa
  | 1, 11 => 0x55e8fe787e7c371f3f5b9f5fc002c45000046157a3f9415950883c456ea9ef401b55600015a0b92021502003ffebf9f5f9f0
  | 1, 12 => 0xfffffffffffffd7b7ffebffff5040f02878783d7b7ffebffffeeffddffedffff0f3b5bbf7bdaa5751afa9fbc30e031101010
  | 1, 13 => 0xeeffddffedfff30f73799959eff92aa7fffa9420e011100010ff92aa7fffa97fefbbdffffbd33c332911210957a3f9ebfff5
  | 1, 14 => 0xc83cc5666167374f3bd99dd9ccc3ccd66e5e77fe4aa9fffea5cc3ccd6eedef6abfd57fea7ff0000002aa9a9730f335bbb7bd
  | 1, 15 => 0xfefffdfffdfffd517eeabffef55e8fe787e7c00e0808440800ffffffffffffc3ee839541810f87df5eef9ffc4e0888444800
  | 2, 0 => 0xeebecd7fedef7cf1fceefefeffdfdfffefffffffebf9fffff5fffffffffffffffffffffffffffbeef7fffef6a85c0614000a
  | 2, 1 => 0xaaff55ffa9ffc3ee839541810ee3fcde76567801b55600015a55e9fef87e7c8010442000042004110800010aabfd57fea7ff
  | 2, 2 => 0x114132801210bf1f7f7bbf7ffa83c456ea9ef43ee839541810fffffffffffff76f3bdf9fdbcfafff5fff9fffffffffffffff
  | 2, 3 => 0xcc3ccd6eedef7bbff7755115affbeef7fffef5dfaffbe7fbf311c032181a182ab5d47fea7eff045f1aaf9fbf74f3bd115918
  | 2, 4 => 0xa04551aaa9fbfb8ff379f979ff06df5aaf9ffffbfff7fff7ffffffffffffffffffffffffffff83ce56ef9ef4010442000042
  | 2, 5 => 0xf2c7f1bbf9fbccf0cca666a63ffffffffffffd57a3f941595055edfff87e7e8010442000042ee3fcde7e5e7fb1f77711115a
  | 2, 6 => 0xffbeef7fffef6811546aaa7efffbeef7f7f6f000a010000010ffbaee7576643d517eeabffefffffffffffffff5f7ffbbffff
  | 2, 7 => 0xfc3ced4454463d1b7f781d1daf5edfffafffffd6b3bdebffbd0000000000003ffffff55595a5500aa005600338fb359d959c
  | 2, 8 => 0xf045f1aaf9fbf74f3bdbbffbdffffffd55656b30f33599959cf428ec6afded620f115baa7bd55e8fe787e7c3feebb9ffffb5
  | 2, 9 => 0xdd3cef6677673fffffff5f9faee3fcdc54446aa848001e060532c330999898f34f33d999d9cffffffd55656801b55600015a
  | 2, 10 => 0xffbeef7d7e6e3b8fb359f979d55e8fe787e7c0cf0cca666a63fffffffffffff91b777abb7ff883c456621672a858041e060d
  | 2, 11 => 0xfba0e550604157a3f9ebfff5ffffffffffffc284800140000fffeff7fffff4284800140000fc7dfdeefdfffc117c6abe7ef
  | 2, 12 => 0xffffffffffffd57a3f9c1d9d04428cc686c6c374f3bd115918a87d55c40056b30f3359191980000000000000000000000000
  | 2, 13 => 0xfffffffd7e7e80e0808440800dd3cef6677671400280014000dd3cef6677673f1f7f7bbf7ffffbeef7fffef6a85c061e060f
  | 2, 14 => 0x6d55800056800a110000110ffffffd5565680000000a0605ff92aa7fffa97ff5fefffffef5500aa0056003ffffff55595a
  | 2, 15 => 0xf545fbaafffbf3efb3ddd9d9ccc7ddde66577800b114000118fffafe7ffffd6abfd57fea7ff0282001100002abfd57fea7ff
  | 3, 0 => 0xaa1701870103801b55600015a33c332991a188cf0cca666a63ff92aa7fffa9510a331899594eebecd554446330f33599959c
  | 3, 1 => 0xf06df5aaf9ffc01154600014aaaff55ffa9ffc3ae831541010ffffffd55656be1f7d799c5deffd3baffffb9ff1f7f7b1f1fa
  | 3, 2 => 0xaa1701878183d5e0aa8455800cc3ccd4444463eb5fc7ffe7efcc3ccd666567330f33599959ceebecd776567310b33589959c
  | 3, 3 => 0x55e8fe78fefc4010442aaa6e7cc3ccd6665673fe4aa9fffea507820a1106003f1e3f1bbf7f5000501800002bffffffddddde
  | 3, 4 => 0x22c31091001080f0c4a440842aad751ffa9fbfffffff55595af045f1aaf9fbc0000000000000000002aa9a94cf08c8666a61
  | 3, 5 => 0xdc3ced6675672a1f5579885deffbeef7777673c717ceebefefff92aa7fffa97ff4ae9fffee5cc3ccd6e6d6f300b31489859c
  | 3, 6 => 0xaaff55ffa9fffc117c6abe7ef0000002aa9a97c117c6abe7ef000000282828330f33599959c000000000000111a371a1b1f0
  | 3, 7 => 0xcc3ccd666567001b55600015a55e8fe787e7c3fe4aa9fffea50000002aa9a9400140600000aff92aa7fffa955402a8015800
  | 3, 8 => 0xffffffffffffff7f7fffbffff5500aa005600001a150000150ffffffd55656bffffffffffffffffffffffffeabfd57fea7ff
  | 3, 9 => 0xff92aa7fffa97b0f7379b979f883c456621673fefbbd5559184428cc60646403ee839541810fdbcef7effef4c704ca626a63
  | 3, 10 => 0xaaff55f72177bf1f7f7bbf7fffc3ced6efdef557b7ffe1f9faffd3baffffb9ffe4aa9fffea5a87d55eea9ffc010442222263
  | 3, 11 => 0xf145f3aafbfbc0e0808eeaea5006d5580005695402a801580033c332999a98c0e0808440800aa1701878183c140028001800
  | 3, 12 => 0x883c45662167000a010000010004110800010aabfd57fea7ffcc3ccd444446157a3f9ebfff5fffeff7fffff7feeab9fffeb5
  | 3, 13 => 0x55e8fe787e7c3fffffffffffffebeed7ffdef7fe4aa9fffea5ffbeef7fffef730f33511111855e8fe787e7c157a3f9e1f9f0
  | 3, 14 => 0x442ccd6064660cf0cca666a63ff92aa7777213ffebf955595000000000000000e0808662a210000002aa9a97e1f7d711415a
  | 3, 15 => 0xffd2fa7ffff97ffebf9fffff5ffffffff7f7fbffebf9f5f9f0ddfcff7e7f7f03ee839541810fffafe7ffffd4000000222221
  | 4, 0 => 0xfafff5fff9ffea85c061e060ffffffffffffffbbff77dd95def580aa7affa97fffffff5f9fafafff5fff9fffffebf9555950
  | 4, 1 => 0xf5edfff87e7eb31f7779995de05a80e5006043ffffffffffff0f920a5506003fe4aa9f5f8a0f5c5fbfafffbffffffff5f9fa
  | 4, 2 => 0xffffffffffffffffffffffffff0edf5faf9fffff5fefffffeffffffffffffffd7b7ff41595affffffffffffffffffff5f9fa
  | 4, 3 => 0xfad7f1fff9fbfffffffffffffaa92005500003ffffffffffff1100220012003ffffffffffffffffffffffffe8014060a060f
  | 4, 4 => 0x3d7a3f9ebfff5fffffffffffffea4a81ffe6a5fafff5fff9fffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 549 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 549 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 549 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 549 then wireAt i else 0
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
  | 4 => 1
  | 5 => 63
  | 6 => 588
  | 7 => 333
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x8509c22e
  | 5, 0 => 0xfd11fc85f76871ccf59ea295f380647cf0967140ef099029ebd609c3ebb2346be9b01367e266f673e08aae6edd225dffd238782ccdb5318bc9724daec401210bbf1b30fdba7c8fe4b9e99136b2545e22b23be7e6b20f6cdead0f7158ac79120ca218a61b964db5a5938b08838feb4ccc86ead1ba803ce6ed7d073ca57ce3f9ff7bb6aa0b73f521d56dfe9c966b6e464b681fab166670aee46541723e61be943b60d2f0505fc3745d56b61ad15236cb384c11b54a46fd908145986853427137734176ba99404177a13fe5fcd834d58062325484de31c2585f305cf4602d466ab5274fc72e1fe2fe961edcee0e1991721013acf7370c73c7820bf100b4
  | 6, 0 => 0x18c510ff185ae160181928c2179512581780280516fb0aa11681cb891653ab1f161fa33915ff4f9d15ead3ea15e9c523154a768514f39302146fd006146dd678140296db13812d7f1295c328128b84bd124c5a8311a399c011154bd01050454c104494741034e08f0ff03ee00fd089db0f39231c0d8687440cd408630c76b2fc0b84a1910b7da8eb0ae66c630ae213d90a9cf5a10a5a9dcf0a0a894309f3ad4809edd58508f4d4d408c07176086456d6084d7e8007fe25ca0709f9e606d9735906b6b959062f755a05cd84f705a617bc0567fa510524aa2c0434951c0390945f02d338cd02aa84e1010559c400ea61a600deecc100a31e230045c76200339b29
  | 6, 1 => 0x373f3ec3371fff31371b197a36d1397b3682f7d33600ca7c35ab7128355702dd3471866a34173658340c055d33c91f57338dc01b336432ef333c765832b5811832b55a233001770d2ffb230b2eb1aa0b2e51f46b2e3448982cfd4cb22ce9fef52ccee7532cad02f52c9221e72c6e01d62c6ca0ca2bdf030a2baf016a2b917ff32aa184d62a38c2ec29c4b9f8298caa25296764912868c67527e1f9eb27ded5572608ac4424a13bdf23a8da9423a42b1a2285da642256efe0220765712109b4d620d54d3220d3d9321fc607481faca7e11f8294af1f3f8e3a1ed403561e7df9bb1e2327cd1d1577801d0e08481c9cc1e11c4478291bbefd00197635b719575762
  | 6, 2 => 0x54aaacd35417daf853de67c353d6f88b53a5b30e538a35da527dd9af51e678cd518f293a50fcb6f250cc2ead5051ca7b4fdd30bb4f5855754e47e56f4ded216a4ddb20e94d51a8794d3954b14bb9438c4b7893db4ad4adef4aae570449aef55f4959e45649134c5c487d7dca47a4f907476ee9434769244146de68bf45f7656045a5e8304486777543fe1c4243b78a8843a5743a433fa33f42d567a841d93827417c5d42417ae7e73fa021c53f768bf93f313b653f11611b3e51fe3b3e0356eb3da2639c3d5754713d2c4ded3cc603293cc5e1b93b05bce13ada9ce13ad7d8023a8d85f33a4ffc3c3a1913043a06291539feb9dd39a09c3938d4e1af37698972
  | 6, 3 => 0x6d163e776ca96ae46c195fe56b4a66bc6addd2ff6ad4a9de6acd02376aca05646a8b03dc6a7754776a1ef21b69b423db69904ec968a9f521681b51e867848dec670fc654650de75064da14d4644c16fc63dad59c6335b283627b547b626bd2a861e3211861cf0db961c65e3561b265a161524f3b60804f1e60649ab05f8b3d6e5f7c47355e8da9895e1189e65dd275755d322de45cb3a9a35c9ba2565c4e2ac45c3029c65c29e2115be1ec575bdf984a5bda7d1f5bc4aaa55b540f715b3e9c8f5aef5e605aeaafac5ad711ff5ad097475ac80da459f16d3b59e1e4e459ba9996596d21fd594ecaa758814a3c585f4dd257c889975669e23a55db648e557784d6
  | 6, 4 => 0x8a85b86389d569fb89a3748f86fb326786eeafff866967f086392ab685f39f378577d8858519a7da84fccbd184b611ad84930d6b82cc14a7828233cf820143b281a10aea8182b7597d9e80da7d2fce9f7be938c57bb3936c7b901b097b1618fb7b0ea9c37b01ab087ad078527acc2fde7a3a10947a14268a7a0aba6179a44cd979a3e8de7998894b7976ef16793f4342787f67e7782d97a777bb5590779d4507772d50a876eb3c56758c4baf754b623c74f651ad74c9adb074ad0989740bdf8c7344af817319db9a72d87a3471bccea571a0c8457197b2e1715349d86ff14a9a6fe5d5ef6ef5db166eed94c26e73c30c6e13b8366de80b696d4702266d2e51f2
  | 6, 5 => 0xa7fa25aba7eb8b52a73ab0a9a63ffba9a5dcee7fa59e3740a59a5c9ea56dac4ea431f6aca37f1985a292d4c7a1de1bd6a17f2cf5a065672c9f9fff0e9f52e13b9f439daf9e6c565d9e626cf09df5d4469da346aa9d7ab9039b94a72a9b52b2589b1a9d6d9aa8ebcf995be1e198d8797d98d0b39298548f0596ff863395c9546a95bdb7e2958ffed79522500394e7b02b948d31c094759ec3934f2dc492c42ceb928c0e3292890d2d9267aa08920ca6d891d00169919d2cb5908fe423902d5b0c8f80f1fe8e96add98e4e62f08e26e5f78e08135a8d48f9728cf747248ce6acb38cb996418c851cd58c833b648c0b847c8b34a47b8b3305c98b02f4388aeaa070
  | 6, 6 => 0xc0eb8503c0d37634c0d361dbc060a091bff74d00bfef54cabf1a8222bec23783be857965be69df7cbe50368bbe396f36bdd63256bda35685bd87d73dbd4522f2bd15572dbcf80b4bbc47243bbbf07120bb50a754ba631ba3ba3fb5e4ba084093b9f702dcb9eb5792b9c4a930b9653685b91fed18b8b8baf5b88558bfb87316acb83becbbb80fdac9b76c0b6ab749d50ab5b5d604b4df7b92b40a363cb35d6a39b3343808b2a00218b1d2b0c0b1c9a275b0b62913aec61f7eaeb1faadae111fefad51179fad44c3afacc407ebac6ef4bfabedc2e5ab84c9f8aab9a7a6aa9b79a9a9dbad5ca9bb98f1a9b9e507a91c78f8a8fc3611a8cc5a0fa89a1b07a8255610
  | 6, 7 => 0xdc67067bdc049fe3dbe1a6e5dbb86e3adb2c04c2daf02c62daaf4034d9a8cf76d96a2915d847fa4bd83c1955d7bf8d9ad7992ac6d6e83ad7d6afcb8ed67cc18dd5a65f81d5773a0dd4b4b8a8d487d60cd43a869fd42490f3d1d3623fd1793065d15b7c90d0c799fdd068378fcf548207ce978d00ce5092a5ce12a4a5cda5fffdccb5de94cb7ca350cb5b9707cb1fb958cad7f953cad5cd5cca523962ca011952c9ea2d62c9dc4c4bc978dbe5c93ab5fac8afae3fc8913aa5c87d69bec83f717cc75463afc6fa342cc464d16cc416c343c406c3f6c3cecc72c3822ec6c346ea28c3409628c2eec356c2e41815c2d474bfc1fd94bec1f7f2dcc1c565cdc18f9538
  | 6, 8 => 0xfb94f6e0fb8d87a8facfb439fa8a4cfff8421c57f7c0730ef79c521ef70ed2fdf6bfd03bf69a08d6f65e2a99f5ece40cf5dd3d9ff5a51193f4ca4046f4864779f478771df36d449cf34b047cf344d7bff333a86bf31a1c8cf1a56a3def11659ceea7e7deee9658e8edd2f3c1ed36436aecb12c2eec41d777ec31a06bec3052a1ebe715f8eb5387c3eaf6325cea0c25f7e95836c5e93545f6e90aad35e8f129c4e83c81fbe7e42d54e6deae5ee5f3b30ee59a4bdce4ae5858e44e20b4e3e26edde3d77857e3b3e221e2fd77ace1471e0be0b0c46fe03c95e6dfd42396dfcb88f5dfbd870fdf56b2f6df3078b4de3480bcde02a816ddc41370dd9e38b0dca51aa6
  | 6, 9 => 0xffcabaaeff9fd6b2febbdd1afdffbd4bfda0a089fd93ab53fcf4d0c3fcda5616fc697111fc47648bfc02cecffba0428c
  | 7, 0 => 0x2ee5f83b2ebcdb922eb1aa0b2e10e0672db401b12d5b5aee2cf45da32c5672462aa95048292e66d928f2496d27ded557261b7d86242a74e0240e55d523a42b1a2232fccd21da3c2020bd10b41eb9c8591c91f0b51c4478291a28899f19e4b47719b15e681983ef5b19728323196926bf18bc18ae18b98c20189246be17c5189417c2485d1772225816ed244d1681b180161a6e1f13ec0a3312895f3911f546a611c9fc59106602d20f88aeee0eccb7400e62c7b30d31a8270c11c00d0b5d6d290ae68dfb0ae213d90a5133e109d73f8709c8d28f0820a78307852a5a069778ef0626d89104e60c590346c6ec02fbbdeb02f5fddb0122554d00339b29002f4827
  | 7, 1 => 0x64bb1a68644d152062a89ff76285b16961b0ce8d6013f4555fecffb25eec2d245db7a25f5ab5abb15a910ab559ba999656713ef9563a3637560409b254f6116554bb116252652dd551d26b815164663950c1bb7d4f85907a4f1c75a54e793bc74e31041e4e26b9014ddb20e94cd3f7294c9baf514b36c4a049c137dd48be36e9470ecdb246f3f1d646f372174691d9b845d1eda145a22c60452de03144efaef6448b58424488eff6417604ab3ff13d583f1911403e51fe3b3e22f7d83d7b1e3a3d084ce73cf2573b3c5cd0913be83f2a3ba453603b9517d93b8c25f939dbea5039a4d20d38d4e1af379672ca3661bf2536496b5d358f846f34d1c21a313507a6
  | 7, 2 => 0x9839f57d9825ead2975031b7967edfc894dbd1b4947f4d459437159c92a935379244de8392427637919d2cb5909436918ff96af68f8b65ae8f0950aa8c97eb368b3625d88b33f1af8b3305c98b2532c5881542e48726336286fb3267868acfaf857f37778547b550851f22be84d2c175842625b584135e95834aeb7f8302b3d682f7f5b38130b34b80b18522804dee4d7f2d59fd7b7c8fb07b6389707b592f407a6a09bf79ff8fe978ba6f2e76abcfae76a492f1764d3db573eac0f873ba132f7319db9a7128b49770c45de36ff5e8216ef5715c6bbf6b7e6a7438dc69d3200c69904ec9694152886874221a67e36ec267ce1d7a6722ad00664a2e4d6640f86d
  | 7, 3 => 0xc68acfd0c629c73fc5ca4838c5234e7bc43bc065c3d12e09c169a7a0c11b76cfc0a94172c09467eac08ae272c0701b3dbff74d00bebd2cbbbc327097bbc46b4fba8fd8e1ba47a138ba2b822db96d0978b91fed18b8db3bf4b7aa7e56b275c1e6b19e29acafe37ca7af99e6ccaf3bb977af359018af0a244eaf00eea8adf473f8ab7128a0ab5d1858aaedf902aa7319c3aa454a00a8ff6b76a837e8f9a7eb8b52a6bea662a6bb5e7fa6304a8da5ef21d7a5bb71b5a59a5c9ea50f6f2da3dc3944a3bebdf8a0e18795a06d97749fd23c049ebdebb09deb9d439c0a3ca09bea8a5f9b6fcb9a9b4c7f429b0e75849a79e24f9a31aaa699d4553f9982f7c79914f27f
  | 7, 4 => 0xf9554771f8ec2452f8a2ddc1f75ba0adf542c7dcf46969daf303c3f4f2c3d571f29bf981f0a9d6b2f074c606f0457ffeefb5a3deeee8ad45ee9b0dd6edacebaced1e51c1ec58a0dbea5d0618e9e3dfc4e8ce564ce7baf5ffe7311744e6527f1ce5f93c5de4d4507ee45de151e4386609e2e2b38ee2a072a0e23775cde1f09bdde1edd638e0501feadf890945df1b03fdde7c5035dccedae9dc851221dc5b1b28dc1c8248db27b5cbdae1e332dab6ff36da5e734eda067d68d916e5cfd848c9e2d80e38fad7c3a15ed4cc5423d358ca24d2b37aa2d111535ad0bc3a17d0145ca1cf5bf13fcf548207ce54a77fcde6a237ca146f43c9ad816cc90dcec6c692210f
  | 7, 5 => 0xff731af6ff33d146fee14d72febb539efe971ab2fdffbd4bfd1304b1fbadfa39fba0a51cfaa3a2ccfa359d84fa02b812f9eb2bda
  | 8, 0 => 0xc43bc0659437159c8302b3d64e31041e448b5842196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x11821480300
  | 5, 0 => 0x80000000004000000000200000000010000000000800000000040000000002002148020000000000008000000000400000000020045085200000000000080000000004000000000200350852000000000000800000000040000000002000000000100000000008000000000400000000020000000001001a842900000000000040000000002000000000100000000008000000000000000000020000000001
  | 5, 1 => 0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000006208000000000004000000000200000000010022842900000d4214800000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001
  | 6, 0 => 0x1000000484000000000002000000000000000000000000000000400000000000000000002000000000080000000004000000000400000000020000000000800000000040000000000000000210000000000008000000000000000000040000000002000000708000000000000000000000200000000010000005080000000000040000208200000000610000000000010000000000800000000020000000000
  | 6, 1 => 0x3840000000000020000000002000000000080000000004000000000200000000010000009080000000384000000000004000000000200000000010000000000400000000020000000001000000000100000028400000000c200000010410000000000008000000000800000000020000000000000000000080000000004000000000200000c410000000000008000000000800000000040000002100
  | 6, 2 => 0x800004104000000000002000000000200000030800000000000800002082000000000000000000000080000000004000000000400000000000000001080000000000040000100200000000000100000000008000000000800000000040000000001000000000080000000004000010020000000000000000005080000000084000000004200000000000100000000000000000000000001882000000104100
  | 6, 3 => 0x8000004840000000000020000000001000000000080000000008000000000200000000000000005080000000000040000004200000000e1000000000001000000000000000000002000000000200000400800000020040000000000040000000000000000000000000000008000001c20000000000020000000000800002004000000000004000001210000000820800000000000800000000020000000001
  | 6, 4 => 0x5080000000000040000000004000000000100000000000000004840000001002000000085100000000508000000028400000000000200000061000000000000800000000040000000000000000000100000090800000020040000000000000000000001000000000080000410400000000000200000021000000000000800000000080000000000000000610000000030800000000840000000000000000000000
  | 6, 5 => 0x8000000000400000242000000012100000004008000000000004000000000200000000020000000000800000184000000000004000000000100000000008000000000400001882000000002100000000000000000000008000000000400000021000000000000800000000040000004200000000000200000000010000000000000000000020000000002000000000000000000000000001c2000000000002
  | 6, 6 => 0x6208000000214400000000000200000000000000000000000004104000000014200000000000100000000008000000000000000142000000000002000000508000000000004000000000200000000010000000000800000000040000000002000000000100000000010000000000400000000040000000000002284290000000048400000000000400000000010000003080000000000080000000002000000e100
  | 6, 7 => 0x800000000000000000002000000000100000030800000000000800000000020000000001000008208000000200400000000000200001041000000000000000000184000000000000000000000100000000008000000000400001002000000000000000000000080000000004000000000400000000000000001080000000000000000000000000000000100000050800000000000000000000020000000000
  | 6, 8 => 0x80000000008000000c200000001210000000000008000000000400000000000000080100000000000080000000008000000000200000000010000000000000002144000000000000000000000200000820800000000000000000142000000000001000000908000000000004000000000200000000010000000000000000000040000000002000000000000000400800000041040000000000000000000001
  | 6, 9 => 0x5080000000000040000000002000000000000000000008000000000800002082000000000001000000000080000000004000001c2000000012100000008608000000000004000002420000000000000000000000800002004000000000000000000000100000000010000000000000000000020000080100000004008000000000004000000000000000000000000042880000000000040000100200000000a100
  | 6, 10 => 0x800000000040000000002000000000100000000008000000000400000242000000000002000004288000000000004000018820000000801000000000000800000000000000000000000000000200000620800000041040000000000020000000001000008208000000000000000018820000000000020000005080000000000000000000004000000210000000010800000000000000000000040000000002
  | 6, 11 => 0x8000000000000000000020000000000000000000080000000004000000000000000000000000000000800000000040000000004000000000100000000010000003840000000000040000104100000000000000000000004000000000400000000010000000000800000000080000004200000000a1000000082080000000000080000000002000008010000000000000000000000400000000000000104100
  | 6, 12 => 0x2000000000200000000000000000000400000000000000000000000008208000000048400000000000400000000000000000000800000384000000000004000000000000000000008000000840000000000000000080100000004008000000000004000018820000000000000000000000000000000040000100200000000000200000030800000000000400000000040000006100
  | 6, 13 => 0x100000038400000000420000000000020000000000000000000080000000004000000000200000000008000000000400000000000000000000000008208000000200400000000000400000000020000000001000000384000000000004000000000100000000000000000000400000000020000000001000000000000000000004000001c200000000000100000000000000000000000000000020000000002
  | 6, 14 => 0x100000000004000000000000000000010000005080000000000000000000000000000a100000000000080000000004000000000000000000000000000000800000000040000000002000000000000000000010000000000400000000020000000001000000108000000000004000000000400000000010000040080000000000040000000002000001210000000090800000000000400000000040000000000
  | 6, 15 => 0x80000000004000000000200000000000000000001000000000040000000004000000000200000000010000003840000000000020000000001000000000100000000008000000000200000000020000000000000000000040000004200000000000100000000008000041040000000000020000000001000000000000000000004000000000400000000000000000000800000000000000000004000000e100
  | 6, 16 => 0x40000208200000008010000000000010000020040000000000020000000001000000000080000000004000000000400000000000000000001000003104000000000002000000000000000620800000000000800000000040000000001000000000100000000000000000000000000000010000000000800000084000000000000000000000200000000008000001840000000000000000000000
  | 6, 17 => 0x82080000004104000000024200000000000100000000000000000000400000242000000000001000000000080000000000000000000400000000010000000000800000084000000000002000000000100000000008000003840000000000040000000002000000000000000410400000000c200000000000100000620800000003840000000000000000000001001a8429000000000000400000000040000000001
  | 6, 18 => 0x708000000028400000000000200000000000000000001000000000040000000000000000000100000000000000001840000000042000000000002
  | 7, 0 => 0x800000000000000000002000000000200000000008000000000000000000020000002100000000000080000000000000001420000000000000000000001000000000080000000000000000000100000070800000000000000000000000000000000000000000000000000004000002420000000000010000000001000000000040000000004000000000100000000000000000000400000000000000000002
  | 7, 1 => 0x3080000002004000000000000000000000000000000000000000000400000000040000000001000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000008000000000800000142000000000000000000000000000000000000000000200000000010000000000800000000040000000004000000000000000000010000004840000000000000000000000
  | 7, 2 => 0x1000000000040000000004000000000100000000008000041040000000000000000000002000000000000000000008000000000000000801000000000000000000000000000000004000000000000000000008000000000400000000000000000000000000000000000000004000000000400000000000000042880000000000000000000002000000000200000000010000000000000000000000000000001
  | 7, 3 => 0x800000000000000000004000000000000000000008000003840000000000020000000001000000000100000000000000000000000000000000000000000000000000080000000002000000000000000000008000000000400001882000000000000000000508000000000000000000000000000000010000000000000000000040000000000000000000100000000010000000000800000000040000012100
  | 7, 4 => 0x1000000000080000000000000000000100000000000000003840000000000020000000000000008208000000000000000000000200000021000000000000000000000000000000000000000000000000000000000000000400002082000000080100000000000100000000008000000000400000000010000000000000000000040000000004000000000000000000008000000840000000000000000000001
  | 7, 5 => 0x1000000000040000000000000000000200000070800000000000400000000000000000002000000108000000000008000000000000000121000000000000800000000000000000000000000000100000070800000000000000000000000000000001000000000100000000004000000000000000000020000000000000000000080000000000000000000100000000008000001840000000000020000000000
  | 7, 6 => 0x10000000000800000000040000000000000000000000000000008000000000400000000000000000000800000000000000000000000000a1000000000000000000000000000000004000000000000000000000000000000800000000000000000000000000000100000048400000000000200000021000000040080000000000040000000000000000000200000000008000000000000000000020000000000
  | 7, 7 => 0x800000000080000000002000008010000000000000000000000000000000000000006100000000000100000000008000000000000001041000000000000000000000000000000002000000000100000000010000000000000000000000000000000000000000000000018400000000000200000000020000000000800000000000000000002000010410000000030800000000000400000000040000000002
  | 7, 8 => 0x800000000000000000002000000000000000000008000000000400000000020000000002000008208000000000004000001c200000000a1000000000001000000000000000000000000000000200000000000000000000400000000000000000001000000908000000028400000000420000000000010000000000000000000000000000002000000000000000000000000003840000000242000000000000
  | 7, 9 => 0x1000000000000000000000000000000000000000008000002840000000000040000000001000000000000000000008000020820000000801000000000000000000000080000000004000000610000000000000000000000000000000000000000000000000000000000000004000000000200000000000000000000000000000000000000002000000000200000000000000000000000000000000000002100
  | 7, 10 => 0x100000018400000000000000000000010000000000000000000080000000004000000000200000000008000000000400000000000000080100
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_400 : ∀ i, 400 ≤ i → i < 413 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 400 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 413 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split z5_256 (range_split z5_272 z5_288))) (range_split (range_split z5_304 (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)))))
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
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1539 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1536 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1539 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752)))))) (range_split (range_split (range_split (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848))) (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944)))) (range_split (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))) (range_split (range_split z6_1056 (range_split z6_1072 z6_1088)) (range_split z6_1104 (range_split z6_1120 z6_1136))))) (range_split (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split z6_1200 (range_split z6_1216 z6_1232))) (range_split (range_split z6_1248 (range_split z6_1264 z6_1280)) (range_split z6_1296 (range_split z6_1312 z6_1328)))) (range_split (range_split (range_split z6_1344 (range_split z6_1360 z6_1376)) (range_split z6_1392 (range_split z6_1408 z6_1424))) (range_split (range_split z6_1440 (range_split z6_1456 z6_1472)) (range_split (range_split z6_1488 z6_1504) (range_split z6_1520 z6_1536)))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 736 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 44 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 44 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18442499962248888320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_101403__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_101403__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282061490182270792626032129081344000 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 1, 2, 6, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (340204076883003310037534805535741706240 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18442499962248888320 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_101403__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_101403__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (26 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (26 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_101403__k11_aux
theorem PEqualNP.Outside.V_meta_101403__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061490182270792626032129081344000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061490182270792626032129081344000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_101403__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_101403__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
