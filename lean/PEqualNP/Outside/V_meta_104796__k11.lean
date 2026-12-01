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

namespace PEqualNP.Outside.V_meta_104796__k11_aux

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

end PEqualNP.Outside.V_meta_104796__k11_aux

namespace PEqualNP.Outside.V_meta_104796__k11_aux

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

end PEqualNP.Outside.V_meta_104796__k11_aux

namespace PEqualNP.Outside.V_meta_104796__k11_aux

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

end PEqualNP.Outside.V_meta_104796__k11_aux

namespace PEqualNP.Outside.V_meta_104796__k11_aux.PermInputs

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

end PEqualNP.Outside.V_meta_104796__k11_aux.PermInputs

namespace PEqualNP.Outside.V_meta_104796__k11_aux.TableSearch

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

end PEqualNP.Outside.V_meta_104796__k11_aux.TableSearch

namespace PEqualNP.Outside.V_meta_104796__k11_aux.BaseMask_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffc0c000c0000000ffc0c000c0000000ffc0c000c0000000ffc0c000c0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffc0e000c0000000ffc0e000c0000000ffc0e000c0000000ffc0e000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (38, 46), (38, 54), (40, 56), (42, 46), (42, 58), (44, 46), (44, 60), (48, 56), (50, 54), (50, 58), (52, 54), (52, 60)]
def r1sG : List Nat := [14, 14, 22, 22, 24, 26, 26, 28, 28, 38, 38, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52]
def r2sG : List Nat := [30, 46, 30, 54, 56, 30, 58, 30, 60, 46, 54, 56, 46, 58, 46, 60, 56, 54, 58, 54, 60]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [46291395419704]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6c827880
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28282828282828284444444444444444aaaaaaaa000000015554000155540002a802a802a802a804040404040404040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x346c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318f1e6366ffff007c07f01f3e60060f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35af5ee76effffad7eb7f6bf7eea56af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (37, 45), (38, 46), (38, 54), (39, 47), (39, 55), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 45), (44, 46), (44, 60), (48, 56), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59), (52, 54), (52, 60), (53, 55), (53, 61)]
def r1sG : List Nat := [13, 14, 14, 15, 15, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 44, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53]
def r2sG : List Nat := [45, 30, 46, 31, 47, 30, 54, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 45, 46, 54, 47, 55, 56, 45, 57, 46, 58, 47, 59, 45, 46, 60, 56, 57, 54, 58, 55, 59, 54, 60, 55, 61]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [25353849810462, 58373389039670, 47343879469102, 55156627942712, 48546908089646, 31951002941470, 28682650859806, 56243321124918, 58399059746360, 46291411217720, 31985514199070, 48443425627694, 42979992346166, 47343879534893, 55087640026936, 25353916332062, 29786322581534, 42980462114870, 58373641743670, 45204987584045, 56174601648182, 25353933109278, 42980478892086, 47447362910253, 29786457389086, 56243337902134, 29751963692574, 31985362677022, 31985514196254, 48546874535214, 29751979620382, 47446958684205, 56243051706422, 56242851421750, 45204785471032, 48499025452856, 28648157031710, 48443392073262, 29752097650718, 29751896321566]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 5
  | 4 => 59
  | 5 => 537
  | 6 => 1402
  | 7 => 683
  | 8 => 38
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9ea5f4b076f2194a661dc78a5ae00b314ff65b65
  | 4, 0 => 0xf9225859f074ff46eb4f50c7eaf1019ddf4c3b8ddd7481e7d88170bec90f11b9c8f8f504c62328dcb8813b14b800f886b6a9aa11b1c95053aaabd408a68b8ebca6579edba2d60529a1c565fba08c9dcd9a531576961d4e7a9582b3349371effd9280e76591d6a328884cc63983799243816464f97e9db6347c1fed807a294f9873da3d29700fa51c6d9572b66cd607b86af4a5665fd17e385f39d3ff572d364a559a470f530ddb9951dd04824e393ba04dc6d35341f2970236db0561344c4b4d337e82023100945e3059580e2684c2e223c5c6bd1b34b5d512039e8f100937470eef797906af4ab0006c3bc4
  | 5, 0 => 0x1504d43414a3218e146ad32e145fff21144412d4143947c01404deb8133b2635132e9c8211b9f2c0111b766511024bb210d622960ff27c170fce16a20f5fd15f0eef79790ed9b58c0ecd48730e9bf3390e367a260ddd61200dc85f0f0d4762a50d213aee0ca3b5de0c55496d0c0a4d6b0b9d0cfa0ad843320a8aaae10a3c3f3c09da865d09d5b7da09c47064097748b20918b107090f026208ec82fa086d72f70830d45e081cf0ad080ebe8407be988e07bdc88005b01a680557212c05355b7f04e5c91c04d5329403f13237035f4b77032f900c0316bd3902e354b502d056d102c31dfc020de171020454b301bd51050194d21b00f1ad50007f0e43003233ee
  | 5, 1 => 0x28ae18e028557a0a2843a3fb28298c5f26f6242226d3b89426c4559e26be0c6625f9742425b17e1825881a85252cf8ca24d9524d24d3bdbe24b5f7052499d9ca2425e12b2393bfa6238c7a8d2380f9bc23346ccd2318610122ee548622de8c0c227aa822223ed18e21de943221abaae0213a39ef21218f1e21183c782081999f20375aa0202215df20180e5e200e17521ff4d38f1fca5e1f1e37ff441dd65f851dc145001bb6648f1ba981621b6eb7cc1b1136bb1a8efaff19c96af019b0a8a719a63759197c08e818cb2c6c18bfb0671896322317f2337217995abc17900ecf172946991685798516639de6161a2ae215cbbd5715b78d3115598c0315373210
  | 5, 2 => 0x3cf59fa73c2f90f93c2ab67e3c2920a53be71de73b6430643acdacfa3a749c373a229ac73a0a00b839c505a438e9a7f138d3973d38a27f5a388432a638602c0537c77a0c37978b5837866b73377d550c377c4b0137732ed93718a4e736896ed2364a1b79360cb3d135a25522355d1cd434c043b834b57b49347411ee33e842cc33dc39dc337e820232dec133329abcad323918a931c691ed31c2585f310916cf305cf460305553f9304e3fe92ff049592fbd29062f243ef62f0894b82e4e7fc62d1d4c772c5fa6fe2c57543c2bc35cc52bc03f822bae6f1a2b80ce712b7ee5f42b4a0d592b2676e22b0da4942a45c3a92a09a9b629475f4028c6266328b3cd66
  | 5, 3 => 0x54a56f3654404f98541f6f6353b7ebcd539454e6536010bd532762f05319ba1c531087ab52b4d72e523d6af75237a80f51f2f51151d3e861516db755515210cf51360f9c51000d52506f3dfa4fd0e15c4fc88e324fadc8374f6d964b4e4db8a04de3b8224d9309cb4d4a68e94d25b1a44d0bc2944c594d3c4bfc89ec4ba9d3944ba12c154b80002a4b44d3064b1ca8ff4acdb1d04a7a439e4a79be8c49007baa48d6684f4896c7634773e7624700504146ddf64c4620119a461ea2ee45ddcb67457a8313456ac2e944097cfa43f45af4434580c742dafab6421390fd41cadae040d6b7d63f60669f3f35600f3f069f373ed9f53f3e08ee0d3d3683273d0ce76a
  | 5, 4 => 0x6c0a0ca96b64c5a46b006ef06afc36306a2e8ddb6a0153b2693bef4d692b0b17683087e9681d6c976608f82965efa627657caf7064d615a264d39cab645b2afa6456e10663f101d663c2833462ee39d3620fd13e61eefc2f61be943b61affe3361207d1c5ffb21d75fb2627c5fa8f0715f9dcd7b5f821a665f51f3ea5ee1c97e5e8fa8d75e6652fa5e32552b5d994d135d7966b85d5d92c65d4978c85d1957a05c9ed3625c2f05765c1803525b94fd975a84dd5b5a33a97c59df37c559c564ae58d065b95854cdfe582df7615780f02c577df6a5577236fa571d0c4256bc5a84569d49ad5697595556736bef560bfb0f560a9ef555fcb37b55522be45540781c
  | 5, 5 => 0x8c93a2308c216cb58b2253828ab44a908a9255548a8e03bc8a16e70d8a06466989e8029e8981eb7c891db6a588a4c6bd889c76ee8781856c871d2eb886625816863e911c863594b485b9c8b8853528a383fd177e834e0426820efdfa813b0f8b80d4aaa88052bc107f6ebbb37eb2961d7d3fbc977d20786a7d073ca57ce8a4fc7cac07e37b604c537a8707727a294f987a068e4d79bec6d5788d66d6783ce01377bd3fc177b69b8a7663ff7c74d912b8746ea83a7395b1077381dd4c733ab61a73235df572f1d60a729e36cd728d460071ce48a17177b8e6714d45e770a32cf86fe34f5c6f182f276f11a9896ee6f3eb6da2c3fd6ccd2b966c6800566c4bbafa
  | 5, 6 => 0xb434601db377f92cb21b5f46b1d390e7b1ac1c95b0f56de8b023f8bcb0017696afcc4345afb2c6ceaf4200cbaeb3b4d0ad6be8bdacac9d23ab80e338a9fdb398a7d1d6bba76951a5a6fe57eda652b36ba64e7f44a5dfe605a5a338c0a5402875a53a766da4d414e8a4c5b281a4bcae46a4726073a4300219a41ef1d9a2ff1743a21dbfbda0dc10919f7ac0ad9f0fc1089e4f3eb39c4c484a9be5cc779ac9f35e9a5dece399bd0b2a97318d62972473df968ec037968316db964a6b7c95dcaa029558991a9420fe5d93e247e393c3187493991b499365708e92089c5491c655dd919f1302915b2dac9154c0b98fb2f7bc8f9531948f7240748db638828d0f4c2b
  | 5, 7 => 0xe39af613e3121f5be2f715e0e2b6f5b6e1aef03be06cef56dff7dff7df2d496ddedd4cefdd398dcddc33be76dc0366b0dba1dff3da4a346ad961f15ed8c9c793d8a19c4cd7c182b5d5528c67d5448934d528c34ed4feb3ccd313061ad2fb69c3d238782cd138d152d0156599cf0f672ace087972cdf06e1dcdb5318bcc3ba632cb68bbe5cb2b6644ca658e24c8e4c4bdc8373744c81e4fa5c809d1f9c6fd89a6c699a5bcc6198949c5592e5ac4f4d7a6c356d579c2f2f18fc2368b15c210d01fbfe6a6e8beac5396bda97202bbb91671bbb6bc09bad0ff94ba7c8fe4ba4e4466ba346190ba319601b9a9a6e5b85eb060b8495ae6b6f7a966b4c8fe66b45120b9
  | 5, 8 => 0xfdb5c6cbfd498d5efafbee4ff9d6fa3af946ca00f9035002f88a6386f787adfcf584c363f53c5051f4a50fbff401b64bf3c5ff1af28c0a83f24c31cef14fa21aed64ddc9ec385d94eb7ee27eeadcb9c2e9588c26e85dc722e6102debe540fa93e4e95b1b
  | 6, 0 => 0x756736a0740f978073fa10a071ebcc6070b6e270700674a06d9735906b6b95906a21a960662aadd065b03040644bf33063f5ebf063edf00063e36ac0629e3f6061ec7a905fe04c005f572fc05f0b8a105cd84f705c54fb805a6f4c105a617bc0599dcb40573298d0567fa5104ee497a04d5329404cce9630464bb470447531e043b1bdf0434951c0425263303fe10b503f8974c03e84179039208d6035dc8b3031706ff0306fda902d338cd02753127023e5948020d18e40207ae4701f03780019467fd01925d2d01770a730176ad7b01766d81015be8b600ea61a600deecc100a31e230091daa4006538810056d6c50046fbbf0045c7620012918d0010041b
  | 6, 1 => 0xe26c0ce0e23e4650e11ba3c0dc4a8b00db0d3410da2053a0d8687440d7be6840d344b5d0d15547d0d100c3f0ce919930cdbf8f60cd408630cce62560ca4f57c0c908a7a0c76b2fc0c74b7400c5be1980c3154750c1d4efc0bddb75a0b8dbacc0b7da8eb0b673d880b5c9e590b1419d90b0f9f020ae66c630abd54ce0aafd5740a9746080a8238c00a5b29360a5a9dcf0a4174050a3edfed0a32a2b60a0aa76c09ee73c409edd58509c47064097f4255090dad03090ca4c608ee83a708eb11d108e5298e08c0717608a115d8088b9c37086456d6085f2513084d7e8008461754083a62ce08302b81082a043d0816162107fe25ca07d033f8078288e8077e2f71
  | 6, 2 => 0x173fcca61702112816f8a2b716b2e32c169e0f061681cb89167b58e816655247165410291653ab1f1653145c161fa3391606bed515ff4f9d15ead3ea15e9c523155987f91504d43414f393021487069a146dd67814409076142861a1140296db13b13c8e13812d7f1317657213115dd912e6d71512d1616712bf73eb12b7be2112a2c411129f0a4a1295c328126312631240154c11cb6ff61149d8ca113550d411154bd010ee966510d6229610b459a0108dfb00104494741034e08f103477ae1017b4b80ff27c170ff03ee00fc8eb900fb57c4d0f856abc0f7412130f5fd15f0f491b790f47b66e0f39231c0f323d150f310df40ef362600ea563de0e2fa48c
  | 6, 3 => 0x1f04e6621eef54901ea7e76f1e96ee281e8136e51e6c83fa1e44f6091e135a8d1dfc4fb01da40df11d8297701d815c911d7550671d65b5511d659c921d3ed48e1d36d8aa1d1ee7011d1577801d0e08481cca10ce1cb356241ca505a11c9cc1e11c512d171bede05a1bdc203c1bcba7ce1bb968751b59c8011b558ba11b541d031b4f49211b1e7a201af254461ae554351acafc521a81704b1a4399e01a3d0b5f1a2ff4b41a20168419f58fc019cef48a19af0e96199511181987414b1982af9c195f86c51928061a1916943218d450f9188acc7a18856cbc185ae160183d5a6b182bf68317c0a24a17b900e11788ef501783d36c1780280517744cf81746a36f
  | 6, 4 => 0x27d9aabd27bf8f03279ce75e2792899b2791efa1270687082703085a26aab89b268ef2fd265c4964265652fe261efc1c2608ac4425eb7b9e25db464a2591c76d2577626024e7ddb02494ac00246ee1062466512d245489232436788624333272241a1c8a23f30f8223ca24ee23c6143323c595ed23a8da942393bfa6235fe5c22318ae5622e6249122e4e374228dce742279c5812225bd2e21f40ce021e938f621dc168d21d6d258217ea905215a0dca214a2d0221155e4a210f2d4c210d82f72109b4d620e529ec20d54d3220ca8e6920c3fe2c20a75a512090380e208e510e20179d6d20171dae1fe205301fcdf51b1faca7e11f703bb91f3f8e3a1f11a54f
  | 6, 5 => 0x30b17a1b3065cdc1305bb512303430693022c3092ff3c2772fcb4fee2fa456962fa06bf22f89bd162f7ad33a2f5852db2edf2e362eb2f45a2e66f2e72e40de452e3e0f752e3448982e00528b2da362162d7eac952d776fb92d4129642ce9fef52ccee7532cce2c512c6e01d62c39cd0e2c3375952c32132d2c25485b2bee3d5e2bb186fd2baf016a2b917ff32b7d99b12b4ac7fd2b18d9992aef28452ae868082ae33e892ad82ba32acd86a02abba3112aa184d62a9101a72a4d8afd2a4887a32a4073ab2a21adcb2a1cd32229c4b9f8299b0d96298caa2529676491294cfc6729450b27291223ad28d2366c2868c675285367de2842b1972842aab2280b706c
  | 6, 6 => 0x3a1913043a06291539feb9dd39d4ef2839a6d15b39a255f539a09c39395f96ae394fcac6394c3f4b39149514390e7ca23903212e38ef18633859bf82383ffab6382a997d37ee6b11379ef89d373f3ec3372107ca371fff313710c81936f0090f36e6415536d1397b36948cac3682f7d3366e59d6366617b53663445d364ca6883600ca7c35e95c4c35c5e4f835ab712835389f973506da8334fe1ea634fa509a34bd92e33471866a3465e45b3459aef934173658340feda733e1110033df37bd33dc39dc33c91f57338dc01b333c765833216aff32c3ca6c32b5811832a284ca329818b03231cd2031ffc3f731f89ca7317c00153173559f310d147d3105ef04
  | 6, 7 => 0x44097cfa43bdc42543b78a88439cf8a6439c61584383eba243713c35434798fc433fa33f4309704442ed00d242a7b765421efd33421c8ccd41ed8b2441dc336a4197cdb1419260b7417ae7e741777e7341623a324155dacd40fb2d0a40ea21b540dbef8c40d6b7d640d19f5740726122405097573fed3e263fa021c53f8979b43f658dc73f313b653f11611b3ed9fec53ecda3643e471fb43e3da57a3e12c7723dbb14da3da2639c3d360dec3d3209773cc603293cc5e1b93cc1d84a3cbe633f3c3366fc3bcc4b8e3b7ce9693b6430643b1ea6523aefc9ab3aece2273ae2a9193ad7d8023aa1aa6a3a98e90c3a8d85f33a4ffc3c3a4b0b373a3b06ec3a29dd12
  | 6, 8 => 0x4e4a17d14e1ebec24e08e71d4ded216a4d8440ef4d595cf34d4c66a74d0678c84cea2c554ce04b544ccd68b54c939e3f4c68bc5b4c51f1b64c4ad1124c450d694c161df94bfbcd8a4bb9438c4b6919fd4b3060ba4b1bed884ae5e9754ad4adef4a5305234a4de9fd49dab08a49134c5c48bfad1f4843f112483defab482f817748275b6248191cf347e4541a479a797b4780bd45476d8aaf47610a6f4710061746f8474e46de68bf465d31f04654405f464aa4484619389b45f7656045f3a2c045d63c9845c4616d45701e224559780a4555d85f4541146644e3171544d77e7344aa8ae14495af1f448e9c83448677754479c384446a3e02445fbd724421a80f
  | 6, 9 => 0x5a7bc2d35a2cc3f45a1bbdf859c54f38594ecaa759452015592a4abf58dbfe4c58c2049758bcfd23589e80dc589b9a1a5896ffd458814a3c584258bc583c4213580f57e757df6a9757c889975780f02c57498f2856e5f14b56d50a2755ff2e3755e38a7e55dbdb8a55cefd0e55b5367755819afd557784d654aaacd3547ca7b2541f25c853f3a4c253de67c353ddd8b053d6f88b53caba2e53b9ba09538a35da5302a98252d0bbaa527dd9af52635165520d5c2451e678cd51af8c1e51a7fdc3518f293a518ce16f5168226450e906c750c4936c506d52fe5051ca7b4fb8e3cd4f5a6fd74eefe9d04ed4d1d34ed4afe64ecd1a174ec38c944e78d8a94e59025a
  | 6, 10 => 0x64be28236480d82f64519a75644dff7964155754640ebfb863eb98e063e8e7d063dad59c63c2833463b2ef38633d0b98632aacbf62ef45bf62d8cb5d62d66d5562d28e7962b51302628b0288628562b1627f4e3a627b547b6251bbfe624689f4622c5a9961e3211861d2dd3a61b265a1618d75056175c9e860be840f60b20f5b608292336010ab1d5fb2627c5fafeba65f8a69be5f71edf25f31b6b85f16df6a5e8fa8d75e8300af5e57739e5e2d95755e1189e65e0a16995dc250ec5d9bc4b85d7c96365d1b453d5cea777a5c9ba2565c70547a5c4e2ac45c32b0175c1cf0485bebd32c5b59c6745b4d1cbb5b45a6f85b13189c5ad097475ac80da45a85e437
  | 6, 11 => 0x6e9fd2286e89a2ed6e85e98a6e7d846d6e6a04f06e52937b6e4ea9736df1755a6dd0a39d6dcb66586db1f2b26dab05176da2f8dc6d7bb37a6d6919666d5d4dc16d409c5b6d11c6576ccd2b966ca994d16ca96ae46c5e9d666b8194326b7d7ea96b5c6a0b6b4274146b0f70576b0d7f656addd2ff6acd02376aca05646ac84e426a9ddd186a74f2846a5a9aa16a4a0e886a36bc496a19a84469fdfe6a6933682c68d576ef68b8430168a9f521689eda766863ff5c684b836e6821124f6785dc5d67848dec678355e2676ecbc2676e45ab6724a555670fc65467050afc66de3e6966a04080668a9f2c6663d99d665cb1ba6539ae466524854464ef0a7e64d615a2
  | 6, 12 => 0x79044e3e78e9395678c6f98a78c0425f78b9448078888f66786e83b178684e62782d97a7780f765b77a831ff779a8f9a76eb3c5676e6da9276b7804a760b20f275985b98758c4baf754b623c75346f6c752f1d1a74fcc20174cf0ef974391d8f739d8de67398bb7d7394cc8b7371d17573170464730ae2ca72d43c13727947f7725c549372472a7e71faf6d871e7969571c71b6c71bccea571b8b9ee71af272d71ac95c371a0c8457192f5f77183ab2f717813b3715349d8712673ca7116393b706fc19e7056d65b70539c7b703bd37270259ab46ff442ca6ff14a9a6fd76ce56fcecbca6fb0589f6f59c3c66f3666af6f11f65b6f0cb6a46ef5db166ed9c95b
  | 6, 13 => 0x8577d88585753428854780948519a7da84fccbd1849fcae68498e7e784689b4d84554478844d313284224d3684075be3839c2c8e8341e6cc82cc14a7828233cf8277192481e70e0d815b94908129060280f5fc9980f382ad80d4aaa880c3e09a80a2987a8052bc108041186a8038e4a07fed9d407fe89ad67f9e142e7f7faf457f6ebbb37f3bfced7f2faef77f189ac07e8081947e6b005c7e43cc007ddbb6297d76b7087d73adbe7d3ab3ae7d19276c7cac07e37c01d0737bdf88aa7b901b097b18247c7b01ab087ae0c2057ad078527a98c0657a2be2bb7a1a3cad79eb1b2979e743ee79db45ca79bc3e8279a3e8de798360047976ef16796b0d3e7913e19c
  | 6, 14 => 0x919d96c1918e0a459180cfe5916748739129b3919121ff0690fb286990e4cda790857e20906b263d903926a6902d5b0c8fdbcb6e8fbe19f28f9531948f648a5d8f5a36088f4be6f88f1475508ef9c1008ea119658e9d47588e9053338e8e3ec98e2e2ab58e1f5cec8e19b6d98dd2791f8dbd9ec88d48f9728d2051f08ce6acb38ccae75c8cac7ac18c848aed8c1b82d38c0b847c8b6e36028b6da3778b5be9dd8b34a47b8ac1d5438ab2318f8a6a76568a26d99689bb2ed689a3748f88d6051288bd9263884f57a2883d2e4d87d2994587997d83879312fb87928963875b40d687347efa871ae9a886eeafff86acf24a868e67f0864973c885bc2eb18581ade9
  | 6, 15 => 0xa13cc7e8a0c6eeada09b1b3ea074b5caa073a566a065672c9fe39e249fa8567c9f9fff0e9f67cab99f4d72d69f439daf9ed629319da346aa9d533dd29caa00249ca21a769c9854c09c4db9bc9c18e74f9c029e899be6e58a9b9526e99b94a72a9b0e14a59aa8ebcf9a8bc5439990e4099989660c99428cac99234a2d98e0281f98ba4aaf98914663987d08ab979436cb9754bbb69728d8af96ccd29d96ad34f7968ec0379684094796642817962ac3ce960b40dc95bdb7e2958ffed7956c046a9558991a9522500394afff55948c81099485ee7f9419aea493f1ac0093b38478934f2dc492f5b0a692c42ceb92bbc7dd92890d2d91e648fb91d7069f91d00169
  | 6, 16 => 0xaa9955a5aa9730b5aa939139aa7ce676aa5dbcceaa57abf3aa158286a9bb98f1a9a47e1ea940276aa91c78f8a8fc3611a8dca043a8cc5a0fa89c4f66a89a1b07a87daad0a8758606a868e3a2a85cec60a84c9b72a838429ba826a19ea8255610a8251c4ca7c38a13a7741fd7a747bb54a6bbd83da6768364a655fa48a65095b0a64dd2f5a60b524da5cc4276a5cc0d88a58689f9a54674b0a540426fa51eb3baa4d93d1aa4c34adaa431f6aca4292f40a401a9e1a3c7f93da380afdda37f1985a31a70daa317abf2a306ec2da2d4afa7a2c01375a298a4bda2981476a292d4c7a279624ba25a84c3a214b22aa1fe1fc7a1e82bd5a1bd63e5a172db3aa155bfe1
  | 6, 17 => 0xbc90b0a3bbf07120bb6563aabafd75fcbae5b377ba839583ba631ba3ba62f125ba3fb5e4ba39020eba084093b9c4a930b9720104b960c546b95247afb8b8e8a6b892642bb88558bfb87e0ee6b8679c3bb83becbbb7beecdcb7a3f4dcb77fc725b763de43b749d50ab530b720b4fd6111b49c42f0b45120b9b4081b57b3bd8432b354387ab34d8d02b334208fb23f27e3b1a7c4f6b16c7579b1627b89b13c9edfb0fc2df8b0f417edb0d645dbb0ccbdfeb0b62913b0af902bb09b9061b03b1c5fb033fd81b00b423fafd73875af9ccda0af46fb46af1ad1fbaeb1faadade6684cad81abe0ad51179fad44c3afad2c0b55acb66c0bac614bdbab90b049ab6b67d5
  | 6, 18 => 0xc85246a6c8357b33c7d9c888c794af50c77b2eadc75d6f1fc75463afc7230208c6fd89a6c69f0e1cc69ee3fec5f6023ac5e2041ac5c733adc5909417c58686dfc46d4402c464d16cc463bb14c45e967bc416c343c406c3f6c3ef848ac396a66fc393d79fc3654eabc34137aac3248b03c2eec356c2e7811ac2d474bfc23ae89fc2252c64c1fd94bec1e189cfc19dc1f5c152b6cdc1438dfbc10ffeb4c0d37634c0d361dbc0c020cbc0aefa8cc060a091c04eb674bfbeaf32bfb71b14bfa6987cbfa11cd6bf7654e6bf1a8222befa5640beea596dbeb21e97be9b8988be86f9c0be370aecbe1f0e6abe1587d9bdc48feabd498eb2bd15572dbcf80b4bbcecec10
  | 6, 19 => 0xdbc07111db010e31daf02c62daaf4034d9bc2e31d9a8cf76d96efa81d96a2915d9302160d90b1697d8fccb51d897976bd847fa4bd8078597d753a2bad7485094d71c6fbbd6eadf25d6c7c915d68c6879d59af1ded5773a0dd473ac8ad43a869fd3ca8f6fd2b65212d2a1fdc9d25d976dd246d304d23889ebd214e2d1d19acd7ed10a0e7fd065fc6cd05378d5cfbb241ccf6ae6fbcf4432efcf0ecb8ece889795ce5d270ece060e6ccdb5318bcda3dbeacd95c2e0cd15e7faccb5de94cc7d1510cc669043cc18db51cbfd5241cb7048adcb34df45cb1fb958cac9b635ca6697cbca285eb4ca21f1c1c9ea2d62c949a14ac8bad58ec8afae3fc89d7b8fc88028c4
  | 6, 20 => 0xec41d777ec3582c3ec1b9b1eebed4b1aebd12c0feb9e1ad9eb5cccebeb54f661eb24c538eb087d1aeaa37ad9ea76f9e3e9c095dde92b2b22e9208258e85192bee83c81fbe8008d77e7184a66e6389cfde6368eece60feb89e5ee6b45e5c25c52e59a4bdce588a7ffe579ce2be542f83be44e20b4e44e1440e4261375e3be1972e39af613e2fd77ace253cb3ae23ff47fe23f74c0e117836fe0b6be53e0b0c46fe03bb19fdfec5b18dfd7cdb5dfcb88f5dfbd870fdf56b2f6df3b04c9df3078b4df03824fde6c73e5de3d101addcb42eddd9663e9dd77a033dd71a4dadd580b4fdcf9d80cdce5742fdcd5583cdc97cb96dc91ce6bdc67067bdc5c1b9fdc33be76
  | 6, 21 => 0xffcabaaeff7df0b5ff66d6c4ff63888bff551747ff2ee50efee6ba51fea365bffe9be3d6fdf4a2a0fdaefc54fd90beb6fd76da79fd6e64c1fd3dbe56fcfb6ac1fcda5616fcd91e0cfc672583fc47648bfc02cecffa6851c8fa4df9e5f946ca00f7751f32f7086efef7032598f6b5bc52f65e2a99f63f4529f5e2db17f58f3d35f55cb6a8f53c5051f4864779f36d449cf353e2dff308600ef2d509fff2ab5983f1dfc445f1a8011cf12be168f120e095f0ffaaaef0666687f038ea50eff7e240efa703a7ef8cabc4ef6847e7ef1b1762eeb6c0aeee1eed6dee12c54ded652011ecfd23f0ec452a34
  | 7, 0 => 0x10d62296108cbea21038dfc10fb8102d0f88aeee0f52f7e70f310df40ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c56f7340bacb27f0b8bbf6b0ae68dfb0ae213d90a6e47250a5f088e0a5133e10a4a180909d73f8709d69a71093db680082a043d0801277907852a5a07540f0806d9735906d33f7406c8af8106a906ea063f5ebf0626d89105a02dba059994e1058c8cb80564122f052b8f9904e60c590499b2c1046cf47e0451cc9a043b1bdf0402104d0396e73d03490f6b0346c6ec0306fda902fbbdeb02ded44202c7e1c602b75e6a01dd076b01c0cf2f0122554d00f26ece00e84b5e0065388100339b29002f4827
  | 7, 1 => 0x225227cd21f40ce021da3c20212e1271212bd53220c3fe2c200848ee1eb9c8591eb180c41e75c6c31e135a8d1e08fcca1dbf2e791d1de2b21d0c61251c8b4a7a1c59361b1c4478291c02e4e51b9b06e31b96e8611ae554351acafc521ab4d5741a28899f19e4b47719c3701b19b15e681983ef5b19728323196939d218bc18ae18b98c20186b8f5c17c2485d17a485a01780280516ed244d169ad4dc169873f5168319a41681b180167ebc1d161ad833161a6e1f1605923f15f35848159b56a615303b881512820214c25be7147be17a147387c81444561114352eb4141f8fdd140ddc3213b478a2131d3b541295c32812895f39122bc8a911f546a611c9fc59
  | 7, 2 => 0x35895b04358261573578c84e352ef43834bd92e33471866a33ac4949333c765832ba0bc3323532a731dfadd331c32ec331b30d7c315f0dca313507a630c2219f30b17a1b30a94148301873802ff00c9c2ee5f83b2e97aff22db401b12d6782ad2cfda1512cf45da32ceb381e2ce9fef52cc710002c9d909e2c6e01d62c5672462bb186fd2ba13a5c2ad82ba32ad2a9b42aa9504829a772d92955dcb1292e66d9290f7cbd28a5bcb4280d857f27ded55727c93ad126f8d6fa26b60929267c8539265c550425db464a2563fe1924f1d90e24c4815c2472ac89244dff91242a74e0241a19e7240e55d523f30f8223ca24ee23bebf212358f6eb22e094e222d42c94
  | 7, 3 => 0x48bfad1f48be36e948bd6fe8487c560147c0936847a51ae0479295b9477294e6470ecdb246f3f1d646f3721746e757da46d957714691d9b8467f515d4633febd45d1eda1452de03144efaef644aae8624488eff64433319842a809fe422b9d8a419260b74125de8a40fd5c89400015073fd89f2f3f1911403f11611b3ef2c9303eca17bc3e51fe3b3e22f7d83da2639c3d7b1e3a3d084ce73cf2573b3ca8ff913ca49d893c847ce43c2af9bb3c0c48d03bcc4b8e3b9517d93b8c25f93aefec363a9cdd1a3a43de833a2919be3a19130439dbea503922a460391c69b53913ae5c38d4e1af3889bf72386dc675376a4f69375c328c35db239335c89bc9358f846f
  | 7, 4 => 0x6013f4555eec2d245e4f53365e4e7aea5db7a25f5d017f515bcd8fcd5b92ecf35b7844285b69e4945ac80da45a910ab55a24f22f5a0f56b159bf3e1359ba9996595bb8d458bcfd23583d6cc1574ecf1556cdce4e564fc878563d6c9d563a3637560409b255fdc57d55e7a0d6559741d6555e780a54f6116554bb1162542b0a20537f76e65310cae852b23514526f455b52652dd55252bd0d51e678cd51529dc4511c8af050d632f7509f8ca3509cfade5062e44250429db54f1c75a54e793bc74def43ed4ddb20e94d2885244cfebf194cd3f7294c9baf514c8d80f44c1021324b8b4c2a4b550f714b36c4a04b0d465449dab08a4969bbff49134c5c48e4e5c0
  | 7, 5 => 0x76abcfae764d3db575a33707751d0c7d748bed8273ba132f739f2b397319db9a7278be2071e7969571e3fb2171cfa26f71bccea571631f67711403f86f7c68896f36b6b86f1f7e7a6f0e63416f0d25076ef5db166ef5715c6ef35e706ecdfb846e85e98a6e52937b6d7b8cdc6d5d4dc16d08e2276ca96ae46c322cc86bee9c076bbf6b7e6ad542766a7438dc69da458569904ec96986998d690b0d396874221a686021f6679e3ab8673423ef6722ad006640f86d660e5a6c659019af655e0be164bb1a68644d15206438425e6430b85d63ff7f4763d8096f63b2ef3862df652162a89ff76271ccbe61d2dd3a61b0ce8d618d750561279f2a60546a1f603fd012
  | 7, 6 => 0x902d5b0c8ff96af68fbe19f28f8b65ae8f0950aa8ed4acb68e82677f8dbd9ec88d8425078d48f9728d44af8b8cac4f718c97eb368c1ee6088c0b847c8b9a7c8c8b3625d88ac1d32889bfb9c888c8f860878389bf875b40d68726336285cf5b43859d96c68547b550853493fa851f22be84fccbd184d2c17584689b4d842625b584135e9583b31a7d83a643c383490ab0824ebd768128f3f38077f719806485288052bc10804dee4d7e31995e7dd7bdf57dc3c7c37db3707d7db0481d7c3a52057b901b097b7c8fb07b592f407ad078527a98c0657a5ac63379a3e8de795af5387913e19c78e4f5a278ba6f2e78684e6277cbd18277bcf310773a3b4c76d9ecb1
  | 7, 7 => 0xa6bea662a68bd339a6304a8da60dcd63a5ef1c78a5cfa42ba59a5c9ea4234630a3bebdf8a31a70daa26835d3a0e18795a065672ca039bc459fd23c049fab6f719f439daf9eadcef39e60f45a9deb9d439dd97e959da346aa9cee05e09c26fc249c0a3ca09bea8a5f9bca85189b9526e99b94a72a9b5cbbda9b4c7f429b0132a19a7f96a99a79e24f9a31aaa699ca9ecb9990e4099982f7c7993e76f19914f27f9839f57d9825ead297e41072975031b796ccd29d967edfc8966e67f0955b050b95546bd094ffe11f94ea215094dbd1b49492ddb2947f4d45938a4681935864a69353153f92c42ceb92a935379244de839242763791ffdd07919d2cb590943691
  | 7, 8 => 0xc2d474bfc2c42a54c18ac36bc11b76cfc0d361dbc0b770c8c09467eac060a091c02871dec026c9e4bffa0036bff74d00bfb0bb14bf8bfaeebf1a8222bebd2cbbbd90d5bfbd15572dbb5f66ffba8fd8e1ba47a138ba2b822dba11faf3b9c4a930b91fed18b8db3bf4b83becbbb7f96484b7aa7e56b749d50ab6270e0bb5e0fc76b5c668b8b492f31bb40748eeb3bd8432b2a876d2b2383e46b19e29acb14a7c74b0b62913b03b1c5fb0316723afd73875af99e6ccaf359018af0a244eae08364cadf473f8adacd301ad7136f2ac584a90ab2fae5aaa6b1466a9bb98f1a99d0106a9536d8da8ff6b76a8fc3611a8aceb64a888922ba837e8f9a7de7870a77db8c7
  | 7, 9 => 0xe7baf5ffe72b167be4386609e407de2ee3412cc1e2e2b38ee1f09bdde1edd638e03bb19fdf890945df3078b4df1b03fdde8d3599ddb2f137dd44ebefdd3b2710dcf66048db27b5cbdae1e332daaf4034da5e734ed8d84504d8b0cf2cd848c9e2d8387e39d7ca020fd71460e3d6a4388cd6363344d43a869fd423db70d2c7c583d24ac501d0e21cd5cff609b7cf5bf13fcf548207cedaf033ce16f6e3cdef810bcd95c2e0cd52d7cdcc669043ca94fea2ca5b3b4dca32ce43ca323fe6c9d81675c9b1feafc972257ac90dcec6c87c4895c74aa3c2c708d5a6c68acfd0c66c1ee5c63fb68ec629c73fc5a6a101c437aadcc3d12e09c396a66fc3827a75c3753fb4
  | 7, 10 => 0xffcabaaeff0a3806fee14d72fdffbd4bfdf4a2a0fd76da79fcd91e0cfc8f5eb8fc327fb3fbd97b37fbadfa39fba0a51cfab21684faa3a2ccfa4e329afa359d84f9554771f92dd199f8ec2452f7278333f7096ae6f601b9b0f43c55a5f3caa704f303e5cdf2c3d571f05ab396f029071eef1b1762eee8ad45ee12c54ded71f1d3ed6973f8ed652011ed1e51c1ec663512ebed4b1aeb54f661eb406b8fea5d0618ea483678e9208258e8a202a5
  | 8, 0 => 0xf9554771f92dd199ee12c54ddf3078b4d43a869fc708d5a6c68acfd0c43bc065c02871deba47a138b91fed18b749d50ab40748eeb03b1c5fa4234630a0e187959990e4099437159c8ff96af68f8b65ae77cbd1827319db9a69904ec962a89ff75d017f514e31041e49134c5c46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce7358f846f242a74e0196926bf17a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0c0e0c000000000e000e000c000c000ffff0000ffff0000e0c0e0c0c000c000ffff000000000000ff00ff0000000000ff000000ff000000e0c0e0c0c0c0c0c0
  | 0, 1 => 0xffff0000ffffffffee0000000000f0f0f0f0f0f0f0f0ccccccccccccccccffff0000ff000000ffffe0e000000000ff00ff00ff00ff00c0c00000c0c00000
  | 0, 2 => 0xcccc0000cccc0000ff00ff00cc00cc00e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0ffffffff00000000c0c0e0e0c0c0e0e000ff00ff00ff00ff
  | 0, 3 => 0xffffff0000000000e0e0e0e0e0e0e0e0e0e0e0e000000000e000e000e000e000e0e0e000e0e0e000ff00ee00cc00cc00cccccccc00000000ff00ec00ff00ec00
  | 0, 4 => 0xf0f0e0e0f0f00000f0c0e0c0c0c0c0c0ffff2020ffff20203f3f3f3f3f3f3f3fffccffcc00000000ee00ee00cc00cc00c0c0c0c0c0c00000a0a0a0a0a0a00000
  | 0, 5 => 0xffcc0000cccc0000f0f0f0f0f000f000eecceeccccccccccff00ff00c000c000c0c0c0c000000000c0c0c0c0c000c000a0a0a0a0a000a000dfdf0000dfdf0000
  | 0, 6 => 0xffffffffffffe0e0ffffe0e03f3f1f1f3f3f1f1fe0e0e0e0c0c0c0c0cccccccccc00cc00fffff00000000000aaaaaaaaaaaaaaaaffcc0000ffcc0000
  | 0, 7 => 0xf0f00000f0f00000ff00ff00e000e000c0c0e0c0c0c0e0c0eeeeeeee00000000ffffffffff00ff00ffe00000ffe00000e0e00000e0e000001f1f1f1f1f1f1f1f
  | 0, 8 => 0xfff0fff000000000f000f000f000f000eeeeeeeecccccccce0e0e0e0e000e000cc00cc00cc00cc001f3f1f3f3f3f3f3feecceecccc00cc00e0e0e0e0e0a0e0a0
  | 0, 9 => 0xfffff0f000000000ff00f000ff00f000cccccc00cccccc00ff00aa00ff00aa00aaaaaa0000000000ffffeeeecccccccce0e0e0e0e0e0a0a0cccccccccccc0000
  | 0, 10 => 0xaa00aa00aa00aa00ececececececececff00ff00ff000000ffc0ffc000000000c000c000c000c000ffffaaaaffffaaaa0f0f0f0ff0f0f0f0aaaaaaaa00000000
  | 0, 11 => 0xfcfca8a8fcfca8a8eeeeeeeeeeee0000cccccc88cccccc88f0f0f0f0c0c00000cccceeeecccceeeeeeeeeeeeeeeeeeeeffff0000f0f00000f0f0f0f000000000
  | 0, 12 => 0xffa0a0a0ffa0a0a0a0a0a0a0ffffffffffff0000c0c00000ffffeeee0000000000ffffff00ffffffccccccccc0c0c0c000ff0fff00ff0fffececececa0a0a0a0
  | 0, 13 => 0xf0f0f0a0f0f0f0a0aa88aa8800000000ff00ff00f000f000cccc3333cccc3333c3c3c3c3c3c3c3c3ececa0a0ececa0a0ffffaaaa00000000aaaaa8a8aaaaa8a8
  | 0, 14 => 0x3333333333333333f0f0a0a0f0f0a0a0f0f0f000f0f0f00000000f0fffffffffaa00aa0000000000c0c0c000c0c0c000ff00ff00cc000000ffff0000cccc0000
  | 0, 15 => 0xf0f0f0fffffffffffff0000cc000000a0a0a000a0a0a0003030303030303030cc88cc88cc88cc88c8c8c8c8c8c8c8c8ffffeaea00000000f0f0e0e0f0f0e0e0
  | 1, 0 => 0x3333ffff3333ffffc0c0f0f0c0c0f0f0a000a000a000a000f0f0a0a0f0f00000ccccffffccccffff5555555555555555a8a8a8a8a8a8a8a85f5f5f5f5f5f5f5f
  | 1, 1 => 0xaaa0aaa000000000f0f0f0f0c000c000ffffccccffffccccffcceecccccccccca0a0a0a000000000ff0000ffff0000fffff00000fff00000aaa0aaa0aaa0aaa0
  | 1, 2 => 0xf0e0e0e0f0e0e0e02222222222222222f0f0f0f0f0f00000aaaaaaaaaaaa0000ffffaaaaaaaaaaaa0f0f5f5f0f0f5f5faaaaaaaa888888883333333333ff33ff
  | 1, 3 => 0xf000ffffffffffff0aaa0fff0aaa0ffff0000f000000055555f5f55555f5fff00ee00ff00cc00ff00ee00ff00ee002020202020202020ff00f000f000f000
  | 1, 4 => 0xa0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaf0f0f0f0f0000000fff0ff0000000000e0e0e0e0a0a0a0a0ffffaaaacccc8888ff00ee00ff00aa00ffccffcccccccccc
  | 1, 5 => 0xf0f0e0c0f0f0e0c00000eeee0000eeeecccccc00cc00cc00ffc00000ffc00000c0c0eaeac0c0eaeaee00ee00ee00ee00eeaaeeaaeeaaeeaafafaaaaafafaaaaa
  | 1, 6 => 0xeeee0000eeee0000ffffececffffececff00ee00ee00ee00ffe0ffe000000000ffffa0a0ffffa0a00000ffffffff0000aaaaaaaaaa00aa00f0f0e000f0f0e000
  | 1, 7 => 0xff00f000ff00000000ff00ffffffffffdfdfdfdfdfdfdfdffffaaaaafffaaaaaccccccccc000c00033333333cccccccccc33cc33cc33cc33ffffffffcccccccc
  | 1, 8 => 0xcfcfcfcfcfcfcfcfff00a000ff00a0000f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c00f0ff0f00f0ff0f00000a0a00000a0a0a800a800a800a800ff00ea00ff00ea00
  | 1, 9 => 0xe0e0e0e0e0c0e0c0ecececec000000005f005f005f005f00ffffff00ffffff005757575757575757f0f0f0f00f0f0f0f0000aaaa0000aaaa3333111133331111
  | 1, 10 => 0xaaaaaa00aaaaaa00ffffa000ffffa0003333cccc3333cccce0e0e0c0e0e0e0c0aaaaa0a0aaaaa0a000ff00ffff00ff00e0f0e0f0e0f0e0f00f0fffff0f0fffff
  | 1, 11 => 0xffffffffffff0000a8a8a8a8a0a0a0a0000fffff000fffffff00ff00f0000000ccccc0c0ccccc0c0cccc8888cccc8888e0e0e0a0e0e0e0a0ffffaaaaffaaaaaa
  | 1, 12 => 0xa5a5a5a5a5a5a5a5eeeee0e0eeeee0e0fffff000fffff00000001111ffffffffff00ee00ff000000333300003333000000005f5f00005f5f00ff00ff00ffffff
  | 1, 13 => 0xf0f0f0f0f0ffffffcfcececfcfcececffcceecc00000000eaeae0e0eaeae0e0a080a080a080a080fff00000f0f00000aa00a000aa00a000f0c0f0c0f0c0f0c0
  | 1, 14 => 0xf0f0f000f0f000001f1f1f1f3f3f3f3f8888888888888888f0c0e0c0f0c0e0c0aaaa5555aaaa5555fffffcfc00000000eaeaeaeaeaeaeaeafff0f0f000000000
  | 1, 15 => 0xaaaaa0a000000000ffffffaa0000000033ff33ff33ff33ffe0e0e0e0f0f0f0f0ea00ea00ea00ea00aaaaa0a0a0a0a0a0ffee0000ffee0000ffffaaaaff00aa00
  | 2, 0 => 0xffffffffe0e0e0e0ececececccccccccccc0ccc0ccc0ccc0f000a000f000a000ffffee00ffffee000f0f1f1f0f0f1f1f0fff0fff0fff0fffeac0eac0c0c0c0c0
  | 2, 1 => 0x1133113333333333a8a8a8a888888888fff00000ff000000aaaaa0a0aaaa0000a0aaa0aaa0aaa0aaffffc0c0ffffc0c0ffffcccc00000000ffaaaaaaffaaaaaa
  | 2, 2 => 0xddddddddddddddddf0f00f0ff0f00f0fffeeffee00000000ffffffffc0c0c0c0ccccc8c8ccccc8c8aaaaaaaa555555550000ffffffffffffaa88aa88aa88aa88
  | 2, 3 => 0xfffffafa00000000f0f0e0e0f0f0a0a0ff00ff0000ff00ff0000ffff00ffffffcccceecccccceecc9999999999999999f0a0a0a0f0a0a0a0eeeeeeeeee00ee00
  | 2, 4 => 0xeeeeececeeeeecec3737373737373737ffffa8a8ffffa8a8e8e8e8e8e8e8e8e81313131313131313f0c0f0c0c0c0c0c03c3c3c3c3c3c3c3ce0e0a0a0e0e0a0a0
  | 2, 5 => 0xfff0fff0fff0fff0fffffffff0f0f0f0eeeeeeeeeeaaeeaa00ff00ff33ff33ffffccffccffccffcca8a8a0a0a8a8a0a00f0f0f0f0fff0fffccccececccccecec
  | 2, 6 => 0xeeeeeeaaeeeeeeaa0f0f0f0f0f0f0000ffffffcc0000000000000f0f00000f0fafafafafafafafafcccccc00cccc0000eeeeeeeeaaaaaaaacccccccccccc8888
  | 2, 7 => 0xaa00aa00fffffffffffffffff0f000000000ffcc0000ffcccdcdcdcdcdcdcdcdfff0f0f0f0f0f0f0aaaaaaaaffaaffaafafafafafafafafaeeeeeeeeeaeaeaea
  | 2, 8 => 0xffff0f0fffff0f0f0f0f00000f0f0000ffccff0000000000f0f0f0f0f0f0ffffec00ec00ec00ec005500550055005500ffffcc00ffffcc00ffaaffaaffaaffaa
  | 2, 9 => 0xffff0000ffcc0000ffffaaaaffffffff0f0f0f0f00000000ffffffffeeeeeeee5555555500000000ffffffffaaaaaaaaffffffffcccc0000fcfcfcfcfcfcfcfc
  | 2, 10 => 0xaaaaafafaaaaafaff0f0a0a0a0a0a0a0eeeeaaaaeeeeaaaaf0f0f0f0f0c0f0c0ffff000fffff000f5050505050505050c8c0c8c0c8c0c8c0af00af00af00af00
  | 2, 11 => 0xaaaaaaaaeeeeeeeeff00ff00ffffffff00000000ff00ff00c0c0ccccc0c0ccccfffff0f0fffff0f000ff00ff00f000f055ff55ff55ff55ffffaaeeaaffaaeeaa
  | 2, 12 => 0xaaaaaaaaafafafaff8f8f8f8f8f8f8f8eecceecceecceeccff005500ff005500ffff0033ffff0033ffffaa00ffff0000ffeeaaaaffeeaaaafffc0000fffc0000
  | 2, 13 => 0xf0fff0fff0fff0ff00f000f000f000f01111111111111111cececececececece333333333333000055ff55ff000000001155115511551155aaffaaffaaffaaff
  | 2, 14 => 0xffccffccffffaaaaeeeeaaaaffffa0a0ffff0000ffff5555ffff5555ffccff00ffccff00aaaaaaaaa0a0a0a00c0c0c0c0c0c0c0cffeeeeeeffeeeeee
  | 2, 15 => 0xecccecccecccecccffaaaaaaff000000aaeeaaeeaaeeaaeeddddddddccccccccfefeeeeefefeeeeeaaaa0000aaaa00000000555500005555eaeaeaeaaaaaaaaa
  | 3, 0 => 0xa0a0a0a080808080ff00ff00ee00ee003330333033303330afafafafaaaaaaaaffffeeeeffffeeeeeeaaaaaaeeaaaaaa000055550000ffffff00ff00ff00ffff
  | 3, 1 => 0x3333333333003300ff00fa00ff00fa00ffc0ffc0ffc0ffc0aaaaaaaafafafafaff00cc00ff00cc0033333030333330300a0a0a0a0a0a0a0aaaaaaaaaffffffff
  | 3, 2 => 0xffffaaffffffaaffffe0ffe0ffe0ffe0fff0f0f0fff0f0f0ccccccffccccccffaaffaaff0000000000555555005555550505555505055555ee00aa00ee00aa00
  | 3, 3 => 0xeeccaa00eeccaa00afafafafffffffffccc8ccc8ccc8ccc8aaaaaaaa80808080ff00ff0fff00ff0faaaaaaaaffffaaaaf000f00000000000f0f0f0f0f0f0f000
  | 3, 4 => 0xd5d5d5d5d5d5d5d5efefefefefefefefffeeffeeffeeffeef0f0f0f0f0a0f0a0f3f3f3f3f3f3f3f3dd00dd00dd00dd00ffffff00ffff0000ffffffffff000000
  | 3, 5 => 0xeeffeeffeeffeeff5f5f5f5f00000000333333333333fffff0f0f0f0ffffffff55555555550055000000550000005500fcfcfcfcf0f0f0f055555555ffffffff
  | 3, 6 => 0xff00aa00aa00aa00ffffa0a00000000000000000aaaaaaaaffffa0a0a0a0a0a0aaaaeeeeaaaaeeeeffffaaa0ffffaaa0fffff0f0ffff0000cfcfcfcfcccccccc
  | 3, 7 => 0xfafaaaaaf0f00000ffff0000fafa0000ffccffccff00ff00ffffaaaaffff000022222222000000003232323232323232ffcceeccffcceeccffffaaaafafaaaaa
  | 3, 8 => 0xf0f0f0f0f0fff0fffffffffff000f000f3f3f0f0f3f3f0f00055005500550055ff0fff0fff0fff0f0f000f000f000f00d0d0d0d0d0d0d0d0abababababababab
  | 3, 9 => 0xaabbaabbaabbaabbffffffff0000ffff0000ffff00000000cccfcccfcccfcccfaaffaaffffffffffcccccccccc000000fffffff000000000aa00aa00ff00ff00
  | 3, 10 => 0x505000005050ffccccccffccccccafafafaf0f0f0f0faa00aa00aaaaaaaaf0e0f0e0f0e0f0e0f0f0f0f0a0a0a0a0fff0fff0f0f0f0f05544554455445544
  | 3, 11 => 0xa2a2a2a2a2a2a2a2c0ccc0ccc0ccc0ccf1f1f1f1f1f1f1f10f0f0f0f3f3f3f3f333333333f3f3f3ff0f0f0f0f3f3f3f35555550055555500ffffffaaffffffaa
  | 3, 12 => 0xfa00aa00fa00aa00eeeeeeeeffffffffaeaeaeaeaeaeaeaefcfcfcfc00000000ccccccccccffccffffffaaaaf0f0a0a0afafaaaaafafaaaaccccccccccccc0c0
  | 3, 13 => 0xee00ee00000000000000000000ff00ff000000ff000000ff3333222233332222c0c0c0c0ccccccccffffeeeeffffcccc0303030303030303ffffeaeaffffeaea
  | 3, 14 => 0xcc00cc00cc00ccc8c8c8c8c0c0c0c0eaeaeaeac0c0c0c0ffffafafffffafafaafaaafaaafaaafaffffffffa0a0a0a0fcccfcccfcccfcccaaffaaff00ff00ff
  | 3, 15 => 0xfffafffa00000000f0f0f0c0f0f0f0c000ff00ff0fff0fff2a2a2a2a2a2a2a2a0000f0f00000f0f01111111133333333aaffaaaaaaffaaaaccffccffccffccff
  | 4, 0 => 0x1100110011001100ffffffff003300330e0e0e0e0e0e0e0e000000000f0f0f0f33333f3f33333f3fffff0000ffaa000000ff00ff00ff0000ffffffffcc00cc00
  | 4, 1 => 0xaaaaaaaaaaaaffffbbbbaaaabbbbaaaac8c8c0c0c8c8c0c00000aa000000aa005050505000000000ffccaa88ffccaa8850505050f0f0f0f0ccc0ccc0cc00cc00
  | 4, 2 => 0xeecceeccaa00aa00ffff5555ffff0000eeeeeeeee0e0e0e00000fff00000fff0eeaaeeaa000000005555555550505050ffff0000fff00000ccc0ccc0c0c0c0c0
  | 4, 3 => 0xaaaaaaaa0000aaaaeeeeeaeaeeeeeaeaffff3333ffff3333ffccccccccccccccffaaaaaaaaaaaaaaeeeeeeeeeecceecc0000cccc0000ccccffffffff000f000f
  | 4, 4 => 0x1515151515151515ffff0000ffff00ffcfcfcccccfcfccccffffeeeeffff0000f0c0f0c0f000f000aaaaaaaa0a0a0a0a0f0f0f0f0c0c0c0c11ff11ff11ff11ff
  | 4, 5 => 0x5555505055555050ff00aa000000000000000000fffff0f000005555ffffffffffff2222ffff2222fffffcfcfffffcfceeeeeecceeeeeecc8080808080808080
  | 4, 6 => 0xffff5050ffff50508888aaaa8888aaaa5500550000000000ccc0cc00ccc0cc001111555511115555ffffaaaaffff8888aa00aa00a000a000aaaaaaaa22222222
  | 4, 7 => 0xccccc0c0cccc0000ffffff00ff00ff00eaeaaaaaeaeaaaaaaaaaaaaaaaffaaff0000111100001111ffffeeaaffffeeaadcdcdcdcdcdcdcdcfafaf0f0fafaf0f0
  | 4, 8 => 0xffaa0000ffaa0000ff33ff33ff33ff333300330033003300ffff00ffffff00ff00ff000000ff0000f0f05050f0f05050ccccddddccccddddccccccccccc0ccc0
  | 4, 9 => 0x5454545454545454eeeeeeeeececececfefefefefefefefefcfcf0f0fcfcf0f0f0f0fffff0f0fffffffcfffc000000000000ffff0000ff00f0f0f0f0f0f0a0a0
  | 4, 10 => 0xf0f0c0c0f0f0c0c0cccccfcfcccccfcffaaaaaaafaaaaaaacccccccc88888888ffffaa00000000000033ffff0033ffff1010101010101010fefeaaaafefeaaaa
  | 4, 11 => 0xfafaeaeafafaeaea0f0f0f0f0f000f000033003300330033fafa0000fafa0000cccccccccc88cc88ccccc0c0c0c0c0c0bbbbbbbbbbbbbbbbeeeeeeeeeeeeaaaa
  | 4, 12 => 0xcccccccccccccc00ffffaaaaffffaa00eeaaeeaaaaaaaaaaaaaaffffaaaaffffffff1111ffff11110000333300003333aaaa2222aaaa2222fffffafafffffafa
  | 4, 13 => 0xfffff0f0f0f0f0f03333333300000000cc00cc0000000000faaafaaafaaafaaa0000000055555555ffffffff33333333a0a0aaaaa0a0aaaa0505050505050505
  | 4, 14 => 0xffffffff00ff00ff00ff00ff0000000000000000ffff0000faf0faf0faf0faf04444444444444444ff00ffffff00fffffcfcfcfcccccccccfffffffffafafafa
  | 4, 15 => 0xf0f0000000000000ffffffffaaaa0000ffffffffffffff00ffaaffaaaaaaaaaafcfc0000fcfc0000ffff8888ffff8888ff88ff88ff88ff88ff00000000000000
  | 5, 0 => 0x5555000055550000000f000f000f000f00000000ccccccccffaaffaa00000000ffffffff0f0f0f0ffcfcccccfcfcccccccccccccffffffffffff0000ffffffff
  | 5, 1 => 0xfa00fa00fa00fa00ffffffffffaaffaa000000000000fffffffcfffcfffcfffcfffffffffff0fff0ffffffffffffccccffaaffaaff00ff0000000000f0f0f0f0
  | 5, 2 => 0x33333333ffffffffeeeecccceeeeccccffffffffffccffcc0000000033333333cccc000000000000fffffff0fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb0080030000a0240830140201c0640000500804300c02004004
  | 4, 0, 0 => 0x120940909100001423034224000030242108100007c010780c4014020741c03140004805024114000120041b0310000141a0341940000a01409051000048180341740001201416055005024020000750000b0081404d00004805024004000120441003d000038010340c4
  | 4, 0, 1 => 0x50081e0cd0000c801050314000120c00d0890000482f0241e4000120241103d000014020b82d4000050b02b04d000014020a82940001201418051000048090782840000a0241e05d012014020040050000302427031000048090000f40001201409099003008010780c5
  | 4, 0, 2 => 0x5024110dd000028090fc0c4000050f81d031000048090f40f40002f0240d0f100007c010501340003b01402001003008010342d50000b0081e0310000483a0700c40000a02439031000048090a038400005024000dd0000483602408400012014090d500004830024344
  | 4, 0, 3 => 0x14021100c40000b0080d0b5000014230784340001209409051000014020a81340000a0240d05d000048090d40f4000120140910900001402034414000120141600100001402100334
  | 5, 0, 0 => 0x5902458030575000050241404c3750000502456050375000031540d050315000051500d14c3150004f148090fc0c5000050240c0c45150000b0080d0305050004f1383f03031500012014090784d50001f0144c0340c50001f0040d0304b50004a0140903419500012014091244850000511c460503150000508c09034455
  | 5, 0, 1 => 0x1216409050135000650245803031500064014090340c50001f0340c0c463500012014090786250004f01409168145000120fc0c0c461504803024010780c6000031540d1203150001201409180145000120140917c145000030240d1780c5000120144c0345d5000030245c030315000090345b03c3750001f0040d1680c5
  | 5, 0, 2 => 0x48050240040000511c46030575000121c0090501350001201409050295000120144c1bc0c50000508c0d10c6e50000515009050135000051b458188315000120240d1b031500012014091ac315000120e8090780c500012014091a81450006901409160145000120140905068500012014670241450000502414198375
  | 5, 0, 3 => 0x51b45803031500012014090787a5000790140903414500012024780300f500059024580c47750003b01402050135000120144e1d80c50001f0047503031500005024140c4745000031540d030575000050082e03073500012014091c813500012014090780c5000120144e050315000031c40d03031500012014090540c5
  | 5, 0, 4 => 0x120241e20c0f5000120144e0505050000508c0d10c82500012024142040f500c091600c02031600012014160342d50001201409200245000051b40c0c47f5000471180c0c40f50007e0080d03031500012004750307d5000590245803013500012014090787c5000121383f1680c500012014090787b501403024020342d6
  | 5, 0, 5 => 0xc020040d1680c6000122280d030315000050b0580503150000511c460301350004f014140c4105000120140905c3850000511c460c47750001222446030885000120140907887514805008581180c6000120245a2180f500012014091e07750000502414214375000050080d0cc5750001f014090501350001201409210145
  | 5, 0, 6 => 0x12014090a82950004f0243f03031500052014230344350001201409050925000050580d064915000050080d0c4905000031540d03013500002034330c40f50000b0080d0cc3150000511c460308f5000050780c040375000050088e03031500012234091e0175000120148c0240d5000031540d0c4775000050241422c375
  | 5, 0, 7 => 0x12014a00241e5000051180c0c49f5000120149e1180c50009d0245803031500012014090509c5000120149b0340c5000120149a03417500012014090509950001201498050315000120040d134575000120240c0440f5000120140925c0c5000120140907896500003024950309450009300c550340c50004e0fc0c0c4375
  | 5, 0, 8 => 0x4f0243f0305050000508c0d2a44350486901409118146000050080d0cc1350004f024a80fc0c5000120c0090780c5000050241429c3750001201409050a6500003024a5030315000a40040d030315000120140928c14500012024130900f5000a2014090341950000b0080d05031500012014a10340c500012094090347c5
  | 5, 0, 9 => 0x122cc050241450000004805024114000090340c0c4b25000050080d0ccb15000052605803031500059024580308b500012014092c00c5000120c00903445500012014092bc0c5000120240d20cae5000050080d2b43150000515046030315000122b0460503150000508c0d2a80c5000120240d2ac0f5048030240d2a8176
  | 5, 0, 10 => 0x122f0891180c5000050080d2ec3150001201416050135000050240d0c4ba5000120140d2e4315000b801409078195000120140905020500012014090789950000511c46030855000122680d2dc0c5000122d8090341750001201409204245000700240d06450500012014b50340c50000302495030825000052d0090780c5
  | 5, 0, 11 => 0x120240c0c4c35000120241403cc2500059024581680c50001201409050c15000120241e05c0f5000120140903038500012014c00340c500012004751c8315000122fc3f0303150001201409078335000640140903414500005034330c4be5000050241420037500012014091d87a500012224460308250001201409078bd5
  | 5, 0, 12 => 0x5024ca030315000120241103cc950000508c0d10c315000120240d3200f500012148891180c50001201409078c75000120d8050241450001201409318145000120140907814500012014090541450005200c092540c500c020040d0307360000511c090780c5000031540c0c4c5500070024c40643150001202401078175
  | 5, 0, 13 => 0x12014d1030105000090501303c3750004f0240c0c4d05000120140933c0c50001201409338145000120bc090345a50001201409050cd500064014091e00c50000b0080d03013500c091601402031600012330010501350000b0080d0c477500005008330c4c550001201409050cb50000511c461680c500012014091000c5
  | 5, 0, 14 => 0x120140908420500012014091e0da5000640240d0300f5000050b00d06431500012014093640c50000b0080d030b15000d802c020340c5000120144e0505750001f0040d030d750000508c0d10c50500012358050241450001219409050135000120240d0c4d5500012014093500c5000120144e050d35000050340c0c4d25
  | 5, 0, 15 => 0x30340c0c4e05000030240d120945000df00c090780c50001201409050de50004f0243f050315000051b458030575000121180c0c4dd500005280090343c5000591600c0c41050480502402078176000051c40d06431500005024780303750000537058030315000050080d168335000050082e030825000121383f36c315
  | 5, 1, 0 => 0x1201409398145000120146d0501350001239401050315000120241e0300f50006401409034775000b8048050241550001202c090780c5000050240d030e4500012138140c40f5000050241420437500012014e30340c50001201409078e2500012024150300f50000b0340c0c4be50001201409050e1500012024110c40f5
  | 5, 1, 1 => 0x120140907877500012014093b01450001201409050eb5000ea02458030315000050580d064505000122cc0905c1450006423409034175000120140905477504805024582a814600052014020b80c5000120144e050e9500012014093a0455000050082e03029504809004140201360001201409030e75000120144c0344d5
  | 5, 1, 2 => 0x1f0040d0308250000b0080c0c4c55000122244603031500012014092f4385000030240c0c4ef50004f0243f03057500012014093b8145000053b4090340c504805008010780c6000120c00d2a80c50000302495030315000122cc090500850004f0243f030d35000120144e0501350000a014090340c5000230c00d10c315
  | 5, 1, 3 => 0x1201409030f65000120140905038500012014093d4385000120047513431500012014093d00c5000120240d030f350000302495030505000030240d0f01750004f014090508250000502413090375000f20140905031500005058c4064315000120144e3c414500012014091d8145000f00243f0303150001223409078175
  | 5, 1, 4 => 0x4f0243f0301350004f148050241450004f0144e05031504805024583ec1460001201409050fa500012094090347750004f0243f0c4775000050080d0cc735000123e4090780c50001f148010340c500012014091003350000b0080d1680c5000f8014020340c50001201409050d35000120140900800500012004f7030315
  | 5, 1, 5 => 0x50082e030315000120d809078175000122cc090500f500000048090440f4000122240c0c5015000050241e05c37500012014090350050004f0243f030ff50001201409034005000fe0144c0340c50000508c0d0c4fd5000121383f0308250006401409030c5500012014093f00c50004f014090780c5000120144e0c4245
  | 5, 1, 6 => 0x1201409418145000050082e0305050001201409050665000122244641431500005008a50303150001200475030505000120240c0e00f50001201409410145000120240d16c0f500012014090501350001201409158145000122d8050241450001240c010340c5014090080d0f017600012014090310250001201409050e95
  | 5, 1, 7 => 0x12014090b400500064014090780c5000120141442c10500023034430c40f50000511c46030885000120140916c1150001201409070145000120140909099500012014550780c5000124280902013500012014091dc385001090240d05c50500012420011d40c5000120241e0500f5000120241e3d40f500107014090740c5
  | 5, 1, 8 => 0x50241e0303750001201409078da5000050241503037500012224460503150000508c0d10c13500012014090350f500012014090510e500047224460303150010d0080d0303150000505013040375048b30140900814600003024950503150001f0040d03031500012014090510c50000b0080d0307350006401409034da5
  | 5, 1, 9 => 0x122244603057500005454090780c500114014090ac13500012014091d9135048050240207814600012014090341150001201415030105000120247a04c0f500012164090780c5000050240d031125000092540c0c5115000122cc050242450001201409050855000120c00d10d105000640140d03010500012014090a8135
  | 5, 1, 10 => 0x48050242b020136000120240d0b40f50001201409050a750001201409079175014090081e0740c6000050082e0cc31500012014180340c50000511c46030825000120241e1dc0f5000120140916cc5500012014090d01950003b014020780c5000120140906c0c5000123e40d2a80c500012014090782450001202516030315
  | 5, 1, 11 => 0x12014090351a5000120241434c0f500012014091e017501402160461680c6000120d8090e40c5000050080d0cc825000120140946414500052014471180c5000050080d4600c500012014091100c500003024950301350000508c430c4c5500003024950c4775000050082e05031500012024760500f500012014bf050315
  | 5, 1, 12 => 0x50240c0e0375000050240d16c375000640149a0340c5000120140948014500052014020343350011f014091d80c500012014094780c500012014090000c5000054740d030315000320040d0303150000508c0d168435000b301409050375000020340c0c51c5000120240d46c0f500069014092540c50001201409050805
  | 5, 1, 13 => 0x12014090b4c550001201409051235000050082e0c477500012014094885a500012014090c521500012014091d824500012014160780c5000120241404c0f50001202c0905013500012024560500f5000050241e050375000050241e3d4375000020b80c0c40f50000b0082e030315000050082e0a83150001201409078db5
  | 5, 1, 14 => 0x50247a04c375000120140904d26500003024951680c50001249405024145000054540d2a80c50001201409168865000050082e030b150001201409078835000120d8090fc0c5000120245b0440f5000120140934c24500012014094901450000b0080d0308250001f0040d03057500012014091e00c5000050082e030135
  | 5, 1, 15 => 0x120140904c245000050241e1dc375000120240d0440f500012014091582450000a014090780c500012014090440f500012014090512a5000050080c0c5295000120140903011500012024142140f5000050080d0cc315000090780c03c375000120240d4a00f5000120140949c145000050b80c0c4be50005202c020340c5
  | 5, 2, 0 => 0x12014090781750003b014020342d5000122cc090fc1450001201409054175000050080d4b4335000050082e1680c5000050241434c37500005034190c52c5000032540c0c4105000120245b3140f5048050241d0700c600005024760503750001201409034ab500012014091d8db5000050240d0b4375000120152b034225
  | 5, 2, 1 => 0x12014091e01450001201409034c8500012024142000f500012014092142450000b0080d030315000120d809034175000050080d0a831500012014090780850001201409050c25
  | 6, 0, 0 => 0x121c0090340c141800048930240d0300f6000121480502477315800048054ac0905013600135014090340c0c580004805024140c534600012014090313304d800048050240d4c831600012014090345a41580004805035310301060001201409034aa031800048520140903530600012148050580d031800048054bc4603013600005024c4030310dd8004b8091600c0c40f6
  | 6, 0, 1 => 0x1201409050313158004f8050245803031600012014091601415d800048090340c0c53d600012014090340c48d800048050240d4f0316000120153b0240c0c5800048050244616814600012014090340c4e980007c050240d030316000120153903013041800048050240d4e06260000511c0903031315800048050240d4dc0c60001201409030314d980037c69014090340c6
  | 6, 0, 2 => 0x12014095100c0c5800048d802c090340c60001201409034561dd800048050240d50c0c6000b8014090345a06580004809034f10300f6000120140903414509800049410240d05c316000121480503414041800048cc0040d030826000125000d0305703d800048054200d0301060000001409050130dd400048050240d0508b600012014090340c4fd8002e012014090780c6
  | 6, 0, 3 => 0x120140d0314b041800528050240d0f00c60014900c090340c0c58004b805024580c477600012025480503103d8000ec050080d0305060001201409034131dd800049470240c0c5466000120240d030b103d800048050240d140246000120144e0fc0c0c5800015450240d030316000120140931c313158000480502477258c560001202c090340c2c5800048050341e030106
  | 6, 0, 4 => 0x121380d0fc0c0c5800048050240d1743160001224c050240d1dd8000494f0240d03031600012014090345a0cd8000494e014090340c600012014091d80c31580013c050240d030d36000120240d1140c03d80004805024140c54d6000121a4050240d031800048053100c0c410600012014090b80c20980053012014090780c60001201409310190c580004809034501dc0f6
  | 6, 0, 5 => 0x4f014090340c15d800424050240d03050600012148890240d0318000480502554030316000120240d1681703d800049530240d03031600012014090353803180004870024c403031600012014090780c1dd800048050240c548c5600000190050240d0314000240d0308203c37600012014090355115d80004805024480c4c5600012014090340c5418000c0090340c0c4376
  | 6, 0, 6 => 0x1f014090340c141800048055000d15c77600012024580503103d8000155e0340c0c55d6000120240d5703103d800048050240d0b40c60015b01409050310dd800048050340c0c55a6000050240d031590dd800048090040d16817600012015580240d031800048050240d031576000120240c3140f325800048050240d5580c60001201409030860c5800048050240d554146
  | 6, 0, 7 => 0x120140931c140c580004805025640340c600012494050240d0318000480502414140c560001201409034b11dd800049630240d030316000120152b034313f5800014f00240d0303160000511c090345a03181258805024020340c700012584300240d031800049600240d03031600069014090080d031800048050240d3c4776000050240d0315f0dd8000488d0240d05c136
  | 6, 0, 8 => 0x120140905c1404d800000120144e05031500012014095201404d80004805024c7140c56000050240d031100dd80001409035050c4376000050340c5a0100dd80000012014090540c50001201409034451dd800048050240d03167600012014091bc0c0c5800014090580d06431600012014090345a051800048b3014090503160001201409598140c580004805025650540c6
  | 6, 0, 9 => 0x1201455034140c5800048050240d0316a600012014090305731580004805024140201360000502446050310dd800014090356503037600012014090340c5a5800048050240d168c7600012014090b80c0a5800048300340c0c410600000048050241e031400048010fc46030316000050240d208770dd800048050240c34cc5600012014091d80c051800048cc148010340c6
  | 6, 0, 10 => 0x12014091601404d800000051b45803031500012014091700c0c5800048050240d189726000120140931c315c5800148090340c03c37600012015700240d031800048050240d168486000120156f030315b9800048050340c564106000120140903527031800048090340c5b40f60004f0240d0303103d800048050256c0c4c5600012148050242e031800048050240d0c56b6
  | 6, 0, 11 => 0x50240d030315dd800048050240d1780c6000125d8050240d031800048050241e0e40c6000125d4050240d031800048054bc460308560001201409030310e1800048050243c0780c6000120146d0340c209800048050240d3ec0c60014a01409034141418005d0050240d030376000120240d0308503d80004809035170300f60001201409520f1051800048055cc0d10c316
  | 6, 0, 12 => 0x12014090340c5f5800048050240d5f00c600012014090344d35d800048050257b0340c6000050240d0f00c0dd800048055bc140c4106000120240d0317a5e5800048050240d5e00c600012014090301434d8000488d0149a0340c6000120140d0311004180004805035050c4106000df00c09030313158000495b0243f0303160001201455034480c580001409034330c4376
  | 6, 0, 13 => 0x5201409034770dd800048090340c03cae600012014090358203180004809030313140f60001201409034db0c58000480b0240c0c4c56000120144605031041800048090340c0c4dd600012014090340c605800048050240d1dd6d60004f01409034311dd800048050356503010600012015800340c0c5800048050240d5fc0c6000120152b0344315d800048055f8090340c6
  | 6, 0, 14 => 0x12014091d4140c5800048050240d0508060001201409034851dd800048050240d45c7760000500c09160140c58002e005034190c4106000120142c0340c0c580004805024c4031876000120240d0314203d800048050241e05031600012015860340c0c580013c050240d030136000120140903431615800048050240c610c560001260c050240d05180004805024583c4146
  | 6, 0, 15 => 0x12224091180c0c58000480563446030316000b81c009034190c5800048090341415c0f600012014090340c63180004805024781680c6000120258b034170c580001409034140c437600012014090343162980004805024140c5896048050244605c140c5c00048051380d030826000120149a0340c0c5800048050240d0518860000508c090340c1b9800048052800d10c316
  | 6, 1, 0 => 0x1256c090fc0c14180013c050240d030ff600012014090340c645800048050240d6400c600012014160340c0c5800048050240d0c58f6000120152b3a0430c5800048050343c030106000050240d31c310dd8000140903477258376000120158e0340c0c581201409118140203170001256c092a03f03180004852014091d814600012014090341d031800048054bc090780c6
  | 6, 1, 1 => 0x1216409034140c58000480502456030c56000050240d120310dd8000480565446030316000df00c090345a031800014090347603037600012014090c477315800048cc0040d1343160001201409035940c58000492b034430c40f60013e00c090340c0c580004809035550300f600012014090340c64d800048520146d0340c604805024020345a05dc00048050240d031926
  | 6, 1, 2 => 0x1202c090345a0318000240d0300f32437600012014093a05a03180004809030503140f600012014090345a389800048050240d36c5060001265c050340c041800048f8014090340c60000511c0d03031041800048050240d031796000120140903013315800014090340c54837600012015960241e03180004805025480c42460000013c090fc0c0c5400048050240d508776
  | 6, 1, 3 => 0x480502458030080c5c000488d024170c4c56000050240d050500dd80500c090080d030507000120159b0340c0c5800014540240d05031600012014090340c6698000ec050080d0cc31600012014090780c0e1812014020fc46030317000120152f1185a031800048050259905031600012014096600c0c580037c031540d030316000120240d1680c03d8000489301409030c56
  | 6, 1, 4 => 0x1201409034720c5800048050240d67c0c6000050240d030d30dd80004805024f1030c5600012014090340c679800048050240d674316000120154003057315800048550340c0c40f600012014471180c0c580004805024580c424600012014090540c15d800048050240d5547760000508c090340c209800048050240d0519c600012148051380d031800048700240d050316
  | 6, 1, 5 => 0x12014090301404d80004805025a403031600012014091d40c15d80004805024501dcc56000120140968c0c04d800048050240d6880c600012684010340c0c580004805034480c4106001a0014020340c0c5800048890240d03031600012014091580c051800048054ac0d10c1360001201409030b131580004983014091e00c600012014160340c141800048050241e030576
  | 6, 1, 6 => 0x50240c4ccc50dd8000488d0240d5541760001201409034141cd8000c8050240d030316000050240c208c50dd8000ec050080d05031600012014090501303d800048050240d168776000122cc090343f0318000145902458030316000050240d030570dd8000480502445030c56000120240d16c0c03d800048056940d2a80c60001200c550340c0c5812014011180c050317
  | 6, 1, 7 => 0x12330010340c0c5800048050240d2a81460001201455034311dd800048050240d051a86000120c009034430c58000480500846050316000120240d0501303d800048050240d69c146000120140d05050041800048050240d13482604805008010345a031c0016409034580303160001201409035a631d8002e0050240d0f00c600012014090041404d800048050245a05cc56
  | 6, 1, 8 => 0x48b301409051400048090340c2000f60001201409034316b5800048050242e03031600012014096b0140c580004805058c403031600012234090345a05d800048050240d031ab6000120241e0303103d800048051540d0301360001260c090340c03d800048050240c04d71600012014090340c6a9800048590240d03057600012014096a4140c580004805024580508b6
  | 6, 1, 9 => 0x12014095205a051800049b2014090340c6000120240d3c41403d800049b10243f030316000054bc46030310dd80004809004750303160001201409035b00c5800048050080d0cc316000090340c0c40f0dd800048050340c15c106000120140d6bc0c04180002c090340c0c437600012014092540c251800048090340c6200f600012024750303103d800048050240d031ae6
  | 6, 1, 10 => 0x121a4050240d051800014090082e03031600012014096dc0d031800048050243f0780c6000126d8050240d031800014090340c621b5600012014090316d315800049b4014090340c60004f014090303131580004805025390780c6000120140903462209800048050240d1e00c600012014090340c6cd800048700240d03057600012194090340c0c5800048050240d2a4176
  | 6, 1, 11 => 0x126f0050240d031800048050240c214c56000120140945c0c315800048051b40d1883160001201409078311dd800014031540d0303160001201409034776ed80037c030340c0c41060001201409034316e9800014470344603031600012428050241404d800049830140903477600012014090356510d800048056e4090340c6000126e0050240d031800148050240c314376
  | 6, 1, 12 => 0x5008581180c0c580001409034311dc37600012014090780c04d80000012014090303850001201409035881dd80004805024750c477600012148050241404d800048050240d0508160001201409034801dd800048055004c0340c600012014091581e03180004805024a503031600012015bd034430c580004852014090344d600012330010340c14180000012014090345b5
  | 6, 1, 13 => 0x1201409035c10318000495b0240c0c4d0600012014090340c4cd80004983234090341760004f01409030140c58000240d0305003c376000123e4090345a031800048050240d031c0600012014096fc0d031800014090340c04c37604805024023dc0c0c5c00049be0240d03031600012014090b80c14180004805024750301360001214809034b70318000140903456030376
  | 6, 1, 14 => 0x8d0240d05c310dd800048051b40d030316000120140d0305771180004805024f10780c60001f014090340c15d800048520140903462600012654090fc0c0c5800048050240d1800c6000120140917c0d03180000012014090781450001216409034311dd8000001201409078f55000120140903142315800048050247605031600012015c303031709800048cc420010340c6
  | 6, 1, 15 => 0x1423034430c54000ec0b0080d03031600012014092540c20980001409034f10303760001201409714311dd80004809034310900f6048090040d030080c5c00048050240d2087c6000055000d030570dd800014090340c1983760012e164091600c0c5800048590240d03013600012014090347a209812014090040d0f00c700012014090301421580013c050240d1680c6
  | 6, 2, 0 => 0x120152b10c31315800048700240d0c4776001c9014090340c0c58000480502555030c56000050240d140770dd800048050241e0700c60000502548050310dd800048050240d1a80c6000120240d0307303d800014090340c720376000120140971c0c0c58007180502458030316000050240d030b10dd8001a4050240d1600c600012014090c4241f18000ec020340c0c40f6
  | 6, 2, 1 => 0x12014090780c065800014090345a05c37600012014090503134d800048700240d0301360001256c090fc140c5800048930140d030106000b801416034190c580004809034aa0300f6001ce0240d03031735800048090340c6a00f60001201409035cc0c5800048050240d3ec146000120340c1401003d800048050240d031cb60001201409035ca0c5800048050245a078176
  | 6, 2, 2 => 0x120240d16c0f325800014090340c0c47460001201409034731dd800048cc014090780c60003b01402034311dd800048051b40d03050600012024140c4c503d80004805024c403091600012014090340c741800048050240d031cf600012014091680c31580004852014090340c6000120144e0340c0c5812148050080d1180c70001201409035780518000490d0240d030316
  | 6, 2, 3 => 0x4805008010340c1cdc00048050240d2a877600012148050240d1f1800048050240d6a0776000120240d04c7703d80004805034501dc1060001201455030313158000ec050080d03013600012024c70c4c503d80004852014090347a600005744091600c0c5812014090080d3c414700012014090341309180052812014090501360001222409035050c5800048050240d051726
  | 6, 2, 4 => 0x12014090340c75d800048090340c2040f6000120240c2183103d800014090340c5b43760001201416034140c5800049d60240d05c31600012014093100c209800048050240d031d56000050340c208100dd8000480563446050316000121a4090340c03d800014090340c750376000120140974c0c0c5800048050241e0316d600012148050249503180004805025d2050316
  | 6, 2, 5 => 0x48050247a04d400048050240d051796000050240d030850dd8000ec050080d030b16000050240d45c0c0dd800048050241404cc5600012014097680c0c58000495b0243f030d3600012014090340c765800048050240d1f0966000120140903484031800048050240d3c42460001202c020340c0c5800048050240d2a40c600012760051300d031800014470240d030886
  | 6, 2, 6 => 0x120140903188315800048050240d050d76000120140903080315800000120241e0300f50001201409035df1dd80004805035de0c41060001201409034db34d8000498301409030c56000121a4050240d1dd800048090345a0500f6000120140931c133158000488d0140905013600012014097740c5b5800048090345a3d40f6000120140903031771800048050240d0c5db6
  | 6, 2, 7 => 0x64014090345a0318000ec050340c0c4be6000520140d030100dd80004805024f1050c56000050240d0308b0dd800049e2014090340c6000120c0090340c20980011c890240d0303160004f0140d03031041800014090303131437600012014090780c041800048050240d20477600012014090340c785800048050240d78031600012014550345a0318003f852014090340c6
  | 6, 2, 8 => 0x1201409035e6031800014230240d03050600012014090340c795800048050340c5a057600012014090b8330c5800048050240d0309260001201409790140c58000495b01409050826000120240d16c3103d800048091383f0303160003b048050241e031800048050240d78c3160001214805024c403180004805025391d80c600012014090344d0c58000480502456050316
  | 6, 2, 9 => 0x1201409035eb0c5800049ea014090340c60000000c092540c0c5400048050240c0508060000502c020340c0c58002e0050240d064916000050240d5540c0dd80004805024140c5e9600000048050241e1dd400048b3014090501360480502402035320c5c00049e8014090340c6000120140979c0d031800048050240d078176000121640903031315800048050241404c376
  | 6, 2, 10 => 0x114048050241404d800048700240c0c4c5600012190050240d031800048010340c0c5ed6000120140911814209800048050240d168da600012014090340c7b18000140903050314376000120140d03142041800048050240d45d6d60001201409034620c5800048050254805081600012014091681e03180004809034db0c40f600000048050240d0b5400048cc0040d050316
  | 6, 2, 11 => 0x9034140c40f0dd800048050240d1f099600012014090344d141800014090340c29c37600012014097c4140c5800048050340c7c010600012148300240d031800048050340c0c4e060001201409034a30318000001222446030315000050240d1680c0dd800048050242e0503160001201409035ef031800048090340c5c80f6000050080d030317b980004805024751680c6
  | 6, 2, 12 => 0x12014096980c3158000480502431090c56000120580d0303103d8000495b014090780c6000051540d030310dd8000495b0243f030136001f2048050241404d8000495b1480502414600183190050240d0318000495b0144e0503160001219409034140c5800048050240d4600c60001256c090fc311dd8121a4050240d1180c7000b8014090341920980000012014091d8145
  | 6, 2, 13 => 0x120240d0300f5e580004809030133140f60001201409034db04d8000480503050314106000120140d031f3041800049bc014090341460001201409035721dd800048890240d030576000120140903414245800048590240d1680c6000120140903073315800048090c4773140f604805024581185a031c0004805025dd1680c60003b0140203031315800048050240d0cc826
  | 6, 2, 14 => 0x121480502446051800048050340c7e410600000048050241434d412014090080d168147000122cc050240d03180004805035f80c5f7600012014090780c5e9800048050241e050136000120140903462141800048050240d7d831600012014092a80c315800048050240d7d40c60001201409031a8315800049f4014090340c6000120152f1180c22180004805024b70780c6
  | 6, 2, 15 => 0x1260c050240d369800048090340c35c0f60001201409034311f1800048050580d0c4776000230c0090340c0c5800048050240d05082600012014090081e03180004805024140c5fb600012014091181e031800048051b4580303160001260c050241e031800048700240d1680c6000050240d050130dd800048520240d0517a600012014090340c7e9800048050240d1e8316
  | 6, 3, 0 => 0x50241e030310dd800048050240d31c82600012014160340c04d800048050340c0c601600200014020340c0c5800015ff0240d03031600012014097f80c0c580060c050240d030376000120140d030317f58002e052014090341960001201409034147f1800015150240d1680c60001201409034144cd800048cc0040d03057600012014092540c0c5800048090340c0c51c6
  | 6, 3, 1 => 0x120240c0501303d8000485201409034336000df00c090340c251800014090340c62037600012808090340c0c580004805024a80340c60000502475030310dd800048050240d5941760001201409034775e5800014090340c200376000120146d034140c580004805024131dcc5600012014093c41e051800048050240c0c4ef6048090040d05c140c5c00048050240d31d336
  | 6, 3, 2 => 0x1201409034d71dd800048050240c204c5600012014092540c081800014230240d0311060001f014090340c12d800048090340c03cc2600012014091680c815800014091600c0c6046000050240d3c4140dd800048050240c540c56000120240d1687703d81202401034140203170003b014020345a031800048050240d0c6036000121a4050240c315800048050240d168246
  | 6, 3, 3 => 0x120140968c131dd80502402034581680c700012014090b82a0c5800048051380d050316000fe014090340c0c580004805828090340c600012014090343c05d80004805420090340c6000120140903415031800048050240d1407c600012014090340c825800164090340c0c43760001201409036080c5800048050240d1e850600012014090340c81d800818050240d030316
  | 6, 3, 4 => 0x12148050240d31d800048050240d0320b6000120d8050240d031800048050240d0314b6000050340c0c4100dd80056c4f0243f03031600012014094e47a04d800048050340c620106000120242e0303103d800048050245a050c56000120147503031041800048050240d0780c60001202c090b80c0c5800048050245a3d4c560001201409050131dd8000485201409034146
  | 6, 3, 5 => 0x480502456051400450050240d0643160001201409119050c58030240d1600c05c31700012014dc0340c0c5800048cc0040d0c477600012014090340c839800048050240d0509660004f01409034db0c5800048050240c05081600012014090360d0c5800048090340c6cc0f600000014020b80c0c5400048090340c03e0c60001201409168c731580004805024c4030316
  | 6, 3, 6 => 0x9034311dc0f0dd800048050240d2a4146000050240d0c4240dd800048050240d84031600012014090b8311dd80004805024f103013600000048090345b03d400049bc0240d0300f600012014090340c83d800000120140905013500012330010340c04d8000482f0240d030316000120146d0340c15d800048050240d4b40c6000121640d03031041800048090340c2440f6
  | 6, 3, 7 => 0x120152f1180c20980004805024db0c4c5600012014090361503180004805024c4030506000120240d0308203d800048090340c0c61460001202c090340c209800048300240d0303160001201409036130318000240d0301303c376000050340c140100dd800048050240d032126000126f0030240d03180004a110240d03031600012014090b80c04d800014090340c1cc376
  | 6, 3, 8 => 0x5024140c4c50dd80004852014091e00c6000121b40d0303103d800049bc01409034776000050240d0313a0dd8120140903419020317000050080d030330c58000495b0140905031600218014090340c0c5800048051380d03057600012014090317231580007c05024750303160001201409034911dd800048050240d85c0c6000120240d0313303d80004a16014090340c6
  | 6, 3, 9 => 0x1201409035331dd8001a4050240d030376000120161c0240d0c5800048050245a0303860001201409034821dd800048050580c0c4c560001256c050247603180001409034131dc37600012148090357a1dd8000140931c31314376000120161b0240d031800048050240d8680c6000123a8090340c0c5800048050240d050c9600012014090b80c2c580004809034830c6196
  | 6, 3, 10 => 0x121480b0240d031800048051b40d0c4776000120140903031885800048050240c04c24600003024550340c0c5800048050240c31579600012014090340c881800048054bc09050136000127a0050240d051800048050240d030e16000120240d0321f03d800048050240d878db60001201409118140c5800048050240d5940c60001256c090fc5a03180004a1d0240d0c4e26
  | 6, 3, 11 => 0x1201409034e6031800048050245a078146000120243f030314d18004b8051b45803031600012014091681e3d5800048051b40d03013600012394010340c0c58000495b01409050506000120245a030c503d800048050240d168db600012148054bc460318002e0050240d064316000120140903222315800048520240d0300f60000007c010340c0c5400014090340c204376
  | 6, 3, 12 => 0x14090780c0dd4000480502548050826000121a4050340c041800048050240d414506000120240d0309603d80004a260240d0303160001201409036250c5800014090345a050376000050240d168f50dd80004a24014090340c60001201409034330c580004805026230303160001201409030d73158000ec050080d03073600012234090341720980004805024761180c6
  | 6, 3, 13 => 0x5024020343c03180004809034a90300f6000128ac050240d031800048050245a1dcc56000120152b0240d11580004a2a0140905031600012148050240d1dd800048050240d8a40c6000000480502414215400048050240d3c628600012014160345a031800048b30240d030176000050080d064430c5800048050240c0c529600012014090340c89d81201409034582a80c7
  | 6, 3, 14 => 0x12014090345605d8000488d14809034176000120140903433141800048050240d0322f60015b0243f030310dd800048050262e0340c60001201409034c70c5800048050240d1dc9660001201409035f50518002e0050240d4c419600012014093b80d031800048050240d0503160001201409698c7315800014090340c0c62d600012014090344d15d800048050240d0322c6
  | 6, 3, 15 => 0x120146d0340c8c5800014090340c5c837600012014090780c05d8000490a0240d05c31600012014095201e031800048090340c03cc9600012148050254805180004805025b00c4c560001201409034a91dd8000240c0c4c503c376000050240d36c310dd800048050240d031526000f2014090340c0c5800048050240d1d80c60001201409036301dd800048b301409034146
  | 6, 4, 0 => 0x1201409034141418000488d014091e00c6000128dc050240d031800048090340c8d80f60001242809034080c5800048090040d13431600012014090340c8d5800048050240d8d031600012014090340c8cd800049470140905031600012024140c41303d80004a32014090340c6000050240d051880dd80004805024a8034146000120240d1343103d800048050240d168836
  | 6, 4, 1 => 0x12014094e41404d800048300240d03110600012164090340c5c9800048050240d3c4086000126c405024140c5800014160340c0c4376000128e8050240d031800048050240d31c506000120140903639031800049bc01409030c5600012014090340c0e1800048050263805031600012014090503140580004805024951203160001201409034f105d800048050240c244c56
  | 6, 4, 2 => 0x120240d1883103d800014090340c5e437600012015080240d051800048050240d8fc316000050240c04cc50dd800048091681e0300f6000050240d030880dd800048520240c5e8c56000128f8010340c0c5800048051540d030946000120140903477325800048050240d8f40c600012014090fc1404d800014090c47731437600012014090340c8f1800048050240d0323b6
  | 6, 4, 3 => 0x5034140c4100dd80000c020040d030316000123300d0303118d800048050240d9080c6000090345a0300f0dd800048050240d13413600012014091581404d800048050240c4ccc5600012014090341e051800048050240d078f5600012014090352d0cd800048050240c208c5600012014090b85a0318000480502478030316000120140903641031800048050240d900316
  | 6, 4, 4 => 0x50240c050130dd800048050240d1ddec60001202c090340c0c580004962014090340c600012014091681e1dd800048050240d0a831600012016460343191580004805024751c8316000129100d0303190d800048050249503057600012014090347726580004805024140c48160001201416034190c5800014090340c35c3760001201409310140c580013c051380d030316
  | 6, 4, 5 => 0x122cc090340c03d8000485201409035136000050240d030940dd80037c03024950303160012e01409160620c5800014090345a1dc37600012014090346204d800048090340c0c649600012148050264803180004805024f10501360001201595024140c5800048050240d05d6d6000120152f1180c0c5800048050240d0318460001214a470240d031800048090340c0c40f6
  | 6, 4, 6 => 0x90340c6200f0dd800048050240c258c5600012014093a00c141800048092a00d0300f6000120140903456031800014090b80c0c437600012014090641404d800048b6014090340c600012014550340c209800048050240d0c4776000120240d0c47c03d80004809034142080f600012024140c40f7ed8000001201409050805000120240d1e83103d8000485201409030c56
  | 6, 4, 7 => 0x12014092a40c3158004b8050240c0c47f600012014099341e031800048050264c05031600012330050241404d800718050080d0303160001201409031d5315800048b301409034776000120152f1180c141800048050340c0c52c6000120140903504031800048090340c1400f6000120264b030317ed8000480b0240d03050600005928090340c0c5800450050240d0ac316
  | 6, 4, 8 => 0x50240d620770dd80004805024a80347760001201409034f1031800048050241404c24600012014090041e031800048050243104c246001bc014090340c0dd800048050240d03066600012014090080d0b5800048050240d9380c60001201409034131f1800048050241e0300f60001201409035650518000488d0240d05c31600012025390301303d800048050240d1e8136
  | 6, 4, 9 => 0x12148051540d031800148090340c5e8376000126e0590240d031800049740140903414600012014099400d0318000340c0c41003c376048050240d0ac080c5c00049740240d0317960001201409034501dd800048050240d0324f600012014090780c2098000480502548050316000120240d0780c03d800048520240d0500f600012360050240d031800048051300d030436
  | 6, 4, 10 => 0x120140974c5a031800048050240c314c96000120240d0303194980019052014090340c600012014090340c945800048050253904c776000120140d0310b041800048050240d168176000050240d031330dd8000495b01409050d360001201409031e1315800048050240c4cd8960012e014091600c141800048050240d3c47a6000050240d030820dd800048093100c0c40f6
  | 6, 4, 11 => 0x5034311dc100dd800048050240d95831600012164090340c209800048050240c794c5600012014099540d031800048050240d07877600012014090345a9518000ec050082e03031600000048090501303d400049bc0140d030106000122340903417141800014030249503031600012014090345a02180004a53014090340c600012014090341489d800048050240d570316
  | 6, 4, 12 => 0x12014090340c5b5800048050244605057600012014090360e1dd80004852014090780c60001201409138140c580004805024c40301360003b048050241404d800048050240d0880c6000050340c04c100dd8122cc05024020340c700012014095201414180004805024c40c47760001256c090fcdb0c58000480502657030136000123e4090340c0c580000c0903495030316
  | 6, 4, 13 => 0x12014091681404d800048090341403cc960001201409078170c58000498301409034176000120140903659259800048050240d0515260011f148050240d0318002e0050240d064576000050245a030c50dd8000495b024140c40f6000000480502478031400048050240d1d814600052014090340c0dd8000487e0240d03031600012014090365812180004805024620c4c56
  | 6, 4, 14 => 0x4805024020341e031c000495b0140905013604803024010345a031c12148050240203414700012014090341434d800049f401409030c5600012014090340c2b9800048050240c0c4c560001201409035130c580004809034821dc0f60001201409034247f1800014090340c258376048520140916046031c000ec050080d030826000000480502414205400048050240d208246
  | 6, 4, 15 => 0x120140931d3331580004805024c7208c5600012148099700d031800048050240d5540c6000120140905133315800048050240d0c4906000120240d0cc3103d800048050240d96c31600012014090c47c3158000480b0240d0cc316000120140905082315800048050240d968316000125d0090340c03d800048050247a0c4c56000122cc050240c315800048050240d8f4146
  | 6, 5, 0 => 0x1260c09034b703180004805034a9030106000050240d030c90dd8000480502402050136000120140997c0d031800048520240d1dc0f600012014090303197980004805034430c65d60003b148050080d0318000495b014093c41460014a048050241e031800048050240d8780c6000050240c620c50dd80004805024a8030c5600012148050240d091800000050080d0cc315
  | 6, 5, 1 => 0x480502413091400048050240d1687a600012014090343304d80004809034c70c40f6000120240d1dc9603d80004805024140c47c6000120152f118140c580004805025a30c47c6000120240d0503103d800014090503104c3760001202c09034140c5800048050240d030a7600012014093dc0c0c58000497401409034776000122cc050240c051800048050240d1680c6
  | 6, 5, 2 => 0x120140903456051800048090345a20c0f600012014090345b03d8000488d014090780c6000128ac050240d1dd800014091681e030376000120240d0315203d800048520140931cc5600012234090343121d800048050240d16c0c6000050080d0b80c0c58000140c0c4c504037600012014090780c31580004809034760300f600012014090345a1f18000485201409050c56
  | 6, 5, 3 => 0x1256c090fc0c209800048050241e03014600012014090345a21d800048050241e03031600012014090780c3d580004809034170c66260001201409034761dd80004983014090340c60001201409034c704d800014030240d0f00c60001256c050243109180004805024150303160001201409036611dd800048050240d0ccb1600012014090341404d80004a60014091d80c6
  | 6, 5, 4 => 0xb3014090340c0dd80004805024140ac13600012014090343149980004809031333140f6000050345a030100dd800048050240d050b16000120240c208c503d800048050240d36c8260000508c0d030430c5800048050240d3c41460001201409034f13d5800048090347703cc96000050240d030310dd800048050240d0318860001201409035521dd800048090340c34c0f6
  | 6, 5, 5 => 0x1256c520243f03180004805024821dcc560001201409036670c5800014092a00d03037600012014097140c0c580004a66014090340c60001201409036650318000001201409078175000120140903520031800048090340c990c960001201409034d31dd80001409034311f0376000050240d050820dd80004805025dd030316000050240d1e8310dd80004a63014090340c6
  | 6, 5, 6 => 0x1201409030139a18000480b0240d0c47760003b014020340c0c580004805024330c4c56000120d8050241e0318000495b014091681460001201409035a6031800048050240d0c42460001201409034145b58000497401409030c560001201409034f55b5800048520240c3140f600012148050240d36d8000000b0080d03031500012014094cc7731580004805280090345a6
  | 6, 5, 7 => 0x120240d0301303d800048050240c1e81360001202c090340c04d800048090340c9a40f6000120140903517051800048050240c0c6056000120240d1580c03d800048050252203031600012014098943131580004809034311dc0f6
  | 7, 0, 0 => 0x3b048050240d03013700005024020345803031700012014090340c9b43170000007c050240d03031600012014099b00d03031700012014090340c05c507000df048090340c0c40f700012014095200d03050700012014090340c0c66b70003b048050240d0c477700012014090340c0c47f7000120240d1680c0c40f700012014090340c04c10700000048050240d2a80c600000048050240d031a860026a048050240d0c4777
  | 7, 0, 1 => 0x1256c090340c0c40f70001201409030140c413700012014090340c03cc970000004805024c70c4c5600012014090340c134317000df048030240d03031700012014090343f1680c7000124ac300240d03031700012014090080d03057700012014094e40d1680c70001201409034460305770001201409034311de6e700012394050240d030317000120152f0340c0c41070000004805024140c4c5600012014091380d030317
  | 7, 0, 2 => 0xdf048050240d0301370001201409030190c4c57000120240d030315e80f700000048050240d0308160003b048050240d030b170001201409034140ac3170014a048050240d03082700270048050240d03031700012014090345a030137000df048050240d0c4777000129bc050240d0303170000004869014090340c600012014090345a0c4777000050240d0303115c377000120240d030430c40f700000048050240d04c776
  | 7, 0, 3 => 0x12014090780c500012014099c40d03031700012014090340c10c1370001256c050240d030137000120140d0303115c10700012014090340c0c5cd700000048050240d16814600012330050240c0c4c5700000048050240d168f560001201409034430c47770001256c050240d0c4777000120140d03031041f7700012024020340c0c40f7000120240d1180c0c40f700012014090340c188317000120152b0240d031107
  | 7, 0, 4 => 0x126f0050240d0303170014a04852014090340c700012014090080d0c4777000050240d0fc0c0c4377000129c8090340c0c40f70001201409034460c4777000b8048050580d03031700012014099340d03031700005025390340c0c437700012234050240d030827000df014030240d03031700000048050240c15cc5600012014090340c4ccc570012e04805024580303170001201409034315e877700012014090340c208c57
  | 7, 0, 5 => 0x50240d0303104c37700012014090340c0c67570001201409034e803031700012014090040d030317000000495b0243f03031600012014090340c0c668700012014099d00d03031700012014090080d03013700149048050240d03031700012014090345a03019700012014090340c0c40f7000120140b0240d030317000120140903446030137000120158d0240d0503170012e048050240d05031700012014090340c0c6737
  | 7, 0, 6 => 0x1201409034140c628700000048050240d03172600012014090303131410700012014090340c208377000128f8050240d0303170000004809030313140f600000048050240d36c316000120152b0240d05031700012014090340c4cc31700012014090340c0c47c700012330050240d1680c700012014090340c050827000120152f0344603031700012014090340c1ec31700012014090340c0c5ee700012014090340c1e8317
  | 7, 0, 7 => 0x12428050240d0303170000004805024311dcc5600012014090340c0c487700012014090040d03050700012014090340c0c645700000048050580d03031600012014090340c1400f7000126f0050240d0305070003b048050240c0c4c570001223452014090340c70000001409034140c43760000500c090080d030317000120240d20c0c0c40f700012014090345a0316d700012980050240d03031700012148050240d030c57
  | 7, 0, 8 => 0x12148050240d03037700000048090345a0300f6000050240d030190c437700012014091680c0c4c5700277048050240d03031700012148050240d0301470012e048050240d03057700012148050240d030317000120140d0303104276700012148050240d030f5700000048050240d03179600000048050240c04cc5600012014090340c0c4be700012234050240d05c31700012014030240d0305070015b13c050240d030317
  | 7, 0, 9 => 0x48050240c05013600012014090341402031700000048890240d0303160001256c050240c0c4c5700012014090340c2094b70003b048050240d1680c700012014090341705031700012014095200d050317000120152b0240d030577000cc014090340c0c437704805024029e00d03031800000048050240d030d7600012330050247503031700012014090345a03010700200048050240d0303170001201508024010340c7
  | 7, 0, 10 => 0x48cc0040d03031600012330050340c0c4107000120152b024e8030317000129e8050240d0303170001201409030315e8c5700012014090345805031700012148050240d030507000120140d030190c41070001201409034a903031700012014090340c0c619700012016790240d03031700000048050240d16877600012014a00240d0303170012e048090340c0c40f700000014090340c15c376000120140903446030857
  | 7, 0, 11 => 0x120167c0240d0303170012e048050240d03013700012014099ec0d030317000df048051540d030317000000240d0303103c37600000048050340c15c1060012e048050240d0c477700000048050242e0303160001256c050240c0503170001276052014090340c7000120152f0240d030887000b8048050240d03082700012014090080c0c4c57000124ac090340c0c40f700012014091180c0c4c570013e048050240d030317
  | 7, 0, 12 => 0x27d048050240d030317000120152b0240d03013700012014090340c0c534700000049bc014090340c600012014090345a0317a700012014090345a2dc0c700012014091180c050317000124bc890240d03031700000048050240d0309160003b014090340c0c4377000120152b0240d0c477700012014090340c20877700012016470240d030317000050240d030310403770001256c050240d1680c70014a048050240d030317
  | 7, 0, 13 => 0x50240d1680c0c437700000048050240d03082600012014090340c0cc31700000014090340c04c37600000048520240d0317a600012014090340c0c4c5700012014090345803057700012014090080d1680c700012014091681e030317000b804852014090340c70001201409034461680c70001260c050240d1680c70000001409034311dc37600012014090367f030317000b8014090340c0643170027e048050240d030317
  | 7, 0, 14 => 0x1251c050240c0c4c5700012015400240d03050700012014090340c0503170015b014090340c0c4377000120140968c0d03031700280014090340c0c4377000120140903031315c2700012148050240d03077700000048051b40d03031600012024010340c05c31700012014090340c0c54d7000120240d030170c40f700012025480340c0c40f70014a048050240d03050700000048050240d03133600012234050240d030317
  | 7, 0, 15 => 0x48051380d030316000050240d030315e837700012014095200d03013700012234050240d030507000122cc050240d03031700012014090040d050317000050240da040c0c437700012014095980d0303170001201409034170c47770001201409034c703031700012014090340c1dc96700012014095200d0c477700012014090340c0c437700012014090340c140c570001201409034140c40f700012014090340c5a0107
  | 7, 1, 0 => 0x12014090340c0c55d700000048050240d0309660001201409a080d030317000050240d031880c437700012014092a00d03031700012014090341910c317000120152f0240d03082700114048050240d03031700005024020340c0c4377000120140992c0d03031700012014090340c0c5717000050240d1180c0c437700000048050245a030c560001201409034140c48270000004852014090340c600012014090340c05c137
  | 7, 1, 1 => 0x12015080240d030317000120140d1180c0c410700012760050240d03031700012016840240d03031700283048050240c0c4c5700012428050240d05031700000048050240d2a40c6000120156f0340c0c410700012014090345a2a80c700012014090340c0c511700012015a50240d0303170012e048050240c0c4c5700012014090340c140377001f2048050240d03031700012014090340c20952700012014090340c050507
  | 7, 1, 2 => 0x12014590240d03031700000014090303131437600012148050240d1d80c700012148054bc090340c704805024020340c05c318048050240d1180c05c3180003b048050080d03031700012014090340c0c6857000120140903475030317000120240d0303103dcd700012014090340c0c54b70000500c0903458030317000120152b0240c0c4c5700012014099d00d03057700012014090341e03031700012148050240d050317
  | 7, 1, 3 => 0x120240d030312080f700012014090359903031700012024010340c0c40f700012014700240d03031700012016460240d030317000b8048050240d0303170001207c050240d0303170012e048050240d1680c700012014090080d0307370000004805024140c413600000048050240d13431600012014090340c20a87700012014090340c0c4e2700012014090340c0c686700012424050240d03031700000048050240d030c96
  | 7, 1, 4 => 0x12014090343f03082700012014094e40d0308270001201409034311dc0f700012014090340c0c54670001201409030170c4c5700012014095200c0c4c5700000014090345a03037600012014020340c10c31700012014090340c0c477700012330050240d030d7700000048050240d18831600012014099700d03031700000048050245a0780c60001200c090040d030317000120152b0240d1680c7001ce048050240d030317
  | 7, 1, 5 => 0x12014095200c05031700012148090340c0c40f700012014090355503017700012014096a40d03031700000048050240d03031600012014090340c990317000120140d030310416e700012234090340c05c3170001201409035650303170001201409034311dc7c700012014090040d03013700012014090343120877700012014090340c0c688700012014090340c04c0f70014a048050240d05031700012014090040d0c4777
  | 7, 1, 6 => 0x54ac090340c0c437700012014090343c0303170001214805025390340c70001201409034c70c4c5700000048050249503031600012014090345a03017700012234050240d05031700012014095200d1680c700000048050240d0c47c600000048050240d05082600012014090340c0c662700000048050240d1e83160001201409034140c4c5700000048b3014090340c600012014090340c14077700012014096b00d030317
  | 7, 1, 7 => 0x1201409034311dc96700000048050253903013600012014090340c06482704805024020040d0303180001201409034140c4f5700012148050240d030137000120240d0303103e19700000048050240d0305060012e048050340c0c410700000014090340c62037600012148050240d0c477700012016890240d0303170000004805024a80340c60001256c050240d36c317001c6048050240d03031700012148050240d0fc0c7
  | 7, 1, 8 => 0x4805024c4030316000120240d0303103cc9700012016890240d03050700000048050240d0314b6000000140d0303104037600012014090340c0c552700000048050240d0780c600012015d10240d03031700000048520140903414600012330050240d0308270001201409034760303170000004805420090340c6000120152f0240d03031700012148050240d030da7000120152b0340c0c41070001201409034140c4377
  | 7, 1, 9 => 0x120140903031208c57000120240d030313140f70001233052014090340c70014a048050240d0c477700012014090040c0c4c570001201409030313140f70028a048050240d03031700012148050240d0301970000000012014090501350001256c090343f0303170001201409034140c4507000050240d030170c43770001256c050243f0303170003b048050242e03031700005025480340c0c43770014a048090340c0c40f7
  | 7, 1, 10 => 0x120240d030313d40f70001201409034311dcc5700012014099340d1680c70003b048050240d03082700012504050240d030317000000495b014090503160001201409035d203031700012014090340c0c687700012234090340c0c40f700012014090341905c31700012014090340c15c3770014a048050240d03013700000048090340c2080f60001201409031330c4c5700000048300240d03031600012014090fc46030317
  | 7, 1, 11 => 0x2e0050240d06431600012014090343f03031700000048520240d0300f600012014094e40d03031700012014090345a03082700012148050240c0c4c5700012234050240d030137000000480502446050316000120240d0303103c37700000048050240d5940c600012014090040d1680c700012234050240d0c477700012014090340c04cc5700012014090345a0300f700000048050240d208776000120240d030140c40f7
  | 7, 1, 12 => 0x28b048050240d03031700012014097900d0303170001256c050240d030827000120240d030311400f70001201409034311dc37700012014090340c0501370003b04852014090340c700012014094e40d1e831700012014090345603031700000048050240d0cc3160001201409034140c47770001201409034313d4777000120140968c0d0c4777000120264b0340c0c40f70000004974014090340c6000050240d030310ddb57
  | 7, 1, 13 => 0x12014095200d0308170001201409034f10301470001201409034f103031700012148050240d1680c700000048050240d05031600012014090343f030507000120152f0240d41431700012014094e40d03050700012014090340c36831700012014092a00d0fc0c700012014090340c0c5e97000122cc050240d03013700000048520140903477600012014090340c964317000120152b0240d10c31700012330050240d134317
  | 7, 1, 14 => 0x48050240d03152600012014090345a05c31700012684050240d030317000050240d030312083770000500c090340c0c437700000048050240d1d80c6000050240d030310de75700005024010340c0c437700012014090342e03031700012014090343114077700012014090080d03082700000048050240d31c31600000048050240d1dc966000b8048050240d030577000120140903446030827000050240d0303103c377
  | 7, 1, 15 => 0x12014090340c0c5fb70001214805024020340c700012014090344503050700012148050240d1180c70001260c52014090340c7000054bc470240d03031700000048050240d030d3600012330050240d03031700012148050240d0317a700000048050240d05050604805024020340c05031800012014090340c06431700000048090340c03cc960014a048050240c0c4c57001f2048050240d0301370001256c52014090340c7
  | 7, 2, 0 => 0x12874050240d03031700012330050240d03050700012014090340c0c68d700012014230240d0303170014a048050240d1680c700012014090340c06450700000048050240c4ccc5600012234050240c0c4c57000120240d030311dc0f70001201409034a903043700000048050240c208c5600052014090340c0c4377000120168c0240d03031700012014090340c0c42470001201409034311dce2700012014090340c0c56d7
  | 7, 2, 1 => 0x12014090355503031700012234050240d1680c70003b048050240d030317000000485201409030c5600012014090345a030c5700012014090340c04c777000120140931c0c0c4c5700277048050340c0c410700000048054bc4603031600000048090340c0c40f6000120240d032640c40f7000000480b0240d0303160001201409030140c4c570001201409030313d4c570001201409a3c0d0303170028e048050240d030317
  | 7, 2, 2 => 0x3b048050240d030507000000488d0240d05c3160001201409035f803031700012014090345a03014700012014090345a03031700012014090345a030f570014a014090340c0c437700000048090340c1400f600000048050240d030136000120140903031140c5700000048050240d1580c600012a40050240d03031700012014090340c0c4d0700000048050240d0c4776000120152f0240d030577000120140903031315717
  | 7, 2, 3 => 0x14090340c2083760001214869014090340c7000050240d0303131437700012014090303131589700000048050240d1407760001260c8d014090340c700012014090340ca443170000004805025480503160001256c050240d03031700005500090340c0c437700012014090343f05031700000048050240d030b1600012a00050240d03031700012014094e40d05031700000048050240d3c40c600000048055000d030576
  | 7, 2, 4 => 0x1256c050240d030507000050240d030140c4377000050240d030313d437700012014090340c620317048050240d0fc0c06431800012014090080d0303170001201409034460303170001260c050240d03031700012015a50240d1680c700012014090340c36c317000df048050240d0305070001201409034140c413700012014090345a03050700000048050240d1681760001201409034b70303170008d014090340c0c4377
  | 7, 2, 5 => 0x12015d60240d030317000120140903419050317000128a8050240d03031700000048050240d03085600000048050240d45c0c600012014090303131546700012014090340c05c82700012014095200d03082700000148050240d0303760001201409030311dcc5700000048050240d0316d600012014099e00d03031700012014090345a0780c700012014090340c10c5070001201409034f105031700012014090340c0c6927
  | 7, 2, 6 => 0x12014098e00d0303170001251c050240d030317000120240d0303104c0f700000048050240d5540c600012014090340c0ac31700012148050240d0301770001214805025480340c700012014090345a0307770001201409034140c424700012024010343f030317000120140903483030317000120240d0fc0c0c40f700012025390340c0c40f700000048050240c0c4c5600012330050240d05031700293048050240d030317
  | 7, 2, 7 => 0x283048050240d030317000050240d030311dc3770001201409036590c47770003b048050240d050317000121a4050240d03031700012014090345603013700012014090343104c7770001201409036570303170000004809034140c40f600012014090343f03013700000048050240d1680c600012014094e40d03013700012148050240d03179700012014090343f0c477700012014094e40d0c47770003b048050240d0cc317
  | 7, 2, 8 => 0x1256c050240d05031700000048050240d3c414600012014090340c0c695700000014090340c0c437604805024020343f030318000120240d0303103dfb700000048050240d03188600000048050240d03080600012014090040d03082700000048050241e0303160000004983014090340c600012014090340c2080f700012014090340c20a73700012014090345a05031700000048050240d050136000120140903694030317
  | 7, 2, 9 => 0x12014090340c0203170003b048090340c0c40f700012014090fc0c0c4c570003b0480b0240d03031700012014094e40c0c4c5700012014090340c05c31700012014095200d03031700012148050240d0308270001214805024010340c700012014090080d05031700012148050240d0300f70001201409034140c57a700012014099300d03031704805024010340c05031800012014091604603031700012014470240d030317
  | 7, 2, 10 => 0x48090340c04c0f600012014090340c0c579700012014090303104cc5700000048050240d0307360000004809034311dc0f6000000ec050080d03031600000048050240d0c42460001298052014090340c70001256c050240d030d37049a1014090080d03031800012874050240d0c4777
  | 8, 0, 0 => 0x12014090340c0c5812014090340c0c47772e012014090340c0c5c12014090340c0c450700012148050240d031812014090340c0c4377048050240d030140c5c12014090340c0c4f570488d014090340c0c5c00048050240d030826048050240d03031315d4a048050240d03031704852014090340c0c5c12014090340c0c482704805024010340c0c5c12014090340c0c40f7
  | 8, 0, 1 => 0x48050240d1180c0c5c12014090340c0c57a70495b014090340c0c5c12014090345a03031700012014090340c04d800048050240d0c47760ec12014090340c0c5c00048090340c0c40f6048cc014090340c0c5c12014090340c0643170001201409034140c5812014090340c0c4137048050240d0fc0c0c5c12014094e40d030317048054bc090340c0c5c00048050240d030506
  | 8, 0, 2 => 0x48050240d030170c5c12014095200d030317000050240d030310dd800048050240d1680c6000120140903031315812014090080d030317
  | 9, 0, 0 => 0x48050240d030316
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 44
  | 4 => 54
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
  | 0, 0 => 0xf000000000000001effc0007ffe000000f0001effc00000000003ff0000000000007fe0000000f001fe
  | 0, 1 => 0x3fff8001fffc7e000000f0380ff81ff0f078f079feffc0007fe00ffc00f80000003ff07fe1f000000001e0
  | 0, 2 => 0xf0000079e0003ff00781e00000f601ff00000f001fec0000ce0199ffffff8000000000f801ffffc00f801e0
  | 0, 3 => 0xfffff000000c0000fe01ffc0000f800000000006001fc00000601ff0007e00781e0f078f000000007807fe1f
  | 0, 4 => 0xf0000ff81e000000f001feffc000fffe1fffff0ffe010f3fff000000007e00781e00000f001e0c0000ce0180
  | 0, 5 => 0xf0000079e0f0380ff801f0f07ef079fe003ff00001e00000f0000000000f0001ec0000ce00193fc0001ffe0
  | 0, 6 => 0x7ffffffc00fffffffffff07fe00c0000f801fe0f078f0781efff80000000cc866ce65990f00007ffe0
  | 0, 7 => 0xf00000781e0003ff06001f00000f001ffcf87ef80000ffffffffe1fc000007ffe0c00000601e03ffff01fe00
  | 0, 8 => 0xf03fff800000038007801fcf87ef879fec0000fe001f0007800781efffff0ffe010f07ef0781ec0000fe019f
  | 0, 9 => 0xfff80f800000038007fe1f0f0780079fe0006607fe19cc866000000ffc7ef879fec0000fe01f90f078f079e0
  | 0, 10 => 0x66066419cf078fe79ff003ff07fe00003fff000000000000001effc66cffff90fc7f0781ffcc866c80000
  | 0, 11 => 0xff060cff9f9cf87efe7de00f078c079fef0380f801e00f07ef879ffcf87efe7dffffc000781e0f0380f80000
  | 0, 12 => 0xc0000cfff99c0000cfffffffc000001e0ffc7ef80000ffffff801ff0f078f001feffc7ff801e0cf078fe0199
  | 0, 13 => 0xf0380cf81ff0c066c00000003ff07801f0f3870879e100c07f007fecf000ce79f9ffc66c80000cc860ce6599
  | 0, 14 => 0xf0f870f8601f0000cf81f9f03800781ff0007f07ffff00066000000000000001fe003ff007800ffc000079e0
  | 0, 15 => 0xfc7f07ffffffc00007800c0000060199f03800f80010c078c0799e0c060f061feffc66f80000f0000ff81ff
  | 1, 0 => 0xf0fffff861f00380f801ff00000060019f0000cf81e00f3fff879ff33799319a66cc060ce61993ffff31fe66
  | 1, 1 => 0xc0066c80000f0380f8001effc78f7fffe0f07ef079fec0000c8000000000fffe00f000007ffe0c0066ce6599
  | 1, 2 => 0xc0000ff81ffc08060e0401f0380ff81e0cc866ce6580ffc66ce65990ffff307e06cc866c86198f0f870f87e1
  | 1, 3 => 0xfc0007fffff0066cffff9ffc00078000337ff319a660007e07fe1e0007e07fe1fc00000e00010038007801f
  | 1, 4 => 0xc0000cf81ffc0000ce6599f0380ff8000f03ff000000c0000fe0199ffc66c879f80007e07fe190f3fff079fe
  | 1, 5 => 0xf0000f781ff0007ef8001f0f07800781e0000007ffe000066f801ff0007e067c1fcc87ece7d9ffc866cfe5f9
  | 1, 6 => 0xcf800067de0ffc78ffffff0007e067c1fc03fff80000ffc00cffff9003ffffffe0cc866ce6419f00000781ff
  | 1, 7 => 0x38007fe00ffc00ffffff3fffff1fffefc866cffff90f078f0001ef0f870879fef0c7808781effffff879fe
  | 1, 8 => 0xfc7ff07ffe0000007fe190fc7f007e00f0380f801fe0ff80f87e1f00000c80019000600660190006607fe1f
  | 1, 9 => 0xc0000fe01ffcf078f80000003ff01fe06fffff07ffff33f9f319e66f0380f87e0000066c80019f0f81078600
  | 1, 10 => 0xcc866066599ffc0007fff9f0c78f7861ec0000f601ffcc800ce6599ffc00fffe1ff0000fe01ff0fffff87e1f
  | 1, 11 => 0xfffffffffe0cc060ce01990fffff8001f003ff0780000f000f079fe0f060c079f8c0000ce01ffffc66cfff99
  | 1, 12 => 0xc3419ce1b99cf800fe7dfffff8007ffff0038107ffff0007e07fe00f0c00078600003ff300006ffc00f801ff
  | 1, 13 => 0xfc7f007e1fff078fff9ff0f07ef00000cc800fe65ff00000c60199f00000781e00000006641900380f781ff
  | 1, 14 => 0xf03800781e03ffff07fe010c060c0619800000f781ffccb99366586ffff8f80000cc866fe65fff0380f80000
  | 1, 15 => 0xcc800c80000fffffc80000fff87ff87e1c0000ff81ff0006606641fcc800ce0199cf80007ffe0ffc66cffe19
  | 2, 0 => 0xffffffe01ffcf078f879fe00078f079fe00000078019ffc7e07ffff0ffff007e00ffc7ff87fe000066f001fe
  | 2, 1 => 0xf0f810f8601cc060c86198f000007fe00cc800ce6580cc800ce0199ffc00f7fffeffc78f00000cc866cfff99
  | 2, 2 => 0x3f7f9f1fbfef007f0781e0cfbfff80000ffffff801fe0f060f079fecc866c99a66003ffffffff0c066c66599
  | 2, 3 => 0xfffe6f80000f0000ff81f9003ff0001e0003fff801ff0f07ef079ff3c7e1c1e398c0000cf8199cf87efe7c1f
  | 2, 4 => 0xcf878fe7dfff3f9f0f9e01ffc60cffff9cc060fe61ff30f8701860000380f001feff3f80ff801c0000ce01f9
  | 2, 5 => 0xf03fffffffffffffff81ffcf87efe7d9fffc00ff87e10f3fff7ffffcc000ce61990fc7f007fe00f078f879ff
  | 2, 6 => 0xcf87ece7dff0fc7f007e00ffffff000000007f000000cfc7fce7f990f0780079e0cf87efe65990f078f079f8
  | 2, 7 => 0x6607fffffffffff81e0003fff0001f0f479f07bfef0380ff81ffcc866cfff9ffcbe6ffe5ffcf87efe65ff
  | 2, 8 => 0xffc7f07ffe00fc00007e000f3ff000000f0380ff81ff0007806781f00399019a06ffc7807fffeccbffcfff9f
  | 2, 9 => 0xffc0007ffe0ffc66cfffff0fc7f000000ffffffe7dff33799300000ffffffe6599ffffff879e0ff3f8fff9ff
  | 2, 10 => 0xcc87fce6599f0000ce0199cf866ce7df9f0380ff81ffffc0007ffe03038031806600060f061fe0007f067e19
  | 2, 11 => 0xcc866ce7dff003ff07ffff0000007fe1f00078f001fefff80ffffffffc00f801e0fff99f99be6cc87ecfff9f
  | 2, 12 => 0xcc866ce7f99fc3e0ffe1ff0f07ef67dff0039907fe06ffc000fffe0ffc6607ffe0cf866cffff9ff00007ffe0
  | 2, 13 => 0xfff80ff81fff0000f801e0307810182000f87ef07dfef0f870f8600fff99f8000033781318260ffc66fe65f9
  | 2, 14 => 0x7ffffffc66ce7df9ffc00cfffe0fff9937ffe60f3ff07ffffcc866ce01990f078007800cf87effffff
  | 2, 15 => 0xf078f679ffcc866cffe00cf866fe65f93f7f9f079feff87efffdffcc80006658000399300006cc866fe6599
  | 3, 0 => 0xc0000c80198003ff067c1ff03870f8601cfc7fce6599ffc7effffffcc866ce7d990039930001f003ff07fe1f
  | 3, 1 => 0xf0f870f8601003e607fe1f003fff7ffffcc866cfe5ff0007807fe1ef0f800f86010c866006400cc866cfffff
  | 3, 2 => 0xffc66fffff9c03fffffffff0380ffffff0f078f879feffc66f800003379930006603799301a0600066067c19
  | 3, 3 => 0xf066067df9cfc7fcfffff0c078f079fecc866c80198003ff07fe1fcc866cffff900380000000f0380ff81ff
  | 3, 4 => 0x33799f19bfecfc7ffe7fffcfbfffffffff0380ff819ff0f87ff87ff003f901fa1efffff07ffe0ffffffffe00
  | 3, 5 => 0xffc7efe7dff3ffff300000f0f870f861ff0380ffffff33799319a0600399000006ff3f8ff81ff3379937ffff
  | 3, 6 => 0x66066419ffc00c8000000000066599ffc00ce0199cc87efe659fffc66cffff9fff80ffffe00fc7ff079fe
  | 3, 7 => 0xfc866cf81e0ffc0007e5e00f3fff7fe1fffc66cfffe0c0806080000f0b860f84010f07ef7ffffffc66cfe5f9
  | 3, 8 => 0xf0380ff81fffffffff801ff0f80ff87ff334003000600ffff07fe1f0007f007e0030380f181feccc67ce6799
  | 3, 9 => 0xfcc66ce6599ffffff8001f003fff800000fc78f079feffc66ffffff0f078f07800ffffff800000006607fe1f
  | 3, 10 => 0x3803000060f078f7fffecfc7fc87e0000066066599c0380ff81fff0380fe0199f03ffff81ff03399319a66
  | 3, 11 => 0xc0806ce05990f000f001fef0781ff83ff0fc7f07fe01f0f870ffe01f0380ff87ff33799019a66fffffcfffff
  | 3, 12 => 0x6607e419cf87effffffcf87ece7d99ff3f8f800000f078f079feffc66cf81f9cfc66ce7f990f078f079fe
  | 3, 13 => 0x7e000000000000001e000000f80000f0c060f860100000f079feffc7efffffe00c07000600ffc66ffffff
  | 3, 14 => 0xf000f001e00c060f001fecc866f801feffc7fcffff9fc866fe65f9ffffffe01990f3f8f7f9ffffc66f801e0
  | 3, 15 => 0xfcbfff80000f0380f781ffffc00f87fe0cc8660e640100380f8001f30781078601ffc66ce65f9ffc78f879fe
  | 4, 0 => 0x381018200ffffff800000f87e007c0000000007e00f0fff0f8601ffc0007ff80ffc00f801e0ffffff8781e
  | 4, 1 => 0xcc866ce659ffcc66cfe7990c000f061fe00066000019303803000000f066c7fff9303803781ff00078f0781e
  | 4, 2 => 0xf07ef66419fff9937ffe0cf87efe01ff003fff8001fcc87ec8000033799318066ffc0007ffe000078f001fe
  | 4, 3 => 0xcc866c80019cf866fe7dfffff870fffe10f078f079fecc866ce6599cf87efe7dff00078f0001effffff80000
  | 4, 4 => 0x33799019a00ffc0007ffe00fc78f07ffeffc7effffe000380f7801fcc866c864000fc7f007800fff81f983e0
  | 4, 5 => 0x33780319a66000660000000000007ffff0039937ffffffc060fffe1ffff8ffffffcf87ef67dff00000c00198
  | 4, 6 => 0xfff8037ffe60c066c8619900399000000000780079fe30799318206ffc66cffff800066060019cc866ce0401
  | 4, 7 => 0xf000f079e0fffff07fe1fcc866ce65f9cc866ce65f900381000000ffc7ecfffff3f3f8f1f9fefcb80ffe5ff
  | 4, 8 => 0xcc80007ff80f0fff0ffe1f00387078601ffc00ffffe0ffc000001e0f03803781e60f3f9f079fe0f078f079fe
  | 4, 9 => 0x33398319866cf87efe79ffffbfefffdffff380fff9fff03ffff81ffff3fff80000003fff8001ff0380ff81f9
  | 4, 10 => 0xf0000f781fe0f07ff079fecc866cfe5990f078f06198ffc66000000f0ffff8001f30380018000ff866cffdf9
  | 4, 11 => 0xfc866ffe5ff0fc7f007e00f0c00080000fc80007e5e00f078f0799e0f000f001fefcfe7cfe799cf87efe7df9
  | 4, 12 => 0xf078f079feffc66cffff9cc87ece6599ccbfffe659ffff8107ffe000387080001cc8060e6581fffe6ffffff
  | 4, 13 => 0xfff80ff81fff0f8708000000078000000ccbe6cfe59f00000019a66fffffff8601c0066ce019903419001a00
  | 4, 14 => 0xffffff801e0ffc00f800000000007ffe0f03e6ffe5ff03018301866003fffffe1fff3f8f879fefffffffe5ff
  | 4, 15 => 0xf0000000000ffffffe6580fffffffffffccbffce6599ff00007f9e0ffc60c7fff80c3ffc7ff9f00000000000
  | 5, 0 => 0x33400019a600fc00000000000000079feccbffc80000ffffff87e00ff078f7f9fe0f078f7ffffffc0007ffff
  | 5, 1 => 0x3e607e41ffffffffff9f0000000001fff3fffffffffffffffffffffffffffffeccbffcffe1f000000781ff
  | 5, 2 => 0xf0f870fffffcf878f67dfefffffffffff000000786010f000000000fffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd51aafc0155801aa5ea8bfffe55a7ffead51aafea9ffffe55a55740aafff5d5615aae5507feaad51aafea9ff
  | 0, 1 => 0x1aa580015ffffffd5755f53aaffa9ff5f178f2f9feffe55a7ffeaffffffd5755aafff5ffebf55000a2a9ea
  | 0, 2 => 0x5f050a2f9eaaafff5ffebfd51aafea9ff55128f2a9fec40a2ce2199ffffffd5755551aafaa9ff55000a00140
  | 0, 3 => 0xffffffd5755d51aafea9ffd51aafc0155801aa5ea8bfd51aafea9ffaafff5ffebf5f178f05154aafff5ffebf
  | 0, 4 => 0xf53aaffa9fff53aaffa9ffffed7afffebaaed70d5601ffffffd57558a9fe5efcbf55128f2a9fec40a2ce2199
  | 0, 5 => 0xffe55a7ffeaf53aaffa9ffdf9fefefdffaafff5ffebf55128f0015455128f2a9fec40a2ce21997fe55a3ffea
  | 0, 6 => 0x2a8aafffffffffffaae55055600d51aafea9ff5f178f2f9feffffffd5755cc8e6ce6599ffe55a7ffea
  | 0, 7 => 0xf5200a7a9eaaafff5ffebf551aafaa9ffdf9fefc5555fffffffffffffe55a7ffead5000a6a9ea2ae55015600
  | 0, 8 => 0xffffffd5755a03aa5fa8bfdf9fefefdffd51aafea9ff0a17852f8be2ae55015600df9fefefdffd51aafea9ff
  | 0, 9 => 0xffffffd5755aafff5ffebf5f178f2f9feaaef74ffebbcc8e6cc4511fffffffffffd51aafea9ff5f178f2f9fe
  | 0, 10 => 0x888e64e6499df1fafef9ffaafff5ffebfffffffd57550012852a8beffef7effffb0ac5502feaacc8e6cc4511
  | 0, 11 => 0xff2f2eff9fbdf9fefefdff5f178f2f9fef53aaffa9ff5f1fafaf9ffdf9fefefdffffe55a7ffeaf53aafd0155
  | 0, 12 => 0xeeef7cfffbbc40a2cea9bbffe55a7ffeaffffffd5755551aaf801555f178f2f9fe55000a00140df1fafe71dd
  | 0, 13 => 0xf53aaffa9ffcc8e6cc4511aafff5ffebf5f0d2aaf9eb55d2df2affedf0f2eef9fbffef7ed5751cc8e6ce6599
  | 0, 14 => 0xa0e870d0601f52a2efa9fbf53aaffa9ff0000002a8aa888e64c441155128f2a9feaafff5ffebfffe55a7ffea
  | 0, 15 => 0xac5502feaaffe55a7ffeac40a2ce2199a02820d00014e178d2f9be5d168f2e9feffffffd5755f53aaffa9ff
  | 1, 0 => 0xa0faf5d0615551aafaa9ff800a24e2099f52a2efa9fb5f1fafaf9ff33719319a66cc0e2ce61993bf5d31de66
  | 1, 1 => 0xcc8e6cc4511f53aaffa9fffff7df7fffefffffffffffc40a2cc0111aae5507feaaffe55a7ffeacc8e6ce6599
  | 1, 2 => 0xf53aaffa9ff808860c0401f53aaffa9ffcc8e6ce6599ffef7ef77d90ad5d105604cc8e6ce6599a0e870d0601
  | 1, 3 => 0x2a8aaffef7effffbffe55a7ffea33719319a66aafff5ffebfaafff5ffebf800820c0001aafff5ffebf
  | 1, 4 => 0xc40a2cea9bbc40a2ce2199f53aaffa9ffffffffd5755d51aafe21ddffef7effffbaafff5ffebffffffffffff
  | 1, 5 => 0xf53aaffa9ff001aa5800155f178f2f9feffe55a7ffea551aafaa9ff8a9fe5efcbfce9fedefdbffdae6efedfb
  | 1, 6 => 0xdf854a6fdeafffffffffffaafff5ffebfffffffd5755ffef7effffb001aa5aa8bfcc8e6ce6599f53aaffa9ff
  | 1, 7 => 0xaafff5ffebf55000a2a9ea7ff7df3fffeffef7effffb5f178f2f9fea0e870faeab0a17852f8befffffffffff
  | 1, 8 => 0x5fd7df2fffeaaef74ffebb0ac55005600f53aaffa9ff0adff585615000a2480011880e24e6099aafff5ffebf
  | 1, 9 => 0xd51aafea9ffdf1fafc51552af5d11de26fffffffffff33f1d319e66f53aafd0155000a2480011a0e05050600
  | 1, 10 => 0xcc8e6ce6599ffef7effffba0f2d550614d51aafea9ffcc8e6ce659955000a2a9ead51aafea9ff0adff585615
  | 1, 11 => 0xfffffffffffcc0e2ce6199001aa580015aafff5ffebf5f178f2f9fe5f070e2f9fad51aafea9ffffef7effffb
  | 1, 12 => 0xc64b3ce3399df9fefefdfffffffffffff0000002a8aaaafff5ffebfa0e050506000010810000455000a00140
  | 1, 13 => 0xac55005600ff3fafff9ffffffffd5755dd9eefeedffc40a2ce2199ffe55a7ffea888e64e6499f53aaffa9ff
  | 1, 14 => 0xf53aaffa9ff2ae550156004c060c26198f53aaffa9ffcc94c96658cffffffd5755dd9eefeedffffffffd5755
  | 1, 15 => 0xcc8e6cc4511ffffffd5755f5e87ad0741d51aafea9ff889ee5eecbfcc8e6ce6599ffe55a7ffeaffef7effffb
  | 2, 0 => 0xfffffffffffdf1fafef9ff5f178f2f9fea02a24fa8bbfffffffffff0ac550056005fc55a05740dd9eefeedff
  | 2, 1 => 0x20601010200cc0e2ce6199ffe55a7ffeacc8e6ce6599c40a2ce2199fff7df7fffefff7df55754eeef7cfffbb
  | 2, 2 => 0x7f779f3fbfef5200a7a9eaffffffd5755fffffffffff5f178f2f9fecc8e6cccd33001aa5aa8bfcc8e6ce6599
  | 2, 3 => 0xffffffd5755f53aaffa9ffaafff5d5615001aa5800155f1fafaf9ff6c661c36398e42a2cfa9bbdf9fefefdff
  | 2, 4 => 0xdf9fefefdffa2e970d1601ffef7effffbdd1eafee9ff20e05010600f53aaffa9ffaa2d20d5001d50a2eea9fb
  | 2, 5 => 0xffffffffffffffffffffffdf9fefefdff55000a00140fffffffffffcc0e2ce61990ac550056005f1fafaf9ff
  | 2, 6 => 0xdf9fefefdff0ac55005600ffffffd575500000000000cecf7ce77995f178f2f9fedf9fefe75dd5f178f2f9fe
  | 2, 7 => 0x888e64eecbbfffffffffff001aa5800155f579f2fbfefffffffffffcc8e6ceedbbfdbeeffedffdf9fefefdff
  | 2, 8 => 0xffe55a7ffea0ac55005600ffffffd5755f53aaffa9ff8a1fa5ef8bf22719119a26fff7df7fffeeefffdfffbf
  | 2, 9 => 0xffe55a7ffeaffef7effffb0ac55005600fffffffffff33719311244fffffff77ddfffffffffffff3fafff9ff
  | 2, 10 => 0xcc8e6ce6599f52a2ef21d9df8f6eefdfbf53aaffa9ffffe55a7ffea313083188665d168f2e9fe8acf74e7699
  | 2, 11 => 0xcc8e6ceedbbaafff5ffebf0000002a8aa55128f2a9fefffffffffff55000a0014077719b19b66eefffdfffbf
  | 2, 12 => 0xcc8e6ce6599fd3eaffe9ffdf9fefefdffaaf5d17feaeffe55a7ffeaffef7effffbffef7effffbffe55a7ffea
  | 2, 13 => 0xf53aaffa9ff55000a00140206010102005f97cf2fdfea0e870d060177719b1134431601210240dd8e6ee65d9
  | 2, 14 => 0x2a8aaffef7effffbffef7effffbfff5db7ffeefffffffffffcc8e6ce65990a050005000fffffffffff
  | 2, 15 => 0xdf1fafef9ffeeef7cfffbbdd8e6ee65d97f779f3fbfeffbfefffdffcc84486658800108100004dd9eefe65dd
  | 3, 0 => 0xc40a2ce2199aafff5ffebfa0e870d0601cecf7ce7799fffffffffffce8f6cefdbb00108100004aafff5ffebf
  | 3, 1 => 0xa0e870d0601aafff5ffebffffffffffffcc8e6ceedbbaaf7d57febea0e870d060108844004400cc8e6ceedbb
  | 3, 2 => 0xffef7effffbffffffffffffffffffffff5f178f2f9fedd8e6ec455111108300044025191012048a8f64efcbb
  | 3, 3 => 0xdf8f6eefdfbcecf7ceffbb5f178f2f9fecc8e6ce6599aafff5ffebfcc8e6ceedbba03aa5d0015f53aaffa9ff
  | 3, 4 => 0x77739f3bbfedfdfffeffffffffffffffff53aaffa9fff5fafffafff2a77953fabeffffffffffffffffffffff
  | 3, 5 => 0xdf9fefefdff3bf5d315644a0e870d0601f53aaffa9ff33719319a6600108100004ff3fafff9ff3371933baee
  | 3, 6 => 0xaaef74f7699ffef7ed575100000022088ffef7ef77d9cc9eede659dffef7effffbfffffffffff5fd7df2fffe
  | 3, 7 => 0xfdae6efedfbffe55a7ffeafffffffffffffef7effffb808860c0401a0a860d0401fffffffffffffef7effffb
  | 3, 8 => 0xf53aaffa9ffffffffffffff5fafffafff11000200040aafff5ffebf0ac5500560075328f3a9feccce7ce6799
  | 3, 9 => 0xcc8e6ce6599ffffffd5755001aa5800155f178f2f9fedd8e6eeedfb5f178f2f9feffffffd5755888e64eecbb
  | 3, 10 => 0x108100004fff7df7fffececf7cc5711888e64e6499f53aaffa9fff53aaff21ddfffffffffff33719319a66
  | 3, 11 => 0xc48a6ce259955128f2a9fef57abffabff0ac55005600a0e870d0601f53aaffa9ff33719319a66fffffffffff
  | 3, 12 => 0xa8ae64fecbbdf9fefefdffce8f6ce7599ff3fafd51555f178f2f9feffef7effffbcecf7ce77995f178f2f9fe
  | 3, 13 => 0x8a9fe5c54150000000000000000000000a0e870d060155128f2a9fefffffffffff00c05000600fffffffffff
  | 3, 14 => 0x55000a001405d168f2e9fedd9eefeedffffef7effffbdd8e6ee65d9fffffff77ddff3fafff9ffdd8e6ec4551
  | 3, 15 => 0xffffffd5755f53aaffa9ff55000a00140888c60c4401001aa58001520601010200dd8e6ee65d95f178f2f9fe
  | 4, 0 => 0x20601010200ffffffd57550a85400540000000000000a0e870d0601ffe55a7ffea55000a00140fffffffffff
  | 4, 1 => 0xcc8e6ce6599ecee7cf67995d168f2e9fe000a248001131308310044ffef7effffb3130833a8ee5f178f2f9fe
  | 4, 2 => 0xdf9fefe75ddfff5db7ffeedf9fefefdff001aa580015ce9fedc551533719319a66ffe55a7ffea5f178f2f9fe
  | 4, 3 => 0xcc8e6cc4511df9fefefdffffed7afffebfff7df7fffeeeef7cf7799df9fefefdff00128500014ffffffd5755
  | 4, 4 => 0x22611011200ffe55a7ffea5fd7df2fffeffffffffffff53aaffa9ffcc8e6cc45110ac5500560075601a10340
  | 4, 5 => 0x33719319a66aaef74d56110000002a8aa0010812a8aeffed7afffebfffffffffffdf9fefefdff44020c22198
  | 4, 6 => 0xfff5db7ffee4c0e2ca6199227191112045f178f2f9fe20709110204ffef7effffb888e64e6499cc8e6cc4511
  | 4, 7 => 0x5f178f2f9fefffffffffffdd8e6eeedfbcc8e6ce659900000000000fffffffffff7f378f3f9fefdbeeffedff
  | 4, 8 => 0xeee5587ffaaaafff5ffebfa0e870d0601ffe55a7ffea55000a00140f5308b7a9ee5f178f2f9fe5f178f2f9fe
  | 4, 9 => 0x33318319866df9fefefdffffbfefffdffff3fafff9fff53aaffa9ffffffffd5755001aa580015f53aaffa9ff
  | 4, 10 => 0xf5328f7a9fe5f178f2f9feecae6cfedbb5f178f271dcffef7ed5751001aa58001520200010000ffaf6effdfb
  | 4, 11 => 0xfdbeeffedff0ac5500560000000000000fda44a7edea5f178f2f9fe5f178f2f9feecee7cf6799df9fefefdff
  | 4, 12 => 0x5f178f2f9feffef7effffbce9fede759dcc9eede659dffe55a7ffea00082080001cc8c68e6589fffffffffff
  | 4, 13 => 0xfffffffffffa0e870d06010a178505014ecbeedfedbf00000008822ffffffd5755c40a2ce219902411001200
  | 4, 14 => 0xffffffd575555000a001400000002a8aafdbeeffedff13118309866aafff5ffebfff3fafff9fffffffffffff
  | 4, 15 => 0xf5200a50140fffffff77ddfffffffffffeefffdf779dff250a7f9eaffe75e7fffaeefffdfffbfaae55055600
  | 5, 0 => 0x33611219a62000000000000000002a8aaeefffdd5715ffffffd5755ff378f7f9fe5f178f2f9feffe55a7ffea
  | 5, 1 => 0xa8bee5fecbffffffffffff00000000000fffffffffffffffffffffffffffffffffeefffdfffbf0000002a8aa
  | 5, 2 => 0xa0e870faeabdf97cf6fdfefffffffffff000000000005f050a05140fffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 662 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 662 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 662 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 662 then wireAt i else 0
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
  | 5 => 21
  | 6 => 144
  | 7 => 58
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xee830261e83fa9bbd214e2d1bebdf706881d8a716db0b32663fc8bb560be840f541f25c852044c1b4bfd552c407261223efc0feb3a29dd122c79a9c229eadfe32901dcb12894c99928440bba2259b25420761ba1
  | 6, 0 => 0x5dd275755c29e2115b69e4945b4dc5895b26e35c59ba999652b7de0e4f99b7914ddb20e94afcadc347a969a647989971476ee9434769244143a5743a41f6b0003f592e863ea34f7a3e51fe3b3dc2acb83d7b1e3a3d2c4ded38d4e1af37698972355702dd30d8d6f3302b94062f364e4c2ea6c05d2e80e4e22e51f46b2e346ced2ad006ef27ded55725319398218bc2082014b8841e7df9bb1c4478291bbefd001b8989a619b9c86818c510ff16b85f721398b10a12e60875106d9edf1050454c0eccb7400bd1e2910ae213d90a9cf5a10a5e03e80a0a8943099008e70709f9e606aa9b83062f755a056b50630524aa2c049ee73e031b0e220105986200339b29
  | 6, 1 => 0xd8cca263d0451b15d000bef7cf5bf13fcf548207c3b8384fc135870abff74d00bebd2cbbbce537febcdd587fbb50a754b91fed18b8b8baf5b80fdac9b699ffd9b5b5d604b40a363cb1c9a275ae111fefacc407ebaa9b79a9aa4ba25ea63ffba9a59a5c9e9c070f9c98d0b392951b02e3919d2cb5908fe4238fa573e08f68493d84ca863482f3bceb820143b2809fd8707eed42a27bb3936c7acc2fde79cc490477bb5590764d3db574f651ad74ad0989736c3eab7319db9a71a5e8bb717818f86e73c30c6d4702266c5be40269904ec9680f839a64f37165626bd2a861cf0db961c65e356161faa1611c9e3a61113cc260804f1e5ff422a35fc3552a5f8b3d6e
  | 6, 2 => 0xffa3c156fdffbd4bfad3ffe0f78b280ef69a08d6f51fc91af333a86bedd2f3c1ed1e51c1ebe715f8e7d82b47e5f3b30ee3e26edddef7e78cdafe2dacd98bc8e9
  | 7, 0 => 0xfa02b812f75ba0adf29bf981ec58a0dbe9e3dfc4e5f93c5dd916e5cfd80e38faca146f43c8357a45c43bc065b96d0978aa7319c3aa6baa8baa454a00a3dc3944a07a6a93a06d97749dc0a26d9b0e758499d4553f98fd6fd79437159c941af6918c8c40a780b185227f2d59fd7ac3e1086cb4553968f8c50e62125aeb5ab5abb156713ef9516466394f85907a4e31041e4e14e513448b5842417604ab3c5cd0913be83f2a34d1c21a3092a0e228f2496d261b7d8622f2b3901c91f0b5196926bf194d07b4189246be17c518941772225813ec0a3313cb5eb40c11c00d0544cdf602f5fddb0296fcee
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2080
  | 6, 0 => 0xff6ffffb
  | 6, 1 => 0xcffeffcf
  | 6, 2 => 0xeffcfbff
  | 6, 3 => 0xfdfffffe
  | 6, 4 => 0xfff9
  | 7, 0 => 0xffffffff
  | 7, 1 => 0x3ffffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 59 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 59 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_528 : ∀ i, 528 ≤ i → i < 537 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 528 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 537 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))) (range_split (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)) (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))))))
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
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1402 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 1392 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1402 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split z6_1360 (range_split z6_1376 z6_1392)))))))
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
private theorem z7_672 : ∀ i, 672 ≤ i → i < 683 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 672 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 683 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 38 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 38 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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

def target (x : Fin 6 → Bool) : Bool := (18428975969025916928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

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

end PEqualNP.Outside.V_meta_104796__k11_aux.BaseMask_aux

namespace PEqualNP.Outside.V_meta_104796__k11_aux
open TableSearch
def target (x : Fin 7 → Bool) : Bool := (340282042464281807014751896075986010112 : ℕ).testBit (tableIndex x)
def net : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem upper : HasCircuitSize 7 target 11 := by
  refine ⟨net, ?_, by decide, by decide +kernel⟩
  simp [net, FanInTwo]
def order : Fin 7 → Fin 7 := ![0, 6, 1, 2, 3, 4, 5]
def f0 (x : Fin 7 → Bool) : Bool := (339954603241164574373450602721344225280 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18428975969025916928 : ℕ).testBit (tableIndex x)
theorem baseLower (h : HasCircuitSize 6 f1 9) : False := by
  change HasCircuitSize 6 PEqualNP.Outside.V_meta_104796__k11_aux.BaseMask_aux.target 9 at h
  have hk := PEqualNP.Outside.V_meta_104796__k11_aux.BaseMask_aux.lower 9 h
  omega
theorem lower (h : HasCircuitSize 7 target 10) : False := by
  have h0 := PermInputs.relabel_size order target 10 h
  have eq0 : (fun x => target (x ∘ order)) = f0 := funext (by decide +kernel)
  rw [eq0] at h0
  have h1 := gate_elim 6 f0 true 9
    ⟨fun i => (30 : ℕ).testBit i.val, by decide⟩
    ⟨fun i => (30 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide⟩ h0
  have eq1 : (fun x => f0 (Fin.snoc x true)) = f1 :=
    funext (by decide +kernel)
  rw [eq1] at h1
  exact baseLower h1
end PEqualNP.Outside.V_meta_104796__k11_aux
theorem PEqualNP.Outside.V_meta_104796__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042464281807014751896075986010112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042464281807014751896075986010112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  refine ⟨PEqualNP.Outside.V_meta_104796__k11_aux.upper, ?_⟩
  intro t ht
  by_contra! hlt
  obtain ⟨C, hf, hs, he⟩ := ht
  exact PEqualNP.Outside.V_meta_104796__k11_aux.lower ⟨C, hf, le_trans hs (by omega), he⟩
